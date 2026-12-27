import Biscuit.Crypto.Chain
import Biscuit.Format.Protobuf
import Biscuit.Format.SymbolTable
import Biscuit.Datalog.World
import Biscuit.Datalog.Parser

/-! Authorizer evaluation pipeline, snapshot/policy serialization, and high-level Token API. -/

namespace Biscuit

open Biscuit.Crypto
open Biscuit.Datalog
open Biscuit.Datalog.Parser
open Biscuit.Format
open Biscuit.Format.Protobuf

def minBlockVersion : UInt32 := 3
def maxBlockVersion : UInt32 := 6
def minThirdPartyBlockVersion : UInt32 := 5

/-- A check that failed during authorizer evaluation, tagged with its origin and index. -/
structure FailedCheck where
  origin     : Origin
  checkIndex : Nat
  check      : Check
  deriving BEq

/-- The policy that matched during authorizer evaluation. -/
inductive MatchedPolicy where
  | allow (index : Nat)
  | deny  (index : Nat)
  deriving Repr, DecidableEq, BEq

/-- Authorization failure taxonomy matching Eclipse Biscuit conformance outcomes. -/
inductive AuthError where
  | crypto (err : CryptoError)
  | decode (err : DecodeError)
  | symbol (err : SymbolError)
  | parse  (err : ParseError)
  | unsupportedBlockVersion (blockIndex : Nat) (version : UInt32)
  | invalidBlockFact  (blockIndex : Nat) (factIndex : Nat) (err : ValidationError)
  | invalidBlockRule  (blockIndex : Nat) (ruleIndex : Nat) (rule : Rule) (err : ValidationError)
  | invalidBlockCheck (blockIndex : Nat) (checkIndex : Nat) (err : ValidationError)
  | invalidPolicy (policyIndex : Nat) (err : ValidationError)
  | invalidAuthorizerScope
  | datalog (err : RunError)
  | unauthorized (policy : MatchedPolicy) (failedChecks : Array FailedCheck)
  | noMatchingPolicy (failedChecks : Array FailedCheck)
  deriving BEq

/-- Top-level authorization verdict. -/
inductive AuthDecision where
  | allow (matchedPolicyIndex : Nat)
  | deny  (reason : AuthError)
  deriving BEq

/-- A decoded, version-checked, symbol-remapped token block loaded into an `Authorizer`. -/
structure LoadedBlock where
  context     : Option String := none
  version     : UInt32 := 3
  facts       : Array Fact := #[]
  rules       : Array Rule := #[]
  checks      : Array Check := #[]
  scopes      : Array Scope := #[]
  externalKey : Option PublicKey := none
  deriving BEq

/-- Verified Biscuit token with decoded raw blocks and accumulated first-party symbol table. -/
structure Token where
  raw     : RawToken
  rootAlg : Option Algorithm := none
  symbols : SymbolTable
  blocks  : Array Protobuf.Block
  deriving BEq

/-- Authorizer holding unified symbol table, ambient declarations, loaded token blocks, world state, and limits. -/
structure Authorizer where
  symbols       : SymbolTable := {}
  scopes        : Array Scope := #[]
  facts         : Array Fact := #[]
  rules         : Array Rule := #[]
  checks        : Array Check := #[]
  policies      : Array Policy := #[]
  tokenBlocks   : Array LoadedBlock := #[]
  world          : World := {}
  worldConverged : Bool := false
  limits         : RunLimits := RunLimits.specDefault
  executionTime : UInt64 := 0
  ffi           : Expr.FfiTable := {}

/-! ### Symbol Validation & Remapping Between SymbolTables -/

abbrev RemapM := StateT SymbolTable (Except SymbolError)

def remapSym (src : SymbolTable) (idx : UInt64) : RemapM UInt64 := do
  let s ← match src.resolve idx with
    | .ok s    => pure s
    | .error e => throw e
  let dst ← get
  let (dst', newIdx) := dst.intern s
  set dst'
  pure newIdx

def remapVar (src : SymbolTable) (id : UInt32) : RemapM UInt32 := do
  match src.resolve? id.toUInt64 with
  | none =>
      if id.toNat < defaultSymbolOffset then pure id
      else throw (.unknownSymbol id.toUInt64)
  | some s =>
      let dst ← get
      let (dst', newIdx) := dst.intern s
      set dst'
      pure newIdx.toUInt32

def remapPublicKeyIdx (src : SymbolTable) (pkIdx : Int64) : RemapM Int64 := do
  if pkIdx.toInt < 0 then
    throw (.unknownPublicKey 0)
  let pk ← match src.resolvePublicKey pkIdx.toInt.toNat with
    | .ok pk   => pure pk
    | .error e => throw e
  let dst ← get
  let (dst', newIdx) := dst.internPublicKey pk
  set dst'
  pure (Int64.ofNat newIdx)

def remapScope (src : SymbolTable) : Scope → RemapM Scope
  | .authority      => pure .authority
  | .previous       => pure .previous
  | .publicKey idx  => .publicKey <$> remapPublicKeyIdx src idx

def remapMapKey (src : SymbolTable) : MapKey → RemapM MapKey
  | .integer v  => pure (.integer v)
  | .string sym => .string <$> remapSym src sym

mutual
  def remapTerm (src : SymbolTable) : Term → RemapM Term
    | .variable id     => .variable <$> remapVar src id
    | .integer v       => pure (.integer v)
    | .string sym      => .string <$> remapSym src sym
    | .date ts         => pure (.date ts)
    | .bytes bs        => pure (.bytes bs)
    | .bool b          => pure (.bool b)
    | .null            => pure .null
    | .set (.mk xs)    => (.set ∘ List.toArray) <$> remapTermList src xs
    | .array (.mk xs)  => (.array ∘ List.toArray) <$> remapTermList src xs
    | .map (.mk xs)    => (.map ∘ List.toArray) <$> remapMapEntries src xs
  termination_by t => sizeOf t

  def remapTermList (src : SymbolTable) : List Term → RemapM (List Term)
    | [] => pure []
    | x :: xs => do
        let x' ← remapTerm src x
        let xs' ← remapTermList src xs
        pure (x' :: xs')
  termination_by l => sizeOf l

  def remapMapEntries (src : SymbolTable) : List (MapKey × Term) → RemapM (List (MapKey × Term))
    | [] => pure []
    | (k, v) :: xs => do
        let k' ← remapMapKey src k
        let v' ← remapTerm src v
        let xs' ← remapMapEntries src xs
        pure ((k', v') :: xs')
  termination_by l => sizeOf l
end

def remapPredicate (src : SymbolTable) (p : Predicate) : RemapM Predicate := do
  let name' ← remapSym src p.name
  let terms' ← remapTermList src p.terms.toList
  pure { name := name', terms := terms'.toArray }

def remapFact (src : SymbolTable) (f : Fact) : RemapM Fact := do
  let pred' ← remapPredicate src f.predicate
  pure { predicate := pred' }

def remapOpUnary (src : SymbolTable) : OpUnary → RemapM OpUnary
  | .ffi name => .ffi <$> remapSym src name
  | u         => pure u

def remapOpBinary (src : SymbolTable) : OpBinary → RemapM OpBinary
  | .ffi name => .ffi <$> remapSym src name
  | b         => pure b

mutual
  def remapOp (src : SymbolTable) : Op → RemapM Op
    | .value t             => .value <$> remapTerm src t
    | .unary u             => .unary <$> remapOpUnary src u
    | .binary b            => .binary <$> remapOpBinary src b
    | .closure ps (.mk os) => do
        let ps' ← ps.mapM (remapVar src)
        let os' ← remapOpList src os
        pure (.closure ps' os'.toArray)
  termination_by op => sizeOf op

  def remapOpList (src : SymbolTable) : List Op → RemapM (List Op)
    | [] => pure []
    | op :: rest => do
        let op' ← remapOp src op
        let rest' ← remapOpList src rest
        pure (op' :: rest')
  termination_by l => sizeOf l
end

def remapExpression (src : SymbolTable) (e : Expression) : RemapM Expression := do
  let ops' ← remapOpList src e.ops.toList
  pure { ops := ops'.toArray }

def remapRule (src : SymbolTable) (r : Rule) : RemapM Rule := do
  let head' ← remapPredicate src r.head
  let body' ← r.body.mapM (remapPredicate src)
  let exprs' ← r.expressions.mapM (remapExpression src)
  let scopes' ← r.scopes.mapM (remapScope src)
  pure { head := head', body := body', expressions := exprs', scopes := scopes' }

def remapCheck (src : SymbolTable) (c : Check) : RemapM Check := do
  let qs' ← c.queries.mapM (remapRule src)
  pure { c with queries := qs' }

def remapPolicy (src : SymbolTable) (p : Policy) : RemapM Policy := do
  let qs' ← p.queries.mapM (remapRule src)
  pure { p with queries := qs' }

def remapBlock (src : SymbolTable) (blk : Protobuf.Block)
    (extKey : Option PublicKey) : RemapM LoadedBlock := do
  let facts' ← blk.facts.mapM (remapFact src)
  let rules' ← blk.rules.mapM (remapRule src)
  let checks' ← blk.checks.mapM (remapCheck src)
  let scopes' ← blk.scope.mapM (remapScope src)
  pure {
    context := blk.context
    version := blk.version.getD minBlockVersion
    facts := facts'
    rules := rules'
    checks := checks'
    scopes := scopes'
    externalKey := extKey
  }

/-- Validate that every symbol and public-key index in `blk` resolves in `blockSt`. -/
def validateBlockSymbols (blockSt : SymbolTable) (blk : Protobuf.Block) :
    Except SymbolError Unit := do
  let _ ← (remapBlock blockSt blk none).run blockSt
  pure ()

/-! ### Block Version Feature Gating -/

def maxVer (a b : UInt32) : UInt32 := if a >= b then a else b

mutual
  def minVersionForTerm : Term → UInt32
    | .null => 6
    | .set (.mk elems) => minVersionForTermList elems
    | _ => 3
  termination_by t => sizeOf t

  def minVersionForTermList : List Term → UInt32
    | [] => 3
    | t :: ts => maxVer (minVersionForTerm t) (minVersionForTermList ts)
  termination_by l => sizeOf l
end

def minVersionForOp : Op → UInt32
  | .value t => minVersionForTerm t
  | .unary .typeOf | .unary (.ffi _) => 6
  | .unary _ => 3
  | .binary .notEqual | .binary .bitwiseAnd | .binary .bitwiseOr | .binary .bitwiseXor => 4
  | .binary .heterogeneousEqual | .binary .heterogeneousNotEqual => 5
  | .binary .lazyAnd | .binary .lazyOr | .binary .all | .binary .any
  | .binary .tryOr | .binary (.ffi _) => 6
  | .binary _ => 3
  | .closure _ _ => 6

def minVersionForPredicate (p : Predicate) : UInt32 :=
  p.terms.foldl (init := 3) fun acc t => maxVer acc (minVersionForTerm t)

def minVersionForRule (r : Rule) : UInt32 :=
  let v := minVersionForPredicate r.head
  let v := r.body.foldl (init := v) fun acc p => maxVer acc (minVersionForPredicate p)
  let v := r.expressions.foldl (init := v) fun acc e =>
    e.ops.foldl (init := acc) fun a op => maxVer a (minVersionForOp op)
  if r.scopes.isEmpty then v else maxVer v 4

def minVersionForCheck (c : Check) : UInt32 :=
  let base : UInt32 := match c.kind with
    | .one    => 3
    | .all    => 4
    | .reject => 6
  c.queries.foldl (init := base) fun acc q => maxVer acc (minVersionForRule q)

/-- Minimum Biscuit block version required by the features used in `blk`. -/
def minVersionForBlock (isThirdParty : Bool) (blk : Protobuf.Block) : UInt32 :=
  let v : UInt32 := if isThirdParty then minThirdPartyBlockVersion else minBlockVersion
  let v := blk.facts.foldl (init := v) fun acc f => maxVer acc (minVersionForPredicate f.predicate)
  let v := blk.rules.foldl (init := v) fun acc r => maxVer acc (minVersionForRule r)
  blk.checks.foldl (init := v) fun acc c => maxVer acc (minVersionForCheck c)

def validateBlockVersion (blockIdx : Nat) (isThirdParty : Bool) (blk : Protobuf.Block) :
    Except AuthError Unit := do
  let ver := blk.version.getD 0
  if ver < minBlockVersion || ver > maxBlockVersion then
    throw (.unsupportedBlockVersion blockIdx ver)
  if ver < minVersionForBlock isThirdParty blk then
    throw (.unsupportedBlockVersion blockIdx ver)

/-- Validate every element of `xs` in order, passing its index to `check`. -/
def validateArrayIdx {α ε : Type} (xs : Array α) (check : Nat → α → Except ε Unit) : Except ε Unit :=
  go 0 xs.toList
where
  go (i : Nat) : List α → Except ε Unit
    | []      => .ok ()
    | x :: xs => do check i x; go (i + 1) xs

def validateBlockAst (blockIdx : Nat) (blk : Protobuf.Block) : Except AuthError Unit := do
  validateArrayIdx blk.facts fun j f =>
    match f.validate with
    | .ok ()   => pure ()
    | .error e => throw (.invalidBlockFact blockIdx j e)
  validateArrayIdx blk.rules fun j r =>
    match r.validate with
    | .ok ()   => pure ()
    | .error e => throw (.invalidBlockRule blockIdx j r e)
  validateArrayIdx blk.checks fun j c =>
    match c.validate with
    | .ok ()   => pure ()
    | .error e => throw (.invalidBlockCheck blockIdx j e)

def validateAuthorizerItems (scopes : Array Scope) (facts : Array Fact)
    (rules : Array Rule) (checks : Array Check) (policies : Array Policy) : Except AuthError Unit := do
  if scopes.any (fun s => s == .previous) then
    throw .invalidAuthorizerScope
  validateBlockAst 0 { facts, rules, checks }
  validateArrayIdx policies fun j p =>
    match p.validate with
    | .ok ()   => pure ()
    | .error e => throw (.invalidPolicy j e)

/-! ### High-Level Token Construction, Parsing, Attenuation, Third-Party & Sealing -/

namespace Token

def toBytes (tok : Token) : ByteArray :=
  encodeRawToken tok.raw

def revocationIds (tok : Token) : Array ByteArray :=
  Crypto.revocationIds tok.raw tok.rootAlg

def blockCount (tok : Token) : Nat :=
  1 + tok.raw.blocks.size

def isSealed (tok : Token) : Bool :=
  tok.raw.isSealed

end Token

def parseSignedBlocksLoop (decodeLimits : DecodeLimits) (i : Nat)
    (sbs : List SignedBlock) (tokenSt : SymbolTable) (acc : Array Protobuf.Block) :
    Except AuthError (SymbolTable × Array Protobuf.Block) :=
  match sbs with
  | [] => pure (tokenSt, acc)
  | sb :: rest => do
      let blk ← match decodeBlock sb.block decodeLimits with
        | .ok b    => pure b
        | .error e => throw (.decode e)
      let is3p := sb.externalSignature.isSome
      validateBlockVersion i is3p blk
      let (nextTokenSt, blockSt) ← match tokenSt.forBlock is3p blk.symbols blk.publicKeys with
        | .ok pair => pure pair
        | .error e => throw (.symbol e)
      if let .error e := validateBlockSymbols blockSt blk then
        throw (.symbol e)
      parseSignedBlocksLoop decodeLimits (i + 1) rest nextTokenSt (acc.push blk)

/-- Decode and cryptographically verify a serialized Biscuit token, validating all block
    versions and symbol/public-key references (preventing forward references). -/
def parseToken {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (rootPk : PublicKey) (bytes : ByteArray)
    (allowSealed : Bool := true) (decodeLimits : DecodeLimits := {}) :
    Except AuthError Token := do
  let raw ← match decodeRawToken bytes decodeLimits with
    | .ok r    => pure r
    | .error e => throw (.decode e)
  if let .error e := verifyChain suite rootPk raw allowSealed then
    throw (.crypto e)
  let (tokenSt, decodedBlocks) ←
    parseSignedBlocksLoop decodeLimits 0 (raw.authority :: raw.blocks.toList)
      SymbolTable.empty (Array.mkEmpty (1 + raw.blocks.size))
  pure { raw, rootAlg := some rootPk.algorithm, symbols := tokenSt, blocks := decodedBlocks }

def liftCrypto {m : Type → Type} [Monad m] {α : Type}
    (act : m (Except CryptoError α)) : ExceptT AuthError m α :=
  ExceptT.mk (do
    match ← act with
    | .ok a    => pure (.ok a)
    | .error e => pure (.error (.crypto e)))

/-- Stamp the effective block version and validate version, AST, and symbol/public-key
    references for a newly constructed block. -/
def finalizeBuiltBlock (blockIdx : Nat) (isThirdParty : Bool) (tokenSt : SymbolTable)
    (blk0 : Protobuf.Block) (version : Option UInt32) :
    Except AuthError (Protobuf.Block × SymbolTable) := do
  let effVer := version.getD (minVersionForBlock isThirdParty blk0)
  let blk := { blk0 with version := some effVer }
  validateBlockVersion blockIdx isThirdParty blk
  validateBlockAst blockIdx blk
  let (nextTokenSt, blockSt) ← match tokenSt.forBlock isThirdParty blk.symbols blk.publicKeys with
    | .ok pair => pure pair
    | .error e => throw (.symbol e)
  if let .error e := validateBlockSymbols blockSt blk then
    throw (.symbol e)
  pure (blk, nextTokenSt)

/-- Create a fresh single-block Biscuit token from Datalog source code. -/
def createToken {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (rootSk : SecretKey) (authorityCode : String)
    (params : Params := {}) (context : Option String := none)
    (version : Option UInt32 := none) (nextAlg : Algorithm := rootSk.algorithm)
    (sigVersion : UInt32 := 1) (rootKeyId : Option UInt32 := none) :
    m (Except AuthError Token) :=
  ExceptT.run do
    let parsed ← match parseBlock authorityCode SymbolTable.empty params with
      | .ok p    => pure p
      | .error e => throw (.parse e)
    let blk0 : Protobuf.Block := {
      symbols := parsed.symbols.symbols
      context := context
      version := none
      facts := parsed.facts
      rules := parsed.rules
      checks := parsed.checks
      scope := parsed.scopes
      publicKeys := parsed.symbols.publicKeys
    }
    let (blk, nextTokenSt) ← finalizeBuiltBlock 0 false SymbolTable.empty blk0 version
    let raw ← liftCrypto (createAuthority suite rootSk (encodeBlock blk) nextAlg sigVersion rootKeyId)
    pure { raw, rootAlg := some rootSk.algorithm, symbols := nextTokenSt, blocks := #[blk] }

/-- Offline-attenuate an unsealed token by appending a new first-party block from Datalog source. -/
def attenuateToken {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (tok : Token) (blockCode : String)
    (params : Params := {}) (context : Option String := none)
    (version : Option UInt32 := none)
    (nextAlg : Algorithm := tok.raw.lastBlock.nextKey.algorithm)
    (sigVersion : UInt32 := 1) : m (Except AuthError Token) :=
  ExceptT.run do
    if tok.blocks.size + 1 ≥ UInt32.size then
      throw (.decode .sizeLimitExceeded)
    let symOff := tok.symbols.currentSymbolOffset
    let pkOff := tok.symbols.currentPublicKeyOffset
    let parsed ← match parseBlock blockCode tok.symbols params with
      | .ok p    => pure p
      | .error e => throw (.parse e)
    let blk0 : Protobuf.Block := {
      symbols := parsed.symbols.splitSymbolsFrom symOff
      context := context
      version := none
      facts := parsed.facts
      rules := parsed.rules
      checks := parsed.checks
      scope := parsed.scopes
      publicKeys := parsed.symbols.splitPublicKeysFrom pkOff
    }
    let (blk, nextTokenSt) ← finalizeBuiltBlock tok.blocks.size false tok.symbols blk0 version
    let raw' ← liftCrypto (appendBlock suite tok.raw (encodeBlock blk) nextAlg sigVersion)
    pure {
      raw := raw'
      rootAlg := tok.rootAlg
      symbols := nextTokenSt
      blocks := tok.blocks.push blk
    }

/-- Create a third-party block request for an unsealed token. -/
def createThirdPartyRequest (tok : Token) : Except AuthError Crypto.ThirdPartyBlockRequest :=
  match Crypto.createThirdPartyRequest tok.raw with
  | .ok req  => .ok req
  | .error e => .error (.crypto e)

/-- Sign a third-party block (with an isolated local symbol table) bound to `req`. -/
def createThirdPartyBlock {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (req : Crypto.ThirdPartyBlockRequest) (externalSk : SecretKey) (blockCode : String)
    (params : Params := {}) (context : Option String := none)
    (version : Option UInt32 := none) : m (Except AuthError ThirdPartyBlockContents) :=
  ExceptT.run do
    let parsed ← match parseBlock blockCode SymbolTable.empty params with
      | .ok p    => pure p
      | .error e => throw (.parse e)
    let blk0 : Protobuf.Block := {
      symbols := parsed.symbols.symbols
      context := context
      version := none
      facts := parsed.facts
      rules := parsed.rules
      checks := parsed.checks
      scope := parsed.scopes
      publicKeys := parsed.symbols.publicKeys
    }
    let (blk, _) ← finalizeBuiltBlock 1 true SymbolTable.empty blk0 version
    liftCrypto (Crypto.createThirdPartyBlock suite req externalSk (encodeBlock blk))

/-- Verify and append a signed third-party block without mutating the token's first-party symbol table. -/
def appendThirdPartyBlock {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (tok : Token) (contents : ThirdPartyBlockContents)
    (expectedExternalPk : Option PublicKey := none)
    (nextAlg : Algorithm := tok.raw.lastBlock.nextKey.algorithm)
    (decodeLimits : DecodeLimits := {}) : m (Except AuthError Token) :=
  ExceptT.run do
    if tok.blocks.size + 1 ≥ UInt32.size then
      throw (.decode .sizeLimitExceeded)
    let blk ← match decodeBlock contents.payload decodeLimits with
      | .ok b    => pure b
      | .error e => throw (.decode e)
    validateBlockVersion tok.blocks.size true blk
    let localSt ← match SymbolTable.isolated blk.symbols blk.publicKeys with
      | .ok st   => pure st
      | .error e => throw (.symbol e)
    if let .error e := validateBlockSymbols localSt blk then
      throw (.symbol e)
    validateBlockAst tok.blocks.size blk
    let raw' ← liftCrypto (Crypto.appendThirdPartyBlock suite tok.raw contents expectedExternalPk nextAlg)
    pure {
      raw := raw'
      rootAlg := tok.rootAlg
      symbols := tok.symbols
      blocks := tok.blocks.push blk
    }

/-- Seal an unsealed token against further attenuation. -/
def sealToken {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (tok : Token) : m (Except AuthError Token) :=
  ExceptT.run do
    let raw' ← liftCrypto (Crypto.«seal» suite tok.raw)
    pure { tok with raw := raw' }

/-! ### Authorizer Operations -/

namespace Authorizer

def empty : Authorizer := {}

def withLimits (auth : Authorizer) (limits : RunLimits) : Authorizer :=
  { auth with limits := limits }

def withFfi (auth : Authorizer) (ffi : Expr.FfiTable) : Authorizer :=
  { auth with ffi := ffi }

/-- Parse Datalog source (scopes, facts, rules, checks, policies) and add to `auth`. -/
def addCode (auth : Authorizer) (code : String) (params : Params := {}) :
    Except AuthError Authorizer := do
  let parsed ← match parseAuthorizer code auth.symbols params with
    | .ok p    => pure p
    | .error e => throw (.parse e)
  validateAuthorizerItems parsed.scopes parsed.facts parsed.rules parsed.checks parsed.policies
  pure {
    auth with
    symbols        := parsed.symbols
    scopes         := auth.scopes ++ parsed.scopes
    facts          := auth.facts ++ parsed.facts
    rules          := auth.rules ++ parsed.rules
    checks         := auth.checks ++ parsed.checks
    policies       := auth.policies ++ parsed.policies
    world          := {}
    worldConverged := false
  }

/-- Validate and symbol-remap a single decoded block into `dstSt`. -/
def addTokenBlockStep (i : Nat) (blk : Protobuf.Block) (extKey : Option PublicKey)
    (tokenSt dstSt : SymbolTable) :
    Except AuthError (SymbolTable × SymbolTable × LoadedBlock) := do
  let is3p := extKey.isSome
  let (nextTokenSt, blockSt) ← match tokenSt.forBlock is3p blk.symbols blk.publicKeys with
    | .ok pair => pure pair
    | .error e => throw (.symbol e)
  validateBlockAst i blk
  let (remapped, dstSt') ← match (remapBlock blockSt blk extKey).run dstSt with
    | .ok pair => pure pair
    | .error e => throw (.symbol e)
  pure (nextTokenSt, dstSt', remapped)

def addTokenBlocksLoop (i : Nat) (blks : List Protobuf.Block) (sbs : List SignedBlock)
    (tokenSt dstSt : SymbolTable) (acc : Array LoadedBlock) :
    Except AuthError (SymbolTable × Array LoadedBlock) :=
  match blks with
  | [] => pure (dstSt, acc)
  | blk :: restBlks => do
      let (extKey, restSbs) := match sbs with
        | sb :: more => (sb.externalSignature.map (·.publicKey), more)
        | []         => (none, [])
      let (nextTokenSt, dstSt', remapped) ← addTokenBlockStep i blk extKey tokenSt dstSt
      addTokenBlocksLoop (i + 1) restBlks restSbs nextTokenSt dstSt' (acc.push remapped)

/-- Load a verified `Token` into `auth`, validating block ASTs and remapping all symbols/public keys
    (including isolated third-party blocks) into `auth.symbols`. -/
def addToken (auth : Authorizer) (tok : Token) : Except AuthError Authorizer := do
  let (dstSt, loaded) ←
    addTokenBlocksLoop 0 tok.blocks.toList (tok.raw.authority :: tok.raw.blocks.toList)
      SymbolTable.empty auth.symbols (Array.mkEmpty tok.blocks.size)
  pure { auth with symbols := dstSt, tokenBlocks := loaded, world := {}, worldConverged := false }

/-- Collect verified external public keys aligned with block indices `0 .. tokenBlocks.size - 1`. -/
def blockExternalKeys (auth : Authorizer) : Array (Option PublicKey) :=
  auth.tokenBlocks.map (·.externalKey)

/-- Build the base `World` containing all authorizer and token-block base facts. -/
def initWorld (auth : Authorizer) : World :=
  (auth.tokenBlocks.foldl (init := (auth.world.addFacts .authorizer auth.facts, 0))
    fun (w, i) blk => (w.addFacts (.block i) blk.facts, i + 1)).1

/-- Collect all scoped rules (authorizer rules followed by token-block rules in block order). -/
def allScopedRules (auth : Authorizer) : Array ScopedRule :=
  let authRules := auth.rules.map fun r =>
    { origin := .authorizer, rule := r, blockScopes := auth.scopes }
  (auth.tokenBlocks.foldl (init := (authRules, 0)) fun (out, i) blk =>
    let blkRules := blk.rules.map fun r =>
      { origin := .block i, rule := r, blockScopes := blk.scopes }
    (out ++ blkRules, i + 1)).1

/-- Collect all scoped checks (authorizer checks first, then each token block in order). -/
def allScopedChecks (auth : Authorizer) : Array ScopedCheck :=
  let authChecks := auth.checks.mapIdx fun j c =>
    { origin := .authorizer, checkIndex := j, check := c, blockScopes := auth.scopes }
  (auth.tokenBlocks.foldl (init := (authChecks, 0)) fun (out, i) blk =>
    let blkChecks := blk.checks.mapIdx fun j c =>
      { origin := .block i, checkIndex := j, check := c, blockScopes := blk.scopes }
    (out ++ blkChecks, i + 1)).1

def lookupCheck (auth : Authorizer) (origin : Origin) (checkIndex : Nat) : Check :=
  match origin with
  | .authorizer => auth.checks[checkIndex]?.getD { queries := #[] }
  | .block i =>
      match auth.tokenBlocks[i]? with
      | some blk => blk.checks[checkIndex]?.getD { queries := #[] }
      | none     => { queries := #[] }

/-- Run bounded fixed-point rule closure and return the updated `Authorizer`. -/
def run (auth : Authorizer) : Except AuthError Authorizer := do
  let w0 := auth.initWorld
  let extKeys := auth.blockExternalKeys
  match w0.runRules auth.allScopedRules auth.symbols extKeys auth.limits auth.ffi with
  | .error e => .error (.datalog e)
  | .ok w1   => .ok { auth with world := w1, worldConverged := true }

/-- Execute the full authorization pipeline (rule closure → all checks → sequential policies),
    returning both the final `Authorizer` (with populated `world`) and the `AuthDecision`. -/
def evaluate (auth : Authorizer) : Authorizer × AuthDecision :=
  let extKeys := auth.blockExternalKeys
  let runRes : Except RunError World :=
    if auth.worldConverged then .ok auth.world
    else auth.initWorld.runRules auth.allScopedRules auth.symbols extKeys auth.limits auth.ffi
  match runRes with
  | .error e => ({ auth with world := auth.initWorld, worldConverged := false }, .deny (.datalog e))
  | .ok w1 =>
      let checks := auth.allScopedChecks
      match w1.evalChecks checks auth.symbols extKeys auth.limits auth.ffi with
      | .error e => ({ auth with world := w1, worldConverged := true }, .deny (.datalog e))
      | .ok (w2, failedIds) =>
          let failedChecks := failedIds.map fun (orig, idx) =>
            { origin := orig, checkIndex := idx, check := auth.lookupCheck orig idx }
          match w2.evalPolicies auth.policies auth.symbols auth.scopes extKeys auth.limits auth.ffi with
          | .error e => ({ auth with world := w2, worldConverged := true }, .deny (.datalog e))
          | .ok (w3, outcome) =>
              let auth' := { auth with world := w3, worldConverged := true }
              match outcome with
              | .allow idx =>
                  if failedChecks.isEmpty then (auth', .allow idx)
                  else (auth', .deny (.unauthorized (.allow idx) failedChecks))
              | .deny idx =>
                  (auth', .deny (.unauthorized (.deny idx) failedChecks))
              | .noMatch =>
                  (auth', .deny (.noMatchingPolicy failedChecks))

/-- Evaluate authorization and return the `AuthDecision`. -/
def authorize (auth : Authorizer) : AuthDecision :=
  auth.evaluate.2

/-- Execute a query rule against the authorizer world (running rule closure if needed). -/
def query (auth : Authorizer) (rule : Rule) : Except AuthError (Array Fact) := do
  let auth' ←
    if !auth.worldConverged then
      auth.run
    else
      pure auth
  match auth'.world.query rule auth'.symbols .authorizer auth'.scopes
      auth'.blockExternalKeys auth'.limits auth'.ffi with
  | .error e        => .error (.datalog e)
  | .ok (_, facts)  => .ok facts

/-- Parse and execute a Datalog query rule string against the authorizer world. -/
def queryCode (auth : Authorizer) (ruleCode : String) (params : Params := {}) :
    Except AuthError (Array Fact) := do
  let (rule, st') ← match parseRule ruleCode auth.symbols params with
    | .ok pair => pure pair
    | .error e => throw (.parse e)
  ({ auth with symbols := st' }).query rule

/-- Run bounded fixed-point rule closure with wall-clock timeout enforcement,
    accumulating elapsed nanoseconds into `executionTime`. -/
def runIO (auth : Authorizer) : IO (Except AuthError Authorizer) := do
  let startNs ← IO.monoNanosNow
  let deadlineNs := startNs + auth.limits.maxTimeMs.toNat * 1000000
  let w0 := auth.initWorld
  let extKeys := auth.blockExternalKeys
  match ← w0.runRulesIO auth.allScopedRules auth.symbols extKeys auth.limits auth.ffi deadlineNs with
  | .error e => return .error (.datalog e)
  | .ok w1   =>
      let endNs ← IO.monoNanosNow
      return .ok {
        auth with
        world := w1
        worldConverged := true
        executionTime := auth.executionTime + (endNs - startNs).toUInt64
      }

/-- Execute the full authorization pipeline with wall-clock timeout enforcement,
    accumulating elapsed nanoseconds into `executionTime`. -/
def evaluateIO (auth : Authorizer) : IO (Authorizer × AuthDecision) := do
  let startNs ← IO.monoNanosNow
  let deadlineNs := startNs + auth.limits.maxTimeMs.toNat * 1000000
  let finish (a : Authorizer) (dec : AuthDecision) : IO (Authorizer × AuthDecision) := do
    let endNs ← IO.monoNanosNow
    return ({ a with executionTime := auth.executionTime + (endNs - startNs).toUInt64 }, dec)
  let extKeys := auth.blockExternalKeys
  let runRes ←
    if auth.worldConverged then pure (.ok auth.world)
    else auth.initWorld.runRulesIO auth.allScopedRules auth.symbols extKeys auth.limits auth.ffi deadlineNs
  match runRes with
  | .error e => finish { auth with world := auth.initWorld, worldConverged := false } (.deny (.datalog e))
  | .ok w1 =>
      let checks := auth.allScopedChecks
      match ← w1.evalChecksIO checks auth.symbols extKeys auth.limits auth.ffi deadlineNs with
      | .error e => finish { auth with world := w1, worldConverged := true } (.deny (.datalog e))
      | .ok (w2, failedIds) =>
          let failedChecks := failedIds.map fun (orig, idx) =>
            { origin := orig, checkIndex := idx, check := auth.lookupCheck orig idx }
          match ← w2.evalPoliciesIO auth.policies auth.symbols auth.scopes extKeys auth.limits auth.ffi deadlineNs with
          | .error e => finish { auth with world := w2, worldConverged := true } (.deny (.datalog e))
          | .ok (w3, outcome) =>
              let auth' := { auth with world := w3, worldConverged := true }
              match outcome with
              | .allow idx =>
                  if failedChecks.isEmpty then finish auth' (.allow idx)
                  else finish auth' (.deny (.unauthorized (.allow idx) failedChecks))
              | .deny idx =>
                  finish auth' (.deny (.unauthorized (.deny idx) failedChecks))
              | .noMatch =>
                  finish auth' (.deny (.noMatchingPolicy failedChecks))

/-- Evaluate authorization with wall-clock timeout enforcement and return the `AuthDecision`. -/
def authorizeIO (auth : Authorizer) : IO AuthDecision :=
  Prod.snd <$> auth.evaluateIO

/-- Execute a query rule against the authorizer world with wall-clock timeout enforcement. -/
def queryIO (auth : Authorizer) (rule : Rule) : IO (Except AuthError (Array Fact)) := do
  let startNs ← IO.monoNanosNow
  let deadlineNs := startNs + auth.limits.maxTimeMs.toNat * 1000000
  let extKeys := auth.blockExternalKeys
  let wRes ←
    if !auth.worldConverged then
      auth.initWorld.runRulesIO auth.allScopedRules auth.symbols extKeys auth.limits auth.ffi deadlineNs
    else
      pure (.ok auth.world)
  match wRes with
  | .error e => return .error (.datalog e)
  | .ok w1 =>
      match ← w1.queryIO rule auth.symbols .authorizer auth.scopes extKeys auth.limits auth.ffi deadlineNs with
      | .error e       => return .error (.datalog e)
      | .ok (_, facts) => return .ok facts

/-- Parse and execute a Datalog query rule string with wall-clock timeout enforcement. -/
def queryCodeIO (auth : Authorizer) (ruleCode : String) (params : Params := {}) :
    IO (Except AuthError (Array Fact)) := do
  let (rule, st') ← match parseRule ruleCode auth.symbols params with
    | .ok pair => pure pair
    | .error e => return .error (.parse e)
  ({ auth with symbols := st' }).queryIO rule

/-! ### `AuthorizerPolicies` Serialization -/

def toPolicies (auth : Authorizer) : AuthorizerPolicies := {
  symbols := auth.symbols.symbols
  version := some maxBlockVersion
  facts := auth.facts
  rules := auth.rules
  checks := auth.checks
  policies := auth.policies
}

def toPoliciesBytes (auth : Authorizer) : ByteArray :=
  encodeAuthorizerPolicies auth.toPolicies

def addPolicies (auth : Authorizer) (ap : AuthorizerPolicies) : Except AuthError Authorizer := do
  if let some ver := ap.version then
    if ver < minBlockVersion || ver > maxBlockVersion then
      throw (.unsupportedBlockVersion 0 ver)
  validateAuthorizerItems #[] ap.facts ap.rules ap.checks ap.policies
  let srcSt ← match SymbolTable.isolated ap.symbols #[] with
    | .ok st   => pure st
    | .error e => throw (.symbol e)
  let action : RemapM (Array Fact × Array Rule × Array Check × Array Policy) := do
    let fs ← ap.facts.mapM (remapFact srcSt)
    let rs ← ap.rules.mapM (remapRule srcSt)
    let cs ← ap.checks.mapM (remapCheck srcSt)
    let ps ← ap.policies.mapM (remapPolicy srcSt)
    pure (fs, rs, cs, ps)
  let ((fs, rs, cs, ps), dstSt) ← match action.run auth.symbols with
    | .ok pair => pure pair
    | .error e => throw (.symbol e)
  pure {
    auth with
    symbols        := dstSt
    facts          := auth.facts ++ fs
    rules          := auth.rules ++ rs
    checks         := auth.checks ++ cs
    policies       := auth.policies ++ ps
    world          := {}
    worldConverged := false
  }

def addPoliciesBytes (auth : Authorizer) (bytes : ByteArray) (decodeLimits : DecodeLimits := {}) :
    Except AuthError Authorizer := do
  let ap ← match decodeAuthorizerPolicies bytes decodeLimits with
    | .ok p    => pure p
    | .error e => throw (.decode e)
  auth.addPolicies ap

/-! ### `AuthorizerSnapshot` Serialization -/

def insertGroupedFact (groups : Array GeneratedFacts) (tf : TaggedFact) : Array GeneratedFacts :=
  let origs := canonicalizeOrigins tf.origins
  match groups.findIdx? (fun g => g.origins == origs) with
  | some idx =>
      if h : idx < groups.size then
        let g := groups[idx]
        groups.set idx { g with facts := g.facts.push tf.fact }
      else
        groups
  | none =>
      groups.push { origins := origs, facts := #[tf.fact] }

def groupFactsByOrigin (tfs : Array TaggedFact) : Array GeneratedFacts :=
  tfs.foldl insertGroupedFact #[]

def toSnapshot (auth : Authorizer) : AuthorizerSnapshot :=
  let snapBlocks := auth.tokenBlocks.map fun b => {
    context := b.context
    version := some b.version
    facts := b.facts
    rules := b.rules
    checks := b.checks
    scope := b.scopes
    externalKey := b.externalKey
  }
  let authBlock : SnapshotBlock := {
    version := some maxBlockVersion
    facts := auth.facts
    rules := auth.rules
    checks := auth.checks
    scope := auth.scopes
  }
  {
    limits := auth.limits
    executionTime := auth.executionTime
    elapsedSteps := some auth.world.steps
    world := {
      version := some maxBlockVersion
      symbols := auth.symbols.symbols
      publicKeys := auth.symbols.publicKeys
      blocks := snapBlocks
      authorizerBlock := authBlock
      authorizerPolicies := auth.policies
      generatedFacts := groupFactsByOrigin auth.world.facts
      iterations := auth.world.iterations
    }
  }

def toSnapshotBytes (auth : Authorizer) : ByteArray :=
  encodeAuthorizerSnapshot auth.toSnapshot

def loadSnapshotBlock (st : SymbolTable) (i : Nat) (sb : SnapshotBlock) :
    Except AuthError LoadedBlock := do
  let blk : Protobuf.Block := {
    context := sb.context
    version := sb.version
    facts := sb.facts
    rules := sb.rules
    checks := sb.checks
    scope := sb.scope
  }
  if sb.version.isSome then
    validateBlockVersion i sb.externalKey.isSome blk
  validateBlockAst i blk
  if let .error e := validateBlockSymbols st blk then
    throw (.symbol e)
  pure {
    context := sb.context
    version := sb.version.getD minBlockVersion
    facts := sb.facts
    rules := sb.rules
    checks := sb.checks
    scopes := sb.scope
    externalKey := sb.externalKey
  }

def loadSnapshotBlocksLoop (st : SymbolTable) (i : Nat) :
    List SnapshotBlock → Array LoadedBlock → Except AuthError (Array LoadedBlock)
  | [], acc => pure acc
  | sb :: rest, acc => do
      let lb ← loadSnapshotBlock st i sb
      loadSnapshotBlocksLoop st (i + 1) rest (acc.push lb)

def validateGeneratedOrigins (numBlocks : Nat) (origins : Array Origin) :
    Except AuthError Unit :=
  origins.foldlM (init := ()) fun _ o =>
    match o with
    | .block k =>
        if k ≥ numBlocks then
          throw (.decode (.invalidOrigin s!"GeneratedFacts block origin {k} out of bounds ({numBlocks})"))
        else
          pure ()
    | .authorizer => pure ()

def loadGeneratedFactList (st : SymbolTable) (origins : Array Origin) (j : Nat) :
    List Fact → World → Except AuthError World
  | [], acc => pure acc
  | f :: rest, acc => do
      if let .error e := f.validate then
        throw (.invalidBlockFact 0 j e)
      if let .error e := (remapFact st f).run st then
        throw (.symbol e)
      loadGeneratedFactList st origins (j + 1) rest (acc.addTaggedFact { origins, fact := f })

def loadGeneratedFactGroup (st : SymbolTable) (numBlocks : Nat)
    (w : World) (gf : GeneratedFacts) : Except AuthError World := do
  if gf.origins.isEmpty then
    throw (.decode (.invalidOrigin "GeneratedFacts.origins cannot be empty"))
  validateGeneratedOrigins numBlocks gf.origins
  loadGeneratedFactList st gf.origins 0 gf.facts.toList w

def loadGeneratedFacts (st : SymbolTable) (numBlocks : Nat)
    (w0 : World) (gfs : Array GeneratedFacts) : Except AuthError World :=
  gfs.foldlM (loadGeneratedFactGroup st numBlocks) w0

def fromSnapshot (snap : AuthorizerSnapshot) : Except AuthError Authorizer := do
  let w := snap.world
  if w.blocks.size ≥ UInt32.size then
    throw (.decode (.invalidOrigin "too many snapshot blocks for UInt32 Origin"))
  let st ← match SymbolTable.isolated w.symbols w.publicKeys with
    | .ok s    => pure s
    | .error e => throw (.symbol e)
  validateAuthorizerItems w.authorizerBlock.scope w.authorizerBlock.facts
    w.authorizerBlock.rules w.authorizerBlock.checks w.authorizerPolicies
  let authCheckSym : RemapM Unit := do
    let _ ← w.authorizerBlock.facts.mapM (remapFact st)
    let _ ← w.authorizerBlock.rules.mapM (remapRule st)
    let _ ← w.authorizerBlock.checks.mapM (remapCheck st)
    let _ ← w.authorizerBlock.scope.mapM (remapScope st)
    let _ ← w.authorizerPolicies.mapM (remapPolicy st)
    pure ()
  if let .error e := authCheckSym.run st then
    throw (.symbol e)
  let blocks ← loadSnapshotBlocksLoop st 0 w.blocks.toList (Array.mkEmpty w.blocks.size)
  let world0 : World := {
    facts := #[]
    iterations := w.iterations
    steps := snap.elapsedSteps.getD 0
  }
  let world ← loadGeneratedFacts st w.blocks.size world0 w.generatedFacts
  let effLimits := { snap.limits with maxSteps := some (snap.limits.maxSteps.getD RunLimits.defaultMaxSteps) }
  let allRulesEmpty := w.authorizerBlock.rules.isEmpty && blocks.all (·.rules.isEmpty)
  let hasAllBaseFacts :=
    w.authorizerBlock.facts.all (fun f => world.containsTaggedFact { origins := #[.authorizer], fact := f }) &&
    (List.range blocks.size).all (fun i =>
      match blocks[i]? with
      | some b => b.facts.all (fun f => world.containsTaggedFact { origins := #[.block i], fact := f })
      | none   => true)
  let converged :=
    w.iterations > 0 || (allRulesEmpty && hasAllBaseFacts && world.facts.size ≤ effLimits.maxFacts.toNat)
  pure {
    symbols := st
    scopes := w.authorizerBlock.scope
    facts := w.authorizerBlock.facts
    rules := w.authorizerBlock.rules
    checks := w.authorizerBlock.checks
    policies := w.authorizerPolicies
    tokenBlocks := blocks
    world := world
    worldConverged := converged
    limits := effLimits
    executionTime := snap.executionTime
  }

def fromSnapshotBytes (bytes : ByteArray) (decodeLimits : DecodeLimits := {}) :
    Except AuthError Authorizer := do
  let snap ← match decodeAuthorizerSnapshot bytes decodeLimits with
    | .ok s    => pure s
    | .error e => throw (.decode e)
  fromSnapshot snap

end Authorizer

/-- One-shot convenience helper: verify `tokenBytes`, load `authorizerCode`, and evaluate authorization. -/
def authorizeWithState {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (rootPk : PublicKey) (tokenBytes : ByteArray) (authorizerCode : String)
    (params : Params := {}) (limits : RunLimits := RunLimits.specDefault)
    (ffi : Expr.FfiTable := {}) (allowSealed : Bool := true)
    (decodeLimits : DecodeLimits := {}) : Except AuthError (Authorizer × AuthDecision) := do
  let tok ← parseToken suite rootPk tokenBytes allowSealed decodeLimits
  let auth := (Authorizer.empty.withLimits limits).withFfi ffi
  let auth ← auth.addToken tok
  let auth ← auth.addCode authorizerCode params
  pure auth.evaluate

/-- One-shot convenience helper returning only the `AuthDecision`. -/
def authorize {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (rootPk : PublicKey) (tokenBytes : ByteArray) (authorizerCode : String)
    (params : Params := {}) (limits : RunLimits := RunLimits.specDefault)
    (ffi : Expr.FfiTable := {}) (allowSealed : Bool := true)
    (decodeLimits : DecodeLimits := {}) : AuthDecision :=
  match authorizeWithState suite rootPk tokenBytes authorizerCode params limits ffi allowSealed decodeLimits with
  | .ok (_, dec) => dec
  | .error e     => .deny e

/-- One-shot convenience helper with wall-clock timeout enforcement, returning updated `Authorizer` and decision. -/
def authorizeWithStateIO {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (rootPk : PublicKey) (tokenBytes : ByteArray) (authorizerCode : String)
    (params : Params := {}) (limits : RunLimits := RunLimits.specDefault)
    (ffi : Expr.FfiTable := {}) (allowSealed : Bool := true)
    (decodeLimits : DecodeLimits := {}) : IO (Except AuthError (Authorizer × AuthDecision)) := do
  let setup : Except AuthError Authorizer := do
    let tok ← parseToken suite rootPk tokenBytes allowSealed decodeLimits
    let auth := (Authorizer.empty.withLimits limits).withFfi ffi
    let auth ← auth.addToken tok
    auth.addCode authorizerCode params
  match setup with
  | .error e => return .error e
  | .ok auth => return .ok (← auth.evaluateIO)

/-- One-shot convenience helper with wall-clock timeout enforcement returning only the `AuthDecision`. -/
def authorizeIO {m : Type → Type} [Monad m] (suite : SignatureSuite m)
    (rootPk : PublicKey) (tokenBytes : ByteArray) (authorizerCode : String)
    (params : Params := {}) (limits : RunLimits := RunLimits.specDefault)
    (ffi : Expr.FfiTable := {}) (allowSealed : Bool := true)
    (decodeLimits : DecodeLimits := {}) : IO AuthDecision := do
  match ← authorizeWithStateIO suite rootPk tokenBytes authorizerCode params limits ffi allowSealed decodeLimits with
  | .ok (_, dec) => return dec
  | .error e     => return .deny e

end Biscuit
