import Biscuit.Format.Protobuf.Token
import Biscuit.Format.Protobuf.Datalog

/-! Proto2 wire encoders and decoders for Biscuit blocks, policies, third-party exchange, and snapshots. -/

namespace Biscuit.Format.Protobuf

open Biscuit.Crypto
open Biscuit.Datalog

/-! ### `Block` & `AuthorizerPolicies` -/

def encodeBlock (b : Block) : ByteArray :=
  let out := b.symbols.foldl (init := ByteArray.empty) fun acc s => acc ++ fieldString 1 s
  let out := match b.context with | none => out | some c => out ++ fieldString 2 c
  let out := match b.version with | none => out | some v => out ++ fieldUInt32 3 v
  let out := b.facts.foldl (init := out) fun acc f => acc ++ fieldMessage 4 (encodeFact f)
  let out := b.rules.foldl (init := out) fun acc r => acc ++ fieldMessage 5 (encodeRule r)
  let out := b.checks.foldl (init := out) fun acc c => acc ++ fieldMessage 6 (encodeCheck c)
  let out := b.scope.foldl (init := out) fun acc s => acc ++ fieldMessage 7 (encodeScope s)
  b.publicKeys.foldl (init := out) fun acc pk => acc ++ fieldMessage 8 (encodePublicKey pk)

def decodeBlockSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Block :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 =>
      decodeFields buf pos endPos ({} : Block) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (s, next) ← decodeStringField buf fn wt cur endPos
            pure ({ acc with symbols := acc.symbols.push s }, next)
        | 2 => do
            let (c, next) ← decodeStringField buf fn wt cur endPos
            pure ({ acc with context := some c }, next)
        | 3 => do
            let (v, next) ← decodeUInt32Field buf fn wt cur endPos
            pure ({ acc with version := some v }, next)
        | 4 => do
            let (f, next) ← decodeSubmessage buf fn wt cur endPos (decodeFactSlice depth')
            pure ({ acc with facts := acc.facts.push f }, next)
        | 5 => do
            let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
            pure ({ acc with rules := acc.rules.push r }, next)
        | 6 => do
            let (c, next) ← decodeSubmessage buf fn wt cur endPos (decodeCheckSlice depth')
            pure ({ acc with checks := acc.checks.push c }, next)
        | 7 => do
            let (s, next) ← decodeSubmessage buf fn wt cur endPos (decodeScopeSlice depth')
            pure ({ acc with scope := acc.scope.push s }, next)
        | 8 => do
            let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
            pure ({ acc with publicKeys := acc.publicKeys.push pk }, next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)

def decodeBlock (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Block :=
  decodeTopLevel limits buf decodeBlockSlice

def encodeAuthorizerPolicies (ap : AuthorizerPolicies) : ByteArray :=
  let out := ap.symbols.foldl (init := ByteArray.empty) fun acc s => acc ++ fieldString 1 s
  let out := match ap.version with | none => out | some v => out ++ fieldUInt32 2 v
  let out := ap.facts.foldl (init := out) fun acc f => acc ++ fieldMessage 3 (encodeFact f)
  let out := ap.rules.foldl (init := out) fun acc r => acc ++ fieldMessage 4 (encodeRule r)
  let out := ap.checks.foldl (init := out) fun acc c => acc ++ fieldMessage 5 (encodeCheck c)
  ap.policies.foldl (init := out) fun acc p => acc ++ fieldMessage 6 (encodePolicy p)

def decodeAuthorizerPoliciesSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError AuthorizerPolicies :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 =>
      decodeFields buf pos endPos ({} : AuthorizerPolicies) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (s, next) ← decodeStringField buf fn wt cur endPos
            pure ({ acc with symbols := acc.symbols.push s }, next)
        | 2 => do
            let (v, next) ← decodeUInt32Field buf fn wt cur endPos
            pure ({ acc with version := some v }, next)
        | 3 => do
            let (f, next) ← decodeSubmessage buf fn wt cur endPos (decodeFactSlice depth')
            pure ({ acc with facts := acc.facts.push f }, next)
        | 4 => do
            let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
            pure ({ acc with rules := acc.rules.push r }, next)
        | 5 => do
            let (c, next) ← decodeSubmessage buf fn wt cur endPos (decodeCheckSlice depth')
            pure ({ acc with checks := acc.checks.push c }, next)
        | 6 => do
            let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePolicySlice depth')
            pure ({ acc with policies := acc.policies.push p }, next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)

def decodeAuthorizerPolicies (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError AuthorizerPolicies :=
  decodeTopLevel limits buf decodeAuthorizerPoliciesSlice

/-! ### Third-Party Block Exchange Messages -/

def encodeThirdPartyBlockRequest (req : Crypto.ThirdPartyBlockRequest) : ByteArray :=
  let out := match req.legacyPreviousKey with
    | none    => ByteArray.empty
    | some pk => fieldMessage 1 (encodePublicKey pk)
  let out := req.legacyPublicKeys.foldl (init := out) fun acc pk =>
    acc ++ fieldMessage 2 (encodePublicKey pk)
  out ++ fieldBytes 3 req.previousSignature

def decodeThirdPartyBlockRequestSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Crypto.ThirdPartyBlockRequest :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (lpk?, lpks, prevSig?) ←
        decodeFields buf pos endPos (none, #[], none) fun (lp, lps, ps) fn wt cur =>
          match fn with
          | 1 => do
              let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
              pure ((some pk, lps, ps), next)
          | 2 => do
              let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
              pure ((lp, lps.push pk, ps), next)
          | 3 => do
              let (bs, next) ← decodeBytesField buf fn wt cur endPos
              pure ((lp, lps, some bs), next)
          | _ => do
              let next ← skipField depth' buf fn wt cur endPos
              pure ((lp, lps, ps), next)
      let previousSignature ← requireField "ThirdPartyBlockRequest" "previousSignature" prevSig?
      pure { legacyPreviousKey := lpk?, legacyPublicKeys := lpks, previousSignature }

def decodeThirdPartyBlockRequest (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError Crypto.ThirdPartyBlockRequest :=
  decodeTopLevel limits buf decodeThirdPartyBlockRequestSlice

def encodeThirdPartyBlockContents (c : Crypto.ThirdPartyBlockContents) : ByteArray :=
  fieldBytes 1 c.payload ++
  fieldMessage 2 (encodeExternalSignature c.externalSignature)

def decodeThirdPartyBlockContentsSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Crypto.ThirdPartyBlockContents :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (payload?, extSig?) ←
        decodeFields buf pos endPos (none, none) fun (p, e) fn wt cur =>
          match fn with
          | 1 => do
              let (bs, next) ← decodeBytesField buf fn wt cur endPos
              pure ((some bs, e), next)
          | 2 => do
              let (es, next) ← decodeSubmessage buf fn wt cur endPos (decodeExternalSignatureSlice depth')
              pure ((p, some es), next)
          | _ => do
              let next ← skipField depth' buf fn wt cur endPos
              pure ((p, e), next)
      let payload ← requireField "ThirdPartyBlockContents" "payload" payload?
      let externalSignature ← requireField "ThirdPartyBlockContents" "externalSignature" extSig?
      pure { payload, externalSignature }

def decodeThirdPartyBlockContents (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError Crypto.ThirdPartyBlockContents :=
  decodeTopLevel limits buf decodeThirdPartyBlockContentsSlice

/-! ### Authorizer Snapshot Messages (`RunLimits`, `Origin`, `GeneratedFacts`, `SnapshotBlock`, `AuthorizerWorld`, `AuthorizerSnapshot`) -/

def encodeRunLimits (l : RunLimits) : ByteArray :=
  let base :=
    fieldVarint 1 l.maxFacts ++
    fieldVarint 2 l.maxIterations ++
    fieldVarint 3 l.maxTimeMs
  match l.maxSteps with
  | none   => base
  | some s => base ++ fieldVarint 4 s

def decodeRunLimitsSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError RunLimits := do
  let (mf?, mi?, mt?, ms?) ←
    decodeFields buf pos endPos (none, none, none, none) fun (f, i, t, s) fn wt cur =>
      match fn with
      | 1 => do
          let (v, next) ← decodeVarintField buf fn wt cur endPos
          pure ((some v, i, t, s), next)
      | 2 => do
          let (v, next) ← decodeVarintField buf fn wt cur endPos
          pure ((f, some v, t, s), next)
      | 3 => do
          let (v, next) ← decodeVarintField buf fn wt cur endPos
          pure ((f, i, some v, s), next)
      | 4 => do
          let (v, next) ← decodeVarintField buf fn wt cur endPos
          pure ((f, i, t, some v), next)
      | _ => do
          let next ← skipField depth buf fn wt cur endPos
          pure ((f, i, t, s), next)
  let maxFacts ← requireField "RunLimits" "maxFacts" mf?
  let maxIterations ← requireField "RunLimits" "maxIterations" mi?
  let maxTimeMs ← requireField "RunLimits" "maxTime" mt?
  pure { maxFacts, maxIterations, maxTimeMs, maxSteps := ms? }

def decodeRunLimits (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError RunLimits :=
  decodeTopLevel limits buf decodeRunLimitsSlice

def _root_.Biscuit.Datalog.Origin.fitsUInt32 : Origin → Bool
  | .authorizer => true
  | .block id   => id < UInt32.size

def encodeOriginChecked : Origin → Except DecodeError ByteArray
  | .authorizer => .ok (fieldMessage 1 encodeEmpty)
  | .block id   =>
      if id < UInt32.size then .ok (fieldUInt32 2 id.toUInt32)
      else .error (.invalidOrigin "block origin index exceeds UInt32 range")

def encodeOrigin : Origin → ByteArray
  | .authorizer => fieldMessage 1 encodeEmpty
  | .block id   =>
      if id < UInt32.size then fieldUInt32 2 id.toUInt32
      else fieldVarint 2 (UInt64.ofNat UInt32.size)

def decodeOriginSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Origin :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let res? ← decodeFields buf pos endPos (none : Option Origin) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let ((), next) ← decodeSubmessage buf fn wt cur endPos (decodeEmptySlice depth')
            pure (some .authorizer, next)
        | 2 => do
            let (id, next) ← decodeUInt32Field buf fn wt cur endPos
            pure (some (.block id.toNat), next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)
      requireField "Origin" "Content" res?

def decodeOrigin (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Origin :=
  decodeTopLevel limits buf decodeOriginSlice

def encodeGeneratedFacts (gf : GeneratedFacts) : ByteArray :=
  let out := gf.origins.foldl (init := ByteArray.empty) fun acc o =>
    acc ++ fieldMessage 1 (encodeOrigin o)
  gf.facts.foldl (init := out) fun acc f => acc ++ fieldMessage 2 (encodeFact f)

def decodeGeneratedFactsSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError GeneratedFacts :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 =>
      decodeFields buf pos endPos ({} : GeneratedFacts) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (o, next) ← decodeSubmessage buf fn wt cur endPos (decodeOriginSlice depth')
            pure ({ acc with origins := acc.origins.push o }, next)
        | 2 => do
            let (f, next) ← decodeSubmessage buf fn wt cur endPos (decodeFactSlice depth')
            pure ({ acc with facts := acc.facts.push f }, next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)

def decodeGeneratedFacts (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError GeneratedFacts :=
  decodeTopLevel limits buf decodeGeneratedFactsSlice

def encodeSnapshotBlock (sb : SnapshotBlock) : ByteArray :=
  let out := match sb.context with | none => ByteArray.empty | some c => fieldString 1 c
  let out := match sb.version with | none => out | some v => out ++ fieldUInt32 2 v
  let out := sb.facts.foldl (init := out) fun acc f => acc ++ fieldMessage 3 (encodeFact f)
  let out := sb.rules.foldl (init := out) fun acc r => acc ++ fieldMessage 4 (encodeRule r)
  let out := sb.checks.foldl (init := out) fun acc c => acc ++ fieldMessage 5 (encodeCheck c)
  let out := sb.scope.foldl (init := out) fun acc s => acc ++ fieldMessage 6 (encodeScope s)
  match sb.externalKey with
  | none    => out
  | some pk => out ++ fieldMessage 7 (encodePublicKey pk)

def decodeSnapshotBlockSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError SnapshotBlock :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 =>
      decodeFields buf pos endPos ({} : SnapshotBlock) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (c, next) ← decodeStringField buf fn wt cur endPos
            pure ({ acc with context := some c }, next)
        | 2 => do
            let (v, next) ← decodeUInt32Field buf fn wt cur endPos
            pure ({ acc with version := some v }, next)
        | 3 => do
            let (f, next) ← decodeSubmessage buf fn wt cur endPos (decodeFactSlice depth')
            pure ({ acc with facts := acc.facts.push f }, next)
        | 4 => do
            let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
            pure ({ acc with rules := acc.rules.push r }, next)
        | 5 => do
            let (c, next) ← decodeSubmessage buf fn wt cur endPos (decodeCheckSlice depth')
            pure ({ acc with checks := acc.checks.push c }, next)
        | 6 => do
            let (s, next) ← decodeSubmessage buf fn wt cur endPos (decodeScopeSlice depth')
            pure ({ acc with scope := acc.scope.push s }, next)
        | 7 => do
            let (pk, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
            pure ({ acc with externalKey := some pk }, next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)

def decodeSnapshotBlock (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError SnapshotBlock :=
  decodeTopLevel limits buf decodeSnapshotBlockSlice

def encodeAuthorizerWorld (w : AuthorizerWorld) : ByteArray :=
  let out := match w.version with | none => ByteArray.empty | some v => fieldUInt32 1 v
  let out := w.symbols.foldl (init := out) fun acc s => acc ++ fieldString 2 s
  let out := w.publicKeys.foldl (init := out) fun acc pk => acc ++ fieldMessage 3 (encodePublicKey pk)
  let out := w.blocks.foldl (init := out) fun acc b => acc ++ fieldMessage 4 (encodeSnapshotBlock b)
  let out := out ++ fieldMessage 5 (encodeSnapshotBlock w.authorizerBlock)
  let out := w.authorizerPolicies.foldl (init := out) fun acc p => acc ++ fieldMessage 6 (encodePolicy p)
  let out := w.generatedFacts.foldl (init := out) fun acc gf => acc ++ fieldMessage 7 (encodeGeneratedFacts gf)
  out ++ fieldVarint 8 w.iterations

def decodeAuthorizerWorldSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError AuthorizerWorld :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (ver?, syms, pks, blks, authBlk?, pols, gfs, iters?) ←
        decodeFields buf pos endPos (none, #[], #[], #[], none, #[], #[], none)
          fun (v, sy, pk, bl, ab, po, gf, it) fn wt cur =>
            match fn with
            | 1 => do
                let (v', next) ← decodeUInt32Field buf fn wt cur endPos
                pure ((some v', sy, pk, bl, ab, po, gf, it), next)
            | 2 => do
                let (s, next) ← decodeStringField buf fn wt cur endPos
                pure ((v, sy.push s, pk, bl, ab, po, gf, it), next)
            | 3 => do
                let (k, next) ← decodeSubmessage buf fn wt cur endPos (decodePublicKeySlice depth')
                pure ((v, sy, pk.push k, bl, ab, po, gf, it), next)
            | 4 => do
                let (b, next) ← decodeSubmessage buf fn wt cur endPos (decodeSnapshotBlockSlice depth')
                pure ((v, sy, pk, bl.push b, ab, po, gf, it), next)
            | 5 => do
                let (b, next) ← decodeSubmessage buf fn wt cur endPos (decodeSnapshotBlockSlice depth')
                pure ((v, sy, pk, bl, some b, po, gf, it), next)
            | 6 => do
                let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePolicySlice depth')
                pure ((v, sy, pk, bl, ab, po.push p, gf, it), next)
            | 7 => do
                let (g, next) ← decodeSubmessage buf fn wt cur endPos (decodeGeneratedFactsSlice depth')
                pure ((v, sy, pk, bl, ab, po, gf.push g, it), next)
            | 8 => do
                let (n, next) ← decodeVarintField buf fn wt cur endPos
                pure ((v, sy, pk, bl, ab, po, gf, some n), next)
            | _ => do
                let next ← skipField depth' buf fn wt cur endPos
                pure ((v, sy, pk, bl, ab, po, gf, it), next)
      let authorizerBlock ← requireField "AuthorizerWorld" "authorizerBlock" authBlk?
      let iterations ← requireField "AuthorizerWorld" "iterations" iters?
      pure {
        version := ver?, symbols := syms, publicKeys := pks, blocks := blks,
        authorizerBlock, authorizerPolicies := pols, generatedFacts := gfs, iterations
      }

def decodeAuthorizerWorld (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError AuthorizerWorld :=
  decodeTopLevel limits buf decodeAuthorizerWorldSlice

def encodeAuthorizerSnapshot (s : AuthorizerSnapshot) : ByteArray :=
  let out :=
    fieldMessage 1 (encodeRunLimits s.limits) ++
    fieldVarint 2 s.executionTime ++
    fieldMessage 3 (encodeAuthorizerWorld s.world)
  match s.elapsedSteps with
  | none   => out
  | some n => out ++ fieldVarint 4 n

def decodeAuthorizerSnapshotSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError AuthorizerSnapshot :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (lim?, execTime?, world?, steps?) ←
        decodeFields buf pos endPos (none, none, none, none) fun (l, t, w, st) fn wt cur =>
          match fn with
          | 1 => do
              let (rl, next) ← decodeSubmessage buf fn wt cur endPos (decodeRunLimitsSlice depth')
              pure ((some rl, t, w, st), next)
          | 2 => do
              let (et, next) ← decodeVarintField buf fn wt cur endPos
              pure ((l, some et, w, st), next)
          | 3 => do
              let (aw, next) ← decodeSubmessage buf fn wt cur endPos (decodeAuthorizerWorldSlice depth')
              pure ((l, t, some aw, st), next)
          | 4 => do
              let (es, next) ← decodeVarintField buf fn wt cur endPos
              pure ((l, t, w, some es), next)
          | _ => do
              let next ← skipField depth' buf fn wt cur endPos
              pure ((l, t, w, st), next)
      let limits ← requireField "AuthorizerSnapshot" "limits" lim?
      let executionTime ← requireField "AuthorizerSnapshot" "executionTime" execTime?
      let world ← requireField "AuthorizerSnapshot" "world" world?
      pure { limits, executionTime, world, elapsedSteps := steps? }

def decodeAuthorizerSnapshot (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError AuthorizerSnapshot :=
  decodeTopLevel limits buf decodeAuthorizerSnapshotSlice


end Biscuit.Format.Protobuf
