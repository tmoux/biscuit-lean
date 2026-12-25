import Biscuit.Datalog.Ast
import Biscuit.Datalog.Expr

/-! Origin-tagged Datalog fact store, scope resolution, and bounded fixed-point evaluation. -/

namespace Biscuit.Datalog

/-- A fact paired with the exact set of origins that contributed to its derivation. -/
structure TaggedFact where
  origins : Array Origin
  fact    : Fact
  deriving BEq

/-- Fixed-point evaluation failure modes (bounded by `RunLimits`). -/
inductive RunError where
  | tooManyFacts
  | tooManyIterations
  | tooManySteps
  | timeout
  | exprError (err : Expr.EvalError)
  deriving Repr, BEq

/-- Authorizer evaluation world holding base facts, derived facts, and iteration count. -/
structure World where
  facts      : Array TaggedFact := #[]
  iterations : UInt64 := 0
  steps      : UInt64 := 0
  deriving BEq

/-- Canonical sorted set of origins trusted by a rule, check, or policy query. -/
structure TrustedOrigins where
  origins : Array Origin
  deriving Repr, BEq

namespace TrustedOrigins

def contains (t : TrustedOrigins) (o : Origin) : Bool :=
  t.origins.contains o

/-- A fact is visible under `t` iff every origin in its provenance set is trusted. -/
def trusts (t : TrustedOrigins) (factOrigins : Array Origin) : Bool :=
  originsSubset factOrigins t.origins

end TrustedOrigins

/-- A rule tagged with its defining origin and enclosing block-level default scopes. -/
structure ScopedRule where
  origin      : Origin
  rule        : Rule
  blockScopes : Array Scope := #[]
  deriving BEq

/-- A check tagged with its defining origin, check index, and enclosing block-level scopes. -/
structure ScopedCheck where
  origin      : Origin
  checkIndex  : Nat
  check       : Check
  blockScopes : Array Scope := #[]
  deriving BEq

/-- Sequential policy evaluation outcome (`allow` / `deny` / default-deny `noMatch`). -/
inductive PolicyOutcome where
  | allow (policyIndex : Nat)
  | deny  (policyIndex : Nat)
  | noMatch
  deriving Repr, DecidableEq, BEq

/-- Resolve `TrustedOrigins` per Eclipse Biscuit `SPECIFICATIONS.md`:
    * `.authorizer` and `currentOrigin` are always trusted.
    * `ruleScopes` overrides `blockScopes`; if both are empty, default scope is `[.authority]`.
    * `.previous` trusts blocks `0 .. currentBlockId` and is ignored in `.authorizer`.
    * `.publicKey idx` trusts every block whose verified external key matches `pkTable[idx]`. -/
def resolveTrustedOrigins (currentOrigin : Origin)
    (ruleScopes : Array Scope) (blockScopes : Array Scope)
    (pkTable : Array Crypto.PublicKey)
    (blockExternalKeys : Array (Option Crypto.PublicKey)) : TrustedOrigins :=
  let base : Array Origin :=
    match currentOrigin with
    | .authorizer => #[.authorizer]
    | .block id   => insertOrigin (.block id) #[.authorizer]
  let effectiveScopes : Array Scope :=
    if !ruleScopes.isEmpty then ruleScopes
    else if !blockScopes.isEmpty then blockScopes
    else #[.authority]
  let resolved := effectiveScopes.foldl (init := base) fun acc sc =>
    match sc with
    | .authority => insertOrigin (.block 0) acc
    | .previous =>
        match currentOrigin with
        | .authorizer => acc
        | .block k =>
            (List.range (k + 1)).foldl (init := acc) fun a i => insertOrigin (.block i) a
    | .publicKey pkIdx =>
        if pkIdx < 0 then acc
        else
          match pkTable[pkIdx.toInt.toNat]? with
          | none => acc
          | some targetPk =>
              let rec addMatching (i : Nat) (a : Array Origin) : Array Origin :=
                if h : i < blockExternalKeys.size then
                  let a' :=
                    match blockExternalKeys[i] with
                    | some extPk => if extPk == targetPk then insertOrigin (.block i) a else a
                    | none       => a
                  addMatching (i + 1) a'
                else a
              termination_by blockExternalKeys.size - i
              addMatching 0 acc
  { origins := canonicalizeOrigins resolved }

/-! ### Unification & Instantiation -/

def lookupTermBinding (bindings : Expr.Bindings) (id : UInt32) : Option Term :=
  match bindings.find? (fun p => p.1 == id) with
  | some (_, t) => some t
  | none => none

/-- Unify a rule-body predicate against a ground fact predicate, extending `bindings`. -/
def unifyPredicate (pat ground : Predicate) (bindings : Expr.Bindings) :
    Option Expr.Bindings :=
  if pat.name != ground.name || pat.terms.size != ground.terms.size then
    none
  else
    go 0 bindings
where
  go (i : Nat) (acc : Expr.Bindings) : Option Expr.Bindings :=
    if h : i < pat.terms.size then
      let pt := pat.terms[i]
      match ground.terms[i]? with
      | none => none
      | some gt =>
          match pt with
          | .variable id =>
              match lookupTermBinding acc id with
              | some bound =>
                  if canonicalTermEq bound gt then go (i + 1) acc else none
              | none =>
                  go (i + 1) (acc.push (id, gt))
          | _ =>
              if canonicalTermEq pt gt then go (i + 1) acc else none
    else
      some acc
  termination_by pat.terms.size - i

/-- Instantiate a rule-head `Predicate` using `bindings` (producing a canonical ground `Fact`). -/
def instantiateHead (head : Predicate) (bindings : Expr.Bindings) :
    Except Expr.EvalError Fact := do
  let terms ← head.terms.mapM fun t =>
    match t with
    | .variable id =>
        match lookupTermBinding bindings id with
        | some v => .ok (canonicalizeTerm v)
        | none   => .error (.unboundVariable id)
    | _ => .ok (canonicalizeTerm t)
  .ok { predicate := { name := head.name, terms := terms } }

/-! ### Step-Counted Matching & Evaluation Helpers -/

abbrev WorldM := ExceptT RunError (StateM UInt64)

def tickWorldStep (maxSteps : Option UInt64) : WorldM Unit := do
  let s ← get
  let s' := s + 1
  set s'
  match maxSteps with
  | some limit =>
      if s' > limit then
        throw .tooManySteps
  | none => pure ()

/-- Evaluate all expressions in `exprs` in order, short-circuiting on `false`. -/
def evalRuleExpressions (exprs : List Expression) (bindings : Expr.Bindings)
    (st : Format.SymbolTable) (ffi : Expr.FfiTable) (maxSteps : Option UInt64) :
    WorldM Bool :=
  match exprs with
  | [] => pure true
  | e :: rest => do
      let steps ← get
      let (res, steps') := Expr.evalBoolWithSteps e bindings st ffi maxSteps steps
      set steps'
      match res with
      | .ok true  => evalRuleExpressions rest bindings st ffi maxSteps
      | .ok false => pure false
      | .error .tooManySteps => throw .tooManySteps
      | .error err => throw (.exprError err)

/-- Precompute candidate facts for each body predicate under `trusted`. -/
def computeCandidates (facts : Array TaggedFact) (body : Array Predicate)
    (trusted : TrustedOrigins) : List (Predicate × List TaggedFact) :=
  body.toList.map fun pred =>
    let cands := facts.toList.filter fun tf =>
      tf.fact.predicate.name == pred.name &&
      tf.fact.predicate.terms.size == pred.terms.size &&
      trusted.trusts tf.origins
    (pred, cands)

/-- Control signal for short-circuiting body-match folding. -/
inductive MatchControl (α : Type) where
  | cont (state : α)
  | stop (state : α)

/-- Fold `onMatch` over every body-predicate substitution (depth-first, step-counted). -/
def foldBodyMatches {α : Type}
    (cands : List (Predicate × List TaggedFact))
    (bindings : Expr.Bindings) (premiseOrigins : Array Origin)
    (maxSteps : Option UInt64) (acc : α)
    (onMatch : Expr.Bindings → Array Origin → α → WorldM (MatchControl α)) :
    WorldM (MatchControl α) :=
  match cands with
  | [] => onMatch bindings premiseOrigins acc
  | (pred, predCands) :: rest =>
      let rec tryCands (cs : List TaggedFact) (cur : α) : WorldM (MatchControl α) :=
        match cs with
        | [] => pure (.cont cur)
        | tf :: more => do
            tickWorldStep maxSteps
            match unifyPredicate pred tf.fact.predicate bindings with
            | none => tryCands more cur
            | some bindings' =>
                let origins' := unionOrigins premiseOrigins tf.origins
                match ← foldBodyMatches rest bindings' origins' maxSteps cur onMatch with
                | .stop final => pure (.stop final)
                | .cont next  => tryCands more next
      tryCands predCands acc

/-! ### Wall-Clock Deadline-Enforced `IO` Evaluation Helpers -/

abbrev WorldIOM := ExceptT RunError (StateT UInt64 IO)

def checkDeadlineIO (deadlineNs : Nat) : WorldIOM Unit := do
  if (← IO.monoNanosNow) ≥ deadlineNs then
    throw .timeout

def tickWorldStepIO (maxSteps : Option UInt64) (deadlineNs : Nat) : WorldIOM Unit := do
  checkDeadlineIO deadlineNs
  let s ← get
  let s' := s + 1
  set s'
  match maxSteps with
  | some limit =>
      if s' > limit then
        throw .tooManySteps
  | none => pure ()

/-- Evaluate all expressions in `exprs` in order with wall-clock deadline checks, short-circuiting on `false`. -/
def evalRuleExpressionsIO (exprs : List Expression) (bindings : Expr.Bindings)
    (st : Format.SymbolTable) (ffi : Expr.FfiTable) (maxSteps : Option UInt64)
    (deadlineNs : Nat) : WorldIOM Bool := do
  checkDeadlineIO deadlineNs
  match exprs with
  | [] => pure true
  | e :: rest => do
      let steps ← get
      let (res, steps') := Expr.evalBoolWithSteps e bindings st ffi maxSteps steps
      set steps'
      match res with
      | .ok true  => evalRuleExpressionsIO rest bindings st ffi maxSteps deadlineNs
      | .ok false => pure false
      | .error .tooManySteps => throw .tooManySteps
      | .error err => throw (.exprError err)

/-- Fold `onMatch` over every body-predicate substitution (depth-first, step-counted, deadline-enforced). -/
def foldBodyMatchesIO {α : Type}
    (cands : List (Predicate × List TaggedFact))
    (bindings : Expr.Bindings) (premiseOrigins : Array Origin)
    (maxSteps : Option UInt64) (deadlineNs : Nat) (acc : α)
    (onMatch : Expr.Bindings → Array Origin → α → WorldIOM (MatchControl α)) :
    WorldIOM (MatchControl α) :=
  match cands with
  | [] => onMatch bindings premiseOrigins acc
  | (pred, predCands) :: rest =>
      let rec tryCands (cs : List TaggedFact) (cur : α) : WorldIOM (MatchControl α) :=
        match cs with
        | [] => pure (.cont cur)
        | tf :: more => do
            tickWorldStepIO maxSteps deadlineNs
            match unifyPredicate pred tf.fact.predicate bindings with
            | none => tryCands more cur
            | some bindings' =>
                let origins' := unionOrigins premiseOrigins tf.origins
                match ← foldBodyMatchesIO rest bindings' origins' maxSteps deadlineNs cur onMatch with
                | .stop final => pure (.stop final)
                | .cont next  => tryCands more next
      tryCands predCands acc

/-! ### `World` Operations -/

namespace World

def empty : World := {}

def canonicalizeTaggedFact (tf : TaggedFact) : TaggedFact :=
  { origins := canonicalizeOrigins tf.origins, fact := canonicalizeFact tf.fact }

def containsTaggedFact (w : World) (tf : TaggedFact) : Bool :=
  let c := canonicalizeTaggedFact tf
  w.facts.contains c

/-- Insert a tagged fact if that exact `(origins, fact)` pair is not already present. -/
def addTaggedFact (w : World) (tf : TaggedFact) : World :=
  let c := canonicalizeTaggedFact tf
  if w.facts.contains c then w
  else { w with facts := w.facts.push c }

/-- Insert a base fact tagged with a single origin `{origin}`. -/
def addFact (w : World) (origin : Origin) (fact : Fact) : World :=
  w.addTaggedFact { origins := #[origin], fact := fact }

/-- Insert multiple base facts under `origin`. -/
def addFacts (w : World) (origin : Origin) (facts : Array Fact) : World :=
  facts.foldl (init := w) fun acc f => acc.addFact origin f

/-- Run a single rule once over `w.facts`, appending newly derived tagged facts to `pending`. -/
def runSingleRule (w : World) (sr : ScopedRule) (trusted : TrustedOrigins)
    (st : Format.SymbolTable) (limits : RunLimits) (ffi : Expr.FfiTable)
    (pending : Array TaggedFact) : WorldM (Array TaggedFact) := do
  let cands := computeCandidates w.facts sr.rule.body trusted
  let res ← foldBodyMatches cands #[] #[] limits.maxSteps pending fun bindings origins acc => do
    let ok ← evalRuleExpressions sr.rule.expressions.toList bindings st ffi limits.maxSteps
    if !ok then
      pure (.cont acc)
    else
      let headFact ← match instantiateHead sr.rule.head bindings with
        | .ok f    => pure f
        | .error e => throw (.exprError e)
      let tf : TaggedFact := {
        origins := insertOrigin sr.origin origins
        fact    := headFact
      }
      if w.facts.contains tf || acc.contains tf then
        pure (.cont acc)
      else if w.facts.size + acc.size >= limits.maxFacts.toNat then
        throw .tooManyFacts
      else
        pure (.cont (acc.push tf))
  match res with
  | .cont final | .stop final => pure final

/-- Fixed-point rule closure bounded by `limits` (`maxFacts`, `maxIterations`, `maxSteps`). -/
def runRules (w : World) (rules : Array ScopedRule) (st : Format.SymbolTable)
    (blockExternalKeys : Array (Option Crypto.PublicKey) := #[])
    (limits : RunLimits := {}) (ffi : Expr.FfiTable := {}) : Except RunError World := do
  if w.facts.size > limits.maxFacts.toNat then
    throw .tooManyFacts
  if rules.isEmpty then
    return w
  let resolvedRules := rules.map fun sr =>
    (sr, resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st.publicKeys blockExternalKeys)
  let rec iterate (fuel : Nat) (cur : World) : Except RunError World :=
    match fuel with
    | 0 => .error .tooManyIterations
    | fuel' + 1 =>
        let stepAction : WorldM (Array TaggedFact) :=
          resolvedRules.foldlM (init := #[]) fun pending (sr, trusted) =>
            runSingleRule cur sr trusted st limits ffi pending
        match (stepAction.run).run cur.steps with
        | (.error err, _) => .error err
        | (.ok newFacts, steps') =>
            let next : World := {
              facts      := cur.facts ++ newFacts
              iterations := cur.iterations + 1
              steps      := steps'
            }
            if newFacts.isEmpty then
              .ok next
            else
              iterate fuel' next
  let remaining :=
    if w.iterations >= limits.maxIterations then 0
    else (limits.maxIterations - w.iterations).toNat
  iterate remaining w

/-- Existential query match (stops at the first substitution passing all expressions). -/
def matchQueryOne (w : World) (q : Rule) (trusted : TrustedOrigins)
    (st : Format.SymbolTable) (limits : RunLimits) (ffi : Expr.FfiTable) : WorldM Bool := do
  let cands := computeCandidates w.facts q.body trusted
  let res ← foldBodyMatches cands #[] #[] limits.maxSteps false fun bindings _ _ => do
    let ok ← evalRuleExpressions q.expressions.toList bindings st ffi limits.maxSteps
    if ok then pure (.stop true) else pure (.cont false)
  match res with
  | .stop b | .cont b => pure b

/-- Universal query match (`check all`): requires ≥ 1 body match AND every body match passes all expressions. -/
def matchQueryAll (w : World) (q : Rule) (trusted : TrustedOrigins)
    (st : Format.SymbolTable) (limits : RunLimits) (ffi : Expr.FfiTable) : WorldM Bool := do
  let cands := computeCandidates w.facts q.body trusted
  -- State: `(sawBodyMatch, allPassed)`
  let res ← foldBodyMatches cands #[] #[] limits.maxSteps (false, true) fun bindings _ _ => do
    let ok ← evalRuleExpressions q.expressions.toList bindings st ffi limits.maxSteps
    if ok then pure (.cont (true, true))
    else pure (.stop (true, false))
  match res with
  | .stop (saw, ok) | .cont (saw, ok) => pure (saw && ok)

/-- Test whether any query in `qs` satisfies `matcher` under resolved scopes. -/
def matchAnyQuery (origin : Origin) (blockScopes : Array Scope)
    (pkTable : Array Crypto.PublicKey) (blockExternalKeys : Array (Option Crypto.PublicKey))
    (matcher : Rule → TrustedOrigins → WorldM Bool) : List Rule → WorldM Bool
  | [] => pure false
  | q :: rest => do
      let trusted := resolveTrustedOrigins origin q.scopes blockScopes pkTable blockExternalKeys
      if ← matcher q trusted then pure true
      else matchAnyQuery origin blockScopes pkTable blockExternalKeys matcher rest

/-- Evaluate a single `ScopedCheck` (`one`, `all`, `reject`) with OR-ed queries. -/
def evalCheck (w : World) (sc : ScopedCheck) (st : Format.SymbolTable)
    (blockExternalKeys : Array (Option Crypto.PublicKey) := #[])
    (limits : RunLimits := {}) (ffi : Expr.FfiTable := {}) :
    Except RunError (World × Bool) :=
  let run (m : Rule → TrustedOrigins → WorldM Bool) : WorldM Bool :=
    matchAnyQuery sc.origin sc.blockScopes st.publicKeys blockExternalKeys m sc.check.queries.toList
  let action : WorldM Bool :=
    match sc.check.kind with
    | .one    => run (fun q t => matchQueryOne w q t st limits ffi)
    | .all    => run (fun q t => matchQueryAll w q t st limits ffi)
    | .reject => Bool.not <$> run (fun q t => matchQueryOne w q t st limits ffi)
  match (action.run).run w.steps with
  | (.error err, _) => .error err
  | (.ok passed, steps') => .ok ({ w with steps := steps' }, passed)

/-- Evaluate all checks, collecting every failed `(origin, checkIndex)` pair. -/
def evalChecks (w : World) (checks : Array ScopedCheck) (st : Format.SymbolTable)
    (blockExternalKeys : Array (Option Crypto.PublicKey) := #[])
    (limits : RunLimits := {}) (ffi : Expr.FfiTable := {}) :
    Except RunError (World × Array (Origin × Nat)) :=
  checks.foldlM (init := (w, #[])) fun (curW, failed) sc => do
    let (nextW, passed) ← curW.evalCheck sc st blockExternalKeys limits ffi
    let failed' := if passed then failed else failed.push (sc.origin, sc.checkIndex)
    .ok (nextW, failed')

/-- Evaluate `Policy` list sequentially (`allow` / `deny`, first match wins; default `noMatch`). -/
def evalPolicies (w : World) (policies : Array Policy) (st : Format.SymbolTable)
    (authorizerScopes : Array Scope := #[])
    (blockExternalKeys : Array (Option Crypto.PublicKey) := #[])
    (limits : RunLimits := {}) (ffi : Expr.FfiTable := {}) :
    Except RunError (World × PolicyOutcome) :=
  let action : WorldM PolicyOutcome := do
    let rec loop (idx : Nat) : List Policy → WorldM PolicyOutcome
      | [] => pure .noMatch
      | pol :: rest => do
          let matched ← matchAnyQuery .authorizer authorizerScopes st.publicKeys blockExternalKeys
            (fun q t => matchQueryOne w q t st limits ffi) pol.queries.toList
          if matched then
            match pol.kind with
            | .allow => pure (.allow idx)
            | .deny  => pure (.deny idx)
          else
            loop (idx + 1) rest
    loop 0 policies.toList
  match (action.run).run w.steps with
  | (.error err, _) => .error err
  | (.ok outcome, steps') => .ok ({ w with steps := steps' }, outcome)

/-- Execute a query rule over `w`, returning all distinct matched head `Fact`s. -/
def query (w : World) (q : Rule) (st : Format.SymbolTable)
    (origin : Origin := .authorizer) (blockScopes : Array Scope := #[])
    (blockExternalKeys : Array (Option Crypto.PublicKey) := #[])
    (limits : RunLimits := {}) (ffi : Expr.FfiTable := {}) :
    Except RunError (World × Array Fact) :=
  let trusted := resolveTrustedOrigins origin q.scopes blockScopes st.publicKeys blockExternalKeys
  let action : WorldM (Array Fact) := do
    let cands := computeCandidates w.facts q.body trusted
    let res ← foldBodyMatches cands #[] #[] limits.maxSteps #[] fun bindings _ acc => do
      let ok ← evalRuleExpressions q.expressions.toList bindings st ffi limits.maxSteps
      if !ok then
        pure (.cont acc)
      else
        let headFact ← match instantiateHead q.head bindings with
          | .ok f    => pure f
          | .error e => throw (.exprError e)
        let acc' := if acc.contains headFact then acc else acc.push headFact
        pure (.cont acc')
    match res with
    | .cont out | .stop out => pure out
  match (action.run).run w.steps with
  | (.error err, _) => .error err
  | (.ok facts, steps') => .ok ({ w with steps := steps' }, facts)

/-! ### Wall-Clock Deadline-Enforced `IO` World Operations -/

/-- Run a single rule once over `w.facts` with wall-clock deadline enforcement. -/
def runSingleRuleIO (w : World) (sr : ScopedRule) (trusted : TrustedOrigins)
    (st : Format.SymbolTable) (limits : RunLimits) (ffi : Expr.FfiTable)
    (deadlineNs : Nat) (pending : Array TaggedFact) : WorldIOM (Array TaggedFact) := do
  checkDeadlineIO deadlineNs
  let cands := computeCandidates w.facts sr.rule.body trusted
  let res ← foldBodyMatchesIO cands #[] #[] limits.maxSteps deadlineNs pending fun bindings origins acc => do
    let ok ← evalRuleExpressionsIO sr.rule.expressions.toList bindings st ffi limits.maxSteps deadlineNs
    if !ok then
      pure (.cont acc)
    else
      let headFact ← match instantiateHead sr.rule.head bindings with
        | .ok f    => pure f
        | .error e => throw (.exprError e)
      let tf : TaggedFact := {
        origins := insertOrigin sr.origin origins
        fact    := headFact
      }
      if w.facts.contains tf || acc.contains tf then
        pure (.cont acc)
      else if w.facts.size + acc.size >= limits.maxFacts.toNat then
        throw .tooManyFacts
      else
        pure (.cont (acc.push tf))
  match res with
  | .cont final | .stop final => pure final

/-- Fixed-point rule closure bounded by `limits` (`maxFacts`, `maxIterations`, `maxSteps`) and wall-clock `deadlineNs`. -/
def runRulesIO (w : World) (rules : Array ScopedRule) (st : Format.SymbolTable)
    (blockExternalKeys : Array (Option Crypto.PublicKey) := #[])
    (limits : RunLimits := {}) (ffi : Expr.FfiTable := {})
    (deadlineNs : Nat) : IO (Except RunError World) := do
  if (← IO.monoNanosNow) ≥ deadlineNs then
    return .error .timeout
  if w.facts.size > limits.maxFacts.toNat then
    return .error .tooManyFacts
  if rules.isEmpty then
    return .ok w
  let resolvedRules := rules.map fun sr =>
    (sr, resolveTrustedOrigins sr.origin sr.rule.scopes sr.blockScopes st.publicKeys blockExternalKeys)
  let rec iterate (fuel : Nat) (cur : World) : IO (Except RunError World) := do
    if (← IO.monoNanosNow) ≥ deadlineNs then
      return .error .timeout
    match fuel with
    | 0 => return .error .tooManyIterations
    | fuel' + 1 =>
        let stepAction : WorldIOM (Array TaggedFact) :=
          resolvedRules.foldlM (init := #[]) fun pending (sr, trusted) =>
            runSingleRuleIO cur sr trusted st limits ffi deadlineNs pending
        match ← (stepAction.run).run cur.steps with
        | (.error err, _) => return .error err
        | (.ok newFacts, steps') =>
            let next : World := {
              facts      := cur.facts ++ newFacts
              iterations := cur.iterations + 1
              steps      := steps'
            }
            if newFacts.isEmpty then
              return .ok next
            else
              iterate fuel' next
  let remaining :=
    if w.iterations >= limits.maxIterations then 0
    else (limits.maxIterations - w.iterations).toNat
  iterate remaining w

/-- Existential query match with wall-clock deadline enforcement. -/
def matchQueryOneIO (w : World) (q : Rule) (trusted : TrustedOrigins)
    (st : Format.SymbolTable) (limits : RunLimits) (ffi : Expr.FfiTable)
    (deadlineNs : Nat) : WorldIOM Bool := do
  checkDeadlineIO deadlineNs
  let cands := computeCandidates w.facts q.body trusted
  let res ← foldBodyMatchesIO cands #[] #[] limits.maxSteps deadlineNs false fun bindings _ _ => do
    let ok ← evalRuleExpressionsIO q.expressions.toList bindings st ffi limits.maxSteps deadlineNs
    if ok then pure (.stop true) else pure (.cont false)
  match res with
  | .stop b | .cont b => pure b

/-- Universal query match (`check all`) with wall-clock deadline enforcement. -/
def matchQueryAllIO (w : World) (q : Rule) (trusted : TrustedOrigins)
    (st : Format.SymbolTable) (limits : RunLimits) (ffi : Expr.FfiTable)
    (deadlineNs : Nat) : WorldIOM Bool := do
  checkDeadlineIO deadlineNs
  let cands := computeCandidates w.facts q.body trusted
  -- State: `(sawBodyMatch, allPassed)`
  let res ← foldBodyMatchesIO cands #[] #[] limits.maxSteps deadlineNs (false, true) fun bindings _ _ => do
    let ok ← evalRuleExpressionsIO q.expressions.toList bindings st ffi limits.maxSteps deadlineNs
    if ok then pure (.cont (true, true))
    else pure (.stop (true, false))
  match res with
  | .stop (saw, ok) | .cont (saw, ok) => pure (saw && ok)

/-- Test whether any query in `qs` satisfies `matcher` under resolved scopes (`WorldIOM`). -/
def matchAnyQueryIO (origin : Origin) (blockScopes : Array Scope)
    (pkTable : Array Crypto.PublicKey) (blockExternalKeys : Array (Option Crypto.PublicKey))
    (matcher : Rule → TrustedOrigins → WorldIOM Bool) : List Rule → WorldIOM Bool
  | [] => pure false
  | q :: rest => do
      let trusted := resolveTrustedOrigins origin q.scopes blockScopes pkTable blockExternalKeys
      if ← matcher q trusted then pure true
      else matchAnyQueryIO origin blockScopes pkTable blockExternalKeys matcher rest

/-- Evaluate a single `ScopedCheck` (`one`, `all`, `reject`) with wall-clock deadline enforcement. -/
def evalCheckIO (w : World) (sc : ScopedCheck) (st : Format.SymbolTable)
    (blockExternalKeys : Array (Option Crypto.PublicKey) := #[])
    (limits : RunLimits := {}) (ffi : Expr.FfiTable := {})
    (deadlineNs : Nat) : IO (Except RunError (World × Bool)) := do
  let run (m : Rule → TrustedOrigins → WorldIOM Bool) : WorldIOM Bool :=
    matchAnyQueryIO sc.origin sc.blockScopes st.publicKeys blockExternalKeys m sc.check.queries.toList
  let action : WorldIOM Bool := do
    checkDeadlineIO deadlineNs
    match sc.check.kind with
    | .one    => run (fun q t => matchQueryOneIO w q t st limits ffi deadlineNs)
    | .all    => run (fun q t => matchQueryAllIO w q t st limits ffi deadlineNs)
    | .reject => Bool.not <$> run (fun q t => matchQueryOneIO w q t st limits ffi deadlineNs)
  match ← (action.run).run w.steps with
  | (.error err, _) => return .error err
  | (.ok passed, steps') => return .ok ({ w with steps := steps' }, passed)

/-- Evaluate all checks with wall-clock deadline enforcement, collecting every failed `(origin, checkIndex)` pair. -/
def evalChecksIO (w : World) (checks : Array ScopedCheck) (st : Format.SymbolTable)
    (blockExternalKeys : Array (Option Crypto.PublicKey) := #[])
    (limits : RunLimits := {}) (ffi : Expr.FfiTable := {})
    (deadlineNs : Nat) : IO (Except RunError (World × Array (Origin × Nat))) :=
  ExceptT.run do
    checks.foldlM (init := (w, #[])) fun (curW, failed) sc => do
      let (nextW, passed) ← ExceptT.mk (curW.evalCheckIO sc st blockExternalKeys limits ffi deadlineNs)
      let failed' := if passed then failed else failed.push (sc.origin, sc.checkIndex)
      pure (nextW, failed')

/-- Evaluate `Policy` list sequentially with wall-clock deadline enforcement. -/
def evalPoliciesIO (w : World) (policies : Array Policy) (st : Format.SymbolTable)
    (authorizerScopes : Array Scope := #[])
    (blockExternalKeys : Array (Option Crypto.PublicKey) := #[])
    (limits : RunLimits := {}) (ffi : Expr.FfiTable := {})
    (deadlineNs : Nat) : IO (Except RunError (World × PolicyOutcome)) := do
  let action : WorldIOM PolicyOutcome := do
    checkDeadlineIO deadlineNs
    let rec loop (idx : Nat) : List Policy → WorldIOM PolicyOutcome
      | [] => pure .noMatch
      | pol :: rest => do
          let matched ← matchAnyQueryIO .authorizer authorizerScopes st.publicKeys blockExternalKeys
            (fun q t => matchQueryOneIO w q t st limits ffi deadlineNs) pol.queries.toList
          if matched then
            match pol.kind with
            | .allow => pure (.allow idx)
            | .deny  => pure (.deny idx)
          else
            loop (idx + 1) rest
    loop 0 policies.toList
  match ← (action.run).run w.steps with
  | (.error err, _) => return .error err
  | (.ok outcome, steps') => return .ok ({ w with steps := steps' }, outcome)

/-- Execute a query rule over `w` with wall-clock deadline enforcement, returning all distinct matched head `Fact`s. -/
def queryIO (w : World) (q : Rule) (st : Format.SymbolTable)
    (origin : Origin := .authorizer) (blockScopes : Array Scope := #[])
    (blockExternalKeys : Array (Option Crypto.PublicKey) := #[])
    (limits : RunLimits := {}) (ffi : Expr.FfiTable := {})
    (deadlineNs : Nat) : IO (Except RunError (World × Array Fact)) := do
  let trusted := resolveTrustedOrigins origin q.scopes blockScopes st.publicKeys blockExternalKeys
  let action : WorldIOM (Array Fact) := do
    checkDeadlineIO deadlineNs
    let cands := computeCandidates w.facts q.body trusted
    let res ← foldBodyMatchesIO cands #[] #[] limits.maxSteps deadlineNs #[] fun bindings _ acc => do
      let ok ← evalRuleExpressionsIO q.expressions.toList bindings st ffi limits.maxSteps deadlineNs
      if !ok then
        pure (.cont acc)
      else
        let headFact ← match instantiateHead q.head bindings with
          | .ok f    => pure f
          | .error e => throw (.exprError e)
        let acc' := if acc.contains headFact then acc else acc.push headFact
        pure (.cont acc')
    match res with
    | .cont out | .stop out => pure out
  match ← (action.run).run w.steps with
  | (.error err, _) => return .error err
  | (.ok facts, steps') => return .ok ({ w with steps := steps' }, facts)

end World

end Biscuit.Datalog
