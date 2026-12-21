import Biscuit.Datalog.Ast
import Biscuit.Format.SymbolTable
import Regex

/-! Stack-based Eclipse Biscuit v3.3 Datalog expression VM. -/

namespace Biscuit.Datalog.Expr

/-- Expression evaluation errors (strictly typed; never silently coerces). -/
inductive EvalError where
  | stackUnderflow
  | unboundVariable (id : UInt32)
  | typeMismatch (op : String)
  | integerOverflow
  | divisionByZero
  | invalidRegex (pattern : String)
  | unknownSymbol (id : UInt64)
  | unsupportedFfi (name : UInt64)
  | nonBooleanResult
  | shadowedVariable (id : UInt32)
  | invalidStack
  | tooManySteps
  | ffiError (name : UInt64) (msg : String)
  deriving Repr, BEq

/-- Variable substitution map produced while matching a rule/check body. -/
abbrev Bindings := Array (UInt32 × Term)

/-- Runtime map key with resolved UTF-8 strings. -/
inductive ValueMapKey where
  | integer (v : Int64)
  | string  (s : String)
  deriving Repr, DecidableEq, BEq

/-- Runtime stack value (strings resolved from `SymbolTable`; sets/maps kept canonical). -/
inductive Value where
  | integer (v : Int64)
  | string  (s : String)
  | date    (epochSeconds : UInt64)
  | bytes   (data : ByteArray)
  | bool    (b : Bool)
  | set     (elems : Array Value)
  | null
  | array   (elems : Array Value)
  | map     (entries : Array (ValueMapKey × Value))
  | closure (params : Array UInt32) (ops : Array Op)
  deriving BEq

/-- Runtime variable bindings (includes both body bindings and closure parameters). -/
abbrev ValueBindings := Array (UInt32 × Value)

/-- Optional host callback table for `OpUnary.ffi` and `OpBinary.ffi`. -/
structure FfiTable where
  unary  : String → Option (Value → Except String Value) := fun _ => none
  binary : String → Option (Value → Value → Except String Value) := fun _ => none

namespace FfiTable

def empty : FfiTable := {}

def registerUnary (t : FfiTable) (name : String) (fn : Value → Except String Value) : FfiTable :=
  { t with unary := fun n => if n == name then some fn else t.unary n }

def registerBinary (t : FfiTable) (name : String)
    (fn : Value → Value → Except String Value) : FfiTable :=
  { t with binary := fun n => if n == name then some fn else t.binary n }

end FfiTable

/-! ### Canonical Ordering & Construction for Runtime `Value` -/

def compareValueMapKey : ValueMapKey → ValueMapKey → Ordering
  | .integer a, .integer b => compare a.toInt b.toInt
  | .integer _, .string _  => .lt
  | .string _,  .integer _ => .gt
  | .string a,  .string b  => compare a b

instance : Ord ValueMapKey where
  compare := compareValueMapKey

def Value.tagRank : Value → Nat
  | .integer _    => 0
  | .string _     => 1
  | .date _       => 2
  | .bytes _      => 3
  | .bool _       => 4
  | .set _        => 5
  | .null         => 6
  | .array _      => 7
  | .map _        => 8
  | .closure _ _  => 9

def Value.isClosure : Value → Bool
  | .closure _ _ => true
  | _ => false

def Value.sameType : Value → Value → Bool
  | .integer _, .integer _ => true
  | .string _,  .string _  => true
  | .date _,    .date _    => true
  | .bytes _,   .bytes _   => true
  | .bool _,    .bool _    => true
  | .set _,     .set _     => true
  | .null,      .null      => true
  | .array _,   .array _   => true
  | .map _,     .map _     => true
  | _,          _          => false

mutual
  def compareValue (a b : Value) : Ordering :=
    match a, b with
    | .integer x,      .integer y      => compare x.toInt y.toInt
    | .string x,       .string y       => compare x y
    | .date x,         .date y         => compare x y
    | .bytes x,        .bytes y        => compareByteArray x y
    | .bool x,         .bool y         => compare x y
    | .set (.mk xs),   .set (.mk ys)   => compareValueList xs ys
    | .null,           .null           => .eq
    | .array (.mk xs), .array (.mk ys) => compareValueList xs ys
    | .map (.mk xs),   .map (.mk ys)   => compareValueMapList xs ys
    | x,               y               => compare x.tagRank y.tagRank
  termination_by sizeOf a

  def compareValueList : List Value → List Value → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | x :: xs, y :: ys =>
        match compareValue x y with
        | .eq => compareValueList xs ys
        | ord => ord
  termination_by l => sizeOf l

  def compareValueMapList : List (ValueMapKey × Value) → List (ValueMapKey × Value) → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | (kx, vx) :: xs, (ky, vy) :: ys =>
        match compareValueMapKey kx ky with
        | .eq =>
            match compareValue vx vy with
            | .eq => compareValueMapList xs ys
            | ord => ord
        | ord => ord
  termination_by l => sizeOf l
end

instance : Ord Value where
  compare := compareValue

def Value.mkSet (elems : Array Value) : Value :=
  .set (sortDedupBy compareValue elems)

def Value.mkMap (entries : Array (ValueMapKey × Value)) : Value :=
  let keyCmp := fun (a b : ValueMapKey × Value) => compareValueMapKey a.1 b.1
  .map (sortDedupBy keyCmp entries (replace := true))

def ValueMapKey.toValue : ValueMapKey → Value
  | .integer v => .integer v
  | .string s  => .string s

/-- Spec `typeOf` string names (`SPECIFICATIONS.md` v3.3). -/
def Value.typeName : Value → Except EvalError String
  | .integer _   => .ok "integer"
  | .string _    => .ok "string"
  | .date _      => .ok "date"
  | .bytes _     => .ok "bytes"
  | .bool _      => .ok "bool"
  | .set _       => .ok "set"
  | .null        => .ok "null"
  | .array _     => .ok "array"
  | .map _       => .ok "map"
  | .closure _ _ => .error (.typeMismatch "typeOf")

private def lookupBinding (bindings : ValueBindings) (id : UInt32) : Option Value :=
  match bindings.find? (fun p => p.1 == id) with
  | some (_, v) => some v
  | none => none

private def hasBinding (bindings : ValueBindings) (id : UInt32) : Bool :=
  bindings.any (fun p => p.1 == id)

private def resolveString (st : Format.SymbolTable) (sym : UInt64) : Except EvalError String :=
  match st.resolve? sym with
  | some s => .ok s
  | none   => .error (.unknownSymbol sym)

private def resolveMapKey (st : Format.SymbolTable) : MapKey → Except EvalError ValueMapKey
  | .integer v => .ok (.integer v)
  | .string sym => do
      let s ← resolveString st sym
      .ok (.string s)

mutual
  /-- Resolve a `Term` into a canonical runtime `Value` under `st` and `bindings`. -/
  def Value.ofTerm (st : Format.SymbolTable) (bindings : ValueBindings) :
      Term → Except EvalError Value
    | .variable id =>
        match lookupBinding bindings id with
        | some v => .ok v
        | none   => .error (.unboundVariable id)
    | .integer v => .ok (.integer v)
    | .string sym => do
        let s ← resolveString st sym
        .ok (.string s)
    | .date d => .ok (.date d)
    | .bytes bs => .ok (.bytes bs)
    | .bool b => .ok (.bool b)
    | .null => .ok .null
    | .set (.mk elems) => do
        let vs ← Value.ofTermSetList st elems
        .ok (Value.mkSet vs.toArray)
    | .array (.mk elems) => do
        let vs ← Value.ofTermConstList st elems
        .ok (.array vs.toArray)
    | .map (.mk entries) => do
        let kvs ← Value.ofTermMapList st entries
        .ok (Value.mkMap kvs.toArray)
  termination_by t => sizeOf t

  def Value.ofTermSetList (st : Format.SymbolTable) : List Term → Except EvalError (List Value)
    | [] => .ok []
    | x :: xs => do
        if x.isVariable || x.isSet then
          .error (.typeMismatch "set")
        else
          let v ← Value.ofTerm st #[] x
          let rest ← Value.ofTermSetList st xs
          .ok (v :: rest)
  termination_by l => sizeOf l

  def Value.ofTermConstList (st : Format.SymbolTable) : List Term → Except EvalError (List Value)
    | [] => .ok []
    | x :: xs => do
        if x.isVariable then
          .error (.typeMismatch "array")
        else
          let v ← Value.ofTerm st #[] x
          let rest ← Value.ofTermConstList st xs
          .ok (v :: rest)
  termination_by l => sizeOf l

  def Value.ofTermMapList (st : Format.SymbolTable) :
      List (MapKey × Term) → Except EvalError (List (ValueMapKey × Value))
    | [] => .ok []
    | (k, v) :: xs => do
        if v.isVariable then
          .error (.typeMismatch "map")
        else
          let rk ← resolveMapKey st k
          let rv ← Value.ofTerm st #[] v
          let rest ← Value.ofTermMapList st xs
          .ok ((rk, rv) :: rest)
  termination_by l => sizeOf l
end

/-- Resolve body `Bindings` (`Term`-valued) into `ValueBindings`. -/
def resolveBindings (st : Format.SymbolTable) (bindings : Bindings) :
    Except EvalError ValueBindings :=
  bindings.foldlM (init := #[]) fun acc (id, t) => do
    let v ← Value.ofTerm st #[] t
    .ok (acc.push (id, v))

/-! ### Checked Arithmetic & String Helpers -/

private def int64Min : Int := -(2 ^ 63)
private def int64Max : Int := 2 ^ 63 - 1

private def checkedInt64 (n : Int) : Except EvalError Int64 :=
  if n < int64Min || n > int64Max then
    .error .integerOverflow
  else
    .ok (Int64.ofInt n)

private def checkedAdd (a b : Int64) : Except EvalError Int64 :=
  checkedInt64 (a.toInt + b.toInt)

private def checkedSub (a b : Int64) : Except EvalError Int64 :=
  checkedInt64 (a.toInt - b.toInt)

private def checkedMul (a b : Int64) : Except EvalError Int64 :=
  checkedInt64 (a.toInt * b.toInt)

/-- Signed 64-bit truncating division (toward zero), detecting div-by-zero and `MIN / -1` overflow. -/
private def checkedDiv (a b : Int64) : Except EvalError Int64 :=
  if b == 0 then
    .error .divisionByZero
  else
    checkedInt64 (Int.tdiv a.toInt b.toInt)

/-- Exact UTF-8 substring check (valid UTF-8 bytes are self-synchronizing). -/
private def stringContains (haystack needle : String) : Bool :=
  let hb := haystack.toUTF8
  let nb := needle.toUTF8
  if nb.size == 0 then true
  else if nb.size > hb.size then false
  else search 0 (hb.size - nb.size + 1) hb nb
where
  matchAt (i j fuel : Nat) (hb nb : ByteArray) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
        if hb.get! (i + j) == nb.get! j then
          matchAt i (j + 1) fuel' hb nb
        else
          false
  search (i fuel : Nat) (hb nb : ByteArray) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        if matchAt i 0 nb.size hb nb then true
        else search (i + 1) fuel' hb nb

/-! ### Step-Counted Stack VM -/

abbrev EvalM := ExceptT EvalError (StateM UInt64)

def tickStep (maxSteps : Option UInt64) : EvalM Unit := do
  let s ← get
  let s' := s + 1
  set s'
  match maxSteps with
  | some limit =>
      if s' > limit then
        throw .tooManySteps
  | none => pure ()

mutual
  /-- Compute maximum closure nesting depth so recursion on `depth` is structurally total. -/
  def opClosureDepth : Op → Nat
    | .closure _ (.mk ops) => 1 + opsClosureDepth ops
    | _ => 0
  termination_by op => sizeOf op

  def opsClosureDepth : List Op → Nat
    | [] => 0
    | op :: rest => max (opClosureDepth op) (opsClosureDepth rest)
  termination_by l => sizeOf l
end

def evalUnary (u : OpUnary) (v : Value) (st : Format.SymbolTable) (ffi : FfiTable) :
    Except EvalError Value :=
  match u with
  | .negate =>
      match v with
      | .bool b => .ok (.bool (!b))
      | _ => .error (.typeMismatch "negate")
  | .parens =>
      if v.isClosure then .error (.typeMismatch "parens") else .ok v
  | .length =>
      match v with
      | .string s  => .ok (.integer (Int64.ofNat s.utf8ByteSize))
      | .bytes bs  => .ok (.integer (Int64.ofNat bs.size))
      | .set xs    => .ok (.integer (Int64.ofNat xs.size))
      | .array xs  => .ok (.integer (Int64.ofNat xs.size))
      | .map kvs   => .ok (.integer (Int64.ofNat kvs.size))
      | _          => .error (.typeMismatch "length")
  | .typeOf => do
      let name ← v.typeName
      .ok (.string name)
  | .ffi nameSym => do
      if v.isClosure then throw (.typeMismatch "ffi")
      let fnName ← resolveString st nameSym
      match ffi.unary fnName with
      | none => throw (.unsupportedFfi nameSym)
      | some f =>
          match f v with
          | .ok r =>
              if r.isClosure then throw (.typeMismatch "ffi") else .ok r
          | .error msg => throw (.ffiError nameSym msg)

def evalBinarySimple (b : OpBinary) (lhs rhs : Value)
    (st : Format.SymbolTable) (ffi : FfiTable) : Except EvalError Value :=
  match b with
  | .lessThan =>
      match lhs, rhs with
      | .integer x, .integer y => .ok (.bool (x < y))
      | .date x,    .date y    => .ok (.bool (x < y))
      | _,          _          => .error (.typeMismatch "lessThan")
  | .greaterThan =>
      match lhs, rhs with
      | .integer x, .integer y => .ok (.bool (x > y))
      | .date x,    .date y    => .ok (.bool (x > y))
      | _,          _          => .error (.typeMismatch "greaterThan")
  | .lessOrEqual =>
      match lhs, rhs with
      | .integer x, .integer y => .ok (.bool (x <= y))
      | .date x,    .date y    => .ok (.bool (x <= y))
      | _,          _          => .error (.typeMismatch "lessOrEqual")
  | .greaterOrEqual =>
      match lhs, rhs with
      | .integer x, .integer y => .ok (.bool (x >= y))
      | .date x,    .date y    => .ok (.bool (x >= y))
      | _,          _          => .error (.typeMismatch "greaterOrEqual")
  | .equal =>
      if lhs.sameType rhs then .ok (.bool (lhs == rhs))
      else .error (.typeMismatch "equal")
  | .notEqual =>
      if lhs.sameType rhs then .ok (.bool (lhs != rhs))
      else .error (.typeMismatch "notEqual")
  | .heterogeneousEqual =>
      if lhs.isClosure || rhs.isClosure then .error (.typeMismatch "heterogeneousEqual")
      else if lhs.sameType rhs then .ok (.bool (lhs == rhs))
      else .ok (.bool false)
  | .heterogeneousNotEqual =>
      if lhs.isClosure || rhs.isClosure then .error (.typeMismatch "heterogeneousNotEqual")
      else if lhs.sameType rhs then .ok (.bool (lhs != rhs))
      else .ok (.bool true)
  | .contains =>
      match lhs, rhs with
      | .set s1, .set s2 => .ok (.bool (s2.all fun e => s1.contains e))
      | .set s, v =>
          if v.isClosure then .error (.typeMismatch "contains")
          else .ok (.bool (s.contains v))
      | .string s1, .string s2 => .ok (.bool (stringContains s1 s2))
      | .array arr, v =>
          if v.isClosure then .error (.typeMismatch "contains")
          else .ok (.bool (arr.contains v))
      | .map entries, .integer k =>
          .ok (.bool (entries.any fun (mk, _) => mk == .integer k))
      | .map entries, .string k =>
          .ok (.bool (entries.any fun (mk, _) => mk == .string k))
      | .map _, v =>
          if v.isClosure then .error (.typeMismatch "contains")
          else .ok (.bool false)
      | _, _ => .error (.typeMismatch "contains")
  | .prefixOp =>
      match lhs, rhs with
      | .string s, .string pfx => .ok (.bool (s.startsWith pfx))
      | .array a, .array pfx =>
          .ok (.bool (pfx.size <= a.size && a.extract 0 pfx.size == pfx))
      | _, _ => .error (.typeMismatch "prefix")
  | .suffixOp =>
      match lhs, rhs with
      | .string s, .string sfx => .ok (.bool (s.endsWith sfx))
      | .array a, .array sfx =>
          .ok (.bool (sfx.size <= a.size && a.extract (a.size - sfx.size) a.size == sfx))
      | _, _ => .error (.typeMismatch "suffix")
  | .regex =>
      match lhs, rhs with
      | .string haystack, .string pattern =>
          match Regex.parse pattern with
          | .ok re    => .ok (.bool (re.test haystack))
          | .error _  => .error (.invalidRegex pattern)
      | _, _ => .error (.typeMismatch "regex")
  | .add =>
      match lhs, rhs with
      | .integer x, .integer y => .integer <$> checkedAdd x y
      | .string x,  .string y  => .ok (.string (x ++ y))
      | _,          _          => .error (.typeMismatch "add")
  | .sub =>
      match lhs, rhs with
      | .integer x, .integer y => .integer <$> checkedSub x y
      | _,          _          => .error (.typeMismatch "sub")
  | .mul =>
      match lhs, rhs with
      | .integer x, .integer y => .integer <$> checkedMul x y
      | _,          _          => .error (.typeMismatch "mul")
  | .div =>
      match lhs, rhs with
      | .integer x, .integer y => .integer <$> checkedDiv x y
      | _,          _          => .error (.typeMismatch "div")
  | .and =>
      match lhs, rhs with
      | .bool x, .bool y => .ok (.bool (x && y))
      | _,       _       => .error (.typeMismatch "and")
  | .or =>
      match lhs, rhs with
      | .bool x, .bool y => .ok (.bool (x || y))
      | _,       _       => .error (.typeMismatch "or")
  | .intersection =>
      match lhs, rhs with
      | .set a, .set b => .ok (.set (a.filter fun x => b.contains x))
      | _,      _      => .error (.typeMismatch "intersection")
  | .union =>
      match lhs, rhs with
      | .set a, .set b => .ok (Value.mkSet (a ++ b))
      | _,      _      => .error (.typeMismatch "union")
  | .bitwiseAnd =>
      match lhs, rhs with
      | .integer x, .integer y => .ok (.integer (x &&& y))
      | _,          _          => .error (.typeMismatch "bitwiseAnd")
  | .bitwiseOr =>
      match lhs, rhs with
      | .integer x, .integer y => .ok (.integer (x ||| y))
      | _,          _          => .error (.typeMismatch "bitwiseOr")
  | .bitwiseXor =>
      match lhs, rhs with
      | .integer x, .integer y => .ok (.integer (x ^^^ y))
      | _,          _          => .error (.typeMismatch "bitwiseXor")
  | .get =>
      match lhs, rhs with
      | .array elems, .integer idx =>
          if idx < 0 then .ok .null
          else
            let i := idx.toInt.toNat
            match elems[i]? with
            | some v => .ok v
            | none   => .ok .null
      | .map entries, .integer k =>
          match entries.find? (fun (mk, _) => mk == .integer k) with
          | some (_, v) => .ok v
          | none        => .ok .null
      | .map entries, .string k =>
          match entries.find? (fun (mk, _) => mk == .string k) with
          | some (_, v) => .ok v
          | none        => .ok .null
      | _, _ => .error (.typeMismatch "get")
  | .ffi nameSym => do
      if lhs.isClosure || rhs.isClosure then throw (.typeMismatch "ffi")
      let fnName ← resolveString st nameSym
      match ffi.binary fnName with
      | none => throw (.unsupportedFfi nameSym)
      | some f =>
          match f lhs rhs with
          | .ok r =>
              if r.isClosure then throw (.typeMismatch "ffi") else .ok r
          | .error msg => throw (.ffiError nameSym msg)
  | _ => .error (.typeMismatch "binary")

def bindClosureParams (bindings : ValueBindings) (params : Array UInt32)
    (args : Array Value) : Except EvalError ValueBindings := do
  if params.size != args.size then
    throw (.typeMismatch "closureArity")
  let mut acc := bindings
  for h : i in [0:params.size] do
    let p := params[i]
    if hasBinding acc p then
      throw (.shadowedVariable p)
    match args[i]? with
    | some v => acc := acc.push (p, v)
    | none   => throw (.typeMismatch "closureArity")
  return acc

def quantifierItems (isAll : Bool) : Value → EvalM (List Value)
  | .set elems   => pure elems.toList
  | .array elems => pure elems.toList
  | .map entries => pure (entries.toList.map fun (k, v) => .array #[k.toValue, v])
  | _            => throw (.typeMismatch (if isAll then "all" else "any"))

mutual
  /-- Core stack evaluator, structurally terminating on `(depth, phase, len)`. -/
  def evalOpsAux (depth : Nat) (ops : List Op) (stack : List Value)
      (bindings : ValueBindings) (st : Format.SymbolTable) (ffi : FfiTable)
      (maxSteps : Option UInt64) : EvalM (List Value) :=
    match ops with
    | [] => pure stack
    | op :: rest => do
        match op with
        | .value t =>
            let v ← match Value.ofTerm st bindings t with
              | .ok v    => pure v
              | .error e => throw e
            evalOpsAux depth rest (v :: stack) bindings st ffi maxSteps
        | .closure params bodyOps =>
            evalOpsAux depth rest (.closure params bodyOps :: stack) bindings st ffi maxSteps
        | .unary u =>
            tickStep maxSteps
            match stack with
            | v :: stack' =>
                let r ← match evalUnary u v st ffi with
                  | .ok r    => pure r
                  | .error e => throw e
                evalOpsAux depth rest (r :: stack') bindings st ffi maxSteps
            | [] => throw .stackUnderflow
        | .binary b =>
            tickStep maxSteps
            match stack with
            | rhs :: lhs :: stack' =>
                let r ← match b with
                  | .lazyAnd =>
                      match lhs, rhs with
                      | .bool false, .closure params _ =>
                          if params.isEmpty then pure (.bool false)
                          else throw (.typeMismatch "lazyAnd")
                      | .bool true, .closure params bodyOps =>
                          if !params.isEmpty then throw (.typeMismatch "lazyAnd")
                          else do
                            let v ← applyClosureAux depth params bodyOps #[] bindings st ffi maxSteps
                            match v with
                            | .bool b2 => pure (.bool b2)
                            | _        => throw (.typeMismatch "lazyAnd")
                      | _, _ => throw (.typeMismatch "lazyAnd")
                  | .lazyOr =>
                      match lhs, rhs with
                      | .bool true, .closure params _ =>
                          if params.isEmpty then pure (.bool true)
                          else throw (.typeMismatch "lazyOr")
                      | .bool false, .closure params bodyOps =>
                          if !params.isEmpty then throw (.typeMismatch "lazyOr")
                          else do
                            let v ← applyClosureAux depth params bodyOps #[] bindings st ffi maxSteps
                            match v with
                            | .bool b2 => pure (.bool b2)
                            | _        => throw (.typeMismatch "lazyOr")
                      | _, _ => throw (.typeMismatch "lazyOr")
                  | .all =>
                      match rhs with
                      | .closure params bodyOps =>
                          if params.size != 1 then throw (.typeMismatch "all")
                          else
                            let items ← quantifierItems true lhs
                            evalQuantifierLoop true depth items params bodyOps bindings st ffi maxSteps
                      | _ => throw (.typeMismatch "all")
                  | .any =>
                      match rhs with
                      | .closure params bodyOps =>
                          if params.size != 1 then throw (.typeMismatch "any")
                          else
                            let items ← quantifierItems false lhs
                            evalQuantifierLoop false depth items params bodyOps bindings st ffi maxSteps
                      | _ => throw (.typeMismatch "any")
                  | .tryOr =>
                      match lhs with
                      | .closure params bodyOps =>
                          if !params.isEmpty || rhs.isClosure then
                            throw (.typeMismatch "tryOr")
                          else
                            try
                              applyClosureAux depth params bodyOps #[] bindings st ffi maxSteps
                            catch
                              | .tooManySteps => throw .tooManySteps
                              | _             => pure rhs
                      | _ => throw (.typeMismatch "tryOr")
                  | _ =>
                      match evalBinarySimple b lhs rhs st ffi with
                      | .ok v    => pure v
                      | .error e => throw e
                evalOpsAux depth rest (r :: stack') bindings st ffi maxSteps
            | _ => throw .stackUnderflow
  termination_by (depth, 2, ops.length)

  def applyClosureAux (depth : Nat) (params : Array UInt32) (bodyOps : Array Op)
      (args : Array Value) (bindings : ValueBindings) (st : Format.SymbolTable)
      (ffi : FfiTable) (maxSteps : Option UInt64) : EvalM Value := do
    tickStep maxSteps
    let bindings' ← match bindClosureParams bindings params args with
      | .ok b    => pure b
      | .error e => throw e
    match depth with
    | 0 => throw (.typeMismatch "closureDepth")
    | depth' + 1 =>
        let finalStack ← evalOpsAux depth' bodyOps.toList [] bindings' st ffi maxSteps
        match finalStack with
        | [v] =>
            if v.isClosure then throw (.typeMismatch "closureResult")
            else pure v
        | []  => throw .stackUnderflow
        | _   => throw .invalidStack
  termination_by (depth, 0, 0)

  def evalQuantifierLoop (isAll : Bool) (depth : Nat) (items : List Value)
      (params : Array UInt32) (bodyOps : Array Op) (bindings : ValueBindings)
      (st : Format.SymbolTable) (ffi : FfiTable) (maxSteps : Option UInt64) : EvalM Value :=
    match items with
    | [] => pure (.bool isAll)
    | item :: more => do
        let res ← applyClosureAux depth params bodyOps #[item] bindings st ffi maxSteps
        match res with
        | .bool b =>
            if isAll then
              if !b then pure (.bool false)
              else evalQuantifierLoop isAll depth more params bodyOps bindings st ffi maxSteps
            else
              if b then pure (.bool true)
              else evalQuantifierLoop isAll depth more params bodyOps bindings st ffi maxSteps
        | _ => throw (.typeMismatch (if isAll then "all" else "any"))
  termination_by (depth, 1, items.length)
end

/-- Evaluate an `Expression` to its final `Value`, threading the step counter. -/
def evalWithSteps (expr : Expression) (bindings : Bindings) (st : Format.SymbolTable)
    (ffi : FfiTable := {}) (maxSteps : Option UInt64 := none) (steps : UInt64 := 0) :
    Except EvalError Value × UInt64 :=
  let depth := opsClosureDepth expr.ops.toList + 1
  let action : EvalM Value := do
    match Op.checkShadowingList (bindings.map (·.1)) expr.ops.toList with
    | .ok () => pure ()
    | .error (.shadowedVariable id) => throw (.shadowedVariable id)
    | .error _ => throw (.typeMismatch "closure")
    let valBindings ← match resolveBindings st bindings with
      | .ok b    => pure b
      | .error e => throw e
    let finalStack ← evalOpsAux depth expr.ops.toList [] valBindings st ffi maxSteps
    match finalStack with
    | [v] =>
        if v.isClosure then throw (.typeMismatch "expressionResult")
        else pure v
    | []  => throw .stackUnderflow
    | _   => throw .invalidStack
  (action.run).run steps

/-- Evaluate an `Expression` expecting a `Bool` result, threading the step counter. -/
def evalBoolWithSteps (expr : Expression) (bindings : Bindings) (st : Format.SymbolTable)
    (ffi : FfiTable := {}) (maxSteps : Option UInt64 := none) (steps : UInt64 := 0) :
    Except EvalError Bool × UInt64 :=
  match evalWithSteps expr bindings st ffi maxSteps steps with
  | (.ok (.bool b), steps') => (.ok b, steps')
  | (.ok _,         steps') => (.error .nonBooleanResult, steps')
  | (.error e,      steps') => (.error e, steps')

/-- Evaluate an `Expression` without a step cap. -/
def eval (expr : Expression) (bindings : Bindings) (st : Format.SymbolTable)
    (ffi : FfiTable := {}) : Except EvalError Value :=
  (evalWithSteps expr bindings st ffi none 0).1

/-- Evaluate a boolean `Expression` without a step cap. -/
def evalBool (expr : Expression) (bindings : Bindings) (st : Format.SymbolTable)
    (ffi : FfiTable := {}) : Except EvalError Bool :=
  (evalBoolWithSteps expr bindings st ffi none 0).1

end Biscuit.Datalog.Expr
