import Biscuit.Format.Protobuf.Wire

/-! Proto2 wire encoders and decoders for Biscuit Datalog AST messages. -/

namespace Biscuit.Format.Protobuf

open Biscuit.Datalog

/-! ### Datalog Messages (`Scope`, `MapKey`, `Term`, `Predicate`, `Fact`, `Op*`, `Expression`, `Rule`, `Check`, `Policy`) -/

def encodeScope : Scope → ByteArray
  | .authority      => fieldVarint 1 0
  | .previous       => fieldVarint 1 1
  | .publicKey idx  => fieldInt64 2 idx

def decodeScopeSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Scope := do
  let res? ← decodeFields buf pos endPos (none : Option Scope) fun acc fn wt cur =>
    match fn with
    | 1 => do
        let (v, next) ← decodeVarintField buf fn wt cur endPos
        match v with
        | 0 => pure (some .authority, next)
        | 1 => pure (some .previous, next)
        | _ => throw (.invalidEnumValue "Scope.ScopeType" v)
    | 2 => do
        let (pkIdx, next) ← decodeInt64Field buf fn wt cur endPos
        pure (some (.publicKey pkIdx), next)
    | _ => do
        let next ← skipField depth buf fn wt cur endPos
        pure (acc, next)
  requireField "Scope" "Content" res?

def decodeScope (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Scope :=
  decodeTopLevel limits buf decodeScopeSlice

def encodeMapKey : MapKey → ByteArray
  | .integer v  => fieldInt64 1 v
  | .string sym => fieldVarint 2 sym

def decodeMapKeySlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError MapKey := do
  let res? ← decodeFields buf pos endPos (none : Option MapKey) fun acc fn wt cur =>
    match fn with
    | 1 => do
        let (v, next) ← decodeInt64Field buf fn wt cur endPos
        pure (some (.integer v), next)
    | 2 => do
        let (s, next) ← decodeVarintField buf fn wt cur endPos
        pure (some (.string s), next)
    | _ => do
        let next ← skipField depth buf fn wt cur endPos
        pure (acc, next)
  requireField "MapKey" "Content" res?

def decodeMapKey (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError MapKey :=
  decodeTopLevel limits buf decodeMapKeySlice

mutual
  def encodeTerm : Term → ByteArray
    | .variable id => fieldUInt32 1 id
    | .integer v   => fieldInt64 2 v
    | .string s    => fieldVarint 3 s
    | .date d      => fieldVarint 4 d
    | .bytes bs    => fieldBytes 5 bs
    | .bool b      => fieldBool 6 b
    | .set elems   => fieldMessage 7 (encodeTermList 1 elems.toList)
    | .null        => fieldMessage 8 encodeEmpty
    | .array elems => fieldMessage 9 (encodeTermList 1 elems.toList)
    | .map entries => fieldMessage 10 (encodeMapEntryList entries.toList)

  def encodeTermList (fieldNum : UInt32) : List Term → ByteArray
    | []      => ByteArray.empty
    | t :: ts => fieldMessage fieldNum (encodeTerm t) ++ encodeTermList fieldNum ts

  def encodeMapEntryList : List (MapKey × Term) → ByteArray
    | []           => ByteArray.empty
    | (k, v) :: es =>
        let entry := fieldMessage 1 (encodeMapKey k) ++ fieldMessage 2 (encodeTerm v)
        fieldMessage 1 entry ++ encodeMapEntryList es
end

def decodeTermSlice : Nat → ByteArray → Nat → Nat → Except DecodeError Term
  | 0, _, _, _ => .error .depthLimitExceeded
  | depth' + 1, buf, pos, endPos => do
      let res? ← decodeFields buf pos endPos (none : Option Term) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (v, next) ← decodeUInt32Field buf fn wt cur endPos
            pure (some (.variable v), next)
        | 2 => do
            let (v, next) ← decodeInt64Field buf fn wt cur endPos
            pure (some (.integer v), next)
        | 3 => do
            let (v, next) ← decodeVarintField buf fn wt cur endPos
            pure (some (.string v), next)
        | 4 => do
            let (v, next) ← decodeVarintField buf fn wt cur endPos
            pure (some (.date v), next)
        | 5 => do
            let (bs, next) ← decodeBytesField buf fn wt cur endPos
            pure (some (.bytes bs), next)
        | 6 => do
            let (b, next) ← decodeBoolField buf fn wt cur endPos
            pure (some (.bool b), next)
        | 7 => do
            let (elems, next) ← decodeSubmessage buf fn wt cur endPos fun b s e =>
              decodeFields b s e #[] fun ts tfn twt tcur =>
                if tfn == 1 then do
                  let (t, tnext) ← decodeSubmessage b tfn twt tcur e (decodeTermSlice depth')
                  pure (ts.push t, tnext)
                else do
                  let tnext ← skipField depth' b tfn twt tcur e
                  pure (ts, tnext)
            pure (some (.set elems), next)
        | 8 => do
            let ((), next) ← decodeSubmessage buf fn wt cur endPos (decodeEmptySlice depth')
            pure (some .null, next)
        | 9 => do
            let (elems, next) ← decodeSubmessage buf fn wt cur endPos fun b s e =>
              decodeFields b s e #[] fun ts tfn twt tcur =>
                if tfn == 1 then do
                  let (t, tnext) ← decodeSubmessage b tfn twt tcur e (decodeTermSlice depth')
                  pure (ts.push t, tnext)
                else do
                  let tnext ← skipField depth' b tfn twt tcur e
                  pure (ts, tnext)
            pure (some (.array elems), next)
        | 10 => do
            let (entries, next) ← decodeSubmessage buf fn wt cur endPos fun b s e =>
              decodeFields b s e #[] fun es efn ewt ecur =>
                if efn == 1 then do
                  let (entry, enext) ← decodeSubmessage b efn ewt ecur e fun eb es' ee' => do
                    let (k?, v?) ← decodeFields eb es' ee' (none, none) fun (mk, mv) kfn kwt kcur =>
                      match kfn with
                      | 1 => do
                          let (k, knext) ← decodeSubmessage eb kfn kwt kcur ee' (decodeMapKeySlice depth')
                          pure ((some k, mv), knext)
                      | 2 => do
                          let (v, vnext) ← decodeSubmessage eb kfn kwt kcur ee' (decodeTermSlice depth')
                          pure ((mk, some v), vnext)
                      | _ => do
                          let knext ← skipField depth' eb kfn kwt kcur ee'
                          pure ((mk, mv), knext)
                    let key ← requireField "MapEntry" "key" k?
                    let val ← requireField "MapEntry" "value" v?
                    pure (key, val)
                  pure (es.push entry, enext)
                else do
                  let enext ← skipField depth' b efn ewt ecur e
                  pure (es, enext)
            pure (some (.map entries), next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)
      requireField "Term" "Content" res?

def decodeTerm (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Term :=
  decodeTopLevel limits buf decodeTermSlice

def encodePredicate (p : Predicate) : ByteArray :=
  let base := fieldVarint 1 p.name
  p.terms.foldl (init := base) fun acc t => acc ++ fieldMessage 2 (encodeTerm t)

def decodePredicateSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Predicate :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (name?, terms) ← decodeFields buf pos endPos (none, #[]) fun (n, ts) fn wt cur =>
        match fn with
        | 1 => do
            let (v, next) ← decodeVarintField buf fn wt cur endPos
            pure ((some v, ts), next)
        | 2 => do
            let (t, next) ← decodeSubmessage buf fn wt cur endPos (decodeTermSlice depth')
            pure ((n, ts.push t), next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure ((n, ts), next)
      let name ← requireField "Predicate" "name" name?
      pure { name, terms }

def decodePredicate (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Predicate :=
  decodeTopLevel limits buf decodePredicateSlice

def encodeFact (f : Fact) : ByteArray :=
  fieldMessage 1 (encodePredicate f.predicate)

def decodeFactSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Fact :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let pred? ← decodeFields buf pos endPos (none : Option Predicate) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePredicateSlice depth')
            pure (some p, next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)
      let predicate ← requireField "Fact" "predicate" pred?
      pure { predicate }

def decodeFact (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Fact :=
  decodeTopLevel limits buf decodeFactSlice

def encodeOpUnary (u : OpUnary) : ByteArray :=
  let base := fieldVarint 1 (opUnaryKindToUInt64 u)
  match u with
  | .ffi name => base ++ fieldVarint 2 name
  | _         => base

/-- Decode the shared `(kind : field 1, ffi_name : optional field 2)` wire layout of `OpUnary`/`OpBinary`. -/
def decodeKindFfiFields (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError (Option UInt64 × Option UInt64) :=
  decodeFields buf pos endPos (none, none) fun (k, f) fn wt cur =>
    match fn with
    | 1 => do
        let (v, next) ← decodeVarintField buf fn wt cur endPos
        pure ((some v, f), next)
    | 2 => do
        let (v, next) ← decodeVarintField buf fn wt cur endPos
        pure ((k, some v), next)
    | _ => do
        let next ← skipField depth buf fn wt cur endPos
        pure ((k, f), next)

def decodeOpUnaryKind (kind : UInt64) (ffi? : Option UInt64) : Except DecodeError OpUnary :=
  match kind, ffi? with
  | 0, none   => pure .negate
  | 1, none   => pure .parens
  | 2, none   => pure .length
  | 3, none   => pure .typeOf
  | 4, some n => pure (.ffi n)
  | 4, none   => throw (.invalidFfiName "OpUnary")
  | k, some _ =>
      if k ≤ 3 then throw (.invalidFfiName "OpUnary")
      else throw (.invalidEnumValue "OpUnary.Kind" k)
  | k, none   => throw (.invalidEnumValue "OpUnary.Kind" k)

def decodeOpUnarySlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError OpUnary := do
  let (kind?, ffi?) ← decodeKindFfiFields depth buf pos endPos
  let kind ← requireField "OpUnary" "kind" kind?
  decodeOpUnaryKind kind ffi?

def decodeOpUnary (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError OpUnary :=
  decodeTopLevel limits buf decodeOpUnarySlice

def encodeOpBinary (b : OpBinary) : ByteArray :=
  let base := fieldVarint 1 (opBinaryKindToUInt64 b)
  match b with
  | .ffi name => base ++ fieldVarint 2 name
  | _         => base

def decodeOpBinaryKind (kind : UInt64) (ffi? : Option UInt64) : Except DecodeError OpBinary :=
  match kind, ffi? with
  | 0, none    => pure .lessThan
  | 1, none    => pure .greaterThan
  | 2, none    => pure .lessOrEqual
  | 3, none    => pure .greaterOrEqual
  | 4, none    => pure .equal
  | 5, none    => pure .contains
  | 6, none    => pure .prefixOp
  | 7, none    => pure .suffixOp
  | 8, none    => pure .regex
  | 9, none    => pure .add
  | 10, none   => pure .sub
  | 11, none   => pure .mul
  | 12, none   => pure .div
  | 13, none   => pure .and
  | 14, none   => pure .or
  | 15, none   => pure .intersection
  | 16, none   => pure .union
  | 17, none   => pure .bitwiseAnd
  | 18, none   => pure .bitwiseOr
  | 19, none   => pure .bitwiseXor
  | 20, none   => pure .notEqual
  | 21, none   => pure .heterogeneousEqual
  | 22, none   => pure .heterogeneousNotEqual
  | 23, none   => pure .lazyAnd
  | 24, none   => pure .lazyOr
  | 25, none   => pure .all
  | 26, none   => pure .any
  | 27, none   => pure .get
  | 28, some n => pure (.ffi n)
  | 28, none   => throw (.invalidFfiName "OpBinary")
  | 29, none   => pure .tryOr
  | k, some _  =>
      if k ≤ 29 then throw (.invalidFfiName "OpBinary")
      else throw (.invalidEnumValue "OpBinary.Kind" k)
  | k, none    => throw (.invalidEnumValue "OpBinary.Kind" k)

def decodeOpBinarySlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError OpBinary := do
  let (kind?, ffi?) ← decodeKindFfiFields depth buf pos endPos
  let kind ← requireField "OpBinary" "kind" kind?
  decodeOpBinaryKind kind ffi?

def decodeOpBinary (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError OpBinary :=
  decodeTopLevel limits buf decodeOpBinarySlice

mutual
  def encodeOp : Op → ByteArray
    | .value t             => fieldMessage 1 (encodeTerm t)
    | .unary u             => fieldMessage 2 (encodeOpUnary u)
    | .binary b            => fieldMessage 3 (encodeOpBinary b)
    | .closure params ops  =>
        let pBytes := params.foldl (init := ByteArray.empty) fun acc p => acc ++ fieldUInt32 1 p
        let oBytes := encodeOpList 2 ops.toList
        fieldMessage 4 (pBytes ++ oBytes)

  def encodeOpList (fieldNum : UInt32) : List Op → ByteArray
    | []      => ByteArray.empty
    | o :: os => fieldMessage fieldNum (encodeOp o) ++ encodeOpList fieldNum os
end

def decodeOpSlice : Nat → ByteArray → Nat → Nat → Except DecodeError Op
  | 0, _, _, _ => .error .depthLimitExceeded
  | depth' + 1, buf, pos, endPos => do
      let res? ← decodeFields buf pos endPos (none : Option Op) fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (t, next) ← decodeSubmessage buf fn wt cur endPos (decodeTermSlice depth')
            pure (some (.value t), next)
        | 2 => do
            let (u, next) ← decodeSubmessage buf fn wt cur endPos (decodeOpUnarySlice depth')
            pure (some (.unary u), next)
        | 3 => do
            let (b, next) ← decodeSubmessage buf fn wt cur endPos (decodeOpBinarySlice depth')
            pure (some (.binary b), next)
        | 4 => do
            let ((params, ops), next) ← decodeSubmessage buf fn wt cur endPos fun cb cs ce =>
              decodeFields cb cs ce (#[], #[]) fun (ps, os) cfn cwt ccur =>
                match cfn with
                | 1 =>
                    match cwt with
                    | .varint => do
                        let (p, cnext) ← decodeUInt32 cb ccur
                        if cnext > ce then throw .unexpectedEof
                        pure ((ps.push p, os), cnext)
                    | .lengthDelimited => do
                        let (packed, cnext) ← decodeSubmessage cb cfn cwt ccur ce decodePackedUInt32s
                        pure ((ps ++ packed, os), cnext)
                    | _ => throw (.unexpectedWireType cfn .varint cwt)
                | 2 => do
                    let (op, cnext) ← decodeSubmessage cb cfn cwt ccur ce (decodeOpSlice depth')
                    pure ((ps, os.push op), cnext)
                | _ => do
                    let cnext ← skipField depth' cb cfn cwt ccur ce
                    pure ((ps, os), cnext)
            pure (some (.closure params ops), next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)
      requireField "Op" "Content" res?

def decodeOp (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Op :=
  decodeTopLevel limits buf decodeOpSlice

def encodeExpression (e : Expression) : ByteArray :=
  encodeOpList 1 e.ops.toList

def decodeExpressionSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Expression :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let ops ← decodeFields buf pos endPos #[] fun acc fn wt cur =>
        match fn with
        | 1 => do
            let (op, next) ← decodeSubmessage buf fn wt cur endPos (decodeOpSlice depth')
            pure (acc.push op, next)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure (acc, next)
      pure { ops }

def decodeExpression (buf : ByteArray) (limits : DecodeLimits := {}) :
    Except DecodeError Expression :=
  decodeTopLevel limits buf decodeExpressionSlice

def encodeRule (r : Rule) : ByteArray :=
  let base := fieldMessage 1 (encodePredicate r.head)
  let withBody := r.body.foldl (init := base) fun acc p => acc ++ fieldMessage 2 (encodePredicate p)
  let withExpr := r.expressions.foldl (init := withBody) fun acc e => acc ++ fieldMessage 3 (encodeExpression e)
  r.scopes.foldl (init := withExpr) fun acc s => acc ++ fieldMessage 4 (encodeScope s)

def decodeRuleSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Rule :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (head?, body, exprs, scopes) ←
        decodeFields buf pos endPos (none, #[], #[], #[]) fun (h, b, e, sc) fn wt cur =>
          match fn with
          | 1 => do
              let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePredicateSlice depth')
              pure ((some p, b, e, sc), next)
          | 2 => do
              let (p, next) ← decodeSubmessage buf fn wt cur endPos (decodePredicateSlice depth')
              pure ((h, b.push p, e, sc), next)
          | 3 => do
              let (ex, next) ← decodeSubmessage buf fn wt cur endPos (decodeExpressionSlice depth')
              pure ((h, b, e.push ex, sc), next)
          | 4 => do
              let (s, next) ← decodeSubmessage buf fn wt cur endPos (decodeScopeSlice depth')
              pure ((h, b, e, sc.push s), next)
          | _ => do
              let next ← skipField depth' buf fn wt cur endPos
              pure ((h, b, e, sc), next)
      let head ← requireField "Rule" "head" head?
      pure { head, body, expressions := exprs, scopes }

def decodeRule (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Rule :=
  decodeTopLevel limits buf decodeRuleSlice

def encodeCheck (c : Check) : ByteArray :=
  let base := c.queries.foldl (init := ByteArray.empty) fun acc q =>
    acc ++ fieldMessage 1 (encodeRule q)
  match c.kind with
  | .one => base
  | k    => base ++ fieldVarint 2 (checkKindToUInt64 k)

def decodeCheckSlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Check :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (queries, kind) ← decodeFields buf pos endPos (#[], CheckKind.one) fun (qs, k) fn wt cur =>
        match fn with
        | 1 => do
            let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
            pure ((qs.push r, k), next)
        | 2 => do
            let (v, next) ← decodeVarintField buf fn wt cur endPos
            match checkKindOfUInt64? v with
            | some k' => pure ((qs, k'), next)
            | none    => throw (.invalidEnumValue "Check.Kind" v)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure ((qs, k), next)
      pure { queries, kind }

def decodeCheck (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Check :=
  decodeTopLevel limits buf decodeCheckSlice

def encodePolicy (p : Policy) : ByteArray :=
  let base := p.queries.foldl (init := ByteArray.empty) fun acc q =>
    acc ++ fieldMessage 1 (encodeRule q)
  base ++ fieldVarint 2 (policyKindToUInt64 p.kind)

def decodePolicySlice (depth : Nat) (buf : ByteArray) (pos endPos : Nat) :
    Except DecodeError Policy :=
  match depth with
  | 0 => .error .depthLimitExceeded
  | depth' + 1 => do
      let (queries, kind?) ← decodeFields buf pos endPos (#[], none) fun (qs, k) fn wt cur =>
        match fn with
        | 1 => do
            let (r, next) ← decodeSubmessage buf fn wt cur endPos (decodeRuleSlice depth')
            pure ((qs.push r, k), next)
        | 2 => do
            let (v, next) ← decodeVarintField buf fn wt cur endPos
            match policyKindOfUInt64? v with
            | some k' => pure ((qs, some k'), next)
            | none    => throw (.invalidEnumValue "Policy.Kind" v)
        | _ => do
            let next ← skipField depth' buf fn wt cur endPos
            pure ((qs, k), next)
      let kind ← requireField "Policy" "kind" kind?
      pure { queries, kind }

def decodePolicy (buf : ByteArray) (limits : DecodeLimits := {}) : Except DecodeError Policy :=
  decodeTopLevel limits buf decodePolicySlice


end Biscuit.Format.Protobuf
