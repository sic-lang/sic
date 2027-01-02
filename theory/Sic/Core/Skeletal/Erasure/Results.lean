module

public import Sic.Core.Skeletal.Shape.Results

/-!
# Recursive Results of the Target Language

This module defines what computes the recursive result of each field of a constructor in a branch of
a recursor of the target language of annex 19.
The definitions are those of RFC 36, with the skeletons, beside those of
`Sic/Core/Erasure/Results.lean`.
-/

@[expose] public section

namespace Sic.Core.Skeletal

open Sic.Grading

/-- `w`: the recursive result of a branch of a recursor of the target language.
The positions are counted from `0`, while the RFC counts them from `1`.
RFC: `\mathsf{syntax}_w` -/
inductive RecursiveResult where
  /-- `⊥`: the result is erased. -/
  | erased
  /-- `b`: the recursor on the recursive field `b`. -/
  | field (b : Nat)
  /-- `b.Ξ`: the corecursor of a lifting, of the shape `Ξ`, on the nested field `b`. -/
  | nested (b : Nat) (Ξ : Shape)

/-- The position of the field on which a result recurses, by the recursor on the field itself or by
the recursors on its observations, if any. -/
def RecursiveResult.fieldPosition : RecursiveResult → Option Nat
  | .field l | .nested l _ => some l
  | .erased => none

/-- The factor of a result, the multiplicity by which it multiplies the uses of the scope by the
recursion that computes it.
RFC: `\mathsf{factor}_w` -/
def RecursiveResult.factor : RecursiveResult → Multiplicity
  | .erased => .zero
  | .field _ => .one
  | .nested _ σ => σ.factor

/-- What computes the recursive result of the field at the position `b`, whose nesting has a
position. -/
def RecursiveResult.ofField (recursion : Option Name) (shape : Option Shape) (b : Nat) :
    RecursiveResult :=
  match recursion, shape with
  | some _, _ => .field b
  | none, some σ => .nested b σ
  | none, none => .erased

/-- `w̄`: the recursive results of the fields of the constructor `con` at the instance `I`, in a
block whose types are named `names`, for a recursor of the variables `v` whose results that are
motives have the ownership `χ`, at the instance of the qualities `qs` and of the grades `ps`, in the
signature `sig`. -/
def Constructor.recursiveResults {j g k' : Nat} {Δ : Scope} (sig : Signature)
    (v : Lifting.Variables) (names : List Name) (qs : List Quality) (ps : List Grade) (χ : Grade)
    (con : Constructor j g k' Δ) (I : Instance j g) : List RecursiveResult :=
  ((con.fields I).nest names).zipIdx.filterMap fun y =>
    if y.1.isPlain then none
    else some (RecursiveResult.ofField ((con.fields I).recursionAt names y.2)
      (Constructor.nestedShapes sig v .oneOne Grade.run names qs ps χ con I)[y.2]?.join y.2)

/-- The recursive results of the fields of each constructor of the block, in the order of the cases,
for a recursor of the variables `v` whose results that are motives have the ownership `χ`, at the
instance `I` of the qualities `qs` and of the grades `ps`, in the signature `sig`. -/
def TypeDeclaration.recursiveResults (decl : TypeDeclaration) (sig : Signature)
    (v : Lifting.Variables) (qs : List Quality) (ps : List Grade) (χ : Grade)
    (I : Instance decl.sorts decl.grades) : List (List RecursiveResult) :=
  decl.cases.map fun x => Constructor.recursiveResults sig v decl.names qs ps χ x.2.2 I

/-- The recursive results of the fields of each constructor of the block of the data type `D`, for a
recursor of the variables `v` whose results that are motives have the ownership `χ`, at the instance
of the qualities `qs` and of the grades `ps`, in the signature `sig`, when the entry declares them.
-/
def Entry.recursiveResults (sig : Signature) (D : Name) (qs : List Quality) (ps : List Grade)
    (v : Lifting.Variables) (χ : Grade) : Entry → Option (List (List RecursiveResult)) :=
  Entry.lookup D fun decl =>
    if hqp : Instance.AsMany decl.sorts decl.grades qs ps then
      (decl.dataTypes.find? (·.name == D)).map fun _ =>
        TypeDeclaration.recursiveResults decl sig v qs ps χ hqp.inst
    else none

/-- `results_Σ(T, κ_C, r, ς, χ)`: the recursive results `w̄̄` of the fields of each constructor of
the block of the data type `D`, in the order of the declaration, which is that of the branches of a
recursor, for a recursor of the variables `v`, which are the quality `s_C` of the sort `κ_C` of its
motives, its grade `r` and the requirement `ς` of the lifted destructors, whose results that are
motives have the ownership `χ`, at the instance of the qualities `qs` and of the grades `ps`, in the
last entry of the signature that declares the block, which the erasure of a recursor reads to tell
what computes each recursive result.
RFC: `\mathsf{results}_c` -/
def Signature.recursiveResults (sig : Signature) (D : Name) (qs : List Quality) (ps : List Grade)
    (v : Lifting.Variables) (χ : Grade) : List (List RecursiveResult) :=
  (sig.findSome? (Entry.recursiveResults sig D qs ps v χ)).getD []

end Sic.Core.Skeletal
