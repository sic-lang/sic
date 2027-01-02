module

public import Sic.Core.Skeletal.Shape.Ownership
public import Sic.Core.Skeletal.Shape.Results

/-!
# Requirement of the Recursion

This module defines the requirement `r̂` of the recursion of a recursor of annex 18, which the
erasure of a recursor that keeps its term reads.
The definitions are those of RFC 36, with the skeletons, beside those of
`Sic/Core/Shape/Recursion.lean`.
-/

@[expose] public section

namespace Sic.Core.Skeletal

open Sic.Grading

/-- The pairs `q_b ◀ r_b · ς · ψ₁⁻ · … · ψ_h⁻` that the nested fields of the cases of the block give
the requirement of the recursion on the axis `ax`, for a recursor of the variables `v`, checked in
the mode `m`, whose results that are motives have the ownership `χ`, at the instance `I` of the
qualities `qs` and of the grades `ps`. -/
def TypeDeclaration.nestedPairs (decl : TypeDeclaration) (sig : Signature) (v : Lifting.Variables)
    (m : Mode) (χ : Grade) (qs : List Quality) (ps : List Grade)
    (I : Instance decl.sorts decl.grades) (ax : Grade → Multiplicity) :
    List (Multiplicity × Multiplicity) :=
  (decl.cases.map fun x =>
    ((Constructor.nestedShapes sig v m ax decl.names qs ps χ x.2.2 I).zip
      (x.2.2.params I)).flatMap fun
      | (some σ, p) => (σ.recursion (ax v.requirement)).map fun y =>
          (ax p.requirement * y, ax ((m.grade * v.recursion) * p.usage))
      | (none, _) => []).flatten

/-- `recursion_Σ;m(𝒟.{s̄'; p̄'}; s_C, r, ς, χ)`: the requirement `r̂` of the recursion of a recursor
checked in the mode `m`, of the variables `v`, the quality `s_C` of the sorts of its motives, its
grade `r` and the requirement `ς` of the lifted destructors, whose results that are motives have the
ownership `χ`, on the block at the instance `I` of the qualities `qs` and of the grades `ps`, in the
signature `sig`.
RFC: `\mathsf{recursion}_{\mathcal{D}}` -/
def TypeDeclaration.recursionRequirement (decl : TypeDeclaration) (sig : Signature)
    (v : Lifting.Variables) (m : Mode) (χ : Grade) (qs : List Quality) (ps : List Grade)
    (I : Instance decl.sorts decl.grades) : Grade :=
  Parameter.recursion (m.grade * v.recursion) (decl.recursivePositions I)
    (decl.cases.map fun x => x.2.2.params I) (TypeDeclaration.nestedPairs decl sig v m χ qs ps I)

/-- The requirement of the recursion of a recursor of the variables `v`, checked in the mode `11ᵐ`,
whose results that are motives have the ownership `χ`, on the block of the data type `D`, at the
instance of the qualities `qs` and of the grades `ps`, in the signature `sig`, when the entry
declares it. -/
def Entry.recursionRequirement (sig : Signature) (D : Name) (qs : List Quality) (ps : List Grade)
    (v : Lifting.Variables) (χ : Grade) : Entry → Option Grade :=
  Entry.lookup D fun decl =>
    if hqp : Instance.AsMany decl.sorts decl.grades qs ps then
      (decl.dataTypes.find? (·.name == D)).map fun _ =>
        TypeDeclaration.recursionRequirement decl sig v .oneOne χ qs ps hqp.inst
    else none

/-- `recursion_Σ(T, r)`: the requirement `r̂` of the recursion of a recursor of the variables `v`,
whose results that are motives have the ownership `χ`, on the block of the data type `D`, at the
instance of the qualities `qs` and of the grades `ps`, in the mode `11ᵐ`, read from the last entry
of the signature that declares the block, which the erasure of the recursor keeps at run time, and
`11ᵖ`, which states nothing more than the term, when no entry declares it.
RFC: `\mathsf{recursion}_c` -/
def Signature.recursionRequirement (sig : Signature) (D : Name) (qs : List Quality)
    (ps : List Grade) (v : Lifting.Variables) (χ : Grade) : Grade :=
  (sig.findSome? (Entry.recursionRequirement sig D qs ps v χ)).getD .linearLinear

end Sic.Core.Skeletal
