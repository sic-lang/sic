module

public import Sic.Core.Meaning
import Sic.Core.Meaning.StructuralEquality.Terms
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Meaning.Uniqueness.Per

/-!
# Laws of the Structural Equality

This module states the properties of the structural equality of the types of annex 21 of RFC 36.

The structural equality is symmetric because its unfolding is taken among the symmetric relations,
which `Sic/Core/Meaning/StructuralEquality.lean` explains.
Two types that it relates have the same terms, equal by the same equality, which
`Sic/Core/Meaning/StructuralEquality/Terms.lean` proves on the graph of a level.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {v₁ v₂ v₃ : Term 0 []}

/-- The symmetry of the structural equality.
RFC: `\mathsf{per}_{\mathsf{struct}}.\mathsf{symm}` -/
theorem HasStruct.symm : HasStruct sig ι v₁ v₂ → HasStruct sig ι v₂ v₁
  | .univ n h => .univ n (levelRel_struct_iff.2 (levelRel_struct_iff.1 h).symm)
  | .prop n ⟨b₁, b₂, h₁, h₂, hb⟩ => .prop n ⟨b₂, b₁, h₂, h₁, hb.symm⟩

theorem HasStruct.exists_hasEq (hd : sig.Distinct) :
    HasStruct sig ι v₁ v₂ → ∃ R, HasEq sig ι v₁ R ∧ HasEq sig ι v₂ R
  | .univ n h => by
    obtain ⟨R₁, h₁⟩ := (levelRel_struct_iff.1 h).left
    obtain ⟨R₂, h₂⟩ := (levelRel_struct_iff.1 h).symm.left
    have hR : R₁ = R₂ := funext fun t => funext fun u =>
      propext (UnivRel.struct_iff hd (levelRel_isPer_lt hd n) h₁ h₂ h t u)
    subst hR
    exact ⟨R₁, .univ n (levelRel_univ_iff.2 h₁), .univ n (levelRel_univ_iff.2 h₂)⟩
  | .prop n ⟨b₁, b₂, h₁, h₂, hb⟩ =>
    ⟨fun _ _ => b₁, .prop n b₁ h₁ fun _ _ => .rfl, .prop n b₂ h₂ fun _ _ => hb⟩

/-- Two structurally equal types have the same equality of their terms.
RFC: `\mathsf{struct}.\mathsf{eq}` -/
theorem HasStruct.eq (hd : sig.Distinct) (h : HasStruct sig ι v₁ v₂) (R : TermRel) :
    HasEq sig ι v₁ R ↔ HasEq sig ι v₂ R := by
  obtain ⟨R', h₁, h₂⟩ := h.exists_hasEq hd
  have hR : ∀ {v}, HasEq sig ι v R → HasEq sig ι v R' → R = R' := fun h h' =>
    funext fun t => funext fun u => propext (h.unique hd h' t u)
  exact ⟨fun h => hR h h₁ ▸ h₂, fun h => hR h h₂ ▸ h₁⟩

end Sic.Core
