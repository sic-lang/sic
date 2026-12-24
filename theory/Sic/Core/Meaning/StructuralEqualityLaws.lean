module

public import Sic.Core.Meaning
import Sic.Core.Meaning.StructuralEquality.Terms
import Sic.Core.Meaning.StructuralEquality.Transitivity
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Meaning.Uniqueness.Per

/-!
# Laws of the Structural Equality

This module states the properties of the structural equality of the types of annex 21 of RFC 36.

The structural equality is symmetric because its unfolding is taken among the symmetric relations,
which `Sic/Core/Meaning/StructuralEquality.lean` explains.
Two types that it relates have the same terms, equal by the same equality, which
`Sic/Core/Meaning/StructuralEquality/Terms.lean` proves on the graph of a level, and it is
transitive, which `Sic/Core/Meaning/StructuralEquality/Transitivity.lean` proves from it.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {v₁ v₂ v₃ : Term 0 []}

/-! ## Partial Equivalence Relation -/

/-- The symmetry of the structural equality.
RFC: `\mathsf{per}_{\mathsf{struct}}.\mathsf{symm}` -/
theorem HasStruct.symm : HasStruct sig ι v₁ v₂ → HasStruct sig ι v₂ v₁
  | .univ n h => .univ n (levelRel_struct_iff.2 (levelRel_struct_iff.1 h).symm)
  | .prop n ⟨b₁, b₂, h₁, h₂, hb⟩ => .prop n ⟨b₂, b₁, h₂, h₁, hb.symm⟩

/-- The transitivity of the structural equality.
RFC: `\mathsf{per}_{\mathsf{struct}}.\mathsf{trans}` -/
theorem HasStruct.trans (hd : sig.Distinct) :
    HasStruct sig ι v₁ v₂ → HasStruct sig ι v₂ v₃ → HasStruct sig ι v₁ v₃
  | .univ n h, .univ n' h' => by
    obtain ⟨_, h₁⟩ := (levelRel_struct_iff.1 h).symm.left
    obtain ⟨_, h₂⟩ := (levelRel_struct_iff.1 h').left
    cases h₁.level hd h₂
    exact .univ n (levelRel_struct_trans hd n (levelRel_isPer_lt hd n) h h')
  | .univ n h, .prop _ ⟨_, _, h₂, _⟩ => by
    obtain ⟨_, h₁⟩ := (levelRel_struct_iff.1 h).symm.left
    exact (h₁.not_prop hd (levelRel_prop_iff.1 h₂)).elim
  | .prop _ ⟨_, _, _, h₁, _⟩, .univ n h => by
    obtain ⟨_, h₂⟩ := (levelRel_struct_iff.1 h).left
    exact (h₂.not_prop hd (levelRel_prop_iff.1 h₁)).elim
  | .prop n ⟨b₁, b₂, h₁, h₂, hb⟩, .prop n' ⟨b₂', b₃, h₂', h₃, hb'⟩ => by
    cases (levelRel_prop_iff.1 h₂).level hd (levelRel_prop_iff.1 h₂')
    exact .prop n ⟨b₁, b₃, h₁, h₃,
      hb.trans (((levelRel_isPer hd n).prop_unique h₂ h₂').trans hb')⟩

/-! ## Equal Terms -/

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
