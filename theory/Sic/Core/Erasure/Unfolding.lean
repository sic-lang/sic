module

public import Sic.Core.Erasure
public import Sic.Core.Resumption.Unfolding

/-!
# Erasure of the Unfolded Resumed Nestings

This module states that the erasure of a resumed nesting commutes with its unfolding out of a map,
so that the evaluation of a resumption below a map is that of a resumed nesting out of it.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

mutual

/-- The erasure of an unfolded resumed nesting is the unfolded resumption of its erasure, when each
position resumes a state. -/
theorem ResumedNest.erase_unfold {leaf : Nat → Resumption}
    (hleaf : ∀ j, (leaf j).IsLeaf) {maps : Nat → ResumedNest} (d : Nat := 0) : (ϰ : ResumedNest) →
    (ϰ.erase leaf).unfold (fun j => (maps j).erase leaf) d = (ϰ.unfold maps d).erase leaf
  | .plain => rfl
  | .direct j => (hleaf j).unfold _ d
  | .codata ds j => congrArg (Resumption.codata · j) (ds.erase_unfold hleaf (d + 1))
  | .data cs j => congrArg (Resumption.data · j) (cs.erase_unfold hleaf (d + 1))
  | .self i j => by
    simp only [ResumedNest.erase, Resumption.unfold, ResumedNest.unfold]
    split
    · rfl
    · split <;> rfl

theorem ResumedNestCases.erase_unfold {leaf : Nat → Resumption}
    (hleaf : ∀ j, (leaf j).IsLeaf) {maps : Nat → ResumedNest} (d : Nat) : (ds : ResumedNestCases) →
    (ds.erase leaf).unfold (fun j => (maps j).erase leaf) d = (ds.unfold maps d).erase leaf
  | .nil => rfl
  | .cons _ _ ϰ ds => by
    simp only [ResumedNestCases.erase, ResumptionCases.unfold, ResumedNestCases.unfold,
      ds.erase_unfold hleaf d]
    split
    · rfl
    · rw [ϰ.erase_unfold hleaf d]

theorem ResumedNestCtors.erase_unfold {leaf : Nat → Resumption}
    (hleaf : ∀ j, (leaf j).IsLeaf) {maps : Nat → ResumedNest} (d : Nat) : (cs : ResumedNestCtors) →
    (cs.erase leaf).unfold (fun j => (maps j).erase leaf) d = (cs.unfold maps d).erase leaf
  | .nil => rfl
  | .cons _ fs cs => by
    simp only [ResumedNestCtors.erase, ResumptionCtors.unfold, ResumedNestCtors.unfold,
      fs.erase_unfold hleaf d, cs.erase_unfold hleaf d]

theorem ResumedNestFields.erase_unfold {leaf : Nat → Resumption}
    (hleaf : ∀ j, (leaf j).IsLeaf) {maps : Nat → ResumedNest} (d : Nat) : (fs : ResumedNestFields) →
    (fs.erase leaf).unfold (fun j => (maps j).erase leaf) d = (fs.unfold maps d).erase leaf
  | .nil => rfl
  | .cons _ ϰ fs => by
    simp only [ResumedNestFields.erase, ResumptionFields.unfold, ResumedNestFields.unfold,
      fs.erase_unfold hleaf d]
    split
    · rfl
    · rw [ϰ.erase_unfold hleaf d]

end

end Sic.Core
