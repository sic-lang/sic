module

public import Sic.Core.Meaning
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.RunTime.Properties
import Sic.Core.Meaning.StructuralEquality.Transitivity
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Math.Nat

/-!
# Partial Equivalence Relations of the Levels

This module states that the relations of every level are partial equivalence relations, by induction
on the level, from which `Sic/Core/Meaning/Uniqueness.lean` proves that they are unique.
The structural equality of a level is transitive when the relations of the levels below it are
partial equivalence relations, and that of the types of a universe reads it.
The invariance of the levels by their values, `Sic/Core/Meaning/Levels.lean`, reads them too, and so
do the modules of the soundness and of the run time that import it.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

theorem levelRel_isPer {sig : Signature} {ι : Interpretation} (hd : sig.Distinct) (n : Nat) :
    (levelRel sig ι n).IsPer :=
  have ih : ∀ m, m < n → (levelRel sig ι m).IsPer := fun m _ => levelRel_isPer hd m
  { univ_isPer := fun h => UnivRel.isPer hd ih (levelRel_univ_iff.1 h)
    univ_unique := fun h h' =>
      UnivRel.unique hd ih (levelRel_univ_iff.1 h) _ (levelRel_univ_iff.1 h')
    prop_unique := fun h h' =>
      PropRel.unique hd ih (levelRel_prop_iff.1 h) _ (levelRel_prop_iff.1 h')
    run_unique := fun h h' =>
      RunUnivRel.congr hd ih (fun m hm => (ih m hm).run_unique) (levelRel_run_iff.1 h) _
        (levelRel_run_iff.1 h')
    struct_isPer := ⟨fun h => levelRel_struct_iff.2 (levelRel_struct_iff.1 h).symm,
      levelRel_struct_trans hd n ih⟩ }
termination_by n
decreasing_by all_goals assumption

/-- The hypothesis that the laws of the graphs of the level `n` take. -/
theorem levelRel_isPer_lt {sig : Signature} {ι : Interpretation} (hd : sig.Distinct) (n : Nat) :
    ∀ m, m < n → (levelRel sig ι m).IsPer :=
  Nat.forall_lt (levelRel_isPer hd) n

end Sic.Core
