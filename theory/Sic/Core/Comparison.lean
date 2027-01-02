module

public import Sic.Core.Lifting.Extension
public import Sic.Core.SameRun
public import Sic.Core.Usage
public import Sic.Grading.GradeSet
import Sic.Core.SameRun.Erasure
import Sic.Core.SameRun.Programs

/-!
# Comparison of the Recursors whose Term Is Erased

This module proves that a program runs the same whether the recursors whose term is erased run on
the term of the skeleton of their type or on `↯`, with the only case of their type: each run of one
is a run of the other, with the same value and the same cells read, up to the addresses.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- A program runs the same with the skeletons and with the only cases: a closed term that the usage
types in the mode `11ᵐ`, in a signature that the usage types, has the same runs when its recursors
whose term is erased run on the term of the skeleton of their type and when they run on `↯`, by the
only case of their type. -/
theorem skeleton_iff_unfolding {sig : Signature} {k : Nat} {t : Term k []}
    {γ : GradeVector ([] : Scope).length} (hd : sig.Distinct) (_ : sig.LiftsInOrder)
    (hu : UsageSig sig) (hut : Usage sig γ .oneOne t) :
    (∀ a H R, Skeletal.Eval (Skeletal.Signature.compile sig Mode.oneOne.erased) .one [] []
        (Skeletal.Term.erase sig Mode.oneOne.erased Scope.FirstOrder.nil t) a H R →
      ∃ a' H' R' β, Eval (sig.compile Mode.oneOne.erased) .one [] []
        (t.erase sig Mode.oneOne.erased Scope.FirstOrder.nil) a' H' R' ∧
          SameRun sig β a H R a' H' R') ∧
    (∀ a' H' R', Eval (sig.compile Mode.oneOne.erased) .one [] []
        (t.erase sig Mode.oneOne.erased Scope.FirstOrder.nil) a' H' R' →
      ∃ a H R β, Skeletal.Eval (Skeletal.Signature.compile sig Mode.oneOne.erased) .one [] []
        (Skeletal.Term.erase sig Mode.oneOne.erased Scope.FirstOrder.nil t) a H R ∧
          SameRun sig β a H R a' H' R') := by
  have hS := Mode.oneOne.erasesUncounted
  have hS₀ := Mode.erased_values.1
  have ht := Usage.erase_corresponds hd hS hS₀ rfl Scope.FirstOrder.nil hut
  refine ⟨fun a H R h => ?_, fun a' H' R' h => ?_⟩
  · obtain ⟨β, a', H', R', hg, ha, hR, h'⟩ :=
      Eval.of_skeletal (hu.covers hd hS hS₀) h ht .empty .empty
    exact ⟨a', H', R', β, h', hg.heaps.sameRun (Erasable.sameRecursion sig) ha hR⟩
  · obtain ⟨β, a, H, R, hg, ha, hR, h'⟩ :=
      Eval.to_skeletal (hu.coveredBy hd hS hS₀) h ht .empty .empty
    exact ⟨a, H, R, β, h', hg.heaps.sameRun (Erasable.sameRecursion sig) ha hR⟩

end Sic.Core
