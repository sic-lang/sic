module

public import Sic.Core.Evaluation.Demand
public import Sic.Core.Lifting.Extension
public import Sic.Core.Usage
public import Sic.Grading.GradeSet
import Sic.Core.Evaluation.Conservation
import Sic.Core.RunTime.Uses.Erasure
import Sic.Core.RunTime.Uses.Signature

/-!
# Uses of the Extraction

This module states the conservation of the bindings by the extraction, of annex 22 of RFC 36: the
erasure by `S^{11ᵐ}` of a closed term used in the mode `11ᵐ`, run under the program of a well-used
signature whose names are distinct and that declares its liftings in order, reads each cell of its
heap as the multiplicity of the cell allows, once the reads that its value can still do are counted,
`(cons_⌊⌋)`.
A cell of the multiplicity `1` is then read once, or not read and still demanded once by the value:
it is read exactly once when the value does not demand it with the multiplicity `1`, and a cell of
the multiplicity `0` is never read, `(cons_⌊⌋.count)`.
The erasure keeps no level, so that the run is the same at every value of the level variables of the
term, and the typing is not needed: the usage alone bounds the reads.

ADE prove the resource correctness of their machine, which runs the terms of the source language
rather than their extraction.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

theorem GradeVector.run_nil (γ : GradeVector ([] : Scope).length) : γ.run = 𝟘ᵛ :=
  funext fun x => x.elim0

/-- The extraction conserves the bindings.
RFC: `\mathsf{cons}_{\lfloor\rfloor}` -/
theorem extraction_conservation {sig : Signature} {k : Nat} {t : Term k []}
    {γ : GradeVector ([] : Scope).length} (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hu : UsageSig sig) (hut : Usage sig γ .oneOne t) {a : Nat} {H : Heap} {R : List Nat}
    (h : Eval (sig.compile Mode.oneOne.erased) .one [] []
      (t.erase sig Mode.oneOne.erased Scope.FirstOrder.nil) a H R) :
    ∃ D, H.ValueDemand a D ∧ ∀ c π ℓ, H[c]? = some (.cell π ℓ) → π ≤ Demand.uses R c + D c := by
  have hM := Usage.erase_usage hd hord Scope.FirstOrder.nil rfl hut
  rw [GradeVector.run_nil] at hM
  exact Eval.conservation (hu.compile_usage hd hord) hM h

/-- The run of the extraction reads a cell of the multiplicity `1` exactly once when its value does
not demand this cell with the multiplicity `1`, and never reads a cell of the multiplicity `0`.
RFC: `\mathsf{cons}_{\lfloor\rfloor}.\mathsf{count}` -/
theorem extraction_conservation_count {sig : Signature} {k : Nat} {t : Term k []}
    {γ : GradeVector ([] : Scope).length} (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hu : UsageSig sig) (hut : Usage sig γ .oneOne t) {a : Nat} {H : Heap} {R : List Nat}
    (h : Eval (sig.compile Mode.oneOne.erased) .one [] []
      (t.erase sig Mode.oneOne.erased Scope.FirstOrder.nil) a H R)
    (c ℓ : Nat) :
    (H[c]? = some (.cell .one ℓ) → (∀ D, H.ValueDemand a D → D c ≠ .one) → R.count c = 1) ∧
      (H[c]? = some (.cell .zero ℓ) → R.count c = 0) := by
  have hM := Usage.erase_usage hd hord Scope.FirstOrder.nil rfl hut
  rw [GradeVector.run_nil] at hM
  exact Eval.conservation_count (hu.compile_usage hd hord) hM h c ℓ

end Sic.Core
