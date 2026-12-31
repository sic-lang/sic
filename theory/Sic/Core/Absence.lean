module

public import Sic.Core.Erasure
public import Sic.Core.Usage
public import Sic.Grading.GradeSet
import Sic.Core.Absence.Modes

/-!
# Absence of the Erased Variables

This module proves the absence of annex 19 of RFC 36: a variable whose grade is in a set of grades
`S` does not occur in the erasure by `S` of a term checked in a mode in which `S` is erasable, and a
variable of total multiplicity `0` does not occur in the erasure by `S^{01ᵐ}` of a term checked in a
mode other than `00ᵐ`.
The property is one of the usage, stated on the erasure, which follows the grades of the signature
and of the terms alone: it is apart from the module of the erasure, so that the erasure and the
evaluation of its target language import no judgment.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- The absence of the erased variables of a term.
The names of the signature are distinct, so that the usage and the erasure of a constructor read the
grades of its fields in the same declaration.
Its counterpart in ADE is for `S^{𝟙ᵐ}`.
RFC: `\mathsf{absent}_S`

ADE: [`erased-hasX`][ADE], in `Graded/Erasure/Extraction/Properties/Usage.agda`.
-/
theorem Usage.absent {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m : Mode} {t : Term k Γ} {S : Set Grade} [DecidablePred (· ∈ S)]
    (hS : ErasesUncounted m S) (hΓ : Γ.FirstOrder) {x : Fin Γ.length} :
    Usage sig γ m t → γ x ∈ S → ¬ (t.erase sig S hΓ).Occurs x :=
  Usage.absent_in hd hS (M := { m' | m' = m })
    ⟨fun _ h => h ▸ hS.grade, fun _ h p hp => by subst h; exact hS.mode p hp⟩ rfl hΓ

/-- The absence on the total axis: a variable of total multiplicity `0` does not occur in the
erasure by `S^{01ᵐ}` of a term checked in the mode `01ᵐ` or `11ᵐ`, in a signature whose names are
distinct.
In the mode `11ᵐ`, the absence by `S^{01ᵐ}` is not an instance of `Usage.absent`, since `S^{01ᵐ}`
keeps `01ᵖ`, whose positions this mode checks in the mode `01ᵐ`; the grade of each mode other than
`00ᵐ` is not in `S^{01ᵐ}`, and a term checked in such a mode checks each position that `S^{01ᵐ}`
keeps in such a mode, which is what the proof reads.
RFC: `\mathsf{absent}_{\mathsf{total}}` -/
theorem Usage.absent_total {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m : Mode} {t : Term k Γ} (hm : m ≠ .zeroZero) (hΓ : Γ.FirstOrder)
    {x : Fin Γ.length} :
    Usage sig γ m t → (γ x).total = .zero → ¬ (t.erase sig Mode.zeroOne.erased hΓ).Occurs x :=
  fun h hx => Usage.absent_in hd (Mode.erasesUncounted .zeroOne)
    (M := { m' | m' ≠ .zeroZero }) ⟨modes_grade, modes_mode⟩ hm hΓ h (total_zero _ hx)
where
  modes_grade : ∀ m : Mode, m ≠ .zeroZero → m.grade ∉ Mode.zeroOne.erased := by decide
  modes_mode : ∀ m : Mode, m ≠ .zeroZero → ∀ p : Grade, p ∉ Mode.zeroOne.erased →
      m ⊙ p ≠ .zeroZero := by decide
  total_zero : ∀ p : Grade, p.total = .zero → p ∈ Mode.zeroOne.erased := by decide

end Sic.Core
