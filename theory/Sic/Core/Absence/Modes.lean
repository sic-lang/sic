module

public import Sic.Core.Erasure
public import Sic.Core.Usage
public import Sic.Grading.GradeSet
import Sic.Core.Erasure.Occurrences
import Sic.Core.Syntax.Signature

/-!
# Absence in the Modes of a Set

This module proves that a variable whose grade is in a set `S` of grades does not occur in the
erasure by `S` of a term checked in a mode of a set of modes that `S` keeps, and the same for the
arguments of a telescope.
The absence of annex 19 of RFC 36 takes for this set of modes the mode in which `S` is erasable, or
the modes other than `00ᵐ`, and the single use the modes that count the uses of an axis: the proof
is the same for the three, by mutual structural recursion on the derivations of the usage.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-! ## Modes that a Set of Grades Keeps

The absence passes from a term to its parts when the modes that check the positions kept by the
erasure stay in one set. -/

/-- A set `M` of modes that a set `S` of grades keeps: the grade of each mode of `M` is not in `S`,
and a term checked in a mode of `M` checks each position whose grade is not in `S` in a mode of `M`
again.
The absence holds in the modes of such a set, for the erasure by a set `S` erasable in a mode: the
set `{m}` for a set `S` erasable in `m`, and the modes other than `00ᵐ` for `S^{01ᵐ}`. -/
structure ModesCountNone (M : Set Mode) (S : Set Grade) : Prop where
  /-- The grade of each mode of `M` is not in `S`. -/
  grade : ∀ m, m ∈ M → m.grade ∉ S
  /-- A position whose grade is not in `S` is checked in a mode of `M`. -/
  mode : ∀ m, m ∈ M → ∀ p : Grade, p ∉ S → m ⊙ p ∈ M

/-- The set `S^μ` keeps the modes that count the uses that `μ` counts. -/
theorem _root_.Sic.Grading.Mode.countNone (μ : Mode) :
    ModesCountNone { m | m ·ᵐ μ = μ } μ.erased where
  grade := (by decide : ∀ μ m : Mode, m ·ᵐ μ = μ → m.grade ∉ μ.erased) μ
  mode := (by decide : ∀ μ m : Mode, m ·ᵐ μ = μ → ∀ p : Grade, p ∉ μ.erased → (m ⊙ p) ·ᵐ μ = μ) μ

/-! ## Absence

The usage gives a variable whose grade is in `S` grades of `S` in every part that the erasure
keeps. -/

mutual

/-- The absence of the erased variables of a term checked in a mode of a set `M` of modes that `S`
keeps, for a set `S` erasable in a mode `m₀`. -/
theorem Usage.absent_in {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m₀ m : Mode} {M : Set Mode} {t : Term k Γ} {S : Set Grade}
    [DecidablePred (· ∈ S)] (hS : ErasesUncounted m₀ S) (hM : ModesCountNone M S) (hm : m ∈ M)
    (hΓ : Γ.FirstOrder) {x : Fin Γ.length} :
    Usage sig γ m t → γ x ∈ S → ¬ (t.erase sig S hΓ).Occurs x
  | .var (e := .secondOrder ..) (x := y) _, _, _ => nomatch hΓ _ y.mem
  | .var (e := .var) (x := y) (δ := δ) _, hx, ho => by
    simp only [Term.erase] at ho
    cases ho
    have h : m.grade + δ y.toFin ∈ S := by
      simpa [GradeVector.add, GradeVector.update] using hx
    exact hM.grade m hm (hS.add _ _ h)
  | .const .., _, ho => nomatch ho
  | .sort, _, ho => nomatch ho
  | .ctor h hc hqp hts, hx, ho => by
    simp only [Term.erase, hd.fieldParams h hc hqp, Option.getD_some] at ho
    split at ho
    · cases ho with
      | ctor ho => exact UsageArgs.absent_in hd hS hM hm hΓ hts hx ho
    · exact nomatch ho
  | .recursor (γ := γ₁) (δ := χ) (δs := δs) (r := r) _ _ _ ht hul hus _ hu _ hχ _ _ _, hx,
      ho => by
    have hx' : r * γ₁ x + χ x ∈ S := by
      simpa [GradeVector.add, GradeVector.smul] using hx
    simp only [Term.erase] at ho
    cases ho with
    | recursor ho =>
      by_cases hr : r ∈ S
      · simp only [hr, ↓reduceIte] at ho
        exact (sig.skeleton _ _ _).target_isData.not_occurs ho
      · simp only [hr, ↓reduceIte] at ho
        exact Usage.absent_in hd hS hM (hM.mode m hm r hr) hΓ ht (hS.mul _ _ hr (hS.add _ _ hx'))
          ho
    | branch ho =>
      obtain ⟨i, v, a, b, u, hget, ho⟩ := Branches.occurs_erase hΓ _ _ _ _ ho
      have hi : i < _ := hul ▸ Branches.lt_length_of_get hget
      obtain ⟨⟨j, T', con⟩, hc⟩ : ∃ c, _ = some c := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨u', hu'⟩ := hus ⟨i, j, T', con, hc⟩
      cases Option.some.inj (hget.symm.trans hu')
      have hχx : χ x ∈ S := hS.add _ _ (Grade.modality.semiring.add_comm _ _ ▸ hx')
      have hδ : δs i x ∈ S := by
        have h' := hS.le _ _ (hχ ⟨i, j, T', con, hc⟩ x) hχx
        simp only [GradeVector.add, GradeVector.smul] at h'
        exact hS.add _ _ h'
      exact Usage.absent_in hd hS hM hm (((hΓ.extend _).extend _).extend _)
        (hu ⟨i, j, T', con, hc⟩ u' hu')
        (by rw [GradeVector.extendParams_extendGrades_extendResults_addNat]; exact hδ) ho
  | .obs (γ := γ₁) (δ := δ) h hqp hpos ht hbs _, hx, ho => by
    have hx' : γ₁ x + δ x ∈ S := by
      simpa [GradeVector.add] using hx
    simp only [Term.erase, hd.argumentParams h hqp hpos, Option.getD_some] at ho
    split at ho
    · cases ho with
      | obs ho => exact Usage.absent_in hd hS hM hm hΓ ht (hS.add _ _ hx') ho
      | arg ho =>
        rw [Grade.modality.semiring.add_comm] at hx'
        exact UsageArgs.absent_in hd hS hM hm hΓ hbs (hS.add _ _ hx') ho
    · exact nomatch ho
  | .corec (decl := decl) (γ := γ₁) (δ := δ) (δs := δs) (r := r) (qs := qs) (ps := ps) h hqp hh
      hS₀ _ hss hgl _
      hSs hgs hgu hδ _ _, hx, ho => by
    have hx' : r * γ₁ x + δ x ∈ S := by
      simpa [GradeVector.add, GradeVector.smul] using hx
    simp only [Term.erase, hd.position h hh, Option.bind_some, hS₀, Option.elim] at ho
    cases ho with
    | corec ho => exact UsageArgs.absent_mul_in hd hS hM hm hΓ rfl hss (hS.add _ _ hx') ho
    | cobranch ho =>
      obtain ⟨i, nv, b, c, v, p', hget, hgi, hpS, ho⟩ :=
        DestructorBranches.occurs_erase hΓ _ _ _ _ ho
      obtain ⟨c, ps'', S', g, rfl, hSj, hg, hpg, -⟩ :=
        hd.corecCase h hqp hSs hgl hgs (DestructorBranches.lt_length_of_get hget)
      rw [Option.some.inj (hgi.symm.trans hpg)] at hpS
      cases Option.some.inj (hget.symm.trans hg)
      have hδx : δ x ∈ S := hS.add _ _ (Grade.modality.semiring.add_comm _ _ ▸ hx')
      have hpδ : c.p * δs c.i x ∈ S := hS.le _ _ (hδ c x) hδx
      exact Usage.absent_in hd hS hM (hM.mode m hm c.p hpS) _
        (hgu c ps'' S' g hSj hg)
        ((GradeVector.extendParams_extendParams_extendParams_addNat (δs c.i) _ _ _
          decl.varyingParams ps'' c.ps₁ x).symm ▸
          hS.mul _ _ hpS hpδ) ho
  | .equality .., _, ho | .reflProof .., _, ho | .propExt .., _, ho | .proj .., _, ho
  | .coind .., _, ho =>
    nomatch ho
  | .transp _ _ _ _ _ hu, hx, ho => Usage.absent_in hd hS hM hm hΓ hu hx ho
  | .sub h hle, hx, ho => Usage.absent_in hd hS hM hm hΓ h (hS.le _ _ (hle x) hx) ho

theorem UsageArgs.absent_in {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {m₀ m : Mode} {M : Set Mode} {S : Set Grade} [DecidablePred (· ∈ S)]
    (hS : ErasesUncounted m₀ S) (hM : ModesCountNone M S) (hm : m ∈ M) (hΓ : Γ.FirstOrder)
    {x : Fin Γ.length} {ps : List Parameter} {γ : GradeVector Γ.length}
    {ts : Args k Γ ps} :
    UsageArgs sig γ m ts → γ x ∈ S → ¬ (ts.terms.erase sig S hΓ ps).Occurs x
  | .nil, _, ho => nomatch ho
  | .cons (p := p) (γ := γ₁) (δ := δ) ht hts, hx, ho => by
    have hx' : p.usage * γ₁ x + δ x ∈ S := by
      simpa [GradeVector.add, GradeVector.smul] using hx
    simp only [Args.terms, Terms.erase] at ho
    cases ho with
    | head ho =>
      by_cases hp : p.usage ∈ S
      · simp only [hp, ↓reduceIte] at ho
        exact nomatch ho
      · simp only [hp, ↓reduceIte] at ho
        exact Usage.absent_in hd hS hM (hM.mode m hm _ hp) hΓ ht
          (hS.mul _ _ hp (hS.add _ _ hx')) ho
    | tail ho =>
      rw [Grade.modality.semiring.add_comm] at hx'
      exact UsageArgs.absent_in hd hS hM hm hΓ hts (hS.add _ _ hx') ho

theorem UsageArgs.absent_mul_in {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {m₀ m m' : Mode} {M : Set Mode} {S : Set Grade} [DecidablePred (· ∈ S)]
    (hS : ErasesUncounted m₀ S) (hM : ModesCountNone M S) (hmM : m ∈ M) (hΓ : Γ.FirstOrder)
    {x : Fin Γ.length} {r : Grade} (hm : m ⊙ r = m') {ps : List Parameter}
    {γ : GradeVector Γ.length} {ts : Args k Γ ps} :
    UsageArgs sig γ m' ts → r * γ x ∈ S →
      ¬ (ts.terms.erase sig S hΓ (ps.map fun p => ⟨r * p.usage, p.requirement⟩)).Occurs x
  | .nil, _, ho => nomatch ho
  | .cons (p := p) (γ := γ₁) (δ := δ) ht hts, hx, ho => by
    have hx' : r * (p.usage * γ₁ x + δ x) ∈ S := by
      simpa [GradeVector.add, GradeVector.smul] using hx
    simp only [Args.terms, List.map_cons, Terms.erase] at ho
    cases ho with
    | head ho =>
      by_cases hp : r * p.usage ∈ S
      · simp only [hp, ↓reduceIte] at ho
        exact nomatch ho
      · simp only [hp, ↓reduceIte] at ho
        have hr : r ∉ S := fun hr => hp (hS.factor _ _ (.inl hr))
        have hpu : p.usage ∉ S := fun hpu => hp (hS.factor _ _ (.inr hpu))
        exact Usage.absent_in hd hS hM (hm ▸ hM.mode _ (hM.mode m hmM r hr) _ hpu) hΓ ht
          (hS.mul _ _ hpu (hS.add _ _ (hS.mul _ _ hr hx'))) ho
    | tail ho =>
      have hδ : r * δ x ∈ S := by
        by_cases hr : r ∈ S
        · exact hS.factor _ _ (.inl hr)
        · have h₁ := hS.mul _ _ hr hx'
          rw [Grade.modality.semiring.add_comm] at h₁
          exact hS.factor _ _ (.inr (hS.add _ _ h₁))
      exact UsageArgs.absent_mul_in hd hS hM hmM hΓ hm hts hδ ho

end

end Sic.Core
