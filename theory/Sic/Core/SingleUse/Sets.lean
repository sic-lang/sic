module

public import Sic.Core.SingleUse.Vectors
public import Sic.Core.Usage
import Sic.Core.Absence.Modes
import Sic.Core.Syntax.Signature

/-!
# Single Use of a Set in a Used Term

This module proves that a term uses once each set of variables of which its grades allow one use, on
each axis that its mode counts, by mutual structural recursion on the derivations of the usage.
The formulas of annex 19 of RFC 36 take for this set one variable, or the variable of a field with
that of its recursive result, when it has one whose factor counts a use.
The induction reads any set, since a branch of a recursor uses the variable or a recursive result.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-! ## Absence

A set of variables of which the grades of a term allow no use is absent from its erasure. -/

/-- A term checked in a mode that counts the uses that `μ` counts, whose grades allow no use of `X`,
has no variable of `X` in its erasure. -/
theorem Usage.absent_set {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m μ : Mode} {t : Term k Γ} {X : Set (Fin Γ.length)}
    (hm : m ·ᵐ μ = μ) (hΓ : Γ.FirstOrder) (h : Usage sig γ m t) (hX : γ.AllowsNone μ X) :
    Term.Absent sig μ hΓ X t :=
  fun x hx => Usage.absent_in hd μ.erasesUncounted μ.countNone hm hΓ h (hX x hx)

theorem UsageArgs.absent_set {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m μ : Mode} {r : Grade} {ps : List Parameter} {ts : Args k Γ ps}
    {X : Set (Fin Γ.length)} (hm : m ·ᵐ μ = μ) (hΓ : Γ.FirstOrder)
    (h : UsageArgs sig γ (m ⊙ r) ts) (hX : GradeVector.AllowsNone μ (r ·ᶜ γ) X) :
    Terms.Absent sig μ hΓ X ts.terms (ps.map fun p => ⟨r * p.usage, p.requirement⟩) :=
  fun x hx => UsageArgs.absent_mul_in hd μ.erasesUncounted μ.countNone hm hΓ rfl h (hX x hx)

/-! ## Single Use

The one use that the grades allow is one of a single part of the term that is not a branch, or one
of each of its branches, the other parts that the erasure keeps using none. -/

mutual

/-- The single use of a set of variables, of which the grades of the term allow one use: the
induction reads the sets, since a branch of a recursor uses the variable or a recursive result. -/
theorem Usage.once_in {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {γ : GradeVector Γ.length} {m μ : Mode} {t : Term k Γ} {X : Set (Fin Γ.length)}
    (hm : m ·ᵐ μ = μ) (hΓ : Γ.FirstOrder) :
    Usage sig γ m t → γ.AllowsOne μ X → Term.Once sig μ hΓ X t
  | .var (e := .secondOrder ..) (x := y) _, _ => nomatch hΓ _ y.mem
  | .var (e := .var) (x := y) .nil, ⟨x, hx, h, _⟩ => by
    by_cases e : x = y.toFin
    · exact .var (e ▸ hx)
    · simp only [GradeVector.add, GradeVector.update, e, ↓reduceIte] at h
      exact absurd h (Mode.count_zero_ne_one μ)
  | .const .., ⟨_, _, h, _⟩ | .sort, ⟨_, _, h, _⟩ | .inst .., ⟨_, _, h, _⟩
  | .equality .., ⟨_, _, h, _⟩ | .reflProof .., ⟨_, _, h, _⟩ | .propExt .., ⟨_, _, h, _⟩
  | .proj .., ⟨_, _, h, _⟩ | .coind .., ⟨_, _, h, _⟩ => absurd h (Mode.count_zero_ne_one μ)
  | .ctor h hc hqp hts, hX => by
    obtain ⟨i, hi⟩ := hd.constructorCase_of_mem h hc
    have hts := UsageArgs.once_mul_in hd hm hΓ (Mode.odot_one m) (r := .one) hts hX
    rw [Parameter.map_one_mul] at hts
    exact .ctor hi (hd.fieldParams h hc hqp) hts
  | .recursor (γ := γ₁) (δ := δ) (δs := δs) (r := r) (πs := πs) (decl := decl) h hI _ ht hul hus
      hR hu _ hχ _ _ _, hX => by
    have hcase : ∀ {i v a b u}, Branches.get _ i = some ⟨v, a, b, u⟩ → ∃ c : decl.DataCase,
        c.i = i := fun {i _ _ _ _} hget => by
      obtain ⟨⟨j, T', con⟩, hc⟩ : ∃ c, decl.cases[i]? = some c :=
        ⟨_, List.getElem?_eq_getElem (hul ▸ Branches.lt_length_of_get hget)⟩
      exact ⟨⟨i, j, T', con, hc⟩, rfl⟩
    rcases hX.of_add with ⟨hγ, hδ⟩ | ⟨hγ, hδ⟩
    · obtain ⟨hr, hγ⟩ := hγ.of_smul
      refine .recursor hr (Usage.once_in hd (μ.countNone.mode m hm r hr) hΓ ht hγ)
        fun i v a b u hget => ?_
      obtain ⟨c, rfl⟩ := hcase hget
      obtain ⟨u', hu'⟩ := hus c
      cases Option.some.inj (hget.symm.trans hu')
      refine Usage.absent_set hd hm _ (hu c u' hu') ?_
      rintro y ⟨x, hx, hy⟩
      rw [GradeVector.extendResults_outer _ _ _ _ _ _ _ hy]
      exact μ.erasesUncounted.add _ _ (hδ.le (hχ c) x hx)
    · refine .branches h hI hul hR
        (fun hr => Usage.absent_set hd (μ.countNone.mode m hm r hr) hΓ ht (hγ.of_smul hr))
        fun i v a b u hget => ?_
      obtain ⟨c, rfl⟩ := hcase hget
      obtain ⟨u', hu'⟩ := hus c
      cases Option.some.inj (hget.symm.trans hu')
      obtain ⟨_, hR⟩ := hR c
      exact Usage.once_in hd hm _ (hu c u' hu') (hδ.branch _ _ _
        (Telescope.length_nest decl.names (c.con.fields hI.inst))
        (by rw [List.length_map, Branches.length_grades hget])
        (Terms.ResultTypes.length_factors hR) (hχ c))
  | .obs (γ := γ₁) (δ := δ) (ps' := ps') h hqp hpos ht hbs _, hX => by
    obtain ⟨i, hi⟩ := hd.destructorCase_of_pos h hpos
    have hbs' : UsageArgs sig δ (m ⊙ .one) _ := (Mode.odot_one m).symm ▸ hbs
    rcases hX.of_add with ⟨hγ, hδ⟩ | ⟨hγ, hδ⟩
    · have hbs := UsageArgs.absent_set hd hm hΓ hbs'
        ((GradeVector.module Grade.modality).one_smul δ ▸ hδ)
      rw [Parameter.map_one_mul] at hbs
      exact .obs hi (hd.argumentParams h hqp hpos) (Usage.once_in hd hm hΓ ht hγ) hbs
    · have hbs := UsageArgs.once_mul_in hd hm hΓ (Mode.odot_one m) (r := .one) hbs hδ
      rw [Parameter.map_one_mul] at hbs
      exact .arg hi (hd.argumentParams h hqp hpos) (Usage.absent_set hd hm hΓ ht hγ) hbs
  | .corec (decl := decl) (D := D) (r := r) (Ss := Ss) (ps' := ps') (S := S) h hqp hh
      hS₀ _ hss hgl _ hSs hgs hgu hδ₁ _ _, hX => by
    obtain ⟨qs', hq, -⟩ := hd.destructorGrades h hqp
    have hS : (sig.position D).bind Ss.get = some ⟨_, ps', S⟩ := by
      rw [hd.position h hh, Option.bind_some, hS₀]
    rcases hX.of_add with ⟨hγ, hδ⟩ | ⟨hγ, hδ⟩
    · obtain ⟨hr, hγ⟩ := hγ.of_smul
      refine .corec hS hq
        (UsageArgs.once_mul_in hd (μ.countNone.mode m hm r hr) hΓ rfl hss hγ)
        fun i v b c g p hget hp hpμ => ?_
      obtain ⟨c, ps'', S', g', rfl, hSj, hg, hpg, -⟩ :=
        hd.corecCase h hqp hSs hgl hgs (DestructorBranches.lt_length_of_get hget)
      rw [hq, Option.getD_some, hp] at hpg
      cases hpg
      cases Option.some.inj (hget.symm.trans hg)
      refine Usage.absent_set hd (μ.countNone.mode m hm c.p hpμ) _ (hgu c ps'' S' g' hSj hg) ?_
      rintro y ⟨x, hx, hy⟩
      rw [GradeVector.extendParams₃_outer _ _ _ _ _ _ _ hy]
      exact (hδ.le (hδ₁ c)).of_smul hpμ x hx
    · refine .cobranches hS hq (UsageArgs.absent_set hd hm hΓ hss hγ)
        (fun i v b c g hget => ?_) fun i v b c g hget => ?_
      · obtain ⟨c, ps'', S', g', rfl, -, -, hpg, -⟩ :=
          hd.corecCase h hqp hSs hgl hgs (DestructorBranches.lt_length_of_get hget)
        rw [hq, Option.getD_some] at hpg
        exact ⟨c.p, hpg, (hδ.le (hδ₁ c)).of_smul.1⟩
      · obtain ⟨c, ps'', S', g', rfl, hSj, hg, -⟩ :=
          hd.corecCase h hqp hSs hgl hgs (DestructorBranches.lt_length_of_get hget)
        cases Option.some.inj (hget.symm.trans hg)
        obtain ⟨hp, ⟨x, hx, hx₁, hX⟩⟩ := (hδ.le (hδ₁ c)).of_smul
        have hlen := Scope.length_extend_extend_extend Γ decl.varyingParams.length ps''.length
          c.ps₁.length
        refine Usage.once_in hd (μ.countNone.mode m hm c.p hp) _ (hgu c ps'' S' g' hSj hg)
          ⟨⟨x + (decl.varyingParams.length + ps''.length + c.ps₁.length),
            by have := x.isLt; omega⟩, ⟨x, hx, rfl⟩, ?_, ?_⟩
        · rw [GradeVector.extendParams₃_outer _ _ _ _ _ _ _ rfl]
          exact hx₁
        · rintro y ⟨x', hx', hy⟩ hne
          rw [GradeVector.extendParams₃_outer _ _ _ _ _ _ _ hy]
          exact hX x' hx' fun e => hne (Fin.ext (by rw [hy, e]))
  | .transp _ _ _ _ _ hu, hX => .transp (Usage.once_in hd hm hΓ hu hX)
  | .sub h hle, hX => Usage.once_in hd hm hΓ h (hX.le hle)

theorem UsageArgs.once_mul_in {sig : Signature} (hd : sig.Distinct) {k : Nat} {Γ : Scope}
    {m m' μ : Mode} {r : Grade} (hm : m' ·ᵐ μ = μ) (hΓ : Γ.FirstOrder) (hr : m ⊙ r = m')
    {ps : List Parameter} {γ : GradeVector Γ.length} {ts : Args k Γ ps} {X : Set (Fin Γ.length)} :
    UsageArgs sig γ m' ts → γ.AllowsOne μ X →
      Terms.Once sig μ hΓ X ts.terms (ps.map fun p => ⟨r * p.usage, p.requirement⟩)
  | .nil, ⟨_, _, h, _⟩ => absurd h (Mode.count_zero_ne_one μ)
  | .cons (p := p) ht hts, hX => by
    have ⟨hmμ, hrμ⟩ := factors μ m r (hr ▸ hm)
    rcases hX.of_add with ⟨hγ, hδ⟩ | ⟨hγ, hδ⟩
    · obtain ⟨hp, hγ⟩ := hγ.of_smul
      exact .head (fun h => hp (μ.erasesUncounted.mul _ _ hrμ h))
        (Usage.once_in hd (μ.countNone.mode m' hm _ hp) hΓ ht hγ)
        (UsageArgs.absent_set hd hmμ hΓ (hr ▸ hts) fun y hy =>
          μ.erasesUncounted.factor _ _ (.inr (hδ y hy)))
    · refine .tail (fun hrp => ?_) (UsageArgs.once_mul_in hd hm hΓ hr hts hδ)
      have hp : p.usage ∉ μ.erased := fun h => hrp (μ.erasesUncounted.factor _ _ (.inr h))
      exact Usage.absent_set hd (μ.countNone.mode m' hm _ hp) hΓ ht (hγ.of_smul hp)
where
  factors : ∀ μ m : Mode, ∀ r : Grade, (m ⊙ r) ·ᵐ μ = μ → m ·ᵐ μ = μ ∧ r ∉ μ.erased := by decide

end

end Sic.Core
