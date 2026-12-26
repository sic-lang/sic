module

public import Sic.Core.Meaning
public import Sic.Core.Nesting.Relation
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Nesting.Common.RunTime
import Sic.Core.Soundness.StructuralEquality

/-!
# Equality of the Nested Types

This module states that two types of a sort that `held` relates are equal in it when the types that
it relates at their positions are equal: they are structurally equal, and they have the same
relations of run time in each program.
The meaning of a nested field or destructor gives its types as `held` relates them, without a word
on the equality of the instances of its block, so that this equality follows once that of the
instances is known.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-- The equality of the terms of a type of a universe relates canonical terms only. -/
theorem UnivRel.canonical (hd : sig.Distinct) {n : Nat} {v t u : Term 0 []} {F : TermRel}
    (h : UnivRel sig ι n (fun m _ => levelRel sig ι m) v F) (htu : F t u) :
    Computesι sig ι t t ∧ Computesι sig ι u u := by
  have hu := levelRel_univ_iff.2 h
  have hv := h.isTypeOfSort.computes (ι := ι)
  have ⟨ht, hu⟩ := HasEq.canonical (.univ n hu)
    (fun hp => Computesι.not_computesToProp hd hv hu ⟨v, hv, hp⟩) htu
  exact ⟨(Whnf.canonical ht).computes, (Whnf.canonical hu).computes⟩

/-- The relation of run time of the terms of an instance of a declared type of a universe relates
canonical terms only. -/
theorem RunUnivRel.inst_canonical (hd : sig.Distinct) {𝒫 : Program} {n : Nat} {Δ : Scope}
    {D : Name} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    {as : InstanceArgs 0 [] Δ} {R : RunRel} {H : Heap} {t : Term 0 []} {a : Nat}
    (h : RunUnivRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R)
    (ht : R H t a) : Computesι sig ι t t := by
  cases h with
  | data _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF => exact (hF.canonical hd ht.1).1
  | codata _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF => exact (hF.canonical hd ht.1).1

/-- Two instances of declared types of a universe have the same relation of run time of their
canonical terms when they have the same relation of run time of their terms. -/
theorem RunUnivRel.inst_eq_of_computed (hd : sig.Distinct) {𝒫 : Program} {n : Nat}
    {Δ₁ Δ₂ : Scope} {D₁ D₂ : Name} {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level 0)}
    {ps₁ ps₂ : List Grade} {as₁ : InstanceArgs 0 [] Δ₁} {as₂ : InstanceArgs 0 [] Δ₂}
    {R₁ R₂ : RunRel}
    (h₁ : RunUnivRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) (.inst D₁ qs₁ ls₁ ps₁ as₁) R₁)
    (h₂ : RunUnivRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) (.inst D₂ qs₂ ls₂ ps₂ as₂) R₂)
    (h : R₁.computed sig ι = R₂.computed sig ι) : R₁ = R₂ := by
  have side : ∀ {Δ : Scope} {D : Name} {qs : List Quality} {ls : List (Level 0)}
      {ps : List Grade} {as : InstanceArgs 0 [] Δ} {R R' : RunRel},
      RunUnivRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R →
      R.computed sig ι = R'.computed sig ι → ∀ H t a, R H t a → R' H t a :=
    fun hR h H t a hta => by
      have ht := hR.inst_canonical hd hta
      obtain ⟨t', ht', h'⟩ := cast (congrFun (congrFun (congrFun h H) t) a) ⟨t, ht, hta⟩
      cases Computesι.det hd ht ht'
      exact h'
  exact Math.Rel₃.ext_of_iff fun H t a => ⟨side h₁ h H t a, side h₂ h.symm H t a⟩

/-- Two types that `held` relates at the nesting of an instance are equal in the sort of this
relation when the types that `E` relates at the positions, which all satisfy `p`, are equal in a
sort. -/
theorem NestPos.validEqTerm (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0} {νs : List (Nest α)}
    {A₁ A₂ : Term 0 []} (h : NestPos sig ι E use κ (.inst νs) (.inst νs) A₁ A₂) {p : α → Prop}
    (hτ : Nest.All p (.inst νs)) {κ₁ : Universe 0}
    (hE : ∀ a, p a → ∀ B₁ B₂, E a B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ₁)) :
    ValidEqTerm₀ sig ι A₁ A₂ (.sort κ) := by
  obtain ⟨v, w, hv, hw, h₁, h₂, hs⟩ := h.hasStruct hd hτ fun a ha B₁ B₂ hB =>
    have ⟨v, w, hv, hw, _, _, hs⟩ := (hE a ha B₁ B₂ hB).hasStruct
    ⟨v, w, hv, hw, hs⟩
  refine .of_hasStruct hd hv hw hs h₁ h₂ fun hκ 𝒫 => ?_
  obtain ⟨R, hR₁, hR₂⟩ := h.runNestRel_plain (𝒫 := 𝒫) hd hτ fun a ha B₁ B₂ hB =>
    (hE a ha B₁ B₂ hB).sameRunTime 𝒫
  have hrun : ∀ {A v : Term 0 []} {R : RunRel}, Computesι sig ι A v →
      v.IsTypeOfSort sig κ.quality κ.level.closedValue →
      RunNestRel sig ι 𝒫 κ.level.closedValue (fun m _ => levelRel sig ι m) .plain A R →
      ∃ R', RunUnivRel sig ι 𝒫 κ.level.closedValue (fun m _ => levelRel sig ι m) v R' ∧
        R = R'.computed sig ι := fun hA hv h => by
    rw [hκ] at hv
    cases h with | plain hc hR =>
    cases Computesι.det hd hA hc
    cases hR with
    | univ h => exact ⟨_, h, rfl⟩
    | univBelow m hm h =>
      exact absurd (hv.unique hd (levelRel_run_iff.1 h).isTypeOfSort).2 (Nat.ne_of_gt hm)
    | prop h => exact nomatch (hv.unique hd h.isTypeOfSort).1
    | propBelow m _ h => exact nomatch (hv.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).1
  obtain ⟨R₁, hQ₁, rfl⟩ := hrun hv h₁ hR₁
  obtain ⟨R₂, hQ₂, e⟩ := hrun hw h₂ hR₂
  cases h with
  | codata | data =>
    cases Computesι.det hd hv (Whnf.inst _ _ _ _ _).computes
    cases Computesι.det hd hw (Whnf.inst _ _ _ _ _).computes
    cases hQ₁.inst_eq_of_computed hd hQ₂ e
    exact ⟨R₁, levelRel_run_iff.2 hQ₁, levelRel_run_iff.2 hQ₂⟩

end

end Sic.Core
