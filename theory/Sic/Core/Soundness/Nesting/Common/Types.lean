module

public import Sic.Core.Meaning
public import Sic.Core.Nesting.Relation
import Sic.Core.Meaning.RunTime.Properties
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Nesting.Common.Equality
import Sic.Core.Soundness.Nesting.Common.RunTime

/-!
# Equality of the Nested Types

This module states that two types of a sort that `held` relates are equal in it when the types that
it relates at their positions are equal: they have the same equality of their terms, and the same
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
  have ⟨ht, hu⟩ := HasEq.canonical (sig.interpret ι) (.univ n hu)
    (fun hp => Computesι.not_computesToProp hd hv hu ⟨v, hv, hp⟩) htu
  exact ⟨ht.computes, hu.computes⟩

/-- Two canonical types of a universe have the same equality of their canonical terms when they have
the same equality of their terms. -/
theorem UnivRel.eq_of_computed (hd : sig.Distinct) {n : Nat} {v₁ v₂ : Term 0 []} {F₁ F₂ : TermRel}
    (h₁ : UnivRel sig ι n (fun m _ => levelRel sig ι m) v₁ F₁)
    (h₂ : UnivRel sig ι n (fun m _ => levelRel sig ι m) v₂ F₂)
    (h : F₁.computed sig ι = F₂.computed sig ι) : F₁ = F₂ := by
  have side : ∀ {v : Term 0 []} {F F' : TermRel},
      UnivRel sig ι n (fun m _ => levelRel sig ι m) v F → F.computed sig ι = F'.computed sig ι →
      ∀ t u, F t u → F' t u := fun hF h t u htu => by
    have ⟨ht, hu⟩ := hF.canonical hd htu
    obtain ⟨t', u', ht', hu', h'⟩ := cast (congrFun (congrFun h t) u) ⟨t, u, ht, hu, htu⟩
    cases Computesι.det hd ht ht'
    cases Computesι.det hd hu hu'
    exact h'
  exact Math.Rel₂.ext_of_iff fun t u => ⟨side h₁ h t u, side h₂ h.symm t u⟩

/-- The relation of run time of the terms of an instance of a declared type of a universe relates
canonical terms only. -/
theorem RunUnivRel.inst_canonical (hd : sig.Distinct) {𝒫 : Program} {n : Nat} {Δ : Scope}
    {D : Name} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    {as : InstanceArgs 0 [] Δ} {R : RunRel} {H : Heap} {t : Term 0 []} {a : Nat}
    (h : RunUnivRel sig ι 𝒫 n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R)
    (ht : R H t a) : Computesι sig ι t t := by
  cases h with
  | data _ _ _ _ _ _ _ _ _ _ _ _ _ hF => exact (hF.canonical hd ht.1).1
  | codata _ _ _ _ _ _ _ _ _ _ _ _ _ hF => exact (hF.canonical hd ht.1).1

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

/-- Two instances of declared types of the same sort are equal in it when they have the same
equality of their terms and the same relations of run time in each program. -/
theorem ValidEqTerm₀.inst_of_same (hd : sig.Distinct) {κ : Universe 0} {Δ₁ Δ₂ : Scope}
    {D₁ D₂ : Name} {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level 0)} {ps₁ ps₂ : List Grade}
    {as₁ : InstanceArgs 0 [] Δ₁} {as₂ : InstanceArgs 0 [] Δ₂}
    (h₁ : (Term.inst D₁ qs₁ ls₁ ps₁ as₁).IsTypeOfSort sig κ.quality κ.level.closedValue)
    (h₂ : (Term.inst D₂ qs₂ ls₂ ps₂ as₂).IsTypeOfSort sig κ.quality κ.level.closedValue)
    (hF : ∃ F,
      NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality .plain
        (.inst D₁ qs₁ ls₁ ps₁ as₁) F ∧
      NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality .plain
        (.inst D₂ qs₂ ls₂ ps₂ as₂) F)
    (hR : ∀ 𝒫, ∃ R,
      RunNestRel sig ι 𝒫 κ.level.closedValue (fun m _ => levelRel sig ι m) .plain
        (.inst D₁ qs₁ ls₁ ps₁ as₁) R ∧
      RunNestRel sig ι 𝒫 κ.level.closedValue (fun m _ => levelRel sig ι m) .plain
        (.inst D₂ qs₂ ls₂ ps₂ as₂) R) :
    ValidEqTerm₀ sig ι (.inst D₁ qs₁ ls₁ ps₁ as₁) (.inst D₂ qs₂ ls₂ ps₂ as₂) (.sort κ) := by
  obtain ⟨s, l⟩ := κ
  have hw₁ := h₁.computes (ι := ι)
  have hw₂ := h₂.computes (ι := ι)
  obtain ⟨F, hF₁, hF₂⟩ := hF
  cases s with
  | type =>
    have huniv : ∀ {v : Term 0 []} {F : TermRel}, v.IsTypeOfSort sig .type l.closedValue →
        NestRel sig ι l.closedValue (fun m _ => levelRel sig ι m) .type .plain v F →
        ∃ F', UnivRel sig ι l.closedValue (fun m _ => levelRel sig ι m) v F' ∧
          F = F'.computed sig ι := fun hv h => by
      cases h with | plain hc hF =>
      cases Computesι.det hd hv.computes hc
      cases hF with
      | univ _ h => exact ⟨_, h, rfl⟩
      | univBelow _ m hm h =>
        exact absurd (hv.unique hd (levelRel_univ_iff.1 h).isTypeOfSort).2 (Nat.ne_of_gt hm)
      | prop h => exact nomatch (hv.unique hd h.isTypeOfSort).1
      | propBelow m _ h => exact nomatch (hv.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).1
    have hrun : ∀ {𝒫 : Program} {v : Term 0 []} {R : RunRel},
        v.IsTypeOfSort sig .type l.closedValue →
        RunNestRel sig ι 𝒫 l.closedValue (fun m _ => levelRel sig ι m) .plain v R →
        ∃ R', RunUnivRel sig ι 𝒫 l.closedValue (fun m _ => levelRel sig ι m) v R' ∧
          R = R'.computed sig ι := fun hv h => by
      cases h with | plain hc hR =>
      cases Computesι.det hd hv.computes hc
      cases hR with
      | univ h => exact ⟨_, h, rfl⟩
      | univBelow m hm h =>
        exact absurd (hv.unique hd (levelRel_run_iff.1 h).isTypeOfSort).2 (Nat.ne_of_gt hm)
      | prop h => exact nomatch (hv.unique hd h.isTypeOfSort).1
      | propBelow m _ h => exact nomatch (hv.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).1
    obtain ⟨F₁, hU₁, rfl⟩ := huniv h₁ hF₁
    obtain ⟨F₂, hU₂, e⟩ := huniv h₂ hF₂
    cases hU₁.eq_of_computed hd hU₂ e
    refine .ofUniv hd hw₁ hw₂ (levelRel_univ_iff.2 hU₁) (levelRel_univ_iff.2 hU₂) fun 𝒫 => ?_
    obtain ⟨R, hR₁, hR₂⟩ := hR 𝒫
    obtain ⟨R₁, hQ₁, rfl⟩ := hrun h₁ hR₁
    obtain ⟨R₂, hQ₂, e⟩ := hrun h₂ hR₂
    cases hQ₁.inst_eq_of_computed hd hQ₂ e
    exact ⟨R₁, levelRel_run_iff.2 hQ₁, levelRel_run_iff.2 hQ₂⟩
  | prop =>
    have hprop : ∀ {v : Term 0 []} {F : TermRel}, v.IsTypeOfSort sig .prop l.closedValue →
        NestRel sig ι l.closedValue (fun m _ => levelRel sig ι m) .prop .plain v F →
        ∃ b, PropRel sig ι l.closedValue (fun m _ => levelRel sig ι m) v b ∧
          F = fun _ _ => b := fun hv h => by
      cases h with | plain hc hF =>
      cases Computesι.det hd hv.computes hc
      cases hF with
      | prop h => exact ⟨_, h, rfl⟩
      | propBelow m hm h =>
        exact absurd (hv.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).2 (Nat.ne_of_gt hm)
      | univ hs => exact nomatch hs
      | univBelow hs => exact nomatch hs
    obtain ⟨b₁, hb₁, rfl⟩ := hprop h₁ hF₁
    obtain ⟨b₂, hb₂, e⟩ := hprop h₂ hF₂
    cases congrFun (congrFun e (.sort ⟨.prop, l⟩)) (.sort ⟨.prop, l⟩)
    exact .ofProp hd hw₁ hw₂ (levelRel_prop_iff.2 hb₁) (levelRel_prop_iff.2 hb₂)

/-- Two types of a sort that `held` relates at the nesting of an instance are equal in this sort
when the types that `E` relates at the positions, which all satisfy `p`, are equal in a sort. -/
theorem NestPos.validEqTerm (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0} {νs : List (Nest α)}
    {A₁ A₂ : Term 0 []} (h : NestPos sig ι E use κ (.inst νs) (.inst νs) A₁ A₂)
    (hκ : A₁.IsTypeOfSort sig κ.quality κ.level.closedValue ∧
      A₂.IsTypeOfSort sig κ.quality κ.level.closedValue) {p : α → Prop}
    (hτ : Nest.All p (.inst νs)) {κ₁ : Universe 0}
    (hE : ∀ a, p a → ∀ B₁ B₂, E a B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ₁)) :
    ValidEqTerm₀ sig ι A₁ A₂ (.sort κ) := by
  have hF := h.nestRel_plain hd hτ fun a ha B₁ B₂ hB => (hE a ha B₁ B₂ hB).sameEquality
  have hR := fun 𝒫 => h.runNestRel_plain hd hτ fun a ha B₁ B₂ hB =>
    (hE a ha B₁ B₂ hB).sameRunTime 𝒫
  cases h with
  | codata => exact .inst_of_same hd hκ.1 hκ.2 hF hR
  | data => exact .inst_of_same hd hκ.1 hκ.2 hF hR

end

end Sic.Core
