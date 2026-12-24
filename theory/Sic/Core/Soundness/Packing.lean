module

public import Sic.Core.Meaning
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.Substitution

/-!
# Meaning of the Packings

This module states the meaning of the telescopes whose entries live in given sorts, which the
judgment `Σ; Γ ⊢ Θ : κ̄ ≤ l` of annex 15 of RFC 36 has, and of their packings: the packings of two
equal telescopes are equal types of a universe, and the packings of two equal arguments of them are
equal terms of the first packing.
Two closed telescopes equal in a sort, of which each entry lives in a sort of its own, are equal in
these sorts, since a type of a universe has one level and one quality.
Arguments of a telescope are arguments of a telescope equal to it.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Equalities in Two Sorts -/

/-- A proof of a true equality is a proof of it. -/
theorem ValidEqTerm₀.of_equality_eq {s : Quality} {l : Level 0} {A t₁ t₂ p p' : Term 0 []}
    (hE : ValidEqTerm₀ sig ι (.equality s l A t₁ t₂) (.equality s l A t₁ t₂) (.sort ⟨.prop, l⟩))
    (htrue : EqTermClause sig ι t₁ t₂ A) : ValidEqTerm₀ sig ι p p' (.equality s l A t₁ t₂) := by
  have hd := hE.1.1
  refine ⟨hE.propType.isType, ?_⟩
  obtain ⟨-, hcl⟩ := hE
  obtain ⟨v, w, R, hv, -, hR, hvw⟩ := hcl.sort_inv
  obtain ⟨n, b, hb⟩ := hR.prop_isProp hvw
  cases Computesι.det hd hv (Whnf.equality ..).computes
  exact ⟨fun hn => absurd ⟨_, hv, n, b, hb⟩ hn, fun _ => ⟨_, fun _ _ => b, hv,
    .prop n b hb fun _ _ => .rfl, (levelRel_prop_equality hd hb).2 htrue⟩⟩

/-- Two types equal in a sort are equal in a sort in which both live. -/
theorem ValidEqTerm₀.sort_transfer {A₁ A₂ : Term 0 []} {κ₁ κ : Universe 0}
    (h : ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁)) (h₁ : ValidTerm₀ sig ι A₁ (.sort κ))
    (h₂ : ValidTerm₀ sig ι A₂ (.sort κ)) : ValidEqTerm₀ sig ι A₁ A₂ (.sort κ) := by
  have hd := h.1.1
  obtain ⟨s₁, l₁⟩ := κ₁
  obtain ⟨s, l⟩ := κ
  obtain ⟨w₁, w₂, R, hw₁, hw₂, hR, hvw⟩ := h.2.sort_inv
  obtain ⟨w₁', u₁, R₁, hw₁', -, hR₁, hvw₁⟩ := h₁.2.sort_inv
  obtain ⟨w₂', u₂, R₂, hw₂', -, hR₂, hvw₂⟩ := h₂.2.sort_inv
  have e₁ := Computesι.det hd hw₁' hw₁
  have e₂ := Computesι.det hd hw₂' hw₂
  subst e₁ e₂
  cases hR with
  | prop _ _ hp => exact absurd ⟨_, _, hp⟩ not_isProp_sort
  | univ k hk =>
  cases hR₁ with
  | prop _ _ hp => exact absurd ⟨_, _, hp⟩ not_isProp_sort
  | univ k₁ hk₁ =>
  cases hR₂ with
  | prop _ _ hp => exact absurd ⟨_, _, hp⟩ not_isProp_sort
  | univ k₂ hk₂ =>
  cases levelRel_univ_iff.1 hk with
  | data _ _ hv => cases hv
  | codata _ _ hv => cases hv
  | univ hl hk' =>
    subst hl
    obtain ⟨⟨R', a₁, a₂⟩, hr⟩ := hvw
    cases levelRel_univ_iff.1 hk₁ with
    | data _ _ hv => cases hv
    | codata _ _ hv => cases hv
    | prop hl' _ =>
      subst hl'
      obtain ⟨b, -, p, -⟩ := hvw₁
      exact (HasEq.univ_not_prop hd a₁ p).elim
    | univ hl' _ =>
      subst hl'
      obtain ⟨⟨R'', c₁, -⟩, -⟩ := hvw₁
      have e := HasEq.univ_level hd a₁ c₁
      rw [e] at a₁ a₂ hr
      exact ValidEqTerm₀.ofUniv hd hw₁ hw₂ a₁ a₂ fun P =>
        have ⟨Q, q₁, q₂⟩ := hr P
        ⟨Q, q₁, q₂⟩
  | prop hl hk' =>
    subst hl
    obtain ⟨b₁, b₂, a₁, a₂, hb⟩ := hvw
    cases levelRel_univ_iff.1 hk₁ with
    | data _ _ hv => cases hv
    | codata _ _ hv => cases hv
    | univ hl' _ =>
      subst hl'
      obtain ⟨⟨R'', c₁, -⟩, -⟩ := hvw₁
      exact (HasEq.univ_not_prop hd c₁ a₁).elim
    | prop hl' _ =>
      subst hl'
      obtain ⟨b, -, c₁, -⟩ := hvw₁
      have e : l₁.closedValue = l.closedValue :=
        PropRel.level hd (levelRel_prop_iff.1 a₁) (levelRel_prop_iff.1 c₁)
      rw [e] at a₁ a₂
      rw [propext hb] at a₁
      exact ValidEqTerm₀.ofProp hd hw₁ hw₂ a₁ a₂

end

/-! ## Telescopes in Sorts -/

/-- `Σ ⊨ Θ₁ ≡ Θ₂ : κ̄`: the closed telescopes `Θ₁` and `Θ₂` are equal, each entry in its sort of
`κ̄`, with a grade without use at run time when it is a proposition. -/
def ValidEqTelescopeSorts₀ (sig : Signature) (ι : Interpretation) :
    {ps : List Parameter} → Telescope 0 [] ps → Telescope 0 [] ps → List (Universe 0) → Prop
  | [], .nil, .nil, [] => sig.Distinct
  | _ :: _, .cons _ p A₁ Θ₁, .cons _ _ A₂ Θ₂, κ :: κs =>
    (κ.quality = .prop → p.usage.mode ≠ .oneOne) ∧ ValidEqTerm₀ sig ι A₁ A₂ (.sort κ) ∧
      ∀ v₁ v₂, ValidEqTerm₀ sig ι v₁ v₂ A₁ →
        ValidEqTelescopeSorts₀ sig ι (Θ₁.subst₀ (Subst₀.single v₁))
          (Θ₂.subst₀ (Subst₀.single v₂)) κs
  | [], .nil, .nil, _ :: _ => False
  | _ :: _, .cons .., .cons .., [] => False

/-- `Σ; Γ ⊨ Θ₁ ≡ Θ₂ : κ̄`, at levels without variables. -/
def ValidEqTelescopeSortsΓ (sig : Signature) (ι : Interpretation) {Γ : Scope}
    {ps : List Parameter} (ctx : Context 0 Γ) (Θ₁ Θ₂ : Telescope 0 Γ ps)
    (κs : List (Universe 0)) : Prop :=
  ValidCtx₀ sig ι ctx ∧
    ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ → ValidEqTelescopeSorts₀ sig ι (Θ₁.subst σ₁) (Θ₂.subst σ₂) κs

section

variable {sig : Signature} {ι : Interpretation}

/-- Two terms equal in a sort are equal types. -/
theorem ValidEqTerm₀.ofSort {A B : Term 0 []} :
    {κ : Universe 0} → ValidEqTerm₀ sig ι A B (.sort κ) → ValidEqType₀ sig ι A B
  | ⟨.type, _⟩, h => h.univType
  | ⟨.prop, _⟩, h => h.propType

/-- Two closed telescopes equal in a sort, each of which lives in the sorts `κ̄`, are equal in
them. -/
theorem ValidEqTelescopeSorts₀.of_validEqTelescope {κ : Universe 0} :
    {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} → {κs : List (Universe 0)} →
      ValidEqTelescopeSorts₀ sig ι Θ₁ Θ₁ κs → ValidEqTelescopeSorts₀ sig ι Θ₂ Θ₂ κs →
      ValidEqTelescope₀ sig ι κ Θ₁ Θ₂ → ValidEqTelescopeSorts₀ sig ι Θ₁ Θ₂ κs
  | [], .nil, .nil, [], h₁, _, _ => h₁
  | _ :: _, .cons .., .cons .., _ :: _, h₁, h₂, h => by
    obtain ⟨hp, hA₁, hΘ₁⟩ := h₁
    obtain ⟨-, hA₂, hΘ₂⟩ := h₂
    obtain ⟨⟨κ₁, -, hA⟩, hΘ⟩ := h
    have hAA := hA.sort_transfer hA₁ hA₂
    have hT := hA.ofSort
    refine ⟨hp, hAA, fun v₁ v₂ hv => ?_⟩
    exact ValidEqTelescopeSorts₀.of_validEqTelescope (hΘ₁ v₁ v₁ hv.left)
      (hΘ₂ v₂ v₂ (hv.right.conv hT)) (hΘ v₁ v₂ hv)

/-- Arguments of a closed telescope are arguments of a telescope equal to it. -/
theorem EqSubst.of_validEqTelescope {κ : Universe 0} :
    {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} → ValidEqTelescope₀ sig ι κ Θ₁ Θ₂ →
      {ts us : Args 0 [] ps} →
      EqSubst sig ι (Context.empty.append Θ₁) ts.toSubst us.toSubst →
      EqSubst sig ι (Context.empty.append Θ₂) ts.toSubst us.toSubst
  | [], .nil, .nil, _, .nil, .nil, h => h
  | _ :: _, .cons .., .cons .., hq, .cons t ts, .cons u us, h => by
    obtain ⟨⟨κ₁, -, hA⟩, hΘ⟩ := hq
    obtain ⟨ht, hts⟩ := EqSubst.args_cons_iff.1 h
    have hT := hA.ofSort
    exact EqSubst.args_cons_iff.2 ⟨ht.conv hT,
      EqSubst.of_validEqTelescope (hΘ t t ht.left) hts⟩


/-! ## Packings -/

/-- The level of a packing below a level is the greater of the level of the packing and of the
latter. -/
theorem Telescope.packLevel_value {k : Nat} (ρ : Fin k → Nat) :
    (κs : List (Universe k)) → (m : Level k) →
      (Telescope.packLevel κs m).value ρ =
        max ((Telescope.packLevel κs .zero).value ρ) (m.value ρ)
  | [], m => by
    show m.value ρ = max 0 (m.value ρ)
    omega
  | κ :: κs, m => by
    show max (κ.level.value ρ) ((Telescope.packLevel κs m).value ρ) =
      max (max (κ.level.value ρ) ((Telescope.packLevel κs .zero).value ρ)) (m.value ρ)
    rw [Telescope.packLevel_value ρ κs m]
    omega

/-- The level of a packing below the level of the packing itself is the latter. -/
theorem Telescope.packLevel_packLevel {k : Nat} (κs : List (Universe k)) :
    Telescope.packLevel κs (Telescope.packLevel κs .zero) ≈ Telescope.packLevel κs .zero :=
  fun ρ => by
    rw [Telescope.packLevel_value]
    omega

theorem Term.subst_args_single {p : Parameter} (C : Term 0 [.var]) (v : Term 0 []) :
    C.subst (Args.cons v .nil : Args 0 [] [p]).toSubst = C.subst₀ (Subst₀.single v) :=
  (Term.instantiate_eq_subst C (.cons v .nil)).symm

/-- Equal arguments of the pair: two equal types and two equal families of types over the
first. -/
theorem EqSubst.pairArgs {κ : Universe 0} {l' : Level 0} {p r : Grade} {A₁ A₂ : Term 0 []}
    {B₁ B₂ : Term 0 [.var]} (hA : ValidEqTerm₀ sig ι A₁ A₂ (.sort κ))
    (hB : ∀ v₁ v₂, ValidEqTerm₀ sig ι v₁ v₂ A₁ →
      ValidEqTerm₀ sig ι (B₁.subst₀ (Subst₀.single v₁)) (B₂.subst₀ (Subst₀.single v₂))
        (.sort ⟨.type, l'⟩)) :
    EqSubst sig ι ((Prelude.pair.params
        (⟨rfl, rfl⟩ : Instance.AsMany 1 2 [κ.quality] [p, r]).inst).substLevels
        ([κ.level, l'].getFin rfl))
      (Prelude.pairArgs A₁ B₁).toSubst (Prelude.pairArgs A₂ B₂).toSubst := by
  refine (EqSubst.secondOrder_iff _ _ _ _ _ _).2
    ⟨(EqSubst.var_iff _ _ _ _).2 ⟨(EqSubst.empty_iff _ _).2 trivial, hA⟩, fun τ₁ τ₂ hτ => ?_⟩
  obtain ⟨vs₁, rfl⟩ :=
    Subst.exists_args [⟨.unrestrictedUnrestricted, .unrestrictedUnrestricted⟩] @τ₁
  obtain ⟨vs₂, rfl⟩ :=
    Subst.exists_args [⟨.unrestrictedUnrestricted, .unrestrictedUnrestricted⟩] @τ₂
  match vs₁, vs₂, hτ with
  | .cons v₁ .nil, .cons v₂ .nil, hτ =>
    have e := hB v₁ v₂ (EqSubst.args_cons_iff.1 hτ).1
    show ValidEqTerm₀ sig ι (B₁.subst _) (B₂.subst _) (.sort ⟨.type, l'⟩)
    have e₁ := Term.subst_args_single
      (p := ⟨.unrestrictedUnrestricted, .unrestrictedUnrestricted⟩) B₁ v₁
    have e₂ := Term.subst_args_single
      (p := ⟨.unrestrictedUnrestricted, .unrestrictedUnrestricted⟩) B₂ v₂
    erw [e₁, e₂]
    exact e

/-- The packings of two equal telescopes are equal types of a universe. -/
theorem ValidEqTerm₀.pack (hpre : sig.HasPrelude) (hvp : ValidTypeDeclaration sig ι Prelude.pair)
    (hvu : ValidTypeDeclaration sig ι Prelude.unit) (l : Level 0) :
    {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} → {κs : List (Universe 0)} →
      ValidEqTelescopeSorts₀ sig ι Θ₁ Θ₂ κs →
      ValidEqTerm₀ sig ι (Θ₁.pack κs l) (Θ₂.pack κs l) (.sort ⟨.type, Telescope.packLevel κs l⟩)
  | [], .nil, .nil, [], h =>
    ValidEqTerm₀.inst h hpre.unit hvu (qs := []) (ls := [l]) (ps := []) ⟨⟨rfl, rfl⟩, rfl⟩ trivial
      ((EqSubst.empty_iff _ _).2 trivial)
  | _ :: _, .cons _ p A₁ Θ₁, .cons _ _ A₂ Θ₂, κ :: κs, h => by
    obtain ⟨hp, hA, hΘ⟩ := h
    refine ValidEqTerm₀.inst hA.1.1 hpre.pair hvp (qs := [κ.quality])
      (ls := [κ.level, Telescope.packLevel κs l]) (ps := [p.usage, p.requirement]) ⟨⟨rfl, rfl⟩, rfl⟩
      hp ?_
    exact EqSubst.pairArgs hA fun v₁ v₂ hv => by
      rw [Telescope.pack_subst₀, Telescope.pack_subst₀]
      exact ValidEqTerm₀.pack hpre hvp hvu l (hΘ v₁ v₂ hv)


/-- The packings of two equal arguments of two equal telescopes are equal terms of the first
packing. -/
theorem ValidEqTerm₀.packArgs (hpre : sig.HasPrelude)
    (hvp : ValidTypeDeclaration sig ι Prelude.pair)
    (hvu : ValidTypeDeclaration sig ι Prelude.unit) (l : Level 0) :
    {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} → {κs : List (Universe 0)} →
      ValidEqTelescopeSorts₀ sig ι Θ₁ Θ₂ κs → {ts us : Args 0 [] ps} →
      EqSubst sig ι (Context.empty.append Θ₁) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι (ts.pack Θ₁ κs l) (us.pack Θ₂ κs l) (Θ₁.pack κs l)
  | [], .nil, .nil, [], h, .nil, .nil, _ => by
    refine ValidEqTerm₀.ctor h hpre.unit hvu (con := Prelude.unitMk) (List.mem_singleton_self _)
      (qs := []) (ls := [l]) (ps := []) (as₁ := .nil) (as₂ := .nil) ⟨⟨rfl, rfl⟩, rfl⟩ trivial ?_
      (ts := .nil) (us := .nil) ?_
    · exact (EqSubst.empty_iff _ _).2 trivial
    · exact (EqSubst.empty_iff _ _).2 trivial
  | _ :: _, .cons _ p A₁ Θ₁, .cons _ _ A₂ Θ₂, κ :: κs, h, .cons t ts, .cons u us, hts => by
    obtain ⟨hp, hA, hΘ⟩ := h
    obtain ⟨ht, hts'⟩ := EqSubst.args_cons_iff.1 hts
    have e := ValidEqTerm₀.packArgs hpre hvp hvu l (hΘ t u ht) hts'
    rw [← Telescope.pack_subst₀, ← Prelude.pairSecond (Θ₁.pack κs l)] at e
    refine ValidEqTerm₀.ctor hA.1.1 hpre.pair hvp (con := Prelude.pairMk)
      (List.mem_singleton_self _) (qs := [κ.quality])
      (ls := [κ.level, Telescope.packLevel κs l]) (ps := [p.usage, p.requirement])
      (as₁ := Prelude.pairArgs A₁ (Θ₁.pack κs l)) (as₂ := Prelude.pairArgs A₂ (Θ₂.pack κs l))
      ⟨⟨rfl, rfl⟩, rfl⟩ hp (EqSubst.pairArgs hA fun v₁ v₂ hv => by
        rw [Telescope.pack_subst₀, Telescope.pack_subst₀]
        exact ValidEqTerm₀.pack hpre hvp hvu l (hΘ v₁ v₂ hv))
      (ts := .cons t (.cons (ts.pack (Θ₁.subst₀ (Subst₀.single t)) κs l) .nil))
      (us := .cons u (.cons (us.pack (Θ₂.subst₀ (Subst₀.single u)) κs l) .nil)) ?_
    refine EqSubst.args_cons_iff.2 ⟨ht, ?_⟩
    show EqSubst sig ι (Context.empty.append (.cons Grade.zero ⟨Grade.one, Grade.one⟩
      ((((Θ₁.pack κs l).rename (Ren.liftN 1 Ren.weaken)).instantiate
        (ps := [⟨.unrestrictedUnrestricted, .unrestrictedUnrestricted⟩])
        (.cons (Term.var₀ .zero) .nil)).subst₀ (Subst₀.single t)) .nil)) _ _
    refine EqSubst.args_cons_iff.2 ⟨e, ?_⟩
    exact (EqSubst.empty_iff _ _).2 trivial


/-! ## Rules of the Telescopes in Sorts -/

/-- `(tel_κ̄ε)` keeps the meaning. -/
theorem ValidEqTelescopeSortsΓ.nil {Γ : Scope} {ctx : Context 0 Γ} (hctx : ValidCtx₀ sig ι ctx) :
    ValidEqTelescopeSortsΓ sig ι ctx .nil .nil [] :=
  ⟨hctx, fun _ _ _ => hctx.distinct⟩

/-- `(tel_κ̄,)` keeps the meaning. -/
theorem ValidEqTelescopeSortsΓ.cons {Γ : Scope} {ps : List Parameter} {ctx : Context 0 Γ}
    {q₁ q₂ : Grade} {p : Parameter} {A₁ A₂ : Term 0 Γ} {Θ₁ Θ₂ : Telescope 0 (.var :: Γ) ps}
    {κ : Universe 0} {κs : List (Universe 0)} (hA : ValidEqTermΓ sig ι ctx A₁ A₂ (.sort κ))
    (hp : κ.quality = .prop → p.usage.mode ≠ .oneOne)
    (hΘ : ValidEqTelescopeSortsΓ sig ι (ctx.var A₁) Θ₁ Θ₂ κs) :
    ValidEqTelescopeSortsΓ sig ι ctx (.cons q₁ p A₁ Θ₁) (.cons q₂ p A₂ Θ₂) (κ :: κs) := by
  refine ⟨hA.1.1, fun σ₁ σ₂ h => ?_⟩
  show (κ.quality = .prop → p.usage.mode ≠ .oneOne) ∧
    ValidEqTerm₀ sig ι (A₁.subst σ₁) (A₂.subst σ₂) (.sort κ) ∧
    ∀ v₁ v₂, ValidEqTerm₀ sig ι v₁ v₂ (A₁.subst σ₁) →
      ValidEqTelescopeSorts₀ sig ι ((Θ₁.subst (Subst.lift σ₁)).subst₀ (Subst₀.single v₁))
        ((Θ₂.subst (Subst.lift σ₂)).subst₀ (Subst₀.single v₂)) κs
  refine ⟨hp, hA.2 σ₁ σ₂ h, fun v₁ v₂ hv => ?_⟩
  rw [Telescope.subst_lift_single, Telescope.subst_lift_single]
  exact hΘ.2 _ _ ((EqSubst.var_iff ctx A₁ _ _).2 ⟨h, hv⟩)

end

end Sic.Core
