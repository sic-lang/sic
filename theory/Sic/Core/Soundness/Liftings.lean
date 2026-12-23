module

public import Sic.Core.Lifting.Extension
public import Sic.Core.Meaning.Levels.Liftings
public import Sic.Core.Soundness.Signature
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Observations
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Nesting.Substitutions
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Equality of the Liftings of Two Types

This module states that the liftings of two types at equal terms are equal types, when the types
hold equal types at their positions and the two liftings give these positions equal types.
The lifting of an instance of a codata type is an instance of the lifted type at the arguments of
this instance, each followed by its own lifting, so that the liftings are equal types when these
arguments are equal ones of the parameters of the lifted type.
The positions of the two types give the equality of their arguments, that of the arguments that no
destructor mentions among them, since `NestPos` carries it under its condition.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig sigT : Signature} {ι : Interpretation} {v : Lifting.Variables}

/-! ## Equal Arguments of a Lifted Type

The context of the parameters of a lifted type gives a motive to each parameter that is lifted,
over the telescope of the parameter and a term of its type. -/

/-- Two substitutions equal in a context extended by a telescope and one more type are, on the types
in this scope, two equal substitutions followed by two equal terms. -/
theorem EqSubst.append_snoc_inv {p : Parameter} (q : Grade) :
    {Γ : Scope} → {ps : List Parameter} → (ctx : Context 0 Γ) → (Θ : Telescope 0 Γ ps) →
      (B : Term 0 (Γ.extend ps.length)) →
      (σ₁ σ₂ : Subst 0 [] (Γ.extend (ps ++ [p]).length)) →
      EqSubst sig ι (ctx.append (Θ.snoc (p := p) q B)) σ₁ σ₂ →
      ∃ (τ₁ τ₂ : Subst 0 [] (Γ.extend ps.length)) (t₁ t₂ : Term 0 []),
        EqSubst sig ι (ctx.append Θ) τ₁ τ₂ ∧ ValidEqTerm₀ sig ι t₁ t₂ (B.subst τ₁) ∧
        (∀ X : Term 0 (.var :: Γ.extend ps.length),
          (Scope.extend_snoc Γ ps p ▸ X).subst σ₁ = X.subst (Subst.snoc (e := .var) τ₁ t₁)) ∧
        (∀ X : Term 0 (.var :: Γ.extend ps.length),
          (Scope.extend_snoc Γ ps p ▸ X).subst σ₂ = X.subst (Subst.snoc (e := .var) τ₂ t₂))
  | Γ, [], ctx, .nil, B, σ₁, σ₂, h => by
    have h' := (EqSubst.var_iff ctx B σ₁ σ₂).1 h
    have he : ∀ σ : Subst 0 [] (.var :: Γ), @Eq (Subst 0 [] (.var :: Γ))
        (Subst.snoc (e := .var) (Subst.tail σ) (σ .zero)) σ :=
      fun σ => Subst.ext fun x => by cases x <;> rfl
    exact ⟨Subst.tail σ₁, Subst.tail σ₂, σ₁ .zero, σ₂ .zero, h'.1, h'.2,
      fun X => congrArg (fun σ : Subst 0 [] (.var :: Γ) => X.subst σ) (he σ₁).symm,
      fun X => congrArg (fun σ : Subst 0 [] (.var :: Γ) => X.subst σ) (he σ₂).symm⟩
  | Γ, _ :: ps, ctx, .cons _ _ A Θ, B, σ₁, σ₂, h =>
    EqSubst.append_snoc_inv q (Γ := .var :: Γ) (ctx.var A) Θ B σ₁ σ₂ h

/-- Equal arguments stay so with an argument that is lifted and its motive. -/
theorem EqSubst.liftedVar_true {Δ₁ : Scope} {as₁' as₂' : InstanceArgs 0 [] Δ₁}
    {params' : Context 0 Δ₁} {A : Term 0 Δ₁} {B₁ B₂ : Term 0 []}
    {B₁' B₂' : Term 0 (Scope.extend [] (Scope.Entry.var.motive).params.length)} (κ : Universe 0)
    (h : EqSubst sig ι params' as₁'.toSubst as₂'.toSubst)
    (hB : ValidEqTerm₀ sig ι B₁ B₂ (A.subst as₁'.toSubst))
    (hB' : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append
      ((Telescope.nil (k := 0) (Γ := [])).snoc (p := Lifting.termParam) .unrestrictedUnrestricted
        B₁)) τ₁ τ₂ →
      ValidEqTerm₀ sig ι (B₁'.subst τ₁) (B₂'.subst τ₂) (.sort κ)) (b : Bool) (hb : b = true)
    (e₁ e₂ : Scope.Entry.var.motive :: .var :: Δ₁ = Scope.liftedCons b .var Δ₁) :
    EqSubst sig ι (Context.liftedVar κ b params' A)
      (e₁ ▸ InstanceArgs.snoc (e := Scope.Entry.var.motive)
        (InstanceArgs.snoc (e := .var) as₁' B₁) B₁').toSubst
      (e₂ ▸ InstanceArgs.snoc (e := Scope.Entry.var.motive)
        (InstanceArgs.snoc (e := .var) as₂' B₂) B₂').toSubst := by
  subst hb
  refine (EqSubst.secondOrder_iff ..).2 ⟨(EqSubst.var_iff ..).2 ⟨h, hB⟩, fun τ₁ τ₂ hτ => ?_⟩
  exact hB' τ₁ τ₂ hτ

/-- Equal arguments stay so with a second-order argument that is lifted and its motive. -/
theorem EqSubst.liftedSecondOrder_true {Δ₁ : Scope} {ps : List Parameter}
    {ψ : ResultOwnership Grade ps.length} {as₁' as₂' : InstanceArgs 0 [] Δ₁}
    {params' : Context 0 Δ₁} {Θ : Telescope 0 Δ₁ ps} {A : Term 0 (Δ₁.extend ps.length)}
    {B₁ B₂ : Term 0 (Scope.extend [] ps.length)}
    {B₁' B₂' : Term 0 (Scope.extend [] ((Scope.Entry.secondOrder ps ψ).motive).params.length)}
    (κ : Universe 0)
    (h : EqSubst sig ι params' as₁'.toSubst as₂'.toSubst)
    (hB : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst as₁'.toSubst)) τ₁ τ₂ →
      ValidEqTerm₀ sig ι (B₁.subst τ₁) (B₂.subst τ₂)
        ((A.subst (Subst.liftN _ as₁'.toSubst)).subst τ₁))
    (hB' : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ.subst as₁'.toSubst).snoc
        (p := Lifting.termParam) .unrestrictedUnrestricted B₁)) τ₁ τ₂ →
      ValidEqTerm₀ sig ι (B₁'.subst τ₁) (B₂'.subst τ₂) (.sort κ)) (b : Bool) (hb : b = true)
    (e₁ e₂ : (Scope.Entry.secondOrder ps ψ).motive :: .secondOrder ps ψ :: Δ₁ =
      Scope.liftedCons b (.secondOrder ps ψ) Δ₁) :
    EqSubst sig ι (Context.liftedSecondOrder κ b params' Θ A ψ)
      (e₁ ▸ InstanceArgs.snoc (e := (Scope.Entry.secondOrder ps ψ).motive)
        (InstanceArgs.snoc (e := .secondOrder ps ψ) as₁' B₁) B₁').toSubst
      (e₂ ▸ InstanceArgs.snoc (e := (Scope.Entry.secondOrder ps ψ).motive)
        (InstanceArgs.snoc (e := .secondOrder ps ψ) as₂' B₂) B₂').toSubst := by
  subst hb
  refine (EqSubst.secondOrder_iff ..).2
    ⟨(EqSubst.secondOrder_iff ..).2 ⟨h, hB⟩, fun τ₁ τ₂ hτ => ?_⟩
  refine hB' τ₁ τ₂ ?_
  have he : (((Θ.rename Ren.weaken).snoc (p := Lifting.termParam) .unrestrictedUnrestricted
      (Var.eta (k := 0) (.zero : Var (.secondOrder ps ψ :: Δ₁) (.secondOrder ps ψ)))).subst
        (InstanceArgs.snoc (e := .secondOrder ps ψ) as₁' B₁).toSubst) =
      (Θ.subst as₁'.toSubst).snoc .unrestrictedUnrestricted B₁ := by
    rw [Telescope.subst_snoc,
      Telescope.subst_rename_of (α := Ren.weaken) (θ' := as₁'.toSubst) (fun _ => rfl)]
    exact congrArg _ (Var.eta_subst (e := .secondOrder ps ψ)
      (InstanceArgs.snoc (e := .secondOrder ps ψ) as₁' B₁).toSubst .zero)
  exact he ▸ hτ

/-- Equal arguments stay so with an argument that is not lifted. -/
theorem EqSubst.liftedVar_false {Δ₁ : Scope} {as₁' as₂' : InstanceArgs 0 [] Δ₁}
    {params' : Context 0 Δ₁} {A : Term 0 Δ₁} {B₁ B₂ : Term 0 []} (κ : Universe 0)
    (h : EqSubst sig ι params' as₁'.toSubst as₂'.toSubst)
    (hB : ValidEqTerm₀ sig ι B₁ B₂ (A.subst as₁'.toSubst)) (b : Bool) (hb : b = false)
    (e₁ e₂ : .var :: Δ₁ = Scope.liftedCons b .var Δ₁) :
    EqSubst sig ι (Context.liftedVar κ b params' A)
      (e₁ ▸ InstanceArgs.snoc (e := .var) as₁' B₁).toSubst
      (e₂ ▸ InstanceArgs.snoc (e := .var) as₂' B₂).toSubst := by
  subst hb
  exact (EqSubst.var_iff ..).2 ⟨h, hB⟩

/-- Equal arguments stay so with a second-order argument that is not lifted. -/
theorem EqSubst.liftedSecondOrder_false {Δ₁ : Scope} {ps : List Parameter}
    {ψ : ResultOwnership Grade ps.length} {as₁' as₂' : InstanceArgs 0 [] Δ₁}
    {params' : Context 0 Δ₁} {Θ : Telescope 0 Δ₁ ps} {A : Term 0 (Δ₁.extend ps.length)}
    {B₁ B₂ : Term 0 (Scope.extend [] ps.length)} (κ : Universe 0)
    (h : EqSubst sig ι params' as₁'.toSubst as₂'.toSubst)
    (hB : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst as₁'.toSubst)) τ₁ τ₂ →
      ValidEqTerm₀ sig ι (B₁.subst τ₁) (B₂.subst τ₂)
        ((A.subst (Subst.liftN _ as₁'.toSubst)).subst τ₁)) (b : Bool) (hb : b = false)
    (e₁ e₂ : .secondOrder ps ψ :: Δ₁ = Scope.liftedCons b (.secondOrder ps ψ) Δ₁) :
    EqSubst sig ι (Context.liftedSecondOrder κ b params' Θ A ψ)
      (e₁ ▸ InstanceArgs.snoc (e := .secondOrder ps ψ) as₁' B₁).toSubst
      (e₂ ▸ InstanceArgs.snoc (e := .secondOrder ps ψ) as₂' B₂).toSubst := by
  subst hb
  exact (EqSubst.secondOrder_iff ..).2 ⟨h, hB⟩

theorem Scope.lifted_cons_true {S : List Nat} {a : Scope.Entry} {Δ X : Scope}
    (hb : decide (Δ.length ∈ S) = true) (e : a.motive :: a :: X = Scope.lifted S (a :: Δ)) :
    X = Δ.lifted S := by
  simp only [Scope.lifted, hb, Scope.liftedCons] at e
  exact (List.cons.inj (List.cons.inj e).2).2

theorem Scope.lifted_cons_false {S : List Nat} {a : Scope.Entry} {Δ X : Scope}
    (hb : decide (Δ.length ∈ S) = false) (e : a :: X = Scope.lifted S (a :: Δ)) :
    X = Δ.lifted S := by
  simp only [Scope.lifted, hb, Scope.liftedCons] at e
  exact (List.cons.inj e).2

/-- Equal arguments that vary, followed by equal terms, are equal arguments of the parameters of a
lifting that vary. -/
theorem EqSubst.withVarying_snocVarying :
    {Δ : Scope} → (n : Nat) → {params : Context 0 (Δ.extend n)} →
      {as₁ as₂ : InstanceArgs 0 [] (Δ.extend n)} →
      EqSubst sig ι params as₁.toSubst as₂.toSubst →
      ⦃Δ₁ : Scope⦄ → ⦃params₁ : Context 0 Δ₁⦄ → ⦃as₁' as₂' : InstanceArgs 0 [] Δ₁⦄ →
      ⦃β : Ren Δ₁ Δ⦄ → EqSubst sig ι params₁ as₁'.toSubst as₂'.toSubst →
      (∀ {a} (x : Var Δ a), as₁'.toSubst (β x) = (as₁.uniform n).toSubst x) →
      (A : Term 0 (Δ₁.extend n)) → (t₁ t₂ : Term 0 []) →
      ValidEqTerm₀ sig ι t₁ t₂ (A.subst (as₁'.withVarying (as₁.varying n)).toSubst) →
        EqSubst sig ι (params₁.snocVarying (((params.split n).2).rename β) A)
          (as₁'.withVarying ((as₁.varying n).snocVarying t₁)).toSubst
          (as₂'.withVarying ((as₂.varying n).snocVarying t₂)).toSubst
  | _, 0, _, _, _, _, _, _, _, _, _, h', _, _, _, _, ht => (EqSubst.var_iff ..).2 ⟨h', ht⟩
  | Δ, n + 1, params, as₁, as₂, h, Δ₁, params₁, as₁', as₂', β, h', hc, A, t₁, t₂, ht => by
    have hu := (EqSubst.split_varying (Δ := .var :: Δ) n _ h).1
    have ih := EqSubst.withVarying_snocVarying (Δ := .var :: Δ) n h
    unfold InstanceArgs.uniform at hu hc ih
    unfold InstanceArgs.varying at ht ih ⊢
    simp only [InstanceArgs.split, Context.split] at hc ht ⊢
    generalize InstanceArgs.split (Δ := .var :: Δ) n as₁ = p₁ at hu hc ht ih ⊢
    generalize InstanceArgs.split (Δ := .var :: Δ) n as₂ = p₂ at hu ih ⊢
    generalize Context.split (Δ := .var :: Δ) n params = q at hu ih ⊢
    obtain ⟨as₁₀, bs₁⟩ := p₁
    obtain ⟨as₂₀, bs₂⟩ := p₂
    obtain ⟨c, Θ⟩ := q
    cases as₁₀ with
    | snoc as₁₀ b₁ =>
    cases as₂₀ with
    | snoc as₂₀ b₂ =>
      cases c with
      | var c B =>
        have hb := ((EqSubst.var_iff c B _ _).1 hu).2
        have hb' : ValidEqTerm₀ sig ι b₁ b₂ ((B.rename β).subst as₁'.toSubst) := by
          rw [Term.subst_rename_of (θ' := as₁₀.toSubst) hc B]
          exact hb
        exact ih (params₁ := params₁.var (B.rename β))
          (as₁' := .snoc (e := .var) as₁' b₁) (as₂' := .snoc (e := .var) as₂' b₂)
          (β := Ren.lift β) ((EqSubst.var_iff ..).2 ⟨h', hb'⟩)
          (fun x => match x with
            | .zero => rfl
            | .succ x => hc x) A t₁ t₂ ht

/-! ## Liftings at Equal Terms

The first type is lifted in the signature that types the terms, whose entries have a meaning, and
the second one in that of the meaning, which has these entries: a rule of the recursors has the
lifting of its own types from its typing, and that of the types equal to them from their
computation. -/

/-- The liftings of the types `A₁` and `A₂` by `ρ₁`, in the signature `sigT`, and by `ρ₂`, in `sig`,
at the nesting `ν`, at equal terms are equal types. -/
def Term.LiftsEq (sigT sig : Signature) (ι : Interpretation) (v : Lifting.Variables)
    (ρ₁ ρ₂ : Lifting 0 [] []) (ν : Nest Name) (A₁ A₂ : Term 0 []) : Prop :=
  ∀ t₁ t₂ A₁' A₂' m₁ m₂, Term.Lifts sigT v ρ₁ ν t₁ A₁ A₁' m₁ → Term.Lifts sig v ρ₂ ν t₂ A₂ A₂' m₂ →
    ValidEqTerm₀ sig ι t₁ t₂ A₁ → ValidEqTerm₀ sig ι A₁' A₂' (.sort ⟨v.quality, m₁.level⟩)

/-- The lifting of a type under a binder, at the variable of this binder, gives that of the type at
closed terms. -/
theorem Term.Lifts.subst_binder {ρ : Lifting 0 [] []} {n : Nat} {ν : Nest Name}
    {B : Term 0 (Scope.extend [] n)} {B' : Term 0 (.var :: Scope.extend [] n)}
    {m : Lifting.Result 0} (ps : List Parameter) (hn : ps.length = n)
    (h : Term.Lifts sig v (ρ.liftN n).weaken ν (.var₀ .zero) B B' m)
    (τ : Subst 0 [] (Scope.extend [] n)) (t : Term 0 []) :
    Term.Lifts sig v ρ ν t (B.subst τ) (B'.subst (Subst.snoc (e := .var) τ t)) m := by
  subst hn
  obtain ⟨ts, rfl⟩ := Subst.exists_args ps @τ
  exact h.subst ((Lifting.Substitutes.closedArgs ρ ts).ofSnoc (e := .var) t)

theorem Term.rename_closed {ρ : Lifting 0 [] []} (n : Nat) (B : Term 0 (Scope.extend [] n)) :
    B.rename (Ren.liftN n ρ.ren) = B :=
  Term.rename_id_of (Ren.liftN_id_of n (α := ρ.ren) fun {a} (x : Var [] a) => nomatch x) B

/-- The liftings of equal arguments are equal arguments of the parameters of the lifted type, at the
positions `S` of the lifted parameters and at their motives `mv`, when the liftings of the arguments
at their own nestings are equal types, those of a second-order one at equal arguments of its
telescope. -/
theorem InstanceArgs.Lifts.eqSubst {ρ₁ ρ₂ : Lifting 0 [] []} :
    {νs : List (Nest Name)} → {Δ : Scope} → {as₁ as₂ : InstanceArgs 0 [] Δ} →
      {S₁ S₂ : List Nat} → {ms₁ ms₂ : List (Lifting.Result 0)} → {Δ₁' Δ₂' : Scope} →
      {as₁' : InstanceArgs 0 [] Δ₁'} → {as₂' : InstanceArgs 0 [] Δ₂'} →
      InstanceArgs.Lifts sigT v ρ₁ νs as₁ S₁ ms₁ as₁' →
      InstanceArgs.Lifts sig v ρ₂ νs as₂ S₂ ms₂ as₂' →
      ∀ (params : Context 0 Δ), EqSubst sig ι params as₁.toSubst as₂.toSubst →
      (∀ x : Var Δ .var, Term.LiftsEq sigT sig ι v ρ₁ ρ₂ (Nesting.ofArgs νs x) (as₁.toSubst x)
        (as₂.toSubst x)) →
      (∀ (ps : List Parameter) (ψ : ResultOwnership Grade ps.length)
        (X : Var Δ (.secondOrder ps ψ)) (Θ : Telescope 0 Δ ps) (A : Term 0 (Δ.extend ps.length)),
        params.SecondOrderIn X Θ A → ∀ τ₁ τ₂,
          EqSubst sig ι (Context.empty.append (Θ.subst as₁.toSubst)) τ₁ τ₂ →
          Term.LiftsEq sigT sig ι v ρ₁ ρ₂ (Nesting.ofArgs νs X) ((as₁.toSubst X).subst τ₁)
            ((as₂.toSubst X).subst τ₂)) →
      ∀ (S : List Nat) (mv : Nat → Lifting.Result 0),
        (∀ i, i < Δ.length → (i ∈ S ↔ i ∈ S₁)) →
        (∀ j (h₁ : j < S₁.length) (h₂ : j < ms₁.length), mv S₁[j] = ms₁[j]) →
        ∀ (e₁ : Δ₁' = Δ.lifted S) (e₂ : Δ₂' = Δ.lifted S),
          EqSubst sig ι (params.lifted S v.quality mv) (e₁ ▸ as₁').toSubst (e₂ ▸ as₂').toSubst
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, h₂, .empty, _, _, _, _, _, _, _, _, _ => by
    cases h₂
    exact (EqSubst.empty_iff _ _).2 trivial
  | _, _, _, _, _, _, _, _, _, _, _, _, .lifted (a := a) (Δ := Δ₀) (S := S₁) (ms := ms₁) (m := l)
      has₁ hB₁, h₂, params, heq, hvar, hso, S, mv, hS, hlv, e₁, e₂ => by
    have hρ₁ : ∀ {a} (x : Var [] a), ρ₁.motive x = none := fun x => nomatch x
    have hρ₂ : ∀ {a} (x : Var [] a), ρ₂.motive x = none := fun x => nomatch x
    cases h₂ with
    | absent _ _ hn => exact (hB₁.not_avoidsLifted hn (Term.avoidsLifted_of_none hρ₁ _ _)).elim
    | lifted has₂ hB₂ =>
      have hlen := has₁.length_eq
      have hS' : ∀ i, i < Δ₀.length → (i ∈ S ↔ i ∈ S₁) := fun i hi =>
        (hS i (Nat.lt_succ_of_lt hi)).trans
          ⟨fun h => (List.mem_append.1 h).elim id fun h' =>
            absurd (List.mem_singleton.1 h') (Nat.ne_of_lt hi), List.mem_append_left _⟩
      have hlv' : ∀ j (h₁ : j < S₁.length) (h₂ : j < ms₁.length), mv S₁[j] = ms₁[j] :=
        fun j h₁ h₂ => by
          have h := hlv j (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
          rwa [List.getElem_append_left h₁, List.getElem_append_left h₂] at h
      have hl : mv Δ₀.length = l := by
        have h := hlv S₁.length (by simp) (by simp [hlen])
        simpa [hlen] using h
      have hb : decide (Δ₀.length ∈ S) = true :=
        decide_eq_true ((hS _ (Nat.lt_succ_self _)).2 (List.mem_append_right _ (.head _)))
      obtain ⟨hΔ₁, hi₁⟩ := has₁.instantiates hρ₁ S mv hS' hlv'
      have hc := fun {a} (x : Var Δ₀ a) => (hi₁.ren x).trans (Term.rename_closed _ _)
      cases hΔ₁
      cases Scope.lifted_cons_true hb e₂
      cases params with
      | var params₀ A =>
        have heq' := (EqSubst.var_iff params₀ A _ _).1 heq
        have ih := InstanceArgs.Lifts.eqSubst has₁ has₂ params₀ heq'.1
          (fun x => Nesting.ofArgs_succ _ x ▸ hvar (.succ x))
          (fun ps ψ X Θ A hX τ₁ τ₂ hτ => Nesting.ofArgs_succ _ X ▸
            hso ps ψ (.succ X) _ _ (.succVar hX) τ₁ τ₂ (by
              rw [Telescope.subst_rename_of (α := Ren.weaken) (fun _ => rfl)]; exact hτ))
          S mv hS' hlv' rfl rfl
        refine EqSubst.liftedVar_true _ ih ?_ ?_ _ hb _ _
        · rw [Term.rename_closed, Term.rename_closed, Term.subst_rename_of (θ' := _) hc]
          exact heq'.2
        · intro τ₁ τ₂ hτ
          obtain ⟨σ₁, σ₂, t₁, t₂, hσ, ht, h₁, h₂⟩ :=
            EqSubst.append_snoc_inv _ .empty .nil _ _ _ hτ
          erw [h₁, h₂]
          have hL₁ := hB₁.subst_binder [] rfl σ₁ t₁
          have hL₂ := hB₂.subst_binder [] rfl σ₂ t₂
          have hz := hvar .zero
          rw [Nesting.ofArgs_zero] at hz
          have hid : ∀ (σ : Subst 0 [] []) (B : Term 0 []), B.subst σ = B := fun σ B =>
            Term.subst_id_of (fun {a} (x : Var [] a) => nomatch x) B
          rw [Term.rename_closed] at ht
          erw [hid] at ht hL₁ hL₂
          exact hl ▸ hz _ _ _ _ _ _ hL₁ hL₂ ht
      | secondOrder params₀ Θ A ψ =>
        have heq' := (EqSubst.secondOrder_iff params₀ Θ A ψ _ _).1 heq
        have ih := InstanceArgs.Lifts.eqSubst has₁ has₂ params₀ heq'.1
          (fun x => Nesting.ofArgs_succ _ x ▸ hvar (.succ x))
          (fun ps ψ X Θ A hX τ₁ τ₂ hτ => Nesting.ofArgs_succ _ X ▸
            hso ps ψ (.succ X) _ _ (.succSecondOrder hX) τ₁ τ₂ (by
              rw [Telescope.subst_rename_of (α := Ren.weaken) (fun _ => rfl)]; exact hτ))
          S mv hS' hlv' rfl rfl
        refine EqSubst.liftedSecondOrder_true _ ih ?_ ?_ _ hb _ _
        · intro τ₁ τ₂ hτ
          rw [Term.rename_closed, Term.rename_closed,
            Term.subst_rename_of (Subst.liftN_rename_of _ hc)]
          rw [Telescope.subst_rename_of hc] at hτ
          exact heq'.2 τ₁ τ₂ hτ
        · intro τ₁ τ₂ hτ
          obtain ⟨σ₁, σ₂, t₁, t₂, hσ, ht, h₁, h₂⟩ :=
            EqSubst.append_snoc_inv _ .empty _ _ _ _ hτ
          erw [h₁, h₂]
          have hL₁ := hB₁.subst_binder _ rfl σ₁ t₁
          have hL₂ := hB₂.subst_binder _ rfl σ₂ t₂
          rw [Telescope.subst_rename_of hc] at hσ
          have hz := hso _ ψ .zero _ _ .zero σ₁ σ₂ (by
            rw [Telescope.subst_rename_of (α := Ren.weaken) (fun _ => rfl)]; exact hσ)
          rw [Nesting.ofArgs_zero] at hz
          rw [Term.rename_closed] at ht
          exact hl ▸ hz _ _ _ _ _ _ hL₁ hL₂ ht
  | _, _, _, _, _, _, _, _, _, _, _, _, .absent (Δ := Δ₀) has₁ _ hn, h₂, params, heq, hvar, hso, S,
      mv, hS, hlv, e₁, e₂ => by
    have hρ₁ : ∀ {a} (x : Var [] a), ρ₁.motive x = none := fun x => nomatch x
    have hρ₂ : ∀ {a} (x : Var [] a), ρ₂.motive x = none := fun x => nomatch x
    cases h₂ with
    | lifted _ hB₂ => exact (hB₂.not_avoidsLifted hn (Term.avoidsLifted_of_none hρ₂ _ _)).elim
    | absent has₂ _ _ =>
      have hS' := fun i (hi : i < Δ₀.length) => hS i (Nat.lt_succ_of_lt hi)
      have hb : decide (Δ₀.length ∈ S) = false := decide_eq_false fun h =>
        Nat.lt_irrefl _ (has₁.lt _ ((hS _ (Nat.lt_succ_self _)).1 h))
      obtain ⟨hΔ₁, hi₁⟩ := has₁.instantiates hρ₁ S mv hS' hlv
      have hc := fun {a} (x : Var Δ₀ a) => (hi₁.ren x).trans (Term.rename_closed _ _)
      cases hΔ₁
      cases Scope.lifted_cons_false hb e₂
      cases params with
      | var params₀ A =>
        have heq' := (EqSubst.var_iff params₀ A _ _).1 heq
        have ih := InstanceArgs.Lifts.eqSubst has₁ has₂ params₀ heq'.1
          (fun x => Nesting.ofArgs_succ _ x ▸ hvar (.succ x))
          (fun ps ψ X Θ A hX τ₁ τ₂ hτ => Nesting.ofArgs_succ _ X ▸
            hso ps ψ (.succ X) _ _ (.succVar hX) τ₁ τ₂ (by
              rw [Telescope.subst_rename_of (α := Ren.weaken) (fun _ => rfl)]; exact hτ))
          S mv hS' hlv rfl rfl
        refine EqSubst.liftedVar_false _ ih ?_ _ hb _ _
        rw [Term.rename_closed, Term.rename_closed, Term.subst_rename_of (θ' := _) hc]
        exact heq'.2
      | secondOrder params₀ Θ A ψ =>
        have heq' := (EqSubst.secondOrder_iff params₀ Θ A ψ _ _).1 heq
        have ih := InstanceArgs.Lifts.eqSubst has₁ has₂ params₀ heq'.1
          (fun x => Nesting.ofArgs_succ _ x ▸ hvar (.succ x))
          (fun ps ψ X Θ A hX τ₁ τ₂ hτ => Nesting.ofArgs_succ _ X ▸
            hso ps ψ (.succ X) _ _ (.succSecondOrder hX) τ₁ τ₂ (by
              rw [Telescope.subst_rename_of (α := Ren.weaken) (fun _ => rfl)]; exact hτ))
          S mv hS' hlv rfl rfl
        refine EqSubst.liftedSecondOrder_false _ ih ?_ _ hb _ _
        intro τ₁ τ₂ hτ
        rw [Term.rename_closed, Term.rename_closed,
          Term.subst_rename_of (Subst.liftN_rename_of _ hc)]
        rw [Telescope.subst_rename_of hc] at hτ
        exact heq'.2 τ₁ τ₂ hτ

theorem Context.SecondOrderIn.of_split (n : Nat) {Δ : Scope} {params : Context 0 (Δ.extend n)}
    {ps : List Parameter} {ψ : ResultOwnership Grade ps.length} {X : Var Δ (.secondOrder ps ψ)}
    {Θ : Telescope 0 Δ ps} {A : Term 0 (Δ.extend ps.length)}
    (h : (params.split n).1.SecondOrderIn X Θ A) :
    ∃ A', params.SecondOrderIn (X.weakenN n) (Θ.rename (Ren.weakenN n)) A' := by
  induction n generalizing Δ with
  | zero => exact ⟨A, (Telescope.rename_id_of (α := Ren.weakenN 0) (fun _ => rfl) Θ).symm ▸ h⟩
  | succ n ih =>
    have ih := ih (Δ := .var :: Δ) (params := params) (X := .succ X)
      (Θ := Θ.rename Ren.weaken) (A := A.rename (Ren.liftN _ Ren.weaken))
    simp only [Context.split] at h
    generalize Context.split (Δ := .var :: Δ) n params = q at ih h
    obtain ⟨c, Θ'⟩ := q
    cases c with
    | var c B =>
      obtain ⟨A', hA'⟩ := ih (.succVar h)
      rw [Telescope.rename_rename_of (fun _ => rfl)] at hA'
      exact ⟨A', hA'⟩

/-- The liftings, at equal terms, of two instances of a codata type at levels of the same values are
instances of its lifting, which the signature declares, at the same qualities and grades, at levels
of the same values and at equal arguments of its parameters, when the arguments of the two instances
are equal and the liftings of these arguments are equal types at equal terms.
The arguments are instances of the same declared types down to the positions of their nestings, as
the levels of the lifted types ask. -/
theorem Term.Lifts.codata_eqSubst (hd : sig.Distinct)
    (hent : sig.ValidEntries ι sigT)
    {ρ₁ ρ₂ : Lifting 0 [] []} (hρ : ρ₁.SameBlockResults ρ₂) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest Name)} (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls₁ ps)
    (hadm : decl.constraint hI.inst) (hls : Level.ListEquiv ls₁ ls₂)
    (hs : as₁.SameHeads Level.ListEquiv νs as₂)
    (heq : EqSubst sig ι hI.params as₁.toSubst as₂.toSubst)
    (hvar : ∀ x : Var decl.scope .var,
      (as₁.toSubst x).SameHeads Level.ListEquiv (Nesting.ofArgs νs x) (as₂.toSubst x) →
      Term.LiftsEq sigT sig ι v ρ₁ ρ₂ (Nesting.ofArgs νs x) (as₁.toSubst x) (as₂.toSubst x))
    (hso : ∀ (ps : List Parameter) (ψ : ResultOwnership Grade ps.length)
      (X : Var decl.scope (.secondOrder ps ψ)) (Θ : Telescope 0 decl.scope ps)
      (A : Term 0 (decl.scope.extend ps.length)), hI.params.SecondOrderIn X Θ A →
      ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst as₁.toSubst)) τ₁ τ₂ →
        ((as₁.toSubst X).subst τ₁).SameHeads Level.ListEquiv (Nesting.ofArgs νs X)
          ((as₂.toSubst X).subst τ₂) →
        Term.LiftsEq sigT sig ι v ρ₁ ρ₂ (Nesting.ofArgs νs X) ((as₁.toSubst X).subst τ₁)
          ((as₂.toSubst X).subst τ₂)) {t₁ t₂ A₁' A₂' : Term 0 []}
    {m₁ m₂ : Lifting.Result 0}
    (hL₁ : Term.Lifts sigT v ρ₁ (.inst νs) t₁ (.inst D qs ls₁ ps as₁) A₁' m₁)
    (hL₂ : Term.Lifts sig v ρ₂ (.inst νs) t₂ (.inst D qs ls₂ ps as₂) A₂' m₂)
    (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls₁ ps as₁)) :
    ∃ (S : List Nat) (nms : List Name) (body : decl.LiftingBody S nms) (ls₁' ls₂' : List (Level 0))
      (ps' : List Grade) (as₁' as₂' : InstanceArgs 0 [] (decl.lifting D S nms body).scope),
      .typeDeclaration (decl.lifting D S nms body) ∈ sigT ∧
      ∃ hI' : (decl.lifting D S nms body).AsMany (qs ++ [v.quality]) ls₁' ps',
        A₁' = .inst (Lifting.name D S) (qs ++ [v.quality]) ls₁' ps' as₁' ∧
        A₂' = .inst (Lifting.name D S) (qs ++ [v.quality]) ls₂' ps' as₂' ∧
        (decl.lifting D S nms body).constraint hI'.inst ∧ Level.ListEquiv ls₁' ls₂' ∧
        EqSubst sig ι hI'.params as₁'.toSubst as₂'.toSubst ∧ hI'.sort = ⟨v.quality, m₁.level⟩ := by
  have hρ₁ : ∀ {a} (x : Var [] a), ρ₁.motive x = none := fun x => nomatch x
  have hρ₂ : ∀ {a} (x : Var [] a), ρ₂.motive x = none := fun x => nomatch x
  have hsub : ∀ decl, .typeDeclaration decl ∈ sigT → .typeDeclaration decl ∈ sig :=
    fun _ h => (hent _ h).1
  have hDn : D ∈ decl.names := h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1
  have hI₂ : decl.AsMany qs _ ps := ⟨hI.toAsMany, hls.length_eq.symm.trans hI.levels⟩
  obtain ⟨S, ms₁, Δ₁', as₁', rfl, hasT, hm₁, nms, body, hLm⟩ := hL₁.inst_inv hd hsub h.1 hDn hI
  obtain ⟨_, ms₂, Δ₂', as₂', rfl, has₂, hm₂, _, _, hLm₂⟩ :=
    hL₂.inst_inv hd (fun _ h => h) h.1 hDn hI₂
  have has₁ := hasT.ofTypeDeclarations hsub
  have hLm₁ := hsub _ hLm
  obtain rfl := InstanceArgs.Lifts.positions_eq hρ₁ hρ₂ has₁ has₂
  have hms := has₁.results_listEquiv hd has₂ hρ₁ hρ₂ hρ (hs.uniform decl.varying)
  have he := Entry.typeDeclaration.inj (hd.entry_unique hLm₁ hLm₂
    TypeDeclaration.name_mem_lifting_names TypeDeclaration.name_mem_lifting_names)
  obtain rfl := TypeDeclaration.lifting_destructors he
  obtain rfl := TypeDeclaration.lifting_body he
  have hlen := has₁.length_eq
  have hlen₂ := has₂.length_eq
  have hqp' := hI.toAsMany.lifting v hlen
  have hqp₂ := hI.toAsMany.lifting v hlen₂
  have hIL := hI.lifted D nms body v hlen
  let I' : Instance (decl.sorts + 1) (decl.liftingGrades S) := hqp'.inst
  let mv := fun i => (decl.liftingMotive S I' i).substLevels
      ((ls₁ ++ ms₁.map (·.level)).getFin (hI.length_lifted hlen))
  have hmv : ∀ j (h₁ : j < S.length) (h₂ : j < ms₁.length), mv S[j] = ms₁[j] :=
    fun j h₁ h₂ => TypeDeclaration.liftingMotive_inst has₁.nodup hI hlen j h₁ h₂
  obtain ⟨hΔ₁, hi₁⟩ := has₁.instantiates hρ₁ S mv (fun _ _ => Iff.rfl) hmv
  obtain ⟨hΔ₂, -⟩ := has₂.instantiates hρ₂ S
    (fun i => (decl.liftingMotive S hqp₂.inst i).substLevels
      ((_ ++ ms₂.map (·.level)).getFin (hI₂.length_lifted hlen₂))) (fun _ _ => Iff.rfl)
    (fun j h₁ h₂ => TypeDeclaration.liftingMotive_inst has₂.nodup hI₂ hlen₂ j h₁ h₂)
  cases hΔ₁
  cases hΔ₂
  have hargs := hasT.eqSubst has₂ _ (EqSubst.split_varying decl.varying _ heq).1
    (fun x => by
      have hs' := InstanceArgs.SameHeads.toSubst hs _ (x.weakenN decl.varying)
      have h' := hvar (x.weakenN decl.varying) hs'
      rw [Nesting.ofArgs_weakenN, ← InstanceArgs.toSubst_uniform,
        ← InstanceArgs.toSubst_uniform] at h'
      exact h')
    (fun ps' ψ X Θ A hX τ₁ τ₂ hτ => by
      obtain ⟨A', hX'⟩ := Context.SecondOrderIn.of_split decl.varying hX
      have hs' := InstanceArgs.SameHeads.toSubst hs _ (X.weakenN decl.varying)
      have h' := hso ps' ψ (X.weakenN decl.varying) _ A' hX' τ₁ τ₂ (by
        rw [Telescope.subst_rename_of (α := Ren.weakenN decl.varying)
          (θ' := (as₁.uniform decl.varying).toSubst)
          (fun x => (InstanceArgs.toSubst_uniform _ _ x).symm)]
        exact hτ) (hs'.subst _ _)
      rw [Nesting.ofArgs_weakenN, ← InstanceArgs.toSubst_uniform,
        ← InstanceArgs.toSubst_uniform] at h'
      exact h')
    S mv (fun _ _ => Iff.rfl) hmv rfl rfl
  have hlift := hI.lifted_inst hqp'
  have hadm' : decl.constraint I'.lifted := hlift ▸ hadm
  have hc' : ∀ {a} (x : Var decl.uniformScope a),
      as₁'.toSubst ((decl.liftingUniform S I').ren x) =
        (as₁.uniform decl.varying).toSubst x := fun x => by
    rw [TypeDeclaration.liftingUniform, Lifting.base_ren S (decl.liftingMotive S I') mv]
    exact (hi₁.ren x).trans (Term.rename_closed _ _)
  have hid : ∀ (ρ : Lifting 0 [] []) {ps : List Parameter} (ts : Args 0 [] ps),
      ts.rename ρ.ren = ts :=
    fun ρ _ ts => Args.rename_id_of (fun {a} (x : Var [] a) => nomatch x) ts
  rw [hid, hid, hm₁]
  have e₀ : ((InstanceArgs.identity (k := 0) decl.scope).rename
        ((decl.liftingUniform S I').liftN decl.varying).ren).subst
      (as₁'.withVarying (as₁.varying decl.varying)).toSubst = as₁ :=
    InstanceArgs.toSubst_inj fun x => by
      have hc'' : ∀ {a} (x : Var decl.uniformScope a),
          as₁'.toSubst ((decl.liftingUniform S I').ren x) =
            ((as₁.uniform decl.varying).toSubst x).rename (Ren.liftN a.params.length ρ₁.ren) :=
        fun x => (hc' x).trans (Term.rename_closed _ _).symm
      have h' := InstanceArgs.toSubst_withVarying_liftN ρ₁.ren hc'' (as₁.varying decl.varying) x
      rw [hid, InstanceArgs.withVarying_split, Term.rename_closed] at h'
      rw [InstanceArgs.subst_rename_of (θ' := fun y =>
          (as₁'.withVarying (as₁.varying decl.varying)).toSubst
            (((decl.liftingUniform S I').liftN decl.varying).ren y))
          (fun _ => rfl),
        InstanceArgs.identity_subst, Lifting.liftN_ren]
      exact h'
  have ht' : ValidEqTerm₀ sig ι t₁ t₂
      (Term.subst (as₁'.withVarying (as₁.varying decl.varying)).toSubst
        (Term.substLevels ((ls₁ ++ ms₁.map (·.level)).getFin (hI.length_lifted hlen))
          (decl.liftedInstance D S.length I'.lifted
            ((InstanceArgs.identity decl.scope).rename
              ((decl.liftingUniform S I').liftN decl.varying).ren)))) := by
    rw [hlift, decl.liftedInstance_substLevels D hI (hI.length_lifted hlen),
      InstanceArgs.substLevels_rename, InstanceArgs.identity_substLevels]
    show ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls₁ ps _)
    rw [e₀]
    exact ht
  have hP := Context.split_substLevels
    ((ls₁ ++ ms₁.map (·.level)).getFin (hI.length_lifted hlen)) decl.varying
    ((decl.params I'.lifted).substLevels (Level.lifted S.length))
  have hP₁ : ((((decl.params I'.lifted).substLevels (Level.lifted S.length)).substLevels
        ((ls₁ ++ ms₁.map (·.level)).getFin (hI.length_lifted hlen))).split decl.varying).1 =
      ((((decl.params I'.lifted).substLevels (Level.lifted S.length)).split
        decl.varying).1.substLevels
          ((ls₁ ++ ms₁.map (·.level)).getFin (hI.length_lifted hlen))) :=
    congrArg Prod.fst hP
  have hP₂ : ((((decl.params I'.lifted).substLevels (Level.lifted S.length)).substLevels
        ((ls₁ ++ ms₁.map (·.level)).getFin (hI.length_lifted hlen))).split decl.varying).2 =
      ((((decl.params I'.lifted).substLevels (Level.lifted S.length)).split
        decl.varying).2.substLevels
          ((ls₁ ++ ms₁.map (·.level)).getFin (hI.length_lifted hlen))) :=
    congrArg Prod.snd hP
  have hPI : ((decl.params I'.lifted).substLevels (Level.lifted S.length)).substLevels
      ((ls₁ ++ ms₁.map (·.level)).getFin (hI.length_lifted hlen)) = hI.params := by
    rw [hlift, Context.substLevels_substLevels,
      Level.lifted_subst ls₁ (ms₁.map fun m : Lifting.Result 0 => m.level) hI.levels
        (hI.length_lifted hlen)]
  have hargs' : EqSubst sig ι (Context.substLevels
        ((ls₁ ++ ms₁.map (·.level)).getFin (hI.length_lifted hlen)) (decl.liftingParams D S I'))
      (as₁'.withVarying ((as₁.varying decl.varying).snocVarying t₁)).toSubst
      (as₂'.withVarying ((as₂.varying decl.varying).snocVarying t₂)).toSubst := by
    rw [TypeDeclaration.liftingParams, Context.snocVarying_substLevels,
      Context.lifted_substLevels, Telescope.substLevels_rename, ← hP₁, ← hP₂, hPI,
        Instance.AsMany.sorts_last_inst hqp']
    exact EqSubst.withVarying_snocVarying decl.varying heq hargs hc' _ t₁ t₂ ht'
  refine ⟨S, nms, body, _, _, _, _, _, hLm, hIL, rfl, ?_, hadm', hls.append hms.levels, hargs', ?_⟩
  · rw [Lifting.Variables.grades, Lifting.Variables.grades, hms.grades]
    rfl
  · rw [← decl.liftingSort_substLevels S hI ((List.length_map _).trans hlen) hqp'
      (hI.length_lifted hlen)]
    rfl

/-- The liftings of two instances of a codata type at levels of the same values are equal types at
equal terms, under the premises that make their arguments equal ones of the parameters of the lifted
type. -/
theorem Term.LiftsEq.codata (hd : sig.Distinct)
    (hent : sig.ValidEntries ι sigT)
    {ρ₁ ρ₂ : Lifting 0 [] []} (hρ : ρ₁.SameBlockResults ρ₂) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    {νs : List (Nest Name)} (h : sig.HasCodataType D decl T) (hI : decl.AsMany qs ls₁ ps)
    (hadm : decl.constraint hI.inst) (hls : Level.ListEquiv ls₁ ls₂)
    (hs : as₁.SameHeads Level.ListEquiv νs as₂)
    (heq : EqSubst sig ι hI.params as₁.toSubst as₂.toSubst)
    (hvar : ∀ x : Var decl.scope .var,
      (as₁.toSubst x).SameHeads Level.ListEquiv (Nesting.ofArgs νs x) (as₂.toSubst x) →
      Term.LiftsEq sigT sig ι v ρ₁ ρ₂ (Nesting.ofArgs νs x) (as₁.toSubst x) (as₂.toSubst x))
    (hso : ∀ (ps : List Parameter) (ψ : ResultOwnership Grade ps.length)
      (X : Var decl.scope (.secondOrder ps ψ)) (Θ : Telescope 0 decl.scope ps)
      (A : Term 0 (decl.scope.extend ps.length)), hI.params.SecondOrderIn X Θ A →
      ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst as₁.toSubst)) τ₁ τ₂ →
        ((as₁.toSubst X).subst τ₁).SameHeads Level.ListEquiv (Nesting.ofArgs νs X)
          ((as₂.toSubst X).subst τ₂) →
        Term.LiftsEq sigT sig ι v ρ₁ ρ₂ (Nesting.ofArgs νs X) ((as₁.toSubst X).subst τ₁)
          ((as₂.toSubst X).subst τ₂)) :
    Term.LiftsEq sigT sig ι v ρ₁ ρ₂ (.inst νs) (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) := by
  intro t₁ t₂ A₁' A₂' m₁ m₂ hL₁ hL₂ ht
  obtain ⟨S, _, _, _, _, _, _, _, hLm, hI', rfl, rfl, hadm', hls', has, hκ⟩ :=
    hL₁.codata_eqSubst hd hent hρ h hI hadm hls hs heq hvar hso hL₂ ht
  have ⟨hmem, hv, _⟩ := hent _ hLm
  rw [← hκ]
  exact (ValidEqTerm₀.codataInst hd (Signature.hasCodataType_lifting hmem) hv hI' hadm'
    has).levelEquiv (Term.LevelEquiv.refl _)
      (.inst _ _ _ hls' (InstanceArgs.LevelEquiv.refl _)) (Term.LevelEquiv.refl _)

/-- The equality of the liftings of two types, `NestPos.liftsEq`, where `f` gives the types of the
block at the objects of the nestings. -/
theorem NestPos.liftsEq_map (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hent : sig.ValidEntries ι sigT)
    {ρ₁ ρ₂ : Lifting 0 [] []} (hρ : ρ₁.SameBlockResults ρ₂) :
    {α : Type} → {E : α → Term 0 [] → Term 0 [] → Prop} → (f : α → Name) →
      (∀ a A₁ A₂, E a A₁ A₂ → Term.LiftsEq sigT sig ι v ρ₁ ρ₂ (.direct (f a)) A₁ A₂) →
      {use : NestUse} → {ν₁ ν₂ : Nest α} → {A₁ A₂ : Term 0 []} →
      NestPos sig ι true E use ν₁ ν₂ A₁ A₂ → ν₁ = ν₂ →
      A₁.SameHeads Level.ListEquiv (ν₁.map f) A₂ → Term.LiftsEq sigT sig ι v ρ₁ ρ₂ (ν₁.map f) A₁ A₂
  | _, _, _, _, _, _, _, _, _, .plain, _, _ => fun _ _ _ _ _ _ hL _ _ =>
    (hL.not_avoidsLifted rfl fun x _ => nomatch x).elim
  | _, _, _, hE, _, _, _, _, _, .direct h, _, _ => hE _ _ _ h
  | _, _, f, hE, _, _, _, _, _, .codata (decl := decl) (νs₁ := νs₁) h hI hadm hls _ _ _ _ a₁ a₂
      hctx ha _ _ _ htie hvar hso, hν, hA => by
    have hvar' := fun x hν hs => NestPos.liftsEq_map hd hord hent hρ f hE (hvar rfl x) hν hs
    have hso' := fun {ps' : List Parameter} {ψ : ResultOwnership Grade ps'.length} X {Θ A} hX τ₁ τ₂
      hτ hν hs => NestPos.liftsEq_map hd hord hent hρ f hE
        (hso rfl (ps' := ps') (ψ := ψ) X (Θ := Θ) (A := A) hX τ₁ τ₂ hτ) hν hs
    cases hν
    obtain ⟨_, _, _, _, _, _, _, _, e₁, e₂, -, hs⟩ := hA
    cases e₁
    cases e₂
    have heq := EqSubst.levelEquiv_subst hctx ((htie rfl).1.uniform_withVarying _)
      ((htie rfl).2.uniform_withVarying _) ha
    rw [InstanceArgs.withVarying_split, InstanceArgs.withVarying_split] at heq
    have hctxEq := Context.substLevels_levelEquiv
      (fun i => Level.ofNat_closedValue (hI.levelSubst i)) (decl.params hI.inst)
    refine .codata hd hent hρ h hI hadm hls hs (EqSubst.levelEquiv hctxEq heq) (fun x hs => ?_)
      fun ps' ψ X Θ A hX τ₁ τ₂ hτ hs => ?_
    · rw [← Nesting.ofArgs_map] at hs ⊢
      exact hvar' x rfl hs
    · obtain ⟨Θ', A', hX', hΘ⟩ := hX.levelEquiv hctxEq
      rw [← Nesting.ofArgs_map] at hs ⊢
      exact hso' X hX' τ₁ τ₂ (EqSubst.levelEquiv
        (Context.LevelEquiv.append .empty (hΘ.symm.subst (Subst.LevelEquiv.refl _))) hτ) rfl hs
  | _, _, _, _, _, _, _, _, _, .data h hI _ _ _ _ _ _ _, _, _ => fun _ _ _ _ _ _ hL _ _ => by
    have hDn := h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1
    obtain ⟨_, _, _, _, -, -, -, _, _, hLm⟩ := hL.inst_inv hd (fun _ h => (hent _ h).1) h.1 hDn hI
    obtain ⟨T, hT, hTn, -⟩ := hord.lifts h.1 hDn (hent _ hLm).1
    exact (hd.not_hasDataType_hasCodataType h ⟨h.1, hT, hTn⟩).elim

/-- The liftings of two types at equal terms are equal types, when the types hold at their positions
types whose liftings are equal at equal terms, and are instances of the same declared types down to
these positions.
The liftings `ρ₁` and `ρ₂` may give the positions different motives, as the two sides of a
congruence of the recursors do. -/
theorem NestPos.liftsEq (hd : sig.Distinct) (hord : sig.LiftsInOrder)
    (hent : sig.ValidEntries ι sigT)
    {ρ₁ ρ₂ : Lifting 0 [] []} (hρ : ρ₁.SameBlockResults ρ₂)
    {E : Name → Term 0 [] → Term 0 [] → Prop}
    (hE : ∀ D A₁ A₂, E D A₁ A₂ → Term.LiftsEq sigT sig ι v ρ₁ ρ₂ (.direct D) A₁ A₂) {use : NestUse}
    {ν : Nest Name} {A₁ A₂ : Term 0 []} (h : NestPos sig ι true E use ν ν A₁ A₂)
    (hs : A₁.SameHeads Level.ListEquiv ν A₂) : Term.LiftsEq sigT sig ι v ρ₁ ρ₂ ν A₁ A₂ := by
  have h' := NestPos.liftsEq_map (v := v) hd hord hent hρ id hE h rfl
  rw [Nest.map_id] at h'
  exact h' hs

end

end Sic.Core
