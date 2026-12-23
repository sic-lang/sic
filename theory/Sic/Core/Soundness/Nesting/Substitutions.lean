module

public import Sic.Core.Meaning.Levels
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting

/-!
# Substitutions at the Nestings

This module relates two pairs of closed substitutions of a context whose variables have nestings:
one at which the judgments of the context are meaningful, and one that gives the variables with a
position types that a reading reads at their nestings.
The relation is kept under new variables, by a type without position, whose two instances are the
same, and by the arguments of an instance.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Substitutions at the Nestings

The types given for the variables with a position have no meaning yet, as the types of a block
before its meaning, so that the judgments typed with these variables say nothing of them.
The proof carries, beside them, two equal closed substitutions of the context, at which every
judgment is meaningful, and which give the same abstractions to the variables without position. -/

/-- Two pairs of closed substitutions of a scope `Γ'`, which the renaming `β` reaches from the scope
of a context: `(θ₁, θ₂)`, at which the judgments of the context are meaningful, and `(θ₁', θ₂')`,
which give the variables with a position types that the reading `rd` reads at the nestings `Λ₁` and
`Λ₂`.
The renaming is that of the destructors after a destructor on which they do not depend, which the
strict positivity reads renamed.
Under the condition `tie`, the two pairs are the same, as they are when the types at the positions
have their meaning. -/
structure NestSubst {α I : Type} (sig : Signature) (ι : Interpretation) (tie : Bool)
    (rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) {Γ' Γ : Scope}
    (ctx : Context 0 Γ) (β : Ren Γ' Γ) (Λ₁ Λ₂ : Nesting α Γ')
    (θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ') : Prop where
  /-- The two nestings give a position to the same variables. -/
  isPlain : ∀ {e : Scope.Entry} (x : Var Γ' e), (Λ₁ x).isPlain = (Λ₂ x).isPlain
  /-- The first substitutions give the same abstraction to a variable without position. -/
  left : ∀ {e : Scope.Entry} (x : Var Γ' e), (Λ₁ x).isPlain = true → θ₁' x = θ₁ x
  /-- The second substitutions give the same abstraction to a variable without position. -/
  right : ∀ {e : Scope.Entry} (x : Var Γ' e), (Λ₁ x).isPlain = true → θ₂' x = θ₂ x
  /-- The two pairs are the same under the condition. -/
  tied : tie = true → ∀ {e : Scope.Entry} (x : Var Γ' e), θ₁' x = θ₁ x ∧ θ₂' x = θ₂ x
  /-- A variable with a position is given types read at its nestings. -/
  var : ∀ (x : Var Γ' .var), (Λ₁ x).isPlain = false → ∀ s,
    rd s .plain .plain (θ₁ x) (θ₂ x) →
      rd s (Λ₁ x) (Λ₂ x) (θ₁' x) (θ₂' x)
  /-- A second-order variable of the context with a position is given abstractions whose instances
  at equal arguments of its telescope are read at its nestings. -/
  secondOrder : ∀ {ps : List Parameter} {ψ : ResultOwnership Grade ps.length}
    (X : Var Γ (.secondOrder ps ψ)) {Θ : Telescope 0 Γ ps} {A : Term 0 (Γ.extend ps.length)},
    ctx.SecondOrderIn X Θ A → (Λ₁ (β X)).isPlain = false → ∀ s τ₁ τ₂,
      EqSubst sig ι (Context.empty.append (Θ.subst fun x => θ₁ (β x))) τ₁ τ₂ →
      rd s .plain .plain ((θ₁ (β X)).subst τ₁) ((θ₂ (β X)).subst τ₂) →
        rd s (Λ₁ (β X)) (Λ₂ (β X)) ((θ₁' (β X)).subst τ₁) ((θ₂' (β X)).subst τ₂)
  /-- A variable with a position is given types of sorts of the quality of the sort of the type to
  which the first substitution at which the judgments are meaningful computes. -/
  varQuality : ∀ (x : Var Γ' .var), (Λ₁ x).isPlain = false → ∀ q v k,
    Computesι sig ι (θ₁ x) v → v.IsTypeOfSort sig q k →
      (∃ k, (θ₁' x).IsTypeOfSort sig q k) ∧ ∃ k, (θ₂' x).IsTypeOfSort sig q k
  /-- A second-order variable of the context with a position is given abstractions whose instances
  at equal arguments of its telescope are types of sorts of the quality of the sort of the type to
  which the instance of the first abstraction at which the judgments are meaningful computes. -/
  secondOrderQuality : ∀ {ps : List Parameter} {ψ : ResultOwnership Grade ps.length}
    (X : Var Γ (.secondOrder ps ψ)) {Θ : Telescope 0 Γ ps} {A : Term 0 (Γ.extend ps.length)},
    ctx.SecondOrderIn X Θ A → (Λ₁ (β X)).isPlain = false → ∀ τ₁ τ₂,
      EqSubst sig ι (Context.empty.append (Θ.subst fun x => θ₁ (β x))) τ₁ τ₂ → ∀ q v k,
      Computesι sig ι ((θ₁ (β X)).subst τ₁) v → v.IsTypeOfSort sig q k →
        (∃ k, ((θ₁' (β X)).subst τ₁).IsTypeOfSort sig q k) ∧
          ∃ k, ((θ₂' (β X)).subst τ₂).IsTypeOfSort sig q k

theorem Context.SecondOrderIn.of_append {k : Nat} :
    {Γ : Scope} → {ps : List Parameter} → {ctx : Context k Γ} → (Θ : Telescope k Γ ps) →
      {ps' : List Parameter} → {ψ : ResultOwnership Grade ps'.length} →
      {X : Var Γ (.secondOrder ps' ψ)} → {Θ' : Telescope k (Γ.extend ps.length) ps'} →
      {A' : Term k ((Γ.extend ps.length).extend ps'.length)} →
      (ctx.append Θ).SecondOrderIn (X.weakenN ps.length) Θ' A' →
      ∃ (Θ₀ : Telescope k Γ ps') (A₀ : Term k (Γ.extend ps'.length)),
        ctx.SecondOrderIn X Θ₀ A₀ ∧ Θ' = Θ₀.rename (Ren.weakenN ps.length)
  | _, [], _, .nil, _, _, _, Θ', A', h =>
    ⟨Θ', A', h, (Telescope.rename_id_of (fun _ => rfl) Θ').symm⟩
  | Γ, _ :: ps, ctx, .cons _ _ A Θ, _, _, X, _, _, h => by
    obtain ⟨Θ₁, A₁, h₁, rfl⟩ :=
      Context.SecondOrderIn.of_append (Γ := .var :: Γ) (ctx := ctx.var A) Θ (X := .succ X) h
    cases h₁ with
    | succVar h₀ =>
      exact ⟨_, _, h₀, Telescope.rename_rename_of (fun _ => rfl) _⟩

theorem Context.SecondOrderIn.levelEquiv {k : Nat} {Γ : Scope} {ps : List Parameter}
    {ψ : ResultOwnership Grade ps.length} {ctx' : Context k Γ} {X : Var Γ (.secondOrder ps ψ)}
    {Θ' : Telescope k Γ ps} {A' : Term k (Γ.extend ps.length)}
    (hX : ctx'.SecondOrderIn X Θ' A') :
    ∀ {ctx : Context k Γ}, Context.LevelEquiv ctx ctx' →
      ∃ (Θ : Telescope k Γ ps) (A : Term k (Γ.extend ps.length)),
        ctx.SecondOrderIn X Θ A ∧ Telescope.LevelEquiv Θ Θ' := by
  induction hX with
  | zero =>
    intro ctx h
    cases h with
    | secondOrder _ _ hΘ _ => exact ⟨_, _, .zero, hΘ.rename _⟩
  | succVar _ ih =>
    intro ctx h
    cases h with
    | var h _ =>
      obtain ⟨Θ, A, hX, hΘ⟩ := ih h
      exact ⟨_, _, .succVar hX, hΘ.rename _⟩
  | succSecondOrder _ ih =>
    intro ctx h
    cases h with
    | secondOrder _ h _ _ =>
      obtain ⟨Θ, A, hX, hΘ⟩ := ih h
      exact ⟨_, _, .succSecondOrder hX, hΘ.rename _⟩

theorem Nesting.liftN_empty {α : Type} {Γ : Scope} (n : Nat) (ν : Nesting α Γ) {e : Scope.Entry}
    (z : Var (Scope.extend [] n) e) : Nesting.liftN n @ν (Ren.liftN n Ren.empty z) = .plain :=
  (Nesting.liftN_rename n (ρ := Ren.empty) (ν := Nesting.plain) (ν' := @ν)
    (fun _ (x : Var [] _) => nomatch x) _ z).trans
    (Nesting.liftN_plain n (ν := Nesting.plain) (fun _ _ => rfl) _ z)

section

variable {α I : Type} {tie : Bool} {rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop}
  {Γ' Γ : Scope}
  {ctx : Context 0 Γ} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'}
  {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'}

theorem NestSubst.levelEquiv {ctx' : Context 0 Γ} (hctx : Context.LevelEquiv ctx ctx')
    (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂') :
    NestSubst sig ι tie rd ctx' @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂' where
  isPlain := h.isPlain
  left := h.left
  right := h.right
  tied := h.tied
  var := h.var
  secondOrder X _ _ hX hp s τ₁ τ₂ hτ hr := by
    obtain ⟨Θ, A, hX', hΘ⟩ := hX.levelEquiv hctx
    exact h.secondOrder X hX' hp s τ₁ τ₂
      (EqSubst.levelEquiv
        (Context.LevelEquiv.empty.append
          (hΘ.symm.subst (Subst.LevelEquiv.refl fun x => σ₁ (β x)))) hτ) hr
  varQuality := h.varQuality
  secondOrderQuality X _ _ hX hp τ₁ τ₂ hτ := by
    obtain ⟨Θ, A, hX', hΘ⟩ := hX.levelEquiv hctx
    exact h.secondOrderQuality X hX' hp τ₁ τ₂
      (EqSubst.levelEquiv
        (Context.LevelEquiv.empty.append
          (hΘ.symm.subst (Subst.LevelEquiv.refl fun x => σ₁ (β x)))) hτ)

/-- A new second-order variable, given abstractions that are the same at both pairs of substitutions
when its nestings have no position, and whose instances at equal arguments of its telescope are read
at its nestings otherwise, extends the pairs of substitutions. -/
theorem NestSubst.snocSecondOrder (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {ps : List Parameter} (Θ : Telescope 0 Γ ps) (B : Term 0 (Γ.extend ps.length))
    (ψ : ResultOwnership Grade ps.length)
    {β' : Ren (.secondOrder ps ψ :: Γ') (.secondOrder ps ψ :: Γ)} (hβ₀ : β' .zero = .zero)
    (hβ : ∀ {e : Scope.Entry} (x : Var Γ e), β' (.succ x) = .succ (β x))
    {Λ₁ Λ₂ : Nesting α (.secondOrder ps ψ :: Γ')}
    (hΛ₁ : ∀ {e : Scope.Entry} (x : Var Γ' e), Λ₁ (.succ x) = ν₁ x)
    (hΛ₂ : ∀ {e : Scope.Entry} (x : Var Γ' e), Λ₂ (.succ x) = ν₂ x)
    {f₁ f₂ f₁' f₂' : Term 0 (Scope.extend [] ps.length)}
    (hpl : (Λ₁ .zero).isPlain = (Λ₂ .zero).isPlain)
    (hl : (Λ₁ .zero).isPlain = true → f₁' = f₁) (hr : (Λ₁ .zero).isPlain = true → f₂' = f₂)
    (ht : tie = true → f₁' = f₁ ∧ f₂' = f₂)
    (hso : (Λ₁ .zero).isPlain = false → ∀ s τ₁ τ₂,
      EqSubst sig ι (Context.empty.append (Θ.subst fun x => σ₁ (β x))) τ₁ τ₂ →
      rd s .plain .plain (f₁.subst τ₁) (f₂.subst τ₂) →
        rd s (Λ₁ .zero) (Λ₂ .zero) (f₁'.subst τ₁) (f₂'.subst τ₂))
    (hsoq : (Λ₁ .zero).isPlain = false → ∀ τ₁ τ₂,
      EqSubst sig ι (Context.empty.append (Θ.subst fun x => σ₁ (β x))) τ₁ τ₂ →
      ∀ q v k, Computesι sig ι (f₁.subst τ₁) v → v.IsTypeOfSort sig q k →
        (∃ k, (f₁'.subst τ₁).IsTypeOfSort sig q k) ∧ ∃ k, (f₂'.subst τ₂).IsTypeOfSort sig q k) :
    NestSubst sig ι tie rd (ctx.secondOrder Θ B ψ) @β' @Λ₁ @Λ₂
      (Subst.snoc (e := .secondOrder ps ψ) σ₁ f₁) (Subst.snoc (e := .secondOrder ps ψ) σ₂ f₂)
      (Subst.snoc (e := .secondOrder ps ψ) σ₁' f₁')
      (Subst.snoc (e := .secondOrder ps ψ) σ₂' f₂') where
  isPlain x := by
    cases x with
    | zero => exact hpl
    | succ x => rw [hΛ₁, hΛ₂]; exact h.isPlain x
  left x hx := by
    cases x with
    | zero => exact hl hx
    | succ x => exact h.left x (hΛ₁ x ▸ hx)
  right x hx := by
    cases x with
    | zero => exact hr hx
    | succ x => exact h.right x (hΛ₁ x ▸ hx)
  tied t _ x := by
    cases x with
    | zero => exact ht t
    | succ x => exact h.tied t x
  var x hx := by
    cases x with
    | succ x => rw [hΛ₁] at hx ⊢; rw [hΛ₂]; exact h.var x hx
  secondOrder X _ _ hX hp s τ₁ τ₂ hτ hr := by
    cases hX with
    | zero =>
      rw [hβ₀] at hp hr ⊢
      rw [Telescope.subst_rename_of (θ := fun x => Subst.snoc (e := .secondOrder ps ψ) σ₁ f₁ (β' x))
        (α := Ren.weaken) (θ' := fun x => σ₁ (β x)) (fun x => by rw [Ren.weaken, hβ]; rfl)] at hτ
      exact hso hp s τ₁ τ₂ hτ hr
    | succSecondOrder hX =>
      rw [hβ, hΛ₁] at hp
      rw [hβ, hΛ₁, hΛ₂]
      rw [hβ] at hr
      rw [Telescope.subst_rename_of (θ := fun x => Subst.snoc (e := .secondOrder ps ψ) σ₁ f₁ (β' x))
        (α := Ren.weaken) (θ' := fun x => σ₁ (β x)) (fun x => by rw [Ren.weaken, hβ]; rfl)] at hτ
      exact h.secondOrder _ hX hp s τ₁ τ₂ hτ hr
  varQuality x hx := by
    cases x with
    | succ x => exact h.varQuality x (hΛ₁ x ▸ hx)
  secondOrderQuality X _ _ hX hp τ₁ τ₂ hτ := by
    cases hX with
    | zero =>
      rw [hβ₀] at hp ⊢
      rw [Telescope.subst_rename_of (θ := fun x => Subst.snoc (e := .secondOrder ps ψ) σ₁ f₁ (β' x))
        (α := Ren.weaken) (θ' := fun x => σ₁ (β x)) (fun x => by rw [Ren.weaken, hβ]; rfl)] at hτ
      exact hsoq hp τ₁ τ₂ hτ
    | succSecondOrder hX =>
      rw [hβ, hΛ₁] at hp
      rw [hβ]
      rw [Telescope.subst_rename_of (θ := fun x => Subst.snoc (e := .secondOrder ps ψ) σ₁ f₁ (β' x))
        (α := Ren.weaken) (θ' := fun x => σ₁ (β x)) (fun x => by rw [Ren.weaken, hβ]; rfl)] at hτ
      exact h.secondOrderQuality _ hX hp τ₁ τ₂ hτ

theorem NestSubst.lift (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {ps : List Parameter} (Θ : Telescope 0 Γ ps) (B : Term 0 (Γ.extend ps.length))
    (ψ : ResultOwnership Grade ps.length) (f₁ f₂ : Term 0 (Scope.extend [] ps.length)) :
    NestSubst sig ι tie rd (ctx.secondOrder Θ B ψ) (Ren.lift @β)
      (Nesting.lift (e := .secondOrder ps ψ) @ν₁) (Nesting.lift (e := .secondOrder ps ψ) @ν₂)
      (Subst.snoc (e := .secondOrder ps ψ) σ₁ f₁) (Subst.snoc (e := .secondOrder ps ψ) σ₂ f₂)
      (Subst.snoc (e := .secondOrder ps ψ) σ₁' f₁)
      (Subst.snoc (e := .secondOrder ps ψ) σ₂' f₂) :=
  h.snocSecondOrder Θ B ψ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl)
    (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) (fun hp => nomatch hp) fun hp => nomatch hp

theorem NestSubst.skip (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    (e : Scope.Entry) (f₁ f₂ : Term 0 (Scope.extend [] e.params.length)) :
    NestSubst sig ι tie rd ctx (fun x => .succ (β x))
      (Nesting.lift (e := e) @ν₁) (Nesting.lift (e := e) @ν₂)
      (Subst.snoc (e := e) σ₁ f₁) (Subst.snoc (e := e) σ₂ f₂)
      (Subst.snoc (e := e) σ₁' f₁) (Subst.snoc (e := e) σ₂' f₂) where
  isPlain x := by
    cases x with
    | zero => rfl
    | succ x => exact h.isPlain x
  left x hx := by
    cases x with
    | zero => rfl
    | succ x => exact h.left x hx
  right x hx := by
    cases x with
    | zero => rfl
    | succ x => exact h.right x hx
  tied t _ x := by
    cases x with
    | zero => exact ⟨rfl, rfl⟩
    | succ x => exact h.tied t x
  var x hx := by
    cases x with
    | zero => exact nomatch hx
    | succ x => exact h.var x hx
  secondOrder X _ _ hX hp s τ₁ τ₂ hτ hr := h.secondOrder X hX hp s τ₁ τ₂ hτ hr
  varQuality x hx := by
    cases x with
    | zero => exact nomatch hx
    | succ x => exact h.varQuality x hx
  secondOrderQuality X _ _ hX hp τ₁ τ₂ hτ := h.secondOrderQuality X hX hp τ₁ τ₂ hτ

theorem NestSubst.liftVar (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    (A : Term 0 Γ) (a₁ a₂ : Term 0 []) :
    NestSubst sig ι tie rd (ctx.var A) (Ren.lift @β)
      (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂)
      (Subst.snoc (e := .var) σ₁ a₁) (Subst.snoc (e := .var) σ₂ a₂)
      (Subst.snoc (e := .var) σ₁' a₁) (Subst.snoc (e := .var) σ₂' a₂) where
  isPlain x := by
    cases x with
    | zero => rfl
    | succ x => exact h.isPlain x
  left x hx := by
    cases x with
    | zero => rfl
    | succ x => exact h.left x hx
  right x hx := by
    cases x with
    | zero => rfl
    | succ x => exact h.right x hx
  tied t _ x := by
    cases x with
    | zero => exact ⟨rfl, rfl⟩
    | succ x => exact h.tied t x
  var x hx := by
    cases x with
    | zero => exact nomatch hx
    | succ x => exact h.var x hx
  secondOrder X _ _ hX hp s τ₁ τ₂ hτ hr := by
    cases hX with
    | succVar hX =>
      rw [Telescope.subst_rename_of
        (θ := fun x => Subst.snoc (e := .var) σ₁ a₁ (Ren.lift @β x))
        (α := Ren.weaken) (θ' := fun x => σ₁ (β x)) (fun _ => rfl)] at hτ
      exact h.secondOrder _ hX hp s τ₁ τ₂ hτ hr
  varQuality x hx := by
    cases x with
    | zero => exact nomatch hx
    | succ x => exact h.varQuality x hx
  secondOrderQuality X _ _ hX hp τ₁ τ₂ hτ := by
    cases hX with
    | succVar hX =>
      rw [Telescope.subst_rename_of
        (θ := fun x => Subst.snoc (e := .var) σ₁ a₁ (Ren.lift @β x))
        (α := Ren.weaken) (θ' := fun x => σ₁ (β x)) (fun _ => rfl)] at hτ
      exact h.secondOrderQuality _ hX hp τ₁ τ₂ hτ

theorem NestSubst.append (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {ps : List Parameter} (Θ : Telescope 0 Γ ps) (τ₁ τ₂ : Subst 0 [] (Scope.extend [] ps.length)) :
    NestSubst sig ι tie rd (ctx.append Θ) (Ren.liftN ps.length @β) (Nesting.liftN ps.length @ν₁)
      (Nesting.liftN ps.length @ν₂) (Subst.append σ₁ τ₁) (Subst.append σ₂ τ₂)
      (Subst.append σ₁' τ₁) (Subst.append σ₂' τ₂) where
  isPlain x := by
    rcases Var.cases_extend _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [Nesting.liftN_weakenN, Nesting.liftN_weakenN]
      exact h.isPlain y
    · rw [Nesting.liftN_empty, Nesting.liftN_empty]
  left x hx := by
    rcases Var.cases_extend _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [Nesting.liftN_weakenN] at hx
      rw [Subst.append_weakenN, Subst.append_weakenN]
      exact h.left y hx
    · rw [Subst.append_liftN_empty, Subst.append_liftN_empty]
  right x hx := by
    rcases Var.cases_extend _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [Nesting.liftN_weakenN] at hx
      rw [Subst.append_weakenN, Subst.append_weakenN]
      exact h.right y hx
    · rw [Subst.append_liftN_empty, Subst.append_liftN_empty]
  tied t _ x := by
    rcases Var.cases_extend _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [Subst.append_weakenN, Subst.append_weakenN, Subst.append_weakenN, Subst.append_weakenN]
      exact h.tied t y
    · rw [Subst.append_liftN_empty, Subst.append_liftN_empty, Subst.append_liftN_empty,
        Subst.append_liftN_empty]
      exact ⟨rfl, rfl⟩
  var x hx s hr := by
    rcases Var.cases_extend _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [Nesting.liftN_weakenN] at hx ⊢
      rw [Nesting.liftN_weakenN]
      rw [Subst.append_weakenN, Subst.append_weakenN] at hr ⊢
      exact h.var y hx s hr
    · rw [Nesting.liftN_empty] at hx
      exact nomatch hx
  secondOrder X _ _ hX hp s υ₁ υ₂ hυ hr := by
    rcases Var.cases_extend _ X with ⟨Y, rfl⟩ | ⟨z, rfl⟩
    · obtain ⟨Θ₀, A₀, hY, rfl⟩ := hX.of_append Θ
      rw [Ren.liftN_weakenN, Nesting.liftN_weakenN] at hp
      rw [Ren.liftN_weakenN, Nesting.liftN_weakenN, Nesting.liftN_weakenN]
      rw [Ren.liftN_weakenN, Subst.append_weakenN, Subst.append_weakenN] at hr
      rw [Subst.append_weakenN, Subst.append_weakenN]
      rw [Telescope.subst_rename_of (α := Ren.weakenN ps.length) (θ' := fun x => σ₁ (β x))
        (fun y => by rw [Ren.weakenN, Ren.liftN_weakenN, Subst.append_weakenN])] at hυ
      exact h.secondOrder Y hY hp s υ₁ υ₂ hυ hr
    · rw [Ren.liftN_comp_of ps.length (α₃ := Ren.empty) (fun y => nomatch y) z,
        Nesting.liftN_empty] at hp
      exact nomatch hp
  varQuality x hx q v k hv := by
    rcases Var.cases_extend _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [Nesting.liftN_weakenN] at hx
      rw [Subst.append_weakenN] at hv
      rw [Subst.append_weakenN, Subst.append_weakenN]
      exact h.varQuality y hx q v k hv
    · rw [Nesting.liftN_empty] at hx
      exact nomatch hx
  secondOrderQuality X _ _ hX hp υ₁ υ₂ hυ q v k hv := by
    rcases Var.cases_extend _ X with ⟨Y, rfl⟩ | ⟨z, rfl⟩
    · obtain ⟨Θ₀, A₀, hY, rfl⟩ := hX.of_append Θ
      rw [Ren.liftN_weakenN, Nesting.liftN_weakenN] at hp
      rw [Ren.liftN_weakenN, Subst.append_weakenN] at hv
      rw [Ren.liftN_weakenN, Subst.append_weakenN, Subst.append_weakenN]
      rw [Telescope.subst_rename_of (α := Ren.weakenN ps.length) (θ' := fun x => σ₁ (β x))
        (fun y => by rw [Ren.weakenN, Ren.liftN_weakenN, Subst.append_weakenN])] at hυ
      exact h.secondOrderQuality Y hY hp υ₁ υ₂ hυ q v k hv
    · rw [Ren.liftN_comp_of ps.length (α₃ := Ren.empty) (fun y => nomatch y) z,
        Nesting.liftN_empty] at hp
      exact nomatch hp

/-- A pair of substitutions is read at itself when no variable has a position. -/
theorem NestSubst.refl {α I : Type} {tie : Bool}
    {rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop}
    {Γ : Scope} (ctx : Context 0 Γ) (σ₁ σ₂ : Subst 0 [] Γ) :
    NestSubst sig ι tie rd ctx (fun x => x) Nesting.plain Nesting.plain σ₁ σ₂ σ₁ σ₂ where
  isPlain _ := rfl
  left _ _ := rfl
  right _ _ := rfl
  tied _ _ _ := ⟨rfl, rfl⟩
  var _ h := nomatch h
  secondOrder _ _ _ _ h := nomatch h
  varQuality _ h := nomatch h
  secondOrderQuality _ _ _ _ h := nomatch h

/-- The substitutions read at nestings in a scope that a renaming reaches are read, composed with
the renaming, at the nestings composed with it. -/
theorem NestSubst.comp (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂') :
    NestSubst sig ι tie rd ctx (fun x => x) (fun x => ν₁ (β x)) (fun x => ν₂ (β x))
      (fun x => σ₁ (β x)) (fun x => σ₂ (β x)) (fun x => σ₁' (β x)) (fun x => σ₂' (β x)) where
  isPlain x := h.isPlain (β x)
  left x := h.left (β x)
  right x := h.right (β x)
  tied t _ x := h.tied t (β x)
  var x := h.var (β x)
  secondOrder := h.secondOrder
  varQuality x := h.varQuality (β x)
  secondOrderQuality := h.secondOrderQuality

theorem NestSubst.telescope_eq (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {ps : List Parameter} {Θ : Telescope 0 Γ' ps}
    (hΘ : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false → Θ.Avoids x) :
    Θ.subst σ₁' = Θ.subst σ₁ ∧ Θ.subst σ₂' = Θ.subst σ₂ :=
  ⟨Telescope.subst_eq_of_avoids fun x => by
      cases hx : (ν₁ x).isPlain with
      | true => exact .inl (h.left x hx)
      | false => exact .inr (hΘ _ x hx),
    Telescope.subst_eq_of_avoids fun x => by
      cases hx : (ν₁ x).isPlain with
      | true => exact .inl (h.right x hx)
      | false => exact .inr (hΘ _ x hx)⟩

theorem NestSubst.term_eq (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {A : Term 0 Γ'}
    (hA : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false → A.Avoids x) :
    A.subst σ₁' = A.subst σ₁ ∧ A.subst σ₂' = A.subst σ₂ :=
  ⟨Term.subst_eq_of_avoids fun x => by
      cases hx : (ν₁ x).isPlain with
      | true => exact .inl (h.left x hx)
      | false => exact .inr (hA _ x hx),
    Term.subst_eq_of_avoids fun x => by
      cases hx : (ν₁ x).isPlain with
      | true => exact .inl (h.right x hx)
      | false => exact .inr (hA _ x hx)⟩

theorem NestSubst.args_eq (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {ps : List Parameter} {ts : Args 0 Γ' ps}
    (hts : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false → ts.Avoids x) :
    ts.subst σ₁' = ts.subst σ₁ ∧ ts.subst σ₂' = ts.subst σ₂ :=
  ⟨Args.subst_eq_of_avoids fun x => by
      cases hx : (ν₁ x).isPlain with
      | true => exact .inl (h.left x hx)
      | false => exact .inr (hts _ x hx),
    Args.subst_eq_of_avoids fun x => by
      cases hx : (ν₁ x).isPlain with
      | true => exact .inl (h.right x hx)
      | false => exact .inr (hts _ x hx)⟩

/-- Other substitutions, which agree with the ones of a reading at the variables with a position,
whose first ones agree with the second ones at the others, and at which the telescopes of the
second-order variables with a position are the same, are substitutions of the reading. -/
theorem NestSubst.of_agree (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'}
    (hpos : ∀ {e : Scope.Entry} (x : Var Γ' e), (ν₁ x).isPlain = false →
      θ₁ x = σ₁ x ∧ θ₂ x = σ₂ x ∧ θ₁' x = σ₁' x ∧ θ₂' x = σ₂' x)
    (hplain : ∀ {e : Scope.Entry} (x : Var Γ' e), (ν₁ x).isPlain = true →
      θ₁' x = θ₁ x ∧ θ₂' x = θ₂ x)
    (htel : ∀ {ps : List Parameter} {ψ : ResultOwnership Grade ps.length}
      (X : Var Γ (.secondOrder ps ψ)) {Θ : Telescope 0 Γ ps} {A : Term 0 (Γ.extend ps.length)},
      ctx.SecondOrderIn X Θ A → (ν₁ (β X)).isPlain = false →
        Θ.subst (fun x => θ₁ (β x)) = Θ.subst (fun x => σ₁ (β x))) :
    NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂' where
  isPlain := h.isPlain
  left x hx := (hplain x hx).1
  right x hx := (hplain x hx).2
  tied t _ x := by
    cases hx : (ν₁ x).isPlain with
    | true => exact hplain x hx
    | false =>
      obtain ⟨e₁, e₂, e₁', e₂'⟩ := hpos x hx
      rw [e₁, e₂, e₁', e₂']
      exact h.tied t x
  var x hx s hr := by
    obtain ⟨e₁, e₂, e₁', e₂'⟩ := hpos x hx
    rw [e₁, e₂] at hr
    rw [e₁', e₂']
    exact h.var x hx s hr
  secondOrder X _ _ hX hp s τ₁ τ₂ hτ hr := by
    obtain ⟨e₁, e₂, e₁', e₂'⟩ := hpos (β X) hp
    rw [htel X hX hp] at hτ
    rw [e₁, e₂] at hr
    rw [e₁', e₂']
    exact h.secondOrder X hX hp s τ₁ τ₂ hτ hr
  varQuality x hx q v k hv := by
    obtain ⟨e₁, -, e₁', e₂'⟩ := hpos x hx
    rw [e₁] at hv
    rw [e₁', e₂']
    exact h.varQuality x hx q v k hv
  secondOrderQuality X _ _ hX hp τ₁ τ₂ hτ q v k hv := by
    obtain ⟨e₁, -, e₁', e₂'⟩ := hpos (β X) hp
    rw [htel X hX hp] at hτ
    rw [e₁] at hv
    rw [e₁', e₂']
    exact h.secondOrderQuality X hX hp τ₁ τ₂ hτ q v k hv

end

/-! ## Types Without Position

What a variable with a position does not occur in is the same at both pairs of substitutions, and
has its meaning. -/

section

variable {α I : Type} {tie : Bool} {rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop}
  {Γ' Γ : Scope}
  {ctx : Context 0 Γ} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'}
  {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'}

theorem NestSubst.congr_subst (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {τ₁ τ₂ τ₁' τ₂' : Subst 0 [] Γ'} (e₁ : ∀ {e : Scope.Entry} (x : Var Γ' e), τ₁ x = σ₁ x)
    (e₂ : ∀ {e : Scope.Entry} (x : Var Γ' e), τ₂ x = σ₂ x)
    (e₁' : ∀ {e : Scope.Entry} (x : Var Γ' e), τ₁' x = σ₁' x)
    (e₂' : ∀ {e : Scope.Entry} (x : Var Γ' e), τ₂' x = σ₂' x) :
    NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @τ₁ @τ₂ @τ₁' @τ₂' where
  isPlain := h.isPlain
  left x hx := (e₁' x).trans ((h.left x hx).trans (e₁ x).symm)
  right x hx := (e₂' x).trans ((h.right x hx).trans (e₂ x).symm)
  tied t _ x := ⟨(e₁' x).trans ((h.tied t x).1.trans (e₁ x).symm),
    (e₂' x).trans ((h.tied t x).2.trans (e₂ x).symm)⟩
  var x hx s hr := by
    rw [e₁' x, e₂' x]
    rw [e₁ x, e₂ x] at hr
    exact h.var x hx s hr
  secondOrder X _ _ hX hp s υ₁ υ₂ hυ hr := by
    rw [e₁' (β X), e₂' (β X)]
    rw [e₁ (β X), e₂ (β X)] at hr
    rw [Subst.ext (σ := fun x => τ₁ (β x)) (σ' := fun x => σ₁ (β x)) fun x => e₁ (β x)] at hυ
    exact h.secondOrder X hX hp s υ₁ υ₂ hυ hr
  varQuality x hx q v k hv := by
    rw [e₁' x, e₂' x]
    rw [e₁ x] at hv
    exact h.varQuality x hx q v k hv
  secondOrderQuality X _ _ hX hp υ₁ υ₂ hυ q v k hv := by
    rw [e₁' (β X), e₂' (β X)]
    rw [e₁ (β X)] at hv
    rw [Subst.ext (σ := fun x => τ₁ (β x)) (σ' := fun x => σ₁ (β x)) fun x => e₁ (β x)] at hυ
    exact h.secondOrderQuality X hX hp υ₁ υ₂ hυ q v k hv

theorem NestSubst.plain_eq (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂') {k : Nat}
    {marks : Name → Nat → Prop} {A : Term k Γ'} (ρ : Fin k → Nat)
    (hpos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false → Term.Positive marks x A)
    (hpl : (A.nest (fun _ => none) @ν₁).isPlain = true) :
    (A.atLevels ρ).subst σ₁' = (A.atLevels ρ).subst σ₁ ∧
      (A.atLevels ρ).subst σ₂' = (A.atLevels ρ).subst σ₂ :=
  h.term_eq fun e x hx => (Term.Positive.avoids (ν := @ν₁)
    (fun hp => by rw [hp] at hx; exact nomatch hx) (hpos e x hx)
    (Nest.isPlain_iff.1 hpl)).substLevels _

theorem NestSubst.plain_eq_liftN (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {k : Nat} {marks : Name → Nat → Prop} (m : Nat) {A : Term k (Γ'.extend m)} (ρ : Fin k → Nat)
    (hpos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
      Term.Positive marks (x.weakenN m) A)
    (hpl : (A.nest (fun _ => none) (Nesting.liftN m @ν₁)).isPlain = true) :
    (A.atLevels ρ).subst (Subst.liftN m @σ₁') = (A.atLevels ρ).subst (Subst.liftN m @σ₁) ∧
      (A.atLevels ρ).subst (Subst.liftN m @σ₂') = (A.atLevels ρ).subst (Subst.liftN m @σ₂) := by
  have hfree : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
      (A.atLevels ρ).Avoids (x.weakenN m) := fun e x hx =>
    (Term.Positive.avoids (ν := Nesting.liftN m @ν₁)
      (by
        rw [Nesting.liftN_weakenN]
        intro hp
        rw [hp] at hx
        exact nomatch hx)
      (hpos e x hx) (Nest.isPlain_iff.1 hpl)).substLevels _
  exact ⟨Term.subst_eq_of_avoids fun z =>
      (Subst.liftN_eq_or (P := fun x => (ν₁ x).isPlain = false) m
        (fun x => by
          cases hx : (ν₁ x).isPlain with
          | true => exact .inl (h.left x hx)
          | false => exact .inr rfl) z).imp id
        fun ⟨x, hz, hx⟩ => hz ▸ hfree _ x hx,
    Term.subst_eq_of_avoids fun z =>
      (Subst.liftN_eq_or (P := fun x => (ν₁ x).isPlain = false) m
        (fun x => by
          cases hx : (ν₁ x).isPlain with
          | true => exact .inl (h.right x hx)
          | false => exact .inr rfl) z).imp id
        fun ⟨x, hz, hx⟩ => hz ▸ hfree _ x hx⟩

theorem NestSubst.reads_of_plain (h : NestSubst sig ι tie rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {k : Nat} {marks : Name → Nat → Prop} {A : Term k Γ'} (ρ : Fin k → Nat)
    (hpos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false → Term.Positive marks x A)
    (hpl : (A.nest (fun _ => none) @ν₁).isPlain = true) {s : I}
    (hr : rd s .plain .plain ((A.atLevels ρ).subst σ₁) ((A.atLevels ρ).subst σ₂)) :
    rd s (A.nest (fun _ => none) @ν₁) (A.nest (fun _ => none) @ν₂)
      ((A.atLevels ρ).subst σ₁') ((A.atLevels ρ).subst σ₂') := by
  obtain ⟨e₁, e₂⟩ := h.plain_eq ρ hpos hpl
  have hpl₂ : (A.nest (fun _ => none) @ν₂).isPlain = true :=
    (Term.nest_isPlain_congr (fun _ x => h.isPlain x) A).symm.trans hpl
  rw [Nest.isPlain_iff.1 hpl, Nest.isPlain_iff.1 hpl₂, e₁, e₂]
  exact hr

end

/-! ## Arguments of an Instance

The pairs of substitutions extend, parameter by parameter, to the context of the parameters of an
instance, at the nestings of its arguments. -/

section

variable {α I : Type} {tie : Bool} {rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop}
  {Δ : Scope}
  {pctx : Context 0 Δ} {ns₁ ns₂ : List (Nest α)}
  {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Δ}

theorem NestSubst.params_var
    (ih : NestSubst sig ι tie rd pctx (fun x => x) (Nesting.ofArgs ns₁) (Nesting.ofArgs ns₂) @θ₁ @θ₂
      @θ₁' @θ₂')
    (A₀ : Term 0 Δ) {l₁ l₂ : Nest α} {t₁ t₂ t₁' t₂' : Term 0 []}
    (hpl : l₁.isPlain = l₂.isPlain) (hl : l₁.isPlain = true → t₁' = t₁)
    (hr : l₁.isPlain = true → t₂' = t₂) (ht : tie = true → t₁' = t₁ ∧ t₂' = t₂)
    (hv : l₁.isPlain = false → ∀ s, rd s .plain .plain t₁ t₂ →
      rd s l₁ l₂ t₁' t₂')
    (hq : l₁.isPlain = false → ∀ q v k, Computesι sig ι t₁ v → v.IsTypeOfSort sig q k →
      (∃ k, t₁'.IsTypeOfSort sig q k) ∧ ∃ k, t₂'.IsTypeOfSort sig q k) :
    NestSubst sig ι tie rd (pctx.var A₀) (fun x => x) (Nesting.ofArgs (l₁ :: ns₁))
      (Nesting.ofArgs (l₂ :: ns₂)) (Subst.snoc (e := .var) θ₁ t₁) (Subst.snoc (e := .var) θ₂ t₂)
      (Subst.snoc (e := .var) θ₁' t₁') (Subst.snoc (e := .var) θ₂' t₂') where
  isPlain x := by
    cases x with
    | zero => exact hpl
    | succ x => exact ih.isPlain x
  left x hx := by
    cases x with
    | zero => exact hl hx
    | succ x => exact ih.left x hx
  right x hx := by
    cases x with
    | zero => exact hr hx
    | succ x => exact ih.right x hx
  tied t _ x := by
    cases x with
    | zero => exact ht t
    | succ x => exact ih.tied t x
  var x hx := by
    cases x with
    | zero => exact hv hx
    | succ x => exact ih.var x hx
  secondOrder X _ _ hX hp s τ₁ τ₂ hτ hr := by
    cases hX with
    | succVar hX =>
      rw [Telescope.subst_rename_of (θ := fun x => Subst.snoc (e := .var) θ₁ t₁ x)
        (α := Ren.weaken) (θ' := fun x => θ₁ x) (fun _ => rfl)] at hτ
      exact ih.secondOrder _ hX hp s τ₁ τ₂ hτ hr
  varQuality x hx := by
    cases x with
    | zero => exact hq hx
    | succ x => exact ih.varQuality x hx
  secondOrderQuality X _ _ hX hp τ₁ τ₂ hτ := by
    cases hX with
    | succVar hX =>
      rw [Telescope.subst_rename_of (θ := fun x => Subst.snoc (e := .var) θ₁ t₁ x)
        (α := Ren.weaken) (θ' := fun x => θ₁ x) (fun _ => rfl)] at hτ
      exact ih.secondOrderQuality _ hX hp τ₁ τ₂ hτ

theorem NestSubst.params_secondOrder
    (ih : NestSubst sig ι tie rd pctx (fun x => x) (Nesting.ofArgs ns₁) (Nesting.ofArgs ns₂) @θ₁ @θ₂
      @θ₁' @θ₂')
    {ps : List Parameter} (Θ₀ : Telescope 0 Δ ps) (A₀ : Term 0 (Δ.extend ps.length))
    (ψ : ResultOwnership Grade ps.length) {l₁ l₂ : Nest α}
    {f₁ f₂ f₁' f₂' : Term 0 (Scope.extend [] ps.length)}
    (hpl : l₁.isPlain = l₂.isPlain) (hl : l₁.isPlain = true → f₁' = f₁)
    (hr : l₁.isPlain = true → f₂' = f₂) (ht : tie = true → f₁' = f₁ ∧ f₂' = f₂)
    (hso : l₁.isPlain = false → ∀ s τ₁ τ₂,
      EqSubst sig ι (Context.empty.append (Θ₀.subst fun x => θ₁ x)) τ₁ τ₂ →
      rd s .plain .plain (f₁.subst τ₁) (f₂.subst τ₂) →
        rd s l₁ l₂ (f₁'.subst τ₁) (f₂'.subst τ₂))
    (hsoq : l₁.isPlain = false → ∀ τ₁ τ₂,
      EqSubst sig ι (Context.empty.append (Θ₀.subst fun x => θ₁ x)) τ₁ τ₂ →
      ∀ q v k, Computesι sig ι (f₁.subst τ₁) v → v.IsTypeOfSort sig q k →
        (∃ k, (f₁'.subst τ₁).IsTypeOfSort sig q k) ∧ ∃ k, (f₂'.subst τ₂).IsTypeOfSort sig q k) :
    NestSubst sig ι tie rd (pctx.secondOrder Θ₀ A₀ ψ) (fun x => x) (Nesting.ofArgs (l₁ :: ns₁))
      (Nesting.ofArgs (l₂ :: ns₂)) (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
      (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂) (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁')
      (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂') :=
  ih.snocSecondOrder Θ₀ A₀ ψ rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hpl hl hr ht hso hsoq

end

end

end Sic.Core
