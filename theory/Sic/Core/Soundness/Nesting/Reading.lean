module

public import Sic.Core.Meaning.Levels
public import Sic.Core.Soundness.Nesting.Varying
public import Sic.Core.Soundness.Signature
public import Sic.Core.Typing
import Sic.Core.Meaning.Judgments
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Recursors.Nested
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Typing.Induction
import Sic.Core.Typing.Inversion
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Types Read at Their Nestings

This module states what the two graphs of the nestings of annex 21 of RFC 36 share, that of the
equality and that of run time.
A type that is strictly positive in variables, as annex 15 says it, is read by each graph at any
closed types given for these variables, when the graph reads them at their nestings.
The properties are stated of a reading `rd`, which is either graph.

The destructors after a destructor whose result has a position are typed in its context, and are
those of the declaration renamed, which the strict positivity reads renamed.
The properties are stated of a type or of destructors renamed, the substitutions and the nestings
being those of the scope that the renaming reaches, so that no property of a renamed term has to be
moved back to the term.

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
strict positivity reads renamed. -/
structure NestSubst {α I : Type} (sig : Signature) (ι : Interpretation)
    (rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) {Γ' Γ : Scope}
    (ctx : Context 0 Γ) (β : Ren Γ' Γ) (Λ₁ Λ₂ : Nesting α Γ')
    (θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ') : Prop where
  /-- The two nestings give a position to the same variables. -/
  isPlain : ∀ {e : Scope.Entry} (x : Var Γ' e), (Λ₁ x).isPlain = (Λ₂ x).isPlain
  /-- The first substitutions give the same abstraction to a variable without position. -/
  left : ∀ {e : Scope.Entry} (x : Var Γ' e), (Λ₁ x).isPlain = true → θ₁' x = θ₁ x
  /-- The second substitutions give the same abstraction to a variable without position. -/
  right : ∀ {e : Scope.Entry} (x : Var Γ' e), (Λ₁ x).isPlain = true → θ₂' x = θ₂ x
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

variable {α I : Type} {rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop} {Γ' Γ : Scope}
  {ctx : Context 0 Γ} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'}
  {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'}

theorem NestSubst.levelEquiv {ctx' : Context 0 Γ} (hctx : Context.LevelEquiv ctx ctx')
    (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂') :
    NestSubst sig ι rd ctx' @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂' where
  isPlain := h.isPlain
  left := h.left
  right := h.right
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

theorem NestSubst.lift (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {ps : List Parameter} (Θ : Telescope 0 Γ ps) (B : Term 0 (Γ.extend ps.length))
    (ψ : ResultOwnership Grade ps.length) (f₁ f₂ : Term 0 (Scope.extend [] ps.length)) :
    NestSubst sig ι rd (ctx.secondOrder Θ B ψ) (Ren.lift @β)
      (Nesting.lift (e := .secondOrder ps ψ) @ν₁) (Nesting.lift (e := .secondOrder ps ψ) @ν₂)
      (Subst.snoc (e := .secondOrder ps ψ) σ₁ f₁) (Subst.snoc (e := .secondOrder ps ψ) σ₂ f₂)
      (Subst.snoc (e := .secondOrder ps ψ) σ₁' f₁)
      (Subst.snoc (e := .secondOrder ps ψ) σ₂' f₂) where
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
  var x hx := by
    cases x with
    | succ x => exact h.var x hx
  secondOrder X _ _ hX hp s τ₁ τ₂ hτ hr := by
    cases hX with
    | zero => exact nomatch hp
    | succSecondOrder hX =>
      rw [Telescope.subst_rename_of
        (θ := fun x => Subst.snoc (e := .secondOrder ps ψ) σ₁ f₁ (Ren.lift @β x))
        (α := Ren.weaken) (θ' := fun x => σ₁ (β x)) (fun _ => rfl)] at hτ
      exact h.secondOrder _ hX hp s τ₁ τ₂ hτ hr
  varQuality x hx := by
    cases x with
    | succ x => exact h.varQuality x hx
  secondOrderQuality X _ _ hX hp τ₁ τ₂ hτ := by
    cases hX with
    | zero => exact nomatch hp
    | succSecondOrder hX =>
      rw [Telescope.subst_rename_of
        (θ := fun x => Subst.snoc (e := .secondOrder ps ψ) σ₁ f₁ (Ren.lift @β x))
        (α := Ren.weaken) (θ' := fun x => σ₁ (β x)) (fun _ => rfl)] at hτ
      exact h.secondOrderQuality _ hX hp τ₁ τ₂ hτ

theorem NestSubst.skip (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    (e : Scope.Entry) (f₁ f₂ : Term 0 (Scope.extend [] e.params.length)) :
    NestSubst sig ι rd ctx (fun x => .succ (β x))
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

theorem NestSubst.liftVar (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    (A : Term 0 Γ) (a₁ a₂ : Term 0 []) :
    NestSubst sig ι rd (ctx.var A) (Ren.lift @β)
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

theorem NestSubst.append (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {ps : List Parameter} (Θ : Telescope 0 Γ ps) (τ₁ τ₂ : Subst 0 [] (Scope.extend [] ps.length)) :
    NestSubst sig ι rd (ctx.append Θ) (Ren.liftN ps.length @β) (Nesting.liftN ps.length @ν₁)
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

theorem NestSubst.telescope_eq (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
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

theorem NestSubst.term_eq (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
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

theorem NestSubst.args_eq (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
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
theorem NestSubst.of_agree (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'}
    (hpos : ∀ {e : Scope.Entry} (x : Var Γ' e), (ν₁ x).isPlain = false →
      θ₁ x = σ₁ x ∧ θ₂ x = σ₂ x ∧ θ₁' x = σ₁' x ∧ θ₂' x = σ₂' x)
    (hplain : ∀ {e : Scope.Entry} (x : Var Γ' e), (ν₁ x).isPlain = true →
      θ₁' x = θ₁ x ∧ θ₂' x = θ₂ x)
    (htel : ∀ {ps : List Parameter} {ψ : ResultOwnership Grade ps.length}
      (X : Var Γ (.secondOrder ps ψ)) {Θ : Telescope 0 Γ ps} {A : Term 0 (Γ.extend ps.length)},
      ctx.SecondOrderIn X Θ A → (ν₁ (β X)).isPlain = false →
        Θ.subst (fun x => θ₁ (β x)) = Θ.subst (fun x => σ₁ (β x))) :
    NestSubst sig ι rd ctx @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂' where
  isPlain := h.isPlain
  left x hx := (hplain x hx).1
  right x hx := (hplain x hx).2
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

variable {α I : Type} {rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop} {Γ' Γ : Scope}
  {ctx : Context 0 Γ} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'}
  {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'}

theorem NestSubst.congr_subst (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {τ₁ τ₂ τ₁' τ₂' : Subst 0 [] Γ'} (e₁ : ∀ {e : Scope.Entry} (x : Var Γ' e), τ₁ x = σ₁ x)
    (e₂ : ∀ {e : Scope.Entry} (x : Var Γ' e), τ₂ x = σ₂ x)
    (e₁' : ∀ {e : Scope.Entry} (x : Var Γ' e), τ₁' x = σ₁' x)
    (e₂' : ∀ {e : Scope.Entry} (x : Var Γ' e), τ₂' x = σ₂' x) :
    NestSubst sig ι rd ctx @β @ν₁ @ν₂ @τ₁ @τ₂ @τ₁' @τ₂' where
  isPlain := h.isPlain
  left x hx := (e₁' x).trans ((h.left x hx).trans (e₁ x).symm)
  right x hx := (e₂' x).trans ((h.right x hx).trans (e₂ x).symm)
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

theorem NestSubst.plain_eq (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂') {k : Nat}
    {marks : Name → Nat → Prop} {A : Term k Γ'} (ρ : Fin k → Nat)
    (hpos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false → Term.Positive marks x A)
    (hpl : (A.nest (fun _ => none) @ν₁).isPlain = true) :
    (A.atLevels ρ).subst σ₁' = (A.atLevels ρ).subst σ₁ ∧
      (A.atLevels ρ).subst σ₂' = (A.atLevels ρ).subst σ₂ :=
  h.term_eq fun e x hx => (Term.Positive.avoids (ν := @ν₁)
    (fun hp => by rw [hp] at hx; exact nomatch hx) (hpos e x hx)
    (Nest.isPlain_iff.1 hpl)).substLevels _

theorem NestSubst.plain_eq_liftN (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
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

theorem NestSubst.reads_of_plain (h : NestSubst sig ι rd ctx @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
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

variable {α I : Type} {rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop} {Δ : Scope}
  {pctx : Context 0 Δ} {ns₁ ns₂ : List (Nest α)}
  {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Δ}

theorem NestSubst.params_var
    (ih : NestSubst sig ι rd pctx (fun x => x) (Nesting.ofArgs ns₁) (Nesting.ofArgs ns₂) @θ₁ @θ₂
      @θ₁' @θ₂')
    (A₀ : Term 0 Δ) {l₁ l₂ : Nest α} {t₁ t₂ t₁' t₂' : Term 0 []}
    (hpl : l₁.isPlain = l₂.isPlain) (hl : l₁.isPlain = true → t₁' = t₁)
    (hr : l₁.isPlain = true → t₂' = t₂)
    (hv : l₁.isPlain = false → ∀ s, rd s .plain .plain t₁ t₂ →
      rd s l₁ l₂ t₁' t₂')
    (hq : l₁.isPlain = false → ∀ q v k, Computesι sig ι t₁ v → v.IsTypeOfSort sig q k →
      (∃ k, t₁'.IsTypeOfSort sig q k) ∧ ∃ k, t₂'.IsTypeOfSort sig q k) :
    NestSubst sig ι rd (pctx.var A₀) (fun x => x) (Nesting.ofArgs (l₁ :: ns₁))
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
    (ih : NestSubst sig ι rd pctx (fun x => x) (Nesting.ofArgs ns₁) (Nesting.ofArgs ns₂) @θ₁ @θ₂
      @θ₁' @θ₂')
    {ps : List Parameter} (Θ₀ : Telescope 0 Δ ps) (A₀ : Term 0 (Δ.extend ps.length))
    (ψ : ResultOwnership Grade ps.length) {l₁ l₂ : Nest α}
    {f₁ f₂ f₁' f₂' : Term 0 (Scope.extend [] ps.length)}
    (hpl : l₁.isPlain = l₂.isPlain) (hl : l₁.isPlain = true → f₁' = f₁)
    (hr : l₁.isPlain = true → f₂' = f₂)
    (hso : l₁.isPlain = false → ∀ s τ₁ τ₂,
      EqSubst sig ι (Context.empty.append (Θ₀.subst fun x => θ₁ x)) τ₁ τ₂ →
      rd s .plain .plain (f₁.subst τ₁) (f₂.subst τ₂) →
        rd s l₁ l₂ (f₁'.subst τ₁) (f₂'.subst τ₂))
    (hsoq : l₁.isPlain = false → ∀ τ₁ τ₂,
      EqSubst sig ι (Context.empty.append (Θ₀.subst fun x => θ₁ x)) τ₁ τ₂ →
      ∀ q v k, Computesι sig ι (f₁.subst τ₁) v → v.IsTypeOfSort sig q k →
        (∃ k, (f₁'.subst τ₁).IsTypeOfSort sig q k) ∧ ∃ k, (f₂'.subst τ₂).IsTypeOfSort sig q k) :
    NestSubst sig ι rd (pctx.secondOrder Θ₀ A₀ ψ) (fun x => x) (Nesting.ofArgs (l₁ :: ns₁))
      (Nesting.ofArgs (l₂ :: ns₂)) (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
      (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂) (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁')
      (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂') where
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
  var x hx := by
    cases x with
    | succ x => exact ih.var x hx
  secondOrder X _ _ hX hp s τ₁ τ₂ hτ hr := by
    cases hX with
    | zero =>
      rw [Telescope.subst_rename_of
        (θ := fun x => Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁ x) (α := Ren.weaken)
        (θ' := fun x => θ₁ x) (fun _ => rfl)] at hτ
      exact hso hp s τ₁ τ₂ hτ hr
    | succSecondOrder hX =>
      rw [Telescope.subst_rename_of
        (θ := fun x => Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁ x) (α := Ren.weaken)
        (θ' := fun x => θ₁ x) (fun _ => rfl)] at hτ
      exact ih.secondOrder _ hX hp s τ₁ τ₂ hτ hr
  varQuality x hx := by
    cases x with
    | succ x => exact ih.varQuality x hx
  secondOrderQuality X _ _ hX hp τ₁ τ₂ hτ := by
    cases hX with
    | zero =>
      rw [Telescope.subst_rename_of
        (θ := fun x => Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁ x) (α := Ren.weaken)
        (θ' := fun x => θ₁ x) (fun _ => rfl)] at hτ
      exact hsoq hp τ₁ τ₂ hτ
    | succSecondOrder hX =>
      rw [Telescope.subst_rename_of
        (θ := fun x => Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁ x) (α := Ren.weaken)
        (θ' := fun x => θ₁ x) (fun _ => rfl)] at hτ
      exact ih.secondOrderQuality _ hX hp τ₁ τ₂ hτ

end

/-! ## Soundness of the Typing

The soundness of the typing is a hypothesis of the properties that read the judgments typed in the
signatures before. -/

/-- The soundness of the typing of the judgments that the nested types read, in the signatures whose
entries the signature `Σ` gives their meaning.
The properties of the nested types take it as a hypothesis, since the soundness of the typing, which
proves it, is proved from them. -/
structure TypingSound (sig : Signature) (ι : Interpretation) : Prop where
  /-- A typing. -/
  hasType : ∀ {sigT : Signature} {k : Nat} {Γ : Scope} {ctx : Context k Γ} {t A : Term k Γ},
    sig.ValidEntries ι sigT → HasType sigT ctx t A → ValidTerm sig ι ctx t A
  /-- A telescope in a sort. -/
  wfTelescope : ∀ {sigT : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter}
    {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κ : Universe k},
    sig.ValidEntries ι sigT → WfTelescope sigT ctx Θ κ → ValidTelescope sig ι ctx Θ κ
  /-- Arguments of a telescope. -/
  hasArgs : ∀ {sigT : Signature} {k : Nat} {Γ : Scope} {ps : List Parameter} {ctx : Context k Γ}
    {ts : Args k Γ ps} {Θ : Telescope k Γ ps},
    sig.ValidEntries ι sigT → HasArgs sigT ctx ts Θ → ValidArgs sig ι ctx ts Θ
  /-- Arguments of an instance. -/
  hasInstanceArgs : ∀ {sigT : Signature} {k : Nat} {Γ Δ : Scope} {ctx : Context k Γ}
    {as : InstanceArgs k Γ Δ} {params : Context k Δ},
    sig.ValidEntries ι sigT → HasInstanceArgs sigT ctx as params →
      ValidInstanceArgs sig ι ctx as params

/-! ## Nested Types of a Signature

A type whose nesting has a position is a variable with a position, read as given, or an instance of
a declared type whose arguments have positions, which each graph reads by its own clause. -/

/-- The types typed in the signature `Σ_T` and strictly positive in the variables with a position
are read by `rd` at their nestings, at the second pair of two pairs of substitutions, when they are
read without position at the first pair, whose substitutions of the context are equal.
The strict positivity reads the parameters that a block `𝒟` whose names are fresh declares, and
those that the codata types of `Σ_T` do. -/
def ReadsNested {α I : Type} (sig : Signature) (ι : Interpretation)
    (rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) (sigT : Signature) : Prop :=
  ∀ {k : Nat} {Γ : Scope} {ctx : Context k Γ} {A T : Term k Γ}, HasType sigT ctx A T →
    ∀ (decl : TypeDeclaration), (∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) →
    ∀ (ρ : Fin k → Nat) {Γ' : Scope} (β : Ren Γ' Γ) {ν₁ ν₂ : Nesting α Γ'}
      {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'},
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive (sigT.MapsIn decl) x (A.rename β)) →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => σ₁ (β x)) (fun x => σ₂ (β x)) →
      NestSubst sig ι rd (ctx.atLevels ρ) @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂' → ∀ s,
      rd s .plain .plain (((A.rename β).atLevels ρ).subst σ₁)
        (((A.rename β).atLevels ρ).subst σ₂) →
      rd s ((A.rename β).nest (fun _ => none) @ν₁)
        ((A.rename β).nest (fun _ => none) @ν₂) (((A.rename β).atLevels ρ).subst σ₁')
        (((A.rename β).atLevels ρ).subst σ₂')

/-- The clause of the instances of a reading `rd` at the head reading `rdH` and at the marks `heads`
of the head types: an instance of a declared type, typed in the signature `Σ_T`, whose arguments
are strictly positive in the variables with a position, at the parameters that `heads` marks, and
one of whose arguments has a position, is read by `rdH` at its nesting, at the second pair of two
pairs of substitutions, when it is read by `rd` without position at the first pair, and when its
arguments give the parameters of the type two pairs of substitutions, read by `rd` at the nestings
of the arguments. -/
def ReadsHeads {α I : Type} (sig : Signature) (ι : Interpretation)
    (rd rdH : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) (sigT : Signature)
    (heads : TypeDeclaration → Name → Nat → Prop) : Prop :=
  ∀ {k : Nat} {Γ Δ : Scope} {ctx : Context k Γ} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {T : Term k Γ},
    HasType sigT ctx (.inst D qs ls ps as) T →
    ∀ (decl : TypeDeclaration), (∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) →
    ∀ (ρ : Fin k → Nat) {Γ' : Scope} (β : Ren Γ' Γ) {ν₁ ν₂ : Nesting α Γ'}
      {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'},
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        InstanceArgs.Positive (sigT.MapsIn decl) (heads decl D) x (as.rename β)) →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => σ₁ (β x)) (fun x => σ₂ (β x)) →
      (∀ {e : Scope.Entry} (x : Var Γ' e), (ν₁ x).isPlain = (ν₂ x).isPlain) →
      (∀ {params : Context k Δ}, HasInstanceArgs sigT ctx as params →
        NestSubst sig ι rd (params.atLevels ρ) (fun x => x)
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁))
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₂))
          (((as.rename β).atLevels ρ).subst σ₁).toSubst
          (((as.rename β).atLevels ρ).subst σ₂).toSubst
          (((as.rename β).atLevels ρ).subst σ₁').toSubst
          (((as.rename β).atLevels ρ).subst σ₂').toSubst) →
      (((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν₁).isPlain = false → ∀ s,
      rd s .plain .plain ((((Term.inst D qs ls ps as).rename β).atLevels ρ).subst σ₁)
        ((((Term.inst D qs ls ps as).rename β).atLevels ρ).subst σ₂) →
      rdH s (((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν₁)
        (((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν₂)
        ((((Term.inst D qs ls ps as).rename β).atLevels ρ).subst σ₁')
        ((((Term.inst D qs ls ps as).rename β).atLevels ρ).subst σ₂')

/-- The clause of the instances of a reading `rd`: an instance of a declared type, typed in the
signature `Σ_T`, whose arguments are strictly positive in the variables with a position, and one of
whose arguments has a position, is read by `rd` at its nesting, at the second pair of two pairs of
substitutions, when it is read without position at the first pair, and when its arguments give the
parameters of the type two pairs of substitutions, at the nestings of the arguments. -/
def ReadsInstances {α I : Type} (sig : Signature) (ι : Interpretation)
    (rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) (sigT : Signature) : Prop :=
  ReadsHeads sig ι rd rd sigT sigT.MapsIn

section

variable {α I : Type} {rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop}

/-! ## Readings

A reading has a clause for a destructor whose result has no position, one for a destructor whose
result has a position, and one for a recursive destructor. -/

/-- The destructors of a codata type, read at two marks of the types of its block, at two nestings
of their scope and at two closed substitutions, with one relation. -/
abbrev Reading.Codata (α I : Type) : Type :=
  I → (Name → Option α) → (Name → Option α) → {Γ : Scope} → {ns : List Name} →
    Nesting α Γ → Nesting α Γ → Destructors 0 Γ ns → Subst 0 [] Γ → Subst 0 [] Γ → Prop

/-- The clause of a reading for a destructor whose result has no position, for the property `dr` of
the destructors and the sorts `ok` of the reading. -/
def Reading.PlainHead (sig : Signature) (ι : Interpretation) {α I : Type}
    (dr : Reading.Codata α I) (ok : I → Universe 0 → Prop) : Prop :=
  ∀ {i : I} {κ κ₁ : Universe 0}, ok i κ → ∀ {m₁ m₂ : Name → Option α} {Γ : Scope} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {ν₁ ν₂ : Nesting α Γ} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ},
    B.nest m₁ (Nesting.liftN ps.length @ν₁) = .plain →
    B.nest m₂ (Nesting.liftN ps.length @ν₂) = .plain →
    ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂) →
    Θ.subst θ₁' = Θ.subst θ₁ → Θ.subst θ₂' = Θ.subst θ₂ → κ₁ ≼ κ →
    (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))
        (.sort κ₁)) →
    (∀ τ, B.subst (Subst.append θ₁' τ) = B.subst (Subst.append θ₁ τ)) →
    (∀ τ, B.subst (Subst.append θ₂' τ) = B.subst (Subst.append θ₂ τ)) →
    (∀ f₁ f₂, (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        ValidEqTerm₀ sig ι (f₁.subst τ₁) (f₂.subst τ₂) (B.subst (Subst.append θ₁ τ₁))) →
      dr i m₁ m₂ (Nesting.lift (e := .secondOrder ps ψ) @ν₁)
        (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
        (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂)) →
    dr i m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ B κ₁ ψ ds) @θ₁' @θ₂'

/-- The clause of a reading for a destructor whose result has a position, which no mark reaches, for
the property `rd` of the types, the property `dr` of the destructors and the sorts `ok` of the
reading.
The result is read in every sort of the reading that is the sort it records, and is a type of a sort
of the quality of that sort. -/
def Reading.NestedHead (sig : Signature) (ι : Interpretation) {α I : Type}
    (rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) (dr : Reading.Codata α I)
    (ok : I → Universe 0 → Prop) : Prop :=
  ∀ {i : I} {κ : Universe 0}, ok i κ → ∀ {m₁ m₂ : Name → Option α} {Γ : Scope} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {B : Term 0 (Γ.extend ps.length)} {κ₁ : Universe 0} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {ν₁ ν₂ : Nesting α Γ} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ},
    B.nest m₁ (Nesting.liftN ps.length @ν₁) = B.nest (fun _ => none) (Nesting.liftN ps.length @ν₁) →
    B.nest m₂ (Nesting.liftN ps.length @ν₂) = B.nest (fun _ => none) (Nesting.liftN ps.length @ν₂) →
    B.nest (fun _ => none) (Nesting.liftN ps.length @ν₁) ≠ .plain →
    B.nest (fun _ => none) (Nesting.liftN ps.length @ν₂) ≠ .plain →
    ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂) →
    Θ.subst θ₁' = Θ.subst θ₁ → Θ.subst θ₂' = Θ.subst θ₂ → κ₁ ≼ κ →
    (∀ j, ok j κ₁ → ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      rd j (B.nest (fun _ => none) (Nesting.liftN ps.length @ν₁))
        (B.nest (fun _ => none) (Nesting.liftN ps.length @ν₂))
        (B.subst (Subst.append θ₁' τ₁)) (B.subst (Subst.append θ₂' τ₂))) →
    (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      (∃ k, (B.subst (Subst.append θ₁' τ₁)).IsTypeOfSort sig κ₁.quality k) ∧
        ∃ k, (B.subst (Subst.append θ₂' τ₂)).IsTypeOfSort sig κ₁.quality k) →
    (∀ f₁ f₂, dr i m₁ m₂ (Nesting.lift (e := .secondOrder ps ψ) @ν₁)
      (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
      (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂)) →
    dr i m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ B κ₁ ψ ds) @θ₁' @θ₂'

/-- The clause of a reading for a recursive destructor, for the property `blk` of the positions of
the block, the property `dr` of the destructors and the sorts `ok` of the reading: its result is an
instance of a marked type of the block, of the sort of the block, whose instances are read at the
marks by `blk` at equal arguments and are types of sorts of the quality of the sort of the block,
and the destructors after it, which do not depend on it, are read at any abstractions. -/
def Reading.RecursiveHead (sig : Signature) (ι : Interpretation) {α I : Type}
    (blk : I → α → α → Term 0 [] → Term 0 [] → Prop) (dr : Reading.Codata α I)
    (ok : I → Universe 0 → Prop) : Prop :=
  ∀ {i : I} {κ : Universe 0}, ok i κ → ∀ {m₁ m₂ : Name → Option α} {Γ : Scope} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps} {D : Name}
    {qs : List Quality} {ls : List (Level 0)} {ps' : List Grade} {Δ : Scope}
    {as : InstanceArgs 0 (Γ.extend ps.length) Δ} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {ν₁ ν₂ : Nesting α Γ} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ} {y₁ y₂ : α},
    m₁ D = some y₁ → m₂ D = some y₂ →
    ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ (Θ.subst θ₁) (Θ.subst θ₂) →
    Θ.subst θ₁' = Θ.subst θ₁ → Θ.subst θ₂' = Θ.subst θ₂ →
    (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      blk i y₁ y₂ ((Term.inst D qs ls ps' as).subst (Subst.append θ₁' τ₁))
        ((Term.inst D qs ls ps' as).subst (Subst.append θ₂' τ₂))) →
    (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      (∃ k, ((Term.inst D qs ls ps' as).subst (Subst.append θ₁' τ₁)).IsTypeOfSort sig
          κ.quality k) ∧
        ∃ k, ((Term.inst D qs ls ps' as).subst (Subst.append θ₂' τ₂)).IsTypeOfSort sig
          κ.quality k) →
    (∀ f₁ f₂, dr i m₁ m₂ (Nesting.lift (e := .secondOrder ps ψ) @ν₁)
      (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
      (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂)) →
    dr i m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ (.inst D qs ls ps' as) κ ψ ds) @θ₁' @θ₂'

/-- The fields of a constructor, read at two marks of the types of a block, at two nestings of their
scope and at two closed substitutions, with one relation. -/
abbrev Reading.Fields (α I : Type) : Type :=
  I → (Name → Option α) → (Name → Option α) → {Γ : Scope} → {ps : List Parameter} →
    Nesting α Γ → Nesting α Γ → Telescope 0 Γ ps → Subst 0 [] Γ → Subst 0 [] Γ → Prop

/-- The clause of a reading for a field whose type has no position, for the property `tr` of the
fields and the sorts `ok` of the reading: its types are equal types of a sort that a sort of the
reading bounds, which compute only to types of sorts of the quality `type` when run time uses the
field, and the fields after it are read at equal terms of them. -/
def Reading.PlainField (sig : Signature) (ι : Interpretation) {α I : Type}
    (tr : Reading.Fields α I) (ok : I → Universe 0 → Prop) : Prop :=
  ∀ {i : I} {κ κ₁ : Universe 0}, ok i κ → ∀ {m₁ m₂ : Name → Option α} {Γ : Scope}
    {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term 0 Γ}
    {Θ : Telescope 0 (.var :: Γ) ps} {ν₁ ν₂ : Nesting α Γ} {θ₁ θ₂ : Subst 0 [] Γ},
    A.nest m₁ @ν₁ = .plain → A.nest m₂ @ν₂ = .plain → κ₁ ≼ κ →
    ValidEqTerm₀ sig ι (A.subst θ₁) (A.subst θ₂) (.sort κ₁) →
    (p.usage ∉ Mode.oneOne.erased →
      (A.subst θ₁).ComputesToType sig ι ∧ (A.subst θ₂).ComputesToType sig ι) →
    (∀ a₁ a₂, ValidEqTerm₀ sig ι a₁ a₂ (A.subst θ₁) →
      tr i m₁ m₂ (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂) Θ
        (Subst.snoc (e := .var) θ₁ a₁) (Subst.snoc (e := .var) θ₂ a₂)) →
    tr i m₁ m₂ @ν₁ @ν₂ (.cons q p A Θ) θ₁ θ₂

/-- The clause of a reading for a field whose type has a position, for the property `rd` of the
types and the property `tr` of the fields: its types, which no mark reaches, are read at their
nestings, compute only to types of sorts of the quality `type` when run time uses the field, and
the fields after it, which do not depend on it, are read at any terms. -/
def Reading.NestedField (sig : Signature) (ι : Interpretation) {α I : Type}
    (rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) (tr : Reading.Fields α I) : Prop :=
  ∀ {i : I} {m₁ m₂ : Name → Option α} {Γ : Scope} {ps : List Parameter} {q : Grade}
    {p : Parameter} {A : Term 0 Γ} {Θ : Telescope 0 (.var :: Γ) ps} {ν₁ ν₂ : Nesting α Γ}
    {θ₁ θ₂ : Subst 0 [] Γ},
    A.nest m₁ @ν₁ = A.nest (fun _ => none) @ν₁ → A.nest m₂ @ν₂ = A.nest (fun _ => none) @ν₂ →
    A.nest m₁ @ν₁ ≠ .plain → A.nest m₂ @ν₂ ≠ .plain →
    rd i (A.nest m₁ @ν₁) (A.nest m₂ @ν₂) (A.subst θ₁) (A.subst θ₂) →
    (p.usage ∉ Mode.oneOne.erased →
      (A.subst θ₁).ComputesToType sig ι ∧ (A.subst θ₂).ComputesToType sig ι) →
    (∀ a₁ a₂, tr i m₁ m₂ (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂) Θ
      (Subst.snoc (e := .var) θ₁ a₁) (Subst.snoc (e := .var) θ₂ a₂)) →
    tr i m₁ m₂ @ν₁ @ν₂ (.cons q p A Θ) θ₁ θ₂

/-- The clause of a reading for a recursive field, for the property `blk` of the positions of the
block and the property `tr` of the fields: its type is an instance of a marked type of the block,
whose instances are read at the marks by `blk`, and the fields after it, which do not depend on it,
are read at any terms. -/
def Reading.RecursiveField {α I : Type} (blk : I → α → α → Term 0 [] → Term 0 [] → Prop)
    (tr : Reading.Fields α I) : Prop :=
  ∀ {i : I} {m₁ m₂ : Name → Option α} {Γ : Scope} {ps : List Parameter} {q : Grade}
    {p : Parameter} {D : Name} {qs : List Quality} {ls : List (Level 0)} {ps' : List Grade}
    {Δ : Scope} {as : InstanceArgs 0 Γ Δ} {Θ : Telescope 0 (.var :: Γ) ps}
    {ν₁ ν₂ : Nesting α Γ} {θ₁ θ₂ : Subst 0 [] Γ} {y₁ y₂ : α},
    m₁ D = some y₁ → m₂ D = some y₂ →
    blk i y₁ y₂ ((Term.inst D qs ls ps' as).subst θ₁) ((Term.inst D qs ls ps' as).subst θ₂) →
    (∀ a₁ a₂, tr i m₁ m₂ (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂) Θ
      (Subst.snoc (e := .var) θ₁ a₁) (Subst.snoc (e := .var) θ₂ a₂)) →
    tr i m₁ m₂ @ν₁ @ν₂ (.cons q p (.inst D qs ls ps' as) Θ) θ₁ θ₂

/-- A reading of the nested types: a property of two closed types and of their nestings, such as the
graph of the nestings of the equality, or that of run time, reading both types with one relation,
with the clauses that these graphs satisfy. -/
structure Reading (sig : Signature) (ι : Interpretation) (α I : Type) where
  /-- Two closed types are read at their nestings, with one relation, at the head of the type of a
  nested field when the flag is set. -/
  rd : Bool → I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop
  /-- The destructors of a codata type are read at two marks of the types of its block, at two
  nestings of their scope and at two closed substitutions, with one relation. -/
  dr : Reading.Codata α I
  /-- The sorts in which the destructors are read. -/
  ok : I → Universe 0 → Prop
  /-- Equal types of a sort that a sort of the reading bounds are read without position. -/
  plain : ∀ {i : I} {κ κ₁ : Universe 0} {A₁ A₂ : Term 0 []}, ok i κ → κ₁ ≼ κ →
    ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁) → rd false i .plain .plain A₁ A₂
  /-- No destructor is read. -/
  nil : ∀ {i : I} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
    {θ₁ θ₂ : Subst 0 [] Γ}, dr i m₁ m₂ @ν₁ @ν₂ .nil @θ₁ @θ₂
  /-- A destructor whose result has no position is read with the destructors after it. -/
  plain_head : Reading.PlainHead sig ι dr ok
  /-- A destructor whose result has a position is read with the destructors after it. -/
  nested_head : Reading.NestedHead sig ι (rd false) dr ok
  /-- Two closed instances of the types of a block are read at the positions that two marks give
  them, with one relation. -/
  blk : I → α → α → Term 0 [] → Term 0 [] → Prop
  /-- A recursive destructor is read with the destructors after it. -/
  recursive_head : Reading.RecursiveHead sig ι blk dr ok
  /-- An instance of a codata type none of whose destructors is nested or recursive to another type
  of its block, and, below the head of the type of a nested field, none of whose destructors is
  recursive, is read at the nestings of its arguments, when its destructors are read at its
  instances at the uniform arguments and at equal arguments of the parameters that vary, with its
  instances in the results of its recursive destructors read by any relations that a reading of the
  positions gives them.
  When a destructor is recursive, the signature has the prelude, and the instances of the type at
  the uniform arguments of each pair of arguments, at arguments of the parameters that vary that the
  equality relates, are closed under its destructors. -/
  inst : ∀ {i : I} (top : Bool) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    {νs₁ νs₂ : List (Nest α)} (_ : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps),
    (top = false → (T.body hI.inst).Plain decl.names) →
    (top = true → (T.body hI.inst).Direct decl.names D) →
    (¬ (T.body hI.inst).Plain decl.names → sig.HasPrelude ∧
      CodataType.SupportClosed sig ι D T hI.toAsMany hI.sort.level.closedValue
        (fun m _ => levelRel sig ι m)
        ((decl.varyingRel sig ι hI as₁ as₁' as₁ as₁').only D) ∧
      CodataType.SupportClosed sig ι D T hI.toAsMany hI.sort.level.closedValue
        (fun m _ => levelRel sig ι m)
        ((decl.varyingRel sig ι hI as₂ as₂' as₂ as₂').only D)) →
    decl.constraint hI.inst →
    ValidCtx₀ sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) →
    EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      ((as₁.uniform decl.varying).withVarying (as₁'.varying decl.varying)).toSubst
      ((as₂.uniform decl.varying).withVarying (as₂'.varying decl.varying)).toSubst →
    rd false i .plain .plain (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) →
    ∃ j, ok j ((decl.sort hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) ∧
      ((∀ m₁ m₂ : Name → α,
          (∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
            blk j (m₁ D) (m₂ D)
              (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
                fun x => (hI.levelSubst x).closedValue).subst
                ((as₁'.uniform decl.varying).withVarying bs₁).toSubst)
              (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
                fun x => (hI.levelSubst x).closedValue).subst
                ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
          ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
            dr j (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) (Nesting.ofArgs νs₁)
              (Nesting.ofArgs νs₂)
              ((T.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂'.uniform decl.varying).withVarying bs₂).toSubst) →
        rd top i (.inst νs₁) (.inst νs₂) (.inst D qs ls ps as₁') (.inst D qs ls ps as₂'))
  /-- The fields of a constructor are read at two marks of the types of a block, at two nestings of
  their scope and at two closed substitutions, with one relation. -/
  tr : Reading.Fields α I
  /-- No field is read. -/
  tr_nil : ∀ {i : I} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
    {θ₁ θ₂ : Subst 0 [] Γ}, tr i m₁ m₂ @ν₁ @ν₂ .nil θ₁ θ₂
  /-- A field whose type has no position is read with the fields after it. -/
  plain_field : Reading.PlainField sig ι tr ok
  /-- A field whose type has a position is read with the fields after it. -/
  nested_field : Reading.NestedField sig ι (rd false) tr
  /-- A recursive field is read with the fields after it. -/
  recursive_field : Reading.RecursiveField blk tr
  /-- An instance of a data type none of whose fields is nested is read at the nestings of its
  arguments, when the fields of each constructor of its block are read at the instances of the
  block at the uniform arguments and at equal arguments of the parameters that vary, with the
  instances of the block at their positions read by any relations that a reading of the positions
  gives them. -/
  instData : ∀ {i : I} {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    {νs₁ νs₂ : List (Nest α)} (_ : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps),
    decl.constraint hI.inst →
    ValidCtx₀ sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) →
    EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      ((as₁.uniform decl.varying).withVarying (as₁'.varying decl.varying)).toSubst
      ((as₂.uniform decl.varying).withVarying (as₂'.varying decl.varying)).toSubst →
    rd false i .plain .plain (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) →
    ∃ j, ok j ((decl.sort hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) ∧
      ((∀ m₁ m₂ : Name → α,
          (∀ D' ∈ decl.names, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
            blk j (m₁ D') (m₂ D')
              (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
                fun x => (hI.levelSubst x).closedValue).subst
                ((as₁'.uniform decl.varying).withVarying bs₁).toSubst)
              (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
                fun x => (hI.levelSubst x).closedValue).subst
                ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
          ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
            tr j (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) (Nesting.ofArgs νs₁)
              (Nesting.ofArgs νs₂)
              ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂'.uniform decl.varying).withVarying bs₂).toSubst) →
        rd false i (.inst νs₁) (.inst νs₂) (.inst D qs ls ps as₁') (.inst D qs ls ps as₂'))

/-! ## Quality of a Type at a Position

A type with a position is a variable with a position or an instance whose arguments have positions,
so that, at the substitutions that give the variables with a position types of the quality of the
types to which the first substitution at which the judgments are meaningful computes, it is a type
of a sort of the quality of the type to which it computes at that substitution. -/

theorem Computes.inst_inv {sig' : Signature} {Δ : Scope} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] Δ} {v : Term 0 []} :
    Computes sig' (.inst D qs ls ps as) v → v = .inst D qs ls ps as
  | ⟨.refl _, _⟩ => rfl
  | ⟨.step h _, _⟩ => nomatch h

theorem Term.nestQuality (hS : TypingSound sig ι) {sigT : Signature}
    (hent : sig.ValidEntries ι sigT) {marks : Name → Nat → Prop} {k : Nat} (ρ : Fin k → Nat)
    {Γ : Scope} {ctx : Context k Γ} {T : Term k Γ} {Γ' : Scope} (β : Ren Γ' Γ)
    {ν₁ ν₂ : Nesting α Γ'} {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'} :
    (A : Term k Γ) → HasType sigT ctx A T →
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive marks x (A.rename β)) →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => σ₁ (β x)) (fun x => σ₂ (β x)) →
      NestSubst sig ι rd (ctx.atLevels ρ) @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂' →
      ((A.rename β).nest (fun _ => none) @ν₁).isPlain = false → ∀ q v n,
      Computesι sig ι (((A.rename β).atLevels ρ).subst σ₁) v → v.IsTypeOfSort sig q n →
      (∃ k, (((A.rename β).atLevels ρ).subst σ₁').IsTypeOfSort sig q k) ∧
        ∃ k, (((A.rename β).atLevels ρ).subst σ₂').IsTypeOfSort sig q k
  | .var (e := .var) x .nil, _, _, _, hNS, hpl, q, v, n, hv, hq =>
    hNS.varQuality (β x) hpl q v n hv hq
  | .var (e := .secondOrder ps ψ) X ts, hA, hpos, hE, hNS, hpl, q, v, n, hv, hq => by
    obtain ⟨Θ, A', hX, hts⟩ := hA.secondOrder_inv
    have hfree : ∀ (e : Scope.Entry) (y : Var Γ' e), (ν₁ y).isPlain = false →
        ((ts.rename β).atLevels ρ).Avoids y := fun e y hy => by
      have h := hpos e y hy
      rw [Term.rename] at h
      exact h.var_args.substLevels _
    obtain ⟨et₁, et₂⟩ := hNS.args_eq hfree
    have ets : ∀ σ : Subst 0 [] Γ', ((ts.rename β).atLevels ρ).subst σ =
        (ts.atLevels ρ).subst (fun x => σ (β x)) := fun σ => by
      rw [Args.atLevels, Args.substLevels_rename]
      exact Args.subst_rename_of (fun _ => rfl) _
    have hsub : ∀ σ : Subst 0 [] Γ', (((Term.var X ts).rename β).atLevels ρ).subst σ =
        (σ (β X)).subst (((ts.rename β).atLevels ρ).subst σ).toSubst := fun σ => by
      rw [Term.rename, Term.atLevels, Term.substLevels, Term.subst]
      exact Term.instantiate_eq_subst _ _
    have hnest : ((Term.var X ts).rename β).nest (fun _ => none) @ν₁ = ν₁ (β X) := by
      rw [Term.rename, Term.nest]
    rw [hnest] at hpl
    rw [hsub, ets] at hv
    rw [hsub, hsub, et₁, et₂, ets, ets]
    exact hNS.secondOrderQuality X (hX.substLevels _) hpl _ _ ((hS.hasArgs hent hts ρ).2 _ _ hE)
      q v n hv hq
  | .inst D qs ls ps as, _, _, _, _, _, q, v, n, hv, hq => by
    obtain rfl := Computes.inst_inv hv
    exact ⟨⟨n, hq.inst_args⟩, ⟨n, hq.inst_args⟩⟩
  | .sort _, _, _, _, _, hpl, _, _, _, _, _ | .const _ _ _ _, _, _, _, _, hpl, _, _, _, _, _
  | .ctor _ _ _ _ _ _ _, _, _, _, _, hpl, _, _, _, _, _
  | .recursor _ _ _ _ _ _ _ _ _ _ _ _, _, _, _, _, hpl, _, _, _, _, _
  | .obs _ _ _ _ _ _ _ _, _, _, _, _, hpl, _, _, _, _, _
  | .corec _ _ _ _ _ _ _ _ _, _, _, _, _, hpl, _, _, _, _, _
  | .equality .., _, _, _, _, hpl, _, _, _, _, _ | .refl .., _, _, _, _, hpl, _, _, _, _, _
  | .transp .., _, _, _, _, hpl, _, _, _, _, _ | .propExt .., _, _, _, _, hpl, _, _, _, _, _
  | .coind .., _, _, _, _, hpl, _, _, _, _, _ => nomatch hpl

/-! ## Nestings Without the Names of a Block

A term typed in a signature none of whose entries declares a name of the block has the same nesting
whether the names of the block are marked or not. -/

section

variable {k : Nat}

mutual

theorem Term.nest_of_fresh {α : Type} {sigT : Signature} (mark : Name → Option α)
    (hmark : ∀ e ∈ sigT, ∀ D ∈ e.names, mark D = none) :
    {Γ : Scope} → {ctx : Context k Γ} → {T : Term k Γ} → {ν : Nesting α Γ} → (A : Term k Γ) →
      HasType sigT ctx A T → A.nest mark @ν = A.nest (fun _ => none) @ν
  | _, _, _, _, .var _ _, _ => rfl
  | _, ctx, _, _, .inst D qs ls ps as, hA => by
    have h : mark D = none ∧ ∃ params, HasInstanceArgs sigT ctx as params := by
      obtain ⟨decl, hΔ, _, hD, -, has⟩ := hA.inst_inv
      subst hΔ
      have hm : D ∈ decl.names := by
        rcases hD.2 with ⟨T, hT, rfl, -⟩ | ⟨T, hT, rfl, -⟩
        · exact TypeDeclaration.name_mem_names hT
        · exact TypeDeclaration.codata_name_mem_names hT
      exact ⟨hmark _ hD.1 D hm, _, has⟩
    obtain ⟨hD, params, has⟩ := h
    rw [Term.nest, Term.nest, hD]
    exact congrArg Nest.ofArgs (InstanceArgs.nest_of_fresh mark hmark as has)
  | _, _, _, _, .sort _, _ => rfl
  | _, _, _, _, .const _ _ _ _, _ => rfl
  | _, _, _, _, .ctor _ _ _ _ _ _ _, _ => rfl
  | _, _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _, _ => rfl
  | _, _, _, _, .obs _ _ _ _ _ _ _ _, _ => rfl
  | _, _, _, _, .corec _ _ _ _ _ _ _ _ _, _ => rfl
  | _, _, _, _, .equality .., _ | _, _, _, _, .refl .., _
  | _, _, _, _, .transp .., _ | _, _, _, _, .propExt .., _ | _, _, _, _, .coind .., _ => rfl

theorem InstanceArgs.nest_of_fresh {α : Type} {sigT : Signature} (mark : Name → Option α)
    (hmark : ∀ e ∈ sigT, ∀ D ∈ e.names, mark D = none) :
    {Γ Δ : Scope} → {ctx : Context k Γ} → {ν : Nesting α Γ} → (as : InstanceArgs k Γ Δ) →
      {params : Context k Δ} → HasInstanceArgs sigT ctx as params →
      as.nest mark @ν = as.nest (fun _ => none) @ν
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .snoc (e := .var) as a, _, .var has ha => by
    rw [InstanceArgs.nest, InstanceArgs.nest, Term.nest_of_fresh mark hmark a ha,
      InstanceArgs.nest_of_fresh mark hmark as has]
  | _, _, _, _, .snoc (e := .secondOrder _ _) as B, _, .secondOrder has hB => by
    rw [InstanceArgs.nest, InstanceArgs.nest, Term.nest_of_fresh mark hmark B hB,
      InstanceArgs.nest_of_fresh mark hmark as has]

end

/-- A type typed in a signature whose entries declare no name of a block, renamed, has the same
nesting whether the names of the block are marked or not. -/
theorem Term.nest_marks_rename {α : Type} {sigT : Signature} {names : List Name}
    (fresh : ∀ e ∈ sigT, ∀ D ∈ names, D ∉ e.names) (m : Name → α) {Γ Γ' : Scope}
    {ctx : Context k Γ} {A T : Term k Γ} (hA : HasType sigT ctx A T) (β : Ren Γ' Γ)
    (ν : Nesting α Γ') :
    (A.rename β).nest (Nest.marks names m) @ν = (A.rename β).nest (fun _ => none) @ν := by
  rw [Term.nest_rename _ β (ν := fun x => ν (β x)) (fun _ _ => rfl),
    Term.nest_rename _ β (ν := fun x => ν (β x)) (fun _ _ => rfl),
    Term.nest_of_fresh (Nest.marks names m)
      (fun e he D hD => ite_eq_right fun h => fresh e he D h hD) A hA]

end

/-! ## Destructors of a Codata Type

The destructors of a codata type none of whose destructors is recursive are read by a reading. -/

section

variable {α I : Type}

theorem WfDestructors.head_valid {α I : Type}
    {rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop} (hS : TypingSound sig ι)
    {sigT : Signature} (hent : sig.ValidEntries ι sigT) {k : Nat}
    {Γ : Scope} {ctx : Context k Γ} {ps : List Parameter} {Θ : Telescope k Γ ps}
    {B : Term k (Γ.extend ps.length)} {κ₁ κ : Universe k}
    (hΘ : WfTelescope sigT ctx Θ ⟨.type, κ.level⟩) (hB : HasType sigT (ctx.append Θ) B (.sort κ₁))
    (ρ : Fin k → Nat) {Γ' : Scope} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'}
    {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'}
    (hΘav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
      ((Θ.rename β).atLevels ρ).Avoids x)
    (hE : EqSubst sig ι (ctx.atLevels ρ) (fun x => θ₁ (β x)) (fun x => θ₂ (β x)))
    (hNS : NestSubst sig ι rd (ctx.atLevels ρ) @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂') :
    ((Θ.rename β).atLevels ρ).subst θ₁' = ((Θ.rename β).atLevels ρ).subst θ₁ ∧
      ((Θ.rename β).atLevels ρ).subst θ₂' = ((Θ.rename β).atLevels ρ).subst θ₂ ∧
      ValidEqTelescope₀ sig ι ⟨.type, (κ.atLevels ρ).level⟩
        (((Θ.rename β).atLevels ρ).subst θ₁) (((Θ.rename β).atLevels ρ).subst θ₂) ∧
      ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (((Θ.rename β).atLevels ρ).subst θ₁)) τ₁ τ₂ →
        ValidEqTerm₀ sig ι
          (((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ₁ τ₁))
          (((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ₂ τ₂))
          (.sort (κ₁.atLevels ρ)) := by
  obtain ⟨hΘ₁, hΘ₂⟩ := hNS.telescope_eq hΘav
  refine ⟨hΘ₁, hΘ₂, ?_, fun τ₁ τ₂ hτ => ?_⟩
  · rw [Θ.atLevels_rename_subst ρ @β, Θ.atLevels_rename_subst ρ @β]
    exact (hS.wfTelescope hent hΘ ρ).2 _ _ hE
  · rw [Θ.atLevels_rename_subst ρ @β] at hτ
    rw [B.atLevels_rename_subst_append ρ @β, B.atLevels_rename_subst_append ρ @β]
    have h := hS.hasType hent hB ρ
    simp only [Context.atLevels, Context.substLevels_append] at h
    exact h.2 _ _ ((EqSubst.append_append_iff _ _ _ _ τ₁ τ₂).2 ⟨hE, hτ⟩)

/-- The destructors of a codata type of a block, none of which is nested or recursive to another
type than `D₀`, are read at the marks of the block, at the nestings that give the parameters with a
position the nestings of their arguments, at two pairs of substitutions that give the parameters the
arguments `ā₁`, `ā₂`, `ā₁'` and `ā₂'`, with the instances of `D₀` in the results of the recursive
destructors read at their positions by `hblock`. -/
theorem WfDestructors.reads (R : Reading sig ι α I) (hS : TypingSound sig ι) (i : I)
    {sigT : Signature} {decl : TypeDeclaration} {J : Instance decl.sorts decl.grades} {Γ : Scope}
    {ns : List Name} {ν₀ : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
    {ctx : Context decl.levels Γ} {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels}
    (h : WfDestructors sigT decl J @ν₀ as ctx ds κ) (hent : sig.ValidEntries ι sigT)
    (hread : ReadsNested sig ι (R.rd false) sigT)
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names)
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, sigT.MapsIn decl D j →
      j < decl.uniformScope.length)
    (ρ : Fin decl.levels → Nat) (m₁ m₂ : Name → α) {a₁ a₂ a₁' a₂' : InstanceArgs 0 [] decl.scope}
    (ha : EqSubst sig ι ((decl.params J).atLevels ρ) a₁.toSubst a₂.toSubst) {D₀ : Name}
    (hblock : ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      EqSubst sig ι ((decl.params J).atLevels ρ) ((a₁.uniform decl.varying).withVarying bs₁).toSubst
        ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
      R.blk i (m₁ D₀) (m₂ D₀)
        (((decl.blockInstance J D₀ (.identity decl.scope)).atLevels ρ).subst
          ((a₁'.uniform decl.varying).withVarying bs₁).toSubst)
        (((decl.blockInstance J D₀ (.identity decl.scope)).atLevels ρ).subst
          ((a₂'.uniform decl.varying).withVarying bs₂).toSubst))
    (hsort : ∀ (bs : Args 0 [] decl.varyingParams) (a : InstanceArgs 0 [] decl.scope),
      ∃ k, (((decl.blockInstance J D₀ (.identity decl.scope)).atLevels ρ).subst
        ((a.uniform decl.varying).withVarying bs).toSubst).IsTypeOfSort sig
          (κ.atLevels ρ).quality k)
    {Γ' : Scope} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'} :
    ds.Direct decl.names D₀ → R.ok i (κ.atLevels ρ) →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true → (ν₁ (β x)).isPlain = true) →
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Destructors.Positive (sigT.MapsIn decl) x (ds.rename β)) →
      (as.atLevels ρ).subst (fun x => θ₁ (β x)) = a₁ →
      (as.atLevels ρ).subst (fun x => θ₁' (β x)) = a₁' →
      (as.atLevels ρ).subst (fun x => θ₂' (β x)) = a₂' →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => θ₁ (β x)) (fun x => θ₂ (β x)) →
      NestSubst sig ι (R.rd false) (ctx.atLevels ρ) @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂' →
      R.dr i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) @ν₁ @ν₂
        ((ds.rename β).atLevels ρ) @θ₁' @θ₂' := by
  intro hnn hn hν₀ hpos ha₁ ha₁' ha₂' hE hNS
  suffices H : Derivations.Conclusion
      (wfDestructors := fun sigT decl J {Γ _} ν₀ as ctx ds κ _ =>
        sig.ValidEntries ι sigT → ReadsNested sig ι (R.rd false) sigT →
        (∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) →
        (∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying,
          sigT.MapsIn decl D j → j < decl.uniformScope.length) →
        ∀ (ρ : Fin decl.levels → Nat) (m₁ m₂ : Name → α)
          {a₁ a₂ a₁' a₂' : InstanceArgs 0 [] decl.scope},
        EqSubst sig ι ((decl.params J).atLevels ρ) a₁.toSubst a₂.toSubst → ∀ {D₀ : Name},
        (∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          EqSubst sig ι ((decl.params J).atLevels ρ)
            ((a₁.uniform decl.varying).withVarying bs₁).toSubst
            ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
          R.blk i (m₁ D₀) (m₂ D₀)
            (((decl.blockInstance J D₀ (.identity decl.scope)).atLevels ρ).subst
              ((a₁'.uniform decl.varying).withVarying bs₁).toSubst)
            (((decl.blockInstance J D₀ (.identity decl.scope)).atLevels ρ).subst
              ((a₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
        (∀ (bs : Args 0 [] decl.varyingParams) (a : InstanceArgs 0 [] decl.scope),
          ∃ k, (((decl.blockInstance J D₀ (.identity decl.scope)).atLevels ρ).subst
            ((a.uniform decl.varying).withVarying bs).toSubst).IsTypeOfSort sig
              (κ.atLevels ρ).quality k) →
        ∀ {Γ' : Scope} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'},
        ds.Direct decl.names D₀ → R.ok i (κ.atLevels ρ) →
        (∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true → (ν₁ (β x)).isPlain = true) →
        (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
          Destructors.Positive (sigT.MapsIn decl) x (ds.rename β)) →
        (as.atLevels ρ).subst (fun x => θ₁ (β x)) = a₁ →
        (as.atLevels ρ).subst (fun x => θ₁' (β x)) = a₁' →
        (as.atLevels ρ).subst (fun x => θ₂' (β x)) = a₂' →
        EqSubst sig ι (ctx.atLevels ρ) (fun x => θ₁ (β x)) (fun x => θ₂ (β x)) →
        NestSubst sig ι (R.rd false) (ctx.atLevels ρ) @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂' →
        R.dr i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) @ν₁ @ν₂
          ((ds.rename β).atLevels ρ) @θ₁' @θ₂') from
    H.wfDestructors h hent hread fresh hu ρ m₁ m₂ ha hblock hsort hnn hn hν₀ hpos ha₁ ha₁' ha₂' hE
      hNS
  apply Derivations.induction
  case wfDestructors_nil =>
    intros
    exact R.nil
  case wfDestructors_cons =>
    intro sigT decl J Γ ν as d ns ps ctx p q ς Θ B ψ ds κ₁ κ _ hν hΘ hB hκ hp hds hΘ_ih hB_ih
      hds_ih hent hread fresh hu ρ m₁ m₂ a₁ a₂ a₁' a₂' ha D₀ hblock hsort Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂'
      hnn hn hν₀ hpos ha₁ ha₁' ha₂' hE hNS
    have hΘav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        ((Θ.rename β).atLevels ρ).Avoids x := fun e x hx =>
      (hpos e x hx).cons_inv.1.substLevels _
    have hBpos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive (sigT.MapsIn decl) (x.weakenN ps.length)
          (B.rename (Ren.liftN ps.length @β)) := fun e x hx =>
      (hpos e x hx).cons_inv.2.1
    have hdspos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Destructors.Positive (sigT.MapsIn decl) (.succ x) (ds.rename (Ren.lift @β)) :=
      fun e x hx => (hpos e x hx).cons_inv.2.2
    obtain ⟨hΘ₁, hΘ₂, hΘv, hBv⟩ := WfDestructors.head_valid hS hent hΘ hB ρ hΘav hE hNS
    have hpl₁ : (B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
        (Nesting.liftN ps.length @ν₁) = .plain := by
      rw [Term.nest_rename _ (Ren.liftN ps.length @β)
        (Nesting.liftN_rename ps.length (ν := fun x => ν₁ (β x)) fun _ _ => rfl) B]
      exact Nest.isPlain_iff.1
        (Term.nest_isPlain_mono (Nesting.liftN_isPlain_mono _ hν₀) B (by rw [hν]; rfl))
    have hpl₂ : (B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
        (Nesting.liftN ps.length @ν₂) = .plain :=
      Nest.isPlain_iff.1 ((Term.nest_isPlain_congr
        (Nesting.liftN_isPlain_congr ps.length fun _ x => hNS.isPlain x) _).symm.trans
        (by rw [hpl₁]; rfl))
    have result_avoids : ∀ (e : Scope.Entry) (z : Var (Γ'.extend ps.length) e),
        (Nesting.liftN ps.length @ν₁ z).isPlain = false →
        ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).Avoids z := fun e z hz => by
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
        rw [h] at hz
        exact nomatch hz
      exact (Term.Positive.avoids (ν := Nesting.liftN ps.length @ν₁)
        (by rwa [Nesting.liftN_weakenN]) (hBpos e x (Nest.isPlain_eq_false hx)) hpl₁).substLevels _
    have hB₁ := fun τ => ((hNS.append (Θ.atLevels ρ) τ τ).term_eq result_avoids).1
    have hB₂ := fun τ => ((hNS.append (Θ.atLevels ρ) τ τ).term_eq result_avoids).2
    rw [Destructors.rename]
    refine R.plain_head hn
      ((Term.nest_substLevels _ _ _).trans
        ((Term.nest_marks_rename fresh m₁ hB (Ren.liftN ps.length @β) _).trans hpl₁))
      ((Term.nest_substLevels _ _ _).trans
        ((Term.nest_marks_rename fresh m₂ hB (Ren.liftN ps.length @β) _).trans hpl₂))
      hΘv hΘ₁ hΘ₂ (Universe.substLevels_bounded _ hκ) hBv hB₁ hB₂ fun f₁ f₂ hf => ?_
    have e : ∀ (θ : Subst 0 [] Γ') (f : Term 0 (Scope.extend [] ps.length)),
        @Eq (Subst 0 [] (.secondOrder ps ψ :: Γ))
          (fun x => Subst.snoc (e := .secondOrder ps ψ) θ f (Ren.lift @β x))
          (Subst.snoc (e := .secondOrder ps ψ) (fun x => θ (β x)) f) := fun θ f =>
      Subst.ext fun x => by cases x <;> rfl
    refine hds_ih hent hread fresh hu ρ m₁ m₂ ha hblock hsort (β := Ren.lift @β)
      (fun ν h => hnn ν (List.mem_cons_of_mem _ h)) hn
      (fun e z => match z with
        | .zero => fun _ => rfl
        | .succ x => hν₀ e x)
      (fun e z hz => match z, hz with
        | .zero, hz => nomatch hz
        | .succ x, hz => hdspos e x hz)
      ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₁)
      ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₁')
      ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₂')
      ((EqSubst.congr (e θ₁ f₁) (e θ₂ f₂)).2 ((EqSubst.secondOrder_iff _ _ _ ψ _ _).2
        ⟨hE, fun τ₁ τ₂ hτ => ?_⟩))
      (hNS.lift _ _ ψ f₁ f₂)
    show ValidEqTerm₀ sig ι (f₁.subst τ₁) (f₂.subst τ₂)
      (((B.atLevels ρ).subst (Subst.liftN _ fun x => θ₁ (β x))).subst τ₁)
    rw [Term.subst_append, ← B.atLevels_rename_subst_append ρ @β]
    exact hf τ₁ τ₂ ((congrArg (fun Θ' => EqSubst sig ι (Context.empty.append Θ') τ₁ τ₂)
      (Θ.atLevels_rename_subst ρ @β θ₁)).mpr hτ)
  case wfDestructors_nested =>
    intro sigT decl J Γ ν as d ns ps ctx p q ς Θ B ψ ds κ₁ κ _ hν hΘ hB hκ hp hds hΘ_ih hB_ih
      hds_ih hent hread fresh hu ρ m₁ m₂ a₁ a₂ a₁' a₂' ha D₀ hblock hsort Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂'
      hnn hn hν₀ hpos ha₁ ha₁' ha₂' hE hNS
    have hds_eq : (ds.rename Ren.weaken).rename (Ren.lift (e := .secondOrder ps ψ) @β) =
        ds.rename (fun x => .succ (β x)) := Destructors.rename_rename_of (fun _ => rfl) ds
    have hΘav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        ((Θ.rename β).atLevels ρ).Avoids x := fun e x hx =>
      (hpos e x hx).cons_inv.1.substLevels _
    have hBpos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive (sigT.MapsIn decl) (x.weakenN ps.length)
          (B.rename (Ren.liftN ps.length @β)) := fun e x hx =>
      (hpos e x hx).cons_inv.2.1
    have hdspos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Destructors.Positive (sigT.MapsIn decl) (.succ x)
          (ds.rename (fun x => .succ (e' := .secondOrder ps ψ) (β x))) :=
      fun e x hx => hds_eq ▸ (hpos e x hx).cons_inv.2.2
    obtain ⟨hΘ₁, hΘ₂, hΘv, hBv⟩ := WfDestructors.head_valid hS hent hΘ hB ρ hΘav hE hNS
    have hEa : ∀ τ₁ τ₂,
        EqSubst sig ι (Context.empty.append (((Θ.rename β).atLevels ρ).subst θ₁)) τ₁ τ₂ →
        EqSubst sig ι ((ctx.atLevels ρ).append (Θ.atLevels ρ))
          (Subst.append (fun x => θ₁ (β x)) τ₁) (Subst.append (fun x => θ₂ (β x)) τ₂) :=
      fun τ₁ τ₂ hτ => by
        rw [Θ.atLevels_rename_subst ρ @β] at hτ
        exact (EqSubst.append_append_iff _ _ _ _ τ₁ τ₂).2 ⟨hE, hτ⟩
    have hκ' : κ₁.atLevels ρ ≼ κ.atLevels ρ := Universe.substLevels_bounded _ hκ
    have hrest : ∀ f₁ f₂ : Term 0 (Scope.extend [] ps.length),
        R.dr i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.lift (e := .secondOrder ps ψ) @ν₁) (Nesting.lift (e := .secondOrder ps ψ) @ν₂)
          (((ds.rename Ren.weaken).rename (Ren.lift (e := .secondOrder ps ψ) @β)).atLevels ρ)
          (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
          (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂) := fun f₁ f₂ => by
      rw [hds_eq]
      exact hds_ih hent hread fresh hu ρ m₁ m₂ ha hblock hsort
        (β := fun x => .succ (e' := .secondOrder ps ψ) (β x))
        (θ₁ := Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
        (θ₂ := Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)
        (θ₁' := Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
        (θ₂' := Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂)
        (fun ν h => hnn ν (List.mem_cons_of_mem _ (by rw [Destructors.nest_rename]; exact h))) hn
        hν₀
        (fun e z hz => match z, hz with
          | .zero, hz => nomatch hz
          | .succ x, hz => hdspos e x hz)
        ha₁ ha₁' ha₂' hE (hNS.skip (.secondOrder ps ψ) f₁ f₂)
    rw [Destructors.rename]
    cases hpl : ((B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
        (Nesting.liftN ps.length @ν₁)).isPlain with
    | true =>
      have hpl₁ := Nest.isPlain_iff.1 hpl
      have hpl₂ : (B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
          (Nesting.liftN ps.length @ν₂) = .plain :=
        Nest.isPlain_iff.1 ((Term.nest_isPlain_congr
          (Nesting.liftN_isPlain_congr ps.length fun _ x => hNS.isPlain x) _).symm.trans hpl)
      have result_avoids : ∀ (e : Scope.Entry) (z : Var (Γ'.extend ps.length) e),
          (Nesting.liftN ps.length @ν₁ z).isPlain = false →
          ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).Avoids z := fun e z hz => by
        obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
          rw [h] at hz
          exact nomatch hz
        exact (Term.Positive.avoids (ν := Nesting.liftN ps.length @ν₁)
          (by rwa [Nesting.liftN_weakenN]) (hBpos e x (Nest.isPlain_eq_false hx))
          hpl₁).substLevels _
      have hB₁ := fun τ => ((hNS.append (Θ.atLevels ρ) τ τ).term_eq result_avoids).1
      have hB₂ := fun τ => ((hNS.append (Θ.atLevels ρ) τ τ).term_eq result_avoids).2
      exact R.plain_head hn
        ((Term.nest_substLevels _ _ _).trans
          ((Term.nest_marks_rename fresh m₁ hB (Ren.liftN ps.length @β) _).trans hpl₁))
        ((Term.nest_substLevels _ _ _).trans
          ((Term.nest_marks_rename fresh m₂ hB (Ren.liftN ps.length @β) _).trans hpl₂))
        hΘv hΘ₁ hΘ₂ hκ' hBv hB₁ hB₂ fun f₁ f₂ _ => hrest f₁ f₂
    | false =>
      have hpl₂ : ((B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
          (Nesting.liftN ps.length @ν₂)).isPlain = false :=
        (Term.nest_isPlain_congr
          (Nesting.liftN_isPlain_congr ps.length fun _ x => hNS.isPlain x) _).symm.trans hpl
      have e₁ : ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).nest (fun _ => none)
          (Nesting.liftN ps.length @ν₁) = (B.rename (Ren.liftN ps.length @β)).nest
            (fun _ => none) (Nesting.liftN ps.length @ν₁) := Term.nest_substLevels _ _ _
      have e₂ : ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).nest (fun _ => none)
          (Nesting.liftN ps.length @ν₂) = (B.rename (Ren.liftN ps.length @β)).nest
            (fun _ => none) (Nesting.liftN ps.length @ν₂) := Term.nest_substLevels _ _ _
      have eσ : ∀ (θ : Subst 0 [] Γ') (τ : Subst 0 [] (Scope.extend [] ps.length)),
          @Eq (Subst 0 [] (Γ.extend ps.length))
            (fun x => Subst.append θ τ (Ren.liftN ps.length @β x))
            (Subst.append (fun x => θ (β x)) τ) := fun θ τ =>
        Subst.ext (Subst.append_liftN_rename β (fun _ => rfl) τ)
      refine R.nested_head hn
        ((Term.nest_substLevels _ _ _).trans
          ((Term.nest_marks_rename fresh m₁ hB (Ren.liftN ps.length @β) _).trans e₁.symm))
        ((Term.nest_substLevels _ _ _).trans
          ((Term.nest_marks_rename fresh m₂ hB (Ren.liftN ps.length @β) _).trans e₂.symm))
        (fun h => by rw [e₁.symm.trans h] at hpl; exact nomatch hpl)
        (fun h => by rw [e₂.symm.trans h] at hpl₂; exact nomatch hpl₂)
        hΘv hΘ₁ hΘ₂ hκ' (fun j hj τ₁ τ₂ hτ => ?_) (fun τ₁ τ₂ hτ => ?_) hrest
      rotate_left
      · obtain ⟨w, hw, k, hk⟩ := (hBv τ₁ τ₂ hτ).isTypeOfSort
        have h := Term.nestQuality (rd := R.rd false) (ν₂ := Nesting.liftN ps.length @ν₂)
          (σ₂ := Subst.append θ₂ τ₂) hS hent ρ (Ren.liftN ps.length @β) B hB
          (fun e z hz => by
            obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
              rw [h] at hz
              exact nomatch hz
            exact hBpos e x (Nest.isPlain_eq_false hx))
          (by
            rw [Context.atLevels, Context.substLevels_append]
            exact (EqSubst.congr (eσ θ₁ τ₁) (eσ θ₂ τ₂)).2 (hEa τ₁ τ₂ hτ))
          (by
            rw [Context.atLevels, Context.substLevels_append]
            exact hNS.append (Θ.atLevels ρ) τ₁ τ₂)
          hpl _ w k hw hk
        exact h
      suffices h : R.rd false j
          ((B.rename (Ren.liftN ps.length @β)).nest (fun _ => none) (Nesting.liftN ps.length @ν₁))
          ((B.rename (Ren.liftN ps.length @β)).nest (fun _ => none) (Nesting.liftN ps.length @ν₂))
          (((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ₁' τ₁))
          (((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ₂' τ₂)) by
        rw [← e₁, ← e₂] at h
        exact h
      refine hread hB decl fresh ρ (Ren.liftN ps.length @β) (σ₁ := Subst.append θ₁ τ₁)
        (σ₂ := Subst.append θ₂ τ₂) (fun e z hz => ?_) ?_ ?_ j ?_
      · obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
          rw [h] at hz
          exact nomatch hz
        exact hBpos e x (Nest.isPlain_eq_false hx)
      · rw [Context.atLevels, Context.substLevels_append]
        exact (EqSubst.congr (eσ θ₁ τ₁) (eσ θ₂ τ₂)).2 (hEa τ₁ τ₂ hτ)
      · rw [Context.atLevels, Context.substLevels_append]
        exact hNS.append (Θ.atLevels ρ) τ₁ τ₂
      · exact R.plain hj (Universe.preorder.refl _) (hBv τ₁ τ₂ hτ)
  case wfDestructors_recursive =>
    intro sigT decl J Γ ν₀ as d ns ps ctx p q ς Θ ψ D ds κ bs hD hΘ hbs hp hds hΘ_ih hbs_ih hds_ih
      hent hread fresh hu ρ m₁ m₂ a₁ a₂ a₁' a₂' ha D₀ hblock hsort Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hnn hn
      hν₀ hpos ha₁ ha₁' ha₂' hE hNS
    obtain rfl : D = D₀ := by
      rcases hnn _ List.mem_cons_self with h | h <;>
        simp [Term.blockNest, TypeDeclaration.blockInstance, Term.nest, Nest.marks, hD] at h
      exact h
    have hds_eq : (ds.rename Ren.weaken).rename (Ren.lift (e := .secondOrder ps ψ) @β) =
        ds.rename (fun x => .succ (e' := .secondOrder ps ψ) (β x)) :=
      Destructors.rename_rename_of (fun _ => rfl) ds
    have hΘav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        ((Θ.rename β).atLevels ρ).Avoids x := fun e x hx =>
      (hpos e x hx).cons_inv.1.substLevels _
    have hdspos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Destructors.Positive (sigT.MapsIn decl) (.succ x)
          (ds.rename (fun x => .succ (e' := .secondOrder ps ψ) (β x))) :=
      fun e x hx => hds_eq ▸ (hpos e x hx).cons_inv.2.2
    obtain ⟨hΘ₁, hΘ₂⟩ := hNS.telescope_eq hΘav
    have hΘv : ValidEqTelescope₀ sig ι ⟨.type, (κ.atLevels ρ).level⟩
        (((Θ.rename β).atLevels ρ).subst θ₁) (((Θ.rename β).atLevels ρ).subst θ₂) := by
      rw [Θ.atLevels_rename_subst ρ @β, Θ.atLevels_rename_subst ρ @β]
      exact (hS.wfTelescope hent hΘ ρ).2 _ _ hE
    have hEa : ∀ τ₁ τ₂,
        EqSubst sig ι (Context.empty.append (((Θ.rename β).atLevels ρ).subst θ₁)) τ₁ τ₂ →
        EqSubst sig ι ((ctx.atLevels ρ).append (Θ.atLevels ρ))
          (Subst.append (fun x => θ₁ (β x)) τ₁) (Subst.append (fun x => θ₂ (β x)) τ₂) :=
      fun τ₁ τ₂ hτ => by
        rw [Θ.atLevels_rename_subst ρ @β] at hτ
        exact (EqSubst.append_append_iff _ _ _ _ τ₁ τ₂).2 ⟨hE, hτ⟩
    have hrest : ∀ f₁ f₂ : Term 0 (Scope.extend [] ps.length),
        R.dr i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.lift (e := .secondOrder ps ψ) @ν₁) (Nesting.lift (e := .secondOrder ps ψ) @ν₂)
          (((ds.rename Ren.weaken).rename (Ren.lift (e := .secondOrder ps ψ) @β)).atLevels ρ)
          (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
          (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂) := fun f₁ f₂ => by
      rw [hds_eq]
      exact hds_ih hent hread fresh hu ρ m₁ m₂ ha hblock hsort
        (β := fun x => .succ (e' := .secondOrder ps ψ) (β x))
        (θ₁ := Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
        (θ₂ := Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)
        (θ₁' := Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
        (θ₂' := Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂)
        (fun ν h => hnn ν (List.mem_cons_of_mem _ (by rw [Destructors.nest_rename]; exact h))) hn
        hν₀
        (fun e z hz => match z, hz with
          | .zero, hz => nomatch hz
          | .succ x, hz => hdspos e x hz)
        ha₁ ha₁' ha₂' hE (hNS.skip (.secondOrder ps ψ) f₁ f₂)
    have hbsav : ∀ (e : Scope.Entry) (z : Var (Γ'.extend ps.length) e),
        (Nesting.liftN ps.length @ν₁ z).isPlain = false →
        ((bs.rename (Ren.liftN ps.length @β)).atLevels ρ).Avoids z := fun e z hz => by
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
        rw [h] at hz
        exact nomatch hz
      have h := Term.Positive.inst_args (hpos e x (Nest.isPlain_eq_false hx)).cons_inv.2.1
      rw [InstanceArgs.withVarying_rename] at h
      exact (InstanceArgs.Positive.withVarying_avoids _ _ (hu D hD) h).1.substLevels _
    have eσ : ∀ (θ : Subst 0 [] Γ') (τ : Subst 0 [] (Scope.extend [] ps.length)),
        @Eq (Subst 0 [] (Γ.extend ps.length))
          (fun x => Subst.append θ τ (Ren.liftN ps.length @β x))
          (Subst.append (fun x => θ (β x)) τ) := fun θ τ =>
      Subst.ext (Subst.append_liftN_rename β (fun _ => rfl) τ)
    have eas : ∀ (θ : Subst 0 [] Γ') (τ : Subst 0 [] (Scope.extend [] ps.length)),
        (((as.rename (Ren.weakenN ps.length)).atLevels ρ).subst
          (Subst.append (fun x => θ (β x)) τ)) = (as.atLevels ρ).subst (fun x => θ (β x)) :=
      fun θ τ => (InstanceArgs.atLevels_rename_subst _ _ _ _).trans
        (congrArg (fun σ => InstanceArgs.subst σ (as.atLevels ρ))
          (Subst.ext fun x => Subst.append_weakenN _ τ x))
    have hm : ∀ m : Name → α, Nest.marks decl.names m D = some (m D) := fun m => by
      simp [Nest.marks, hD]
    rw [Destructors.rename]
    refine R.recursive_head hn (hm m₁) (hm m₂) hΘv hΘ₁ hΘ₂ (fun τ₁ τ₂ hτ => ?_)
      (fun τ₁ τ₂ _ => ⟨?_, ?_⟩) hrest
    · obtain ⟨hb₁, hb₂⟩ := (hNS.append (Θ.atLevels ρ) τ₁ τ₂).args_eq hbsav
      rw [Args.atLevels_rename_subst, Args.atLevels_rename_subst, eσ, eσ] at hb₁ hb₂
      have hbE : EqSubst sig ι (Context.empty.append
          ((((decl.params J).atLevels ρ).split decl.varying).2.subst
            (a₁.uniform decl.varying).toSubst))
          ((bs.atLevels ρ).subst (Subst.append (fun x => θ₁ (β x)) τ₁)).toSubst
          ((bs.atLevels ρ).subst (Subst.append (fun x => θ₂ (β x)) τ₂)).toSubst := by
        have h := (hS.hasArgs hent hbs ρ).2 _ _ (by
          rw [Context.atLevels, Context.substLevels_append]
          exact hEa τ₁ τ₂ hτ)
        rw [decl.varyingTelescope_atLevels_subst, eas, ha₁] at h
        exact h
      change R.blk i (m₁ D) (m₂ D)
        ((((decl.blockInstance J D (((as.rename (Ren.weakenN ps.length)).uniform
          decl.varying).withVarying bs)).rename (Ren.liftN ps.length @β)).atLevels ρ).subst
          (Subst.append θ₁' τ₁))
        ((((decl.blockInstance J D (((as.rename (Ren.weakenN ps.length)).uniform
          decl.varying).withVarying bs)).rename (Ren.liftN ps.length @β)).atLevels ρ).subst
          (Subst.append θ₂' τ₂))
      rw [Term.atLevels_rename_subst, Term.atLevels_rename_subst, eσ, eσ,
        decl.blockInstance_withVarying_atLevels_subst,
        decl.blockInstance_withVarying_atLevels_subst, eas, eas, ha₁', ha₂', hb₁, hb₂]
      exact hblock _ _
        (EqSubst.withVarying decl.varying _ (EqSubst.split_varying decl.varying _ ha).1 hbE)
    · change ∃ k, ((((decl.blockInstance J D (((as.rename (Ren.weakenN ps.length)).uniform
          decl.varying).withVarying bs)).rename (Ren.liftN ps.length @β)).atLevels ρ).subst
          (Subst.append θ₁' τ₁)).IsTypeOfSort sig (κ.atLevels ρ).quality k
      rw [Term.atLevels_rename_subst, eσ, decl.blockInstance_withVarying_atLevels_subst, eas]
      exact hsort _ _
    · change ∃ k, ((((decl.blockInstance J D (((as.rename (Ren.weakenN ps.length)).uniform
          decl.varying).withVarying bs)).rename (Ren.liftN ps.length @β)).atLevels ρ).subst
          (Subst.append θ₂' τ₂)).IsTypeOfSort sig (κ.atLevels ρ).quality k
      rw [Term.atLevels_rename_subst, eσ, decl.blockInstance_withVarying_atLevels_subst, eas]
      exact hsort _ _
  case wfDestructors_nestedBlock =>
    refine fun hn' hΘ hA₀ hκ hq hpos' hpre hp hds hΘ_ih hA₀_ih hds_ih => ?_
    intro hent hread fresh hu ρ m₁ m₂ a₁ a₂ a₁' a₂' ha D₀ hblock hsort Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hnn
    rcases hnn _ List.mem_cons_self with h | h <;> rw [hn'] at h <;> cases h
  all_goals intros; trivial

/-- Two substitutions that agree up to their levels at the variables without position agree up to
their levels, after the same arguments, at the variables without position of the scope extended by
these arguments. -/
theorem Subst.append_agree {α : Type} {Γ : Scope} {ν : Nesting α Γ} {θ θ' : Subst 0 [] Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), (ν x).isPlain = true → Term.LevelEquiv (θ' x) (θ x))
    {n : Nat} (τ : Subst 0 [] (Scope.extend [] n)) {e : Scope.Entry} (z : Var (Γ.extend n) e)
    (hz : (Nesting.liftN n @ν z).isPlain = true) :
    Term.LevelEquiv (Subst.append θ' τ z) (Subst.append θ τ z) := by
  rcases Var.cases_extend _ z with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [Nesting.liftN_weakenN] at hz
    rw [Subst.append_weakenN, Subst.append_weakenN]
    exact h y hz
  · rw [Subst.append_liftN_empty, Subst.append_liftN_empty]
    exact Term.LevelEquiv.refl _

/-- A substitution that agrees up to its levels with `σ'` at the variables that `p` marks is, up to
its levels, `σ'`, and is `σ` at these variables. -/
theorem Subst.exists_levelEquiv_mix {Ξ Γ : Scope} (p : ∀ {e : Scope.Entry}, Var Γ e → Bool)
    {σ σ' : Subst 0 Ξ Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), p x = true → Term.LevelEquiv (σ x) (σ' x)) :
    ∃ σ'' : Subst 0 Ξ Γ, Subst.LevelEquiv σ'' σ' ∧
      ∀ {e : Scope.Entry} (x : Var Γ e), p x = true → σ x = σ'' x :=
  ⟨fun x => bif p x then σ x else σ' x,
    fun x => by
      cases hx : p x
      · simp only [hx, Bool.cond_false]
        exact Term.LevelEquiv.refl _
      · simp only [hx, Bool.cond_true]
        exact h x hx,
    fun x hx => by simp only [hx, Bool.cond_true]⟩

/-- Two substitutions that agree up to their levels at the variables that `p` marks give the same
term up to its levels to a term that avoids the other variables. -/
theorem Term.subst_levelEquiv_of_avoids {Ξ Γ : Scope} {A : Term 0 Γ}
    (p : ∀ {e : Scope.Entry}, Var Γ e → Bool) {σ σ' : Subst 0 Ξ Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), p x = true → Term.LevelEquiv (σ x) (σ' x))
    (hA : ∀ {e : Scope.Entry} (x : Var Γ e), p x = false → A.Avoids x) :
    Term.LevelEquiv (A.subst σ) (A.subst σ') := by
  obtain ⟨σ'', hσ, hσ''⟩ := Subst.exists_levelEquiv_mix p h
  rw [Term.subst_eq_of_avoids (σ' := σ'') fun x => by
    cases hx : p x
    · exact .inr (hA x hx)
    · exact .inl (hσ'' x hx)]
  exact (Term.LevelEquiv.refl A).subst hσ

/-- Two substitutions that agree up to their levels at the variables that `p` marks give the same
telescope up to its levels to a telescope that avoids the other variables. -/
theorem Telescope.subst_levelEquiv_of_avoids {Ξ Γ : Scope} {ps : List Parameter}
    {Θ : Telescope 0 Γ ps} (p : ∀ {e : Scope.Entry}, Var Γ e → Bool) {σ σ' : Subst 0 Ξ Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), p x = true → Term.LevelEquiv (σ x) (σ' x))
    (hΘ : ∀ {e : Scope.Entry} (x : Var Γ e), p x = false → Θ.Avoids x) :
    Telescope.LevelEquiv (Θ.subst σ) (Θ.subst σ') := by
  obtain ⟨σ'', hσ, hσ''⟩ := Subst.exists_levelEquiv_mix p h
  rw [Telescope.subst_eq_of_avoids (σ' := σ'') fun x => by
    cases hx : p x
    · exact .inr (hΘ x hx)
    · exact .inl (hσ'' x hx)]
  exact (Telescope.LevelEquiv.refl Θ).subst hσ

/-- Two substitutions that agree up to their levels at the variables that `p` marks give the same
arguments up to their levels to arguments that avoid the other variables. -/
theorem Args.subst_levelEquiv_of_avoids {Ξ Γ : Scope} {ps : List Parameter} {ts : Args 0 Γ ps}
    (p : ∀ {e : Scope.Entry}, Var Γ e → Bool) {σ σ' : Subst 0 Ξ Γ}
    (h : ∀ {e : Scope.Entry} (x : Var Γ e), p x = true → Term.LevelEquiv (σ x) (σ' x))
    (hts : ∀ {e : Scope.Entry} (x : Var Γ e), p x = false → ts.Avoids x) :
    Args.LevelEquiv (ts.subst σ) (ts.subst σ') := by
  obtain ⟨σ'', hσ, hσ''⟩ := Subst.exists_levelEquiv_mix p h
  rw [Args.subst_eq_of_avoids (σ' := σ'') fun x => by
    cases hx : p x
    · exact .inr (hts x hx)
    · exact .inl (hσ'' x hx)]
  exact (Args.LevelEquiv.refl ts).subst hσ

/-- Arguments of the parameters that vary after the uniform arguments of `a` give a uniform
parameter the abstraction of `a`. -/
theorem InstanceArgs.toSubst_uniform_withVarying {k : Nat} {Γ Δ : Scope} {n : Nat}
    (a : InstanceArgs k Γ (Δ.extend n)) (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩))
    {e : Scope.Entry} (y : Var (Δ.extend n) e) (hy : y.level < Δ.length) :
    ((a.uniform n).withVarying bs).toSubst y = a.toSubst y :=
  (InstanceArgs.toSubst_withVarying_of_lt Δ.length (a.uniform n) (a.uniform n) bs (a.varying n)
    (fun _ _ => rfl) (Nat.le_refl _) y hy).trans
    (congrArg (fun a' => InstanceArgs.toSubst a' y) (InstanceArgs.withVarying_split n a))

/-- Two uniform arguments followed by the same arguments of the parameters that vary give a
parameter that varies the same abstraction. -/
theorem InstanceArgs.toSubst_withVarying_varying {k : Nat} {Γ Δ : Scope} {n : Nat}
    (a a' : InstanceArgs k Γ Δ) (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩))
    {e : Scope.Entry} (y : Var (Δ.extend n) e) (hy : Δ.length ≤ y.level) :
    (a.withVarying bs).toSubst y = (a'.withVarying bs).toSubst y :=
  InstanceArgs.toSubst_withVarying_of_le Δ.length a a' bs
    (fun z hz => absurd (Var.level_lt z) (Nat.not_lt.2 hz)) y hy

/-- The destructors of a codata type of a block, none of which is nested or recursive to another
type than `D₀`, hold, at the result of each recursive destructor, an instance of `D₀`, up to its
levels, at the uniform arguments of `ā'` and at arguments of the parameters that vary that the
equality relates beside the uniform arguments of `ā`, when their relation at the levels `L`, whose
values are `ρ`, and at the arguments `ā'` relates observations as which the observations compute,
at arguments of the destructor that the equality of its telescope relates.
The arguments `ā` and `ā'` are the same, up to their levels, at the parameters without position, in
which alone the arguments of the results of the recursive destructors are typed, so that the
observations by the destructors before, typed by the relation, are typed at `ā` too. -/
theorem WfDestructors.closed (hS : TypingSound sig ι) (hd : sig.Distinct) {n : Nat}
    {sigT : Signature} {decl : TypeDeclaration} {J : Instance decl.sorts decl.grades} {Γ : Scope}
    {ns : List Name} {ν₀ : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
    {ctx : Context decl.levels Γ} {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels}
    (h : WfDestructors sigT decl J @ν₀ as ctx ds κ) (hent : sig.ValidEntries ι sigT)
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, sigT.MapsIn decl D j →
      j < decl.uniformScope.length)
    (ρ : Fin decl.levels → Nat) {L : Fin decl.levels → Level 0} (hL : ∀ i, L i ≈ .ofNat (ρ i))
    {a a' : InstanceArgs 0 [] decl.scope}
    (ha : EqSubst sig ι ((decl.params J).atLevels ρ) a.toSubst a.toSubst) {D₀ : Name}
    {Γ' : Scope} {β : Ren Γ' Γ} {ν₁ : Nesting α Γ'} {θ θ' : Subst 0 [] Γ'} :
    ds.Direct decl.names D₀ →
    (∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true → (ν₁ (β x)).isPlain = true) →
    (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
      Destructors.Positive (sigT.MapsIn decl) x (ds.rename β)) →
    (∀ {e : Scope.Entry} (x : Var Γ' e), (ν₁ x).isPlain = true → Term.LevelEquiv (θ' x) (θ x)) →
    (as.atLevels ρ).subst (fun x => θ (β x)) = a →
    (as.atLevels ρ).subst (fun x => θ' (β x)) = a' →
    EqSubst sig ι (ctx.atLevels ρ) (fun x => θ (β x)) (fun x => θ (β x)) →
    ∀ {rs : Nat → Nest NestLeaf},
      (∀ i, ((ds.rename β).substLevels L).nestAt decl.names i = .plain → rs i = .plain) →
    ∀ {SE : ObsRel},
      DesRel sig ι n (fun m _ => levelRel sig ι m) .type rs ((ds.rename β).substLevels L) θ' SE →
    ∀ {f g : Observations}, SE g g → ObsEquiv sig ι .type ((ds.rename β).substLevels L) f g →
    ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
      {Θ : Telescope 0 Ξ ps₁} {B : Term 0 (Ξ.extend ps₁.length)}
      {ψ : ResultOwnership Grade ps₁.length}
      (hp : ((ds.rename β).substLevels L).Pos d p q ς Ξ Θ B ψ),
      B.blockNest decl.names = .direct D₀ →
    ∀ {SΘ : FieldsRel},
      TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
        (Θ.subst (hp.obsSubst f θ')) SΘ →
    ∀ ts : Args 0 [] ps₁, SΘ ts.terms ts.terms →
      ∃ bs : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params J).atLevels ρ)
          ((a.uniform decl.varying).withVarying bs).toSubst
          ((a.uniform decl.varying).withVarying bs).toSubst ∧
        Term.LevelEquiv (B.subst (Subst.append (hp.obsSubst f θ') ts.toSubst))
          (((decl.blockInstance J D₀ (.identity decl.scope)).atLevels ρ).subst
            ((a'.uniform decl.varying).withVarying bs).toSubst) := by
  intro hnn hν₀ hpos hag ha₁ ha₁' hE rs
  suffices H : Derivations.Conclusion
      (wfDestructors := fun sigT decl J {Γ _} ν₀ as ctx ds κ _ =>
        sig.ValidEntries ι sigT →
        (∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying,
          sigT.MapsIn decl D j → j < decl.uniformScope.length) →
        ∀ (ρ : Fin decl.levels → Nat) {L : Fin decl.levels → Level 0},
        (∀ i, L i ≈ .ofNat (ρ i)) → ∀ {a a' : InstanceArgs 0 [] decl.scope},
        EqSubst sig ι ((decl.params J).atLevels ρ) a.toSubst a.toSubst → ∀ {D₀ : Name}
          {Γ' : Scope} {β : Ren Γ' Γ} {ν₁ : Nesting α Γ'} {θ θ' : Subst 0 [] Γ'},
        ds.Direct decl.names D₀ →
        (∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true → (ν₁ (β x)).isPlain = true) →
        (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
          Destructors.Positive (sigT.MapsIn decl) x (ds.rename β)) →
        (∀ {e : Scope.Entry} (x : Var Γ' e), (ν₁ x).isPlain = true → Term.LevelEquiv (θ' x) (θ x)) →
        (as.atLevels ρ).subst (fun x => θ (β x)) = a →
        (as.atLevels ρ).subst (fun x => θ' (β x)) = a' →
        EqSubst sig ι (ctx.atLevels ρ) (fun x => θ (β x)) (fun x => θ (β x)) →
        ∀ {rs : Nat → Nest NestLeaf},
          (∀ i, ((ds.rename β).substLevels L).nestAt decl.names i = .plain → rs i = .plain) →
        ∀ {SE : ObsRel},
          DesRel sig ι n (fun m _ => levelRel sig ι m) .type rs ((ds.rename β).substLevels L) θ'
            SE →
        ∀ {f g : Observations}, SE g g → ObsEquiv sig ι .type ((ds.rename β).substLevels L) f g →
        ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
          {Θ : Telescope 0 Ξ ps₁} {B : Term 0 (Ξ.extend ps₁.length)}
          {ψ : ResultOwnership Grade ps₁.length}
          (hp : ((ds.rename β).substLevels L).Pos d p q ς Ξ Θ B ψ),
          B.blockNest decl.names = .direct D₀ →
        ∀ {SΘ : FieldsRel},
          TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
            (Θ.subst (hp.obsSubst f θ')) SΘ →
        ∀ ts : Args 0 [] ps₁, SΘ ts.terms ts.terms →
          ∃ bs : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params J).atLevels ρ)
              ((a.uniform decl.varying).withVarying bs).toSubst
              ((a.uniform decl.varying).withVarying bs).toSubst ∧
            Term.LevelEquiv (B.subst (Subst.append (hp.obsSubst f θ') ts.toSubst))
              (((decl.blockInstance J D₀ (.identity decl.scope)).atLevels ρ).subst
                ((a'.uniform decl.varying).withVarying bs).toSubst)) from
    H.wfDestructors h hent hu ρ hL ha hnn hν₀ hpos hag ha₁ ha₁' hE (rs := rs)
  apply Derivations.induction
  case wfDestructors_nil =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [Destructors.rename]
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp
    cases hp
  case wfDestructors_cons =>
    intro sigT decl J Γ ν as d ns ps ctx p q ς Θ B ψ ds κ₁ κ hn hν hΘ hB hκ hp hds hΘ_ih hB_ih
      hds_ih hent hu ρ L hL a a' ha D₀ Γ' β ν₁ θ θ' hnn hν₀ hpos hag ha₁ ha₁' hE
    rw [Destructors.rename]
    intro rs hrs SE hDes f g ho hfo d' p' q' ς' ps₁ Ξ Θ' B' ψ' hp' hB'n SΘ hΘ' ts hts
    have hΘav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        ((Θ.rename β).atLevels ρ).Avoids x := fun e x hx =>
      (hpos e x hx).cons_inv.1.substLevels _
    have hBpos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive (sigT.MapsIn decl) (x.weakenN ps.length)
          (B.rename (Ren.liftN ps.length @β)) := fun e x hx =>
      (hpos e x hx).cons_inv.2.1
    have hdspos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Destructors.Positive (sigT.MapsIn decl) (.succ x) (ds.rename (Ren.lift @β)) :=
      fun e x hx => (hpos e x hx).cons_inv.2.2
    have hpl₁ : (B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
        (Nesting.liftN ps.length @ν₁) = .plain := by
      rw [Term.nest_rename _ (Ren.liftN ps.length @β)
        (Nesting.liftN_rename ps.length (ν := fun x => ν₁ (β x)) fun _ _ => rfl) B]
      exact Nest.isPlain_iff.1
        (Term.nest_isPlain_mono (Nesting.liftN_isPlain_mono _ hν₀) B (by rw [hν]; rfl))
    have result_avoids : ∀ (e : Scope.Entry) (z : Var (Γ'.extend ps.length) e),
        (Nesting.liftN ps.length @ν₁ z).isPlain = false →
        ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).Avoids z := fun e z hz => by
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
        rw [h] at hz
        exact nomatch hz
      exact (Term.Positive.avoids (ν := Nesting.liftN ps.length @ν₁)
        (by rwa [Nesting.liftN_weakenN]) (hBpos e x (Nest.isPlain_eq_false hx)) hpl₁).substLevels _
    have hBn : ((B.rename (Ren.liftN ps.length @β)).substLevels L).blockNest decl.names =
        .plain := by
      rw [Term.blockNest_substLevels, Term.blockNest_rename, hn]
    cases hp' with
    | here => exact nomatch hBn.symm.trans hB'n
    | there hp' =>
      have hΘeq : Telescope.LevelEquiv (((Θ.rename β).substLevels L).subst θ')
          (((Θ.rename β).atLevels ρ).subst θ) :=
        ((Telescope.substLevels_levelEquiv hL _).subst (Subst.LevelEquiv.refl θ')).trans
          (Telescope.subst_levelEquiv_of_avoids (fun x => (ν₁ x).isPlain) hag
            fun x hx => hΘav _ x hx)
      have hBeq : ∀ τ, Term.LevelEquiv
          (((B.rename (Ren.liftN ps.length @β)).substLevels L).subst (Subst.append θ' τ))
          (((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ τ)) := fun τ =>
        ((Term.substLevels_levelEquiv hL _).subst (Subst.LevelEquiv.refl _)).trans
          (Term.subst_levelEquiv_of_avoids (fun z => (Nesting.liftN ps.length @ν₁ z).isPlain)
            (Subst.append_agree hag τ) fun z hz => result_avoids _ z hz)
      obtain ⟨SE', hDes', ho'⟩ := DesRel.tail_at hd hDes ho hfo
      have hf := DesRel.head_validEqTerm hd hDes (hrs 0 hBn) ho hfo
      have e : ∀ (θ : Subst 0 [] Γ') (f : Term 0 (Scope.extend [] ps.length)),
          @Eq (Subst 0 [] (.secondOrder ps ψ :: Γ))
            (fun x => Subst.snoc (e := .secondOrder ps ψ) θ f (Ren.lift @β x))
            (Subst.snoc (e := .secondOrder ps ψ) (fun x => θ (β x)) f) := fun θ f =>
        Subst.ext fun x => by cases x <;> rfl
      refine hds_ih hent hu ρ hL ha (β := Ren.lift @β) (ν₁ := Nesting.lift @ν₁)
        (θ := Subst.snoc (e := .secondOrder ps ψ) θ (f d ps))
        (θ' := Subst.snoc (e := .secondOrder ps ψ) θ' (f d ps))
        (fun ν h => hnn ν (List.mem_cons_of_mem _ h))
        (fun e z => match z with
          | .zero => fun _ => rfl
          | .succ x => hν₀ e x)
        (fun e z hz => match z, hz with
          | .zero, hz => nomatch hz
          | .succ x, hz => hdspos e x hz)
        (fun z hz => match z, hz with
          | .zero, _ => Term.LevelEquiv.refl _
          | .succ x, hz => hag x hz)
        ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₁)
        ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₁')
        ((EqSubst.congr (e θ (f d ps)) (e θ (f d ps))).2 ((EqSubst.secondOrder_iff _ _ _ ψ _ _).2
          ⟨hE, fun τ₁ τ₂ hτ => ?_⟩))
        (fun i h => hrs (i + 1) h) hDes' ho' (ObsEquiv.tail hfo) hp' hB'n hΘ' ts hts
      show ValidEqTerm₀ sig ι ((f d ps).subst τ₁) ((f d ps).subst τ₂)
        (((B.atLevels ρ).subst (Subst.liftN _ fun x => θ (β x))).subst τ₁)
      rw [Term.subst_append, ← B.atLevels_rename_subst_append ρ @β]
      exact (hf τ₁ τ₂ (EqSubst.levelEquiv (Context.LevelEquiv.append .empty hΘeq.symm)
        ((congrArg (fun Θ' => EqSubst sig ι (Context.empty.append Θ') τ₁ τ₂)
          (Θ.atLevels_rename_subst ρ @β θ)).mpr hτ))).levelEquiv
        (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) (hBeq τ₁)
  case wfDestructors_nested =>
    intro sigT decl J Γ ν as d ns ps ctx p q ς Θ B ψ ds κ₁ κ hn hν hΘ hB hκ hp hds hΘ_ih hB_ih
      hds_ih hent hu ρ L hL a a' ha D₀ Γ' β ν₁ θ θ' hnn hν₀ hpos hag ha₁ ha₁' hE
    have hds_eq : (ds.rename Ren.weaken).rename (Ren.lift (e := .secondOrder ps ψ) @β) =
        ds.rename (fun x => .succ (β x)) := Destructors.rename_rename_of (fun _ => rfl) ds
    have hdspos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Destructors.Positive (sigT.MapsIn decl) (.succ x)
          (ds.rename (fun x => .succ (e' := .secondOrder ps ψ) (β x))) :=
      fun e x hx => hds_eq ▸ (hpos e x hx).cons_inv.2.2
    rw [Destructors.rename]
    intro rs hrs SE hDes f g ho hfo d' p' q' ς' ps₁ Ξ Θ' B' ψ' hp' hB'n SΘ hΘ' ts hts
    cases hp' with
    | here =>
      have hBn : ((B.rename (Ren.liftN ps.length @β)).substLevels L).blockNest decl.names =
          .plain := by
        rw [Term.blockNest_substLevels, Term.blockNest_rename, hn]
      exact nomatch hBn.symm.trans hB'n
    | there hp' =>
      obtain ⟨SE', hDes', ho'⟩ := DesRel.tail_at hd hDes ho hfo
      have ih := hds_ih hent hu ρ hL ha (β := fun x => .succ (e' := .secondOrder ps ψ) (β x))
        (ν₁ := Nesting.lift (e := .secondOrder ps ψ) @ν₁)
        (θ := Subst.snoc (e := .secondOrder ps ψ) θ (f d ps))
        (θ' := Subst.snoc (e := .secondOrder ps ψ) θ' (f d ps))
        (fun ν h => hnn ν (List.mem_cons_of_mem _ (by rw [Destructors.nest_rename]; exact h)))
        hν₀
        (fun e z hz => match z, hz with
          | .zero, hz => nomatch hz
          | .succ x, hz => hdspos e x hz)
        (fun z hz => match z, hz with
          | .zero, _ => Term.LevelEquiv.refl _
          | .succ x, hz => hag x hz)
        ha₁ ha₁' hE (rs := fun i => rs (i + 1))
      rw [← hds_eq] at ih
      exact ih (fun i h => hrs (i + 1) h) hDes' ho' (ObsEquiv.tail hfo) hp' hB'n hΘ' ts hts
  case wfDestructors_recursive =>
    intro sigT decl J Γ ν₀ as d ns ps ctx p q ς Θ ψ D ds κ bs hD hΘ hbs hp hds hΘ_ih hbs_ih hds_ih
      hent hu ρ L hL a a' ha D₀ Γ' β ν₁ θ θ' hnn hν₀ hpos hag ha₁ ha₁' hE
    obtain rfl : D = D₀ := by
      rcases hnn _ List.mem_cons_self with h | h <;>
        simp [Term.blockNest, TypeDeclaration.blockInstance, Term.nest, Nest.marks, hD] at h
      exact h
    have hds_eq : (ds.rename Ren.weaken).rename (Ren.lift (e := .secondOrder ps ψ) @β) =
        ds.rename (fun x => .succ (e' := .secondOrder ps ψ) (β x)) :=
      Destructors.rename_rename_of (fun _ => rfl) ds
    have hΘav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        ((Θ.rename β).atLevels ρ).Avoids x := fun e x hx =>
      (hpos e x hx).cons_inv.1.substLevels _
    have hdspos : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Destructors.Positive (sigT.MapsIn decl) (.succ x)
          (ds.rename (fun x => .succ (e' := .secondOrder ps ψ) (β x))) :=
      fun e x hx => hds_eq ▸ (hpos e x hx).cons_inv.2.2
    have hbsav : ∀ (e : Scope.Entry) (z : Var (Γ'.extend ps.length) e),
        (Nesting.liftN ps.length @ν₁ z).isPlain = false →
        ((bs.rename (Ren.liftN ps.length @β)).atLevels ρ).Avoids z := fun e z hz => by
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
        rw [h] at hz
        exact nomatch hz
      have h := Term.Positive.inst_args (hpos e x (Nest.isPlain_eq_false hx)).cons_inv.2.1
      rw [InstanceArgs.withVarying_rename] at h
      exact (InstanceArgs.Positive.withVarying_avoids _ _ (hu D hD) h).1.substLevels _
    have eσ : ∀ (θ : Subst 0 [] Γ') (τ : Subst 0 [] (Scope.extend [] ps.length)),
        @Eq (Subst 0 [] (Γ.extend ps.length))
          (fun x => Subst.append θ τ (Ren.liftN ps.length @β x))
          (Subst.append (fun x => θ (β x)) τ) := fun θ τ =>
      Subst.ext (Subst.append_liftN_rename β (fun _ => rfl) τ)
    have eas : ∀ (θ : Subst 0 [] Γ') (τ : Subst 0 [] (Scope.extend [] ps.length)),
        (((as.rename (Ren.weakenN ps.length)).atLevels ρ).subst
          (Subst.append (fun x => θ (β x)) τ)) = (as.atLevels ρ).subst (fun x => θ (β x)) :=
      fun θ τ => (InstanceArgs.atLevels_rename_subst _ _ _ _).trans
        (congrArg (fun σ => InstanceArgs.subst σ (as.atLevels ρ))
          (Subst.ext fun x => Subst.append_weakenN _ τ x))
    rw [Destructors.rename]
    intro rs hrs SE hDes f g ho hfo d' p' q' ς' ps₁ Ξ Θ' B' ψ' hp' hB'n SΘ hΘ' ts hts
    cases hp' with
    | here =>
      have hΘeq : Telescope.LevelEquiv (((Θ.rename β).substLevels L).subst θ')
          (((Θ.rename β).atLevels ρ).subst θ) :=
        ((Telescope.substLevels_levelEquiv hL _).subst (Subst.LevelEquiv.refl θ')).trans
          (Telescope.subst_levelEquiv_of_avoids (fun x => (ν₁ x).isPlain) hag
            fun x hx => hΘav _ x hx)
      have hτ := (congrArg (fun Θ' => EqSubst sig ι (Context.empty.append Θ') ts.toSubst
        ts.toSubst) (Θ.atLevels_rename_subst ρ @β θ)).mp
        (EqSubst.levelEquiv (Context.LevelEquiv.append .empty hΘeq)
          ((TelRel.eqSubst_iff_plain hd hΘ' ts ts).1 hts))
      have hb : Args.LevelEquiv
          (((bs.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ' ts.toSubst))
          (((bs.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.append θ ts.toSubst)) :=
        Args.subst_levelEquiv_of_avoids (fun z => (Nesting.liftN ps.length @ν₁ z).isPlain)
          (Subst.append_agree hag ts.toSubst) fun z hz => hbsav _ z hz
      rw [Args.atLevels_rename_subst, Args.atLevels_rename_subst, eσ, eσ] at hb
      have hbE : EqSubst sig ι (Context.empty.append
          ((((decl.params J).atLevels ρ).split decl.varying).2.subst
            (a.uniform decl.varying).toSubst))
          ((bs.atLevels ρ).subst (Subst.append (fun x => θ (β x)) ts.toSubst)).toSubst
          ((bs.atLevels ρ).subst (Subst.append (fun x => θ (β x)) ts.toSubst)).toSubst := by
        have h := (hS.hasArgs hent hbs ρ).2 _ _ (by
          rw [Context.atLevels, Context.substLevels_append]
          exact (EqSubst.append_append_iff _ _ _ _ _ _).2 ⟨hE, hτ⟩)
        rw [decl.varyingTelescope_atLevels_subst, eas, ha₁] at h
        exact h
      refine ⟨_, EqSubst.withVarying decl.varying _ (EqSubst.split_varying decl.varying _ ha).1
        hbE, ?_⟩
      change Term.LevelEquiv ((((decl.blockInstance J D
          (((as.rename (Ren.weakenN ps.length)).uniform decl.varying).withVarying bs)).rename
            (Ren.liftN ps.length @β)).substLevels L).subst (Subst.append θ' ts.toSubst)) _
      refine ((Term.substLevels_levelEquiv hL _).subst (Subst.LevelEquiv.refl _)).trans ?_
      change Term.LevelEquiv ((Term.atLevels ρ _).subst _) _
      rw [Term.atLevels_rename_subst, eσ, decl.blockInstance_withVarying_atLevels_subst, eas, ha₁']
      exact (Term.LevelEquiv.refl _).subst ((InstanceArgs.LevelEquiv.refl _).withVarying hb).toSubst
    | there hp' =>
      obtain ⟨SE', hDes', ho'⟩ := DesRel.tail_at hd hDes ho hfo
      have ih := hds_ih hent hu ρ hL ha (β := fun x => .succ (e' := .secondOrder ps ψ) (β x))
        (ν₁ := Nesting.lift (e := .secondOrder ps ψ) @ν₁)
        (θ := Subst.snoc (e := .secondOrder ps ψ) θ (f d ps))
        (θ' := Subst.snoc (e := .secondOrder ps ψ) θ' (f d ps))
        (fun ν h => hnn ν (List.mem_cons_of_mem _ (by rw [Destructors.nest_rename]; exact h)))
        hν₀
        (fun e z hz => match z, hz with
          | .zero, hz => nomatch hz
          | .succ x, hz => hdspos e x hz)
        (fun z hz => match z, hz with
          | .zero, _ => Term.LevelEquiv.refl _
          | .succ x, hz => hag x hz)
        ha₁ ha₁' hE (rs := fun i => rs (i + 1))
      rw [← hds_eq] at ih
      exact ih (fun i h => hrs (i + 1) h) hDes' ho' (ObsEquiv.tail hfo) hp' hB'n hΘ' ts hts
  case wfDestructors_nestedBlock =>
    refine fun hn' hΘ hA₀ hκ hq hpos' hpre hp hds hΘ_ih hA₀_ih hds_ih => ?_
    intro hent hu ρ L hL a a' ha D₀ Γ' β ν₁ θ θ' hnn
    rcases hnn _ List.mem_cons_self with h | h <;> rw [hn'] at h <;> cases h
  all_goals intros; trivial

/-- The instances of a codata type of a block whose destructors are plain or recursive to the type
itself, at the uniform arguments of `ā'` and at arguments of the parameters that vary that the
equality relates beside the uniform arguments of `ā`, are closed under its destructors, when `ā`
and `ā'` are the same at the parameters without position. -/
theorem WfDestructors.supportClosed (hS : TypingSound sig ι) (hd : sig.Distinct) {n : Nat}
    {sigT : Signature} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (h : WfDestructors sigT decl hI.inst (Nesting.ofPositive T.positive) (.identity decl.scope)
      (decl.params hI.inst) (T.body hI.inst) (decl.sort hI.inst))
    (hent : sig.ValidEntries ι sigT)
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, sigT.MapsIn decl D j →
      j < decl.uniformScope.length)
    (hpos : ∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level = true →
      (T.body hI.inst).Positive (sigT.MapsIn decl) x)
    (hdir : (T.body hI.inst).Direct decl.names D)
    (hctx : ValidCtx₀ sig ι ((decl.params hI.inst).atLevels fun i => (hI.levelSubst i).closedValue))
    {a a' : InstanceArgs 0 [] decl.scope}
    (hag : ∀ {e : Scope.Entry} (x : Var decl.scope e), T.positive x.level = false →
      a'.toSubst x = a.toSubst x) :
    CodataType.SupportClosed sig ι D T hI.toAsMany n (fun m _ => levelRel sig ι m)
      ((decl.varyingRel sig ι hI a a' a a').only D) := by
  rintro ls' hI' as' ⟨-, c₁, c₂, hc, h₁, -⟩
  obtain ⟨ls'', as'', he, hls, hσ⟩ := decl.blockInstance_atLevels_subst_inv hI h₁
  cases he
  have hL : ∀ i, hI'.levelSubst i ≈ .ofNat (hI.levelSubst i).closedValue := fun i =>
    Level.equivalence.trans (Level.equivalence.symm (hls.getFin hI.levels hI'.levels i))
      (Level.equivalence.symm (Level.ofNat_closedValue _))
  have hid : ∀ a : InstanceArgs 0 [] decl.scope,
      ((InstanceArgs.identity decl.scope).atLevels fun i => (hI.levelSubst i).closedValue).subst
        (fun x => a.toSubst x) = a := fun a => by
    rw [InstanceArgs.atLevels, InstanceArgs.identity_substLevels,
      InstanceArgs.identity_subst_toSubst]
  have hunif : ∀ {e : Scope.Entry} (x : Var decl.scope e), x.level < decl.uniformScope.length →
      Term.LevelEquiv (as'.toSubst x) (a'.toSubst x) := fun x hx => by
    have h : Term.LevelEquiv (as'.toSubst x)
        (((a'.uniform decl.varying).withVarying c₁).toSubst x) := (hσ x).symm
    rwa [InstanceArgs.toSubst_uniform_withVarying a' c₁ x hx] at h
  intro rs hrs SE hDes f g ho hfo d p q ς ps₁ Ξ Θ B ψ hp hBn SΘ hΘ ts hts
  have H := WfDestructors.closed hS hd (n := n) h hent hu _ hL (hc.left hctx) hdir (β := fun x => x)
    (ν₁ := Nesting.ofPositive T.positive) (θ := ((a.uniform decl.varying).withVarying c₁).toSubst)
    (θ' := as'.toSubst) (fun _ _ h => h)
    (fun e x hx => by
      rw [Destructors.rename_id_of (fun _ => rfl)]
      refine hpos x ?_
      cases hp : T.positive x.level
      · simp only [Nesting.ofPositive, hp] at hx
        exact nomatch hx
      · rfl)
    (fun x hx => by
      have hp : T.positive x.level = false := by
        cases hp : T.positive x.level
        · rfl
        · simp only [Nesting.ofPositive, hp] at hx
          exact nomatch hx
      rcases Nat.lt_or_ge x.level decl.uniformScope.length with hl | hl
      · rw [InstanceArgs.toSubst_uniform_withVarying a c₁ x hl, ← hag x hp]
        exact hunif x hl
      · rw [← InstanceArgs.toSubst_withVarying_varying (a'.uniform decl.varying) _ c₁ x hl]
        exact hσ.symm x)
    (hid _) (hid _) (hc.left hctx) (rs := rs) (SE := SE) (f := f) (g := g) (d := d) (p := p)
    (q := q) (ς := ς) (ps₁ := ps₁) (Ξ := Ξ) (Θ := Θ) (B := B) (ψ := ψ) (SΘ := SΘ)
  rw [Destructors.rename_id_of (fun _ => rfl)] at H
  obtain ⟨bs, hbs, hB⟩ := H hrs hDes ho hfo hp hBn hΘ ts hts
  rw [InstanceArgs.uniform_withVarying] at hbs
  have hB' : Term.LevelEquiv (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
      fun i => (hI.levelSubst i).closedValue).subst
        ((a'.uniform decl.varying).withVarying bs).toSubst)
      (B.subst (Subst.append (hp.obsSubst f as'.toSubst) ts.toSubst)) := by
    refine (Term.LevelEquiv.subst (fun x => ?_) (Term.LevelEquiv.refl _)).trans hB.symm
    show Term.LevelEquiv (((a'.uniform decl.varying).withVarying bs).toSubst x)
      (((as'.uniform decl.varying).withVarying bs).toSubst x)
    rcases Nat.lt_or_ge x.level decl.uniformScope.length with hl | hl
    · rw [InstanceArgs.toSubst_uniform_withVarying a' bs x hl,
        InstanceArgs.toSubst_uniform_withVarying as' bs x hl]
      exact (hunif x hl).symm
    · rw [InstanceArgs.toSubst_withVarying_varying (a'.uniform decl.varying)
        (as'.uniform decl.varying) bs x hl]
      exact Term.LevelEquiv.refl _
  exact ⟨rfl, bs, bs, hbs, hB', hB'⟩

end

/-! ## Fields of a Data Type

The fields of a constructor of a data type none of whose fields is nested are read by a reading. -/

section

variable {α I : Type}

/-- The fields of a constructor of a block of data types, none of which is nested, are read at the
nestings that give the parameters with a position the nestings of their arguments, at two pairs of
substitutions that give the parameters the arguments `ā₁`, `ā₂`, `ā₁'` and `ā₂'`, with the
instances of the block at the recursive fields read at their positions by `hblock`. -/
theorem WfFields.reads (R : Reading sig ι α I) (hS : TypingSound sig ι) (i : I) {sigT : Signature}
    {decl : TypeDeclaration} {J : Instance decl.sorts decl.grades} {Γ : Scope}
    {ps : List Parameter} {ν₀ : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
    {ctx : Context decl.levels Γ} {Θ : Telescope decl.levels Γ ps} {κ : Universe decl.levels}
    (h : WfFields sigT decl J @ν₀ as ctx Θ κ) (hent : sig.ValidEntries ι sigT)
    (hread : ReadsNested sig ι (R.rd false) sigT)
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names)
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, sigT.MapsIn decl D j →
      j < decl.uniformScope.length)
    (ρ : Fin decl.levels → Nat) (m₁ m₂ : Name → α) {a₁ a₂ a₁' a₂' : InstanceArgs 0 [] decl.scope}
    (ha : EqSubst sig ι ((decl.params J).atLevels ρ) a₁.toSubst a₂.toSubst)
    (hblock : ∀ D ∈ decl.names, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
      EqSubst sig ι ((decl.params J).atLevels ρ) ((a₁.uniform decl.varying).withVarying bs₁).toSubst
        ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
      R.blk i (m₁ D) (m₂ D)
        (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
          ((a₁'.uniform decl.varying).withVarying bs₁).toSubst)
        (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
          ((a₂'.uniform decl.varying).withVarying bs₂).toSubst))
    {Γ' : Scope} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'} :
    (∀ ν ∈ Θ.nest decl.names, ∀ νs, ν ≠ .inst νs) → R.ok i (κ.atLevels ρ) →
      (∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true → (ν₁ (β x)).isPlain = true) →
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Telescope.Positive (sigT.MapsIn decl) x (Θ.rename β)) →
      (as.atLevels ρ).subst (fun x => θ₁ (β x)) = a₁ →
      (as.atLevels ρ).subst (fun x => θ₁' (β x)) = a₁' →
      (as.atLevels ρ).subst (fun x => θ₂' (β x)) = a₂' →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => θ₁ (β x)) (fun x => θ₂ (β x)) →
      NestSubst sig ι (R.rd false) (ctx.atLevels ρ) @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂' →
      R.tr i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) @ν₁ @ν₂
        ((Θ.rename β).atLevels ρ) θ₁' θ₂' := by
  intro hnn hn hν₀ hpos ha₁ ha₁' ha₂' hE hNS
  suffices H : Derivations.Conclusion
      (wfFields := fun sigT decl J {Γ} ν₀ as ctx {ps} Θ κ _ =>
        sig.ValidEntries ι sigT → ReadsNested sig ι (R.rd false) sigT →
        (∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) →
        (∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying,
          sigT.MapsIn decl D j → j < decl.uniformScope.length) →
        ∀ (ρ : Fin decl.levels → Nat) (m₁ m₂ : Name → α)
          {a₁ a₂ a₁' a₂' : InstanceArgs 0 [] decl.scope},
        EqSubst sig ι ((decl.params J).atLevels ρ) a₁.toSubst a₂.toSubst →
        (∀ D ∈ decl.names, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          EqSubst sig ι ((decl.params J).atLevels ρ)
            ((a₁.uniform decl.varying).withVarying bs₁).toSubst
            ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
          R.blk i (m₁ D) (m₂ D)
            (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
              ((a₁'.uniform decl.varying).withVarying bs₁).toSubst)
            (((decl.blockInstance J D (.identity decl.scope)).atLevels ρ).subst
              ((a₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
        ∀ {Γ' : Scope} {β : Ren Γ' Γ} {ν₁ ν₂ : Nesting α Γ'} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ'},
        (∀ ν ∈ Θ.nest decl.names, ∀ νs, ν ≠ .inst νs) → R.ok i (κ.atLevels ρ) →
        (∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true → (ν₁ (β x)).isPlain = true) →
        (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
          Telescope.Positive (sigT.MapsIn decl) x (Θ.rename β)) →
        (as.atLevels ρ).subst (fun x => θ₁ (β x)) = a₁ →
        (as.atLevels ρ).subst (fun x => θ₁' (β x)) = a₁' →
        (as.atLevels ρ).subst (fun x => θ₂' (β x)) = a₂' →
        EqSubst sig ι (ctx.atLevels ρ) (fun x => θ₁ (β x)) (fun x => θ₂ (β x)) →
        NestSubst sig ι (R.rd false) (ctx.atLevels ρ) @β @ν₁ @ν₂ @θ₁ @θ₂ @θ₁' @θ₂' →
        R.tr i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) @ν₁ @ν₂
          ((Θ.rename β).atLevels ρ) θ₁' θ₂') from
    H.wfFields h hent hread fresh hu ρ m₁ m₂ ha hblock hnn hn hν₀ hpos ha₁ ha₁' ha₂' hE hNS
  apply Derivations.induction
  case wfFields_nil =>
    exact fun _ _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => R.tr_nil
  case wfFields_cons =>
    intro sigT decl J Γ ν₀ as ctx ps q p A Θ κ₁ κ hn hA hκ hν hΘ hp hA_ih hΘ_ih hent hread fresh hu
      ρ m₁ m₂ a₁ a₂ a₁' a₂' ha hblock Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hnn hok hν₀ hpos ha₁ ha₁' ha₂' hE hNS
    have hplain : ∀ (m : Name → α) (ν : Nesting α Γ'),
        (∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true → (ν (β x)).isPlain = true) →
        (A.rename β).nest (Nest.marks decl.names m) @ν = .plain := fun m ν h => by
      rw [Term.nest_marks_rename fresh m hA, Term.nest_rename _ β (ν := fun x => ν (β x))
        (fun _ _ => rfl)]
      exact Nest.isPlain_iff.1 (Term.nest_isPlain_mono h A (by rw [hν]; rfl))
    have hν₂ : ∀ (e : Scope.Entry) (x : Var Γ e), (ν₀ x).isPlain = true →
        (ν₂ (β x)).isPlain = true := fun e x h => (hNS.isPlain (β x)) ▸ hν₀ e x h
    have hAav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        ((A.rename β).atLevels ρ).Avoids x := fun e x hx =>
      (Term.Positive.avoids (mark := Nest.marks decl.names m₁)
        (fun h => by rw [h] at hx; exact nomatch hx) (hpos e x hx).cons_inv.1
        (hplain m₁ ν₁ hν₀)).substLevels _
    obtain ⟨hA₁, hA₂⟩ := hNS.term_eq hAav
    have hAv : ValidEqTerm₀ sig ι (((A.rename β).atLevels ρ).subst θ₁)
        (((A.rename β).atLevels ρ).subst θ₂) (.sort (κ₁.atLevels ρ)) := by
      rw [A.atLevels_rename_subst ρ @β, A.atLevels_rename_subst ρ @β]
      exact (hS.hasType hent hA ρ).2 _ _ hE
    rw [Telescope.rename]
    refine R.plain_field hok ((Term.nest_substLevels _ _ _).trans (hplain m₁ ν₁ hν₀))
      ((Term.nest_substLevels _ _ _).trans (hplain m₂ ν₂ hν₂))
      (Universe.substLevels_bounded _ hκ) (hA₁ ▸ hA₂ ▸ hAv)
      (fun hu => (hA₁ ▸ hA₂ ▸ hAv).computesToType (Quality.eq_type_of_not_erased hp hu))
      fun t₁ t₂ ht => ?_
    change ValidEqTerm₀ sig ι t₁ t₂ (((A.rename β).atLevels ρ).subst θ₁') at ht
    rw [hA₁, A.atLevels_rename_subst ρ @β] at ht
    exact hΘ_ih hent hread fresh hu ρ m₁ m₂ ha hblock (β := Ren.lift @β)
      (θ₁ := Subst.snoc (e := .var) θ₁ t₁) (θ₂ := Subst.snoc (e := .var) θ₂ t₂)
      (θ₁' := Subst.snoc (e := .var) θ₁' t₁) (θ₂' := Subst.snoc (e := .var) θ₂' t₂)
      (fun ν h => hnn ν (List.mem_cons_of_mem _ h)) hok
      (fun e z => match z with
        | .zero => fun _ => rfl
        | .succ x => hν₀ e x)
      (fun e z hz => match z, hz with
        | .zero, hz => nomatch hz
        | .succ x, hz => (hpos e x hz).cons_inv.2)
      ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₁)
      ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₁')
      ((InstanceArgs.atLevels_rename_subst _ _ _ _).trans ha₂')
      ((EqSubst.var_iff _ _ _ _).2 ⟨hE, ht⟩) (hNS.liftVar (A.atLevels ρ) t₁ t₂)
  case wfFields_positioned =>
    intro sigT decl J Γ ν₀ as ctx ps q p A Θ κ₁ κ hn hν hA hκ hΘ hp hA_ih hΘ_ih hent hread fresh hu
      ρ m₁ m₂ a₁ a₂ a₁' a₂' ha hblock Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hnn hok hν₀ hpos ha₁ ha₁' ha₂' hE hNS
    have hΘ_eq : (Θ.rename Ren.weaken).rename (Ren.lift (e := .var) @β) =
        Θ.rename (fun x => .succ (e' := .var) (β x)) := Telescope.rename_rename_of (fun _ => rfl) Θ
    have hrest : ∀ t₁ t₂ : Term 0 [],
        R.tr i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂)
          (((Θ.rename Ren.weaken).rename (Ren.lift (e := .var) @β)).atLevels ρ)
          (Subst.snoc (e := .var) θ₁' t₁) (Subst.snoc (e := .var) θ₂' t₂) := fun t₁ t₂ => by
      rw [hΘ_eq]
      exact hΘ_ih hent hread fresh hu ρ m₁ m₂ ha hblock
        (β := fun x => .succ (e' := .var) (β x))
        (θ₁ := Subst.snoc (e := .var) θ₁ t₁) (θ₂ := Subst.snoc (e := .var) θ₂ t₂)
        (θ₁' := Subst.snoc (e := .var) θ₁' t₁) (θ₂' := Subst.snoc (e := .var) θ₂' t₂)
        (fun ν h => hnn ν (List.mem_cons_of_mem _ (by rw [Telescope.nest_rename]; exact h))) hok hν₀
        (fun e z hz => match z, hz with
          | .zero, hz => nomatch hz
          | .succ x, hz => hΘ_eq ▸ (hpos e x hz).cons_inv.2)
        ha₁ ha₁' ha₂' hE (hNS.skip .var t₁ t₂)
    have e₁ : ((A.rename β).atLevels ρ).nest (Nest.marks decl.names m₁) @ν₁ =
        (A.rename β).nest (fun _ => none) @ν₁ :=
      (Term.nest_substLevels _ _ _).trans (Term.nest_marks_rename fresh m₁ hA β ν₁)
    have e₂ : ((A.rename β).atLevels ρ).nest (Nest.marks decl.names m₂) @ν₂ =
        (A.rename β).nest (fun _ => none) @ν₂ :=
      (Term.nest_substLevels _ _ _).trans (Term.nest_marks_rename fresh m₂ hA β ν₂)
    have hpl₂ : ((A.rename β).nest (fun _ => none) @ν₂).isPlain =
        ((A.rename β).nest (fun _ => none) @ν₁).isPlain :=
      (Term.nest_isPlain_congr (fun _ x => hNS.isPlain x) _).symm
    have hAv : ValidEqTerm₀ sig ι (((A.rename β).atLevels ρ).subst θ₁)
        (((A.rename β).atLevels ρ).subst θ₂) (.sort (κ₁.atLevels ρ)) := by
      rw [A.atLevels_rename_subst ρ @β, A.atLevels_rename_subst ρ @β]
      exact (hS.hasType hent hA ρ).2 _ _ hE
    rw [Telescope.rename]
    cases hpl : ((A.rename β).nest (fun _ => none) @ν₁).isPlain with
    | true =>
      have hAav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
          ((A.rename β).atLevels ρ).Avoids x := fun e x hx =>
        (Term.Positive.avoids (mark := fun _ => none)
          (fun h => by rw [h] at hx; exact nomatch hx) (hpos e x hx).cons_inv.1
          (Nest.isPlain_iff.1 hpl)).substLevels _
      obtain ⟨hA₁, hA₂⟩ := hNS.term_eq hAav
      exact R.plain_field hok (e₁.trans (Nest.isPlain_iff.1 hpl))
        (e₂.trans (Nest.isPlain_iff.1 (hpl₂.trans hpl)))
        (Universe.substLevels_bounded _ hκ) (hA₁ ▸ hA₂ ▸ hAv)
        (fun hu => (hA₁ ▸ hA₂ ▸ hAv).computesToType (Quality.eq_type_of_not_erased hp hu))
        fun t₁ t₂ _ => hrest t₁ t₂
    | false =>
      refine R.nested_field (e₁.trans (Term.nest_substLevels _ _ _).symm)
        (e₂.trans (Term.nest_substLevels _ _ _).symm)
        (fun h => by rw [e₁.symm.trans h] at hpl; exact nomatch hpl)
        (fun h => by
          have h' := hpl₂.trans hpl
          rw [e₂.symm.trans h] at h'
          exact nomatch h') ?_ ?_ hrest
      · have h := hread hA decl fresh ρ β (fun e x hx => (hpos e x hx).cons_inv.1) hE hNS i
          (R.plain hok (Universe.substLevels_bounded _ hκ) hAv)
        rw [← e₁, ← e₂] at h
        exact h
      · intro hu
        have hs : (κ₁.atLevels ρ).quality = .type := Quality.eq_type_of_not_erased hp hu
        obtain ⟨w, hw, k, hk⟩ := hAv.isTypeOfSort
        obtain ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩⟩ := Term.nestQuality hS hent ρ β A hA
          (fun e x hx => (hpos e x hx).cons_inv.1) hE hNS hpl _ w k hw hk
        rw [hs] at h₁ h₂
        exact ⟨h₁.computesToType hAv.1.1, h₂.computesToType hAv.1.1⟩
  case wfFields_recursive =>
    intro sigT decl J Γ ν₀ as ctx ps q p D Θ κ bs hD hbs hΘ hp hbs_ih hΘ_ih hent hread fresh hu
      ρ m₁ m₂ a₁ a₂ a₁' a₂' ha hblock Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hnn hok hν₀ hpos ha₁ ha₁' ha₂' hE hNS
    have hΘ_eq : (Θ.rename Ren.weaken).rename (Ren.lift (e := .var) @β) =
        Θ.rename (fun x => .succ (e' := .var) (β x)) := Telescope.rename_rename_of (fun _ => rfl) Θ
    have hrest : ∀ t₁ t₂ : Term 0 [],
        R.tr i (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
          (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂)
          (((Θ.rename Ren.weaken).rename (Ren.lift (e := .var) @β)).atLevels ρ)
          (Subst.snoc (e := .var) θ₁' t₁) (Subst.snoc (e := .var) θ₂' t₂) := fun t₁ t₂ => by
      rw [hΘ_eq]
      exact hΘ_ih hent hread fresh hu ρ m₁ m₂ ha hblock
        (β := fun x => .succ (e' := .var) (β x))
        (θ₁ := Subst.snoc (e := .var) θ₁ t₁) (θ₂ := Subst.snoc (e := .var) θ₂ t₂)
        (θ₁' := Subst.snoc (e := .var) θ₁' t₁) (θ₂' := Subst.snoc (e := .var) θ₂' t₂)
        (fun ν h => hnn ν (List.mem_cons_of_mem _ (by rw [Telescope.nest_rename]; exact h))) hok hν₀
        (fun e z hz => match z, hz with
          | .zero, hz => nomatch hz
          | .succ x, hz => hΘ_eq ▸ (hpos e x hz).cons_inv.2)
        ha₁ ha₁' ha₂' hE (hNS.skip .var t₁ t₂)
    have hbsav : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        ((bs.rename β).atLevels ρ).Avoids x := fun e x hx => by
      have h := Term.Positive.inst_args (hpos e x hx).cons_inv.1
      rw [InstanceArgs.withVarying_rename] at h
      exact (InstanceArgs.Positive.withVarying_avoids _ _ (hu D hD) h).1.substLevels _
    obtain ⟨hb₁, hb₂⟩ := hNS.args_eq hbsav
    rw [Args.atLevels_rename_subst, Args.atLevels_rename_subst] at hb₁ hb₂
    have hbE : EqSubst sig ι (Context.empty.append
        ((((decl.params J).atLevels ρ).split decl.varying).2.subst
          (a₁.uniform decl.varying).toSubst))
        ((bs.atLevels ρ).subst fun x => θ₁ (β x)).toSubst
        ((bs.atLevels ρ).subst fun x => θ₂ (β x)).toSubst := by
      have h := (hS.hasArgs hent hbs ρ).2 _ _ hE
      rw [decl.varyingTelescope_atLevels_subst, ha₁] at h
      exact h
    have hm : ∀ m : Name → α, Nest.marks decl.names m D = some (m D) := fun m => by
      simp [Nest.marks, hD]
    rw [Telescope.rename]
    refine R.recursive_field (hm m₁) (hm m₂) ?_ hrest
    change R.blk i (m₁ D) (m₂ D)
      ((((decl.blockInstance J D ((as.uniform decl.varying).withVarying bs)).rename β).atLevels
        ρ).subst θ₁')
      ((((decl.blockInstance J D ((as.uniform decl.varying).withVarying bs)).rename β).atLevels
        ρ).subst θ₂')
    rw [Term.atLevels_rename_subst, Term.atLevels_rename_subst,
      decl.blockInstance_withVarying_atLevels_subst, decl.blockInstance_withVarying_atLevels_subst,
      ha₁', ha₂', hb₁, hb₂]
    exact hblock D hD _ _
      (EqSubst.withVarying decl.varying _ (EqSubst.split_varying decl.varying _ ha).1 hbE)
  case wfFields_nested =>
    intro sigT decl J Γ ν₀ as ctx ps q p A₀ Θ κ₁ κ νs hn hA₀ hκ hq hpos hpre hΘ hp hA₀_ih hΘ_ih
      hent hread fresh hu ρ m₁ m₂ a₁ a₂ a₁' a₂' ha hblock Γ' β ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hnn
    exact absurd hn (hnn _ List.mem_cons_self νs)
  all_goals intros; trivial

end

/-! ## Telescopes of the Second-Order Variables

The telescope of a second-order variable of a context reads only the variables before it. -/

/-- The telescope of a second-order variable of a context is the same at two substitutions that
agree on the variables below its level. -/
theorem Context.SecondOrderIn.subst_eq {k : Nat} {Γ : Scope} {ps : List Parameter}
    {ψ : ResultOwnership Grade ps.length} {ctx : Context k Γ} {X : Var Γ (.secondOrder ps ψ)}
    {Θ : Telescope k Γ ps} {A : Term k (Γ.extend ps.length)} (h : ctx.SecondOrderIn X Θ A) :
    ∀ {Γ' : Scope} {θ θ' : Subst k Γ' Γ},
      (∀ {e : Scope.Entry} (y : Var Γ e), y.level < X.level → θ y = θ' y) →
        Θ.subst θ = Θ.subst θ' := by
  induction h with
  | zero =>
    intro Γ' θ θ' hθ
    rw [Telescope.subst_rename_of (α := Ren.weaken) (θ' := fun y => θ (.succ y)) (fun _ => rfl),
      Telescope.subst_rename_of (α := Ren.weaken) (θ' := fun y => θ' (.succ y))
        (fun _ => rfl)]
    exact Telescope.subst_congr (fun y => hθ (.succ y) (Var.level_lt y)) _
  | succVar _ ih =>
    intro Γ' θ θ' hθ
    rw [Telescope.subst_rename_of (α := Ren.weaken) (θ' := fun y => θ (.succ y)) (fun _ => rfl),
      Telescope.subst_rename_of (α := Ren.weaken) (θ' := fun y => θ' (.succ y))
        (fun _ => rfl)]
    exact ih fun y hy => hθ (.succ y) hy
  | succSecondOrder _ ih =>
    intro Γ' θ θ' hθ
    rw [Telescope.subst_rename_of (α := Ren.weaken) (θ' := fun y => θ (.succ y)) (fun _ => rfl),
      Telescope.subst_rename_of (α := Ren.weaken) (θ' := fun y => θ' (.succ y))
        (fun _ => rfl)]
    exact ih fun y hy => hθ (.succ y) hy

/-! ## Nested Types of a Well-Formed Signature

A reading reads the nested types of every signature whose entries have their meaning, by an
induction on their typing.
An instance whose arguments have positions is an instance of a codata type none of whose destructors
is recursive, whose formation gives the strict positivity of its destructors and their typing in the
signature before it. -/

mutual

theorem Term.nestReads (hS : TypingSound sig ι) {sigT : Signature}
    (hent : sig.ValidEntries ι sigT) (hinst : ReadsInstances sig ι rd sigT)
    (decl : TypeDeclaration) (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) {k : Nat}
    (ρ : Fin k → Nat) {Γ : Scope} {ctx : Context k Γ} {T : Term k Γ} {Γ' : Scope}
    (β : Ren Γ' Γ) {ν₁ ν₂ : Nesting α Γ'} {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'} :
    (A : Term k Γ) → HasType sigT ctx A T →
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive (sigT.MapsIn decl) x (A.rename β)) →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => σ₁ (β x)) (fun x => σ₂ (β x)) →
      NestSubst sig ι rd (ctx.atLevels ρ) @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂' → ∀ s,
      rd s .plain .plain (((A.rename β).atLevels ρ).subst σ₁)
        (((A.rename β).atLevels ρ).subst σ₂) →
      rd s ((A.rename β).nest (fun _ => none) @ν₁)
        ((A.rename β).nest (fun _ => none) @ν₂) (((A.rename β).atLevels ρ).subst σ₁')
        (((A.rename β).atLevels ρ).subst σ₂')
  | .var (e := .var) x .nil, _, hpos, _, hNS, s, hr => by
    cases hpl : (ν₁ (β x)).isPlain with
    | true => exact hNS.reads_of_plain ρ hpos hpl hr
    | false => exact hNS.var (β x) hpl s hr
  | .var (e := .secondOrder ps ψ) X ts, hA, hpos, hE, hNS, s, hr => by
    cases hpl : (ν₁ (β X)).isPlain with
    | true => exact hNS.reads_of_plain ρ hpos hpl hr
    | false =>
      obtain ⟨Θ, A', hX, hts⟩ := hA.secondOrder_inv
      have hfree : ∀ (e : Scope.Entry) (y : Var Γ' e), (ν₁ y).isPlain = false →
          ((ts.rename β).atLevels ρ).Avoids y := fun e y hy => by
        have h := hpos e y hy
        rw [Term.rename] at h
        exact h.var_args.substLevels _
      obtain ⟨et₁, et₂⟩ := hNS.args_eq hfree
      have ets : ∀ σ : Subst 0 [] Γ', ((ts.rename β).atLevels ρ).subst σ =
          (ts.atLevels ρ).subst (fun x => σ (β x)) := fun σ => by
        rw [Args.atLevels, Args.substLevels_rename]
        exact Args.subst_rename_of (fun _ => rfl) _
      have hsub : ∀ σ : Subst 0 [] Γ', (((Term.var X ts).rename β).atLevels ρ).subst σ =
          (σ (β X)).subst (((ts.rename β).atLevels ρ).subst σ).toSubst := fun σ => by
        rw [Term.rename, Term.atLevels, Term.substLevels, Term.subst]
        exact Term.instantiate_eq_subst _ _
      have hnest : ∀ ν : Nesting α Γ',
          ((Term.var X ts).rename β).nest (fun _ => none) @ν = ν (β X) := fun ν => by
        rw [Term.rename, Term.nest]
      rw [hsub, hsub, ets, ets] at hr
      rw [hsub, hsub, hnest, hnest, et₁, et₂, ets, ets]
      exact hNS.secondOrder X (hX.substLevels _) hpl s _ _ ((hS.hasArgs hent hts ρ).2 _ _ hE) hr
  | .inst (Δ := Δ) D qs ls ps as, hA, hpos, hE, hNS, s, hr => by
    cases hpl : (((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν₁).isPlain with
    | true => exact hNS.reads_of_plain ρ hpos hpl hr
    | false =>
      have args_nestSubst : ∀ {params : Context k Δ}, HasInstanceArgs sigT ctx as params →
          (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
            InstanceArgs.Positive (sigT.MapsIn decl) (sigT.MapsIn decl D) x (as.rename β)) →
          NestSubst sig ι rd (params.atLevels ρ) (fun x => x)
            (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁))
            (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₂))
            (((as.rename β).atLevels ρ).subst σ₁).toSubst
            (((as.rename β).atLevels ρ).subst σ₂).toSubst
            (((as.rename β).atLevels ρ).subst σ₁').toSubst
            (((as.rename β).atLevels ρ).subst σ₂').toSubst :=
        fun has hp => InstanceArgs.nestSubst hS hent hinst decl fresh ρ β D as has hp hE hNS
      exact hinst hA decl fresh ρ β
        (fun e x hx => by
          have h := hpos e x hx
          rw [Term.rename] at h
          exact h.inst_args)
        hE (fun x => hNS.isPlain x)
        (fun has => args_nestSubst has fun e x hx => by
          have h := hpos e x hx
          rw [Term.rename] at h
          exact h.inst_args)
        hpl s hr
  | .sort _, _, hpos, _, hNS, _, hr | .const _ _ _ _, _, hpos, _, hNS, _, hr
  | .ctor _ _ _ _ _ _ _, _, hpos, _, hNS, _, hr
  | .recursor _ _ _ _ _ _ _ _ _ _ _ _, _, hpos, _, hNS, _, hr
  | .obs _ _ _ _ _ _ _ _, _, hpos, _, hNS, _, hr
  | .corec _ _ _ _ _ _ _ _ _, _, hpos, _, hNS, _, hr
  | .equality .., _, hpos, _, hNS, _, hr | .refl .., _, hpos, _, hNS, _, hr
  | .transp .., _, hpos, _, hNS, _, hr | .propExt .., _, hpos, _, hNS, _, hr
  | .coind .., _, hpos, _, hNS, _, hr =>
    hNS.reads_of_plain ρ hpos rfl hr

theorem InstanceArgs.nestSubst (hS : TypingSound sig ι) {sigT : Signature}
    (hent : sig.ValidEntries ι sigT) (hinst : ReadsInstances sig ι rd sigT)
    (decl : TypeDeclaration) (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) {k : Nat}
    (ρ : Fin k → Nat) {Γ : Scope} {ctx : Context k Γ} {Γ' : Scope}
    (β : Ren Γ' Γ) {ν₁ ν₂ : Nesting α Γ'} {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ'} (D : Name) :
    {Δ : Scope} → (as : InstanceArgs k Γ Δ) → {params : Context k Δ} →
      HasInstanceArgs sigT ctx as params →
      (∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        InstanceArgs.Positive (sigT.MapsIn decl) (sigT.MapsIn decl D) x (as.rename β)) →
      EqSubst sig ι (ctx.atLevels ρ) (fun x => σ₁ (β x)) (fun x => σ₂ (β x)) →
      NestSubst sig ι rd (ctx.atLevels ρ) @β @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂' →
      NestSubst sig ι rd (params.atLevels ρ) (fun x => x)
        (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁))
        (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₂))
        (((as.rename β).atLevels ρ).subst σ₁).toSubst (((as.rename β).atLevels ρ).subst σ₂).toSubst
        (((as.rename β).atLevels ρ).subst σ₁').toSubst
        (((as.rename β).atLevels ρ).subst σ₂').toSubst
  | _, .nil, _, .nil _, _, _, _ =>
    { isPlain := fun x => (nomatch x), left := fun x => (nomatch x), right := fun x => (nomatch x),
      var := fun x => (nomatch x), secondOrder := fun X => (nomatch X),
      varQuality := fun x => (nomatch x), secondOrderQuality := fun X => (nomatch X) }
  | _, .snoc (e := .var) as a, _, .var (A := A₀) has ha, hpos, hE, hNS => by
    have hposas : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        InstanceArgs.Positive (sigT.MapsIn decl) (sigT.MapsIn decl D) x
          (as.rename β) := fun e x hx => by
      have h := hpos e x hx
      rw [InstanceArgs.rename] at h
      cases h with
      | positive _ h' _ => exact h'
      | absent h' _ => exact h'
    have hposa : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive (sigT.MapsIn decl) x (a.rename β) := fun e x hx => by
      have h := hpos e x hx
      rw [InstanceArgs.rename] at h
      cases h with
      | positive _ _ hB => exact hB
      | absent _ hB => exact .absent hB
    have ih := InstanceArgs.nestSubst hS hent hinst decl fresh ρ β D as has hposas hE hNS
    exact (ih.params_var (A₀.atLevels ρ)
      (l₁ := (a.rename β).nest (fun _ => none) @ν₁) (l₂ := (a.rename β).nest (fun _ => none) @ν₂)
      (t₁ := ((a.rename β).atLevels ρ).subst σ₁) (t₂ := ((a.rename β).atLevels ρ).subst σ₂)
      (t₁' := ((a.rename β).atLevels ρ).subst σ₁') (t₂' := ((a.rename β).atLevels ρ).subst σ₂')
      (Term.nest_isPlain_congr (fun _ x => hNS.isPlain x) _)
      (fun h => (hNS.plain_eq ρ hposa h).1) (fun h => (hNS.plain_eq ρ hposa h).2)
      (fun _ s hr => Term.nestReads hS hent hinst decl fresh ρ β a ha hposa hE hNS s
        hr)
      (fun hpl => Term.nestQuality hS hent ρ β a ha hposa hE hNS hpl)).congr_subst
      (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl)
      (fun x => by cases x <;> rfl)
  | _, .snoc (e := .secondOrder ps ψ) as B, _, .secondOrder (Θ := Θ₀) (A := A₀) has hB, hpos, hE,
      hNS => by
    have hposas : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        InstanceArgs.Positive (sigT.MapsIn decl) (sigT.MapsIn decl D) x
          (as.rename β) := fun e x hx => by
      have h := hpos e x hx
      rw [InstanceArgs.rename] at h
      cases h with
      | positive _ h' _ => exact h'
      | absent h' _ => exact h'
    have hposB : ∀ (e : Scope.Entry) (x : Var Γ' e), (ν₁ x).isPlain = false →
        Term.Positive (sigT.MapsIn decl) (x.weakenN ps.length)
          (B.rename (Ren.liftN ps.length @β)) := fun e x hx => by
      have h := hpos e x hx
      rw [InstanceArgs.rename] at h
      cases h with
      | positive _ _ hB' => exact hB'
      | absent _ hB' => exact .absent hB'
    have ih := InstanceArgs.nestSubst hS hent hinst decl fresh ρ β D as has hposas hE hNS
    have eas : ∀ σ : Subst 0 [] Γ', ((as.rename β).atLevels ρ).subst σ =
        (as.atLevels ρ).subst (fun x => σ (β x)) := fun σ => by
      rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename]
      exact InstanceArgs.subst_rename_of (fun _ => rfl) _
    have eσ : ∀ (σ : Subst 0 [] Γ') (τ : Subst 0 [] (Scope.extend [] ps.length)),
        @Eq (Subst 0 [] (Γ.extend ps.length))
          (fun x => Subst.append σ τ (Ren.liftN ps.length @β x))
          (Subst.append (fun x => σ (β x)) τ) := fun σ τ =>
      Subst.ext (Subst.append_liftN_rename β (fun _ => rfl) τ)
    have hΘeq : ((Θ₀.subst as.toSubst).atLevels ρ).subst (fun x => σ₁ (β x)) =
        (Θ₀.atLevels ρ).subst (fun x => (((as.rename β).atLevels ρ).subst σ₁).toSubst x) := by
      rw [eas, Telescope.atLevels, Telescope.substLevels_subst_of
        (InstanceArgs.toSubst_substLevels _ as)]
      exact Telescope.subst_subst_of (InstanceArgs.toSubst_subst _ _) _
    have hposB' : ∀ (e : Scope.Entry) (z : Var (Γ'.extend ps.length) e),
        (Nesting.liftN ps.length @ν₁ z).isPlain = false →
        Term.Positive (sigT.MapsIn decl) z (B.rename (Ren.liftN ps.length @β)) :=
      fun e z hz => by
        obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z fun h => by
          rw [h] at hz
          exact nomatch hz
        exact hposB e x (Nest.isPlain_eq_false hx)
    refine (ih.params_secondOrder (Θ₀.atLevels ρ) (A₀.atLevels ρ) ψ
      (l₁ := (B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
        (Nesting.liftN ps.length @ν₁))
      (l₂ := (B.rename (Ren.liftN ps.length @β)).nest (fun _ => none)
        (Nesting.liftN ps.length @ν₂))
      (f₁ := ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.liftN ps.length @σ₁))
      (f₂ := ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst (Subst.liftN ps.length @σ₂))
      (f₁' := ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst
        (Subst.liftN ps.length @σ₁'))
      (f₂' := ((B.rename (Ren.liftN ps.length @β)).atLevels ρ).subst
        (Subst.liftN ps.length @σ₂'))
      (Term.nest_isPlain_congr (Nesting.liftN_isPlain_congr ps.length fun _ x => hNS.isPlain x) _)
      (fun h => (hNS.plain_eq_liftN ps.length ρ hposB h).1)
      (fun h => (hNS.plain_eq_liftN ps.length ρ hposB h).2)
      (fun _ s τ₁ τ₂ hτ hr => ?_) (fun hpl τ₁ τ₂ hτ q v n hv => ?_)).congr_subst
      (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl)
      (fun x => by cases x <;> rfl)
    · rw [Term.subst_append, Term.subst_append] at hr ⊢
      refine Term.nestReads hS hent hinst decl fresh ρ (Ren.liftN ps.length @β) B hB hposB' ?_ ?_ s
        hr
      · rw [Context.atLevels, Context.substLevels_append]
        exact (EqSubst.congr (eσ σ₁ τ₁) (eσ σ₂ τ₂)).2
          ((EqSubst.append_append_iff _ _ _ _ τ₁ τ₂).2 ⟨hE, hΘeq ▸ hτ⟩)
      · rw [Context.atLevels, Context.substLevels_append]
        exact hNS.append _ τ₁ τ₂
    · rw [Term.subst_append] at hv
      rw [Term.subst_append, Term.subst_append]
      refine Term.nestQuality (rd := rd) (ν₂ := Nesting.liftN ps.length @ν₂)
        (σ₂ := Subst.append σ₂ τ₂) hS hent ρ (Ren.liftN ps.length @β) B hB hposB' ?_ ?_ hpl q v n
        hv
      · rw [Context.atLevels, Context.substLevels_append]
        exact (EqSubst.congr (eσ σ₁ τ₁) (eσ σ₂ τ₂)).2
          ((EqSubst.append_append_iff _ _ _ _ τ₁ τ₂).2 ⟨hE, hΘeq ▸ hτ⟩)
      · rw [Context.atLevels, Context.substLevels_append]
        exact hNS.append _ τ₁ τ₂

end

theorem ReadsInstances.readsNested (hS : TypingSound sig ι) {sigT : Signature}
    (hent : sig.ValidEntries ι sigT) (hinst : ReadsInstances sig ι rd sigT) :
    ReadsNested sig ι rd sigT :=
  fun hA decl fresh ρ _ β _ _ _ _ _ _ hpos hE hNS s hr =>
    Term.nestReads hS hent hinst decl fresh ρ β _ hA hpos hE hNS s hr

/-- A reading reads the instances whose arguments are strictly positive in the variables with a
position, and, with the flag `top`, the instances at the head of the type of a nested field, whose
head type is a codata type whose destructors may be recursive. -/
theorem Reading.readsHeads (R : Reading sig ι α I) (hS : TypingSound sig ι) (top : Bool)
    (htop : top = true → sig.Distinct ∧ sig.HasPrelude) :
    (sigT : Signature) → sig.ValidEntries ι sigT →
      ReadsHeads sig ι (R.rd false) (R.rd top) sigT
        (fun decl D i => bif top then sigT.RecursiveAt D i else sigT.MapsIn decl D i)
  | sigT, hent => fun hA decl fresh ρ _ β _ _ _ _ _ _ hposA hE hiso ih hpl s hr => by
    rename_i k Γ Δ ctx D qs ls ps as _ Γ' ν₁ ν₂ σ₁ σ₂ σ₁' σ₂'
    obtain ⟨declF, hΔ, hI, hD, hadm, has⟩ := hA.inst_inv
    subst hΔ
    have hsigT : WfSig sigT := presuppositions.wfCtx (contextPresuppositions.hasType hA)
    have hdT := hsigT.distinct
    have hpl₂ : (((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν₂).isPlain =
        false := (Term.nest_isPlain_congr (fun _ x => hiso x) _).symm.trans hpl
    have hall : ∀ ν : Nesting α Γ',
        (((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν).isPlain = false →
        ((as.rename β).nest (fun _ => none) @ν).all Nest.isPlain = false ∧
          ((Term.inst D qs ls ps as).rename β).nest (fun _ => none) @ν =
            .inst ((as.rename β).nest (fun _ => none) @ν) := fun ν h => by
      rw [Term.rename, Term.nest] at h ⊢
      rw [Nest.isPlain_ofArgs] at h
      refine ⟨h, ?_⟩
      unfold Nest.ofArgs
      rw [h]
      rfl
    obtain ⟨hall₁, hnest₁⟩ := hall @ν₁ hpl
    obtain ⟨-, hnest₂⟩ := hall @ν₂ hpl₂
    have hmark : ∀ {e' : Scope.Entry} (y : Var declF.scope e'),
        (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = false →
        (bif top then sigT.RecursiveAt D y.level else sigT.MapsIn decl D y.level) := fun y hy =>
      InstanceArgs.marks_of_nest (fun e x hx => hposA e x (Nest.isPlain_eq_false hx)) y
        fun h => by
          rw [h] at hy
          exact nomatch hy
    have hDn : D ∈ declF.names := by
      rcases hD.2 with ⟨T, hT, rfl, -⟩ | ⟨T, hT, rfl, -⟩
      · exact TypeDeclaration.name_mem_names hT
      · exact TypeDeclaration.codata_name_mem_names hT
    have hhead : ∀ i, (bif top then sigT.RecursiveAt D i else sigT.MapsIn decl D i) →
        (top = false ∧ ∃ (decl' : TypeDeclaration)
          (T' : DataType decl'.sorts decl'.grades decl'.levels decl'.scope),
          sigT.HasDataType D decl' T' ∧ decl'.DataMapAt i) ∨
        ∃ (decl' : TypeDeclaration)
          (T' : CodataType decl'.sorts decl'.grades decl'.levels decl'.scope),
          sigT.HasCodataType D decl' T' ∧ T'.positive i ∧
            (top = false → ∀ I, (T'.body I).Plain decl'.names) ∧
            (top = true → decl'.DirectCodata D) := fun i hi => by
      cases top with
      | true =>
        obtain ⟨decl', T', hT', hp', hdir'⟩ := hi
        exact .inr ⟨decl', T', hT', hp', (fun h => nomatch h), fun _ => hdir'⟩
      | false =>
        rcases hi with hi | hi | ⟨decl', T', hT', hm⟩
        · have hDd : D ∈ decl.names := by
            rcases hi with ⟨T, hT, rfl, -⟩ | ⟨T, hT, rfl, -⟩
            · exact TypeDeclaration.name_mem_names hT
            · exact TypeDeclaration.codata_name_mem_names hT
          exact absurd hDn (fresh _ hD.1 D hDd)
        · obtain ⟨decl', T', hT', hp', hpl'⟩ := hi
          exact .inr ⟨decl', T', hT', hp', fun _ => hpl', fun h => nomatch h⟩
        · exact .inl ⟨rfl, decl', T', hT', hm⟩
    obtain ⟨sigF, hsuf, hdecl⟩ := hsigT.wfTypeDeclaration hD.1
    have hentF : sig.ValidEntries ι sigF :=
      fun e he => hent e (Signature.subset_of_cons_suffix hsuf he)
    have freshF : ∀ e ∈ sigF, ∀ D' ∈ declF.names, D' ∉ e.names := hdecl.fresh
    have hread : ReadsNested sig ι (R.rd false) sigF :=
      ReadsInstances.readsNested hS hentF
        (Reading.readsHeads R hS false (fun h => nomatch h) sigF hentF)
    have hI' := hI.atLevels ρ
    have hinst : ∀ σ : Subst 0 [] Γ',
        (((Term.inst D qs ls ps as).rename β).atLevels ρ).subst σ =
          .inst D qs (ls.map (Level.atLevels ρ)) ps
            (((as.rename β).atLevels ρ).subst σ) := fun σ => by
      rw [Term.rename, Term.atLevels, Term.substLevels, Term.subst]
      rfl
    rw [hinst, hinst] at hr
    rw [hinst, hinst, hnest₁, hnest₂]
    let ρF : Fin declF.levels → Nat := fun i =>
      (hI'.levelSubst i).closedValue
    have hget : ∀ i,
        hI'.levelSubst i =
          (hI.levelSubst i).atLevels ρ :=
      fun i => congrFun (Level.getFin_map_subst _ ls hI.levels) i
    have hctxEq : Context.LevelEquiv
        ((hI.params).atLevels ρ)
        ((declF.params hI.inst).atLevels ρF) := by
      rw [Context.atLevels, Context.substLevels_substLevels]
      refine Context.substLevels_levelEquiv (fun i => ?_) _
      show (hI.levelSubst i).atLevels ρ ≈ _
      rw [← hget i]
      exact Level.equivalence.symm (Level.ofNat_closedValue _)
    have hNS₀ := (ih has).levelEquiv hctxEq
    have eas : ∀ σ : Subst 0 [] Γ', ((as.rename β).atLevels ρ).subst σ =
        (as.atLevels ρ).subst (fun x => σ (β x)) := fun σ => by
      rw [InstanceArgs.atLevels, InstanceArgs.substLevels_rename]
      exact InstanceArgs.subst_rename_of (fun _ => rfl) _
    have args_eqSubst : EqSubst sig ι ((declF.params hI.inst).atLevels ρF)
        (fun x => (((as.rename β).atLevels ρ).subst σ₁).toSubst x)
        (fun x => (((as.rename β).atLevels ρ).subst σ₂).toSubst x) := by
      rw [eas, eas]
      exact EqSubst.levelEquiv hctxEq ((hS.hasInstanceArgs hent has ρ).2 _ _ hE)
    obtain ⟨e₀, y₀, hy₀⟩ := InstanceArgs.exists_ofArgs (fun _ => none) (as.rename β) hall₁
    have hW : ∀ a a' : InstanceArgs 0 [] declF.scope,
        (∀ {e : Scope.Entry} (y : Var declF.scope e), declF.uniformScope.length ≤ y.level →
          a'.toSubst y = a.toSubst y) →
        ∀ {e : Scope.Entry} (y : Var declF.scope e),
          ((a.uniform declF.varying).withVarying (a'.varying declF.varying)).toSubst y =
            a.toSubst y := fun a a' h {_} y => by
      rcases Nat.lt_or_ge y.level declF.uniformScope.length with hy | hy
      · exact (InstanceArgs.toSubst_withVarying_of_lt declF.uniformScope.length
          (a.uniform declF.varying) (a.uniform declF.varying) (a'.varying declF.varying)
          (a.varying declF.varying) (fun _ _ => rfl) (Nat.le_refl _) y hy).trans
          (congrArg (fun a'' => InstanceArgs.toSubst a'' y)
            (InstanceArgs.withVarying_split declF.varying a))
      · exact ((InstanceArgs.toSubst_withVarying_of_le declF.uniformScope.length
          (a.uniform declF.varying) (a'.uniform declF.varying) (a'.varying declF.varying)
          (fun z hz => absurd (Var.level_lt z) (Nat.not_lt.2 hz)) y hy).trans
          (congrArg (fun a'' => InstanceArgs.toSubst a'' y)
            (InstanceArgs.withVarying_split declF.varying a'))).trans (h y hy)
    have hid : ∀ a : InstanceArgs 0 [] declF.scope,
        ((InstanceArgs.identity declF.scope).atLevels ρF).subst (fun x => a.toSubst x) = a :=
      fun a => by
        rw [InstanceArgs.atLevels, InstanceArgs.identity_substLevels,
          InstanceArgs.identity_subst_toSubst]
    have hunif : ∀ (a : InstanceArgs 0 [] declF.scope) (bs : Args 0 [] declF.varyingParams)
        {e' : Scope.Entry} (y : Var declF.scope e'), y.level < declF.uniformScope.length →
        ((a.uniform declF.varying).withVarying bs).toSubst y = a.toSubst y :=
      fun a bs {_} y hy => InstanceArgs.toSubst_uniform_withVarying a bs y hy
    have hblockArgs : (∀ {e' : Scope.Entry} (y : Var declF.scope e'),
        (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = false →
        y.level < declF.uniformScope.length) →
        (EqSubst sig ι ((declF.params hI.inst).atLevels ρF)
            (((((as.rename β).atLevels ρ).subst σ₁).uniform declF.varying).withVarying
              ((((as.rename β).atLevels ρ).subst σ₁').varying declF.varying)).toSubst
            (((((as.rename β).atLevels ρ).subst σ₂).uniform declF.varying).withVarying
              ((((as.rename β).atLevels ρ).subst σ₂').varying declF.varying)).toSubst) ∧
          ∀ bs₁ bs₂ : Args 0 [] declF.varyingParams,
            NestSubst sig ι (R.rd false) ((declF.params hI.inst).atLevels ρF) (fun x => x)
              (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁))
              (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₂))
              ((((as.rename β).atLevels ρ).subst σ₁).uniform declF.varying |>.withVarying
                bs₁).toSubst
              ((((as.rename β).atLevels ρ).subst σ₂).uniform declF.varying |>.withVarying
                bs₂).toSubst
              ((((as.rename β).atLevels ρ).subst σ₁').uniform declF.varying |>.withVarying
                bs₁).toSubst
              ((((as.rename β).atLevels ρ).subst σ₂').uniform declF.varying |>.withVarying
                bs₂).toSubst := fun hU => by
      have hvary : ∀ {e : Scope.Entry} (y : Var declF.scope e),
          declF.uniformScope.length ≤ y.level →
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = true :=
        fun y hy => by
          cases hp : (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain with
          | true => rfl
          | false => exact absurd (hU y hp) (Nat.not_lt.2 hy)
      refine ⟨?_, fun bs₁ bs₂ => ?_⟩
      rotate_left
      exact hNS₀.of_agree
        (θ₁ := ((((as.rename β).atLevels ρ).subst σ₁).uniform declF.varying |>.withVarying
          bs₁).toSubst)
        (θ₂ := ((((as.rename β).atLevels ρ).subst σ₂).uniform declF.varying |>.withVarying
          bs₂).toSubst)
        (θ₁' := ((((as.rename β).atLevels ρ).subst σ₁').uniform declF.varying |>.withVarying
          bs₁).toSubst)
        (θ₂' := ((((as.rename β).atLevels ρ).subst σ₂').uniform declF.varying |>.withVarying
          bs₂).toSubst)
        (fun y hy => ⟨hunif _ _ y (hU y hy), hunif _ _ y (hU y hy), hunif _ _ y (hU y hy),
          hunif _ _ y (hU y hy)⟩)
        (fun y hy => by
          rcases Nat.lt_or_ge y.level declF.uniformScope.length with hl | hl
          · rw [hunif _ _ y hl, hunif _ _ y hl, hunif _ _ y hl, hunif _ _ y hl]
            exact ⟨hNS₀.left y hy, hNS₀.right y hy⟩
          · exact ⟨InstanceArgs.toSubst_withVarying_of_le declF.uniformScope.length _ _ bs₁
              (fun z hz => absurd (Var.level_lt z) (Nat.not_lt.2 hz)) y hl,
              InstanceArgs.toSubst_withVarying_of_le declF.uniformScope.length _ _ bs₂
              (fun z hz => absurd (Var.level_lt z) (Nat.not_lt.2 hz)) y hl⟩)
        (fun {_} {_} X {_} {_} hX hp =>
          hX.subst_eq fun y hy => hunif _ _ y (Nat.lt_trans hy (hU X hp)))
      rw [Subst.ext (hW _ _ fun y hy => hNS₀.left y (hvary y hy)),
        Subst.ext (hW _ _ fun y hy => hNS₀.right y (hvary y hy))]
      exact args_eqSubst
    rcases hhead _ (hmark y₀ hy₀) with ⟨htf, decl₀, T, hT, hT₀⟩ | ⟨decl₀, T, hT, -, hTrec, hTdir⟩
    case inl =>
      subst htf
      have he := hdT.entry_unique hD.1 hT.1 (n := D) hDn
        (hT.2.2 ▸ TypeDeclaration.name_mem_names hT.2.1)
      injection he with he
      subst he
      have data_maps : ∀ {e' : Scope.Entry} (y : Var declF.scope e'),
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = false →
          declF.DataMapAt y.level := fun y hy => by
        rcases hhead _ (hmark y hy) with ⟨-, decl', T', hT', hm⟩ | ⟨decl', T', hT', -⟩
        · obtain ⟨rfl, -⟩ := hdT.hasDataType_unique hT hT'
          exact hm
        · exact (hdT.not_hasDataType_hasCodataType hT hT').elim
      cases hdecl with
      | codata hb _ _ _ _ _ _ _ => exact absurd hT.2.1 (by simp [TypeDeclaration.dataTypes, hb])
      | data hb _ _ hΘF hpF _ _ huF =>
        have hlt : ∀ (T' : DataType declF.sorts declF.grades declF.levels declF.scope),
            T' ∈ declF.dataTypes → ∀ j < declF.uniformScope.length + declF.varying,
            T'.positive j → j < declF.uniformScope.length := fun T' hT' j hj hp => by
          have h := huF T' hT' j (by rw [Scope.length_extend]; exact hj) hp
          rw [Scope.length_extend] at h
          exact Nat.lt_of_add_lt_add_right h
        have hU : ∀ {e' : Scope.Entry} (y : Var declF.scope e'),
            (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = false →
            y.level < declF.uniformScope.length := fun y hy =>
          hlt T hT.2.1 y.level (Scope.length_extend _ _ ▸ Var.level_lt y)
            ((data_maps y hy) T hT.2.1).1
        have huF' : ∀ D' ∈ declF.names, ∀ j < declF.uniformScope.length + declF.varying,
            Signature.MapsIn sigF declF D' j → j < declF.uniformScope.length :=
          fun D' hD' j hj hm => by
          rcases hm with (⟨T', hT', -, hp'⟩ | ⟨T', hT', -, -⟩) | ⟨decl', T', hT', -⟩ |
            ⟨decl', T', hT', -⟩
          · exact hlt T' hT' j hj hp'
          · simp [TypeDeclaration.codataTypes, hb] at hT'
          · exact absurd (hT'.2.2 ▸ TypeDeclaration.codata_name_mem_names hT'.2.1)
              (freshF _ hT'.1 D' hD')
          · exact absurd (hT'.2.2 ▸ TypeDeclaration.name_mem_names hT'.2.1)
              (freshF _ hT'.1 D' hD')
        have hTm := (hent.hasDataType hT).1
        obtain ⟨hargs, hNSb⟩ := hblockArgs hU
        obtain ⟨j, hok, hfin⟩ := R.instData
          (νs₁ := (as.rename β).nest (fun _ => none) @ν₁)
          (νs₂ := (as.rename β).nest (fun _ => none) @ν₂)
          (as₁' := ((as.rename β).atLevels ρ).subst σ₁')
          (as₂' := ((as.rename β).atLevels ρ).subst σ₂') hTm hI' hadm
          (ValidTypeDeclaration.params (hent.hasDataType hT).2 hI.inst hadm ρF) hargs hr
        refine hfin fun m₁ m₂ hblock T' hT' c hc bs₁ bs₂ hVR => ?_
        have hNS := hNSb bs₁ bs₂
        have h := WfFields.reads R hS j (hΘF hI.inst hadm T' hT' c hc) hentF hread freshF huF'
          ρF m₁ m₂ hVR
          (fun D' hD' c₁ c₂ hc' => by
            simp only [InstanceArgs.uniform_withVarying] at hc' ⊢
            exact hblock D' hD' c₁ c₂ hc')
          (β := fun x => x)
          (fun ν hν => (data_maps y₀ hy₀ T' hT').2 hI.inst c hc ν hν) hok
          (fun e y h => by
            cases hy : (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain with
            | true => rfl
            | false =>
              simp only [Nesting.ofPositive, ((data_maps y hy) T' hT').1, ite_true] at h
              exact nomatch h)
          (fun e y hy => by
            rw [Telescope.rename_id_of (fun _ => rfl)]
            exact (hpF _ hadm T' hT' y ((data_maps y hy) T' hT').1 c hc).mono
              fun _ _ h => h.mapsIn)
          (hid _) (hid _) (hid _) hVR hNS
        rw [Telescope.rename_id_of (fun _ => rfl)] at h
        exact h
    have he := hdT.entry_unique hD.1 hT.1 (n := D) hDn
      (hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1)
    injection he with he
    subst he
    have hTmark : ∀ {e' : Scope.Entry} (y : Var declF.scope e'),
        (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = false →
        T.positive y.level = true := fun y hy => by
      rcases hhead _ (hmark y hy) with ⟨-, decl', T', hT', -⟩ | ⟨decl', T', hT', hp', -⟩
      · exact (hdT.not_hasDataType_hasCodataType hT' hT).elim
      · obtain ⟨rfl, hTT⟩ := hdT.hasCodataType_unique hT hT'
        cases hTT
        exact hp'
    cases hdecl with
    | data hb _ _ _ _ _ _ _ => exact absurd hT.2.1 (by simp [TypeDeclaration.codataTypes, hb])
    | codata hb _ _ hds hpF _ _ huF =>
      have hTm := (hent.hasCodataType hT).1
      have hlt : ∀ (T' : CodataType declF.sorts declF.grades declF.levels declF.scope),
          T' ∈ declF.codataTypes → ∀ j < declF.uniformScope.length + declF.varying,
          T'.positive j → j < declF.uniformScope.length := fun T' hT' j hj hp => by
        have h := huF T' hT' j (by rw [Scope.length_extend]; exact hj) hp
        rw [Scope.length_extend] at h
        exact Nat.lt_of_add_lt_add_right h
      have hU : ∀ {e' : Scope.Entry} (y : Var declF.scope e'),
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = false →
          y.level < declF.uniformScope.length := fun y hy =>
        hlt T hT.2.1 y.level (Scope.length_extend _ _ ▸ Var.level_lt y) (hTmark y hy)
      have huF' : ∀ D' ∈ declF.names, ∀ j < declF.uniformScope.length + declF.varying,
          Signature.MapsIn sigF declF D' j → j < declF.uniformScope.length :=
        fun D' hD' j hj hm => by
        rcases hm with (⟨T', hT', -, -⟩ | ⟨T', hT', -, hp'⟩) | ⟨decl', T', hT', -⟩ |
          ⟨decl', T', hT', -⟩
        · simp [TypeDeclaration.dataTypes, hb] at hT'
        · exact hlt T' hT' j hj hp'
        · exact absurd (hT'.2.2 ▸ TypeDeclaration.codata_name_mem_names hT'.2.1)
            (freshF _ hT'.1 D' hD')
        · exact absurd (hT'.2.2 ▸ TypeDeclaration.name_mem_names hT'.2.1)
            (freshF _ hT'.1 D' hD')
      obtain ⟨hargs, hNSb⟩ := hblockArgs hU
      have hdirect : (T.body hI'.inst).Direct declF.names D := by
        cases top with
        | false => exact (hTrec rfl _).direct D
        | true => exact hTdir rfl T hT.2.1 hT.2.2 _
      have hctxF := ValidTypeDeclaration.params (hent.hasCodataType hT).2 hI.inst hadm ρF
      have hplainOf : ∀ {e' : Scope.Entry} (y : Var declF.scope e'), T.positive y.level = false →
          (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain = true :=
        fun y hy => by
          cases h : (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain with
          | true => rfl
          | false =>
            rw [hTmark y h] at hy
            exact nomatch hy
      obtain ⟨j, hok, hfin⟩ := R.inst top
        (νs₁ := (as.rename β).nest (fun _ => none) @ν₁)
        (νs₂ := (as.rename β).nest (fun _ => none) @ν₂)
        (as₁' := ((as.rename β).atLevels ρ).subst σ₁')
        (as₂' := ((as.rename β).atLevels ρ).subst σ₂') hTm hI' (fun h => hTrec h _)
        (fun _ => hdirect)
        (fun hnp => by
          cases top with
          | false => exact absurd (hTrec rfl _) hnp
          | true =>
            obtain ⟨hd, hpre⟩ := htop rfl
            have hcl := fun {a a' : InstanceArgs 0 [] declF.scope} =>
              WfDestructors.supportClosed hS hd (n := hI'.sort.level.closedValue) (a := a)
                (a' := a') hI' (hds hI.inst hadm T hT.2.1) hentF huF'
                (fun y hy => (hpF _ hadm T hT.2.1 y hy).mono fun _ _ h => h.mapsIn) hdirect hctxF
            exact ⟨hpre, hcl fun y hy => hNS₀.left y (hplainOf y hy),
              hcl fun y hy => hNS₀.right y (hplainOf y hy)⟩)
        hadm hctxF hargs hr
      refine hfin fun m₁ m₂ hblock bs₁ bs₂ hVR => ?_
      have h := WfDestructors.reads R hS j (hds hI.inst hadm T hT.2.1) hentF hread freshF huF'
        ρF m₁ m₂ hVR
        (fun c₁ c₂ hc' => by
          simp only [InstanceArgs.uniform_withVarying] at hc' ⊢
          exact hblock c₁ c₂ hc')
        (fun bs a => by
          have h := declF.blockInstance_atLevels_subst_isTypeOfSort hTm.1 hI'
            ((a.uniform declF.varying).withVarying bs)
            (hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1)
          exact h)
        (β := fun x => x) hdirect hok
        (fun e y h => by
          cases hy : (Nesting.ofArgs ((as.rename β).nest (fun _ => none) @ν₁) y).isPlain with
          | true => rfl
          | false =>
            simp only [Nesting.ofPositive, hTmark y hy, ite_true] at h
            exact nomatch h)
        (fun e y hy => by
          rw [Destructors.rename_id_of (fun _ => rfl)]
          exact (hpF _ hadm T hT.2.1 y (hTmark y hy)).mono fun _ _ h => h.mapsIn)
        (hid _) (hid _) (hid _) hVR (hNSb bs₁ bs₂)
      rw [Destructors.rename_id_of (fun _ => rfl)] at h
      exact h
termination_by sigT => sigT.length
decreasing_by
  have := List.IsSuffix.length_le hsuf
  simp only [List.length_cons] at this ⊢
  omega

theorem Reading.readsInstances (R : Reading sig ι α I) (hS : TypingSound sig ι) (sigT : Signature)
    (hent : sig.ValidEntries ι sigT) : ReadsInstances sig ι (R.rd false) sigT :=
  R.readsHeads hS false (fun h => nomatch h) sigT hent

end

end

end Sic.Core
