module

public import Sic.Core.Substitution
import Sic.Core.Substitution.Composition
import Sic.Core.Substitution.Levels

/-!
# Reflection of the Renamings by the Substitutions

This module proves that a substitution after an instantiation of the levels reflects the equality of
a term renamed in two ways, when it gives each variable that the two renamings move a variable that
they still move, and the other variables abstractions that each instantiates injectively.
The rule `(coind)` of annex 15 of RFC 36 tests whether the telescope and the result of a destructor
are the same at its two terms, the second being the first renamed; a substitution of the context
that keeps its two terms keeps the outcome of the test, so that a rule substituted is an instance of
the rule.

The proof is by induction on the syntax: an application of a variable, substituted, instantiates
the abstraction of the variable at the arguments substituted, so that the condition on the
abstraction gives back the variable and the arguments, and every other part of the syntax keeps its
form.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k k' : Nat}

/-! ## Reflection at the Variables

The substitution `θ` reflects the renamings `α₁` and `α₂` of its source into the renamings `β₁`
and `β₂` of its target when the abstraction that it gives each variable, renamed by `β₁` and by
`β₂` then weakened past any number of new variables, instantiates injectively, and to the same term
only when `α₁` and `α₂` agree on the variable: the condition then holds under new variables, which
`θ`, `α₁`, `α₂`, `β₁` and `β₂` lifted keep. -/

/-- `θ` reflects the renamings `α₁` and `α₂` into `β₁` and `β₂`. -/
def Subst.Reflects {Ξ Ξ' Ψ Ψ' : Scope} (θ : Subst k Ξ' Ξ) (α₁ α₂ : Ren Ψ Ξ)
    (β₁ β₂ : Ren Ψ' Ξ') : Prop :=
  ∀ (n : Nat) {e : Scope.Entry} (x : Var Ξ e) (us₁ us₂ : Args k (Ψ'.extend n) e.params),
    ((θ x).rename (Ren.liftN _ fun y => (β₁ y).weakenN n)).instantiate us₁ =
        ((θ x).rename (Ren.liftN _ fun y => (β₂ y).weakenN n)).instantiate us₂ →
      α₁ x = α₂ x ∧ us₁ = us₂

theorem Subst.Reflects.lift {Ξ Ξ' Ψ Ψ' : Scope} {θ : Subst k Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ}
    {β₁ β₂ : Ren Ψ' Ξ'} (h : Subst.Reflects θ α₁ α₂ β₁ β₂) :
    Subst.Reflects (Subst.lift (e := .var) θ) (Ren.lift (e := .var) α₁) (Ren.lift (e := .var) α₂)
      (Ren.lift (e := .var) β₁) (Ren.lift (e := .var) β₂) := by
  intro n e x us₁ us₂ eq
  cases x with
  | zero =>
    refine ⟨rfl, ?_⟩
    cases us₁
    cases us₂
    rfl
  | succ y =>
    simp only [Subst.lift] at eq
    rw [Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl),
      Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl)] at eq
    obtain ⟨hy, hus⟩ := h (n + 1) y us₁ us₂ eq
    exact ⟨congrArg Var.succ hy, hus⟩

theorem Subst.Reflects.liftN {Ξ Ξ' Ψ Ψ' : Scope} :
    ∀ (m : Nat) {θ : Subst k Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ'},
      Subst.Reflects θ α₁ α₂ β₁ β₂ →
        Subst.Reflects (Subst.liftN m θ) (Ren.liftN m α₁) (Ren.liftN m α₂) (Ren.liftN m β₁)
          (Ren.liftN m β₂)
  | 0, _, _, _, _, _, h => h
  | m + 1, _, _, _, _, _, h => Subst.Reflects.liftN (Ξ := .var :: Ξ) (Ξ' := .var :: Ξ')
      (Ψ := .var :: Ψ) (Ψ' := .var :: Ψ') m h.lift

/-! ## Reflection on the Syntax -/

mutual

/-- A term renamed by `α₁` and by `α₂` is the same when, at levels `L` and substituted by `θ`, it is
the same renamed by `β₁` and by `β₂`. -/
theorem Term.rename_eq_of_reflects {Ξ Ξ' Ψ Ψ' : Scope} {L : Fin k → Level k'}
    {θ : Subst k' Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ'}
    (h : Subst.Reflects θ α₁ α₂ β₁ β₂) :
    (t : Term k Ξ) → ((t.substLevels L).subst θ).rename β₁ =
      ((t.substLevels L).subst θ).rename β₂ → t.rename α₁ = t.rename α₂
  | .var x ts, e => by
    simp only [Term.substLevels, Term.subst, Term.instantiate_rename] at e
    obtain ⟨hx, hts⟩ := h 0 x _ _ e
    simp only [Term.rename]
    rw [show α₁ x = α₂ x from hx, Args.rename_eq_of_reflects h ts hts]
  | .sort _, _ => rfl
  | .const .., _ => rfl
  | .inst _ _ _ _ as, e => by
    simp only [Term.substLevels, Term.subst, Term.rename, Term.inst.injEq, true_and,
      heq_eq_eq] at e
    simp only [Term.rename, InstanceArgs.rename_eq_of_reflects h as e]
  | .ctor _ _ _ _ as _ ts, e => by
    simp only [Term.substLevels, Term.subst, Term.rename, Term.ctor.injEq, true_and,
      heq_eq_eq] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only [Term.rename, InstanceArgs.rename_eq_of_reflects h as e₁,
      Terms.rename_eq_of_reflects h ts e₂]
  | .recursor _ _ _ _ _ _ _ as t _ Cs us, e => by
    simp only [Term.substLevels, Term.subst, Term.rename, Term.recursor.injEq, true_and,
      heq_eq_eq] at e
    obtain ⟨e₁, e₂, e₃, e₄⟩ := e
    simp only [Term.rename, InstanceArgs.rename_eq_of_reflects h as e₁,
      Term.rename_eq_of_reflects h t e₂, Motives.rename_eq_of_reflects h Cs e₃,
      Branches.rename_eq_of_reflects h us e₄]
  | .obs _ _ _ _ as t _ bs, e => by
    simp only [Term.substLevels, Term.subst, Term.rename, Term.obs.injEq, true_and,
      heq_eq_eq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    simp only [Term.rename, InstanceArgs.rename_eq_of_reflects h as e₁,
      Term.rename_eq_of_reflects h t e₂, Terms.rename_eq_of_reflects h bs e₃]
  | .corec _ _ _ _ _ as ss Ss vs, e => by
    simp only [Term.substLevels, Term.subst, Term.rename, Term.corec.injEq, true_and,
      heq_eq_eq] at e
    obtain ⟨e₁, e₂, e₃, e₄⟩ := e
    simp only [Term.rename, InstanceArgs.rename_eq_of_reflects h as e₁,
      Terms.rename_eq_of_reflects h ss e₂, States.rename_eq_of_reflects h Ss e₃,
      DestructorBranches.rename_eq_of_reflects h vs e₄]
  | .equality _ _ A t u, e => by
    simp only [Term.substLevels, Term.subst, Term.rename, Term.equality.injEq, true_and] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    simp only [Term.rename, Term.rename_eq_of_reflects h A e₁, Term.rename_eq_of_reflects h t e₂,
      Term.rename_eq_of_reflects h u e₃]
  | .refl _ _ A t, e => by
    simp only [Term.substLevels, Term.subst, Term.rename, Term.refl.injEq, true_and] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only [Term.rename, Term.rename_eq_of_reflects h A e₁, Term.rename_eq_of_reflects h t e₂]
  | .transp A t₁ t₂ C _ t u, e => by
    simp only [Term.substLevels, Term.subst, Term.rename, Term.transp.injEq, true_and] at e
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := e
    simp only [Term.rename, Term.rename_eq_of_reflects h A e₁, Term.rename_eq_of_reflects h t₁ e₂,
      Term.rename_eq_of_reflects h t₂ e₃, Term.rename_eq_of_reflects (h.liftN 1) C e₄,
      Term.rename_eq_of_reflects h t e₅, Term.rename_eq_of_reflects h u e₆]
  | .propExt _ A B t u, e => by
    simp only [Term.substLevels, Term.subst, Term.rename, Term.propExt.injEq, true_and] at e
    obtain ⟨e₁, e₂, e₃, e₄⟩ := e
    simp only [Term.rename, Term.rename_eq_of_reflects h A e₁, Term.rename_eq_of_reflects h B e₂,
      Term.rename_eq_of_reflects (h.liftN 1) t e₃, Term.rename_eq_of_reflects (h.liftN 1) u e₄]
  | .proj _ T₁ T₂ t ts, e => by
    simp only [Term.substLevels, Term.subst, Term.rename, Term.proj.injEq, true_and] at e
    obtain ⟨e₁, e₂, e₃, e₄⟩ := e
    simp only [Term.rename, Term.rename_eq_of_reflects h T₁ e₁, Term.rename_eq_of_reflects h T₂ e₂,
      Term.rename_eq_of_reflects h t e₃, Terms.rename_eq_of_reflects h ts e₄]
  | .coind _ _ _ _ as t₁ t₂ nv As t gs, e => by
    simp only [Term.substLevels, Term.subst, Term.rename, Term.coind.injEq, true_and,
      heq_eq_eq] at e
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := e
    simp only [Term.rename, InstanceArgs.rename_eq_of_reflects h as e₁,
      Term.rename_eq_of_reflects h t₁ e₂, Term.rename_eq_of_reflects h t₂ e₃,
      Terms.rename_eq_of_reflects ((h.liftN nv).liftN 2) As e₄, Term.rename_eq_of_reflects h t e₅,
      DestructorBranches.rename_eq_of_reflects h gs e₆]

theorem Args.rename_eq_of_reflects {Ξ Ξ' Ψ Ψ' : Scope} {L : Fin k → Level k'}
    {θ : Subst k' Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ'}
    (h : Subst.Reflects θ α₁ α₂ β₁ β₂) {ps : List Parameter} :
    (ts : Args k Ξ ps) → ((ts.substLevels L).subst θ).rename β₁ =
      ((ts.substLevels L).subst θ).rename β₂ → ts.rename α₁ = ts.rename α₂
  | .nil, _ => rfl
  | .cons t ts, e => by
    simp only [Args.substLevels, Args.subst, Args.rename, Args.cons.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only [Args.rename, Term.rename_eq_of_reflects h t e₁, Args.rename_eq_of_reflects h ts e₂]

theorem InstanceArgs.rename_eq_of_reflects {Ξ Ξ' Ψ Ψ' Δ : Scope} {L : Fin k → Level k'}
    {θ : Subst k' Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ'}
    (h : Subst.Reflects θ α₁ α₂ β₁ β₂) :
    (as : InstanceArgs k Ξ Δ) → ((as.substLevels L).subst θ).rename β₁ =
      ((as.substLevels L).subst θ).rename β₂ → as.rename α₁ = as.rename α₂
  | .nil, _ => rfl
  | .snoc as B, e => by
    simp only [InstanceArgs.substLevels, InstanceArgs.subst, InstanceArgs.rename,
      InstanceArgs.snoc.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only [InstanceArgs.rename, InstanceArgs.rename_eq_of_reflects h as e₁,
      Term.rename_eq_of_reflects (h.liftN _) B e₂]

theorem Terms.rename_eq_of_reflects {Ξ Ξ' Ψ Ψ' : Scope} {L : Fin k → Level k'}
    {θ : Subst k' Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ'}
    (h : Subst.Reflects θ α₁ α₂ β₁ β₂) :
    (ts : Terms k Ξ) → ((ts.substLevels L).subst θ).rename β₁ =
      ((ts.substLevels L).subst θ).rename β₂ → ts.rename α₁ = ts.rename α₂
  | .nil, _ => rfl
  | .cons t ts, e => by
    simp only [Terms.substLevels, Terms.subst, Terms.rename, Terms.cons.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only [Terms.rename, Term.rename_eq_of_reflects h t e₁,
      Terms.rename_eq_of_reflects h ts e₂]

theorem Motives.rename_eq_of_reflects {Ξ Ξ' Ψ Ψ' : Scope} {L : Fin k → Level k'}
    {θ : Subst k' Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ'}
    (h : Subst.Reflects θ α₁ α₂ β₁ β₂) :
    (Cs : Motives k Ξ) → ((Cs.substLevels L).subst θ).rename β₁ =
      ((Cs.substLevels L).subst θ).rename β₂ → Cs.rename α₁ = Cs.rename α₂
  | .nil, _ => rfl
  | .cons n C Cs, e => by
    simp only [Motives.substLevels, Motives.subst, Motives.rename, Motives.cons.injEq, true_and,
      heq_eq_eq] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only [Motives.rename, Term.rename_eq_of_reflects ((h.liftN n).liftN 1) C e₁,
      Motives.rename_eq_of_reflects h Cs e₂]

theorem Branches.rename_eq_of_reflects {Ξ Ξ' Ψ Ψ' : Scope} {L : Fin k → Level k'}
    {θ : Subst k' Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ'}
    (h : Subst.Reflects θ α₁ α₂ β₁ β₂) :
    (us : Branches k Ξ) → ((us.substLevels L).subst θ).rename β₁ =
      ((us.substLevels L).subst θ).rename β₂ → us.rename α₁ = us.rename α₂
  | .nil, _ => rfl
  | .cons v n m _ u us, e => by
    simp only [Branches.substLevels, Branches.subst, Branches.rename, Branches.cons.injEq,
      true_and, heq_eq_eq] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only [Branches.rename, Term.rename_eq_of_reflects (((h.liftN v).liftN n).liftN m) u e₁,
      Branches.rename_eq_of_reflects h us e₂]

theorem Telescope.rename_eq_of_reflects {Ξ Ξ' Ψ Ψ' : Scope} {L : Fin k → Level k'}
    {θ : Subst k' Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ'}
    (h : Subst.Reflects θ α₁ α₂ β₁ β₂) {ps : List Parameter} :
    (Θ : Telescope k Ξ ps) → ((Θ.substLevels L).subst θ).rename β₁ =
      ((Θ.substLevels L).subst θ).rename β₂ → Θ.rename α₁ = Θ.rename α₂
  | .nil, _ => rfl
  | .cons _ _ A Θ, e => by
    simp only [Telescope.substLevels, Telescope.subst, Telescope.rename,
      Telescope.cons.injEq, true_and] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only [Telescope.rename, Term.rename_eq_of_reflects h A e₁,
      Telescope.rename_eq_of_reflects h.lift Θ e₂]

theorem States.rename_eq_of_reflects {Ξ Ξ' Ψ Ψ' : Scope} {L : Fin k → Level k'}
    {θ : Subst k' Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ'}
    (h : Subst.Reflects θ α₁ α₂ β₁ β₂) :
    (Ss : States k Ξ) → ((Ss.substLevels L).subst θ).rename β₁ =
      ((Ss.substLevels L).subst θ).rename β₂ → Ss.rename α₁ = Ss.rename α₂
  | .nil, _ => rfl
  | .cons n S _ Ss, e => by
    simp only [States.substLevels, States.subst, States.rename, States.cons.injEq, true_and,
      heq_eq_eq] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only [States.rename, Telescope.rename_eq_of_reflects (h.liftN n) S e₁,
      States.rename_eq_of_reflects h Ss e₂]

theorem DestructorBranches.rename_eq_of_reflects {Ξ Ξ' Ψ Ψ' : Scope} {L : Fin k → Level k'}
    {θ : Subst k' Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ'}
    (h : Subst.Reflects θ α₁ α₂ β₁ β₂) :
    (gs : DestructorBranches k Ξ) → ((gs.substLevels L).subst θ).rename β₁ =
      ((gs.substLevels L).subst θ).rename β₂ → gs.rename α₁ = gs.rename α₂
  | .nil, _ => rfl
  | .cons n m a v vs, e => by
    simp only [DestructorBranches.substLevels, DestructorBranches.subst,
      DestructorBranches.rename, DestructorBranches.cons.injEq, true_and, heq_eq_eq] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only [DestructorBranches.rename,
      Term.rename_eq_of_reflects (((h.liftN n).liftN m).liftN a) v e₁,
      DestructorBranches.rename_eq_of_reflects h vs e₂]

end

/-! ## Substitutions that Reflect

A substitution that gives each variable its own abstraction reflects the renamings that its target
renamings reflect.
A substitution lifted under new variables reflects two renamings that agree on the variables before
the new ones, when it gives these variables abstractions that instantiate injectively, and when the
new variables, which it keeps, are told apart by the renamings of its target as by those of its
source. -/

theorem Var.weakenN_inj {Γ : Scope} {e : Scope.Entry} :
    (n : Nat) → {x y : Var Γ e} → x.weakenN n = y.weakenN n → x = y
  | 0, _, _, h => h
  | n + 1, _, _, h => Var.succ.inj (Var.weakenN_inj (Γ := .var :: Γ) n h)

theorem Ren.lift_inj {Γ Δ : Scope} {b : Scope.Entry} {α : Ren Γ Δ}
    (h : ∀ {e : Scope.Entry} {x y : Var Δ e}, α x = α y → x = y) :
    ∀ {e : Scope.Entry} {x y : Var (b :: Δ) e}, Ren.lift α x = Ren.lift α y → x = y
  | _, .zero, .zero, _ => rfl
  | _, .succ _, .succ _, e => congrArg Var.succ (h (Var.succ.inj e))
  | _, .zero, .succ _, e => nomatch e
  | _, .succ _, .zero, e => nomatch e

theorem Ren.liftN_inj {Γ Δ : Scope} :
    ∀ (n : Nat) {α : Ren Γ Δ}, (∀ {e : Scope.Entry} {x y : Var Δ e}, α x = α y → x = y) →
      ∀ {e : Scope.Entry} {x y : Var (Δ.extend n) e}, Ren.liftN n α x = Ren.liftN n α y → x = y
  | 0, _, h => h
  | n + 1, _, h => Ren.liftN_inj (Γ := .var :: Γ) (Δ := .var :: Δ) n (Ren.lift_inj h)

theorem Subst.Reflects.eta {Ξ Ψ Ψ' : Scope} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ}
    (h : ∀ {e : Scope.Entry} (x : Var Ξ e), β₁ x = β₂ x → α₁ x = α₂ x) :
    Subst.Reflects (k := k) (fun x => Var.eta x) α₁ α₂ β₁ β₂ := by
  intro n e x us₁ us₂ eq
  rw [Var.eta_rename, Var.eta_rename, Var.eta_instantiate, Var.eta_instantiate] at eq
  simp only [Term.var.injEq, heq_eq_eq, true_and] at eq
  exact ⟨h x (Var.weakenN_inj n eq.1), eq.2⟩

/-- A term renamed by `α₁` and by `α₂` is the same when it is at the levels `L`. -/
theorem Term.rename_eq_of_substLevels {Ξ Ψ : Scope} {L : Fin k → Level k'} {α₁ α₂ : Ren Ψ Ξ}
    (t : Term k Ξ) (h : (t.substLevels L).rename α₁ = (t.substLevels L).rename α₂) :
    t.rename α₁ = t.rename α₂ :=
  Term.rename_eq_of_reflects (θ := fun x => Var.eta x) (Subst.Reflects.eta fun _ h => h) t
    (by rw [Term.subst_id_of (fun _ => rfl)]; exact h)

/-- A telescope renamed by `α₁` and by `α₂` is the same when it is at the levels `L`. -/
theorem Telescope.rename_eq_of_substLevels {Ξ Ψ : Scope} {ps : List Parameter}
    {L : Fin k → Level k'} {α₁ α₂ : Ren Ψ Ξ} (Θ : Telescope k Ξ ps)
    (h : (Θ.substLevels L).rename α₁ = (Θ.substLevels L).rename α₂) :
    Θ.rename α₁ = Θ.rename α₂ :=
  Telescope.rename_eq_of_reflects (θ := fun x => Var.eta x) (Subst.Reflects.eta fun _ h => h) Θ
    (by rw [Telescope.subst_id_of (fun _ => rfl)]; exact h)

/-- The renaming of the empty scope. -/
def Ren.ofEmpty {Γ : Scope} : Ren Γ [] := fun x => nomatch x

theorem Var.extend_cases {Γ : Scope} {e : Scope.Entry} :
    (M : Nat) → (x : Var (Γ.extend M) e) →
      (∃ y : Var Γ e, x = y.weakenN M) ∨
        ∃ x₀ : Var (Scope.extend [] M) e, x = Ren.liftN M Ren.ofEmpty x₀
  | 0, x => .inl ⟨x, rfl⟩
  | M + 1, x => by
    rcases Var.extend_cases (Γ := .var :: Γ) M x with ⟨y, rfl⟩ | ⟨x₀, rfl⟩
    · cases y with
      | zero =>
        refine .inr ⟨Var.weakenN (Γ := [.var]) M .zero, ?_⟩
        exact (Ren.liftN_weakenN (Γ := .var :: Γ) (Δ := [.var]) M (Ren.lift Ren.ofEmpty)
          .zero).symm
      | succ y => exact .inl ⟨y, rfl⟩
    · refine .inr ⟨Ren.liftN M (Ren.ofEmpty (Γ := [.var])) x₀, ?_⟩
      exact (Ren.liftN_comp_of (Ξ := []) M (fun x => nomatch x) x₀).symm

theorem Subst.liftN_ofEmpty {Γ Γ' : Scope} (θ : Subst k Γ' Γ) {e : Scope.Entry} (M : Nat)
    (x₀ : Var (Scope.extend [] M) e) :
    Subst.liftN M θ (Ren.liftN M Ren.ofEmpty x₀) = Var.eta (Ren.liftN M Ren.ofEmpty x₀) :=
  (Subst.liftN_rename_of (Ξ := []) M (θ' := fun x => nomatch x) (fun x => nomatch x) x₀).trans
    (Subst.liftN_eta_of (Δ := []) M (fun x => nomatch x) x₀)

/-- `θ` gives each variable an abstraction that, renamed, instantiates injectively. -/
def Subst.Injective {Ξ Ξ' : Scope} (θ : Subst k Ξ' Ξ) : Prop :=
  ∀ {e : Scope.Entry} (y : Var Ξ e) {Ψ : Scope} (w : Ren Ψ Ξ') (us₁ us₂ : Args k Ψ e.params),
    ((θ y).rename (Ren.liftN _ w)).instantiate us₁ =
        ((θ y).rename (Ren.liftN _ w)).instantiate us₂ → us₁ = us₂

theorem Var.eta_instantiate_inj {Ξ Ψ : Scope} {e : Scope.Entry} (x : Var Ξ e) (w : Ren Ψ Ξ)
    {us₁ us₂ : Args k Ψ e.params}
    (h : ((Var.eta (k := k) x).rename (Ren.liftN _ w)).instantiate us₁ =
      ((Var.eta x).rename (Ren.liftN _ w)).instantiate us₂) : us₁ = us₂ := by
  rw [Var.eta_rename, Var.eta_instantiate, Var.eta_instantiate] at h
  simp only [Term.var.injEq, heq_eq_eq, true_and] at h
  exact h

theorem Subst.Injective.lift {Ξ Ξ' : Scope} {b : Scope.Entry} {θ : Subst k Ξ' Ξ}
    (h : Subst.Injective θ) : Subst.Injective (Subst.lift (e := b) θ) := by
  intro e y Ψ w us₁ us₂ eq
  cases y with
  | zero => exact Var.eta_instantiate_inj .zero w eq
  | succ y =>
    simp only [Subst.lift] at eq
    rw [Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl)] at eq
    exact h y _ us₁ us₂ eq

theorem Subst.Injective.liftN {Ξ Ξ' : Scope} :
    ∀ (m : Nat) {θ : Subst k Ξ' Ξ}, Subst.Injective θ → Subst.Injective (Subst.liftN m θ)
  | 0, _, h => h
  | m + 1, _, h => Subst.Injective.liftN (Ξ := .var :: Ξ) (Ξ' := .var :: Ξ') m h.lift

/-- A variable of the scope `Γ`, weakened past `n` new variables, is none of them. -/
theorem Var.weakenN_ne_liftN_ofEmpty {e : Scope.Entry} :
    ∀ (n : Nat) {Γ : Scope} (y : Var Γ e) (x₀ : Var (Scope.extend [] n) e),
      y.weakenN n ≠ Ren.liftN n Ren.ofEmpty x₀
  | 0, _, _, x₀ => nomatch x₀
  | n + 1, Γ, y, x₀ => by
    rcases Var.extend_cases (Γ := [.var]) n x₀ with ⟨z, rfl⟩ | ⟨x₁, rfl⟩
    · cases z with
      | zero =>
        intro h
        have h' : (Var.succ y : Var (.var :: Γ) _).weakenN n = (Var.zero).weakenN n :=
          h.trans (Ren.liftN_weakenN n (Ren.lift Ren.ofEmpty) .zero)
        cases Var.weakenN_inj n h'
      | succ z => nomatch z
    · intro h
      exact Var.weakenN_ne_liftN_ofEmpty n (Γ := .var :: Γ) y.succ x₁
        (h.trans (Ren.liftN_comp_of (Ξ := []) n (fun x => nomatch x) x₁))

/-- A term renamed by `α₁` and by `α₂` is the same when it is renamed by `β₁` and by `β₂`, which
agree on a variable only where `α₁` and `α₂` do. -/
theorem Term.rename_eq_of_rename_eq {Ξ Ψ Ψ' : Scope} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ}
    (h : ∀ {e : Scope.Entry} (x : Var Ξ e), β₁ x = β₂ x → α₁ x = α₂ x) (t : Term k Ξ)
    (e : t.rename β₁ = t.rename β₂) : t.rename α₁ = t.rename α₂ :=
  Term.rename_eq_of_reflects (L := Level.var) (θ := fun x => Var.eta x) (Subst.Reflects.eta h) t
    (by rw [Term.substLevels_var, Term.subst_id_of (fun _ => rfl)]; exact e)

/-- A substitution lifted under `M` new variables reflects two renamings that agree on the variables
before them, into two renamings that also agree on them, when the abstractions that it gives the
variables before them instantiate injectively and when the renamings of its target tell apart the
new variables only where those of its source do. -/
theorem Subst.Reflects.liftN_of_inj {Γ Γ' Ψ Ψ' : Scope} {θ : Subst k Γ' Γ} (M : Nat)
    {α₁ α₂ : Ren Ψ (Γ.extend M)} {β₁ β₂ : Ren Ψ' (Γ'.extend M)}
    (hθ : Subst.Injective θ)
    (hα : ∀ {e : Scope.Entry} (y : Var Γ e), α₁ (y.weakenN M) = α₂ (y.weakenN M))
    (hβ : ∀ {e : Scope.Entry} (y : Var Γ' e), β₁ (y.weakenN M) = β₂ (y.weakenN M))
    (htop : ∀ {e : Scope.Entry} (x₀ : Var (Scope.extend [] M) e),
      β₁ (Ren.liftN M Ren.ofEmpty x₀) = β₂ (Ren.liftN M Ren.ofEmpty x₀) →
        α₁ (Ren.liftN M Ren.ofEmpty x₀) = α₂ (Ren.liftN M Ren.ofEmpty x₀)) :
    Subst.Reflects (Subst.liftN M θ) α₁ α₂ β₁ β₂ := by
  intro n e x us₁ us₂ eq
  rcases Var.extend_cases M x with ⟨y, rfl⟩ | ⟨x₀, rfl⟩
  · dsimp only at eq
    rw [Subst.liftN_weakenN] at eq
    have c : ∀ β : Ren Ψ' (Γ'.extend M),
        (∀ {a : Scope.Entry} (z : Var Γ' a), β (z.weakenN M) = β₁ (z.weakenN M)) →
        ((θ y).rename (Ren.liftN e.params.length (Ren.weakenN M))).rename
            (Ren.liftN e.params.length fun z => (β z).weakenN n) =
          (θ y).rename (Ren.liftN e.params.length fun z => (β₁ (z.weakenN M)).weakenN n) :=
      fun β hb => Term.rename_rename_of (Ren.liftN_comp_of _ fun z => by
        show (β (z.weakenN M)).weakenN n = _
        rw [hb]) _
    rw [c β₁ (fun _ => rfl), c β₂ (fun z => (hβ z).symm)] at eq
    exact ⟨hα y, hθ y _ us₁ us₂ eq⟩
  · dsimp only at eq
    rw [Subst.liftN_ofEmpty, Var.eta_rename, Var.eta_rename, Var.eta_instantiate,
      Var.eta_instantiate] at eq
    simp only [Term.var.injEq, heq_eq_eq, true_and] at eq
    exact ⟨htop x₀ (Var.weakenN_inj n eq.1), eq.2⟩

end Sic.Core
