module

public import Sic.Core.Substitution
import Sic.Core.Substitution.Composition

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
and `β₂` of its target at each variable, under any number of new variables, where all four
renamings keep the new variables. -/

/-- The abstraction that `θ` gives each variable, renamed by `β₁` and by `β₂`, instantiates
injectively, and to the same term only when `α₁` and `α₂` agree on the variable. -/
def Subst.ReflectsAt {Ξ Ξ' Ψ Ψ' : Scope} (θ : Subst k Ξ' Ξ) (α₁ α₂ : Ren Ψ Ξ)
    (β₁ β₂ : Ren Ψ' Ξ') : Prop :=
  ∀ {e : Scope.Entry} (x : Var Ξ e) (us₁ us₂ : Args k Ψ' e.params),
    ((θ x).rename (Ren.liftN _ β₁)).instantiate us₁ =
        ((θ x).rename (Ren.liftN _ β₂)).instantiate us₂ →
      α₁ x = α₂ x ∧ us₁ = us₂

/-- `θ` reflects the renamings `α₁` and `α₂` into `β₁` and `β₂` under any number of new
variables. -/
def Subst.Reflects {Ξ Ξ' Ψ Ψ' : Scope} (θ : Subst k Ξ' Ξ) (α₁ α₂ : Ren Ψ Ξ)
    (β₁ β₂ : Ren Ψ' Ξ') : Prop :=
  ∀ n, Subst.ReflectsAt (Subst.liftN n θ) (Ren.liftN n α₁) (Ren.liftN n α₂) (Ren.liftN n β₁)
    (Ren.liftN n β₂)

theorem Subst.Reflects.lift {Ξ Ξ' Ψ Ψ' : Scope} {θ : Subst k Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ}
    {β₁ β₂ : Ren Ψ' Ξ'} (h : Subst.Reflects θ α₁ α₂ β₁ β₂) :
    Subst.Reflects (Subst.lift (e := .var) θ) (Ren.lift (e := .var) α₁) (Ren.lift (e := .var) α₂)
      (Ren.lift (e := .var) β₁) (Ren.lift (e := .var) β₂) :=
  fun n => h (n + 1)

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
  | .coind _ _ _ _ as t₁ t₂ As t gs, e => by
    simp only [Term.substLevels, Term.subst, Term.rename, Term.coind.injEq, true_and,
      heq_eq_eq] at e
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := e
    simp only [Term.rename, InstanceArgs.rename_eq_of_reflects h as e₁,
      Term.rename_eq_of_reflects h t₁ e₂, Term.rename_eq_of_reflects h t₂ e₃,
      Terms.rename_eq_of_reflects (h.liftN 2) As e₄, Term.rename_eq_of_reflects h t e₅,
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
  | .cons _ C Cs, e => by
    simp only [Motives.substLevels, Motives.subst, Motives.rename, Motives.cons.injEq, true_and,
      heq_eq_eq] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only [Motives.rename, Term.rename_eq_of_reflects (h.liftN _) C e₁,
      Motives.rename_eq_of_reflects h Cs e₂]

theorem Branches.rename_eq_of_reflects {Ξ Ξ' Ψ Ψ' : Scope} {L : Fin k → Level k'}
    {θ : Subst k' Ξ' Ξ} {α₁ α₂ : Ren Ψ Ξ} {β₁ β₂ : Ren Ψ' Ξ'}
    (h : Subst.Reflects θ α₁ α₂ β₁ β₂) :
    (us : Branches k Ξ) → ((us.substLevels L).subst θ).rename β₁ =
      ((us.substLevels L).subst θ).rename β₂ → us.rename α₁ = us.rename α₂
  | .nil, _ => rfl
  | .cons n m _ u us, e => by
    simp only [Branches.substLevels, Branches.subst, Branches.rename, Branches.cons.injEq,
      true_and, heq_eq_eq] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only [Branches.rename, Term.rename_eq_of_reflects ((h.liftN n).liftN m) u e₁,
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

end Sic.Core
