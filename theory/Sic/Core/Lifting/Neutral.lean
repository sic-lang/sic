module

public import Sic.Core.Lifting
import Sic.Core.Substitution.Composition
import Sic.Core.Syntax.Signature

/-!
# Neutral Abstractions of the Liftings

This module defines the neutral abstractions, observations or variables of the scope at arguments,
which no instantiation makes an instance of a declared type, and states that they stay neutral under
the renamings.
The destructors of a codata type are lifted at the parameters themselves and at the observations of
the destructors before them, a substitution by neutral abstractions, so that it keeps the nestings
of their results.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-- An abstraction over `n` variables is neutral, so that no instantiation of these variables makes
it an instance of a declared type. -/
inductive Term.Neutral {Γ : Scope} : (n : Nat) → Term k (Γ.extend n) → Prop where
  /-- An observation. -/
  | obs {n : Nat} {Δ : Scope} (D : Name) (qs : List Quality) (ls : List (Level k))
      (ps : List Grade) (as : InstanceArgs k (Γ.extend n) Δ) (t : Term k (Γ.extend n)) (d : Name)
      (bs : Terms k (Γ.extend n)) : Term.Neutral n (.obs D qs ls ps as t d bs)
  /-- A variable of the scope, at arguments. -/
  | var {n : Nat} {e : Scope.Entry} (y : Var Γ e) (us : Args k (Γ.extend n) e.params) :
      Term.Neutral n (.var (y.weakenN n) us)

theorem Term.Neutral.rename {Γ Δ : Scope} {n : Nat} {u : Term k (Δ.extend n)}
    (h : Term.Neutral n u) (α : Ren Γ Δ) : Term.Neutral n (u.rename (Ren.liftN n α)) := by
  cases h with
  | obs => rw [Term.rename]; exact .obs ..
  | var y us => rw [Term.rename, Ren.liftN_weakenN]; exact .var ..

/-- A substitution of the second order is neutral: it gives each variable a neutral abstraction. -/
def Subst.Neutral {Γ Δ : Scope} (θ : Subst k Γ Δ) : Prop :=
  ∀ {e : Scope.Entry} (x : Var Δ e), Term.Neutral e.params.length (θ x)

theorem Subst.Neutral.lift {Γ Δ : Scope} {e : Scope.Entry} {θ : Subst k Γ Δ} (h : Subst.Neutral θ) :
    Subst.Neutral (Subst.lift (e := e) θ) := fun x =>
  match x with
  | .zero => .var ..
  | .succ x => (h x).rename Ren.weaken

theorem Subst.Neutral.liftN {Γ Δ : Scope} :
    (n : Nat) → {θ : Subst k Γ Δ} → Subst.Neutral θ → Subst.Neutral (Subst.liftN n θ)
  | 0, _, h => h
  | n + 1, _, h => Subst.Neutral.liftN n h.lift

theorem Subst.Neutral.snoc {Γ Δ : Scope} {e : Scope.Entry} {θ : Subst k Γ Δ} (h : Subst.Neutral θ)
    {B : Term k (Γ.extend e.params.length)} (hB : Term.Neutral e.params.length B) :
    Subst.Neutral (θ.snoc (e := e) B) := fun x =>
  match x with
  | .zero => hB
  | .succ x => h x

theorem InstanceArgs.identity_rename_neutral {Γ : Scope} :
    {Δ : Scope} → (α : Ren Γ Δ) →
      Subst.Neutral ((InstanceArgs.identity (k := k) Δ).rename α).toSubst
  | _ :: _, α, _, .zero => by
    show Term.Neutral _ ((Var.eta .zero).rename (Ren.liftN _ α))
    rw [Var.eta_rename]
    exact .var ..
  | _ :: Δ, α, _, .succ x => by
    show Term.Neutral _ ((((InstanceArgs.identity Δ).rename Ren.weaken).rename α).toSubst x)
    rw [InstanceArgs.rename_rename_of (α₁ := α) (α₂ := Ren.weaken) (α₃ := fun y => α y.succ)
      (fun _ => rfl)]
    exact InstanceArgs.identity_rename_neutral (fun y => α y.succ) x

end Sic.Core
