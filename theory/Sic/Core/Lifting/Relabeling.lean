module

public import Sic.Core.Lifting.Outline
public import Sic.Core.Substitution.Composition
import Sic.Core.Positivity.Substitution
import Sic.Core.Substitution.Closed

/-!
# Relabeling of the Outlines

This module states that the outline of a type under a renaming, or under a substitution of
variables and of observations, is its outline where the levels of the variables change.
The lifting of a type renames the parts that it keeps, and the observations of the destructors of a
type replace its destructors, so that the outlines of a lifting are read on those of the type.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Relabeling

A relabeling gives a variable, by its level, its new level, or none when an observation replaces
it. -/

mutual

/-- The outline where `g` gives the levels of the variables, and `other` where it gives none. -/
def Outline.relabel (g : Nat → Option Nat) : Outline → Outline
  | .var l ts =>
    match g l with
    | some l' => .var l' (Outline.relabelAll g ts)
    | none => .other
  | .inst D a b c Δ as => .inst D a b c Δ (Outline.relabelAll g as)
  | .other => .other

/-- Each of the outlines relabeled. -/
def Outline.relabelAll (g : Nat → Option Nat) : List Outline → List Outline
  | [] => []
  | o :: os => o.relabel g :: Outline.relabelAll g os

end

mutual

/-- An outline without position in the types of the block has none after a relabeling whose levels
satisfy no `q`. -/
theorem Outline.isPlain_relabel {names : List Name} {q : Nat → Bool} {g : Nat → Option Nat}
    (hg : ∀ l l', g l = some l' → q l' = false) : (o : Outline) →
      o.isPlain names (fun _ => false) = true → (o.relabel g).isPlain names q = true
  | .var l _, _ => by
    rw [Outline.relabel]
    cases h : g l with
    | none => rfl
    | some l' => simp only [Outline.isPlain, hg l l' h, Bool.not_false]
  | .inst _ _ _ _ _ as, h => by
    simp only [Outline.relabel, Outline.isPlain, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, Outline.allPlain_relabel hg as h.2⟩
  | .other, _ => rfl

theorem Outline.allPlain_relabel {names : List Name} {q : Nat → Bool} {g : Nat → Option Nat}
    (hg : ∀ l l', g l = some l' → q l' = false) : (os : List Outline) →
      Outline.allPlain names (fun _ => false) os = true →
        Outline.allPlain names q (Outline.relabelAll g os) = true
  | [], _ => rfl
  | o :: os, h => by
    simp only [Outline.relabelAll, Outline.allPlain, Bool.and_eq_true] at h ⊢
    exact ⟨Outline.isPlain_relabel hg o h.1, Outline.allPlain_relabel hg os h.2⟩

end

/-! ## Substitutions -/

/-- The term is an observation. -/
def Term.IsObservation {Γ : Scope} : Term k Γ → Prop
  | .obs .. => True
  | _ => False

theorem Term.IsObservation.rename {Γ Δ : Scope} (α : Ren Γ Δ) :
    {t : Term k Δ} → t.IsObservation → (t.rename α).IsObservation
  | .obs .., _ => by simp only [Term.rename, Term.IsObservation]

theorem Term.IsObservation.outline {Γ : Scope} :
    {t : Term k Γ} → t.IsObservation → t.outline = .other
  | .obs .., _ => by simp only [Term.outline]

theorem Term.IsObservation.outline_subst₀ {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) :
    {t : Term k Δ} → t.IsObservation → (t.subst₀ σ).outline = .other
  | .obs .., _ => by simp only [Term.subst₀, Term.outline]

/-- The substitution `θ` gives each variable the variable of the level that `g` gives, or an
observation where `g` gives none. -/
structure Subst.Relabels {Γ Δ : Scope} (θ : Subst k Γ Δ) (g : Nat → Option Nat) : Prop where
  /-- A variable becomes the variable of the level that `g` gives, or an observation. -/
  var : ∀ {e : Scope.Entry} (x : Var Δ e),
    (∃ y : Var Γ e, θ x = Var.eta y ∧ g x.level = some y.level) ∨
      (θ x).IsObservation ∧ g x.level = none
  /-- The variables bound after the scope stay bound after its target. -/
  bound : ∀ n, g (Δ.length + n) = some (Γ.length + n)

theorem Subst.Relabels.lift {Γ Δ : Scope} {e₀ : Scope.Entry} {θ : Subst k Γ Δ}
    {g : Nat → Option Nat} (h : θ.Relabels g) : Subst.Relabels (Subst.lift (e := e₀) θ) g where
  var := fun x => by
    cases x with
    | zero => exact .inl ⟨.zero, rfl, h.bound 0⟩
    | succ x =>
      have e' : Subst.lift (e := e₀) θ (.succ x) = (θ x).rename (Ren.liftN _ Ren.weaken) := rfl
      rcases h.var x with ⟨y, hy, hg⟩ | ⟨hθ, hg⟩
      · exact .inl ⟨.succ y, by rw [e', hy, Var.eta_rename]; rfl, hg⟩
      · exact .inr ⟨e' ▸ hθ.rename _, hg⟩
  bound := fun n => by
    have := h.bound (n + 1)
    simp only [List.length_cons]
    rw [show Δ.length + 1 + n = Δ.length + (n + 1) by omega, this]
    congr 1
    omega

theorem Subst.Relabels.liftN {g : Nat → Option Nat} : (n : Nat) → {Γ Δ : Scope} →
    {θ : Subst k Γ Δ} → θ.Relabels g → Subst.Relabels (Subst.liftN n θ) g
  | 0, _, _, _, h => h
  | n + 1, Γ, Δ, _, h => Subst.Relabels.liftN n (Γ := .var :: Γ) (Δ := .var :: Δ) h.lift

mutual

/-- The outline of a type under a substitution is its outline relabeled. -/
theorem Term.outline_subst {g : Nat → Option Nat} :
    {Γ Δ : Scope} → {θ : Subst k Γ Δ} → θ.Relabels g → (A : Term k Δ) →
      (A.subst θ).outline = A.outline.relabel g
  | _, _, θ, h, .var x ts => by
    rw [Term.subst, Term.outline, Outline.relabel]
    rcases h.var x with ⟨y, hy, hg⟩ | ⟨hθ, hg⟩
    · rw [hy, Var.eta_instantiate, hg, Term.outline, Args.outline_subst h ts]
    · rw [hg]
      exact (congrArg Term.outline (Term.instantiate_eq_subst₀ _ _)).trans (hθ.outline_subst₀ _)
  | _, _, _, h, .inst _ _ _ _ as => by
    rw [Term.subst, Term.outline, Term.outline, Outline.relabel, InstanceArgs.outline_subst h as]
  | _, _, _, _, .sort _ | _, _, _, _, .const .. | _, _, _, _, .ctor .. | _, _, _, _, .recursor ..
  | _, _, _, _, .obs .. | _, _, _, _, .corec .. | _, _, _, _, .equality .. | _, _, _, _, .refl ..
  | _, _, _, _, .transp .. | _, _, _, _, .propExt .. | _, _, _, _, .proj ..
  | _, _, _, _, .coind .. => by simp only [Term.subst, Term.outline, Outline.relabel]

theorem Args.outline_subst {g : Nat → Option Nat} :
    {Γ Δ : Scope} → {θ : Subst k Γ Δ} → θ.Relabels g → {ps : List Parameter} →
      (ts : Args k Δ ps) → (ts.subst θ).outline = Outline.relabelAll g ts.outline
  | _, _, _, _, _, .nil => rfl
  | _, _, _, h, _, .cons t ts => by
    rw [Args.subst, Args.outline, Args.outline, Outline.relabelAll, Term.outline_subst h t,
      Args.outline_subst h ts]

theorem InstanceArgs.outline_subst {g : Nat → Option Nat} :
    {Γ Δ Ξ : Scope} → {θ : Subst k Γ Δ} → θ.Relabels g → (as : InstanceArgs k Δ Ξ) →
      (as.subst θ).outline = Outline.relabelAll g as.outline
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, h, .snoc as B => by
    rw [InstanceArgs.subst, InstanceArgs.outline, InstanceArgs.outline, Outline.relabelAll,
      InstanceArgs.outline_subst h as]
    exact congrArg (· :: _) (Term.outline_subst (h.liftN _) B)

end

/-! ## Renamings -/

/-- The renaming `α` gives the variables the levels of `g`. -/
structure Ren.Relabels {Γ Δ : Scope} (α : Ren Γ Δ) (g : Nat → Option Nat) : Prop where
  /-- A variable has the level that `g` gives its own. -/
  var : ∀ {e : Scope.Entry} (x : Var Δ e), g x.level = some (α x).level
  /-- The variables bound after the scope stay bound after its target. -/
  bound : ∀ n, g (Δ.length + n) = some (Γ.length + n)

theorem Ren.Relabels.toSubst {Γ Δ : Scope} {α : Ren Γ Δ} {g : Nat → Option Nat}
    (h : Ren.Relabels α g) : Subst.Relabels (Ren.toSubst (k := k) α) g :=
  ⟨fun x => .inl ⟨α x, rfl, h.var x⟩, h.bound⟩

theorem Ren.Relabels.lift {Γ Δ : Scope} {e₀ : Scope.Entry} {α : Ren Γ Δ} {g : Nat → Option Nat}
    (h : Ren.Relabels α g) : Ren.Relabels (Ren.lift (e := e₀) α) g where
  var := fun x => by
    cases x with
    | zero => exact h.bound 0
    | succ x => exact h.var x
  bound := fun n => by
    have := h.bound (n + 1)
    simp only [List.length_cons]
    rw [show Δ.length + 1 + n = Δ.length + (n + 1) by omega, this]
    congr 1
    omega

theorem Ren.Relabels.liftN {g : Nat → Option Nat} : (n : Nat) → {Γ Δ : Scope} →
    {α : Ren Γ Δ} → Ren.Relabels α g → Ren.Relabels (Ren.liftN n α) g
  | 0, _, _, _, h => h
  | n + 1, Γ, Δ, _, h => Ren.Relabels.liftN n (Γ := .var :: Γ) (Δ := .var :: Δ) h.lift

/-- The levels that `g` gives below `n`, and those from `n` on after a scope of the length `m`. -/
def Outline.shift (n m : Nat) (g : Nat → Option Nat) (l : Nat) : Option Nat :=
  if l < n then g l else some (l - n + m)

theorem Outline.shift_self (n : Nat) : Outline.shift n n some = some := by
  funext l
  unfold Outline.shift
  split
  · rfl
  · congr 1
    omega

theorem Subst.Relabels.identityTop (Δ : Scope) (n : Nat) :
    Subst.Relabels (k := k) (((InstanceArgs.identity (Δ.extend n)).rename
      (Ren.weakenTop n)).toSubst)
      (Outline.shift (Δ.extend n).length (Δ.extend (n + 1)).length some) where
  var := fun x => .inl ⟨Ren.weakenTop n x, InstanceArgs.identity_rename_toSubst _ _, by
    rw [Outline.shift, ite_eq_left x.level_lt, Var.level_weakenTop]⟩
  bound := fun m => by
    rw [Outline.shift, ite_eq_right (by omega)]
    congr 1
    omega

theorem Ren.Relabels.weaken {Γ Δ : Scope} {e₀ : Scope.Entry} {α : Ren Γ Δ} {g : Nat → Option Nat}
    (h : Ren.Relabels α g) : Ren.Relabels (fun {_} x => Var.succ (e' := e₀) (α x))
      (Outline.shift Δ.length (Γ.length + 1) g) where
  var := fun x => by rw [Outline.shift, ite_eq_left x.level_lt]; exact h.var x
  bound := fun n => by
    rw [Outline.shift, ite_eq_right (by omega), List.length_cons]
    congr 1
    omega

theorem Ren.Relabels.weaken_shift {Γ Δ : Scope} {e : Scope.Entry} {β : Ren Γ Δ}
    (h : Ren.Relabels β (Outline.shift Δ.length Γ.length some)) :
    Ren.Relabels (fun {_} x => Var.succ (e' := e) (β x))
      (Outline.shift Δ.length (e :: Γ).length some) := by
  have := h.weaken (e₀ := e)
  have he : Outline.shift Δ.length (Γ.length + 1) (Outline.shift Δ.length Γ.length some) =
      Outline.shift Δ.length (e :: Γ).length some := by
    funext l
    unfold Outline.shift
    split <;> rfl
  rwa [he] at this

theorem Term.outline_rename {Γ Δ : Scope} {α : Ren Γ Δ} {g : Nat → Option Nat}
    (h : Ren.Relabels α g) (A : Term k Δ) : (A.rename α).outline = A.outline.relabel g := by
  rw [Term.rename_eq_subst_of (θ := Ren.toSubst α) fun _ => rfl]
  exact Term.outline_subst h.toSubst A

theorem InstanceArgs.outline_rename {Γ Δ Ξ : Scope} {α : Ren Γ Δ} {g : Nat → Option Nat}
    (h : Ren.Relabels α g) (as : InstanceArgs k Δ Ξ) :
    (as.rename α).outline = Outline.relabelAll g as.outline := by
  rw [InstanceArgs.rename_eq_subst]
  exact InstanceArgs.outline_subst h.toSubst as

theorem Args.outline_rename {Γ Δ : Scope} {α : Ren Γ Δ} {g : Nat → Option Nat}
    (h : Ren.Relabels α g) {ps : List Parameter} : (ts : Args k Δ ps) →
    (ts.rename α).outline = Outline.relabelAll g ts.outline
  | .nil => rfl
  | .cons t ts => by
    rw [Args.rename, Args.outline, Args.outline, Outline.relabelAll, Term.outline_rename h t,
      Args.outline_rename h ts]

/-! ## Observations -/

/-- The levels that `g` gives below `n`, none for `n`, and those after `n` after a scope of the
length `m`. -/
def Outline.drop (n m : Nat) (g : Nat → Option Nat) (l : Nat) : Option Nat :=
  if l < n then g l else if l = n then none else some (l - n - 1 + m)

/-- A substitution followed by an observation in the place of a destructor. -/
theorem Subst.Relabels.snocObs {Γ Δ : Scope} {θ : Subst k Γ Δ} {g : Nat → Option Nat}
    (h : θ.Relabels g) {e : Scope.Entry} {t : Term k (Γ.extend e.params.length)}
    (ht : t.IsObservation) :
    Subst.Relabels (Subst.snoc (e := e) θ t) (Outline.drop Δ.length Γ.length g) where
  var := fun x => by
    cases x with
    | zero => exact .inr ⟨ht, by simp [Outline.drop, Var.level]⟩
    | succ x =>
      have : Outline.drop Δ.length Γ.length g x.level = g x.level := by
        rw [Outline.drop, ite_eq_left x.level_lt]
      show (_ ∨ _ ∧ Outline.drop Δ.length Γ.length g x.level = none)
      rw [this]
      rcases h.var x with ⟨y, hy, hg⟩ | h
      · exact .inl ⟨y, hy, this.trans hg⟩
      · exact .inr h
  bound := fun n => by
    rw [Outline.drop, List.length_cons, ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    omega

end Sic.Core
