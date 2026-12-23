module

public import Sic.Core.Nesting
public import Sic.Core.Syntax.LevelEquiv
import Sic.Core.Substitution.Composition
public import Sic.Core.Substitution

/-!
# Declared Types Down to the Positions of a Nesting

This module defines when two types are instances of the same declared types down to the positions of
a nesting of annex 08 of RFC 36, and states that the substitutions of a type, at any two levels, are
such types when they give each variable such types: the positions tell which arguments of an instance
hold a type, and this relation which declared types are above them.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Same Declared Types -/

mutual

/-- `A` and `A'`, of any two scopes, are instances of the same declared types at the same qualities
and grades down to the positions of the nesting `ν`. -/
def Term.SameHeads {β : Type} {k k' : Nat} {Γ Γ' : Scope} : Nest β → Term k Γ → Term k' Γ' → Prop
  | .inst νs, A, A' => ∃ (Δ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k))
      (ls' : List (Level k')) (ps : List Grade) (as : InstanceArgs k Γ Δ)
      (as' : InstanceArgs k' Γ' Δ), A = .inst D qs ls ps as ∧ A' = .inst D qs ls' ps as' ∧
        InstanceArgs.SameHeads νs as as'
  | _, _, _ => True

/-- The arguments `ā` and `ā'` are instances of the same declared types, `Term.SameHeads`, down to
the positions of their nestings `λ̄`, the last one first. -/
def InstanceArgs.SameHeads {β : Type} {k k' : Nat} {Γ Γ' Δ : Scope} :
    List (Nest β) → InstanceArgs k Γ Δ → InstanceArgs k' Γ' Δ → Prop
  | ν :: νs, .snoc as A, .snoc as' A' => Term.SameHeads ν A A' ∧ InstanceArgs.SameHeads νs as as'
  | _, _, _ => True

end

theorem InstanceArgs.SameHeads.toSubst {β : Type} {k k' : Nat} {Γ Γ' : Scope} :
    {Δ : Scope} → {νs : List (Nest β)} → {as : InstanceArgs k Γ Δ} → {as' : InstanceArgs k' Γ' Δ} →
      as.SameHeads νs as' → ∀ (e : Scope.Entry) (x : Var Δ e),
        (as.toSubst x).SameHeads (Nesting.ofArgs νs x) (as'.toSubst x)
  | _, [], _, _, _, _, x => by cases x <;> trivial
  | _, _ :: _, .nil, _, _, _, x => nomatch x
  | _, _ :: _, .snoc _ _, .snoc _ _, h, _, x =>
    match x with
    | .zero => h.1
    | .succ y => InstanceArgs.SameHeads.toSubst h.2 _ y

theorem Term.SameHeads.ofArgs {β : Type} {k k' : Nat} {Γ Γ' Δ : Scope} {νs : List (Nest β)}
    {D : Name} {qs : List Quality} {ls : List (Level k)} {ls' : List (Level k')} {ps : List Grade}
    {as : InstanceArgs k Γ Δ} {as' : InstanceArgs k' Γ' Δ} (h : as.SameHeads νs as') :
    Term.SameHeads (Nest.ofArgs νs) (.inst D qs ls ps as) (.inst D qs ls' ps as') := by
  unfold Nest.ofArgs
  split
  · trivial
  · exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, h⟩

mutual

theorem Term.SameHeads.subst {β : Type} {k k' : Nat} :
    {Γ Γ' Ψ Ψ' : Scope} → {ν : Nest β} → {A : Term k Γ} → {A' : Term k' Γ'} →
      A.SameHeads ν A' → (σ : Subst k Ψ Γ) → (σ' : Subst k' Ψ' Γ') →
        (A.subst σ).SameHeads ν (A'.subst σ')
  | _, _, _, _, .plain, _, _, _, _, _ | _, _, _, _, .direct _, _, _, _, _, _ => trivial
  | _, _, _, _, .inst νs, _, _, ⟨_, _, _, _, _, _, as, as', e, e', h⟩, σ, σ' => by
    subst e e'
    rw [Term.subst, Term.subst]
    exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, InstanceArgs.SameHeads.subst νs as as' h σ σ'⟩

theorem InstanceArgs.SameHeads.subst {β : Type} {k k' : Nat} {Γ Γ' Ψ Ψ' : Scope} :
    {Δ : Scope} → (νs : List (Nest β)) → (as : InstanceArgs k Γ Δ) → (as' : InstanceArgs k' Γ' Δ) →
      as.SameHeads νs as' → (σ : Subst k Ψ Γ) → (σ' : Subst k' Ψ' Γ') →
        (as.subst σ).SameHeads νs (as'.subst σ')
  | _, [], .nil, .nil, _, _, _ | _, _ :: _, .nil, .nil, _, _, _
  | _, [], .snoc _ _, .snoc _ _, _, _, _ => trivial
  | _, _ :: νs, .snoc as _, .snoc as' _, h, σ, σ' =>
    ⟨Term.SameHeads.subst h.1 _ _, InstanceArgs.SameHeads.subst νs as as' h.2 σ σ'⟩

end

theorem Term.SameHeads.subst₀ {β : Type} {k k' : Nat} {Γ Γ' Ψ Ψ' : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads ν A') (σ : Subst₀ k Ψ Γ)
    (σ' : Subst₀ k' Ψ' Γ') : (A.subst₀ σ).SameHeads ν (A'.subst₀ σ') := by
  rw [Term.subst₀_eq_subst, Term.subst₀_eq_subst]
  exact h.subst _ _

theorem Term.SameHeads.rename {β : Type} {k k' : Nat} {Γ Γ' Ψ Ψ' : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads ν A') (α : Ren Ψ Γ) (α' : Ren Ψ' Γ') :
    (A.rename α).SameHeads ν (A'.rename α') := by
  rw [Term.rename_eq_subst, Term.rename_eq_subst]
  exact h.subst _ _

theorem Term.SameHeads.subst_left {β : Type} {k k' : Nat} {Γ Γ' Ψ : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads ν A') (θ : Subst k Ψ Γ) :
    (A.subst θ).SameHeads ν A' := by
  have h' := h.subst θ fun x => Var.eta x
  rwa [Term.subst_id_of (fun _ => rfl) A'] at h'

theorem Term.SameHeads.subst_right {β : Type} {k k' : Nat} {Γ Γ' Ψ : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads ν A') (θ : Subst k' Ψ Γ') :
    A.SameHeads ν (A'.subst θ) := by
  have h' := h.subst (fun x => Var.eta x) θ
  rwa [Term.subst_id_of (fun _ => rfl) A] at h'

theorem Term.SameHeads.rename_right {β : Type} {k k' : Nat} {Γ Γ' Ψ : Scope} {ν : Nest β}
    {A : Term k Γ} {A' : Term k' Γ'} (h : A.SameHeads ν A') (α : Ren Ψ Γ') :
    A.SameHeads ν (A'.rename α) := by
  rw [Term.rename_eq_subst]
  exact h.subst_right _

/-! ### Levels -/

mutual

theorem Term.SameHeads.levelEquiv {β : Type} {k k' : Nat} :
    {Γ Γ' : Scope} → {ν : Nest β} → {A A₁ : Term k Γ} → {C : Term k' Γ'} →
      A.SameHeads ν C → Term.LevelEquiv A A₁ → A₁.SameHeads ν C
  | _, _, .plain, _, _, _, _, _ | _, _, .direct _, _, _, _, _, _ => trivial
  | _, _, .inst νs, _, _, _, ⟨_, _, _, _, _, _, as, as', e, e', h⟩, hA => by
    subst e
    cases hA with
    | inst _ _ _ _ has =>
      exact ⟨_, _, _, _, _, _, _, _, rfl, e', InstanceArgs.SameHeads.levelEquiv νs as as' h has⟩

theorem InstanceArgs.SameHeads.levelEquiv {β : Type} {k k' : Nat} {Γ Γ' : Scope} :
    {Δ : Scope} → (νs : List (Nest β)) → (as : InstanceArgs k Γ Δ) → {as₁ : InstanceArgs k Γ Δ} →
      (cs : InstanceArgs k' Γ' Δ) → as.SameHeads νs cs → InstanceArgs.LevelEquiv as as₁ →
        as₁.SameHeads νs cs
  | _, _, .nil, _, .nil, h, .nil => h
  | _, [], .snoc _ _, _, .snoc _ _, _, .snoc _ _ => trivial
  | _, _ :: νs, .snoc as _, _, .snoc cs _, h, .snoc has hA =>
    ⟨h.1.levelEquiv hA, InstanceArgs.SameHeads.levelEquiv νs as cs h.2 has⟩

end

/-! ### Types Under a Substitution -/

theorem Subst.liftN_sameHeads {β : Type} {k k' : Nat} :
    {Γ Γ' Δ : Scope} → (n : Nat) → (θ : Subst k Γ Δ) → (θ' : Subst k' Γ' Δ) → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads (ν x) (θ' x)) →
      ∀ (e : Scope.Entry) (x : Var (Δ.extend n) e),
        (Subst.liftN n θ x).SameHeads (Nesting.liftN n @ν x) (Subst.liftN n θ' x)
  | _, _, _, 0, _, _, _, h => h
  | Γ, Γ', Δ, n + 1, θ, θ', _, h =>
    Subst.liftN_sameHeads (Γ := .var :: Γ) (Γ' := .var :: Γ') (Δ := .var :: Δ) n (Subst.lift θ)
      (Subst.lift θ') fun _ x =>
      match x with
      | .zero => trivial
      | .succ x => (h _ x).rename _ _

mutual

/-- A type at two substitutions, and at any two levels, has the same declared types down to the
positions of its nesting when each variable has them down to those of its own. -/
theorem Term.sameHeads_subst {β : Type} {k k' l : Nat} (mark : Name → Option β)
    (L : Fin l → Level k) (L' : Fin l → Level k') :
    {Γ Γ' Δ : Scope} → (θ : Subst k Γ Δ) → (θ' : Subst k' Γ' Δ) → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads (ν x) (θ' x)) → (A : Term l Δ) →
        ((A.substLevels L).subst θ).SameHeads (A.nest mark @ν) ((A.substLevels L').subst θ')
  | _, _, _, θ, θ', _, h, .var x ts => by
    rw [Term.substLevels, Term.substLevels, Term.subst, Term.subst, Term.instantiate_eq_subst₀,
      Term.instantiate_eq_subst₀]
    exact (h _ x).subst₀ _ _
  | _, _, _, θ, θ', _, h, .inst D _ _ _ as => by
    rw [Term.substLevels, Term.substLevels, Term.subst, Term.subst]
    unfold Term.nest
    cases mark D with
    | some _ => trivial
    | none => exact .ofArgs (InstanceArgs.sameHeads_subst mark L L' θ θ' h as)
  | _, _, _, _, _, _, _, .sort _ | _, _, _, _, _, _, _, .const .. | _, _, _, _, _, _, _, .ctor ..
  | _, _, _, _, _, _, _, .recursor .. | _, _, _, _, _, _, _, .obs ..
  | _, _, _, _, _, _, _, .corec .. | _, _, _, _, _, _, _, .equality ..
  | _, _, _, _, _, _, _, .refl .. | _, _, _, _, _, _, _, .transp ..
  | _, _, _, _, _, _, _, .propExt .. | _, _, _, _, _, _, _, .coind .. => trivial

/-- Arguments at two substitutions, and at any two levels, have the same declared types down to the
positions of their nestings when each variable has them down to those of its own. -/
theorem InstanceArgs.sameHeads_subst {β : Type} {k k' l : Nat} (mark : Name → Option β)
    (L : Fin l → Level k) (L' : Fin l → Level k') :
    {Γ Γ' Δ Ξ : Scope} → (θ : Subst k Γ Δ) → (θ' : Subst k' Γ' Δ) → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads (ν x) (θ' x)) →
        (as : InstanceArgs l Δ Ξ) → ((as.substLevels L).subst θ).SameHeads (as.nest mark @ν)
          ((as.substLevels L').subst θ')
  | _, _, _, _, _, _, _, _, .nil => trivial
  | _, _, _, _, θ, θ', _, h, .snoc as B =>
    ⟨Term.sameHeads_subst mark L L' _ _ (Subst.liftN_sameHeads _ θ θ' h) B,
      InstanceArgs.sameHeads_subst mark L L' θ θ' h as⟩

end

theorem Destructors.Pos.sameHeads_obsSubst {β : Type} {l k k' : Nat} {Γ Γ' : Scope} {d : Name}
    {p q ς : Grade} {ps' : List Parameter}
    {f : Name → (ps' : List Parameter) → Term k (Γ.extend ps'.length)}
    {f' : Name → (ps' : List Parameter) → Term k' (Γ'.extend ps'.length)} :
    {Δ : Scope} → {ns : List Name} → {ds : Destructors l Δ ns} → {Ξ : Scope} →
      {Θ : Telescope l Ξ ps'} → {B : Term l (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      {θ : Subst k Γ Δ} → {θ' : Subst k' Γ' Δ} → {ν : Nesting β Δ} →
      (∀ (e : Scope.Entry) (x : Var Δ e), (θ x).SameHeads (ν x) (θ' x)) →
      ∀ (e : Scope.Entry) (x : Var Ξ e),
        (hpos.obsSubst f θ x).SameHeads (hpos.nesting @ν x) (hpos.obsSubst f' θ' x)
  | _, _, _, _, _, _, _, .here, _, _, _, h => h
  | _, _, _, _, _, _, _, .there hpos, _, _, _, h => hpos.sameHeads_obsSubst fun _ x =>
    match x with
    | .zero => trivial
    | .succ x => h _ x

end Sic.Core
