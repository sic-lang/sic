module

public import Sic.Core.Substitution

/-!
# Composition of the Substitutions

This module states the composition of the substitutions of annex 09 of RFC 36: the renamings and the
substitutions of both orders compose, and the substitution `B[t̄ / Θ]` commutes with each of them; a
renaming is a substitution of the second order, and so is a substitution of the first order.

ADE compose substitutions of the first order only, in `Definition/Untyped/Properties.agda`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Composition

A renaming or a substitution followed by another one is a single one, their composition, which the
laws below give variable by variable: each law holds for any three substitutions whose composition
agrees on every variable, so that it holds under the new variables of each abstraction, where the
lifts of the three substitutions compose as well.

The laws of the first order come first, as in the formalization of ADE: a renaming after a renaming,
a substitution after a renaming, a renaming after a substitution, then a substitution after a
substitution, which relies on the two before it.
The substitution `B[t̄ / Θ]` of the arguments of a telescope then commutes with each of them.
The laws of the second order rely on it, since a substitution of the second order instantiates the
abstraction that it gives each applied variable.
-/

/-! ### Renamings after Renamings

A renaming after a renaming renames by their composition. -/

theorem Ren.lift_comp_of {Γ Δ Ξ : Scope} {b : Scope.Entry} {α₁ : Ren Γ Δ} {α₂ : Ren Δ Ξ}
    {α₃ : Ren Γ Ξ} (h : ∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) :
    ∀ {a} (x : Var (b :: Ξ) a), Ren.lift α₁ (Ren.lift α₂ x) = Ren.lift α₃ x
  | _, .zero => rfl
  | _, .succ x => congrArg Var.succ (h x)

theorem Ren.liftN_comp_of {Γ Δ Ξ : Scope} :
    ∀ (n : Nat) {α₁ : Ren Γ Δ} {α₂ : Ren Δ Ξ} {α₃ : Ren Γ Ξ},
      (∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) →
      ∀ {a} (x : Var (Ξ.extend n) a), Ren.liftN n α₁ (Ren.liftN n α₂ x) = Ren.liftN n α₃ x
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Ren.liftN_comp_of (Γ := .var :: Γ) (Δ := .var :: Δ) (Ξ := .var :: Ξ) n
      (Ren.lift_comp_of h)

mutual

/-- Renaming by `α₂` then by `α₁` is renaming by their composition `α₃`.

ADE: [`wk-comp`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.rename_rename_of {Γ Δ Ξ : Scope} {α₁ : Ren Γ Δ} {α₂ : Ren Δ Ξ} {α₃ : Ren Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) :
    (t : Term k Ξ) → (t.rename α₂).rename α₁ = t.rename α₃
  | .var x ts => by rw [Term.rename, Term.rename, Term.rename, h x, Args.rename_rename_of h ts]
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by
    rw [Term.rename, Term.rename, Term.rename, InstanceArgs.rename_rename_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.rename, Term.rename, Term.rename, InstanceArgs.rename_rename_of h as,
      Terms.rename_rename_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.rename, Term.rename, Term.rename, InstanceArgs.rename_rename_of h as,
      Term.rename_rename_of h t, Motives.rename_rename_of h Cs, Branches.rename_rename_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.rename, Term.rename, Term.rename, InstanceArgs.rename_rename_of h as,
      Term.rename_rename_of h t, Terms.rename_rename_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.rename, Term.rename, Term.rename, InstanceArgs.rename_rename_of h as,
      Terms.rename_rename_of h ss, States.rename_rename_of h Ss,
      DestructorBranches.rename_rename_of h vs]
  | .equality s l A t u => by
    rw [Term.rename, Term.rename, Term.rename, Term.rename_rename_of h A, Term.rename_rename_of h t,
      Term.rename_rename_of h u]
  | .refl s l A t => by
    rw [Term.rename, Term.rename, Term.rename, Term.rename_rename_of h A, Term.rename_rename_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.rename, Term.rename, Term.rename,
      Term.rename_rename_of h A, Term.rename_rename_of h t₁,
      Term.rename_rename_of h t₂, Term.rename_rename_of (Ren.liftN_comp_of _ h) C,
      Term.rename_rename_of h t, Term.rename_rename_of h u]
  | .propExt l A B t u => by
    rw [Term.rename, Term.rename, Term.rename, Term.rename_rename_of h A, Term.rename_rename_of h B,
      Term.rename_rename_of (Ren.liftN_comp_of _ h) t,
      Term.rename_rename_of (Ren.liftN_comp_of _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.rename, Term.rename, Term.rename, Term.rename_rename_of h T₁,
      Term.rename_rename_of h T₂, Term.rename_rename_of h t, Terms.rename_rename_of h ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.rename, Term.rename, Term.rename, InstanceArgs.rename_rename_of h as,
      Term.rename_rename_of h t₁, Term.rename_rename_of h t₂,
      Terms.rename_rename_of (Ren.liftN_comp_of _ (Ren.liftN_comp_of _ h)) As,
      Term.rename_rename_of h t, DestructorBranches.rename_rename_of h gs]

theorem Args.rename_rename_of {Γ Δ Ξ : Scope} {a : List Parameter} {α₁ : Ren Γ Δ} {α₂ : Ren Δ Ξ}
    {α₃ : Ren Γ Ξ} (h : ∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) :
    (ts : Args k Ξ a) → (ts.rename α₂).rename α₁ = ts.rename α₃
  | .nil => rfl
  | .cons t ts => by
    rw [Args.rename, Args.rename, Args.rename, Term.rename_rename_of h t,
      Args.rename_rename_of h ts]

theorem InstanceArgs.rename_rename_of {Γ Δ Ξ Ψ : Scope} {α₁ : Ren Γ Δ} {α₂ : Ren Δ Ξ}
    {α₃ : Ren Γ Ξ} (h : ∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) :
    (as : InstanceArgs k Ξ Ψ) → (as.rename α₂).rename α₁ = as.rename α₃
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.rename, InstanceArgs.rename, InstanceArgs.rename,
      InstanceArgs.rename_rename_of h as, Term.rename_rename_of (Ren.liftN_comp_of _ h) B]

theorem Terms.rename_rename_of {Γ Δ Ξ : Scope} {α₁ : Ren Γ Δ} {α₂ : Ren Δ Ξ}
    {α₃ : Ren Γ Ξ} (h : ∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) :
    (ts : Terms k Ξ) → (ts.rename α₂).rename α₁ = ts.rename α₃
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.rename, Terms.rename, Terms.rename,
      Terms.rename_rename_of h ts, Term.rename_rename_of h t]

theorem Motives.rename_rename_of {Γ Δ Ξ : Scope} {α₁ : Ren Γ Δ} {α₂ : Ren Δ Ξ}
    {α₃ : Ren Γ Ξ} (h : ∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) :
    (Cs : Motives k Ξ) → (Cs.rename α₂).rename α₁ = Cs.rename α₃
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.rename, Motives.rename, Motives.rename,
      Motives.rename_rename_of h Cs,
        Term.rename_rename_of (Ren.liftN_comp_of _ (Ren.liftN_comp_of _ h)) C]

theorem Branches.rename_rename_of {Γ Δ Ξ : Scope} {α₁ : Ren Γ Δ} {α₂ : Ren Δ Ξ}
    {α₃ : Ren Γ Ξ} (h : ∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) :
    (us : Branches k Ξ) → (us.rename α₂).rename α₁ = us.rename α₃
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.rename, Branches.rename, Branches.rename,
      Branches.rename_rename_of h us,
      Term.rename_rename_of (Ren.liftN_comp_of _ (Ren.liftN_comp_of _ (Ren.liftN_comp_of _ h))) u]

theorem Telescope.rename_rename_of {Γ Δ Ξ : Scope} {ps : List Parameter}
    {α₁ : Ren Γ Δ} {α₂ : Ren Δ Ξ} {α₃ : Ren Γ Ξ} (h : ∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) :
    (Θ : Telescope k Ξ ps) → (Θ.rename α₂).rename α₁ = Θ.rename α₃
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.rename, Telescope.rename, Telescope.rename,
      Telescope.rename_rename_of (Ren.lift_comp_of h) Θ, Term.rename_rename_of h A]

theorem States.rename_rename_of {Γ Δ Ξ : Scope} {α₁ : Ren Γ Δ} {α₂ : Ren Δ Ξ}
    {α₃ : Ren Γ Ξ} (h : ∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) :
    (Ss : States k Ξ) → (Ss.rename α₂).rename α₁ = Ss.rename α₃
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.rename, States.rename, States.rename,
      States.rename_rename_of h Ss, Telescope.rename_rename_of (Ren.liftN_comp_of _ h) S]

theorem DestructorBranches.rename_rename_of {Γ Δ Ξ : Scope} {α₁ : Ren Γ Δ} {α₂ : Ren Δ Ξ}
    {α₃ : Ren Γ Ξ} (h : ∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) :
    (vs : DestructorBranches k Ξ) → (vs.rename α₂).rename α₁ = vs.rename α₃
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.rename, DestructorBranches.rename, DestructorBranches.rename,
      DestructorBranches.rename_rename_of h vs,
      Term.rename_rename_of
        (Ren.liftN_comp_of _ (Ren.liftN_comp_of _ (Ren.liftN_comp_of _ h))) v]

end

theorem Destructors.rename_rename_of : {Γ Δ Ξ : Scope} → {ns : List Name} → {α₁ : Ren Γ Δ} →
    {α₂ : Ren Δ Ξ} → {α₃ : Ren Γ Ξ} → (∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) →
      (ds : Destructors k Ξ ns) → (ds.rename α₂).rename α₁ = ds.rename α₃
  | _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, _, h, .cons p q ς Θ _ B _ ψ ds => by
    rw [Destructors.rename, Destructors.rename, Destructors.rename, Telescope.rename_rename_of h Θ,
      Term.rename_rename_of (Ren.liftN_comp_of _ h) B,
      Destructors.rename_rename_of (Ren.lift_comp_of h) ds]

theorem Val.rename_rename_of {Γ Δ Ξ : Scope} {a : Scope.Entry} {α₁ : Ren Γ Δ} {α₂ : Ren Δ Ξ}
    {α₃ : Ren Γ Ξ} (h : ∀ {a} (x : Var Ξ a), α₁ (α₂ x) = α₃ x) :
    (v : Val k Ξ a) → (v.rename α₂).rename α₁ = v.rename α₃
  | .var x => congrArg Val.var (h x)
  | .term t => congrArg Val.term (Term.rename_rename_of h t)

theorem Val.rename_id_of {Γ : Scope} {a : Scope.Entry} {α : Ren Γ Γ}
    (h : ∀ {a} (x : Var Γ a), α x = x) : (v : Val k Γ a) → v.rename α = v
  | .var x => congrArg Val.var (h x)
  | .term t => congrArg Val.term (Term.rename_id_of h t)

/-! ### Substitutions after Renamings

A substitution of the first order after a renaming substitutes by their composition. -/

theorem Subst₀.lift_rename_of {Γ Δ Ξ : Scope} {b : Scope.Entry} {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), σ (α x) = σ' x) :
    ∀ {a} (x : Var (b :: Ξ) a), Subst₀.lift σ (Ren.lift α x) = Subst₀.lift σ' x
  | _, .zero => rfl
  | _, .succ x => congrArg (Val.rename Ren.weaken) (h x)

theorem Subst₀.liftN_rename_of {Γ Δ Ξ : Scope} :
    ∀ (n : Nat) {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ} {σ' : Subst₀ k Γ Ξ},
      (∀ {a} (x : Var Ξ a), σ (α x) = σ' x) →
      ∀ {a} (x : Var (Ξ.extend n) a), Subst₀.liftN n σ (Ren.liftN n α x) = Subst₀.liftN n σ' x
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Subst₀.liftN_rename_of (Γ := .var :: Γ) (Δ := .var :: Δ) (Ξ := .var :: Ξ) n
      (Subst₀.lift_rename_of h)

mutual

/-- Renaming by `α` then substituting by `σ` is substituting by their composition `σ'`.

ADE: [`subst-wk`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.subst₀_rename_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), σ (α x) = σ' x) :
    (t : Term k Ξ) → (t.rename α).subst₀ σ = t.subst₀ σ'
  | .var x ts => by
    rw [Term.rename, Term.subst₀_var, Term.subst₀_var, h x, Args.subst₀_rename_of h ts]
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by
    rw [Term.rename, Term.subst₀, Term.subst₀, InstanceArgs.subst₀_rename_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.rename, Term.subst₀, Term.subst₀, InstanceArgs.subst₀_rename_of h as,
      Terms.subst₀_rename_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.rename, Term.subst₀, Term.subst₀, InstanceArgs.subst₀_rename_of h as,
      Term.subst₀_rename_of h t, Motives.subst₀_rename_of h Cs, Branches.subst₀_rename_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.rename, Term.subst₀, Term.subst₀, InstanceArgs.subst₀_rename_of h as,
      Term.subst₀_rename_of h t, Terms.subst₀_rename_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.rename, Term.subst₀, Term.subst₀, InstanceArgs.subst₀_rename_of h as,
      Terms.subst₀_rename_of h ss, States.subst₀_rename_of h Ss,
      DestructorBranches.subst₀_rename_of h vs]
  | .equality s l A t u => by
    rw [Term.rename, Term.subst₀, Term.subst₀, Term.subst₀_rename_of h A, Term.subst₀_rename_of h t,
      Term.subst₀_rename_of h u]
  | .refl s l A t => by
    rw [Term.rename, Term.subst₀, Term.subst₀, Term.subst₀_rename_of h A, Term.subst₀_rename_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.rename, Term.subst₀, Term.subst₀,
      Term.subst₀_rename_of h A, Term.subst₀_rename_of h t₁,
      Term.subst₀_rename_of h t₂, Term.subst₀_rename_of (Subst₀.liftN_rename_of _ h) C,
      Term.subst₀_rename_of h t, Term.subst₀_rename_of h u]
  | .propExt l A B t u => by
    rw [Term.rename, Term.subst₀, Term.subst₀, Term.subst₀_rename_of h A, Term.subst₀_rename_of h B,
      Term.subst₀_rename_of (Subst₀.liftN_rename_of _ h) t,
      Term.subst₀_rename_of (Subst₀.liftN_rename_of _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.rename, Term.subst₀, Term.subst₀, Term.subst₀_rename_of h T₁,
      Term.subst₀_rename_of h T₂, Term.subst₀_rename_of h t, Terms.subst₀_rename_of h ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.rename, Term.subst₀, Term.subst₀, InstanceArgs.subst₀_rename_of h as,
      Term.subst₀_rename_of h t₁, Term.subst₀_rename_of h t₂,
      Terms.subst₀_rename_of (Subst₀.liftN_rename_of _ (Subst₀.liftN_rename_of _ h)) As,
      Term.subst₀_rename_of h t, DestructorBranches.subst₀_rename_of h gs]

theorem Args.subst₀_rename_of {Γ Δ Ξ : Scope} {a : List Parameter} {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), σ (α x) = σ' x) :
    (ts : Args k Ξ a) → (ts.rename α).subst₀ σ = ts.subst₀ σ'
  | .nil => rfl
  | .cons t ts => by
    rw [Args.rename, Args.subst₀, Args.subst₀, Term.subst₀_rename_of h t,
      Args.subst₀_rename_of h ts]

theorem InstanceArgs.subst₀_rename_of {Γ Δ Ξ Ψ : Scope} {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), σ (α x) = σ' x) :
    (as : InstanceArgs k Ξ Ψ) → (as.rename α).subst₀ σ = as.subst₀ σ'
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.rename, InstanceArgs.subst₀, InstanceArgs.subst₀,
      InstanceArgs.subst₀_rename_of h as, Term.subst₀_rename_of (Subst₀.liftN_rename_of _ h) B]

theorem Terms.subst₀_rename_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), σ (α x) = σ' x) :
    (ts : Terms k Ξ) → (ts.rename α).subst₀ σ = ts.subst₀ σ'
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.rename, Terms.subst₀, Terms.subst₀,
      Terms.subst₀_rename_of h ts, Term.subst₀_rename_of h t]

theorem Motives.subst₀_rename_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), σ (α x) = σ' x) :
    (Cs : Motives k Ξ) → (Cs.rename α).subst₀ σ = Cs.subst₀ σ'
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.rename, Motives.subst₀, Motives.subst₀,
      Motives.subst₀_rename_of h Cs,
        Term.subst₀_rename_of (Subst₀.liftN_rename_of _ (Subst₀.liftN_rename_of _ h)) C]

theorem Branches.subst₀_rename_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), σ (α x) = σ' x) :
    (us : Branches k Ξ) → (us.rename α).subst₀ σ = us.subst₀ σ'
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.rename, Branches.subst₀, Branches.subst₀,
      Branches.subst₀_rename_of h us,
      Term.subst₀_rename_of
        (Subst₀.liftN_rename_of _ (Subst₀.liftN_rename_of _ (Subst₀.liftN_rename_of _ h))) u]

theorem Telescope.subst₀_rename_of {Γ Δ Ξ : Scope} {ps : List Parameter}
    {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ} {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), σ (α x) = σ' x) :
    (Θ : Telescope k Ξ ps) → (Θ.rename α).subst₀ σ = Θ.subst₀ σ'
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.rename, Telescope.subst₀, Telescope.subst₀,
      Telescope.subst₀_rename_of (Subst₀.lift_rename_of h) Θ, Term.subst₀_rename_of h A]

theorem States.subst₀_rename_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), σ (α x) = σ' x) :
    (Ss : States k Ξ) → (Ss.rename α).subst₀ σ = Ss.subst₀ σ'
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.rename, States.subst₀, States.subst₀,
      States.subst₀_rename_of h Ss, Telescope.subst₀_rename_of (Subst₀.liftN_rename_of _ h) S]

theorem DestructorBranches.subst₀_rename_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), σ (α x) = σ' x) :
    (vs : DestructorBranches k Ξ) → (vs.rename α).subst₀ σ = vs.subst₀ σ'
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.rename, DestructorBranches.subst₀, DestructorBranches.subst₀,
      DestructorBranches.subst₀_rename_of h vs,
      Term.subst₀_rename_of
        (Subst₀.liftN_rename_of _ (Subst₀.liftN_rename_of _ (Subst₀.liftN_rename_of _ h))) v]

end

theorem Val.subst₀_rename_of {Γ Δ Ξ : Scope} {a : Scope.Entry} {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), σ (α x) = σ' x) :
    (v : Val k Ξ a) → (v.rename α).subst₀ σ = v.subst₀ σ'
  | .var x => h x
  | .term t => congrArg Val.term (Term.subst₀_rename_of h t)

/-! ### Renamings after Substitutions

A renaming after a substitution of the first order substitutes by their composition. -/

theorem Subst₀.lift_rename_after_of {Γ Δ Ξ : Scope} {b : Scope.Entry} {σ : Subst₀ k Δ Ξ}
    {α : Ren Γ Δ} {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).rename α = σ' x) :
    ∀ {a} (x : Var (b :: Ξ) a), (Subst₀.lift σ x).rename (Ren.lift α) = Subst₀.lift σ' x
  | _, .zero => rfl
  | _, .succ x => by
    show ((σ x).rename Ren.weaken).rename (Ren.lift α) = (σ' x).rename Ren.weaken
    rw [← h x, Val.rename_rename_of (α₁ := Ren.lift α) (α₂ := Ren.weaken) (fun _ => rfl),
      Val.rename_rename_of (α₁ := Ren.weaken) (α₂ := α) (fun _ => rfl)]
    rfl

theorem Subst₀.liftN_rename_after_of {Γ Δ Ξ : Scope} :
    ∀ (n : Nat) {σ : Subst₀ k Δ Ξ} {α : Ren Γ Δ} {σ' : Subst₀ k Γ Ξ},
      (∀ {a} (x : Var Ξ a), (σ x).rename α = σ' x) →
      ∀ {a} (x : Var (Ξ.extend n) a),
        (Subst₀.liftN n σ x).rename (Ren.liftN n α) = Subst₀.liftN n σ' x
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Subst₀.liftN_rename_after_of (Γ := .var :: Γ) (Δ := .var :: Δ)
      (Ξ := .var :: Ξ) n (Subst₀.lift_rename_after_of h)

mutual

/-- Substituting by `σ` then renaming by `α` is substituting by their composition `σ'`.

ADE: [`wk-subst`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.rename_subst₀_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {α : Ren Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).rename α = σ' x) :
    (t : Term k Ξ) → (t.subst₀ σ).rename α = t.subst₀ σ'
  | .var x ts => by
    rw [Term.subst₀_var, Term.subst₀_var, ← h x, ← Args.rename_subst₀_of h ts]
    cases σ x <;> rfl
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by
    rw [Term.subst₀, Term.rename, Term.subst₀, InstanceArgs.rename_subst₀_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.subst₀, Term.rename, Term.subst₀, InstanceArgs.rename_subst₀_of h as,
      Terms.rename_subst₀_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.subst₀, Term.rename, Term.subst₀, InstanceArgs.rename_subst₀_of h as,
      Term.rename_subst₀_of h t, Motives.rename_subst₀_of h Cs, Branches.rename_subst₀_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.subst₀, Term.rename, Term.subst₀, InstanceArgs.rename_subst₀_of h as,
      Term.rename_subst₀_of h t, Terms.rename_subst₀_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.subst₀, Term.rename, Term.subst₀, InstanceArgs.rename_subst₀_of h as,
      Terms.rename_subst₀_of h ss, States.rename_subst₀_of h Ss,
      DestructorBranches.rename_subst₀_of h vs]
  | .equality s l A t u => by
    rw [Term.subst₀, Term.rename, Term.subst₀, Term.rename_subst₀_of h A, Term.rename_subst₀_of h t,
      Term.rename_subst₀_of h u]
  | .refl s l A t => by
    rw [Term.subst₀, Term.rename, Term.subst₀, Term.rename_subst₀_of h A, Term.rename_subst₀_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.subst₀, Term.rename, Term.subst₀,
      Term.rename_subst₀_of h A, Term.rename_subst₀_of h t₁,
      Term.rename_subst₀_of h t₂, Term.rename_subst₀_of (Subst₀.liftN_rename_after_of _ h) C,
      Term.rename_subst₀_of h t, Term.rename_subst₀_of h u]
  | .propExt l A B t u => by
    rw [Term.subst₀, Term.rename, Term.subst₀, Term.rename_subst₀_of h A, Term.rename_subst₀_of h B,
      Term.rename_subst₀_of (Subst₀.liftN_rename_after_of _ h) t,
      Term.rename_subst₀_of (Subst₀.liftN_rename_after_of _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.subst₀, Term.rename, Term.subst₀, Term.rename_subst₀_of h T₁,
      Term.rename_subst₀_of h T₂, Term.rename_subst₀_of h t, Terms.rename_subst₀_of h ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.subst₀, Term.rename, Term.subst₀, InstanceArgs.rename_subst₀_of h as,
      Term.rename_subst₀_of h t₁, Term.rename_subst₀_of h t₂,
      Terms.rename_subst₀_of (Subst₀.liftN_rename_after_of _ (Subst₀.liftN_rename_after_of _ h)) As,
      Term.rename_subst₀_of h t, DestructorBranches.rename_subst₀_of h gs]

theorem Args.rename_subst₀_of {Γ Δ Ξ : Scope} {a : List Parameter} {σ : Subst₀ k Δ Ξ} {α : Ren Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).rename α = σ' x) :
    (ts : Args k Ξ a) → (ts.subst₀ σ).rename α = ts.subst₀ σ'
  | .nil => rfl
  | .cons t ts => by
    rw [Args.subst₀, Args.rename, Args.subst₀, Term.rename_subst₀_of h t,
      Args.rename_subst₀_of h ts]

theorem InstanceArgs.rename_subst₀_of {Γ Δ Ξ Ψ : Scope} {σ : Subst₀ k Δ Ξ} {α : Ren Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).rename α = σ' x) :
    (as : InstanceArgs k Ξ Ψ) → (as.subst₀ σ).rename α = as.subst₀ σ'
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.subst₀, InstanceArgs.rename, InstanceArgs.subst₀,
      InstanceArgs.rename_subst₀_of h as,
      Term.rename_subst₀_of (Subst₀.liftN_rename_after_of _ h) B]

theorem Terms.rename_subst₀_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {α : Ren Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).rename α = σ' x) :
    (ts : Terms k Ξ) → (ts.subst₀ σ).rename α = ts.subst₀ σ'
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.subst₀, Terms.rename, Terms.subst₀,
      Terms.rename_subst₀_of h ts,
      Term.rename_subst₀_of h t]

theorem Motives.rename_subst₀_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {α : Ren Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).rename α = σ' x) :
    (Cs : Motives k Ξ) → (Cs.subst₀ σ).rename α = Cs.subst₀ σ'
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.subst₀, Motives.rename, Motives.subst₀,
      Motives.rename_subst₀_of h Cs,
      Term.rename_subst₀_of (Subst₀.liftN_rename_after_of _ (Subst₀.liftN_rename_after_of _ h)) C]

theorem Branches.rename_subst₀_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {α : Ren Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).rename α = σ' x) :
    (us : Branches k Ξ) → (us.subst₀ σ).rename α = us.subst₀ σ'
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.subst₀, Branches.rename, Branches.subst₀,
      Branches.rename_subst₀_of h us,
      Term.rename_subst₀_of
        (Subst₀.liftN_rename_after_of _
          (Subst₀.liftN_rename_after_of _ (Subst₀.liftN_rename_after_of _ h))) u]

theorem Telescope.rename_subst₀_of {Γ Δ Ξ : Scope} {ps : List Parameter}
    {σ : Subst₀ k Δ Ξ} {α : Ren Γ Δ} {σ' : Subst₀ k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (σ x).rename α = σ' x) :
    (Θ : Telescope k Ξ ps) → (Θ.subst₀ σ).rename α = Θ.subst₀ σ'
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.subst₀, Telescope.rename, Telescope.subst₀,
      Telescope.rename_subst₀_of (Subst₀.lift_rename_after_of h) Θ,
      Term.rename_subst₀_of h A]

theorem States.rename_subst₀_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {α : Ren Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).rename α = σ' x) :
    (Ss : States k Ξ) → (Ss.subst₀ σ).rename α = Ss.subst₀ σ'
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.subst₀, States.rename, States.subst₀,
      States.rename_subst₀_of h Ss,
      Telescope.rename_subst₀_of (Subst₀.liftN_rename_after_of _ h) S]

theorem DestructorBranches.rename_subst₀_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {α : Ren Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).rename α = σ' x) :
    (vs : DestructorBranches k Ξ) → (vs.subst₀ σ).rename α = vs.subst₀ σ'
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.subst₀, DestructorBranches.rename, DestructorBranches.subst₀,
      DestructorBranches.rename_subst₀_of h vs,
      Term.rename_subst₀_of
        (Subst₀.liftN_rename_after_of _ (Subst₀.liftN_rename_after_of _
          (Subst₀.liftN_rename_after_of _ h))) v]

end

theorem Val.rename_subst₀_of {Γ Δ Ξ : Scope} {a : Scope.Entry} {σ : Subst₀ k Δ Ξ} {α : Ren Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).rename α = σ' x) :
    (v : Val k Ξ a) → (v.subst₀ σ).rename α = v.subst₀ σ'
  | .var x => h x
  | .term t => congrArg Val.term (Term.rename_subst₀_of h t)

theorem Val.rename_weaken_subst₀_lift {Γ Δ : Scope} {a b : Scope.Entry} (σ : Subst₀ k Γ Δ)
    (v : Val k Δ a) :
    (v.rename Ren.weaken).subst₀ (Subst₀.lift (e := b) σ) = (v.subst₀ σ).rename Ren.weaken :=
  (Val.subst₀_rename_of (fun _ => rfl) v).trans (Val.rename_subst₀_of (fun _ => rfl) v).symm

/-! ### Substitutions after Substitutions

A substitution of the first order after another one substitutes by their composition. -/

theorem Subst₀.lift_subst₀_of {Γ Δ Ξ : Scope} {b : Scope.Entry} {σ : Subst₀ k Δ Ξ}
    {τ : Subst₀ k Γ Δ} {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).subst₀ τ = σ' x) :
    ∀ {a} (x : Var (b :: Ξ) a), (Subst₀.lift σ x).subst₀ (Subst₀.lift τ) = Subst₀.lift σ' x
  | _, .zero => rfl
  | _, .succ x => (Val.rename_weaken_subst₀_lift τ (σ x)).trans (congrArg _ (h x))

theorem Subst₀.liftN_subst₀_of {Γ Δ Ξ : Scope} :
    ∀ (n : Nat) {σ : Subst₀ k Δ Ξ} {τ : Subst₀ k Γ Δ} {σ' : Subst₀ k Γ Ξ},
      (∀ {a} (x : Var Ξ a), (σ x).subst₀ τ = σ' x) →
      ∀ {a} (x : Var (Ξ.extend n) a),
        (Subst₀.liftN n σ x).subst₀ (Subst₀.liftN n τ) = Subst₀.liftN n σ' x
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Subst₀.liftN_subst₀_of (Γ := .var :: Γ) (Δ := .var :: Δ) (Ξ := .var :: Ξ) n
      (Subst₀.lift_subst₀_of h)

mutual

/-- Substituting by `σ` then by `τ` is substituting by their composition `σ'`.
RFC: `\mathsf{comp}_\sigma`

ADE: [`substCompEq`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.subst₀_subst₀_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {τ : Subst₀ k Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).subst₀ τ = σ' x) :
    (t : Term k Ξ) → (t.subst₀ σ).subst₀ τ = t.subst₀ σ'
  | .var x ts => by
    rw [Term.subst₀_var, Term.subst₀_var, ← h x, ← Args.subst₀_subst₀_of h ts]
    cases σ x with
    | var y => exact Term.subst₀_var τ y _
    | term t => rfl
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by
    rw [Term.subst₀, Term.subst₀, Term.subst₀, InstanceArgs.subst₀_subst₀_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.subst₀, Term.subst₀, Term.subst₀, InstanceArgs.subst₀_subst₀_of h as,
      Terms.subst₀_subst₀_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.subst₀, Term.subst₀, Term.subst₀, InstanceArgs.subst₀_subst₀_of h as,
      Term.subst₀_subst₀_of h t, Motives.subst₀_subst₀_of h Cs, Branches.subst₀_subst₀_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.subst₀, Term.subst₀, Term.subst₀, InstanceArgs.subst₀_subst₀_of h as,
      Term.subst₀_subst₀_of h t, Terms.subst₀_subst₀_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.subst₀, Term.subst₀, Term.subst₀, InstanceArgs.subst₀_subst₀_of h as,
      Terms.subst₀_subst₀_of h ss, States.subst₀_subst₀_of h Ss,
      DestructorBranches.subst₀_subst₀_of h vs]
  | .equality s l A t u => by
    rw [Term.subst₀, Term.subst₀, Term.subst₀, Term.subst₀_subst₀_of h A, Term.subst₀_subst₀_of h t,
      Term.subst₀_subst₀_of h u]
  | .refl s l A t => by
    rw [Term.subst₀, Term.subst₀, Term.subst₀, Term.subst₀_subst₀_of h A, Term.subst₀_subst₀_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.subst₀, Term.subst₀, Term.subst₀,
      Term.subst₀_subst₀_of h A, Term.subst₀_subst₀_of h t₁,
      Term.subst₀_subst₀_of h t₂, Term.subst₀_subst₀_of (Subst₀.liftN_subst₀_of _ h) C,
      Term.subst₀_subst₀_of h t, Term.subst₀_subst₀_of h u]
  | .propExt l A B t u => by
    rw [Term.subst₀, Term.subst₀, Term.subst₀, Term.subst₀_subst₀_of h A, Term.subst₀_subst₀_of h B,
      Term.subst₀_subst₀_of (Subst₀.liftN_subst₀_of _ h) t,
      Term.subst₀_subst₀_of (Subst₀.liftN_subst₀_of _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.subst₀, Term.subst₀, Term.subst₀, Term.subst₀_subst₀_of h T₁,
      Term.subst₀_subst₀_of h T₂, Term.subst₀_subst₀_of h t, Terms.subst₀_subst₀_of h ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.subst₀, Term.subst₀, Term.subst₀, InstanceArgs.subst₀_subst₀_of h as,
      Term.subst₀_subst₀_of h t₁, Term.subst₀_subst₀_of h t₂,
      Terms.subst₀_subst₀_of (Subst₀.liftN_subst₀_of _ (Subst₀.liftN_subst₀_of _ h)) As,
      Term.subst₀_subst₀_of h t, DestructorBranches.subst₀_subst₀_of h gs]

theorem Args.subst₀_subst₀_of {Γ Δ Ξ : Scope} {a : List Parameter} {σ : Subst₀ k Δ Ξ}
    {τ : Subst₀ k Γ Δ} {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).subst₀ τ = σ' x) :
    (ts : Args k Ξ a) → (ts.subst₀ σ).subst₀ τ = ts.subst₀ σ'
  | .nil => rfl
  | .cons t ts => by
    rw [Args.subst₀, Args.subst₀, Args.subst₀, Term.subst₀_subst₀_of h t,
      Args.subst₀_subst₀_of h ts]

theorem InstanceArgs.subst₀_subst₀_of {Γ Δ Ξ Ψ : Scope} {σ : Subst₀ k Δ Ξ} {τ : Subst₀ k Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).subst₀ τ = σ' x) :
    (as : InstanceArgs k Ξ Ψ) → (as.subst₀ σ).subst₀ τ = as.subst₀ σ'
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.subst₀, InstanceArgs.subst₀, InstanceArgs.subst₀,
      InstanceArgs.subst₀_subst₀_of h as, Term.subst₀_subst₀_of (Subst₀.liftN_subst₀_of _ h) B]

theorem Terms.subst₀_subst₀_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {τ : Subst₀ k Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).subst₀ τ = σ' x) :
    (ts : Terms k Ξ) → (ts.subst₀ σ).subst₀ τ = ts.subst₀ σ'
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.subst₀, Terms.subst₀, Terms.subst₀,
      Terms.subst₀_subst₀_of h ts, Term.subst₀_subst₀_of h t]

theorem Motives.subst₀_subst₀_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {τ : Subst₀ k Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).subst₀ τ = σ' x) :
    (Cs : Motives k Ξ) → (Cs.subst₀ σ).subst₀ τ = Cs.subst₀ σ'
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.subst₀, Motives.subst₀, Motives.subst₀,
      Motives.subst₀_subst₀_of h Cs,
        Term.subst₀_subst₀_of (Subst₀.liftN_subst₀_of _ (Subst₀.liftN_subst₀_of _ h)) C]

theorem Branches.subst₀_subst₀_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {τ : Subst₀ k Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).subst₀ τ = σ' x) :
    (us : Branches k Ξ) → (us.subst₀ σ).subst₀ τ = us.subst₀ σ'
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.subst₀, Branches.subst₀, Branches.subst₀,
      Branches.subst₀_subst₀_of h us,
      Term.subst₀_subst₀_of
        (Subst₀.liftN_subst₀_of _ (Subst₀.liftN_subst₀_of _ (Subst₀.liftN_subst₀_of _ h))) u]

theorem Telescope.subst₀_subst₀_of {Γ Δ Ξ : Scope} {ps : List Parameter}
    {σ : Subst₀ k Δ Ξ} {τ : Subst₀ k Γ Δ} {σ' : Subst₀ k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (σ x).subst₀ τ = σ' x) :
    (Θ : Telescope k Ξ ps) → (Θ.subst₀ σ).subst₀ τ = Θ.subst₀ σ'
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.subst₀, Telescope.subst₀, Telescope.subst₀,
      Telescope.subst₀_subst₀_of (Subst₀.lift_subst₀_of h) Θ, Term.subst₀_subst₀_of h A]

theorem States.subst₀_subst₀_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {τ : Subst₀ k Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).subst₀ τ = σ' x) :
    (Ss : States k Ξ) → (Ss.subst₀ σ).subst₀ τ = Ss.subst₀ σ'
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.subst₀, States.subst₀, States.subst₀,
      States.subst₀_subst₀_of h Ss, Telescope.subst₀_subst₀_of (Subst₀.liftN_subst₀_of _ h) S]

theorem DestructorBranches.subst₀_subst₀_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {τ : Subst₀ k Γ Δ}
    {σ' : Subst₀ k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ x).subst₀ τ = σ' x) :
    (vs : DestructorBranches k Ξ) → (vs.subst₀ σ).subst₀ τ = vs.subst₀ σ'
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.subst₀, DestructorBranches.subst₀, DestructorBranches.subst₀,
      DestructorBranches.subst₀_subst₀_of h vs, Term.subst₀_subst₀_of
        (Subst₀.liftN_subst₀_of _ (Subst₀.liftN_subst₀_of _ (Subst₀.liftN_subst₀_of _ h))) v]

end

/-! ### Weakenings and New Variables

A renaming or a substitution under new variables keeps the old variables and the new ones, and
substitutions that agree on every variable agree on every term. -/

theorem Ren.liftN_weakenN {Γ Δ : Scope} {a : Scope.Entry} :
    ∀ (n : Nat) (α : Ren Γ Δ) (x : Var Δ a), Ren.liftN n α (x.weakenN n) = (α x).weakenN n
  | 0, _, _ => rfl
  | n + 1, α, x => Ren.liftN_weakenN (Γ := .var :: Γ) (Δ := .var :: Δ) n (Ren.lift α) x.succ

theorem Ren.liftN_extendAdd {Γ Δ : Scope} {a : Scope.Entry} (m : Nat) :
    ∀ (n : Nat) (α : Ren Γ Δ) (x : Var (Δ.extend (m + n)) a),
      Ren.liftN m (Ren.liftN n α) (Ren.extendAdd m n x) =
        Ren.extendAdd m n (Ren.liftN (m + n) α x)
  | 0, _, _ => rfl
  | n + 1, α, x => Ren.liftN_extendAdd (Γ := .var :: Γ) (Δ := .var :: Δ) m n (Ren.lift α) x

theorem Subst₀.liftN_weakenN {Γ Δ : Scope} {a : Scope.Entry} :
    ∀ (n : Nat) (σ : Subst₀ k Γ Δ) (x : Var Δ a),
      Subst₀.liftN n σ (x.weakenN n) = (σ x).rename (Ren.weakenN n)
  | 0, σ, x => (Val.rename_id_of (fun _ => rfl) (σ x)).symm
  | n + 1, σ, x => by
    rw [Var.weakenN, Subst₀.liftN, Subst₀.liftN_weakenN (Γ := .var :: Γ) (Δ := .var :: Δ) n]
    exact Val.rename_rename_of (fun _ => rfl) (σ x)

theorem Args.bound_rename {Γ Δ : Scope} :
    ∀ (ps : List Parameter) (α : Ren Γ Δ),
      (Args.bound (k := k) (Γ := Δ) ps).rename (Ren.liftN ps.length α) = Args.bound ps
  | [], _ => rfl
  | _ :: ps, α => by
    show Args.cons
        ((Term.var₀ (Var.weakenN ps.length .zero)).rename (Ren.liftN ps.length (Ren.lift α)))
        ((Args.bound (Γ := .var :: Δ) ps).rename (Ren.liftN ps.length (Ren.lift α))) =
      Args.cons (Term.var₀ (Var.weakenN ps.length .zero)) (Args.bound (Γ := .var :: Γ) ps)
    rw [Args.bound_rename ps (Ren.lift α), Term.rename, Ren.liftN_weakenN]
    rfl

theorem Args.bound_subst₀ {Γ Δ : Scope} :
    ∀ (ps : List Parameter) (σ : Subst₀ k Γ Δ),
      (Args.bound (Γ := Δ) ps).subst₀ (Subst₀.liftN ps.length σ) = Args.bound ps
  | [], _ => rfl
  | _ :: ps, σ => by
    show Args.cons ((Term.var₀ (Var.weakenN ps.length .zero)).subst₀
          (Subst₀.liftN ps.length (Subst₀.lift σ)))
        ((Args.bound (Γ := .var :: Δ) ps).subst₀ (Subst₀.liftN ps.length (Subst₀.lift σ))) =
      Args.cons (Term.var₀ (Var.weakenN ps.length .zero)) (Args.bound (Γ := .var :: Γ) ps)
    rw [Args.bound_subst₀ ps (Subst₀.lift σ), Term.subst₀_var, Subst₀.liftN_weakenN]
    rfl

theorem Val.subst₀_id_of {Γ : Scope} {a : Scope.Entry} {σ : Subst₀ k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), σ x = .var x) : (v : Val k Γ a) → v.subst₀ σ = v
  | .var x => h x
  | .term t => congrArg Val.term (Term.subst₀_id_of h t)

/-- Substitutions of the first order that agree on every variable agree on every term.

ADE: [`substVar-to-subst`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.subst₀_congr {Γ Δ : Scope} {σ σ' : Subst₀ k Γ Δ}
    (h : ∀ {a} (x : Var Δ a), σ x = σ' x) (t : Term k Δ) : t.subst₀ σ = t.subst₀ σ' :=
  by rw [← Term.subst₀_rename_of (α := fun x => x) h t, Term.rename_id]

/-! ### Instantiation

The substitution `B[t̄ / Θ]` is a substitution of the first order, which commutes with the renamings
and the substitutions of the first order. -/

/-- The substitution of the first order that `B[t̄ / Θ]` applies at once: each new variable of the
scope becomes its argument. -/
def Args.toSubst₀ {Γ : Scope} :
    {ps : List Parameter} → Args k Γ ps → Subst₀ k Γ (Γ.extend ps.length)
  | [], .nil => Subst₀.id
  | _ :: ps, .cons t ts => fun x => (Subst₀.liftN ps.length (Subst₀.single t) x).subst₀ ts.toSubst₀

theorem Term.instantiate_eq_subst₀ {Γ : Scope} :
    {ps : List Parameter} → (B : Term k (Γ.extend ps.length)) → (ts : Args k Γ ps) →
      B.instantiate ts = B.subst₀ ts.toSubst₀
  | [], B, .nil => (Term.subst₀_id B).symm
  | _ :: _, B, .cons _ ts =>
    (Term.instantiate_eq_subst₀ _ ts).trans (Term.subst₀_subst₀_of (fun _ => rfl) B)

theorem Args.toSubst₀_weakenN {Γ : Scope} {a : Scope.Entry} :
    {ps : List Parameter} → (ts : Args k Γ ps) → (y : Var Γ a) →
      ts.toSubst₀ (y.weakenN ps.length) = .var y
  | [], .nil, _ => rfl
  | _ :: ps, .cons t ts, y => by
    show (Subst₀.liftN ps.length (Subst₀.single t) (y.succ.weakenN ps.length)).subst₀
        ts.toSubst₀ = _
    rw [Subst₀.liftN_weakenN]
    exact Args.toSubst₀_weakenN ts y

theorem Args.bound_toSubst₀ {Γ : Scope} :
    {ps : List Parameter} → (ts : Args k Γ ps) → (Args.bound ps).subst₀ ts.toSubst₀ = ts
  | [], .nil => rfl
  | _ :: ps, .cons t ts => by
    show Args.cons ((Term.var₀ (Var.weakenN ps.length .zero)).subst₀ (Args.toSubst₀ (.cons t ts)))
        ((Args.bound (Γ := .var :: Γ) ps).subst₀ fun x =>
          (Subst₀.liftN ps.length (Subst₀.single t) x).subst₀ ts.toSubst₀) = _
    rw [← Args.subst₀_subst₀_of (fun _ => rfl), Args.bound_subst₀, Args.bound_toSubst₀ ts]
    erw [Term.subst₀_var]
    show Args.cons ((Val.subst₀ ts.toSubst₀
        (Subst₀.liftN ps.length (Subst₀.single t) (Var.weakenN ps.length .zero))).apply _) ts = _
    rw [Subst₀.liftN_weakenN]
    show Args.cons ((t.rename (Ren.weakenN ps.length)).subst₀ ts.toSubst₀) ts = _
    rw [Term.subst₀_rename_of (α := Ren.weakenN ps.length) (σ' := Subst₀.id)
      (Args.toSubst₀_weakenN ts), Term.subst₀_id]

theorem Var.eta_instantiate {Γ : Scope} {e : Scope.Entry} (x : Var Γ e) (ts : Args k Γ e.params) :
    (Var.eta x).instantiate ts = .var x ts := by
  rw [Term.instantiate_eq_subst₀, Var.eta, Term.subst₀_var, Args.toSubst₀_weakenN,
    Args.bound_toSubst₀]
  rfl

theorem Subst₀.lift_comm_of {Γ Δ Ξ Ψ : Scope} {b : Scope.Entry} {σ₁ : Subst₀ k Δ Ξ}
    {σ₂ : Subst₀ k Γ Δ} {σ₃ : Subst₀ k Ψ Ξ} {σ₄ : Subst₀ k Γ Ψ}
    (h : ∀ {a} (x : Var Ξ a), (σ₁ x).subst₀ σ₂ = (σ₃ x).subst₀ σ₄) :
    ∀ {a} (x : Var (b :: Ξ) a),
      (Subst₀.lift σ₁ x).subst₀ (Subst₀.lift σ₂) = (Subst₀.lift σ₃ x).subst₀ (Subst₀.lift σ₄)
  | _, .zero => rfl
  | _, .succ x => by
    show ((σ₁ x).rename Ren.weaken).subst₀ _ = ((σ₃ x).rename Ren.weaken).subst₀ _
    rw [Val.rename_weaken_subst₀_lift, Val.rename_weaken_subst₀_lift, h x]

theorem Subst₀.liftN_comm_of {Γ Δ Ξ Ψ : Scope} :
    ∀ (n : Nat) {σ₁ : Subst₀ k Δ Ξ} {σ₂ : Subst₀ k Γ Δ} {σ₃ : Subst₀ k Ψ Ξ} {σ₄ : Subst₀ k Γ Ψ},
      (∀ {a} (x : Var Ξ a), (σ₁ x).subst₀ σ₂ = (σ₃ x).subst₀ σ₄) →
      ∀ {a} (x : Var (Ξ.extend n) a),
        (Subst₀.liftN n σ₁ x).subst₀ (Subst₀.liftN n σ₂) =
          (Subst₀.liftN n σ₃ x).subst₀ (Subst₀.liftN n σ₄)
  | 0, _, _, _, _, h => h
  | n + 1, _, _, _, _, h => Subst₀.liftN_comm_of (Γ := .var :: Γ) (Δ := .var :: Δ) (Ξ := .var :: Ξ)
      (Ψ := .var :: Ψ) n (Subst₀.lift_comm_of h)

theorem Term.subst₀_comm_of {Γ Δ Ξ Ψ : Scope} {σ₁ : Subst₀ k Δ Ξ} {σ₂ : Subst₀ k Γ Δ}
    {σ₃ : Subst₀ k Ψ Ξ} {σ₄ : Subst₀ k Γ Ψ}
    (h : ∀ {a} (x : Var Ξ a), (σ₁ x).subst₀ σ₂ = (σ₃ x).subst₀ σ₄) (t : Term k Ξ) :
    (t.subst₀ σ₁).subst₀ σ₂ = (t.subst₀ σ₃).subst₀ σ₄ :=
  (Term.subst₀_subst₀_of (fun _ => rfl) t).trans
    (Term.subst₀_subst₀_of (fun x => (h x).symm) t).symm

theorem Subst₀.single_comm {Γ Δ : Scope} (t : Term k Δ) (σ : Subst₀ k Γ Δ) :
    ∀ {a} (x : Var (.var :: Δ) a),
      (Subst₀.single t x).subst₀ σ = (Subst₀.lift σ x).subst₀ (Subst₀.single (t.subst₀ σ))
  | _, .zero => rfl
  | _, .succ x => by
    show σ x = ((σ x).rename Ren.weaken).subst₀ _
    rw [Val.subst₀_rename_of (σ := Subst₀.single (t.subst₀ σ)) (α := Ren.weaken) (σ' := Subst₀.id)
      (fun _ => rfl), Val.subst₀_id_of (σ := Subst₀.id) (fun _ => rfl)]

/-- `B[t̄ / x̄][σ] = B[σ⇑][t̄[σ] / x̄]`.
RFC: `\mathsf{inst}_\sigma`

ADE: [`singleSubstLift`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.instantiate_subst₀ {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) :
    {ps : List Parameter} → (B : Term k (Δ.extend ps.length)) → (ts : Args k Δ ps) →
      (B.instantiate ts).subst₀ σ = (B.subst₀ (Subst₀.liftN ps.length σ)).instantiate (ts.subst₀ σ)
  | [], _, .nil => rfl
  | _ :: ps, B, .cons t ts => by
    show (Term.instantiate (B.subst₀ (Subst₀.liftN ps.length (Subst₀.single t))) ts).subst₀ σ =
      Term.instantiate ((B.subst₀ (Subst₀.liftN ps.length (Subst₀.lift σ))).subst₀
        (Subst₀.liftN ps.length (Subst₀.single (t.subst₀ σ)))) (ts.subst₀ σ)
    rw [Term.instantiate_subst₀ σ]
    congr 1
    exact Term.subst₀_comm_of (Subst₀.liftN_comm_of ps.length (Subst₀.single_comm t σ)) B

theorem Subst₀.lift_rename_comm_of {Γ Δ Ξ Ψ : Scope} {b : Scope.Entry} {σ₁ : Subst₀ k Δ Ξ}
    {α₁ : Ren Γ Δ} {σ₂ : Subst₀ k Γ Ψ} {α₂ : Ren Ψ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (σ₁ x).rename α₁ = σ₂ (α₂ x)) :
    ∀ {a} (x : Var (b :: Ξ) a),
      (Subst₀.lift σ₁ x).rename (Ren.lift α₁) = Subst₀.lift σ₂ (Ren.lift α₂ x)
  | _, .zero => rfl
  | _, .succ x => by
    show ((σ₁ x).rename Ren.weaken).rename (Ren.lift α₁) = (σ₂ (α₂ x)).rename Ren.weaken
    rw [← h x, Val.rename_rename_of (α₁ := Ren.lift α₁) (α₂ := Ren.weaken) (fun _ => rfl),
      Val.rename_rename_of (α₁ := Ren.weaken) (α₂ := α₁) (fun _ => rfl)]
    rfl

theorem Subst₀.liftN_rename_comm_of {Γ Δ Ξ Ψ : Scope} :
    ∀ (n : Nat) {σ₁ : Subst₀ k Δ Ξ} {α₁ : Ren Γ Δ} {σ₂ : Subst₀ k Γ Ψ} {α₂ : Ren Ψ Ξ},
      (∀ {a} (x : Var Ξ a), (σ₁ x).rename α₁ = σ₂ (α₂ x)) →
      ∀ {a} (x : Var (Ξ.extend n) a),
        (Subst₀.liftN n σ₁ x).rename (Ren.liftN n α₁) = Subst₀.liftN n σ₂ (Ren.liftN n α₂ x)
  | 0, _, _, _, _, h => h
  | n + 1, _, _, _, _, h => Subst₀.liftN_rename_comm_of (Γ := .var :: Γ) (Δ := .var :: Δ)
      (Ξ := .var :: Ξ) (Ψ := .var :: Ψ) n (Subst₀.lift_rename_comm_of h)

/-- `B[t̄ / x̄][α] = B[α⇑][t̄[α] / x̄]`.

ADE: [`wk-β`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.instantiate_rename {Γ Δ : Scope} (α : Ren Γ Δ) :
    {ps : List Parameter} → (B : Term k (Δ.extend ps.length)) → (ts : Args k Δ ps) →
      (B.instantiate ts).rename α = (B.rename (Ren.liftN ps.length α)).instantiate (ts.rename α)
  | [], _, .nil => rfl
  | _ :: ps, B, .cons t ts => by
    show (Term.instantiate (B.subst₀ (Subst₀.liftN ps.length (Subst₀.single t))) ts).rename α =
      Term.instantiate ((B.rename (Ren.liftN ps.length (Ren.lift α))).subst₀
        (Subst₀.liftN ps.length (Subst₀.single (t.rename α)))) (ts.rename α)
    rw [Term.instantiate_rename α]
    congr 1
    exact (Term.rename_subst₀_of (fun _ => rfl) B).trans ((Term.subst₀_congr
      (Subst₀.liftN_rename_comm_of ps.length (σ₂ := Subst₀.single (t.rename α)) (α₂ := Ren.lift α)
        fun x => by cases x <;> rfl) B).trans (Term.subst₀_rename_of (fun _ => rfl) B).symm)

/-! ### Substitutions of the Second Order after Renamings

A substitution of the second order after a renaming substitutes by their composition. -/

theorem Subst.lift_rename_of {Γ Δ Ξ : Scope} {b : Scope.Entry} {θ : Subst k Γ Δ} {α : Ren Δ Ξ}
    {θ' : Subst k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), θ (α x) = θ' x) :
    ∀ {a} (x : Var (b :: Ξ) a), Subst.lift θ (Ren.lift α x) = Subst.lift θ' x
  | _, .zero => rfl
  | _, .succ x => congrArg (fun t => Term.rename (Ren.liftN _ Ren.weaken) t) (h x)

theorem Subst.liftN_rename_of {Γ Δ Ξ : Scope} :
    ∀ (n : Nat) {θ : Subst k Γ Δ} {α : Ren Δ Ξ} {θ' : Subst k Γ Ξ},
      (∀ {a} (x : Var Ξ a), θ (α x) = θ' x) →
      ∀ {a} (x : Var (Ξ.extend n) a), Subst.liftN n θ (Ren.liftN n α x) = Subst.liftN n θ' x
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Subst.liftN_rename_of (Γ := .var :: Γ) (Δ := .var :: Δ) (Ξ := .var :: Ξ) n
      (Subst.lift_rename_of h)

mutual

/-- Renaming by `α` then substituting by `θ` is substituting by their composition `θ'`.

ADE: [`subst-wk`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.subst_rename_of {Γ Δ Ξ : Scope} {θ : Subst k Γ Δ} {α : Ren Δ Ξ}
    {θ' : Subst k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), θ (α x) = θ' x) :
    (t : Term k Ξ) → (t.rename α).subst θ = t.subst θ'
  | .var x ts => by rw [Term.rename, Term.subst, Term.subst, h x, Args.subst_rename_of h ts]
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by
    rw [Term.rename, Term.subst, Term.subst, InstanceArgs.subst_rename_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.rename, Term.subst, Term.subst, InstanceArgs.subst_rename_of h as,
      Terms.subst_rename_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.rename, Term.subst, Term.subst, InstanceArgs.subst_rename_of h as,
      Term.subst_rename_of h t, Motives.subst_rename_of h Cs, Branches.subst_rename_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.rename, Term.subst, Term.subst, InstanceArgs.subst_rename_of h as,
      Term.subst_rename_of h t, Terms.subst_rename_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.rename, Term.subst, Term.subst, InstanceArgs.subst_rename_of h as,
      Terms.subst_rename_of h ss, States.subst_rename_of h Ss,
      DestructorBranches.subst_rename_of h vs]
  | .equality s l A t u => by
    rw [Term.rename, Term.subst, Term.subst, Term.subst_rename_of h A, Term.subst_rename_of h t,
      Term.subst_rename_of h u]
  | .refl s l A t => by
    rw [Term.rename, Term.subst, Term.subst, Term.subst_rename_of h A, Term.subst_rename_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.rename, Term.subst, Term.subst, Term.subst_rename_of h A, Term.subst_rename_of h t₁,
      Term.subst_rename_of h t₂, Term.subst_rename_of (Subst.liftN_rename_of _ h) C,
      Term.subst_rename_of h t, Term.subst_rename_of h u]
  | .propExt l A B t u => by
    rw [Term.rename, Term.subst, Term.subst, Term.subst_rename_of h A, Term.subst_rename_of h B,
      Term.subst_rename_of (Subst.liftN_rename_of _ h) t,
      Term.subst_rename_of (Subst.liftN_rename_of _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.rename, Term.subst, Term.subst, Term.subst_rename_of h T₁, Term.subst_rename_of h T₂,
      Term.subst_rename_of h t, Terms.subst_rename_of h ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.rename, Term.subst, Term.subst, InstanceArgs.subst_rename_of h as,
      Term.subst_rename_of h t₁, Term.subst_rename_of h t₂,
      Terms.subst_rename_of (Subst.liftN_rename_of _ (Subst.liftN_rename_of _ h)) As,
      Term.subst_rename_of h t, DestructorBranches.subst_rename_of h gs]

theorem Args.subst_rename_of {Γ Δ Ξ : Scope} {a : List Parameter} {θ : Subst k Γ Δ} {α : Ren Δ Ξ}
    {θ' : Subst k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), θ (α x) = θ' x) :
    (ts : Args k Ξ a) → (ts.rename α).subst θ = ts.subst θ'
  | .nil => rfl
  | .cons t ts => by
    rw [Args.rename, Args.subst, Args.subst, Term.subst_rename_of h t, Args.subst_rename_of h ts]

theorem InstanceArgs.subst_rename_of {Γ Δ Ξ Ψ : Scope} {θ : Subst k Γ Δ} {α : Ren Δ Ξ}
    {θ' : Subst k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), θ (α x) = θ' x) :
    (as : InstanceArgs k Ξ Ψ) → (as.rename α).subst θ = as.subst θ'
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.rename, InstanceArgs.subst, InstanceArgs.subst,
      InstanceArgs.subst_rename_of h as, Term.subst_rename_of (Subst.liftN_rename_of _ h) B]

theorem Terms.subst_rename_of {Γ Δ Ξ : Scope} {θ : Subst k Γ Δ} {α : Ren Δ Ξ}
    {θ' : Subst k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), θ (α x) = θ' x) :
    (ts : Terms k Ξ) → (ts.rename α).subst θ = ts.subst θ'
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.rename, Terms.subst, Terms.subst,
      Terms.subst_rename_of h ts, Term.subst_rename_of h t]

theorem Motives.subst_rename_of {Γ Δ Ξ : Scope} {θ : Subst k Γ Δ} {α : Ren Δ Ξ}
    {θ' : Subst k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), θ (α x) = θ' x) :
    (Cs : Motives k Ξ) → (Cs.rename α).subst θ = Cs.subst θ'
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.rename, Motives.subst, Motives.subst,
      Motives.subst_rename_of h Cs,
        Term.subst_rename_of (Subst.liftN_rename_of _ (Subst.liftN_rename_of _ h)) C]

theorem Branches.subst_rename_of {Γ Δ Ξ : Scope} {θ : Subst k Γ Δ} {α : Ren Δ Ξ}
    {θ' : Subst k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), θ (α x) = θ' x) :
    (us : Branches k Ξ) → (us.rename α).subst θ = us.subst θ'
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.rename, Branches.subst, Branches.subst,
      Branches.subst_rename_of h us,
      Term.subst_rename_of
        (Subst.liftN_rename_of _ (Subst.liftN_rename_of _ (Subst.liftN_rename_of _ h))) u]

theorem Telescope.subst_rename_of {Γ Δ Ξ : Scope} {ps : List Parameter}
    {θ : Subst k Γ Δ} {α : Ren Δ Ξ} {θ' : Subst k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), θ (α x) = θ' x) :
    (Θ : Telescope k Ξ ps) → (Θ.rename α).subst θ = Θ.subst θ'
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.rename, Telescope.subst, Telescope.subst,
      Telescope.subst_rename_of (Subst.lift_rename_of h) Θ, Term.subst_rename_of h A]

theorem States.subst_rename_of {Γ Δ Ξ : Scope} {θ : Subst k Γ Δ} {α : Ren Δ Ξ}
    {θ' : Subst k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), θ (α x) = θ' x) :
    (Ss : States k Ξ) → (Ss.rename α).subst θ = Ss.subst θ'
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.rename, States.subst, States.subst,
      States.subst_rename_of h Ss, Telescope.subst_rename_of (Subst.liftN_rename_of _ h) S]

theorem DestructorBranches.subst_rename_of {Γ Δ Ξ : Scope} {θ : Subst k Γ Δ} {α : Ren Δ Ξ}
    {θ' : Subst k Γ Ξ} (h : ∀ {a} (x : Var Ξ a), θ (α x) = θ' x) :
    (vs : DestructorBranches k Ξ) → (vs.rename α).subst θ = vs.subst θ'
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.rename, DestructorBranches.subst, DestructorBranches.subst,
      DestructorBranches.subst_rename_of h vs,
      Term.subst_rename_of
        (Subst.liftN_rename_of _ (Subst.liftN_rename_of _ (Subst.liftN_rename_of _ h))) v]

end

/-! ### Renamings after Substitutions of the Second Order

A renaming after a substitution of the second order substitutes by their composition, which renames
each abstraction under its variables. -/

theorem Var.eta_rename {Γ Δ : Scope} {e : Scope.Entry} (α : Ren Γ Δ) (x : Var Δ e) :
    (Var.eta (k := k) x).rename (Ren.liftN e.params.length α) = Var.eta (α x) := by
  rw [Var.eta, Term.rename, Ren.liftN_weakenN, Args.bound_rename]
  rfl

theorem Subst.lift_rename_after_of {Γ Δ Ξ : Scope} {b : Scope.Entry} {θ : Subst k Δ Ξ}
    {α : Ren Γ Δ} {θ' : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ x).rename (Ren.liftN a.params.length α) = θ' x) :
    ∀ {a} (x : Var (b :: Ξ) a),
      (Subst.lift θ x).rename (Ren.liftN a.params.length (Ren.lift α)) = Subst.lift θ' x
  | _, .zero => Var.eta_rename _ _
  | a, .succ x => by
    show ((θ x).rename (Ren.liftN a.params.length Ren.weaken)).rename
        (Ren.liftN a.params.length (Ren.lift α)) =
      (θ' x).rename (Ren.liftN a.params.length Ren.weaken)
    rw [← h x, Term.rename_rename_of (Ren.liftN_comp_of _ (α₁ := Ren.lift α) (α₂ := Ren.weaken)
        (α₃ := fun y => (α y).succ) fun _ => rfl),
      Term.rename_rename_of (Ren.liftN_comp_of _ (α₁ := Ren.weaken) (α₂ := α)
        (α₃ := fun y => (α y).succ) fun _ => rfl)]

theorem Subst.liftN_rename_after_of {Γ Δ Ξ : Scope} :
    ∀ (n : Nat) {θ : Subst k Δ Ξ} {α : Ren Γ Δ} {θ' : Subst k Γ Ξ},
      (∀ {a} (x : Var Ξ a), (θ x).rename (Ren.liftN a.params.length α) = θ' x) →
      ∀ {a} (x : Var (Ξ.extend n) a),
        (Subst.liftN n θ x).rename (Ren.liftN a.params.length (Ren.liftN n α)) = Subst.liftN n θ' x
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Subst.liftN_rename_after_of (Γ := .var :: Γ) (Δ := .var :: Δ)
      (Ξ := .var :: Ξ) n (Subst.lift_rename_after_of h)

mutual

/-- Substituting by `θ` then renaming by `α` is substituting by their composition `θ'`, which
renames each abstraction under its variables.

ADE: [`wk-subst`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.rename_subst_of {Γ Δ Ξ : Scope} {θ : Subst k Δ Ξ} {α : Ren Γ Δ}
    {θ' : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ x).rename (Ren.liftN a.params.length α) = θ' x) :
    (t : Term k Ξ) → (t.subst θ).rename α = t.subst θ'
  | .var x ts => by
    rw [Term.subst, Term.subst, Term.instantiate_rename, h x, Args.rename_subst_of h ts]
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by
    rw [Term.subst, Term.rename, Term.subst, InstanceArgs.rename_subst_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.subst, Term.rename, Term.subst, InstanceArgs.rename_subst_of h as,
      Terms.rename_subst_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.subst, Term.rename, Term.subst, InstanceArgs.rename_subst_of h as,
      Term.rename_subst_of h t, Motives.rename_subst_of h Cs, Branches.rename_subst_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.subst, Term.rename, Term.subst, InstanceArgs.rename_subst_of h as,
      Term.rename_subst_of h t, Terms.rename_subst_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.subst, Term.rename, Term.subst, InstanceArgs.rename_subst_of h as,
      Terms.rename_subst_of h ss, States.rename_subst_of h Ss,
      DestructorBranches.rename_subst_of h vs]
  | .equality s l A t u => by
    rw [Term.subst, Term.rename, Term.subst, Term.rename_subst_of h A, Term.rename_subst_of h t,
      Term.rename_subst_of h u]
  | .refl s l A t => by
    rw [Term.subst, Term.rename, Term.subst, Term.rename_subst_of h A, Term.rename_subst_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.subst, Term.rename, Term.subst, Term.rename_subst_of h A, Term.rename_subst_of h t₁,
      Term.rename_subst_of h t₂, Term.rename_subst_of (Subst.liftN_rename_after_of _ h) C,
      Term.rename_subst_of h t, Term.rename_subst_of h u]
  | .propExt l A B t u => by
    rw [Term.subst, Term.rename, Term.subst, Term.rename_subst_of h A, Term.rename_subst_of h B,
      Term.rename_subst_of (Subst.liftN_rename_after_of _ h) t,
      Term.rename_subst_of (Subst.liftN_rename_after_of _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.subst, Term.rename, Term.subst, Term.rename_subst_of h T₁, Term.rename_subst_of h T₂,
      Term.rename_subst_of h t, Terms.rename_subst_of h ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.subst, Term.rename, Term.subst, InstanceArgs.rename_subst_of h as,
      Term.rename_subst_of h t₁, Term.rename_subst_of h t₂,
      Terms.rename_subst_of (Subst.liftN_rename_after_of _ (Subst.liftN_rename_after_of _ h)) As,
      Term.rename_subst_of h t, DestructorBranches.rename_subst_of h gs]

theorem Args.rename_subst_of {Γ Δ Ξ : Scope} {a : List Parameter} {θ : Subst k Δ Ξ} {α : Ren Γ Δ}
    {θ' : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ x).rename (Ren.liftN a.params.length α) = θ' x) :
    (ts : Args k Ξ a) → (ts.subst θ).rename α = ts.subst θ'
  | .nil => rfl
  | .cons t ts => by
    rw [Args.subst, Args.rename, Args.subst, Term.rename_subst_of h t, Args.rename_subst_of h ts]

theorem InstanceArgs.rename_subst_of {Γ Δ Ξ Ψ : Scope} {θ : Subst k Δ Ξ} {α : Ren Γ Δ}
    {θ' : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ x).rename (Ren.liftN a.params.length α) = θ' x) :
    (as : InstanceArgs k Ξ Ψ) → (as.subst θ).rename α = as.subst θ'
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.subst, InstanceArgs.rename, InstanceArgs.subst,
      InstanceArgs.rename_subst_of h as, Term.rename_subst_of (Subst.liftN_rename_after_of _ h) B]

theorem Terms.rename_subst_of {Γ Δ Ξ : Scope} {θ : Subst k Δ Ξ} {α : Ren Γ Δ}
    {θ' : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ x).rename (Ren.liftN a.params.length α) = θ' x) :
    (ts : Terms k Ξ) → (ts.subst θ).rename α = ts.subst θ'
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.subst, Terms.rename, Terms.subst,
      Terms.rename_subst_of h ts, Term.rename_subst_of h t]

theorem Motives.rename_subst_of {Γ Δ Ξ : Scope} {θ : Subst k Δ Ξ} {α : Ren Γ Δ}
    {θ' : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ x).rename (Ren.liftN a.params.length α) = θ' x) :
    (Cs : Motives k Ξ) → (Cs.subst θ).rename α = Cs.subst θ'
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.subst, Motives.rename, Motives.subst,
      Motives.rename_subst_of h Cs,
        Term.rename_subst_of (Subst.liftN_rename_after_of _ (Subst.liftN_rename_after_of _ h)) C]

theorem Branches.rename_subst_of {Γ Δ Ξ : Scope} {θ : Subst k Δ Ξ} {α : Ren Γ Δ}
    {θ' : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ x).rename (Ren.liftN a.params.length α) = θ' x) :
    (us : Branches k Ξ) → (us.subst θ).rename α = us.subst θ'
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.subst, Branches.rename, Branches.subst,
      Branches.rename_subst_of h us,
      Term.rename_subst_of
        (Subst.liftN_rename_after_of _
          (Subst.liftN_rename_after_of _ (Subst.liftN_rename_after_of _ h))) u]

theorem Telescope.rename_subst_of {Γ Δ Ξ : Scope} {ps : List Parameter}
    {θ : Subst k Δ Ξ} {α : Ren Γ Δ} {θ' : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ x).rename (Ren.liftN a.params.length α) = θ' x) :
    (Θ : Telescope k Ξ ps) → (Θ.subst θ).rename α = Θ.subst θ'
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.subst, Telescope.rename, Telescope.subst,
      Telescope.rename_subst_of (Subst.lift_rename_after_of h) Θ, Term.rename_subst_of h A]

theorem States.rename_subst_of {Γ Δ Ξ : Scope} {θ : Subst k Δ Ξ} {α : Ren Γ Δ}
    {θ' : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ x).rename (Ren.liftN a.params.length α) = θ' x) :
    (Ss : States k Ξ) → (Ss.subst θ).rename α = Ss.subst θ'
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.subst, States.rename, States.subst,
      States.rename_subst_of h Ss, Telescope.rename_subst_of (Subst.liftN_rename_after_of _ h) S]

theorem DestructorBranches.rename_subst_of {Γ Δ Ξ : Scope} {θ : Subst k Δ Ξ} {α : Ren Γ Δ}
    {θ' : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ x).rename (Ren.liftN a.params.length α) = θ' x) :
    (vs : DestructorBranches k Ξ) → (vs.subst θ).rename α = vs.subst θ'
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.subst, DestructorBranches.rename, DestructorBranches.subst,
      DestructorBranches.rename_subst_of h vs,
      Term.rename_subst_of
        (Subst.liftN_rename_after_of _ (Subst.liftN_rename_after_of _
          (Subst.liftN_rename_after_of _ h))) v]

end

/-! ### Substitutions of the Second Order after Substitutions of the First Order

A substitution of the second order after one of the first order is one of the first order after one
of the second order, when the four swap. -/

/-- Substituting by `σ` then by `θ₁` is substituting by `θ₂` then by `σ'`, variable by variable. -/
def Subst₀.Swaps {Γ Δ Ξ Ψ : Scope} (σ : Subst₀ k Δ Ξ) (θ₁ : Subst k Γ Δ) (θ₂ : Subst k Ψ Ξ)
    (σ' : Subst₀ k Γ Ψ) : Prop :=
  (∀ {a} (x : Var Ξ a) (y : Var Δ a), σ x = .var y →
    (θ₂ x).subst₀ (Subst₀.liftN a.params.length σ') = θ₁ y) ∧
  ∀ (x : Var Ξ .var) (u : Term k Δ), σ x = .term u → (θ₂ x).subst₀ σ' = u.subst θ₁

theorem Var.eta_subst₀_of {Γ Δ : Scope} {e : Scope.Entry} {σ : Subst₀ k Γ Δ} {x : Var Δ e}
    {y : Var Γ e} (h : σ x = .var y) :
    (Var.eta (k := k) x).subst₀ (Subst₀.liftN e.params.length σ) = Var.eta y := by
  rw [Var.eta, Term.subst₀_var, Subst₀.liftN_weakenN, h, Args.bound_subst₀]
  rfl

theorem Term.rename_weaken_subst₀_lift {Γ Δ : Scope} {b : Scope.Entry} (σ : Subst₀ k Γ Δ)
    (t : Term k Δ) :
    (t.rename Ren.weaken).subst₀ (Subst₀.lift (e := b) σ) = (t.subst₀ σ).rename Ren.weaken :=
  (Term.subst₀_rename_of (fun _ => rfl) t).trans (Term.rename_subst₀_of (fun _ => rfl) t).symm

theorem Subst₀.Swaps.lift {Γ Δ Ξ Ψ : Scope} {b : Scope.Entry} {σ : Subst₀ k Δ Ξ}
    {θ₁ : Subst k Γ Δ} {θ₂ : Subst k Ψ Ξ} {σ' : Subst₀ k Γ Ψ} (h : Subst₀.Swaps σ θ₁ θ₂ σ') :
    Subst₀.Swaps (Subst₀.lift (e := b) σ) (Subst.lift θ₁) (Subst.lift θ₂) (Subst₀.lift σ') := by
  refine ⟨fun x y e => ?_, fun x u e => ?_⟩
  · cases x with
    | zero =>
      cases e
      exact Var.eta_subst₀_of rfl
    | succ x =>
      change (σ x).rename Ren.weaken = _ at e
      generalize e₀ : σ x = v at e
      cases v with
      | term => cases e
      | var y' =>
        cases e
        show ((θ₂ x).rename (Ren.liftN _ Ren.weaken)).subst₀ _ =
          (θ₁ y').rename (Ren.liftN _ Ren.weaken)
        refine Eq.trans ?_ (congrArg (Term.rename (Ren.liftN _ Ren.weaken)) (h.1 x y' e₀))
        exact (Term.subst₀_rename_of (fun _ => rfl) _).trans ((Term.subst₀_congr
          (fun z => (Subst₀.liftN_rename_comm_of _ (fun _ => rfl) z).symm) _).trans
          (Term.rename_subst₀_of (fun _ => rfl) _).symm)
  · cases x with
    | zero => cases e
    | succ x =>
      change (σ x).rename Ren.weaken = _ at e
      generalize e₀ : σ x = v at e
      cases v with
      | var => cases e
      | term u' =>
        cases e
        show ((θ₂ x).rename Ren.weaken).subst₀ (Subst₀.lift σ') = (u'.rename Ren.weaken).subst _
        exact (Term.rename_weaken_subst₀_lift σ' (θ₂ x)).trans
          ((congrArg (Term.rename Ren.weaken) (h.2 x u' e₀)).trans
            ((Term.rename_subst_of (fun _ => rfl) u').trans
              (Term.subst_rename_of (θ := Subst.lift (e := b) θ₁) (α := Ren.weaken)
                (θ' := fun x => (θ₁ x).rename (Ren.liftN _ Ren.weaken)) (fun _ => rfl) u').symm))

theorem Subst₀.Swaps.liftN {Γ Δ Ξ Ψ : Scope} :
    ∀ (n : Nat) {σ : Subst₀ k Δ Ξ} {θ₁ : Subst k Γ Δ} {θ₂ : Subst k Ψ Ξ} {σ' : Subst₀ k Γ Ψ},
      Subst₀.Swaps σ θ₁ θ₂ σ' →
      Subst₀.Swaps (Subst₀.liftN n σ) (Subst.liftN n θ₁) (Subst.liftN n θ₂) (Subst₀.liftN n σ')
  | 0, _, _, _, _, h => h
  | n + 1, _, _, _, _, h => Subst₀.Swaps.liftN (Γ := .var :: Γ) (Δ := .var :: Δ) (Ξ := .var :: Ξ)
      (Ψ := .var :: Ψ) n h.lift

mutual

theorem Term.subst_subst₀_of {Γ Δ Ξ Ψ : Scope} {σ : Subst₀ k Δ Ξ} {θ₁ : Subst k Γ Δ}
    {θ₂ : Subst k Ψ Ξ} {σ' : Subst₀ k Γ Ψ} (h : Subst₀.Swaps σ θ₁ θ₂ σ') :
    (t : Term k Ξ) → (t.subst₀ σ).subst θ₁ = (t.subst θ₂).subst₀ σ'
  | .var x ts => by
    rw [Term.subst₀_var, Term.subst, Term.instantiate_subst₀, ← Args.subst_subst₀_of h ts]
    generalize e : σ x = v
    cases v with
    | var y => rw [h.1 x y e]; rfl
    | term u => cases ts; exact (h.2 x u e).symm
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by
    rw [Term.subst₀, Term.subst, Term.subst, Term.subst₀, InstanceArgs.subst_subst₀_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.subst₀, Term.subst, Term.subst, Term.subst₀, InstanceArgs.subst_subst₀_of h as,
      Terms.subst_subst₀_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.subst₀, Term.subst, Term.subst, Term.subst₀, InstanceArgs.subst_subst₀_of h as,
      Term.subst_subst₀_of h t, Motives.subst_subst₀_of h Cs, Branches.subst_subst₀_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.subst₀, Term.subst, Term.subst, Term.subst₀, InstanceArgs.subst_subst₀_of h as,
      Term.subst_subst₀_of h t, Terms.subst_subst₀_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.subst₀, Term.subst, Term.subst, Term.subst₀, InstanceArgs.subst_subst₀_of h as,
      Terms.subst_subst₀_of h ss, States.subst_subst₀_of h Ss,
      DestructorBranches.subst_subst₀_of h vs]
  | .equality s l A t u => by
    rw [Term.subst₀, Term.subst, Term.subst, Term.subst₀, Term.subst_subst₀_of h A,
      Term.subst_subst₀_of h t, Term.subst_subst₀_of h u]
  | .refl s l A t => by
    rw [Term.subst₀, Term.subst, Term.subst, Term.subst₀, Term.subst_subst₀_of h A,
      Term.subst_subst₀_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.subst₀, Term.subst, Term.subst, Term.subst₀, Term.subst_subst₀_of h A,
      Term.subst_subst₀_of h t₁, Term.subst_subst₀_of h t₂,
      Term.subst_subst₀_of (Subst₀.Swaps.liftN _ h) C, Term.subst_subst₀_of h t,
      Term.subst_subst₀_of h u]
  | .propExt l A B t u => by
    rw [Term.subst₀, Term.subst, Term.subst, Term.subst₀, Term.subst_subst₀_of h A,
      Term.subst_subst₀_of h B, Term.subst_subst₀_of (Subst₀.Swaps.liftN _ h) t,
      Term.subst_subst₀_of (Subst₀.Swaps.liftN _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.subst₀, Term.subst, Term.subst, Term.subst₀, Term.subst_subst₀_of h T₁,
      Term.subst_subst₀_of h T₂, Term.subst_subst₀_of h t, Terms.subst_subst₀_of h ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.subst₀, Term.subst, Term.subst, Term.subst₀, InstanceArgs.subst_subst₀_of h as,
      Term.subst_subst₀_of h t₁, Term.subst_subst₀_of h t₂,
      Terms.subst_subst₀_of (Subst₀.Swaps.liftN _ (Subst₀.Swaps.liftN _ h)) As,
      Term.subst_subst₀_of h t, DestructorBranches.subst_subst₀_of h gs]

theorem Args.subst_subst₀_of {Γ Δ Ξ Ψ : Scope} {a : List Parameter} {σ : Subst₀ k Δ Ξ}
    {θ₁ : Subst k Γ Δ} {θ₂ : Subst k Ψ Ξ} {σ' : Subst₀ k Γ Ψ} (h : Subst₀.Swaps σ θ₁ θ₂ σ') :
    (ts : Args k Ξ a) → (ts.subst₀ σ).subst θ₁ = (ts.subst θ₂).subst₀ σ'
  | .nil => rfl
  | .cons t ts => by
    rw [Args.subst₀, Args.subst, Args.subst, Args.subst₀, Term.subst_subst₀_of h t,
      Args.subst_subst₀_of h ts]

theorem InstanceArgs.subst_subst₀_of {Γ Δ Ξ Ψ Φ : Scope} {σ : Subst₀ k Δ Ξ}
    {θ₁ : Subst k Γ Δ} {θ₂ : Subst k Ψ Ξ} {σ' : Subst₀ k Γ Ψ} (h : Subst₀.Swaps σ θ₁ θ₂ σ') :
    (as : InstanceArgs k Ξ Φ) → (as.subst₀ σ).subst θ₁ = (as.subst θ₂).subst₀ σ'
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.subst₀, InstanceArgs.subst, InstanceArgs.subst, InstanceArgs.subst₀,
      InstanceArgs.subst_subst₀_of h as, Term.subst_subst₀_of (Subst₀.Swaps.liftN _ h) B]

theorem Terms.subst_subst₀_of {Γ Δ Ξ Ψ : Scope} {σ : Subst₀ k Δ Ξ}
    {θ₁ : Subst k Γ Δ} {θ₂ : Subst k Ψ Ξ} {σ' : Subst₀ k Γ Ψ} (h : Subst₀.Swaps σ θ₁ θ₂ σ') :
    (ts : Terms k Ξ) → (ts.subst₀ σ).subst θ₁ = (ts.subst θ₂).subst₀ σ'
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.subst₀, Terms.subst, Terms.subst, Terms.subst₀,
      Terms.subst_subst₀_of h ts, Term.subst_subst₀_of h t]

theorem Motives.subst_subst₀_of {Γ Δ Ξ Ψ : Scope} {σ : Subst₀ k Δ Ξ}
    {θ₁ : Subst k Γ Δ} {θ₂ : Subst k Ψ Ξ} {σ' : Subst₀ k Γ Ψ} (h : Subst₀.Swaps σ θ₁ θ₂ σ') :
    (Cs : Motives k Ξ) → (Cs.subst₀ σ).subst θ₁ = (Cs.subst θ₂).subst₀ σ'
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.subst₀, Motives.subst, Motives.subst, Motives.subst₀,
      Motives.subst_subst₀_of h Cs,
        Term.subst_subst₀_of (Subst₀.Swaps.liftN _ (Subst₀.Swaps.liftN _ h)) C]

theorem Branches.subst_subst₀_of {Γ Δ Ξ Ψ : Scope} {σ : Subst₀ k Δ Ξ}
    {θ₁ : Subst k Γ Δ} {θ₂ : Subst k Ψ Ξ} {σ' : Subst₀ k Γ Ψ} (h : Subst₀.Swaps σ θ₁ θ₂ σ') :
    (us : Branches k Ξ) → (us.subst₀ σ).subst θ₁ = (us.subst θ₂).subst₀ σ'
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.subst₀, Branches.subst, Branches.subst, Branches.subst₀,
      Branches.subst_subst₀_of h us,
      Term.subst_subst₀_of (Subst₀.Swaps.liftN _ (Subst₀.Swaps.liftN _ (Subst₀.Swaps.liftN _ h))) u]

theorem Telescope.subst_subst₀_of {Γ Δ Ξ Ψ : Scope} {ps : List Parameter}
    {σ : Subst₀ k Δ Ξ} {θ₁ : Subst k Γ Δ} {θ₂ : Subst k Ψ Ξ} {σ' : Subst₀ k Γ Ψ}
    (h : Subst₀.Swaps σ θ₁ θ₂ σ') :
    (Θ : Telescope k Ξ ps) → (Θ.subst₀ σ).subst θ₁ = (Θ.subst θ₂).subst₀ σ'
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.subst₀, Telescope.subst, Telescope.subst, Telescope.subst₀,
      Telescope.subst_subst₀_of (Subst₀.Swaps.lift h) Θ, Term.subst_subst₀_of h A]

theorem States.subst_subst₀_of {Γ Δ Ξ Ψ : Scope} {σ : Subst₀ k Δ Ξ}
    {θ₁ : Subst k Γ Δ} {θ₂ : Subst k Ψ Ξ} {σ' : Subst₀ k Γ Ψ} (h : Subst₀.Swaps σ θ₁ θ₂ σ') :
    (Ss : States k Ξ) → (Ss.subst₀ σ).subst θ₁ = (Ss.subst θ₂).subst₀ σ'
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.subst₀, States.subst, States.subst, States.subst₀,
      States.subst_subst₀_of h Ss, Telescope.subst_subst₀_of (Subst₀.Swaps.liftN _ h) S]

theorem DestructorBranches.subst_subst₀_of {Γ Δ Ξ Ψ : Scope} {σ : Subst₀ k Δ Ξ}
    {θ₁ : Subst k Γ Δ} {θ₂ : Subst k Ψ Ξ} {σ' : Subst₀ k Γ Ψ} (h : Subst₀.Swaps σ θ₁ θ₂ σ') :
    (vs : DestructorBranches k Ξ) → (vs.subst₀ σ).subst θ₁ = (vs.subst θ₂).subst₀ σ'
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.subst₀, DestructorBranches.subst, DestructorBranches.subst,
      DestructorBranches.subst₀,
      DestructorBranches.subst_subst₀_of h vs,
      Term.subst_subst₀_of
        (Subst₀.Swaps.liftN _ (Subst₀.Swaps.liftN _ (Subst₀.Swaps.liftN _ h))) v]

end

theorem Subst₀.Swaps.single {Γ Δ : Scope} (t : Term k Δ) (θ : Subst k Γ Δ) :
    Subst₀.Swaps (Subst₀.single t) θ (Subst.lift θ) (Subst₀.single (t.subst θ)) := by
  refine ⟨fun x y e => ?_, fun x u e => ?_⟩
  · cases x with
    | zero => cases e
    | succ x =>
      cases e
      exact (Term.subst₀_rename_of (σ := Subst₀.liftN _ (Subst₀.single (t.subst θ)))
        (α := Ren.liftN _ Ren.weaken) (σ' := Subst₀.liftN _ Subst₀.id)
        (Subst₀.liftN_rename_of _ fun _ => rfl) _).trans
        (Term.subst₀_id_of (Subst₀.liftN_id_of _ fun _ => rfl) _)
  · cases x with
    | zero => cases e; rfl
    | succ x => cases e

theorem Telescope.typesAt_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {ps : List Parameter} → (Θ : Telescope k Δ ps) → (ts : Args k Δ ps) →
      (Θ.typesAt ts).subst θ = (Θ.subst θ).typesAt (ts.subst θ)
  | [], .nil, .nil => rfl
  | _ :: _, .cons _ _ A Θ, .cons t ts => by
    rw [Telescope.typesAt, Terms.subst, Telescope.typesAt_subst θ (Θ.subst₀ (Subst₀.single t)) ts,
      Telescope.subst_subst₀_of (Subst₀.Swaps.single t θ) Θ]
    rfl

/-- `B[t̄ / x̄][θ] = B[θ⇑][t̄[θ] / x̄]`, for a substitution of the second order.
RFC: `\mathsf{inst}_\theta`

ADE: [`singleSubstLift`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.instantiate_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {ps : List Parameter} → (B : Term k (Δ.extend ps.length)) → (ts : Args k Δ ps) →
      (B.instantiate ts).subst θ = (B.subst (Subst.liftN ps.length θ)).instantiate (ts.subst θ)
  | [], _, .nil => rfl
  | _ :: ps, B, .cons t ts => by
    show (Term.instantiate (B.subst₀ (Subst₀.liftN ps.length (Subst₀.single t))) ts).subst θ =
      Term.instantiate ((B.subst (Subst.liftN ps.length (Subst.lift θ))).subst₀
        (Subst₀.liftN ps.length (Subst₀.single (t.subst θ)))) (ts.subst θ)
    rw [Term.instantiate_subst θ]
    congr 1
    exact Term.subst_subst₀_of (Subst₀.Swaps.liftN _ (Subst₀.Swaps.single t θ)) B

/-- `Θ[t̄ / x̄][θ] = Θ[θ⇑][t̄[θ] / x̄]`, for a telescope over `n` new variables at as many terms. -/
theorem Telescope.instantiateTerms_subst {Γ Δ : Scope} {ps : List Parameter} (θ : Subst k Γ Δ) :
    {n : Nat} → (Θ : Telescope k (Δ.extend n) ps) → (ts : Terms k Δ) →
      (Θ.subst (Subst.liftN n θ)).instantiateTerms (ts.subst θ) =
        (Θ.instantiateTerms ts).map (·.subst θ)
  | 0, _, .nil => rfl
  | 0, _, .cons _ _ => rfl
  | _ + 1, _, .nil => rfl
  | n + 1, Θ, .cons t ts => by
    show Telescope.instantiateTerms ((Θ.subst (Subst.liftN n (Subst.lift θ))).subst₀
        (Subst₀.liftN n (Subst₀.single (t.subst θ)))) (ts.subst θ) = _
    erw [← Telescope.subst_subst₀_of (Subst₀.Swaps.liftN _ (Subst₀.Swaps.single t θ)) Θ]
    exact Telescope.instantiateTerms_subst θ _ ts

/-- The arguments that vary of the arguments of an instance, followed by the terms `t̄`, commute
with a substitution of the second order. -/
theorem InstanceArgs.varyingTerms_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {Ξ : Scope} → (n : Nat) → (as : InstanceArgs k Δ Ξ) → (ts : Terms k Δ) →
      (as.subst θ).varyingTerms n (ts.subst θ) = (as.varyingTerms n ts).subst θ
  | _, 0, .nil, _ => rfl
  | _, 0, .snoc _ _, _ => rfl
  | _, _ + 1, .nil, _ => rfl
  | _, n + 1, .snoc (e := .var) as B, ts => InstanceArgs.varyingTerms_subst θ n as (.cons B ts)
  | _, _ + 1, .snoc (e := .secondOrder _ _) _ _, _ => rfl

/-- The terms of the arguments `ā` followed by the terms `ū`. -/
private def Args.termsOnto {Γ : Scope} : {ps : List Parameter} → Args k Γ ps → Terms k Γ → Terms k Γ
  | _, .nil, us => us
  | _, .cons t ts, us => .cons t (ts.termsOnto us)

private theorem Args.termsOnto_nil {Γ : Scope} :
    {ps : List Parameter} → (bs : Args k Γ ps) → bs.termsOnto .nil = bs.terms
  | _, .nil => rfl
  | _, .cons _ bs => congrArg (Terms.cons _) (Args.termsOnto_nil bs)

private theorem InstanceArgs.varyingTerms_zero {Γ Δ : Scope} (as : InstanceArgs k Γ Δ)
    (ts : Terms k Γ) : as.varyingTerms 0 ts = ts := by
  cases as <;> rfl

private theorem InstanceArgs.varyingTerms_withVarying_add {Γ : Scope} :
    {Δ : Scope} → {n : Nat} → (as : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) → (ts : Terms k Γ) → (j : Nat) →
      (as.withVarying bs).varyingTerms (n + j) ts = as.varyingTerms j (bs.termsOnto ts)
  | _, 0, _, .nil, _, j => by rw [Nat.zero_add]; rfl
  | Δ, n + 1, as, .cons B bs, ts, j => by
    rw [Nat.add_right_comm, Nat.add_assoc]
    exact InstanceArgs.varyingTerms_withVarying_add (Δ := .var :: Δ) (.snoc (e := .var) as B) bs
      ts (j + 1)

/-- The arguments that vary of arguments whose last `n` parameters vary are their last `n`
arguments. -/
theorem InstanceArgs.varyingTerms_eq {Γ Δ : Scope} (n : Nat) (as : InstanceArgs k Γ (Δ.extend n)) :
    as.varyingTerms n .nil = (as.varying n).terms := by
  have h := InstanceArgs.varyingTerms_withVarying_add (as.uniform n) (as.varying n) .nil 0
  rw [InstanceArgs.withVarying_split, InstanceArgs.varyingTerms_zero, Args.termsOnto_nil] at h
  exact h

/-- The arguments that vary of arguments followed by `n` arguments that vary are these arguments. -/
theorem InstanceArgs.varyingTerms_withVarying {Γ Δ : Scope} {n : Nat} (as : InstanceArgs k Γ Δ)
    (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) :
    (as.withVarying bs).varyingTerms (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length .nil =
      bs.terms := by
  rw [List.length_replicate, InstanceArgs.varyingTerms_eq, InstanceArgs.varying,
    InstanceArgs.split_withVarying]

/-- The arguments that vary of the arguments of an instance of a declaration, read for the binders
of its parameters that vary, are its last arguments. -/
theorem InstanceArgs.varyingTerms_varyingParams {Γ : Scope} (decl : TypeDeclaration)
    (as : InstanceArgs k Γ decl.scope) :
    as.varyingTerms decl.varyingParams.length .nil = (as.varying decl.varying).terms := by
  rw [List.length_replicate]
  exact InstanceArgs.varyingTerms_eq _ as

theorem Term.IsInst.subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {T : Term k Δ} → T.IsInst → (T.subst θ).IsInst
  | .inst .., _ => trivial

theorem Term.IsInst.subst₀ {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) :
    {T : Term k Δ} → T.IsInst → (T.subst₀ σ).IsInst
  | .inst .., _ => trivial

theorem Term.IsInst.instantiate {Γ : Scope} :
    {ps : List Parameter} → {T : Term k (Γ.extend ps.length)} → (ts : Args k Γ ps) → T.IsInst →
      (T.instantiate ts).IsInst
  | [], _, .nil, h => h
  | _ :: _, _, .cons _ ts, h => Term.IsInst.instantiate ts (h.subst₀ _)

/-- An instance whose substitution is an instance of a type is an instance of the same type, at the
same qualities, levels and grades, whose arguments substituted give those of the instance. -/
theorem Term.eq_inst_of_subst {Γ Δ Ξ : Scope} {θ : Subst k Γ Δ} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Ξ} :
    {T : Term k Δ} → T.IsInst → T.subst θ = .inst D qs ls ps as →
      ∃ as₀ : InstanceArgs k Δ Ξ, T = .inst D qs ls ps as₀ ∧ as = as₀.subst θ := by
  intro T hT h
  cases T <;> first | exact (hT : False).elim | skip
  case inst D₀ qs₀ ls₀ ps₀ as₀ =>
    simp only [Term.subst] at h
    injection h with _ hΞ hD hq hl hp has
    subst hΞ hD hq hl hp
    exact ⟨as₀, rfl, (eq_of_heq has).symm⟩

/-- The arguments that vary of an instance commute with a substitution of the second order. -/
theorem Term.varyingTerms_subst_of_isInst {Γ Δ : Scope} (θ : Subst k Γ Δ) (n : Nat) :
    {T : Term k Δ} → T.IsInst → (T.subst θ).varyingTerms n = (T.varyingTerms n).subst θ
  | .inst _ _ _ _ as, _ => InstanceArgs.varyingTerms_subst θ n as .nil

/-! ### Substitutions of the Second Order after Substitutions of the Second Order

A substitution of the second order after another one substitutes by their composition, which
substitutes each abstraction under its variables, and the substitution of the arguments of an
instance commutes with them. -/

/-- Substitutions of the second order that agree on every variable agree on every term.

ADE: [`substVar-to-subst`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.subst_congr {Γ Δ : Scope} {θ θ' : Subst k Γ Δ}
    (h : ∀ {a} (x : Var Δ a), θ x = θ' x) (t : Term k Δ) : t.subst θ = t.subst θ' := by
  rw [← Term.subst_rename_of (α := fun x => x) h t, Term.rename_id]

theorem Subst.liftN_congr {Γ Δ : Scope} (n : Nat) {θ θ' : Subst k Γ Δ}
    (h : ∀ {a} (x : Var Δ a), θ x = θ' x) {a : Scope.Entry} (x : Var (Δ.extend n) a) :
    Subst.liftN n θ x = Subst.liftN n θ' x := by
  have e := Subst.liftN_rename_of n (α := fun x => x) h x
  rwa [Ren.liftN_id_of n (fun _ => rfl)] at e

theorem Telescope.subst_congr {Γ Δ : Scope} {ps : List Parameter} {θ θ' : Subst k Γ Δ}
    (h : ∀ {a} (x : Var Δ a), θ x = θ' x) (Θ : Telescope k Δ ps) : Θ.subst θ = Θ.subst θ' := by
  rw [← Telescope.subst_rename_of (α := fun x => x) h Θ, Telescope.rename_id_of (fun _ => rfl)]

theorem Subst.liftN_weakenN {Γ Δ : Scope} {a : Scope.Entry} :
    ∀ (n : Nat) (θ : Subst k Γ Δ) (x : Var Δ a),
      Subst.liftN n θ (x.weakenN n) = (θ x).rename (Ren.liftN a.params.length (Ren.weakenN n))
  | 0, θ, x => (Term.rename_id_of (Ren.liftN_id_of _ fun _ => rfl) (θ x)).symm
  | n + 1, θ, x => by
    show Subst.liftN n (Subst.lift θ) (x.succ.weakenN n) = _
    rw [Subst.liftN_weakenN (Γ := .var :: Γ) (Δ := .var :: Δ) n]
    exact Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) (θ x)

theorem Subst.liftN_extendAdd {Γ Δ : Scope} {a : Scope.Entry} (m : Nat) :
    ∀ (n : Nat) (θ : Subst k Γ Δ) (x : Var (Δ.extend (m + n)) a),
      Subst.liftN m (Subst.liftN n θ) (Ren.extendAdd m n x) =
        (Subst.liftN (m + n) θ x).rename (Ren.liftN a.params.length (Ren.extendAdd m n))
  | 0, _, _ => (Term.rename_id_of (Ren.liftN_id_of _ fun _ => rfl) _).symm
  | n + 1, θ, x => Subst.liftN_extendAdd (Γ := .var :: Γ) (Δ := .var :: Δ) m n (Subst.lift θ) x

theorem Args.bound_subst {Γ Δ : Scope} :
    ∀ (ps : List Parameter) (θ : Subst k Γ Δ),
      (Args.bound (Γ := Δ) ps).subst (Subst.liftN ps.length θ) = Args.bound ps
  | [], _ => rfl
  | _ :: ps, θ => by
    show Args.cons ((Term.var₀ (Var.weakenN ps.length .zero)).subst
          (Subst.liftN ps.length (Subst.lift θ)))
        ((Args.bound (Γ := .var :: Δ) ps).subst (Subst.liftN ps.length (Subst.lift θ))) =
      Args.cons (Term.var₀ (Var.weakenN ps.length .zero)) (Args.bound (Γ := .var :: Γ) ps)
    rw [Args.bound_subst ps (Subst.lift θ), Term.subst, Subst.liftN_weakenN]
    rfl

theorem Var.eta_subst_lift {Γ Δ : Scope} {e : Scope.Entry} (θ : Subst k Γ Δ) :
    (Var.eta (k := k) (.zero : Var (e :: Δ) e)).subst (Subst.liftN e.params.length (Subst.lift θ)) =
      Var.eta .zero := by
  rw [Var.eta, Term.subst, Subst.liftN_weakenN, Args.bound_subst]
  show ((Var.eta .zero).rename
      (Ren.liftN e.params.length (Ren.weakenN e.params.length))).instantiate _ = _
  rw [Var.eta_rename, Var.eta_instantiate]
  rfl

theorem Subst.lift_rename_comm_of {Γ Δ Ξ Ψ : Scope} {b : Scope.Entry} {θ₁ : Subst k Γ Δ}
    {α₁ : Ren Δ Ξ} {θ₂ : Subst k Ψ Ξ} {α₂ : Ren Γ Ψ}
    (h : ∀ {a} (x : Var Ξ a), θ₁ (α₁ x) = (θ₂ x).rename (Ren.liftN a.params.length α₂)) :
    ∀ {a} (x : Var (b :: Ξ) a),
      Subst.lift θ₁ (Ren.lift α₁ x) =
        (Subst.lift θ₂ x).rename (Ren.liftN a.params.length (Ren.lift α₂))
  | _, .zero => (Var.eta_rename (Ren.lift α₂) .zero).symm
  | a, .succ x => by
    show (θ₁ (α₁ x)).rename (Ren.liftN a.params.length Ren.weaken) =
      ((θ₂ x).rename (Ren.liftN a.params.length Ren.weaken)).rename
        (Ren.liftN a.params.length (Ren.lift α₂))
    rw [h x, Term.rename_rename_of (Ren.liftN_comp_of _ (α₁ := Ren.weaken) (α₂ := α₂)
        (α₃ := fun y => (α₂ y).succ) fun _ => rfl),
      Term.rename_rename_of (Ren.liftN_comp_of _ (α₁ := Ren.lift α₂) (α₂ := Ren.weaken)
        (α₃ := fun y => (α₂ y).succ) fun _ => rfl)]

theorem Subst.liftN_rename_comm_of {Γ Δ Ξ Ψ : Scope} :
    ∀ (n : Nat) {θ₁ : Subst k Γ Δ} {α₁ : Ren Δ Ξ} {θ₂ : Subst k Ψ Ξ} {α₂ : Ren Γ Ψ},
      (∀ {a} (x : Var Ξ a), θ₁ (α₁ x) = (θ₂ x).rename (Ren.liftN a.params.length α₂)) →
      ∀ {a} (x : Var (Ξ.extend n) a),
        Subst.liftN n θ₁ (Ren.liftN n α₁ x) =
          (Subst.liftN n θ₂ x).rename (Ren.liftN a.params.length (Ren.liftN n α₂))
  | 0, _, _, _, _, h => h
  | n + 1, _, _, _, _, h => Subst.liftN_rename_comm_of (Γ := .var :: Γ) (Δ := .var :: Δ)
      (Ξ := .var :: Ξ) (Ψ := .var :: Ψ) n (Subst.lift_rename_comm_of h)

theorem Subst.lift_subst_of {Γ Δ Ξ : Scope} {b : Scope.Entry} {θ₁ : Subst k Δ Ξ} {θ₂ : Subst k Γ Δ}
    {θ₃ : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ₁ x).subst (Subst.liftN a.params.length θ₂) = θ₃ x) :
    ∀ {a} (x : Var (b :: Ξ) a),
      (Subst.lift θ₁ x).subst (Subst.liftN a.params.length (Subst.lift θ₂)) = Subst.lift θ₃ x
  | _, .zero => Var.eta_subst_lift θ₂
  | a, .succ x => by
    show ((θ₁ x).rename (Ren.liftN a.params.length Ren.weaken)).subst _ =
      (θ₃ x).rename (Ren.liftN a.params.length Ren.weaken)
    rw [← h x]
    exact (Term.subst_rename_of (fun _ => rfl) _).trans ((Term.subst_congr
      (Subst.liftN_rename_comm_of _ (θ₂ := θ₂) (α₂ := Ren.weaken) fun _ => rfl) _).trans
      (Term.rename_subst_of (fun _ => rfl) _).symm)

theorem Subst.liftN_subst_of {Γ Δ Ξ : Scope} :
    ∀ (n : Nat) {θ₁ : Subst k Δ Ξ} {θ₂ : Subst k Γ Δ} {θ₃ : Subst k Γ Ξ},
      (∀ {a} (x : Var Ξ a), (θ₁ x).subst (Subst.liftN a.params.length θ₂) = θ₃ x) →
      ∀ {a} (x : Var (Ξ.extend n) a),
        (Subst.liftN n θ₁ x).subst (Subst.liftN a.params.length (Subst.liftN n θ₂)) =
          Subst.liftN n θ₃ x
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Subst.liftN_subst_of (Γ := .var :: Γ) (Δ := .var :: Δ) (Ξ := .var :: Ξ) n
      (Subst.lift_subst_of h)

mutual

/-- Substituting by `θ₁` then by `θ₂` is substituting by their composition `θ₃`, which substitutes
each abstraction under its variables.
RFC: `\mathsf{comp}_\theta.t`

ADE: [`substCompEq`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.subst_subst_of {Γ Δ Ξ : Scope} {θ₁ : Subst k Δ Ξ} {θ₂ : Subst k Γ Δ}
    {θ₃ : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ₁ x).subst (Subst.liftN a.params.length θ₂) = θ₃ x) :
    (t : Term k Ξ) → (t.subst θ₁).subst θ₂ = t.subst θ₃
  | .var x ts => by
    rw [Term.subst, Term.subst, Term.instantiate_subst, h x, Args.subst_subst_of h ts]
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by
    rw [Term.subst, Term.subst, Term.subst, InstanceArgs.subst_subst_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.subst, Term.subst, Term.subst, InstanceArgs.subst_subst_of h as,
      Terms.subst_subst_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.subst, Term.subst, Term.subst, InstanceArgs.subst_subst_of h as,
      Term.subst_subst_of h t, Motives.subst_subst_of h Cs, Branches.subst_subst_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.subst, Term.subst, Term.subst, InstanceArgs.subst_subst_of h as,
      Term.subst_subst_of h t, Terms.subst_subst_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.subst, Term.subst, Term.subst, InstanceArgs.subst_subst_of h as,
      Terms.subst_subst_of h ss, States.subst_subst_of h Ss, DestructorBranches.subst_subst_of h vs]
  | .equality s l A t u => by
    rw [Term.subst, Term.subst, Term.subst, Term.subst_subst_of h A, Term.subst_subst_of h t,
      Term.subst_subst_of h u]
  | .refl s l A t => by
    rw [Term.subst, Term.subst, Term.subst, Term.subst_subst_of h A, Term.subst_subst_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.subst, Term.subst, Term.subst, Term.subst_subst_of h A, Term.subst_subst_of h t₁,
      Term.subst_subst_of h t₂, Term.subst_subst_of (Subst.liftN_subst_of _ h) C,
      Term.subst_subst_of h t, Term.subst_subst_of h u]
  | .propExt l A B t u => by
    rw [Term.subst, Term.subst, Term.subst, Term.subst_subst_of h A, Term.subst_subst_of h B,
      Term.subst_subst_of (Subst.liftN_subst_of _ h) t,
      Term.subst_subst_of (Subst.liftN_subst_of _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.subst, Term.subst, Term.subst, Term.subst_subst_of h T₁, Term.subst_subst_of h T₂,
      Term.subst_subst_of h t, Terms.subst_subst_of h ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.subst, Term.subst, Term.subst, InstanceArgs.subst_subst_of h as,
      Term.subst_subst_of h t₁, Term.subst_subst_of h t₂,
      Terms.subst_subst_of (Subst.liftN_subst_of _ (Subst.liftN_subst_of _ h)) As,
      Term.subst_subst_of h t, DestructorBranches.subst_subst_of h gs]

theorem Args.subst_subst_of {Γ Δ Ξ : Scope} {a : List Parameter} {θ₁ : Subst k Δ Ξ}
    {θ₂ : Subst k Γ Δ} {θ₃ : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ₁ x).subst (Subst.liftN a.params.length θ₂) = θ₃ x) :
    (ts : Args k Ξ a) → (ts.subst θ₁).subst θ₂ = ts.subst θ₃
  | .nil => rfl
  | .cons t ts => by
    rw [Args.subst, Args.subst, Args.subst, Term.subst_subst_of h t, Args.subst_subst_of h ts]

theorem InstanceArgs.subst_subst_of {Γ Δ Ξ Ψ : Scope} {θ₁ : Subst k Δ Ξ} {θ₂ : Subst k Γ Δ}
    {θ₃ : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ₁ x).subst (Subst.liftN a.params.length θ₂) = θ₃ x) :
    (as : InstanceArgs k Ξ Ψ) → (as.subst θ₁).subst θ₂ = as.subst θ₃
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.subst, InstanceArgs.subst, InstanceArgs.subst,
      InstanceArgs.subst_subst_of h as, Term.subst_subst_of (Subst.liftN_subst_of _ h) B]

theorem Terms.subst_subst_of {Γ Δ Ξ : Scope} {θ₁ : Subst k Δ Ξ} {θ₂ : Subst k Γ Δ}
    {θ₃ : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ₁ x).subst (Subst.liftN a.params.length θ₂) = θ₃ x) :
    (ts : Terms k Ξ) → (ts.subst θ₁).subst θ₂ = ts.subst θ₃
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.subst, Terms.subst, Terms.subst,
      Terms.subst_subst_of h ts, Term.subst_subst_of h t]

theorem Motives.subst_subst_of {Γ Δ Ξ : Scope} {θ₁ : Subst k Δ Ξ} {θ₂ : Subst k Γ Δ}
    {θ₃ : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ₁ x).subst (Subst.liftN a.params.length θ₂) = θ₃ x) :
    (Cs : Motives k Ξ) → (Cs.subst θ₁).subst θ₂ = Cs.subst θ₃
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.subst, Motives.subst, Motives.subst,
      Motives.subst_subst_of h Cs,
        Term.subst_subst_of (Subst.liftN_subst_of _ (Subst.liftN_subst_of _ h)) C]

theorem Branches.subst_subst_of {Γ Δ Ξ : Scope} {θ₁ : Subst k Δ Ξ} {θ₂ : Subst k Γ Δ}
    {θ₃ : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ₁ x).subst (Subst.liftN a.params.length θ₂) = θ₃ x) :
    (us : Branches k Ξ) → (us.subst θ₁).subst θ₂ = us.subst θ₃
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.subst, Branches.subst, Branches.subst,
      Branches.subst_subst_of h us,
      Term.subst_subst_of
        (Subst.liftN_subst_of _ (Subst.liftN_subst_of _ (Subst.liftN_subst_of _ h))) u]

/-- Substituting a telescope by `θ₁` then by `θ₂` is substituting it by their composition `θ₃`.
RFC: `\mathsf{comp}_\theta.\Theta` -/
theorem Telescope.subst_subst_of {Γ Δ Ξ : Scope} {ps : List Parameter}
    {θ₁ : Subst k Δ Ξ} {θ₂ : Subst k Γ Δ} {θ₃ : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ₁ x).subst (Subst.liftN a.params.length θ₂) = θ₃ x) :
    (Θ : Telescope k Ξ ps) → (Θ.subst θ₁).subst θ₂ = Θ.subst θ₃
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.subst, Telescope.subst, Telescope.subst,
      Telescope.subst_subst_of (Subst.lift_subst_of h) Θ, Term.subst_subst_of h A]

theorem States.subst_subst_of {Γ Δ Ξ : Scope} {θ₁ : Subst k Δ Ξ} {θ₂ : Subst k Γ Δ}
    {θ₃ : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ₁ x).subst (Subst.liftN a.params.length θ₂) = θ₃ x) :
    (Ss : States k Ξ) → (Ss.subst θ₁).subst θ₂ = Ss.subst θ₃
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.subst, States.subst, States.subst,
      States.subst_subst_of h Ss, Telescope.subst_subst_of (Subst.liftN_subst_of _ h) S]

theorem DestructorBranches.subst_subst_of {Γ Δ Ξ : Scope} {θ₁ : Subst k Δ Ξ} {θ₂ : Subst k Γ Δ}
    {θ₃ : Subst k Γ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (θ₁ x).subst (Subst.liftN a.params.length θ₂) = θ₃ x) :
    (vs : DestructorBranches k Ξ) → (vs.subst θ₁).subst θ₂ = vs.subst θ₃
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.subst, DestructorBranches.subst, DestructorBranches.subst,
      DestructorBranches.subst_subst_of h vs,
      Term.subst_subst_of
        (Subst.liftN_subst_of _ (Subst.liftN_subst_of _ (Subst.liftN_subst_of _ h))) v]

end

theorem InstanceArgs.toSubst_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {Ψ : Scope} → (as : InstanceArgs k Δ Ψ) → ∀ {a} (x : Var Ψ a),
      (as.toSubst x).subst (Subst.liftN a.params.length θ) = (as.subst θ).toSubst x
  | _, .snoc _ _, _, .zero => rfl
  | _, .snoc as _, _, .succ x => InstanceArgs.toSubst_subst θ as x

theorem Term.subst_rename_comm_of {Γ Δ Ξ Ψ : Scope} {θ₁ : Subst k Γ Δ} {α₁ : Ren Δ Ξ}
    {θ₂ : Subst k Ψ Ξ} {α₂ : Ren Γ Ψ}
    (h : ∀ {a} (x : Var Ξ a), θ₁ (α₁ x) = (θ₂ x).rename (Ren.liftN a.params.length α₂))
    (t : Term k Ξ) : (t.rename α₁).subst θ₁ = (t.subst θ₂).rename α₂ :=
  (Term.subst_rename_of (θ' := fun x => θ₁ (α₁ x)) (fun _ => rfl) t).trans
    (Term.rename_subst_of (fun x => (h x).symm) t).symm

theorem Args.subst_rename_comm_of {Γ Δ Ξ Ψ : Scope} {ps : List Parameter}
    {θ₁ : Subst k Γ Δ} {α₁ : Ren Δ Ξ} {θ₂ : Subst k Ψ Ξ} {α₂ : Ren Γ Ψ}
    (h : ∀ {a} (x : Var Ξ a), θ₁ (α₁ x) = (θ₂ x).rename (Ren.liftN a.params.length α₂))
    (ts : Args k Ξ ps) : (ts.rename α₁).subst θ₁ = (ts.subst θ₂).rename α₂ :=
  (Args.subst_rename_of (θ' := fun x => θ₁ (α₁ x)) (fun _ => rfl) ts).trans
    (Args.rename_subst_of (fun x => (h x).symm) ts).symm

theorem Telescope.subst_rename_comm_of {Γ Δ Ξ Ψ : Scope} {ps : List Parameter}
    {θ₁ : Subst k Γ Δ} {α₁ : Ren Δ Ξ} {θ₂ : Subst k Ψ Ξ} {α₂ : Ren Γ Ψ}
    (h : ∀ {a} (x : Var Ξ a), θ₁ (α₁ x) = (θ₂ x).rename (Ren.liftN a.params.length α₂))
    (Θ : Telescope k Ξ ps) : (Θ.rename α₁).subst θ₁ = (Θ.subst θ₂).rename α₂ :=
  (Telescope.subst_rename_of (θ' := fun x => θ₁ (α₁ x)) (fun _ => rfl) Θ).trans
    (Telescope.rename_subst_of (fun x => (h x).symm) Θ).symm

theorem Term.sort_instantiate {Γ : Scope} (κ : Universe k) :
    {ps : List Parameter} → (ts : Args k Γ ps) → (Term.sort κ).instantiate ts = .sort κ
  | [], .nil => rfl
  | _ :: ps, .cons _ ts => Term.sort_instantiate (ps := ps) κ ts

theorem InstanceArgs.toSubst_rename {Γ Δ : Scope} (α : Ren Γ Δ) :
    {Ψ : Scope} → (as : InstanceArgs k Δ Ψ) → ∀ {a} (x : Var Ψ a),
      (as.toSubst x).rename (Ren.liftN a.params.length α) = (as.rename α).toSubst x
  | _, .snoc _ _, _, .zero => rfl
  | _, .snoc as _, _, .succ x => InstanceArgs.toSubst_rename α as x

/-! ### Identity and Telescopes

A substitution of the second order that gives each variable its own abstraction changes nothing, and
a substitution of the first order then one of the second order are one substitution of the second
order. -/

theorem Subst.lift_id_of {Γ : Scope} {b : Scope.Entry} {θ : Subst k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), θ x = Var.eta x) :
    ∀ {a} (x : Var (b :: Γ) a), Subst.lift θ x = Var.eta x
  | _, .zero => rfl
  | _, .succ x => by
    show (θ x).rename (Ren.liftN _ Ren.weaken) = _
    rw [h x, Var.eta_rename]
    rfl

theorem Subst.liftN_id_of {Γ : Scope} :
    ∀ (n : Nat) {θ : Subst k Γ Γ}, (∀ {a} (x : Var Γ a), θ x = Var.eta x) →
      ∀ {a} (x : Var (Γ.extend n) a), Subst.liftN n θ x = Var.eta x
  | 0, _, h => h
  | n + 1, _, h => Subst.liftN_id_of (Γ := .var :: Γ) n (Subst.lift_id_of h)

mutual

/-- A substitution of the second order that gives each variable `x̄. x[x̄]` changes nothing.
RFC: `\mathsf{id}_\theta`

ADE: [`subst-id`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.subst_id_of {Γ : Scope} {θ : Subst k Γ Γ} (h : ∀ {a} (x : Var Γ a), θ x = Var.eta x) :
    (t : Term k Γ) → t.subst θ = t
  | .var x ts => by rw [Term.subst, h x, Args.subst_id_of h ts, Var.eta_instantiate]
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by rw [Term.subst, InstanceArgs.subst_id_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.subst, InstanceArgs.subst_id_of h as, Terms.subst_id_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.subst, InstanceArgs.subst_id_of h as, Term.subst_id_of h t, Motives.subst_id_of h Cs,
      Branches.subst_id_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.subst, InstanceArgs.subst_id_of h as, Term.subst_id_of h t, Terms.subst_id_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.subst, InstanceArgs.subst_id_of h as, Terms.subst_id_of h ss, States.subst_id_of h Ss,
      DestructorBranches.subst_id_of h vs]
  | .equality s l A t u => by
    rw [Term.subst, Term.subst_id_of h A, Term.subst_id_of h t, Term.subst_id_of h u]
  | .refl s l A t => by
    rw [Term.subst, Term.subst_id_of h A, Term.subst_id_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.subst, Term.subst_id_of h A, Term.subst_id_of h t₁, Term.subst_id_of h t₂,
      Term.subst_id_of (Subst.liftN_id_of _ h) C, Term.subst_id_of h t, Term.subst_id_of h u]
  | .propExt l A B t u => by
    rw [Term.subst, Term.subst_id_of h A, Term.subst_id_of h B,
      Term.subst_id_of (Subst.liftN_id_of _ h) t, Term.subst_id_of (Subst.liftN_id_of _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.subst, Term.subst_id_of h T₁, Term.subst_id_of h T₂, Term.subst_id_of h t,
      Terms.subst_id_of h ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.subst, InstanceArgs.subst_id_of h as,
      Term.subst_id_of h t₁, Term.subst_id_of h t₂,
      Terms.subst_id_of (Subst.liftN_id_of _ (Subst.liftN_id_of _ h)) As,
      Term.subst_id_of h t, DestructorBranches.subst_id_of h gs]

theorem Args.subst_id_of {Γ : Scope} {a : List Parameter} {θ : Subst k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), θ x = Var.eta x) : (ts : Args k Γ a) → ts.subst θ = ts
  | .nil => rfl
  | .cons t ts => by rw [Args.subst, Term.subst_id_of h t, Args.subst_id_of h ts]

theorem InstanceArgs.subst_id_of {Γ Ξ : Scope} {θ : Subst k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), θ x = Var.eta x) : (as : InstanceArgs k Γ Ξ) → as.subst θ = as
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.subst, InstanceArgs.subst_id_of h as,
      Term.subst_id_of (Subst.liftN_id_of _ h) B]

theorem Terms.subst_id_of {Γ : Scope} {θ : Subst k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), θ x = Var.eta x) : (ts : Terms k Γ) → ts.subst θ = ts
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.subst, Terms.subst_id_of h ts, Term.subst_id_of h t]

theorem Motives.subst_id_of {Γ : Scope} {θ : Subst k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), θ x = Var.eta x) : (Cs : Motives k Γ) → Cs.subst θ = Cs
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.subst, Motives.subst_id_of h Cs,
      Term.subst_id_of (Subst.liftN_id_of _ (Subst.liftN_id_of _ h)) C]

theorem Branches.subst_id_of {Γ : Scope} {θ : Subst k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), θ x = Var.eta x) : (us : Branches k Γ) → us.subst θ = us
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.subst, Branches.subst_id_of h us,
      Term.subst_id_of (Subst.liftN_id_of _ (Subst.liftN_id_of _ (Subst.liftN_id_of _ h))) u]

theorem Telescope.subst_id_of {Γ : Scope} {ps : List Parameter}
    {θ : Subst k Γ Γ} (h : ∀ {a} (x : Var Γ a), θ x = Var.eta x) :
    (Θ : Telescope k Γ ps) → Θ.subst θ = Θ
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.subst, Telescope.subst_id_of (Subst.lift_id_of h) Θ, Term.subst_id_of h A]

theorem States.subst_id_of {Γ : Scope} {θ : Subst k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), θ x = Var.eta x) : (Ss : States k Γ) → Ss.subst θ = Ss
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.subst, States.subst_id_of h Ss, Telescope.subst_id_of (Subst.liftN_id_of _ h) S]

theorem DestructorBranches.subst_id_of {Γ : Scope} {θ : Subst k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), θ x = Var.eta x) : (vs : DestructorBranches k Γ) → vs.subst θ = vs
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.subst, DestructorBranches.subst_id_of h vs,
      Term.subst_id_of (Subst.liftN_id_of _ (Subst.liftN_id_of _ (Subst.liftN_id_of _ h))) v]

end

/-- A substitution of the first order then one of the second order are one substitution of the
second order, which gives a variable that the first renames to `y` what the second gives `y`,
written `θ₁(x)` in the RFC, whose variables are named.
RFC: `\mathsf{comp}_{\sigma\theta}.t` -/
theorem Term.subst_subst₀ {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {θ₁ : Subst k Γ Δ}
    {θ₂ : Subst k Γ Ξ}
    (hterm : ∀ (x : Var Ξ .var) (u : Term k Δ), σ x = .term u → θ₂ x = u.subst θ₁)
    (hvar : ∀ {a} (x : Var Ξ a) (y : Var Δ a), σ x = .var y → θ₂ x = θ₁ y) (t : Term k Ξ) :
    (t.subst₀ σ).subst θ₁ = t.subst θ₂ :=
  (Term.subst_subst₀_of (σ' := Subst₀.id) (swaps_id hterm hvar) t).trans (Term.subst₀_id _)
where
  swaps_id {Γ Δ Ξ : Scope} {σ : Subst₀ k Δ Ξ} {θ₁ : Subst k Γ Δ} {θ₂ : Subst k Γ Ξ}
      (hterm : ∀ (x : Var Ξ .var) (u : Term k Δ), σ x = .term u → θ₂ x = u.subst θ₁)
      (hvar : ∀ {a} (x : Var Ξ a) (y : Var Δ a), σ x = .var y → θ₂ x = θ₁ y) :
      Subst₀.Swaps σ θ₁ θ₂ Subst₀.id :=
    ⟨fun x y e => (Term.subst₀_id_of (Subst₀.liftN_id_of _ fun _ => rfl) _).trans (hvar x y e),
      fun x u e => (Term.subst₀_id _).trans (hterm x u e)⟩

/-- A substitution of the first order then one of the second order are one substitution of the
second order on a telescope, as `Term.subst_subst₀` states on a term.
RFC: `\mathsf{comp}_{\sigma\theta}.\Theta` -/
theorem Telescope.subst_subst₀ {Γ Δ Ξ : Scope} {ps : List Parameter}
    {σ : Subst₀ k Δ Ξ} {θ₁ : Subst k Γ Δ} {θ₂ : Subst k Γ Ξ}
    (hterm : ∀ (x : Var Ξ .var) (u : Term k Δ), σ x = .term u → θ₂ x = u.subst θ₁)
    (hvar : ∀ {a} (x : Var Ξ a) (y : Var Δ a), σ x = .var y → θ₂ x = θ₁ y)
    (Θ : Telescope k Ξ ps) : (Θ.subst₀ σ).subst θ₁ = Θ.subst θ₂ :=
  (Telescope.subst_subst₀_of (Term.subst_subst₀.swaps_id hterm hvar) Θ).trans
    (Telescope.subst₀_id_of (fun _ => rfl) _)

/-! ## Substitutions under New Variables

A term renamed under new variables, substituted under them, is the term substituted, renamed under
them. -/

theorem Term.subst_liftN_rename_weakenN {Γ Δ : Scope} (n : Nat) (θ : Subst k Γ Δ) (t : Term k Δ) :
    (t.rename (Ren.weakenN n)).subst (Subst.liftN n θ) = (t.subst θ).rename (Ren.weakenN n) := by
  rw [Term.subst_rename_of (α := Ren.weakenN n)
    (θ' := fun x => (θ x).rename (Ren.liftN _ (Ren.weakenN n)))
    (fun x => Subst.liftN_weakenN n θ x), Term.rename_subst_of (fun _ => rfl)]

/-- The motive of a recursor, at the arguments that vary and at a term, commutes with a
substitution. -/
theorem Term.motiveAt_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) {ps : List Parameter}
    (C : Term k ((Δ.extend ps.length).extend 1)) (bs : Args k Δ ps) (t : Term k Δ) :
    (C.motiveAt bs t).subst θ =
      (C.subst (Subst.lift (Subst.liftN ps.length θ))).motiveAt (bs.subst θ) (t.subst θ) := by
  let p₀ : Parameter := ⟨Grade.one, Grade.one⟩
  show (Term.instantiate (Term.instantiate (ps := [p₀]) C
      (.cons (t.rename (Ren.weakenN ps.length)) .nil)) bs).subst θ =
    Term.instantiate (Term.instantiate (ps := [p₀])
      (C.subst (Subst.lift (Subst.liftN ps.length θ)))
      (.cons ((t.subst θ).rename (Ren.weakenN ps.length)) .nil)) (bs.subst θ)
  rw [Term.instantiate_subst, Term.instantiate_subst]
  simp only [Args.subst, Term.subst_liftN_rename_weakenN]
  rfl

/-- The relation of a coinduction, at the arguments that vary and at two terms, commutes with a
substitution. -/
theorem Term.relationAt_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) {ps : List Parameter}
    (A : Term k ((Δ.extend ps.length).extend 2)) (bs : Args k Δ ps) (t₁ t₂ : Term k Δ) :
    (A.relationAt bs t₁ t₂).subst θ =
      (A.subst (Subst.liftN 2 (Subst.liftN ps.length θ))).relationAt (bs.subst θ) (t₁.subst θ)
        (t₂.subst θ) := by
  let p₀ : Parameter := ⟨Grade.one, Grade.one⟩
  show (Term.instantiate (Term.instantiate (ps := [p₀, p₀]) A
      (.cons (t₁.rename (Ren.weakenN ps.length))
        (.cons (t₂.rename (Ren.weakenN ps.length)) .nil))) bs).subst θ =
    Term.instantiate (Term.instantiate (ps := [p₀, p₀])
      (A.subst (Subst.liftN 2 (Subst.liftN ps.length θ)))
      (.cons ((t₁.subst θ).rename (Ren.weakenN ps.length))
        (.cons ((t₂.subst θ).rename (Ren.weakenN ps.length)) .nil))) (bs.subst θ)
  rw [Term.instantiate_subst, Term.instantiate_subst]
  simp only [Args.subst, Term.subst_liftN_rename_weakenN]
  rfl

theorem States.subst_liftN_rename_weakenN {Γ Δ : Scope} (n : Nat) (θ : Subst k Γ Δ)
    (Ss : States k Δ) :
    (Ss.rename (Ren.weakenN n)).subst (Subst.liftN n θ) = (Ss.subst θ).rename (Ren.weakenN n) := by
  rw [States.subst_rename_of (α := Ren.weakenN n)
    (θ' := fun x => (θ x).rename (Ren.liftN _ (Ren.weakenN n)))
    (fun x => Subst.liftN_weakenN n θ x), States.rename_subst_of (fun _ => rfl)]

theorem Args.subst_liftN_rename_weakenN {Γ Δ : Scope} {ps : List Parameter} (n : Nat)
    (θ : Subst k Γ Δ) (ts : Args k Δ ps) :
    (ts.rename (Ren.weakenN n)).subst (Subst.liftN n θ) = (ts.subst θ).rename (Ren.weakenN n) := by
  rw [Args.subst_rename_of (α := Ren.weakenN n)
    (θ' := fun x => (θ x).rename (Ren.liftN _ (Ren.weakenN n)))
    (fun x => Subst.liftN_weakenN n θ x), Args.rename_subst_of (fun _ => rfl)]

theorem InstanceArgs.subst_liftN_rename_weakenN {Γ Δ Ξ : Scope} (n : Nat) (θ : Subst k Γ Δ)
    (as : InstanceArgs k Δ Ξ) :
    (as.rename (Ren.weakenN n)).subst (Subst.liftN n θ) = (as.subst θ).rename (Ren.weakenN n) := by
  rw [InstanceArgs.subst_rename_of (α := Ren.weakenN n)
    (θ' := fun x => (θ x).rename (Ren.liftN _ (Ren.weakenN n)))
    (fun x => Subst.liftN_weakenN n θ x),
    InstanceArgs.rename_subst_of (fun _ => rfl)]

theorem DestructorBranches.subst_liftN_rename_weakenN {Γ Δ : Scope} (n : Nat)
    (θ : Subst k Γ Δ) (gs : DestructorBranches k Δ) :
    (gs.rename (Ren.weakenN n)).subst (Subst.liftN n θ) = (gs.subst θ).rename (Ren.weakenN n) := by
  rw [DestructorBranches.subst_rename_of (α := Ren.weakenN n)
    (θ' := fun x => (θ x).rename (Ren.liftN _ (Ren.weakenN n)))
    (fun x => Subst.liftN_weakenN n θ x), DestructorBranches.rename_subst_of (fun _ => rfl)]

theorem Motives.subst_liftN_rename_weakenN {Γ Δ : Scope} (n : Nat) (θ : Subst k Γ Δ)
    (Cs : Motives k Δ) :
    (Cs.rename (Ren.weakenN n)).subst (Subst.liftN n θ) = (Cs.subst θ).rename (Ren.weakenN n) := by
  rw [Motives.subst_rename_of (α := Ren.weakenN n)
    (θ' := fun x => (θ x).rename (Ren.liftN _ (Ren.weakenN n)))
    (fun x => Subst.liftN_weakenN n θ x), Motives.rename_subst_of (fun _ => rfl)]

theorem Terms.subst_liftN_rename_weakenN {Γ Δ : Scope} (n : Nat) (θ : Subst k Γ Δ)
    (ts : Terms k Δ) :
    (ts.rename (Ren.weakenN n)).subst (Subst.liftN n θ) = (ts.subst θ).rename (Ren.weakenN n) := by
  rw [Terms.subst_rename_of (α := Ren.weakenN n)
    (θ' := fun x => (θ x).rename (Ren.liftN _ (Ren.weakenN n)))
    (fun x => Subst.liftN_weakenN n θ x), Terms.rename_subst_of (fun _ => rfl)]

theorem Telescope.subst_liftN_rename_weakenN {Γ Δ : Scope} {ps : List Parameter} (n : Nat)
    (θ : Subst k Γ Δ) (Θ : Telescope k Δ ps) :
    (Θ.rename (Ren.weakenN n)).subst (Subst.liftN n θ) = (Θ.subst θ).rename (Ren.weakenN n) := by
  rw [Telescope.subst_rename_of (α := Ren.weakenN n)
    (θ' := fun x => (θ x).rename (Ren.liftN _ (Ren.weakenN n)))
    (fun x => Subst.liftN_weakenN n θ x), Telescope.rename_subst_of (fun _ => rfl)]

theorem Term.subst_lift_rename_weaken {Γ Δ : Scope} {e : Scope.Entry} (θ : Subst k Γ Δ)
    (t : Term k Δ) :
    (t.rename (Ren.weaken (e := e))).subst (Subst.lift θ) = (t.subst θ).rename Ren.weaken :=
  (Term.subst_rename_of (fun _ => rfl) t).trans (Term.rename_subst_of (fun _ => rfl) t).symm

theorem Telescope.subst_lift_rename_weaken {Γ Δ : Scope} {e : Scope.Entry} {ps : List Parameter}
    (θ : Subst k Γ Δ) (Θ : Telescope k Δ ps) :
    (Θ.rename (Ren.weaken (e := e))).subst (Subst.lift θ) = (Θ.subst θ).rename Ren.weaken :=
  (Telescope.subst_rename_of (fun _ => rfl) Θ).trans
    (Telescope.rename_subst_of (fun _ => rfl) Θ).symm

theorem Term.subst_liftN_lift_rename_weaken {Γ Δ : Scope} {e : Scope.Entry} (n : Nat)
    (θ : Subst k Γ Δ) (t : Term k (Δ.extend n)) :
    (t.rename (Ren.liftN n (Ren.weaken (e := e)))).subst (Subst.liftN n (Subst.lift θ)) =
      (t.subst (Subst.liftN n θ)).rename (Ren.liftN n Ren.weaken) :=
  (Term.subst_rename_of (Subst.liftN_rename_comm_of n (θ₁ := Subst.lift θ) (α₁ := Ren.weaken)
    (θ₂ := θ) (α₂ := Ren.weaken) fun _ => rfl) t).trans
    (Term.rename_subst_of (fun _ => rfl) t).symm

theorem Term.subst_snoc_rename_weaken {Γ Δ : Scope} {e : Scope.Entry} (θ : Subst k Γ Δ)
    (B : Term k (Γ.extend e.params.length)) (t : Term k Δ) :
    (t.rename (Ren.weaken (e := e))).subst (Subst.snoc θ B) = t.subst θ :=
  Term.subst_rename_of (fun _ => rfl) t

theorem Telescope.subst_snoc_rename_weaken {Γ Δ : Scope} {e : Scope.Entry} {ps : List Parameter}
    (θ : Subst k Γ Δ) (B : Term k (Γ.extend e.params.length)) (Θ : Telescope k Δ ps) :
    (Θ.rename (Ren.weaken (e := e))).subst (Subst.snoc θ B) = Θ.subst θ :=
  Telescope.subst_rename_of (fun _ => rfl) Θ

theorem Term.subst_liftN_snoc_rename_weaken {Γ Δ : Scope} {e : Scope.Entry} (n : Nat)
    (θ : Subst k Γ Δ) (B : Term k (Γ.extend e.params.length)) (t : Term k (Δ.extend n)) :
    (t.rename (Ren.liftN n (Ren.weaken (e := e)))).subst (Subst.liftN n (Subst.snoc θ B)) =
      t.subst (Subst.liftN n θ) :=
  Term.subst_rename_of (Subst.liftN_rename_of n (θ := Subst.snoc θ B) (α := Ren.weaken)
    (θ' := θ) fun _ => rfl) t

theorem Motives.subst_lift_rename_weaken {Γ Δ : Scope} (θ : Subst k Γ Δ) (Cs : Motives k Δ) :
    (Cs.rename (Ren.weaken (e := .var))).subst (Subst.lift θ) = (Cs.subst θ).rename Ren.weaken :=
  (Motives.subst_rename_of (fun _ => rfl) Cs).trans (Motives.rename_subst_of (fun _ => rfl) Cs).symm

theorem Terms.subst_lift_rename_weaken {Γ Δ : Scope} (θ : Subst k Γ Δ) (ts : Terms k Δ) :
    (ts.rename (Ren.weaken (e := .var))).subst (Subst.lift θ) = (ts.subst θ).rename Ren.weaken :=
  (Terms.subst_rename_of (fun _ => rfl) ts).trans (Terms.rename_subst_of (fun _ => rfl) ts).symm

theorem Args.terms_subst₀ {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) :
    {ps : List Parameter} → (ts : Args k Δ ps) → (ts.subst₀ σ).terms = ts.terms.subst₀ σ
  | [], .nil => rfl
  | _ :: _, .cons _ ts => congrArg _ (Args.terms_subst₀ σ ts)

theorem Term.instantiateTerms_terms {Γ : Scope} :
    {ps : List Parameter} → (B : Term k (Γ.extend ps.length)) → (ts : Args k Γ ps) →
      B.instantiateTerms ts.terms = some (B.instantiate ts)
  | [], _, .nil => rfl
  | _ :: _, B, .cons _ ts =>
    Term.instantiateTerms_terms (B.subst₀ (Subst₀.liftN _ (Subst₀.single _))) ts

/-! ## Renamings as Substitutions

A renaming is the substitution of the second order that gives each variable the abstraction of its
image, so that the laws of the substitutions hold for the renamings. -/

/-- The renaming `α` as a substitution of the second order, which gives each variable `x` the
abstraction `ȳ. α(x)[ȳ]`. -/
def Ren.toSubst {Γ Δ : Scope} (α : Ren Γ Δ) : Subst k Γ Δ := fun x => Var.eta (α x)

theorem Subst.lift_eta_of {Γ Δ : Scope} {b : Scope.Entry} {θ : Subst k Γ Δ} {α : Ren Γ Δ}
    (h : ∀ {a} (x : Var Δ a), θ x = Var.eta (α x)) :
    ∀ {a} (x : Var (b :: Δ) a), Subst.lift θ x = Var.eta (Ren.lift α x)
  | _, .zero => rfl
  | _, .succ x => by
    show (θ x).rename (Ren.liftN _ Ren.weaken) = _
    rw [h x]
    exact Var.eta_rename Ren.weaken (α x)

theorem Subst.liftN_eta_of {Γ Δ : Scope} :
    ∀ (n : Nat) {θ : Subst k Γ Δ} {α : Ren Γ Δ}, (∀ {a} (x : Var Δ a), θ x = Var.eta (α x)) →
      ∀ {a} (x : Var (Δ.extend n) a), Subst.liftN n θ x = Var.eta (Ren.liftN n α x)
  | 0, _, _, h => h
  | n + 1, _, _, h => Subst.liftN_eta_of (Γ := .var :: Γ) (Δ := .var :: Δ) n (Subst.lift_eta_of h)

theorem Term.var_subst_of {Γ Δ : Scope} {e : Scope.Entry} {θ : Subst k Γ Δ} {x : Var Δ e}
    {y : Var Γ e} (h : θ x = Var.eta y) (ts : Args k Δ e.params) :
    (Term.var x ts).subst θ = .var y (ts.subst θ) := by
  rw [Term.subst, h, Var.eta_instantiate]

theorem Term.rename_eq_subst_of {Γ Δ : Scope} {α : Ren Γ Δ} {θ : Subst k Γ Δ}
    (h : ∀ {a} (x : Var Δ a), θ x = Var.eta (α x)) (t : Term k Δ) : t.rename α = t.subst θ :=
  (Term.subst_id_of (θ := fun x => Var.eta x) (fun _ => rfl) (t.rename α)).symm.trans
    (Term.subst_rename_of (fun x => (h x).symm) t)

theorem Telescope.rename_eq_subst_of {Γ Δ : Scope} {ps : List Parameter} {α : Ren Γ Δ}
    {θ : Subst k Γ Δ} (h : ∀ {a} (x : Var Δ a), θ x = Var.eta (α x)) (Θ : Telescope k Δ ps) :
    Θ.rename α = Θ.subst θ :=
  (Telescope.subst_id_of (θ := fun x => Var.eta x) (fun _ => rfl) (Θ.rename α)).symm.trans
    (Telescope.subst_rename_of (fun x => (h x).symm) Θ)

theorem Term.rename_eq_subst {Γ Δ : Scope} (α : Ren Γ Δ) (t : Term k Δ) :
    t.rename α = t.subst (Ren.toSubst α) :=
  (Term.subst_id_of (θ := fun x => Var.eta x) (fun _ => rfl) (t.rename α)).symm.trans
    (Term.subst_rename_of (fun _ => rfl) t)

theorem Args.rename_eq_subst {Γ Δ : Scope} {ps : List Parameter} (α : Ren Γ Δ) (ts : Args k Δ ps) :
    ts.rename α = ts.subst (Ren.toSubst α) :=
  (Args.subst_id_of (θ := fun x => Var.eta x) (fun _ => rfl) (ts.rename α)).symm.trans
    (Args.subst_rename_of (fun _ => rfl) ts)

theorem Terms.rename_eq_subst {Γ Δ : Scope} (α : Ren Γ Δ) (ts : Terms k Δ) :
    ts.rename α = ts.subst (Ren.toSubst α) :=
  (Terms.subst_id_of (θ := fun x => Var.eta x) (fun _ => rfl) (ts.rename α)).symm.trans
    (Terms.subst_rename_of (fun _ => rfl) ts)

theorem InstanceArgs.rename_eq_subst {Γ Δ Ξ : Scope} (α : Ren Γ Δ) (as : InstanceArgs k Δ Ξ) :
    as.rename α = as.subst (Ren.toSubst α) :=
  (InstanceArgs.subst_id_of (θ := fun x => Var.eta x) (fun _ => rfl) (as.rename α)).symm.trans
    (InstanceArgs.subst_rename_of (fun _ => rfl) as)

theorem Telescope.rename_eq_subst {Γ Δ : Scope} {ps : List Parameter} (α : Ren Γ Δ)
    (Θ : Telescope k Δ ps) : Θ.rename α = Θ.subst (Ren.toSubst α) :=
  (Telescope.subst_id_of (θ := fun x => Var.eta x) (fun _ => rfl) (Θ.rename α)).symm.trans
    (Telescope.subst_rename_of (fun _ => rfl) Θ)

theorem Telescope.typesAt_rename {Γ Δ : Scope} (α : Ren Γ Δ) {ps : List Parameter}
    (Θ : Telescope k Δ ps) (ts : Args k Δ ps) :
    (Θ.typesAt ts).rename α = (Θ.rename α).typesAt (ts.rename α) := by
  rw [Terms.rename_eq_subst, Telescope.typesAt_subst, ← Telescope.rename_eq_subst,
    ← Args.rename_eq_subst]

theorem Term.weakenClosed_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) (t : Term k []) :
    (t.weakenClosed : Term k Δ).subst θ = t.weakenClosed := by
  rw [Term.weakenClosed, Term.weakenClosed, Term.subst_rename_of (fun _ => rfl),
    Term.rename_eq_subst]
  exact Term.subst_congr (fun x => by cases x) t

/-! ## Substitutions of the First Order as Substitutions of the Second Order

A substitution of the first order is the substitution of the second order that gives each variable
the term it gives it, or the abstraction of the variable it gives it, so that the laws of the
substitutions of the second order hold for it. -/

/-- The value `v` as an abstraction over the variables of the telescope of its entry. -/
def Val.eta {Γ : Scope} {e : Scope.Entry} : Val k Γ e → Term k (Γ.extend e.params.length)
  | .var y => Var.eta y
  | .term t => t

/-- The substitution `σ` of the first order as a substitution of the second order, which gives each
variable the abstraction of its value. -/
def Subst₀.toSubst {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) : Subst k Γ Δ := fun x => (σ x).eta

theorem Subst₀.Swaps.toSubst {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) :
    Subst₀.Swaps σ (fun x => Var.eta x) σ.toSubst Subst₀.id :=
  ⟨fun x y h => by
      have h' : σ x = .var y := h
      show (σ x).eta.subst₀ (Subst₀.liftN _ Subst₀.id) = Var.eta y
      rw [h', Val.eta]
      exact Term.subst₀_id_of (Subst₀.liftN_id_of _ fun _ => rfl) _,
    fun x u h => by
      have h' : σ x = .term u := h
      show (σ x).eta.subst₀ Subst₀.id = u.subst fun x => Var.eta x
      rw [h', Val.eta]
      exact (Term.subst₀_id u).trans (Term.subst_id_of (fun _ => rfl) u).symm⟩

theorem Subst.liftN_eta_id {Γ : Scope} (n : Nat) :
    ∀ {a} (x : Var (Γ.extend n) a), Subst.liftN n (fun x => Var.eta (k := k) x) x = Var.eta x :=
  fun x => (Subst.liftN_eta_of n (α := fun x => x) (fun _ => rfl) x).trans
    (congrArg Var.eta (Ren.liftN_id_of n (fun _ => rfl) x))

theorem Term.subst₀_liftN_eq_subst {Γ Δ : Scope} (n : Nat) (σ : Subst₀ k Γ Δ)
    (t : Term k (Δ.extend n)) :
    t.subst₀ (Subst₀.liftN n σ) = t.subst (Subst.liftN n σ.toSubst) := by
  have h := Term.subst_subst₀_of ((Subst₀.Swaps.toSubst σ).liftN n) t
  rwa [Term.subst_id_of (Subst.liftN_eta_id n),
    Term.subst₀_id_of (σ := Subst₀.liftN n Subst₀.id) (Subst₀.liftN_id_of n fun _ => rfl)] at h

theorem Term.subst₀_eq_subst {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) (t : Term k Δ) :
    t.subst₀ σ = t.subst σ.toSubst := by
  have h := Term.subst_subst₀_of (Subst₀.Swaps.toSubst σ) t
  rwa [Term.subst_id_of fun _ => rfl, Term.subst₀_id_of (σ := Subst₀.id) fun _ => rfl] at h

theorem Args.subst₀_eq_subst {Γ Δ : Scope} {ps : List Parameter} (σ : Subst₀ k Γ Δ)
    (ts : Args k Δ ps) : ts.subst₀ σ = ts.subst σ.toSubst := by
  have h := Args.subst_subst₀_of (Subst₀.Swaps.toSubst σ) ts
  rwa [Args.subst_id_of fun _ => rfl, Args.subst₀_id_of (σ := Subst₀.id) fun _ => rfl] at h

theorem Terms.subst₀_eq_subst {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) :
    (ts : Terms k Δ) → ts.subst₀ σ = ts.subst σ.toSubst
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.subst₀, Terms.subst, Term.subst₀_eq_subst, Terms.subst₀_eq_subst σ ts]

theorem InstanceArgs.subst₀_eq_subst {Γ Δ Ξ : Scope} (σ : Subst₀ k Γ Δ)
    (as : InstanceArgs k Δ Ξ) : as.subst₀ σ = as.subst σ.toSubst := by
  have h := InstanceArgs.subst_subst₀_of (Subst₀.Swaps.toSubst σ) as
  rwa [InstanceArgs.subst_id_of fun _ => rfl,
    InstanceArgs.subst₀_id_of (σ := Subst₀.id) fun _ => rfl] at h

theorem Telescope.subst₀_eq_subst {Γ Δ : Scope} {ps : List Parameter} (σ : Subst₀ k Γ Δ)
    (Θ : Telescope k Δ ps) : Θ.subst₀ σ = Θ.subst σ.toSubst := by
  have h := Telescope.subst_subst₀_of (Subst₀.Swaps.toSubst σ) Θ
  rwa [Telescope.subst_id_of fun _ => rfl,
    Telescope.subst₀_id_of (σ := Subst₀.id) fun _ => rfl] at h

/-! ## Substitutions of the First Order as Renamings

A substitution of the first order that gives each variable a variable renames by these variables. -/

theorem Term.subst₀_eq_rename_of {Γ Δ : Scope} {σ : Subst₀ k Γ Δ} {α : Ren Γ Δ}
    (h : ∀ {a} (x : Var Δ a), σ x = .var (α x)) (t : Term k Δ) : t.subst₀ σ = t.rename α := by
  rw [Term.subst₀_eq_subst, Term.rename_eq_subst_of (θ := σ.toSubst) (fun x => by
    show (σ x).eta = _
    rw [h x]
    rfl)]

theorem Term.subst₀_eq_rename_of_eta {Γ Δ : Scope} {σ : Subst₀ k Γ Δ} {α : Ren Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (σ x).eta = Var.eta (α x)) (t : Term k Δ) :
    t.subst₀ σ = t.rename α := by
  rw [Term.subst₀_eq_subst, Term.rename_eq_subst_of (θ := σ.toSubst) h]

theorem Telescope.subst₀_eq_rename_of_eta {Γ Δ : Scope} {ps : List Parameter} {σ : Subst₀ k Γ Δ}
    {α : Ren Γ Δ} (h : ∀ {a} (x : Var Δ a), (σ x).eta = Var.eta (α x)) (Θ : Telescope k Δ ps) :
    Θ.subst₀ σ = Θ.rename α := by
  rw [Telescope.subst₀_eq_subst, Telescope.rename_eq_subst_of (θ := σ.toSubst) h]

theorem Term.subst₀_rename_eq_rename_of {Γ Δ Ξ : Scope} {σ : Subst₀ k Γ Δ} {α : Ren Δ Ξ}
    {ρ : Ren Γ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ (α x)).eta = Var.eta (ρ x)) (t : Term k Ξ) :
    (t.rename α).subst₀ σ = t.rename ρ :=
  (Term.subst₀_rename_of (σ' := fun x => σ (α x)) (fun _ => rfl) t).trans
    (Term.subst₀_eq_rename_of_eta h t)

theorem Term.subst₀_rename_comm_of {Γ Δ Ξ Ψ : Scope} {σ₁ : Subst₀ k Δ Ξ} {α₁ : Ren Γ Δ}
    {σ₂ : Subst₀ k Γ Ψ} {α₂ : Ren Ψ Ξ} (h : ∀ {a} (x : Var Ξ a), (σ₁ x).rename α₁ = σ₂ (α₂ x))
    (t : Term k Ξ) : (t.subst₀ σ₁).rename α₁ = (t.rename α₂).subst₀ σ₂ :=
  (Term.rename_subst₀_of (σ' := fun x => σ₂ (α₂ x)) h t).trans
    (Term.subst₀_rename_of (fun _ => rfl) t).symm

theorem Telescope.subst₀_rename_comm_of {Γ Δ Ξ Ψ : Scope} {ps : List Parameter}
    {σ₁ : Subst₀ k Δ Ξ} {α₁ : Ren Γ Δ} {σ₂ : Subst₀ k Γ Ψ} {α₂ : Ren Ψ Ξ}
    (h : ∀ {a} (x : Var Ξ a), (σ₁ x).rename α₁ = σ₂ (α₂ x)) (Θ : Telescope k Ξ ps) :
    (Θ.subst₀ σ₁).rename α₁ = (Θ.rename α₂).subst₀ σ₂ :=
  (Telescope.rename_subst₀_of (σ' := fun x => σ₂ (α₂ x)) h Θ).trans
    (Telescope.subst₀_rename_of (fun _ => rfl) Θ).symm

theorem Term.subst₀_single_zero_rename_lift_weaken {Γ : Scope} (B : Term k (.var :: Γ)) :
    (B.rename (Ren.lift Ren.weaken)).subst₀ (Subst₀.single (.var₀ .zero)) = B := by
  rw [Term.subst₀_rename_of (σ' := fun x => Subst₀.single (.var₀ .zero) (Ren.lift Ren.weaken x))
    (fun _ => rfl), Term.subst₀_eq_subst]
  exact Term.subst_id_of (fun x => by cases x <;> rfl) B

/-- A motive that does not depend on the term it eliminates, at a term, is the motive.

ADE: [`wk1-sgSubst`][ADE], in `Definition/Untyped/Properties.agda`. -/
theorem Term.subst₀_single_rename_weaken {Γ : Scope} (C t : Term k Γ) :
    (C.rename Ren.weaken).subst₀ (Subst₀.single t) = C :=
  (Term.subst₀_rename_of (σ := Subst₀.single t) (α := Ren.weaken) (σ' := Subst₀.id)
    (fun _ => rfl) C).trans (Term.subst₀_id C)

/-! ## Contexts

A context extended by a telescope has the entries of both. -/

theorem Context.size_append {k : Nat} :
    {Γ : Scope} → {ps : List Parameter} → (ctx : Context k Γ) → (Θ : Telescope k Γ ps) →
      (ctx.append Θ).size = ctx.size + ps.length
  | _, [], _, .nil => rfl
  | _, _ :: _, ctx, .cons _ _ A Θ =>
    (Context.size_append (ctx.var A) Θ).trans (by simp only [Context.size, List.length_cons]; omega)

/-! ## Arguments of an Instance Under New Variables

The arguments of an instance weakened past the variables that a telescope binds are renamed as they
are, and are given back by the arguments of the telescope. -/

theorem InstanceArgs.rename_liftN_weakenN {Γ Γ' Δ : Scope} (α : Ren Γ' Γ) (n : Nat)
    (as : InstanceArgs k Γ Δ) :
    (as.rename (Ren.weakenN n)).rename (Ren.liftN n α) = (as.rename α).rename (Ren.weakenN n) :=
  (InstanceArgs.rename_rename_of (α₃ := fun x => (α x).weakenN n)
    (fun x => Ren.liftN_weakenN n α x) as).trans
    (InstanceArgs.rename_rename_of (fun _ => rfl) as).symm

theorem InstanceArgs.rename_weakenN_instantiate {Γ Δ : Scope} {ps : List Parameter}
    (as : InstanceArgs k Γ Δ) (ts : Args k Γ ps) :
    (as.rename (Ren.weakenN ps.length)).subst₀ ts.toSubst₀ = as :=
  (InstanceArgs.subst₀_rename_of (σ' := Subst₀.id) (fun x => Args.toSubst₀_weakenN ts x) as).trans
    (InstanceArgs.subst₀_id_of (fun _ => rfl) as)

end Sic.Core
