module

public import Sic.Core.Substitution
public import Sic.Core.Syntax.LevelEquiv
import Sic.Core.Substitution.Composition

/-!
# Instantiation of the Levels

This module states the laws of the instantiation `[l̄' / l̄]` of the level variables of annex 09 of
RFC 36: it replaces levels only, so that it commutes with the renamings and the substitutions, and
the instantiations compose; the instance of a declaration of the signature at levels; a variable
declared in a context is declared, with its type instantiated, in the context instantiated.

ADE have no instantiation of level variables: their levels are terms, which their substitutions
replace as any other term.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Levels

The instantiation of the level variables replaces levels only, so that it commutes with the
renamings and the substitutions, and the instantiations compose. -/

/-- The value of a level whose variables are replaced is its value under the values of the levels
that replace them.
RFC: `\mathsf{instance}_l` -/
theorem Level.value_subst {k k' : Nat} (ls' : Fin k → Level k') (ρ : Fin k' → Nat) :
    ∀ l : Level k, (l.subst ls').value ρ = l.value fun i => (ls' i).value ρ
  | .zero => rfl
  | .succ l => congrArg (· + 1) (Level.value_subst ls' ρ l)
  | .max l₁ l₂ => by
    simp only [Level.subst, Level.value, Level.value_subst ls' ρ l₁, Level.value_subst ls' ρ l₂]
  | .var _ => rfl

/-- The value `v` in which the levels `ls'` replace the level variables. -/
def Val.substLevels {k' : Nat} {Γ : Scope} {a : Scope.Entry} (ls' : Fin k → Level k') :
    Val k Γ a → Val k' Γ a
  | .var x => .var x
  | .term t => .term (t.substLevels ls')

/-- Replacing the level variables by `ls₁` then by `ls₂` is replacing them by their composition.
RFC: `\mathsf{comp}_l.l` -/
theorem Level.subst_subst {k' k'' : Nat} (ls₁ : Fin k → Level k') (ls₂ : Fin k' → Level k'') :
    ∀ l : Level k, (l.subst ls₁).subst ls₂ = l.subst fun i => (ls₁ i).subst ls₂
  | .zero => rfl
  | .succ l => congrArg Level.succ (Level.subst_subst ls₁ ls₂ l)
  | .max l₁ l₂ => by rw [Level.subst, Level.subst, Level.subst, Level.subst_subst ls₁ ls₂ l₁,
      Level.subst_subst ls₁ ls₂ l₂]
  | .var _ => rfl

mutual

theorem Term.substLevels_rename {k' : Nat} {Γ Δ : Scope} (ls' : Fin k → Level k') (α : Ren Γ Δ) :
    (t : Term k Δ) → (t.rename α).substLevels ls' = (t.substLevels ls').rename α
  | .var x ts => by
    rw [Term.rename, Term.substLevels, Term.substLevels, Term.rename,
      Args.substLevels_rename ls' α ts]
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by
    rw [Term.rename, Term.substLevels, Term.substLevels, Term.rename,
      InstanceArgs.substLevels_rename ls' α as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.rename, Term.substLevels, Term.substLevels, Term.rename,
      InstanceArgs.substLevels_rename ls' α as, Terms.substLevels_rename ls' α ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.rename, Term.substLevels, Term.substLevels, Term.rename,
      InstanceArgs.substLevels_rename ls' α as, Term.substLevels_rename ls' α t,
      Motives.substLevels_rename ls' α Cs, Branches.substLevels_rename ls' α us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.rename, Term.substLevels, Term.substLevels, Term.rename,
      InstanceArgs.substLevels_rename ls' α as, Term.substLevels_rename ls' α t,
      Terms.substLevels_rename ls' α bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.rename, Term.substLevels, Term.substLevels, Term.rename,
      InstanceArgs.substLevels_rename ls' α as, Terms.substLevels_rename ls' α ss,
      States.substLevels_rename ls' α Ss, DestructorBranches.substLevels_rename ls' α vs]
  | .equality s l A t u => by
    rw [Term.rename, Term.substLevels, Term.substLevels, Term.rename,
      Term.substLevels_rename ls' α A, Term.substLevels_rename ls' α t,
      Term.substLevels_rename ls' α u]
  | .refl s l A t => by
    rw [Term.rename, Term.substLevels, Term.substLevels, Term.rename,
      Term.substLevels_rename ls' α A, Term.substLevels_rename ls' α t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.rename, Term.substLevels, Term.substLevels, Term.rename,
      Term.substLevels_rename ls' α A, Term.substLevels_rename ls' α t₁,
      Term.substLevels_rename ls' α t₂, Term.substLevels_rename ls' (Ren.liftN 1 α) C,
      Term.substLevels_rename ls' α t, Term.substLevels_rename ls' α u]
  | .propExt l A B t u => by
    rw [Term.rename, Term.substLevels, Term.substLevels, Term.rename,
      Term.substLevels_rename ls' α A, Term.substLevels_rename ls' α B,
      Term.substLevels_rename ls' (Ren.liftN 1 α) t, Term.substLevels_rename ls' (Ren.liftN 1 α) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.rename, Term.substLevels, Term.substLevels, Term.rename,
      Term.substLevels_rename ls' α T₁, Term.substLevels_rename ls' α T₂,
      Term.substLevels_rename ls' α t, Terms.substLevels_rename ls' α ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.rename, Term.substLevels, Term.substLevels, Term.rename,
      InstanceArgs.substLevels_rename ls' α as, Term.substLevels_rename ls' α t₁,
      Term.substLevels_rename ls' α t₂,
        Terms.substLevels_rename ls' (Ren.liftN 2 (Ren.liftN nv α)) As,
      Term.substLevels_rename ls' α t, DestructorBranches.substLevels_rename ls' α gs]

theorem Args.substLevels_rename {k' : Nat} {Γ Δ : Scope} {a : List Parameter}
    (ls' : Fin k → Level k') (α : Ren Γ Δ) : (ts : Args k Δ a) → (ts.rename α).substLevels ls'
      = (ts.substLevels ls').rename α
  | .nil => rfl
  | .cons t ts => by
    rw [Args.rename, Args.substLevels, Args.substLevels, Args.rename,
      Term.substLevels_rename ls' α t, Args.substLevels_rename ls' α ts]

theorem InstanceArgs.substLevels_rename {k' : Nat} {Γ Δ Ξ : Scope} (ls' : Fin k → Level k')
    (α : Ren Γ Δ) :
    (as : InstanceArgs k Δ Ξ) → (as.rename α).substLevels ls' = (as.substLevels ls').rename α
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.rename, InstanceArgs.substLevels, InstanceArgs.substLevels,
      InstanceArgs.rename, InstanceArgs.substLevels_rename ls' α as, Term.substLevels_rename]

theorem Terms.substLevels_rename {k' : Nat} {Γ Δ : Scope} (ls' : Fin k → Level k')
    (α : Ren Γ Δ) :
    (ts : Terms k Δ) → (ts.rename α).substLevels ls' = (ts.substLevels ls').rename α
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.rename, Terms.substLevels, Terms.substLevels, Terms.rename,
      Terms.substLevels_rename ls' α ts, Term.substLevels_rename]

theorem Motives.substLevels_rename {k' : Nat} {Γ Δ : Scope} (ls' : Fin k → Level k')
    (α : Ren Γ Δ) :
    (Cs : Motives k Δ) → (Cs.rename α).substLevels ls' = (Cs.substLevels ls').rename α
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.rename, Motives.substLevels, Motives.substLevels, Motives.rename,
      Motives.substLevels_rename ls' α Cs, Term.substLevels_rename]

theorem Branches.substLevels_rename {k' : Nat} {Γ Δ : Scope} (ls' : Fin k → Level k')
    (α : Ren Γ Δ) :
    (us : Branches k Δ) → (us.rename α).substLevels ls' = (us.substLevels ls').rename α
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.rename, Branches.substLevels, Branches.substLevels, Branches.rename,
      Branches.substLevels_rename ls' α us, Term.substLevels_rename]

theorem Telescope.substLevels_rename {k' : Nat} {Γ Δ : Scope} {ps : List Parameter}
    (ls' : Fin k → Level k') (α : Ren Γ Δ) :
    (Θ : Telescope k Δ ps) → (Θ.rename α).substLevels ls' = (Θ.substLevels ls').rename α
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.rename, Telescope.substLevels, Telescope.substLevels, Telescope.rename,
      Telescope.substLevels_rename ls' (Ren.lift α) Θ, Term.substLevels_rename]

theorem Destructors.substLevels_rename {k' : Nat} {Γ Δ : Scope} (ls' : Fin k → Level k')
    (α : Ren Γ Δ) :
    {ns : List Name} → (ds : Destructors k Δ ns) →
      (ds.rename α).substLevels ls' = (ds.substLevels ls').rename α
  | _, .nil => rfl
  | _, .cons p q ς Θ _ B κ ψ ds => by
    rw [Destructors.rename, Destructors.substLevels, Destructors.substLevels, Destructors.rename,
      Destructors.substLevels_rename ls' (Ren.lift α) ds, Telescope.substLevels_rename,
      Term.substLevels_rename]

theorem Destructors.resultSort_substLevels {k' : Nat} (ls' : Fin k → Level k') :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) → (d : Name) →
      (ds.substLevels ls').resultSort d = (ds.resultSort d).map (Universe.substLevels ls')
  | _, _, .nil, _ => rfl
  | _, d' :: _, .cons _ _ _ _ _ _ _ _ ds, d => by
    simp only [Destructors.substLevels, Destructors.resultSort]
    split
    · rfl
    · exact Destructors.resultSort_substLevels ls' ds d

theorem States.substLevels_rename {k' : Nat} {Γ Δ : Scope} (ls' : Fin k → Level k')
    (α : Ren Γ Δ) :
    (Ss : States k Δ) → (Ss.rename α).substLevels ls' = (Ss.substLevels ls').rename α
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.rename, States.substLevels, States.substLevels, States.rename,
      States.substLevels_rename ls' α Ss, Telescope.substLevels_rename]

theorem DestructorBranches.substLevels_rename {k' : Nat} {Γ Δ : Scope} (ls' : Fin k → Level k')
    (α : Ren Γ Δ) :
    (vs : DestructorBranches k Δ) → (vs.rename α).substLevels ls' = (vs.substLevels ls').rename α
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.rename, DestructorBranches.substLevels, DestructorBranches.substLevels,
      DestructorBranches.rename,
      DestructorBranches.substLevels_rename ls' α vs, Term.substLevels_rename]

end

theorem Val.substLevels_rename {k' : Nat} {Γ Δ : Scope} {a : Scope.Entry} (ls' : Fin k → Level k')
    (α : Ren Γ Δ) : (v : Val k Δ a) → (v.rename α).substLevels ls' = (v.substLevels ls').rename α
  | .var _ => rfl
  | .term t => congrArg Val.term (Term.substLevels_rename ls' α t)

theorem Subst₀.lift_substLevels_of {k' : Nat} {Γ Δ : Scope} {b : Scope.Entry}
    {ls' : Fin k → Level k'} {σ : Subst₀ k Γ Δ} {σ' : Subst₀ k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (σ x).substLevels ls' = σ' x) :
    ∀ {a} (x : Var (b :: Δ) a), (Subst₀.lift σ x).substLevels ls' = Subst₀.lift σ' x
  | _, .zero => rfl
  | _, .succ x => (Val.substLevels_rename ls' _ (σ x)).trans (congrArg _ (h x))

theorem Subst₀.liftN_substLevels_of {k' : Nat} {Γ Δ : Scope} :
    ∀ (n : Nat) {ls' : Fin k → Level k'} {σ : Subst₀ k Γ Δ} {σ' : Subst₀ k' Γ Δ},
      (∀ {a} (x : Var Δ a), (σ x).substLevels ls' = σ' x) →
      ∀ {a} (x : Var (Δ.extend n) a), (Subst₀.liftN n σ x).substLevels ls' = Subst₀.liftN n σ' x
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Subst₀.liftN_substLevels_of (Γ := .var :: Γ) (Δ := .var :: Δ) n
      (Subst₀.lift_substLevels_of h)

mutual

/-- The instantiation of the level variables commutes with the substitutions of the first order,
whose terms it instantiates.
RFC: `\mathsf{comm}_{l\sigma}.t` -/
theorem Term.substLevels_subst₀_of {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {σ : Subst₀ k Γ Δ} {σ' : Subst₀ k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (σ x).substLevels ls' = σ' x) :
    (t : Term k Δ) → (t.subst₀ σ).substLevels ls' = (t.substLevels ls').subst₀ σ'
  | .var x ts => by
    rw [Term.subst₀_var, Term.substLevels, Term.subst₀_var, ← h x,
      ← Args.substLevels_subst₀_of h ts]
    cases σ x <;> rfl
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by
    rw [Term.subst₀, Term.substLevels, Term.substLevels, Term.subst₀,
      InstanceArgs.substLevels_subst₀_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.subst₀, Term.substLevels, Term.substLevels, Term.subst₀,
      InstanceArgs.substLevels_subst₀_of h as, Terms.substLevels_subst₀_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.subst₀, Term.substLevels, Term.substLevels, Term.subst₀,
      InstanceArgs.substLevels_subst₀_of h as, Term.substLevels_subst₀_of h t,
      Motives.substLevels_subst₀_of h Cs, Branches.substLevels_subst₀_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.subst₀, Term.substLevels, Term.substLevels, Term.subst₀,
      InstanceArgs.substLevels_subst₀_of h as, Term.substLevels_subst₀_of h t,
      Terms.substLevels_subst₀_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.subst₀, Term.substLevels, Term.substLevels, Term.subst₀,
      InstanceArgs.substLevels_subst₀_of h as, Terms.substLevels_subst₀_of h ss,
      States.substLevels_subst₀_of h Ss, DestructorBranches.substLevels_subst₀_of h vs]
  | .equality s l A t u => by
    rw [Term.subst₀, Term.substLevels, Term.substLevels, Term.subst₀,
      Term.substLevels_subst₀_of h A, Term.substLevels_subst₀_of h t,
      Term.substLevels_subst₀_of h u]
  | .refl s l A t => by
    rw [Term.subst₀, Term.substLevels, Term.substLevels, Term.subst₀,
      Term.substLevels_subst₀_of h A, Term.substLevels_subst₀_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.subst₀, Term.substLevels, Term.substLevels, Term.subst₀,
      Term.substLevels_subst₀_of h A, Term.substLevels_subst₀_of h t₁,
      Term.substLevels_subst₀_of h t₂,
      Term.substLevels_subst₀_of (Subst₀.liftN_substLevels_of _ h) C,
      Term.substLevels_subst₀_of h t, Term.substLevels_subst₀_of h u]
  | .propExt l A B t u => by
    rw [Term.subst₀, Term.substLevels, Term.substLevels, Term.subst₀,
      Term.substLevels_subst₀_of h A, Term.substLevels_subst₀_of h B,
      Term.substLevels_subst₀_of (Subst₀.liftN_substLevels_of _ h) t,
      Term.substLevels_subst₀_of (Subst₀.liftN_substLevels_of _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.subst₀, Term.substLevels, Term.substLevels, Term.subst₀,
      Term.substLevels_subst₀_of h T₁, Term.substLevels_subst₀_of h T₂,
      Term.substLevels_subst₀_of h t, Terms.substLevels_subst₀_of h ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.subst₀, Term.substLevels, Term.substLevels, Term.subst₀,
      InstanceArgs.substLevels_subst₀_of h as, Term.substLevels_subst₀_of h t₁,
      Term.substLevels_subst₀_of h t₂,
      Terms.substLevels_subst₀_of
        (Subst₀.liftN_substLevels_of _ (Subst₀.liftN_substLevels_of _ h)) As,
      Term.substLevels_subst₀_of h t, DestructorBranches.substLevels_subst₀_of h gs]

theorem Args.substLevels_subst₀_of {k' : Nat} {Γ Δ : Scope} {a : List Parameter}
    {ls' : Fin k → Level k'} {σ : Subst₀ k Γ Δ} {σ' : Subst₀ k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (σ x).substLevels ls' = σ' x) :
    (ts : Args k Δ a) → (ts.subst₀ σ).substLevels ls' = (ts.substLevels ls').subst₀ σ'
  | .nil => rfl
  | .cons t ts => by
    rw [Args.subst₀, Args.substLevels, Args.substLevels, Args.subst₀,
      Term.substLevels_subst₀_of h t, Args.substLevels_subst₀_of h ts]

theorem InstanceArgs.substLevels_subst₀_of {k' : Nat} {Γ Δ Ξ : Scope} {ls' : Fin k → Level k'}
    {σ : Subst₀ k Γ Δ} {σ' : Subst₀ k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (σ x).substLevels ls' = σ' x) :
    (as : InstanceArgs k Δ Ξ) → (as.subst₀ σ).substLevels ls' = (as.substLevels ls').subst₀ σ'
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.subst₀, InstanceArgs.substLevels, InstanceArgs.substLevels,
      InstanceArgs.subst₀, InstanceArgs.substLevels_subst₀_of h as,
      Term.substLevels_subst₀_of (Subst₀.liftN_substLevels_of _ h) B]

theorem Terms.substLevels_subst₀_of {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {σ : Subst₀ k Γ Δ} {σ' : Subst₀ k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (σ x).substLevels ls' = σ' x) :
    (ts : Terms k Δ) → (ts.subst₀ σ).substLevels ls' = (ts.substLevels ls').subst₀ σ'
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.subst₀, Terms.substLevels, Terms.substLevels,
      Terms.subst₀, Terms.substLevels_subst₀_of h ts,
      Term.substLevels_subst₀_of h t]

theorem Motives.substLevels_subst₀_of {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {σ : Subst₀ k Γ Δ} {σ' : Subst₀ k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (σ x).substLevels ls' = σ' x) :
    (Cs : Motives k Δ) → (Cs.subst₀ σ).substLevels ls' = (Cs.substLevels ls').subst₀ σ'
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.subst₀, Motives.substLevels, Motives.substLevels,
      Motives.subst₀, Motives.substLevels_subst₀_of h Cs,
      Term.substLevels_subst₀_of
        (Subst₀.liftN_substLevels_of _ (Subst₀.liftN_substLevels_of _ h)) C]

theorem Branches.substLevels_subst₀_of {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {σ : Subst₀ k Γ Δ} {σ' : Subst₀ k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (σ x).substLevels ls' = σ' x) :
    (us : Branches k Δ) → (us.subst₀ σ).substLevels ls' = (us.substLevels ls').subst₀ σ'
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.subst₀, Branches.substLevels, Branches.substLevels,
      Branches.subst₀, Branches.substLevels_subst₀_of h us,
      Term.substLevels_subst₀_of
        (Subst₀.liftN_substLevels_of _
          (Subst₀.liftN_substLevels_of _ (Subst₀.liftN_substLevels_of _ h))) u]

/-- The instantiation of the level variables of a telescope commutes with the substitutions of the
first order.
RFC: `\mathsf{comm}_{l\sigma}.\Theta` -/
theorem Telescope.substLevels_subst₀_of {k' : Nat} {Γ Δ : Scope} {ps : List Parameter}
    {ls' : Fin k → Level k'} {σ : Subst₀ k Γ Δ} {σ' : Subst₀ k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (σ x).substLevels ls' = σ' x) :
    (Θ : Telescope k Δ ps) → (Θ.subst₀ σ).substLevels ls' = (Θ.substLevels ls').subst₀ σ'
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.subst₀, Telescope.substLevels, Telescope.substLevels,
      Telescope.subst₀, Telescope.substLevels_subst₀_of (Subst₀.lift_substLevels_of h) Θ,
      Term.substLevels_subst₀_of h A]

theorem States.substLevels_subst₀_of {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {σ : Subst₀ k Γ Δ} {σ' : Subst₀ k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (σ x).substLevels ls' = σ' x) :
    (Ss : States k Δ) → (Ss.subst₀ σ).substLevels ls' = (Ss.substLevels ls').subst₀ σ'
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.subst₀, States.substLevels, States.substLevels,
      States.subst₀, States.substLevels_subst₀_of h Ss,
      Telescope.substLevels_subst₀_of (Subst₀.liftN_substLevels_of _ h) S]

theorem DestructorBranches.substLevels_subst₀_of {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {σ : Subst₀ k Γ Δ} {σ' : Subst₀ k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (σ x).substLevels ls' = σ' x) :
    (vs : DestructorBranches k Δ) → (vs.subst₀ σ).substLevels ls' = (vs.substLevels ls').subst₀ σ'
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.subst₀, DestructorBranches.substLevels, DestructorBranches.substLevels,
      DestructorBranches.subst₀, DestructorBranches.substLevels_subst₀_of h vs,
      Term.substLevels_subst₀_of
        (Subst₀.liftN_substLevels_of _ (Subst₀.liftN_substLevels_of _
          (Subst₀.liftN_substLevels_of _ h))) v]

end

theorem Term.substLevels_subst₀_single {k' : Nat} {Γ : Scope} (B : Term k (.var :: Γ))
    {t : Term k Γ} {ls' : Fin k → Level k'} :
    (B.subst₀ (Subst₀.single t)).substLevels ls' =
      (B.substLevels ls').subst₀ (Subst₀.single (t.substLevels ls')) :=
  Term.substLevels_subst₀_of (fun x => by cases x <;> rfl) B

theorem Telescope.substLevels_subst₀_single {k' : Nat} {Γ : Scope} {ps : List Parameter}
    (Θ : Telescope k (.var :: Γ) ps) {t : Term k Γ} {ls' : Fin k → Level k'} :
    (Θ.subst₀ (Subst₀.single t)).substLevels ls' =
      (Θ.substLevels ls').subst₀ (Subst₀.single (t.substLevels ls')) :=
  Telescope.substLevels_subst₀_of (fun x => by cases x <;> rfl) Θ

theorem Telescope.typesAt_substLevels {k' : Nat} (ls' : Fin k → Level k') {Γ : Scope} :
    {ps : List Parameter} → (Θ : Telescope k Γ ps) → (ts : Args k Γ ps) →
      (Θ.typesAt ts).substLevels ls' = (Θ.substLevels ls').typesAt (ts.substLevels ls')
  | [], .nil, .nil => rfl
  | _ :: _, .cons _ _ A Θ, .cons t ts => by
    rw [Telescope.typesAt, Terms.substLevels,
      Telescope.typesAt_substLevels ls' (Θ.subst₀ (Subst₀.single t)) ts,
      Telescope.substLevels_subst₀_single Θ]
    rfl

/-- `B[t̄ / Θ][l̄' / l̄] = B[l̄' / l̄][t̄[l̄' / l̄] / Θ]`.
RFC: `\mathsf{comm}_l.\bar t` -/
theorem Term.substLevels_instantiate {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    {ps : List Parameter} → (B : Term k (Γ.extend ps.length)) → (ts : Args k Γ ps) →
      (B.instantiate ts).substLevels ls' = (B.substLevels ls').instantiate (ts.substLevels ls')
  | [], _, .nil => rfl
  | _ :: ps, B, .cons t ts => by
    show (Term.instantiate (B.subst₀ (Subst₀.liftN ps.length (Subst₀.single t)))
        ts).substLevels ls' =
      Term.instantiate ((B.substLevels ls').subst₀
        (Subst₀.liftN ps.length (Subst₀.single (t.substLevels ls')))) (ts.substLevels ls')
    rw [Term.substLevels_instantiate ls']
    congr 1
    exact Term.substLevels_subst₀_of (Subst₀.liftN_substLevels_of ps.length (ls' := ls')
      (σ := Subst₀.single t) (σ' := Subst₀.single (t.substLevels ls'))
      fun x => by cases x <;> rfl) B

/-- The motive of a recursor, at the arguments that vary and at a term, commutes with a
substitution of the levels. -/
theorem Term.motiveAt_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k')
    {ps : List Parameter} (C : Term k ((Γ.extend ps.length).extend 1)) (bs : Args k Γ ps)
    (t : Term k Γ) :
    (C.motiveAt bs t).substLevels ls' =
      (C.substLevels ls').motiveAt (bs.substLevels ls') (t.substLevels ls') := by
  let p₀ : Parameter := ⟨Grade.one, Grade.one⟩
  show (Term.instantiate (Term.instantiate (ps := [p₀]) C
      (.cons (t.rename (Ren.weakenN ps.length)) .nil)) bs).substLevels ls' =
    Term.instantiate (Term.instantiate (ps := [p₀]) (C.substLevels ls')
      (.cons ((t.substLevels ls').rename (Ren.weakenN ps.length)) .nil)) (bs.substLevels ls')
  rw [Term.substLevels_instantiate, Term.substLevels_instantiate]
  simp only [Args.substLevels, Term.substLevels_rename]

/-- The relation of a coinduction, at the arguments that vary and at two terms, commutes with a
substitution of the levels. -/
theorem Term.relationAt_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k')
    {ps : List Parameter} (A : Term k ((Γ.extend ps.length).extend 2)) (bs : Args k Γ ps)
    (t₁ t₂ : Term k Γ) :
    (A.relationAt bs t₁ t₂).substLevels ls' =
      (A.substLevels ls').relationAt (bs.substLevels ls') (t₁.substLevels ls')
        (t₂.substLevels ls') := by
  let p₀ : Parameter := ⟨Grade.one, Grade.one⟩
  show (Term.instantiate (Term.instantiate (ps := [p₀, p₀]) A
      (.cons (t₁.rename (Ren.weakenN ps.length))
        (.cons (t₂.rename (Ren.weakenN ps.length)) .nil))) bs).substLevels ls' =
    Term.instantiate (Term.instantiate (ps := [p₀, p₀]) (A.substLevels ls')
      (.cons ((t₁.substLevels ls').rename (Ren.weakenN ps.length))
        (.cons ((t₂.substLevels ls').rename (Ren.weakenN ps.length)) .nil))) (bs.substLevels ls')
  rw [Term.substLevels_instantiate, Term.substLevels_instantiate]
  simp only [Args.substLevels, Term.substLevels_rename]

/-- `Θ[t̄ / x̄][l̄' / l̄] = Θ[l̄' / l̄][t̄[l̄' / l̄] / x̄]`, for a telescope over `n` new variables
at as many terms. -/
theorem Telescope.instantiateTerms_substLevels {k' : Nat} {Γ : Scope} {ps : List Parameter}
    (ls' : Fin k → Level k') :
    {n : Nat} → (Θ : Telescope k (Γ.extend n) ps) → (ts : Terms k Γ) →
      (Θ.substLevels ls').instantiateTerms (ts.substLevels ls') =
        (Θ.instantiateTerms ts).map (·.substLevels ls')
  | 0, _, .nil => rfl
  | 0, _, .cons _ _ => rfl
  | _ + 1, _, .nil => rfl
  | n + 1, Θ, .cons t ts => by
    show Telescope.instantiateTerms ((Θ.substLevels ls').subst₀
        (Subst₀.liftN n (Subst₀.single (t.substLevels ls')))) (ts.substLevels ls') = _
    erw [← Telescope.substLevels_subst₀_of (Subst₀.liftN_substLevels_of n (ls' := ls')
      (σ := Subst₀.single t) (σ' := Subst₀.single (t.substLevels ls'))
      fun x => by cases x <;> rfl) Θ]
    exact Telescope.instantiateTerms_substLevels ls' _ ts

/-- The arguments that vary of the arguments of an instance, followed by the terms `t̄`, commute
with the instantiation of the levels. -/
theorem InstanceArgs.varyingTerms_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    {Ξ : Scope} → (n : Nat) → (as : InstanceArgs k Γ Ξ) → (ts : Terms k Γ) →
      (as.substLevels ls').varyingTerms n (ts.substLevels ls') =
        (as.varyingTerms n ts).substLevels ls'
  | _, 0, .nil, _ => rfl
  | _, 0, .snoc _ _, _ => rfl
  | _, _ + 1, .nil, _ => rfl
  | _, n + 1, .snoc (e := .var) as B, ts =>
    InstanceArgs.varyingTerms_substLevels ls' n as (.cons B ts)
  | _, _ + 1, .snoc (e := .secondOrder _ _) _ _, _ => rfl

/-- The arguments that vary of a term commute with the instantiation of the levels, which keeps its
form. -/
theorem Term.varyingTerms_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') (n : Nat) :
    (T : Term k Γ) → (T.substLevels ls').varyingTerms n = (T.varyingTerms n).substLevels ls'
  | .inst _ _ _ _ as => InstanceArgs.varyingTerms_substLevels ls' n as .nil
  | .var .. | .sort .. | .const .. | .ctor .. | .recursor .. | .obs .. | .corec .. | .equality ..
  | .refl .. | .transp .. | .propExt .. | .proj .. | .coind .. => rfl

theorem Term.IsInst.substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    {T : Term k Γ} → T.IsInst → (T.substLevels ls').IsInst
  | .inst .., _ => trivial

theorem Universe.substLevels_substLevels {k' k'' : Nat} (ls₁ : Fin k → Level k')
    (ls₂ : Fin k' → Level k'') (κ : Universe k) :
    (κ.substLevels ls₁).substLevels ls₂ = κ.substLevels fun i => (ls₁ i).subst ls₂ := by
  simp only [Universe.substLevels, Level.subst_subst]

mutual

/-- Instantiating the level variables by `ls₁` then by `ls₂` is instantiating them by their
composition.
RFC: `\mathsf{comp}_l.t` -/
theorem Term.substLevels_substLevels {k' k'' : Nat} {Γ : Scope} (ls₁ : Fin k → Level k')
    (ls₂ : Fin k' → Level k'') :
    (t : Term k Γ) → (t.substLevels ls₁).substLevels ls₂ = t.substLevels fun i => (ls₁ i).subst ls₂
  | .var x ts => by
    rw [Term.substLevels, Term.substLevels, Term.substLevels,
      Args.substLevels_substLevels ls₁ ls₂ ts]
  | .sort κ => by
    simp only [Term.substLevels, Universe.substLevels, Level.subst_subst]
  | .const c qs ls ps => by
    simp only [Term.substLevels, List.map_map, Function.comp_def, Level.subst_subst]
  | .inst D qs ls ps as => by
    simp only [Term.substLevels, List.map_map, Function.comp_def, Level.subst_subst,
      InstanceArgs.substLevels_substLevels ls₁ ls₂ as]
  | .ctor D qs ls ps as c ts => by
    simp only [Term.substLevels, List.map_map, Function.comp_def, Level.subst_subst,
      InstanceArgs.substLevels_substLevels ls₁ ls₂ as, Terms.substLevels_substLevels ls₁ ls₂ ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    simp only [Term.substLevels, Universe.substLevels, List.map_map, Function.comp_def,
      Level.subst_subst,
      InstanceArgs.substLevels_substLevels ls₁ ls₂ as, Term.substLevels_substLevels ls₁ ls₂ t,
      Motives.substLevels_substLevels ls₁ ls₂ Cs, Branches.substLevels_substLevels ls₁ ls₂ us]
  | .obs D qs ls ps as t d bs => by
    simp only [Term.substLevels, List.map_map, Function.comp_def, Level.subst_subst,
      InstanceArgs.substLevels_substLevels ls₁ ls₂ as, Term.substLevels_substLevels ls₁ ls₂ t,
      Terms.substLevels_substLevels ls₁ ls₂ bs]
  | .corec r D qs ls ps as ss Ss vs => by
    simp only [Term.substLevels, List.map_map, Function.comp_def, Level.subst_subst,
      InstanceArgs.substLevels_substLevels ls₁ ls₂ as, Terms.substLevels_substLevels ls₁ ls₂ ss,
      States.substLevels_substLevels ls₁ ls₂ Ss, DestructorBranches.substLevels_substLevels
          ls₁ ls₂ vs]
  | .equality s l A t u => by
    simp only [Term.substLevels, Level.subst_subst, Term.substLevels_substLevels ls₁ ls₂ A,
      Term.substLevels_substLevels ls₁ ls₂ t, Term.substLevels_substLevels ls₁ ls₂ u]
  | .refl s l A t => by
    simp only [Term.substLevels, Level.subst_subst, Term.substLevels_substLevels ls₁ ls₂ A,
      Term.substLevels_substLevels ls₁ ls₂ t]
  | .transp A t₁ t₂ C κ t u => by
    simp only [Term.substLevels, Universe.substLevels, Level.subst_subst,
      Term.substLevels_substLevels ls₁ ls₂ A,
      Term.substLevels_substLevels ls₁ ls₂ t₁, Term.substLevels_substLevels ls₁ ls₂ t₂,
      Term.substLevels_substLevels ls₁ ls₂ C, Term.substLevels_substLevels ls₁ ls₂ t,
      Term.substLevels_substLevels ls₁ ls₂ u]
  | .propExt l A B t u => by
    simp only [Term.substLevels, Level.subst_subst, Term.substLevels_substLevels ls₁ ls₂ A,
      Term.substLevels_substLevels ls₁ ls₂ B, Term.substLevels_substLevels ls₁ ls₂ t,
      Term.substLevels_substLevels ls₁ ls₂ u]
  | .proj ζ T₁ T₂ t ts => by
    simp only [Term.substLevels, Term.substLevels_substLevels ls₁ ls₂ T₁,
      Term.substLevels_substLevels ls₁ ls₂ T₂, Term.substLevels_substLevels ls₁ ls₂ t,
      Terms.substLevels_substLevels ls₁ ls₂ ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    simp only [Term.substLevels, List.map_map, Function.comp_def, Level.subst_subst,
      InstanceArgs.substLevels_substLevels ls₁ ls₂ as, Term.substLevels_substLevels ls₁ ls₂ t₁,
      Term.substLevels_substLevels ls₁ ls₂ t₂, Terms.substLevels_substLevels ls₁ ls₂ As,
      Term.substLevels_substLevels ls₁ ls₂ t, DestructorBranches.substLevels_substLevels ls₁ ls₂ gs]

theorem Args.substLevels_substLevels {k' k'' : Nat} {Γ : Scope} {a : List Parameter}
    (ls₁ : Fin k → Level k') (ls₂ : Fin k' → Level k'') :
    (ts : Args k Γ a) → (ts.substLevels ls₁).substLevels ls₂
      = ts.substLevels fun i => (ls₁ i).subst ls₂
  | .nil => rfl
  | .cons t ts => by
    rw [Args.substLevels, Args.substLevels, Args.substLevels,
      Term.substLevels_substLevels ls₁ ls₂ t,
      Args.substLevels_substLevels ls₁ ls₂ ts]

theorem InstanceArgs.substLevels_substLevels {k' k'' : Nat} {Γ Δ : Scope} (ls₁ : Fin k → Level k')
    (ls₂ : Fin k' → Level k'') :
    (as : InstanceArgs k Γ Δ) →
      (as.substLevels ls₁).substLevels ls₂ = as.substLevels fun i => (ls₁ i).subst ls₂
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.substLevels, InstanceArgs.substLevels, InstanceArgs.substLevels,
      InstanceArgs.substLevels_substLevels ls₁ ls₂ as, Term.substLevels_substLevels ls₁ ls₂ B]

theorem Terms.substLevels_substLevels {k' k'' : Nat} {Γ : Scope} (ls₁ : Fin k → Level k')
    (ls₂ : Fin k' → Level k'') :
    (ts : Terms k Γ) →
      (ts.substLevels ls₁).substLevels ls₂ = ts.substLevels fun i => (ls₁ i).subst ls₂
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.substLevels, Terms.substLevels, Terms.substLevels,
      Terms.substLevels_substLevels ls₁ ls₂ ts, Term.substLevels_substLevels ls₁ ls₂ t]

theorem Motives.substLevels_substLevels {k' k'' : Nat} {Γ : Scope} (ls₁ : Fin k → Level k')
    (ls₂ : Fin k' → Level k'') :
    (Cs : Motives k Γ) →
      (Cs.substLevels ls₁).substLevels ls₂ = Cs.substLevels fun i => (ls₁ i).subst ls₂
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.substLevels, Motives.substLevels, Motives.substLevels,
      Motives.substLevels_substLevels ls₁ ls₂ Cs, Term.substLevels_substLevels ls₁ ls₂ C]

theorem Branches.substLevels_substLevels {k' k'' : Nat} {Γ : Scope} (ls₁ : Fin k → Level k')
    (ls₂ : Fin k' → Level k'') :
    (us : Branches k Γ) →
      (us.substLevels ls₁).substLevels ls₂ = us.substLevels fun i => (ls₁ i).subst ls₂
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.substLevels, Branches.substLevels, Branches.substLevels,
      Branches.substLevels_substLevels ls₁ ls₂ us, Term.substLevels_substLevels ls₁ ls₂ u]

/-- Instantiating the level variables of a telescope by `ls₁` then by `ls₂` is instantiating them by
their composition.
RFC: `\mathsf{comp}_l.\Theta` -/
theorem Telescope.substLevels_substLevels {k' k'' : Nat} {Γ : Scope} {ps : List Parameter}
    (ls₁ : Fin k → Level k') (ls₂ : Fin k' → Level k'') :
    (Θ : Telescope k Γ ps) →
      (Θ.substLevels ls₁).substLevels ls₂ = Θ.substLevels fun i => (ls₁ i).subst ls₂
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.substLevels, Telescope.substLevels, Telescope.substLevels,
      Telescope.substLevels_substLevels ls₁ ls₂ Θ, Term.substLevels_substLevels ls₁ ls₂ A]

theorem States.substLevels_substLevels {k' k'' : Nat} {Γ : Scope} (ls₁ : Fin k → Level k')
    (ls₂ : Fin k' → Level k'') :
    (Ss : States k Γ) →
      (Ss.substLevels ls₁).substLevels ls₂ = Ss.substLevels fun i => (ls₁ i).subst ls₂
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.substLevels, States.substLevels, States.substLevels,
      States.substLevels_substLevels ls₁ ls₂ Ss, Telescope.substLevels_substLevels ls₁ ls₂ S,
      List.map_map]
    simp only [Function.comp_def, Universe.substLevels_substLevels]

theorem DestructorBranches.substLevels_substLevels {k' k'' : Nat} {Γ : Scope}
    (ls₁ : Fin k → Level k')
    (ls₂ : Fin k' → Level k'') :
    (vs : DestructorBranches k Γ) →
      (vs.substLevels ls₁).substLevels ls₂ = vs.substLevels fun i => (ls₁ i).subst ls₂
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.substLevels, DestructorBranches.substLevels,
      DestructorBranches.substLevels,
      DestructorBranches.substLevels_substLevels ls₁ ls₂ vs, Term.substLevels_substLevels ls₁ ls₂ v]

end

/-- Replacing the level variables by themselves keeps a level. -/
theorem Level.subst_var : ∀ l : Level k, l.subst Level.var = l
  | .zero => rfl
  | .succ l => congrArg Level.succ (Level.subst_var l)
  | .max l₁ l₂ => by rw [Level.subst, Level.subst_var l₁, Level.subst_var l₂]
  | .var _ => rfl

theorem Universe.substLevels_var (κ : Universe k) : κ.substLevels Level.var = κ := by
  simp only [Universe.substLevels, Level.subst_var]

theorem Level.map_subst_var : (ls : List (Level k)) → ls.map (Level.subst Level.var) = ls
  | [] => rfl
  | l :: ls => by rw [List.map_cons, Level.subst_var l, Level.map_subst_var ls]

theorem Universe.map_substLevels_var :
    (κs : List (Universe k)) → κs.map (Universe.substLevels Level.var) = κs
  | [] => rfl
  | κ :: κs => by rw [List.map_cons, Universe.substLevels_var κ, Universe.map_substLevels_var κs]

mutual

/-- Replacing the level variables of a term by themselves keeps the term. -/
theorem Term.substLevels_var {Γ : Scope} : (t : Term k Γ) → t.substLevels Level.var = t
  | .var x ts => by rw [Term.substLevels, Args.substLevels_var ts]
  | .sort κ => by rw [Term.substLevels, Universe.substLevels_var]
  | .const c qs ls ps => by rw [Term.substLevels, Level.map_subst_var]
  | .inst D qs ls ps as => by
    rw [Term.substLevels, Level.map_subst_var, InstanceArgs.substLevels_var as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.substLevels, Level.map_subst_var, InstanceArgs.substLevels_var as,
      Terms.substLevels_var ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.substLevels, Level.map_subst_var, InstanceArgs.substLevels_var as,
      Term.substLevels_var t, Universe.substLevels_var, Motives.substLevels_var Cs,
      Branches.substLevels_var us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.substLevels, Level.map_subst_var, InstanceArgs.substLevels_var as,
      Term.substLevels_var t, Terms.substLevels_var bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.substLevels, Level.map_subst_var, InstanceArgs.substLevels_var as,
      Terms.substLevels_var ss, States.substLevels_var Ss, DestructorBranches.substLevels_var vs]
  | .equality s l A t u => by
    rw [Term.substLevels, Level.subst_var, Term.substLevels_var A, Term.substLevels_var t,
      Term.substLevels_var u]
  | .refl s l A t => by
    rw [Term.substLevels, Level.subst_var, Term.substLevels_var A, Term.substLevels_var t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.substLevels, Term.substLevels_var A, Term.substLevels_var t₁,
      Term.substLevels_var t₂, Term.substLevels_var C, Universe.substLevels_var,
      Term.substLevels_var t, Term.substLevels_var u]
  | .propExt l A B t u => by
    rw [Term.substLevels, Level.subst_var, Term.substLevels_var A, Term.substLevels_var B,
      Term.substLevels_var t, Term.substLevels_var u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.substLevels, Term.substLevels_var T₁, Term.substLevels_var T₂, Term.substLevels_var t,
      Terms.substLevels_var ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.substLevels, Level.map_subst_var, InstanceArgs.substLevels_var as,
      Term.substLevels_var t₁, Term.substLevels_var t₂, Terms.substLevels_var As,
      Term.substLevels_var t, DestructorBranches.substLevels_var gs]

theorem Args.substLevels_var {Γ : Scope} {a : List Parameter} :
    (ts : Args k Γ a) → ts.substLevels Level.var = ts
  | .nil => rfl
  | .cons t ts => by rw [Args.substLevels, Term.substLevels_var t, Args.substLevels_var ts]

theorem InstanceArgs.substLevels_var {Γ Δ : Scope} :
    (as : InstanceArgs k Γ Δ) → as.substLevels Level.var = as
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.substLevels, InstanceArgs.substLevels_var as, Term.substLevels_var B]

theorem Terms.substLevels_var {Γ : Scope} : (ts : Terms k Γ) → ts.substLevels Level.var = ts
  | .nil => rfl
  | .cons t ts => by rw [Terms.substLevels, Term.substLevels_var t, Terms.substLevels_var ts]

theorem Motives.substLevels_var {Γ : Scope} : (Cs : Motives k Γ) → Cs.substLevels Level.var = Cs
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.substLevels, Term.substLevels_var C, Motives.substLevels_var Cs]

theorem Branches.substLevels_var {Γ : Scope} : (us : Branches k Γ) → us.substLevels Level.var = us
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.substLevels, Term.substLevels_var u, Branches.substLevels_var us]

/-- Replacing the level variables of a telescope by themselves keeps the telescope. -/
theorem Telescope.substLevels_var {Γ : Scope} {ps : List Parameter} :
    (Θ : Telescope k Γ ps) → Θ.substLevels Level.var = Θ
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.substLevels, Term.substLevels_var A, Telescope.substLevels_var Θ]

/-- Replacing the level variables of a context by themselves keeps the context. -/
theorem Context.substLevels_var : {Γ : Scope} → (ctx : Context k Γ) →
    ctx.substLevels Level.var = ctx
  | _, .empty => rfl
  | _, .var ctx A => by
    rw [Context.substLevels, Context.substLevels_var ctx, Term.substLevels_var A]
  | _, .secondOrder ctx Θ B ψ => by
    rw [Context.substLevels, Context.substLevels_var ctx, Telescope.substLevels_var Θ,
      Term.substLevels_var B]

theorem States.substLevels_var {Γ : Scope} : (Ss : States k Γ) → Ss.substLevels Level.var = Ss
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.substLevels, Telescope.substLevels_var S, States.substLevels_var Ss,
      Universe.map_substLevels_var]

theorem DestructorBranches.substLevels_var {Γ : Scope} :
    (vs : DestructorBranches k Γ) → vs.substLevels Level.var = vs
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.substLevels, Term.substLevels_var v,
      DestructorBranches.substLevels_var vs]

end

/-- Instantiating the level variables of a context by `ls₁` then by `ls₂` is instantiating them by
their composition.
RFC: `\mathsf{comp}_l.\Gamma` -/
theorem Context.substLevels_substLevels {k' k'' : Nat} (ls₁ : Fin k → Level k')
    (ls₂ : Fin k' → Level k'') : {Γ : Scope} → (ctx : Context k Γ) →
      (ctx.substLevels ls₁).substLevels ls₂ = ctx.substLevels fun i => (ls₁ i).subst ls₂
  | _, .empty => rfl
  | _, .var ctx A => by
    rw [Context.substLevels, Context.substLevels, Context.substLevels,
      Context.substLevels_substLevels ls₁ ls₂ ctx, Term.substLevels_substLevels ls₁ ls₂ A]
  | _, .secondOrder ctx Θ A ψ => by
    rw [Context.substLevels, Context.substLevels, Context.substLevels,
      Context.substLevels_substLevels ls₁ ls₂ ctx, Telescope.substLevels_substLevels ls₁ ls₂ Θ,
      Term.substLevels_substLevels ls₁ ls₂ A]

/-- `(Γ, Θ)[l̄' / l̄] = Γ[l̄' / l̄], Θ[l̄' / l̄]`.
RFC: `\mathsf{comm}_l.\Gamma` -/
theorem Context.substLevels_append {k' : Nat} (ls' : Fin k → Level k') :
    {Γ : Scope} → {ps : List Parameter} → (ctx : Context k Γ) → (Θ : Telescope k Γ ps) →
      (ctx.append Θ).substLevels ls' = (ctx.substLevels ls').append (Θ.substLevels ls')
  | _, [], _, .nil => rfl
  | _, _ :: _, ctx, .cons _ _ A Θ => Context.substLevels_append ls' (ctx.var A) Θ

theorem Level.subst_equal {k' : Nat} (ls' : Fin k → Level k') {l₁ l₂ : Level k} (h : l₁ ≈ l₂) :
    l₁.subst ls' ≈ l₂.subst ls' := fun ρ => by
  rw [Level.value_subst, Level.value_subst]
  exact h _

theorem Universe.LevelEquiv.substLevels {k' : Nat} (ls' : Fin k → Level k') {κ₁ κ₂ : Universe k}
    (h : LevelEquiv κ₁ κ₂) : LevelEquiv (κ₁.substLevels ls') (κ₂.substLevels ls') :=
  ⟨h.1, Level.subst_equal ls' h.2⟩

theorem Universe.ListEquiv.substLevels {k' : Nat} (ls' : Fin k → Level k')
    {κs₁ κs₂ : List (Universe k)} : ListEquiv κs₁ κs₂ →
      ListEquiv (κs₁.map (Universe.substLevels ls')) (κs₂.map (Universe.substLevels ls'))
  | .nil => .nil
  | .cons s h hs => .cons s (Level.subst_equal ls' h) (hs.substLevels ls')

/-- Two instances of the levels at which the destructors record the same sorts give the destructor
at each position the same sorts of its arguments. -/
theorem Destructors.Pos.argumentSorts_equiv {k' : Nat} {L₁ L₂ : Fin k → Level k'} {d : Name}
    {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      Universe.ListEquiv (ds.substLevels L₁).sorts (ds.substLevels L₂).sorts →
      Universe.ListEquiv (hpos.argumentSorts.map (Universe.substLevels L₁))
        (hpos.argumentSorts.map (Universe.substLevels L₂))
  | _, _, _, _, _, _, _, .here, h => (Universe.ListEquiv.append_inv (by simp) h).1
  | _, _, _, _, _, _, _, .there hpos, h => by
    cases (Universe.ListEquiv.append_inv (by simp) h).2 with
    | cons _ _ h => exact hpos.argumentSorts_equiv h

/-- Two instances of the levels at which the destructors record the same sorts give the destructor
at each position the same sort of its result. -/
theorem Destructors.Pos.sort_equiv {k' : Nat} {L₁ L₂ : Fin k → Level k'} {d : Name}
    {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      Universe.ListEquiv (ds.substLevels L₁).sorts (ds.substLevels L₂).sorts →
      Universe.LevelEquiv (hpos.sort.substLevels L₁) (hpos.sort.substLevels L₂)
  | _, _, _, _, _, _, _, .here, h => by
    cases (Universe.ListEquiv.append_inv (by simp) h).2 with
    | cons _ hl _ => exact ⟨rfl, hl⟩
  | _, _, _, _, _, _, _, .there hpos, h => by
    cases (Universe.ListEquiv.append_inv (by simp) h).2 with
    | cons _ _ h => exact hpos.sort_equiv h

theorem Level.subst_le {k' : Nat} (ls' : Fin k → Level k') {l₁ l₂ : Level k} (h : l₁ ≤ l₂) :
    l₁.subst ls' ≤ l₂.subst ls' := fun ρ => by
  rw [Level.value_subst, Level.value_subst]
  exact h _

theorem Universe.substLevels_bounded {k' : Nat} (ls' : Fin k → Level k') {κ₁ κ₂ : Universe k}
    (h : κ₁ ≼ κ₂) : κ₁.substLevels ls' ≼ κ₂.substLevels ls' :=
  ⟨h.1, Level.subst_le ls' h.2⟩

theorem Level.getFin_map_subst {k' n : Nat} (ls' : Fin k → Level k') (ls : List (Level k))
    (hl : ls.length = n) :
    (ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl) =
      fun i => (ls.getFin hl i).subst ls' :=
  List.getFin_map _ _ _

theorem Level.getFin_map_subst_equal {k' n : Nat} (ls' : Fin k → Level k')
    {ls₁ ls₂ : List (Level k)}
    {hl₁ : ls₁.length = n} {hl₂ : ls₂.length = n} (h : ∀ i, ls₁.getFin hl₁ i ≈ ls₂.getFin hl₂ i)
    (i : Fin n) :
    (ls₁.map (Level.subst ls')).getFin ((List.length_map _).trans hl₁) i ≈
      (ls₂.map (Level.subst ls')).getFin ((List.length_map _).trans hl₂) i := by
  rw [Level.getFin_map_subst ls' ls₁ hl₁, Level.getFin_map_subst ls' ls₂ hl₂]
  exact Level.subst_equal ls' (h i)

theorem Universe.substLevels_substLevels_getFin {k' n : Nat} (ls' : Fin k → Level k')
    (κ : Universe n) (ls : List (Level k)) (hl : ls.length = n) :
    (κ.substLevels (ls.getFin hl)).substLevels ls' =
      κ.substLevels ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl)) := by
  rw [Universe.substLevels_substLevels, Level.getFin_map_subst]

/-- The sort of a declaration at an instance, at instantiated levels, is its sort at the instance
whose levels are instantiated. -/
theorem TypeDeclaration.AsMany.sort_substLevels {k' : Nat} {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (ls' : Fin k → Level k') : hI.sort.substLevels ls' = (hI.substLevels ls').sort :=
  Universe.substLevels_substLevels_getFin ls' _ ls hI.levels

theorem Term.substLevels_substLevels_getFin {k' n : Nat} {Γ : Scope} (ls' : Fin k → Level k')
    (t : Term n Γ) (ls : List (Level k)) (hl : ls.length = n) :
    (t.substLevels (ls.getFin hl)).substLevels ls' =
      t.substLevels ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl)) := by
  rw [Term.substLevels_substLevels, Level.getFin_map_subst]

theorem Telescope.substLevels_substLevels_getFin {k' n : Nat} {Γ : Scope} {ps : List Parameter}
    (ls' : Fin k → Level k') (Θ : Telescope n Γ ps) (ls : List (Level k)) (hl : ls.length = n) :
    (Θ.substLevels (ls.getFin hl)).substLevels ls' =
      Θ.substLevels ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl)) := by
  rw [Telescope.substLevels_substLevels, Level.getFin_map_subst]

theorem Context.substLevels_substLevels_getFin {k' n : Nat} {Γ : Scope} (ls' : Fin k → Level k')
    (ctx : Context n Γ) (ls : List (Level k)) (hl : ls.length = n) :
    (ctx.substLevels (ls.getFin hl)).substLevels ls' =
      ctx.substLevels ((ls.map (Level.subst ls')).getFin ((List.length_map _).trans hl)) := by
  rw [Context.substLevels_substLevels, Level.getFin_map_subst]

theorem Args.substLevels_bound {k' : Nat} (ls' : Fin k → Level k') :
    {Γ : Scope} → (ps : List Parameter) →
      (Args.bound (Γ := Γ) ps : Args k _ ps).substLevels ls' = Args.bound ps
  | _, [] => rfl
  | _, _ :: ps => congrArg (Args.cons _) (Args.substLevels_bound ls' (Γ := .var :: _) ps)

theorem Var.eta_substLevels {k' : Nat} {Γ : Scope} {e : Scope.Entry} (ls' : Fin k → Level k')
    (x : Var Γ e) : (Var.eta x : Term k _).substLevels ls' = Var.eta x := by
  rw [Var.eta, Term.substLevels, Args.substLevels_bound, Var.eta]

theorem InstanceArgs.identity_substLevels {k' : Nat} (ls' : Fin k → Level k') :
    (Δ : Scope) → (InstanceArgs.identity (k := k) Δ).substLevels ls' = InstanceArgs.identity Δ
  | [] => rfl
  | _ :: Δ => by
    rw [InstanceArgs.identity, InstanceArgs.substLevels, InstanceArgs.substLevels_rename,
      InstanceArgs.identity_substLevels ls' Δ, Var.eta_substLevels]
    rfl

theorem Subst.lift_substLevels_of {k' : Nat} {Γ Δ : Scope} {b : Scope.Entry}
    {ls' : Fin k → Level k'} {θ : Subst k Γ Δ} {θ' : Subst k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (θ x).substLevels ls' = θ' x) :
    ∀ {a} (x : Var (b :: Δ) a), (Subst.lift θ x).substLevels ls' = Subst.lift θ' x
  | _, .zero => Var.eta_substLevels ls' _
  | _, .succ x => (Term.substLevels_rename ls' _ (θ x)).trans (congrArg _ (h x))

theorem Subst.liftN_substLevels_of {k' : Nat} {Γ Δ : Scope} :
    ∀ (n : Nat) {ls' : Fin k → Level k'} {θ : Subst k Γ Δ} {θ' : Subst k' Γ Δ},
      (∀ {a} (x : Var Δ a), (θ x).substLevels ls' = θ' x) →
      ∀ {a} (x : Var (Δ.extend n) a), (Subst.liftN n θ x).substLevels ls' = Subst.liftN n θ' x
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => Subst.liftN_substLevels_of (Γ := .var :: Γ) (Δ := .var :: Δ) n
      (Subst.lift_substLevels_of h)

mutual

/-- The instantiation of the level variables commutes with the substitutions of the second order,
whose abstractions it instantiates.
RFC: `\mathsf{comm}_{l\theta}.t` -/
theorem Term.substLevels_subst_of {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {θ : Subst k Γ Δ} {θ' : Subst k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (θ x).substLevels ls' = θ' x) :
    (t : Term k Δ) → (t.subst θ).substLevels ls' = (t.substLevels ls').subst θ'
  | .var x ts => by
    rw [Term.subst, Term.substLevels_instantiate, h x, Args.substLevels_subst_of h ts,
      Term.substLevels, Term.subst]
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by
    rw [Term.subst, Term.substLevels, Term.substLevels, Term.subst,
      InstanceArgs.substLevels_subst_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.subst, Term.substLevels, Term.substLevels, Term.subst,
      InstanceArgs.substLevels_subst_of h as, Terms.substLevels_subst_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.subst, Term.substLevels, Term.substLevels, Term.subst,
      InstanceArgs.substLevels_subst_of h as, Term.substLevels_subst_of h t,
      Motives.substLevels_subst_of h Cs, Branches.substLevels_subst_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.subst, Term.substLevels, Term.substLevels, Term.subst,
      InstanceArgs.substLevels_subst_of h as, Term.substLevels_subst_of h t,
      Terms.substLevels_subst_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.subst, Term.substLevels, Term.substLevels, Term.subst,
      InstanceArgs.substLevels_subst_of h as, Terms.substLevels_subst_of h ss,
      States.substLevels_subst_of h Ss, DestructorBranches.substLevels_subst_of h vs]
  | .equality s l A t u => by
    rw [Term.subst, Term.substLevels, Term.substLevels, Term.subst, Term.substLevels_subst_of h A,
      Term.substLevels_subst_of h t, Term.substLevels_subst_of h u]
  | .refl s l A t => by
    rw [Term.subst, Term.substLevels, Term.substLevels, Term.subst, Term.substLevels_subst_of h A,
      Term.substLevels_subst_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.subst, Term.substLevels, Term.substLevels, Term.subst, Term.substLevels_subst_of h A,
      Term.substLevels_subst_of h t₁, Term.substLevels_subst_of h t₂,
      Term.substLevels_subst_of (Subst.liftN_substLevels_of _ h) C, Term.substLevels_subst_of h t,
      Term.substLevels_subst_of h u]
  | .propExt l A B t u => by
    rw [Term.subst, Term.substLevels, Term.substLevels, Term.subst, Term.substLevels_subst_of h A,
      Term.substLevels_subst_of h B, Term.substLevels_subst_of (Subst.liftN_substLevels_of _ h) t,
      Term.substLevels_subst_of (Subst.liftN_substLevels_of _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.subst, Term.substLevels, Term.substLevels, Term.subst, Term.substLevels_subst_of h T₁,
      Term.substLevels_subst_of h T₂, Term.substLevels_subst_of h t,
      Terms.substLevels_subst_of h ts]
  | .coind D qs ls ps as t₁ t₂ nv As t gs => by
    rw [Term.subst, Term.substLevels, Term.substLevels, Term.subst,
      InstanceArgs.substLevels_subst_of h as, Term.substLevels_subst_of h t₁,
      Term.substLevels_subst_of h t₂,
      Terms.substLevels_subst_of (Subst.liftN_substLevels_of _ (Subst.liftN_substLevels_of _ h)) As,
      Term.substLevels_subst_of h t, DestructorBranches.substLevels_subst_of h gs]

theorem Args.substLevels_subst_of {k' : Nat} {Γ Δ : Scope} {a : List Parameter}
    {ls' : Fin k → Level k'} {θ : Subst k Γ Δ} {θ' : Subst k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (θ x).substLevels ls' = θ' x) :
    (ts : Args k Δ a) → (ts.subst θ).substLevels ls' = (ts.substLevels ls').subst θ'
  | .nil => rfl
  | .cons t ts => by
    rw [Args.subst, Args.substLevels, Args.substLevels, Args.subst,
      Term.substLevels_subst_of h t, Args.substLevels_subst_of h ts]

theorem InstanceArgs.substLevels_subst_of {k' : Nat} {Γ Δ Ξ : Scope} {ls' : Fin k → Level k'}
    {θ : Subst k Γ Δ} {θ' : Subst k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (θ x).substLevels ls' = θ' x) :
    (as : InstanceArgs k Δ Ξ) → (as.subst θ).substLevels ls' = (as.substLevels ls').subst θ'
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.subst, InstanceArgs.substLevels, InstanceArgs.substLevels,
      InstanceArgs.subst, InstanceArgs.substLevels_subst_of h as,
      Term.substLevels_subst_of (Subst.liftN_substLevels_of _ h) B]

theorem Terms.substLevels_subst_of {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {θ : Subst k Γ Δ} {θ' : Subst k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (θ x).substLevels ls' = θ' x) :
    (ts : Terms k Δ) → (ts.subst θ).substLevels ls' = (ts.substLevels ls').subst θ'
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.subst, Terms.substLevels, Terms.substLevels,
      Terms.subst, Terms.substLevels_subst_of h ts,
      Term.substLevels_subst_of h t]

theorem Motives.substLevels_subst_of {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {θ : Subst k Γ Δ} {θ' : Subst k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (θ x).substLevels ls' = θ' x) :
    (Cs : Motives k Δ) → (Cs.subst θ).substLevels ls' = (Cs.substLevels ls').subst θ'
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.subst, Motives.substLevels, Motives.substLevels,
      Motives.subst, Motives.substLevels_subst_of h Cs,
      Term.substLevels_subst_of (Subst.liftN_substLevels_of _ (Subst.liftN_substLevels_of _ h)) C]

theorem Branches.substLevels_subst_of {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {θ : Subst k Γ Δ} {θ' : Subst k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (θ x).substLevels ls' = θ' x) :
    (us : Branches k Δ) → (us.subst θ).substLevels ls' = (us.substLevels ls').subst θ'
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.subst, Branches.substLevels, Branches.substLevels,
      Branches.subst, Branches.substLevels_subst_of h us,
      Term.substLevels_subst_of
        (Subst.liftN_substLevels_of _
          (Subst.liftN_substLevels_of _ (Subst.liftN_substLevels_of _ h))) u]

/-- The instantiation of the level variables of a telescope commutes with the substitutions of the
second order.
RFC: `\mathsf{comm}_{l\theta}.\Theta` -/
theorem Telescope.substLevels_subst_of {k' : Nat} {Γ Δ : Scope} {ps : List Parameter}
    {ls' : Fin k → Level k'} {θ : Subst k Γ Δ} {θ' : Subst k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (θ x).substLevels ls' = θ' x) :
    (Θ : Telescope k Δ ps) → (Θ.subst θ).substLevels ls' = (Θ.substLevels ls').subst θ'
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.subst, Telescope.substLevels, Telescope.substLevels,
      Telescope.subst, Telescope.substLevels_subst_of (Subst.lift_substLevels_of h) Θ,
      Term.substLevels_subst_of h A]

theorem States.substLevels_subst_of {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {θ : Subst k Γ Δ} {θ' : Subst k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (θ x).substLevels ls' = θ' x) :
    (Ss : States k Δ) → (Ss.subst θ).substLevels ls' = (Ss.substLevels ls').subst θ'
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.subst, States.substLevels, States.substLevels,
      States.subst, States.substLevels_subst_of h Ss,
      Telescope.substLevels_subst_of (Subst.liftN_substLevels_of _ h) S]

theorem DestructorBranches.substLevels_subst_of {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {θ : Subst k Γ Δ} {θ' : Subst k' Γ Δ}
    (h : ∀ {a} (x : Var Δ a), (θ x).substLevels ls' = θ' x) :
    (vs : DestructorBranches k Δ) → (vs.subst θ).substLevels ls' = (vs.substLevels ls').subst θ'
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.subst, DestructorBranches.substLevels, DestructorBranches.substLevels,
      DestructorBranches.subst, DestructorBranches.substLevels_subst_of h vs,
      Term.substLevels_subst_of
        (Subst.liftN_substLevels_of _ (Subst.liftN_substLevels_of _
          (Subst.liftN_substLevels_of _ h))) v]

end

theorem InstanceArgs.toSubst_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    {Δ : Scope} → (as : InstanceArgs k Γ Δ) → ∀ {a} (x : Var Δ a),
      (as.toSubst x).substLevels ls' = (as.substLevels ls').toSubst x
  | _, .snoc _ _, _, .zero => rfl
  | _, .snoc as _, _, .succ x => InstanceArgs.toSubst_substLevels ls' as x

/-! ## Constructors, Observations and Corecursors

A constructor, an observation and a corecursor applied to arguments, and the fields of a constructor
at an instance, commute with the substitutions of the second order and with the instantiation of the
levels. -/

theorem Args.terms_rename {Γ Δ : Scope} (α : Ren Γ Δ) :
    {ps : List Parameter} → (ts : Args k Δ ps) → (ts.rename α).terms = ts.terms.rename α
  | [], .nil => rfl
  | _ :: _, .cons _ ts => congrArg _ (Args.terms_rename α ts)

theorem Args.terms_subst {Γ Δ : Scope} (θ : Subst k Γ Δ) :
    {ps : List Parameter} → (ts : Args k Δ ps) → (ts.subst θ).terms = ts.terms.subst θ
  | [], .nil => rfl
  | _ :: _, .cons _ ts => congrArg _ (Args.terms_subst θ ts)

/-- A branch of a recursor or of a corecursor at the terms of arguments is the branch instantiated
by these arguments. -/
theorem Term.instantiateTerms₃_terms {Γ : Scope} {pv ps' ps₁ : List Parameter}
    (u : Term k (((Γ.extend pv.length).extend ps'.length).extend ps₁.length))
    (bs : Args k Γ pv) (ts : Args k Γ ps') (us : Args k Γ ps₁) :
    u.instantiateTerms₃ bs.terms ts.terms us.terms =
      some (((u.instantiate ((us.rename (Ren.weakenN _)).rename (Ren.weakenN _))).instantiate
        (ts.rename (Ren.weakenN _))).instantiate bs) := by
  rw [Term.instantiateTerms₃, ← Args.terms_rename, ← Args.terms_rename, Term.instantiateTerms₂,
    ← Args.terms_rename, Term.instantiateTerms_terms, Option.bind_some,
    Term.instantiateTerms_terms, Option.bind_some, Term.instantiateTerms_terms]

theorem Term.ctor_subst {Γ Δ Ξ : Scope} (θ : Subst k Γ Δ) (D : Name) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Δ Ξ) (c : Name)
    {ps' : List Parameter} (ts : Args k Δ ps') :
    (Term.ctor D qs ls ps as c ts.terms).subst θ =
      .ctor D qs ls ps (as.subst θ) c (ts.subst θ).terms := by
  rw [Args.terms_subst]
  rfl

theorem Term.obs_subst {Γ Δ Ξ : Scope} (θ : Subst k Γ Δ) (D : Name) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Δ Ξ) (t : Term k Δ) (d : Name)
    {ps' : List Parameter} (bs : Args k Δ ps') :
    (Term.obs D qs ls ps as t d bs.terms).subst θ =
      .obs D qs ls ps (as.subst θ) (t.subst θ) d (bs.subst θ).terms := by
  rw [Args.terms_subst]
  rfl

theorem Term.corec_subst {Γ Δ Ξ : Scope} (θ : Subst k Γ Δ) (r : Grade) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Δ Ξ)
    {ps' : List Parameter} (ss : Args k Δ ps') (Ss : States k Δ) (gs : DestructorBranches k Δ) :
    (Term.corec r D qs ls ps as ss.terms Ss gs).subst θ =
      .corec r D qs ls ps (as.subst θ) (ss.subst θ).terms (Ss.subst θ) (gs.subst θ) := by
  rw [Args.terms_subst]
  rfl

theorem Args.terms_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    {ps : List Parameter} → (ts : Args k Γ ps) →
      (ts.substLevels ls').terms = ts.terms.substLevels ls'
  | [], .nil => rfl
  | _ :: _, .cons _ ts => congrArg _ (Args.terms_substLevels ls' ts)

theorem Args.bound_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    ∀ ps : List Parameter, (Args.bound (k := k) (Γ := Γ) ps).substLevels ls' = Args.bound ps
  | [] => rfl
  | _ :: ps => by
    show Args.cons ((Term.var₀ (Var.weakenN ps.length .zero)).substLevels ls')
        ((Args.bound (Γ := .var :: Γ) ps).substLevels ls') =
      Args.cons (Term.var₀ (Var.weakenN ps.length .zero)) (Args.bound (Γ := .var :: Γ) ps)
    rw [Args.bound_substLevels ls' ps]
    rfl

theorem Term.ctor_substLevels {k' : Nat} {Γ Ξ : Scope} (ls' : Fin k → Level k') (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Ξ) (c : Name)
    {ps' : List Parameter} (ts : Args k Γ ps') :
    (Term.ctor D qs ls ps as c ts.terms).substLevels ls' =
      .ctor D qs (ls.map (Level.subst ls')) ps (as.substLevels ls') c
        (ts.substLevels ls').terms := by
  rw [Args.terms_substLevels]
  rfl

theorem Term.obs_substLevels {k' : Nat} {Γ Ξ : Scope} (ls' : Fin k → Level k') (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Ξ)
    (t : Term k Γ) (d : Name) {ps' : List Parameter} (bs : Args k Γ ps') :
    (Term.obs D qs ls ps as t d bs.terms).substLevels ls' =
      .obs D qs (ls.map (Level.subst ls')) ps (as.substLevels ls') (t.substLevels ls') d
        (bs.substLevels ls').terms := by
  rw [Args.terms_substLevels]
  rfl

theorem Term.corec_substLevels {k' : Nat} {Γ Ξ : Scope} (ls' : Fin k → Level k') (r : Grade)
    (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Ξ)
    {ps' : List Parameter} (ss : Args k Γ ps') (Ss : States k Γ) (gs : DestructorBranches k Γ) :
    (Term.corec r D qs ls ps as ss.terms Ss gs).substLevels ls' =
      .corec r D qs (ls.map (Level.subst ls')) ps (as.substLevels ls') (ss.substLevels ls').terms
        (Ss.substLevels ls') (gs.substLevels ls') := by
  rw [Args.terms_substLevels]
  rfl

theorem Constructor.fieldsAt_subst {j g k' : Nat} {Γ Δ Ξ : Scope} (c : Constructor j g k' Ξ)
    (I : Instance j g) (ls : Fin k' → Level k) (as : InstanceArgs k Δ Ξ) (θ : Subst k Γ Δ) :
    (c.fieldsAt I ls as).subst θ = c.fieldsAt I ls (as.subst θ) :=
  Telescope.subst_subst_of (InstanceArgs.toSubst_subst θ as) _

theorem Constructor.fieldsAt_rename {j g k' : Nat} {Γ Δ Ξ : Scope} (c : Constructor j g k' Ξ)
    (I : Instance j g) (ls : Fin k' → Level k) (as : InstanceArgs k Δ Ξ) (α : Ren Γ Δ) :
    (c.fieldsAt I ls as).rename α = c.fieldsAt I ls (as.rename α) := by
  rw [Telescope.rename_eq_subst, Constructor.fieldsAt_subst, ← InstanceArgs.rename_eq_subst]

theorem Constructor.fieldsAt_substLevels {j g k' k'' : Nat} {Γ Δ : Scope} (c : Constructor j g k' Δ)
    (I : Instance j g) (ls : Fin k' → Level k) (as : InstanceArgs k Γ Δ) (ls' : Fin k → Level k'') :
    (c.fieldsAt I ls as).substLevels ls' =
      c.fieldsAt I (fun i => (ls i).subst ls') (as.substLevels ls') := by
  rw [Constructor.fieldsAt, Constructor.fieldsAt,
    Telescope.substLevels_subst_of (InstanceArgs.toSubst_substLevels ls' as),
    Telescope.substLevels_substLevels]

theorem Constructor.sortsAt_substLevels {j g k' k'' : Nat} {Δ : Scope} (c : Constructor j g k' Δ)
    (I : Instance j g) (ls : Fin k' → Level k) (ls' : Fin k → Level k'') :
    (c.sortsAt I ls).map (Universe.substLevels ls') =
      c.sortsAt I (fun i => (ls i).subst ls') := by
  rw [Constructor.sortsAt, Constructor.sortsAt, List.map_map]
  exact List.map_congr_left fun κ _ => Universe.substLevels_substLevels ls ls' κ

/-! ## Instances of the Entries

The instance of an entry of the signature at levels, and the states at a position, commute with the
instantiation of the levels. -/

/-- `A[s̄' / s̄, l̄' / l̄, p̄' / p̄]`: the type or the body `A` of an entry of the signature at the
instance `ι` of its sort and grade variables, then at the levels `l̄'`, weakened from the empty
scope to the scope `Γ`.
RFC: `\mathsf{inst}_{\mathcal{E}}` -/
def Signature.instanceType {k k' j g : Nat} {Γ : Scope} (A : Instance j g → Term k' [])
    (ι : Instance j g) (ls : Fin k' → Level k) : Term k Γ :=
  ((A ι).substLevels ls).weakenClosed

theorem Signature.instanceType_substLevels {k k' k'' j g : Nat} {Γ : Scope}
    (A : Instance j g → Term k' []) (ι : Instance j g) (ls : Fin k' → Level k)
    (ls' : Fin k → Level k'') :
    (Signature.instanceType A ι ls : Term k Γ).substLevels ls'
      = Signature.instanceType A ι fun i => (ls i).subst ls' := by
  rw [Signature.instanceType, Signature.instanceType, Term.weakenClosed, Term.weakenClosed,
    Term.substLevels_rename, Term.substLevels_substLevels]

theorem States.get_substLevels_eq {k k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    (Ss : States k Γ) → (j : Nat) →
      (Ss.substLevels ls').get j = (Ss.get j).map fun x => ⟨x.1, x.2.1, x.2.2.substLevels ls'⟩
  | .nil, _ => rfl
  | .cons .., 0 => rfl
  | .cons _ _ _ Ss, j + 1 => States.get_substLevels_eq ls' Ss j

/-! ## Entries of Contexts

A variable declared in a context is declared, with its type instantiated, in the context
instantiated. -/

theorem Context.VarIn.substLevels {k k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ctx : Context k Γ} {x : Var Γ .var} {A : Term k Γ} :
    ctx.VarIn x A → (ctx.substLevels ls').VarIn x (A.substLevels ls')
  | .zero => by rw [Term.substLevels_rename]; exact .zero
  | .succVar h => by rw [Term.substLevels_rename]; exact .succVar (h.substLevels ls')
  | .succSecondOrder h => by
    rw [Term.substLevels_rename]; exact .succSecondOrder (h.substLevels ls')

theorem Context.SecondOrderIn.substLevels {k k' : Nat} (ls' : Fin k → Level k') {Γ : Scope}
    {ps : List Parameter} {ψ : ResultOwnership Grade ps.length} {ctx : Context k Γ}
    {X : Var Γ (.secondOrder ps ψ)} {Θ : Telescope k Γ ps} {A : Term k (Γ.extend ps.length)} :
    ctx.SecondOrderIn X Θ A →
      (ctx.substLevels ls').SecondOrderIn X (Θ.substLevels ls') (A.substLevels ls')
  | .zero => by rw [Telescope.substLevels_rename, Term.substLevels_rename]; exact .zero
  | .succVar h => by
    rw [Telescope.substLevels_rename, Term.substLevels_rename]; exact .succVar (h.substLevels ls')
  | .succSecondOrder h => by
    rw [Telescope.substLevels_rename, Term.substLevels_rename]
    exact .succSecondOrder (h.substLevels ls')

/-- A term whose levels instantiated give an instance is an instance of the same type, at the same
qualities and grades, whose levels and arguments instantiated give those of the instance. -/
theorem Term.eq_inst_of_substLevels {k' : Nat} {Γ Δ : Scope} {ls' : Fin k → Level k'}
    {D : Name} {qs : List Quality} {ls : List (Level k')} {ps : List Grade}
    {as : InstanceArgs k' Γ Δ} :
    {t : Term k Γ} → t.substLevels ls' = .inst D qs ls ps as →
      ∃ (ls₀ : List (Level k)) (as₀ : InstanceArgs k Γ Δ), t = .inst D qs ls₀ ps as₀ ∧
        ls = ls₀.map (Level.subst ls') ∧ as = as₀.substLevels ls' := by
  intro t h
  cases t <;> simp only [Term.substLevels, reduceCtorEq] at h
  case inst D₀ qs₀ ls₀ ps₀ as₀ =>
    injection h with _ hΔ hD hq hl hp has
    subst hΔ hD hq hp hl
    exact ⟨ls₀, as₀, rfl, rfl, (eq_of_heq has).symm⟩

end Sic.Core
