module

public import Sic.Core.Substitution

/-!
# Entries of the Projections

This module defines what the rules of the projections of annex 15 of RFC 36 read: the cast of a term
along the equality of two types, and, at a position of a telescope `Θ`, the entries `Θ_{<i}` before
the entry `i` and the type `A_i` of this entry, over them.
The entries and their types commute with the substitutions.
The entries of a telescope are numbered from `0`, while the RFC numbers them from `1`.
-/

@[expose] public section

namespace Sic.Core

variable {k : Nat}

/-- `transp(κ, A, B, x. x : κ, e, u)`: the cast of the term `u` of the type `A` to the type `B`, along
the proof `e` of the equality of these two types of the sort `κ`. -/
abbrev Term.cast {Γ : Scope} (κ : Universe k) (A B e u : Term k Γ) : Term k Γ :=
  .transp (.sort κ) A B (.var .zero .nil) κ e u

/-! ## Entries of a Telescope -/

/-- `Θ_{<i}`: the entries of the telescope `Θ` before the entry `i`, all of them when it has no
entry `i`. -/
def Telescope.before : {Γ : Scope} → {ps : List Parameter} → Telescope k Γ ps → (i : Nat) →
    Telescope k Γ (ps.take i)
  | _, _, _, 0 => .nil
  | _, _, .nil, _ + 1 => .nil
  | _, _, .cons q p A Θ, i + 1 => .cons q p A (Θ.before i)

/-- `A_i`: the type of the entry `i` of the telescope `Θ`, over the entries before it, when it has
one. -/
def Telescope.entry : {Γ : Scope} → {ps : List Parameter} → Telescope k Γ ps → (i : Nat) →
    Option (Term k (Γ.extend (ps.take i).length))
  | _, _, .nil, _ => none
  | _, _, .cons _ _ A _, 0 => some A
  | _, _, .cons _ _ _ Θ, i + 1 => Θ.entry i

/-! ## Substitutions -/

theorem Telescope.before_subst₀ : {Γ Δ : Scope} → {ps : List Parameter} → (σ : Subst₀ k Γ Δ) →
    (Θ : Telescope k Δ ps) → (i : Nat) → (Θ.subst₀ σ).before i = (Θ.before i).subst₀ σ
  | _, _, _, _, .nil, 0 | _, _, _, _, .cons .., 0 | _, _, _, _, .nil, _ + 1 => rfl
  | _, _, _, σ, .cons q p A Θ, i + 1 =>
    congrArg (Telescope.cons q p (A.subst₀ σ)) (Θ.before_subst₀ (Subst₀.lift σ) i)

theorem Telescope.entry_subst₀ : {Γ Δ : Scope} → {ps : List Parameter} → (σ : Subst₀ k Γ Δ) →
    (Θ : Telescope k Δ ps) → (i : Nat) →
      (Θ.subst₀ σ).entry i = (Θ.entry i).map (Term.subst₀ (Subst₀.liftN (ps.take i).length σ))
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons .., 0 => rfl
  | _, _, _, σ, .cons _ _ _ Θ, i + 1 => Θ.entry_subst₀ (Subst₀.lift σ) i

end Sic.Core
