module

public import Sic.Core.Skeletal.Skeleton

/-!
# Shapes of the Nested Results

This module defines the shape of annex 14 of a recursive result that a nested field gives, whose
results that are the recursor itself hold the skeleton of their motive.
The definitions are those of RFC 36, with the skeletons, beside those of `Sic/Core/Shape.lean`.
-/

@[expose] public section

namespace Sic.Core.Skeletal

open Sic.Grading

mutual

/-- `Ξ`: the shape of a lifting, one element for each destructor of the type lifted whose result has
a shape, in order, which gives the case `i` of the destructor in its block, the multiplicity `ρ` of
the lifted destructor at run time, the positions `π̄ ◀ ϱ̄` of its `c` arguments in the observation
and `π̄' ◀ ϱ̄'` in the lifted destructor, the ownership `ψ` of the result of the lifted destructor
and the ownership `ς` that it requires of the value that it observes, the same two ownerships `ψ₀`
and `ς₀` of the destructor of the type lifted, which the observation of the field reads, and the
shape `Υ` of its result.
RFC: `\mathsf{syntax}_\Xi` -/
inductive Shape : Type where
  /-- `()`. -/
  | nil : Shape
  /-- `((i, ρ, π̄ ◀ ϱ̄, π̄' ◀ ϱ̄', ψ, ς, ψ₀, ς₀, Υ), Ξ)`. -/
  | cons (case c : Nat) (ρ : Multiplicity) (πs ϱs πs' ϱs' : Fin c → Multiplicity)
      (ψ : ResultOwnership Multiplicity c) (ς : Multiplicity) (ψ₀ : ResultOwnership Multiplicity c)
      (ς₀ : Multiplicity) (next : Shape.Next) (rest : Shape) : Shape

/-- `Υ`: the shape of the result of a lifted destructor, the recursor itself when its type lifted is
a motive, or the shape of the next lifting when it is an instance of a lifting.
A shape of a lifting is a shape of a result in the RFC, `Ξ` at the top and `open(Ξ)` below it, and
one case here, which tells the two apart, since Lean has no subtypes of inductive types.
RFC: `\mathsf{syntax}_\Upsilon` -/
inductive Shape.Next : Type where
  /-- `⋆_Z`: the recursor itself, with the skeleton `Z` of the motive, on whose term the recursor of
  the multiplicity `0` runs instead of the observation. -/
  | recursor (K : Skeleton) : Shape.Next
  /-- `Ξ`, at the top, or `open(Ξ)`, below it: the next lifting is at the top when none of its
  results is a position `self` of a lifting around it, and otherwise its `self` are those of the
  lifting around it. -/
  | lifting (top : Bool) (σ : Shape) : Shape.Next
  /-- `self`: the closest lifting at the top around the result, which holds the result or holds it
  below other liftings, and which its corecursor resumes at the value observed. -/
  | self : Shape.Next

end

/-- The result is a position `self` of a lifting around it, or a lifting below the top that holds
one. -/
def Shape.Next.isOpen : Shape.Next → Bool
  | .recursor _ => false
  | .lifting top _ => !top
  | .self => true

mutual

/-- `factor(Ξ)`: the factor of a shape, the multiplicity by which the uses of the scope by the
recursive result that it shapes are multiplied, `0` for a shape without destructor, which is never
observed.
RFC: `\mathsf{factor}_\Xi` -/
def Shape.factor : Shape → Multiplicity
  | .nil => .zero
  | .cons _ _ ρ _ _ _ _ _ _ _ _ next rest =>
    match rest with
    | .nil => ρ * next.factor
    | .cons .. => (ρ * next.factor) ⊓ rest.factor

/-- `factor(Υ)`: the factor of the shape of a result, `1` for the recursor itself, the factor of the
shape of the next lifting, and `ω` for the lifting that holds the result, which an observation of it
resumes as often as it is observed.
RFC: `\mathsf{factor}_\Upsilon` -/
def Shape.Next.factor : Shape.Next → Multiplicity
  | .recursor _ => .one
  | .lifting _ σ => σ.factor
  | .self => .omega

end

end Sic.Core.Skeletal
