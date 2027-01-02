module

public import Sic.Core.Syntax

/-!
# Shapes of the Nested Results

This module defines the shape of annex 14 of RFC 36 of a recursive result that a nested field gives,
in a branch of a recursor of the target language of annex 19, `b.Ξ`.
The result is the corecursor of a lifting, with a branch for each destructor of the type lifted
whose result has a shape, and the shape `Ξ` gives the evaluation what it needs to build these
branches from the recursor, without the terms of the branches: the case of the destructor in its
block, the positions of its arguments in the observation and in the lifted destructor, the ownership
of its result and the ownership that it requires of the value that it observes, at run time, and the
shape of the result, which is the recursor itself or the next lifting, two levels of nesting deep or
more.
A destructor whose multiplicity at run time is `0` is never observed at run time, and its branch is
erased.

The shape reads the multiplicities and the only cases only, so that the usage and the ownership of
the target language read it, with the factor that it gives the uses of the scope.
The only case of a motive gives the recursor that runs on an erased observation its branch, where
annex 14 gives it the skeleton of this motive.
The ownership of annex 18 reads the same shape on each axis of the grades, the uses at run time and
the uses in total, where its multiplicities are those of the axis: the requirements of the
recursions on the observations of a nested field.

ADE have no nested fields.
-/

@[expose] public section

namespace Sic.Core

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
The trial departs from this formula of the RFC, which has no only case.
RFC: `\mathsf{syntax}_\Upsilon` -/
inductive Shape.Next : Type where
  /-- `⋆_ı`: the recursor itself, with the only case `ı` of the type of the motive, whose branch the
  recursor of the multiplicity `0` runs, on `↯` instead of the observation. -/
  | recursor (ı : Option Nat) : Shape.Next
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

/-- The shape `Ξ` from its destructor at the index `k` on, empty past its last destructor: the
element at the index `k` of the list that the RFC writes. -/
def Shape.drop : Nat → Shape → Shape
  | 0, σ => σ
  | _ + 1, .nil => .nil
  | k + 1, .cons _ _ _ _ _ _ _ _ _ _ _ _ rest => rest.drop k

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

mutual

/-- `Ξ fits ρ`: the shape fits the recursor of the multiplicity `ρ`, at every depth, since the
observation by a lifted destructor reads its arguments as many times as the recursor reads the
observation that it builds.
RFC: `\mathsf{fits}_\Xi` -/
def Shape.Fits (ρ : Multiplicity) : Shape → Prop
  | .nil => True
  | .cons _ _ ρᵢ πs _ πs' _ _ _ _ _ next rest =>
    (∀ k, πs' k ≤ ρ * (ρᵢ * next.factor) * πs k) ∧ next.Fits ρ ∧ rest.Fits ρ

/-- The shape of a result fits the recursor of the multiplicity `ρ`: the recursor itself and the
lifting that holds the result do, and the next lifting when its shape does.
RFC: `\mathsf{fits}_\Upsilon` -/
def Shape.Next.Fits (ρ : Multiplicity) : Shape.Next → Prop
  | .recursor _ => True
  | .lifting _ σ => σ.Fits ρ
  | .self => True

end

end Sic.Core
