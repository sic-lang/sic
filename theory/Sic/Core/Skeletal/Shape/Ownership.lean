module

public import Sic.Core.Shape.Ownership
public import Sic.Core.Skeletal.Shape

/-!
# Ownerships of the Shapes

This module defines the requirements of the recursions on the observations of a field that a shape
of annex 14 meets.
The definitions are those of RFC 36, with the skeletons, beside those of
`Sic/Core/Shape/Ownership.lean`.
-/

@[expose] public section

namespace Sic.Core.Skeletal

open Sic.Grading

/-- `scale_ς(Υ)`: the ownership by which the observation built for a destructor whose result has the
shape `Υ` sees the arguments of its branch: `1` when the recursor runs on it in the branch, and `ς`
when the corecursor of the next lifting captures it, whose observations see their scope at `ς`;
the position of the lifting that holds the result holds it as the branch evaluates it, at `1` too.
RFC: `\mathsf{scale}_\Upsilon` -/
def Shape.Next.scale (ς : Multiplicity) : Shape.Next → Multiplicity
  | .recursor _ => .one
  | .lifting _ _ => ς
  | .self => .one

mutual

/-- The products `π · ψ₁⁻ · … · ψ_h⁻` along the prefixes `d₁ … d_h` of the paths of the shape, other
than the empty one, after a prefix of the product `π`.
Each `ψ⁻` is the value of the ownership of the result of the destructor that a destructor of the
path lifts at the least ownerships of the arguments of its branch, or `1` when this value is not
defined.
RFC: `\mathsf{prefixes}_\Xi` -/
def Shape.prefixes (ς π : Multiplicity) : Shape → List Multiplicity
  | .nil => []
  | .cons _ _ ρᵢ πs ϱs πs' ϱs' _ _ ψ₀ _ next rest =>
    (if ρᵢ = .zero then [] else
      let π' := π *
        (ψ₀.value (List.ofFn (Shape.argOwnerships (next.scale ς) ϱs' πs ϱs πs'))).getD .one
      π' :: next.prefixes ς π') ++ rest.prefixes ς π

/-- The products along the prefixes of the paths of the shape of a result, after a prefix of the
product `π`: none for the recursor itself, where the paths end, none for the lifting that holds the
result, whose paths the enclosing shape lists, and those of the next lifting.
RFC: `\mathsf{prefixes}_\Upsilon` -/
def Shape.Next.prefixes (ς π : Multiplicity) : Shape.Next → List Multiplicity
  | .recursor _ => []
  | .lifting _ σ => σ.prefixes ς π
  | .self => []

end

/-- What the shape of a nested field gives the requirement of the recursion: for each prefix
`d₁ … d_h` of each of its paths, the empty one included, the product `ς · ψ₁⁻ · … · ψ_h⁻` of the
requirement `ς` of the corecursors on the values that they observe and of the values `ψ⁻` of the
ownerships of the results of the destructors of the prefix at the least ownerships of their
arguments, so that the field `x_b` of the requirement `r_b`, used with the grade `q_b`, gives the
pairs `q_b ◀ r_b · ς · ψ₁⁻ · … · ψ_h⁻`.
RFC: `\mathsf{recursion}_\Xi` -/
def Shape.recursion (ς : Multiplicity) (σ : Shape) : List Multiplicity :=
  ς :: σ.prefixes ς ς

end Sic.Core.Skeletal
