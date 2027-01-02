module

public import Sic.Core.Erasure.Nested
public import Sic.Core.Skeletal.Erasure

/-!
# Corecursors of the Nested Results

This module defines the corecursor of annex 19 that a nested result of a branch of a recursor gives
at run time.
The definitions are those of RFC 36, with the skeletons, beside those of
`Sic/Core/Erasure/Nested.lean`.
-/

@[expose] public section

namespace Sic.Core.Skeletal

open Sic.Grading

/-- `(x̄ ▶ π̄ ◀ ϱ̄)`: the variables `xs` as terms, the first one first, each at the multiplicity and
the requirement of its position, and `↯` at a position of the multiplicity `0`, whose value is never
read, which holds data. -/
def Targets.ofVars {n : Nat} : {c : Nat} → (Fin c → Multiplicity) → (Fin c → Multiplicity) →
    (Fin c → Fin n) → Targets n
  | 0, _, _, _ => .nil
  | _ + 1, πs, ϱs, xs =>
    .cons (πs 0) (ϱs 0) (if πs 0 = .zero then .erased else .var (xs 0))
      (Targets.ofVars (fun k => πs k.succ) (fun k => ϱs k.succ) (fun k => xs k.succ))

mutual

/-- The resumptions of the results of the destructors of a lifting below the top, by the lifting at
the top around it.
A destructor of the multiplicity `0`, which is never observed at run time, resumes no position.
RFC: `\mathsf{resumption}_\Upsilon` -/
def Shape.cases : Shape → ResumptionCases
  | .nil => .nil
  | .cons _ _ ρᵢ _ _ _ _ _ _ _ _ next rest =>
    .cons 0 ρᵢ (if ρᵢ = .zero then .none else next.resumption) rest.cases

/-- The resumption of a result of the shape `Υ` by the lifting at the top around it: `rebind` at a
position `self`, which resumes the same corecursor, that of its positions through the map of a
lifting below the top, and none at the recursor and at a lifting at the top, which hold no position
of the lifting around them.
RFC: `\mathsf{resumption}_\Upsilon` -/
def Shape.Next.resumption : Shape.Next → Resumption
  | .recursor _ | .lifting true _ => .none
  | .lifting false σ => .codata σ.cases 0
  | .self => .rebind

end

mutual

/-- `branches_{ρ,ϱ}(Ξ, M, N̄)`: the branches built from the shape `Ξ` for the recursor
`rec_ρ · ◀ ϱ with N̄` on the observations of the term `M`, the path from the field.
At the top, each branch resumes the positions `self` of its result, and below the top, no branch
does: the corecursor of the lifting at the top resumes them when it is observed.
The term and the branches are shifted under the arguments, which the RFC names by fresh variables
instead.
RFC: `\mathsf{branches}_\Xi` -/
def Shape.branches {m : Nat} (top : Bool) (ρ ϱ : Multiplicity) : Shape → Target m →
    TargetBranches m → TargetCorecBranches m
  | .nil, _, _ => .nil
  | .cons i c ρᵢ πs ϱs πs' ϱs' ψ ς ψ₀ ς₀ next rest, M, Ns =>
    .cons (if top then next.resumption else .none) 0 c Fin.elim0 Fin.elim0 πs' ϱs' ψ ς
      (if ρᵢ = .zero then .erased else
        next.body ρ ϱ
          (.obs (M.rename (TargetRen.shift m (0 + c))) i ψ₀ ς₀
            (Targets.ofVars πs ϱs (Shape.argVar m c)))
          (Ns.rename (TargetRen.shift m (0 + c))))
      (rest.branches top ρ ϱ M Ns)

/-- `body_{ρ,ϱ}(Υ, M, N̄)`: the result of the observation `M` of a field.
When `ρ` is `0`, the recursor runs on the term of the skeleton of the motive, as the erasure of a
recursor on an erased term.
At a position `self`, it is `next(M)`, which the lifting at the top around it resumes into the same
corecursor at `M`, read as often as the factor `ω` allows, and `↯` when
`ρ` is `0`, which is never read; the position stores `M` at the multiplicity `ω`, that of the cell
of the field that the resumption rebinds to it, and requires no ownership of `M`, of the requirement
`ω`.
RFC: `\mathsf{body}_\Upsilon` -/
def Shape.Next.body {m : Nat} (ρ ϱ : Multiplicity) : Shape.Next → Target m → TargetBranches m →
    Target m
  | .recursor K, M, Ns => .recursor ρ ϱ (if ρ = .zero then K.target else M) Ns
  | .lifting top σ, M, Ns => .corec .nil (σ.branches top ρ ϱ M Ns)
  | .self, M, _ => .ctor 0 (.cons .omega .omega (if ρ = .zero then .erased else M) .nil)

end

/-- `nested_{ρ,ϱ}(x, Ξ, N̄)`, `b.Ξ` at run time: the corecursor without state of the shape `Ξ` for
the recursor `rec_ρ · ◀ ϱ with N̄`, over the variables of the scope of the recursor and the field,
the variable `0`, whose branches observe the field, as `(res_D)` builds the result of a nested
field.
RFC: `\mathsf{nested}_\Xi` -/
def Target.nested {n : Nat} (ρ ϱ : Multiplicity) (Ξ : Shape) (Ns : TargetBranches n) :
    Target (n + 1) :=
  .corec .nil (Ξ.branches true ρ ϱ (.var 0) (Ns.rename (TargetRen.shift n 1)))

end Sic.Core.Skeletal
