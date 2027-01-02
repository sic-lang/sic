module

public import Sic.Core.Erasure

/-!
# Corecursors of the Nested Results

This module defines the corecursor that a nested result of a branch of a recursor of the target
language of annex 19 of RFC 36 gives at run time, `b.Ξ`.
The evaluation builds its branches from the branches of the recursor and from the shape `Ξ`, as the
rule `(res_D)` of annex 14 builds the corecursor of the lifting from the observations of the field,
one branch for each destructor of the shape, which observes the field by the destructor that it
lifts and gives the result of this observation: the recursor on it, or the corecursor of the
next lifting.
The corecursor of `(res_D)` has one empty state over the parameters that vary of the lifting, at the
arguments that vary of the instance followed by the field, and its branches observe the binder `y`
of this state, which the field instantiates.
The corecursor built here has no state, and its scope is the scope of the recursor with the field,
its variable `0`, which its branches observe in place of `y`, so that the evaluation binds the field
before it captures this scope.
Each built branch observes a path from the field, the field itself or an observation of it at the
level before, and the branches of the recursor are shifted under the arguments of each built branch.
A result of a recursive destructor is a position of the lifting itself, which its corecursor resumes
at the observation of the field; below another lifting, the corecursor of this lifting gives the
position as it is, and the corecursor of the lifting at the top resumes it through the map of the
types that hold it.
When the recursor is of the multiplicity `0`, its term is erased, and the field too: the recursor
then runs on `↯` instead of the observation, which is never evaluated, by the only case of the type
of the motive, which the shape gives.

ADE have no nested fields.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- `(x̄ ▶ π̄ ◀ ϱ̄)`: the variables `xs` as terms, the first one first, each at the multiplicity and
the requirement of its position, and `↯` at a position of the multiplicity `0`, whose value is never
read. -/
def Targets.ofVars {n : Nat} : {c : Nat} → (Fin c → Multiplicity) → (Fin c → Multiplicity) →
    (Fin c → Fin n) → Targets n
  | 0, _, _, _ => .nil
  | _ + 1, πs, ϱs, xs =>
    .cons (πs 0) (ϱs 0) (if πs 0 = .zero then .erased else .var (xs 0))
      (Targets.ofVars (fun k => πs k.succ) (fun k => ϱs k.succ) (fun k => xs k.succ))

/-- The variable of the argument `k` of a built branch, over the `m` variables of its scope, no
entry of a state and the `c` arguments, the last one first. -/
def Shape.argVar (m c : Nat) (k : Fin c) : Fin (m + (0 + c)) :=
  ⟨c - 1 - k, by omega⟩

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

theorem Shape.Next.resumption_of_isOpen : {next : Shape.Next} → next.isOpen = false →
    next.resumption = .none
  | .recursor _, _ | .lifting true _, _ => rfl
  | .lifting false _, h | .self, h => nomatch h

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
When `ρ` is `0`, the recursor runs on `↯`, as the erasure of a recursor on an erased term, with the
only case that the shape gives it.
At a position `self`, it is `next(M)`, which the lifting at the top around it resumes into the same
corecursor at `M`, read as often as the factor `ω` allows, and `↯` when
`ρ` is `0`, which is never read; the position stores `M` at the multiplicity `ω`, that of the cell
of the field that the resumption rebinds to it, and requires no ownership of `M`, of the requirement
`ω`.
The trial departs from this formula of the RFC, where the recursor of the multiplicity `0` runs on
the term of the skeleton of the motive.
RFC: `\mathsf{body}_\Upsilon` -/
def Shape.Next.body {m : Nat} (ρ ϱ : Multiplicity) : Shape.Next → Target m → TargetBranches m →
    Target m
  | .recursor ı, M, Ns => .recursor ı ρ ϱ (if ρ = .zero then .erased else M) Ns
  | .lifting top σ, M, Ns => .corec .nil (σ.branches top ρ ϱ M Ns)
  | .self, M, _ => .ctor 0 (.cons .omega .omega (if ρ = .zero then .erased else M) .nil)

end

theorem _root_.Sic.Grading.Multiplicity.mul_meet_eq_zero :
    ∀ ρ a b : Multiplicity, ρ * (a ⊓ b) = .zero → ρ * a = .zero ∧ ρ * b = .zero := by
  decide

theorem _root_.Sic.Grading.Multiplicity.mul_mul_eq_zero :
    ∀ ρ ρᵢ f : Multiplicity, ρᵢ ≠ .zero → ρ * (ρᵢ * f) = .zero → ρ * f = .zero := by
  decide

theorem Shape.mul_factor_cons_eq_zero {ρ : Multiplicity} {i c : Nat} {ρᵢ : Multiplicity}
    {πs ϱs πs' ϱs' : Fin c → Multiplicity} {ψ : ResultOwnership Multiplicity c} {ς : Multiplicity}
    {ψ₀ : ResultOwnership Multiplicity c} {ς₀ : Multiplicity} {next : Shape.Next} {rest : Shape}
    (h : ρ * (Shape.cons i c ρᵢ πs ϱs πs' ϱs' ψ ς ψ₀ ς₀ next rest).factor = .zero) :
    ρ * (ρᵢ * next.factor) = .zero ∧ ρ * rest.factor = .zero := by
  cases rest with
  | nil => exact ⟨h, by cases ρ <;> rfl⟩
  | cons => exact Multiplicity.mul_meet_eq_zero _ _ _ h

mutual

/-- The reason of the guard of `(own_N̄.,)`: where `ρ · factor(Ξ) = 0`, the branches built do not
read the term observed, so that the ownership of a nested result asks nothing of its field there. -/
theorem Shape.branches_eq_of_mul_factor {m : Nat} {top : Bool} {ρ : Multiplicity}
    (ϱ : Multiplicity) :
    (σ : Shape) → ρ * σ.factor = .zero → (O O' : Target m) → (Ns : TargetBranches m) →
      σ.branches top ρ ϱ O Ns = σ.branches top ρ ϱ O' Ns
  | .nil, _, _, _, _ => rfl
  | .cons i c ρᵢ πs ϱs πs' ϱs' ψ ς ψ₀ ς₀ next rest, h, O, O', Ns => by
    have h' := Shape.mul_factor_cons_eq_zero h
    simp only [Shape.branches]
    rw [Shape.branches_eq_of_mul_factor ϱ rest h'.2 O O' Ns]
    by_cases hρᵢ : ρᵢ = .zero
    · simp only [hρᵢ, ↓reduceIte]
    · simp only [hρᵢ, ↓reduceIte]
      rw [Shape.Next.body_eq_of_mul_factor ϱ next
        (Multiplicity.mul_mul_eq_zero _ _ _ hρᵢ h'.1)]

theorem Shape.Next.body_eq_of_mul_factor {m : Nat} {ρ : Multiplicity} (ϱ : Multiplicity) :
    (next : Shape.Next) → ρ * next.factor = .zero → (O O' : Target m) → (Ns : TargetBranches m) →
      next.body ρ ϱ O Ns = next.body ρ ϱ O' Ns
  | .recursor _, h, _, _, _ => by
    have hρ : ρ = .zero := (Multiplicity.modality.semiring.mul_one ρ).symm.trans h
    simp only [Shape.Next.body, hρ, ↓reduceIte]
  | .lifting _ σ, h, O, O', Ns => by
    simp only [Shape.Next.body]
    rw [Shape.branches_eq_of_mul_factor ϱ σ h O O' Ns]
  | .self, h, _, _, _ => by
    have hρ : ρ = .zero := by revert h; cases ρ <;> decide
    simp only [Shape.Next.body, hρ, ↓reduceIte]

end

/-- `nested_{ρ,ϱ}(x, Ξ, N̄)`, `b.Ξ` at run time: the corecursor without state of the shape `Ξ` for
the recursor `rec_ρ · ◀ ϱ with N̄`, over the variables of the scope of the recursor and the field,
the variable `0`, whose branches observe the field, as `(res_D)` builds the result of a nested
field.
RFC: `\mathsf{nested}_\Xi` -/
def Target.nested {n : Nat} (ρ ϱ : Multiplicity) (Ξ : Shape) (Ns : TargetBranches n) :
    Target (n + 1) :=
  .corec .nil (Ξ.branches true ρ ϱ (.var 0) (Ns.rename (TargetRen.shift n 1)))

end Sic.Core
