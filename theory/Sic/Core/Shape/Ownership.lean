module

public import Sic.Core.Shape

/-!
# Ownerships of the Shapes

This module defines the ownerships that the shape of a nested result of annex 14 of RFC 36 carries,
at run time: the ownership of the result of a lifted destructor and the scale at which the
observation that it builds sees the arguments of its branch, read from the shape of its result, the
ownerships `ς` and `χ` that a shape has when its lifted destructors require `ς` of the value that
they observe and give their results that are motives the ownership `χ`, and the requirements of the
recursions on the observations of a field that a shape meets.

ADE have no nested fields.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- `own_χ(Υ)`: the ownership of the result of a lifted destructor whose result has the shape `Υ`,
`χ` for the recursor itself, and `1` for the corecursor of the next lifting and for the corecursor
of the lifting that holds the result, resumed, new values.
RFC: `\mathsf{own}_\Upsilon` -/
def Shape.Next.ownership (χ : Multiplicity) : Shape.Next → Multiplicity
  | .recursor _ => χ
  | .lifting _ _ => .one
  | .self => .one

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

/-- `Ξ ◀ ς; χ`: the shape has the ownerships `ς` and `χ` that the lifting declares for its
destructors and their results.
RFC: `\mathsf{uniform}_\Xi` -/
def Shape.Uniform (ς χ : Multiplicity) : Shape → Prop
  | .nil => True
  | .cons _ _ _ _ _ _ _ ψ ς' _ _ next rest =>
    ς' = ς ∧ ψ = ⟨some (next.ownership χ), fun _ => none⟩ ∧ next.Uniform ς χ ∧ rest.Uniform ς χ

/-- `Υ ◀ ς; χ`: the shape of a result has the ownerships `ς` and `χ`: the recursor itself and the
lifting that holds the result do, and the next lifting when its shape does.
RFC: `\mathsf{uniform}_\Upsilon` -/
def Shape.Next.Uniform (ς χ : Multiplicity) : Shape.Next → Prop
  | .recursor _ => True
  | .lifting _ σ => σ.Uniform ς χ
  | .self => True

end

/-- The ownerships of the arguments of the observation built for a lifted destructor, at the scale
`s`, given the ownerships `ō` of the arguments of its branch: the ownership of the variable of each
argument, `s · ō · π'`, and the requirement of its position in the observation when it is erased,
`↯` having every ownership.
RFC: `\mathsf{args}_\Xi` -/
def Shape.argOwnerships {c : Nat} (s : Multiplicity) (os πs ϱs πs' : Fin c → Multiplicity) :
    Fin c → Multiplicity :=
  fun k => if πs k = .zero then ϱs k else s * (os k * πs' k)

mutual

/-- `Ξ meets o; ς`: the shape meets the requirements of the observations of a field, whose branches
see the term of the recursor at the ownership `o`, the corecursors capturing the scope at `ς`.
A destructor never observed has the branch `↯`, which observes nothing, and the requirement `r̂` of
the recursion gives the rest, that the value keeps `o`.
RFC: `\mathsf{meets}_\Xi` -/
def Shape.Meets (o ς : Multiplicity) : Shape → Prop
  | .nil => True
  | .cons _ c ρᵢ πs ϱs πs' ϱs' _ _ ψ₀ ς₀ next rest =>
    (ρᵢ ≠ .zero → ς₀ ≤ o ∧ (∀ os : Fin c → Multiplicity, (∀ k, ϱs' k ≤ os k) →
      (∀ k, ϱs k ≤ Shape.argOwnerships (next.scale ς) os πs ϱs πs' k) ∧
      ∃ v, ψ₀.value (List.ofFn (Shape.argOwnerships (next.scale ς) os πs ϱs πs')) = some v) ∧
      next.Meets o ς) ∧
    rest.Meets o ς

/-- `Υ meets o; ς`: the shape of a result meets the requirements of the observations: the recursor
itself and the lifting that holds the result do, whose observations the enclosing shape meets, and
the next lifting when its shape does.
RFC: `\mathsf{meets}_\Upsilon` -/
def Shape.Next.Meets (o ς : Multiplicity) : Shape.Next → Prop
  | .recursor _ => True
  | .lifting _ σ => σ.Meets o ς
  | .self => True

end

mutual

/-- `Ξ keeps o; ς`: the observations of a field keep the ownership `o` of the term of the recursor:
`o` is within its product with the value `v` of the ownership of the result of each destructor
observed, so that `o` is within `v`, the ownership of the observation, when `o` is not `0`, while in
the target language an observation of a value of the ownership `0` has the ownership `0` too.
The requirement `r̂` of the recursion gives it along the prefixes of the paths of the destructors
observed.
RFC: `\mathsf{keeps}_\Xi` -/
def Shape.Keeps (o ς : Multiplicity) : Shape → Prop
  | .nil => True
  | .cons _ c ρᵢ πs ϱs πs' ϱs' _ _ ψ₀ _ next rest =>
    (ρᵢ ≠ .zero → (∀ os : Fin c → Multiplicity, (∀ k, ϱs' k ≤ os k) → ∀ v,
      ψ₀.value (List.ofFn (Shape.argOwnerships (next.scale ς) os πs ϱs πs')) = some v →
        o ≤ o * v) ∧
      next.Keeps o ς) ∧
    rest.Keeps o ς

/-- `Υ keeps o; ς`: the observations from the shape of a result keep the ownership `o`: the recursor
itself and the lifting that holds the result do, whose observations the enclosing shape keeps, and
the next lifting when its shape does.
RFC: `\mathsf{keeps}_\Upsilon` -/
def Shape.Next.Keeps (o ς : Multiplicity) : Shape.Next → Prop
  | .recursor _ => True
  | .lifting _ σ => σ.Keeps o ς
  | .self => True

end

/-- `Ξ requires o; ς`: the shape meets the requirements of the recursions on the observations of a
field, whose branches see the term of the recursor at the ownership `o`, the corecursors capturing
the scope at `ς`, so that each observation has the ownership `o`, as each level of the recursion.
The RFC writes the ownerships of the arguments of the observation `ō'`, which `Shape.argOwnerships`
gives.
The source checks the first part, `Shape.Meets`, and its requirement of the recursion gives the
second, `Shape.Keeps`, for a field used at run time.
RFC: `\mathsf{requires}_\Xi` -/
def Shape.Requires (o ς : Multiplicity) (σ : Shape) : Prop :=
  σ.Meets o ς ∧ σ.Keeps o ς

/-- `Υ requires o; ς`: the shape of a result meets the requirements of the recursions: the recursor
itself does, and the next lifting when its shape does. -/
def Shape.Next.Requires (o ς : Multiplicity) (next : Shape.Next) : Prop :=
  next.Meets o ς ∧ next.Keeps o ς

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

/-! ## Monotonicity

The ownership of the result of a destructor grows with the ownerships of its arguments. -/

theorem ResultOwnership.value_mono :
    {c : Nat} → (ψ : ResultOwnership Multiplicity c) → (os os' : Fin c → Multiplicity) →
      (∀ k, os k ≤ os' k) →
        Option.Rel (· ≤ ·) (ψ.value (List.ofFn os)) (ψ.value (List.ofFn os'))
  | 0, ψ, _, _, _ => by
    show Option.Rel _ ψ.constant ψ.constant
    cases ψ.constant with
    | none => exact .none
    | some c => exact .some (Multiplicity.le_refl' c)
  | _ + 1, ψ, os, os', h => by
    have ih := ResultOwnership.value_mono ψ.tail (fun k => os k.succ) (fun k => os' k.succ)
      fun k => h k.succ
    rw [List.ofFn_succ, List.ofFn_succ]
    show Option.Rel _ (Option.merge _ ((ψ.coefficient 0).map (os 0 * ·)) (ψ.tail.value _))
      (Option.merge _ ((ψ.coefficient 0).map (os' 0 * ·)) (ψ.tail.value _))
    generalize ψ.tail.value (List.ofFn fun k => os k.succ) = x at ih ⊢
    generalize ψ.tail.value (List.ofFn fun k => os' k.succ) = y at ih ⊢
    have hm : ∀ a b c : Multiplicity, a ≤ b → a * c ≤ b * c := by decide
    cases ψ.coefficient 0 with
    | none =>
      cases ih with
      | none => exact .none
      | some h => exact .some h
    | some c =>
      cases ih with
      | none => exact .some (hm _ _ c (h 0))
      | some h' =>
        exact .some ((by decide : ∀ a b c d : Multiplicity, a ≤ b → c ≤ d → a ⊓ c ≤ b ⊓ d) _ _ _ _
          (hm _ _ c (h 0)) h')

/-! ## Kept Ownerships

A shape keeps an ownership that it meets when the requirement is within each prefix of its paths,
scaled. -/

mutual

theorem Shape.keeps_of_prefixes {ς R o ϱ π : Multiplicity} (hR : R ≠ .zero) :
    (σ : Shape) → (a : Multiplicity) → σ.Meets (o * R) ς →
      (∀ y ∈ σ.prefixes ς a, R ≤ ϱ * y * π) → σ.Keeps (o * R) ς
  | .nil, _, _, _ => trivial
  | .cons _ c ρᵢ πs ϱs πs' ϱs' _ _ ψ₀ _ next rest, a, ⟨hm, hmr⟩, hy => by
    have hyr : ∀ y ∈ rest.prefixes ς a, R ≤ ϱ * y * π := fun y h => hy y (by
      simp only [Shape.prefixes]
      exact List.mem_append_right _ h)
    refine ⟨fun hρ => ?_, Shape.keeps_of_prefixes hR rest a hmr hyr⟩
    obtain ⟨_, hargs, hmn⟩ := hm hρ
    obtain ⟨-, w, hw⟩ := hargs ϱs' fun k => Multiplicity.le_refl' _
    have hy' : ∀ y ∈ (a * w) :: next.prefixes ς (a * w), R ≤ ϱ * y * π := fun y h => hy y (by
      simp only [Shape.prefixes, hρ, ↓reduceIte, hw, Option.getD_some]
      exact List.mem_append_left _ h)
    have hRw : R ≤ R * w :=
      (by decide : ∀ r ϱ a w π : Multiplicity, r ≠ .zero → r ≤ ϱ * (a * w) * π → r ≤ r * w)
        _ _ _ _ _ hR (hy' _ List.mem_cons_self)
    refine ⟨fun os hos v hv => ?_, Shape.Next.keeps_of_prefixes hR next (a * w) hmn
      fun y h => hy' y (List.mem_cons_of_mem _ h)⟩
    have hmono := ResultOwnership.value_mono ψ₀
      (Shape.argOwnerships (next.scale ς) ϱs' πs ϱs πs')
      (Shape.argOwnerships (next.scale ς) os πs ϱs πs') fun k => by
        unfold Shape.argOwnerships
        split
        · exact Multiplicity.le_refl' _
        · exact (by decide : ∀ s x y q : Multiplicity, x ≤ y → s * (x * q) ≤ s * (y * q))
            _ _ _ _ (hos k)
    rw [hw, hv] at hmono
    cases hmono with
    | some hwv =>
      exact (by decide : ∀ o R w v : Multiplicity, R ≤ R * w → w ≤ v → o * R ≤ o * R * v)
        _ _ _ _ hRw hwv

theorem Shape.Next.keeps_of_prefixes {ς R o ϱ π : Multiplicity} (hR : R ≠ .zero) :
    (next : Shape.Next) → (a : Multiplicity) → next.Meets (o * R) ς →
      (∀ y ∈ next.prefixes ς a, R ≤ ϱ * y * π) → next.Keeps (o * R) ς
  | .recursor _, _, _, _ => trivial
  | .lifting _ σ, a, hm, hy => Shape.keeps_of_prefixes hR σ a hm hy
  | .self, _, _, _ => trivial

end

end Sic.Core
