module

public import Sic.Core.Evaluation.Demand

/-!
# Demands

This module states what the proof of the invariant of the conservation of the bindings reads of the
order and the operations of the demands: the order is a preorder that the operations preserve, the
sums are rearranged up to associativity and commutativity, the cells that successive runs allocate
add up, and the uses of a trace count its reads.
A part of a scope that a closure reads only non-linearly is the same part at the factor `ω`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- The part `π · ν` of a scope read non-linearly unless `π` is `0` is the part `(π · ω) · ν`. -/
theorem MultiplicityVector.mul_omega_smul {n : Nat} {π : Multiplicity}
    {ν : MultiplicityVector n} (hν : π ≠ .zero → ν ≤ᶜ 𝟘ᵛ) : (π * .omega) ·ᶜ ν = π ·ᶜ ν :=
  funext fun x =>
    (by decide : ∀ π y : Multiplicity, (π ≠ .zero → y ≤ .zero) → π * .omega * y = π * y)
      π (ν x) fun h => hν h x

namespace Demand

theorem le_refl (D : Demand) : D ≤ᶜ D := fun c => Multiplicity.le_refl' (D c)

theorem le_trans {D₁ D₂ D₃ : Demand} (h₁ : D₁ ≤ᶜ D₂) (h₂ : D₂ ≤ᶜ D₃) : D₁ ≤ᶜ D₃ :=
  fun c => Multiplicity.le_trans' _ _ _ (h₁ c) (h₂ c)

theorem le_of_eq {D₁ D₂ : Demand} (h : D₁ = D₂) : D₁ ≤ᶜ D₂ := h ▸ le_refl D₁

theorem add_le_add {D₁ D₂ D₃ D₄ : Demand} (h₁ : D₁ ≤ᶜ D₂) (h₂ : D₃ ≤ᶜ D₄) :
    D₁ +ᶜ D₃ ≤ᶜ D₂ +ᶜ D₄ :=
  Sic.Math.Vector.add_le_add Multiplicity.modality h₁ h₂

theorem smul_le_smul (π : Multiplicity) {D₁ D₂ : Demand} (h : D₁ ≤ᶜ D₂) : π ·ᶜ D₁ ≤ᶜ π ·ᶜ D₂ :=
  Sic.Math.Vector.smul_le_smul Multiplicity.modality π h

theorem add_assoc (D₁ D₂ D₃ : Demand) : D₁ +ᶜ D₂ +ᶜ D₃ = D₁ +ᶜ (D₂ +ᶜ D₃) :=
  (Sic.Math.Vector.module Multiplicity.modality).add_assoc D₁ D₂ D₃

theorem add_comm (D₁ D₂ : Demand) : D₁ +ᶜ D₂ = D₂ +ᶜ D₁ :=
  (Sic.Math.Vector.module Multiplicity.modality).add_comm D₁ D₂

theorem zero_add (D : Demand) : 𝟘ᵛ +ᶜ D = D :=
  (Sic.Math.Vector.module Multiplicity.modality).zero_add D

theorem add_zero (D : Demand) : D +ᶜ 𝟘ᵛ = D := by
  rw [add_comm, zero_add]

theorem smul_add (π : Multiplicity) (D₁ D₂ : Demand) : π ·ᶜ (D₁ +ᶜ D₂) = π ·ᶜ D₁ +ᶜ π ·ᶜ D₂ :=
  (Sic.Math.Vector.module Multiplicity.modality).smul_add π D₁ D₂

theorem mul_smul (π₁ π₂ : Multiplicity) (D : Demand) : (π₁ * π₂) ·ᶜ D = π₁ ·ᶜ (π₂ ·ᶜ D) :=
  (Sic.Math.Vector.module Multiplicity.modality).mul_smul π₁ π₂ D

theorem zero_smul (D : Demand) : Multiplicity.zero ·ᶜ D = 𝟘ᵛ :=
  (Sic.Math.Vector.module Multiplicity.modality).zero_smul D

theorem smul_zero (π : Multiplicity) : π ·ᶜ (𝟘ᵛ : Demand) = 𝟘ᵛ :=
  (Sic.Math.Vector.module Multiplicity.modality).smul_zero π

theorem smul_unit_le {ϖ : Multiplicity} (hϖ : ϖ ≠ .zero) (c : Nat) : ϖ ·ᶜ unit c ≤ᶜ unit c :=
  fun _ => Multiplicity.mul_le_self ϖ _ hϖ

end Demand

theorem Demand.allocated_self (H : Heap) : Demand.allocated H H = 𝟘ᵛ := by
  funext c
  simp only [Demand.allocated]
  split
  · rename_i h
    rw [List.getElem?_eq_none h]
    rfl
  · rfl

theorem Demand.allocated_trans {H₁ H₂ H₃ : Heap} (h₁ : H₁.Extends H₂) (h₂ : H₂.Extends H₃) :
    Demand.allocated H₁ H₃ = Demand.allocated H₁ H₂ +ᶜ Demand.allocated H₂ H₃ := by
  funext c
  have hl₁ := h₁.length_le
  show _ = Demand.allocated H₁ H₂ c + Demand.allocated H₂ H₃ c
  simp only [Demand.allocated]
  by_cases hc₁ : H₁.length ≤ c
  · by_cases hc₂ : H₂.length ≤ c
    · rw [List.getElem?_eq_none hc₂]
      simp only [hc₁, hc₂, ↓reduceIte]
      exact (Multiplicity.modality.semiring.zero_add _).symm
    · have hc₂' : c < H₂.length := Nat.lt_of_not_le hc₂
      obtain ⟨v, hv⟩ : ∃ v, H₂[c]? = some v := ⟨_, List.getElem?_eq_getElem hc₂'⟩
      rw [h₂.getElem? hv, hv]
      simp only [hc₁, hc₂, ↓reduceIte]
      exact (Multiplicity.modality.semiring.add_zero _).symm
  · have hc₂ : ¬ H₂.length ≤ c := fun h => hc₁ (Nat.le_trans hl₁ h)
    simp only [hc₁, hc₂, ↓reduceIte]
    rfl

theorem Demand.allocated_append {H : Heap} {v : Value} (hv : ∀ π a, v ≠ .cell π a) :
    Demand.allocated H (H ++ [v]) = 𝟘ᵛ := by
  funext c
  simp only [Demand.allocated]
  split
  · rename_i h
    rcases Nat.lt_or_ge c (H.length + 1) with hc | hc
    · have hc' : c = H.length := by omega
      subst hc'
      rw [List.getElem?_concat_length]
      split
      · rename_i π a h'
        cases h'
        exact (hv π a rfl).elim
      · rfl
    · rw [List.getElem?_eq_none (by simp; omega)]
      rfl
  · rfl

instance : Std.Associative (α := Demand) (· +ᶜ ·) := ⟨Demand.add_assoc⟩

instance : Std.Commutative (α := Demand) (· +ᶜ ·) := ⟨Demand.add_comm⟩

theorem Demand.uses_nil : Demand.uses [] = 𝟘ᵛ := rfl

theorem Demand.smul_add₃ (ϖ : Multiplicity) (D₁ D₂ D₃ : Demand) :
    ϖ ·ᶜ (D₁ +ᶜ D₂ +ᶜ D₃) = ϖ ·ᶜ D₁ +ᶜ ϖ ·ᶜ D₂ +ᶜ ϖ ·ᶜ D₃ := by
  rw [Demand.smul_add, Demand.smul_add]

theorem Demand.add_le_add_right {D₁ D₂ : Demand} (h : D₁ ≤ᶜ D₂) (D : Demand) :
    D₁ +ᶜ D ≤ᶜ D₂ +ᶜ D :=
  Demand.add_le_add h (Demand.le_refl D)

theorem Demand.add_le_add_left (D : Demand) {D₁ D₂ : Demand} (h : D₁ ≤ᶜ D₂) :
    D +ᶜ D₁ ≤ᶜ D +ᶜ D₂ :=
  Demand.add_le_add (Demand.le_refl D) h

theorem Demand.smul_le_zero {ϖ : Multiplicity} {D : Demand} (h : D ≤ᶜ 𝟘ᵛ) : ϖ ·ᶜ D ≤ᶜ 𝟘ᵛ := by
  have h' := Demand.smul_le_smul ϖ h
  rwa [Demand.smul_zero] at h'

theorem Demand.add_le_of_le_zero {D₁ D₂ : Demand} (h : D₁ ≤ᶜ 𝟘ᵛ) : D₁ +ᶜ D₂ ≤ᶜ D₂ := by
  have h' := Demand.add_le_add_right h D₂
  rwa [Demand.zero_add] at h'

/-- The order of the demands chains in a calculation. -/
instance : Trans (α := Demand) (β := Demand) (γ := Demand) (· ≤ᶜ ·) (· ≤ᶜ ·) (· ≤ᶜ ·) :=
  ⟨Demand.le_trans⟩

theorem Demand.uses_eq_one {R : List Nat} {c : Nat} : Demand.uses R c = .one ↔ R.count c = 1 := by
  simp only [Demand.uses]
  split <;> simp_all

theorem Demand.uses_eq_zero {R : List Nat} {c : Nat} : Demand.uses R c = .zero ↔ R.count c = 0 := by
  simp only [Demand.uses]
  split <;> simp_all

end Sic.Core
