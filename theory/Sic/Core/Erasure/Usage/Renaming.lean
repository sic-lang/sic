module

public import Sic.Core.Erasure.Usage
import Sic.Core.Erasure.Renaming

/-!
# Usage of the Renamed Terms of the Target Language

This module states that the usage of the target language of `Sic/Core/Erasure/Usage.lean` is kept by
the renamings of its variables: a term renamed by `α` reads each of its new variables as the
variables that `α` sends to it read, `α_* ν`, the sum of their multiplicities, which the
representation of the variables by de Bruijn indices needs, since the RFC names its variables.

ADE prove that the usage is kept by the weakenings, [`wkUsage`][ADE], in
`Graded/Usage/Weakening.agda`, for the terms of their type theory, whose target language has no
usage.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- `α_* ν`: the multiplicities of the variables renamed by `α`, each variable reading as the sum of
the multiplicities of the variables that `α` sends to it, those that it drops counting nowhere.

ADE: [`wkConₘ`][ADE], in `Graded/Context/Weakening.agda`. -/
def _root_.Sic.Grading.MultiplicityVector.rename {n m : Nat} (α : TargetRen n m)
    (ν : MultiplicityVector m) : MultiplicityVector n :=
  fun y => Multiplicity.sum fun x => if α x = some y then ν x else .zero

namespace MultiplicityVector

/-- ADE: [`wk-𝟘ᶜ`][ADE], in `Graded/Context/Weakening.agda`. -/
theorem rename_zero {n m : Nat} (α : TargetRen n m) :
    MultiplicityVector.rename α (𝟘ᵛ : MultiplicityVector m) = 𝟘ᵛ :=
  funext fun _ => by
    simp only [MultiplicityVector.rename, Sic.Math.Vector.zero, ite_self]
    exact Multiplicity.sum_zero

/-- ADE: [`wk-+ᶜ`][ADE], in `Graded/Context/Weakening.agda`. -/
theorem rename_add {n m : Nat} (α : TargetRen n m) (ν₁ ν₂ : MultiplicityVector m) :
    MultiplicityVector.rename α (ν₁ +ᶜ ν₂) =
      MultiplicityVector.rename α ν₁ +ᶜ MultiplicityVector.rename α ν₂ :=
  funext fun y => by
    simp only [MultiplicityVector.rename, Sic.Math.Vector.add]
    rw [← Multiplicity.sum_add]
    congr 1
    funext x
    split
    · rfl
    · rfl

/-- ADE: [`wk-·ᶜ`][ADE], in `Graded/Context/Weakening.agda`. -/
theorem rename_smul {n m : Nat} (α : TargetRen n m) (π : Multiplicity) (ν : MultiplicityVector m) :
    MultiplicityVector.rename α (π ·ᶜ ν) = π ·ᶜ MultiplicityVector.rename α ν :=
  funext fun y => by
    simp only [MultiplicityVector.rename, Sic.Math.Vector.smul]
    rw [← Multiplicity.sum_mul]
    congr 1
    funext x
    split
    · rfl
    · cases π <;> rfl

/-- ADE: [`wk-≤ᶜ`][ADE], in `Graded/Context/Weakening.agda`. -/
theorem rename_le {n m : Nat} (α : TargetRen n m) {ν₁ ν₂ : MultiplicityVector m} (h : ν₁ ≤ᶜ ν₂) :
    MultiplicityVector.rename α ν₁ ≤ᶜ MultiplicityVector.rename α ν₂ := fun _ =>
  Multiplicity.sum_le fun x => by
    split
    · exact h x
    · exact Multiplicity.le_refl' _

/-- ADE: [`wk-,≔`][ADE], in `Graded/Context/Weakening.agda`. -/
theorem rename_update {n m : Nat} (α : TargetRen n m) (x : Fin m) :
    MultiplicityVector.rename α (MultiplicityVector.update 𝟘ᵛ x .one) =
      ((α x).map fun y => MultiplicityVector.update 𝟘ᵛ y .one).getD 𝟘ᵛ :=
  funext fun y => by
    simp only [MultiplicityVector.rename]
    rw [Multiplicity.sum_single _ x fun j hj => by
      simp only [Sic.Math.Vector.update, Sic.Math.Vector.zero, hj, ↓reduceIte, ite_self]]
    cases α x with
    | none => simp [Sic.Math.Vector.zero]
    | some y' =>
      exact if h : y = y' then by simp [h, Sic.Math.Vector.update]
        else by simp [h, Ne.symm h, Sic.Math.Vector.update, Sic.Math.Vector.zero]

/-- The renaming that drops the `v` new variables reads each variable of the scope as it read. -/
theorem rename_drop {Γ : Scope} {v : Nat} (ν : MultiplicityVector (Γ.extend v).length) :
    MultiplicityVector.rename (TargetRen.drop Γ v) ν =
      fun y => ν ((y.addNat v).cast (Scope.length_extend Γ v).symm) :=
  funext fun y => by
    have hy : TargetRen.drop Γ v ((y.addNat v).cast (Scope.length_extend Γ v).symm) = some y := by
      have h : ¬ (((y.addNat v).cast (Scope.length_extend Γ v).symm : Fin _) : Nat) < v := by
        simp only [Fin.val_cast, Fin.val_addNat]
        omega
      simp only [TargetRen.drop, h, ↓reduceDIte, Option.some.injEq]
      exact Fin.ext (by simp only [Fin.val_cast, Fin.val_addNat]; omega)
    rw [MultiplicityVector.rename, Multiplicity.sum_single _
        ((y.addNat v).cast (Scope.length_extend Γ v).symm) fun j hj => by
      have hj' : TargetRen.drop Γ v j ≠ some y := fun e => hj (Fin.ext (by
        have := TargetRen.drop_eq_some e
        simp only [Fin.val_cast, Fin.val_addNat]
        omega))
      simp only [hj', ↓reduceIte]]
    simp only [hy, ↓reduceIte]

/-- A variable shifted above `a + b` new variables reads as it did. -/
theorem extendBinders_addNat {m a b : Nat} (φ : MultiplicityVector m) (πs : Fin a → Multiplicity)
    (πs' : Fin b → Multiplicity) (x : Fin m) :
    φ.extendBinders πs πs' (x.addNat (a + b)) = φ x := by
  have h₁ : ¬ ((x : Nat) + (a + b) < b) := by omega
  have h₂ : ¬ ((x : Nat) + (a + b) < a + b) := by omega
  simp only [MultiplicityVector.extendBinders, Fin.val_addNat, h₁, h₂, ↓reduceDIte,
    Nat.add_sub_cancel, Fin.eta]

theorem rename_extendBinders {n m a b : Nat} (α : TargetRen n m) (δ : MultiplicityVector m)
    (πs : Fin a → Multiplicity) (πs' : Fin b → Multiplicity) :
    MultiplicityVector.rename (α.lift (a + b)) (δ.extendBinders πs πs') =
      (MultiplicityVector.rename α δ).extendBinders πs πs' :=
  funext fun i => if hi : (i : Nat) < a + b then by
      -- A new variable is the image of itself only.
      have hR : (MultiplicityVector.rename α δ).extendBinders πs πs' i =
          δ.extendBinders πs πs' ⟨i, by omega⟩ := by
        simp only [MultiplicityVector.extendBinders, hi]
        exact if hb : (i : Nat) < b then by simp [hb] else by simp [hb]
      rw [hR, MultiplicityVector.rename, Multiplicity.sum_single _ ⟨i, by omega⟩ fun j hj => by
        have : TargetRen.lift α (a + b) j ≠ some i := by
          intro e
          apply hj
          exact if hj' : (j : Nat) < a + b then by
            rw [TargetRen.lift_of_lt α _ j hj'] at e
            exact Fin.ext (by have := congrArg Fin.val (Option.some.inj e); simpa using this)
          else by
            rw [TargetRen.lift_of_ge α _ j hj'] at e
            obtain ⟨y, -, hy⟩ := Option.map_eq_some_iff.mp e
            have := congrArg Fin.val hy
            simp only at this
            omega
        simp only [this, ↓reduceIte]]
      have hl : TargetRen.lift α (a + b) ⟨i, by omega⟩ = some i :=
        (TargetRen.lift_of_lt α _ _ hi).trans rfl
      simp only [hl, ↓reduceIte]
    else by
      -- A variable of the scope is the image of the variables of the scope that `α` sends to it.
      have hR : (MultiplicityVector.rename α δ).extendBinders πs πs' i =
          MultiplicityVector.rename α δ ⟨i - (a + b), by omega⟩ := by
        simp only [MultiplicityVector.extendBinders, show ¬ (i : Nat) < b by omega, hi,
          ↓reduceDIte]
      rw [hR, MultiplicityVector.rename, MultiplicityVector.rename,
        Multiplicity.sum_addNat (a + b) _ fun j hj => by
          have : TargetRen.lift α (a + b) j ≠ some i := by
            intro e
            rw [TargetRen.lift_of_lt α _ j hj] at e
            have := congrArg Fin.val (Option.some.inj e)
            simp only at this
            omega
          simp only [this, ↓reduceIte]]
      congr 1
      funext x
      have hl : TargetRen.lift α (a + b) (x.addNat (a + b)) =
          (α x).map fun y => y.addNat (a + b) := by
        rw [TargetRen.lift_of_ge α _ _ (by simp only [Fin.val_addNat]; omega)]
        congr 1
        exact congrArg α (Fin.ext (by simp only [Fin.val_addNat]; omega))
      rw [extendBinders_addNat, hl]
      cases hx : α x with
      | none => simp
      | some y =>
        have he : (y.addNat (a + b) = i) ↔ (y = ⟨(i : Nat) - (a + b), by omega⟩) :=
          ⟨fun e => Fin.ext (by
              have := congrArg Fin.val e
              simp only [Fin.val_addNat] at this ⊢
              omega),
            fun e => Fin.ext (by rw [e]; simp only [Fin.val_addNat]; omega)⟩
        simp only [Option.map_some, Option.some.injEq, he]

end MultiplicityVector

/-! ## Renaming

Each syntactic class of the target language keeps its usage along the renamings, which add up the
multiplicities of the variables that they merge. -/

mutual

/-- ADE: [`wkUsage`][ADE], in `Graded/Usage/Weakening.agda`. -/
theorem Target.Usage.rename {n m : Nat} (α : TargetRen n m) :
    {ν : MultiplicityVector m} → {M : Target m} → Target.Usage ν M →
      Target.Usage (MultiplicityVector.rename α ν) (M.rename α)
  | _, _, .var x => by
    rw [MultiplicityVector.rename_update]
    simp only [Target.rename]
    cases α x with
    | none => exact .erased
    | some y => exact .var y
  | _, _, .const .. => by
    rw [MultiplicityVector.rename_zero]
    exact .const ..
  | _, _, .erased => by
    rw [MultiplicityVector.rename_zero]
    exact .erased
  | _, _, .ctor hMs => .ctor (hMs.rename α)
  | _, _, .recursor hM hz hNs => by
    rw [MultiplicityVector.rename_add, MultiplicityVector.rename_smul]
    exact .recursor (hM.rename α) (fun h => by rw [hz h]; rfl) (hNs.rename α)
  | _, _, .obs hM hMs => by
    rw [MultiplicityVector.rename_add]
    exact .obs (hM.rename α) (hMs.rename α)
  | _, _, .corec hMs hPs => by
    rw [MultiplicityVector.rename_add]
    exact .corec (hMs.rename α) (hPs.rename α)
  | _, _, .sub h hle => .sub (h.rename α) (MultiplicityVector.rename_le α hle)

theorem Targets.Usage.rename {n m : Nat} (α : TargetRen n m) :
    {ν : MultiplicityVector m} → {Ms : Targets m} → Targets.Usage ν Ms →
      Targets.Usage (MultiplicityVector.rename α ν) (Ms.rename α)
  | _, _, .nil => by
    rw [MultiplicityVector.rename_zero]
    exact .nil
  | _, _, .cons hM hz hMs => by
    rw [MultiplicityVector.rename_add, MultiplicityVector.rename_smul]
    exact .cons (hM.rename α) (fun h => by rw [hz h]; rfl) (hMs.rename α)

theorem TargetBranches.Usage.rename {n m : Nat} (α : TargetRen n m) :
    {ρ : Multiplicity} → {χ : MultiplicityVector m} → {Ns : TargetBranches m} →
      TargetBranches.Usage ρ χ Ns →
        TargetBranches.Usage ρ (MultiplicityVector.rename α χ) (Ns.rename α)
  | _, _, _, .nil => .nil
  | _, _, _, .cons (δ := δ) (πs := πs) (πs' := πs') hN hχ hk hσ hNs => by
    have hN' := hN.rename (α.lift _)
    rw [MultiplicityVector.rename_extendBinders] at hN'
    refine .cons hN' ?_ hk hσ (hNs.rename α)
    have h := MultiplicityVector.rename_le α hχ
    rwa [MultiplicityVector.rename_add, MultiplicityVector.rename_smul] at h

theorem TargetCorecBranches.Usage.rename {n m : Nat} (α : TargetRen n m) :
    {δ : MultiplicityVector m} → {Ps : TargetCorecBranches m} → TargetCorecBranches.Usage δ Ps →
      TargetCorecBranches.Usage (MultiplicityVector.rename α δ) (Ps.rename α)
  | _, _, .nil => .nil
  | _, _, .cons hP hδ hr ho hPs => by
    have hP' := hP.rename (α.lift _)
    rw [MultiplicityVector.rename_extendBinders] at hP'
    refine .cons hP' (MultiplicityVector.rename_le α hδ) ?_ ho (hPs.rename α)
    have h := MultiplicityVector.rename_le α hr
    rwa [MultiplicityVector.rename_add, MultiplicityVector.rename_smul] at h

end

end Sic.Core
