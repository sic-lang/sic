module

public import Sic.Core.Erasure.Nested
public import Sic.Core.Erasure.Usage.Renaming

/-!
# Usage of the Corecursors of the Nested Results

This module states that the branches that the evaluation builds for the corecursor of a nested
result, in `Sic/Core/Erasure/Nested.lean`, read the variables of the scope as the factor of the
shape times the vector `ν` of the branches of the recursor allows, when the shape fits the recursor.
An observation of the corecursor runs one built branch, which runs the recursor once on the
observation of the field, or captures the scope in the corecursor of the next lifting, whose
observations read it as its factor allows, and the multiplicity of the destructor scales these
reads, so that the meet of these factors, the factor of the shape, bounds them all.

ADE have no nested fields.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

namespace MultiplicityVector

theorem rename_shift {n a b : Nat} (ν : MultiplicityVector n) :
    MultiplicityVector.rename (TargetRen.shift n (a + b)) ν =
      ν.extendBinders (fun _ : Fin a => .zero) (fun _ : Fin b => .zero) :=
  funext fun i => if hi : (i : Nat) < a + b then by
      have h0 : (fun x : Fin n => if TargetRen.shift n (a + b) x = some i then ν x else .zero) =
          fun _ => .zero := funext fun x => by
        have : TargetRen.shift n (a + b) x ≠ some i := fun e => by
          have := congrArg Fin.val (Option.some.inj e)
          simp only [Fin.val_addNat] at this
          omega
        simp only [this, ↓reduceIte]
      rw [MultiplicityVector.rename, h0, Multiplicity.sum_zero]
      simp only [MultiplicityVector.extendBinders, hi, ↓reduceDIte]
      split <;> rfl
    else by
      rw [MultiplicityVector.rename, Multiplicity.sum_single _ ⟨(i : Nat) - (a + b), by omega⟩
        fun x hx => by
          have : TargetRen.shift n (a + b) x ≠ some i := fun e => hx (Fin.ext (by
            have := congrArg Fin.val (Option.some.inj e)
            simp only [Fin.val_addNat] at this
            simp only
            omega))
          simp only [this, ↓reduceIte]]
      have : TargetRen.shift n (a + b) ⟨(i : Nat) - (a + b), by omega⟩ = some i :=
        congrArg some (Fin.ext (by simp only [Fin.val_addNat]; omega))
      simp only [this, ↓reduceIte, MultiplicityVector.extendBinders,
        show ¬ (i : Nat) < b by omega, hi, ↓reduceDIte]

theorem nested_zero {n : Nat} (f ρ : Multiplicity) (χ : MultiplicityVector n) :
    (f ·ᶜ ((ρ ·ᶜ MultiplicityVector.update 𝟘ᵛ 0 .one) +ᶜ
      MultiplicityVector.rename (TargetRen.shift n 1) χ)) 0 = f * ρ := by
  show f * (ρ * MultiplicityVector.update 𝟘ᵛ 0 .one 0 +
    MultiplicityVector.rename (TargetRen.shift n (0 + 1)) χ 0) = f * ρ
  rw [rename_shift (a := 0) (b := 1)]
  simp [MultiplicityVector.update, Sic.Math.Vector.update, MultiplicityVector.extendBinders]
  cases f <;> cases ρ <;> rfl

theorem nested_succ {n : Nat} (f ρ : Multiplicity) (χ : MultiplicityVector n) (x : Fin n) :
    (f ·ᶜ ((ρ ·ᶜ MultiplicityVector.update 𝟘ᵛ 0 .one) +ᶜ
      MultiplicityVector.rename (TargetRen.shift n 1) χ)) x.succ = f * χ x := by
  show f * (ρ * MultiplicityVector.update 𝟘ᵛ 0 .one x.succ +
    MultiplicityVector.rename (TargetRen.shift n (0 + 1)) χ (x.addNat (0 + 1))) =
    f * χ x
  rw [rename_shift (a := 0) (b := 1), extendBinders_addNat]
  simp [MultiplicityVector.update, Sic.Math.Vector.update, Fin.succ_ne_zero]
  cases f <;> cases ρ <;> rfl

end MultiplicityVector

theorem Targets.Usage.ofVars {n : Nat} : {c : Nat} → (πs ϱs : Fin c → Multiplicity) →
    (xs : Fin c → Fin n) →
      Targets.Usage (MultiplicityVector.rename (fun k => some (xs k)) πs)
        (Targets.ofVars πs ϱs xs)
  | 0, πs, _, xs => by
    have h : MultiplicityVector.rename (fun k => some (xs k)) πs = 𝟘ᵛ := funext fun _ => rfl
    rw [h]
    exact .nil
  | c + 1, πs, ϱs, xs => by
    have hs := Targets.Usage.ofVars (fun k => πs k.succ) (fun k => ϱs k.succ) (fun k => xs k.succ)
    have hM : Target.Usage (if πs 0 = .zero then 𝟘ᵛ else MultiplicityVector.update 𝟘ᵛ (xs 0) .one)
        (if πs 0 = .zero then .erased else .var (xs 0)) := by
      split
      · exact .erased
      · exact .var _
    have h := Targets.Usage.cons (π := πs 0) (ϱ := ϱs 0) hM
      (fun h0 => by simp only [h0, ↓reduceIte]; exact .erased) hs
    have he : (πs 0 ·ᶜ (if πs 0 = .zero then 𝟘ᵛ else MultiplicityVector.update 𝟘ᵛ (xs 0) .one)) +ᶜ
        MultiplicityVector.rename (fun k => some (xs k.succ)) (fun k => πs k.succ) =
          MultiplicityVector.rename (fun k => some (xs k)) πs := funext fun y => by
      show πs 0 * (if πs 0 = .zero then 𝟘ᵛ else MultiplicityVector.update 𝟘ᵛ (xs 0) .one) y +
          Multiplicity.sum (fun k => if some (xs k.succ) = some y then πs k.succ else .zero) =
        (if some (xs 0) = some y then πs 0 else .zero) +
          Multiplicity.sum (fun k => if some (xs k.succ) = some y then πs k.succ else .zero)
      congr 1
      by_cases h0 : πs 0 = .zero
      · simp only [h0, ↓reduceIte]
        split <;> rfl
      · simp only [h0, ↓reduceIte, Sic.Math.Vector.update, Option.some.injEq]
        by_cases hy : xs 0 = y
        · simp only [hy, ↓reduceIte]
          cases πs 0 <;> rfl
        · simp only [Ne.symm hy, hy, ↓reduceIte]
          cases πs 0 <;> rfl
    exact he ▸ h

namespace MultiplicityVector

theorem rename_argVar {m c : Nat} (πs : Fin c → Multiplicity) :
    MultiplicityVector.rename (fun k => some (Shape.argVar m c k)) πs =
      MultiplicityVector.extendBinders (𝟘ᵛ : MultiplicityVector m) (fun _ : Fin 0 => .zero) πs :=
  funext fun i => by
    have hv : ∀ k : Fin c, (Shape.argVar m c k : Nat) = c - 1 - k := fun _ => rfl
    by_cases hi : (i : Nat) < c
    · rw [MultiplicityVector.rename, Multiplicity.sum_single _ ⟨c - 1 - i, by omega⟩
        fun k hk => by
          have : some (Shape.argVar m c k) ≠ some i := fun e => hk (Fin.ext (by
            have := congrArg Fin.val (Option.some.inj e); rw [hv] at this; simp only; omega))
          simp only [this, ↓reduceIte]]
      have : some (Shape.argVar m c ⟨c - 1 - i, by omega⟩) = some i :=
        congrArg some (Fin.ext (by rw [hv]; simp only; omega))
      simp only [this, ↓reduceIte, MultiplicityVector.extendBinders, hi, ↓reduceDIte]
    · have h0 : (fun k : Fin c => if some (Shape.argVar m c k) = some i then πs k else .zero) =
          fun _ => .zero := funext fun k => by
        have : some (Shape.argVar m c k) ≠ some i :=
          fun e => by have := congrArg Fin.val (Option.some.inj e); rw [hv] at this; omega
        simp only [this, ↓reduceIte]
      rw [MultiplicityVector.rename, h0, Multiplicity.sum_zero]
      simp only [MultiplicityVector.extendBinders, hi, ↓reduceDIte]
      split <;> rfl

end MultiplicityVector

mutual

theorem TargetCorecBranches.Usage.branches {ρ ϱ : Multiplicity} :
    {m : Nat} → {ν χ : MultiplicityVector m} → {M : Target m} → {Ns : TargetBranches m} →
      (σ : Shape) → {π : Multiplicity} → Target.Usage ν M → TargetBranches.Usage ρ χ Ns →
        σ.Fits ρ → (σ ≠ .nil → π ≤ σ.factor) →
          TargetCorecBranches.Usage (π ·ᶜ ((ρ ·ᶜ ν) +ᶜ χ)) (σ.branches ρ ϱ M Ns)
  | _, _, _, _, _, .nil, _, _, _, _, _ => .nil
  | m, ν, χ, M, Ns, .cons i c ρᵢ πs ϱs πs' ϱs' ψ ς ψ₀ ς₀ next rest, π, hM, hNs,
      ⟨hfit, hnext, hrest⟩, hπ => by
    have hπ := hπ Shape.noConfusion
    have hfactor : π ≤ ρᵢ * next.factor := by
      cases rest
      · exact hπ
      · exact Multiplicity.le_trans' _ _ _ hπ
          ((by decide : ∀ a b : Multiplicity, a ⊓ b ≤ a) _ _)
    have hrest' := TargetCorecBranches.Usage.branches (ϱ := ϱ) rest hM hNs hrest fun hn => by
      cases rest
      · exact absurd rfl hn
      · exact Multiplicity.le_trans' _ _ _ hπ ((by decide : ∀ a b : Multiplicity, a ⊓ b ≤ b) _ _)
    have hle : π ·ᶜ ((ρ ·ᶜ ν) +ᶜ χ) ≤ᶜ (ρᵢ * next.factor) ·ᶜ ((ρ ·ᶜ ν) +ᶜ χ) :=
      fun x => Multiplicity.mul_le_mul_right' _ _ _ hfactor
    refine .cons (δᵢ := (ρᵢ * next.factor) ·ᶜ ((ρ ·ᶜ ν) +ᶜ χ)) ?_ hle
      (fun x => by
        cases next with
        | self =>
          exact (by decide : ∀ π r w b : Multiplicity, π ≤ r * .omega → π * w ≤ b →
            π * w ≤ b + .omega * (π * w)) _ _ _ _ hfactor (hle x)
        | recursor _ | lifting _ =>
          exact (by decide : ∀ a b : Multiplicity, a ≤ b → a ≤ b + .zero * a) _ _ (hle x))
      (.leaf (by cases next <;> nofun) (by cases next <;> nofun)) hrest'
    by_cases hz : ρᵢ = .zero
    · subst hz
      simp only [↓reduceIte]
      refine .sub .erased fun x => ?_
      simp only [MultiplicityVector.extendBinders, Sic.Math.Vector.smul, Sic.Math.Vector.add,
        Sic.Math.Vector.zero]
      split
      · exact (by decide : ∀ a r f p : Multiplicity, a ≤ r * (.zero * f) * p → a ≤ .zero) _ _ _ _
          (hfit _)
      · split
        · omega
        · exact (by decide : ∀ f y : Multiplicity, Multiplicity.zero * f * y ≤ .zero) _ _
    · simp only [hz, ↓reduceIte]
      have hO := Target.Usage.obs (i := i) (ψ := ψ₀) (ς := ς₀)
        (hM.rename (TargetRen.shift m (0 + c)))
        (Targets.Usage.ofVars πs ϱs (Shape.argVar m c))
      have hB := Target.Usage.body (ϱ := ϱ) next hO (hNs.rename (TargetRen.shift m (0 + c))) hnext
      rw [MultiplicityVector.rename_shift, MultiplicityVector.rename_shift,
        MultiplicityVector.rename_argVar] at hB
      refine .sub hB fun x => ?_
      simp only [MultiplicityVector.extendBinders, Sic.Math.Vector.smul, Sic.Math.Vector.add,
        Sic.Math.Vector.zero]
      split
      · exact (by decide : ∀ a r i f p : Multiplicity, i ≠ .zero → a ≤ r * (i * f) * p →
            a ≤ f * (r * (.zero + p) + .zero)) _ _ _ _ _ hz (hfit _)
      · split
        · omega
        · exact (by decide : ∀ r i f v y : Multiplicity, i ≠ .zero →
              i * f * (r * v + y) ≤ f * (r * (v + .zero) + y)) _ _ _ _ _ hz

theorem Target.Usage.body {ρ ϱ : Multiplicity} {m : Nat}
    {ν χ : MultiplicityVector m} {O : Target m} {Ns : TargetBranches m} :
    (next : Shape.Next) → Target.Usage ν O → TargetBranches.Usage ρ χ Ns → next.Fits ρ →
      Target.Usage (next.factor ·ᶜ ((ρ ·ᶜ ν) +ᶜ χ)) (next.body ρ ϱ O Ns)
  | .recursor K, hO, hNs, _ => by
    rw [show Shape.Next.factor (.recursor K) = .one from rfl,
      (MultiplicityVector.module Multiplicity.modality).one_smul]
    by_cases hρ : ρ = .zero
    · subst hρ
      have h := Target.Usage.recursor (ρ := .zero) (ϱ := ϱ) K.target_isData.usage
        (fun _ => K.target_isData) hNs
      simp only [↓reduceIte, Shape.Next.body]
      rwa [(MultiplicityVector.module Multiplicity.modality).zero_smul,
        ← (MultiplicityVector.module Multiplicity.modality).zero_smul ν] at h
    · simp only [hρ, ↓reduceIte, Shape.Next.body]
      exact .recursor hO (fun h => absurd h hρ) hNs
  | .lifting σ, hO, hNs, hσ => by
    have h := Target.Usage.corec .nil
      (TargetCorecBranches.Usage.branches (ϱ := ϱ) σ hO hNs hσ fun _ => Multiplicity.le_refl' _)
    rwa [MultiplicityVector.zero_add] at h
  | .self, hO, _, _ => by
    by_cases hρ : ρ = .zero
    · subst hρ
      simp only [Shape.Next.body, ↓reduceIte]
      refine .sub (.ctor (.cons .erased (fun _ => .erased) .nil)) fun x => ?_
      simp only [Shape.Next.factor, Sic.Math.Vector.smul, Sic.Math.Vector.add,
        Sic.Math.Vector.zero]
      exact (by decide : ∀ a c : Multiplicity,
        Multiplicity.omega * (.zero * a + c) ≤ .zero * .omega * .zero + .zero) _ _
    · simp only [Shape.Next.body, hρ, ↓reduceIte]
      refine .sub (.ctor (.cons hO (fun h => absurd
        ((by decide : ∀ r : Multiplicity, r * .omega = .zero → r = .zero) _ h) hρ) .nil))
        fun x => ?_
      simp only [Shape.Next.factor, Sic.Math.Vector.smul, Sic.Math.Vector.add,
        Sic.Math.Vector.zero]
      exact (by decide : ∀ r a c : Multiplicity, r ≠ .zero →
        Multiplicity.omega * (r * a + c) ≤ r * .omega * a + .zero) _ _ _ hρ

end

theorem Target.Usage.nested {ρ ϱ : Multiplicity} {n : Nat}
    {χ : MultiplicityVector n} {σ : Shape} {Ns : TargetBranches n}
    (hNs : TargetBranches.Usage ρ χ Ns)
    (hσ : σ.Fits ρ) :
    Target.Usage
      (σ.factor ·ᶜ ((ρ ·ᶜ MultiplicityVector.update 𝟘ᵛ 0 .one) +ᶜ
        MultiplicityVector.rename (TargetRen.shift n 1) χ))
      (Target.nested ρ ϱ σ Ns) := by
  have h := Target.Usage.corec .nil
    (TargetCorecBranches.Usage.branches (ϱ := ϱ) σ (.var 0)
      (hNs.rename (TargetRen.shift n 1)) hσ fun _ => Multiplicity.le_refl' _)
  rwa [MultiplicityVector.zero_add] at h

end Sic.Core
