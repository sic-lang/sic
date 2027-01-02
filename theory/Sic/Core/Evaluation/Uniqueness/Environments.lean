module

public import Sic.Core.Evaluation.Claims
import Sic.Core.Evaluation.Conservation.Environments
import Sic.Core.Evaluation.Conservation.Usage

/-!
# Environments

This module states what the proof of the invariant of the uniqueness at run time reads of the reach
and the claims of an environment under another usage: the environment of a term whose usage is above
the one that its reach reads, the environment of the term of a position, an environment that a term
never reads linearly, and the scope of a corecursor that resumes.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

theorem Heap.EnvReach.sub {H : Heap} {g : Heap.Annotation} {n : Nat} {E : List Nat}
    {φ ν ν' : MultiplicityVector n} {U_E F : Demand} (hE : Heap.EnvReach H g E ν U_E)
    (hle : ν ≤ᶜ ν') (hc : ∀ b, Heap.EnvClaims H g E φ ν b → F b + U_E b ≠ .omega) :
    ∃ U', Heap.EnvReach H g E ν' U' ∧
      (∀ b, Heap.EnvClaims H g E φ ν' b → F b + U' b ≠ .omega) ∧
      ∀ b, U_E b = .zero → U' b = .zero := by
  obtain ⟨U', hU', hE'⟩ := hE.toEnvSum.le hle
  refine ⟨U', hE'.toEnvReach, fun b hb => ?_, fun b hb => ?_⟩
  · have h := hc b (hb.imp fun x hx =>
      (by decide : ∀ x y : Multiplicity, x ≤ y → y ≠ .zero → x ≠ .zero) _ _ (hle x) hx)
    exact (by decide : ∀ f x y : Multiplicity, x ≤ y → f + x ≠ .omega → f + y ≠ .omega) _ _ _
      (hU' b) h
  · exact Multiplicity.eq_zero_of_le_of_eq_zero _ _ (hU' b) hb

theorem Target.Usage.atPosition {H : Heap} {g : Heap.Annotation} {n : Nat} {E : List Nat}
    {φ ν₁ ν₂ : MultiplicityVector n} {π : Multiplicity} {M : Target n} {U₁ U₂ F : Demand}
    (hν₁ : Target.Usage ν₁ M) (hz : π = .zero → M = .erased)
    (hE₁ : Heap.EnvSum H (Heap.ValueReach H g) E ν₁ U₁)
    (hc : ∀ b, Heap.EnvClaims H g E φ ((π ·ᶜ ν₁) +ᶜ ν₂) b →
      F b + (π * U₁ b + U₂ b) ≠ .omega) :
    ∃ (ν₁' : MultiplicityVector n) (U₁' : Demand), Target.Usage ν₁' M ∧
      Heap.EnvReach H g E ν₁' U₁' ∧ (∀ b, π * U₁ b = .zero → U₁' b = .zero) ∧
      ∀ b, Heap.EnvClaims H g E φ ν₁' b → (F b + U₂ b) + U₁' b ≠ .omega := by
  by_cases hπ : π = .zero
  · exact ⟨𝟘ᵛ, 𝟘ᵛ, hz hπ ▸ .erased, hE₁.zero.toEnvReach, fun _ _ => rfl,
      fun b ⟨x, _, _, _, hx, _⟩ => absurd rfl hx⟩
  · refine ⟨ν₁, U₁, hν₁, hE₁.toEnvReach, fun b hb =>
      (by decide : ∀ π u : Multiplicity, π ≠ .zero → π * u = .zero → u = .zero) _ _ hπ hb,
      fun b hb => ?_⟩
    have h := hc b (hb.imp fun x hx => (by decide : ∀ π u v : Multiplicity, π ≠ .zero →
      u ≠ .zero → π * u + v ≠ .zero) _ _ _ hπ hx)
    exact (by decide : ∀ f π u v : Multiplicity, π ≠ .zero → f + (π * u + v) ≠ .omega →
      f + v + u ≠ .omega) _ _ _ _ hπ h

/-- An environment that a term never reads linearly refers to each address never or more than
once. -/
theorem Heap.EnvReach.zero_or_omega {H : Heap} {g : Heap.Annotation} {n : Nat} {E : List Nat}
    {ν : MultiplicityVector n} {U : Demand} (h : Heap.EnvReach H g E ν U) (hν : ν ≤ᶜ 𝟘ᵛ)
    (b : Nat) : U b = .zero ∨ U b = .omega := by
  have hω : Multiplicity.omega ·ᶜ ν = ν := funext fun x =>
    (by decide : ∀ y : Multiplicity, y ≤ .zero → .omega * y = y) _ (hν x)
  have h' := (h.toEnvSum.smul .omega).toEnvReach
  rw [hω] at h'
  rw [h.det h']
  exact (by decide : ∀ u : Multiplicity, .omega * u = .zero ∨ .omega * u = .omega) (U b)

/-- The part `π · ν` of an environment, read non-linearly unless `π` is `0`, refers to each address
never or more than once. -/
theorem Heap.EnvReach.zero_or_omega_smul {H : Heap} {g : Heap.Annotation} {n : Nat}
    {E : List Nat} {π : Multiplicity} {ν : MultiplicityVector n} {U : Demand}
    (h : Heap.EnvReach H g E (π ·ᶜ ν) U) (hν : π ≠ .zero → ν ≤ᶜ 𝟘ᵛ) (b : Nat) :
    U b = .zero ∨ U b = .omega := h.zero_or_omega (fun x => by
    by_cases hπ0 : π = .zero
    · subst hπ0
      exact (by decide : ∀ y : Multiplicity, .zero * y ≤ .zero) _
    · exact (by decide : ∀ π y : Multiplicity, y ≤ .zero → π * y ≤ .zero) _ _ (hν hπ0 x)) b

theorem Heap.EnvReach.length {H : Heap} {g : Heap.Annotation} : {n : Nat} → {E : List Nat} →
    {ν : MultiplicityVector n} → {U : Demand} → Heap.EnvReach H g E ν U → E.length = n
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ _ hE => congrArg (· + 1) hE.length

/-- The scope of a corecursor that a term builds is shared when the corecursor resumes, if the scope
refers once at most to what the term claims through it: a corecursor that resumes reads its scope
non-linearly, so that the reach of its scope refers more than once to the cell of each variable that
it uses, which it would claim if it owned the variable alone. -/
theorem Heap.EnvReach.resumeShared {H : Heap} {g : Heap.Annotation} {n : Nat} {E : List Nat}
    {φ δ : MultiplicityVector n} {U : Demand} (hE : Heap.EnvReach H g E δ U)
    {Ps : TargetCorecBranches n} (hδ : TargetCorecBranches.Usage δ Ps)
    (hc : ∀ b, Heap.EnvClaims H g E φ δ b → U b ≠ .omega) : Ps.ResumeShared φ δ := by
  intro i k b hi hk x hφ
  obtain ⟨δi, -, hle, hres, -⟩ := hδ.get _ hi
  have hδ0 : δ ≤ᶜ 𝟘ᵛ := fun x =>
    (by decide : ∀ f d e : Multiplicity, f ≠ .zero → d ≤ e → d ≤ e + f * d → d ≤ .zero) _ _ _
      hk (hle x) (hres x)
  refine Decidable.byContradiction fun hx => ?_
  obtain ⟨c, hcell⟩ : ∃ c, E[(x : Nat)]? = some c :=
    ⟨_, List.getElem?_eq_getElem (hE.length ▸ x.2)⟩
  have hcl : Heap.EnvClaims H g E φ δ c := ⟨x, c, hcell, hφ, hx, .self c⟩
  exact (hE.zero_or_omega hδ0 _).elim (hcl.reach_ne_zero hE) (hc _ hcl)

end Sic.Core
