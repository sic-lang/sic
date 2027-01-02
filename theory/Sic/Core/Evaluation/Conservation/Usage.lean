module

public import Sic.Core.Erasure.Usage
public import Sic.Core.Evaluation.Conservation.Recursions

/-!
# Inversions of the Usage

This module states what the proof of the invariant of the conservation of the bindings reads of the
usage of the target language, by inversion: what the usage of a term of each form gives, and the
usage of a branch of a recursor and of a branch of a corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

namespace Target.Usage

variable {n : Nat}

theorem var_inv {x : Fin n} :
    {ν : MultiplicityVector n} → {M : Target n} → Target.Usage ν M → M = .var x →
    ν ≤ᶜ MultiplicityVector.update 𝟘ᵛ x .one
  | _, _, .var _, h => by
    cases h
    exact MultiplicityVector.le_refl _
  | _, _, .sub h hle, hM => MultiplicityVector.le_trans hle (var_inv h hM)
  | _, _, .const .., h | _, _, .erased, h | _, _, .ctor _, h | _, _, .recursor .., h
  | _, _, .obs .., h | _, _, .corec .., h => nomatch h

theorem zero_inv : {ν : MultiplicityVector n} → {M : Target n} → Target.Usage ν M →
    (M = .erased ∨ ∃ f qs ps, M = .const f qs ps) → ν ≤ᶜ 𝟘ᵛ
  | _, _, .const .., _ | _, _, .erased, _ => MultiplicityVector.le_refl _
  | _, _, .sub h hle, hM => MultiplicityVector.le_trans hle (zero_inv h hM)
  | _, _, .var _, h | _, _, .ctor _, h | _, _, .recursor .., h | _, _, .obs .., h
  | _, _, .corec .., h => by
    rcases h with h | ⟨_, _, _, h⟩ <;> exact nomatch h

theorem ctor_inv {i : Nat} {Ms : Targets n} :
    {ν : MultiplicityVector n} → {M : Target n} → Target.Usage ν M →
    M = .ctor i Ms → ∃ ν', ν ≤ᶜ ν' ∧ Targets.Usage ν' Ms
  | _, _, .ctor h, hM => by
    cases hM
    exact ⟨_, MultiplicityVector.le_refl _, h⟩
  | _, _, .sub h hle, hM =>
    have ⟨ν', hle', h'⟩ := ctor_inv h hM
    ⟨ν', MultiplicityVector.le_trans hle hle', h'⟩
  | _, _, .var _, h | _, _, .const .., h | _, _, .erased, h | _, _, .recursor .., h
  | _, _, .obs .., h | _, _, .corec .., h => nomatch h

theorem recursor_inv {ı : Option Nat} {ρ ϱ : Multiplicity} {M : Target n}
    {Ns : TargetBranches n} :
    {ν : MultiplicityVector n} → {M' : Target n} → Target.Usage ν M' → M' = .recursor ı ρ ϱ M Ns →
      ∃ ν₁ χ, ν ≤ᶜ (ρ ·ᶜ ν₁) +ᶜ χ ∧ Target.Usage ν₁ M ∧ (ρ = .zero → M = .erased) ∧
        TargetBranches.Usage ρ χ Ns
  | _, _, .recursor hM hz hNs, h => by
    cases h
    exact ⟨_, _, MultiplicityVector.le_refl _, hM, hz, hNs⟩
  | _, _, .sub h hle, hM =>
    have ⟨ν₁, χ, hle', h₁, hz, h₂⟩ := recursor_inv h hM
    ⟨ν₁, χ, MultiplicityVector.le_trans hle hle', h₁, hz, h₂⟩
  | _, _, .var _, h | _, _, .const .., h | _, _, .erased, h | _, _, .ctor _, h | _, _, .obs .., h
  | _, _, .corec .., h => nomatch h

theorem obs_inv {M : Target n} {i c : Nat} {ψ : ResultOwnership Multiplicity c}
    {ς : Multiplicity} {Ms : Targets n} :
    {ν : MultiplicityVector n} → {M' : Target n} → Target.Usage ν M' → M' = .obs M i ψ ς Ms →
      ∃ ν₁ ν₂, ν ≤ᶜ ν₁ +ᶜ ν₂ ∧ Target.Usage ν₁ M ∧ Targets.Usage ν₂ Ms
  | _, _, .obs hM hMs, h => by
    cases h
    exact ⟨_, _, MultiplicityVector.le_refl _, hM, hMs⟩
  | _, _, .sub h hle, hM =>
    have ⟨ν₁, ν₂, hle', h₁, h₂⟩ := obs_inv h hM
    ⟨ν₁, ν₂, MultiplicityVector.le_trans hle hle', h₁, h₂⟩
  | _, _, .var _, h | _, _, .const .., h | _, _, .erased, h | _, _, .ctor _, h
  | _, _, .recursor .., h
  | _, _, .corec .., h => nomatch h

theorem corec_inv {Ms : Targets n} {Ps : TargetCorecBranches n} :
    {ν : MultiplicityVector n} → {M' : Target n} → Target.Usage ν M' → M' = .corec Ms Ps →
      ∃ ν₁ δ, ν ≤ᶜ ν₁ +ᶜ δ ∧ Targets.Usage ν₁ Ms ∧ TargetCorecBranches.Usage δ Ps
  | _, _, .corec hMs hPs, h => by
    cases h
    exact ⟨_, _, MultiplicityVector.le_refl _, hMs, hPs⟩
  | _, _, .sub h hle, hM =>
    have ⟨ν₁, δ, hle', h₁, h₂⟩ := corec_inv h hM
    ⟨ν₁, δ, MultiplicityVector.le_trans hle hle', h₁, h₂⟩
  | _, _, .var _, h | _, _, .const .., h | _, _, .erased, h | _, _, .ctor _, h
  | _, _, .recursor .., h
  | _, _, .obs .., h => nomatch h

end Target.Usage

theorem TargetBranches.Usage.get {n : Nat} {ρ : Multiplicity} {χ : MultiplicityVector n} :
    {Ns : TargetBranches n} → TargetBranches.Usage ρ χ Ns → (i : Nat) → {a b : Nat} →
      {πs κs : Fin a → Multiplicity} → {πs' : Fin b → Multiplicity} →
      {ks : Fin b → RecursiveResult} →
      {N : Target (n + (a + b))} → Ns.get i = some ⟨a, b, πs, κs, πs', ks, N⟩ →
      ∃ δ : MultiplicityVector n, Target.Usage (δ.extendBinders πs πs') N ∧
        χ ≤ᶜ δ +ᶜ (Multiplicity.computed (List.ofFn ks) (List.ofFn πs') ·ᶜ χ) ∧
        (∀ (j : Nat) (k : RecursiveResult) (π : Multiplicity), (List.ofFn ks)[j]? = some k →
          k ≠ .erased → (List.ofFn πs')[j]? = some π → π ≠ .zero) ∧
        ∀ (j l : Nat) (σ : Shape), (List.ofFn ks)[j]? = some (.nested l σ) → σ.Fits ρ
  | _, .nil, _, _, _, _, _, _, _, _, h => nomatch h
  | _, .cons (πs' := πs') (ks := ks) hN hχ hk hσ _, 0, _, _, _, _, _, _, _, h => by
    cases h
    refine ⟨_, hN, Multiplicity.computed_ofFn ks πs' ▸ hχ, fun j k π hj hke hπ => ?_,
      fun j l σ hj => ?_⟩
    · obtain ⟨hjb, rfl⟩ : ∃ h, ks ⟨j, h⟩ = k := by simpa [List.getElem?_ofFn] using hj
      obtain rfl : πs' ⟨j, hjb⟩ = π := by simpa [List.getElem?_ofFn, hjb] using hπ
      exact hk ⟨j, hjb⟩ hke
    · obtain ⟨hjb, hkj⟩ : ∃ h, ks ⟨j, h⟩ = .nested l σ := by simpa [List.getElem?_ofFn] using hj
      exact hσ ⟨j, hjb⟩ l σ hkj
  | _, .cons _ _ _ _ hNs, i + 1, _, _, _, _, _, _, _, h => TargetBranches.Usage.get hNs i h

theorem TargetCorecBranches.Usage.get {n : Nat} {δ : MultiplicityVector n} :
    {Ps : TargetCorecBranches n} → TargetCorecBranches.Usage δ Ps → (i : Nat) →
      {o : Resumption} → {b c : Nat} → {πs ϱs : Fin b → Multiplicity} →
      {πs' ϱs' : Fin c → Multiplicity} → {ψ : ResultOwnership Multiplicity c} →
      {ς : Multiplicity} → {P : Target (n + (b + c))} →
      Ps.get i = some (o, ⟨b, c, πs, ϱs, πs', ϱs', ψ, ς, P⟩) →
      ∃ δᵢ : MultiplicityVector n, Target.Usage (δᵢ.extendBinders πs πs') P ∧ δ ≤ᶜ δᵢ ∧
        δ ≤ᶜ δᵢ +ᶜ (o.factor ·ᶜ δ) ∧ o.Wf
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | _, .cons hP hδ hr ho _, 0, _, _, _, _, _, _, _, _, _, _, h => by
    cases h
    exact ⟨_, hP, hδ, hr, ho⟩
  | _, .cons _ _ _ _ hPs, i + 1, _, _, _, _, _, _, _, _, _, _, h =>
    TargetCorecBranches.Usage.get hPs i h

end Sic.Core
