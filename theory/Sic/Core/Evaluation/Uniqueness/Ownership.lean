module

public import Sic.Core.Erasure.Ownership
public import Sic.Core.Evaluation

/-!
# Inversions of the Ownership

This module states what the proof of the invariant of the uniqueness at run time reads of the
ownership of the target language, by inversion: what the ownership of a term of each form gives, and
the ownership of the term of a position, of a branch of a recursor and of a branch of a corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

namespace Target.Ownership

variable {Ω : Name → Multiplicity} {n : Nat} {φ : MultiplicityVector n}

theorem var_inv {x : Fin n} : {o : Multiplicity} → {M : Target n} →
    Target.Ownership Ω φ o M → M = .var x → o ≤ φ x
  | _, _, .var _, h => by
    cases h
    exact Multiplicity.le_refl' _
  | _, _, .sub h hle, hM => Multiplicity.le_trans' _ _ _ hle (var_inv h hM)
  | _, _, .const .., h | _, _, .erased _, h | _, _, .ctor _, h
  | _, _, .recursor .., h | _, _, .obs .., h
  | _, _, .obsZero .., h | _, _, .corec .., h => nomatch h

theorem const_inv {f : Name} {qs : List Quality} {ps : List Grade} :
    {o : Multiplicity} → {M : Target n} →
      Target.Ownership Ω φ o M → M = .const f qs ps → o ≤ Ω f
  | _, _, .const .., h => by
    cases h
    exact Multiplicity.le_refl' _
  | _, _, .sub h hle, hM => Multiplicity.le_trans' _ _ _ hle (const_inv h hM)
  | _, _, .var _, h | _, _, .erased _, h | _, _, .ctor _, h
  | _, _, .recursor .., h | _, _, .obs .., h
  | _, _, .obsZero .., h | _, _, .corec .., h => nomatch h

theorem ctor_inv {i : Nat} {Ms : Targets n} :
    {o : Multiplicity} → {M : Target n} → Target.Ownership Ω φ o M → M = .ctor i Ms →
      ∃ os, Targets.Ownership Ω φ os Ms
  | _, _, .ctor h, hM => by
    cases hM
    exact ⟨_, h⟩
  | _, _, .sub h _, hM => ctor_inv h hM
  | _, _, .var _, h | _, _, .const .., h | _, _, .erased _, h
  | _, _, .recursor .., h | _, _, .obs .., h
  | _, _, .obsZero .., h | _, _, .corec .., h => nomatch h

theorem recursor_inv {ρ ϱ : Multiplicity} {M : Target n} {Ns : TargetBranches n} :
    {o : Multiplicity} → {M' : Target n} →
      Target.Ownership Ω φ o M' → M' = .recursor ρ ϱ M Ns →
      ∃ o₁ o' ς χ, Target.Ownership Ω φ o₁ M ∧ TargetBranches.Ownership Ω φ ρ (o₁ * ϱ) o' ς χ Ns ∧
        o ≤ o'
  | _, _, .recursor hM hNs, h => by
    cases h
    exact ⟨_, _, _, _, hM, hNs, Multiplicity.le_refl' _⟩
  | _, _, .sub h hle, hM =>
    have ⟨o₁, o', ς, χ, h₁, h₂, hle'⟩ := recursor_inv h hM
    ⟨o₁, o', ς, χ, h₁, h₂, Multiplicity.le_trans' _ _ _ hle hle'⟩
  | _, _, .var _, h | _, _, .const .., h | _, _, .erased _, h | _, _, .ctor _, h
  | _, _, .obs .., h
  | _, _, .obsZero .., h | _, _, .corec .., h => nomatch h

theorem obs_inv {M : Target n} {i c : Nat} {ψ : ResultOwnership Multiplicity c}
    {ς : Multiplicity} {Ms : Targets n} :
    {o : Multiplicity} → {M' : Target n} → Target.Ownership Ω φ o M' → M' = .obs M i ψ ς Ms →
      ∃ o₁ v os, Target.Ownership Ω φ o₁ M ∧ Targets.Ownership Ω φ os Ms ∧
        ψ.value os = some v ∧ ς ≤ o₁ ∧ (o = .one → v = .one)
  | _, _, .obs hM hMs hv hς, h => by
    cases h
    exact ⟨_, _, _, hM, hMs, hv, hς, id⟩
  | _, _, .obsZero hM hMs hv hς, h => by
    cases h
    exact ⟨_, _, _, hM, hMs, hv, hς, nofun⟩
  | _, _, .sub h hle, hM =>
    have ⟨o₁, v, os, h₁, h₂, hv, hς, hle'⟩ := obs_inv h hM
    ⟨o₁, v, os, h₁, h₂, hv, hς, fun h => hle' (Multiplicity.eq_one_of_one_le _ (h ▸ hle))⟩
  | _, _, .var _, h | _, _, .const .., h | _, _, .erased _, h | _, _, .ctor _, h
  | _, _, .recursor .., h | _, _, .corec .., h => nomatch h

theorem corec_inv {Ms : Targets n} {Ps : TargetCorecBranches n} :
    {o : Multiplicity} → {M' : Target n} → Target.Ownership Ω φ o M' → M' = .corec Ms Ps →
      ∃ os, Targets.Ownership Ω φ os Ms ∧ TargetCorecBranches.Ownership Ω φ Ps
  | _, _, .corec hMs hPs, h => by
    cases h
    exact ⟨_, hMs, hPs⟩
  | _, _, .sub h _, hM => corec_inv h hM
  | _, _, .var _, h | _, _, .const .., h | _, _, .erased _, h | _, _, .ctor _, h
  | _, _, .recursor .., h | _, _, .obs .., h | _, _, .obsZero .., h => nomatch h

end Target.Ownership

namespace Target.Ownership

theorem ctor_le {Ω : Name → Multiplicity} {n : Nat} {φ : MultiplicityVector n} {i : Nat}
    {Ms : Targets n} : {o : Multiplicity} → {M : Target n} → Target.Ownership Ω φ o M →
      M = .ctor i Ms → o ≤ .one
  | _, _, .ctor _, _ => Multiplicity.le_refl' _
  | _, _, .sub h hle, hM => Multiplicity.le_trans' _ _ _ hle (ctor_le h hM)
  | _, _, .var _, h | _, _, .const .., h | _, _, .erased _, h
  | _, _, .recursor .., h | _, _, .obs .., h
  | _, _, .obsZero .., h | _, _, .corec .., h => nomatch h

end Target.Ownership

theorem Targets.Ownership.get {Ω : Name → Multiplicity} {n : Nat} {φ : MultiplicityVector n} :
    {os : List Multiplicity} → {Ms : Targets n} → Targets.Ownership Ω φ os Ms → {k : Nat} →
      {ϱ : Multiplicity} → Ms.requirements[k]? = some ϱ → ∃ o, os[k]? = some o ∧ ϱ ≤ o
  | _, _, .nil, _, _, h => by simp [Targets.requirements] at h
  | _, _, .cons _ hϱ _, 0, _, h => by
    cases h
    exact ⟨_, rfl, hϱ⟩
  | _, _, .cons _ _ hMs, k + 1, _, h => hMs.get (k := k) (by simpa [Targets.requirements] using h)

theorem Targets.Ownership.length {Ω : Name → Multiplicity} {n : Nat} {φ : MultiplicityVector n} :
    {os : List Multiplicity} → {Ms : Targets n} → Targets.Ownership Ω φ os Ms →
      os.length = Ms.multiplicities.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ hMs => congrArg (· + 1) hMs.length

theorem TargetBranches.Ownership.get {Ω : Name → Multiplicity} {n : Nat}
    {φ : MultiplicityVector n} {ρ o o' ς χ : Multiplicity} : {Ns : TargetBranches n} →
    TargetBranches.Ownership Ω φ ρ o o' ς χ Ns → (i : Nat) → {a b : Nat} →
      {πs κs : Fin a → Multiplicity} → {πs' : Fin b → Multiplicity} →
      {ks : Fin b → RecursiveResult} → {N : Target (n + (a + b))} →
      Ns.get i = some ⟨a, b, πs, κs, πs', ks, N⟩ →
      Target.Ownership Ω
        (φ.extendBinders (fun l => o * κs l) (fun j => (ks j).ownership o' * πs' j)) o' N ∧
      ∀ (j : Fin b) (l : Fin a) (σ : Shape), ks j = .nested l σ →
        σ.Uniform ς χ ∧ (ρ * σ.factor ≠ .zero → σ.Requires o ς ∧ o ≤ ς * (o * κs l))
  | _, .nil, _, _, _, _, _, _, _, _, h => nomatch h
  | _, .cons hN _ hks _, 0, _, _, _, _, _, _, _, h => by
    cases h
    exact ⟨hN, hks⟩
  | _, .cons _ _ _ hNs, i + 1, _, _, _, _, _, _, _, h => TargetBranches.Ownership.get hNs i h

theorem TargetCorecBranches.Ownership.get {Ω : Name → Multiplicity} {n : Nat}
    {φ : MultiplicityVector n} : {Ps : TargetCorecBranches n} →
    TargetCorecBranches.Ownership Ω φ Ps → (i : Nat) → {k : Resumption} → {b c : Nat} →
      {πs ϱs : Fin b → Multiplicity} → {πs' ϱs' : Fin c → Multiplicity} →
      {ψ : ResultOwnership Multiplicity c} → {ς : Multiplicity} → {P : Target (n + (b + c))} →
      Ps.get i = some (k, ⟨b, c, πs, ϱs, πs', ϱs', ψ, ς, P⟩) →
      (∀ (os : Fin c → Multiplicity) (v : Multiplicity), (∀ l, ϱs' l ≤ os l) →
        (k = .none ∧ ψ.value (List.ofFn os) = some v ∨ k ≠ .none ∧ v = .one) →
        Target.Ownership Ω (MultiplicityVector.extendBinders (ς ·ᶜ φ)
          (fun l => ς * ϱs l * πs l) (fun l => os l * πs' l)) v P) ∧
      (k.IsLeaf → ∃ χ, ψ = ⟨some χ, fun _ => none⟩)
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | _, .cons hP hψ _, 0, _, _, _, _, _, _, _, _, _, _, h => by
    cases h
    exact ⟨hP, hψ⟩
  | _, .cons _ _ hPs, i + 1, _, _, _, _, _, _, _, _, _, _, h =>
    TargetCorecBranches.Ownership.get hPs i h

end Sic.Core
