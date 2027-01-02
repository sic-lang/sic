module

public import Sic.Core.Erasure.Ownership
import Sic.Core.Erasure.Renaming

/-!
# Ownership of the Renamed Terms of the Target Language

This module states that the ownership of the target language of `Sic/Core/Erasure/Ownership.lean` is
kept by the renamings of its variables: a term renamed by `α` has the ownership of the term, given
ownerships of its new variables that give each variable that `α` renames the ownership of the
variable, which the representation of the variables by de Bruijn indices needs, since the RFC names
its variables.

ADE have no ownership.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

theorem _root_.Sic.Grading.MultiplicityVector.extendBinders_lift {n m a b : Nat}
    (α : TargetRen n m) {φ' : MultiplicityVector n} {φ : MultiplicityVector m}
    (hφ : ∀ x y, α x = some y → φ' y = φ x) (πs : Fin a → Multiplicity)
    (πs' : Fin b → Multiplicity) (i : Fin (m + (a + b))) (j : Fin (n + (a + b)))
    (hij : α.lift (a + b) i = some j) :
    φ'.extendBinders πs πs' j = φ.extendBinders πs πs' i :=
  if hab : (i : Nat) < a + b then by
    rw [TargetRen.lift_of_lt α _ i hab] at hij
    cases hij
    simp only [MultiplicityVector.extendBinders, hab, ↓reduceDIte]
  else by
    rw [TargetRen.lift_of_ge α _ i hab] at hij
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hij
    simp only [MultiplicityVector.extendBinders, show ¬ (i : Nat) < b by omega, hab,
      show ¬ ((y : Nat) + (a + b) < b) by omega,
      show ¬ ((y : Nat) + (a + b) < a + b) by omega, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta]
    exact hφ _ _ hy

/-! ## Renaming

Each syntactic class of the target language keeps its ownership along the renamings. -/

mutual

theorem Target.Ownership.rename {Ω : Name → Multiplicity} {n m : Nat} (α : TargetRen n m)
    {φ' : MultiplicityVector n} {φ : MultiplicityVector m} (hφ : ∀ x y, α x = some y → φ' y = φ x) :
    {o : Multiplicity} → {M : Target m} → Target.Ownership Ω φ o M →
      Target.Ownership Ω φ' o (M.rename α)
  | _, _, .var x => by
    simp only [Target.rename]
    cases hx : α x with
    | none => exact .erased _
    | some y =>
      rw [← hφ x y hx]
      exact .var _
  | _, _, .const .. => .const ..
  | _, _, .erased o => .erased o
  | _, _, .ctor hMs => .ctor (hMs.rename α hφ)
  | _, _, .recursor hM hNs => .recursor (hM.rename α hφ) (hNs.rename α hφ)
  | _, _, .obs hM hMs hv hς => .obs (hM.rename α hφ) (hMs.rename α hφ) hv hς
  | _, _, .obsZero hM hMs hv hς => .obsZero (hM.rename α hφ) (hMs.rename α hφ) hv hς
  | _, _, .corec hMs hPs => .corec (hMs.rename α hφ) (hPs.rename α hφ)
  | _, _, .sub h hle => .sub (h.rename α hφ) hle

theorem Targets.Ownership.rename {Ω : Name → Multiplicity} {n m : Nat} (α : TargetRen n m)
    {φ' : MultiplicityVector n} {φ : MultiplicityVector m} (hφ : ∀ x y, α x = some y → φ' y = φ x) :
    {os : List Multiplicity} → {Ms : Targets m} → Targets.Ownership Ω φ os Ms →
      Targets.Ownership Ω φ' os (Ms.rename α)
  | _, _, .nil => .nil
  | _, _, .cons hM hϱ hMs => .cons (hM.rename α hφ) hϱ (hMs.rename α hφ)

theorem TargetBranches.Ownership.rename {Ω : Name → Multiplicity} {n m : Nat} (α : TargetRen n m)
    {φ' : MultiplicityVector n} {φ : MultiplicityVector m} (hφ : ∀ x y, α x = some y → φ' y = φ x) :
    {ρ o o' ς χ : Multiplicity} → {Ns : TargetBranches m} →
      TargetBranches.Ownership Ω φ ρ o o' ς χ Ns →
        TargetBranches.Ownership Ω φ' ρ o o' ς χ (Ns.rename α)
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons hN hN' hks hNs =>
    .cons (hN.rename _ (MultiplicityVector.extendBinders_lift α hφ _ _))
      (hN'.rename _ (MultiplicityVector.extendBinders_lift α
        (fun x y h => congrArg (_ * ·) (hφ x y h)) _ _))
      hks (hNs.rename α hφ)

theorem TargetCorecBranches.Ownership.rename {Ω : Name → Multiplicity} {n m : Nat}
    (α : TargetRen n m) {φ' : MultiplicityVector n} {φ : MultiplicityVector m}
    (hφ : ∀ x y, α x = some y → φ' y = φ x) :
    {Ps : TargetCorecBranches m} → TargetCorecBranches.Ownership Ω φ Ps →
      TargetCorecBranches.Ownership Ω φ' (Ps.rename α)
  | _, .nil => .nil
  | _, .cons hP hψ hPs =>
    .cons (fun os v hos hv => (hP os v hos hv).rename _
        (MultiplicityVector.extendBinders_lift α
          (fun x y h => congrArg (_ * ·) (hφ x y h)) _ _))
      hψ (hPs.rename α hφ)

end

end Sic.Core
