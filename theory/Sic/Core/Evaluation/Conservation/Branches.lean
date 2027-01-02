module

public import Sic.Core.Evaluation.Conservation.Recursions
import Sic.Core.Evaluation.Conservation.Binders
import Sic.Core.Evaluation.Conservation.Demands
import Sic.Core.Evaluation.Conservation.Environments

/-!
# Branches of the Recursors

This module states what the proof of the invariant of the conservation of the bindings reads of the
run of a branch of a recursor, whatever the value that the recursor eliminates, a constructor or
`↯`: the invariant of the recursor follows from those of the recursive results and of the branch.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- The invariant of a recursor of the multiplicity `ρ`, whose branch has the fields `as`, of the
demands `Ds`, and the recursive results `rs`, given the invariants `hr` of these results and `hv` of
the branch, when the demand `Da` of the value eliminated pays what the branch reads of the
fields. -/
theorem Heap.EnvDemand.branch {ϖ ρ : Multiplicity} {n a b : Nat} {H H₂ H' : Heap}
    {E as rs R₁ R₂ : List Nat} {χ δ : MultiplicityVector n} {Dχ Da : Demand} {Ds : List Demand}
    {πs : Fin a → Multiplicity} {πs' : Fin b → Multiplicity} {ks : List RecursiveResult} {v : Nat}
    (hE : H.EnvDemand E χ Dχ)
    (hχ : χ ≤ᶜ δ +ᶜ (Multiplicity.computed ks (List.ofFn πs') ·ᶜ χ))
    (hDs : H.ValueDemands as Ds) (has : as.length = a) (hrs : rs.length = b)
    (hDa : ρ ·ᶜ Da ≤ᶜ Demand.positions (List.ofFn πs) Ds +ᶜ
      ρ ·ᶜ Demand.recursions ks (List.ofFn πs') Ds)
    (hH₂ : H.Extends H₂)
    (hH' : (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs)).Extends H')
    (hr : ∀ {D : Demand}, H.EnvDemand E χ D → ∃ Drs, H₂.ValueDemands rs Drs ∧
      ϖ ·ᶜ (Multiplicity.computed ks (List.ofFn πs') ·ᶜ D +ᶜ
          ρ ·ᶜ Demand.recursions ks (List.ofFn πs') Ds) +ᶜ Demand.allocated H H₂ ≤ᶜ
        Demand.uses R₁ +ᶜ ϖ ·ᶜ Demand.positions (List.ofFn πs') Drs)
    (hv : ∀ {D : Demand},
      (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs)).EnvDemand
        ((List.range' H₂.length (as ++ rs).length).reverse ++ E) (δ.extendBinders πs πs') D →
      ∃ Dv, H'.ValueDemand v Dv ∧
        ϖ ·ᶜ D +ᶜ Demand.allocated
            (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs)) H' ≤ᶜ
          Demand.uses R₂ +ᶜ ϖ ·ᶜ Dv) :
    ∃ D, H'.ValueDemand v D ∧
      ϖ ·ᶜ (Dχ +ᶜ ρ ·ᶜ Da) +ᶜ Demand.allocated H H' ≤ᶜ Demand.uses (R₁ ++ R₂) +ᶜ ϖ ·ᶜ D := by
  obtain ⟨D', hD', hE'⟩ := hE.le hχ
  obtain ⟨Dδ, DS, rfl, hEδ, hES⟩ := hE'.split
  obtain ⟨Dχ₂, rfl, hEχ₂⟩ := hES.unsmul
  obtain ⟨Drs, hDrs, hDres⟩ := hr hEχ₂
  have hH : H₂.Extends (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs)) :=
    List.prefix_append _ _
  obtain ⟨C, hEbr, hal⟩ := Heap.EnvDemand.bindBranch ϖ πs πs' ((hEδ.mono hH₂).mono hH)
    ((hDs.mono hH₂).mono hH) (hDrs.mono hH) has hrs
  obtain ⟨Dv, hvv, hDv⟩ := hv hEbr
  refine ⟨Dv, hvv, ?_⟩
  rw [Demand.allocated_trans hH₂ (hH.trans hH'), Demand.allocated_trans hH hH', hal,
    Demand.uses_append]
  rw [Demand.smul_add, Demand.smul_add, Demand.smul_add] at hDv
  rw [Demand.smul_add] at hDres
  generalize Demand.allocated H H₂ = A₁ at hDres ⊢
  generalize Demand.allocated _ H' = A₂ at hDv ⊢
  generalize Demand.uses R₁ = U₁ at hDres ⊢
  generalize Demand.uses R₂ = U₂ at hDv ⊢
  generalize Demand.recursions ks (List.ofFn πs') Ds = Rc at hDa hDres ⊢
  generalize Demand.positions (List.ofFn πs) Ds = Q₁ at hDa hDv ⊢
  generalize Demand.positions (List.ofFn πs') Drs = Q₂ at hDres hDv ⊢
  generalize Multiplicity.computed _ _ = S at hD' hDres ⊢
  calc ϖ ·ᶜ (Dχ +ᶜ ρ ·ᶜ Da) +ᶜ (A₁ +ᶜ (ϖ ·ᶜ C +ᶜ A₂))
      ≤ᶜ ϖ ·ᶜ (Dδ +ᶜ S ·ᶜ Dχ₂ +ᶜ (Q₁ +ᶜ ρ ·ᶜ Rc)) +ᶜ (A₁ +ᶜ (ϖ ·ᶜ C +ᶜ A₂)) :=
        Demand.add_le_add_right (Demand.smul_le_smul ϖ (Demand.add_le_add hD' hDa)) _
    _ = (ϖ ·ᶜ S ·ᶜ Dχ₂ +ᶜ ϖ ·ᶜ ρ ·ᶜ Rc +ᶜ A₁) +ᶜ (ϖ ·ᶜ Dδ +ᶜ ϖ ·ᶜ C +ᶜ ϖ ·ᶜ Q₁ +ᶜ A₂) := by
        simp only [Demand.smul_add]
        ac_rfl
    _ ≤ᶜ (U₁ +ᶜ ϖ ·ᶜ Q₂) +ᶜ (ϖ ·ᶜ Dδ +ᶜ ϖ ·ᶜ C +ᶜ ϖ ·ᶜ Q₁ +ᶜ A₂) :=
        Demand.add_le_add_right hDres _
    _ = U₁ +ᶜ (ϖ ·ᶜ Dδ +ᶜ ϖ ·ᶜ C +ᶜ (ϖ ·ᶜ Q₁ +ᶜ ϖ ·ᶜ Q₂) +ᶜ A₂) := by ac_rfl
    _ ≤ᶜ U₁ +ᶜ (U₂ +ᶜ ϖ ·ᶜ Dv) := Demand.add_le_add_left _ hDv
    _ = U₁ +ᶜ U₂ +ᶜ ϖ ·ᶜ Dv := by ac_rfl

end Sic.Core
