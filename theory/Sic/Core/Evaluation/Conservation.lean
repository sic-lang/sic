module

public import Sic.Core.Evaluation.Conservation.Binders
public import Sic.Core.Evaluation.Conservation.Demands
public import Sic.Core.Evaluation.Conservation.Environments
public import Sic.Core.Evaluation.Conservation.Positions
public import Sic.Core.Evaluation.Conservation.Recursions
public import Sic.Core.Evaluation.Conservation.Usage
import Sic.Core.Erasure.Usage.Nested

/-!
# Conservation

This module states the conservation of the bindings of annex 20 of RFC 36: a run of a term of the
target language that reads its variables as its usage allows reads each cell that it allocates, of
the multiplicity `π`, as `π` allows, once the reads that the value that it computes can still do are
counted, its demand.
The invariant, `𝒫; ϖ; H; E ⊢ M ⇓ ℓ; H'; 𝒯` with `ν ⊢ M ▶` and `H ⊢ E ▶_ν μ_E`, bounds the demand of
the environment, at the weight `ϖ`, plus the multiplicities of the cells that the run allocates, by
the reads of the run plus the demand of its value, at the weight:
`ϖ · μ_E + new_H(H, H') ≤ #𝒯 + ϖ · μ`.
A closed term, run at the weight `1`, then never reads a cell of the multiplicity `0`, and each cell
of the multiplicity `1` that it allocates is read once, or not read and still demanded once by the
value: it is read exactly once when the value does not demand it with the multiplicity `1`.

The modules of `Sic/Core/Evaluation/Conservation/` hold the lemmas that the proof of the invariant
reads, which the RFC does not state.

ADE prove the resource correctness of their machine by the usage of its states, in
`Graded/Heap/Usage/Reduction.agda`, whose heap holds the grades that remain: the demands here are
these grades, which the run does not store.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-! ## Invariant

The invariant bounds, for each judgment of the evaluation run at a weight, the demand of the
environment and the cells that the run allocates by the reads of the run and the demand of its
value. -/

/-- `↯` reads no cell, allocates none, and its value has the demand `0`. -/
theorem Eval.conserve_erased {P : Program} {ϖ : Multiplicity} {n : Nat} {H H' : Heap}
    {E : List Nat} {a : Nat} {R : List Nat} :
    Eval P ϖ H E (.erased : Target n) a H' R →
      R = [] ∧ Demand.allocated H H' = 𝟘ᵛ ∧ Heap.ValueDemand H' a 𝟘ᵛ
  | .erased => ⟨rfl, Demand.allocated_append (fun _ _ h => Value.noConfusion h),
      .erased List.getElem?_concat_length⟩

/-- The demand that the environment of a closure reads below `0`, which no run reads linearly, is
below `0`. -/
theorem Heap.EnvDemand.le_zero {H : Heap} {n : Nat} {E : List Nat} {ν : MultiplicityVector n}
    {D : Demand} (h : H.EnvDemand E ν D) (hν : ν ≤ᶜ 𝟘ᵛ) : D ≤ᶜ 𝟘ᵛ := by
  obtain ⟨D', hD', hE'⟩ := h.le hν
  rwa [hE'.eq_zero fun _ => rfl] at hD'

/-- The demand that the environment of a closure reads below `π` times `ν`, which reads no variable
linearly unless `π` is `0`, is below `0`. -/
theorem Heap.EnvDemand.le_zero_smul {H : Heap} {n : Nat} {E : List Nat} {π : Multiplicity}
    {ν : MultiplicityVector n} {D : Demand} (h : H.EnvDemand E (π ·ᶜ ν) D)
    (hν : π ≠ .zero → ν ≤ᶜ 𝟘ᵛ) : D ≤ᶜ 𝟘ᵛ := by
  refine h.le_zero fun x => ?_
  by_cases hπ0 : π = .zero
  · subst hπ0
    exact Multiplicity.le_refl' _
  · exact (by decide : ∀ π y : Multiplicity, y ≤ .zero → π * y ≤ .zero) π (ν x) (hν hπ0 x)

/-- The resumption of a field of a constructor, at the weight `ϖ` times the multiplicity `π` of the
field, and of the fields after it, at the weight `ϖ`, pay the demand of the constructor, the
demand `r` of the environment, below `0`, being read by each of them. -/
theorem Multiplicity.resumeFields_le {ϖ π d s r a₁ a₂ d' s' : Multiplicity} (hr : r ≤ .zero)
    (h₁ : ϖ * π * (d + r) + a₁ ≤ ϖ * π * d') (h₂ : ϖ * (s + r) + a₂ ≤ ϖ * s') :
    ϖ * (π * d + s + r) + (a₁ + a₂) ≤ ϖ * (π * d' + s') := by
  have split := (by decide : ∀ ϖ π d s r : Multiplicity, r ≤ .zero →
    ϖ * (π * d + s + r) ≤ ϖ * π * (d + r) + ϖ * (s + r)) ϖ π d s r hr
  have shuffle : ∀ u x y a₁ a₂ : Multiplicity,
      u ≤ x + y → u + (a₁ + a₂) ≤ (x + a₁) + (y + a₂) := by
    decide
  have add : ∀ x y x' y' : Multiplicity, x ≤ x' → y ≤ y' → x + y ≤ x' + y' := by decide
  rw [(by decide : ∀ ϖ π d s : Multiplicity, ϖ * (π * d + s) = ϖ * π * d + ϖ * s) ϖ π d' s']
  exact Multiplicity.le_trans' _ _ _ (shuffle _ _ _ _ _ split) (add _ _ _ _ h₁ h₂)

mutual

/-- `cons_↻`: the resumption of the value of a branch reads the cells as the value and the part of
the environment of the closure that it may build allow, the factor `π` of this part bounded by the
factor of the resumption, and the environment read only non-linearly unless `π` is `0`. -/
theorem EvalResume.conserve (ϖ : Multiplicity) {H H' : Heap} {n : Nat} {E : List Nat}
    {Ps : TargetCorecBranches n} {o : Resumption} {c : Nat} {ψ : ResultOwnership Multiplicity c}
    {w v : Nat} (h : EvalResume H n E Ps o ψ w v H') {ν : MultiplicityVector n}
    (hPs : TargetCorecBranches.Usage ν Ps) (ho : o.Wf) {π : Multiplicity} (hπ : π ≤ o.factor)
    (hν : π ≠ .zero → ν ≤ᶜ 𝟘ᵛ) {Dw Dr : Demand} (hw : H.ValueDemand w Dw)
    (hr : H.EnvDemand E (π ·ᶜ ν) Dr) :
    ∃ D, H'.ValueDemand v D ∧ ϖ ·ᶜ (Dw +ᶜ Dr) +ᶜ Demand.allocated H H' ≤ᶜ ϖ ·ᶜ D := by
  have drop : ϖ ·ᶜ (Dw +ᶜ Dr) ≤ᶜ ϖ ·ᶜ Dw := by
    refine Demand.smul_le_smul ϖ ?_
    rw [Demand.add_comm]
    exact Demand.add_le_of_le_zero (hr.le_zero_smul hν)
  have hle : ∀ {f : Multiplicity}, π ≤ f → π ·ᶜ ν ≤ᶜ f ·ᶜ ν := fun hf x =>
    (by decide : ∀ π f y : Multiplicity, π ≤ f → π * y ≤ f * y) _ _ (ν x) hf
  match h with
  | .none | .dataErased _ =>
    refine ⟨Dw, hw, ?_⟩
    rw [Demand.allocated_self, Demand.add_zero]
    exact drop
  | .done _ hwv hπd _ =>
    obtain ⟨Ds, hDs, rfl, -⟩ := (hw.ctor_inv hwv).inv
    obtain _ | ⟨hx, hDs⟩ := hDs
    cases hDs
    refine ⟨_, hx, ?_⟩
    rw [Demand.allocated_self, Demand.add_zero]
    exact Demand.le_trans drop fun y => by exact Multiplicity.done_le ϖ _ _ hπd
  | .next hwv hu =>
    obtain ⟨Dr', hDr, hE'⟩ := hr.le (hle hπ)
    rw [show Resumption.factor (.unpack _) = .one from rfl,
      (MultiplicityVector.module Multiplicity.modality).one_smul] at hE'
    obtain ⟨Ds, hDs, rfl, -⟩ := (hw.ctor_inv hwv).inv
    obtain _ | ⟨hx, hDs⟩ := hDs
    cases hDs
    obtain ⟨Dss', hDss', rfl⟩ := Unpack.demand hu hx
    refine ⟨_, .corec List.getElem?_concat_length hPs (hE'.mono (List.prefix_append _ _))
      (Heap.PositionsDemand.of_forall₂ (hDss'.mono (List.prefix_append _ _))
        (by simp [hu.length])), ?_⟩
    rw [Demand.allocated_append (fun _ _ h => Value.noConfusion h), Demand.add_zero]
    refine Demand.le_trans (Demand.smul_le_smul ϖ (Demand.add_le_add_left _ hDr))
      (Demand.le_of_eq ?_)
    simp only [Demand.positions, Demand.positions_map_mul, Demand.add_zero]
    rw [Demand.add_comm]
  | .erased hwv =>
    obtain ⟨Dr', hDr, hE'⟩ := hr.le (hle hπ)
    rw [show Resumption.factor (.erased _) = .one from rfl,
      (MultiplicityVector.module Multiplicity.modality).one_smul] at hE'
    obtain ⟨Ds, hDs, rfl, -⟩ := (hw.ctor_inv hwv).inv
    obtain _ | ⟨hx, hDs⟩ := hDs
    cases hDs
    refine ⟨_, .corec List.getElem?_concat_length hPs (hE'.mono (List.prefix_append _ _))
      (Heap.PositionsDemand.of_forall₂
        (List.Pointwise.replicate (hx.mono (List.prefix_append _ _)) _) (by simp)), ?_⟩
    rw [Demand.allocated_append (fun _ _ h => Value.noConfusion h), Demand.add_zero]
    refine Demand.le_trans (Demand.smul_le_smul ϖ (Demand.add_le_add_left _ hDr))
      (Demand.le_of_eq ?_)
    simp only [Demand.positions, Demand.positions_replicate_zero, Demand.zero_smul,
      Demand.add_zero, Demand.zero_add]
  | .codata =>
    obtain ⟨Dr', hDr, hE'⟩ := hr.le (hle hπ)
    have hf : Resumption.factor (.codata _ _) ≠ .zero → ν ≤ᶜ 𝟘ᵛ := fun hf =>
      hν fun h0 => hf ((by decide : ∀ f : Multiplicity, .zero ≤ f → f = .zero) _ (h0 ▸ hπ))
    refine ⟨_, .resumed List.getElem?_concat_length ⟨hPs, ho, hf⟩
      (hE'.mono (List.prefix_append _ _)) (hw.mono (List.prefix_append _ _)), ?_⟩
    rw [Demand.allocated_append (fun _ _ h => Value.noConfusion h), Demand.add_zero,
      Demand.add_comm Dr']
    exact Demand.smul_le_smul ϖ (Demand.add_le_add_left _ hDr)
  | .rebind (E' := E') (ℓ₁ := ℓ₁) hE hwv =>
    subst hE
    have hπω : π = .omega := (by decide : ∀ p : Multiplicity, p ≤ .omega → p = .omega) _ hπ
    subst hπω
    have hν0 := hν (by decide)
    obtain ⟨Ds, hDs, rfl, -⟩ := (hw.ctor_inv hwv).inv
    obtain _ | ⟨hx, hDs⟩ := hDs
    cases hDs
    rename_i D₁
    cases hr with
    | cons hc hv hE' =>
      rename_i ℓ₀ _ _ _ Da Dt
      have hων : (fun x : Fin _ => (Multiplicity.omega ·ᶜ ν) x.succ) = fun x => ν x.succ :=
        funext fun x => (by decide : ∀ y : Multiplicity, y ≤ .zero → .omega * y = y) _ (hν0 _)
      rw [hων] at hE'
      generalize hH' : H ++ [.cell .omega ℓ₁, .corec _ (H.length :: E') Ps [] [] []] = H'
      have hH : H.Extends H' := hH' ▸ List.prefix_append _ _
      have hc' : H'[H.length]? = some (.cell .omega ℓ₁) := by simp [← hH']
      have hv' : H'[H.length + 1]? = some (.corec _ (H.length :: E') Ps [] [] []) := by
        simp [← hH']
      refine ⟨_, .corec hv' hPs (.cons hc' (hx.mono hH) (hE'.mono hH)) .nil, fun b => ?_⟩
      have ha : Demand.allocated H H' b = Multiplicity.omega * Demand.unit H.length b := by
        simp only [Demand.allocated, Demand.unit]
        by_cases hb : b = H.length
        · subst hb
          simp only [hc', ↓reduceIte, Nat.le_refl]
          rfl
        · simp only [hb, ↓reduceIte]
          split
          · rename_i hle
            by_cases hb' : b = H.length + 1
            · subst hb'
              rw [hv']
              rfl
            · rw [← hH', List.getElem?_append_right hle,
                List.getElem?_eq_none (by simp; omega)]
              rfl
          · rfl
      change ϖ * ((Multiplicity.omega * D₁ b + Multiplicity.zero) +
          ((Multiplicity.omega * ν 0) * (Demand.unit ℓ₀ b + Da b) + Dt b)) +
          Demand.allocated H H' b ≤
        ϖ * ((ν 0 * (Demand.unit H.length b + D₁ b) + Dt b) + Multiplicity.zero)
      rw [ha]
      exact (by decide : ∀ ϖ d n u₀ da t u : Multiplicity, n ≤ .zero →
        ϖ * ((.omega * d + .zero) + (.omega * n * (u₀ + da) + t)) + .omega * u ≤
          ϖ * ((n * (u + d) + t) + .zero)) _ _ _ _ _ _ _ (hν0 0)
  | .data hwv hi hs =>
    obtain ⟨Ds', hDs', hD⟩ := EvalResumeFields.conserve ϖ hs hPs (Resumption.data_fields ho hπ hi)
      (fun h => hν fun h0 => h (by rw [h0]; rfl)) (hw.ctor_inv hwv)
      ((MultiplicityVector.mul_omega_smul hν).symm ▸ hr)
    refine ⟨Ds', .ctor List.getElem?_concat_length (hDs'.mono (List.prefix_append _ _)), ?_⟩
    rw [Demand.allocated_trans hs.extends (List.prefix_append _ _),
      Demand.allocated_append (fun _ _ h => Value.noConfusion h), Demand.add_zero]
    exact hD

/-- The resumption of the fields of a constructor, each by the resumption of its field unfolded,
whose factors are above `π`, reads the cells as the fields and the part of the environment of the
closure that they may build allow. -/
theorem EvalResumeFields.conserve (ϖ : Multiplicity) {H H' : Heap} {n : Nat} {E : List Nat}
    {Ps : TargetCorecBranches n} {ks : ResumptionCtors} {fs : ResumptionFields}
    {as as' : List Nat} (h : EvalResumeFields H n E Ps ks fs as as' H')
    {ν : MultiplicityVector n} (hPs : TargetCorecBranches.Usage ν Ps) {π : Multiplicity}
    (hfs : ∀ l ρ ϰ, fs.get l = some (ρ, ϰ) →
      (ϰ.unfold (.data ks)).Wf ∧ π ≤ (ϰ.unfold (.data ks)).factor)
    (hν : π ≠ .zero → ν ≤ᶜ 𝟘ᵛ) {πs : List Multiplicity} {Ds Dr : Demand}
    (hs : H.PositionsDemand πs as Ds) (hr : H.EnvDemand E (π ·ᶜ ν) Dr) :
    ∃ Ds', H'.PositionsDemand πs as' Ds' ∧
      ϖ ·ᶜ (Ds +ᶜ Dr) +ᶜ Demand.allocated H H' ≤ᶜ ϖ ·ᶜ Ds' := by
  match h with
  | .nil =>
    cases hs
    refine ⟨𝟘ᵛ, .nil, ?_⟩
    rw [Demand.allocated_self, Demand.add_zero, Demand.zero_add]
    exact Demand.smul_le_smul ϖ (hr.le_zero_smul hν)
  | .cons hf hfs' =>
    match hs with
    | .cons (π := π₀) hD₀ hDs =>
      obtain ⟨D₀', hD₀', h₁⟩ := EvalResume.conserve (ϖ * π₀) hf hPs (hfs 0 _ _ rfl).1
        (hfs 0 _ _ rfl).2 hν hD₀ hr
      obtain ⟨Ds', hDs', h₂⟩ := EvalResumeFields.conserve ϖ hfs' hPs (fun l => hfs (l + 1)) hν
        (hDs.mono hf.extends) (hr.mono hf.extends)
      refine ⟨_, .cons (hD₀'.mono hfs'.extends) hDs', ?_⟩
      rw [Demand.allocated_trans hf.extends hfs'.extends]
      exact fun y => Multiplicity.resumeFields_le (hr.le_zero_smul hν y) (h₁ y) (h₂ y)

end

mutual

/-- `cons_⇓`: a run reads and allocates cells as the demand of its environment allows, once the
demand of its value is counted.
Its counterpart in ADE is for the usage of the states along a step.
RFC: `\mathsf{cons}_\Downarrow`

ADE: [`▸-⇾`][ADE], in `Graded/Heap/Usage/Reduction.agda`. -/
theorem Eval.conserve {P : Program} (hP : P.Usage) {ϖ : Multiplicity} (hϖ : ϖ ≠ .zero)
    {n : Nat} {H H' : Heap} {E : List Nat} {M : Target n} {a : Nat} {R : List Nat}
    (h : Eval P ϖ H E M a H' R) {ν : MultiplicityVector n} {D_E : Demand}
    (hM : Target.Usage ν M) (hE : H.EnvDemand E ν D_E) :
    ∃ D, H'.ValueDemand a D ∧ ϖ ·ᶜ D_E +ᶜ Demand.allocated H H' ≤ᶜ Demand.uses R +ᶜ ϖ ·ᶜ D :=
  match h with
  | .var (x := x) hx hc => by
    obtain ⟨D', hD', hE'⟩ := hE.le (hM.var_inv rfl)
    obtain ⟨c', π', ℓ', Dx, hx', hc', hv, rfl⟩ := hE'.var_inv x
      (by simp [MultiplicityVector.update, Sic.Math.Vector.update])
      (fun y hy => by simp [MultiplicityVector.update, Sic.Math.Vector.update, hy]; rfl)
    rw [hx] at hx'
    cases hx'
    rw [hc] at hc'
    cases hc'
    refine ⟨Dx, hv, ?_⟩
    rw [Demand.allocated_self, Demand.uses_singleton]
    exact fun y => Multiplicity.var_le ϖ _ _ _ hϖ (hD' y)
  | .const hf hb => by
    obtain ⟨D', hD', hE'⟩ := hE.le (hM.zero_inv (.inr ⟨_, _, _, rfl⟩))
    rw [hE'.eq_zero fun _ => rfl] at hD'
    obtain ⟨D, hv, hD⟩ := Eval.conserve hP hϖ hb (hP _ _ _ _ hf) .nil
    refine ⟨D, hv, Demand.le_trans (Demand.add_le_add_right ?_ _) hD⟩
    rw [Demand.smul_zero]
    exact Demand.smul_le_zero hD'
  | .erased => by
    obtain ⟨D', hD', hE'⟩ := hE.le (hM.zero_inv (.inl rfl))
    rw [hE'.eq_zero fun _ => rfl] at hD'
    refine ⟨𝟘ᵛ, .erased List.getElem?_concat_length, ?_⟩
    rw [Demand.allocated_append (fun _ _ h => Value.noConfusion h), Demand.add_zero,
      Demand.uses_nil, Demand.smul_zero, Demand.add_zero]
    exact Demand.smul_le_zero hD'
  | .ctor hs => by
    obtain ⟨ν', hle, hMs⟩ := hM.ctor_inv rfl
    obtain ⟨D', hD', hE'⟩ := hE.le hle
    obtain ⟨D, hv, hD⟩ := EvalAll.conserve hP hϖ hs hMs hE'
    refine ⟨D, .ctor List.getElem?_concat_length (hv.mono (List.prefix_append _ _)), ?_⟩
    rw [Demand.allocated_trans hs.extends (List.prefix_append _ _),
      Demand.allocated_append (fun _ _ h => Value.noConfusion h), Demand.add_zero]
    exact Demand.le_trans (Demand.add_le_add_right (Demand.smul_le_smul ϖ hD') _) hD
  | .recursor (ρ := ρ) (H₂ := H₂) (R₁ := R₁) (R₂ := R₂) hev hr => by
    obtain ⟨ν₁, χ, hle, hM₁, hz, hNs⟩ := hM.recursor_inv rfl
    obtain ⟨D', hD', hE'⟩ := hE.le hle
    obtain ⟨D₁', Dχ, rfl, hE₁', hEχ⟩ := hE'.split
    obtain ⟨D₁, rfl, hE₁⟩ := hE₁'.unsmul
    have hH := hev.extends
    by_cases hρ : ρ = .zero
    · obtain ⟨rfl, hal, hva⟩ := (hz hρ ▸ hev).conserve_erased
      obtain ⟨D, hv, hD⟩ := EvalRec.conserve hP hϖ hr hNs (hEχ.mono hH) hva
      refine ⟨D, hv, ?_⟩
      rw [Demand.allocated_trans hH hr.extends, hal, Demand.zero_add, List.nil_append]
      refine Demand.le_trans (Demand.add_le_add_right (Demand.smul_le_smul ϖ hD') _)
        (Demand.le_trans (Demand.le_of_eq ?_) hD)
      rw [hρ, Demand.zero_smul, Demand.zero_add, Demand.smul_zero, Demand.add_zero]
    · obtain ⟨Da, hva, hDa⟩ := Eval.conserve hP (Multiplicity.mul_ne_zero ϖ ρ hϖ hρ) hev hM₁ hE₁
      obtain ⟨D, hv, hD⟩ := EvalRec.conserve hP hϖ hr hNs (hEχ.mono hH) hva
      refine ⟨D, hv, ?_⟩
      rw [Demand.allocated_trans hH hr.extends, Demand.uses_append]
      rw [Demand.mul_smul, Demand.mul_smul] at hDa
      rw [Demand.smul_add] at hD
      generalize Demand.allocated H H₂ = A₁ at hDa ⊢
      generalize Demand.allocated H₂ H' = A₂ at hD ⊢
      generalize Demand.uses R₁ = U₁ at hDa ⊢
      generalize Demand.uses R₂ = U₂ at hD ⊢
      calc ϖ ·ᶜ D_E +ᶜ (A₁ +ᶜ A₂)
          ≤ᶜ ϖ ·ᶜ (ρ ·ᶜ D₁ +ᶜ Dχ) +ᶜ (A₁ +ᶜ A₂) :=
            Demand.add_le_add_right (Demand.smul_le_smul ϖ hD') _
        _ = (ϖ ·ᶜ ρ ·ᶜ D₁ +ᶜ A₁) +ᶜ (ϖ ·ᶜ Dχ +ᶜ A₂) := by
          rw [Demand.smul_add]
          ac_rfl
        _ ≤ᶜ (U₁ +ᶜ ϖ ·ᶜ ρ ·ᶜ Da) +ᶜ (ϖ ·ᶜ Dχ +ᶜ A₂) := Demand.add_le_add_right hDa _
        _ = U₁ +ᶜ (ϖ ·ᶜ Dχ +ᶜ ϖ ·ᶜ ρ ·ᶜ Da +ᶜ A₂) := by ac_rfl
        _ ≤ᶜ U₁ +ᶜ (U₂ +ᶜ ϖ ·ᶜ D) := Demand.add_le_add_left _ hD
        _ = U₁ +ᶜ U₂ +ᶜ ϖ ·ᶜ D := by ac_rfl
  | .obs (H₂ := H₂) (H₃ := H₃) (R₁ := R₁) (R₂ := R₂) (R₃ := R₃) hev hs ho => by
    obtain ⟨ν₁, ν₂, hle, hM₁, hMs⟩ := hM.obs_inv rfl
    obtain ⟨D', hD', hE'⟩ := hE.le hle
    obtain ⟨D₁, D₂, rfl, hE₁, hE₂⟩ := hE'.split
    obtain ⟨Da, hva, hDa⟩ := Eval.conserve hP hϖ hev hM₁ hE₁
    obtain ⟨Db, hvb, hDb⟩ := EvalAll.conserve hP hϖ hs hMs (hE₂.mono hev.extends)
    obtain ⟨D, hv, hD⟩ := EvalObs.conserve hP hϖ ho (hva.mono hs.extends) hvb
    refine ⟨D, hv, ?_⟩
    rw [Demand.allocated_trans hev.extends (hs.extends.trans ho.extends),
      Demand.allocated_trans hs.extends ho.extends, Demand.uses_append, Demand.uses_append]
    rw [Demand.smul_add] at hD
    generalize Demand.allocated H H₂ = A₁ at hDa ⊢
    generalize Demand.allocated H₂ H₃ = A₂ at hDb ⊢
    generalize Demand.allocated H₃ H' = A₃ at hD ⊢
    generalize Demand.uses R₁ = U₁ at hDa ⊢
    generalize Demand.uses R₂ = U₂ at hDb ⊢
    generalize Demand.uses R₃ = U₃ at hD ⊢
    calc ϖ ·ᶜ D_E +ᶜ (A₁ +ᶜ (A₂ +ᶜ A₃))
        ≤ᶜ ϖ ·ᶜ (D₁ +ᶜ D₂) +ᶜ (A₁ +ᶜ (A₂ +ᶜ A₃)) :=
          Demand.add_le_add_right (Demand.smul_le_smul ϖ hD') _
      _ = (ϖ ·ᶜ D₁ +ᶜ A₁) +ᶜ (ϖ ·ᶜ D₂ +ᶜ A₂) +ᶜ A₃ := by
          rw [Demand.smul_add]
          ac_rfl
      _ ≤ᶜ (U₁ +ᶜ ϖ ·ᶜ Da) +ᶜ (U₂ +ᶜ ϖ ·ᶜ Db) +ᶜ A₃ :=
          Demand.add_le_add_right (Demand.add_le_add hDa hDb) _
      _ = U₁ +ᶜ U₂ +ᶜ (ϖ ·ᶜ Da +ᶜ ϖ ·ᶜ Db +ᶜ A₃) := by ac_rfl
      _ ≤ᶜ U₁ +ᶜ U₂ +ᶜ (U₃ +ᶜ ϖ ·ᶜ D) := Demand.add_le_add_left _ hD
      _ = U₁ +ᶜ (U₂ +ᶜ U₃) +ᶜ ϖ ·ᶜ D := by ac_rfl
  | .corec (Ps := Ps) (Ms := Ms) (as := as) (H' := H₁) (R := R₁) hs => by
    obtain ⟨ν₁, δ, hle, hMs, hPs⟩ := hM.corec_inv rfl
    obtain ⟨D', hD', hE'⟩ := hE.le hle
    obtain ⟨D₁, Dδ, rfl, hE₁, hEδ⟩ := hE'.split
    obtain ⟨Ds, hvs, hDs⟩ := EvalAll.conserve hP hϖ hs hMs hE₁
    have hH : H₁.Extends (H₁ ++ [Value.corec _ E Ps Ms.multiplicities Ms.requirements as]) :=
      List.prefix_append _ _
    refine ⟨Dδ +ᶜ Ds, .corec List.getElem?_concat_length hPs ((hEδ.mono hs.extends).mono hH)
      (hvs.mono hH), ?_⟩
    rw [Demand.allocated_trans hs.extends hH,
      Demand.allocated_append (fun _ _ h => Value.noConfusion h), Demand.add_zero]
    generalize Demand.allocated H H₁ = A₁ at hDs ⊢
    generalize Demand.uses R₁ = U₁ at hDs ⊢
    calc ϖ ·ᶜ D_E +ᶜ A₁
        ≤ᶜ ϖ ·ᶜ (D₁ +ᶜ Dδ) +ᶜ A₁ := Demand.add_le_add_right (Demand.smul_le_smul ϖ hD') _
      _ = (ϖ ·ᶜ D₁ +ᶜ A₁) +ᶜ ϖ ·ᶜ Dδ := by
          rw [Demand.smul_add]
          ac_rfl
      _ ≤ᶜ (U₁ +ᶜ ϖ ·ᶜ Ds) +ᶜ ϖ ·ᶜ Dδ := Demand.add_le_add_right hDs _
      _ = U₁ +ᶜ ϖ ·ᶜ (Dδ +ᶜ Ds) := by
          rw [Demand.smul_add]
          ac_rfl
termination_by structural h

theorem EvalAll.conserve {P : Program} (hP : P.Usage) {ϖ : Multiplicity} (hϖ : ϖ ≠ .zero)
    {n : Nat} {H H' : Heap} {E : List Nat} {Ms : Targets n} {as : List Nat} {R : List Nat}
    (h : EvalAll P ϖ H E Ms as H' R) {ν : MultiplicityVector n} {D_E : Demand}
    (hMs : Targets.Usage ν Ms) (hE : H.EnvDemand E ν D_E) :
    ∃ D, H'.PositionsDemand Ms.multiplicities as D ∧
      ϖ ·ᶜ D_E +ᶜ Demand.allocated H H' ≤ᶜ Demand.uses R +ᶜ ϖ ·ᶜ D :=
  match h with
  | .nil => by
    cases hMs
    rw [hE.eq_zero fun _ => rfl, Demand.allocated_self]
    refine ⟨𝟘ᵛ, .nil, ?_⟩
    rw [Demand.uses_nil, Demand.smul_zero, Demand.add_zero]
    exact Demand.le_refl _
  | .cons (π := π) (H₂ := H₂) (R₁ := R₁) (R₂ := R₂) hev hs => by
    cases hMs with
    | cons hM hz hMs =>
    obtain ⟨D₁', D₂, rfl, hE₁', hE₂⟩ := hE.split
    obtain ⟨D₁, rfl, hE₁⟩ := hE₁'.unsmul
    by_cases hπ : π = .zero
    · obtain ⟨rfl, hal, hva⟩ := (hz hπ ▸ hev).conserve_erased
      obtain ⟨Ds, hvs, hDs⟩ := EvalAll.conserve hP hϖ hs hMs (hE₂.mono hev.extends)
      refine ⟨_, .cons (hva.mono hs.extends) hvs, ?_⟩
      rw [Demand.allocated_trans hev.extends hs.extends, hal, List.nil_append, hπ, Demand.zero_smul,
        Demand.zero_smul, Demand.zero_add, Demand.zero_add, Demand.zero_add]
      exact hDs
    · obtain ⟨Da, hva, hDa⟩ :=
        Eval.conserve hP (Multiplicity.mul_ne_zero ϖ π hϖ hπ) hev hM hE₁
      obtain ⟨Ds, hvs, hDs⟩ := EvalAll.conserve hP hϖ hs hMs (hE₂.mono hev.extends)
      refine ⟨_, .cons (hva.mono hs.extends) hvs, ?_⟩
      rw [Demand.allocated_trans hev.extends hs.extends, Demand.uses_append]
      rw [Demand.mul_smul, Demand.mul_smul] at hDa
      generalize Demand.allocated H H₂ = A₁ at hDa ⊢
      generalize Demand.allocated H₂ H' = A₂ at hDs ⊢
      generalize Demand.uses R₁ = U₁ at hDa ⊢
      generalize Demand.uses R₂ = U₂ at hDs ⊢
      calc ϖ ·ᶜ (π ·ᶜ D₁ +ᶜ D₂) +ᶜ (A₁ +ᶜ A₂)
          = (ϖ ·ᶜ π ·ᶜ D₁ +ᶜ A₁) +ᶜ (ϖ ·ᶜ D₂ +ᶜ A₂) := by
            rw [Demand.smul_add]
            ac_rfl
        _ ≤ᶜ (U₁ +ᶜ ϖ ·ᶜ π ·ᶜ Da) +ᶜ (U₂ +ᶜ ϖ ·ᶜ Ds) := Demand.add_le_add hDa hDs
        _ = U₁ +ᶜ U₂ +ᶜ ϖ ·ᶜ (π ·ᶜ Da +ᶜ Ds) := by
            rw [Demand.smul_add]
            ac_rfl
termination_by structural h

theorem EvalRec.conserve {P : Program} (hP : P.Usage) {ϖ : Multiplicity} (hϖ : ϖ ≠ .zero)
    {n : Nat} {H H' : Heap} {E : List Nat} {ı : Option Nat} {ρ ϱ : Multiplicity}
    {Ns : TargetBranches n} {a v : Nat} {R : List Nat} (h : EvalRec P ϖ H E ı ρ ϱ Ns a v H' R)
    {χ : MultiplicityVector n} {Dχ Da : Demand} (hNs : TargetBranches.Usage ρ χ Ns)
    (hE : H.EnvDemand E χ Dχ) (ha : H.ValueDemand a Da) :
    ∃ D, H'.ValueDemand v D ∧
      ϖ ·ᶜ (Dχ +ᶜ ρ ·ᶜ Da) +ᶜ Demand.allocated H H' ≤ᶜ Demand.uses R +ᶜ ϖ ·ᶜ D :=
  match h with
  | .iota (H₂ := H₂) (πs₀ := πs₀) (as := as) (a' := a') (b := b) (πs := πs) (πs' := πs')
      (ks := ks) (N := N) (rs := rs) (R₁ := R₁) (R₂ := R₂) hca hN hla hπ _ _ hres hv => by
    obtain ⟨Ds, hDs, rfl, hl₀⟩ := (ha.ctor_inv hca).inv
    obtain ⟨δ, hNu, hχ, hk, hσ⟩ := hNs.get _ hN
    obtain ⟨D', hD', hE'⟩ := hE.le hχ
    obtain ⟨Dδ, DS, rfl, hEδ, hES⟩ := hE'.split
    obtain ⟨Dχ₂, rfl, hEχ₂⟩ := hES.unsmul
    have hlr := hres.length
    obtain ⟨Drs, hDrs, hDres⟩ := EvalResults.conserve hP hϖ hres hNs hEχ₂ hDs
      (fun j k π hj hke hπj h0 => by
        rw [List.getElem?_ofFn] at hj hπj
        by_cases hjb : j < b
        · simp only [hjb, ↓reduceDIte, Option.some.injEq] at hj hπj
          exact hk ⟨j, hjb⟩ (by rw [hj]; exact hke) (hπj.trans h0)
        · simp only [hjb, ↓reduceDIte] at hj
          cases hj)
      (fun j l σ' hj => by
        rw [List.getElem?_ofFn] at hj
        by_cases hjb : j < b
        · simp only [hjb, ↓reduceDIte, Option.some.injEq] at hj
          exact hσ ⟨j, hjb⟩ l σ' hj
        · simp only [hjb, ↓reduceDIte] at hj
          cases hj)
    have hH₂ : H₂.Extends (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (as ++ rs)) :=
      List.prefix_append _ _
    obtain ⟨C, hEbr, hal⟩ := Heap.EnvDemand.bindBranch ϖ πs πs'
      ((hEδ.mono hres.extends).mono hH₂) ((hDs.mono hres.extends).mono hH₂) (hDrs.mono hH₂) hla
      (by simp at hlr; omega)
    obtain ⟨Dv, hvv, hDv⟩ := Eval.conserve hP hϖ hv hNu hEbr
    refine ⟨Dv, hvv, ?_⟩
    have fields_within_uses := Demand.positions_le_add ρ πs₀ (List.ofFn πs)
      ((List.range Ds.length).map (recursionsAt (List.ofFn ks) (List.ofFn πs'))) Ds
      (hl₀.trans hDs.length) (by simp [← hDs.length, hla]) (by simp)
      (fun l π₀ π r h₀ h₁ h₂ => by
        rw [List.getElem?_ofFn] at h₁
        split at h₁
        · rename_i hl
          cases h₁
          obtain ⟨π₀', h₀', hle⟩ := hπ ⟨l, hl⟩
          rw [h₀] at h₀'
          cases h₀'
          simp only [List.getElem?_map, List.getElem?_range (show l < Ds.length by
            rw [← hDs.length, hla]; exact hl), Option.map_some, Option.some.injEq] at h₂
          rw [← h₂]
          exact hle
        · cases h₁)
    rw [← Demand.recursions_eq _ _ _ (by simp) (fun j k l h hk => hDs.length ▸ hres.lt j k l h hk)]
      at fields_within_uses
    rw [Multiplicity.computed_ofFn] at hDres
    rw [Demand.allocated_trans hres.extends (hH₂.trans hv.extends),
      Demand.allocated_trans hH₂ hv.extends, hal, Demand.uses_append]
    rw [Demand.smul_add, Demand.smul_add, Demand.smul_add] at hDv
    rw [Demand.smul_add] at hDres
    generalize Demand.allocated H H₂ = A₁ at hDres ⊢
    generalize Demand.allocated _ H' = A₂ at hDv ⊢
    generalize Demand.uses R₁ = U₁ at hDres ⊢
    generalize Demand.uses R₂ = U₂ at hDv ⊢
    generalize Demand.recursions (List.ofFn ks) (List.ofFn πs') Ds = Rc
      at fields_within_uses hDres ⊢
    generalize Demand.positions (List.ofFn πs) Ds = Q₁ at fields_within_uses hDv ⊢
    generalize Demand.positions (List.ofFn πs') Drs = Q₂ at hDres hDv ⊢
    generalize Demand.positions πs₀ Ds = P₀ at fields_within_uses ⊢
    generalize Multiplicity.sum _ = S at hD' hDres ⊢
    calc ϖ ·ᶜ (Dχ +ᶜ ρ ·ᶜ P₀) +ᶜ (A₁ +ᶜ (ϖ ·ᶜ C +ᶜ A₂))
        ≤ᶜ ϖ ·ᶜ (Dδ +ᶜ S ·ᶜ Dχ₂ +ᶜ (Q₁ +ᶜ ρ ·ᶜ Rc)) +ᶜ (A₁ +ᶜ (ϖ ·ᶜ C +ᶜ A₂)) :=
          Demand.add_le_add_right
            (Demand.smul_le_smul ϖ (Demand.add_le_add hD' fields_within_uses)) _
      _ = (ϖ ·ᶜ S ·ᶜ Dχ₂ +ᶜ ϖ ·ᶜ ρ ·ᶜ Rc +ᶜ A₁) +ᶜ (ϖ ·ᶜ Dδ +ᶜ ϖ ·ᶜ C +ᶜ ϖ ·ᶜ Q₁ +ᶜ A₂) := by
          simp only [Demand.smul_add]
          ac_rfl
      _ ≤ᶜ (U₁ +ᶜ ϖ ·ᶜ Q₂) +ᶜ (ϖ ·ᶜ Dδ +ᶜ ϖ ·ᶜ C +ᶜ ϖ ·ᶜ Q₁ +ᶜ A₂) :=
          Demand.add_le_add_right hDres _
      _ = U₁ +ᶜ (ϖ ·ᶜ Dδ +ᶜ ϖ ·ᶜ C +ᶜ (ϖ ·ᶜ Q₁ +ᶜ ϖ ·ᶜ Q₂) +ᶜ A₂) := by ac_rfl
      _ ≤ᶜ U₁ +ᶜ (U₂ +ᶜ ϖ ·ᶜ Dv) := Demand.add_le_add_left _ hDv
      _ = U₁ +ᶜ U₂ +ᶜ ϖ ·ᶜ Dv := by ac_rfl
  | .iotaErased (H₂ := H₂) (a' := a') (b := b) (πs := πs) (πs' := πs') (ks := ks) (rs := rs)
      (R₁ := R₁) (R₂ := R₂) hca hN hπ hres hv => by
    obtain ⟨δ, hNu, hχ, hk, hσ⟩ := hNs.get _ hN
    obtain ⟨D', hD', hE'⟩ := hE.le hχ
    obtain ⟨Dδ, DS, rfl, hEδ, hES⟩ := hE'.split
    obtain ⟨Dχ₂, rfl, hEχ₂⟩ := hES.unsmul
    have hDs : H.ValueDemands (List.replicate a' a) (List.replicate a' 𝟘ᵛ) :=
      List.Pointwise.replicate (.erased hca) _
    have hlr := hres.length
    obtain ⟨Drs, hDrs, hDres⟩ := EvalResults.conserve hP hϖ hres hNs hEχ₂ hDs
      (fun j k π hj hke hπj => by
        obtain ⟨hjb, rfl⟩ : ∃ h, ks ⟨j, h⟩ = k := by simpa [List.getElem?_ofFn] using hj
        obtain rfl : πs' ⟨j, hjb⟩ = π := by simpa [List.getElem?_ofFn, hjb] using hπj
        exact hk ⟨j, hjb⟩ hke)
      (fun j l σ' hj => by
        obtain ⟨hjb, hkj⟩ : ∃ h, ks ⟨j, h⟩ = .nested l σ' := by
          simpa [List.getElem?_ofFn] using hj
        exact hσ ⟨j, hjb⟩ l σ' hkj)
    have hH₂ : H₂.Extends (H₂.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·))
        (List.replicate a' a ++ rs)) := List.prefix_append _ _
    obtain ⟨C, hEbr, hal⟩ := Heap.EnvDemand.bindBranch ϖ πs πs'
      ((hEδ.mono hres.extends).mono hH₂) ((hDs.mono hres.extends).mono hH₂) (hDrs.mono hH₂)
      (by simp) (by simp at hlr; omega)
    obtain ⟨Dv, hvv, hDv⟩ := Eval.conserve hP hϖ hv hNu hEbr
    refine ⟨Dv, hvv, ?_⟩
    rw [Multiplicity.computed_ofFn, Demand.zero_smul, Demand.add_zero] at hDres
    rw [Demand.allocated_trans hres.extends (hH₂.trans hv.extends),
      Demand.allocated_trans hH₂ hv.extends, hal, Demand.uses_append, Demand.zero_smul,
      Demand.add_zero]
    rw [Demand.positions_ofFn_zero hπ, Demand.zero_add, Demand.smul_add, Demand.smul_add] at hDv
    generalize Demand.allocated H H₂ = A₁ at hDres ⊢
    generalize Demand.allocated _ H' = A₂ at hDv ⊢
    generalize Demand.uses R₁ = U₁ at hDres ⊢
    generalize Demand.uses R₂ = U₂ at hDv ⊢
    generalize Demand.positions (List.ofFn πs') Drs = Q at hDres hDv ⊢
    generalize Multiplicity.sum _ = S at hD' hDres ⊢
    calc ϖ ·ᶜ Dχ +ᶜ (A₁ +ᶜ (ϖ ·ᶜ C +ᶜ A₂))
        ≤ᶜ ϖ ·ᶜ (Dδ +ᶜ S ·ᶜ Dχ₂) +ᶜ (A₁ +ᶜ (ϖ ·ᶜ C +ᶜ A₂)) :=
          Demand.add_le_add_right (Demand.smul_le_smul ϖ hD') _
      _ = (ϖ ·ᶜ S ·ᶜ Dχ₂ +ᶜ A₁) +ᶜ (ϖ ·ᶜ Dδ +ᶜ ϖ ·ᶜ C +ᶜ A₂) := by
          rw [Demand.smul_add]
          ac_rfl
      _ ≤ᶜ (U₁ +ᶜ ϖ ·ᶜ Q) +ᶜ (ϖ ·ᶜ Dδ +ᶜ ϖ ·ᶜ C +ᶜ A₂) := Demand.add_le_add_right hDres _
      _ = U₁ +ᶜ (ϖ ·ᶜ Dδ +ᶜ ϖ ·ᶜ C +ᶜ ϖ ·ᶜ Q +ᶜ A₂) := by ac_rfl
      _ ≤ᶜ U₁ +ᶜ (U₂ +ᶜ ϖ ·ᶜ Dv) := Demand.add_le_add_left _ hDv
      _ = U₁ +ᶜ U₂ +ᶜ ϖ ·ᶜ Dv := by ac_rfl
termination_by structural h

theorem EvalResults.conserve {P : Program} (hP : P.Usage) {ϖ : Multiplicity} (hϖ : ϖ ≠ .zero)
    {n : Nat} {H H' : Heap} {E : List Nat} {ρ ϱ : Multiplicity} {Ns : TargetBranches n}
    {as : List Nat} {ks : List RecursiveResult} {πs : List Multiplicity} {rs : List Nat}
    {R : List Nat} (h : EvalResults P ϖ H E ρ ϱ Ns as ks πs rs H' R) {χ : MultiplicityVector n}
    {Dχ : Demand} {Ds : List Demand} (hNs : TargetBranches.Usage ρ χ Ns)
    (hE : H.EnvDemand E χ Dχ) (hDs : H.ValueDemands as Ds)
    (hk : ∀ (j : Nat) (k : RecursiveResult) π, ks[j]? = some k → k ≠ .erased → πs[j]? = some π →
      π ≠ .zero)
    (hσ : ∀ (j l : Nat) (σ : Shape), ks[j]? = some (.nested l σ) → σ.Fits ρ) :
    ∃ Drs, H'.ValueDemands rs Drs ∧
      ϖ ·ᶜ (Multiplicity.computed ks πs ·ᶜ Dχ +ᶜ ρ ·ᶜ Demand.recursions ks πs Ds) +ᶜ
        Demand.allocated H H' ≤ᶜ Demand.uses R +ᶜ ϖ ·ᶜ Demand.positions πs Drs :=
  match h with
  | .nil => by
    refine ⟨[], .nil, ?_⟩
    rw [Demand.allocated_self, Demand.uses_nil]
    intro x
    exact (by decide : ∀ ϖ ρ d : Multiplicity, ϖ * (.zero * d + ρ * .zero) + .zero ≤
      .zero + ϖ * .zero) ϖ ρ (Dχ x)
  | .erased (H₂ := H₂) hs => by
    have hH : H.Extends (H ++ [Value.erased]) := List.prefix_append _ _
    obtain ⟨Drs, hDrs, hD⟩ := EvalResults.conserve hP hϖ hs hNs (hE.mono hH) (hDs.mono hH)
      (fun j => hk (j + 1)) (fun j => hσ (j + 1))
    refine ⟨𝟘ᵛ :: Drs, .cons (Heap.ValueDemand.erased List.getElem?_concat_length |>.mono
      hs.extends) hDrs, ?_⟩
    rw [Demand.allocated_trans hH hs.extends,
      Demand.allocated_append (fun _ _ h => Value.noConfusion h), Demand.zero_add]
    show _ ≤ᶜ _ +ᶜ ϖ ·ᶜ (_ ·ᶜ 𝟘ᵛ +ᶜ _)
    rw [Demand.smul_zero, Demand.zero_add]
    rwa [Multiplicity.computed, RecursiveResult.factor, Multiplicity.modality.semiring.mul_zero,
      Multiplicity.modality.semiring.zero_add, Demand.recursions]
  | .recursor (π := π) (H₂ := H₂) (R₁ := R₁) (R₂ := R₂) (j := j) hj hev hs => by
    have hπ : π ≠ .zero := fun h0 => hk 0 _ π rfl (fun h => nomatch h) rfl h0
    have hD := hDs.getElem? j hj
    obtain ⟨Dr, hvr, hDr⟩ := EvalRec.conserve hP (Multiplicity.mul_ne_zero ϖ π hϖ hπ) hev hNs hE hD
    obtain ⟨Drs, hDrs, hDt⟩ := EvalResults.conserve hP hϖ hs hNs (hE.mono hev.extends)
      (hDs.mono hev.extends) (fun j => hk (j + 1)) (fun j => hσ (j + 1))
    refine ⟨Dr :: Drs, .cons (hvr.mono hs.extends) hDrs, ?_⟩
    rw [Demand.allocated_trans hev.extends hs.extends, Demand.uses_append, Multiplicity.computed,
      RecursiveResult.factor, Multiplicity.modality.semiring.mul_one]
    show ϖ ·ᶜ ((π + Multiplicity.computed _ _) ·ᶜ Dχ +ᶜ
        ρ ·ᶜ (π ·ᶜ Ds.getD j 𝟘ᵛ +ᶜ Demand.recursions _ _ Ds)) +ᶜ _ ≤ᶜ
      _ +ᶜ ϖ ·ᶜ (π ·ᶜ Dr +ᶜ Demand.positions _ Drs)
    rw [Demand.smul_add] at hDr
    rw [Demand.smul_add] at hDt
    generalize Demand.allocated H H₂ = A₁ at hDr ⊢
    generalize Demand.allocated H₂ H' = A₂ at hDt ⊢
    generalize Demand.uses R₁ = U₁ at hDr ⊢
    generalize Demand.uses R₂ = U₂ at hDt ⊢
    generalize Ds.getD j 𝟘ᵛ = Da at hDr ⊢
    generalize Demand.recursions _ _ Ds = Rc at hDt ⊢
    generalize Multiplicity.computed _ _ = c at hDt ⊢
    generalize Demand.positions _ Drs = Q at hDt ⊢
    have e₁ : ϖ ·ᶜ ((π + c) ·ᶜ Dχ +ᶜ ρ ·ᶜ (π ·ᶜ Da +ᶜ Rc)) =
        (ϖ * π) ·ᶜ Dχ +ᶜ (ϖ * π) ·ᶜ ρ ·ᶜ Da +ᶜ (ϖ ·ᶜ c ·ᶜ Dχ +ᶜ ϖ ·ᶜ ρ ·ᶜ Rc) := by
      funext x
      exact (by decide : ∀ ϖ π c ρ d a r : Multiplicity,
        ϖ * ((π + c) * d + ρ * (π * a + r)) =
          ϖ * π * d + ϖ * π * (ρ * a) + (ϖ * (c * d) + ϖ * (ρ * r))) ϖ π c ρ (Dχ x) (Da x) (Rc x)
    rw [e₁, Demand.smul_add, ← Demand.mul_smul ϖ π]
    calc (ϖ * π) ·ᶜ Dχ +ᶜ (ϖ * π) ·ᶜ ρ ·ᶜ Da +ᶜ (ϖ ·ᶜ c ·ᶜ Dχ +ᶜ ϖ ·ᶜ ρ ·ᶜ Rc) +ᶜ (A₁ +ᶜ A₂)
        = ((ϖ * π) ·ᶜ Dχ +ᶜ (ϖ * π) ·ᶜ ρ ·ᶜ Da +ᶜ A₁) +ᶜ
            (ϖ ·ᶜ c ·ᶜ Dχ +ᶜ ϖ ·ᶜ ρ ·ᶜ Rc +ᶜ A₂) := by ac_rfl
      _ ≤ᶜ (U₁ +ᶜ (ϖ * π) ·ᶜ Dr) +ᶜ (U₂ +ᶜ ϖ ·ᶜ Q) := Demand.add_le_add hDr hDt
      _ = U₁ +ᶜ U₂ +ᶜ ((ϖ * π) ·ᶜ Dr +ᶜ ϖ ·ᶜ Q) := by ac_rfl
  | .nested (π := π) (H₂ := H₂) (R₁ := R₁) (R₂ := R₂) (j := l) (a := a) (Ξ := σ) hl hev hs => by
    have hπ : π ≠ .zero := fun h0 => hk 0 _ π rfl (fun h => nomatch h) rfl h0
    have hD := hDs.getElem? l hl
    have hH : H.Extends (H ++ [.cell ((ϖ * π) * (σ.factor * ρ)) a]) := List.prefix_append _ _
    have nested_reads_scope := MultiplicityVector.nested_succ σ.factor ρ χ
    have hEn := Heap.EnvDemand.cons (ν := σ.factor ·ᶜ ((ρ ·ᶜ MultiplicityVector.update 𝟘ᵛ 0 .one)
        +ᶜ MultiplicityVector.rename (TargetRen.shift n 1) χ)) List.getElem?_concat_length
      (hD.mono hH) (by rw [funext nested_reads_scope]; exact (hE.mono hH).smul σ.factor)
    obtain ⟨Dr, hvr, hDr⟩ := Eval.conserve hP (Multiplicity.mul_ne_zero ϖ π hϖ hπ) hev
      (Target.Usage.nested hNs (hσ 0 l σ rfl)) hEn
    obtain ⟨Drs, hDrs, hDt⟩ := EvalResults.conserve hP hϖ hs hNs ((hE.mono hH).mono hev.extends)
      ((hDs.mono hH).mono hev.extends) (fun j => hk (j + 1)) (fun j => hσ (j + 1))
    refine ⟨Dr :: Drs, .cons (hvr.mono hs.extends) hDrs, ?_⟩
    rw [Demand.allocated_trans hH (hev.extends.trans hs.extends),
      Demand.allocated_trans hev.extends hs.extends, Demand.allocated_cell, Demand.uses_append,
      Multiplicity.computed, RecursiveResult.factor]
    show ϖ ·ᶜ ((π * σ.factor + Multiplicity.computed _ _) ·ᶜ Dχ +ᶜ
        ρ ·ᶜ ((π * σ.factor) ·ᶜ Ds.getD l 𝟘ᵛ +ᶜ Demand.recursions _ _ Ds)) +ᶜ _ ≤ᶜ
      _ +ᶜ ϖ ·ᶜ (π ·ᶜ Dr +ᶜ Demand.positions _ Drs)
    rw [MultiplicityVector.nested_zero] at hDr
    rw [Demand.smul_add] at hDt
    generalize Demand.allocated (H ++ _) H₂ = A₂ at hDr ⊢
    generalize Demand.allocated H₂ H' = A₃ at hDt ⊢
    generalize Demand.uses R₁ = U₁ at hDr ⊢
    generalize Demand.uses R₂ = U₂ at hDt ⊢
    generalize Ds.getD l 𝟘ᵛ = Da at hDr ⊢
    generalize Demand.recursions _ _ Ds = Rc at hDt ⊢
    generalize Multiplicity.computed _ _ = c at hDt ⊢
    generalize Demand.positions _ Drs = Q at hDt ⊢
    generalize Demand.unit H.length = Uc at hDr ⊢
    generalize σ.factor = f at hDr ⊢
    have e₁ : ϖ ·ᶜ ((π * f + c) ·ᶜ Dχ +ᶜ ρ ·ᶜ ((π * f) ·ᶜ Da +ᶜ Rc)) +ᶜ
        ((ϖ * π * (f * ρ)) ·ᶜ Uc +ᶜ (A₂ +ᶜ A₃)) =
        ((ϖ * π) ·ᶜ ((f * ρ) ·ᶜ (Uc +ᶜ Da) +ᶜ f ·ᶜ Dχ) +ᶜ A₂) +ᶜ
          (ϖ ·ᶜ c ·ᶜ Dχ +ᶜ ϖ ·ᶜ ρ ·ᶜ Rc +ᶜ A₃) := by
      funext x
      show ϖ * ((π * f + c) * Dχ x + ρ * (π * f * Da x + Rc x)) +
          (ϖ * π * (f * ρ) * Uc x + (A₂ x + A₃ x)) =
        (ϖ * π * (f * ρ * (Uc x + Da x) + f * Dχ x) + A₂ x) +
          (ϖ * (c * Dχ x) + ϖ * (ρ * Rc x) + A₃ x)
      rw [(by decide : ∀ ϖ π f c ρ d a r : Multiplicity,
          ϖ * ((π * f + c) * d + ρ * (π * f * a + r)) =
            ϖ * π * (f * ρ * a + f * d) + (ϖ * (c * d) + ϖ * (ρ * r))) ϖ π f c ρ (Dχ x) (Da x)
          (Rc x),
        (by decide : ∀ w f ρ u a d : Multiplicity,
          w * (f * ρ * (u + a) + f * d) = w * (f * ρ) * u + w * (f * ρ * a + f * d))
          (ϖ * π) f ρ (Uc x) (Da x) (Dχ x)]
      exact (by decide : ∀ X Y Z a b : Multiplicity,
        X + Y + (Z + (a + b)) = Z + X + a + (Y + b)) _ _ _ _ _
    rw [e₁, Demand.smul_add ϖ (π ·ᶜ Dr), ← Demand.mul_smul ϖ π]
    calc ((ϖ * π) ·ᶜ ((f * ρ) ·ᶜ (Uc +ᶜ Da) +ᶜ f ·ᶜ Dχ) +ᶜ A₂) +ᶜ
          (ϖ ·ᶜ c ·ᶜ Dχ +ᶜ ϖ ·ᶜ ρ ·ᶜ Rc +ᶜ A₃)
        ≤ᶜ (U₁ +ᶜ (ϖ * π) ·ᶜ Dr) +ᶜ (U₂ +ᶜ ϖ ·ᶜ Q) := Demand.add_le_add hDr hDt
      _ = U₁ +ᶜ U₂ +ᶜ ((ϖ * π) ·ᶜ Dr +ᶜ ϖ ·ᶜ Q) := by ac_rfl
termination_by structural h

theorem EvalObs.conserve {P : Program} (hP : P.Usage) {ϖ : Multiplicity} (hϖ : ϖ ≠ .zero)
    {H H' : Heap} {a i c₀ : Nat} {ψ₀ : ResultOwnership Multiplicity c₀} {ς₀ : Multiplicity}
    {πb ϱb : List Multiplicity} {bs : List Nat} {v : Nat} {R : List Nat}
    (h : EvalObs P ϖ H a i ψ₀ ς₀ πb ϱb bs v H' R) {Da Db : Demand} (ha : H.ValueDemand a Da)
    (hb : H.PositionsDemand πb bs Db) :
    ∃ D, H'.ValueDemand v D ∧
      ϖ ·ᶜ (Da +ᶜ Db) +ᶜ Demand.allocated H H' ≤ᶜ Demand.uses R +ᶜ ϖ ·ᶜ D :=
  match h with
  | .beta (H₂ := H₂) (w := w) (n := n) (E := E) (Ps := Ps) (πs₁ := πs₁) (ss := ss) (o := o)
      (b := b) (c := c) (πs := πs) (πs' := πs') (N := N) (R := R) hclo hget hlb hlc hπ₁ hπ₂ _ _ _
      _ hw hr => by
    obtain ⟨δ, Dδ, Dss, hPs, hEδ, hss, rfl⟩ := ha.corec_inv hclo
    obtain ⟨δᵢ, hN, hδ, hres⟩ := hPs.get i hget
    obtain ⟨hres, ho⟩ := hres
    have hν : o.factor ≠ .zero → δ ≤ᶜ 𝟘ᵛ := fun hf x =>
      (by decide : ∀ f d e : Multiplicity, f ≠ .zero → d ≤ e → d ≤ e + f * d → d ≤ .zero) _ _ _ hf
        (hδ x) (hres x)
    obtain ⟨Dsl, hDsl, rfl, hlss⟩ := hss.inv
    obtain ⟨Dbl, hDbl, rfl, hlbs⟩ := hb.inv
    have hH₁ : H.Extends (H.bind ((List.ofFn πs ++ List.ofFn πs').map (ϖ * ·)) (ss ++ bs)) :=
      List.prefix_append _ _
    have branch_conserve : ∀ Di Drest, H.EnvDemand E δᵢ Di → Dδ ≤ᶜ Di +ᶜ Drest →
        ∃ Dw, H₂.ValueDemand w Dw ∧
          ϖ ·ᶜ (Dδ +ᶜ Demand.positions πs₁ Dsl +ᶜ Demand.positions πb Dbl) +ᶜ
            Demand.allocated H H₂ ≤ᶜ Demand.uses R +ᶜ ϖ ·ᶜ (Dw +ᶜ Drest) := by
      intro Di Drest hEi hDi
      obtain ⟨C, hEbr, hal⟩ := Heap.EnvDemand.bindBranch ϖ πs πs' (hEi.mono hH₁)
        (hDsl.mono hH₁) (hDbl.mono hH₁) hlb hlc
      obtain ⟨Dw, hvw, hDw⟩ := Eval.conserve hP hϖ hw hN hEbr
      refine ⟨Dw, hvw, ?_⟩
      have h₁ := Demand.positions_le_ofFn πs₁ πs (hlss.trans hlb) hπ₁ Dsl
      have h₂ := Demand.positions_le_ofFn πb πs' (hlbs.trans hlc) hπ₂ Dbl
      rw [Demand.allocated_trans hH₁ hw.extends, hal]
      rw [Demand.smul_add, Demand.smul_add, Demand.smul_add] at hDw
      generalize Demand.allocated _ H₂ = A at hDw ⊢
      generalize Demand.uses R = U at hDw ⊢
      generalize Demand.positions πs₁ Dsl = P₁ at h₁ ⊢
      generalize Demand.positions πb Dbl = P₂ at h₂ ⊢
      generalize Demand.positions (List.ofFn πs) Dsl = Q₁ at h₁ hDw ⊢
      generalize Demand.positions (List.ofFn πs') Dbl = Q₂ at h₂ hDw ⊢
      calc ϖ ·ᶜ (Dδ +ᶜ P₁ +ᶜ P₂) +ᶜ (ϖ ·ᶜ C +ᶜ A)
          ≤ᶜ ϖ ·ᶜ (Di +ᶜ Drest +ᶜ Q₁ +ᶜ Q₂) +ᶜ (ϖ ·ᶜ C +ᶜ A) :=
            Demand.add_le_add_right (Demand.smul_le_smul ϖ
              (Demand.add_le_add (Demand.add_le_add hDi h₁) h₂)) _
        _ = (ϖ ·ᶜ Di +ᶜ ϖ ·ᶜ C +ᶜ (ϖ ·ᶜ Q₁ +ᶜ ϖ ·ᶜ Q₂) +ᶜ A) +ᶜ ϖ ·ᶜ Drest := by
            rw [Demand.smul_add, Demand.smul_add, Demand.smul_add]
            ac_rfl
        _ ≤ᶜ (U +ᶜ ϖ ·ᶜ Dw) +ᶜ ϖ ·ᶜ Drest := Demand.add_le_add_right hDw _
        _ = U +ᶜ ϖ ·ᶜ (Dw +ᶜ Drest) := by
            rw [Demand.smul_add]
            ac_rfl
    obtain ⟨D', hD', hE'⟩ := hEδ.le hres
    obtain ⟨Di, Drest, rfl, hEi, hEr⟩ := hE'.split
    obtain ⟨Dw, hvw, hDw⟩ := branch_conserve Di Drest hEi hD'
    obtain ⟨D, hv, hD⟩ := hr.conserve ϖ hPs ho (Multiplicity.le_refl' _) hν hvw
      (hEr.mono (hH₁.trans hw.extends))
    refine ⟨D, hv, ?_⟩
    rw [Demand.allocated_trans (hH₁.trans hw.extends) hr.extends, ← Demand.add_assoc]
    refine Demand.le_trans (Demand.add_le_add_right hDw _) ?_
    rw [Demand.add_assoc]
    exact Demand.add_le_add_left _ hD
  | .resumed (H₂ := H₂) hℓ hk ho hr => by
    obtain ⟨ν, D₁, D₂, ⟨hPs, hwf, hν⟩, hE, hw, rfl⟩ := ha.resumed_inv hℓ
    obtain ⟨Dw, hvw, hDw⟩ := EvalObs.conserve hP hϖ ho hw hb
    have hf : _ ∧ _ := hwf.codata_case hk
    obtain ⟨D, hv, hD⟩ := hr.conserve ϖ hPs hf.2 hf.1 hν hvw (hE.mono ho.extends)
    refine ⟨D, hv, ?_⟩
    rw [Demand.allocated_trans ho.extends hr.extends]
    calc ϖ ·ᶜ (D₁ +ᶜ D₂ +ᶜ Db) +ᶜ (Demand.allocated H H₂ +ᶜ Demand.allocated H₂ H')
        = ϖ ·ᶜ D₁ +ᶜ (ϖ ·ᶜ (D₂ +ᶜ Db) +ᶜ Demand.allocated H H₂) +ᶜ Demand.allocated H₂ H' := by
          simp only [Demand.smul_add]
          ac_rfl
      _ ≤ᶜ ϖ ·ᶜ D₁ +ᶜ (Demand.uses R +ᶜ ϖ ·ᶜ Dw) +ᶜ Demand.allocated H₂ H' :=
          Demand.add_le_add_right (Demand.add_le_add_left _ hDw) _
      _ = Demand.uses R +ᶜ (ϖ ·ᶜ (Dw +ᶜ D₁) +ᶜ Demand.allocated H₂ H') := by
          simp only [Demand.smul_add]
          ac_rfl
      _ ≤ᶜ Demand.uses R +ᶜ ϖ ·ᶜ D := Demand.add_le_add_left _ hD
termination_by structural h

end

/-! ## Conservation

A closed term run at the weight `1` reads each cell that it allocates as the multiplicity of the
cell allows, once the demand of its value is counted: a cell of the multiplicity `1` is read once,
or not read and still demanded once by the value. -/

/-- `cons`: a closed run reads each cell of its heap as the multiplicity of the cell allows, once
the reads that its value can still do are counted.
Its counterpart in ADE is for the usage along the reduction of a whole run.
RFC: `\mathsf{cons}`

ADE: [`▸-⇾*`][ADE], in `Graded/Heap/Usage/Reduction.agda`. -/
theorem Eval.conservation {P : Program} (hP : P.Usage) {M : Target 0}
    (hM : Target.Usage 𝟘ᵛ M) {a : Nat} {H : Heap} {R : List Nat} (h : Eval P .one [] [] M a H R) :
    ∃ D, H.ValueDemand a D ∧ ∀ c π ℓ, H[c]? = some (.cell π ℓ) → π ≤ Demand.uses R c + D c := by
  obtain ⟨D, hv, hD⟩ := Eval.conserve hP (by decide) h hM .nil
  refine ⟨D, hv, fun c π ℓ hc => ?_⟩
  have hc' := hD c
  have ha : Demand.allocated [] H c = π := by
    simp only [Demand.allocated, List.length_nil, Nat.zero_le, ↓reduceIte, hc]
  simp only [Sic.Math.Vector.add, Sic.Math.Vector.smul, ha] at hc'
  exact (by decide : ∀ π u d : Multiplicity, .one * .zero + π ≤ u + .one * d → π ≤ u + d) _ _ _
    hc'

/-- `cons_count`: a closed run reads a cell of the multiplicity `1` exactly once when its value does
not demand this cell with the multiplicity `1`, and never reads a cell of the multiplicity `0`.
RFC: `\mathsf{cons}_{\mathsf{count}}` -/
theorem Eval.conservation_count {P : Program} (hP : P.Usage) {M : Target 0}
    (hM : Target.Usage 𝟘ᵛ M) {a : Nat} {H : Heap} {R : List Nat} (h : Eval P .one [] [] M a H R)
    (c ℓ : Nat) :
    (H[c]? = some (.cell .one ℓ) → (∀ D, H.ValueDemand a D → D c ≠ .one) → R.count c = 1) ∧
      (H[c]? = some (.cell .zero ℓ) → R.count c = 0) := by
  obtain ⟨D, hv, hD⟩ := Eval.conservation hP hM h
  refine ⟨fun hc hd => Demand.uses_eq_one.1 ?_, fun hc => Demand.uses_eq_zero.1 ?_⟩
  · exact (by decide : ∀ u d : Multiplicity, .one ≤ u + d → d ≠ .one → u = .one) _ _
      (hD c .one ℓ hc) (hd D hv)
  · exact (by decide : ∀ u d : Multiplicity, .zero ≤ u + d → u = .zero) _ _ (hD c .zero ℓ hc)

end Sic.Core
