module

public import Sic.Core.Erasure.Usage
public import Sic.Core.Evaluation.Heap

/-!
# Demand

This module defines the demands of annex 20 of RFC 36.
A demand `μ` gives each address of a heap a multiplicity, the reads of the cell at this address that
remain to be done, and the uses of a trace `#𝒯` the reads that a run did, so that the conservation
of the bindings compares them.
The demand of a value, `H ⊢ ℓ ▶ μ`, bounds the reads that a use of the value can still do: `↯` and a
constructor do none of their own, a constructor passes on those of its fields, each as many times as
the multiplicity of its field, and a closure does those of its branches, which read the variables of
its scope as some `ν` of the usage allows, each read of a variable reading its cell and using its
value, and passes on those of its state, each as many times as the multiplicity of its entry.
A value whose positions are resumed passes on those of the value that it wraps, and does those of
the closures that its resumption builds, which the factor of the resumption bounds, by the factor
times the usage `ν` of the branches.
The demand of an environment, `H ⊢ E ▶_ν μ`, bounds the reads of a term that reads its variables as
`ν` allows: `ν(x)` reads of the cell of `x`, each using its value.
A value may have several demands, one for each `ν` of each closure that it reaches, so that the
properties split the demand of an environment rather than add two of them, whose choices may differ.
The conservation also reads the multiplicities of the cells that a run allocates, `new_H(H, H')`,
the usage of a program, `⊢ 𝒫 ▶`, whose bodies each have a usage, and the values that hold no
closure at a position that run time uses, `H ⊢ ℓ data`.

The demands are the functions from the addresses to the multiplicities, with the operations and the
order of the vectors of `Sic/Math/Vector.lean` at each address.
ADE have no demands: their machine updates the grades of its heap at each read, in
`Graded/Heap/Reduction.agda`, where the evaluation here records the reads and keeps its heap
immutable.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- `μ`: a demand, which gives each address a multiplicity, the reads of the cell at this address
that remain to be done, the first address at `0`.
RFC: `\mathsf{demand}_\mu` -/
abbrev Demand : Type := Nat → Multiplicity

/-- `[ℓ]`: the demand of one read of the cell at the address `ℓ`.
RFC: `\mathsf{unit}_\mu` -/
def Demand.unit (ℓ : Nat) : Demand := fun ℓ' => if ℓ' = ℓ then .one else .zero

/-- `#𝒯`: the uses of the trace `𝒯`, which gives each address the multiplicity of the number of its
reads in `𝒯`.
RFC: `\mathsf{uses}_{\mathcal{T}}` -/
def Demand.uses (𝒯 : List Nat) : Demand := fun c =>
  match 𝒯.count c with
  | 0 => .zero
  | 1 => .one
  | _ => .omega

/-- The branches `P̄` of a closure whose positions a value resumes through a map, by the cases `ϰ̄`,
read the variables of the scope as `ν` allows, the resumption is well-formed, and a resumption of a
factor other than `0` reads no variable of the scope once exactly, as the usage of the branch that
builds the value gives. -/
def TargetCorecBranches.ResumedUsage {n : Nat} (ν : MultiplicityVector n)
    (Ps : TargetCorecBranches n) (ks : ResumptionCases) (j : Nat) : Prop :=
  TargetCorecBranches.Usage ν Ps ∧ (Resumption.codata ks j).Wf ∧
    ((Resumption.codata ks j).factor ≠ .zero → ν ≤ᶜ 𝟘ᵛ)

mutual

/-- `H ⊢ ℓ ▶ μ`: a use of the value at the address `ℓ` of the heap `H` reads the cells as `μ`
allows. -/
inductive Heap.ValueDemand (H : Heap) : Nat → Demand → Prop where
  /-- `↯` reads no cell.
  RFC: `\mathsf{demand}_\ell.\text{↯}` -/
  | erased {ℓ : Nat} (h : H[ℓ]? = some .erased) : Heap.ValueDemand H ℓ 𝟘ᵛ
  /-- A constructor reads the cells as its fields allow, each as many times as its multiplicity.
  RFC: `\mathsf{demand}_\ell.c` -/
  | ctor {ℓ i : Nat} {πs ϱs : List Multiplicity} {as : List Nat} {D : Demand}
      (h : H[ℓ]? = some (.ctor i πs ϱs as)) (hs : Heap.PositionsDemand H πs as D) :
      Heap.ValueDemand H ℓ D
  /-- A closure reads the cells as its branches allow, which read the variables of its scope as `ν`
  allows, and as its state allows, each entry as many times as its multiplicity.
  RFC: `\mathsf{demand}_\ell.\mathsf{corec}` -/
  | corec {ℓ n : Nat} {E : List Nat} {Ps : TargetCorecBranches n} {πs ϱs : List Multiplicity}
      {as : List Nat} {ν : MultiplicityVector n} {D₁ D₂ : Demand}
      (h : H[ℓ]? = some (.corec n E Ps πs ϱs as)) (hPs : TargetCorecBranches.Usage ν Ps)
      (hE : Heap.EnvDemand H E ν D₁) (hs : Heap.PositionsDemand H πs as D₂) :
      Heap.ValueDemand H ℓ (D₁ +ᶜ D₂)
  /-- A value whose positions are resumed reads the cells as the value that it wraps allows, and as
  the factor of its resumption times the usage of the branches of its closure allows.
  RFC: `\mathsf{demand}_\ell.\varkappa` -/
  | resumed {ℓ n j a : Nat} {E : List Nat} {Ps : TargetCorecBranches n} {ks : ResumptionCases}
      {ν : MultiplicityVector n} {D₁ D₂ : Demand}
      (h : H[ℓ]? = some (.resumed n E Ps ks j a)) (hPs : TargetCorecBranches.ResumedUsage ν Ps ks j)
      (hE : Heap.EnvDemand H E ((Resumption.codata ks j).factor ·ᶜ ν) D₁)
      (hw : Heap.ValueDemand H a D₂) : Heap.ValueDemand H ℓ (D₁ +ᶜ D₂)

/-- `H ⊢ ℓ̄ ▶ π̄ ▶ μ`: the values at the addresses `ℓ̄`, each used as many times as its multiplicity
in `π̄`, read the cells as `μ` allows. -/
inductive Heap.PositionsDemand (H : Heap) : List Multiplicity → List Nat → Demand → Prop where
  /-- No position reads no cell.
  RFC: `\mathsf{demand}_{\bar\ell}.\varepsilon` -/
  | nil : Heap.PositionsDemand H [] [] 𝟘ᵛ
  /-- The first position, as many times as its multiplicity, and the others.
  RFC: `\mathsf{demand}_{\bar\ell}.{,}` -/
  | cons {π : Multiplicity} {πs : List Multiplicity} {ℓ : Nat} {as : List Nat} {D₁ D₂ : Demand}
      (h : Heap.ValueDemand H ℓ D₁) (hs : Heap.PositionsDemand H πs as D₂) :
      Heap.PositionsDemand H (π :: πs) (ℓ :: as) ((π ·ᶜ D₁) +ᶜ D₂)

/-- `H ⊢ E ▶_ν μ`: a term that reads the variables of the environment `E`, the last one first, as
`ν` allows, reads the cells as `μ` allows. -/
inductive Heap.EnvDemand (H : Heap) : {n : Nat} → List Nat → MultiplicityVector n → Demand → Prop
    where
  /-- The empty environment reads no cell.
  RFC: `\mathsf{demand}_E.\varepsilon` -/
  | nil {ν : MultiplicityVector 0} : Heap.EnvDemand H [] ν 𝟘ᵛ
  /-- The last variable, a cell of the address `ℓ'` bound to the address `ℓ`, read `ν(x)` times,
  and the others.
  RFC: `\mathsf{demand}_E.{,}` -/
  | cons {n : Nat} {ℓ' : Nat} {π : Multiplicity} {ℓ : Nat} {E : List Nat}
      {ν : MultiplicityVector (n + 1)} {D₁ D₂ : Demand} (hc : H[ℓ']? = some (.cell π ℓ))
      (h : Heap.ValueDemand H ℓ D₁) (hE : Heap.EnvDemand H E (fun x => ν x.succ) D₂) :
      Heap.EnvDemand H (ℓ' :: E) ν ((ν 0 ·ᶜ (Demand.unit ℓ' +ᶜ D₁)) +ᶜ D₂)

end

/-- `new_H(H, H')`: the multiplicities of the cells that a run from the heap `H` to the heap `H'`
allocates.
RFC: `\mathsf{new}_H` -/
def Demand.allocated (H H' : Heap) : Demand := fun c =>
  if H.length ≤ c then
    match H'[c]? with
    | some (.cell π _) => π
    | _ => .zero
  else .zero

/-- `⊢ 𝒫 ▶`: each body of the program reads no variable, and its binders as their multiplicities
allow.
RFC: `\mathsf{usage}_{\mathcal{P}}` -/
def Program.Usage (𝒫 : Program) : Prop :=
  ∀ f qs ps M, 𝒫 f qs ps = some M → Target.Usage (𝟘ᵛ : MultiplicityVector 0) M

/-- `data_H(ℓ)`: the value at the address `ℓ` holds no closure at a position that run time
uses, that is, except below a field of the multiplicity `0`, whose value no run reads. -/
inductive Heap.IsData (H : Heap) : Nat → Prop where
  /-- `↯`.
  RFC: `\mathsf{data}_\ell.\text{↯}` -/
  | erased {ℓ : Nat} (h : H[ℓ]? = some .erased) : Heap.IsData H ℓ
  /-- A constructor whose fields of a multiplicity other than `0` hold no closure at a position that
  run time uses.
  RFC: `\mathsf{data}_\ell.c` -/
  | ctor {ℓ i : Nat} {πs ϱs : List Multiplicity} {as : List Nat}
      (h : H[ℓ]? = some (.ctor i πs ϱs as))
      (hs : ∀ (j a : Nat) (π : Multiplicity), πs[j]? = some π → as[j]? = some a → π ≠ .zero →
        Heap.IsData H a) : Heap.IsData H ℓ

/-! ## Uses of the Traces

The uses of a trace count each of its reads once, and add up along its parts. -/

/-- The uses of two traces joined are the sum of their uses.
RFC: `\mathsf{uses}_{\mathcal{T}}.{\cdot}` -/
theorem Demand.uses_append (R₁ R₂ : List Nat) :
    Demand.uses (R₁ ++ R₂) = Demand.uses R₁ +ᶜ Demand.uses R₂ := by
  funext c
  simp only [Demand.uses, List.count_append, Sic.Math.Vector.add]
  generalize R₁.count c = k₁
  generalize R₂.count c = k₂
  rcases k₁ with _ | _ | k₁ <;> rcases k₂ with _ | _ | k₂ <;> rfl

/-- The uses of a trace of one read are the demand of this read.
RFC: `\mathsf{uses}_{\mathcal{T}}.\mathsf{unit}` -/
theorem Demand.uses_singleton (c : Nat) : Demand.uses [c] = Demand.unit c := by
  funext c'
  simp only [Demand.uses, Demand.unit, List.count_singleton, beq_iff_eq]
  by_cases h : c' = c
  · subst h
    simp
  · simp [h, Ne.symm h]

/-! ## Extension

The demands hold in each heap that extends their heap. -/

mutual

/-- The demand of a value holds in each heap that extends its heap.
RFC: `\mathsf{demand}_\ell.{\sqsubseteq}` -/
theorem Heap.ValueDemand.mono {H H' : Heap} (hH : H.Extends H') {ℓ : Nat} {D : Demand} :
    Heap.ValueDemand H ℓ D → Heap.ValueDemand H' ℓ D
  | .erased h => .erased (hH.getElem? h)
  | .ctor h hs => .ctor (hH.getElem? h) (hs.mono hH)
  | .corec h hPs hE hs => .corec (hH.getElem? h) hPs (hE.mono hH) (hs.mono hH)
  | .resumed h hPs hE hw => .resumed (hH.getElem? h) hPs (hE.mono hH) (hw.mono hH)

theorem Heap.PositionsDemand.mono {H H' : Heap} (hH : H.Extends H') {πs : List Multiplicity}
    {as : List Nat} {D : Demand} : Heap.PositionsDemand H πs as D → Heap.PositionsDemand H' πs as D
  | .nil => .nil
  | .cons h hs => .cons (h.mono hH) (hs.mono hH)

/-- The demand of an environment holds in each heap that extends its heap.
RFC: `\mathsf{demand}_E.{\sqsubseteq}` -/
theorem Heap.EnvDemand.mono {H H' : Heap} (hH : H.Extends H') {n : Nat} {E : List Nat}
    {ν : MultiplicityVector n} {D : Demand} : Heap.EnvDemand H E ν D → Heap.EnvDemand H' E ν D
  | .nil => .nil
  | .cons hc h hE => .cons (hH.getElem? hc) (h.mono hH) (hE.mono hH)

end

/-! ## Sums over an Environment

The demand of an environment and its reach, in `Sic/Core/Evaluation/Paths.lean`, have the same
shape: `ν(x)` reads of the cell of each variable `x`, each read counting the cell and what a
judgment `R` gives the value that the cell binds.
Their properties along the operations of the vectors are proved once, on this shape. -/

/-- The sum over the environment `E` of `ν(x)` times the read of the cell of `x` and what `R` gives
the value that it binds, the last variable first. -/
inductive Heap.EnvSum (H : Heap) (R : Nat → Demand → Prop) :
    {n : Nat} → List Nat → MultiplicityVector n → Demand → Prop where
  /-- The empty environment. -/
  | nil {ν : MultiplicityVector 0} : Heap.EnvSum H R [] ν 𝟘ᵛ
  /-- The last variable and the others. -/
  | cons {n : Nat} {c : Nat} {π : Multiplicity} {ℓ : Nat} {E : List Nat}
      {ν : MultiplicityVector (n + 1)} {D₁ D₂ : Demand} (hc : H[c]? = some (.cell π ℓ))
      (h : R ℓ D₁) (hE : Heap.EnvSum H R E (fun x => ν x.succ) D₂) :
      Heap.EnvSum H R (c :: E) ν ((ν 0 ·ᶜ (Demand.unit c +ᶜ D₁)) +ᶜ D₂)

theorem Heap.EnvDemand.toEnvSum {H : Heap} {n : Nat} {E : List Nat} {ν : MultiplicityVector n}
    {D : Demand} : Heap.EnvDemand H E ν D → Heap.EnvSum H (Heap.ValueDemand H) E ν D
  | .nil => .nil
  | .cons hc h hE => .cons hc h hE.toEnvSum

theorem Heap.EnvSum.toEnvDemand {H : Heap} {n : Nat} {E : List Nat} {ν : MultiplicityVector n}
    {D : Demand} : Heap.EnvSum H (Heap.ValueDemand H) E ν D → Heap.EnvDemand H E ν D
  | .nil => .nil
  | .cons hc h hE => .cons hc h hE.toEnvDemand

namespace Heap.EnvSum

variable {H : Heap} {R : Nat → Demand → Prop}

theorem zero {n : Nat} {E : List Nat} {ν : MultiplicityVector n} {D : Demand} :
    Heap.EnvSum H R E ν D → Heap.EnvSum H R E (𝟘ᵛ : MultiplicityVector n) (𝟘ᵛ : Demand)
  | .nil => .nil
  | .cons (c := c) (D₁ := D₁) hc h hE => by
    have h' := Heap.EnvSum.cons (ν := 𝟘ᵛ) hc h hE.zero
    rwa [show ((𝟘ᵛ : MultiplicityVector (_ + 1)) 0 ·ᶜ (Demand.unit c +ᶜ D₁)) +ᶜ
        (𝟘ᵛ : Demand) = 𝟘ᵛ from funext fun _ => rfl] at h'

theorem split {n : Nat} {E : List Nat} {ν₁ ν₂ : MultiplicityVector n} {D : Demand} :
    Heap.EnvSum H R E (ν₁ +ᶜ ν₂) D →
      ∃ D₁ D₂, D = D₁ +ᶜ D₂ ∧ Heap.EnvSum H R E ν₁ D₁ ∧ Heap.EnvSum H R E ν₂ D₂
  | .nil => ⟨_, _, funext fun _ => rfl, .nil, .nil⟩
  | .cons (c := c) (D₁ := D') hc h hE => by
    obtain ⟨D₁, D₂, rfl, hE₁, hE₂⟩ := Heap.EnvSum.split (ν₁ := fun x => ν₁ x.succ)
      (ν₂ := fun x => ν₂ x.succ) hE
    refine ⟨_, _, ?_, .cons hc h hE₁, .cons hc h hE₂⟩
    funext a
    simp only [Sic.Math.Vector.add, Sic.Math.Vector.smul]
    rw [Multiplicity.modality.mul_add.right]
    generalize ν₁ 0 * (Demand.unit c a + D' a) = x₁
    generalize ν₂ 0 * (Demand.unit c a + D' a) = x₂
    have hs := Multiplicity.modality.semiring
    rw [hs.add_assoc, hs.add_assoc, ← hs.add_assoc x₂, hs.add_comm x₂ (D₁ a), hs.add_assoc]

theorem unsmul {n : Nat} {E : List Nat} {π : Multiplicity} {ν : MultiplicityVector n}
    {D : Demand} : Heap.EnvSum H R E (π ·ᶜ ν) D → ∃ D', D = π ·ᶜ D' ∧ Heap.EnvSum H R E ν D'
  | .nil => ⟨_, funext fun _ => (Multiplicity.modality.semiring.mul_zero π).symm, .nil⟩
  | .cons (c := c) (D₁ := D₁) hc h hE => by
    obtain ⟨D₂, rfl, hE'⟩ := Heap.EnvSum.unsmul (ν := fun x => ν x.succ) hE
    refine ⟨_, ?_, .cons hc h hE'⟩
    funext a
    simp only [Sic.Math.Vector.add, Sic.Math.Vector.smul]
    rw [Multiplicity.modality.semiring.mul_assoc, ← Multiplicity.modality.mul_add.left]

theorem le : {n : Nat} → {E : List Nat} → {μ ν : MultiplicityVector n} → {D : Demand} →
    Heap.EnvSum H R E μ D → μ ≤ᶜ ν → ∃ D', D ≤ᶜ D' ∧ Heap.EnvSum H R E ν D'
  | _, _, _, _, _, .nil, _ => ⟨_, (Sic.Math.Vector.preorder Multiplicity.modality).refl _, .nil⟩
  | _, _, μ, ν, _, .cons (c := c) (D₁ := D₁) hc h hE, hle => by
    obtain ⟨D₂, hD, hE'⟩ := Heap.EnvSum.le (μ := fun x => μ x.succ) (ν := fun x => ν x.succ)
      hE (fun x => hle x.succ)
    refine ⟨_, Sic.Math.Vector.add_le_add Multiplicity.modality (fun a => ?_) hD, .cons hc h hE'⟩
    show μ 0 * _ = μ 0 * _ ⊓ ν 0 * _
    rw [← Multiplicity.modality.mul_meet.right, ← hle 0]

end Heap.EnvSum

/-- An environment that has a demand for a vector has the demand `0` for the vector `0`.
RFC: `\mathsf{demand}_E.0` -/
theorem Heap.EnvDemand.zero {H : Heap} {n : Nat} {E : List Nat} {ν : MultiplicityVector n}
    {D : Demand} (h : Heap.EnvDemand H E ν D) :
    Heap.EnvDemand H E (𝟘ᵛ : MultiplicityVector n) (𝟘ᵛ : Demand) :=
  h.toEnvSum.zero.toEnvDemand

/-- The demand of an environment for a sum of vectors splits into a demand for each.
RFC: `\mathsf{demand}_E.{+}` -/
theorem Heap.EnvDemand.split {H : Heap} {n : Nat} {E : List Nat} {ν₁ ν₂ : MultiplicityVector n}
    {D : Demand} (h : Heap.EnvDemand H E (ν₁ +ᶜ ν₂) D) :
    ∃ D₁ D₂, D = D₁ +ᶜ D₂ ∧ Heap.EnvDemand H E ν₁ D₁ ∧ Heap.EnvDemand H E ν₂ D₂ := by
  obtain ⟨D₁, D₂, hD, h₁, h₂⟩ := h.toEnvSum.split
  exact ⟨D₁, D₂, hD, h₁.toEnvDemand, h₂.toEnvDemand⟩

/-- The demand of an environment for a vector multiplied by `π` is `π` times a demand for the
vector.
RFC: `\mathsf{demand}_E.{\cdot}` -/
theorem Heap.EnvDemand.unsmul {H : Heap} {n : Nat} {E : List Nat} {π : Multiplicity}
    {ν : MultiplicityVector n} {D : Demand} (h : Heap.EnvDemand H E (π ·ᶜ ν) D) :
    ∃ D', D = π ·ᶜ D' ∧ Heap.EnvDemand H E ν D' := by
  obtain ⟨D', hD, h'⟩ := h.toEnvSum.unsmul
  exact ⟨D', hD, h'.toEnvDemand⟩

/-- The demand of an environment for a vector lower than another is lower than a demand for the
other.
RFC: `\mathsf{demand}_E.{\le}` -/
theorem Heap.EnvDemand.le {H : Heap} {n : Nat} {E : List Nat} {μ ν : MultiplicityVector n}
    {D : Demand} (h : Heap.EnvDemand H E μ D) (hle : μ ≤ᶜ ν) :
    ∃ D', D ≤ᶜ D' ∧ Heap.EnvDemand H E ν D' := by
  obtain ⟨D', hD, h'⟩ := h.toEnvSum.le hle
  exact ⟨D', hD, h'.toEnvDemand⟩

end Sic.Core
