module

public import Sic.Core.SameRun.Simulation.OnlyCases
public import Sic.Core.SameRun.Simulation.Skeletons
public import Sic.Core.Usage
public import Sic.Grading.GradeSet
import Sic.Core.SameRun.Erasure
import Sic.Core.Usage.Signature

/-!
# Correspondence of the Programs of a Signature

This module proves that the two programs of a signature whose bodies the usage types define the same
constants, by terms that correspond.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading Sic.Math

/-- The two programs of a signature define the same constants, by terms that correspond. -/
theorem UsageSig.compile_corresponds {sig : Signature} (hu : UsageSig sig) (hd : sig.Distinct)
    {S : Set Grade} [DecidablePred (· ∈ S)] (hS : ErasesUncounted .oneOne S)
    (hS₀ : ∀ p, p ∈ S ↔ p.run = .zero) (f : Name) (qs : List Quality) (ps : List Grade) :
    Option.Rel (Target.Corresponds sig (Erasable sig)) (Skeletal.Signature.compile sig S f qs ps)
      (sig.compile S f qs ps) := by
  refine List.findSome?_rel sig fun e he => ?_
  cases e with
  | typeDeclaration _ | constantDeclaration _ => exact .none
  | constantDefinition d =>
    simp only [Skeletal.Entry.compile, Entry.compile]
    by_cases hf : d.name = f ∧ d.mode = .oneOne
    · by_cases hqp : Instance.AsMany d.sorts d.grades qs ps
      · simp only [hf, hqp, and_self, ↓reduceIte, ↓reduceDIte]
        exact .some (Usage.erase_corresponds hd hS hS₀ hf.2 _
          (hu.constantDefinition_usage hd he hqp.inst))
      · simp only [hqp, ↓reduceDIte, ite_self]
        exact .none
    · simp only [hf, ↓reduceIte]
      exact .none

/-- The program with the only cases defines each constant that the one with the skeletons
defines. -/
theorem UsageSig.covers {sig : Signature} (hu : UsageSig sig) (hd : sig.Distinct) {S : Set Grade}
    [DecidablePred (· ∈ S)] (hS : ErasesUncounted .oneOne S) (hS₀ : ∀ p, p ∈ S ↔ p.run = .zero) :
    Program.Covers sig (Skeletal.Signature.compile sig S) (sig.compile S) := by
  intro f qs ps M hM
  have h := hu.compile_corresponds hd hS hS₀ f qs ps
  rw [hM] at h
  generalize sig.compile S f qs ps = x at h
  cases h with
  | some h => exact ⟨_, rfl, h⟩

/-- The program with the skeletons defines each constant that the one with the only cases
defines. -/
theorem UsageSig.coveredBy {sig : Signature} (hu : UsageSig sig) (hd : sig.Distinct) {S : Set Grade}
    [DecidablePred (· ∈ S)] (hS : ErasesUncounted .oneOne S) (hS₀ : ∀ p, p ∈ S ↔ p.run = .zero) :
    Program.CoveredBy sig (Skeletal.Signature.compile sig S) (sig.compile S) := by
  intro f qs ps M' hM'
  have h := hu.compile_corresponds hd hS hS₀ f qs ps
  rw [hM'] at h
  generalize Skeletal.Signature.compile sig S f qs ps = x at h
  cases h with
  | some h => exact ⟨_, rfl, h⟩

end Sic.Core
