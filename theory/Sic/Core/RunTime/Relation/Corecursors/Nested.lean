module

public import Sic.Core.RunTime.Relation.Corecursors.NestedMaps
public import Sic.Core.Soundness.Corecursors.NestedMaps.Resumed
import Sic.Core.Resumption.Positions
import Sic.Core.RunTime.Monotonicity
import Sic.Core.RunTime.Relation.Computation
import Sic.Core.Soundness.Corecursors.Nested

/-!
# Run Time of the Resumption of a Corecursor

This module states that the result of a nested destructor of a corecursor runs, as
`Sic/Core/Soundness/Corecursors/Nested.lean` states it of the equality: the resumption of the value
that the branch gives evaluates, and what a nested observation resumes runs as its value by the
relation of the type of the destructor, once the resumption of each position does.
It is the step of `Sic/Core/RunTime/Relation/Corecursors/NestedMaps.lean` at the positions of the
states, whose resumption is that of a recursive destructor.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation} {P : Program}

/-- The value of a term `t`, which runs at the types of the positions of the states, evaluates by
the resumed nesting `ϰ` of the type `A` to the value of each term `y` that computes as the term `w`
that the corecursor resumes, by the relation `R` of `A` at its nesting `ν`, whose positions hold
`Q`, when `Q` relates the resumption of a term at each position to that of its value.
The positions of `A` are related to themselves, since the corecursor resumes at an instance equal to
that of the position. -/
theorem RunNestRel.resumed (hd : sig.Distinct) (hpre : sig.HasPrelude)
    (hU : (sig.interpret ι).SecondPasses) (hu : sig.UsedDestructors) {E : IndexRel (Term 0 [])}
    (hE : ∀ D A A' B B', E D A A' → Term.LevelEquiv A B → Term.LevelEquiv A' B' → E D B B')
    (hprop : ∀ D A A' n, E D A A' → ¬A.IsTypeOfSort sig .prop n) {names : List Name} {r : Grade}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} {κ : Universe 0} {χ : Grade}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {m : Nat} {E₀ : List Nat}
    {Ps : TargetCorecBranches m} {leaf : Nat → Resumption} (hleaf : ∀ j, (leaf j).IsLeaf)
    {Q : Name → RunNestLeaf} {H : Heap}
    (hQ : ∀ (χ : Grade) (D : Name) (A A' x : Term 0 []) (H₁ : Heap) (b : Nat), H.Extends H₁ →
      E D A A' → RunsAs sig ι P H₁ x b (Term.positionAt names κ r Grade.one Ss D A) →
      ∃ v H₂, EvalResume H₁ m E₀ Ps (leaf (names.idxOf D)) resumedOwnership b v H₂ ∧
        ∀ H₃, H₂.Extends H₃ → ∀ y,
          Term.Alike sig ι y (Term.observed names (some D) r qs ls ps A' Ss gs κ χ x) →
          Q D A H₃ y v)
    {ν ν' : Nest Name} (hν : ν.bind (fun D => .direct (Position.corec D)) = ν.map .corec)
    {use : NestUse} {A t w y : Term 0 []} (h : NestPos sig ι E use ν ν' A A)
    (hw : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (ν.map .corec) A t w)
    (hy : Term.Alike sig ι y w) (hA : (∃ νs, ν = .inst νs) → A.ComputesToType sig ι)
    {ϰ : ResumedNest} (hag : ϰ.Agrees sig (ResumedNest.positionLeaf names) ν A) (hcl : ϰ.ClosedAt 0)
    {c : Nat} (ht : RunsAs sig ι P H t c (A.positionsIn names κ r Grade.one Ss ν)) {n : Nat}
    {R : RunRel} (hR : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (ν.map Q) A R) :
    ∃ v H', EvalResume H m E₀ Ps (ϰ.erase leaf) resumedOwnership c v H' ∧ R H' y v := by
  have hs : ν.bind (fun D => .direct D) = ν := by
    have h := Nest.source_bind (fun D => .direct (Position.corec D)) ν
    rw [hν, Nest.source_corec] at h
    exact h.symm
  have hpl : Term.Placed sig ι .direct (fun D A => ∃ A', E D A A') ν A :=
    h.placed hd hE (fun D => .direct (.corec D)) (by
      have hin := hw.instancesAt
      rw [Nest.source_corec] at hin
      exact hs.symm ▸ hin) (hν ▸ hw.mapped)
  have hres := (h.res_corec hd hpre hU hE hprop hν hpl hw).congr hd
    (ResumeAction.corec_closed hE) (.refl _) (fun _ => .rfl) fun z => (hy z).symm
  have key : ∀ (D : Name) (ϰ : ResumedNest) (A x y : Term 0 []) (H₀ : Heap) (c : Nat),
      ResumedNest.positionLeaf names D ϰ →
      ResumeAction.corec sig ι E names r qs ls ps κ Ss gs D A x y → H.Extends H₀ →
      RunNestAs sig ι P .plain (A.positionsIn names κ r Grade.one Ss (.direct D)) H₀ x c →
      ∀ H₁, H₀.Extends H₁ → ∃ v H₂, EvalResume H₁ m E₀ Ps (ϰ.erase leaf) resumedOwnership c v H₂ ∧
        ∀ H₃, H₂.Extends H₃ → Q D A H₃ y v := by
    rintro D ϰ A x y H₀ c rfl ⟨A', x', χ, hA, hx, hy⟩ hH hxc H₁ hH₁
    rw [RunNestAs.plain_iff hd, Term.positionsIn] at hxc
    obtain ⟨v, H₂, hev, hv⟩ := hQ χ D A A' x' H₁ c (hH.trans hH₁) hA
      (((RunsAs.congr_computes hx).2 hxc).mono hd hH₁)
    exact ⟨v, H₂, hev, fun H₃ hH₃ => hv H₃ hH₃ y hy⟩
  have hEv : EvaluatesPositions sig ι P names κ r Ss E₀ Ps leaf .direct (fun _ => .plain)
      (.corec sig ι E names r qs ls ps κ Ss gs) (fun D A => ∃ A', E D A A')
      (ResumedNest.positionLeaf names) H := fun D ϰ A x y H₀ c hϰ _ hxy hH hx H₁ hH₁ =>
    have ⟨v, H₂, hev, _⟩ := key D ϰ A x y H₀ c hϰ hxy hH hx H₁ hH₁
    ⟨v, H₂, hev⟩
  have ht' : RunNestAs sig ι P (ν.bind fun _ => .plain)
      (A.positionsIn names κ r Grade.one Ss (ν.bind fun D => .direct D)) H t c := by
    rw [Nest.bind_plain, hs]
    exact (RunNestAs.plain_iff hd).2 ht
  obtain ⟨v, H', hev⟩ := Res.evaluates hd hleaf hres trivial hEv hag hcl hpl
    (fun hi => by
      have hT := hA hi
      obtain ⟨νs, rfl⟩ := hi
      have ⟨k, hk⟩ : ∃ k, A.IsTypeOfSort sig .type k := by
        cases hpl with
        | codata _ _ e | data _ _ e =>
          subst e
          exact hT _ (Whnf.inst ..).computes
      exact hpl.computesToType hd hk) (List.prefix_refl _) ht' H (List.prefix_refl _)
  refine ⟨v, H', hev, hR.res hd hu hleaf hEv ?_ rfl hag hcl hpl hres (List.prefix_refl _) ht' H v H'
    (List.prefix_refl _) hev H' (List.prefix_refl _)⟩
  intro D ϰ A x y H₀ c hϰ _ hxy hH hx H₁ v H₂ hH₁ hev H₃ hH₃
  obtain ⟨v', H₂', hev', hv⟩ := key D ϰ A x y H₀ c hϰ hxy hH hx H₁ hH₁
  obtain ⟨rfl, rfl⟩ := hev.det hev'
  exact hv H₃ hH₃

end

end Sic.Core
