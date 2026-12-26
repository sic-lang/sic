module

public import Sic.Core.RunTime.Relation
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.StructuralEqualityLaws
import Sic.Core.Soundness.Closed

/-!
# Computation of the Relation of Run Time

This module states that the relation of run time of annex 22 of RFC 36, `t ®_H a : A`, relates a
term as the canonical term it computes to, so that it holds of a term exactly when it holds of the
terms it reduces to.
It relates the terms of a type as those of every type of a sort equal to it, and two equal terms
alike.
Two equal types are structurally equal, so that their relations of run time are the same when both
have one, which a type of a sort has, and relate alike two terms that are equal in these types.

ADE prove that their relation is kept by the reduction of the source, [`sourceRedSubstTerm`][ADE]
and [`sourceRedSubstTerm′`][ADE], in `Graded/Erasure/LogicalRelation/Reduction.agda`, by recursion
on the proof that the type is reducible, and by the conversion, [`convTermʳ`][ADE], in
`Graded/Erasure/LogicalRelation/Conversion.agda`, by recursion on the proofs that both types are
reducible.
Here both follow from the computation of the term and from the equality of the types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- ADE: [`sourceRedSubstTerm`][ADE], in `Graded/Erasure/LogicalRelation/Reduction.agda`.

ADE: [`sourceRedSubstTerm′`][ADE], in `Graded/Erasure/LogicalRelation/Reduction.agda`. -/
theorem RunsAs.redStar_iff {sig : Signature} {ι : Interpretation} {P : Program} {H : Heap}
    {t t' : Term 0 []} {a : Nat} {A : Term 0 []} (hd : sig.Distinct)
    (h : RedStar (sig.interpret ι) t t') : RunsAs sig ι P H t a A ↔ RunsAs sig ι P H t' a A := by
  simp only [RunsAs, RunRel.computed, Computesι.redStar_iff hd h]

theorem RunsAs.of_computesToProp {sig : Signature} {ι : Interpretation} {P : Program} {H : Heap}
    {t : Term 0 []} {a : Nat} {A : Term 0 []} (hA : ComputesToProp sig ι A) :
    RunsAs sig ι P H t a A :=
  let ⟨v, hv, hp⟩ := hA
  ⟨v, hv, .inl hp⟩

/-- A type of a sort computes to a type that has a relation of run time. -/
theorem ValidTerm₀.hasRun {sig : Signature} {ι : Interpretation} (P : Program) {A : Term 0 []}
    {κ : Universe 0} (h : ValidTerm₀ sig ι A (.sort κ)) :
    ∃ vA R, Computesι sig ι A vA ∧ HasRun sig ι P vA R := by
  obtain ⟨-, hcl⟩ := h
  obtain ⟨v, w, R, hv, -, hR, hvw⟩ := hcl.sort_inv
  cases hR with
  | univ n hn =>
    cases levelRel_univ_iff.1 hn with
    | univ =>
      obtain ⟨Q, hQ, -⟩ := hvw.2 P
      exact ⟨v, Q, hv, .univ _ hQ⟩
    | prop =>
      obtain ⟨b, -, hb, -, -⟩ := hvw
      exact ⟨v, fun _ _ _ => True, hv, .prop _ b hb fun _ _ _ => trivial⟩
    | data _ _ hv => cases hv
    | codata _ _ hv => cases hv
  | prop _ _ hp => exact absurd ⟨_, _, hp⟩ not_isProp_sort

/-- ADE: [`convTermʳ`][ADE], in `Graded/Erasure/LogicalRelation/Conversion.agda`. -/
theorem RunsAs.conv {sig : Signature} {ι : Interpretation} {P : Program} {H : Heap}
    {t : Term 0 []} {a : Nat} {A B : Term 0 []} {κ : Universe 0} (hd : sig.Distinct)
    (hAB : EqTypeClause sig ι A B) (hBκ : ValidTerm₀ sig ι B (.sort κ)) :
    RunsAs sig ι P H t a A → RunsAs sig ι P H t a B := by
  obtain ⟨v, w, hA, hB, hs⟩ := hAB
  rintro ⟨v', hA', h⟩
  cases Computesι.det hd hA hA'
  rcases h with hp | ⟨Q, hQ, htQ⟩
  · exact ⟨w, hB, .inl (hs.isProp hd hp)⟩
  · obtain ⟨w', Q', hB', hQ'⟩ := hBκ.hasRun P
    cases Computesι.det hd hB hB'
    exact ⟨w, hB, .inr ⟨Q', hQ', hs.run hd hQ hQ' ▸ htQ⟩⟩

/-- Two equal terms of a type are related alike at run time.
The type is equal to itself, hence structurally, so that what follows one of its fields is so at
equal terms of this field.
RFC: `\mathsf{cong}_\circledR` -/
theorem RunsAs.congr {sig : Signature} {ι : Interpretation} {P : Program} {H : Heap}
    {t u : Term 0 []} {a : Nat} {A : Term 0 []} (hA : ValidType₀ sig ι A)
    (htu : ValidEqTerm₀ sig ι t u A) : RunsAs sig ι P H u a A → RunsAs sig ι P H t a A := by
  obtain ⟨hd, v, v', hv, hv', hs⟩ := hA
  cases Computesι.det hd hv hv'
  rintro ⟨w, hw, h⟩
  cases Computesι.det hd hv hw
  refine ⟨v, hv, ?_⟩
  obtain ⟨⟨-, w, R, hw, hR⟩, h₁, -⟩ := htu
  cases Computesι.det hd hv hw
  rcases hR.isProp_or hd with hp | hn
  · exact .inl hp
  · obtain ⟨Q, hQ, u', hu, hQu⟩ := h.resolve_left hn
    obtain ⟨w, t', w', R', hw, ht, hu', hR', htu⟩ :=
      h₁ fun ⟨w, hw, hp⟩ => hn (Computesι.det hd hv hw ▸ hp)
    cases Computesι.det hd hv hw
    cases Computesι.det hd hu hu'
    exact .inr ⟨Q, hQ, t', ht, (hs.run_iff hd hQ hQ (.inr ⟨R', hR', htu⟩) H a).2 hQu⟩

theorem RunsAs.congr_computes {sig : Signature} {ι : Interpretation} {P : Program} {H : Heap}
    {t t' : Term 0 []} {a : Nat} {A : Term 0 []}
    (h : ∀ w, Computesι sig ι t w ↔ Computesι sig ι t' w) :
    RunsAs sig ι P H t a A ↔ RunsAs sig ι P H t' a A := by
  simp only [RunsAs, RunRel.computed, h]

end Sic.Core
