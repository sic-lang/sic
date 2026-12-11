module

public import Sic.Core.Meaning
import Sic.Core.Meaning.Equality.Properties
import Sic.Core.Meaning.Uniqueness

/-!
# Exactness of the Meaning

This module states the exactness of the meaning of annex 21 of RFC 36 for the proofs.

ADE have no propositions.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Exactness of the Proofs

Two closed terms are equal proofs of a proposition exactly when each of them is a proof of it, since
a meaningful signature has distinct names and no sort computes to a proposition, which tells the
propositions apart from the types. -/

/-- The distinctness of the names of a meaningful signature.
RFC: `\mathsf{distinct}_{\vDash\Sigma}` -/
theorem ValidSig.distinct {ι : Interpretation} {sig : Signature} (h : ValidSig ι sig) :
    sig.Distinct :=
  h.1

theorem Computes.sort_inv {sig : Signature} {κ : Universe 0} {v : Term 0 []} :
    Computes sig (.sort κ) v → v = .sort κ
  | ⟨.refl _, _⟩ => rfl
  | ⟨.step h _, _⟩ => nomatch h

theorem HasEq.prop_isProp {sig : Signature} {ι : Interpretation} {l : Level 0} {R : TermRel}
    {v w : Term 0 []} (hR : HasEq sig ι (.sort ⟨.prop, l⟩) R) (hvw : R v w) : IsProp sig ι v := by
  cases hR with
  | univ n h =>
    cases levelRel_univ_iff.1 h with
    | prop _ hk =>
      obtain ⟨b, _, hb, -⟩ := hvw
      exact ⟨_, b, hb⟩
    | data _ _ _ hv => cases hv
    | codata _ _ _ hv => cases hv
  | prop _ _ h _ =>
    cases levelRel_prop_iff.1 h with
    | data _ _ _ hv => cases hv
    | codata _ _ _ hv => cases hv

theorem not_isProp_sort {sig : Signature} {ι : Interpretation} {κ : Universe 0} :
    ¬ IsProp sig ι (.sort κ) := fun ⟨_, _, h⟩ => by
  cases levelRel_prop_iff.1 h with
  | data _ _ _ hv => cases hv
  | codata _ _ _ hv => cases hv

theorem not_computesToProp_sort {sig : Signature} {ι : Interpretation} {κ : Universe 0} :
    ¬ ComputesToProp sig ι (.sort κ) := fun ⟨_, hc, hp⟩ => by
  cases hc.sort_inv
  exact not_isProp_sort hp

theorem EqTermClause.sort_inv {sig : Signature} {ι : Interpretation} {t u : Term 0 []}
    {κ : Universe 0} (h : EqTermClause sig ι t u (.sort κ)) :
    ∃ w₁ w₂ R, Computesι sig ι t w₁ ∧ Computesι sig ι u w₂ ∧ HasEq sig ι (.sort κ) R ∧ R w₁ w₂ := by
  obtain ⟨_, w₁, w₂, R, hc, h₁, h₂, hR, hw⟩ := h.1 not_computesToProp_sort
  cases hc.sort_inv
  exact ⟨w₁, w₂, R, h₁, h₂, hR, hw⟩

/-- A type of a sort of propositions computes to a proposition. -/
theorem ValidEqTerm₀.computesToProp {sig : Signature} {ι : Interpretation} {A A' : Term 0 []}
    {κ : Universe 0} (h : ValidEqTerm₀ sig ι A A' (.sort κ)) (hκ : κ.quality = .prop) :
    ComputesToProp sig ι A := by
  obtain ⟨s, l⟩ := κ
  cases hκ
  obtain ⟨w₁, _, R, hw₁, -, hR, hw⟩ := h.2.sort_inv
  exact ⟨w₁, hw₁, hR.prop_isProp hw⟩

/-- `(exact_Ω)`: the exactness of the meaning for the proofs of a proposition.
RFC: `\mathsf{exact}_\Omega` -/
theorem exact_prop {sig : Signature} {ι : Interpretation} {A t u : Term 0 []} {l : Level 0}
    (hA : ValidTerm₀ sig ι A (.sort ⟨.prop, l⟩)) :
    ValidEqTerm₀ sig ι t u A ↔ ValidTerm₀ sig ι t A ∧ ValidTerm₀ sig ι u A := by
  obtain ⟨⟨hd, -⟩, hcl⟩ := hA
  obtain ⟨v, w, R, hv, -, hR, hvw⟩ := hcl.sort_inv
  have hvp := hR.prop_isProp hvw
  have hP : ComputesToProp sig ι A := ⟨v, hv, hvp⟩
  constructor
  · rintro ⟨hTA, -, hcl'⟩
    obtain ⟨A₁, R₁, hA₁, hR₁, htu⟩ := hcl' hP
    have hper := hR₁.isPer hd
    exact ⟨⟨hTA, fun h => absurd hP h, fun _ => ⟨A₁, R₁, hA₁, hR₁, hper.left htu⟩⟩,
      ⟨hTA, fun h => absurd hP h, fun _ => ⟨A₁, R₁, hA₁, hR₁, hper.right htu⟩⟩⟩
  · rintro ⟨⟨hTA, -, hclt⟩, -⟩
    refine ⟨hTA, fun h => absurd hP h, fun _ => ?_⟩
    obtain ⟨A₁, R₁, hA₁, hR₁, htt⟩ := hclt hP
    cases Computesι.det hd hA₁ hv
    obtain ⟨k, b, hb⟩ := hvp
    have hRb : ∀ t u, R₁ t u ↔ b := fun t u => hR₁.unique hd (.prop k b hb fun _ _ => .rfl) t u
    exact ⟨v, R₁, hA₁, hR₁, (hRb t u).2 ((hRb t t).1 htt)⟩

end Sic.Core
