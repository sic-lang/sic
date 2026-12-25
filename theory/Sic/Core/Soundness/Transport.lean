module

public import Sic.Core.Meaning
public import Sic.Core.Projections
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Recursors
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.Substitution

/-!
# Soundness of the Rules of the Transport

This module states that the rules `(transp)`, `(transp_≡)` and `(transp_same)` of annex 15 of RFC 36
keep the meaning of annex 21, as `Sic/Core/Soundness/Rules.lean` states it of the other rules.
A transport whose motive is in a universe, by the sort that it carries, reduces to its term,
whatever its proof, so that the meaning sees only the term.
A transport whose motive is a proposition takes no step, and the exactness of the meaning for the
proofs makes it equal to any proof of its motive, such as its term.
At two equal closed substitutions, the equality of the two terms of the transport is true, which
`(ty_∼)` makes their equality as terms of their type.
The motive then gives equal types at them, and the term, a term of the motive at the first, is one
of the motive at the second.
The cast of the projections is the transport along an equality of types whose motive is its bound
variable, and its closed form is stated alone, for the terms that the projections cast.

ADE transport by their eliminator [`J`][ADE], whose motive also binds the proof, and which computes
only on the reflexivity, in `Definition/LogicalRelation/Substitution/Introductions/Identity.agda`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

theorem ValidEqTerm₀.equality_eq {s : Quality} {l : Level 0} {A t₁ t₂ p p' : Term 0 []}
    (hE : ValidEqTerm₀ sig ι (.equality s l A t₁ t₂) (.equality s l A t₁ t₂) (.sort ⟨.prop, l⟩))
    (hp : ValidEqTerm₀ sig ι p p' (.equality s l A t₁ t₂)) : EqTermClause sig ι t₁ t₂ A := by
  have hd := hE.1.1
  obtain ⟨-, hcl⟩ := hE
  obtain ⟨v, w, R, hv, -, hR, hvw⟩ := hcl.sort_inv
  obtain ⟨n, b, hb⟩ := hR.prop_isProp hvw
  cases Computesι.det hd hv (Whnf.equality ..).computes
  exact (levelRel_prop_equality hd hb).1 (hp.prop_true hv hb)

theorem ValidTermΓ.equality_eq {Γ : Scope} {ctx : Context 0 Γ} {s : Quality} {l : Level 0}
    {A t₁ t₂ t : Term 0 Γ} (hA : ValidTermΓ sig ι ctx A (.sort ⟨s, l⟩))
    (ht₁ : ValidTermΓ sig ι ctx t₁ A) (ht₂ : ValidTermΓ sig ι ctx t₂ A)
    (ht : ValidTermΓ sig ι ctx t (.equality s l A t₁ t₂)) {σ : Subst 0 [] Γ}
    (hσ : EqSubst sig ι ctx σ σ) : ValidEqTerm₀ sig ι (t₁.subst σ) (t₂.subst σ) (A.subst σ) :=
  ⟨(ht₁.2 σ σ hσ).1, ValidEqTerm₀.equality_eq
    ((ValidEqTermΓ.equality hA ht₁ ht₂ (Level.equivalence.refl l)).2 σ σ hσ) (ht.2 σ σ hσ)⟩

/-- `(transp_≡)` keeps the meaning, and `(transp)` with it: two transports whose motive is in a
universe reduce to their terms, and two transports whose motive is a proposition are equal proofs of
it by the exactness of the meaning for the proofs.

ADE: [`J-congᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Identity.agda`.

ADE: [`Jᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Identity.agda`. -/
theorem ValidEqTermΓ.transp {Γ : Scope} {ctx : Context 0 Γ} {s : Quality} {l : Level 0}
    {κ : Universe 0} {A A' t₁ t₁' t₂ t₂' t t' u u' : Term 0 Γ} {C C' : Term 0 (.var :: Γ)}
    (hA : ValidEqTermΓ sig ι ctx A A' (.sort ⟨s, l⟩)) (ht₁ : ValidEqTermΓ sig ι ctx t₁ t₁' A)
    (ht₂ : ValidEqTermΓ sig ι ctx t₂ t₂' A) (hC : ValidEqTermΓ sig ι (ctx.var A) C C' (.sort κ))
    (ht : ValidEqTermΓ sig ι ctx t t' (.equality s l A t₁ t₂))
    (hu : ValidEqTermΓ sig ι ctx u u' (C.subst₀ (Subst₀.single t₁))) :
    ValidEqTermΓ sig ι ctx (.transp A t₁ t₂ C κ t u) (.transp A' t₁' t₂' C' κ t' u')
      (C.subst₀ (Subst₀.single t₂)) := by
  have hctx := hA.1.1
  have hd := hctx.distinct
  have hCv : ValidTermΓ sig ι (ctx.var A) C (.sort κ) := hC.trans hC.symm
  have ht₂v : ValidTermΓ sig ι ctx t₂ A := ht₂.trans ht₂.symm
  refine ⟨⟨hctx, fun σ₁ σ₂ hσ => ?_⟩, fun σ₁ σ₂ hσ => ?_⟩
  · rw [Term.subst_subst₀_of (Subst₀.Swaps.single _ _),
      Term.subst_subst₀_of (Subst₀.Swaps.single _ _)]
    exact hCv.motive hσ (ht₂v.2 σ₁ σ₂ hσ)
  have hσ₁ := hσ.left hctx
  have h₁₂ := ValidTermΓ.equality_eq (hA.trans hA.symm) (ht₁.trans ht₁.symm) ht₂v
    (ht.trans ht.symm) hσ₁
  have hu' := hu.2 σ₁ σ₂ hσ
  rw [Term.subst_subst₀_of (Subst₀.Swaps.single _ _)] at hu' ⊢
  have hu₂ := hu'.conv (hCv.motive hσ₁ h₁₂)
  cases hq : κ.quality
  case prop => exact hu₂.prop_any hd (hCv.motive_prop hq hσ₁ (ht₂v.2 σ₁ σ₁ hσ₁))
  refine (ValidEqTerm₀.red_iff hd (.transp hq)).2 ?_
  exact ((ValidEqTerm₀.red_iff hd (.transp hq)).2 hu₂.symm).symm

/-- `(transp_same)` keeps the meaning: a transport whose motive is in a universe reduces to its
term, and a transport whose motive is a proposition is a proof of it equal to its term by the
exactness of the meaning for the proofs. -/
theorem ValidEqTermΓ.transpSame {Γ : Scope} {ctx : Context 0 Γ} {κ : Universe 0}
    {A t₁ t₂ t u : Term 0 Γ} {C : Term 0 (.var :: Γ)}
    (hu : ValidTermΓ sig ι ctx u (C.subst₀ (Subst₀.single t₁)))
    (hCC : ValidEqTermΓ sig ι ctx (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂))
      (.sort κ)) :
    ValidEqTermΓ sig ι ctx (.transp A t₁ t₂ C κ t u) u (C.subst₀ (Subst₀.single t₂)) := by
  have hCT :
      ValidEqTypeΓ sig ι ctx (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂)) := by
    obtain ⟨q, l⟩ := κ
    cases q
    · exact hCC.univType
    · exact hCC.propType
  have hu₂ := hu.conv hCT
  have hd := hu.1.1.distinct
  refine ⟨hu₂.1, fun σ₁ σ₂ hσ => ?_⟩
  cases hq : κ.quality
  case prop => exact (hu₂.2 σ₁ σ₂ hσ).prop_any hd ((hCC.symm.2 σ₁ σ₂ hσ).computesToProp hq)
  exact (ValidEqTerm₀.red_iff hd (.transp hq)).2 (hu₂.2 σ₁ σ₂ hσ)

/-- A cast of a closed term is equal, in a closed type of the sort that the cast carries, to the
terms equal to this term in it, whatever the two types that the cast carries and its proof: it
reduces to its term in a universe, and is a proof like any other in a sort of propositions. -/
theorem ValidEqTerm₀.cast_left {κ : Universe 0} {C u₁ u₂ : Term 0 []}
    (hu : ValidEqTerm₀ sig ι u₁ u₂ C) (hC : ValidTerm₀ sig ι C (.sort κ)) (A B e : Term 0 []) :
    ValidEqTerm₀ sig ι (.cast κ A B e u₁) u₂ C := by
  cases hq : κ.quality
  case prop => exact hu.prop_any hC.1.1 (hC.computesToProp hq)
  exact (ValidEqTerm₀.red_iff hC.1.1 (.transp hq)).2 hu

/-- The cast of a closed term along the equality of two closed types is equal, in the second type,
to the terms equal to this term in the first.
The lemma asks nothing of the proof of the cast, which no step reads. -/
theorem ValidEqTerm₀.cast {κ : Universe 0} {A B u₁ u₂ : Term 0 []} (e : Term 0 [])
    (hT : ValidEqTerm₀ sig ι A B (.sort κ)) (hu : ValidEqTerm₀ sig ι u₁ u₂ A) :
    ValidEqTerm₀ sig ι (.cast κ A B e u₁) u₂ B := by
  have hAB : ValidEqType₀ sig ι A B := by
    obtain ⟨q, l⟩ := κ
    cases q
    · exact hT.univType
    · exact hT.propType
  exact (hu.conv hAB).cast_left (hT.symm.trans hT) A B e

end

end Sic.Core
