module

public import Sic.Core.Meaning
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Casts
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Recursors
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.Substitution

/-!
# Soundness of the Rules of the Transport

This module states that the rules `(transp)`, `(transp_≡)`, `(transp_same)` and `(transp_U)` of
annex 15 of RFC 36 keep the meaning of annex 21, as `Sic/Core/Soundness/Rules.lean` states it of the
other rules.
A transport whose motive is in a universe, by the sort that it carries, reduces to the cast of its
term between the two instances of its motive, which `Sic/Core/Soundness/Casts.lean` proves equal to
the term, whatever its proof.
A transport whose motive is a proposition takes no step, and the exactness of the meaning for the
proofs makes it equal to any proof of its motive, such as its term.
At two equal closed substitutions, the equality of the two terms of the transport is true, which
`(ty_∼)` makes their equality as terms of their type.
The motive then gives equal types at them, and the term, a term of the motive at the first, is one
of the motive at the second.
The casts read the positions of the signature, which its formation checks, so that these rules ask
for them.
The modules below `Sic/Core/Soundness/Transport/` state the rules of the casts between two
instances of a declared type.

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

/-- A closed transport whose motive is in a universe steps to a cast between the two instances of
its motive, unless it is one, so that it is equal in the second instance to the terms equal to its
term in the first; one whose motive is a proposition is a proof like any other. -/
theorem ValidEqTerm₀.transp (hp : sig.Positions) {κ : Universe 0} {A t₁ t₂ : Term 0 []}
    {C : Term 0 (.var :: [])} (t : Term 0 []) {u u' : Term 0 []}
    (hC : ValidEqTerm₀ sig ι (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂)) (.sort κ))
    (hu : ValidEqTerm₀ sig ι u u' (C.subst₀ (Subst₀.single t₁))) :
    ValidEqTerm₀ sig ι (.transp A t₁ t₂ C κ t u) u' (C.subst₀ (Subst₀.single t₂)) := by
  have hd := hC.1.1
  cases hκ : κ.quality with
  | prop => exact (hu.conv hC.sortType).prop_any hd (hC.symm.computesToProp hκ)
  | type =>
    by_cases hc : Term.IsCast A C κ
    · obtain ⟨⟨_, _⟩, rfl, ⟨rfl, hl⟩, rfl⟩ := hc
      exact (ValidEqTerm₀.cast hp t hC hu).levelEquiv
        (.transp _ (.sort _ (Level.equivalence.symm hl)) (.refl _) (.refl _) (.refl _)
          (Level.equivalence.refl _) (.refl _) (.refl _)) (.refl _) (.refl _)
    · exact (ValidEqTerm₀.red_iff hd (.transpU hκ hc)).2 (ValidEqTerm₀.cast hp _ hC hu)

/-- `(transp_≡)` keeps the meaning, and `(transp)` with it: two transports are equal to their terms,
as the casts of these terms between the two instances of the motive when it is in a universe, and by
the exactness of the meaning for the proofs when it is a proposition.

ADE: [`J-congᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Identity.agda`.

ADE: [`Jᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Identity.agda`. -/
theorem ValidEqTermΓ.transp (hp : sig.Positions) {Γ : Scope} {ctx : Context 0 Γ} {s : Quality}
    {l : Level 0} {κ : Universe 0} {A A' t₁ t₁' t₂ t₂' t t' u u' : Term 0 Γ}
    {C C' : Term 0 (.var :: Γ)}
    (hA : ValidEqTermΓ sig ι ctx A A' (.sort ⟨s, l⟩)) (ht₁ : ValidEqTermΓ sig ι ctx t₁ t₁' A)
    (ht₂ : ValidEqTermΓ sig ι ctx t₂ t₂' A) (hC : ValidEqTermΓ sig ι (ctx.var A) C C' (.sort κ))
    (ht : ValidEqTermΓ sig ι ctx t t' (.equality s l A t₁ t₂))
    (hu : ValidEqTermΓ sig ι ctx u u' (C.subst₀ (Subst₀.single t₁))) :
    ValidEqTermΓ sig ι ctx (.transp A t₁ t₂ C κ t u) (.transp A' t₁' t₂' C' κ t' u')
      (C.subst₀ (Subst₀.single t₂)) := by
  have hctx := hA.1.1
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
  have hC₁ := hC.motive_sort hσ (ht₁.2 σ₁ σ₂ hσ)
  have hC₂ := hC.motive_sort hσ (ht₂.2 σ₁ σ₂ hσ)
  have h := hCv.motive_sort hσ₁ h₁₂
  have hr := ValidEqTerm₀.transp hp (A := A'.subst σ₂) (t'.subst σ₂)
    (hC₁.symm.trans (h.trans hC₂)) ((hu'.symm.trans hu').conv hC₁.sortType)
  exact (ValidEqTerm₀.transp hp _ h hu').trans (hr.conv hC₂.symm.sortType).symm

/-- `(transp_same)` keeps the meaning: a transport is equal to its term, by the cast of this term
between the two instances of the motive or, when the motive is a proposition, by the exactness of
the meaning for the proofs. -/
theorem ValidEqTermΓ.transpSame (hp : sig.Positions) {Γ : Scope} {ctx : Context 0 Γ}
    {κ : Universe 0} {A t₁ t₂ t u : Term 0 Γ} {C : Term 0 (.var :: Γ)}
    (hu : ValidTermΓ sig ι ctx u (C.subst₀ (Subst₀.single t₁)))
    (hCC : ValidEqTermΓ sig ι ctx (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂))
      (.sort κ)) :
    ValidEqTermΓ sig ι ctx (.transp A t₁ t₂ C κ t u) u (C.subst₀ (Subst₀.single t₂)) := by
  have hT : ValidEqTypeΓ sig ι ctx (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂)) := by
    obtain ⟨q, l⟩ := κ
    cases q
    · exact hCC.univType
    · exact hCC.propType
  refine ⟨(hu.conv hT).1, fun σ₁ σ₂ hσ => ?_⟩
  have hC := hCC.2 σ₁ σ₁ (hσ.left hu.1.1)
  have hu := hu.2 σ₁ σ₂ hσ
  rw [Term.subst_subst₀_of (Subst₀.Swaps.single _ _)] at hu ⊢
  rw [Term.subst_subst₀_of (Subst₀.Swaps.single _ _),
    Term.subst_subst₀_of (Subst₀.Swaps.single _ _)] at hC
  exact ValidEqTerm₀.transp hp _ hC hu

/-- A cast between two equal types of a sort is equal to its term, whatever its proof. -/
theorem ValidEqTermΓ.cast (hp : sig.Positions) {Γ : Scope} {ctx : Context 0 Γ} {κ : Universe 0}
    {A B u : Term 0 Γ} (hT : ValidEqTermΓ sig ι ctx A B (.sort κ)) (hu : ValidTermΓ sig ι ctx u A)
    (e : Term 0 Γ) : ValidEqTermΓ sig ι ctx (.cast κ A B e u) u B :=
  ValidEqTermΓ.transpSame hp (A := .sort κ) (t₁ := A) (t₂ := B) (t := e) (C := .var₀ .zero) hu hT

/-- `(transp_U)` keeps the meaning: the two instances of the motive are equal types, by the truth of
the equality of the two terms, so that the transport and the cast are both equal to their term. -/
theorem ValidEqTermΓ.transpU (hp : sig.Positions) {Γ : Scope} {ctx : Context 0 Γ} {s : Quality}
    {l l' : Level 0} {A t₁ t₂ t u : Term 0 Γ} {C : Term 0 (.var :: Γ)}
    (hA : ValidTermΓ sig ι ctx A (.sort ⟨s, l⟩)) (ht₁ : ValidTermΓ sig ι ctx t₁ A)
    (ht₂ : ValidTermΓ sig ι ctx t₂ A) (hC : ValidTermΓ sig ι (ctx.var A) C (.sort ⟨.type, l'⟩))
    (ht : ValidTermΓ sig ι ctx t (.equality s l A t₁ t₂))
    (hu : ValidTermΓ sig ι ctx u (C.subst₀ (Subst₀.single t₁))) (e : Term 0 Γ) :
    ValidEqTermΓ sig ι ctx (.transp A t₁ t₂ C ⟨.type, l'⟩ t u)
      (.cast ⟨.type, l'⟩ (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂)) e u)
      (C.subst₀ (Subst₀.single t₂)) := by
  have hctx := hA.1.1
  have hCC : ValidEqTermΓ sig ι ctx (C.subst₀ (Subst₀.single t₁)) (C.subst₀ (Subst₀.single t₂))
      (.sort ⟨.type, l'⟩) := by
    refine ⟨⟨hctx, fun _ _ _ => ValidType₀.sort ι hctx.distinct _⟩, fun σ₁ σ₂ hσ => ?_⟩
    rw [Term.subst_subst₀_of (Subst₀.Swaps.single _ _),
      Term.subst_subst₀_of (Subst₀.Swaps.single _ _)]
    exact hC.motive_sort hσ
      ((ValidTermΓ.equality_eq hA ht₁ ht₂ ht (hσ.left hctx)).trans (ht₂.2 σ₁ σ₂ hσ))
  exact (ValidEqTermΓ.transpSame hp hu hCC).trans (ValidEqTermΓ.cast hp hCC hu e).symm

end

end Sic.Core
