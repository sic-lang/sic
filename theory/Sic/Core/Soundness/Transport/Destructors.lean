module

public import Sic.Core.Soundness.Signature
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.Projections.Rules
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.StructuralEquality
import Sic.Core.Soundness.Substitution
import Sic.Core.Soundness.Transport
import Sic.Core.Syntax.Signature

/-!
# Soundness of the Observations of the Casts

This module proves that the rule `(transp_d)` of annex 15 of RFC 36 keeps the meaning, and that the
meaning of an observation depends on the levels, the grades and the arguments of the instance that
it carries only through the quality of the sort that the block records for the result of its
destructor at this instance.
The cast of a term is equal to it, by `Sic/Core/Soundness/Transport.lean`, hence a term of the
second instance, which the destructor observes.
When the result of the destructor is in a universe, a closed observation of the cast steps to the
cast of the observation of the term, since the two instances, which are equal types, have the same
head; when it is a proposition, the exactness of the meaning for the proofs makes the two equal.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig sigT : Signature} {ι : Interpretation}

/-! ## Observations of a Cast -/

/-- `(transp_d)` keeps the meaning.
The Lean does not ask that the declaration records the same sorts for the arguments and for the
result at the two instances, since the truth of the equality of the instances implies it. -/
theorem ValidEqTermΓ.castObs (hent : sig.ValidEntries ι sigT) (hs : sig.Positions) {Γ : Scope}
    {ctx : Context 0 Γ} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 Γ decl.scope}
    {l : Level 0} {t u u' : Term 0 Γ} {d : Name} {p q ς : Grade} {ps' : List Parameter}
    {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (h : sigT.HasCodataType D decl T)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hadm : decl.constraint hI₁.inst)
    (hpos : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
    (has₁ : ValidInstanceArgsΓ sig ι ctx as₁ hI₁.params)
    (has₂ : ValidInstanceArgsΓ sig ι ctx as₂ hI₂.params)
    (hl₁ : Universe.LevelEquiv hI₁.sort ⟨.type, l⟩) (hl₂ : Universe.LevelEquiv hI₂.sort ⟨.type, l⟩)
    (ht : ValidTermΓ sig ι ctx t (.equality .type (.succ l) (.sort ⟨.type, l⟩)
      (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)))
    (hu : ValidTermΓ sig ι ctx u (.inst D qs ls₁ ps as₁))
    (hu' : u' = .cast ⟨.type, l⟩ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t u)
    {ts ts' : Args 0 Γ ps'} (hts : ValidArgsΓ sig ι ctx ts (hpos.argumentsAt D hI₂ as₂ u'))
    (hts' : ts' = ts.castArguments d (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t u
      (hpos.argumentsAt D hI₂ as₂ u') (hpos.argumentsAt D hI₁ as₁ u)
      (hpos.argumentSortsAt hI₁)) :
    ValidEqTermΓ sig ι ctx (.obs D qs ls₂ ps as₂ u' d ts.terms)
      (.cast (hpos.sortAt hI₁) ((hpos.resultAt D hI₁ as₁ u).instantiate ts')
        ((hpos.resultAt D hI₂ as₂ u').instantiate ts)
        (.proj (.result d) (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) t (.cons u ts.terms))
        (.obs D qs ls₁ ps as₁ u d ts'.terms))
      ((hpos.resultAt D hI₂ as₂ u').instantiate ts) := by
  have hT := ValidTermΓ.instances_eq hent h.hasDeclaredType hI₁ hI₂ hadm has₁ has₂ hl₁ hl₂ ht
  have hcast : ValidTermΓ sig ι ctx u' (.inst D qs ls₂ ps as₂) :=
    hu' ▸ (ValidEqTermΓ.cast hs hT hu t).trans (ValidEqTermΓ.cast hs hT hu t).symm
  have hobs := ValidEqTermΓ.obs hent h hI₂ hI₂ hadm hpos has₂ (fun _ => Level.equivalence.refl _)
    hcast hts
  obtain ⟨h', hv⟩ := hent.hasCodataType h
  have hctx := has₁.1
  have hd := hctx.distinct
  refine ⟨hobs.1, fun σ₁ σ₂ hσ => ?_⟩
  have hcl := hobs.2 σ₁ σ₂ hσ
  cases hκ : hpos.sort.quality with
  | prop =>
    refine hcl.prop_any hd ?_
    have hts := hts.2 σ₁ σ₁ (hσ.left hctx)
    rw [hpos.argumentsAt_subst] at hts
    show ComputesToProp sig ι (((hpos.resultAt D hI₂ as₂ u').instantiate ts).subst σ₁)
    rw [Term.instantiate_subst, hpos.resultAt_subst]
    exact (ValidEqTerm₀.obs hd h' hv hI₂ hadm hpos (has₂.2 σ₁ σ₁ (hσ.left hctx))
      (hcast.2 σ₁ σ₁ (hσ.left hctx)) hts).2.2 hκ
  | type =>
    have hh := (hT.2 σ₂ σ₂ (hσ.right hctx)).sameHead (Whnf.inst ..).computes
      (Whnf.inst ..).computes
    have hstep := Red.castObs (D' := D) (qs' := qs) (ls' := ls₂) (ps' := ps)
      (as' := as₂.subst σ₂) (e := t.subst σ₂) (.refl _) rfl h'.interpret hI₁ hI₂ rfl rfl
      (Term.SameHead.interpret_iff (ι := ι) |>.2 hh) hpos
      (hpos.resultSort (hd.destructors_nodup h')) hκ (ts.subst σ₂) (ts'.subst σ₂)
      (u'.subst σ₂) (congrArg (Term.subst σ₂) hu')
      (by
        rw [hts', Args.castArguments_subst, hpos.argumentsAt_subst, hpos.argumentsAt_subst]
        rfl)
    refine ((ValidEqTerm₀.red_iff hd ?_).1 hcl.symm).symm
    rw [Term.cast_subst, Term.instantiate_subst, Term.instantiate_subst, hpos.resultAt_subst,
      hpos.resultAt_subst]
    simp only [Term.subst, Terms.subst, ← Args.terms_subst]
    exact hstep

/-! ## Instances of the Observations

The steps of an observation of a corecursor and of a cast do not read the instance that the
observation carries, and the step below an observation reads its qualities and its grades alone, for
the quality of the sort that the block records for the result. -/

/-- An observation that computes to a canonical form computes to it at any instance of the observed
type at which the block records a sort of the same quality for the result. -/
theorem RedStar.obs_inst {sig' : Signature} (hd : sig'.Distinct) {k : Nat} {Γ Δ₁ Δ₂ : Scope}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig'.HasCodataType D decl T)
    {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level k)} {ps₁ ps₂ : List Grade}
    {as₁ : InstanceArgs k Γ Δ₁} {as₂ : InstanceArgs k Γ Δ₂}
    (hI₁ : Instance.AsMany decl.sorts decl.grades qs₁ ps₁)
    (hI₂ : Instance.AsMany decl.sorts decl.grades qs₂ ps₂) {d : Name}
    (hq : ((T.body hI₁.inst).resultSort d).map Universe.quality =
      ((T.body hI₂.inst).resultSort d).map Universe.quality)
    {t w : Term k Γ} {bs : Terms k Γ} (hw : Canonical sig' w) :
    RedStar sig' (.obs D qs₁ ls₁ ps₁ as₁ t d bs) w →
      RedStar sig' (.obs D qs₂ ls₂ ps₂ as₂ t d bs) w := by
  generalize hx : Term.obs D qs₁ ls₁ ps₁ as₁ t d bs = x
  intro hs
  induction hs generalizing t with
  | refl => subst hx; cases hw
  | step hr hs ih =>
    subst hx
    cases hr with
    | beta h hi hD hI hg hv hd hT hB hκ hr =>
      exact .step (.beta h hi hD hI hg hv hd hT hB hκ hr) hs
    | castObs hκ₀ hκ hT hI₁ hI₂ h₁ h₂ hh hd hB hκB ts ts' u' hu' hts' =>
      exact .step (.castObs hκ₀ hκ hT hI₁ hI₂ h₁ h₂ hh hd hB hκB ts ts' t hu' hts') hs
    | obs hr hT hqp hB hκ =>
      obtain ⟨rfl, ⟨⟩⟩ := hd.hasCodataType_unique h hT
      obtain ⟨κ₂, hB₂, hκ₂⟩ := Option.map_eq_some_iff.1
        (hq.symm.trans (congrArg (Option.map Universe.quality) hB))
      exact .step (.obs hr h hI₂ hB₂ (hκ₂.trans hκ)) (ih hw rfl)

/-- The meaning of an observation is the same at two instances of the same qualities, whatever their
levels, their grades and their arguments, when the block records sorts of the same quality for the
result of the destructor at both.
The grades may change this quality.

RFC: `\mathsf{obs}_{\mathsf{inst}}` -/
theorem ValidEqTerm₀.obs_inst {Δ₁ Δ₂ : Scope} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    {qs : List Quality} {ls₁ ls₂ : List (Level 0)} {ps₁ ps₂ : List Grade}
    {as₁ : InstanceArgs 0 [] Δ₁} {as₂ : InstanceArgs 0 [] Δ₂}
    (hI₁ : Instance.AsMany decl.sorts decl.grades qs ps₁)
    (hI₂ : Instance.AsMany decl.sorts decl.grades qs ps₂) {d : Name}
    (hq : ((T.body hI₁.inst).resultSort d).map Universe.quality =
      ((T.body hI₂.inst).resultSort d).map Universe.quality)
    {t u B : Term 0 []} {bs : Terms 0 []}
    (hu : ValidEqTerm₀ sig ι (.obs D qs ls₁ ps₁ as₁ t d bs) u B) :
    ValidEqTerm₀ sig ι (.obs D qs ls₂ ps₂ as₂ t d bs) u B := by
  have hd := hu.1.1
  refine ⟨hu.1, fun hn => ?_, fun hp => (hu.prop_any hd hp).2.2 hp⟩
  obtain ⟨v, w₁, w₂, R, hv, hw₁, hw₂, hR, hw⟩ := hu.2.1 hn
  have hc := (hR.canonical (fun hp => hn ⟨v, hv, hp⟩) hw).1
  exact ⟨v, w₁, w₂, R, hv, ⟨.obs_inst hd.interpret h.interpret hI₁ hI₂ hq hc hw₁.1, hw₁.2⟩, hw₂,
    hR, hw⟩

end Sic.Core
