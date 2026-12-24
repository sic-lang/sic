module

public import Sic.Core.Soundness.Corecursors.NestedMaps.Resumed
public import Sic.Core.Soundness.Recursors.Nested
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Nesting.Relation
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting

/-!
# Resumptions of Observations Equal Where No Destructor Has a Position

This module states that the equality of the destructors of a codata type relates the resumptions of
two observations when it relates them where the result of a destructor has a position, and when the
two observations are equal at each other destructor, whose result a resumption keeps.
The observations need not be equal at the other destructors: a resumption reads there only the
recursive results of the values observed, which are not terms of the results resumed.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation}

theorem NestRel.validType_plain (hd : sig.Distinct) {n : Nat} {s : Quality} {A : Term 0 []}
    {F : TermRel} (h : NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain A F) :
    ValidType₀ sig ι A := by
  cases h with
  | plain hA hF => exact hF.validType hd hA

/-- The observations `o₁` and `o₂` are equal at each destructor whose result has no position. -/
def ObservedEq (sig : Signature) (ι : Interpretation) {β : Type} (m : Name → Option β) {Γ : Scope}
    (ν : Nesting β Γ) {ns : List Name} (ds : Destructors 0 Γ ns) (θ : Subst 0 [] Γ)
    (o₁ o₂ : Observations) : Prop :=
  ∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
    (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
    (hpos : ds.Pos d p q ς Ξ Θ B ψ),
    B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)) = .plain → ∀ ts us : Args 0 [] ps,
    EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o₁ θ))) ts.toSubst us.toSubst →
    ValidType₀ sig ι (B.subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst)) →
    ValidEqTerm₀ sig ι ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst)
      (B.subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))

/-- Observations equal at the destructors whose results have no position are such observations, for
each other and for the first ones. -/
theorem NestDesRel.observed (hd : sig.Distinct) {n : Nat} {s : Quality}
    {mR : Name → Option NestLeaf} {Γ : Scope} {νR : Nesting NestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {G : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mR @νR ds @θ G →
    ∀ {β : Type} {R : β → NestLeaf} {m : Name → Option β} {ν : Nesting β Γ} {o₁ o₂ : Observations},
      (mR = fun D => (m D).map R) → (∀ (e : Scope.Entry) (x : Var Γ e), νR x = (ν x).map R) →
      ObservedEq sig ι m @ν ds @θ o₁ o₂ →
      Observed sig ι m @ν ds @θ o₁ o₁ ∧ Observed sig ι m @ν ds @θ o₁ o₂
  | .nil, _, _, _, _, _, _, _, _, _ =>
    ⟨fun _ _ _ _ _ _ _ _ _ hpos => (nomatch hpos), fun _ _ _ _ _ _ _ _ _ hpos => (nomatch hpos)⟩
  | .cons (SΘ := SΘ) (κ := κ₀) (d := d) (ps := ps) hB hΘ F hF hκ hBresp G hG hresp _, β, R, m, ν,
      o₁, o₂,
      hmR, hν, ho => by
    have hB' := Nest.map_eq_plain.1 ((Term.nest_map R m
      (Nesting.liftN_map R ps.length fun e x => (hν e x).symm) _).trans
        ((congrArg (fun m => Term.nest m _ _) hmR).symm.trans hB))
    have ihp := levelRel_isPer_lt (ι := ι) hd n
    have hSp := hΘ.isPer hd ihp (fun _ => .plain)
    have key : ∀ ts us : Args 0 [] ps, SΘ ts.terms us.terms → F ts.terms
      ((o₁ d ps).subst ts.toSubst)
          ((o₁ d ps).subst us.toSubst) ∧ F ts.terms ((o₁ d ps).subst ts.toSubst)
          ((o₂ d ps).subst us.toSubst) := fun ts us hts => by
      have htt := hSp.left hts
      have huu := hSp.right hts
      have h₁ := (NestRel.plain_validEqTerm_iff hd (hF ts htt) _ _).2
        (ho _ _ _ _ _ _ _ _ _ .here hB' ts us ((hΘ.eqSubst_iff_plain hd ts us).1 hts)
          ((hF ts htt).validType_plain hd))
      have h₂ := (NestRel.plain_validEqTerm_iff hd (hF us huu) _ _).2
        (ho _ _ _ _ _ _ _ _ _ .here hB' us us ((hΘ.eqSubst_iff_plain hd us us).1 huu)
          ((hF us huu).validType_plain hd))
      have hP := NestRel.isPer hd ihp .plain (hF ts htt)
      exact ⟨hP.trans h₁ (hP.symm ((hBresp _ _ hts _ _).2 h₂)), h₁⟩
    have ih := NestDesRel.observed hd (hG _ fun ts us hts => (key ts us hts).1) hmR
      (fun e x => (Nesting.lift_map R (fun e x => (hν e x).symm) e x).symm)
      (fun d p q ς ps' Ξ Θ B ψ hpos => ho d p q ς ps' Ξ Θ B ψ (.there hpos))
    refine ⟨fun d p q ς ps' Ξ Θ B ψ hpos => ?_, fun d p q ς ps' Ξ Θ B ψ hpos => ?_⟩
    · cases hpos with
      | here =>
        refine fun _ ts us hts => ?_
        have hts := (hΘ.eqSubst_iff_plain hd ts us).2 hts
        exact ⟨(NestRel.plain_validEqTerm_iff hd (hF ts (hSp.left hts)) _ _).1 (key ts us hts).1,
          fun hq => NestRel.computesToProp hq (hF ts (hSp.left hts))⟩
      | there hpos => exact ih.1 d p q ς ps' Ξ Θ B ψ hpos
    · cases hpos with
      | here =>
        refine fun _ ts us hts => ?_
        have hts := (hΘ.eqSubst_iff_plain hd ts us).2 hts
        exact ⟨(NestRel.plain_validEqTerm_iff hd (hF ts (hSp.left hts)) _ _).1 (key ts us hts).2,
          fun hq => NestRel.computesToProp hq (hF ts (hSp.left hts))⟩
      | there hpos => exact ih.2 d p q ς ps' Ξ Θ B ψ hpos
  | .nested (d := d) (ps := ps) hB hΘ F hF hκ hBresp G hG hκB, β, R, m, ν, o₁, o₂, hmR, hν, ho => by
    have ih := NestDesRel.observed hd (hG (o₁ d ps)) hmR
      (fun e x => (Nesting.lift_map R (fun e x => (hν e x).symm) e x).symm)
      (fun d p q ς ps' Ξ Θ B ψ hpos => ho d p q ς ps' Ξ Θ B ψ (.there hpos))
    have e : ∀ B : Term 0 (Γ.extend ps.length), B.nest mR (Nesting.liftN ps.length νR) =
        (B.nest m (Nesting.liftN ps.length ν)).map R := fun B =>
          (congrArg (fun m => Term.nest m _ B) hmR).trans
      (Term.nest_map R m (Nesting.liftN_map R ps.length fun e x => (hν e x).symm) B).symm
    refine ⟨fun d p q ς ps' Ξ Θ B ψ hpos => ?_, fun d p q ς ps' Ξ Θ B ψ hpos => ?_⟩
    · cases hpos with
      | here => exact fun h => absurd ((e _).trans (h ▸ rfl)) hB
      | there hpos => exact ih.1 d p q ς ps' Ξ Θ B ψ hpos
    · cases hpos with
      | here => exact fun h => absurd ((e _).trans (h ▸ rfl)) hB
      | there hpos => exact ih.2 d p q ς ps' Ξ Θ B ψ hpos
termination_by structural h => h

/-- The resumptions `u₁` and `u₂` of two observations are related by the equality `G` of the
destructors when the observations are equal at each destructor whose result has no position, and
when the equality of its result relates their results at each other destructor. -/
theorem NestDesRel.of_steps (hd : sig.Distinct) {n : Nat} {s : Quality}
    {mR : Name → Option NestLeaf} {Γ : Scope} {νR : Nesting NestLeaf Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {G : ObsRel} :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mR @νR ds @θ G →
    ∀ {β : Type} {q q₂ : β → Nest Name} {a₁ a₂ : ResumeAction β}
      {R : β → NestLeaf} {k k' : Prop} {e₁ e₂ : Bool} {m : Name → Option β} {ν : Nesting β Γ}
      {o₁ o₂ u₁ u₂ : Observations},
      (mR = fun D => (m D).map R) → (∀ (e : Scope.Entry) (x : Var Γ e), νR x = (ν x).map R) →
      ObservedEq sig ι m @ν ds @θ o₁ o₂ →
      DesSteps sig ι k e₁ q a₁ m @ν ds @θ o₁ o₁ u₁ →
      DesSteps sig ι k' e₂ q₂ a₂ m @ν ds @θ o₁ o₂ u₂ →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
        (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ),
        B.nest m (Nesting.liftN ps.length (hpos.nesting @ν)) ≠ .plain → ∀ ts us : Args 0 [] ps,
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst o₁ θ))) ts.toSubst
          us.toSubst → ∀ F, NestRel sig ι n (fun m _ => levelRel sig ι m) hpos.sort.quality
            ((B.nest m (Nesting.liftN ps.length (hpos.nesting @ν))).map R)
            (B.subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst)) F →
        F ((u₁ d ps).subst ts.toSubst) ((u₂ d ps).subst us.toSubst)) →
      G u₁ u₂
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .cons (SΘ := SΘ) (κ := κ₀) (d := d) (ps := ps) hB hΘ F hF hκ hBresp G hG hresp hκB, β, q, q₂,
      a₁, a₂, R,
      k, k', _, _, m, ν, o₁, o₂, u₁, u₂, hmR, hν, ho, h₁, h₂, hN => by
    have hB' := Nest.map_eq_plain.1 ((Term.nest_map R m
      (Nesting.liftN_map R ps.length fun e x => (hν e x).symm) _).trans
        ((congrArg (fun m => Term.nest m _ _) hmR).symm.trans hB))
    obtain ⟨hoo, ho₂⟩ := NestDesRel.observed hd (.cons hB hΘ F hF hκ hBresp G hG hresp hκB) hmR hν
      ho
    have hSp := hΘ.isPer hd (levelRel_isPer_lt hd n) (fun _ => .plain)
    have key : ∀ ts us : Args 0 [] ps, SΘ ts.terms us.terms → F ts.terms
      ((o₁ d ps).subst ts.toSubst)
          ((o₁ d ps).subst us.toSubst) ∧ F ts.terms ((o₁ d ps).subst ts.toSubst)
          ((u₁ d ps).subst us.toSubst) ∧ F ts.terms ((u₁ d ps).subst ts.toSubst)
          ((u₂ d ps).subst us.toSubst) := fun ts us hts => by
      have hts' := (hΘ.eqSubst_iff_plain hd ts us).1 hts
      have htt := hSp.left hts
      have htt' := (hΘ.eqSubst_iff_plain hd ts ts).1 htt
      have iff := NestRel.plain_validEqTerm_iff hd (hF ts htt)
      have hu := (hoo _ _ _ _ _ _ _ _ _ .here hB' ts us hts').1
      have ho := (ho₂ _ _ _ _ _ _ _ _ _ .here hB' ts us hts').1
      have hr₁ := (h₁ _ _ _ _ _ _ _ _ _ .here ts ts htt' (fun _ h => absurd hB' h) fun _ h => absurd
        hB' h).plain_inv hB'
      have hr₁' := (h₁ _ _ _ _ _ _ _ _ _ .here ts us hts' (fun _ h => absurd hB' h) fun _ h =>
        absurd hB' h).plain_inv hB'
      have hr₂ := (h₂ _ _ _ _ _ _ _ _ _ .here ts us hts' (fun _ h => absurd hB' h) fun _ h => absurd
        hB' h).plain_inv hB'
      exact ⟨(iff _ _).2 hu, (iff _ _).2 (hu.resumed_right hd hr₁'),
        (iff _ _).2 ((ho.resumed_right hd hr₂).symm.resumed_right hd hr₁).symm⟩
    have h₀ : AbstractionRel SΘ F (o₁ d ps) (o₁ d ps) := fun ts us hts => (key ts us hts).1
    have h₀' : AbstractionRel SΘ F (o₁ d ps) (u₁ d ps) := fun ts us hts => (key ts us hts).2.1
    have ih := NestDesRel.of_steps hd (hG _ h₀) hmR
      (fun e x => (Nesting.lift_map R (fun e x => (hν e x).symm) e x).symm)
      (fun d p q ς ps' Ξ Θ B ψ hpos => ho d p q ς ps' Ξ Θ B ψ (.there hpos))
      (fun d p q ς ps' Ξ Θ B ψ hpos => h₁ d p q ς ps' Ξ Θ B ψ (.there hpos))
      (fun d p q ς ps' Ξ Θ B ψ hpos => h₂ d p q ς ps' Ξ Θ B ψ (.there hpos))
      (fun d p q ς ps' Ξ Θ B ψ hpos => hN d p q ς ps' Ξ Θ B ψ (.there hpos))
    exact ⟨fun ts us hts => (key ts us hts).2.2, (hresp _ _ h₀' _ _).1 ih⟩
  | .nested (κ := κ₀) (d := d) (ps := ps) hB hΘ F hF hκ hBresp G hG hκB, β, q, q₂, a₁, a₂, R,
      k, k', _, _, m, ν, o₁, o₂, u₁, u₂, hmR, hν, ho, h₁, h₂, hN => by
    have ih := NestDesRel.of_steps hd (hG (o₁ d ps)) hmR
      (fun e x => (Nesting.lift_map R (fun e x => (hν e x).symm) e x).symm)
      (fun d p q ς ps' Ξ Θ B ψ hpos => ho d p q ς ps' Ξ Θ B ψ (.there hpos))
      (fun d p q ς ps' Ξ Θ B ψ hpos => h₁ d p q ς ps' Ξ Θ B ψ (.there hpos))
      (fun d p q ς ps' Ξ Θ B ψ hpos => h₂ d p q ς ps' Ξ Θ B ψ (.there hpos))
      (fun d p q ς ps' Ξ Θ B ψ hpos => hN d p q ς ps' Ξ Θ B ψ (.there hpos))
    have e : ∀ B : Term 0 (Γ.extend ps.length), B.nest mR (Nesting.liftN ps.length νR) =
        (B.nest m (Nesting.liftN ps.length ν)).map R := fun B =>
          (congrArg (fun m => Term.nest m _ B) hmR).trans
      (Term.nest_map R m (Nesting.liftN_map R ps.length fun e x => (hν e x).symm) B).symm
    refine ⟨fun ts us hts => ?_, ih⟩
    refine hN _ _ _ _ _ _ _ _ _ .here (fun h => hB ((e _).trans (h ▸ rfl))) ts us
      ((hΘ.eqSubst_iff_plain hd ts us).1 hts) _ ?_
    exact e _ ▸ hF ts ((hΘ.isPer hd (levelRel_isPer_lt hd n) (fun _ => .plain)).left hts)
termination_by structural h => h

end Sic.Core
