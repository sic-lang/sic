module

public import Sic.Core.Meaning.Equality.Properties
public import Sic.Core.Soundness.Signature
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Soundness of the Rules of the Corecursors

This module states that the rules `(d)`, `(d_≡)`, `(corec)`, `(corec_≡)`, `(β)` and `(η_d)` of annex
15 of RFC 36 keep the meaning of annex 21, as `Sic/Core/Soundness/Rules.lean` states it of the other
rules, from the meaning of the codata types.
The equality of the corecursors is proved by coinduction.
A recursive destructor resumes its position, a constructor of the type of positions of the prelude,
which the recursors on its constructor and on the pairs of a packing eliminate, as
`Sic/Core/Soundness/Recursors.lean` reduces them, in a block of a universe; in a block of
propositions, the recursors take no step, and the position that the branch computes to gives the
new state or the proof of the result.

ADE prove the validity of the rules of their eliminators in
`Definition/LogicalRelation/Substitution/Introductions/`, one module for each type.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Observations

An observation of two equal closed terms of an instance of a codata type of a meaningful
declaration, by a destructor whose result the block records in a universe, computes, by the
reduction of their terms, then by `(β_⟶)`, as the observations of the corecursors that both
compute to, which the equality of the instance relates, whatever the instance that an observation
carries.
An observation by a destructor whose result the block records as a proposition takes no step, and
the equality of the destructors reads its result in a sort of the recorded quality, a proposition,
whose truth holds of any term.
The destructors before the one observed are, in its telescope and its result, the observations of
the term, which compute as those of its corecursor, so that the equality of the destructors relates
them, from the first destructor to the observed one.
On a proposition, whose proofs need not compute, the truth of the instance gives abstractions that
its destructors relate, and every result is a proposition, whose truth holds of any term, so that
the observations of the proofs need not compute.
The results of the destructors are types at every pair of equal substitutions of their context,
which the destructors of a meaningful declaration give, so that the type of an observation is a
type. -/

/-- An observation by a destructor whose result the block records in a universe reduces the term
that it observes, step by step. -/
theorem RedStar.obs {sig' : Signature} {k : Nat} {Γ Δ : Scope} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {d : Name} {bs : Terms k Γ}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    {κ_B : Universe decl.levels} (hT : sig'.HasCodataType D decl T)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hB : (T.body hqp.inst).resultSort d = some κ_B) (hκ : κ_B.quality = .type)
    {t t' : Term k Γ} (h : RedStar sig' t t') :
    RedStar sig' (.obs D qs ls ps as t d bs) (.obs D qs ls ps as t' d bs) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.obs h hT hqp hB hκ) ih

theorem Computesι.obs_corec_iff {Δ₁ Δ₂ Δ : Scope} {D₁ D₂ D : Name} {qs₁ qs₂ qs : List Quality}
    {ls₁ ls₂ ls : List (Level 0)} {ps₁ ps₂ ps : List Grade} {as₁ : InstanceArgs 0 [] Δ₁}
    {as₂ : InstanceArgs 0 [] Δ₂} {as : InstanceArgs 0 [] Δ} {r : Grade} {ss : Terms 0 []}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {d : Name} {bs : Terms 0 []} {v : Term 0 []} :
    Computesι sig ι (.obs D₁ qs₁ ls₁ ps₁ as₁ (.corec r D qs ls ps as ss Ss gs) d bs) v →
      Computesι sig ι (.obs D₂ qs₂ ls₂ ps₂ as₂ (.corec r D qs ls ps as ss Ss gs) d bs) v := by
  rintro ⟨hs, hv⟩
  cases hs with
  | refl => cases hv with | ne hn => cases hn with | obs hn => cases hn
  | step h hs =>
    cases h with
    | beta h hi hD hqp hl hg hv' hB hκ => exact ⟨.step (.beta h hi hD hqp hl hg hv' hB hκ) hs, hv⟩
    | obs h => exact nomatch h

/-- The observations `f` compute as the observations `o` by each destructor of `d̄` whose result
it records in a universe, unless the quality `s` is that of the propositions, whose proofs need not
compute: an observation by a destructor whose result it records as a proposition takes no step. -/
def ObsEquiv (sig : Signature) (ι : Interpretation) (s : Quality) {k : Nat} {Γ : Scope}
    {ns : List Name} (ds : Destructors k Γ ns) (f o : Observations) : Prop :=
  s = .prop ∨ ∀ {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope}
    {Θ : Telescope k Ξ ps} {B : Term k (Ξ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    (hpos : ds.Pos d p q ς Ξ Θ B ψ), hpos.sort.quality = .type →
    ∀ (τ : Subst 0 [] (Scope.extend [] ps.length)) v,
      Computesι sig ι ((f d ps).subst τ) v ↔ Computesι sig ι ((o d ps).subst τ) v

theorem ObsEquiv.tail {s : Quality} {k : Nat} {Γ : Scope} {d : Name} {ns : List Name}
    {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Γ ps} {B : Term k (Γ.extend ps.length)}
    {κ : Universe k} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors k (.secondOrder ps ψ :: Γ) ns} {f o : Observations}
    (h : ObsEquiv sig ι s (.cons (d := d) p q ς Θ B κ ψ ds) f o) : ObsEquiv sig ι s ds f o :=
  h.imp_right fun h _ _ _ _ _ _ _ _ _ hpos hq => h (.there hpos) hq

/-- The observations compute alike by the first destructor, when its result is not a proposition,
or when the quality `s` is not that of the propositions and its result is a recursive one, which
the destructor records in the sort of its block. -/
theorem ObsEquiv.head {s : Quality} {k : Nat} {Γ : Scope} {d : Name} {ns : List Name}
    {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Γ ps} {B : Term k (Γ.extend ps.length)}
    {κ : Universe k} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors k (.secondOrder ps ψ :: Γ) ns} {f o : Observations}
    (h : ObsEquiv sig ι s (.cons (d := d) p q ς Θ B κ ψ ds) f o) {s' : Quality}
    (hs : s = .prop → s' = .prop) (hκ : s' = .prop ∨ κ.quality = .type) :
    s' = .prop ∨
      ∀ τ w, Computesι sig ι ((f d ps).subst τ) w ↔ Computesι sig ι ((o d ps).subst τ) w :=
  match h, hκ with
  | .inl h, _ => .inl (hs h)
  | _, .inl h => .inl h
  | .inr h, .inr hq => .inr (h .here hq)

theorem FieldRel.congr_computes {n : Nat} {s : Quality} {v : Term 0 []} {F : TermRel}
    (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F) {a a' b b' : Term 0 []}
    (h : s = .prop ∨ ((∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w) ∧
      ∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w)) : F a b ↔ F a' b' := by
  cases hF with
  | univ hs _ | univBelow hs _ _ _ =>
    rcases h with h | ⟨ha, hb⟩
    · exact absurd (hs.symm.trans h) (by decide)
    · simp only [TermRel.computed, ha, hb]
  | prop _ | propBelow _ _ _ => exact .rfl

theorem FieldRel.isProp {n : Nat} {s : Quality} {v : Term 0 []} {F : TermRel} (hs : s = .prop) :
    FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F → IsProp sig ι v
  | .univ h _ | .univBelow h _ _ _ => nomatch hs.symm.trans h
  | .prop h => ⟨n, _, levelRel_prop_iff.2 h⟩
  | .propBelow m _ h => ⟨m, _, h⟩

theorem AbstractionRel.congr_computes {n : Nat} {s : Quality} {ps : List Parameter}
    {SΘ : FieldsRel} {F : Terms 0 [] → TermRel} (hSp : IsPer SΘ)
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      ∃ v, FieldRel sig ι n (fun m _ => levelRel sig ι m) s v (F ts.terms))
    {f₁ f₂ g₁ g₂ : Term 0 (Scope.extend [] ps.length)}
    (h : s = .prop ∨ ((∀ τ w, Computesι sig ι (f₁.subst τ) w ↔ Computesι sig ι (g₁.subst τ) w) ∧
      ∀ τ w, Computesι sig ι (f₂.subst τ) w ↔ Computesι sig ι (g₂.subst τ) w)) :
    AbstractionRel SΘ F f₁ f₂ ↔ AbstractionRel SΘ F g₁ g₂ := by
  have key : ∀ ts us : Args 0 [] ps, SΘ ts.terms us.terms →
      (F ts.terms (f₁.subst ts.toSubst) (f₂.subst us.toSubst) ↔
        F ts.terms (g₁.subst ts.toSubst) (g₂.subst us.toSubst)) := fun ts us hts => by
    obtain ⟨v, hv⟩ := hF ts (hSp.left hts)
    exact hv.congr_computes (h.imp_right fun ⟨h₁, h₂⟩ => ⟨h₁ _, h₂ _⟩)
  exact ⟨fun h' ts us hts => (key ts us hts).1 (h' ts us hts),
    fun h' ts us hts => (key ts us hts).2 (h' ts us hts)⟩

theorem DesRel.head (hd : sig.Distinct) {n : Nat} {s : Quality} {rs : Nat → Option TermRel}
    {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {κ_B : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s rs (.cons (d := d) p q ς Θ B κ_B ψ ds) @θ S)
    (hr : rs 0 = none) {o₁ o₂ f₁ f₂ : Observations} (hS : S o₁ o₂)
    (hf₁ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ B κ_B ψ ds) f₁ o₁)
    (hf₂ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ B κ_B ψ ds) f₂ o₂) :
    (∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ)) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)
        (B.subst (Subst.append θ ts.toSubst))) ∧
    ∃ S', DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => rs (i + 1)) ds
      (Subst.snoc (e := .secondOrder ps ψ) θ (f₁ d ps)) S' ∧ S' o₁ o₂ := by
  cases h with
  | recursive hrs => rw [hr] at hrs; cases hrs
  | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hΘ F hB hF hκ hBresp G hG hresp =>
    obtain ⟨hA, hGo⟩ := hS
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hFv : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
        ∃ v, FieldRel sig ι n (fun m _ => levelRel sig ι m) κ_B.quality v (F ts.terms) :=
      fun ts hts =>
        have ⟨v, hv⟩ := hB ts hts
        ⟨v, hF ts hts v hv⟩
    have hEp := AbstractionRel.isPer hSp (fun ts hts =>
      have ⟨_, hv⟩ := hFv ts hts
      FieldRel.isPer hd ih hv) hBresp
    have hc : ∀ {f o : Observations},
        ObsEquiv sig ι s (.cons (d := d) p q ς Θ B κ_B ψ ds) f o → κ_B.quality = .prop ∨
          ∀ τ w, Computesι sig ι ((f d ps).subst τ) w ↔ Computesι sig ι ((o d ps).subst τ) w :=
      fun hf => hf.head hκ (by cases κ_B.quality <;> simp)
    have hA' : AbstractionRel SΘ F (f₁ d ps) (f₂ d ps) :=
      (AbstractionRel.congr_computes hSp hFv (by
        rcases hc hf₁ with h₁ | h₁
        · exact .inl h₁
        rcases hc hf₂ with h₂ | h₂
        · exact .inl h₂
        exact .inr ⟨h₁, h₂⟩)).2 hA
    have ho₁ : AbstractionRel SΘ F (o₁ d ps) (o₁ d ps) := hEp.left hA
    have hfo : AbstractionRel SΘ F (f₁ d ps) (o₁ d ps) :=
      (AbstractionRel.congr_computes hSp hFv (by
        rcases hc hf₁ with h₁ | h₁
        · exact .inl h₁
        exact .inr ⟨h₁, fun _ _ => .rfl⟩)).2 ho₁
    refine ⟨fun ts us hτ => ?_, G (f₁ d ps), hG _ (hEp.left hfo),
      (hresp _ _ hfo o₁ o₂).2 hGo⟩
    have hts := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hτ
    have htt := hSp.left hts
    obtain ⟨v, hv⟩ := hB ts htt
    exact (hF ts htt v hv).validEqTerm hd hv (hA' ts us hts)

theorem DesRel.headRec (hd : sig.Distinct) {n : Nat} {s : Quality} {rs : Nat → Option TermRel}
    {Γ : Scope} {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade}
    {Θ : Telescope 0 Γ ps} {B : Term 0 (Γ.extend ps.length)} {κ_B : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ : Subst 0 [] Γ} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s rs (.cons (d := d) p q ς Θ B κ_B ψ ds) @θ S)
    {R : TermRel} (hr : rs 0 = some R) {v : Term 0 []}
    (hR : FieldRel sig ι n (fun m _ => levelRel sig ι m) s v R)
    (hκ : s = .prop ∨ κ_B.quality = .type) {o₁ o₂ f₁ f₂ : Observations} (hS : S o₁ o₂)
    (hf₁ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ B κ_B ψ ds) f₁ o₁)
    (hf₂ : ObsEquiv sig ι s (.cons (d := d) p q ς Θ B κ_B ψ ds) f₂ o₂) :
    (∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst θ)) ts.toSubst us.toSubst →
      R ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)) ∧
    ∀ f, ∃ S', DesRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => rs (i + 1)) ds
      (Subst.snoc (e := .secondOrder ps ψ) θ f) S' ∧ S' o₁ o₂ := by
  cases h with
  | cons _ _ _ _ _ _ _ _ _ hrs => rw [hr] at hrs; cases hrs
  | @recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ R' hrs hΘ G hG =>
    rw [hr] at hrs
    cases hrs
    obtain ⟨hA, hGo⟩ := hS
    have hSp := TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hΘ
    have hc : ∀ {f o : Observations},
        ObsEquiv sig ι s (.cons (d := d) p q ς Θ B κ_B ψ ds) f o → s = .prop ∨
          ∀ τ w, Computesι sig ι ((f d ps).subst τ) w ↔ Computesι sig ι ((o d ps).subst τ) w :=
      fun hf => hf.head id hκ
    refine ⟨fun ts us hτ => ?_, fun f => ⟨G, hG f, hGo⟩⟩
    have hts := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hτ
    refine (hR.congr_computes ?_).1 (hA ts us hts)
    rcases hc hf₁ with h₁ | h₁
    · exact .inl h₁
    rcases hc hf₂ with h₂ | h₂
    · exact .inl h₂
    exact .inr ⟨fun w => (h₁ _ w).symm, fun w => (h₂ _ w).symm⟩

theorem Destructors.Pos.sound (hd : sig.Distinct) {κ : Universe 0} {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {inst : Name → Term 0 Γ} → {rs : Nat → Option Name} → {nested : Nat → Bool} →
      {θ₁ θ₂ : Subst 0 [] Γ} →
      ValidEqDestructors₀ sig ι κ inst rs nested ds θ₁ θ₂ → {rsR : Nat → Option TermRel} →
      (∀ i, rs i = none → rsR i = none) →
      (∀ i D, rs i = some D → ∃ R v, rsR i = some R ∧ Computesι sig ι ((inst D).subst θ₁) v ∧
        FieldRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality v R) →
      (∀ i D, rs i = some D → ∃ κ₁, κ₁.quality = κ.quality ∧
        ValidEqTerm₀ sig ι ((inst D).subst θ₁) ((inst D).subst θ₂) (.sort κ₁)) →
      {S : ObsRel} →
      DesRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality rsR ds @θ₁ S →
      {o₁ o₂ f₁ f₂ : Observations} → S o₁ o₂ → ObsEquiv sig ι κ.quality ds f₁ o₁ →
      ObsEquiv sig ι κ.quality ds f₂ o₂ →
      (∃ κ₁, κ₁.quality = hpos.sort.quality ∧ ∀ ts us : Args 0 [] ps,
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁))) ts.toSubst
          us.toSubst →
        ValidEqTerm₀ sig ι (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
          (B.subst (Subst.append (hpos.obsSubst f₂ θ₂) us.toSubst)) (.sort κ₁)) ∧
      ∀ ts us : Args 0 [] ps,
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁))) ts.toSubst
          us.toSubst →
        ValidEqTerm₀ sig ι ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)
          (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
  | _, _, _, _, _, B, _, .here, inst, rs, _, θ₁, θ₂, hv, rsR, hN, hR, hI, _, hS, _, _, _, _, ho,
      hf₁, hf₂ => by
    replace hv := hv.cons_inv
    obtain ⟨-, hv⟩ := hv
    split at hv
    · rename_i hr
      obtain ⟨⟨-, hB⟩, -⟩ := hv
      exact ⟨⟨_, rfl, fun ts us hτ => hB _ _ hτ⟩, (DesRel.head hd hS (hN 0 hr) ho hf₁ hf₂).1⟩
    · rename_i D hr
      obtain ⟨rfl, hκ, -⟩ := hv
      obtain ⟨R, v, hR0, hcv, hFv⟩ := hR 0 D hr
      obtain ⟨κ₁, hq₁, hI0⟩ := hI 0 D hr
      have hhead := (DesRel.headRec hd hS hR0 hFv
        (by rw [hκ]; cases Universe.quality _ <;> simp) ho hf₁ hf₂).1
      refine ⟨⟨κ₁, hq₁.trans (congrArg Universe.quality hκ).symm, fun ts us _ => ?_⟩,
        fun ts us hτ => ?_⟩
      · rw [Term.subst_append_rename_weakenN, Term.subst_append_rename_weakenN]
        exact hI0
      · rw [Term.subst_append_rename_weakenN]
        exact hFv.validEqTerm hd hcv (hhead ts us hτ)
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') (Θ' := Θ') (B' := B') (ψ' := ψ') h, inst,
      rs, _, θ₁, θ₂, hv, rsR, hN, hR, hI, _, hS, _, _, f₁, f₂, ho, hf₁, hf₂ => by
    replace hv := hv.cons_inv
    obtain ⟨-, hv⟩ := hv
    have hsw : ∀ (θ : Subst 0 [] _) (f : Term 0 (Scope.extend [] ps'.length)) D,
        ((inst D).rename Ren.weaken).subst (Subst.snoc (e := .secondOrder ps' ψ') θ f) =
          (inst D).subst θ := fun θ f D => Term.subst_rename_of (fun _ => rfl) _
    have hN' : ∀ i, rs (i + 1) = none → rsR (i + 1) = none := fun i => hN (i + 1)
    have hR' : ∀ (f : Term 0 (Scope.extend [] ps'.length)) i D, rs (i + 1) = some D → ∃ R v,
        rsR (i + 1) = some R ∧ Computesι sig ι
          (((inst D).rename Ren.weaken).subst (Subst.snoc (e := .secondOrder ps' ψ') θ₁ f)) v ∧
        FieldRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality v R :=
      fun f i D hi => by rw [hsw]; exact hR (i + 1) D hi
    have hI' : ∀ (f₁ f₂ : Term 0 (Scope.extend [] ps'.length)) i D, rs (i + 1) = some D → ∃ κ₁,
        κ₁.quality = κ.quality ∧ ValidEqTerm₀ sig ι
          (((inst D).rename Ren.weaken).subst (Subst.snoc (e := .secondOrder ps' ψ') θ₁ f₁))
          (((inst D).rename Ren.weaken).subst (Subst.snoc (e := .secondOrder ps' ψ') θ₂ f₂))
          (.sort κ₁) :=
      fun f₁ f₂ i D hi => by rw [hsw, hsw]; exact hI (i + 1) D hi
    split at hv
    · rename_i hr
      obtain ⟨-, hds⟩ := hv
      obtain ⟨hhead, S', hS', ho'⟩ := DesRel.head hd hS (hN 0 hr) ho hf₁ hf₂
      have hcond : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ'.subst θ₁)) τ₁ τ₂ →
          ValidEqTerm₀ sig ι ((f₁ d' ps').subst τ₁) ((f₂ d' ps').subst τ₂)
            (B'.subst (Subst.append θ₁ τ₁)) := fun τ₁ τ₂ hτ => by
        obtain ⟨ts, rfl⟩ := Subst.exists_args ps' @τ₁
        obtain ⟨us, rfl⟩ := Subst.exists_args ps' @τ₂
        exact hhead ts us hτ
      exact h.sound hd (hds _ _ hcond) hN' (hR' _) (hI' _ _) hS' ho' hf₁.tail hf₂.tail
    · rename_i D hr
      obtain ⟨-, hκ, hds⟩ := hv
      obtain ⟨R, v, hR0, -, hFv⟩ := hR 0 D hr
      obtain ⟨-, hrest⟩ :=
        DesRel.headRec hd hS hR0 hFv (by rw [hκ]; cases Universe.quality _ <;> simp) ho hf₁ hf₂
      obtain ⟨S', hS', ho'⟩ := hrest (f₁ d' ps')
      exact h.sound hd (hds (f₁ d' ps') (f₂ d' ps')) hN' (hR' _) (hI' _ _) hS' ho' hf₁.tail
        hf₂.tail

theorem HasEq.instCodata_inv (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    {as : InstanceArgs 0 [] decl.scope} {R : TermRel} (hR : HasEq sig ι (.inst D qs ls ps as) R) :
    ((decl.sort hqp.inst).quality = .type ∧
      ∃ S : (Name → TermRel) → CodataType decl.sorts decl.grades decl.levels decl.scope → ObsRel,
        (∀ X, ∀ T' ∈ decl.codataTypes,
          DesRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
            (fun m _ => levelRel sig ι m) .type
            (fun i => ((T'.body hqp.inst).recursionAt decl.names i).map
              fun D' => (X D').computed sig ι)
            ((T'.body hqp.inst).substLevels (ls.getFin hl)) as.toSubst (S X T')) ∧
        R = CodataType.blockRel decl.codataTypes S D) ∨
    ((decl.sort hqp.inst).quality = .prop ∧
      ∃ S : (Name → Prop) → CodataType decl.sorts decl.grades decl.levels decl.scope → ObsRel,
        (∀ B, ∀ T' ∈ decl.codataTypes,
          DesRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
            (fun m _ => levelRel sig ι m) .prop
            (fun i => ((T'.body hqp.inst).recursionAt decl.names i).map
              fun D' => fun _ _ => B D')
            ((T'.body hqp.inst).substLevels (ls.getFin hl)) as.toSubst (S B T')) ∧
        ∀ t u, R t u ↔ CodataType.blockTruth decl.codataTypes S D) := by
  cases hR with
  | univ n hU =>
    have hU' := levelRel_univ_iff.1 hU
    cases hU' with
    | data h' _ _ hv => exact (hd.inst_data_codata h' h hv.symm).elim
    | codata h' _ _ hv hs hn S hS =>
      have hD := congrArg (fun t : Term 0 [] => match t with | .inst D .. => D | _ => "") hv
      dsimp only at hD
      obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h (hD ▸ h')
      cases hT
      cases hv
      subst hn
      exact .inl ⟨hs, S, fun X T' hT' => hs ▸ hS X T' hT', rfl⟩
  | prop n b hP hRb =>
    have hP' := levelRel_prop_iff.1 hP
    cases hP' with
    | data h' _ _ hv => exact (hd.inst_data_codata h' h hv.symm).elim
    | codata h' _ _ hv hs hn S hS =>
      have hD := congrArg (fun t : Term 0 [] => match t with | .inst D .. => D | _ => "") hv
      dsimp only at hD
      obtain ⟨rfl, hT⟩ := hd.hasCodataType_unique h (hD ▸ h')
      cases hT
      cases hv
      subst hn
      exact .inr ⟨hs, S, fun B T' hT' => hs ▸ hS B T' hT', hRb⟩

theorem Term.observation_subst_args {Δ : Scope} (D : Name) (qs : List Quality)
    (ls : List (Level 0)) (ps : List Grade) (as : InstanceArgs 0 [] Δ) (t : Term 0 []) (d : Name)
    {ps' : List Parameter} (ts : Args 0 [] ps') :
    (t.observation D qs ls ps as d ps').subst ts.toSubst = .obs D qs ls ps as t d ts.terms := by
  rw [← Term.instantiate_eq_subst, Term.observation_instantiate]

/-- The observations of a term that computes to a corecursor compute as those of the corecursor by
each destructor whose result the block of the type of the observation records in a universe, at the
instance that the observation carries, since the observation then reduces the term. -/
theorem ObsEquiv.of_computes (hd : sig.Distinct) {s : Quality} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : sig.HasCodataType D decl T)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (L : Fin decl.levels → Level 0) {Δ : Scope} {D' : Name} {ls : List (Level 0)}
    {as : InstanceArgs 0 [] Δ} {t w : Term 0 []} {o : Observations} (ht : Computesι sig ι t w)
    (hw : w.CorecObservations D' o) :
    ObsEquiv sig ι s ((T.body hqp.inst).substLevels L) (t.observation D qs ls ps as) o := by
  obtain ⟨r, qs', ls', ps', Δ', as', ss, Ss, gs, rfl, rfl⟩ := hw
  refine .inr fun {d} _ _ _ {xs} _ _ _ _ hpos hq τ v => ?_
  have hB := (hpos.resultSort (hd.destructors_nodup hT)).symm.trans
    (Destructors.resultSort_substLevels L (T.body hqp.inst) d)
  obtain ⟨κ_B, hB, hκ⟩ := Option.map_eq_some_iff.1 hB.symm
  obtain ⟨ts, rfl⟩ := Subst.exists_args xs @τ
  rw [Term.observation_subst_args, Term.observation_subst_args,
    Computesι.redStar_iff hd
      (RedStar.obs hT.interpret hqp hB ((congrArg Universe.quality hκ).trans hq) ht.1)]
  exact ⟨Computesι.obs_corec_iff, Computesι.obs_corec_iff⟩

/-- The closed case of `(d_≡)`, with the result type of the destructor, which computes to a
proposition when the destructor records a sort of propositions. -/
theorem ValidEqTerm₀.obs (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
    {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
    (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
    {a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      a₁.toSubst a₂.toSubst)
    {t₁ t₂ : Term 0 []} (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps a₁))
    {bs₁ bs₂ : Args 0 [] ps'}
    (hbs : EqSubst sig ι (Context.empty.append ((Θ.substLevels (ls.getFin hl)).subst
      (hpos.obsSubstOf D qs ls ps a₁ t₁))) bs₁.toSubst bs₂.toSubst) :
    ValidEqTerm₀ sig ι (.obs D qs ls ps a₁ t₁ d bs₁.terms) (.obs D qs ls ps a₂ t₂ d bs₂.terms)
        (((B.substLevels (ls.getFin hl)).subst
          (Subst.liftN _ (hpos.obsSubstOf D qs ls ps a₁ t₁))).instantiate
            bs₁) ∧
      ValidEqType₀ sig ι
        (((B.substLevels (ls.getFin hl)).subst
          (Subst.liftN _ (hpos.obsSubstOf D qs ls ps a₁ t₁))).instantiate
            bs₁)
        (((B.substLevels (ls.getFin hl)).subst
          (Subst.liftN _ (hpos.obsSubstOf D qs ls ps a₂ t₂))).instantiate
            bs₂) ∧
      (hpos.sort.quality = .prop → ComputesToProp sig ι
        (((B.substLevels (ls.getFin hl)).subst
          (Subst.liftN _ (hpos.obsSubstOf D qs ls ps a₁ t₁))).instantiate
            bs₁)) := by
  let L := ls.getFin hl
  let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
  let Lρ : Fin decl.levels → Level 0 := fun i => .ofNat (ρ i)
  let I : Instance decl.sorts decl.grades := hqp.inst
  let blockInst : InstanceArgs 0 [] decl.scope → Name → Term 0 [] := fun a D' =>
    ((decl.blockInstance I D' (.identity decl.scope)).atLevels ρ).subst a.toSubst
  have hXeq :
      ∀ D' ∈ decl.names, ∃ κ₁, κ₁.quality = (decl.sort hqp.inst).quality ∧
        ValidEqTerm₀ sig ι (blockInst a₁ D') (blockInst a₂ D') (.sort κ₁) :=
    fun D' hD' => by
      obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes h.2.1 hD'
      exact ⟨_, rfl, ValidEqTerm₀.blockInstance_atLevels hqp hl
        (ValidEqTerm₀.instCodata hd ⟨h.1, hT', rfl⟩ hv hqp hl hadm has)⟩
  have hI : Computesι sig ι (.inst D qs ls ps a₁) (.inst D qs ls ps a₁) :=
    (Whnf.inst ..).computes
  obtain ⟨v, -, R, hcv, -, hR, -⟩ := ht.1.2
  cases Computesι.det hd hcv hI
  have related_obs : ∃ (rsR : Nat → Option TermRel) (S : ObsRel) (o₁ o₂ : Observations),
      DesRel sig ι ((decl.sort I).atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m)
        ((decl.sort I).atLevels ρ).quality rsR ((T.body I).atLevels ρ) a₁.toSubst S ∧
      S o₁ o₂ ∧
      ObsEquiv sig ι (decl.sort I).quality ((T.body I).atLevels ρ)
        (t₁.observation D qs ls ps a₁) o₁ ∧
      ObsEquiv sig ι (decl.sort I).quality ((T.body I).atLevels ρ)
        (t₂.observation D qs ls ps a₂) o₂ ∧
      (∀ i, (T.body I).recursionAt decl.names i = none → rsR i = none) ∧
      (∀ i D', (T.body I).recursionAt decl.names i = some D' → ∃ R v, rsR i = some R ∧
        Computesι sig ι (blockInst a₁ D') v ∧
        FieldRel sig ι ((decl.sort I).atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m)
          ((decl.sort I).atLevels ρ).quality v R) := by
    have hlev : ∀ {s : Quality} {rs : Nat → Option TermRel} {S : ObsRel},
        DesRel sig ι (decl.sortAt I L).level.closedValue (fun m _ => levelRel sig ι m) s rs
          ((T.body I).substLevels L) a₁.toSubst S →
        DesRel sig ι ((decl.sort I).atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m) s
          rs ((T.body I).atLevels ρ) a₁.toSubst S := fun hS =>
            decl.sort_atLevels_closedValue hqp hl ▸ DesRel.atLevels_of_substLevels hd hS
    have hF : ∀ {s : Quality} {R' : TermRel} {D' : Name},
        FieldRel sig ι (decl.sortAt I L).level.closedValue (fun m _ => levelRel sig ι m) s
          (.inst D' qs ls ps a₁) R' →
        FieldRel sig ι ((decl.sort I).atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m)
          s (blockInst a₁ D') R' := fun hF' => by
      rw [decl.sort_atLevels_closedValue hqp hl]
      exact FieldRel.blockInstance_atLevels hd hqp hl hF'
    rcases HasEq.instCodata_inv hd h hqp hl hR with ⟨hs, S, hS, rfl⟩ | ⟨hs, S, hS, hRb⟩
    · have hU₀ : (levelRel sig ι (decl.sortAt I L).level.closedValue).univ
          (.inst D qs ls ps a₁) (CodataType.blockRel decl.codataTypes S D) :=
        levelRel_univ_iff.2 (.codata h hqp hl rfl hs rfl S hS)
      have hnp := Computesι.not_computesToProp hd hI hU₀
      obtain ⟨v', w₁, w₂, R', hv', hw₁, hw₂, hR', hrel⟩ := ht.2.1 hnp
      cases Computesι.det hd hI hv'
      have hmono := CodataType.BlockMono.of_desRel hd hS
      have hrel' := (HasEq.unique hd hR' hR w₁ w₂).1 hrel
      rw [← h.2.2] at hrel'
      obtain ⟨o₁, o₂, hc₁, hc₂, ho⟩ := CodataType.blockRel_unfold hmono h.2.1 hrel'
      refine ⟨_, _, o₁, o₂, hlev (hs ▸ hS _ T h.2.1), ho, ObsEquiv.of_computes hd h hqp Lρ hw₁ hc₁,
        ObsEquiv.of_computes hd h hqp Lρ hw₂ hc₂, fun i hi => by rw [hi]; rfl, fun i D' hi => ?_⟩
      obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes h.2.1
        (Destructors.recursionAt_mem hi)
      have hU : UnivRel sig ι (decl.sortAt I L).level.closedValue
          (fun m _ => levelRel sig ι m) (.inst T'.name qs ls ps a₁)
          (CodataType.blockRel decl.codataTypes S T'.name) :=
        .codata ⟨h.1, hT', rfl⟩ hqp hl rfl hs rfl S hS
      rw [hi]
      exact ⟨_, _, rfl, (Whnf.inst ..).computes, hs ▸ hF (.univ rfl hU)⟩
    · have hP : PropRel sig ι (decl.sortAt I L).level.closedValue
          (fun m _ => levelRel sig ι m) (.inst D qs ls ps a₁)
          (CodataType.blockTruth decl.codataTypes S D) :=
        .codata h hqp hl rfl hs rfl S hS
      have hprop : ComputesToProp sig ι (.inst D qs ls ps a₁) :=
        ⟨_, hI, _, _, levelRel_prop_iff.2 hP⟩
      obtain ⟨v', R', hv', hR', hrel⟩ := ht.2.2 hprop
      cases Computesι.det hd hI hv'
      have hmono := CodataType.BlockTruthMono.of_desRel hd hS
      have htrue := (hRb _ _).1 ((HasEq.unique hd hR' hR _ _).1 hrel)
      rw [← h.2.2] at htrue
      obtain ⟨o, ho⟩ := CodataType.blockTruth_unfold hmono h.2.1 htrue
      refine ⟨_, _, o, o, hlev (hs ▸ hS _ T h.2.1), ho, .inl hs, .inl hs,
        fun i hi => by rw [hi]; rfl, fun i D' hi => ?_⟩
      obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes h.2.1
        (Destructors.recursionAt_mem hi)
      have hP' : PropRel sig ι (decl.sortAt I L).level.closedValue
          (fun m _ => levelRel sig ι m) (.inst T'.name qs ls ps a₁)
          (CodataType.blockTruth decl.codataTypes S T'.name) :=
        .codata ⟨h.1, hT', rfl⟩ hqp hl rfl hs rfl S hS
      rw [hi]
      exact ⟨_, _, rfl, (Whnf.inst ..).computes, hs ▸ hF (.prop hP')⟩
  obtain ⟨rsR, S, o₁, o₂, hSρ, ho, hf₁, hf₂, hN, hRr⟩ := related_obs
  obtain ⟨⟨κ₁, hq₁, hBeq⟩, hres⟩ := (hpos.substLevels Lρ).sound hd
    (hv.destructorsAtClosedLevels hqp hl hadm has T h.2.1) hN hRr
    (fun i D' hi => hXeq D' (Destructors.recursionAt_mem hi)) hSρ ho hf₁ hf₂
  have scope_levelEquiv : ∀ {f : Observations} {a : InstanceArgs 0 [] decl.scope},
      Subst.LevelEquiv ((hpos.substLevels Lρ).obsSubst f a.toSubst) (hpos.obsSubst f a.toSubst) :=
    fun {f a} {_} x => by
      show Term.LevelEquiv ((hpos.substLevels Lρ).obsSubst f a.toSubst x)
        (hpos.obsSubst f a.toSubst x)
      rw [Destructors.Pos.obsSubst_posSubstLevels]
      exact Term.LevelEquiv.refl _
  have hbsρ := (EqSubst.substLevels_iff_atLevels L Θ scope_levelEquiv.symm).1 hbs
  have hBE : ∀ {f : Observations} {a : InstanceArgs 0 [] decl.scope}
      {τ : Subst 0 [] (Scope.extend [] ps'.length)},
      Term.LevelEquiv ((B.substLevels Lρ).subst
          (Subst.append ((hpos.substLevels Lρ).obsSubst f a.toSubst) τ))
        ((B.substLevels L).subst (Subst.append (hpos.obsSubst f a.toSubst) τ)) :=
    (B.closedValues_levelEquiv L
      (Subst.LevelEquiv.append scope_levelEquiv.symm (Subst.LevelEquiv.refl _))).symm
  rw [Term.instantiate_eq_subst, Term.instantiate_eq_subst, Term.subst_append, Term.subst_append]
  refine ⟨?_, ?_⟩
  · have hr := hres bs₁ bs₂ hbsρ
    rw [Term.observation_subst_args, Term.observation_subst_args] at hr
    exact hr.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hBE
  · have hB := hBeq bs₁ bs₂ hbsρ
    refine ⟨?_, fun hq => (hB.computesToProp (hq₁.trans ?_)).levelEquiv hd hBE⟩
    · obtain ⟨s, l⟩ := κ₁
      cases s
      · exact (ValidEqTerm₀.univType hB).levelEquiv hBE hBE
      · exact (ValidEqTerm₀.propType hB).levelEquiv hBE hBE
    · rw [Destructors.Pos.sort_substLevels]
      exact hq

/-- `(d_≡)` keeps the meaning, and `(d)` with it.

ADE: [`∘-congᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Pi.agda`.

ADE: [`fst-congᵛ`][ADE], in
`Definition/LogicalRelation/Substitution/Introductions/Sigma/Strong.agda`.

ADE: [`snd-congᵛ`][ADE], in
`Definition/LogicalRelation/Substitution/Introductions/Sigma/Strong.agda`. -/
theorem ValidEqTermΓ.obs {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls₁ ls₂ : List (Level 0)}
    {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl₁ : ls₁.length = decl.levels)
    (hl₂ : ls₂.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
    {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
    (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
    {as₁ as₂ : InstanceArgs 0 Γ decl.scope}
    (has : ValidEqInstanceArgsΓ sig ι ctx as₁ as₂
      ((decl.params hqp.inst).substLevels (ls₁.getFin hl₁)))
    (hls : ∀ i, ls₁.getFin hl₁ i ≈ ls₂.getFin hl₂ i) {t₁ t₂ : Term 0 Γ}
    (ht : ValidEqTermΓ sig ι ctx t₁ t₂ (.inst D qs ls₁ ps as₁)) {bs₁ bs₂ : Args 0 Γ ps'}
    (hbs : ValidEqArgsΓ sig ι ctx bs₁ bs₂ ((Θ.substLevels (ls₁.getFin hl₁)).subst
      (hpos.obsSubstOf D qs ls₁ ps as₁ t₁))) :
    ValidEqTermΓ sig ι ctx (.obs D qs ls₁ ps as₁ t₁ d bs₁.terms)
      (.obs D qs ls₂ ps as₂ t₂ d bs₂.terms)
      (((B.substLevels (ls₁.getFin hl₁)).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls₁ ps as₁ t₁))).instantiate
          bs₁) := by
  obtain ⟨h', hv⟩ := hent.hasCodataType h
  have hctx := has.1
  have hd := hctx.distinct
  have scope_subst : ∀ (σ : Subst 0 [] Γ) (t : Term 0 Γ) (as : InstanceArgs 0 Γ decl.scope) {a}
      (x : Var Ξ a), (hpos.obsSubstOf D qs ls₁ ps as t x).subst
        (Subst.liftN a.params.length σ) =
        hpos.obsSubstOf D qs ls₁ ps (as.subst σ) (t.subst σ) x :=
    fun σ t as => hpos.obsSubst_subst σ
      (fun d ps' => Term.observation_subst σ D qs ls₁ ps as t d ps')
      (InstanceArgs.toSubst_subst σ as)
  have hΘ : ∀ (σ : Subst 0 [] Γ) (t : Term 0 Γ) (as : InstanceArgs 0 Γ decl.scope),
      ((Θ.substLevels (ls₁.getFin hl₁)).subst
        (hpos.obsSubstOf D qs ls₁ ps as t)).subst σ =
      (Θ.substLevels (ls₁.getFin hl₁)).subst
        (hpos.obsSubstOf D qs ls₁ ps (as.subst σ) (t.subst σ)) :=
    fun σ t as => Telescope.subst_subst_of (scope_subst σ t as) _
  have hA : ∀ (σ : Subst 0 [] Γ) (t : Term 0 Γ) (as : InstanceArgs 0 Γ decl.scope)
      (bs : Args 0 Γ ps'),
      (((B.substLevels (ls₁.getFin hl₁)).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls₁ ps as t))).instantiate
          bs).subst σ =
      ((B.substLevels (ls₁.getFin hl₁)).subst (Subst.liftN _
        (hpos.obsSubstOf D qs ls₁ ps (as.subst σ) (t.subst σ)))).instantiate (bs.subst σ) :=
    fun σ t as bs => by
      rw [Term.instantiate_subst, Term.subst_subst_of (Subst.liftN_subst_of _ (scope_subst σ t as))]
  have hcl := fun σ₁ σ₂ (hσ : EqSubst sig ι ctx σ₁ σ₂) => by
    have hbs' := hbs.2 σ₁ σ₂ hσ
    rw [hΘ] at hbs'
    exact ValidEqTerm₀.obs hd h' hv hqp hl₁ hadm hpos (has.2 σ₁ σ₂ hσ) (ht.2 σ₁ σ₂ hσ) hbs'
  refine ⟨⟨hctx, fun σ₁ σ₂ hσ => ?_⟩, fun σ₁ σ₂ hσ => ?_⟩
  · rw [hA, hA]
    exact (hcl σ₁ σ₂ hσ).2.1.trans (hcl σ₂ σ₂ (hσ.right hctx)).2.1.symm
  · rw [hA]
    simp only [Term.subst, ← Args.terms_subst]
    exact (hcl σ₁ σ₂ hσ).1.levelEquiv (Term.LevelEquiv.refl _)
      (.obs D qs ps d (Level.ListEquiv.of_getFin hl₁ hl₂ hls) (InstanceArgs.LevelEquiv.refl _)
        (Term.LevelEquiv.refl _) (Terms.LevelEquiv.refl _))
      (Term.LevelEquiv.refl _)

/-! ## Positions

The positions of a corecursor are the constructors of the type of positions, a new state or a term
already built, which has no recursive field, and a new state is a packing, whose canonical terms are
the nested pairs of the arguments of the state.
Equal positions are the same constructor at equal terms, and resume, in a block of a universe, by
`(ι_⟶)` on the position and on each pair, to the corecursor from the new state, or to the term
already built. -/

theorem ValidEqTerm₀.positions_inv (hpre : sig.HasPrelude) {κ : Universe 0} {r χ : Grade}
    {ps : List Parameter} {S : Telescope 0 [] ps} {κs : List (Universe 0)} {T g₁ g₂ : Term 0 []}
    (h : ValidEqTerm₀ sig ι g₁ g₂ (Term.positions κ r χ S κs T)) :
    (∃ x₁ x₂, (∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
          (as : InstanceArgs 0 [] Δ), Computesι sig ι g₁ (.ctor "Step" qs ls ps as "next"
            (.cons x₁ .nil))) ∧
        (∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
          (as : InstanceArgs 0 [] Δ), Computesι sig ι g₂ (.ctor "Step" qs ls ps as "next"
            (.cons x₂ .nil))) ∧
        ValidEqTerm₀ sig ι x₁ x₂ (S.pack κs (Telescope.packLevel κs .zero))) ∨
    (∃ t₁ t₂, (∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
          (as : InstanceArgs 0 [] Δ), Computesι sig ι g₁ (.ctor "Step" qs ls ps as "done"
            (.cons t₁ .nil))) ∧
        (∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
          (as : InstanceArgs 0 [] Δ), Computesι sig ι g₂ (.ctor "Step" qs ls ps as "done"
            (.cons t₂ .nil))) ∧
        ValidEqTerm₀ sig ι t₁ t₂ T) := by
  obtain ⟨T', hT', -, con, hc, ts₁, ts₂, h₁, h₂, hts⟩ := ValidEqTerm₀.ctor_inv hpre.step
    (qs := [κ.quality]) (ps := [r, Prelude.doneGrade κ.quality, χ]) ⟨rfl, rfl⟩ rfl rfl
    (fun T' hT' c hc i => by
      obtain rfl := List.mem_singleton.1 hT'
      rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> cases i <;> rfl) h
  obtain rfl := List.mem_singleton.1 hT'
  rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
  · left
    match ts₁, ts₂, hts with
    | .cons x₁ .nil, .cons x₂ .nil, hts =>
      exact ⟨x₁, x₂, h₁, h₂, (EqSubst.args_cons_iff.1 hts).1⟩
  · right
    match ts₁, ts₂, hts with
    | .cons t₁ .nil, .cons t₂ .nil, hts =>
      exact ⟨t₁, t₂, h₁, h₂, (EqSubst.args_cons_iff.1 hts).1⟩

/-- `x ⇓ ⟨t̄⟩`: the closed term `x` computes to the nested pairs of the terms `t̄`, at any
instances. -/
def Term.Packs (sig : Signature) (ι : Interpretation) : Term 0 [] → Terms 0 [] → Prop
  | x, .nil => ∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
      (as : InstanceArgs 0 [] Δ), Computesι sig ι x (.ctor "Unit" qs ls ps as "mk" .nil)
  | x, .cons t ts => ∃ (qs : List Quality) (ls : List (Level 0)) (ps : List Grade) (Δ : Scope)
      (as : InstanceArgs 0 [] Δ) (y : Term 0 []),
      Computesι sig ι x (.ctor "Pair" qs ls ps as "mk" (.cons t (.cons y .nil))) ∧
        Term.Packs sig ι y ts

theorem Term.Packs.det (hd : sig.Distinct) :
    {x : Term 0 []} → {ts us : Terms 0 []} → Term.Packs sig ι x ts → Term.Packs sig ι x us →
      ts = us
  | _, .nil, .nil, _, _ => rfl
  | _, .nil, .cons _ _, h₁, h₂ => by
    simp only [Term.Packs] at h₁ h₂
    obtain ⟨_, _, _, _, _, h₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, h₂, _⟩ := h₂
    have e := Computesι.det hd h₁ h₂
    injection e
    contradiction
  | _, .cons _ _, .nil, h₁, h₂ => by
    simp only [Term.Packs] at h₁ h₂
    obtain ⟨_, _, _, _, _, _, h₁, _⟩ := h₁
    obtain ⟨_, _, _, _, _, h₂⟩ := h₂
    have e := Computesι.det hd h₁ h₂
    injection e
    contradiction
  | _, .cons _ _, .cons _ _, h₁, h₂ => by
    simp only [Term.Packs] at h₁ h₂
    obtain ⟨_, _, _, _, _, _, h₁, hp₁⟩ := h₁
    obtain ⟨_, _, _, _, _, _, h₂, hp₂⟩ := h₂
    have e := congrArg (fun v : Term 0 [] => match v with
      | .ctor _ _ _ _ _ _ ts => ts
      | _ => Terms.nil) (Computesι.det hd h₁ h₂)
    dsimp only at e
    obtain ⟨ht, hys⟩ := Terms.cons.inj e
    obtain ⟨hy, -⟩ := Terms.cons.inj hys
    subst ht hy
    rw [Term.Packs.det hd hp₁ hp₂]

theorem ValidEqTerm₀.pack_inv (hpre : sig.HasPrelude) :
    {ps : List Parameter} → (Θ : Telescope 0 [] ps) → (κs : List (Universe 0)) → (l : Level 0) →
      {x₁ x₂ : Term 0 []} → ValidEqTerm₀ sig ι x₁ x₂ (Θ.pack κs l) →
      ∃ ts₁ ts₂ : Args 0 [] ps, Term.Packs sig ι x₁ ts₁.terms ∧ Term.Packs sig ι x₂ ts₂.terms ∧
        EqSubst sig ι (Context.empty.append Θ) ts₁.toSubst ts₂.toSubst
  | [], .nil, _, l, _, _, h => by
    obtain ⟨T', hT', -, con, hc, ts₁, ts₂, h₁, h₂, -⟩ := ValidEqTerm₀.ctor_inv hpre.unit
      (qs := []) (ls := [l]) (ps := []) ⟨rfl, rfl⟩ rfl rfl
      (fun T' hT' c hc i => by
        obtain rfl := List.mem_singleton.1 hT'
        rcases hc with _ | ⟨_, ⟨⟩⟩
        rfl) h
    obtain rfl := List.mem_singleton.1 hT'
    rcases hc with _ | ⟨_, ⟨⟩⟩
    match ts₁, ts₂ with
    | .nil, .nil =>
      refine ⟨.nil, .nil, ?_, ?_, (EqSubst.empty_iff _ _).2 trivial⟩
      · simp only [Args.terms, Term.Packs]
        exact h₁
      · simp only [Args.terms, Term.Packs]
        exact h₂
  | _ :: _, .cons q p A Θ, κs, l, _, _, h => by
    obtain ⟨T', hT', -, con, hc, ts₁, ts₂, h₁, h₂, hts⟩ := ValidEqTerm₀.ctor_inv hpre.pair
      (qs := [(κs.headD ⟨.type, l⟩).quality])
      (ls := [(κs.headD ⟨.type, l⟩).level, Telescope.packLevel κs.tail l])
      (ps := [p.usage, p.requirement]) ⟨rfl, rfl⟩ rfl rfl
      (fun T' hT' c hc i => by
        obtain rfl := List.mem_singleton.1 hT'
        rcases hc with _ | ⟨_, ⟨⟩⟩
        rcases i with _ | _ | _ <;> rfl) h
    obtain rfl := List.mem_singleton.1 hT'
    rcases hc with _ | ⟨_, ⟨⟩⟩
    match ts₁, ts₂, hts with
    | .cons t₁ (.cons y₁ .nil), .cons t₂ (.cons y₂ .nil), hts =>
      obtain ⟨ht, hys⟩ := EqSubst.args_cons_iff.1 hts
      obtain ⟨hy, -⟩ := EqSubst.args_cons_iff.1 hys
      have e : ValidEqTerm₀ sig ι y₁ y₂ ((Θ.subst₀ (Subst₀.single t₁)).pack κs.tail l) := by
        rw [← Telescope.pack_subst₀, ← Prelude.pairSecond (Θ.pack κs.tail l)]
        exact hy
      obtain ⟨ts₁, ts₂, hp₁, hp₂, hτ⟩ := ValidEqTerm₀.pack_inv hpre _ κs.tail l e
      obtain ⟨qs₁, ls₁, ps₁, Δ₁, as₁, hc₁⟩ := h₁
      obtain ⟨qs₂, ls₂, ps₂, Δ₂, as₂, hc₂⟩ := h₂
      refine ⟨.cons t₁ ts₁, .cons t₂ ts₂, ?_, ?_, EqSubst.args_cons_iff.2 ⟨ht, hτ⟩⟩
      · simp only [Args.terms, Term.Packs]
        exact ⟨qs₁, ls₁, ps₁, Δ₁, as₁, y₁, hc₁, hp₁⟩
      · simp only [Args.terms, Term.Packs]
        exact ⟨qs₂, ls₂, ps₂, Δ₂, as₂, y₂, hc₂, hp₂⟩

theorem RedStar.unpack (hpre : sig.HasPrelude) (r : Grade) :
    {ps : List Parameter} → (Θ : Telescope 0 [] ps) → (κs : List (Universe 0)) → (l : Level 0) →
      (κ : Universe 0) → κ.quality = .type → (C : Term 0 []) →
      (b : Term 0 (Scope.extend [] ps.length)) → {x : Term 0 []} → (ts : Args 0 [] ps) →
      Term.Packs sig ι x ts.terms →
      RedStar (sig.interpret ι) (Term.unpack r x Θ κs l κ C b) (b.instantiate ts)
  | [], .nil, _, l, κ, hκ, C, b, x, .nil, hx => by
    simp only [Args.terms, Term.Packs] at hx
    obtain ⟨qs, ls, ps, Δ, as, hx, -⟩ := hx
    exact (RedStar.recursor hx hκ).trans (.step (Red.iota_plain (decl := Prelude.unit) (i := 0)
      (List.mem_map_of_mem (f := Entry.interpret ι) hpre.unit.1) rfl rfl rfl ⟨rfl, rfl⟩ rfl
      (fun _ hν => nomatch hν) .nil rfl rfl rfl hκ)
      (.refl _))
  | _ :: _, .cons q p A Θ, κs, l, κ, hκ, C, b, x, .cons t ts, hx => by
    simp only [Args.terms, Term.Packs] at hx
    obtain ⟨qs, ls, ps, Δ, as, y, ⟨hx, -⟩, hy⟩ := hx
    exact (RedStar.recursor hx hκ).trans (.step (Red.iota_plain (decl := Prelude.pair) (i := 0)
      (v := Term.unpack r y (Θ.subst₀ (Subst₀.single t)) κs.tail l κ C
        (b.subst₀ (Subst₀.liftN _ (Subst₀.single t))))
      (List.mem_map_of_mem (f := Entry.interpret ι) hpre.pair.1) rfl rfl rfl ⟨rfl, rfl⟩ rfl
      (fun ν hν => by change ν ∈ [Nest.plain, Nest.plain] at hν; simpa using hν)
      (.cons t (.cons y .nil)) rfl rfl
      (congrArg some (Term.unpack_branch_instantiate (p := p) r t y Θ κs.tail l κ C b)) hκ)
      (RedStar.unpack hpre r (Θ.subst₀ (Subst₀.single t)) κs.tail l κ hκ C _ ts hy))

theorem RedStar.resume_done (hpre : sig.HasPrelude) {r : Grade} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {Δ : Scope} {as : InstanceArgs 0 [] Δ}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {κ : Universe 0} {χ : Grade}
    {ps' : List Parameter} {S : Telescope 0 [] ps'} {κs : List (Universe 0)} {v t : Term 0 []}
    {qs' : List Quality} {ls' : List (Level 0)} {ps'' : List Grade} {Δ' : Scope}
    {as' : InstanceArgs 0 [] Δ'}
    (hv : RedStar (sig.interpret ι) v (.ctor "Step" qs' ls' ps'' as' "done" (.cons t .nil)))
    (hκ : κ.quality = .type) :
    RedStar (sig.interpret ι) (Term.resume r D qs ls ps as Ss gs κ χ S κs v) t :=
  (RedStar.recursor hv hκ).trans (.step (Red.iota_plain (decl := Prelude.step) (i := 1) (v := t)
    (List.mem_map_of_mem (f := Entry.interpret ι) hpre.step.1) rfl rfl rfl ⟨rfl, rfl⟩ rfl
    (fun ν hν => by change ν ∈ [Nest.plain] at hν; simpa using hν) (.cons t .nil) rfl rfl rfl
    hκ) (.refl _))

theorem RedStar.resume_next (hpre : sig.HasPrelude) {r : Grade} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {Δ : Scope} {as : InstanceArgs 0 [] Δ}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {κ : Universe 0} {χ : Grade}
    {ps' : List Parameter} {S : Telescope 0 [] ps'} {κs : List (Universe 0)} {v x : Term 0 []}
    {qs' : List Quality} {ls' : List (Level 0)} {ps'' : List Grade} {Δ' : Scope}
    {as' : InstanceArgs 0 [] Δ'}
    (hv : RedStar (sig.interpret ι) v (.ctor "Step" qs' ls' ps'' as' "next" (.cons x .nil)))
    (ts : Args 0 [] ps') (hx : Term.Packs sig ι x ts.terms) (hκ : κ.quality = .type) :
    RedStar (sig.interpret ι) (Term.resume r D qs ls ps as Ss gs κ χ S κs v)
      (.corec r D qs ls ps as ts.terms Ss gs) := by
  have hc : ∀ {a} (y : Var [] a), Subst₀.toSubst (Subst₀.single x) (Ren.weaken (e := .var) y) =
      (fun y => nomatch y : Subst 0 [] []) y := fun y => nomatch y
  have hid : ∀ {a} (y : Var [] a), (fun y => nomatch y : Subst 0 [] []) y = Var.eta y :=
    fun y => nomatch y
  have hb : ((Term.corecAt r D qs ls ps (as.rename Ren.weaken) (Ss.rename Ren.weaken)
      (gs.rename Ren.weaken) ps').subst₀
        (Subst₀.liftN ps'.length (Subst₀.single x))).instantiate ts =
      .corec r D qs ls ps as ts.terms Ss gs := by
    rw [Term.subst₀_liftN_eq_subst, Term.corecAt_subst, InstanceArgs.subst_rename_of hc,
      States.subst_rename_of hc, DestructorBranches.subst_rename_of hc,
          InstanceArgs.subst_id_of hid,
      States.subst_id_of hid, DestructorBranches.subst_id_of hid, Term.corecAt_instantiate]
  refine (RedStar.recursor hv hκ).trans (.step (Red.iota_plain (decl := Prelude.step) (i := 0)
    (List.mem_map_of_mem (f := Entry.interpret ι) hpre.step.1) rfl rfl rfl ⟨rfl, rfl⟩ rfl
    (fun ν hν => by change ν ∈ [Nest.plain] at hν; simpa using hν) (.cons x .nil) rfl rfl rfl
    hκ) ?_)
  rw [← hb]
  erw [Term.unpack_subst₀]
  exact RedStar.unpack hpre r _ κs _ _ hκ _ _ ts hx

/-! ## Corecursors

A corecursor is a canonical term of the instance it carries, and two corecursors of a codata type of
a meaningful declaration are equal when their observations are, destructor by destructor.
The destructors before the one observed are, in its telescope and its result, the observations of
the first corecursor, from the first destructor to the last one, as the equality of the destructors
reads them.
An observation of a corecursor, by a destructor whose result the block records in a universe,
computes, by `(β_⟶)`, as the branch of its destructor at the state and the arguments, which the
premises of `(corec)` make equal terms of the result of the destructor.
By a destructor whose result the block records as a proposition, it takes no step, and its result
type computes to a proposition, whose truth holds of any term.
The telescope and the result of the destructor, over the state, observe the corecursor from the
state, which is the corecursor itself once the state is substituted.
On a proposition, the observations of the corecursor, related to themselves, make it true. -/

theorem DesRel.of_obsRel (hd : sig.Distinct) {n : Nat} {s : Quality} {κ : Universe 0} {k' : Nat}
    (L : Fin k' → Level 0) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) → {inst : Name → Term 0 Γ} →
      {rs : Nat → Option Name} → {nested : Nat → Bool} → {θ θ' : Subst 0 [] Γ} →
      ValidEqDestructors₀ sig ι κ inst rs nested (ds.substLevels L) θ θ' →
      {rsR : Nat → Option TermRel} → (∀ i, rs i = none → rsR i = none) →
      (∀ i D, rs i = some D → ∃ R, rsR i = some R) →
      {S : ObsRel} →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s rsR (ds.substLevels L) @θ S →
      {o₁ o₂ : Observations} →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps),
        EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ)))
          ts.toSubst us.toSubst → rs hpos.index = none →
        (hpos.sort.quality = .prop → ComputesToProp sig ι
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))) →
        ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ))
          ((Θ.substLevels L).subst (hpos.obsSubst o₂ θ')) →
        (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst
            (hpos.obsSubst o₁ θ))) τ₁ τ₂ →
          ValidEqTerm₀ sig ι ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) τ₁))
            ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₂ θ') τ₂))
            (.sort (hpos.sort.substLevels L))) →
        ValidEqTerm₀ sig ι ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst)
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))) →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps),
        EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ)))
          ts.toSubst us.toSubst → ∀ D R, rs hpos.index = some D → rsR hpos.index = some R →
        (B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst) =
          (inst D).subst θ → hpos.sort.quality = κ.quality →
        ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ))
          ((Θ.substLevels L).subst (hpos.obsSubst o₂ θ')) →
        (∀ τ, (B.substLevels L).subst (Subst.append (hpos.obsSubst o₂ θ') τ) = (inst D).subst θ') →
        R ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst)) →
      S o₁ o₂
  | _, _, .nil, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by
    cases h
    trivial
  | _, _, .cons (d := d) (ps := ps) p q ς Θ B _ ψ ds, inst, rs, _, θ, θ', hm, rsR, hN, hS, _, h,
      o₁, o₂, hv, hr => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    rw [Destructors.substLevels] at hm
    replace hm := hm.cons_inv
    obtain ⟨hΘ0, hm⟩ := hm
    have hsw : ∀ (f : Term 0 (Scope.extend [] ps.length)) D,
        ((inst D).rename Ren.weaken).subst (Subst.snoc (e := .secondOrder ps ψ) θ f) =
          (inst D).subst θ := fun f D => Term.subst_rename_of (fun _ => rfl) _
    have hv' : ∀ (d' : Name) (p' q' ς' : Grade) (ps' : List Parameter) (Ξ' : Scope)
        (Θ' : Telescope k' Ξ' ps') (B' : Term k' (Ξ'.extend ps'.length))
        (ψ' : ResultOwnership Grade ps'.length) (hpos : ds.Pos d' p' q' ς' Ξ' Θ' B' ψ')
        (ts us : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append ((Θ'.substLevels L).subst
          (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))) ts.toSubst
          us.toSubst → rs (hpos.index + 1) = none →
        (hpos.sort.quality = .prop → ComputesToProp sig ι
          ((B'.substLevels L).subst (Subst.append
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) ts.toSubst))) →
        ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ ((Θ'.substLevels L).subst
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))
          ((Θ'.substLevels L).subst
            (hpos.obsSubst o₂ (Subst.snoc (e := .secondOrder ps ψ) θ' (o₂ d ps)))) →
        (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ'.substLevels L).subst
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))) τ₁ τ₂ →
          ValidEqTerm₀ sig ι ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) τ₁))
            ((B'.substLevels L).subst (Subst.append
              (hpos.obsSubst o₂ (Subst.snoc (e := .secondOrder ps ψ) θ' (o₂ d ps))) τ₂))
            (.sort (hpos.sort.substLevels L))) →
        ValidEqTerm₀ sig ι ((o₁ d' ps').subst ts.toSubst) ((o₂ d' ps').subst us.toSubst)
          ((B'.substLevels L).subst (Subst.append
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) ts.toSubst)) :=
      fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos ts us hτ =>
        hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos) ts us hτ
    have hr' : ∀ (d' : Name) (p' q' ς' : Grade) (ps' : List Parameter) (Ξ' : Scope)
        (Θ' : Telescope k' Ξ' ps') (B' : Term k' (Ξ'.extend ps'.length))
        (ψ' : ResultOwnership Grade ps'.length) (hpos : ds.Pos d' p' q' ς' Ξ' Θ' B' ψ')
        (ts us : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append ((Θ'.substLevels L).subst
          (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))) ts.toSubst
          us.toSubst → ∀ D R, rs (hpos.index + 1) = some D → rsR (hpos.index + 1) = some R →
        (B'.substLevels L).subst (Subst.append
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))) ts.toSubst) =
          ((inst D).rename Ren.weaken).subst (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps)) →
        hpos.sort.quality = κ.quality →
        ValidEqTelescope₀ sig ι ⟨.type, κ.level⟩ ((Θ'.substLevels L).subst
            (hpos.obsSubst o₁ (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps))))
          ((Θ'.substLevels L).subst
            (hpos.obsSubst o₂ (Subst.snoc (e := .secondOrder ps ψ) θ' (o₂ d ps)))) →
        (∀ τ, (B'.substLevels L).subst (Subst.append
            (hpos.obsSubst o₂ (Subst.snoc (e := .secondOrder ps ψ) θ' (o₂ d ps))) τ) =
          ((inst D).rename Ren.weaken).subst (Subst.snoc (e := .secondOrder ps ψ) θ' (o₂ d ps))) →
        R ((o₁ d' ps').subst ts.toSubst) ((o₂ d' ps').subst us.toSubst) :=
      fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos ts us hτ D R hD hR e hq hΘ e₂ =>
        hr d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos) ts us hτ D R hD hR (e.trans (hsw _ D)) hq hΘ
          fun τ => (e₂ τ).trans (Term.subst_rename_of (fun _ => rfl) _)
    split at hm
    · rename_i hr0
      obtain ⟨⟨-, hB0⟩, hds⟩ := hm
      cases h with
      | recursive hrs => rw [hN 0 hr0] at hrs; cases hrs
      | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hΘ F hB hF _ hBresp G hG hresp =>
        have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
        have hEp := AbstractionRel.isPer hSp (fun ts hts =>
          have ⟨v, hv'⟩ := hB ts hts
          FieldRel.isPer hd ih (hF ts hts v hv')) hBresp
        have hT := TelRel.eqSubst_iff_plain hd hΘ
        have hA : AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) := fun ts us hts => by
          have htt := hSp.left hts
          obtain ⟨v, hv''⟩ := hB ts htt
          exact (hF ts htt v hv'').of_validEqTerm hv'' (hv d p q ς ps _ Θ B ψ .here ts us
            ((hT ts us).1 hts) hr0 (fun hq => ⟨v, hv'', (hF ts htt v hv'').isProp hq⟩) hΘ0 hB0)
        have hff := hEp.left hA
        have hcond : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst θ))
            τ₁ τ₂ → ValidEqTerm₀ sig ι ((o₁ d ps).subst τ₁) ((o₂ d ps).subst τ₂)
              ((B.substLevels L).subst (Subst.append θ τ₁)) := fun τ₁ τ₂ hτ => by
          obtain ⟨ts, rfl⟩ := Subst.exists_args ps @τ₁
          obtain ⟨us, rfl⟩ := Subst.exists_args ps @τ₂
          have hts := (hT ts us).2 hτ
          have htt := hSp.left hts
          obtain ⟨v, hv''⟩ := hB ts htt
          exact (hF ts htt v hv'').validEqTerm hd hv'' (hA ts us hts)
        exact ⟨hA, DesRel.of_obsRel hd L ds (hds _ _ hcond) (fun i => hN (i + 1))
          (fun i => hS (i + 1)) (hG _ hff) hv' hr'⟩
    · rename_i D hr0
      obtain ⟨hBD, hκ₁, hds⟩ := hm
      obtain ⟨R, hR0⟩ := hS 0 D hr0
      cases h with
      | cons _ _ _ _ _ _ _ _ _ hrs => rw [hR0] at hrs; cases hrs
      | @recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ R' hrs hΘ G hG =>
        rw [hR0] at hrs
        cases hrs
        have hT := TelRel.eqSubst_iff_plain hd hΘ
        refine ⟨fun ts us hts => ?_, DesRel.of_obsRel hd L ds (hds (o₁ d ps) (o₂ d ps))
          (fun i => hN (i + 1)) (fun i => hS (i + 1)) (hG _) hv' hr'⟩
        have e : (B.substLevels L).subst (Subst.append θ ts.toSubst) = (inst D).subst θ := by
          rw [hBD, Term.subst_append_rename_weakenN]
        exact hr d p q ς ps _ Θ B ψ .here ts us ((hT ts us).1 hts) D R hr0 hR0 e
          (congrArg Universe.quality hκ₁) hΘ0 fun τ => by
            rw [hBD, Term.subst_append_rename_weakenN]; rfl

theorem DesRel.of_obs (hd : sig.Distinct) {n : Nat} {s : Quality} {κ : Universe 0} {k' : Nat}
    (L : Fin k' → Level 0) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) → {inst : Name → Term 0 Γ} →
      {rs : Nat → Option Name} → {nested : Nat → Bool} → {θ θ' : Subst 0 [] Γ} →
      ValidEqDestructors₀ sig ι κ inst rs nested (ds.substLevels L) θ θ' →
      {rsR : Nat → Option TermRel} → (∀ i, rs i = none → rsR i = none) →
      (∀ i D, rs i = some D → ∃ R v, rsR i = some R ∧ Computesι sig ι ((inst D).subst θ) v ∧
        FieldRel sig ι n (fun m _ => levelRel sig ι m) s v R) →
      {S : ObsRel} →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s rsR (ds.substLevels L) @θ S →
      {o₁ o₂ : Observations} →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps),
        EqSubst sig ι (Context.empty.append ((Θ.substLevels L).subst (hpos.obsSubst o₁ θ)))
          ts.toSubst us.toSubst →
        ValidEqTerm₀ sig ι ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst)
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst o₁ θ) ts.toSubst))) →
      S o₁ o₂
  | _, _, ds, _, _, _, _, _, hm, _, hN, hR, _, h, _, _, hv =>
    DesRel.of_obsRel hd L ds hm hN (fun i D hi => have ⟨R, _, hR', _⟩ := hR i D hi; ⟨R, hR'⟩) h
      (fun d p q ς ps Ξ Θ B ψ hpos ts us hτ _ _ _ _ => hv d p q ς ps Ξ Θ B ψ hpos ts us hτ)
      (fun d p q ς ps Ξ Θ B ψ hpos ts us hτ D R hD hRi e _ _ _ => by
        obtain ⟨R', v, hR', hcv, hFv⟩ := hR _ D hD
        rw [hRi] at hR'
        cases hR'
        have he := hv d p q ς ps Ξ Θ B ψ hpos ts us hτ
        rw [e] at he
        exact hFv.of_validEqTerm hcv he)

/-- The closed case of `(corec)`: the pairs `P` of corecursors are equal when their observations
are, or, at a recursive destructor, when these compute to a pair of `P` in a block of a universe,
and give a pair of `P` or a proof of the result in a block of propositions, whose recursors on the
positions take no step.
The premise on the observations knows the result type of a destructor that is not recursive to be
a proposition when the destructor records a sort of propositions, and the sort that a recursive
destructor records to be of the quality of its block. -/
theorem ValidEqTerm₀.corec (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst)
    {a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      a₁.toSubst a₂.toSubst)
    (P : Name → TermRel)
    (hP : ∀ T ∈ decl.codataTypes, ∀ v w, P T.name v w →
      ∃ (r₁ r₂ : Grade) (ss₁ ss₂ : Terms 0 []) (Ss₁ Ss₂ : States 0 [])
        (gs₁ gs₂ : DestructorBranches 0 []),
        v = .corec r₁ T.name qs ls ps a₁ ss₁ Ss₁ gs₁ ∧
        w = .corec r₂ T.name qs ls ps a₂ ss₂ Ss₂ gs₂ ∧
        ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
          (ψ : ResultOwnership Grade ps'.length)
          (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps'),
          EqSubst sig ι (Context.empty.append ((Θ.substLevels (ls.getFin hl)).subst
            (hpos.obsSubstOf T.name qs ls ps a₁ v))) ts.toSubst us.toSubst →
          (B.blockName decl.names = none → hpos.sort.quality = .prop →
            ComputesToProp sig ι ((B.substLevels (ls.getFin hl)).subst (Subst.append
              (hpos.obsSubstOf T.name qs ls ps a₁ v) ts.toSubst))) →
          (∀ D', B.blockName decl.names = some D' →
            hpos.sort.quality = (decl.sort hqp.inst).quality) →
          ValidEqTerm₀ sig ι (.obs T.name qs ls ps a₁ v d ts.terms)
              (.obs T.name qs ls ps a₂ w d us.terms)
              ((B.substLevels (ls.getFin hl)).subst (Subst.append
                (hpos.obsSubstOf T.name qs ls ps a₁ v) ts.toSubst)) ∨
            ∃ D', B.blockName decl.names = some D' ∧
              ∃ v' w', ((decl.sort hqp.inst).quality = .type →
                  Computesι sig ι (.obs T.name qs ls ps a₁ v d ts.terms) v' ∧
                    Computesι sig ι (.obs T.name qs ls ps a₂ w d us.terms) w') ∧
                (P D' v' w' ∨ (decl.sort hqp.inst).quality = .prop ∧
                  ValidEqTerm₀ sig ι v' w' ((B.substLevels (ls.getFin hl)).subst (Subst.append
                    (hpos.obsSubstOf T.name qs ls ps a₁ v) ts.toSubst))))
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    {v w : Term 0 []} (hvw : P T.name v w) :
    ValidEqTerm₀ sig ι v w (.inst T.name qs ls ps a₁) := by
  have hI : ValidEqTerm₀ sig ι (.inst T.name qs ls ps a₁) (.inst T.name qs ls ps a₂)
      (.sort (decl.sortAt hqp.inst (ls.getFin hl))) :=
    ValidEqTerm₀.instCodata hd ⟨hdecl, hT, rfl⟩ hv hqp hl hadm has
  have hn := TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)
  let L := ls.getFin hl
  let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
  let Lρ : Fin decl.levels → Level 0 := fun i => .ofNat (ρ i)
  let I : Instance decl.sorts decl.grades := hqp.inst
  have hDs := hv.destructorsAtClosedLevels hqp hl hadm has
  let blockInst : Name → Term 0 [] := fun D' =>
    ((decl.blockInstance I D' (.identity decl.scope)).atLevels ρ).subst a₁.toSubst
  have pair_obs : ∀ T' ∈ decl.codataTypes, ∀ v w, P T'.name v w →
      ∃ (r₁ r₂ : Grade) (ss₁ ss₂ : Terms 0 []) (Ss₁ Ss₂ : States 0 [])
        (gs₁ gs₂ : DestructorBranches 0 []),
        v = .corec r₁ T'.name qs ls ps a₁ ss₁ Ss₁ gs₁ ∧
        w = .corec r₂ T'.name qs ls ps a₂ ss₂ Ss₂ gs₂ ∧
        ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
          (ψ : ResultOwnership Grade ps'.length)
          (hpos : (T'.body I).Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps'),
          EqSubst sig ι (Context.empty.append ((Θ.substLevels Lρ).subst
            (hpos.obsSubstOf T'.name qs ls ps a₁ v))) ts.toSubst us.toSubst →
          (B.blockName decl.names = none → hpos.sort.quality = .prop →
            ComputesToProp sig ι ((B.substLevels Lρ).subst (Subst.append
              (hpos.obsSubstOf T'.name qs ls ps a₁ v) ts.toSubst))) →
          (∀ D', B.blockName decl.names = some D' → hpos.sort.quality = (decl.sort I).quality) →
          ValidEqTerm₀ sig ι (((v.observation T'.name qs ls ps a₁) d ps').subst ts.toSubst)
              (((w.observation T'.name qs ls ps a₂) d ps').subst us.toSubst)
              ((B.substLevels Lρ).subst (Subst.append
                (hpos.obsSubstOf T'.name qs ls ps a₁ v) ts.toSubst)) ∨
            ∃ D', B.blockName decl.names = some D' ∧
              ∃ v' w', ((decl.sort I).quality = .type →
                  Computesι sig ι (((v.observation T'.name qs ls ps a₁) d ps').subst
                    ts.toSubst) v' ∧
                  Computesι sig ι (((w.observation T'.name qs ls ps a₂) d ps').subst
                    us.toSubst) w') ∧
                (P D' v' w' ∨ (decl.sort I).quality = .prop ∧
                  ValidEqTerm₀ sig ι v' w' ((B.substLevels Lρ).subst (Subst.append
                    (hpos.obsSubstOf T'.name qs ls ps a₁ v) ts.toSubst))) :=
      fun T' hT' v w h => by
    obtain ⟨r₁, r₂, ss₁, ss₂, Ss₁, Ss₂, gs₁, gs₂, hv₁, hw₂, hob⟩ := hP T' hT' v w h
    refine ⟨r₁, r₂, ss₁, ss₂, Ss₁, Ss₂, gs₁, gs₂, hv₁, hw₂,
      fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ hcp hrq => ?_⟩
    rw [Term.observation_subst_args, Term.observation_subst_args]
    have hτ' := (EqSubst.substLevels_iff_atLevels L Θ (Subst.LevelEquiv.refl _)).2 hτ
    have hcp' := fun hn hq => (hcp hn hq).levelEquiv hd
      (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)).symm
    exact (hob d p q ς ps' Ξ Θ B ψ hpos ts us hτ' hcp' hrq).imp
      (fun he => he.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
        (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)))
      fun ⟨D', hD', v', w', hc, hp⟩ => ⟨D', hD', v', w', hc, hp.imp_right fun ⟨hq, he⟩ =>
        ⟨hq, he.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
          (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _))⟩⟩
  have hw : Computesι sig ι (.inst T.name qs ls ps a₁) (.inst T.name qs ls ps a₁) :=
    (Whnf.inst ..).computes
  cases hs : (decl.sort I).quality
  · rw [TypeDeclaration.sortAt, Universe.substLevels, hs] at hI
    obtain ⟨S, hS, hU⟩ := hv.codataUnivRel hd hdecl hqp hl hadm has hs
    have hmono := CodataType.BlockMono.of_desRel hd hS
    let Y : Name → TermRel := fun D' a b => CodataType.blockRel decl.codataTypes S D' a b ∨ P D' a b
    have hF : ∀ D', D' ∈ decl.names → FieldRel sig ι (decl.sortAt I L).level.closedValue
        (fun m _ => levelRel sig ι m) .type (blockInst D')
        ((CodataType.blockRel decl.codataTypes S D').computed sig ι) := fun D' hD' => by
      obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT hD'
      exact FieldRel.blockInstance_atLevels hd hqp hl (.univ rfl (hU T' hT').1)
    have hcons : ∀ T' ∈ decl.codataTypes, ∀ a b, P T'.name a b →
        corecRel T'.name (S Y T') a b := by
      intro T' hT' a b hab
      obtain ⟨r₁, r₂, ss₁, ss₂, Ss₁, Ss₂, gs₁, gs₂, rfl, rfl, hob⟩ := pair_obs T' hT' a b hab
      refine ⟨_, _, ⟨r₁, qs, ls, ps, _, a₁, ss₁, Ss₁, gs₁, rfl, rfl⟩,
        ⟨r₂, qs, ls, ps, _, a₂, ss₂, Ss₂, gs₂, rfl, rfl⟩, ?_⟩
      refine DesRel.of_obsRel hd Lρ (T'.body I) (hDs T' hT')
        (fun i hi => by rw [hi]; rfl) (fun i D' hi => by rw [hi]; exact ⟨_, rfl⟩)
          (DesRel.atLevels_of_substLevels hd (hS Y T' hT'))
        (fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ hr hcp _ _ =>
          (hob d p q ς ps' Ξ Θ B ψ hpos ts us hτ (fun _ => hcp)
            (fun D' hD' => by rw [← hpos.recursionAt_index, hr] at hD'; cases hD')).resolve_right
            fun ⟨D', hD', _⟩ => by rw [← hpos.recursionAt_index, hr] at hD'; cases hD')
        (fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ D' R hD' hR e hq _ _ => ?_)
      rw [hD'] at hR
      cases hR
      rcases hob d p q ς ps' Ξ Θ B ψ hpos ts us hτ
          (fun hn => by rw [← hpos.recursionAt_index, hD'] at hn; cases hn) (fun _ _ => hq) with
        he | ⟨D'', hD'', v', w', hc, hP'⟩
      · exact TermRel.computed_mono (fun _ _ h => .inl h)
          ((hF D' (Destructors.recursionAt_mem hD')).of_validEqTerm (Whnf.inst ..).computes
            (by rw [Destructors.Pos.obsSubstOf_def, e] at he; exact he))
      · rw [← hpos.recursionAt_index, hD'] at hD''
        cases hD''
        obtain ⟨hv', hw'⟩ := hc hs
        rcases hP' with hP' | ⟨hq, -⟩
        · exact ⟨v', w', hv', hw', .inr hP'⟩
        · exact nomatch hs.symm.trans hq
    have hrel : CodataType.blockRel decl.codataTypes S T.name v w :=
      CodataType.blockRel_coind hmono hcons hvw
    have hU' : (levelRel sig ι (decl.sortAt I L).level.closedValue).univ
        (.inst T.name qs ls ps a₁) (CodataType.blockRel decl.codataTypes S T.name) :=
      levelRel_univ_iff.2 (hU T hT).1
    obtain ⟨r₁, r₂, ss₁, ss₂, Ss₁, Ss₂, gs₁, gs₂, rfl, rfl, -⟩ := hP T hT v w hvw
    have hct : ∀ (r : Grade) (a : InstanceArgs 0 [] decl.scope) (ss : Terms 0 [])
        (Ss : States 0 []) (gs : DestructorBranches 0 []),
        Computesι sig ι (.corec r T.name qs ls ps a ss Ss gs)
          (.corec r T.name qs ls ps a ss Ss gs) :=
      fun _ _ _ _ _ => (Whnf.corec ..).computes
    refine ⟨(ValidEqTerm₀.univType hI).left,
      fun _ => ⟨_, _, _, _, hw, hct _ _ _ _ _, hct _ _ _ _ _, .univ _ hU', hrel⟩,
      fun hp => (Computesι.not_computesToProp hd hw hU' hp).elim⟩
  · rw [TypeDeclaration.sortAt, Universe.substLevels, hs] at hI
    obtain ⟨S, hS, hPr⟩ := hv.codataPropRel hd hdecl hqp hl hadm has hs
    have hmono := CodataType.BlockTruthMono.of_desRel hd hS
    let Y : Name → Prop := fun D' => CodataType.blockTruth decl.codataTypes S D' ∨ ∃ a b, P D' a b
    have hF : ∀ D', D' ∈ decl.names → FieldRel sig ι (decl.sortAt I L).level.closedValue
        (fun m _ => levelRel sig ι m) .prop (blockInst D')
        (fun _ _ => CodataType.blockTruth decl.codataTypes S D') := fun D' hD' => by
      obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT hD'
      exact FieldRel.blockInstance_atLevels hd hqp hl (.prop (hPr T' hT').1)
    have hcons : ∀ T' ∈ decl.codataTypes, (∃ a b, P T'.name a b) → (S Y T').truth := by
      intro T' hT' ⟨a, b, hab⟩
      obtain ⟨r₁, r₂, ss₁, ss₂, Ss₁, Ss₂, gs₁, gs₂, rfl, rfl, hob⟩ := pair_obs T' hT' a b hab
      have hS₁ := DesRel.of_obsRel hd Lρ (T'.body I) (hDs T' hT')
        (fun i hi => by rw [hi]; rfl) (fun i D' hi => by rw [hi]; exact ⟨_, rfl⟩)
        (DesRel.atLevels_of_substLevels hd (hS Y T' hT'))
        (fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ hr hcp _ _ =>
          (hob d p q ς ps' Ξ Θ B ψ hpos ts us hτ (fun _ => hcp)
            (fun D' hD' => by rw [← hpos.recursionAt_index, hr] at hD'; cases hD')).resolve_right
            fun ⟨D', hD', _⟩ => by rw [← hpos.recursionAt_index, hr] at hD'; cases hD')
        (fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ D' R hD' hR e hq _ _ => by
          rw [hD'] at hR
          cases hR
          rcases hob d p q ς ps' Ξ Θ B ψ hpos ts us hτ
              (fun hn => by rw [← hpos.recursionAt_index, hD'] at hn; cases hn)
              (fun _ _ => hq) with
            he | ⟨D'', hD'', v', w', -, hP' | ⟨-, he⟩⟩
          · exact .inl ((hF D' (Destructors.recursionAt_mem hD')).of_validEqTerm
              (Whnf.inst ..).computes
              (by rw [Destructors.Pos.obsSubstOf_def, e] at he; exact he))
          · rw [← hpos.recursionAt_index, hD'] at hD''
            cases hD''
            exact .inr ⟨v', w', hP'⟩
          · exact .inl ((hF D' (Destructors.recursionAt_mem hD')).of_validEqTerm
              (Whnf.inst ..).computes
              (by rw [Destructors.Pos.obsSubstOf_def, e] at he; exact he)))
      have hSp := DesRel.isPer hd (levelRel_isPer_lt hd _) (fun i x hx => by
        cases hr : (T'.body I).recursionAt decl.names i with
        | none => rw [hr] at hx; cases hx
        | some D => rw [hr] at hx; cases hx; exact ⟨id, fun h _ => h⟩)
        (DesRel.atLevels_of_substLevels hd (hS Y T' hT'))
      exact ⟨_, hSp.left hS₁⟩
    have htrue : CodataType.blockTruth decl.codataTypes S T.name :=
      CodataType.blockTruth_coind hmono (B := fun D' => ∃ a b, P D' a b) hcons ⟨v, w, hvw⟩
    have hP' : (levelRel sig ι (decl.sortAt I L).level.closedValue).prop
        (.inst T.name qs ls ps a₁) (CodataType.blockTruth decl.codataTypes S T.name) :=
      levelRel_prop_iff.2 (hPr T hT).1
    refine ⟨(ValidEqTerm₀.propType hI).left, fun hn => absurd ⟨_, hw, _, _, hP'⟩ hn,
      fun _ => ⟨_, fun _ _ => CodataType.blockTruth decl.codataTypes S T.name, hw,
        .prop _ _ hP' fun _ _ => .rfl, htrue⟩⟩

theorem Destructors.Pos.obsSubstOf_corecAt {k' : Nat} {Γ Δ : Scope} {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps₁} {B : Term k' (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length}
    (hpos : ds.Pos d p q ς Ξ Θ B ψ) (σ : Subst 0 [] Γ) (r : Grade) (D : Name) (qs : List Quality)
    (ls : List (Level 0)) (ps : List Grade) (as : InstanceArgs 0 Γ Δ) (Ss : States 0 Γ)
    (gs : DestructorBranches 0 Γ) {ps' : List Parameter} (ss : Args 0 [] ps')
    (hΔ : ∀ {a} (x : Var Δ a), ((as.rename (Ren.weakenN ps'.length)).toSubst x).subst
        (Subst.liftN a.params.length (Subst.append σ ss.toSubst)) = (as.subst σ).toSubst x) :
    ∀ {a} (x : Var Ξ a),
      (hpos.obsSubstOf D qs ls ps (as.rename (Ren.weakenN ps'.length))
        (Term.corecAt r D qs ls ps as Ss gs ps') x).subst
        (Subst.liftN a.params.length (Subst.append σ ss.toSubst)) =
      hpos.obsSubstOf D qs ls ps (as.subst σ)
        (Term.corec r D qs ls ps (as.subst σ) ss.terms (Ss.subst σ) (gs.subst σ)) x :=
  hpos.obsSubst_subst (Subst.append σ ss.toSubst) (fun d' ps'' => by
    rw [Term.observation_subst, Term.corecAt_subst_append,
      InstanceArgs.subst_rename_of (α := Ren.weakenN ps'.length) (θ' := σ)
        (fun y => Subst.append_weakenN σ ss.toSubst y)])
    hΔ

theorem InstanceArgs.toSubst_rename_subst_append {Γ Δ : Scope} (σ : Subst 0 [] Γ)
    (as : InstanceArgs 0 Γ Δ) {ps' : List Parameter} (ss : Args 0 [] ps') {a : Scope.Entry}
    (x : Var Δ a) :
    ((as.rename (Ren.weakenN ps'.length)).toSubst x).subst
        (Subst.liftN a.params.length (Subst.append σ ss.toSubst)) = (as.subst σ).toSubst x := by
  rw [InstanceArgs.toSubst_subst,
    InstanceArgs.subst_rename_of (α := Ren.weakenN ps'.length) (θ' := σ)
      (fun y => Subst.append_weakenN σ ss.toSubst y)]

/-- An observation of a corecursor steps to the branch of its destructor, when the block records the
result of the destructor in a universe at the instance of the corecursor. -/
theorem Red.beta_corec (hd : sig.Distinct) {Γ : Scope} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h₀ : sig.HasCodataType T.name decl T) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    {as : InstanceArgs 0 Γ decl.scope} {r : Grade}
    {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ} {h' i : Nat} {d : Name}
    (hi : decl.codataCases[i]? = some (h', T, d)) {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
    {ψ : ResultOwnership Grade ps₁.length} (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
    (hκ : hpos.sort.quality = .type)
    {ps' : List Parameter} {g : Term 0 ((Γ.extend ps'.length).extend ps₁.length)}
    (hg : gs.get i = some ⟨0, ps'.length, ps₁.length, g⟩) (σ : Subst 0 [] Γ)
    (ss : Args 0 [] ps') (ts : Args 0 [] ps₁) {Δ' : Scope} {D' : Name} {qs' : List Quality}
    {ls' : List (Level 0)} {ps'' : List Grade} {as' : InstanceArgs 0 [] Δ'} :
    Red (sig.interpret ι)
      (.obs D' qs' ls' ps'' as' (.corec r T.name qs ls ps (as.subst σ) ss.terms (Ss.subst σ)
        (gs.subst σ)) d ts.terms)
      (Term.observed decl.names (B.blockName decl.names) r qs ls ps (as.subst σ) (Ss.subst σ)
        (gs.subst σ) ((decl.sort hqp.inst).substLevels (ls.getFin hl))
        (ψ.constant.getD .unrestrictedUnrestricted)
        (g.subst (Subst.append (Subst.append σ ss.toSubst) ts.toSubst))) := by
  rw [← hpos.resultName decl.names (hd.destructors_nodup h₀),
    ← hpos.resultConstant (hd.destructors_nodup h₀)]
  exact .beta (List.mem_map_of_mem (f := Entry.interpret ι) h₀.1) hi rfl hqp hl
    (DestructorBranches.get_subst σ hg) (Term.instantiateTerms₂_subst_append σ g _ _)
    (hpos.resultSort (hd.destructors_nodup h₀)) hκ

theorem Term.branchResult_corecAt {Γ : Scope} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
    {hl : ls.length = decl.levels}
    {as : InstanceArgs 0 Γ decl.scope} {r : Grade} {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ}
    {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ) (κ : Universe 0) (χ : Grade)
    (σ : Subst 0 [] Γ) {ps' : List Parameter} (ss : Args 0 [] ps') (ts : Args 0 [] ps₁) :
    (Term.branchResult decl.names B κ r χ
        ((Ss.rename (Ren.weakenN ps'.length)).rename (Ren.weakenN ps₁.length))
        ((B.substLevels (ls.getFin hl)).subst (Subst.liftN _
          (hpos.obsSubstOf T.name qs ls ps (as.rename (Ren.weakenN ps'.length))
            (Term.corecAt r T.name qs ls ps as Ss gs ps'))))).subst
      (Subst.append (Subst.append σ ss.toSubst) ts.toSubst) =
    Term.branchResult decl.names B κ r χ (Ss.subst σ)
      ((B.substLevels (ls.getFin hl)).subst (Subst.append
        (hpos.obsSubstOf T.name qs ls ps (as.subst σ)
          (Term.corec r T.name qs ls ps (as.subst σ) ss.terms (Ss.subst σ) (gs.subst σ)))
        ts.toSubst)) := by
  have hc := fun (a : Scope.Entry) (x : Var Ξ a) =>
    hpos.obsSubstOf_corecAt σ r T.name qs ls ps as Ss gs ss
      (InstanceArgs.toSubst_rename_subst_append σ as ss) x
  have hS : ((Ss.rename (Ren.weakenN ps'.length)).rename (Ren.weakenN ps₁.length)).subst
      (Subst.append (Subst.append σ ss.toSubst) ts.toSubst) = Ss.subst σ := by
    rw [States.subst_rename_of (α := Ren.weakenN ps₁.length)
        (θ' := Subst.append σ ss.toSubst) (fun y => Subst.append_weakenN _ ts.toSubst y),
      States.subst_rename_of (α := Ren.weakenN ps'.length) (θ' := σ)
        (fun y => Subst.append_weakenN σ ss.toSubst y)]
  rw [Term.branchResult_subst, hS, ← Term.subst_append,
    Term.subst_subst_of (Subst.liftN_subst_of _ (fun x => hc _ x)), Term.subst_append]

theorem ValidEqTerm₀.corecBranch {Γ : Scope} {ctx : Context 0 Γ} {decl : TypeDeclaration}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {hqp : Instance.AsMany decl.sorts decl.grades qs ps}
    {hl : ls.length = decl.levels}
    {as : InstanceArgs 0 Γ decl.scope} {r : Grade} {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ}
    {ps' : List Parameter} {S : Telescope 0 Γ ps'} {d : Name} {p q ς : Grade}
    {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length}
    (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
    {g₁ g₂ : Term 0 ((Γ.extend ps'.length).extend ps₁.length)}
    (hgv : ValidEqTermΓ sig ι ((ctx.append S).append ((Θ.substLevels (ls.getFin hl)).subst
      (hpos.obsSubstOf T.name qs ls ps (as.rename (Ren.weakenN ps'.length))
        (Term.corecAt r T.name qs ls ps as Ss gs ps'))))
      g₁ g₂
      (Term.branchResult decl.names B
        ((decl.sort hqp.inst).substLevels (ls.getFin hl)) r
        (ψ.constant.getD .unrestrictedUnrestricted)
        ((Ss.rename (Ren.weakenN ps'.length)).rename (Ren.weakenN ps₁.length))
        ((B.substLevels (ls.getFin hl)).subst (Subst.liftN _
          (hpos.obsSubstOf T.name qs ls ps (as.rename (Ren.weakenN ps'.length))
            (Term.corecAt r T.name qs ls ps as Ss gs ps'))))))
    {σ₁ σ₂ : Subst 0 [] Γ} (hσ : EqSubst sig ι ctx σ₁ σ₂) {ss₁ ss₂ : Args 0 [] ps'}
    (hss : EqSubst sig ι (Context.empty.append (S.subst σ₁)) ss₁.toSubst ss₂.toSubst)
    {ts us : Args 0 [] ps₁}
    (hts : EqSubst sig ι (Context.empty.append ((Θ.substLevels (ls.getFin hl)).subst
      (hpos.obsSubstOf T.name qs ls ps (as.subst σ₁)
        (Term.corec r T.name qs ls ps (as.subst σ₁) ss₁.terms (Ss.subst σ₁) (gs.subst σ₁)))))
      ts.toSubst us.toSubst) :
    ValidEqTerm₀ sig ι (g₁.subst (Subst.append (Subst.append σ₁ ss₁.toSubst) ts.toSubst))
      (g₂.subst (Subst.append (Subst.append σ₂ ss₂.toSubst) us.toSubst))
      (Term.branchResult decl.names B
        ((decl.sort hqp.inst).substLevels (ls.getFin hl)) r
        (ψ.constant.getD .unrestrictedUnrestricted) (Ss.subst σ₁)
        ((B.substLevels (ls.getFin hl)).subst (Subst.append
          (hpos.obsSubstOf T.name qs ls ps (as.subst σ₁)
            (Term.corec r T.name qs ls ps (as.subst σ₁) ss₁.terms (Ss.subst σ₁) (gs.subst σ₁)))
          ts.toSubst))) := by
  have scope_at_state := fun (a : Scope.Entry) (x : Var Ξ a) =>
    hpos.obsSubstOf_corecAt σ₁ r T.name qs ls ps as Ss gs ss₁
      (InstanceArgs.toSubst_rename_subst_append σ₁ as ss₁) x
  have hstate : EqSubst sig ι (ctx.append S) (Subst.append σ₁ ss₁.toSubst)
      (Subst.append σ₂ ss₂.toSubst) :=
    (EqSubst.append_append_iff ctx S _ _ _ _).2 ⟨hσ, hss⟩
  have hτ := (EqSubst.append_append_iff (ctx.append S) _ _ _ _ _).2
    ⟨hstate, by rw [Telescope.subst_subst_of (fun x => scope_at_state _ x)]; exact hts⟩
  have hb := hgv.2 _ _ hτ
  rw [Term.branchResult_corecAt] at hb
  exact hb

/-- The premise of `(corec_≡)` on the branches `gs₁` and `gs₂` of two corecursors, in the meaning at
levels without variables. -/
def CorecBranchesEqValid (sig : Signature) (ι : Interpretation) {Γ : Scope} (ctx : Context 0 Γ)
    (decl : TypeDeclaration) (qs : List Quality) (ls : List (Level 0)) (ps : List Grade)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (as : InstanceArgs 0 Γ decl.scope) (r : Grade) (Ss : States 0 Γ)
    (gs₁ gs₂ : DestructorBranches 0 Γ) : Prop :=
  (∀ i j T' d (ps'' : List Parameter) (S' : Telescope 0 Γ ps''),
    decl.codataCases[i]? = some (j, T', d) → Ss.get j = some ⟨0, ps'', S'⟩ →
    ∀ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
      (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length),
    (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ →
    ∃ g₁ g₂, gs₁.get i = some ⟨0, ps''.length, ps₁.length, g₁⟩ ∧
      gs₂.get i = some ⟨0, ps''.length, ps₁.length, g₂⟩) ∧
  ∀ i j T' d (ps'' : List Parameter) (S' : Telescope 0 Γ ps'') (p q ς : Grade)
    (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
    (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
    (g₁ g₂ : Term 0 ((Γ.extend ps''.length).extend ps₁.length)),
    decl.codataCases[i]? = some (j, T', d) → Ss.get j = some ⟨0, ps'', S'⟩ →
    (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
    gs₁.get i = some ⟨0, ps''.length, ps₁.length, g₁⟩ →
    gs₂.get i = some ⟨0, ps''.length, ps₁.length, g₂⟩ →
    ValidEqTermΓ sig ι ((ctx.append S').append ((Θ.substLevels (ls.getFin hl)).subst
      (hd.obsSubstOf T'.name qs ls ps (as.rename (Ren.weakenN ps''.length))
        (Term.corecAt r T'.name qs ls ps as Ss gs₁ ps''))))
      g₁ g₂
      (Term.branchResult decl.names B
        ((decl.sort hqp.inst).substLevels (ls.getFin hl)) r
        (ψ.constant.getD .unrestrictedUnrestricted)
        ((Ss.rename (Ren.weakenN ps''.length)).rename (Ren.weakenN ps₁.length))
        ((B.substLevels (ls.getFin hl)).subst (Subst.liftN _
          (hd.obsSubstOf T'.name qs ls ps (as.rename (Ren.weakenN ps''.length))
            (Term.corecAt r T'.name qs ls ps as Ss gs₁ ps'')))))

/-- The premise of `(corec)` and of `(β)` on the branches of a corecursor, in the meaning at levels
without variables. -/
def CorecBranchesValid (sig : Signature) (ι : Interpretation) {Γ : Scope} (ctx : Context 0 Γ)
    (decl : TypeDeclaration) (qs : List Quality) (ls : List (Level 0)) (ps : List Grade)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (as : InstanceArgs 0 Γ decl.scope) (r : Grade) (Ss : States 0 Γ) (gs : DestructorBranches 0 Γ) :
    Prop :=
  CorecBranchesEqValid sig ι ctx decl qs ls ps hqp hl as r Ss gs gs

/-- `(corec_≡)` keeps the meaning.

ADE: [`prod-congᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Sigma.agda`. -/
theorem ValidEqTermΓ.corec {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls₁ ls₂ : List (Level 0)}
    {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl₁ : ls₁.length = decl.levels)
    (hl₂ : ls₂.length = decl.levels)
    (hadm : decl.constraint hqp.inst)
    (hpre : (∃ (j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
      (i : Nat) (D' : Name),
      decl.codataTypes[j]? = some T' ∧
      (T'.body hqp.inst).recursionAt decl.names i = some D') → sigT.HasPrelude)
    {as₁ as₂ : InstanceArgs 0 Γ decl.scope}
    (has : ValidEqInstanceArgsΓ sig ι ctx as₁ as₂
      ((decl.params hqp.inst).substLevels (ls₁.getFin hl₁)))
    (hls : ∀ i, ls₁.getFin hl₁ i ≈ ls₂.getFin hl₂ i)
    {r : Grade} {Ss₁ Ss₂ : States 0 Γ} {gs₁ gs₂ : DestructorBranches 0 Γ} {h' : Nat}
    {ps' : List Parameter} {S₁ : Telescope 0 Γ ps'} {ss₁ ss₂ : Args 0 Γ ps'}
    (hh : decl.codataTypes[h']? = some T) (hS₁ : Ss₁.get h' = some ⟨0, ps', S₁⟩)
    (hss : ValidEqArgsΓ sig ι ctx ss₁ ss₂ S₁)
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S₁' S₂' : Telescope 0 Γ ps''),
        Ss₁.get j = some ⟨0, ps'', S₁'⟩ ∧ Ss₂.get j = some ⟨0, ps'', S₂'⟩)
    (hg : CorecBranchesEqValid sig ι ctx decl qs ls₁ ps hqp hl₁ as₁ r Ss₁ gs₁ gs₂) :
    ValidEqTermΓ sig ι ctx (.corec r D qs ls₁ ps as₁ ss₁.terms Ss₁ gs₁)
      (.corec r D qs ls₂ ps as₂ ss₂.terms Ss₂ gs₂) (.inst D qs ls₁ ps as₁) := by
  obtain ⟨h₀, hv⟩ := hent.hasCodataType h
  have hctx := has.1
  have hd := hctx.distinct
  have hD : T.name = D := h.2.2
  subst hD
  have hnd := hd.nodup h₀.1
  have hn := TypeDeclaration.codataTypes_nodup hnd
  have hpre' : (∃ (j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
      (i : Nat) (D' : Name),
      decl.codataTypes[j]? = some T' ∧
      (T'.body hqp.inst).recursionAt decl.names i = some D') → sig.HasPrelude :=
    fun he e he' => (hent e (hpre he e he')).1
  have hcl : ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ →
      ValidEqTerm₀ sig ι
        (.corec r T.name qs ls₁ ps (as₁.subst σ₁) (ss₁.subst σ₁).terms (Ss₁.subst σ₁)
          (gs₁.subst σ₁))
        (.corec r T.name qs ls₁ ps (as₂.subst σ₂) (ss₂.subst σ₂).terms (Ss₂.subst σ₂)
          (gs₂.subst σ₂))
        (.inst T.name qs ls₁ ps (as₁.subst σ₁)) := fun σ₁ σ₂ hσ => by
    let corecPairs : Name → TermRel := fun D' v w =>
      ∃ (j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (ps'' : List Parameter) (S' : Telescope 0 Γ ps'') (ts₁ ts₂ : Args 0 [] ps''),
        decl.codataTypes[j]? = some T' ∧ T'.name = D' ∧ Ss₁.get j = some ⟨0, ps'', S'⟩ ∧
        EqSubst sig ι (Context.empty.append (S'.subst σ₁)) ts₁.toSubst ts₂.toSubst ∧
        v = .corec r D' qs ls₁ ps (as₁.subst σ₁) ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁) ∧
        w = .corec r D' qs ls₁ ps (as₂.subst σ₂) ts₂.terms (Ss₂.subst σ₂) (gs₂.subst σ₂)
    refine ValidEqTerm₀.corec hd h₀.1 hv hqp hl₁ hadm (has.2 σ₁ σ₂ hσ) corecPairs ?_
      (List.mem_of_getElem? hh)
      ⟨h', T, ps', S₁, ss₁.subst σ₁, ss₂.subst σ₂, hh, rfl, hS₁, hss.2 σ₁ σ₂ hσ, rfl, rfl⟩
    rintro T' hT' v w ⟨j, T'', ps'', S', ts₁, ts₂, hj, hn', hSj, hts, rfl, rfl⟩
    cases List.eq_of_nodup_map hn (List.mem_of_getElem? hj) hT' hn'
    refine ⟨r, r, ts₁.terms, ts₂.terms, Ss₁.subst σ₁, Ss₂.subst σ₂, gs₁.subst σ₁, gs₂.subst σ₂,
      rfl, rfl, fun d p q ς ps₁ Ξ Θ B ψ hpos bs₁ bs₂ hbs hcp hrq => ?_⟩
    have h₀' : sig.HasCodataType T'.name decl T' := ⟨h₀.1, List.mem_of_getElem? hj, rfl⟩
    have hmem := TypeDeclaration.mem_codataCases_of hj hpos.mem
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
    obtain ⟨g₁, g₂, hg₁, hg₂⟩ := hg.1 i j T' d ps'' S' hi hSj p q ς ps₁ Ξ Θ B ψ hpos
    have hb := ValidEqTerm₀.corecBranch hpos
      (hg.2 i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g₁ g₂ hi hSj hpos hg₁ hg₂) hσ hts hbs
    have hred₁ := fun hκ => Red.beta_corec (ι := ι) hd h₀' hqp hl₁ hi hpos hκ hg₁ σ₁ ts₁ bs₁
      (D' := T'.name) (qs' := qs) (ls' := ls₁) (ps'' := ps) (as' := as₁.subst σ₁)
      (as := as₁) (Ss := Ss₁) (r := r)
    have hred₂ := fun hκ => Red.beta_corec (ι := ι) hd h₀' hqp hl₁ hi hpos hκ hg₂ σ₂ ts₂ bs₂
      (D' := T'.name) (qs' := qs) (ls' := ls₁) (ps'' := ps) (as' := as₂.subst σ₂)
      (as := as₂) (Ss := Ss₂) (r := r)
    cases hbn : B.blockName decl.names with
    | none =>
      simp only [Term.branchResult, hbn] at hb
      simp only [Term.observed, hbn] at hred₁ hred₂
      cases hq : hpos.sort.quality
      · exact .inl (((ValidEqTerm₀.red_iff hd (hred₂ hq)).2
          ((ValidEqTerm₀.red_iff hd (hred₁ hq)).2 hb).symm).symm)
      · exact .inl (hb.prop_any hd (hcp hbn hq))
    | some D'' =>
      have hq := hrq D'' hbn
      obtain ⟨T₃, hT₃, rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT' (Term.blockName_mem hbn)
      obtain ⟨j₃, hj₃⟩ := List.mem_iff_getElem?.1 hT₃
      obtain ⟨ps₃, S₃, S₃', hS₃, hS₃'⟩ := hSs j₃ T₃ hj₃
      have hpr : sig.HasPrelude := hpre' ⟨j, T', hpos.index, T₃.name, hj,
        by rw [hpos.recursionAt_index]; exact hbn⟩
      have hst₁ : (Ss₁.subst σ₁).stateOf decl.names T₃.name =
          some ⟨ps₃, S₃.subst σ₁, Ss₁.sorts j₃⟩ := by
        rw [States.stateOf_subst, States.stateOf_of_get hnd hj₃ hS₃]
        rfl
      have hst₂ : (Ss₂.subst σ₂).stateOf decl.names T₃.name =
          some ⟨ps₃, S₃'.subst σ₂, Ss₂.sorts j₃⟩ := by
        rw [States.stateOf_subst, States.stateOf_of_get hnd hj₃ hS₃']
        rfl
      simp only [Term.branchResult, hbn, hst₁] at hb
      simp only [Term.observed, hbn, hst₁, hst₂] at hred₁ hred₂
      rcases ValidEqTerm₀.positions_inv hpr hb with
        ⟨x₁, x₂, ⟨_, _, _, _, _, hx₁⟩, ⟨_, _, _, _, _, hx₂⟩, hx⟩ |
        ⟨t₁, t₂, ⟨_, _, _, _, _, ht₁⟩, ⟨_, _, _, _, _, ht₂⟩, ht⟩
      · obtain ⟨us₁, us₂, hp₁, hp₂, hus⟩ := ValidEqTerm₀.pack_inv hpr _ _ _ hx
        exact .inr ⟨T₃.name, rfl, _, _, fun hs =>
          ⟨⟨.step (hred₁ (hq.trans hs)) (RedStar.resume_next hpr hx₁.1 us₁ hp₁ hs),
              .corec _ _ _ _ _ _ _ _ _⟩,
            ⟨.step (hred₂ (hq.trans hs)) (RedStar.resume_next hpr hx₂.1 us₂ hp₂ hs),
              .corec _ _ _ _ _ _ _ _ _⟩⟩,
          .inl ⟨j₃, T₃, ps₃, S₃, us₁, us₂, hj₃, rfl, hS₃, hus, rfl, rfl⟩⟩
      · cases hs : (decl.sort hqp.inst).quality
        · exact .inl (((ValidEqTerm₀.redStar_iff hd
            (.step (hred₂ (hq.trans hs)) (RedStar.resume_done hpr ht₂.1 hs))).2
            ((ValidEqTerm₀.redStar_iff hd
              (.step (hred₁ (hq.trans hs)) (RedStar.resume_done hpr ht₁.1 hs))).2
              ht).symm).symm)
        · exact .inr ⟨T₃.name, rfl, t₁, t₂, nofun, .inr ⟨rfl, ht⟩⟩
  refine ⟨⟨hctx, fun σ₁ σ₂ hσ => ?_⟩, fun σ₁ σ₂ hσ => ?_⟩
  · have hI := (ValidEqTerm₀.instCodata hd h₀ hv hqp hl₁ hadm (has.2 σ₁ σ₂ hσ)).trans
      (ValidEqTerm₀.instCodata hd h₀ hv hqp hl₁ hadm (has.2 σ₂ σ₂ (hσ.right hctx))).symm
    show ValidEqType₀ sig ι (.inst T.name qs ls₁ ps (as₁.subst σ₁))
      (.inst T.name qs ls₁ ps (as₁.subst σ₂))
    revert hI
    rw [TypeDeclaration.sortAt, Universe.substLevels]
    cases (decl.sort hqp.inst).quality
    · exact ValidEqTerm₀.univType
    · exact ValidEqTerm₀.propType
  · rw [Term.corec_subst, Term.corec_subst]
    exact (hcl σ₁ σ₂ hσ).levelEquiv (Term.LevelEquiv.refl _)
      (.corec r T.name qs ps (Level.ListEquiv.of_getFin hl₁ hl₂ hls)
        (InstanceArgs.LevelEquiv.refl _) (Terms.LevelEquiv.refl _) (States.LevelEquiv.refl _)
        (DestructorBranches.LevelEquiv.refl _))
      (Term.LevelEquiv.refl _)

/-- `(corec)` keeps the meaning. -/
theorem ValidTermΓ.corec {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst)
    (hpre : (∃ (j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
      (i : Nat) (D' : Name),
      decl.codataTypes[j]? = some T' ∧
      (T'.body hqp.inst).recursionAt decl.names i = some D') → sigT.HasPrelude)
    {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      ((decl.params hqp.inst).substLevels (ls.getFin hl)))
    {r : Grade} {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ} {h' : Nat} {ps' : List Parameter}
    {S : Telescope 0 Γ ps'} {ss : Args 0 Γ ps'} (hh : decl.codataTypes[h']? = some T)
    (hS : Ss.get h' = some ⟨0, ps', S⟩) (hss : ValidArgsΓ sig ι ctx ss S)
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S' : Telescope 0 Γ ps''), Ss.get j = some ⟨0, ps'', S'⟩)
    (hg : CorecBranchesValid sig ι ctx decl qs ls ps hqp hl as r Ss gs) :
    ValidTermΓ sig ι ctx (.corec r D qs ls ps as ss.terms Ss gs) (.inst D qs ls ps as) :=
  ValidEqTermΓ.corec hent h hqp hl hl hadm hpre has (fun _ => Level.equivalence.refl _) hh hS
    hss (fun j T' hj => have ⟨ps'', S', hS'⟩ := hSs j T' hj; ⟨ps'', S', S', hS', hS'⟩) hg

/-- `(β)` keeps the meaning.

ADE: [`β-redᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Pi.agda`.

ADE: [`Σ-β₁ᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Sigma/Strong.agda`.

ADE: [`Σ-β₂ᵛ`][ADE], in
`Definition/LogicalRelation/Substitution/Introductions/Sigma/Strong.agda`. -/
theorem ValidEqTermΓ.beta {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst)
    (hpre : (∃ (j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
      (i : Nat) (D' : Name),
      decl.codataTypes[j]? = some T' ∧
      (T'.body hqp.inst).recursionAt decl.names i = some D') → sigT.HasPrelude)
    {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      ((decl.params hqp.inst).substLevels (ls.getFin hl)))
    {r : Grade} {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ} {h' i : Nat} {ps' : List Parameter}
    {S : Telescope 0 Γ ps'} {ss : Args 0 Γ ps'} {d : Name} {p q ς : Grade} {ps₀ : List Parameter}
    {Ξ₀ : Scope} {Θ₀ : Telescope decl.levels Ξ₀ ps₀} {B₀ : Term decl.levels (Ξ₀.extend ps₀.length)}
    {ψ₀ : ResultOwnership Grade ps₀.length} {g : Term 0 ((Γ.extend ps'.length).extend ps₀.length)}
    {bs : Args 0 Γ ps₀} (hh : decl.codataTypes[h']? = some T) (hS : Ss.get h' = some ⟨0, ps', S⟩)
    (hss : ValidArgsΓ sig ι ctx ss S) (hi : decl.codataCases[i]? = some (h', T, d))
    (hpos : (T.body hqp.inst).Pos d p q ς Ξ₀ Θ₀ B₀ ψ₀)
    (hgi : gs.get i = some ⟨0, ps'.length, ps₀.length, g⟩)
    (hbs : ValidArgsΓ sig ι ctx bs ((Θ₀.substLevels (ls.getFin hl)).subst
      (hpos.obsSubstOf D qs ls ps as (Term.corec r D qs ls ps as ss.terms Ss gs))))
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S' : Telescope 0 Γ ps''), Ss.get j = some ⟨0, ps'', S'⟩)
    (hg : CorecBranchesValid sig ι ctx decl qs ls ps hqp hl as r Ss gs) :
    ValidEqTermΓ sig ι ctx (.obs D qs ls ps as (.corec r D qs ls ps as ss.terms Ss gs) d bs.terms)
      (Term.observed decl.names (B₀.blockName decl.names) r qs ls ps as Ss gs
        ((decl.sort hqp.inst).substLevels (ls.getFin hl))
        (ψ₀.constant.getD .unrestrictedUnrestricted)
        ((g.instantiate (bs.rename (Ren.weakenN ps'.length))).instantiate ss))
      (((B₀.substLevels (ls.getFin hl)).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls ps as
          (Term.corec r D qs ls ps as ss.terms Ss gs)))).instantiate bs) := by
  have hc := ValidTermΓ.corec hent h hqp hl hadm hpre has hh hS hss hSs hg
  have hobs := ValidEqTermΓ.obs hent h hqp hl hl hadm hpos has (fun _ => Level.equivalence.refl _)
    hc hbs
  obtain ⟨h₀, hv⟩ := hent.hasCodataType h
  have hctx := has.1
  have hd := hctx.distinct
  have hD : T.name = D := h.2.2
  subst hD
  refine ⟨hobs.1, fun σ₁ σ₂ hσ => ?_⟩
  cases hq : hpos.sort.quality
  case prop =>
    have hσ₁ := hσ.left hctx
    have scope_subst {a} (x : Var Ξ₀ a) := hpos.obsSubstOf_subst σ₁ T.name qs ls ps as
      (.corec r T.name qs ls ps as ss.terms Ss gs) x
    have hbs' := hbs.2 σ₁ σ₁ hσ₁
    rw [Telescope.subst_subst_of scope_subst] at hbs'
    have hp : ComputesToProp sig ι ((((B₀.substLevels (ls.getFin hl)).subst
        (Subst.liftN _ (hpos.obsSubstOf T.name qs ls ps as
          (Term.corec r T.name qs ls ps as ss.terms Ss gs)))).instantiate bs).subst σ₁) := by
      rw [Term.instantiate_subst, Term.subst_subst_of (Subst.liftN_subst_of _ scope_subst)]
      exact (ValidEqTerm₀.obs hd h₀ hv hqp hl hadm hpos (has.2 σ₁ σ₁ hσ₁) (hc.2 σ₁ σ₁ hσ₁)
        hbs').2.2 hq
    exact (hobs.2 σ₁ σ₂ hσ).prop_any hd hp
  have hred := Red.beta_corec (ι := ι) hd h₀ hqp hl hi hpos hq hgi σ₂ (ss.subst σ₂) (bs.subst σ₂)
    (D' := T.name) (qs' := qs) (ls' := ls) (ps'' := ps) (as' := as.subst σ₂) (as := as) (Ss := Ss)
    (r := r)
  rw [← Term.instantiate_instantiate_subst_closed, ← Term.observed_subst] at hred
  have h₁ := hobs.2 σ₁ σ₂ hσ
  simp only [Term.subst, ← Args.terms_subst] at h₁
  have h₂ := ((ValidEqTerm₀.red_iff hd hred).1 h₁.symm).symm
  simp only [Term.subst, ← Args.terms_subst]
  exact h₂

/-! ## Extensionality of the Codata Types

Two terms of an instance of a codata type whose observations are equal, destructor by destructor,
are equal, since the equality of the destructors relates their observations, as it relates those of
two corecursors, and then the observations of the corecursors they compute to, which compute as
theirs.
On a proposition, the observations of the first term, related to themselves, make it true. -/

/-- The pairs of observations that the relation `S` of the destructors relates are those that
compute alike by each destructor whose result is not a proposition.
When a destructor is recursive, the equality of the destructors in the sort `κ` gives its sort, that
of its block, to be a universe when the quality `s` is not that of the propositions. -/
theorem DesRel.obsEquiv (hd : sig.Distinct) {n : Nat} {s : Quality} {κ : Universe 0}
    (hsκ : s = .prop ∨ κ.quality = .type) :
    {rs : Nat → Option TermRel} → {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} →
      {θ : Subst 0 [] Γ} → {S : ObsRel} → {inst : Name → Term 0 Γ} →
      {rs' : Nat → Option Name} → {nested : Nat → Bool} →
      ((∀ i, rs i = none) ∨ ValidEqDestructors₀ sig ι κ inst rs' nested ds θ θ ∧
        ∀ i, rs' i = none → rs i = none) →
      (∀ i R, rs i = some R → ∀ {a a' b b' : Term 0 []},
        (s = .prop ∨ ((∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w) ∧
          ∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w)) → (R a b ↔ R a' b')) →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s rs ds @θ S →
      {f₁ f₂ o₁ o₂ : Observations} → S f₁ f₂ → ObsEquiv sig ι s ds f₁ o₁ →
      ObsEquiv sig ι s ds f₂ o₂ → S o₁ o₂
  | _, _, _, .nil, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by
    cases h
    trivial
  | rs, _, _, .cons (d := d) (ps := ps) p q ς Θ B κ_B ψ ds, θ, _, inst, rs', nested, hm, hRF, h,
      f₁, f₂, o₁, o₂, hS, hf₁, hf₂ => by
    have hRF' : ∀ i R, rs (i + 1) = some R → ∀ {a a' b b' : Term 0 []},
        (s = .prop ∨ ((∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w) ∧
          ∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w)) → (R a b ↔ R a' b') :=
      fun i => hRF (i + 1)
    cases h with
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hΘ F hB hF hκ hBresp G hG hresp =>
      obtain ⟨hA, hGf⟩ := hS
      have hc : ∀ {f o : Observations}, ObsEquiv sig ι s (.cons (d := d) p q ς Θ B κ_B ψ ds) f o →
          κ_B.quality = .prop ∨
            ∀ τ w, Computesι sig ι ((f d ps).subst τ) w ↔ Computesι sig ι ((o d ps).subst τ) w :=
        fun hf => hf.head hκ (by cases κ_B.quality <;> simp)
      have ih := levelRel_isPer_lt (ι := ι) hd n
      have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
      have hFv : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
          ∃ v, FieldRel sig ι n (fun m _ => levelRel sig ι m) κ_B.quality v (F ts.terms) :=
        fun ts hts =>
          have ⟨v, hv⟩ := hB ts hts
          ⟨v, hF ts hts v hv⟩
      have hEp := AbstractionRel.isPer hSp (fun ts hts =>
        have ⟨_, hv⟩ := hFv ts hts
        FieldRel.isPer hd ih hv) hBresp
      have hA' : AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) :=
        (AbstractionRel.congr_computes hSp hFv (by
          rcases hc hf₁ with h₁ | h₁
          · exact .inl h₁
          rcases hc hf₂ with h₂ | h₂
          · exact .inl h₂
          exact .inr ⟨h₁, h₂⟩)).1 hA
      have hff : AbstractionRel SΘ F (f₁ d ps) (f₁ d ps) := hEp.left hA
      have hfo : AbstractionRel SΘ F (f₁ d ps) (o₁ d ps) :=
        (AbstractionRel.congr_computes hSp hFv (by
          rcases hc hf₁ with h₁ | h₁
          · exact .inl h₁
          exact .inr ⟨fun _ _ => .rfl, h₁⟩)).1 hff
      have hT := TelRel.eqSubst_iff_plain hd hΘ
      have hcond : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ)) τ₁ τ₂ →
          ValidEqTerm₀ sig ι ((f₁ d ps).subst τ₁) ((f₁ d ps).subst τ₂)
            (B.subst (Subst.append θ τ₁)) := fun τ₁ τ₂ hτ => by
        obtain ⟨ts, rfl⟩ := Subst.exists_args ps @τ₁
        obtain ⟨us, rfl⟩ := Subst.exists_args ps @τ₂
        have hts := (hT ts us).2 hτ
        have htt := hSp.left hts
        obtain ⟨v, hv⟩ := hB ts htt
        exact (hF ts htt v hv).validEqTerm hd hv (hff ts us hts)
      refine ⟨hA', (hresp _ _ hfo o₁ o₂).1
        (DesRel.obsEquiv hd hsκ (inst := fun D => (inst D).rename Ren.weaken)
          (rs' := fun i => rs' (i + 1)) (nested := fun i => nested (i + 1)) ?_ hRF' (hG _ hff) hGf
          hf₁.tail hf₂.tail)⟩
      rcases hm with hm | ⟨hm, hN⟩
      · exact .inl fun i => hm (i + 1)
      refine .inr ⟨?_, fun i => hN (i + 1)⟩
      obtain ⟨-, hm⟩ := hm.cons_inv
      split at hm
      · exact hm.2 _ _ hcond
      · exact hm.2.2 _ _
    | @recursive _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ R hrs hΘ G hG =>
      obtain ⟨hA, hGf⟩ := hS
      rcases hm with hm | ⟨hm, hN⟩
      · rw [hm 0] at hrs
        cases hrs
      obtain ⟨-, hm⟩ := hm.cons_inv
      split at hm
      · rename_i hr'
        rw [hN 0 hr'] at hrs
        cases hrs
      obtain ⟨-, hκ, hds⟩ := hm
      have hc : ∀ {f o : Observations}, ObsEquiv sig ι s (.cons (d := d) p q ς Θ B κ_B ψ ds) f o →
          s = .prop ∨
            ∀ τ w, Computesι sig ι ((f d ps).subst τ) w ↔ Computesι sig ι ((o d ps).subst τ) w :=
        fun hf => hf.head id (by rw [hκ]; exact hsκ)
      refine ⟨fun ts us hts => (hRF 0 R hrs ?_).1 (hA ts us hts),
        DesRel.obsEquiv hd hsκ (.inr ⟨hds (o₁ d ps) (o₁ d ps), fun i => hN (i + 1)⟩) hRF'
          (hG (o₁ d ps)) hGf hf₁.tail hf₂.tail⟩
      rcases hc hf₁ with h₁ | h₁
      · exact .inl h₁
      rcases hc hf₂ with h₂ | h₂
      · exact .inl h₂
      exact .inr ⟨h₁ _, h₂ _⟩

theorem ValidEqTerm₀.computes_corec (hd : sig.Distinct) {j g k : Nat} {Δ : Scope}
    {Ts : List (CodataType j g k Δ)} {S : (Name → TermRel) → CodataType j g k Δ → ObsRel}
    (hmono : CodataType.BlockMono Ts S)
    {T : CodataType j g k Δ} (hT : T ∈ Ts) {A t u : Term 0 []} {n : Nat}
    (hA : Computesι sig ι A A) (hU : (levelRel sig ι n).univ A (CodataType.blockRel Ts S T.name))
    (ht : ValidEqTerm₀ sig ι t u A) :
    ∃ w o, Computesι sig ι t w ∧ w.CorecObservations T.name o := by
  have hnp := Computesι.not_computesToProp hd hA hU
  obtain ⟨v, w₁, w₂, R, hv, hw₁, -, hR, hrel⟩ := ht.2.1 hnp
  cases Computesι.det hd hA hv
  have hrel' := (HasEq.unique hd hR (.univ _ hU) w₁ w₂).1 hrel
  obtain ⟨o₁, -, hc₁, -, -⟩ := CodataType.blockRel_unfold hmono hT hrel'
  exact ⟨w₁, o₁, hw₁, hc₁⟩

/-- The closed case of `(η_d)`. -/
theorem ValidEqTerm₀.etaObs (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst)
    {as a₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as.toSubst as.toSubst) {t u : Term 0 []}
    (ht : ValidTerm₀ sig ι t (.inst D qs ls ps as)) (hu : ValidTerm₀ sig ι u (.inst D qs ls ps as))
    (hobs : ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
      (ψ : ResultOwnership Grade ps'.length) (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
      (ts us : Args 0 [] ps'),
      EqSubst sig ι (Context.empty.append ((Θ.substLevels (ls.getFin hl)).subst
        (hpos.obsSubstOf D qs ls ps as t))) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι (.obs D qs ls ps as t d ts.terms) (.obs D qs ls ps a₂ u d us.terms)
        ((B.substLevels (ls.getFin hl)).subst (Subst.append
          (hpos.obsSubstOf D qs ls ps as t) ts.toSubst))) :
    ValidEqTerm₀ sig ι t u (.inst D qs ls ps as) := by
  have hI : Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
    (Whnf.inst ..).computes
  obtain ⟨v, -, R, hcv, -, hR, -⟩ := ht.1.2
  cases Computesι.det hd hcv hI
  have hnd := TypeDeclaration.codataTypes_nodup (hd.nodup h.1)
  let L := ls.getFin hl
  let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
  let Lρ : Fin decl.levels → Level 0 := fun i => .ofNat (ρ i)
  let I : Instance decl.sorts decl.grades := hqp.inst
  have hDs := hv.destructorsAtClosedLevels hqp hl hadm has
  have obs_atLevels : ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
      (ψ : ResultOwnership Grade ps'.length) (hpos : (T.body I).Pos d p q ς Ξ Θ B ψ)
      (ts us : Args 0 [] ps'),
      EqSubst sig ι (Context.empty.append ((Θ.substLevels Lρ).subst
        (hpos.obsSubstOf D qs ls ps as t))) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι (((t.observation D qs ls ps as) d ps').subst ts.toSubst)
        (((u.observation D qs ls ps a₂) d ps').subst us.toSubst)
        ((B.substLevels Lρ).subst (Subst.append
          (hpos.obsSubstOf D qs ls ps as t) ts.toSubst)) :=
      fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ => by
    rw [Term.observation_subst_args, Term.observation_subst_args]
    have hτ' := (EqSubst.substLevels_iff_atLevels L Θ (Subst.LevelEquiv.refl _)).2 hτ
    exact (hobs d p q ς ps' Ξ Θ B ψ hpos ts us hτ').levelEquiv (Term.LevelEquiv.refl _)
      (Term.LevelEquiv.refl _) (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _))
  rcases HasEq.instCodata_inv hd h hqp hl hR with ⟨hs, S, hS, rfl⟩ | ⟨hs, S, hS, hRb⟩
  · have hmono := CodataType.BlockMono.of_desRel hd hS
    have hU : ∀ T' ∈ decl.codataTypes, UnivRel sig ι (decl.sortAt I L).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T'.name qs ls ps as)
        (CodataType.blockRel decl.codataTypes S T'.name) := fun T' hT' =>
      .codata ⟨h.1, hT', rfl⟩ hqp hl rfl hs rfl S hS
    have hU₀ : (levelRel sig ι (decl.sortAt I L).level.closedValue).univ
        (.inst D qs ls ps as) (CodataType.blockRel decl.codataTypes S D) :=
      levelRel_univ_iff.2 (.codata h hqp hl rfl hs rfl S hS)
    have hnp := Computesι.not_computesToProp hd hI hU₀
    have hDS := DesRel.atLevels_of_substLevels hd
      (hS (CodataType.blockRel decl.codataTypes S) T h.2.1)
    have hS₁ := DesRel.of_obs hd Lρ (T.body I) (hDs T h.2.1)
      (fun i hi => by rw [hi]; rfl)
      (fun i D' hi => by
        obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes h.2.1
          (Destructors.recursionAt_mem hi)
        rw [hi]
        exact ⟨_, _, rfl, (Whnf.inst ..).computes,
          FieldRel.blockInstance_atLevels hd hqp hl (.univ rfl (hU T' hT'))⟩)
      hDS obs_atLevels
    have hU₁ : (levelRel sig ι (decl.sortAt I L).level.closedValue).univ
        (.inst D qs ls ps as) (CodataType.blockRel decl.codataTypes S T.name) := by
      rw [h.2.2]
      exact hU₀
    obtain ⟨w₁, o₁, hw₁, hc₁⟩ := ValidEqTerm₀.computes_corec hd hmono h.2.1 hI hU₁ ht
    obtain ⟨w₂, o₂, hw₂, hc₂⟩ := ValidEqTerm₀.computes_corec hd hmono h.2.1 hI hU₁ hu
    have hS₂ := DesRel.obsEquiv hd (.inr hs) (.inr ⟨hDs T h.2.1, fun i hi => by rw [hi]; rfl⟩)
      (fun i R' hi => by
        cases hr : (T.body I).recursionAt decl.names i with
        | none => rw [hr] at hi; cases hi
        | some D' =>
          rw [hr] at hi
          cases hi
          obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes h.2.1
            (Destructors.recursionAt_mem hr)
          exact FieldRel.congr_computes (.univ rfl (hU T' hT')))
      hDS hS₁ (ObsEquiv.of_computes hd h hqp Lρ hw₁ hc₁) (ObsEquiv.of_computes hd h hqp Lρ hw₂ hc₂)
    have hrel := CodataType.blockRel_fold hmono hnd h.2.1 ⟨o₁, o₂, hc₁, hc₂, hS₂⟩
    rw [h.2.2] at hrel
    exact ⟨ht.1, fun _ => ⟨_, w₁, w₂, _, hI, hw₁, hw₂, hR, hrel⟩, fun hp => absurd hp hnp⟩
  · have hmono := CodataType.BlockTruthMono.of_desRel hd hS
    have hP : ∀ T' ∈ decl.codataTypes, PropRel sig ι (decl.sortAt I L).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T'.name qs ls ps as)
        (CodataType.blockTruth decl.codataTypes S T'.name) := fun T' hT' =>
      .codata ⟨h.1, hT', rfl⟩ hqp hl rfl hs rfl S hS
    have hP₀ : (levelRel sig ι (decl.sortAt I L).level.closedValue).prop
        (.inst D qs ls ps as) (CodataType.blockTruth decl.codataTypes S D) :=
      levelRel_prop_iff.2 (.codata h hqp hl rfl hs rfl S hS)
    have hDS := DesRel.atLevels_of_substLevels hd
      (hS (CodataType.blockTruth decl.codataTypes S) T h.2.1)
    have hS₁ := DesRel.of_obs hd Lρ (T.body I) (hDs T h.2.1)
      (fun i hi => by rw [hi]; rfl)
      (fun i D' hi => by
        obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes h.2.1
          (Destructors.recursionAt_mem hi)
        rw [hi]
        exact ⟨_, _, rfl, (Whnf.inst ..).computes,
          FieldRel.blockInstance_atLevels hd hqp hl (.prop (hP T' hT'))⟩)
      hDS obs_atLevels
    have hSp := DesRel.isPer hd (levelRel_isPer_lt hd _) (fun i x hx => by
      cases hr : (T.body I).recursionAt decl.names i with
      | none => rw [hr] at hx; cases hx
      | some D => rw [hr] at hx; cases hx; exact ⟨id, fun h _ => h⟩) hDS
    have htrue := CodataType.blockTruth_fold hmono hnd h.2.1 ⟨_, hSp.left hS₁⟩
    rw [h.2.2] at htrue
    exact ⟨ht.1, fun hn => absurd ⟨_, hI, _, _, hP₀⟩ hn,
      fun _ => ⟨_, R, hI, hR, (hRb _ _).2 htrue⟩⟩

/-- `(η_d)` keeps the meaning.

ADE: [`η-eqᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Pi.agda`.

ADE: [`Σ-ηᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Sigma/Strong.agda`.

ADE: [`η-unitᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Unit.agda`. -/
theorem ValidEqTermΓ.etaObs {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst)
    {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      ((decl.params hqp.inst).substLevels (ls.getFin hl))) {t u : Term 0 Γ}
    (ht : ValidTermΓ sig ι ctx t (.inst D qs ls ps as))
    (hu : ValidTermΓ sig ι ctx u (.inst D qs ls ps as))
    (hobs : ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
      (ψ : ResultOwnership Grade ps'.length) (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ),
      ValidEqTermΓ sig ι (ctx.append ((Θ.substLevels (ls.getFin hl)).subst
        (hpos.obsSubstOf D qs ls ps as t)))
        (t.observation D qs ls ps as d ps') (u.observation D qs ls ps as d ps')
        ((B.substLevels (ls.getFin hl)).subst
          (Subst.liftN _ (hpos.obsSubstOf D qs ls ps as t)))) :
    ValidEqTermΓ sig ι ctx t u (.inst D qs ls ps as) := by
  obtain ⟨h', hv⟩ := hent.hasCodataType h
  have hctx := ht.1.1
  have hd := hctx.distinct
  refine ⟨ht.1, fun σ₁ σ₂ hσ => ?_⟩
  have hu' := hu.2 σ₁ σ₂ hσ
  refine ValidEqTerm₀.etaObs (a₂ := as.subst σ₂) hd h' hv hqp hl hadm
    (has.2 σ₁ σ₁ (hσ.left hctx)) (ht.2 σ₁ σ₁ (hσ.left hctx))
    hu'.right
    fun d p q ς ps' Ξ Θ B ψ hpos ts us hτ => ?_
  have scope_subst {a : Scope.Entry} (x : Var Ξ a) := hpos.obsSubstOf_subst σ₁ D qs ls ps as t x
  have hb := (hobs d p q ς ps' Ξ Θ B ψ hpos).2 _ _
    ((EqSubst.append_append_iff ctx _ σ₁ σ₂ ts.toSubst us.toSubst).2
      ⟨hσ, by rw [Telescope.subst_subst_of scope_subst]; exact hτ⟩)
  rw [← Term.subst_append, ← Term.subst_append, ← Term.subst_append, Term.observation_subst,
    Term.observation_subst, Term.observation_subst_args, Term.observation_subst_args,
    Term.subst_subst_of (Subst.liftN_subst_of _ scope_subst), Term.subst_append] at hb
  exact hb

end

end Sic.Core
