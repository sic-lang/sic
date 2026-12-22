module

public import Sic.Core.Resumption.Positivity
public import Sic.Core.Soundness.Corecursors
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Resumption.Substitution
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors.DataMaps
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Recursors.Nested
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Soundness of the Corecursors with Nested Destructors

This module states that the rules `(corec)`, `(corec_≡)` and `(β)` of annex 15 of RFC 36 keep the
meaning of annex 21, as `Sic/Core/Soundness/Corecursors.lean` proves it of the other rules of the
corecursors, when a destructor is nested: its branch gives, below declared types that have a map,
the types of the positions of the states, and its observation resumes them, `Term.Resumed`.
The resumption of two equal terms is related by the equality of the result at its nesting, by
induction on this equality: at a position, the resumption is that of a recursive destructor; at an
instance of a codata type that has a map, the map is a corecursor from the term whose observations
compute as the resumptions of those of the term.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Terms That Compute Alike

Two equal terms stay equal when one of them is replaced by a term that computes alike. -/

/-- A term equal to another stays equal to it when it is replaced by a term that computes alike,
or by any term when the type is a proposition. -/
theorem ValidEqTerm₀.congr_computes (hd : sig.Distinct) {t t' u A : Term 0 []}
    (h : ValidEqTerm₀ sig ι t u A)
    (ht : ComputesToProp sig ι A ∨ ∀ w, Computesι sig ι t w ↔ Computesι sig ι t' w) :
    ValidEqTerm₀ sig ι t' u A := by
  rcases ht with hp | ht
  · exact h.prop_any hd hp
  · refine ⟨h.1, fun hn => ?_, fun hp => ?_⟩
    · obtain ⟨v, w₁, w₂, R, hv, hw₁, hw₂, hR, hw⟩ := h.2.1 hn
      exact ⟨v, w₁, w₂, R, hv, (ht w₁).1 hw₁, hw₂, hR, hw⟩
    · exact (h.prop_any hd hp).2.2 hp

/-- The observations of two equal terms of an instance of a codata type none of whose destructors is
recursive or nested are related by the equality of the destructors of the type at the arguments of
the instance, and compute as the observations that it relates, whatever the instance that the
observations carry. -/
theorem ValidEqTerm₀.relatedObs_plain (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hrec : (T.body hI.inst).Plain decl.names) {a : InstanceArgs 0 [] decl.scope}
    {t₁ t₂ : Term 0 []} (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps a)) :
    ∃ (S : ObsRel) (o₁ o₂ : Observations),
      DesRel sig ι hI.sort.level.closedValue
        (fun m _ => levelRel sig ι m) (decl.sort hI.inst).quality (fun _ => .plain)
        ((T.body hI.inst).substLevels hI.levelSubst) a.toSubst S ∧ S o₁ o₂ ∧
      ∀ {Δ : Scope} (ls' : List (Level 0)) (a' : InstanceArgs 0 [] Δ),
        ObsEquiv sig ι (decl.sort hI.inst).quality
          ((T.body hI.inst).substLevels hI.levelSubst) (t₁.observation D qs ls' ps a') o₁ ∧
        ObsEquiv sig ι (decl.sort hI.inst).quality
          ((T.body hI.inst).substLevels hI.levelSubst) (t₂.observation D qs ls' ps a') o₂ := by
  have hinst : Computesι sig ι (.inst D qs ls ps a) (.inst D qs ls ps a) := (Whnf.inst ..).computes
  obtain ⟨-, v, -, R, hv, -, hR, -, -⟩ := ht.1
  cases Computesι.det hd hinst hv
  -- The form of the equality of the instance tells whether it is a proposition.
  have hrel : (∃ w₁ w₂, Computesι sig ι t₁ w₁ ∧ Computesι sig ι t₂ w₂ ∧ R w₁ w₂) ∨ R t₁ t₂ := by
    cases id hR with
    | univ m hU =>
      have hp : ¬ComputesToProp sig ι (.inst D qs ls ps a) := fun ⟨_, hc, _, _, hb⟩ => by
        cases Computesι.det hd hinst hc
        exact UnivRel.not_prop hd (levelRel_univ_iff.1 hU) (levelRel_prop_iff.1 hb)
      obtain ⟨v', w₁, w₂, R', hv', hw₁, hw₂, hR', hr⟩ := ht.2.1 hp
      cases Computesι.det hd hinst hv'
      exact .inl ⟨w₁, w₂, hw₁, hw₂, (HasEq.unique hd hR' hR _ _).1 hr⟩
    | prop m b hb _ =>
      obtain ⟨v', R', hv', hR', hr⟩ := ht.2.2 ⟨_, hinst, m, b, hb⟩
      cases Computesι.det hd hinst hv'
      exact .inr ((HasEq.unique hd hR' hR _ _).1 hr)
  obtain ⟨E, -, hEA, hcases⟩ := HasEq.instCodata_inv hd h hI hR
  have hn := TypeDeclaration.codataTypes_nodup (hd.nodup h.1)
  have hrs : ∀ {α : Type} (f : Name → α),
      (fun i => ((T.body hI.inst).nestAt decl.names i).map f) = fun _ => .plain :=
    fun f => funext fun i => by
      rw [hrec.nestAt i]
      rfl
  obtain ⟨hdecl, hT, rfl⟩ := h
  rcases hcases with ⟨hq, S, hS, -, -, hm, rfl⟩ | ⟨hq, S, hS, -, -, hm, hRb⟩
  · have hDes := hS _ (Family.gfp_respects (F := CodataType.blockStep decl.codataTypes S)) T hT ls
      hI a hEA
    rw [hrs, ← hq] at hDes
    have hc : ∀ {w₁ w₂ : Term 0 []}, Computesι sig ι t₁ w₁ → Computesι sig ι t₂ w₂ →
        CodataType.blockRel decl.codataTypes E S T.name (.inst T.name qs ls ps a) w₁ w₂ →
        ∃ (S' : ObsRel) (o₁ o₂ : Observations),
          DesRel sig ι hI.sort.level.closedValue
            (fun m _ => levelRel sig ι m) (decl.sort hI.inst).quality (fun _ => .plain)
            ((T.body hI.inst).substLevels hI.levelSubst) a.toSubst S' ∧ S' o₁ o₂ ∧
          ∀ {Δ : Scope} (ls' : List (Level 0)) (a' : InstanceArgs 0 [] Δ),
            ObsEquiv sig ι (decl.sort hI.inst).quality
              ((T.body hI.inst).substLevels hI.levelSubst) (t₁.observation T.name qs ls' ps a')
              o₁ ∧
            ObsEquiv sig ι (decl.sort hI.inst).quality
              ((T.body hI.inst).substLevels hI.levelSubst) (t₂.observation T.name qs ls' ps a')
              o₂ := fun hw₁ hw₂ hr => by
      obtain ⟨o₁, o₂, hc₁, hc₂, ho⟩ := CodataType.blockRel_unfold hm hn hT hEA hr
      exact ⟨_, o₁, o₂, hDes, ho, fun _ _ =>
        ⟨ObsEquiv.of_computes hd ⟨hdecl, hT, rfl⟩ hI.toAsMany _ hw₁ hc₁,
          ObsEquiv.of_computes hd ⟨hdecl, hT, rfl⟩ hI.toAsMany _ hw₂ hc₂⟩⟩
    rcases hrel with ⟨w₁, w₂, hw₁, hw₂, hr⟩ | hr
    · exact hc hw₁ hw₂ hr
    · obtain ⟨o₁, o₂, hc₁, hc₂, -⟩ := CodataType.blockRel_unfold hm hn hT hEA hr
      have hw₁ : Computesι sig ι t₁ t₁ := by
        obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := hc₁
        exact (Whnf.corec ..).computes
      have hw₂ : Computesι sig ι t₂ t₂ := by
        obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := hc₂
        exact (Whnf.corec ..).computes
      exact hc hw₁ hw₂ hr
  · have hDes := hS _ (Family.gfp_respects (F := CodataType.blockTruthStep decl.codataTypes S)) T
      hT ls hI a hEA
    rw [hrs, ← hq] at hDes
    have htr : CodataType.blockTruth decl.codataTypes E S T.name (.inst T.name qs ls ps a) := by
      rcases hrel with ⟨_, _, -, -, hr⟩ | hr
      · exact (hRb _ _).1 hr
      · exact (hRb _ _).1 hr
    obtain ⟨o, ho⟩ := CodataType.blockTruth_unfold hm hn hT hEA htr
    exact ⟨_, o, o, hDes, ho, fun _ _ => ⟨.inl hq, .inl hq⟩⟩

/-! ## Equality of the Destructors, Destructor by Destructor

The equality of the destructors, none of whose results has a position or is recursive, relates the
observations of two terms, by each destructor, at the observations of the first term by the
destructors before it; and the equality of the destructors at a nesting relates two observations
when, at each destructor, the relation of its result relates them, at the observations `f` by the
destructors before it. -/

/-- The observations of two equal terms of a codata type none of whose destructors is recursive or
nested are equal, by each destructor, at the observations of the first term by the destructors
before it. -/
theorem DesRel.at_pos (hd : sig.Distinct) {n : Nat} {s : Quality} {d : Name} {p q ς : Grade}
    {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors 0 Γ ns} → {Ξ : Scope} →
      {Θ : Telescope 0 Ξ ps} → {B : Term 0 (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : ds.Pos d p q ς Ξ Θ B ψ) →
      {rs : Nat → Nest NestLeaf} → (∀ i, rs i = .plain) → {θ : Subst 0 [] Γ} → {S : ObsRel} →
      DesRel sig ι n (fun m _ => levelRel sig ι m) s rs ds @θ S →
      {o₁ o₂ f₁ f₂ : Observations} → S o₁ o₂ → ObsEquiv sig ι s ds f₁ o₁ →
      ObsEquiv sig ι s ds f₂ o₂ → ∀ ts us : Args 0 [] ps,
      EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ))) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst)
        (B.subst (Subst.append (hpos.obsSubst f₁ θ) ts.toSubst))
  | _, _, _, _, _, _, _, .here, _, hN, _, _, h, _, _, _, _, hS, hf₁, hf₂ =>
    (DesRel.head hd h (hN 0) hS hf₁ hf₂).1
  | _, _, _, _, _, _, _, .there hpos, _, hN, _, _, h, _, _, _, _, hS, hf₁, hf₂ =>
    have ⟨_, h', hS'⟩ := (DesRel.head hd h (hN 0) hS hf₁ hf₂).2
    DesRel.at_pos hd hpos (fun i => hN (i + 1)) h' hS' hf₁.tail hf₂.tail

/-- The equality of the destructors at a nesting relates the observations `o₁` and `o₂` when, at
each destructor, the relation of its result at the observations `f` by the destructors before it
relates them at arguments that the equality of its telescope relates, and relates there, when its
result has no position, the observation by `f` to that by `o₁`. -/
theorem NestDesRel.of_positions (hd : sig.Distinct) {n : Nat} {s : Quality} {k' : Nat}
    (L : Fin k' → Level 0) :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k' Γ ns) → {ν : Nesting NestLeaf Γ} →
      {θ : Subst 0 [] Γ} → {S : ObsRel} →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s (fun _ => none) @ν (ds.substLevels L) @θ S
        →
      {o₁ o₂ f : Observations} →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope k' Ξ ps)
        (B : Term k' (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (SΘ : FieldsRel),
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          ((Θ.substLevels L).subst (hpos.obsSubst f θ)) SΘ →
        ∀ (ts us : Args 0 [] ps), SΘ ts.terms us.terms → ∀ F : TermRel,
        NestRel sig ι n (fun m _ => levelRel sig ι m) hpos.sort.quality
          (B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @ν)))
          ((B.substLevels L).subst (Subst.append (hpos.obsSubst f θ) ts.toSubst)) F →
        F ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst) ∧
          (B.nest (fun _ => none) (Nesting.liftN ps.length (hpos.nesting @ν)) = .plain →
            F ((f d ps).subst ts.toSubst) ((o₁ d ps).subst us.toSubst))) →
      S o₁ o₂
  | _, _, .nil, _, _, _, h, _, _, _, _ => by
    cases h
    trivial
  | _, _, .cons (d := d) (ps := ps) p q ς Θ B _ ψ ds, _, θ, _, h, o₁, o₂, f, hv => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    cases h with
    | @cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hν hΘ F hF _ hBresp G hG hresp _ =>
      rw [Term.nest_substLevels] at hν
      have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
      have hEp := AbstractionRel.isPer hSp
        (fun ts hts => NestRel.isPer hd ih .plain (hF ts hts)) hBresp
      have hF' : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
          NestRel sig ι n (fun m _ => levelRel sig ι m) _
            (B.nest (fun _ => none) (Nesting.liftN ps.length _))
            ((B.substLevels L).subst (Subst.append θ ts.toSubst)) (F ts.terms) :=
        fun ts hts => hν ▸ hF ts hts
      have hA : AbstractionRel SΘ F (o₁ d ps) (o₂ d ps) := fun ts us hts =>
        (hv d p q ς ps _ Θ B ψ .here SΘ hΘ ts us hts _ (hF' ts (hSp.left hts))).1
      have hfo : AbstractionRel SΘ F (f d ps) (o₁ d ps) := fun ts us hts =>
        (hv d p q ς ps _ Θ B ψ .here SΘ hΘ ts us hts _ (hF' ts (hSp.left hts))).2 hν
      exact ⟨hA, (hresp _ _ hfo o₁ o₂).1 (NestDesRel.of_positions hd L ds (hG _ (hEp.left hfo))
        fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos))⟩
    | @nested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SΘ hν hΘ F hF _ _ G hG _ =>
      have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
      refine ⟨fun ts us hts => (hv d p q ς ps _ Θ B ψ .here SΘ hΘ ts us hts _ ?_).1,
        NestDesRel.of_positions hd L ds (hG (f d ps))
          fun d' p' q' ς' ps' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps' Ξ' Θ' B' ψ' (.there hpos)⟩
      have h := hF ts (hSp.left hts)
      rw [Term.nest_substLevels] at h
      exact h

/-! ## Resumption of Equal Terms

The resumptions of two equal terms of the type of the branch of a nested destructor are related by
the relation of its result at its nesting, whose positions hold a relation `R` that relates the
resumptions of equal positions, by induction on this relation.
At an instance of a codata type that has a map, the observations of the map compute as the
resumptions of the observations of the term, which the equality of its destructors at the types of
the positions relates, so that the equality of its destructors relates the observations of the
maps, destructor by destructor.
At a proposition the relation holds of any terms, since a proposition holds no instance of a block
of types. -/

/-- Each position of destructors at instantiated levels is the instantiation of a position of the
destructors. -/
@[elab_as_elim]
theorem Destructors.Pos.substLevels_rec {k k' : Nat} (L : Fin k → Level k') {d : Name}
    {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → (ds : Destructors k Γ ns) →
    {motive : (Ξ : Scope) → (Θ : Telescope k' Ξ ps) → (B : Term k' (Ξ.extend ps.length)) →
      (ψ : ResultOwnership Grade ps.length) → (ds.substLevels L).Pos d p q ς Ξ Θ B ψ → Prop} →
    (∀ Ξ Θ B ψ (hpos : ds.Pos d p q ς Ξ Θ B ψ),
      motive Ξ (Θ.substLevels L) (B.substLevels L) ψ (hpos.substLevels L)) →
    ∀ Ξ Θ B ψ (hpos : (ds.substLevels L).Pos d p q ς Ξ Θ B ψ), motive Ξ Θ B ψ hpos
  | _, _, .nil, _, _, _, _, _, _, hpos => by cases hpos
  | _, _, .cons _ _ _ _ _ _ _ ds, motive, h, _, _, _, _, hpos => by
    cases hpos with
    | here => exact h _ _ _ _ .here
    | there hpos =>
      exact Destructors.Pos.substLevels_rec L ds
        (motive := fun Ξ Θ B ψ hp => motive Ξ Θ B ψ (.there hp))
        (fun Ξ Θ B ψ hp => h Ξ Θ B ψ (.there hp)) _ _ _ _ hpos

/-- A type that computes to a type of a sort of propositions computes to a proposition. -/
theorem ValidType₀.computesToProp {A v : Term 0 []} {k : Nat} (hA : ValidType₀ sig ι A)
    (hv : Computesι sig ι A v) (hk : v.IsTypeOfSort sig .prop k) : ComputesToProp sig ι A := by
  obtain ⟨hd, v', _, R, hv', -, hR, -, -⟩ := hA
  cases Computesι.det hd hv hv'
  cases hR with
  | univ _ hU => exact nomatch ((levelRel_univ_iff.1 hU).isTypeOfSort.unique hd hk).1
  | prop m b hb _ => exact ⟨_, hv, m, b, hb⟩

/-! ### Map of a Codata Type

A branch of the map of a codata type binds the parameters that vary and the state `z`, so that at
closed arguments `b̄` that vary and at a term `t` it speaks of the observation of `t` at the
arguments `b̄`. -/

namespace TypeDeclaration.AsMany

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
  (hI : decl.AsMany qs ls ps) (as : InstanceArgs 0 [] decl.scope)
  (bs : Args 0 [] decl.varyingParams) (p : Parameter) (t : Term 0 [])

theorem mapArgs_subst_append :
    (hI.mapArgs as).subst (Subst.append bs.toSubst (Args.cons (p := p) t .nil).toSubst) =
      (as.uniform decl.varying).withVarying bs := by
  let σ₀ : Subst 0 [] [] := fun {_} y => nomatch y
  have h := InstanceArgs.boundVarying_subst_append σ₀ as bs
  rw [InstanceArgs.subst_id_of (fun x => by cases x)] at h
  rw [mapArgs, ← h]
  exact InstanceArgs.subst_rename_of (α := Ren.weakenN 1) (fun y =>
    (Subst.append_weakenN _ _ y).trans (Subst.append_empty σ₀ bs.toSubst y).symm) _

theorem mapObservation_subst_append (c : decl.CodataCase hI.inst) :
    (hI.mapObservation c as).subst (Subst.liftN c.ps₁.length
        (Subst.append bs.toSubst (Args.cons (p := p) t .nil).toSubst)) =
      t.observation c.T'.name qs ls ps ((as.uniform decl.varying).withVarying bs) c.d c.ps₁ := by
  rw [mapObservation, Term.observation_subst, hI.mapArgs_subst_append]
  rfl

theorem mapResult_subst_append (c : decl.CodataCase hI.inst) :
    (hI.mapResult c as).subst (Subst.liftN c.ps₁.length
        (Subst.append bs.toSubst (Args.cons (p := p) t .nil).toSubst)) =
      (c.B.substLevels hI.levelSubst).subst (Subst.liftN _
        (c.hd.obsSubstOf c.T'.name qs ls ps ((as.uniform decl.varying).withVarying bs) t)) := by
  rw [mapResult, Term.subst_subst_of (Subst.liftN_subst_of _ (c.hd.obsSubstOf_subst _ _ _ _ _ _ _)),
    hI.mapArgs_subst_append]
  rfl

end TypeDeclaration.AsMany

section Resumed

variable {names : List Name} {r : Grade} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {κ : Universe 0} {χ : Grade} {Ss₁ Ss₂ : States 0 []}
  {gs₁ gs₂ : DestructorBranches 0 []}

/-- The resumption of a term at an instance of a codata type that has a map is a corecursor of the
type. -/
theorem Term.Resumed.inst_corec (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {ls' : List (Level 0)}
    {ps₀ : List Grade} {Δ : Scope} {as' : InstanceArgs 0 [] Δ} {νs : List (Nest Name)}
    {Ss : States 0 []} {gs : DestructorBranches 0 []} {t w : Term 0 []}
    (hr : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (.inst νs)
      (.inst D qs₀ ls' ps₀ as') t w) :
    ∃ (ts : Terms 0 []) (Ss' : States 0 []) (gs' : DestructorBranches 0 []),
      w = .corec Grade.one D qs₀ ls' ps₀ as' ts Ss' gs' := by
  generalize hA : Term.inst D qs₀ ls' ps₀ as' = A at hr
  cases hr with
  | codata =>
    injection hA with _ hΔ hD hqs hls hps has
    subst hΔ hD hqs hls hps
    cases eq_of_heq has
    exact ⟨_, _, _, rfl⟩
  | data h' =>
    injection hA with _ _ hD
    subst hD
    exact (hd.interpret.not_hasDataType_hasCodataType h' h.interpret).elim

/-- A closed state, weakened then substituted, is itself. -/
theorem States.subst_rename_weakenN_closed {n : Nat} (Ss : States 0 [])
    (τ : Subst 0 [] (Scope.extend [] n)) : (Ss.rename (Ren.weakenN n)).subst τ = Ss := by
  rw [States.subst_rename_of (Ξ := []) (θ' := fun x => by cases x) (fun x => by cases x),
    States.subst_id_of (fun x => by cases x)]

/-- Closed branches, weakened then substituted, are themselves. -/
theorem DestructorBranches.subst_rename_weakenN_closed {n : Nat} (gs : DestructorBranches 0 [])
    (τ : Subst 0 [] (Scope.extend [] n)) : (gs.rename (Ren.weakenN n)).subst τ = gs := by
  rw [DestructorBranches.subst_rename_of (Ξ := []) (θ' := fun x => by cases x)
      (fun x => by cases x),
    DestructorBranches.subst_id_of (fun x => by cases x)]

/-- The resumption `w` of a term `t` at an instance of a codata type that has a map, at a
destructor of the type whose result holds no type of the block: the branch of the map, at the
arguments that vary of the instance and at the state `t`, is a resumption `g` of the observation of
`t` by the destructor, and the observation of `w` computes as `g` when the result is a type of a
quality of the types. -/
theorem Term.Resumed.codata_branch (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {ps₀ : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs₀ ps₀) {ls' : List (Level 0)}
    {as' : InstanceArgs 0 [] decl.scope} {νs : List (Nest Name)} {Ss : States 0 []}
    {gs : DestructorBranches 0 []} {t w : Term 0 []}
    (hr : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss gs (.inst νs)
      (.inst D qs₀ ls' ps₀ as') t w)
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ)
    (hB : B.blockNest decl.names = .plain) :
    ∃ (hI' : decl.AsMany qs₀ ls' ps₀) (g : Term 0 (Scope.extend [] ps'.length)),
      as'.InstancesAt νs ∧
      (∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
        Destructors.Positive (fun _ _ => True) x (T.body hqp.inst)) ∧
      Term.Resumed (sig.interpret ι) names r qs ls ps κ Grade.one
        (Ss.rename (Ren.weakenN ps'.length)) (gs.rename (Ren.weakenN ps'.length))
        (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))))
        ((B.substLevels hI'.levelSubst).subst
          (Subst.liftN _ (hpos.obsSubstOf D qs₀ ls' ps₀ as' t)))
        (t.observation D qs₀ ls' ps₀ (InstanceArgs.positionsIn names κ r Ss νs as') d ps') g ∧
      (hpos.sort.quality = .type → ∀ (us : Args 0 [] ps') v,
        Computesι sig ι ((w.observation D qs₀ ls' ps₀ as' d ps').subst us.toSubst) v ↔
          Computesι sig ι (g.subst us.toSubst) v) := by
  generalize hA : Term.inst D qs₀ ls' ps₀ as' = A at hr
  cases hr with
  | codata h' hI' hin _ hpo _ _ hgs _ _ hgt =>
    injection hA with _ _ hD hqs hls hps has
    subst hD hqs hls hps
    obtain ⟨rfl, hT⟩ := hd.interpret.hasCodataType_unique h.interpret h'
    cases eq_of_heq hT
    cases eq_of_heq has
    obtain ⟨-, hTm, rfl⟩ := id h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hTm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1
      (TypeDeclaration.mem_codataCases_of hj hpos.mem)
    let c : decl.CodataCase hI'.inst := ⟨i, j, T, d, p, q, ς, _, Ξ, Θ, B, ψ, hi, hpos⟩
    obtain ⟨g, hg⟩ := hgs c
    let bs := as'.varying decl.varying
    have hu : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
        x.level < decl.uniformScope.length := fun e x hx => (hpo e x hx).1
    have ebs : ((InstanceArgs.positionsIn names κ r Ss νs as').uniform decl.varying).withVarying
        bs = InstanceArgs.positionsIn names κ r Ss νs as' := by
      rw [show bs = (InstanceArgs.positionsIn names κ r Ss νs as').varying decl.varying from
        (InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu).symm, InstanceArgs.withVarying_split]
    let s : Args 0 [] [⟨Grade.one, Grade.one⟩] := .cons t .nil
    have eSs : ((Ss.rename (Ren.weakenN decl.varyingParams.length)).rename (Ren.weakenN 1)).subst
        (Subst.append bs.toSubst s.toSubst) = Ss :=
      (States.subst_rename_weakenN_append _ s _).trans (States.subst_rename_weakenN_closed _ _)
    have egs : ((gs.rename (Ren.weakenN decl.varyingParams.length)).rename (Ren.weakenN 1)).subst
        (Subst.append bs.toSubst s.toSubst) = gs :=
      (DestructorBranches.subst_rename_weakenN_append _ s _).trans
        (DestructorBranches.subst_rename_weakenN_closed _ _)
    have hr₁ := (hgt c g rfl hB hg).subst (Subst.liftN ps'.length
      (Subst.append bs.toSubst s.toSubst))
    rw [States.subst_liftN_rename_weakenN, DestructorBranches.subst_liftN_rename_weakenN,
      eSs, egs, hI'.mapResult_subst_append as' bs _ t c, hI'.mapObservation_subst_append _ bs _ t c,
      ebs, InstanceArgs.withVarying_split] at hr₁
    refine ⟨hI', _, hin, fun e x hx => (hpo e x hx).2, hr₁, fun hq us v => ?_⟩
    rw [Term.observation_subst_args]
    exact Computesι.red_iff hd (Red.beta_states h hI' hi hpos
      ((hpos.resultNest _ (hd.destructors_nodup h)).trans hB)
      (hpos.resultSort (hd.destructors_nodup h)) hq hg bs
      (InstanceArgs.varyingTerms_varyingParams decl _)
      s us ⟨_, Term.instantiateTerms_terms _ _⟩)
  | data h' =>
    injection hA with _ _ hD
    subst hD
    exact (hd.interpret.not_hasDataType_hasCodataType h' h.interpret).elim

variable (sig ι names r qs ls ps κ χ Ss₁ Ss₂ gs₁ gs₂) in
/-- The resumptions `w₁` and `w₂` of the observations of two terms by a destructor whose result has
the nesting `ν`, at the types `A₁` and `A₂`, of equal observations `x₁` and `x₂` at the types of the
positions: when the result is of the quality `q` of the types, the observations `f₁` and `f₂`
compute as `x₁` and `x₂`, and the observations `o₁` and `o₂` as the resumptions. -/
def ResumedObservation (ν : Nest Name) (A₁ A₂ : Term 0 []) (q : Quality)
    (f₁ f₂ o₁ o₂ : Term 0 []) : Prop :=
  ∃ A₁' A₂' x₁ x₂ w₁ w₂ : Term 0 [], Term.LevelEquiv A₁ A₁' ∧ Term.LevelEquiv A₂ A₂' ∧
    Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss₁ gs₁ ν A₁' x₁ w₁ ∧
    Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss₂ gs₂ ν A₂' x₂ w₂ ∧
    ValidEqTerm₀ sig ι x₁ x₂ (A₁.positionsIn names κ r χ Ss₁ ν) ∧
    (q = .type → (∀ z, Computesι sig ι f₁ z ↔ Computesι sig ι x₁ z) ∧
      (∀ z, Computesι sig ι f₂ z ↔ Computesι sig ι x₂ z) ∧
      (∀ z, Computesι sig ι o₁ z ↔ Computesι sig ι w₁ z) ∧
      ∀ z, Computesι sig ι o₂ z ↔ Computesι sig ι w₂ z)

/-- The type of the positions in a type of a sort of propositions is one too, when the positions
that it holds are related instances of no proposition. -/
theorem ComputesToProp.positionsIn (hd : sig.Distinct) {E : IndexRel (Term 0 [])}
    (hEq : ∀ D A₁ A₂, E D A₁ A₂ → ∀ v k, Computesι sig ι A₁ v → ¬v.IsTypeOfSort sig .prop k)
    {Ss : States 0 []} {ν : Nest Name} {A A₂ : Term 0 []}
    (hP : ν ≠ .plain → NestPos sig ι E .map ν ν A A₂)
    (hA : ValidType₀ sig ι (A.positionsIn names κ r χ Ss ν))
    (hprop : ∃ v k, Computesι sig ι A v ∧ v.IsTypeOfSort sig .prop k) :
    ComputesToProp sig ι (A.positionsIn names κ r χ Ss ν) := by
  obtain ⟨v, k, hv, hk⟩ := hprop
  cases ν with
  | plain =>
    rw [Term.positionsIn] at hA ⊢
    exact hA.computesToProp hv hk
  | direct D =>
    cases hP nofun with
    | direct hE => exact (hEq _ _ _ hE v k hv hk).elim
  | inst νs =>
    cases hP nofun with
    | codata | data =>
      cases Computesι.det hd hv (Whnf.inst ..).computes
      rw [Term.positionsIn] at hA ⊢
      exact hA.computesToProp (Whnf.inst ..).computes hk.inst_args

/-- At an instance of a codata type that has a map, the observations of the maps of two equal terms
by a destructor at equal arguments resume equal observations of the terms, as the premise of
`NestDesRel.resumed` asks at the destructors of the type at the values of their levels. -/
theorem ResumedObservation.codata (hd : sig.Distinct) {E : IndexRel (Term 0 [])}
    (hEq : ∀ D A₁ A₂, E D A₁ A₂ → ∀ v k, Computesι sig ι A₁ v → ¬v.IsTypeOfSort sig .prop k)
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs₀ : List Quality} {ls₀ ls₁ ls₂ : List (Level 0)}
    {ps₀ : List Grade} (hI : decl.AsMany qs₀ ls₀ ps₀) {Lρ : Fin decl.levels → Level 0}
    (hL : ∀ i, Lρ i ≈ hI.levelSubst i) (hls₁ : Level.ListEquiv ls₀ ls₁)
    (hls₂ : Level.ListEquiv ls₀ ls₂) (hrec : (T.body hI.inst).Plain decl.names)
    {as as₂' as₁ as₂ : InstanceArgs 0 [] decl.scope} (has₁ : InstanceArgs.LevelEquiv as as₁)
    (has₂ : InstanceArgs.LevelEquiv as₂' as₂) {νs : List (Nest Name)} {t₁ t₂ w₁ w₂ : Term 0 []}
    (h₁ : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss₁ gs₁ (.inst νs)
      (.inst D qs₀ ls₁ ps₀ as₁) t₁ w₁)
    (h₂ : Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss₂ gs₂ (.inst νs)
      (.inst D qs₀ ls₂ ps₀ as₂) t₂ w₂)
    (ht : ValidEqTerm₀ sig ι t₁ t₂
      (.inst D qs₀ ls₀ ps₀ (InstanceArgs.positionsIn names κ r Ss₁ νs as)))
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ)
    (hqd : hpos.sort.quality = .type → (decl.sort hI.inst).quality = .type)
    (ts us : Args 0 [] ps')
    (hts : EqSubst sig ι (Context.empty.append ((Θ.substLevels Lρ).subst
      ((hpos.substLevels Lρ).obsSubst (t₁.observation D qs₀ ls₁ ps₀ as₁) as.toSubst)))
      ts.toSubst us.toSubst)
    (hprop : (hpos.substLevels Lρ).sort.quality = .prop → ∃ v k,
      Computesι sig ι ((B.substLevels Lρ).subst (Subst.append ((hpos.substLevels Lρ).obsSubst
        (t₁.observation D qs₀ ls₁ ps₀ as₁) as.toSubst) ts.toSubst)) v ∧
        v.IsTypeOfSort sig .prop k)
    (hP : (B.substLevels Lρ).nest (fun _ => none)
        (Nesting.liftN ps'.length ((hpos.substLevels Lρ).nesting (Nesting.ofArgs νs))) ≠ .plain →
      NestPos sig ι E .map
        ((B.substLevels Lρ).nest (fun _ => none)
          (Nesting.liftN ps'.length ((hpos.substLevels Lρ).nesting (Nesting.ofArgs νs))))
        ((B.substLevels Lρ).nest (fun _ => none)
          (Nesting.liftN ps'.length ((hpos.substLevels Lρ).nesting (Nesting.ofArgs νs))))
        ((B.substLevels Lρ).subst (Subst.append ((hpos.substLevels Lρ).obsSubst
          (t₁.observation D qs₀ ls₁ ps₀ as₁) as.toSubst) ts.toSubst))
        ((B.substLevels Lρ).subst (Subst.append ((hpos.substLevels Lρ).obsSubst
          (t₂.observation D qs₀ ls₂ ps₀ as₂) as₂'.toSubst) us.toSubst))) :
    ResumedObservation sig ι names r qs ls ps κ Grade.one Ss₁ Ss₂ gs₁ gs₂
      ((B.substLevels Lρ).nest (fun _ => none)
        (Nesting.liftN ps'.length ((hpos.substLevels Lρ).nesting (Nesting.ofArgs νs))))
      ((B.substLevels Lρ).subst (Subst.append ((hpos.substLevels Lρ).obsSubst
        (t₁.observation D qs₀ ls₁ ps₀ as₁) as.toSubst) ts.toSubst))
      ((B.substLevels Lρ).subst (Subst.append ((hpos.substLevels Lρ).obsSubst
        (t₂.observation D qs₀ ls₂ ps₀ as₂) as₂'.toSubst) us.toSubst))
      (hpos.substLevels Lρ).sort.quality
      ((t₁.observation D qs₀ ls₁ ps₀ as₁ d ps').subst ts.toSubst)
      ((t₂.observation D qs₀ ls₂ ps₀ as₂ d ps').subst us.toSubst)
      ((w₁.observation D qs₀ ls₁ ps₀ as₁ d ps').subst ts.toSubst)
      ((w₂.observation D qs₀ ls₂ ps₀ as₂ d ps').subst us.toSubst) := by
  -- The position at the levels `Lρ` reads as the position.
  have eσ : ∀ (f : Observations) (θ : Subst 0 [] decl.scope),
      @Eq (Subst 0 [] Ξ) ((hpos.substLevels Lρ).obsSubst f θ) (hpos.obsSubst f θ) := fun f θ =>
    funext fun {_} => funext fun x => hpos.obsSubst_posSubstLevels Lρ f θ x
  have eq : (hpos.substLevels Lρ).sort.quality = hpos.sort.quality :=
    congrArg Universe.quality (hpos.sort_substLevels Lρ)
  simp only [eσ, hpos.nesting_substLevels, Term.nest_substLevels, eq] at hts hprop hP ⊢
  obtain ⟨-, -, hD⟩ := id h
  subst hD
  -- The levels of the three instances.
  have hI₁ := hI.levelEquiv hls₁
  have hI₂ := hI.levelEquiv hls₂
  have hL₁ : ∀ i, Lρ i ≈ hI₁.levelSubst i :=
    fun i => Level.equivalence.trans (hL i) (hls₁.getFin hI.levels hI₁.levels i)
  have hL₂ : ∀ i, Lρ i ≈ hI₂.levelSubst i :=
    fun i => Level.equivalence.trans (hL i) (hls₂.getFin hI.levels hI₂.levels i)
  -- The resumptions of the observations of the terms, as which those of the maps compute.
  have hBpl := hrec.pos hpos
  obtain ⟨_, g₁, hin₁, hpo, hr₁, hw₁⟩ := h₁.codata_branch hd h hI.toAsMany hpos hBpl
  obtain ⟨_, g₂, -, -, hr₂, hw₂⟩ := h₂.codata_branch hd h hI.toAsMany hpos hBpl
  have hin : as.InstancesAt νs := has₁.symm.instancesAt hin₁
  have hr₁' := hr₁.subst ts.toSubst
  have hr₂' := hr₂.subst us.toSubst
  rw [States.subst_rename_weakenN_closed, DestructorBranches.subst_rename_weakenN_closed,
    Term.subst_append] at hr₁' hr₂'
  -- The equal observations of the terms, at the arguments with the types of the positions.
  obtain ⟨S', o₁', o₂', hDes, hSo, hobs⟩ := ValidEqTerm₀.relatedObs_plain hd h hI hrec ht
  have eσ₀ : ∀ (f : Observations) (θ : Subst 0 [] decl.scope),
      @Eq (Subst 0 [] Ξ) ((hpos.substLevels hI.levelSubst).obsSubst f θ) (hpos.obsSubst f θ) :=
    fun f θ => funext fun {_} => funext fun x => hpos.obsSubst_posSubstLevels _ f θ x
  have hts₀ : EqSubst sig ι (Context.empty.append (((Θ.substLevels hI.levelSubst).subst
      ((hpos.substLevels hI.levelSubst).obsSubst (t₁.observation T.name qs₀ ls₁ ps₀ as₁)
        (InstanceArgs.positionsIn names κ r Ss₁ νs as).toSubst)))) ts.toSubst us.toSubst := by
    rw [eσ₀, hpos.telescope_positionsIn hpo _ _ Ss₁ hin]
    exact EqSubst.levelEquiv (Context.LevelEquiv.append .empty
      (Telescope.LevelEquiv.subst (Subst.LevelEquiv.refl _)
        (Telescope.substLevels_levelEquiv hL Θ))) hts
  have hx₀ := DesRel.at_pos hd (hpos.substLevels hI.levelSubst) (fun _ => rfl) hDes hSo
    (hobs ls₁ as₁).1 (hobs ls₂ as₂).2 ts us hts₀
  rw [eσ₀] at hx₀
  -- The types of the positions of the result.
  have hA₁ : Term.LevelEquiv
      ((B.substLevels Lρ).subst (Subst.append
        (hpos.obsSubst (t₁.observation T.name qs₀ ls₁ ps₀ as₁) as.toSubst) ts.toSubst))
      ((B.substLevels hI₁.levelSubst).subst
        (Subst.append (hpos.obsSubstOf T.name qs₀ ls₁ ps₀ as₁ t₁) ts.toSubst)) :=
    Term.LevelEquiv.subst (Subst.LevelEquiv.append (Destructors.Pos.obsSubst_levelEquiv
      (fun _ _ => Term.LevelEquiv.refl _) hpos has₁.toSubst) (Subst.LevelEquiv.refl _))
      (Term.substLevels_levelEquiv hL₁ B)
  have hA₂ : Term.LevelEquiv
      ((B.substLevels Lρ).subst (Subst.append
        (hpos.obsSubst (t₂.observation T.name qs₀ ls₂ ps₀ as₂) as₂'.toSubst) us.toSubst))
      ((B.substLevels hI₂.levelSubst).subst
        (Subst.append (hpos.obsSubstOf T.name qs₀ ls₂ ps₀ as₂ t₂) us.toSubst)) :=
    Term.LevelEquiv.subst (Subst.LevelEquiv.append (Destructors.Pos.obsSubst_levelEquiv
      (fun _ _ => Term.LevelEquiv.refl _) hpos has₂.toSubst) (Subst.LevelEquiv.refl _))
      (Term.substLevels_levelEquiv hL₂ B)
  have hin' : ((B.substLevels Lρ).subst (Subst.liftN ps'.length
      (hpos.obsSubst (t₁.observation T.name qs₀ ls₁ ps₀ as₁) as.toSubst))).InstancesAt
        (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs)))) :=
    (Term.LevelEquiv.subst (Subst.LevelEquiv.liftN _ (Destructors.Pos.obsSubst_levelEquiv
      (fun _ _ => Term.LevelEquiv.refl _) hpos has₁.symm.toSubst))
      (Term.substLevels_levelEquiv (fun i => Level.equivalence.symm (hL₁ i)) B)).instancesAt
      hr₁.instancesAt
  have hpositions : ((B.substLevels Lρ).subst (Subst.append
      (hpos.obsSubst (t₁.observation T.name qs₀ ls₁ ps₀ as₁) as.toSubst) ts.toSubst)).positionsIn
        names κ r Grade.one Ss₁
        (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs)))) =
      (B.substLevels Lρ).subst (Subst.append (hpos.obsSubst (t₁.observation T.name qs₀ ls₁ ps₀ as₁)
        (InstanceArgs.positionsIn names κ r Ss₁ νs as).toSubst) ts.toSubst) := by
    rw [← Term.subst_append, ← Term.subst_append, hpos.subst_positionsIn hpo _ _ Ss₁ hin,
      Term.positionsIn_subst names κ r Grade.one _ _ hin', States.subst_rename_weakenN_closed]
  have hxf : ValidEqTerm₀ sig ι ((t₁.observation T.name qs₀ ls₁ ps₀ as₁ d ps').subst ts.toSubst)
      ((t₂.observation T.name qs₀ ls₂ ps₀ as₂ d ps').subst us.toSubst)
      (((B.substLevels Lρ).subst (Subst.append
        (hpos.obsSubst (t₁.observation T.name qs₀ ls₁ ps₀ as₁) as.toSubst) ts.toSubst)).positionsIn
          names κ r Grade.one Ss₁
          (B.nest (fun _ => none)
            (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs νs))))) := by
    rw [hpositions]
    exact hx₀.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
      (Term.LevelEquiv.subst (Subst.LevelEquiv.refl _)
        (Term.substLevels_levelEquiv (fun i => Level.equivalence.symm (hL i)) B))
  refine ⟨_, _, _, _, _, _, hA₁, hA₂, hr₁', hr₂', ?_⟩
  by_cases hq : hpos.sort.quality = .type
  · -- The observations compute as the observations that the equality of the type relates.
    have hq₀ : (hpos.substLevels hI.levelSubst).sort.quality = .type :=
      (congrArg Universe.quality (hpos.sort_substLevels _)).trans hq
    have hne : (decl.sort hI.inst).quality ≠ .prop := by
      rw [hqd hq]
      exact nofun
    have hob : ∀ (ls' : List (Level 0)) (a a' : InstanceArgs 0 [] decl.scope) (t : Term 0 [])
        (us : Args 0 [] ps') (o : Observations),
        ObsEquiv sig ι (decl.sort hI.inst).quality ((T.body hI.inst).substLevels hI.levelSubst)
          (t.observation T.name qs₀ ls' ps₀ a) o →
        ObsEquiv sig ι (decl.sort hI.inst).quality ((T.body hI.inst).substLevels hI.levelSubst)
          (t.observation T.name qs₀ ls' ps₀ a') o →
        ∀ v, Computesι sig ι ((t.observation T.name qs₀ ls' ps₀ a d ps').subst us.toSubst) v ↔
          Computesι sig ι ((t.observation T.name qs₀ ls' ps₀ a' d ps').subst us.toSubst) v :=
      fun _ _ _ _ us _ h h' v =>
        ((h.resolve_left hne) (hpos.substLevels _) hq₀ us.toSubst v).trans
          ((h'.resolve_left hne) (hpos.substLevels _) hq₀ us.toSubst v).symm
    have hx₁ := hob ls₁ as₁ (InstanceArgs.positionsIn names κ r Ss₁ νs as₁) t₁ ts o₁'
      (hobs ls₁ as₁).1 (hobs ls₁ _).1
    have hx₂ := hob ls₂ as₂ (InstanceArgs.positionsIn names κ r Ss₂ νs as₂) t₂ us o₂'
      (hobs ls₂ as₂).2 (hobs ls₂ _).2
    refine ⟨((hxf.congr_computes hd (.inr hx₁)).symm.congr_computes hd (.inr hx₂)).symm,
      fun _ => ⟨hx₁, hx₂, hw₁ hq ts, hw₂ hq us⟩⟩
  · -- The type of the positions is a proposition, which relates any two terms.
    have hp : hpos.sort.quality = .prop := by
      cases hs : hpos.sort.quality
      · exact (hq hs).elim
      · rfl
    exact ⟨hxf.prop_any hd (ComputesToProp.positionsIn hd hEq hP hxf.1 (hprop hp)),
      fun h' => (hq h').elim⟩

-- The cases of the data types make the elaboration of this block exceed the default depth.
set_option maxRecDepth 2000 in
mutual

/-- The resumptions `w₁` and `w₂` of two equal terms of the type `A₁` at the types of the positions
of its nesting `ν` are related, as any terms that compute as them, by the relation `F` of `A₁` at
`ν`, whose positions hold the relation `R`, given that `R` relates the terms that compute as the
resumptions of equal positions at instances that `E` relates, and that `E` relates no proposition;
at a proposition, `F` relates any terms. -/
theorem NestRel.resumed (hd : sig.Distinct) {E : IndexRel (Term 0 [])} {R : Name → NestLeaf}
    (hEq : ∀ D A₁ A₂, E D A₁ A₂ → ∀ v k, Computesι sig ι A₁ v → ¬v.IsTypeOfSort sig .prop k)
    (hleaf : ∀ χ' D A₁ A₂ A₁' A₂' x₁ x₂ y₁ y₂, E D A₁ A₂ → Term.LevelEquiv A₁ A₁' →
      Term.LevelEquiv A₂ A₂' →
      ValidEqTerm₀ sig ι x₁ x₂ (Term.positionAt names κ r χ' Ss₁ D A₁) →
      (∀ z, Computesι sig ι y₁ z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A₁' Ss₁ gs₁ κ χ' x₁) z) →
      (∀ z, Computesι sig ι y₂ z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A₂' Ss₂ gs₂ κ χ' x₂) z) →
      R D A₁ y₁ y₂)
    {n : Nat} {s : Quality} {τ : Nest NestLeaf} {A₁ : Term 0 []} {F : TermRel} :
    NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A₁ F →
    ∀ {ν : Nest Name}, Nest.Rel (fun D Y => Y = R D) ν τ →
    ∀ {A₂ : Term 0 []}, NestPos sig ι E .map ν ν A₁ A₂ →
    ∀ {χ : Grade} {A₁' A₂' t₁ t₂ w₁ w₂ : Term 0 []}, Term.LevelEquiv A₁ A₁' →
      Term.LevelEquiv A₂ A₂' →
      Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss₁ gs₁ ν A₁' t₁ w₁ →
      Term.Resumed (sig.interpret ι) names r qs ls ps κ χ Ss₂ gs₂ ν A₂' t₂ w₂ →
      ValidEqTerm₀ sig ι t₁ t₂ (A₁.positionsIn names κ r χ Ss₁ ν) →
      (∀ y₁ y₂, (∀ z, Computesι sig ι y₁ z ↔ Computesι sig ι w₁ z) →
        (∀ z, Computesι sig ι y₂ z ↔ Computesι sig ι w₂ z) → F y₁ y₂) ∧
        (s = .prop → ∀ x y, F x y)
  | .plain hA hF, _, hν, _, _, _, _, _, _, _, _, _, _, _, h₁, h₂, ht => by
    cases hν
    cases h₁
    cases h₂
    simp only [Term.positionsIn] at ht
    have hF' := hF.of_validEqTerm hA ht
    refine ⟨fun y₁ y₂ hy₁ hy₂ => (hF.congr_computes (.inr ⟨hy₁, hy₂⟩)).2 hF', fun hs x y => ?_⟩
    cases hF with
    | univ hs' _ | univBelow hs' _ _ _ => exact absurd (hs.symm.trans hs') (by decide)
    | prop _ | propBelow _ _ _ => exact hF'
  | .direct (Y := Y) hs, _, hν, _, hP, _, _, _, _, _, _, _, hA₁, hA₂, h₁, h₂, ht => by
    cases hν with
    | direct hY =>
      subst hY
      cases hP with
      | direct hE' =>
        cases h₁
        cases h₂
        simp only [Term.positionsIn] at ht
        refine ⟨fun y₁ y₂ hy₁ hy₂ => hleaf _ _ _ _ _ _ _ _ _ _ hE' hA₁ hA₂ ht hy₁ hy₂,
          fun hs' => ?_⟩
        obtain ⟨k, hk⟩ := hs
        exact (hEq _ _ _ hE' _ k hk.computes (hs' ▸ hk)).elim
  | .codata (decl := decl) (D := D) (T := T) (qs := qs₀) (ls := ls₀) (ps := ps₀) (as := as₀) h hI
      hA _ hs hκ _ Eb hEb hA₀ Sb hSb _ hb hm, _, hν, _, hP, _, _, _, t₁, t₂, _, _, hA₁, hA₂, h₁,
      h₂, ht => by
    subst hA
    cases hν with
    | inst hνs =>
      obtain ⟨ls₂, as₂', -, rfl, hls, hrec, hPd⟩ := hP.inst_inv hd h hI nofun
      obtain ⟨hdecl, hT, rfl⟩ := id h
      obtain ⟨ls₁, as₁, rfl, hls₁, has₁⟩ := hA₁.symm.inst_inv_right
      obtain ⟨ls₂', as₂, rfl, hls₂, has₂⟩ := hA₂.symm.inst_inv_right
      obtain ⟨_, _, _, rfl⟩ := h₁.inst_corec hd h
      obtain ⟨_, _, _, rfl⟩ := h₂.inst_corec hd h
      simp only [Term.positionsIn] at ht
      refine ⟨fun y₁ y₂ hy₁ hy₂ => ⟨_, _, (hy₁ _).2 (Whnf.corec ..).computes,
        (hy₂ _).2 (Whnf.corec ..).computes, CodataType.blockRel_fold hEb.isPer hm hb hT hA₀
          ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩, ?_⟩⟩,
        fun hs' => absurd (hs.symm.trans hs') nofun⟩
      refine (NestDesRel.resumed hd hEq hleaf
        (hSb (Family.gfp Eb (CodataType.blockStep decl.codataTypes Sb)) Family.gfp_respects T hT
          ls₀ hI as₀ hA₀)
        ((Destructors.Plain.substLevels _ hrec).nestInAt_marks _ _) (Nesting.ofArgs_rel₃ hνs)
        hPd
        (f₁ := t₁.observation T.name qs₀ ls₁ ps₀ as₁)
        (f₂ := t₂.observation T.name qs₀ ls₂' ps₀ as₂)
        fun d p q ς ps' Ξ Θ B ψ hpos => ?_).1
      refine Destructors.Pos.substLevels_rec hI.levelSubst (T.body hI.inst) ?_ Ξ Θ B ψ hpos
      intro Ξ Θ B ψ hpos ts us hts _ hprop hP'
      exact ResumedObservation.codata hd hEq h hI (fun _ => Level.equivalence.refl _)
        hls₁.symm (hls.trans hls₂.symm) hrec has₁.symm has₂.symm h₁ h₂ ht hpos (fun _ => hκ) ts us
        hts hprop hP'
  | .codataProp (decl := decl) (D := D) (T := T) (qs := qs₀) (ls := ls₀) (ps := ps₀) (as := as₀)
      h hI hA _ _ _ Eb hEb hA₀ Sb hSb _ hb hm, _, hν, _, hP, _, _, _, t₁, t₂, w₁, w₂, hA₁, hA₂, h₁,
      h₂, ht => by
    subst hA
    cases hν with
    | inst hνs =>
      obtain ⟨ls₂, as₂', -, rfl, hls, hrec, hPd⟩ := hP.inst_inv hd h hI nofun
      obtain ⟨hdecl, hT, rfl⟩ := id h
      obtain ⟨ls₁, as₁, rfl, hls₁, has₁⟩ := hA₁.symm.inst_inv_right
      obtain ⟨ls₂', as₂, rfl, hls₂, has₂⟩ := hA₂.symm.inst_inv_right
      simp only [Term.positionsIn] at ht
      have hS' := (NestDesRel.resumed hd hEq hleaf
        (hSb (Family.gfp Eb (CodataType.blockTruthStep decl.codataTypes Sb)) Family.gfp_respects T
          hT ls₀ hI as₀ hA₀)
        ((Destructors.Plain.substLevels _ hrec).nestInAt_marks _ _) (Nesting.ofArgs_rel₃ hνs)
        hPd
        (o₁ := w₁.observation T.name qs₀ ls₁ ps₀ as₁) (o₂ := w₂.observation T.name qs₀ ls₂' ps₀ as₂)
        (f₁ := t₁.observation T.name qs₀ ls₁ ps₀ as₁)
        (f₂ := t₂.observation T.name qs₀ ls₂' ps₀ as₂)
        fun d p q ς ps' Ξ Θ B ψ hpos => ?_).2 rfl
      · have htr := CodataType.blockTruth_fold hEb.isPer hm hb hT hA₀
          ⟨_, hS' (t₁.observation T.name qs₀ ls₁ ps₀ as₁) _⟩
        exact ⟨fun _ _ _ _ => htr, fun _ _ _ => htr⟩
      refine Destructors.Pos.substLevels_rec hI.levelSubst (T.body hI.inst) ?_ Ξ Θ B ψ hpos
      intro Ξ Θ B ψ hpos ts us hts hq hprop hP'
      refine ResumedObservation.codata hd hEq h hI (fun _ => Level.equivalence.refl _)
        hls₁.symm (hls.trans hls₂.symm) hrec has₁.symm has₂.symm h₁ h₂ ht hpos (fun hq' => ?_) ts
        us hts hprop hP'
      have e := congrArg Universe.quality (hpos.sort_substLevels hI.levelSubst)
      exact absurd (show hpos.sort.quality ≤ .prop from e ▸ hq) (by rw [hq']; decide)
  | .data (decl := decl) (D := D) (T := T) (qs := qs₀) (ls := ls₀) (ps := ps₀) (as := as₀)
      (νs := νs) h hI hA _ hs hκ _
      Et hEt hA₀ St hSt _ hbt hmt,
      _, hν, _, hP, _, _, _, t₁, t₂, w₁, w₂, hA₁, hA₂, h₁, h₂, ht => by
    subst hA
    cases hν with
    | @inst νs' _ _ hνs =>
      obtain ⟨ls₂, as₂, -, rfl, hls, a₁, a₂, -, ha, hNTP⟩ := NestPos.data_inv hd h hI hP
      obtain ⟨ls₁, as₁, rfl, hls₁, has₁⟩ := hA₁.symm.inst_inv_right
      obtain ⟨ls₂', as₂', rfl, hls₂, has₂⟩ := hA₂.symm.inst_inv_right
      have hI' := hI.levelEquiv hls₁.symm
      have hI₂ := hI.levelEquiv (hls.trans hls₂.symm)
      obtain ⟨Cs₁, us₁, rfl, hia₁, hpos₁, hus₁, hut₁⟩ :=
        h₁.inst_data hd.interpret h.interpret hI'
      obtain ⟨Cs₂, us₂, rfl, hia₂, hpos₂, hus₂, hut₂⟩ :=
        h₂.inst_data hd.interpret h.interpret hI₂
      simp only [Term.positionsIn] at ht
      obtain ⟨ns, Es, Ss, hEs, hEs₀, hSs, hbs, -, v₁, v₂, hv₁, hv₂, hrel⟩ :=
        ValidEqTerm₀.data_blockRel h hI.toAsMany hκ ht
      have hκ₁ : (hI'.sort).quality = .type := hκ
      have hκ₂ : hI₂.sort.quality = .type := hκ
      have hu₁ : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs' x ≠ .plain →
          x.level < decl.uniformScope.length := fun e x hx => (hpos₁ e x hx).1
      have hu₂ : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs' x ≠ .plain →
          x.level < decl.uniformScope.length := fun e x hx => (hpos₂ e x hx).1
      -- The instances of the block at the values of the levels of the instance.
      let ρ : Fin decl.levels → Nat := fun i => (hI.levelSubst i).closedValue
      let lsL : List (Level 0) := List.ofFn fun i => Level.ofNat (ρ i)
      have hlL : lsL.length = decl.levels := List.length_ofFn
      let L : Fin decl.levels → Level 0 := lsL.getFin hlL
      have hgL : L = fun i => Level.ofNat (ρ i) := List.getFin_ofFn _ hlL
      have hL₀ : Level.ListEquiv ls₀ lsL := Level.ListEquiv.of_getFin hI.levels hlL fun i => by
        show _ ≈ L i
        rw [hgL]
        exact Level.equivalence.symm (Level.ofNat_closedValue _)
      have hIL := hI.levelEquiv hL₀
      have hL₁ : ∀ i, L i ≈ hI'.levelSubst i := fun i => by
        rw [hgL]
        exact Level.equivalence.trans (Level.ofNat_closedValue _)
          (hls₁.symm.getFin hI.levels hI'.levels i)
      have hL₂ : ∀ i, L i ≈ hI₂.levelSubst i := fun i => by
        rw [hgL]
        exact Level.equivalence.trans (Level.ofNat_closedValue _)
          ((hls.trans hls₂.symm).getFin hI.levels hI₂.levels i)
      let P₁ := InstanceArgs.positionsIn names κ r Ss₁ νs' as₁
      let P₂ := InstanceArgs.positionsIn names κ r Ss₂ νs' as₂'
      let κ₁ := hI'.sort
      let κ₂ := hI₂.sort
      let cC : Name → Args 0 [] decl.varyingParams → Term 0 [] := fun D' bs =>
        .inst D' qs₀ lsL ps₀ ((as₀.uniform decl.varying).withVarying bs)
      let cB : Name → Args 0 [] decl.varyingParams → Term 0 [] := fun D' bs =>
        .inst D' qs₀ lsL ps₀
          (InstanceArgs.positionsIn names κ r Ss₁ νs' ((as₀.uniform decl.varying).withVarying bs))
      -- The arguments that vary of each side pair a source instance with a target instance.
      let I : Args 0 [] decl.varyingParams × Args 0 [] decl.varyingParams → Name → Term 0 [] →
          Term 0 [] → Prop := fun w D' b c =>
        ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          EqSubst sig ι ((decl.params hI.inst).atLevels ρ)
            ((a₁.uniform decl.varying).withVarying bs₁).toSubst
            ((a₂.uniform decl.varying).withVarying bs₂).toSubst ∧
          Term.LevelEquiv b (cB D' bs₁) ∧ Term.LevelEquiv c (cC D' bs₁) ∧
          Args.LevelEquiv bs₁ w.1 ∧ Args.LevelEquiv bs₂ w.2
      -- The maps of each side compute to the related terms.
      let ρr : Args 0 [] decl.varyingParams × Args 0 [] decl.varyingParams → Name →
          Term 0 [] × Term 0 [] → Term 0 [] × Term 0 [] → Prop := fun w D' a a' =>
        Computesι sig ι (.recursor Grade.one Grade.one Grade.one D' qs₀ ls₁ ps₀
          ((P₁.uniform decl.varying).withVarying w.1) a.1 κ₁ Cs₁ us₁) a'.1 ∧
        Computesι sig ι (.recursor Grade.one Grade.one Grade.one D' qs₀ ls₂' ps₀
          ((P₂.uniform decl.varying).withVarying w.2) a.2 κ₂ Cs₂ us₂) a'.2
      have hI₀ : I (P₁.varying decl.varying, P₂.varying decl.varying) D
          (.inst D qs₀ ls₀ ps₀ (InstanceArgs.positionsIn names κ r Ss₁ νs' as₀))
          (.inst D qs₀ ls₀ ps₀ as₀) := by
        refine ⟨as₀.varying decl.varying, as₂.varying decl.varying, ha, ?_, ?_, ?_, ?_⟩
        · dsimp only [cB]
          rw [InstanceArgs.withVarying_split]
          exact .inst D qs₀ ps₀ hL₀ (InstanceArgs.LevelEquiv.refl _)
        · dsimp only [cC]
          rw [InstanceArgs.withVarying_split]
          exact .inst D qs₀ ps₀ hL₀ (InstanceArgs.LevelEquiv.refl _)
        · show Args.LevelEquiv _
            ((InstanceArgs.positionsIn names κ r Ss₁ νs' as₁).varying decl.varying)
          rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₁]
          exact (has₁.symm.split decl.varying).2
        · show Args.LevelEquiv _
            ((InstanceArgs.positionsIn names κ r Ss₂ νs' as₂').varying decl.varying)
          rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₂]
          exact (has₂.symm.split decl.varying).2
      refine (fun hex => ?_) (Family.lfp_exists_at I ρr hEs.isPer hEt.isPer hbs.step hmt ?_ hI₀
        hrel)
      · obtain ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, hY⟩ := hex
        rw [InstanceArgs.withVarying_split] at hz₁ hz₂
        have hw₁ := (Computesι.redStar_iff hd (RedStar.recursor hv₁.1 hκ₁)).2 hz₁
        have hw₂ := (Computesι.redStar_iff hd (RedStar.recursor hv₂.1 hκ₂)).2 hz₂
        exact ⟨fun y₁ y₂ hy₁ hy₂ => ⟨z₁, z₂, (hy₁ z₁).2 hw₁, (hy₂ z₂).2 hw₂, hY hA₀⟩,
          fun hs' => absurd (hs.symm.trans hs') nofun⟩
      intro X Y hX hY _ IH w D' b c hb hI a hstep
      obtain ⟨bs₁, bs₂, hEqb, hbB, hcC, hw₁, hw₂⟩ := hI
      obtain ⟨v₁', v₂'⟩ := a
      obtain ⟨T', hT', rfl, con, hcon, fs₁, fs₂, hf₁, hf₂, hSf⟩ := hstep
      -- The source at the instance of the block at the values of the levels.
      have hEb : Es T'.name b (cB T'.name bs₁) := hEs.levelEquiv _ _ _ _ hb hbB
      have hSf' := (hbs X hX T' hT' con hcon _ _ hEb fs₁ fs₂).1 hSf
      have hTs := hSs X hX T' hT' con hcon lsL hIL _ ((hEs.isPer _).right hEb)
      obtain ⟨ts₁, ts₂, rfl, rfl⟩ := TelRel.exists_args hd hTs _ _ hSf'
      obtain ⟨i, j, hi, -⟩ := TypeDeclaration.exists_cases hT' hcon
      obtain ⟨_, _, _, _, _, rfl⟩ := hf₁
      obtain ⟨_, _, _, _, _, rfl⟩ := hf₂
      obtain ⟨rs₁, ws₁, hR₁, hred₁, hW₁⟩ := Term.Resumed.data_red h.interpret hI'
        hus₁ hut₁ hi
        ((P₁.uniform decl.varying).withVarying w.1) ts₁ (r' := Grade.one) (ς := Grade.one)
        (χ := Grade.one) hκ₁ (D' := T'.name)
      obtain ⟨rs₂, ws₂, hR₂, hred₂, hW₂⟩ := Term.Resumed.data_red h.interpret hI₂
        hus₂ hut₂ hi
        ((P₂.uniform decl.varying).withVarying w.2) ts₂ (r' := Grade.one) (ς := Grade.one)
        (χ := Grade.one) hκ₂ (D' := T'.name)
      refine ⟨(_, _), ⟨(Computesι.red_iff hd hred₁).2 (Whnf.ctor ..).computes,
        (Computesι.red_iff hd hred₂).2 (Whnf.ctor ..).computes⟩, fun hEc => ?_⟩
      -- The target at the instance of the block at the values of the levels.
      have hEc' : Et T'.name c (cC T'.name bs₁) := hEt.levelEquiv _ _ _ _ hEc hcC
      refine ((DataType.BlockBisim.step hbt) Y hY T'.name c _ hEc' _).2 ⟨T', hT', rfl, con, hcon,
        ws₁, ws₂, ⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩, ?_⟩
      have hσ := InstanceArgs.positionsOf_toSubst (names := names) (κ := κ) (r := r) Ss₁ νs' _
        (InstanceArgs.instancesAt_withVarying decl.varying νs' hu₁ (has₁.instancesAt hia₁) bs₁)
      have hθ := InstanceArgs.positionsOf_toSubst (names := names) (κ := κ) (r := r) Ss₂ νs' _
        (InstanceArgs.instancesAt_withVarying decl.varying νs' hu₂ (has₂.instancesAt hia₂) bs₂)
      have hΘ₁ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          ((as₀.uniform decl.varying).withVarying bs₁).toSubst)
          (con.fieldsAt hI.inst hI'.levelSubst ((as₁.uniform decl.varying).withVarying
            (((P₁.uniform decl.varying).withVarying w.1).varying decl.varying))) := by
        rw [InstanceArgs.varying_withVarying]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying (has₁.symm.split decl.varying).1 hw₁))
          (Telescope.substLevels_levelEquiv hL₁ _)
      have hΘ₂ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst)
          (con.fieldsAt hI.inst hI₂.levelSubst ((as₂'.uniform decl.varying).withVarying
            (((P₂.uniform decl.varying).withVarying w.2).varying decl.varying))) := by
        rw [InstanceArgs.varying_withVarying]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying (has₂.symm.split decl.varying).1 hw₂))
          (Telescope.substLevels_levelEquiv hL₂ _)
      have hΘr₁ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          (InstanceArgs.positionsIn names κ r Ss₁ νs'
            ((as₀.uniform decl.varying).withVarying bs₁)).toSubst)
          (con.fieldsAt hI.inst hI'.levelSubst ((P₁.uniform decl.varying).withVarying w.1)) := by
        rw [InstanceArgs.positionsIn_withVarying names κ r Ss₁ decl.varying νs' hu₁]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying ((InstanceArgs.LevelEquiv.positionsIn names r
            κ.quality (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs'
            has₁.symm).split decl.varying).1 hw₁))
          (Telescope.substLevels_levelEquiv hL₁ _)
      have hΘr₂ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          (InstanceArgs.positionsIn names κ r Ss₂ νs'
            ((as₂.uniform decl.varying).withVarying bs₂)).toSubst)
          (con.fieldsAt hI.inst hI₂.levelSubst
            ((P₂.uniform decl.varying).withVarying w.2)) := by
        rw [InstanceArgs.positionsIn_withVarying names κ r Ss₂ decl.varying νs' hu₂]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying ((InstanceArgs.LevelEquiv.positionsIn names r
            κ.quality (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs'
            has₂.symm).split decl.varying).1 hw₂))
          (Telescope.substLevels_levelEquiv hL₂ _)
      refine (TelRel.resumed hd hEq hleaf (s := .type) (dnames := decl.names)
        (Lt := BlockFamily.leaf sig ι Y) (Ls := BlockFamily.leaf sig ι X)
        (P := decl.EqualInstances sig ι hI.toAsMany ρ as₀ as₂ a₁ a₂)
        (nv := decl.varying) (μ := Nest.ofArgs νs') L ?_ (fun h => nomatch h)
        (hSt Y hY T' hT' con hcon lsL hIL _ ((hEt.isPer _).right hEc')) decl.scope
        (con.fields hI.inst)
        (Nesting.ofArgs νs') (Nesting.ofArgs νs) _ _ _ _ rfl (fun _ => rfl)
        (Nesting.ofArgs_rel₃ hνs) hσ hθ (fun e x hx => (hpos₁ e x hx).2.2 T' hT' con hcon)
        (hgL ▸ hNTP T' hT' con hcon bs₁ bs₂ hEqb) _ hTs ts₁ ts₂ hSf' _ _ _ _ _ _ _ _ _ _ _ _ hΘ₁ hΘ₂
        hΘr₁ hΘr₂ hW₁ hW₂ hR₁ rfl hR₂ rfl).1
      -- The recursive fields: their recursive results are the maps at their instances.
      intro Ψ Λ σ σ' θ₂ θ₂' hσ' hθ' B D'' _ hBμ hBpos t₁' t₂' hX' hPB _ _ _ _ _ _ _ _ a₁r a₂r
        hBr₁ hBr₂ A' hA'
      obtain ⟨bs₁', bs₂', hEqb', hB₁, hB₂⟩ := hPB
      rw [TypeDeclaration.blockInstance_atLevels_toSubst] at hB₁ hB₂
      have e₁ := Term.subst_positionsOf L B hσ' hBpos
      have e₂ := Term.subst_positionsOf L B hθ' hBpos
      rw [hBμ] at e₁ e₂
      obtain ⟨lsx, ax, hBx, hlsx, haxs⟩ := hB₁.inst_inv_right
      obtain ⟨lsy, ay, hBy, -, hays⟩ := hB₂.inst_inv_right
      rw [hBx, Term.positionsIn_ofArgs_inst] at e₁
      rw [hBy, Term.positionsIn_ofArgs_inst] at e₂
      rw [e₁] at hBr₁ hX'
      rw [e₂] at hBr₂
      have hv₁ := Term.LevelEquiv.inst_varying (Δ := decl.uniformScope) (n := decl.varying) hBr₁
      have hv₂ := Term.LevelEquiv.inst_varying (Δ := decl.uniformScope) (n := decl.varying) hBr₂
      rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₁] at hv₁
      rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₂] at hv₂
      have hbs₁' : Args.LevelEquiv bs₁' (ax.varying decl.varying) :=
        InstanceArgs.varying_withVarying (as₀.uniform decl.varying) bs₁' ▸
          (haxs.symm.split decl.varying).2
      have hbs₂' : Args.LevelEquiv bs₂' (ay.varying decl.varying) :=
        InstanceArgs.varying_withVarying (as₂.uniform decl.varying) bs₂' ▸
          (hays.symm.split decl.varying).2
      obtain ⟨y₁, y₂, hy₁, hy₂, hXv⟩ := hX' _ (Term.LevelEquiv.refl _)
      obtain ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, hYz⟩ := IH (a₁r.varying decl.varying, a₂r.varying decl.varying)
        D'' _ A' (y₁, y₂) hXv ⟨bs₁', bs₂', hEqb', .inst D'' qs₀ ps₀ hlsx
          (InstanceArgs.LevelEquiv.positionsIn names r κ.quality (Level.equivalence.refl _)
            (States.LevelEquiv.refl _) νs' haxs), hA'.symm.trans hB₁, hbs₁'.trans hv₁,
          hbs₂'.trans hv₂⟩
      refine ⟨z₁, z₂, ?_, ?_, hYz⟩
      · rw [Term.recursorAt_motiveAt, InstanceArgs.uniform_withVarying]
        exact (Computesι.redStar_iff hd (RedStar.recursor hy₁.1 hκ₁)).2 hz₁
      · rw [Term.recursorAt_motiveAt, InstanceArgs.uniform_withVarying]
        exact (Computesι.redStar_iff hd (RedStar.recursor hy₂.1 hκ₂)).2 hz₂
  | .dataProp (decl := decl) (D := D) (T := T) (qs := qs₀) (ls := ls₀) (ps := ps₀) (as := as₀)
      (νs := νs) h hI hA _ hκ _ Et hEt hA₀ St hSt _ hbt hmt,
      _, hν, _, hP, _, _, _, t₁, t₂, w₁, w₂, hA₁, hA₂, h₁, h₂, ht => by
    subst hA
    cases hν with
    | @inst νs' _ _ hνs =>
      obtain ⟨ls₂, as₂, -, rfl, hls, a₁, a₂, -, ha, hNTP⟩ := NestPos.data_inv hd h hI hP
      obtain ⟨ls₁, as₁, rfl, hls₁, has₁⟩ := hA₁.symm.inst_inv_right
      obtain ⟨ls₂', as₂', rfl, hls₂, has₂⟩ := hA₂.symm.inst_inv_right
      have hI' := hI.levelEquiv hls₁.symm
      have hI₂ := hI.levelEquiv (hls.trans hls₂.symm)
      obtain ⟨Cs₁, us₁, rfl, hia₁, hpos₁, hus₁, hut₁⟩ :=
        h₁.inst_data hd.interpret h.interpret hI'
      obtain ⟨Cs₂, us₂, rfl, hia₂, hpos₂, hus₂, hut₂⟩ :=
        h₂.inst_data hd.interpret h.interpret hI₂
      simp only [Term.positionsIn] at ht
      obtain ⟨ns, Es, Ss, hEs, hEs₀, hSs, hbs, -, htrue⟩ := ValidEqTerm₀.dataProp_truth h
        hI.toAsMany hκ ht
      have hu₁ : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs' x ≠ .plain →
          x.level < decl.uniformScope.length := fun e x hx => (hpos₁ e x hx).1
      have hu₂ : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs' x ≠ .plain →
          x.level < decl.uniformScope.length := fun e x hx => (hpos₂ e x hx).1
      -- The instances of the block at the values of the levels of the instance.
      let ρ : Fin decl.levels → Nat := fun i => (hI.levelSubst i).closedValue
      let lsL : List (Level 0) := List.ofFn fun i => Level.ofNat (ρ i)
      have hlL : lsL.length = decl.levels := List.length_ofFn
      let L : Fin decl.levels → Level 0 := lsL.getFin hlL
      have hgL : L = fun i => Level.ofNat (ρ i) := List.getFin_ofFn _ hlL
      have hL₀ : Level.ListEquiv ls₀ lsL := Level.ListEquiv.of_getFin hI.levels hlL fun i => by
        show _ ≈ L i
        rw [hgL]
        exact Level.equivalence.symm (Level.ofNat_closedValue _)
      have hIL := hI.levelEquiv hL₀
      have hL₁ : ∀ i, L i ≈ hI'.levelSubst i := fun i => by
        rw [hgL]
        exact Level.equivalence.trans (Level.ofNat_closedValue _)
          (hls₁.symm.getFin hI.levels hI'.levels i)
      have hL₂ : ∀ i, L i ≈ hI₂.levelSubst i := fun i => by
        rw [hgL]
        exact Level.equivalence.trans (Level.ofNat_closedValue _)
          ((hls.trans hls₂.symm).getFin hI.levels hI₂.levels i)
      let P₁ := InstanceArgs.positionsIn names κ r Ss₁ νs' as₁
      let P₂ := InstanceArgs.positionsIn names κ r Ss₂ νs' as₂'
      let cC : Name → Args 0 [] decl.varyingParams → Term 0 [] := fun D' bs =>
        .inst D' qs₀ lsL ps₀ ((as₀.uniform decl.varying).withVarying bs)
      let cB : Name → Args 0 [] decl.varyingParams → Term 0 [] := fun D' bs =>
        .inst D' qs₀ lsL ps₀
          (InstanceArgs.positionsIn names κ r Ss₁ νs' ((as₀.uniform decl.varying).withVarying bs))
      -- The arguments that vary of each side pair a source instance with a target instance.
      let I : Args 0 [] decl.varyingParams × Args 0 [] decl.varyingParams → Name → Term 0 [] →
          Term 0 [] → Prop := fun w D' b c =>
        ∃ bs₁ bs₂ : Args 0 [] decl.varyingParams,
          EqSubst sig ι ((decl.params hI.inst).atLevels ρ)
            ((a₁.uniform decl.varying).withVarying bs₁).toSubst
            ((a₂.uniform decl.varying).withVarying bs₂).toSubst ∧
          Term.LevelEquiv b (cB D' bs₁) ∧ Term.LevelEquiv c (cC D' bs₁) ∧
          Args.LevelEquiv bs₁ w.1 ∧ Args.LevelEquiv bs₂ w.2
      have hI₀ : I (P₁.varying decl.varying, P₂.varying decl.varying) D
          (.inst D qs₀ ls₀ ps₀ (InstanceArgs.positionsIn names κ r Ss₁ νs' as₀))
          (.inst D qs₀ ls₀ ps₀ as₀) := by
        refine ⟨as₀.varying decl.varying, as₂.varying decl.varying, ha, ?_, ?_, ?_, ?_⟩
        · dsimp only [cB]
          rw [InstanceArgs.withVarying_split]
          exact .inst D qs₀ ps₀ hL₀ (InstanceArgs.LevelEquiv.refl _)
        · dsimp only [cC]
          rw [InstanceArgs.withVarying_split]
          exact .inst D qs₀ ps₀ hL₀ (InstanceArgs.LevelEquiv.refl _)
        · show Args.LevelEquiv _
            ((InstanceArgs.positionsIn names κ r Ss₁ νs' as₁).varying decl.varying)
          rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₁]
          exact (has₁.symm.split decl.varying).2
        · show Args.LevelEquiv _
            ((InstanceArgs.positionsIn names κ r Ss₂ νs' as₂').varying decl.varying)
          rw [InstanceArgs.varying_positionsIn _ _ _ _ _ _ _ hu₂]
          exact (has₂.symm.split decl.varying).2
      -- Each recursor is read at a universe of types: the truths ignore the terms it computes.
      let κT : Universe 0 := ⟨.type, Level.ofNat 0⟩
      refine (fun hex => ?_) (Family.lfp_exists_at I (fun _ _ (_ _ : Unit) => True) hEs.isPer
        hEt.isPer (DataType.BlockBisim.truthStep hbs) hmt ?_ hI₀ htrue)
      · obtain ⟨_, -, hY⟩ := hex
        exact ⟨fun _ _ _ _ => hY hA₀, fun _ _ _ => hY hA₀⟩
      intro X Y hX hY _ IH w D' b c hb hI _ hstep
      obtain ⟨bs₁, bs₂, hEqb, hbB, hcC, hw₁, hw₂⟩ := hI
      obtain ⟨T', hT', rfl, con, hcon, fs, hSf⟩ := hstep
      -- The source at the instance of the block at the values of the levels.
      have hEb : Es T'.name b (cB T'.name bs₁) := hEs.levelEquiv _ _ _ _ hb hbB
      have hSf' := (hbs X hX T' hT' con hcon _ _ hEb fs fs).1 hSf
      have hTs := hSs X hX T' hT' con hcon lsL hIL _ ((hEs.isPer _).right hEb)
      obtain ⟨ts, -, rfl, -⟩ := TelRel.exists_args hd hTs _ _ hSf'
      obtain ⟨i, j, hi, -⟩ := TypeDeclaration.exists_cases hT' hcon
      obtain ⟨rs₁, ws₁, hR₁, -, hW₁⟩ := Term.Resumed.data_red h.interpret hI' hus₁
        hut₁ hi
        ((P₁.uniform decl.varying).withVarying w.1) ts (r' := Grade.one) (ς := Grade.one)
        (χ := Grade.one) (κ' := κT) rfl (D' := T'.name) (qs'' := qs₀) (ls'' := ls₀) (ps'' := ps₀)
        (as'' := as₀) (Cs := Cs₁)
      obtain ⟨rs₂, ws₂, hR₂, -, hW₂⟩ := Term.Resumed.data_red h.interpret hI₂ hus₂
        hut₂ hi
        ((P₂.uniform decl.varying).withVarying w.2) ts (r' := Grade.one) (ς := Grade.one)
        (χ := Grade.one) (κ' := κT) rfl (D' := T'.name) (qs'' := qs₀) (ls'' := ls₀) (ps'' := ps₀)
        (as'' := as₀) (Cs := Cs₂)
      refine ⟨(), trivial, fun hEc => ?_⟩
      -- The target at the instance of the block at the values of the levels.
      have hEc' : Et T'.name c (cC T'.name bs₁) := hEt.levelEquiv _ _ _ _ hEc hcC
      refine ((DataType.BlockBisim.truthStep hbt) Y hY T'.name c _ hEc' ()).2
        ⟨T', hT', rfl, con, hcon, ws₁, ?_⟩
      have hσ := InstanceArgs.positionsOf_toSubst (names := names) (κ := κ) (r := r) Ss₁ νs' _
        (InstanceArgs.instancesAt_withVarying decl.varying νs' hu₁ (has₁.instancesAt hia₁) bs₁)
      have hθ := InstanceArgs.positionsOf_toSubst (names := names) (κ := κ) (r := r) Ss₂ νs' _
        (InstanceArgs.instancesAt_withVarying decl.varying νs' hu₂ (has₂.instancesAt hia₂) bs₂)
      have hΘ₁ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          ((as₀.uniform decl.varying).withVarying bs₁).toSubst)
          (con.fieldsAt hI.inst hI'.levelSubst ((as₁.uniform decl.varying).withVarying
            (((P₁.uniform decl.varying).withVarying w.1).varying decl.varying))) := by
        rw [InstanceArgs.varying_withVarying]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying (has₁.symm.split decl.varying).1 hw₁))
          (Telescope.substLevels_levelEquiv hL₁ _)
      have hΘ₂ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst)
          (con.fieldsAt hI.inst hI₂.levelSubst ((as₂'.uniform decl.varying).withVarying
            (((P₂.uniform decl.varying).withVarying w.2).varying decl.varying))) := by
        rw [InstanceArgs.varying_withVarying]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying (has₂.symm.split decl.varying).1 hw₂))
          (Telescope.substLevels_levelEquiv hL₂ _)
      have hΘr₁ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          (InstanceArgs.positionsIn names κ r Ss₁ νs'
            ((as₀.uniform decl.varying).withVarying bs₁)).toSubst)
          (con.fieldsAt hI.inst hI'.levelSubst ((P₁.uniform decl.varying).withVarying w.1)) := by
        rw [InstanceArgs.positionsIn_withVarying names κ r Ss₁ decl.varying νs' hu₁]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying ((InstanceArgs.LevelEquiv.positionsIn names r
            κ.quality (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs'
            has₁.symm).split decl.varying).1 hw₁))
          (Telescope.substLevels_levelEquiv hL₁ _)
      have hΘr₂ : Telescope.LevelEquiv (((con.fields hI.inst).substLevels L).subst
          (InstanceArgs.positionsIn names κ r Ss₂ νs'
            ((as₂.uniform decl.varying).withVarying bs₂)).toSubst)
          (con.fieldsAt hI.inst hI₂.levelSubst
            ((P₂.uniform decl.varying).withVarying w.2)) := by
        rw [InstanceArgs.positionsIn_withVarying names κ r Ss₂ decl.varying νs' hu₂]
        exact Telescope.LevelEquiv.subst (InstanceArgs.LevelEquiv.toSubst
          (InstanceArgs.LevelEquiv.withVarying ((InstanceArgs.LevelEquiv.positionsIn names r
            κ.quality (Level.equivalence.refl _) (States.LevelEquiv.refl _) νs'
            has₂.symm).split decl.varying).1 hw₂))
          (Telescope.substLevels_levelEquiv hL₂ _)
      refine (TelRel.resumed hd hEq hleaf (s := .prop) (dnames := decl.names)
        (Lt := BlockTruths.leaf Y) (Ls := BlockTruths.leaf X)
        (P := decl.EqualInstances sig ι hI.toAsMany ρ as₀ as₂ a₁ a₂) (nv := decl.varying)
        (μ := Nest.ofArgs νs') L ?_ (fun _ _ _ _ _ _ _ h => h)
        (hSt Y hY T' hT' con hcon lsL hIL _ ((hEt.isPer _).right hEc')) decl.scope
        (con.fields hI.inst) (Nesting.ofArgs νs') (Nesting.ofArgs νs) _ _ _ _ rfl (fun _ => rfl)
        (Nesting.ofArgs_rel₃ hνs) hσ hθ (fun e x hx => (hpos₁ e x hx).2.2 T' hT' con hcon)
        (hgL ▸ hNTP T' hT' con hcon bs₁ bs₂ hEqb) _ hTs ts ts hSf' _ _ _ _ _ _ _ _ _ _ _ _ hΘ₁ hΘ₂
        hΘr₁ hΘr₂ hW₁ hW₂ hR₁ rfl hR₂ rfl).2 rfl
      -- The recursive fields: the truths of their instances.
      intro Ψ Λ σ σ' θ₂ θ₂' hσ' hθ' B D'' _ hBμ hBpos t₁' t₂' hX' hPB _ _ _ _ _ _ _ _ a₁r a₂r
        hBr₁ hBr₂ A' hA'
      obtain ⟨bs₁', bs₂', hEqb', hb', hc', hv₁, hv₂⟩ :=
        TypeDeclaration.EqualInstances.positions_inv hu₁ hσ' hθ' L hBμ hBpos hPB hBr₁ hBr₂
      obtain ⟨_, -, hYz⟩ := IH (a₁r.varying decl.varying, a₂r.varying decl.varying) D'' _ A' ()
        (hX' _ (Term.LevelEquiv.refl _)) ⟨bs₁', bs₂', hEqb', hb', hA'.symm.trans hc', hv₁, hv₂⟩
      exact hYz
termination_by structural h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h

/-- The observations `o₁` and `o₂` are related by the equality `S` of the destructors `d̄` at the
nestings `ν` of their scope, whose positions hold the relation `R`, when the observation by each
destructor, at equal arguments and at the observations `f₁` and `f₂` by the destructors before it,
computes as the resumption of equal observations, as `NestRel.resumed` asks; at propositions, `S`
relates any observations. -/
theorem NestDesRel.resumed (hd : sig.Distinct) {E : IndexRel (Term 0 [])} {R : Name → NestLeaf}
    (hEq : ∀ D A₁ A₂, E D A₁ A₂ → ∀ v k, Computesι sig ι A₁ v → ¬v.IsTypeOfSort sig .prop k)
    (hleaf : ∀ χ' D A₁ A₂ A₁' A₂' x₁ x₂ y₁ y₂, E D A₁ A₂ → Term.LevelEquiv A₁ A₁' →
      Term.LevelEquiv A₂ A₂' →
      ValidEqTerm₀ sig ι x₁ x₂ (Term.positionAt names κ r χ' Ss₁ D A₁) →
      (∀ z, Computesι sig ι y₁ z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A₁' Ss₁ gs₁ κ χ' x₁) z) →
      (∀ z, Computesι sig ι y₂ z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A₂' Ss₂ gs₂ κ χ' x₂) z) →
      R D A₁ y₁ y₂)
    {mark : Name → Option NestLeaf} {Pb : Name → Term 0 [] → Term 0 [] → Prop} {n : Nat}
    {s : Quality} :
    {Γ : Scope} → {nms : List Name} → {ds : Destructors 0 Γ nms} →
      {ν' : Nesting NestLeaf Γ} → {θ₁ θ₂ : Subst 0 [] Γ} → {S : ObsRel} →
      NestDesRel sig ι n (fun m _ => levelRel sig ι m) s mark @ν' ds @θ₁ S →
      (∀ i, ds.nestInAt mark @ν' i = ds.nestInAt (fun _ => none) @ν' i) →
      ∀ {ν : Nesting Name Γ}, Nesting.Rel (fun D Y => Y = R D) @ν @ν' →
      NestDesPos sig ι E .map Pb (fun _ => none) (fun _ => none) @ν @ν ds @θ₁ @θ₂ →
      ∀ {o₁ o₂ f₁ f₂ : Observations},
      (∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps')
        (B : Term 0 (Ξ.extend ps'.length)) (ψ : ResultOwnership Grade ps'.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ) (ts us : Args 0 [] ps'),
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f₁ θ₁)))
          ts.toSubst us.toSubst →
        hpos.sort.quality ≤ s →
        (hpos.sort.quality = .prop → ∃ v k,
          Computesι sig ι (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst)) v ∧
            v.IsTypeOfSort sig .prop k) →
        (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @ν)) ≠ .plain →
          NestPos sig ι E .map
            (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @ν)))
            (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @ν)))
            (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
            (B.subst (Subst.append (hpos.obsSubst f₂ θ₂) us.toSubst))) →
        ResumedObservation sig ι names r qs ls ps κ Grade.one Ss₁ Ss₂ gs₁ gs₂
          (B.nest (fun _ => none) (Nesting.liftN ps'.length (hpos.nesting @ν)))
          (B.subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
          (B.subst (Subst.append (hpos.obsSubst f₂ θ₂) us.toSubst))
          hpos.sort.quality ((f₁ d ps').subst ts.toSubst) ((f₂ d ps').subst us.toSubst)
          ((o₁ d ps').subst ts.toSubst) ((o₂ d ps').subst us.toSubst)) →
      S o₁ o₂ ∧ (s = .prop → ∀ o o', S o o')
  | _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _ => by
    exact ⟨trivial, fun _ _ _ => trivial⟩
  | _, _, _, _, θ₁, θ₂, _,
      .cons (d := d) (ps := ps') (p := p) (q := q) (ς := ς) (Θ := Θ) (B := B) (κ := κ') (ψ := ψ)
        (ds := ds) (SΘ := SΘ) hν' hΘ F hF hκ hBresp G hG hresp _,
      hm, ν, hν, hP, o₁, o₂, f₁, f₂, hv => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hνB := Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ ps'.length hν) B (hm 0)
    have hqs : κ'.quality = .prop ∨ κ'.quality = .type := by cases κ'.quality <;> simp
    have hplain : B.nest (fun _ => none) (Nesting.liftN ps'.length ν) = .plain :=
      hνB.eq_plain.1.1 hν'
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hFp : ∀ ts : Args 0 [] ps', SΘ ts.terms ts.terms → IsPer (F ts.terms) :=
      fun ts hts => NestRel.isPer hd ih .plain (hF ts hts)
    have hEp := AbstractionRel.isPer hSp hFp hBresp
    have hprop : κ'.quality = .prop → ∀ ts : Args 0 [] ps', SΘ ts.terms ts.terms →
        ComputesToProp sig ι (B.subst (Subst.append θ₁ ts.toSubst)) :=
      fun hq ts hts => by
        cases hF ts hts with
        | plain hA hF' => exact ⟨_, hA, hF'.isProp hq⟩
    -- The data at two equal arguments, where the resumptions are the observations.
    have data : ∀ ts us : Args 0 [] ps', SΘ ts.terms us.terms →
        ∃ x₁ x₂, ValidEqTerm₀ sig ι x₁ x₂
            (B.subst (Subst.append θ₁ ts.toSubst)) ∧
          (κ'.quality = .type →
            (∀ z, Computesι sig ι ((f₁ d ps').subst ts.toSubst) z ↔ Computesι sig ι x₁ z) ∧
            (∀ z, Computesι sig ι ((f₂ d ps').subst us.toSubst) z ↔ Computesι sig ι x₂ z) ∧
            (∀ z, Computesι sig ι ((o₁ d ps').subst ts.toSubst) z ↔ Computesι sig ι x₁ z) ∧
            ∀ z, Computesι sig ι ((o₂ d ps').subst us.toSubst) z ↔ Computesι sig ι x₂ z) :=
      fun ts us hts => by
        obtain ⟨_, _, x₁, x₂, w₁, w₂, -, -, h₁, h₂, hx, hc⟩ :=
          hv d p q ς ps' _ Θ B ψ .here ts us ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts) hκ
            (fun hq => by
              obtain ⟨v, hc, m, b, hb⟩ := hprop hq ts (hSp.left hts)
              exact ⟨v, m, hc, (levelRel_prop_iff.1 hb).isTypeOfSort⟩)
            fun hn => absurd hplain hn
        simp only [Destructors.Pos.nesting] at h₁ h₂ hx
        rw [hplain] at h₁ h₂ hx
        cases h₁
        cases h₂
        simp only [Term.positionsIn] at hx
        exact ⟨x₁, x₂, hx, hc⟩
    -- The relation of the result relates the terms that compute as equal observations.
    have hrel : ∀ ts us : Args 0 [] ps', SΘ ts.terms us.terms → ∀ y₁ y₂ x₁ x₂,
        ValidEqTerm₀ sig ι x₁ x₂ (B.subst (Subst.append θ₁ ts.toSubst)) →
        (κ'.quality = .type →
          (∀ z, Computesι sig ι y₁ z ↔ Computesι sig ι x₁ z) ∧
          ∀ z, Computesι sig ι y₂ z ↔ Computesι sig ι x₂ z) →
        F ts.terms y₁ y₂ := fun ts us hts y₁ y₂ x₁ x₂ hx hc => by
      cases hF ts (hSp.left hts) with
      | plain hA hF' =>
        refine (hF'.congr_computes ?_).2 (hF'.of_validEqTerm hA hx)
        rcases hqs with hq | hq
        · exact .inl hq
        · exact .inr (hc hq)
    have hfo : AbstractionRel SΘ F (f₁ d ps') (o₁ d ps') := fun ts us hts => by
      obtain ⟨x₁, x₂, hx, hc⟩ := data ts us hts
      obtain ⟨x₁', x₂', hx', hc'⟩ := data us us (hSp.right hts)
      have h₁ := hrel ts us hts _ ((f₂ d ps').subst us.toSubst) x₁ x₂ hx
        fun hq => ⟨(hc hq).1, (hc hq).2.1⟩
      have h₂ := (hBresp _ _ hts _ _).2 (hrel us us (hSp.right hts) ((o₁ d ps').subst us.toSubst)
        ((f₂ d ps').subst us.toSubst) x₁' x₂' hx' fun hq => ⟨(hc' hq).2.2.1, (hc' hq).2.1⟩)
      exact (hFp ts (hSp.left hts)).trans h₁ ((hFp ts (hSp.left hts)).symm h₂)
    have hPtail : NestDesPos sig ι E .map Pb (fun _ => none) (fun _ => none)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν) ds
        (Subst.snoc (e := .secondOrder ps' ψ) θ₁ (f₁ d ps'))
        (Subst.snoc (e := .secondOrder ps' ψ) θ₂ (f₂ d ps')) := by
      cases hP with
      | recursive hy₁ => exact nomatch hy₁
      | nested _ _ hG' => exact hG' _ _
      | cons _ _ hG' =>
        refine hG' _ _ fun τ₁ τ₂ hτ => ?_
        obtain ⟨ts, rfl⟩ := Subst.exists_args ps' @τ₁
        obtain ⟨us, rfl⟩ := Subst.exists_args ps' @τ₂
        have hts := (TelRel.eqSubst_iff_plain hd hΘ ts us).2 hτ
        obtain ⟨x₁, x₂, hx, hc⟩ := data ts us hts
        rcases hqs with hq | hq
        · exact hx.prop_any hd (hprop hq ts (hSp.left hts))
        · exact (((hx.congr_computes hd (.inr fun z => ((hc hq).1 z).symm)).symm.congr_computes
            hd (.inr fun z => ((hc hq).2.1 z).symm))).symm
    have hrec := NestDesRel.resumed hd hEq hleaf (hG (f₁ d ps') (hEp.left hfo))
      (fun i => hm (i + 1)) (Nesting.lift_rel₃ hν) hPtail (o₁ := o₁) (o₂ := o₂)
      fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos)
    refine ⟨⟨fun ts us hts => ?_, (hresp _ _ hfo o₁ o₂).1 hrec.1⟩, fun hs o o' => ?_⟩
    · obtain ⟨x₁, x₂, hx, hc⟩ := data ts us hts
      exact hrel ts us hts _ _ x₁ x₂ hx fun hq => ⟨(hc hq).2.2.1, (hc hq).2.2.2⟩
    · have hq : κ'.quality = .prop := by
        subst hs
        revert hκ
        show κ'.quality ≤ .prop → _
        cases κ'.quality
        · exact fun h => absurd h (by decide)
        · exact fun _ => rfl
      have hany : ∀ g g' : Term 0 (Scope.extend [] ps'.length), AbstractionRel SΘ F g g' :=
        fun g g' ts us hts => by
          obtain ⟨x₁, x₂, hx, -⟩ := data ts us hts
          exact hrel ts us hts _ _ x₁ x₂ hx fun h => absurd (hq.symm.trans h) (by decide)
      exact ⟨hany _ _, (hresp _ _ (hany (f₁ d ps') (o d ps')) o o').1 (hrec.2 hs o o')⟩
  | _, _, _, _, θ₁, θ₂, _,
      .nested (d := d) (ps := ps') (p := p) (q := q) (ς := ς) (Θ := Θ) (B := B) (κ := κ') (ψ := ψ)
        (ds := ds) (SΘ := SΘ) hν' hΘ F hF hκ hBresp G hG hκB,
      hm, ν, hν, hP, o₁, o₂, f₁, f₂, hv => by
    have ih := levelRel_isPer_lt (ι := ι) hd n
    have hνB := Term.nest_rel_of_nest_eq (Nesting.liftN_rel₃ ps'.length hν) B (hm 0)
    have hqs : κ'.quality = .prop ∨ κ'.quality = .type := by cases κ'.quality <;> simp
    have hnp : B.nest (fun _ => none) (Nesting.liftN ps'.length ν) ≠ .plain :=
      fun h => hν' (hνB.eq_plain.1.2 h)
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hΘ
    have hPos : ∀ ts us : Args 0 [] ps', SΘ ts.terms us.terms →
        NestPos sig ι E .map (B.nest (fun _ => none) (Nesting.liftN ps'.length ν))
          (B.nest (fun _ => none) (Nesting.liftN ps'.length ν))
          (B.subst (Subst.append θ₁ ts.toSubst))
          (B.subst (Subst.append θ₂ us.toSubst)) := fun ts us hts => by
      cases hP with
      | cons hν₁ _ _ =>
        exact absurd hν₁ hnp
      | recursive hy₁ => exact nomatch hy₁
      | nested _ hB _ =>
        have h := hB _ _ ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts)
        exact h
    have hPtail : NestDesPos sig ι E .map Pb (fun _ => none) (fun _ => none)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν)
        (Nesting.lift (e := .secondOrder ps' ψ) @ν) ds
        (Subst.snoc (e := .secondOrder ps' ψ) θ₁ (f₁ d ps'))
        (Subst.snoc (e := .secondOrder ps' ψ) θ₂ (f₂ d ps')) := by
      cases hP with
      | cons hν₁ _ _ =>
        exact absurd hν₁ hnp
      | recursive hy₁ => exact nomatch hy₁
      | nested _ _ hG' => exact hG' _ _
    have hres : ∀ ts us : Args 0 [] ps', SΘ ts.terms us.terms →
        (κ'.quality = .type → F ts.terms ((o₁ d ps').subst ts.toSubst)
          ((o₂ d ps').subst us.toSubst)) ∧
        (κ'.quality = .prop → ∀ x y, F ts.terms x y) := fun ts us hts => by
      obtain ⟨_, _, x₁, x₂, w₁, w₂, hA₁, hA₂, h₁, h₂, hx, hc⟩ :=
        hv d p q ς ps' _ Θ B ψ .here ts us ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts) hκ
          (fun hq => by
            obtain ⟨k, hk⟩ := hκB ts (hSp.left hts)
            exact ⟨_, k, hk.computes, hq ▸ hk⟩)
          fun _ => hPos ts us hts
      have ih' := NestRel.resumed hd hEq hleaf (hF ts (hSp.left hts)) hνB (hPos ts us hts) hA₁
        hA₂ h₁ h₂ hx
      exact ⟨fun hq => ih'.1 _ _ (hc hq).2.2.1 (hc hq).2.2.2, ih'.2⟩
    have hrec := NestDesRel.resumed hd hEq hleaf (hG (f₁ d ps')) (fun i => hm (i + 1))
      (Nesting.lift_rel₃ hν) hPtail (o₁ := o₁) (o₂ := o₂)
      fun d' p' q' ς' ps'' Ξ' Θ' B' ψ' hpos => hv d' p' q' ς' ps'' Ξ' Θ' B' ψ' (.there hpos)
    have hqs' : κ'.quality = .prop ∨ κ'.quality = .type := by cases κ'.quality <;> simp
    refine ⟨⟨fun ts us hts => ?_, hrec.1⟩, fun hs o o' => ⟨fun ts us hts => ?_, hrec.2 hs o o'⟩⟩
    · rcases hqs' with hq | hq
      · exact (hres ts us hts).2 hq _ _
      · exact (hres ts us hts).1 hq
    · have hq : κ'.quality = .prop := by
        subst hs
        revert hκ
        show κ'.quality ≤ .prop → _
        cases κ'.quality
        · exact fun h => absurd h (by decide)
        · exact fun _ => rfl
      exact (hres ts us hts).2 hq _ _
termination_by structural _ _ _ _ _ _ _ h => h


/-- The terms `w̄₁` and `w̄₂` that rebuild two constructors of a data type from equal terms `t̄₁`
and `t̄₂` of their fields `Θ`, at the levels `L`, are related by the equality `S` of the fields at
the substitution `σ` of their scope, whose variables have the nestings `Λ`, whose positions hold
the relation `R`, and whose recursive fields hold `Lt`.
The terms of the fields are equal at the substitution `σ'` that gives the types of the positions of
`σ`, where the recursive fields hold `Ls`, and `hrec` relates the recursive results of the recursive
fields.
At propositions, where `Lt` relates any two terms when it relates two, `S` also relates `w̄₁` to
itself: it holds the truth of the proposition. -/
theorem TelRel.resumed (hd : sig.Distinct) {E : IndexRel (Term 0 [])} {R : Name → NestLeaf}
    (hEq : ∀ D A₁ A₂, E D A₁ A₂ → ∀ v k, Computesι sig ι A₁ v → ¬v.IsTypeOfSort sig .prop k)
    (hleaf : ∀ χ' D A₁ A₂ A₁' A₂' x₁ x₂ y₁ y₂, E D A₁ A₂ → Term.LevelEquiv A₁ A₁' →
      Term.LevelEquiv A₂ A₂' →
      ValidEqTerm₀ sig ι x₁ x₂ (Term.positionAt names κ r χ' Ss₁ D A₁) →
      (∀ z, Computesι sig ι y₁ z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A₁' Ss₁ gs₁ κ χ' x₁) z) →
      (∀ z, Computesι sig ι y₂ z ↔
        Computesι sig ι (Term.observed names (some D) r qs ls ps A₂' Ss₂ gs₂ κ χ' x₂) z) →
      R D A₁ y₁ y₂)
    {n n' : Nat} {s s' : Quality} {dnames : List Name} {Lt Ls : Name → NestLeaf}
    {P : Name → Term 0 [] → Term 0 [] → Prop} {nv : Nat} {μ : Nest Name}
    {v₁ v₂ : Lifting.Variables} {ρ₁ ρ₂ : Lifting 0 [] []}
    {φ₁ φ₂ : Name → Term 0
      ((Scope.extend [] (List.replicate nv (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    {k' : Nat} (L : Fin k' → Level 0) {marks : Name → Nat → Prop}
    (hrec : ∀ {Ψ : Scope} (Λ : Nesting Name Ψ) (σ σ' θ₂ θ₂' : Subst 0 [] Ψ),
      Subst.PositionsOf names κ r Grade.one Ss₁ Λ σ σ' →
      Subst.PositionsOf names κ r Grade.one Ss₂ Λ θ₂ θ₂' →
      ∀ (B : Term k' Ψ) (D : Name), B.blockNest dnames = .direct D →
      B.nest (fun _ => none) @Λ = μ →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B) →
      ∀ t₁ t₂, Ls D ((B.substLevels L).subst σ') t₁ t₂ →
      P D ((B.substLevels L).subst σ) ((B.substLevels L).subst θ₂) →
      ∀ {Ξ₁ Ξ₂ : Scope} {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level 0)} {ps₁ ps₂ : List Grade}
        (a₁ : InstanceArgs 0 [] (Ξ₁.extend nv)) (a₂ : InstanceArgs 0 [] (Ξ₂.extend nv)),
        Term.LevelEquiv ((B.substLevels L).subst σ') (.inst D qs₁ ls₁ ps₁ a₁) →
        Term.LevelEquiv ((B.substLevels L).subst θ₂') (.inst D qs₂ ls₂ ps₂ a₂) →
        Lt D ((B.substLevels L).subst σ) ((φ₁ D).motiveAt (a₁.varying nv) t₁)
          ((φ₂ D).motiveAt (a₂.varying nv) t₂))
    (hLt : s = .prop → ∀ D A x₁ y₁ x₂ y₂, Lt D A x₁ y₁ → Lt D A x₂ y₂) :
    {pps : List Parameter} → {Θt : Telescope 0 [] pps} → {rs : Nat → Nest NestLeaf} →
      {St : FieldsRel} → TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θt St →
      ∀ (Ψ : Scope) (Θ : Telescope k' Ψ pps) (Λ : Nesting Name Ψ) (Λl : Nesting NestLeaf Ψ)
        (σ σ' θ₂ θ₂' : Subst 0 [] Ψ), Θt = (Θ.substLevels L).subst σ →
      (∀ i, rs i = ((Θ.nestIn (Nest.marks dnames Lt) @Λl)[i]?).getD .plain) →
      Nesting.Rel (fun D Y => Y = R D) @Λ @Λl →
      Subst.PositionsOf names κ r Grade.one Ss₁ Λ σ σ' →
      Subst.PositionsOf names κ r Grade.one Ss₂ Λ θ₂ θ₂' →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Telescope.Positive marks x Θ) →
      NestTelPos sig ι E .map P (Nest.marks dnames id) (Nest.marks dnames id) @Λ @Λ
        (Θ.substLevels L) @σ @θ₂ →
      ∀ (Ss' : FieldsRel), TelRel sig ι n' (fun m _ => levelRel sig ι m) s'
        (fun i => (((Θ.nest dnames)[i]?).getD .plain).map Ls) ((Θ.substLevels L).subst σ') Ss' →
      ∀ (ts₁ ts₂ : Args 0 [] pps), Ss' ts₁.terms ts₂.terms →
      ∀ (Θ₁ Θ₂ Θr₁ Θr₂ : Telescope 0 [] pps) (ys₁ ys₂ ws₁ ws₂ : Terms 0 [])
        (pr₁ pr₂ : List Parameter) (rs₁ : Args 0 [] pr₁) (rs₂ : Args 0 [] pr₂),
      Telescope.LevelEquiv ((Θ.substLevels L).subst σ) Θ₁ →
      Telescope.LevelEquiv ((Θ.substLevels L).subst θ₂) Θ₂ →
      Telescope.LevelEquiv ((Θ.substLevels L).subst σ') Θr₁ →
      Telescope.LevelEquiv ((Θ.substLevels L).subst θ₂') Θr₂ →
      Terms.Resumed (sig.interpret ι) names r qs ls ps κ nv μ Ss₁ gs₁ (Θ.nest dnames)
        (Θ.nestIn (fun _ => none) @Λ) (Θ₁.typesAt ts₁) ts₁.terms ys₁ ws₁ →
      Terms.Resumed (sig.interpret ι) names r qs ls ps κ nv μ Ss₂ gs₂ (Θ.nest dnames)
        (Θ.nestIn (fun _ => none) @Λ) (Θ₂.typesAt ts₂) ts₂.terms ys₂ ws₂ →
      Terms.ResultTerms (sig.interpret ι) v₁ ρ₁ φ₁ (Θ.nest dnames) pps (Θr₁.typesAt ts₁)
        ts₁.terms rs₁ → ys₁ = rs₁.terms →
      Terms.ResultTerms (sig.interpret ι) v₂ ρ₂ φ₂ (Θ.nest dnames) pps (Θr₂.typesAt ts₂)
        ts₂.terms rs₂ → ys₂ = rs₂.terms →
      St ws₁ ws₂ ∧ (s = .prop → St ws₁ ws₁)
  | _, _, _, _, .nil =>
    fun Ψ Θ Λ Λl σ σ' θ₂ θ₂' hΘt hrsΘ hΛ hσ hθ hpos hP Ss' hS ts₁ ts₂ hts
      Θ₁ Θ₂ Θr₁ Θr₂ ys₁ ys₂ ws₁ ws₂ pr₁ pr₂ rs₁ rs₂ hΘ₁ hΘ₂ hΘr₁ hΘr₂ h₁ h₂ hr₁ hy₁ hr₂ hy₂ => by
    cases Θ
    cases Θ₁
    cases Θ₂
    cases ts₁
    cases ts₂
    cases h₁
    cases h₂
    exact ⟨trivial, fun _ => trivial⟩
  | _, _, _, _, .cons hA hF G hG _ hrs =>
    have ihG := fun a h => TelRel.resumed hd hEq hleaf L hrec hLt (hG a h)
    fun Ψ Θ Λ Λl σ σ' θ₂ θ₂' hΘt hrsΘ hΛ hσ hθ hpos hP Ss' hS ts₁ ts₂ hts
      Θ₁ Θ₂ Θr₁ Θr₂ ys₁ ys₂ ws₁ ws₂ pr₁ pr₂ rs₁ rs₂ hΘ₁ hΘ₂ hΘr₁ hΘr₂ h₁ h₂ hr₁ hy₁ hr₂ hy₂ => by
    cases Θ with
    | cons q p B Θr => ?_
    simp only [Telescope.substLevels, Telescope.subst] at hΘt hP
    simp only [Telescope.substLevels, Telescope.subst, Telescope.nest] at hS
    simp only [Telescope.substLevels, Telescope.subst] at hΘ₁ hΘ₂ hΘr₁ hΘr₂
    simp only [Telescope.nest, Telescope.nestIn] at h₁ h₂ hr₁ hr₂
    cases hΘt
    cases ts₁ with
    | cons t₁ ts₁ => ?_
    cases ts₂ with
    | cons t₂ ts₂ => ?_
    cases hΘ₁ with
    | cons _ _ hA₁ hΘ₁ => ?_
    cases hΘ₂ with
    | cons _ _ hA₂ hΘ₂ => ?_
    cases hΘr₁ with
    | cons _ _ hAr₁ hΘr₁ => ?_
    cases hΘr₂ with
    | cons _ _ hAr₂ hΘr₂ => ?_
    simp only [Telescope.typesAt, Args.terms] at h₁ h₂ hr₁ hr₂ hts
    have hrs0 : B.nest (Nest.marks dnames Lt) @Λl = .plain := (hrsΘ 0).symm.trans hrs
    have hposB : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B :=
      fun e x hx => (hpos e x hx).cons_inv.1
    generalize hnb : B.blockNest dnames = nb at h₁ h₂ hr₁ hr₂ hS
    generalize hnu : B.nest (fun _ => none) @Λ = nu at h₁ h₂
    cases h₁ with
    | recursive _ _ =>
      rw [(Term.nest_marks_of_blockNest_direct dnames Lt Λl hnb).1] at hrs0
      exact nomatch hrs0
    | positioned hν _ _ =>
      rw [Term.nest_marks_of_blockNest dnames Lt (fun _ _ => rfl) Λl B hnb] at hrs0
      exact (hν (hnu ▸ (Term.nest_rel₃ hΛ B).eq_plain.1.1 hrs0)).elim
    | plain h₁ => ?_
    cases h₂ with
    | positioned hν _ _ => exact absurd rfl hν
    | plain h₂ => ?_
    cases hr₁ with
    | plain hr₁ => ?_
    cases hr₂ with
    | plain hr₂ => ?_
    cases hS with
    | nested hrs' => exact (hrs' rfl).elim
    | cons hA' hF' G' hG' _ _ => ?_
    obtain ⟨ht, hts⟩ := hts
    have heq : (B.substLevels L).subst σ' = (B.substLevels L).subst σ :=
      Term.subst_positionsOf_plain (names := names) (κ := κ) (r := r) L hσ hposB hnu
    rw [heq] at hA'
    cases Computesι.det hd hA hA'
    have hFF := FieldRel.unique hd (levelRel_isPer_lt hd (max n n'))
      (hF.levelLe (Nat.le_max_left n n')) _ _ (hF'.levelLe (Nat.le_max_right n n'))
    have hFt := (hFF t₁ t₂).2 ht
    have hFp := FieldRel.isPer hd (levelRel_isPer_lt hd n) hF
    have hF'p := FieldRel.isPer hd (levelRel_isPer_lt hd n') hF'
    have hval := hF.validEqTerm hd hA hFt
    have hP' := (NestTelPos.inv_unmarked ((Term.nest_substLevels _ L B).trans hnb) hP).2 t₁ t₂
      fun _ => hval
    have hS' := hG' t₁ (hF'p.left ht)
    rw [Telescope.subst_lift_single_snoc] at hS'
    have ih := ihG t₁ (hFp.left hFt) _ Θr
      (Nesting.lift (e := .var) @Λ) (Nesting.lift (e := .var) @Λl)
      (Subst.snoc (e := .var) σ t₁) (Subst.snoc (e := .var) σ' t₁) (Subst.snoc (e := .var) θ₂ t₂)
      (Subst.snoc (e := .var) θ₂' t₂) (Telescope.subst_lift_single_snoc σ t₁ _)
      (fun i => by rw [hrsΘ (i + 1)]; rfl) (Nesting.lift_rel₃ hΛ) (hσ.snoc (e₀ := .var) t₁)
      (hθ.snoc (e₀ := .var) t₂)
      (fun e x hx => ?_) hP' _ hS' ts₁ ts₂ hts _ _ _ _ _ _ _ _ _ _ _ _
      (hΘ₁.rest_snoc t₁) (hΘ₂.rest_snoc t₂)
      (hΘr₁.rest_snoc t₁) (hΘr₂.rest_snoc t₂) h₁ h₂ hr₁ hy₁ hr₂ hy₂
    · exact ⟨⟨hFt, ih.1⟩, fun hs => ⟨FieldRel.prop_const hs hF _ _ _ _ hFt, ih.2 hs⟩⟩
    cases x with
    | zero => exact absurd rfl hx
    | succ y => exact (hpos e y hx).cons_inv.2
  | _, _, rs, _, .nested hrs hF G hG =>
    have ihF := fun {ν} hν {A₂} hP {χ A₁' A₂' t₁ t₂ w₁ w₂} =>
      NestRel.resumed hd hEq hleaf hF (ν := ν) hν (A₂ := A₂) hP (χ := χ) (A₁' := A₁')
        (A₂' := A₂') (t₁ := t₁) (t₂ := t₂) (w₁ := w₁) (w₂ := w₂)
    have ihG := fun a => TelRel.resumed hd hEq hleaf L hrec hLt (hG a)
    fun Ψ Θ Λ Λl σ σ' θ₂ θ₂' hΘt hrsΘ hΛ hσ hθ hpos hP Ss' hS ts₁ ts₂ hts
      Θ₁ Θ₂ Θr₁ Θr₂ ys₁ ys₂ ws₁ ws₂ pr₁ pr₂ rs₁ rs₂ hΘ₁ hΘ₂ hΘr₁ hΘr₂ h₁ h₂ hr₁ hy₁ hr₂ hy₂ => by
    cases Θ with
    | cons q p B Θr => ?_
    simp only [Telescope.substLevels, Telescope.subst] at hΘt hP
    simp only [Telescope.substLevels, Telescope.subst, Telescope.nest] at hS
    simp only [Telescope.substLevels, Telescope.subst] at hΘ₁ hΘ₂ hΘr₁ hΘr₂
    simp only [Telescope.nest, Telescope.nestIn] at h₁ h₂ hr₁ hr₂
    cases hΘt
    cases ts₁ with
    | cons t₁ ts₁ => ?_
    cases ts₂ with
    | cons t₂ ts₂ => ?_
    cases hΘ₁ with
    | cons _ _ hA₁ hΘ₁ => ?_
    cases hΘ₂ with
    | cons _ _ hA₂ hΘ₂ => ?_
    cases hΘr₁ with
    | cons _ _ hAr₁ hΘr₁ => ?_
    cases hΘr₂ with
    | cons _ _ hAr₂ hΘr₂ => ?_
    simp only [Telescope.typesAt, Args.terms] at h₁ h₂ hr₁ hr₂ hts
    have hrs0 : rs 0 = B.nest (Nest.marks dnames Lt) @Λl := hrsΘ 0
    have hposB : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive marks x B :=
      fun e x hx => (hpos e x hx).cons_inv.1
    have hrest : ∀ i, rs (i + 1) =
        ((Θr.nestIn (Nest.marks dnames Lt) (Nesting.lift (e := .var) @Λl))[i]?).getD .plain :=
      fun i => by rw [hrsΘ (i + 1)]; rfl
    have hposr : ∀ (e : Scope.Entry) (x : Var (.var :: Ψ) e),
        Nesting.lift (e := .var) @Λ x ≠ .plain → Telescope.Positive marks x Θr := fun e x hx => by
      cases x with
      | zero => exact absurd rfl hx
      | succ y => exact (hpos e y hx).cons_inv.2
    have hb' := fun {nb : Nest Name} (h : B.blockNest dnames = nb) =>
      (Term.nest_substLevels (Nest.marks dnames id) L B).trans h
    generalize hnb : B.blockNest dnames = nb at h₁ h₂ hr₁ hr₂ hS
    generalize hnu : B.nest (fun _ => none) @Λ = nu at h₁ h₂
    cases h₁ with
    | plain _ =>
      rw [hrs0, Term.nest_marks_of_blockNest dnames Lt (fun _ _ => rfl) Λl B hnb] at hrs
      exact (hrs ((Term.nest_rel₃ hΛ B).eq_plain.1.2 hnu)).elim
    | positioned hν hw h₁ =>
      cases h₂ with
      | plain _ => exact absurd rfl hν
      | positioned _ hw₂ h₂ => ?_
      cases hr₁ with
      | plain hr₁ => ?_
      cases hr₂ with
      | plain hr₂ => ?_
      cases hS with
      | nested hrs' => exact (hrs' rfl).elim
      | cons hA' hF' G' hG' _ _ => ?_
      obtain ⟨ht, hts⟩ := hts
      have hF'p := FieldRel.isPer hd (levelRel_isPer_lt hd n') hF'
      have hval := hF'.validEqTerm hd hA' ht
      rw [Term.subst_positionsOf (names := names) (κ := κ) (r := r) L B hσ hposB, hnu] at hval
      have hPP := NestTelPos.inv_unmarked (hb' hnb) hP
      simp only [Term.nest_substLevels, hnu] at hPP
      have hνrel : Nest.Rel (fun D Y => Y = R D) nu (rs 0) := by
        rw [hrs0, Term.nest_marks_of_blockNest dnames Lt (fun _ _ => rfl) Λl B hnb, ← hnu]
        exact Term.nest_rel₃ hΛ B
      have ih := ihF hνrel (hPP.1 hν) hA₁ hA₂ hw hw₂ hval
      have hS' := hG' t₁ (hF'p.left ht)
      rw [Telescope.subst_lift_single_snoc] at hS'
      have ihr := ihG t₁
        _ Θr (Nesting.lift (e := .var) @Λ) (Nesting.lift (e := .var) @Λl)
        (Subst.snoc (e := .var) σ t₁) (Subst.snoc (e := .var) σ' t₁)
        (Subst.snoc (e := .var) θ₂ t₂) (Subst.snoc (e := .var) θ₂' t₂)
        (Telescope.subst_lift_single_snoc σ t₁ _) hrest (Nesting.lift_rel₃ hΛ)
        (hσ.snoc (e₀ := .var) t₁) (hθ.snoc (e₀ := .var) t₂) hposr
        (hPP.2 t₁ t₂ fun h => absurd h hν) _ hS' ts₁ ts₂ hts _ _ _ _ _ _ _ _ _ _ _ _
        (hΘ₁.rest_snoc t₁) (hΘ₂.rest_snoc t₂) (hΘr₁.rest_snoc t₁)
        (hΘr₂.rest_snoc t₂) h₁ h₂ hr₁ hy₁ hr₂ hy₂
      exact ⟨⟨ih.1 _ _ (fun _ => .rfl) (fun _ => .rfl), ihr.1⟩,
        fun hs => ⟨ih.2 hs _ _, ihr.2 hs⟩⟩
    | recursive _ h₁ =>
      cases h₂ with
      | recursive _ h₂ => ?_
      cases hr₁ with
      | recursive hr₁ => ?_
      cases hr₂ with
      | recursive hr₂ => ?_
      simp only [Args.terms] at hy₁ hy₂
      rw [Terms.cons.injEq] at hy₁ hy₂
      obtain ⟨e₁, hy₁⟩ := hy₁
      obtain ⟨e₂, hy₂⟩ := hy₂
      subst e₁ e₂
      cases hS with
      | cons _ _ _ _ _ hrs' => exact nomatch hrs'
      | nested _ hF' G' hG' => ?_
      have hF'' : NestRel sig ι n' (fun m _ => levelRel sig ι m) s' (.direct (Ls _))
          ((B.substLevels L).subst σ') _ := hF'
      cases hF'' with
      | direct _ => ?_
      obtain ⟨ht, hts⟩ := hts
      rw [hrs0, (Term.nest_marks_of_blockNest_direct dnames Lt Λl hnb).1] at hF
      cases hF with
      | direct _ => ?_
      have hPP := NestTelPos.inv_marked (hb' hnb) hP
      have hS' := hG' t₁
      rw [Telescope.subst_lift_single_snoc] at hS'
      have hr := hrec Λ σ σ' θ₂ θ₂' hσ hθ B _ hnb hnu hposB t₁ t₂ ht hPP.1 _ _ hAr₁ hAr₂
      have ihr := ihG t₁
        _ Θr (Nesting.lift (e := .var) @Λ) (Nesting.lift (e := .var) @Λl)
        (Subst.snoc (e := .var) σ t₁) (Subst.snoc (e := .var) σ' t₁)
        (Subst.snoc (e := .var) θ₂ t₂) (Subst.snoc (e := .var) θ₂' t₂)
        (Telescope.subst_lift_single_snoc σ t₁ _) hrest (Nesting.lift_rel₃ hΛ)
        (hσ.snoc (e₀ := .var) t₁) (hθ.snoc (e₀ := .var) t₂) hposr (hPP.2 t₁ t₂) _ hS' ts₁ ts₂ hts
        _ _ _ _ _ _ _ _ _ _ _ _
        (hΘ₁.rest_snoc t₁) (hΘ₂.rest_snoc t₂) (hΘr₁.rest_snoc t₁)
        (hΘr₂.rest_snoc t₂) h₁ h₂ hr₁ hy₁ hr₂ hy₂
      exact ⟨⟨hr, ihr.1⟩, fun hs => ⟨hLt hs _ _ _ _ _ _ hr, ihr.2 hs⟩⟩
termination_by structural _ _ _ _ h => h

end

end Resumed

/-- The relation of an instance of a codata type that computes to a proposition relates any terms
when it relates two. -/
theorem NestRel.inst_prop (hd : sig.Distinct) {n : Nat} {below : LevelRel.Below n} {s : Quality}
    {νs : List (Nest NestLeaf)} {A : Term 0 []} {F : TermRel}
    (h : NestRel sig ι n below s (.inst νs) A F) (hp : ComputesToProp sig ι A)
    {x y x' y' : Term 0 []} (hF : F x y) : F x' y' := by
  cases h with
  | codata h hI hA _ _ hκ =>
    subst hA
    obtain ⟨v, hv, m, b, hb⟩ := hp
    cases Computesι.det hd hv (Whnf.inst ..).computes
    exact absurd (((levelRel_prop_iff.1 hb).isTypeOfSort.unique hd
      (.inst h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl)).1.trans hκ)
      nofun
  | data h hI hA _ _ hκ =>
    subst hA
    obtain ⟨v, hv, m, b, hb⟩ := hp
    cases Computesι.det hd hv (Whnf.inst ..).computes
    exact absurd (((levelRel_prop_iff.1 hb).isTypeOfSort.unique hd
      (.inst h.1 (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl)).1.trans hκ)
      nofun
  | codataProp | dataProp => exact hF

/-- The corecursors of the block from related states, at related instances whose arguments that
do not vary are those of `as₁` at `σ₁`, are equal at their instance: the closed part of `(corec_≡)`,
which the relation of run time also reads, at every state that an observation resumes into. -/
theorem ValidEqTerm₀.corecStates (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls₁ : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls₁ ps)
    (hadm : decl.constraint hI.inst) (hpre' : decl.HasPositions hI.inst → sig.HasPrelude)
    (hnq : decl.HasNested hI.inst → (decl.sort hI.inst).quality = .type)
    {r : Grade}
    (hres : decl.Resumes (sig.interpret ι) hI r)
    {Γ : Scope} {ctx : Context 0 Γ} {as₁ : InstanceArgs 0 Γ decl.scope}
    {Ss₁ Ss₂ : States 0 Γ} {gs₁ gs₂ : DestructorBranches 0 Γ}
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S₁' S₂' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ ∧
        Ss₂.get j = some ⟨decl.varyingParams.length, ps'', S₂'⟩)
    (hg : CorecBranchesEqValid sig ι ctx decl qs ls₁ ps hI as₁ r Ss₁ gs₁ gs₂)
    {σ₁ σ₂ : Subst 0 [] Γ} (hσ : EqSubst sig ι ctx σ₁ σ₂) {j₀ : Nat}
    {T₀ : CodataType decl.sorts decl.grades decl.levels decl.scope} {ps₀ : List Parameter}
    {S₀ : Telescope 0 (Γ.extend decl.varyingParams.length) ps₀}
    {a₀ a₀' : InstanceArgs 0 [] decl.scope} {ts₀ ts₀' : Args 0 [] ps₀}
    (hj₀ : decl.codataTypes[j₀]? = some T₀)
    (hS₀ : Ss₁.get j₀ = some ⟨decl.varyingParams.length, ps₀, S₀⟩)
    (ha₀ : EqSubst sig ι hI.params
      a₀.toSubst a₀'.toSubst)
    (hu₀ : InstanceArgs.LevelEquiv (a₀.uniform decl.varying)
      ((as₁.subst σ₁).uniform decl.varying))
    (hts₀ : EqSubst sig ι (Context.empty.append
      (S₀.subst (Subst.append σ₁ (a₀.varying decl.varying).toSubst))) ts₀.toSubst ts₀'.toSubst) :
    ValidEqTerm₀ sig ι (.corec r T₀.name qs ls₁ ps a₀ ts₀.terms (Ss₁.subst σ₁) (gs₁.subst σ₁))
      (.corec r T₀.name qs ls₁ ps a₀' ts₀'.terms (Ss₂.subst σ₂) (gs₂.subst σ₂))
      (.inst T₀.name qs ls₁ ps a₀) := by
  have hnd := hd.nodup hdecl
  have hn := TypeDeclaration.codataTypes_nodup hnd
  let L := hI.levelSubst
  let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
  have hCE : Context.LevelEquiv ((decl.params hI.inst).substLevels L)
      ((decl.params hI.inst).atLevels ρ) :=
    Context.substLevels_levelEquiv
      (fun i => Level.equivalence.symm (Level.ofNat_closedValue (L i))) _
  have hlev : ∀ {a a₂ a' a'₂ : InstanceArgs 0 [] decl.scope},
      EqSubst sig ι ((decl.params hI.inst).substLevels L) a.toSubst a₂.toSubst →
      InstanceArgs.LevelEquiv a a' → InstanceArgs.LevelEquiv a₂ a'₂ →
      EqSubst sig ι ((decl.params hI.inst).substLevels L) a'.toSubst a'₂.toSubst :=
    fun h h₁ h₂ => EqSubst.levelEquiv hCE.symm (EqSubst.levelEquiv_subst
      (hv.params hI.inst hadm ρ) h₁.toSubst h₂.toSubst (EqSubst.levelEquiv hCE h))
  let corecPairs : Name → InstanceArgs 0 [] decl.scope → TermRel := fun D' a v w =>
    ∃ (j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
      (ps'' : List Parameter) (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps'')
      (a₂ : InstanceArgs 0 [] decl.scope) (ts₁ ts₂ : Args 0 [] ps''),
      decl.codataTypes[j]? = some T' ∧ T'.name = D' ∧
      Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S'⟩ ∧
      EqSubst sig ι ((decl.params hI.inst).substLevels L) a.toSubst a₂.toSubst ∧
      InstanceArgs.LevelEquiv (a.uniform decl.varying) ((as₁.subst σ₁).uniform decl.varying) ∧
      EqSubst sig ι (Context.empty.append
        (S'.subst (Subst.append σ₁ (a.varying decl.varying).toSubst))) ts₁.toSubst ts₂.toSubst ∧
      v = .corec r D' qs ls₁ ps a ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁) ∧
      w = .corec r D' qs ls₁ ps a₂ ts₂.terms (Ss₂.subst σ₂) (gs₂.subst σ₂)
  refine ValidEqTerm₀.corec hd hdecl hv hI hadm corecPairs ?_ (List.mem_of_getElem? hj₀)
    ⟨j₀, T₀, ps₀, S₀, a₀', ts₀, ts₀', hj₀, rfl, hS₀, ha₀, hu₀, hts₀, rfl, rfl⟩
  rintro T' hT' a v w ⟨j, T'', ps'', S', a₂, ts₁, ts₂, hj, hn', hSj, ha, hu, hts, rfl, rfl⟩
  cases List.eq_of_nodup_map hn (List.mem_of_getElem? hj) hT' hn'
  -- Equal positions at related instances of the block resume to corecursors that the candidate
  -- relates, or to equal terms already built.
  have hleaf : sig.HasPrelude → ∀ (χ : Grade) (D'' : Name)
      (A₁ A₂ A₁' A₂' A₁'' x₁ x₂ y₁ y₂ : Term 0 []), D'' ∈ decl.names →
      ((decl.params hI.inst).atLevels ρ).positionRel sig ι
        (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels ρ)
        decl.varying a.toSubst a₂.toSubst D'' A₁ A₂ →
      Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' → Term.LevelEquiv A₁ A₁'' →
      ValidEqTerm₀ sig ι x₁ x₂ (Term.positionAt decl.names
        ((decl.sort hI.inst).substLevels L) r χ (Ss₁.subst σ₁) D'' A₁'') →
      ((decl.sort hI.inst).quality = .type → ∀ z, Computesι sig ι y₁ z ↔
        Computesι sig ι (Term.observed decl.names (some D'') r qs ls₁ ps A₁' (Ss₁.subst σ₁)
          (gs₁.subst σ₁) ((decl.sort hI.inst).substLevels L) χ x₁) z) →
      ((decl.sort hI.inst).quality = .type → ∀ z, Computesι sig ι y₂ z ↔
        Computesι sig ι (Term.observed decl.names (some D'') r qs ls₁ ps A₂' (Ss₂.subst σ₂)
          (gs₂.subst σ₂) ((decl.sort hI.inst).substLevels L) χ x₂) z) →
      (∃ v' w', ((decl.sort hI.inst).quality = .type →
          Computesι sig ι y₁ v' ∧ Computesι sig ι y₂ w') ∧
        ((∃ a', Term.LevelEquiv (.inst D'' qs ls₁ ps a') A₁ ∧ corecPairs D'' a' v' w') ∨
          (decl.sort hI.inst).quality = .prop ∧ ValidEqTerm₀ sig ι v' w' A₁)) ∨
        ValidEqTerm₀ sig ι y₁ y₂ A₁ := by
    intro hpr χ D'' A₁ A₂ A₁' A₂' A₁'' x₁ x₂ y₁ y₂ hD hE hA₁' hA₂' hA₁'' hx hy₁ hy₂
    obtain ⟨T₃, hT₃, rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT' hD
    obtain ⟨j₃, hj₃⟩ := List.mem_iff_getElem?.1 hT₃
    obtain ⟨ps₃, S₃, S₃', hS₃, hS₃'⟩ := hSs j₃ T₃ hj₃
    have hst₁ : (Ss₁.subst σ₁).stateOf decl.names T₃.name =
        some ⟨decl.varyingParams.length, ps₃, S₃.subst (Subst.liftN _ σ₁), Ss₁.sorts j₃⟩ := by
      rw [States.stateOf_subst, States.stateOf_of_get hnd hj₃ hS₃]
      rfl
    have hst₂ : (Ss₂.subst σ₂).stateOf decl.names T₃.name =
        some ⟨decl.varyingParams.length, ps₃, S₃'.subst (Subst.liftN _ σ₂), Ss₂.sorts j₃⟩ := by
      rw [States.stateOf_subst, States.stateOf_of_get hnd hj₃ hS₃']
      rfl
    obtain ⟨lsa, lsw, a', a'₂, rfl, rfl, hlsa, -, haw, hua, -⟩ :=
      decl.positionRel_inv_args hI (hv.params hI.inst hadm _) hE
    obtain ⟨_, a'', rfl, -, hab⟩ := hA₁'.symm.inst_inv_right
    obtain ⟨_, a₂'', rfl, -, hab₂⟩ := hA₂'.symm.inst_inv_right
    obtain ⟨_, a''', rfl, -, hab₃⟩ := hA₁''.symm.inst_inv_right
    simp only [Term.positionAt, hst₁, Term.varyingTerms, InstanceArgs.varyingTerms_varyingParams,
      Telescope.instantiateTerms_terms] at hx
    simp only [Term.observed, hst₁, InstanceArgs.varyingTerms_varyingParams,
      Telescope.instantiateTerms_terms] at hy₁
    simp only [Term.observed, hst₂, InstanceArgs.varyingTerms_varyingParams,
      Telescope.instantiateTerms_terms] at hy₂
    rcases ValidEqTerm₀.positions_inv hpr hx with
      ⟨z₁, z₂, ⟨_, _, _, _, _, hz₁⟩, ⟨_, _, _, _, _, hz₂⟩, hz⟩ |
      ⟨t₁, t₂, ⟨_, _, _, _, _, ht₁⟩, ⟨_, _, _, _, _, ht₂⟩, ht⟩
    · obtain ⟨us₁, us₂, hp₁, hp₂, hus⟩ := ValidEqTerm₀.pack_inv hpr _ _ _ hz
      rw [Telescope.subst_liftN_subst₀_closed] at hus
      have hvar : Subst.LevelEquiv (a'''.varying decl.varying).toSubst
          (a''.varying decl.varying).toSubst :=
        (InstanceArgs.LevelEquiv.split decl.varying (hab₃.trans hab.symm)).2.toSubst
      exact .inl ⟨_, _, fun hs =>
        ⟨(hy₁ hs _).2 ⟨RedStar.resume_next hpr hz₁.1 us₁ hp₁ hs, .corec _ _ _ _ _ _ _ _ _⟩,
          (hy₂ hs _).2 ⟨RedStar.resume_next hpr hz₂.1 us₂ hp₂ hs, .corec _ _ _ _ _ _ _ _ _⟩⟩,
        .inl ⟨a'', .inst _ _ _ hlsa hab, j₃, T₃, ps₃, S₃, a₂'', us₁, us₂, hj₃, rfl, hS₃,
          hlev haw hab.symm hab₂.symm,
          ((InstanceArgs.LevelEquiv.split decl.varying hab).1.trans hua).trans hu,
          EqSubst.levelEquiv (Context.LevelEquiv.append .empty
            (Telescope.LevelEquiv.subst (Subst.LevelEquiv.append (Subst.LevelEquiv.refl _) hvar)
              (Telescope.LevelEquiv.refl _))) hus, rfl, rfl⟩⟩
    · have ht' := ht.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hA₁''.symm
      cases hs : (decl.sort hI.inst).quality
      · have e₁ := fun z => (hy₁ hs z).trans
          (Computesι.redStar_iff hd (RedStar.resume_done hpr ht₁.1 hs))
        have e₂ := fun z => (hy₂ hs z).trans
          (Computesι.redStar_iff hd (RedStar.resume_done hpr ht₂.1 hs))
        exact .inr ((ht'.congr_computes hd (.inr fun z => (e₁ z).symm)).symm.congr_computes hd
          (.inr fun z => (e₂ z).symm)).symm
      · exact .inl ⟨t₁, t₂, nofun, .inr ⟨rfl, ht'⟩⟩
  refine ⟨a₂, r, r, ts₁.terms, ts₂.terms, Ss₁.subst σ₁, Ss₂.subst σ₂, gs₁.subst σ₁,
    gs₂.subst σ₂, ha, rfl, rfl,
    fun d p q ς ps₁ Ξ Θ B ψ hpos bs₁ bs₂ hbs hcp hrq hri hnp => ?_⟩
  have h₀' : sig.HasCodataType T'.name decl T' := ⟨hdecl, List.mem_of_getElem? hj, rfl⟩
  have hmem := TypeDeclaration.mem_codataCases_of hj hpos.mem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
  let c : decl.CodataCase hI.inst := ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hi, hpos⟩
  obtain ⟨g₁, g₂, hg₁, hg₂⟩ := hg.1 c ps'' S' hSj
  have hθ : Subst.LevelEquiv _ _ :=
    hpos.obsSubstOf_corec_withVarying (ls := ls₁) r hu ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁)
  have hbs' := EqSubst.levelEquiv (Context.LevelEquiv.append .empty
    (Telescope.LevelEquiv.subst hθ (Telescope.LevelEquiv.refl _))) hbs
  rw [← InstanceArgs.boundVarying_subst_append,
    ← States.subst_rename_weakenN_append σ₁ (a.varying decl.varying),
    ← DestructorBranches.subst_rename_weakenN_append σ₁ (a.varying decl.varying)] at hbs'
  have hb := ValidEqTerm₀.corecBranch hpos
    (hg.2 c ps'' S' g₁ g₂ hSj hg₁ hg₂)
    (EqSubst.append_varyingTelescope hI.inst L as₁ hσ ha hu) hts hbs'
  rw [InstanceArgs.boundVarying_subst_append, States.subst_rename_weakenN_append,
    DestructorBranches.subst_rename_weakenN_append] at hb
  have hTba : Term.LevelEquiv
      ((B.substLevels L).subst (Subst.append (hpos.obsSubstOf T'.name qs ls₁ ps
        (((as₁.subst σ₁).uniform decl.varying).withVarying (a.varying decl.varying))
        (.corec r T'.name qs ls₁ ps
          (((as₁.subst σ₁).uniform decl.varying).withVarying (a.varying decl.varying))
          ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁))) bs₁.toSubst))
      ((B.substLevels L).subst (Subst.append (hpos.obsSubstOf T'.name qs ls₁ ps a
        (.corec r T'.name qs ls₁ ps a ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁)))
        bs₁.toSubst)) :=
    Term.LevelEquiv.subst (Subst.LevelEquiv.append hθ.symm (Subst.LevelEquiv.refl _))
      (Term.LevelEquiv.refl _)
  -- The observations of the corecursors step to the resumptions of their branches.
  obtain ⟨w₁, hw₁⟩ := hres hj hpos (Subst.append (hpos.obsSubstOf T'.name qs ls₁ ps a
      (.corec r T'.name qs ls₁ ps a ts₁.terms (Ss₁.subst σ₁) (gs₁.subst σ₁))) bs₁.toSubst)
    (Ss₁.subst σ₁) (gs₁.subst σ₁) (g₁.subst (Subst.append (Subst.append (Subst.append σ₁
      (a.varying decl.varying).toSubst) ts₁.toSubst) bs₁.toSubst))
  obtain ⟨w₂, hw₂⟩ := hres hj hpos (Subst.append (hpos.obsSubstOf T'.name qs ls₁ ps a₂
      (.corec r T'.name qs ls₁ ps a₂ ts₂.terms (Ss₂.subst σ₂) (gs₂.subst σ₂))) bs₂.toSubst)
    (Ss₂.subst σ₂) (gs₂.subst σ₂) (g₂.subst (Subst.append (Subst.append (Subst.append σ₂
      (a₂.varying decl.varying).toSubst) ts₂.toSubst) bs₂.toSubst))
  have hred₁ := fun hκ => Red.beta_corec (ι := ι) hd h₀' hI hi hpos hκ hg₁ σ₁ ts₁ bs₁
    (D' := T'.name) (qs' := qs) (ls' := ls₁) (ps'' := ps) (as' := a) (hw := hw₁)
  have hred₂ := fun hκ => Red.beta_corec (ι := ι) hd h₀' hI hi hpos hκ hg₂ σ₂ ts₂ bs₂
    (D' := T'.name) (qs' := qs) (ls' := ls₁) (ps'' := ps) (as' := a₂) (hw := hw₂)
  have hpr : B.blockNest decl.names ≠ .plain → sig.HasPrelude := fun hN =>
    hpre' ⟨j, T', hpos.index, hj, by rw [hpos.nestAt_index]; exact hN⟩
  cases hbn : B.blockNest decl.names with
  | plain =>
    rw [hbn] at hw₁ hw₂
    cases hw₁
    cases hw₂
    simp only [Term.branchResult, hbn, Term.positionsIn] at hb
    replace hb := hb.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hTba
    cases hq : hpos.sort.quality
    · exact .inl (((ValidEqTerm₀.red_iff hd (hred₂ hq)).2
        ((ValidEqTerm₀.red_iff hd (hred₁ hq)).2 hb).symm).symm)
    · exact .inl (hb.prop_any hd (hcp (Term.blockName_eq_none_of_plain hbn) hq))
  | direct D'' =>
    have hbn' := (Term.blockNest_eq_direct B).1 hbn
    have hq := hrq D'' hbn'
    rw [hbn] at hw₁ hw₂
    cases hw₁
    cases hw₂
    simp only [Term.branchResult, hbn, Term.positionsIn] at hb
    rcases hleaf (hpr (hbn ▸ nofun)) _ D'' _ _ _ _ _ _ _ _ _ (Term.blockName_mem hbn')
        (hri D'' hbn' _ _ hbs) (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hTba.symm hb
        (fun hs _ => Computesι.red_iff hd (hred₁ (hq.trans hs)))
        (fun hs _ => Computesι.red_iff hd (hred₂ (hq.trans hs))) with h | h
    · exact .inr (.inl ⟨D'', hbn', h⟩)
    · exact .inl h
  | inst νs =>
    have hbn' : B.blockName decl.names = none := by
      cases hb' : B.blockName decl.names with
      | none => rfl
      | some _ => exact nomatch hbn.symm.trans ((Term.blockNest_eq_direct B).2 hb')
    have hpr' := hpr (hbn ▸ nofun)
    have hq' := hnq ⟨j, T', hpos.index, νs, hj, (hpos.nestAt_index _).trans hbn⟩
    refine .inr (.inr ⟨νs, rfl, fun R _ hleaf' F hF => ?_⟩)
    rw [hbn] at hw₁ hw₂
    replace hb := hb.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
      (Term.LevelEquiv.branchResult _ _ _ _ _ _ hTba)
    simp only [Term.branchResult, hbn] at hb
    -- The positions are instances of the block, which is a universe of types.
    have hEq : ∀ D A₁ A₂, (D ∈ decl.names ∧ ((decl.params hI.inst).atLevels ρ).positionRel
        sig ι (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels ρ)
        decl.varying a.toSubst a₂.toSubst D A₁ A₂) →
        ∀ v k, Computesι sig ι A₁ v → ¬v.IsTypeOfSort sig .prop k := by
      rintro D A₁ A₂ ⟨hD, hE⟩ v k hcv hk
      obtain ⟨T₃, hT₃, rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT' hD
      obtain ⟨lsa, -, a', -, rfl, -, hlsa, -⟩ :=
        decl.positionRel_inv_args hI (hv.params hI.inst hadm _) hE
      cases Computesι.det hd hcv (Whnf.inst ..).computes
      exact absurd ((hk.unique hd (.inst hdecl (TypeDeclaration.codata_name_mem_names hT₃)
        (hI.levelEquiv hlsa) rfl)).1.trans hq') nofun
    have hres' := NestRel.resumed hd hEq
      (fun χ' D A₁ A₂ A₁' A₂' x₁ x₂ y₁ y₂ hE h₁ h₂ hx hy₁ hy₂ =>
        hleaf' D A₁ A₂ y₁ y₂ hE.1 hE.2 (hleaf hpr' χ' D A₁ A₂ A₁' A₂' A₁ x₁ x₂ y₁ y₂ hE.1 hE.2 h₁
          h₂ (Term.LevelEquiv.refl _) hx (fun _ => hy₁) fun _ => hy₂))
      hF (Nest.rel_map (r := fun D Y => Y = R D) (f := R) (fun _ => rfl) _)
      ((hnp νs hbn _ _ hbs).restrict (hbn ▸ Term.blockNest_all decl.names B))
      (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hw₁ hw₂ hb
    cases hq : hpos.sort.quality
    · exact hres'.1 _ _ (fun _ => Computesι.red_iff hd (hred₁ hq))
        (fun _ => Computesι.red_iff hd (hred₂ hq))
    · exact NestRel.inst_prop hd hF (hcp hbn' hq)
        (hres'.1 _ _ (fun _ => Iff.rfl) fun _ => Iff.rfl)

/-- `(corec_≡)` keeps the meaning.

ADE: [`prod-congᵛ`][ADE], in `Definition/LogicalRelation/Substitution/Introductions/Sigma.agda`. -/
theorem ValidEqTermΓ.corec {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls₁ ls₂ : List (Level 0)}
    {ps : List Grade} (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps)
    (hadm : decl.constraint hI₁.inst)
    (hpre : decl.HasPositions hI₁.inst → sigT.HasPrelude)
    (hnq : decl.HasNested hI₁.inst → (decl.sort hI₁.inst).quality = .type)
    {r : Grade}
    (hres : decl.Resumes (sig.interpret ι) hI₁ r)
    {as₁ as₂ : InstanceArgs 0 Γ decl.scope}
    (has : ValidEqInstanceArgsΓ sig ι ctx as₁ as₂
      hI₁.params)
    (hls : ∀ i, hI₁.levelSubst i ≈ hI₂.levelSubst i)
    {Ss₁ Ss₂ : States 0 Γ} {gs₁ gs₂ : DestructorBranches 0 Γ} {h' : Nat}
    {ps' : List Parameter} {S₁ : Telescope 0 (Γ.extend decl.varyingParams.length) ps'}
    {ss₁ ss₂ : Args 0 Γ ps'} (hh : decl.codataTypes[h']? = some T)
    (hS₁ : Ss₁.get h' = some ⟨decl.varyingParams.length, ps', S₁⟩)
    (hss : ValidEqArgsΓ sig ι ctx ss₁ ss₂ (S₁.subst₀ (as₁.varying decl.varying).toSubst₀))
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S₁' S₂' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss₁.get j = some ⟨decl.varyingParams.length, ps'', S₁'⟩ ∧
        Ss₂.get j = some ⟨decl.varyingParams.length, ps'', S₂'⟩)
    (hg : CorecBranchesEqValid sig ι ctx decl qs ls₁ ps hI₁ as₁ r Ss₁ gs₁ gs₂) :
    ValidEqTermΓ sig ι ctx (.corec r D qs ls₁ ps as₁ ss₁.terms Ss₁ gs₁)
      (.corec r D qs ls₂ ps as₂ ss₂.terms Ss₂ gs₂) (.inst D qs ls₁ ps as₁) := by
  obtain ⟨h₀, hv⟩ := hent.hasCodataType h
  have hctx := has.1
  have hd := hctx.distinct
  have hD : T.name = D := h.2.2
  subst hD
  have hpre' : decl.HasPositions hI₁.inst → sig.HasPrelude :=
    fun he e he' => (hent e (hpre he e he')).1
  have hcl : ∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ →
      ValidEqTerm₀ sig ι
        (.corec r T.name qs ls₁ ps (as₁.subst σ₁) (ss₁.subst σ₁).terms (Ss₁.subst σ₁)
          (gs₁.subst σ₁))
        (.corec r T.name qs ls₁ ps (as₂.subst σ₂) (ss₂.subst σ₂).terms (Ss₂.subst σ₂)
          (gs₂.subst σ₂))
        (.inst T.name qs ls₁ ps (as₁.subst σ₁)) := fun σ₁ σ₂ hσ => by
    have hss₀ : EqSubst sig ι (Context.empty.append (S₁.subst (Subst.append σ₁
        ((as₁.subst σ₁).varying decl.varying).toSubst))) (ss₁.subst σ₁).toSubst
        (ss₂.subst σ₂).toSubst := by
      have h := hss.2 σ₁ σ₂ hσ
      rwa [Telescope.subst_subst₀_toSubst₀, ← InstanceArgs.varying_subst,
        Telescope.subst_liftN_subst₀_closed] at h
    exact ValidEqTerm₀.corecStates hd h₀.1 hv hI₁ hadm hpre' hnq hres hSs hg hσ hh hS₁
      (has.2 σ₁ σ₂ hσ) (InstanceArgs.LevelEquiv.refl _) hss₀
  refine ⟨⟨hctx, fun σ₁ σ₂ hσ => ?_⟩, fun σ₁ σ₂ hσ => ?_⟩
  · have hI := (ValidEqTerm₀.instCodata hd h₀ hv hI₁ hadm (has.2 σ₁ σ₂ hσ)).trans
      (ValidEqTerm₀.instCodata hd h₀ hv hI₁ hadm (has.2 σ₂ σ₂ (hσ.right hctx))).symm
    show ValidEqType₀ sig ι (.inst T.name qs ls₁ ps (as₁.subst σ₁))
      (.inst T.name qs ls₁ ps (as₁.subst σ₂))
    revert hI
    rw [TypeDeclaration.AsMany.sort, TypeDeclaration.sortAt, Universe.substLevels]
    cases (decl.sort hI₁.inst).quality
    · exact ValidEqTerm₀.univType
    · exact ValidEqTerm₀.propType
  · rw [Term.corec_subst, Term.corec_subst]
    exact (hcl σ₁ σ₂ hσ).levelEquiv (Term.LevelEquiv.refl _)
      (.corec r T.name qs ps (Level.ListEquiv.of_getFin hI₁.levels hI₂.levels hls)
        (InstanceArgs.LevelEquiv.refl _) (Terms.LevelEquiv.refl _) (States.LevelEquiv.refl _)
        (DestructorBranches.LevelEquiv.refl _))
      (Term.LevelEquiv.refl _)

/-- `(corec)` keeps the meaning. -/
theorem ValidTermΓ.corec {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ}
    (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sigT.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    (hpre : decl.HasPositions hI.inst → sigT.HasPrelude)
    (hnq : decl.HasNested hI.inst → (decl.sort hI.inst).quality = .type)
    {r : Grade}
    (hres : decl.Resumes (sig.interpret ι) hI r)
    {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      hI.params)
    {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ} {h' : Nat} {ps' : List Parameter}
    {S : Telescope 0 (Γ.extend decl.varyingParams.length) ps'} {ss : Args 0 Γ ps'}
    (hh : decl.codataTypes[h']? = some T)
    (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
    (hss : ValidArgsΓ sig ι ctx ss (S.subst₀ (as.varying decl.varying).toSubst₀))
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
    (hg : CorecBranchesValid sig ι ctx decl qs ls ps hI as r Ss gs) :
    ValidTermΓ sig ι ctx (.corec r D qs ls ps as ss.terms Ss gs) (.inst D qs ls ps as) :=
  ValidEqTermΓ.corec hent h hI hI hadm hpre hnq hres has (fun _ => Level.equivalence.refl _)
    hh hS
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
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    (hpre : decl.HasPositions hI.inst → sigT.HasPrelude)
    (hnq : decl.HasNested hI.inst → (decl.sort hI.inst).quality = .type)
    {r : Grade}
    (hres : decl.Resumes (sig.interpret ι) hI r)
    {as : InstanceArgs 0 Γ decl.scope}
    (has : ValidInstanceArgsΓ sig ι ctx as
      hI.params)
    {Ss : States 0 Γ} {gs : DestructorBranches 0 Γ} {h' i : Nat} {ps' : List Parameter}
    {S : Telescope 0 (Γ.extend decl.varyingParams.length) ps'} {ss : Args 0 Γ ps'} {d : Name}
    {p q ς : Grade} {ps₀ : List Parameter} {Ξ₀ : Scope} {Θ₀ : Telescope decl.levels Ξ₀ ps₀}
    {B₀ : Term decl.levels (Ξ₀.extend ps₀.length)} {ψ₀ : ResultOwnership Grade ps₀.length}
    {g : Term 0 (((Γ.extend decl.varyingParams.length).extend ps'.length).extend ps₀.length)}
    {bs : Args 0 Γ ps₀} (hh : decl.codataTypes[h']? = some T)
    (hS : Ss.get h' = some ⟨decl.varyingParams.length, ps', S⟩)
    (hss : ValidArgsΓ sig ι ctx ss (S.subst₀ (as.varying decl.varying).toSubst₀))
    (hi : decl.codataCases[i]? = some (h', T, d))
    (hpos : (T.body hI.inst).Pos d p q ς Ξ₀ Θ₀ B₀ ψ₀)
    (hgi : gs.get i = some ⟨decl.varyingParams.length, ps'.length, ps₀.length, g⟩)
    (hbs : ValidArgsΓ sig ι ctx bs ((Θ₀.substLevels hI.levelSubst).subst
      (hpos.obsSubstOf D qs ls ps as (Term.corec r D qs ls ps as ss.terms Ss gs))))
    (hSs : ∀ j T', decl.codataTypes[j]? = some T' →
      ∃ (ps'' : List Parameter) (S' : Telescope 0 (Γ.extend decl.varyingParams.length) ps''),
        Ss.get j = some ⟨decl.varyingParams.length, ps'', S'⟩)
    (hg : CorecBranchesValid sig ι ctx decl qs ls ps hI as r Ss gs) {w : Term 0 Γ}
    (hw : Term.Resumed (sig.interpret ι) decl.names r qs ls ps
      hI.sort
      (ψ₀.constant.getD .unrestrictedUnrestricted) Ss gs (B₀.blockNest decl.names)
      (((B₀.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls ps as
          (Term.corec r D qs ls ps as ss.terms Ss gs)))).instantiate bs)
      (((g.instantiate ((bs.rename (Ren.weakenN _)).rename (Ren.weakenN ps'.length))).instantiate
        (ss.rename (Ren.weakenN _))).instantiate (as.varying decl.varying)) w) :
    ValidEqTermΓ sig ι ctx (.obs D qs ls ps as (.corec r D qs ls ps as ss.terms Ss gs) d bs.terms) w
      (((B₀.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls ps as
          (Term.corec r D qs ls ps as ss.terms Ss gs)))).instantiate bs) := by
  have hc := ValidTermΓ.corec hent h hI hadm hpre hnq hres has hh hS hss hSs hg
  have hobs := ValidEqTermΓ.obs hent h hI hI hadm hpos has (fun _ => Level.equivalence.refl _)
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
    have hp : ComputesToProp sig ι ((((B₀.substLevels hI.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf T.name qs ls ps as
          (Term.corec r T.name qs ls ps as ss.terms Ss gs)))).instantiate bs).subst σ₁) := by
      rw [Term.instantiate_subst, Term.subst_subst_of (Subst.liftN_subst_of _ scope_subst)]
      exact (ValidEqTerm₀.obs hd h₀ hv hI hadm hpos (has.2 σ₁ σ₁ hσ₁) (hc.2 σ₁ σ₁ hσ₁)
        hbs').2.2 hq
    exact (hobs.2 σ₁ σ₂ hσ).prop_any hd hp
  have scope_subst₂ : ∀ {a} (x : Var Ξ₀ a),
      (hpos.obsSubstOf T.name qs ls ps as (.corec r T.name qs ls ps as ss.terms Ss gs) x).subst
        (Subst.liftN a.params.length σ₂) =
      hpos.obsSubstOf T.name qs ls ps (as.subst σ₂) (.corec r T.name qs ls ps (as.subst σ₂)
        (ss.subst σ₂).terms (Ss.subst σ₂) (gs.subst σ₂)) x := fun x => by
    rw [hpos.obsSubstOf_subst]
    simp only [Term.subst, ← Args.terms_subst]
  have hw₂ := hw.subst σ₂
  rw [Term.instantiate₃_subst_closed, Term.instantiate_subst,
    Term.subst_subst_of (Subst.liftN_subst_of _ scope_subst₂), Term.instantiate_eq_subst,
    Term.subst_append, ← InstanceArgs.varying_subst] at hw₂
  have hred := Red.beta_corec (ι := ι) hd h₀ hI hi hpos hq hgi σ₂ (ss.subst σ₂) (bs.subst σ₂)
    (D' := T.name) (qs' := qs) (ls' := ls) (ps'' := ps) (as' := as.subst σ₂) (hw := hw₂)
  have h₁ := hobs.2 σ₁ σ₂ hσ
  simp only [Term.subst, ← Args.terms_subst] at h₁
  have h₂ := ((ValidEqTerm₀.red_iff hd hred).1 h₁.symm).symm
  simp only [Term.subst, ← Args.terms_subst]
  exact h₂

end

end Sic.Core
