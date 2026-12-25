module

public import Sic.Core.Meaning.StructuralEquality.Terms
import Sic.Core.Syntax.Signature

/-!
# Terms Equal to Themselves

This module reads, in the graph of a level, that a term is equal to itself: the fields of a
constructor equal to itself are equal to themselves, each in the type of its entry at the fields
before it, and so are the observations of a corecursor equal to itself, each for its destructor at
the observations before it.

An unfolding of the structural equality compares what follows an entry, or a destructor, at equal
terms only, so that the comparison of two relations that read one term, as those of run time do,
needs that the parts of this term be equal to themselves.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section Definitions

variable (sig : Signature) (ι : Interpretation) (n : Nat)

/-- Each term of `t̄` is equal to itself in the type of its entry of `Θ`. -/
def SelfTel : {ps : List Parameter} → Telescope 0 [] ps → Terms 0 [] → Prop
  | _, .cons _ _ A Θ, .cons t ts =>
    GraphEq sig ι n A t t ∧ SelfTel (Θ.subst₀ (Subst₀.single t)) ts
  | _, _, _ => True

/-- Each abstraction of `o` is equal to itself for its destructor. -/
def SelfDes : {Γ : Scope} → {ns : List Name} → Destructors 0 Γ ns → Subst 0 [] Γ → Observations →
    Prop
  | _, _, .nil, _, _ => True
  | _, _, .cons (d := d) (ps := ps) _ _ _ Θ _ B _ ψ ds, θ, o =>
    (∀ ts us : Args 0 [] ps, GraphEqTel sig ι n (Θ.subst θ) ts.terms us.terms →
      GraphEq sig ι n (B.subst (Subst.append θ ts.toSubst)) ((o d ps).subst ts.toSubst)
        ((o d ps).subst us.toSubst)) ∧
    SelfDes ds (Subst.snoc (e := .secondOrder ps ψ) θ (o d ps)) o

end Definitions

variable {sig : Signature} {ι : Interpretation} {n : Nat}

/-! ## Telescopes and Destructors -/

/-- The terms that the relation of a telescope relates to others are equal to themselves, when the
relations at its positions are contained in the graph. -/
theorem TelRel.selfTel (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s : Quality} {rs : Nat → Nest NestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S →
    (∀ i, Nest.All (NestLeaf.WithinGraph sig ι n) (rs i)) →
    ∀ {Θ' : Telescope 0 [] ps}, StructTel sig ι n Θ Θ' → ∀ ts us, S ts us → SelfTel sig ι n Θ ts
  | .nil, _, _, _, _, _, _ => trivial
  | .cons .., _, .cons _ _ _ _, _, .nil, _, h | .nested .., _, .cons _ _ _ _, _, .nil, _, h =>
    h.elim
  | .cons .., _, .cons _ _ _ _, _, .cons _ _, .nil, h
  | .nested .., _, .cons _ _ _ _, _, .cons _ _, .nil, h => h.elim
  | .cons hA hF _ hG _ _, hrs, .cons _ _ _ _, hT, .cons t ts, .cons _u us, ⟨h, h'⟩ =>
    have hl := (FieldRel.isPer hd hP hF).left h
    have ht := (GraphEq.iff hd hP hA hF _ _).2 hl
    ⟨ht, TelRel.selfTel hd hP (hG t hl) (fun i => hrs (i + 1)) ((hT.cons_inv hd hP).2 t t ht)
      ts us h'⟩
  | .nested _ hF _ hG, hrs, .cons _ _ _ _, hT, .cons t ts, .cons _u us, ⟨h, h'⟩ =>
    have ht := (GraphEq.isPer hd hP _).left
      (hF.graphEq hd hP (hrs 0) (hT.cons_inv hd hP).1.inGraph h)
    ⟨ht, TelRel.selfTel hd hP (hG t) (fun i => hrs (i + 1)) ((hT.cons_inv hd hP).2 t t ht)
      ts us h'⟩
termination_by structural h => h

/-- The observations that the relation of destructors relates to themselves are equal to themselves,
when the relations at their positions are contained in the graph. -/
theorem DesRel.selfDes (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s : Quality} {rs : Nat → Nest NestLeaf} {Γ : Scope} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : ObsRel} :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s rs ds @θ S →
    (∀ i, Nest.All (NestLeaf.WithinGraph sig ι n) (rs i)) →
    ∀ {ds' : Destructors 0 Γ ns} {θ' : Subst 0 [] Γ}, StructDes sig ι n ds ds' @θ @θ' →
      ∀ o, S o o → SelfDes sig ι n ds @θ o
  | .nil, _, _, _, _, _, _ => trivial
  | .cons (ps := ps) (B := B) (θ := θ) hΘ F hB hF _ hBresp G hG _ _ _, hrs, _, _, hD, o,
      ⟨h, h'⟩ => by
    have hD' := hD
    cases hD' with
    | cons _ _ _ _ _ _ =>
      have hgr : ∀ ts : Args 0 [] ps, _ → ∀ t u, F ts.terms t u →
          GraphEq sig ι n (B.subst (Subst.append θ ts.toSubst)) t u := fun ts hts t u h =>
        have ⟨_, hv⟩ := hB ts hts
        ⟨_, _, .plain hv (hF ts hts _ hv), h⟩
      exact ⟨h.graphEq_left hd hP hΘ hgr hBresp,
        DesRel.selfDes hd hP (hG _ h) (fun i => hrs (i + 1)) (hD.rest hd hP hΘ hgr hBresp h) o h'⟩
  | .recursive (ps := ps) (B := B) (θ := θ) hr hΘ F hF hBresp G hG, hrs, _, _, hD, o,
      ⟨h, h'⟩ => by
    have hD' := hD
    have hY := hrs 0
    rw [hr] at hY
    cases hY with | direct hY => ?_
    cases hD' with
    | cons _ _ _ _ _ _ =>
      have hgr : ∀ ts : Args 0 [] ps, _ → ∀ t u, F ts.terms t u →
          GraphEq sig ι n (B.subst (Subst.append θ ts.toSubst)) t u := fun ts hts t u h =>
        hY _ ((hD.cons_inv hd hP).2.1 ts ts ((GraphEqTel.iff hd hP hΘ _ _).2 hts)).inGraph _ _
          ((hF ts hts _ _).1 h)
      exact ⟨h.graphEq_left hd hP hΘ hgr hBresp,
        DesRel.selfDes hd hP (hG _) (fun i => hrs (i + 1)) (hD.rest hd hP hΘ hgr hBresp h) o h'⟩
  | .nested (ps := ps) (B := B) (θ := θ) hr hΘ F hF hBresp G hG, hrs, _, _, hD, o,
      ⟨h, h'⟩ => by
    have hD' := hD
    cases hD' with
    | cons _ _ _ _ _ _ =>
      have hgr : ∀ ts : Args 0 [] ps, _ → ∀ t u, F ts.terms t u →
          GraphEq sig ι n (B.subst (Subst.append θ ts.toSubst)) t u := fun ts hts t u h =>
        (hF ts hts).graphEq hd hP (hrs 0)
          ((hD.cons_inv hd hP).2.1 ts ts ((GraphEqTel.iff hd hP hΘ _ _).2 hts)).inGraph h
      exact ⟨h.graphEq_left hd hP hΘ hgr hBresp,
        DesRel.selfDes hd hP (hG _) (fun i => hrs (i + 1)) (hD.rest hd hP hΘ hgr hBresp h) o h'⟩
termination_by structural h => h

/-! ## Canonical Terms -/

/-- A type gives a term equal to itself the same equality at the canonical term that it computes
to. -/
theorem GraphEq.computes (hd : sig.Distinct) {A t v : Term 0 []} (h : GraphEq sig ι n A t t)
    (ht : Computesι sig ι t v) : GraphEq sig ι n A v v := by
  obtain ⟨s, F, hF, h⟩ := h
  refine ⟨s, F, hF, ?_⟩
  cases hF with
  | plain _ hF =>
    cases hF with
    | univ | univBelow =>
      obtain ⟨v', w', hv, hw, h⟩ := h
      cases Computesι.det hd hv ht
      cases Computesι.det hd hw ht
      exact ⟨v, v, ht.2.computes, ht.2.computes, h⟩
    | prop | propBelow => exact h

section Instances

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {w : Term 0 []}

/-- The observations of a term equal to itself in an instance of a codata type are equal to
themselves. -/
theorem GraphEq.selfDes (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    (hs : StructUpTo sig ι n (.inst D qs ls ps as) w) {v : Term 0 []} {o : Observations}
    (hv : GraphEq sig ι n (.inst D qs ls ps as) v v) (ho : v.CorecObservations D o) :
    SelfDes sig ι n ((T.body hI.inst).substLevels hI.levelSubst) as.toSubst o := by
  obtain ⟨s, F, hF, hx⟩ := hv
  cases hF with
  | plain hA hF =>
    cases Computesι.det hd computesι_inst hA
    obtain ⟨m, hm, _, hu, rfl⟩ := FieldRel.codata_type hd hT hI.toAsMany hκ hF
    cases hu with
    | data h' _ hv' => exact (hd.inst_data_codata h' hT hv'.symm).elim
    | codata h' hI₂ hv' hκ₂ hn₂ E hE hv₂ S hS hr hb hm' =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique hT h' hv'
      have hc : Computesι sig ι v v := by
        obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := ho
        exact (Whnf.corec _ _ _ _ _ _ _ _ _).computes
      obtain ⟨v₁, v₂, h₁, h₂, hx⟩ := hx
      cases Computesι.det hd h₁ hc
      cases Computesι.det hd h₂ hc
      obtain ⟨hdecl, hTm, rfl⟩ := hT
      obtain ⟨_, _, _, _, hds⟩ := hs.codata hd ⟨hdecl, hTm, rfl⟩ hI
      obtain ⟨o₁, o₂, ho₁, ho₂, hs'⟩ := CodataType.blockRel_unfold hm'
        (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hTm hv₂ hx
      cases Term.CorecObservations.unique ho ho₁
      cases Term.CorecObservations.unique ho ho₂
      rw [hr _ Family.gfp_respects _ hTm _ hv₂] at hs'
      refine DesRel.selfDes hd hP
        ((hS _ (Family.gfp_respects.restrict hE.isPer) _ hTm _ hI _ hv₂).levelLe hm)
        (fun i => Nest.All.map_rel₃ (r := fun Y _ _ => NestLeaf.WithinGraph sig ι n Y)
          (fun D' _ A hA t u h => ?_) (Destructors.nestAt_all _ _ i)) hds o hs'
      obtain ⟨v, w, ht, hu, hx⟩ := h A (.refl _)
      exact CodataType.blockRel_graphEq hdecl hI hE
        (fun hT hI'' hl hE' hbb _ t u hx => ⟨.type, _, .plain computesι_inst ((FieldRel.univ rfl
          (.codata hT hI'' rfl hκ (hl.trans hn₂) E hE' hbb S hS hr hb hm')).levelLe hm), hx⟩)
        hx.1 hA ⟨v, w, ht, hu, hx.2⟩

/-- The fields of a term equal to itself in an instance of a data type are equal to themselves. -/
theorem GraphEq.selfTel (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    (hs : StructUpTo sig ι n (.inst D qs ls ps as) w) {v : Term 0 []}
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {ts : Terms 0 []}
    (hv : GraphEq sig ι n (.inst D qs ls ps as) v v) (ho : v.IsCtor D c.name ts) :
    SelfTel sig ι n (c.fieldsAt hI.inst hI.levelSubst as) ts := by
  obtain ⟨s, F, hF, hx⟩ := hv
  cases hF with
  | plain hA hF =>
    cases Computesι.det hd computesι_inst hA
    obtain ⟨m, hm, _, hu, rfl⟩ := FieldRel.data_type hd hT hI.toAsMany hκ hF
    cases hu with
    | codata h' _ hv' => exact (hd.inst_data_codata hT h' hv').elim
    | data h' hI₂ hv' hκ₂ hn₂ E hE hv₂ S hS hr hb hm' =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique hT h' hv'
      have hc' : Computesι sig ι v v := by
        obtain ⟨_, _, _, _, _, rfl⟩ := ho
        exact (Whnf.ctor _ _ _ _ _ _ _).computes
      obtain ⟨v₁, v₂, h₁, h₂, hx⟩ := hx
      cases Computesι.det hd h₁ hc'
      cases Computesι.det hd h₂ hc'
      obtain ⟨_, _, _, _, htel⟩ := hs.data hd hT hI
      obtain ⟨hdecl, hTm, rfl⟩ := hT
      obtain ⟨T', hTm', hD, c', hc', ts₁, ts₂, ho₁, ho₂, hs'⟩ :=
        DataType.blockRel_inv hE.isPer hm' hb hv₂ hx
      cases List.eq_of_nodup_map (TypeDeclaration.dataTypes_nodup (hd.nodup hdecl)) hTm' hTm hD
      obtain ⟨-, he, rfl⟩ := ho.inj ho₁
      cases List.eq_of_nodup_map (hd.constructors_nodup ⟨hdecl, hTm, rfl⟩) hc hc' he
      obtain ⟨-, -, rfl⟩ := ho.inj ho₂
      rw [hr _ Family.lfp_respects _ hTm _ hc _ hv₂] at hs'
      refine TelRel.selfTel hd hP
        ((hS _ (Family.lfp_respects.restrict hE.isPer) _ hTm _ hc _ hI _ hv₂).levelLe hm)
        (fun i => Nest.All.map_rel₃ (r := fun Y _ _ => NestLeaf.WithinGraph sig ι n Y)
          (fun D' _ A hA t u h => ?_) (Telescope.nestAt_all _ _ i))
        (htel c hc) _ _ hs'
      obtain ⟨v, w, ht, hu, hx⟩ := h A (.refl _)
      exact DataType.blockRel_graphEq hdecl hI hE hm' hb
        (fun hT hI'' hl hE' hbb _ t u hx => ⟨.type, _, .plain computesι_inst ((FieldRel.univ rfl
          (.data hT hI'' rfl hκ (hl.trans hn₂) E hE' hbb S hS hr hb hm')).levelLe hm), hx⟩)
        hx.1 hA ⟨v, w, ht, hu, hx.2⟩

end Instances

/-- A canonical term that the relation of the graph for an instance relates to itself is equal to
itself in this instance. -/
theorem UnivRel.graphEq_inst {D : Name} {Δ : Scope} {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} {as : InstanceArgs 0 [] Δ} {R : TermRel}
    (h : UnivRel sig ι n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R) {t : Term 0 []}
    (ht : R t t) : GraphEq sig ι n (.inst D qs ls ps as) t t := by
  refine have hw : Computesι sig ι t t := ?_
    ⟨.type, _, .plain computesι_inst (.univ rfl h), t, t, hw, hw, ht⟩
  generalize hv : Term.inst D qs ls ps as = v at h
  cases h with
  | univ | prop => cases hv
  | data _ _ _ _ _ E hE hv₀ S _ _ hb hm =>
    obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, rfl⟩, _⟩ :=
      DataType.blockRel_inv hE.isPer hm hb hv₀ ht
    exact (Whnf.ctor _ _ _ _ _ _ _).computes
  | codata _ _ _ _ _ E hE hv₀ S _ _ hb hm =>
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩, _⟩ :=
      Family.gfp_consistent hm _ _ hv₀ _ ht
    exact (Whnf.corec _ _ _ _ _ _ _ _ _).computes

end Sic.Core
