module

public import Sic.Core.Meaning.StructuralEquality.Terms
import Sic.Core.Syntax.Signature

/-!
# Parts of Equal Terms

This module reads, in the graph of a level, that the parts of equal terms are equal: the
observations of two equal terms of a codata type are equal, each for its destructor at the
observations of the first term before it, and the fields of two equal constructors are equal, each
in the type of its entry at the fields of the first constructor before it.

An unfolding of the structural equality compares what follows an entry, or a destructor, at equal
terms only, so that the comparison of two relations of run time, each of which reads one of two
equal terms, needs that the parts of these terms be equal.
The equality of the observations of two terms gives in turn the types of the arguments and of the
results of the destructors after them, at two structurally equal instances.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section Definitions

variable (sig : Signature) (ι : Interpretation) (n : Nat)

/-- Each term of `t̄` is equal to the one of `ū` in the type of its entry of `Θ`, at the terms of
`t̄` before it. -/
def GraphEqTerms : {ps : List Parameter} → Telescope 0 [] ps → Terms 0 [] → Terms 0 [] → Prop
  | _, .nil, .nil, .nil => True
  | _, .cons _ _ A Θ, .cons t ts, .cons u us =>
    GraphEq sig ι n A t u ∧ GraphEqTerms (Θ.subst₀ (Subst₀.single t)) ts us
  | _, _, _, _ => False

/-- Each abstraction of `o₁` is equal to the one of `o₂` for its destructor, at the abstractions of
`o₁` for the destructors before it. -/
def GraphEqDes : {Γ : Scope} → {ns : List Name} → Destructors 0 Γ ns → Subst 0 [] Γ →
    Observations → Observations → Prop
  | _, _, .nil, _, _, _ => True
  | _, _, .cons (d := d) (ps := ps) _ _ _ Θ _ B _ ψ ds, θ, o₁, o₂ =>
    (∀ ts us : Args 0 [] ps, GraphEqTel sig ι n (Θ.subst θ) ts.terms us.terms →
      GraphEq sig ι n (B.subst (Subst.append θ ts.toSubst)) ((o₁ d ps).subst ts.toSubst)
        ((o₂ d ps).subst us.toSubst)) ∧
    GraphEqDes ds (Subst.snoc (e := .secondOrder ps ψ) θ (o₁ d ps)) o₁ o₂

end Definitions

variable {sig : Signature} {ι : Interpretation} {n : Nat}

/-! ## Telescopes and Destructors -/

/-- The terms that the relation of a telescope relates are equal, when the relations at its
positions are contained in the graph. -/
theorem TelRel.graphEqTerms (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s : Quality} {rs : Nat → Nest NestLeaf} {ps : List Parameter} {Θ : Telescope 0 [] ps}
    {S : FieldsRel} :
    TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S →
    (∀ i, Nest.All (NestLeaf.WithinGraph sig ι n) (rs i)) →
    ∀ {Θ' : Telescope 0 [] ps}, StructTel sig ι n Θ Θ' → ∀ ts us, S ts us →
      GraphEqTerms sig ι n Θ ts us
  | .nil, _, _, _, .nil, .nil, _ => trivial
  | .nil, _, _, _, .nil, .cons _ _, h | .nil, _, _, _, .cons _ _, _, h => h.elim
  | .cons .., _, .cons _ _ _ _, _, .nil, _, h | .nested .., _, .cons _ _ _ _, _, .nil, _, h =>
    h.elim
  | .cons .., _, .cons _ _ _ _, _, .cons _ _, .nil, h
  | .nested .., _, .cons _ _ _ _, _, .cons _ _, .nil, h => h.elim
  | .cons hA hF _ hG _ _, hrs, .cons _ _ _ _, hT, .cons t ts, .cons _u us, ⟨h, h'⟩ =>
    have hl := (FieldRel.isPer hd hP hF).left h
    have ht := (GraphEq.iff hd hP hA hF _ _).2 h
    ⟨ht, TelRel.graphEqTerms hd hP (hG t hl) (fun i => hrs (i + 1))
      ((hT.cons_inv hd hP).2 t t ((GraphEq.isPer hd hP _).left ht)) ts us h'⟩
  | .nested _ hF _ hG, hrs, .cons _ _ _ _, hT, .cons t ts, .cons _u us, ⟨h, h'⟩ =>
    have ht := hF.graphEq hd hP (hrs 0) (hT.cons_inv hd hP).1.inGraph h
    ⟨ht, TelRel.graphEqTerms hd hP (hG t) (fun i => hrs (i + 1))
      ((hT.cons_inv hd hP).2 t t ((GraphEq.isPer hd hP _).left ht)) ts us h'⟩
termination_by structural h => h

/-- A type of a sort of the quality `q` relates alike in the graph terms that compute alike, or all
its terms when `q` is the quality of the propositions. -/
theorem GraphEq.congr_computes (hd : sig.Distinct) {A a a' b b' : Term 0 []} {q : Quality}
    (hA : ∃ v k, Computesι sig ι A v ∧ v.IsTypeOfSort sig q k)
    (ha : q = .prop ∨ ∀ w, Computesι sig ι a w ↔ Computesι sig ι a' w)
    (hb : q = .prop ∨ ∀ w, Computesι sig ι b w ↔ Computesι sig ι b' w)
    (h : GraphEq sig ι n A a b) : GraphEq sig ι n A a' b' := by
  obtain ⟨s, F, hF, h⟩ := h
  refine ⟨s, F, hF, ?_⟩
  cases hF with
  | plain hv hF =>
    obtain ⟨v, k, hv', hk⟩ := hA
    cases Computesι.det hd hv hv'
    cases hF with
    | univ _ hu | univBelow _ _ _ hu =>
      have hq : q ≠ .prop := by
        rintro rfl
        first
          | exact nomatch (hk.unique hd hu.isTypeOfSort).1
          | exact nomatch (hk.unique hd (levelRel_univ_iff.1 hu).isTypeOfSort).1
      simpa only [TermRel.computed, ha.resolve_left hq, hb.resolve_left hq] using h
    | prop | propBelow => exact h

/-- For two abstractions `o₁` and `o₂` that the relation `F` of the first destructor relates, and
two others `f₁` and `f₂` that compute as them, the graph relates at equal arguments `f₁` to `f₂`,
`f₁` to itself, and `o₁` to `f₁`, when `F` is contained in the graph and the destructor is the first
one of two structurally equal sequences. -/
theorem AbstractionRel.graphEq_congr (hd : sig.Distinct)
    (hP : ∀ m, m < n → (levelRel sig ι m).IsPer) {Γ : Scope} {d : Name} {ns : List Name}
    {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {κ : Universe 0} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns} {θ : Subst 0 [] Γ}
    {ds' : Destructors 0 Γ (d :: ns)} {θ' : Subst 0 [] Γ}
    (hD : StructDes sig ι n (.cons (d := d) p q ς Θ κs B κ ψ ds) ds' @θ @θ') {SΘ : FieldsRel}
    {F : Terms 0 [] → TermRel}
    (hΘ : TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain) (Θ.subst θ) SΘ)
    (hF : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ t u, F ts.terms t u →
      GraphEq sig ι n (B.subst (Subst.append θ ts.toSubst)) t u)
    (hBresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u) {o₁ o₂ f₁ f₂ : Observations}
    (h : AbstractionRel (ps := ps) SΘ F (o₁ d ps) (o₂ d ps))
    (h₁ : ObsEquiv sig ι .type (.cons (d := d) p q ς Θ κs B κ ψ ds) f₁ o₁)
    (h₂ : ObsEquiv sig ι .type (.cons (d := d) p q ς Θ κs B κ ψ ds) f₂ o₂) (ts us : Args 0 [] ps)
    (hts : GraphEqTel sig ι n (Θ.subst θ) ts.terms us.terms) :
    let E := GraphEq sig ι n (B.subst (Subst.append θ ts.toSubst))
    E ((f₁ d ps).subst ts.toSubst) ((f₂ d ps).subst us.toSubst) ∧
      E ((f₁ d ps).subst ts.toSubst) ((f₁ d ps).subst us.toSubst) ∧
      E ((o₁ d ps).subst ts.toSubst) ((f₁ d ps).subst us.toSubst) := by
  intro E
  have hSp := TelRel.isPer hd hP (fun _ => .plain) hΘ
  have hts' := (GraphEqTel.iff hd hP hΘ _ _).1 hts
  have hE : E ((o₁ d ps).subst ts.toSubst) ((o₂ d ps).subst us.toSubst) :=
    hF ts (hSp.left hts') _ _ (h ts us hts')
  have hE₁ : E ((o₁ d ps).subst ts.toSubst) ((o₁ d ps).subst us.toSubst) :=
    h.graphEq_left hd hP (B := fun ts => B.subst (Subst.append θ ts.toSubst)) hΘ hF hBresp ts us hts
  have hB : ∃ v k, Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v ∧
      v.IsTypeOfSort sig κ.quality k := by
    cases hD with
    | cons _ hG hB =>
      obtain ⟨v, _, hv, _, hvw⟩ := hB ts us ((GraphEqTel.iff hd hP hG _ _).1 hts)
      exact ⟨v, _, hv, hvw.hasStruct.1⟩
  have hc : ∀ {f o : Observations}, ObsEquiv sig ι .type (.cons (d := d) p q ς Θ κs B κ ψ ds) f o →
      ∀ τ, κ.quality = .prop ∨
        ∀ w, Computesι sig ι ((o d ps).subst τ) w ↔ Computesι sig ι ((f d ps).subst τ) w :=
    fun hf τ => by
      cases hq : κ.quality with
      | prop => exact .inl rfl
      | type => exact .inr fun w => ((hf.resolve_left nofun) .here hq τ w).symm
  exact ⟨hE.congr_computes hd hB (hc h₁ _) (hc h₂ _), hE₁.congr_computes hd hB (hc h₁ _) (hc h₁ _),
    hE₁.congr_computes hd hB (.inr fun _ => .rfl) (hc h₁ _)⟩

/-- Observations that compute as two that the relation of destructors relates are equal in the
graph, when the relations at the positions of the destructors are contained in it. -/
theorem DesRel.graphEqDes (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {s : Quality} {rs : Nat → Nest NestLeaf} {Γ : Scope} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ : Subst 0 [] Γ} {S : ObsRel} :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s rs ds @θ S →
    (∀ i, Nest.All (NestLeaf.WithinGraph sig ι n) (rs i)) →
    ∀ {ds' : Destructors 0 Γ ns} {θ' : Subst 0 [] Γ}, StructDes sig ι n ds ds' @θ @θ' →
      ∀ o₁ o₂ f₁ f₂, S o₁ o₂ → ObsEquiv sig ι .type ds f₁ o₁ → ObsEquiv sig ι .type ds f₂ o₂ →
        GraphEqDes sig ι n ds @θ f₁ f₂
  | .nil, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .cons (ps := ps) (B := B) (θ := θ) hΘ F hB hF _ hBresp G hG hresp _ _, hrs, _, _, hD,
      o₁, o₂, f₁, f₂, ⟨h, h'⟩, h₁, h₂ => by
    have hgr : ∀ ts : Args 0 [] ps, _ → ∀ t u, F ts.terms t u ↔
        GraphEq sig ι n (B.subst (Subst.append θ ts.toSubst)) t u := fun ts hts t u =>
      have ⟨_, hv⟩ := hB ts hts
      (GraphEq.iff hd hP hv (hF ts hts _ hv) t u).symm
    have key := AbstractionRel.graphEq_congr hd hP hD hΘ (fun ts hts t u => (hgr ts hts t u).1)
      hBresp h h₁ h₂
    have hSp := TelRel.isPer hd hP (fun _ => .plain) hΘ
    have hF₁ := fun ts us hts => (key ts us ((GraphEqTel.iff hd hP hΘ _ _).2 hts)).2
    have hD' := hD
    cases hD' with
    | cons _ _ _ _ _ _ =>
      exact ⟨fun ts us hts => (key ts us hts).1, DesRel.graphEqDes hd hP
        (hG _ fun ts us hts => (hgr ts (hSp.left hts) _ _).2 (hF₁ ts us hts).1)
        (fun i => hrs (i + 1)) ((hD.cons_inv hd hP).2.2 _ _ fun ts us hts => (key ts us hts).2.1)
        o₁ o₂ f₁ f₂ ((hresp _ _ (fun ts us hts => (hgr ts (hSp.left hts) _ _).2 (hF₁ ts us hts).2)
          o₁ o₂).1 h') h₁.tail h₂.tail⟩
  | .recursive (ps := ps) (B := B) (θ := θ) hr hΘ F hF hBresp G hG, hrs, _, _, hD,
      o₁, o₂, f₁, f₂, ⟨h, h'⟩, h₁, h₂ => by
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
      have key := AbstractionRel.graphEq_congr hd hP hD hΘ hgr hBresp h h₁ h₂
      exact ⟨fun ts us hts => (key ts us hts).1, DesRel.graphEqDes hd hP (hG _)
        (fun i => hrs (i + 1)) ((hD.cons_inv hd hP).2.2 _ _ fun ts us hts => (key ts us hts).2.1)
        o₁ o₂ f₁ f₂ h' h₁.tail h₂.tail⟩
  | .nested (ps := ps) (B := B) (θ := θ) hr hΘ F hF hBresp G hG, hrs, _, _, hD,
      o₁, o₂, f₁, f₂, ⟨h, h'⟩, h₁, h₂ => by
    have hD' := hD
    cases hD' with
    | cons _ _ _ _ _ _ =>
      have hgr : ∀ ts : Args 0 [] ps, _ → ∀ t u, F ts.terms t u →
          GraphEq sig ι n (B.subst (Subst.append θ ts.toSubst)) t u := fun ts hts t u h =>
        (hF ts hts).graphEq hd hP (hrs 0)
          ((hD.cons_inv hd hP).2.1 ts ts ((GraphEqTel.iff hd hP hΘ _ _).2 hts)).inGraph h
      have key := AbstractionRel.graphEq_congr hd hP hD hΘ hgr hBresp h h₁ h₂
      exact ⟨fun ts us hts => (key ts us hts).1, DesRel.graphEqDes hd hP (hG _)
        (fun i => hrs (i + 1)) ((hD.cons_inv hd hP).2.2 _ _ fun ts us hts => (key ts us hts).2.1)
        o₁ o₂ f₁ f₂ h' h₁.tail h₂.tail⟩
termination_by structural h => h

/-! ## Canonical Terms -/

/-- Two terms equal in a type of a universe of types compute to canonical terms equal in it. -/
theorem GraphEq.computes (hd : sig.Distinct) {A w t u : Term 0 []} {k : Nat}
    (hA : Computesι sig ι A w) (hw : w.IsTypeOfSort sig .type k) (h : GraphEq sig ι n A t u) :
    ∃ v v', Computesι sig ι t v ∧ Computesι sig ι u v' ∧ GraphEq sig ι n A v v' := by
  obtain ⟨s, F, hF, h⟩ := h
  cases hF with
  | plain hA' hF =>
    cases Computesι.det hd hA hA'
    have hF' := hF
    cases hF' with
    | univ | univBelow =>
      obtain ⟨v, v', hv, hv', h⟩ := h
      exact ⟨v, v', hv, hv', s, _, .plain hA hF, v, v', hv.2.computes, hv'.2.computes, h⟩
    | prop h' => exact nomatch (hw.unique hd h'.isTypeOfSort).1
    | propBelow _ _ h' =>
      exact nomatch (hw.unique hd (levelRel_prop_iff.1 h').isTypeOfSort).1

section Instances

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls : List (Level 0)}
  {ps : List Grade} {as : InstanceArgs 0 [] decl.scope} {w : Term 0 []}

/-- Two terms equal in an instance of a codata type compute to canonical terms, and observations
that compute as those of these canonical terms are equal. -/
theorem GraphEq.graphEqDes (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    (hs : StructUpTo sig ι n (.inst D qs ls ps as) w) {t₁ t₂ : Term 0 []}
    (ht : GraphEq sig ι n (.inst D qs ls ps as) t₁ t₂) :
    ∃ v₁ v₂ o₁ o₂, Computesι sig ι t₁ v₁ ∧ Computesι sig ι t₂ v₂ ∧
      v₁.CanonicalObservations sig D o₁ ∧ v₂.CanonicalObservations sig D o₂ ∧ ∀ f₁ f₂,
        ObsEquiv sig ι .type ((T.body hI.inst).substLevels hI.levelSubst) f₁ o₁ →
        ObsEquiv sig ι .type ((T.body hI.inst).substLevels hI.levelSubst) f₂ o₂ →
        GraphEqDes sig ι n ((T.body hI.inst).substLevels hI.levelSubst) as.toSubst f₁ f₂ := by
  obtain ⟨s, F, hF, hx⟩ := ht
  cases hF with
  | plain hA hF =>
    cases Computesι.det hd computesι_inst hA
    obtain ⟨m, hm, _, hu, rfl⟩ := FieldRel.codata_type hd hT hI.toAsMany hκ hF
    cases hu with
    | data h' _ hv' => exact (hd.inst_data_codata h' hT hv'.symm).elim
    | codata h' hI₂ hv' hadm hκ₂ hn₂ E hE hv₂ S hS hr hb hm' =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique hT h' hv'
      obtain ⟨v₁, v₂, h₁, h₂, hx⟩ := hx
      obtain ⟨hdecl, hTm, rfl⟩ := hT
      obtain ⟨_, _, _, _, hds⟩ := hs.codata hd ⟨hdecl, hTm, rfl⟩ hI
      obtain ⟨o₁, o₂, ho₁, ho₂, hs'⟩ := CodataType.blockRel_unfold hm'
        (TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)) hTm hv₂ hx
      rw [hr _ Family.gfp_respects _ hTm _ hv₂] at hs'
      refine ⟨v₁, v₂, o₁, o₂, h₁, h₂, ho₁, ho₂, fun f₁ f₂ => DesRel.graphEqDes hd hP
        ((hS _ (Family.gfp_respects.restrict hE.isPer) _ hTm _ hI _ hv₂).levelLe hm)
        (fun i => Nest.All.map_rel₃ (r := fun Y _ _ => NestLeaf.WithinGraph sig ι n Y)
          (fun D' _ A hA t u h => ?_) (Destructors.nestAt_all _ _ i)) hds o₁ o₂ f₁ f₂ hs'⟩
      obtain ⟨v, w, ht, hu, hx⟩ := h A (.refl _)
      exact CodataType.blockRel_graphEq hdecl hI hE
        (fun hT hI'' hl hE' hbb _ t u hx => ⟨.type, _, .plain computesι_inst ((FieldRel.univ rfl
          (.codata hT hI'' rfl hadm hκ (hl.trans hn₂) E hE' hbb S hS hr hb hm')).levelLe hm), hx⟩)
        hx.1 hA ⟨v, w, ht, hu, hx.2⟩

/-- The observations of two canonical terms equal in an instance of a codata type are equal. -/
theorem GraphEq.observations (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    (hs : StructUpTo sig ι n (.inst D qs ls ps as) w) {v v' : Term 0 []}
    {o : Observations} (hv : GraphEq sig ι n (.inst D qs ls ps as) v v')
    (hv' : Computesι sig ι v' v') (ho : v.CanonicalObservations sig D o) :
    ∃ o', v'.CanonicalObservations sig D o' ∧
      GraphEqDes sig ι n ((T.body hI.inst).substLevels hI.levelSubst) as.toSubst o o' := by
  obtain ⟨v₁, v₂, o₁, o₂, h₁, h₂, ho₁, ho₂, h⟩ := hv.graphEqDes hd hP hT hI hκ hs
  cases Computesι.det hd h₁ ho.computes
  cases Computesι.det hd h₂ hv'
  cases Term.CanonicalObservations.unique ho ho₁
  exact ⟨o₂, ho₂, h _ _ (.inr fun _ _ _ _ => .rfl) (.inr fun _ _ _ _ => .rfl)⟩

/-- Two canonical terms equal in an instance of a data type are constructors of the same name, whose
fields are equal. -/
theorem GraphEq.fields (hd : sig.Distinct) (hP : ∀ m, m < n → (levelRel sig ι m).IsPer)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    (hs : StructUpTo sig ι n (.inst D qs ls ps as) w) {v v' : Term 0 []}
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {ts : Terms 0 []}
    (hv : GraphEq sig ι n (.inst D qs ls ps as) v v') (hv' : Computesι sig ι v' v')
    (ho : v.IsCtor D c.name ts) :
    ∃ ts', v'.IsCtor D c.name ts' ∧
      GraphEqTerms sig ι n (c.fieldsAt hI.inst hI.levelSubst as) ts ts' := by
  obtain ⟨s, F, hF, hx⟩ := hv
  cases hF with
  | plain hA hF =>
    cases Computesι.det hd computesι_inst hA
    obtain ⟨m, hm, _, hu, rfl⟩ := FieldRel.data_type hd hT hI.toAsMany hκ hF
    cases hu with
    | codata h' _ hA' => exact (hd.inst_data_codata hT h' hA').elim
    | data h' hI₂ hA' hadm hκ₂ hn₂ E hE hv₂ S hS hr hb hm' =>
      obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique hT h' hA'
      have hv₀ : Computesι sig ι v v := by
        obtain ⟨_, _, _, _, _, rfl⟩ := ho
        exact (Whnf.ctor _ _ _ _ _ _ _).computes
      obtain ⟨v₁, v₂, h₁, h₂, hx⟩ := hx
      cases Computesι.det hd h₁ hv₀
      cases Computesι.det hd h₂ hv'
      obtain ⟨_, _, _, _, htel⟩ := hs.data hd hT hI
      obtain ⟨hdecl, hTm, rfl⟩ := hT
      obtain ⟨T', hTm', hD, c', hc', ts₁, ts₂, ho₁, ho₂, hs'⟩ :=
        DataType.blockRel_inv hE.isPer hm' hb hv₂ hx
      cases List.eq_of_nodup_map (TypeDeclaration.dataTypes_nodup (hd.nodup hdecl)) hTm' hTm hD
      obtain ⟨-, he, rfl⟩ := ho.inj ho₁
      cases List.eq_of_nodup_map (hd.constructors_nodup ⟨hdecl, hTm, rfl⟩) hc hc' he
      rw [hr _ Family.lfp_respects _ hTm _ hc _ hv₂] at hs'
      refine ⟨ts₂, ho₂, TelRel.graphEqTerms hd hP
        ((hS _ (Family.lfp_respects.restrict hE.isPer) _ hTm _ hc _ hI _ hv₂).levelLe hm)
        (fun i => Nest.All.map_rel₃ (r := fun Y _ _ => NestLeaf.WithinGraph sig ι n Y)
          (fun D' _ A hA t u h => ?_) (Telescope.nestAt_all _ _ i))
        (htel c hc) _ _ hs'⟩
      obtain ⟨v, w, ht, hu, hx⟩ := h A (.refl _)
      exact DataType.blockRel_graphEq hdecl hI hE hm' hb
        (fun hT hI'' hl hE' hbb _ t u hx => ⟨.type, _, .plain computesι_inst ((FieldRel.univ rfl
          (.data hT hI'' rfl hadm hκ (hl.trans hn₂) E hE' hbb S hS hr hb hm')).levelLe hm), hx⟩)
        hx.1 hA ⟨v, w, ht, hu, hx.2⟩

end Instances

/-- The terms that the relation of the graph for an instance relates are canonical, and equal in
this instance. -/
theorem UnivRel.graphEq_inst {D : Name} {Δ : Scope} {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} {as : InstanceArgs 0 [] Δ} {R : TermRel}
    (h : UnivRel sig ι n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R) {t u : Term 0 []}
    (ht : R t u) :
    Computesι sig ι t t ∧ Computesι sig ι u u ∧ GraphEq sig ι n (.inst D qs ls ps as) t u := by
  suffices hw : Computesι sig ι t t ∧ Computesι sig ι u u from
    ⟨hw.1, hw.2, .type, _, .plain computesι_inst (.univ rfl h), t, u, hw.1, hw.2, ht⟩
  generalize hv : Term.inst D qs ls ps as = v at h
  cases h with
  | univ | prop => cases hv
  | data _ _ _ _ _ _ E hE hv₀ S _ _ hb hm =>
    obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, rfl⟩, ⟨_, _, _, _, _, rfl⟩, _⟩ :=
      DataType.blockRel_inv hE.isPer hm hb hv₀ ht
    exact ⟨(Whnf.ctor _ _ _ _ _ _ _).computes, (Whnf.ctor _ _ _ _ _ _ _).computes⟩
  | codata _ _ _ _ _ _ E hE hv₀ S _ _ hb hm =>
    obtain ⟨_, _, _, _, _, ho, ho', _⟩ := Family.gfp_consistent hm _ _ hv₀ _ ht
    exact ⟨ho.computes, ho'.computes⟩

end Sic.Core
