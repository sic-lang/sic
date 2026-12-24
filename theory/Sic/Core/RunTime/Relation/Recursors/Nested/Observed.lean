module

public import Sic.Core.RunTime.Relation.Recursors.Nested.Observations
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.RunTime.Relation.DeclaredTypes
import Sic.Core.Soundness.Corecursors
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature

/-!
# Destructors of a Nested Field at Run Time

This module reads the relation of run time of the destructors of an instance at one of them: the
observation of an address that the relation relates to a term evaluates to an address that the
relation of the result, at the nesting of the destructor, relates to the observation of the term.

ADE have no nested fields.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation} {P : Program}

/-! ## Destructors That Do Not Read the Computation

The relation of a destructor at run time relates an address to a body that computes as a body that
it relates to this address, when the relations of its results do not read the computation. -/

theorem RunAbstractionRel.congr_computes {ps : List Parameter} {i : Nat}
    {ψ : ResultOwnership Grade ps.length} {ς : Grade} {RΘ : RunFieldsRel}
    {Rb : Terms 0 [] → RunRel} {f g : Term 0 (Scope.extend [] ps.length)} {H : Heap} {a : Nat}
    (hRb : ∀ H' (ts : Args 0 [] ps) bs, RΘ H' ts.terms bs → RunLeafCongr sig ι (Rb ts.terms))
    (hfg : ∀ τ w, Computesι sig ι (f.subst τ) w ↔ Computesι sig ι (g.subst τ) w)
    (h : RunAbstractionRel P i ψ ς RΘ Rb g H a) : RunAbstractionRel P i ψ ς RΘ Rb f H a :=
  fun H' hH ts bs hts ϖ =>
    let ⟨w, H'', tr, hev, hR⟩ := h H' hH ts bs hts ϖ
    ⟨w, H'', tr, hev, (hRb H' ts bs hts H'' _ _ w fun u => hfg ts.toSubst u).2 hR⟩

/-- The relation of run time of an abstraction holds of any abstraction whose observation evaluates
as that of another, when the relation of its result does not read the terms. -/
theorem RunAbstractionRel.of_irrelevant {ps : List Parameter} {i : Nat}
    {ψ : ResultOwnership Grade ps.length} {ς : Grade} {RΘ : RunFieldsRel}
    {Rb : Terms 0 [] → RunRel} {f g : Term 0 (Scope.extend [] ps.length)} {H : Heap} {a : Nat}
    (hRb : ∀ H' (ts : Args 0 [] ps) bs, RΘ H' ts.terms bs →
      ∀ H'' t t' w, Rb ts.terms H'' t w → Rb ts.terms H'' t' w)
    (h : RunAbstractionRel P i ψ ς RΘ Rb g H a) : RunAbstractionRel P i ψ ς RΘ Rb f H a :=
  fun H' hH ts bs hts ϖ =>
    let ⟨w, H'', tr, hev, hw⟩ := h H' hH ts bs hts ϖ
    ⟨w, H'', tr, hev, hRb H' ts bs hts _ _ _ _ hw⟩

/-- The relation of run time of a type at a nesting with a position, whose relations at its
positions relate terms of types only, does not read the terms when the type computes to a
proposition. -/
theorem RunNestRel.irrelevant_of_prop (hd : sig.Distinct) {n : Nat} {τ : Nest RunNestLeaf}
    {A : Term 0 []} {R : RunRel} (hR : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) τ A R)
    (hτ : τ ≠ .plain)
    (hτq : Nest.All (RunLeafOfTypes sig ι) τ)
    (hA : ∃ v, Computesι sig ι A v ∧ ∃ k, v.IsTypeOfSort sig .prop k) :
    ∀ H t t' a, R H t a → R H t' a := by
  obtain ⟨v, hv, k, hk⟩ := hA
  cases hR with
  | plain => exact absurd rfl hτ
  | direct =>
    cases hτq with
    | direct hT =>
      intro H t _ a hY
      obtain ⟨_, hk'⟩ := hT _ H t a hY v hv
      exact nomatch (hk.unique hd hk').1
  | codata h hI hA _ hκ =>
    subst hA
    cases Computesι.det hd (Whnf.inst ..).computes hv
    have hq := (hk.unique hd
      (.inst h.1 (h.2.2 ▸ TypeDeclaration.codata_name_mem_names h.2.1) hI rfl)).1
    rw [hκ] at hq
    exact nomatch hq
  | data h hI hA _ hκ =>
    subst hA
    cases Computesι.det hd (Whnf.inst ..).computes hv
    have hq := (hk.unique hd
      (.inst h.1 (h.2.2 ▸ TypeDeclaration.name_mem_names h.2.1) hI rfl)).1
    rw [hκ] at hq
    exact nomatch hq
  | codataProp | dataProp => exact fun _ _ _ _ _ => trivial

/-- What the relation `y` given at a position keeps: the terms that compute as terms that it
relates, and types of a sort of the quality of the types. -/
structure RunLeaf (sig : Signature) (ι : Interpretation) (y : RunNestLeaf) : Prop where
  /-- It relates the terms that compute as terms that it relates. -/
  congr : ∀ B, RunLeafCongr sig ι (y B)
  /-- It relates terms of types only. -/
  types : RunLeafOfTypes sig ι y

/-! ## A Destructor Read at Run Time -/

/-- The relation of run time of the destructors of an instance, at one that run time uses: its
arguments are a telescope of run time, and an address that the relation relates to observations
equivalent to `f` is observed at them as an address that the relation of the result, at its nesting,
relates to the observation `f`, when `f` is valid at the results without position. -/
theorem RunNestDesRel.observed (hd : sig.Distinct) {n : Nat} {D : Name}
    {mark : Name → Option RunNestLeaf} (hmark : ∀ E y, mark E = some y → RunLeaf sig ι y)
    {f : Observations} {d : Name} {p q ς : Grade} {ps : List Parameter}
    (hp : p ∉ Mode.oneOne.erased) :
    {Γ : Scope} → {nms : List Name} → {ds : Destructors 0 Γ nms} → {ν : Nesting RunNestLeaf Γ} →
      {θ : Subst 0 [] Γ} → {S : RunObsRel} →
      RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D mark @ν ds @θ S →
      Nesting.All (RunLeaf sig ι) @ν →
      (∀ (d : Name) (p q ς : Grade) (ps : List Parameter) (Ξ : Scope) (Θ : Telescope 0 Ξ ps)
        (B : Term 0 (Ξ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
        (hpos : ds.Pos d p q ς Ξ Θ B ψ),
        B.nest mark (Nesting.liftN ps.length (hpos.nesting @ν)) = .plain → ∀ ts us : Args 0 [] ps,
        EqSubst sig ι (Context.empty.append (Θ.subst (hpos.obsSubst f θ))) ts.toSubst us.toSubst →
        ValidEqTerm₀ sig ι ((f d ps).subst ts.toSubst) ((f d ps).subst us.toSubst)
          (B.subst (Subst.append (hpos.obsSubst f θ) ts.toSubst))) →
      ∀ {Ξ : Scope} {Θ : Telescope 0 Ξ ps} {B : Term 0 (Ξ.extend ps.length)}
        {ψ : ResultOwnership Grade ps.length} (hpos : ds.Pos d p q ς Ξ Θ B ψ),
      ∃ i SΘ RΘ Rb, sig.destructorCase D d = some i ∧
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
          (Θ.subst (hpos.obsSubst f θ)) SΘ ∧
        RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain)
          (Θ.subst (hpos.obsSubst f θ)) RΘ ∧
        (∀ H o a, ObsEquiv sig ι .type ds f o → S H o a →
          RunAbstractionRel P i ψ ς RΘ Rb (f d ps) H a) ∧
        ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
          RunNestRel sig ι P n (fun m _ => levelRel sig ι m)
            (B.nest mark (Nesting.liftN ps.length (hpos.nesting @ν)))
            (B.subst (Subst.append (hpos.obsSubst f θ) ts.toSubst)) (Rb ts.terms)
  | _, _, _, _, _, _, .nil, _, _ => fun hpos => nomatch hpos
  | _, _, _, ν, θ, _, .cons (d := d') (ps := ps') (B := B') (SΘ := SΘ) (RΘ := RΘ) (i := i) (κ := κ)
      hi hν hΘ hRΘ F R hF hR G hG hresp hκB, hAll, hval => by
    have hSp := TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hΘ
    have hFv : ∀ ts : Args 0 [] ps', SΘ ts.terms ts.terms → ∃ v,
        FieldRel sig ι n (fun m _ => levelRel sig ι m) κ.quality v (F ts.terms) :=
      fun ts hts => by
        cases hF ts hts with
        | plain _ hF' => exact ⟨_, hF'⟩
    have hAf : AbstractionRel SΘ F (f d' ps') (f d' ps') := fun ts us hts =>
      (NestRel.plain_validEqTerm_iff hd (hF ts (hSp.left hts)) _ _).2
        (hval _ _ _ _ _ _ _ _ _ .here hν ts us ((TelRel.eqSubst_iff_plain hd hΘ ts us).1 hts))
    intro hpos
    cases hpos with
    | here =>
      have htt : ∀ H' (ts : Args 0 [] ps) bs, RΘ H' ts.terms bs → SΘ ts.terms ts.terms :=
        fun H' ts bs hts => RunTelRel.fieldsRel hd (levelRel_isPer_lt hd _) hRΘ (fun _ => rfl) _ _
          hΘ (fun _ => rfl) H' ts.terms bs hts
      refine ⟨i, SΘ, RΘ, R, hi, hΘ, hRΘ, fun H o a ho hSo => ?_, fun ts hts => hν ▸ hR ts hts⟩
      cases hq : κ.quality with
      | prop =>
        refine RunAbstractionRel.of_irrelevant (fun H' ts bs hts => ?_) (hSo.2.1 hp)
        cases hF ts (htt H' ts bs hts) with
        | plain hA hF' =>
          cases hR ts (htt H' ts bs hts) with
          | plain hA' hR' =>
            cases Computesι.det hd hA hA'
            exact fun _ _ _ _ _ => hR'.true_of_isProp hd (hF'.isProp hq) _ _ _
      | type =>
        refine RunAbstractionRel.congr_computes (fun H' ts bs hts =>
          RunNestRel.congr_computes (hR ts (htt H' ts bs hts)) .plain) (fun τ w => ?_)
          (hSo.2.1 hp)
        rcases ho with ho | ho
        · exact nomatch ho
        · exact ho .here hq τ w
    | there hpos =>
      obtain ⟨j, SΘ₁, RΘ₁, Rb, hj, hΘ₁, hRΘ₁, hAbs, hN⟩ := RunNestDesRel.observed hd hmark hp
        (hG _ hAf) (Nesting.lift_rel₃ hAll)
        (fun _ _ _ _ _ _ _ _ _ hpos => hval _ _ _ _ _ _ _ _ _ (.there hpos)) hpos
      refine ⟨j, SΘ₁, RΘ₁, Rb, hj, hΘ₁, hRΘ₁, fun H o a ho hSo => hAbs H o a ho.tail ?_, hN⟩
      have hfo : AbstractionRel SΘ F (f d' ps') (o d' ps') :=
        (AbstractionRel.congr_computes hSp hFv
          ((ho.head (fun h => nomatch h) (by cases κ.quality <;> simp)).imp_right fun h =>
            ⟨fun _ _ => .rfl, h⟩)).1 hAf
      exact (hresp _ _ hfo H o a).2 hSo.2.2
  | _, _, _, ν, θ, _, .nested (d := d') (ps := ps') (B := B') (SΘ := SΘ) (RΘ := RΘ) (i := i)
      (κ := κ) hi hν hΘ hRΘ R hR G hG hκB, hAll, hval => by
    have hAllB := Term.nest_all (p := RunLeaf sig ι) hmark (Nesting.liftN_rel₃ ps'.length hAll) B'
    intro hpos
    cases hpos with
    | here =>
      have htt : ∀ H' (ts : Args 0 [] ps) bs, RΘ H' ts.terms bs → SΘ ts.terms ts.terms :=
        fun H' ts bs hts => RunTelRel.fieldsRel hd (levelRel_isPer_lt hd _) hRΘ (fun _ => rfl) _ _
          hΘ (fun _ => rfl) H' ts.terms bs hts
      refine ⟨i, SΘ, RΘ, R, hi, hΘ, hRΘ, fun H o a ho hSo => ?_, hR⟩
      cases hq : κ.quality with
      | prop =>
        refine RunAbstractionRel.of_irrelevant (fun H' ts bs hts => ?_) (hSo.1 hp)
        obtain ⟨k, hk⟩ := hκB ts (htt H' ts bs hts)
        exact (hR ts (htt H' ts bs hts)).irrelevant_of_prop hd hν
          (hAllB.imp fun _ _ _ h => h.types) ⟨_, hk.computes, k, hq ▸ hk⟩
      | type =>
        refine RunAbstractionRel.congr_computes (fun H' ts bs hts =>
          RunNestRel.congr_computes (hR ts (htt H' ts bs hts)) (hAllB.imp fun _ _ _ h => h.congr))
          (fun τ w => ?_) (hSo.1 hp)
        rcases ho with ho | ho
        · exact nomatch ho
        · exact ho .here hq τ w
    | there hpos =>
      obtain ⟨j, SΘ₁, RΘ₁, Rb, hj, hΘ₁, hRΘ₁, hAbs, hN⟩ := RunNestDesRel.observed hd hmark hp
        (hG (f d' ps')) (Nesting.lift_rel₃ hAll)
        (fun _ _ _ _ _ _ _ _ _ hpos => hval _ _ _ _ _ _ _ _ _ (.there hpos)) hpos
      exact ⟨j, SΘ₁, RΘ₁, Rb, hj, hΘ₁, hRΘ₁, fun H o a ho hSo => hAbs H o a ho.tail hSo.2, hN⟩

/-! ## An Instance Read at Run Time -/

/-- What the relation `y` given at the position of a nested field keeps beyond `RunLeaf`: the
extensions of the heap, and the types up to their levels. -/
structure RunPositionLeaf (sig : Signature) (ι : Interpretation) (y : RunNestLeaf) : Prop
    extends RunLeaf sig ι y where
  /-- It relates a term to an address in each heap that extends one where it does. -/
  mono : ∀ B, (y B).Monotone
  /-- It does not read the levels of the types. -/
  levels : Term.LevelInvariant y

/-- What run time reads of the terms of the instances of the codata type `D` whose sort is a type,
at the nestings `τ̄` of the arguments: the relation `lr D` relates the terms of the instances that
`En` holds, and gives the relations of the observations by each destructor, where the types of the
block have the relations `lr`. -/
structure RunInstances (sig : Signature) (ι : Interpretation) (P : Program) (n : Nat)
    {decl : TypeDeclaration} (D : Name)
    (T : CodataType decl.sorts decl.grades decl.levels decl.scope) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (τs : List (Nest RunNestLeaf)) (En : Term 0 [] → Prop) (lr : Name → RunNestLeaf) : Prop where
  /-- The instances held are so up to their levels. -/
  holds_levels : ∀ B B', Term.LevelEquiv B B' → En B → En B'
  /-- The relations of the block do not read the computation. -/
  leaf : ∀ E, RunLeaf sig ι (lr E)
  /-- The relation of `D` keeps the heaps and does not read the levels. -/
  position : RunPositionLeaf sig ι (lr D)
  /-- The relation of `D` relates terms of the instances held. -/
  holds : ∀ B H t a, lr D B H t a → En B
  /-- An address of a term of an instance held is observed by each destructor that run time uses. -/
  observed : ∀ {ls' : List (Level 0)} (hI' : decl.AsMany qs ls' ps)
    (as' : InstanceArgs 0 [] decl.scope), En (.inst D qs ls' ps as') →
    ∀ (t : Term 0 []) (l₁ : List (Level 0)) (a₁ : InstanceArgs 0 [] decl.scope),
    (∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
      (Θ : Telescope decl.levels Ξ ps') (B : Term decl.levels (Ξ.extend ps'.length))
      (ψ : ResultOwnership Grade ps'.length) (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
      B.nest (Nest.marks decl.names lr)
        (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs τs))) = .plain →
      ∀ ts us : Args 0 [] ps',
        EqSubst sig ι (Context.empty.append ((Θ.substLevels hI'.levelSubst).subst
          (hpos.obsSubst (t.observation D qs l₁ ps a₁) as'.toSubst))) ts.toSubst us.toSubst →
      ValidEqTerm₀ sig ι ((t.observation D qs l₁ ps a₁ d ps').subst ts.toSubst)
        ((t.observation D qs l₁ ps a₁ d ps').subst us.toSubst)
        ((B.substLevels hI'.levelSubst).subst
          (Subst.append (hpos.obsSubst (t.observation D qs l₁ ps a₁) as'.toSubst) ts.toSubst))) →
    ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
      {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
      {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ),
    p ∉ Mode.oneOne.erased → ∃ i SΘ RΘ Rb, sig.destructorCase D d = some i ∧
      TelRel sig ι n (fun m _ => levelRel sig ι m) .type (fun _ => .plain)
        ((Θ.substLevels hI'.levelSubst).subst
          (hpos.obsSubst (t.observation D qs l₁ ps a₁) as'.toSubst)) SΘ ∧
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun _ => .plain)
        ((Θ.substLevels hI'.levelSubst).subst
          (hpos.obsSubst (t.observation D qs l₁ ps a₁) as'.toSubst)) RΘ ∧
      (∀ H a, lr D (.inst D qs ls' ps as') H t a →
        RunAbstractionRel P i ψ ς RΘ Rb (t.observation D qs l₁ ps a₁ d ps') H a) ∧
      ∀ ts : Args 0 [] ps', SΘ ts.terms ts.terms →
        RunNestRel sig ι P n (fun m _ => levelRel sig ι m)
          (B.nest (Nest.marks decl.names lr)
            (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs τs))))
          ((B.substLevels hI'.levelSubst).subst
            (Subst.append (hpos.obsSubst (t.observation D qs l₁ ps a₁) as'.toSubst) ts.toSubst))
          (Rb ts.terms)

/-- The relation of run time of an instance of a codata type whose sort is a type reads the terms of
the instances that the support of its index relation holds. -/
theorem RunNestRel.instances (hd : sig.Distinct) {n : Nat} {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) (hκ : hI.sort.quality = .type)
    {as : InstanceArgs 0 [] decl.scope} {τs : List (Nest RunNestLeaf)}
    (hτ : Nest.ListRel₃ (fun y _ _ => RunPositionLeaf sig ι y) τs τs τs) {R : RunRel}
    (hR : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (.inst τs) (.inst D qs ls ps as) R) :
    ∃ En lr, RunInstances sig ι P n D T hI τs En lr ∧ En (.inst D qs ls ps as) ∧
      ∀ H t a, R H t a → lr D (.inst D qs ls ps as) H t a := by
  generalize hA : Term.inst D qs ls ps as = A at hR
  generalize hτs : Nest.inst τs = τ at hR
  cases hR with
  | plain | direct => cases hτs
  | data h' _ hA' | dataProp h' _ hA' =>
    exact (hd.inst_data_codata h' h (hA'.symm.trans hA.symm)).elim
  | codataProp h' hI' hA' _ hκ' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.codataInst_unique h h' (hA.trans hA')
    exact nomatch hκ.symm.trans hκ'
  | codata h' hI' hA' hadm _ hn Eb hEb hA₀ Sb hSb hrb hbb hm hcl =>
  obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h h' (hA.trans hA')
  subst hA
  cases hτs
  obtain ⟨hdecl, hT, rfl⟩ := id h
  have hnd := TypeDeclaration.codataTypes_nodup (hd.nodup hdecl)
  let Xr : RunBlockFamily :=
    (Family.gfp Eb (CodataType.runBlockStep decl.codataTypes Sb)).restrict Eb
  have hXr : Xr.Respects Eb := Family.Respects.restrict hEb.isPer Family.gfp_respects
  have hleaf : ∀ y, RunLeaf sig ι (Xr.leaf sig ι y) := fun y => {
    congr := fun _ H a a' w hc => forall_congr' fun _ => imp_congr_right fun _ =>
      RunRel.computed_leafCongr _ H a a' w hc
    types := fun B _ _ _ hl w hw => by
      obtain ⟨_, -, hEB, hg⟩ := hl B (.refl B)
      obtain ⟨T', hT', rfl, -⟩ := Family.gfp_consistent hm _ B hEB _ hg
      obtain ⟨ls', as', hls', rfl⟩ := hEb.support _ _ hEB
      cases Computesι.det hd (Whnf.inst ..).computes hw
      have hk := Term.IsTypeOfSort.inst (sig := sig) h.1
        (TypeDeclaration.codata_name_mem_names hT') (hI.levelEquiv hls'.symm) (as := as') rfl
      rw [show (hI.levelEquiv hls'.symm).sort.quality = .type from hκ] at hk
      exact ⟨_, hk⟩ }
  have hτmono : Nest.All (fun Y : RunNestLeaf => ∀ B, (Y B).Monotone) (.inst τs) :=
    .inst (hτ.imp fun _ _ _ h => h.mono)
  refine ⟨fun B => Eb T.name B B, Xr.leaf sig ι, {
      holds_levels := fun B B' hB hE =>
        (hEb.isPer _).right (hEb.levelEquiv _ _ _ _ hE hB)
      leaf := hleaf
      position := { toRunLeaf := hleaf _
                    mono := fun _ _ _ hH _ _ hl A₁ hA₁ => ?_
                    levels := fun _ _ h => RunBlockFamily.leaf_levelEquiv Xr T.name h }
      holds := fun B _ _ _ hl => have ⟨_, _, hE, _⟩ := hl B (.refl B); hE
      observed := fun {ls'} hI' as' hE t l₁ a₁ hval {_ _ _ _ _ _ _ _ _} hpos hp => ?_ }, hA₀,
    fun H t a ⟨u, hu, hg⟩ A₁ hA₁ =>
      have hAA := hEb.levelEquiv _ _ _ _ hA₀ hA₁
      ⟨u, hu, (hEb.isPer _).right hAA, (Family.gfp_respects _ _ _ hAA _).1 hg⟩⟩
  · obtain ⟨u, hu, hEA, hg⟩ := hl A₁ hA₁
    obtain ⟨ls', as', hls', rfl⟩ := hEb.support _ _ hEA
    have hls'' := hls'.symm.getFin hI.levels (hI.levelEquiv hls'.symm).levels
    have hR' : RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (.inst τs) _ _ :=
      .codata h (hI.levelEquiv hls'.symm) rfl hadm hκ
        ((Level.closedValue_subst_equiv hls'' _) ▸ hn) Eb (hEb.ofListEquiv hls'.symm) hEA Sb hSb
        hrb hbb hm ((Level.closedValue_subst_equiv hls'' _) ▸ hcl)
    obtain ⟨u', hu', hg'⟩ := levelRel_runNest_mono hd hR' hτmono hH ⟨u, hu, hg⟩
    exact ⟨u', hu', hEA, hg'⟩
  · have hσ : ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
        {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
        {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) o,
        (fun {e} x => (hpos.substLevels hI'.levelSubst).obsSubst o as'.toSubst x :
          Subst 0 [] Ξ) = fun {e} x => hpos.obsSubst o as'.toSubst x := fun hpos o =>
      funext fun _ => funext fun x => hpos.obsSubst_posSubstLevels _ _ _ x
    have hval' : ∀ (d : Name) (p q ς : Grade) (ps' : List Parameter) (Ξ : Scope)
        (Θ : Telescope 0 Ξ ps') (B : Term 0 (Ξ.extend ps'.length))
        (ψ : ResultOwnership Grade ps'.length)
        (hpos : ((T.body hI.inst).substLevels hI'.levelSubst).Pos d p q ς Ξ Θ B ψ),
        B.nest (Nest.marks decl.names (Xr.leaf sig ι))
          (Nesting.liftN ps'.length (hpos.nesting (Nesting.ofArgs τs))) = .plain →
        ∀ ts us : Args 0 [] ps', EqSubst sig ι (Context.empty.append
          (Θ.subst (hpos.obsSubst (t.observation T.name qs l₁ ps a₁) as'.toSubst)))
            ts.toSubst us.toSubst →
        ValidEqTerm₀ sig ι ((t.observation T.name qs l₁ ps a₁ d ps').subst ts.toSubst)
          ((t.observation T.name qs l₁ ps a₁ d ps').subst us.toSubst) (B.subst (Subst.append
            (hpos.obsSubst (t.observation T.name qs l₁ ps a₁) as'.toSubst) ts.toSubst)) := by
      intro d p q ς ps'
      refine Destructors.Pos.substLevels_rec hI'.levelSubst (T.body hI.inst)
        (fun Ξ' Θ' B' ψ' hpos' hn ts us hts => ?_)
      rw [Term.nest_substLevels, hpos'.nesting_substLevels] at hn
      rw [hσ hpos'] at hts ⊢
      exact hval _ _ _ _ _ _ _ _ _ hpos' hn ts us hts
    obtain ⟨i, SΘ, RΘ, Rb, hi, hΘ, hRΘ, hAbs, hN⟩ := RunNestDesRel.observed hd
      (fun E y hy => by
        unfold Nest.marks at hy
        split at hy <;> cases hy
        exact hleaf E)
      (f := t.observation T.name qs l₁ ps a₁) hp (hSb Xr hXr T hT ls' hI' as' hE)
      (Nesting.ofArgs_rel₃ (hτ.imp fun _ _ _ h => h.toRunLeaf)) hval'
      (hpos.substLevels hI'.levelSubst)
    rw [hσ hpos] at hΘ hRΘ
    simp only [hσ hpos, Term.nest_substLevels, hpos.nesting_substLevels] at hN
    refine ⟨i, SΘ, RΘ, Rb, hi, hΘ, hRΘ, fun H a hl => ?_, hN⟩
    obtain ⟨u, hu, -, hgu⟩ := hl _ (.refl _)
    obtain ⟨o', hco, hSo⟩ := CodataType.runBlockRel_unfold hm hnd hT hE hgu
    exact hAbs H o' a (ObsEquiv.of_computes hd h hI.toAsMany _ hu hco)
      ((hrb _ Family.gfp_respects T hT _ hE H o' a).1 hSo)

end

end Sic.Core
