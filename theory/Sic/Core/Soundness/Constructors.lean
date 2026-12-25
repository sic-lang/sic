module

public import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Nesting.Common.Types
import Sic.Core.Soundness.StructuralEquality
import Sic.Core.Syntax.Signature

/-!
# Soundness of the Constructors

This module gives the meaning of the constructors of the data types at closed terms, from which
`Sic/Core/Soundness/Rules.lean` states that the rules of the constructors of annex 15 of RFC 36
keep the meaning of annex 21.
The graph gives a nested field the equality of its terms, since the types of the field at both sides
are equal once the instances of the block are, as `Sic/Core/Soundness/Nesting/Common/Types.lean`
states.

ADE have no declared types.
Their constructors are those of the theory.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Equality of the Fields

The equality that the graph gives the fields of a constructor, at positions that hold the equality
of the terms of the instances of the block, is the equality of the substitutions of the fields. -/

/-- The types of the fields at a position are types of a sort that the sort of the block bounds,
when the instances of the types of the block at the positions are equal types of it. -/
theorem ValidEqFields₀.nestHeads (hd : sig.Distinct) {κ : Universe 0} {names : List Name}
    {E P : IndexRel (Term 0 [])} :
    {ps : List Parameter} → {rs : Nat → Nest Name} → {Θ₁ Θ₂ : Telescope 0 [] ps} →
      {κs : List (Universe 0)} → ValidEqFields₀ sig ι κ E P rs Θ₁ Θ₂ κs →
      (∀ i, Nest.All (· ∈ names) (rs i)) →
      (∀ D ∈ names, ∀ B₁ B₂, P D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ)) →
      Θ₁.NestHeads sig ι κ.level.closedValue κ.quality (fun i => ∃ νs, rs i = .inst νs)
  | [], _, .nil, .nil, _, _, _, _ => trivial
  | _ :: _, _, .cons _ _ _ _, .cons _ _ _ _, [], h, _, _ => by
    rw [ValidEqFields₀] at h
    exact h.elim
  | _ :: _, rs, .cons _ _ A₁ Θ₁, .cons _ _ A₂ Θ₂, κ₁ :: _, h, hrs, hI => by
    rw [ValidEqFields₀] at h
    rw [Telescope.NestHeads]
    split at h
    · rename_i hr
      exact ⟨fun ⟨_, h'⟩ => (nomatch hr.symm.trans h'), fun a ha =>
        ValidEqFields₀.nestHeads hd (h.2.2.2 a a ha) (fun i => hrs (i + 1)) hI⟩
    · rename_i D hr
      exact ⟨fun ⟨_, h'⟩ => (nomatch hr.symm.trans h'), fun a _ =>
        ValidEqFields₀.nestHeads hd (h.2.2 a a) (fun i => hrs (i + 1)) hI⟩
    · rename_i νs hr
      obtain ⟨hκ, -, -, hP, -, hΘ⟩ := h
      have hA := hP.validEqTerm hd (hr ▸ hrs 0) hI
      refine ⟨fun _ => ?_, fun a _ =>
        ValidEqFields₀.nestHeads hd (hΘ a a) (fun i => hrs (i + 1)) hI⟩
      exact ⟨κ₁, hκ.1, hκ.2 Fin.elim0, hA.trans hA.symm⟩

theorem ValidTypeDeclaration.nestHeads (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params
      as₁.toSubst as₂.toSubst) :
    Telescope.NestHeads sig ι
      (((decl.sort hI.inst).atLevels
        fun i => (hI.levelSubst i).closedValue).level.closedValue)
      (decl.sort hI.inst).quality
      (fun i => ∃ νs, (c.fields hI.inst).nestAt decl.names i = .inst νs)
      (((c.fields hI.inst).atLevels
        fun i => (hI.levelSubst i).closedValue).subst as₁.toSubst) := by
  exact (hv.fieldsAtClosedLevels hI hadm has T hT c hc).nestHeads hd
    (Telescope.nestAt_all decl.names _) fun D hD B₁ B₂ hP => by
    obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
    obtain ⟨ls₁, ls₂, b₁, b₂, rfl, rfl, hls₁, hls₂, hb, -, -⟩ :=
      decl.positionRel_inv_args hI (hv.params hI.inst hadm _) hP
    exact ((ValidEqTerm₀.inst hd ⟨hdecl, hT', rfl⟩ hv hI hadm hb).blockInstance_atLevels_sort
      hI).levelEquiv
      ((decl.blockInstance_atLevels_subst hI b₁ _).trans
        (.inst _ _ _ hls₁ (InstanceArgs.LevelEquiv.refl _)))
      ((decl.blockInstance_atLevels_subst hI b₂ _).trans
        (.inst _ _ _ hls₂ (InstanceArgs.LevelEquiv.refl _))) (Term.LevelEquiv.refl _)

/-- The relation that reads the names of a block as the equality of the terms of the instance
and the other names by relations that are the same at instances equal up to the values of their
levels is itself the same at such instances. -/
theorem NestLeaf.levelInvariant_validOr {names : List Name} {R : Name → NestLeaf}
    (hR : ∀ D, Term.LevelInvariant (R D)) (D : Name) :
    Term.LevelInvariant fun B t u =>
      (D ∈ names → ValidEqTerm₀ sig ι t u B) ∧ (D ∉ names → R D B t u) := fun B B' hB => by
  funext t u
  dsimp only
  rw [hR D B B' hB]
  exact propext (and_congr (imp_congr_right fun _ =>
    ⟨fun h => h.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hB,
      fun h => h.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hB.symm⟩) .rfl)

/-- The equality of the fields of a constructor at an instance of its type, given at its positions
by relations that are, at each instance of the support of the relation between the instances, the
equality of the terms of that instance, is the equality of the substitutions of its fields. -/
theorem ValidTypeDeclaration.fieldsRelAt_eqSubst (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) {R : Name → NestLeaf}
    (hinv : ∀ D, Term.LevelInvariant (R D))
    (hresp : ∀ D B₁ B₂, decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D
      B₁ B₂ → R D B₁ = R D B₂)
    (hval : ∀ D ∈ decl.names, ∀ B,
      decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D B B →
        ∀ t u, R D B t u ↔ ValidEqTerm₀ sig ι t u B)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) T.name
      (.inst T.name qs ls ps as) (.inst T.name qs ls ps as))
    (ts us : Args 0 [] (c.params hI.inst)) :
    decl.fieldsRelAt sig ι hI R c (.inst T.name qs ls ps as) ts.terms us.terms ↔
      EqSubst sig ι (Context.empty.append (c.fieldsAt hI.inst hI.levelSubst as))
        ts.toSubst us.toSubst := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
  obtain ⟨_, _, _, _, h₁, h₂, -, -, has⟩ :=
    decl.instanceRel_inv hI (hv.params hI.inst hadm _) hA
  cases h₁
  cases h₂
  let V : Name → NestLeaf := fun D B t u =>
    (D ∈ decl.names → ValidEqTerm₀ sig ι t u B) ∧ (D ∉ decl.names → R D B t u)
  have hR : ∀ D B₁ B₂, decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D
      B₁ B₂ → ∀ t u, R D B₁ t u ↔ V D B₂ t u := fun D B₁ B₂ hB t u => by
    rw [hresp D B₁ B₂ hB]
    have h₂ := (hE.isPer D).right hB
    exact ⟨fun h => ⟨fun hD => (hval D hD B₂ h₂ t u).1 h, fun _ => h⟩,
      fun ⟨h, h'⟩ => if hD : D ∈ decl.names then (hval D hD B₂ h₂ t u).2 (h hD) else h' hD⟩
  obtain ⟨S', h₁, h₂⟩ := hv.telRel_atLevels hd hdecl hI hadm hinv
    (NestLeaf.levelInvariant_validOr hinv) hR hT hc has
  rw [TypeDeclaration.fieldsRelAt_eq hd hI
    (TelRel.fieldsAt_of_atLevels_equiv hd hinv (Level.ListEquiv.refl _) h₁)]
  exact (TelRel.eqSubst_iff hd h₂ ((hv.nestHeads hd hdecl hT hc hI hadm has).imp
      fun _ h => h.elim fun _ h => Nest.map_eq_inst h)
    (fun i => Nest.All.map_rel₃ (fun D hD _ _ _ => ⟨fun h => h.1 hD,
        fun h => ⟨fun _ => h, fun h' => absurd hD h'⟩⟩)
      (Telescope.nestAt_all decl.names _ i)) ts us).trans (c.eqSubst_fields_atLevels hI as)

/-- `fieldsRelAt_eqSubst` at the equality of the block. -/
theorem ValidTypeDeclaration.fieldsRelAt_eqSubst_univ (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) (hs : (decl.sort hI.inst).quality = .type)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) T.name
      (.inst T.name qs ls ps as) (.inst T.name qs ls ps as))
    (ts us : Args 0 [] (c.params hI.inst)) :
    decl.fieldsRelAt sig ι hI
        (BlockFamily.leaf sig ι (Family.lfp
          (decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
          (DataType.blockStep decl.dataTypes
            fun X => decl.fieldsRelAt sig ι hI (BlockFamily.leaf sig ι X))))
        c (.inst T.name qs ls ps as) ts.terms us.terms ↔
      EqSubst sig ι (Context.empty.append (c.fieldsAt hI.inst hI.levelSubst as))
        ts.toSubst us.toSubst := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
  refine hv.fieldsRelAt_eqSubst hd hdecl hI hadm
    (fun D _ _ h => BlockFamily.leaf_levelEquiv _ D h)
    (fun D B₁ B₂ hB => funext fun t => funext fun u => propext <| by
      rw [BlockFamily.leaf_iff hE.keepsSupport Family.lfp_respects ((hE.isPer D).left hB),
        BlockFamily.leaf_iff hE.keepsSupport Family.lfp_respects ((hE.isPer D).right hB),
        Family.lfp_respects.eq hB])
    (fun D hD B hB t u => ?_) hT hc hA ts us
  obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
  obtain ⟨ls', as', hls', rfl⟩ := hE.support _ _ hB
  rw [BlockFamily.leaf_iff hE.keepsSupport Family.lfp_respects hB]
  exact (NestRel.plain (Whnf.inst ..).computes (.univ rfl (hv.univRel_at hd hdecl hI hadm hs
    hT' hls'.symm hB))).plain_validEqTerm_iff hd t u

/-- `fieldsRelAt_eqSubst` at the truth of the block. -/
theorem ValidTypeDeclaration.fieldsRelAt_eqSubst_prop (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) (hs : (decl.sort hI.inst).quality = .prop)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) T.name
      (.inst T.name qs ls ps as) (.inst T.name qs ls ps as))
    (ts us : Args 0 [] (c.params hI.inst)) :
    decl.fieldsRelAt sig ι hI
        (BlockTruths.leaf (Family.lfp
          (decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
          (DataType.blockTruthStep decl.dataTypes
            fun B => decl.fieldsRelAt sig ι hI B.leaf)))
        c (.inst T.name qs ls ps as) ts.terms us.terms ↔
      EqSubst sig ι (Context.empty.append (c.fieldsAt hI.inst hI.levelSubst as))
        ts.toSubst us.toSubst := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
  refine hv.fieldsRelAt_eqSubst hd hdecl hI hadm
    (fun D _ _ h => BlockTruths.leaf_levelEquiv _ D h)
    (fun D B₁ B₂ hB => funext fun t => funext fun u => propext <| by
      rw [BlockTruths.leaf_iff hE.keepsSupport Family.lfp_respects ((hE.isPer D).left hB),
        BlockTruths.leaf_iff hE.keepsSupport Family.lfp_respects ((hE.isPer D).right hB),
        Family.lfp_respects.eq hB])
    (fun D hD B hB t u => ?_) hT hc hA ts us
  obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
  obtain ⟨ls', as', hls', rfl⟩ := hE.support _ _ hB
  rw [BlockTruths.leaf_iff hE.keepsSupport Family.lfp_respects hB]
  exact (NestRel.plain (s := .prop) (Whnf.inst ..).computes (.prop (hv.propRel_at hd hdecl hI
    hadm hs
    hT' hls'.symm hB))).plain_validEqTerm_iff hd t u

/-! ## Constructors

The equality of the terms of an instance of a data type is that of its block, which relates two
constructors at fields that the telescopes of their fields relate.
A constructor at equal fields is then a term of its instance, as `(c)` and `(c_≡)` say, and two
equal terms of an instance whose fields are not nested compute to the same constructor.
An instance of a data type is a proposition only when its declaration has the quality of the
propositions.
Two equal terms of an instance of a data type compute to values that the equality of its block
relates, and a term of an instance of a proposition declared as a data type makes it true. -/

/-- The closed case of `(c)` and `(c_≡)`. -/
theorem ValidEqTerm₀.ctor (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) (hv : ValidTypeDeclaration sig ι decl)
    (hc : con ∈ T.constructors) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params
      as₁.toSubst as₂.toSubst)
    {ts us : Args 0 [] (con.params hI.inst)}
    (hts : EqSubst sig ι (Context.empty.append (con.fieldsAt hI.inst hI.levelSubst as₁))
      ts.toSubst us.toSubst) :
    ValidEqTerm₀ sig ι (.ctor D qs ls ps as₁ con.name ts.terms)
      (.ctor D qs ls ps as₂ con.name us.terms) (.inst D qs ls ps as₁) := by
  have hinst : ValidEqTerm₀ sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂)
      (.sort ⟨(decl.sort hI.inst).quality,
        hI.sort.level⟩) :=
    ValidEqTerm₀.inst hd h hv hI hadm has
  obtain ⟨hdecl, hT, rfl⟩ := h
  have hw : Computesι sig ι (.inst T.name qs ls ps as₁) (.inst T.name qs ls ps as₁) :=
    (Whnf.inst ..).computes
  have hct : ∀ (as : InstanceArgs 0 [] decl.scope) (ts : Terms 0 []),
      Computesι sig ι (.ctor T.name qs ls ps as con.name ts)
        (.ctor T.name qs ls ps as con.name ts) :=
    fun _ _ => (Whnf.ctor ..).computes
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hI (hv.params hI.inst hadm _)
  have hA := (hE.isPer T.name).left (decl.instanceRel_inst (sig := sig) (ι := ι) hI T.name has)
  cases hs : (decl.sort hI.inst).quality
  · rw [hs] at hinst
    have hU' := levelRel_univ_iff.2 (hv.univRel hd hdecl hI hadm has hs T hT).1
    have hrel := DataType.blockRel_closed (hv.blockMono hd hdecl hI hadm) hT hA
      ⟨con, hc, ts.terms, us.terms, ⟨qs, ls, ps, _, as₁, rfl⟩, ⟨qs, ls, ps, _, as₂, rfl⟩,
        (hv.fieldsRelAt_eqSubst_univ hd hdecl hI hadm hs hT hc hA ts us).2 hts⟩
    refine ⟨(ValidEqTerm₀.univType hinst).isType,
      fun _ => ⟨_, _, _, _, hw, hct _ _, hct _ _, .univ _ hU', hrel⟩,
      fun hp => (Computesι.not_computesToProp hd hw hU' hp).elim⟩
  · rw [hs] at hinst
    have hP' := levelRel_prop_iff.2 (hv.propRel hd hdecl hI hadm has hs T hT).1
    obtain ⟨hS, -, -⟩ := hv.fieldsRelAt_premises hd hdecl hI hadm
      (leaf := fun B : BlockTruths => B.leaf) (fun P _ _ => P ())
      (fun B D _ _ h => BlockTruths.leaf_levelEquiv B D h)
      (fun B hB D C hC => funext fun t => funext fun u =>
        propext (BlockTruths.leaf_iff hE.keepsSupport hB hC t u))
    have hper : IsPer (decl.fieldsRelAt sig ι hI
        (BlockTruths.leaf (Family.lfp
          (decl.instanceRel sig ι hI.inst fun i => (hI.levelSubst i).closedValue)
          (DataType.blockTruthStep decl.dataTypes fun B => decl.fieldsRelAt sig ι hI B.leaf)))
        con (.inst T.name qs ls ps as₁)) := TelRel.isPer hd (levelRel_isPer_lt hd _)
      (fun _ => Nest.map_rel₃ (r := fun (x : NestLeaf) _ _ => ∀ A, IsPer (x A))
        (fun _ _ => ⟨fun h => h, fun h _ => h⟩) _)
      (hS _ Family.lfp_respects T hT con hc ls hI as₁ hA)
    have htrue := DataType.blockTruth_closed (hv.blockTruthMono hd hdecl hI hadm) hT hA
      ⟨con, hc, ts.terms, hper.left
        ((hv.fieldsRelAt_eqSubst_prop hd hdecl hI hadm hs hT hc hA ts us).2 hts)⟩
    refine ⟨(ValidEqTerm₀.propType hinst).isType, fun hn => absurd ⟨_, hw, _, _, hP'⟩ hn,
      fun _ => ⟨_, fun _ _ => _, hw, .prop _ _ hP' fun _ _ => .rfl, htrue⟩⟩

theorem HasEq.dataInst (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hs : (decl.sort hqp.inst).quality = .type) {as : InstanceArgs 0 [] decl.scope}
    {R : TermRel} (hR : HasEq sig ι (.inst D qs ls ps as) R) :
    ∃ (n : Nat) (E : IndexRel (Term 0 []))
      (S : BlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        FieldsRel),
      decl.IndexData qs ls ps E ∧ E D (.inst D qs ls ps as) (.inst D qs ls ps as) ∧
      (∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hI' : decl.AsMany qs ls' ps)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map (X.leaf sig ι))
          (c.fieldsAt hqp.inst hI'.levelSubst as') (S X c (.inst T'.name qs ls' ps as'))) ∧
      DataType.BlockBisim decl.dataTypes E S ∧ Family.Mono E (DataType.blockStep decl.dataTypes S) ∧
      ∀ t u, R t u ↔ DataType.blockRel decl.dataTypes E S D (.inst D qs ls ps as) t u := by
  cases hR with
  | univ n hU =>
    rw [levelRel_univ_iff] at hU
    cases hU with
    | data h' _ hv _ _ _ E hE hv₀ S hS _ hb hm =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv
      exact ⟨n, E, S, hE, hv₀, hS, hb, hm, fun _ _ => .rfl⟩
    | codata h' _ hv => exact (hd.inst_data_codata h h' hv).elim
  | prop n b hP _ =>
    rw [levelRel_prop_iff] at hP
    cases hP with
    | data h' _ hv _ hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv
      exact nomatch hs.symm.trans hs'
    | codata h' _ hv => exact (hd.inst_data_codata h h' hv).elim

theorem PropRel.dataInst_quality (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    {as : InstanceArgs 0 [] decl.scope} {n : Nat} {b : Prop}
    (hP : (levelRel sig ι n).prop (.inst D qs ls ps as) b) :
    (decl.sort hqp.inst).quality = .prop := by
  rw [levelRel_prop_iff] at hP
  cases hP with
  | data h' _ hv _ hs' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv
    exact hs'
  | codata h' _ hv => exact (hd.inst_data_codata h h' hv).elim

theorem ValidEqTerm₀.ctor_inv {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps)
    (hs : (decl.sort hI.inst).quality = .type)
    (hnr : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ i,
      (c.fields hI.inst).nestAt decl.names i = .plain)
    {as : InstanceArgs 0 [] decl.scope} {t₁ t₂ : Term 0 []}
    (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps as)) :
    ∃ T' ∈ decl.dataTypes, T'.name = D ∧ ∃ con ∈ T'.constructors,
      ∃ ts₁ ts₂ : Args 0 [] (con.params hI.inst),
        (∃ (qs' : List Quality) (ls' : List (Level 0)) (ps' : List Grade) (Δ' : Scope)
          (as' : InstanceArgs 0 [] Δ'),
          Computesι sig ι t₁ (.ctor D qs' ls' ps' as' con.name ts₁.terms)) ∧
        (∃ (qs' : List Quality) (ls' : List (Level 0)) (ps' : List Grade) (Δ' : Scope)
          (as' : InstanceArgs 0 [] Δ'),
          Computesι sig ι t₂ (.ctor D qs' ls' ps' as' con.name ts₂.terms)) ∧
        EqSubst sig ι
          (Context.empty.append (con.fieldsAt hI.inst hI.levelSubst as))
          ts₁.toSubst ts₂.toSubst := by
  obtain ⟨⟨hd, v, R, hv, hR⟩, hne, -⟩ := ht
  have hw : Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
    (Whnf.inst ..).computes
  cases Computesι.det hd hw hv
  obtain ⟨n, E, S, hE, hv₀, hS, hb, hm, hiff⟩ := HasEq.dataInst hd h hI.toAsMany hs hR
  obtain ⟨v', w₁, w₂, R', hv', hw₁, hw₂, hR', hrel⟩ := hne fun ⟨v', hv', _, _, hP⟩ => by
    cases Computesι.det hd hw hv'
    exact nomatch hs.symm.trans (PropRel.dataInst_quality hd h hI.toAsMany hP)
  cases Computesι.det hd hw hv'
  have hrel' := (hiff w₁ w₂).1 ((HasEq.unique hd hR' hR w₁ w₂).1 hrel)
  obtain ⟨T', hT', hn, c, hc, fs₁, fs₂, ⟨qs₁, ls₁, ps₁, Δ₁, as₁, rfl⟩,
    ⟨qs₂, ls₂, ps₂, Δ₂, as₂, rfl⟩, hfs⟩ := DataType.blockRel_inv hE.isPer hm hb hv₀ hrel'
  subst hn
  obtain ⟨ts₁, ts₂, rfl, rfl, hts⟩ :=
    (hS _ Family.lfp_respects T' hT' c hc ls hI as hv₀).to_eqSubst hd
    (Telescope.nestHeads_of_not _ fun i ⟨_, h⟩ => by rw [hnr T' hT' c hc i] at h; exact nomatch h)
    (fun i => by rw [hnr T' hT' c hc i]; exact .plain) _ _ hfs
  exact ⟨T', hT', rfl, c, hc, ts₁, ts₂, ⟨_, _, _, _, _, hw₁⟩, ⟨_, _, _, _, _, hw₂⟩, hts⟩

end
end Sic.Core
