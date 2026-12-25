module

public import Sic.Core.Meaning.StructuralEquality.SelfEquality
public import Sic.Core.Projections
import Sic.Core.Meaning.StructuralEquality.Transitivity
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Projections of the Structural Equality

This module proves that two structurally equal instances of a declared type in a universe have
structurally equal types of fields, of arguments of destructors and of results, at equal terms of
the entries before them, as annex 21 of RFC 36 states of the projections of the equality of two
types.

The RFC reads the equality of the instances, and that of their entries, as equal terms of a
universe, which also have a relation of run time in common in every program.
The properties of this module read and give the structural equality alone, at the sort that the
declaration records for the entry, so that they apply again to the entries that they give: the
relation of run time of an entry comes from the validity of its type, which the structural equality
of the instances does not give for the recursive and the nested entries.

The unfolding of the structural equality compares each entry at the equal terms of the entries
before it, and each destructor at equal abstractions for the destructors before it, which are the
observations of two equal terms of the first instance.
The arguments of a destructor go in the opposite direction, by the symmetry of the structural
equality.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {n : Nat}

/-- The closed types `A` and `B` compute to structurally equal types of exactly the sort `κ`. -/
def EqTypeClauseAt (sig : Signature) (ι : Interpretation) (κ : Universe 0) (A B : Term 0 []) :
    Prop :=
  ∃ v w, Computesι sig ι A v ∧ Computesι sig ι B w ∧
    v.IsTypeOfSort sig κ.quality κ.level.closedValue ∧
    w.IsTypeOfSort sig κ.quality κ.level.closedValue ∧ HasStruct sig ι v w

/-! ## Entries of the Unfoldings -/

theorem StructAt.Computed.eqTypeClauseAt {κ : Universe 0} {A B : Term 0 []} :
    StructAt.Computed sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κ A B →
      EqTypeClauseAt sig ι κ A B
  | ⟨v, w, hv, hw, h⟩ => ⟨v, w, hv, hw, h.hasStruct⟩

/-- Two telescopes that the unfolding relates have structurally equal types of each entry, at equal
terms of the entries before it. -/
theorem TelStruct.entry (hd : sig.Distinct) :
    {κs : List (Universe 0)} → {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} →
      TelStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct κs Θ₁ Θ₂ →
      (i : Nat) → {κ : Universe 0} → {A₁ A₂ : Term 0 (Scope.extend [] (ps.take i).length)} →
      κs[i]? = some κ → Θ₁.entry i = some A₁ → Θ₂.entry i = some A₂ →
      (bs₁ bs₂ : Args 0 [] (ps.take i)) →
      EqSubst sig ι (Context.empty.append (Θ₁.before i)) bs₁.toSubst bs₂.toSubst →
      EqTypeClauseAt sig ι κ (A₁.instantiate bs₁) (A₂.instantiate bs₂)
  | _, _, _, _, .nil, _, _, _, _, _, h, _, _, _, _ => nomatch h
  | _, _, _, _, .cons hA _ _ _, 0, _, _, _, hκ, h₁, h₂, .nil, .nil, _ => by
    cases hκ
    cases h₁
    cases h₂
    exact hA.eqTypeClauseAt
  | _, _, _, _, .cons (Θ₁ := Θ₁) (Θ₂ := Θ₂) _ hv hF hΘ, i + 1, _, _, _, hκ, h₁, h₂, .cons t ts,
      .cons u us, hbs => by
    obtain ⟨ht, hts⟩ := EqSubst.args_cons_iff.1 hbs
    refine TelStruct.entry hd (hΘ t u (hF.of_validEqTerm hv ht)) i hκ ?_ ?_ ts us ?_
    · rw [Telescope.entry_subst₀, show Θ₁.entry i = _ from h₁]; rfl
    · rw [Telescope.entry_subst₀, show Θ₂.entry i = _ from h₂]; rfl
    · rw [Telescope.before_subst₀]; exact hts

/-- Two sequences of destructors that the unfolding relates have, at each position and at equal
observations by the destructors before it, arguments that the unfolding relates and structurally
equal results at equal arguments. -/
theorem Destructors.Pos.struct (hd : sig.Distinct) {k : Nat} {L₁ L₂ : Fin k → Level 0}
    {f₁ f₂ : Observations} {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {θ₁ θ₂ : Subst 0 [] Γ} →
      StructDes sig ι n (ds.substLevels L₁) (ds.substLevels L₂) @θ₁ @θ₂ →
      GraphEqDes sig ι n (ds.substLevels L₁) @θ₁ f₁ f₂ →
      TelStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct
        (hpos.argumentSorts.map (Universe.substLevels L₁))
        ((Θ.substLevels L₁).subst (hpos.obsSubst f₁ θ₁))
        ((Θ.substLevels L₂).subst (hpos.obsSubst f₂ θ₂)) ∧
      ∀ ts us : Args 0 [] ps, EqSubst sig ι
          (Context.empty.append ((Θ.substLevels L₁).subst (hpos.obsSubst f₁ θ₁))) ts.toSubst
          us.toSubst →
        EqTypeClauseAt sig ι (hpos.sort.substLevels L₁)
          ((B.substLevels L₁).subst (Subst.append (hpos.obsSubst f₁ θ₁) ts.toSubst))
          ((B.substLevels L₂).subst (Subst.append (hpos.obsSubst f₂ θ₂) us.toSubst))
  | _, _, _, _, _, _, _, .here, _, _, h, _ => by
    cases h with
    | cons hΘ hG hB _ _ _ =>
      exact ⟨hΘ, fun ts us hts =>
        (hB ts us ((TelRel.eqSubst_iff_plain hd hG ts us).2 hts)).eqTypeClauseAt⟩
  | _, _, _, _, _, _, _, .there hpos, _, _, h, hf =>
    hpos.struct hd ((h.cons_inv hd (levelRel_isPer_lt hd n)).2.2 _ _ hf.1) hf.2

/-! ## Recorded Sorts -/

theorem Universe.ListEquiv.get : {κs₁ κs₂ : List (Universe 0)} → ListEquiv κs₁ κs₂ → {i : Nat} →
    {κ₁ : Universe 0} → κs₁[i]? = some κ₁ → ∃ κ₂, κs₂[i]? = some κ₂ ∧ LevelEquiv κ₁ κ₂
  | _, _, .cons _ hl _, 0, _, h => by cases h; exact ⟨_, rfl, rfl, hl⟩
  | _, _, .cons _ _ hs, _ + 1, _, h => hs.get h

/-- Two instances of the levels at which the destructors record the same sorts give the destructor
at each position the same sorts of its arguments. -/
theorem Destructors.Pos.argumentSorts_equiv {k : Nat} {L₁ L₂ : Fin k → Level 0} {d : Name}
    {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps} → {B : Term k (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      Universe.ListEquiv (ds.substLevels L₁).sorts (ds.substLevels L₂).sorts →
      Universe.ListEquiv (hpos.argumentSorts.map (Universe.substLevels L₁))
        (hpos.argumentSorts.map (Universe.substLevels L₂))
  | _, _, _, _, _, _, _, .here, h => (Universe.ListEquiv.append_inv (by simp) h).1
  | _, _, _, _, _, _, _, .there hpos, h => by
    cases (Universe.ListEquiv.append_inv (by simp) h).2 with
    | cons _ _ h => exact hpos.argumentSorts_equiv h

theorem EqTypeClauseAt.sort_equiv {κ κ' : Universe 0} (h : Universe.LevelEquiv κ κ')
    {A B : Term 0 []} (hA : EqTypeClauseAt sig ι κ A B) : EqTypeClauseAt sig ι κ' A B := by
  obtain ⟨hs, hl⟩ := h
  have hl := Level.equal_closed_iff.1 hl
  unfold EqTypeClauseAt at hA ⊢
  rwa [hs, hl] at hA

/-! ## Projections -/

section

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls₁ ls₂ : List (Level 0)}
  {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}

/-- Two structurally equal instances of a declared type in a universe are so in the universe of
their level. -/
theorem HasStruct.struct_of_inst (hd : sig.Distinct) (hdecl : .typeDeclaration decl ∈ sig)
    (hD : D ∈ decl.names) (hI : decl.AsMany qs ls₁ ps) (hκ : hI.sort.quality = .type)
    {w : Term 0 []} (h : HasStruct sig ι (.inst D qs ls₁ ps as₁) w) :
    ∃ n, (levelRel sig ι n).struct (.inst D qs ls₁ ps as₁) w := by
  cases h with
  | univ n h => exact ⟨n, h⟩
  | prop n h =>
    obtain ⟨_, _, h, -⟩ := h
    exact nomatch hκ.symm.trans ((Term.IsTypeOfSort.inst hdecl hD hI rfl).unique hd
      (levelRel_prop_iff.1 h).isTypeOfSort).1

/-- The types of the field `i` of a constructor at two structurally equal instances of a data type
are structurally equal at equal terms of the fields before it.
The RFC concludes that they are equal terms of their sort, which the module explains.
RFC: `\mathsf{true}_{\mathsf{proj}}.c` -/
theorem HasStruct.field (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hκ : hI₁.sort.quality = .type)
    (hT : HasStruct sig ι (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)) {i : Nat}
    {κ : Universe 0} (hκᵢ : (c.sortsAt hI₁.inst hI₁.levelSubst)[i]? = some κ)
    {A₁ A₂ : Term 0 (Scope.extend [] ((c.params hI₁.inst).take i).length)}
    (hA₁ : (c.fieldsAt hI₁.inst hI₁.levelSubst as₁).entry i = some A₁)
    (hA₂ : (c.fieldsAt hI₂.inst hI₂.levelSubst as₂).entry i = some A₂)
    {bs₁ bs₂ : Args 0 [] ((c.params hI₁.inst).take i)}
    (hbs : EqSubst sig ι
      (Context.empty.append ((c.fieldsAt hI₁.inst hI₁.levelSubst as₁).before i))
      bs₁.toSubst bs₂.toSubst) :
    EqTypeClauseAt sig ι κ (A₁.instantiate bs₁) (A₂.instantiate bs₂) := by
  obtain ⟨n, hs⟩ := hT.struct_of_inst hd h.1 h.hasDeclaredType.mem_names hI₁ hκ
  generalize hv : Term.inst D qs ls₁ ps as₁ = v at hs
  generalize hw : Term.inst D qs ls₂ ps as₂ = w at hs
  cases (levelRel_struct_iff.1 hs).unfold with
  | sort => cases hv
  | codata hT' => exact (hd.inst_data_codata h hT' hv).elim
  | data hT' _ _ _ _ _ hΘ =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h hT' hv
    cases hw
    exact ((hΘ c hc).mono fun h => levelRel_struct_iff.2 h).entry hd i hκᵢ hA₁ hA₂ bs₁ bs₂ hbs

/-- At equal terms of two structurally equal instances of a codata type, which the destructors
before it observe, a destructor has arguments that the unfolding relates and structurally equal
results at equal arguments, and records the same sorts for its arguments. -/
theorem GraphEq.struct_pos (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hκ : hI₁.sort.quality = .type)
    (hs : (levelRel sig ι n).struct (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂))
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hpos : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
    {u₁ u₂ : Term 0 []} (hu : GraphEq sig ι n (.inst D qs ls₁ ps as₁) u₁ u₂) :
    TelStruct sig ι n (fun m _ => levelRel sig ι m) (levelRel sig ι n).struct
      (hpos.argumentSorts.map (Universe.substLevels hI₁.levelSubst))
      ((Θ.substLevels hI₁.levelSubst).subst (hpos.obsSubstOf D qs ls₁ ps as₁ u₁))
      ((Θ.substLevels hI₂.levelSubst).subst (hpos.obsSubstOf D qs ls₂ ps as₂ u₂)) ∧
    (∀ ts us : Args 0 [] ps', EqSubst sig ι (Context.empty.append
        ((Θ.substLevels hI₁.levelSubst).subst (hpos.obsSubstOf D qs ls₁ ps as₁ u₁))) ts.toSubst
        us.toSubst →
      EqTypeClauseAt sig ι (hpos.sort.substLevels hI₁.levelSubst)
        ((B.substLevels hI₁.levelSubst).subst
          (Subst.append (hpos.obsSubstOf D qs ls₁ ps as₁ u₁) ts.toSubst))
        ((B.substLevels hI₂.levelSubst).subst
          (Subst.append (hpos.obsSubstOf D qs ls₂ ps as₂ u₂) us.toSubst))) ∧
    Universe.ListEquiv (hpos.argumentSorts.map (Universe.substLevels hI₁.levelSubst))
      (hpos.argumentSorts.map (Universe.substLevels hI₂.levelSubst)) := by
  obtain ⟨v₁, v₂, o₁, o₂, h₁, h₂, ho₁, ho₂, hf⟩ :=
    hu.graphEqDes hd (levelRel_isPer_lt hd n) h hI₁ hκ ⟨n, Nat.le_refl n, hs⟩
  have hf := hf (u₁.observation D qs ls₁ ps as₁) (u₂.observation D qs ls₂ ps as₂)
    (.of_computes hd h hI₁.toAsMany _ h₁ ho₁) (.of_computes hd h hI₁.toAsMany _ h₂ ho₂)
  generalize hv : Term.inst D qs ls₁ ps as₁ = v at hs
  generalize hw : Term.inst D qs ls₂ ps as₂ = w at hs
  cases (levelRel_struct_iff.1 hs).unfold with
  | sort => cases hv
  | data hT' => exact (hd.inst_data_codata hT' h hv.symm).elim
  | codata hT' _ _ _ _ hκs hds =>
    obtain ⟨rfl, rfl, ⟨⟩, rfl, rfl, rfl, ⟨⟩⟩ := hd.codataInst_unique h hT' hv
    cases hw
    have hp := hpos.struct hd (hds.mono fun h => levelRel_struct_iff.2 h) hf
    exact ⟨hp.1, hp.2, hpos.argumentSorts_equiv hκs⟩

section Destructors

variable {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name} {p q ς : Grade}
  {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
  {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
  {u₁ u₂ : Term 0 []}

/-- Two terms equal in an instance of a declared type are so in the graph of its level. -/
theorem ValidEqTerm₀.graphEq {A w : Term 0 []} (hA : Computesι sig ι A A)
    (hs : (levelRel sig ι n).struct A w) (hu : ValidEqTerm₀ sig ι u₁ u₂ A) :
    GraphEq sig ι n A u₁ u₂ :=
  have ⟨_, hR⟩ := (levelRel_struct_iff.1 hs).left
  ⟨.type, _, .plain hA (.univ rfl hR), (FieldRel.univ rfl hR).of_validEqTerm hA hu⟩

/-- The types of the argument `i` of a destructor at two structurally equal instances of a codata
type, and at equal terms that the destructors before it observe, are structurally equal at equal
terms of the arguments before it, from the second instance to the first.
The RFC concludes that they are equal terms of their sort, which the module explains.
RFC: `\mathsf{true}_{\mathsf{proj}}.d.i` -/
theorem HasStruct.argument (hd : sig.Distinct) (h : sig.HasCodataType D decl T)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hκ : hI₁.sort.quality = .type)
    (hpos : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
    (hT : HasStruct sig ι (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂))
    (hu : ValidEqTerm₀ sig ι u₁ u₂ (.inst D qs ls₁ ps as₁)) {i : Nat} {κ : Universe 0}
    (hκᵢ : (hpos.argumentSorts.map (Universe.substLevels hI₁.levelSubst))[i]? = some κ)
    {A₁ A₂ : Term 0 (Scope.extend [] (ps'.take i).length)}
    (hA₁ : ((Θ.substLevels hI₁.levelSubst).subst (hpos.obsSubstOf D qs ls₁ ps as₁ u₁)).entry i =
      some A₁)
    (hA₂ : ((Θ.substLevels hI₂.levelSubst).subst (hpos.obsSubstOf D qs ls₂ ps as₂ u₂)).entry i =
      some A₂)
    {bs₁ bs₂ : Args 0 [] (ps'.take i)}
    (hbs : EqSubst sig ι (Context.empty.append (((Θ.substLevels hI₂.levelSubst).subst
      (hpos.obsSubstOf D qs ls₂ ps as₂ u₂)).before i)) bs₂.toSubst bs₁.toSubst) :
    EqTypeClauseAt sig ι κ (A₂.instantiate bs₂) (A₁.instantiate bs₁) := by
  obtain ⟨n, hs⟩ := hT.struct_of_inst hd h.1 h.hasDeclaredType.mem_names hI₁ hκ
  have hP := levelRel_isPer_lt (ι := ι) hd n
  have hu := hu.graphEq computesι_inst hs
  have hu₂ := (StructType.graphEq_iff hd hP ⟨_, _, computesι_inst, computesι_inst,
    .inl ⟨n, Nat.le_refl n, hs⟩⟩ _ _).1 ((GraphEq.isPer hd hP _).symm hu)
  obtain ⟨hΘ, -, hκs⟩ := hu₂.struct_pos hd h hI₂ hI₁ hκ
    (levelRel_struct_iff.2 (levelRel_struct_iff.1 hs).symm) hpos
  obtain ⟨κ₂, hκ₂, he⟩ := hκs.symm.get hκᵢ
  exact (hΘ.entry hd i hκ₂ hA₂ hA₁ bs₂ bs₁ hbs).sort_equiv
    ⟨he.1.symm, Level.equivalence.symm he.2⟩

/-- The results of a destructor at two structurally equal instances of a codata type, and at equal
terms that the destructors before it observe, are structurally equal at equal arguments.
The RFC concludes that they are equal terms of their sort, which the module explains.
RFC: `\mathsf{true}_{\mathsf{proj}}.d` -/
theorem HasStruct.result (hd : sig.Distinct) (h : sig.HasCodataType D decl T)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hκ : hI₁.sort.quality = .type)
    (hpos : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
    (hT : HasStruct sig ι (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂))
    (hu : ValidEqTerm₀ sig ι u₁ u₂ (.inst D qs ls₁ ps as₁)) {bs₁ bs₂ : Args 0 [] ps'}
    (hbs : EqSubst sig ι (Context.empty.append ((Θ.substLevels hI₁.levelSubst).subst
      (hpos.obsSubstOf D qs ls₁ ps as₁ u₁))) bs₁.toSubst bs₂.toSubst) :
    EqTypeClauseAt sig ι (hpos.sort.substLevels hI₁.levelSubst)
      (((B.substLevels hI₁.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls₁ ps as₁ u₁))).instantiate bs₁)
      (((B.substLevels hI₂.levelSubst).subst
        (Subst.liftN _ (hpos.obsSubstOf D qs ls₂ ps as₂ u₂))).instantiate bs₂) := by
  obtain ⟨n, hs⟩ := hT.struct_of_inst hd h.1 h.hasDeclaredType.mem_names hI₁ hκ
  rw [Term.instantiate_eq_subst, Term.instantiate_eq_subst, Term.subst_append, Term.subst_append]
  exact ((hu.graphEq computesι_inst hs).struct_pos hd h hI₁ hI₂ hκ hs hpos).2.1 bs₁ bs₂ hbs

end Destructors

end

end Sic.Core
