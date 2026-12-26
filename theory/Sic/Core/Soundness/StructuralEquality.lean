module

public import Sic.Core.Meaning.StructuralEquality.Unfolding
public import Sic.Core.Soundness.DeclaredTypes
public import Sic.Core.Soundness.Nesting.Common.Equality
import Sic.Core.Meaning.Equality.Nesting
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.Levels.Results
import Sic.Core.Meaning.StructuralEqualityLaws
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Nesting.Positions
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Structural Equality of the Types

This module proves that two instances of a type of a meaningful block at equal arguments of its
parameters are structurally equal, and that two types that `held` relates are when those that it
relates at their positions are.
The equality of the types that the judgments read follows, with the relation of run time that the
types have in common.

The proof is by coinduction, since the instances of a recursive codata type at equal arguments
unfold into others without end.
The relation that it gives, `StructClosure`, holds the types that are structurally equal, the
instances of a meaningful block at equal arguments, and the two families of instances that the
clauses `(held_ν)` and `(held_μ)` read below the positions of a nested type, at every depth.
It has no level, while the structural equality has one relation for each level, so that the proof
goes by induction on the level: the relation at the level `n` is contained in its unfolding, which
reads its entries of the level `n` in the relation itself, those of a lower level in the structural
equality of this level, which the induction gives, and the propositions by their truths.
The unfolding reads an entry at the sort that the declaration records, which is exactly that of the
two types, since `held` relates two types at this sort alone.

ADE have no structural equality of the types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Closure

The relation that the coinduction gives, and the equality of the terms of the types that it relates,
which has the graph of their level. -/

/-- The closed types that compute to structurally equal types, the instances of a block of the
signature at equal arguments, and the types that `held` relates when it holds such types at its
positions, up to the order and to the values of the levels. -/
inductive StructClosure (sig : Signature) (ι : Interpretation) : Term 0 [] → Term 0 [] → Prop where
  /-- Two types that compute to structurally equal types. -/
  | struct {v w : Term 0 []} (h : EqTypeClause sig ι v w) : StructClosure sig ι v w
  /-- Two instances of a type of a meaningful block at equal arguments. -/
  | block {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
      (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst) {D : Name} (hD : D ∈ decl.names)
      {v w : Term 0 []}
      (h : decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D v w) :
      StructClosure sig ι v w
  /-- Two instances of the family `P` of a clause `(held_ν)`. -/
  | codata {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
      {νs : List (Nest α)} {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {v w : Term 0 []}
      (hE : ∀ a B₁ B₂, E a B₁ B₂ → StructClosure sig ι B₁ B₂) (h : sig.HasCodataType D decl T)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (P : Name → Term 0 [] → Term 0 [] → Prop) (hF : decl.RelatesInstances qs ls ps P)
      (hS : ∀ T' ∈ decl.codataTypes, ∀ (ls₁ ls₂ : List (Level 0)) (hI' : decl.AsMany qs ls₁ ps)
        (as₁ as₂ : InstanceArgs 0 [] decl.scope),
        P T'.name (.inst T'.name qs ls₁ ps as₁) (.inst T'.name qs ls₂ ps as₂) →
        NestDesPos sig ι (Sum.elim E P) use hI.sort (Nest.marks decl.names .inr)
          (Nest.marks decl.names .inr) (innerNesting νs) (innerNesting νs)
          ((T'.body hI.inst).substLevels hI'.levelSubst) as₁.toSubst as₂.toSubst)
      (hP : P D v w) : StructClosure sig ι v w
  /-- Two instances at the positions of the fields of a clause `(held_μ)`. -/
  | data {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
      {νs : List (Nest α)} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {v w : Term 0 []}
      (hE : ∀ a B₁ B₂, E a B₁ B₂ → StructClosure sig ι B₁ B₂) (h : sig.HasDataType D decl T)
      (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
      (as₁ as₂ a₁ a₂ : InstanceArgs 0 [] decl.scope)
      (hS : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
        EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((a₁.uniform decl.varying).withVarying bs₁).toSubst
          ((a₂.uniform decl.varying).withVarying bs₂).toSubst →
        NestTelPos sig ι
          (Sum.elim E (decl.EqualInstances sig ι hI.toAsMany
            (fun x => (hI.levelSubst x).closedValue) as₁ as₂ a₁ a₂))
          use hI.sort (Nest.marks decl.names .inr) (Nest.marks decl.names .inr)
          (innerNesting νs) (innerNesting νs)
          ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
          ((c.fieldSorts hI.inst).map (Universe.atLevels fun x => (hI.levelSubst x).closedValue))
          ((as₁.uniform decl.varying).withVarying bs₁).toSubst
          ((as₂.uniform decl.varying).withVarying bs₂).toSubst)
      (hP : decl.EqualInstances sig ι hI.toAsMany (fun x => (hI.levelSubst x).closedValue)
        as₁ as₂ a₁ a₂ D v w) : StructClosure sig ι v w
  /-- The other order. -/
  | symm {v w : Term 0 []} (h : StructClosure sig ι v w) : StructClosure sig ι w v
  /-- Other levels of the same values. -/
  | levels {v v' w w' : Term 0 []} (h : StructClosure sig ι v w) (hv : Term.LevelEquiv v v')
      (hw : Term.LevelEquiv w w') : StructClosure sig ι v' w'

/-- Two types equal up to the values of their levels to two types with the same equality of their
terms have the same equality of their terms. -/
theorem SameEquality.levelEquiv (hd : sig.Distinct) {v v' w w' : Term 0 []}
    (h : SameEquality sig ι v w) (hv : Term.LevelEquiv v v') (hw : Term.LevelEquiv w w') :
    SameEquality sig ι v' w' := fun q k h₁ h₂ => by
  obtain ⟨F, hF₁, hF₂⟩ := h q k (h₁.levelEquiv hv.symm) (h₂.levelEquiv hw.symm)
  exact ⟨F, hF₁.levelEquiv hd (levelRel_levelInvariant_lt hd _) hv,
    hF₂.levelEquiv hd (levelRel_levelInvariant_lt hd _) hw⟩

/-- Two types that `held` relates at the nesting of an instance are in the closure when those that
`E` relates at the positions are. -/
theorem StructClosure.held {α : Type} {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse}
    {κ : Universe 0} {νs : List (Nest α)} {v w : Term 0 []}
    (hE : ∀ a B₁ B₂, E a B₁ B₂ → StructClosure sig ι B₁ B₂)
    (h : NestPos sig ι E use κ (.inst νs) (.inst νs) v w) : StructClosure sig ι v w := by
  cases h with
  | codata h hI hadm _ _ _ _ _ P hF hP _ hS => exact .codata hE h hI hadm P hF hS hP
  | data h hI hadm hls _ _ a₁ a₂ _ ha hS =>
    exact .data hE h hI hadm _ _ a₁ a₂ hS (.self hI hls ha)

/-- Two types have the same equality of their terms when the graph of the types gives it at each
sort of which both are types. -/
theorem SameEquality.of_nestRel (hd : sig.Distinct) {v w : Term 0 []}
    (h : ∀ q k, v.IsTypeOfSort sig q k → w.IsTypeOfSort sig q k →
      ∃ F, NestRel sig ι k (fun m _ => levelRel sig ι m) q .plain v F ∧
        NestRel sig ι k (fun m _ => levelRel sig ι m) q .plain w F) :
    SameEquality sig ι v w := fun q k h₁ h₂ => by
  obtain ⟨F, hF₁, hF₂⟩ := h q k h₁ h₂
  cases hF₁ with | plain c₁ hF₁ =>
  cases hF₂ with | plain c₂ hF₂ =>
  cases Computesι.det hd h₁.computes c₁
  cases Computesι.det hd h₂.computes c₂
  exact ⟨F, hF₁, hF₂⟩

/-- Two structurally equal types have the same equality of their terms. -/
theorem HasStruct.sameEquality (hd : sig.Distinct) {v w : Term 0 []} (h : HasStruct sig ι v w) :
    SameEquality sig ι v w := fun q k h₁ h₂ => by
  cases h with
  | univ n h =>
    obtain ⟨R₁, hR₁⟩ := (levelRel_struct_iff.1 h).left
    obtain ⟨R₂, hR₂⟩ := (levelRel_struct_iff.1 h).symm.left
    obtain ⟨rfl, rfl⟩ := h₁.unique hd hR₁.isTypeOfSort
    obtain ⟨R, e₁, e₂⟩ := (HasStruct.univ _ h).exists_hasEq hd
    have hR : ∀ {v R₀}, HasEq sig ι v R → UnivRel sig ι k (fun m _ => levelRel sig ι m) v R₀ →
        R₀ = R := fun h h' => funext fun t => funext fun u =>
      propext ((HasEq.univ k (levelRel_univ_iff.2 h')).unique hd h t u)
    exact ⟨_, .univ rfl (hR e₁ hR₁ ▸ hR₁), .univ rfl (hR e₂ hR₂ ▸ hR₂)⟩
  | prop n h =>
    obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := h
    have hb₁ := levelRel_prop_iff.1 hb₁
    obtain ⟨rfl, rfl⟩ := h₁.unique hd hb₁.isTypeOfSort
    cases propext hb
    exact ⟨_, .prop hb₁, .prop (levelRel_prop_iff.1 hb₂)⟩

/-- Two instances of a type of a meaningful block at equal arguments have the same equality. -/
theorem ValidTypeDeclaration.sameEquality (hd : sig.Distinct) {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst) {D : Name} (hD : D ∈ decl.names)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params as₁.toSubst as₂.toSubst) :
    SameEquality sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) := fun q k h₁ _ => by
  obtain ⟨rfl, rfl⟩ := h₁.unique hd (.inst hdecl hD hI rfl)
  by_cases hs : hI.sort.quality = .type
  · rcases TypeDeclaration.mem_names_cases hD with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
    · obtain ⟨h₁, h₂⟩ := hv.univRel hd hdecl hI hadm has hs T hT
      exact ⟨_, .univ hs h₁, .univ hs h₂⟩
    · obtain ⟨h₁, h₂⟩ := hv.codataUnivRel hd hdecl hI hadm has hs T hT
      exact ⟨_, .univ hs h₁, .univ hs h₂⟩
  · have hs : hI.sort.quality = .prop := by
      cases h : hI.sort.quality with
      | type => exact absurd h hs
      | prop => rfl
    rcases TypeDeclaration.mem_names_cases hD with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
    · obtain ⟨h₁, h₂⟩ := hv.propRel hd hdecl hI hadm has hs T hT
      exact ⟨_, .prop h₁, .prop h₂⟩
    · obtain ⟨h₁, h₂⟩ := hv.codataPropRel hd hdecl hI hadm has hs T hT
      exact ⟨_, .prop h₁, .prop h₂⟩

/-- Two types that the closure relates have the same equality of their terms. -/
theorem StructClosure.sameEquality (hd : sig.Distinct) {v w : Term 0 []}
    (h : StructClosure sig ι v w) : SameEquality sig ι v w := by
  induction h with
  | struct h =>
    intro q k h₁ h₂
    obtain ⟨_, _, hv, hw, h⟩ := h
    cases Computesι.det hd h₁.computes hv
    cases Computesι.det hd h₂.computes hw
    exact h.sameEquality hd q k h₁ h₂
  | block hdecl hv hI hadm hD h =>
    obtain ⟨ls₁, ls₂, as₁, as₂, rfl, rfl, hls₁, hls₂, has⟩ :=
      TypeDeclaration.instanceRel_inv hI (hv.params hI.inst hadm _) h
    exact (hv.sameEquality hd hdecl hI hadm hD has).levelEquiv hd
      (.inst _ _ _ hls₁ (.refl _)) (.inst _ _ _ hls₂ (.refl _))
  | @codata α E use νs decl D T qs ls ps v w hE h hI hadm P hF hS hP ih =>
    refine .of_nestRel hd fun q k h₁ _ => ?_
    obtain ⟨hD, _, _, _, _, hl, -, e, -⟩ := hF _ _ _ hP
    obtain ⟨rfl, rfl⟩ := h₁.unique hd (.inst h.1 hD (hI.levelEquiv hl.symm) e)
    have e := hI.sort_levelEquiv (hI.levelEquiv hl.symm) rfl hl.symm
    exact NestRel.codata_of_pairs hd (hI := hI) (νs := νs) h hadm hF hP
      (fun T' hT' l₁ l₂ hI' a₁ a₂ hp _ _ hc' _ _ _ _ hm hν =>
        NestDesPos.nestDesReads hd (hS T' hT' l₁ l₂ hI' a₁ a₂ hp) rfl rfl hc' hm hν)
      id (Nat.le_of_eq (Level.equal_closed_iff.1 e.2)) (p := fun _ => True)
      (r := fun _ _ _ => False) ⟨nofun, fun a _ B₁ B₂ hB => ih a B₁ B₂ hB, nofun, nofun⟩
      (.plain (Nest.rel₃_refl (fun _ => trivial) _))
  | @data α E use νs decl D T qs ls ps v w hE h hI hadm as₁ as₂ a₁ a₂ hS hP ih =>
    refine .of_nestRel hd fun q k h₁ _ => ?_
    obtain ⟨_, _, _, e, -⟩ := id hP
    obtain ⟨_, _, rfl, hl, -⟩ := decl.blockInstance_atLevels_subst_inv hI e.symm
    obtain ⟨rfl, rfl⟩ := h₁.unique hd
      (.inst h.1 h.hasDeclaredType.mem_names (hI.levelEquiv hl) rfl)
    have e := hI.sort_levelEquiv (hI.levelEquiv hl) rfl hl
    exact NestRel.data_of_pairs hd (hI := hI) (νs := νs) h hadm hP
      (fun T' hT' c hct bs₁ bs₂ hbs _ _ hc' _ _ _ _ hm hν =>
        NestTelPos.nestTelReads hd (hS T' hT' c hct bs₁ bs₂ hbs) rfl rfl hc' hm hν)
      id (Nat.le_of_eq (Level.equal_closed_iff.1 e.2)) (p := fun _ => True)
      (r := fun _ _ _ => False) ⟨nofun, fun a _ B₁ B₂ hB => ih a B₁ B₂ hB, nofun, nofun⟩
      (.plain (Nest.rel₃_refl (fun _ => trivial) _))
  | symm _ ih => exact fun q k h₁ h₂ => have ⟨F, h₁, h₂⟩ := ih q k h₂ h₁; ⟨F, h₂, h₁⟩
  | levels _ hv hw ih => exact ih.levelEquiv hd hv hw

/-- Two propositions of a level with the same equality of their terms have the same truth. -/
theorem SameEquality.propStruct (hd : sig.Distinct) {v w : Term 0 []} {k : Nat}
    (h : SameEquality sig ι v w) (h₁ : v.IsTypeOfSort sig .prop k)
    (h₂ : w.IsTypeOfSort sig .prop k) : PropStruct (levelRel sig ι k).prop v w := by
  have inv : ∀ {v F}, v.IsTypeOfSort sig .prop k →
      FieldRel sig ι k (fun m _ => levelRel sig ι m) .prop v F →
      ∃ b, (levelRel sig ι k).prop v b ∧ F = fun _ _ => b := by
    intro v F hv h
    cases h with
    | univ h => cases h
    | univBelow h => cases h
    | prop h => exact ⟨_, levelRel_prop_iff.2 h, rfl⟩
    | propBelow m hm h =>
      exact absurd (hv.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).2 (Nat.ne_of_gt hm)
  obtain ⟨F, hF₁, hF₂⟩ := h _ _ h₁ h₂
  obtain ⟨b, hb, rfl⟩ := inv h₁ hF₁
  obtain ⟨b', hb', e⟩ := inv h₂ hF₂
  exact ⟨b, b', hb, hb', iff_of_eq (congrFun (congrFun e v) v)⟩

/-- Two types of a universe with the same equality of their terms are in its graph. -/
theorem SameEquality.univRel (hd : sig.Distinct) {v w : Term 0 []} {k : Nat}
    (h : SameEquality sig ι v w) (h₁ : v.IsTypeOfSort sig .type k)
    (h₂ : w.IsTypeOfSort sig .type k) :
    (∃ R, UnivRel sig ι k (fun m _ => levelRel sig ι m) v R) ∧
      ∃ R, UnivRel sig ι k (fun m _ => levelRel sig ι m) w R := by
  have inv : ∀ {v F}, v.IsTypeOfSort sig .type k →
      FieldRel sig ι k (fun m _ => levelRel sig ι m) .type v F →
      ∃ R, UnivRel sig ι k (fun m _ => levelRel sig ι m) v R := by
    intro v F hv h
    cases h with
    | univ _ h => exact ⟨_, h⟩
    | univBelow _ m hm h =>
      exact absurd (hv.unique hd (levelRel_univ_iff.1 h).isTypeOfSort).2 (Nat.ne_of_gt hm)
    | prop h => exact nomatch (hv.unique hd h.isTypeOfSort).1
    | propBelow m _ h => exact nomatch (hv.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).1
  obtain ⟨F, hF₁, hF₂⟩ := h _ _ h₁ h₂
  exact ⟨inv h₁ hF₁, inv h₂ hF₂⟩

/-! ## Entries

The unfolding at the level `n` reads each entry of a telescope and each result of a destructor at
the sort that the declaration records. -/

/-- The types of `U_n` that the closure relates. -/
def StructClosure.At (sig : Signature) (ι : Interpretation) (n : Nat) : TermRel := fun v w =>
  StructClosure sig ι v w ∧ v.IsTypeOfSort sig .type n ∧ w.IsTypeOfSort sig .type n

theorem StructClosure.At.symm {n : Nat} {v w : Term 0 []} :
    StructClosure.At sig ι n v w → StructClosure.At sig ι n w v
  | ⟨h, h₁, h₂⟩ => ⟨.symm h, h₂, h₁⟩

/-- The two types of an entry of the unfolding at the level `n`, of the sort `κ`: they compute to
types that the closure relates, in both orders, and that have one equality of their terms. -/
structure StructEntry (sig : Signature) (ι : Interpretation) (n : Nat) (κ : Universe 0)
    (A B : Term 0 []) : Prop where
  /-- The two types, in their order. -/
  fwd : StructAt.Computed sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) κ A B
  /-- The two types, in the other order. -/
  bwd : StructAt.Computed sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) κ B A
  /-- The common equality of the terms of the two types. -/
  rel : ∃ v w F, Computesι sig ι A v ∧ Computesι sig ι B w ∧
    FieldRel sig ι n (fun m _ => levelRel sig ι m) κ.quality v F ∧
    FieldRel sig ι n (fun m _ => levelRel sig ι m) κ.quality w F

/-- The types of the levels below `n` that the closure relates are structurally equal. -/
def StructClosure.Below (sig : Signature) (ι : Interpretation) (n : Nat) : Prop :=
  ∀ m, m < n → ∀ v w, StructClosure.At sig ι m v w → (levelRel sig ι m).struct v w

/-- Two types that compute to types of the sort `κ` that the closure relates are those of an
entry. -/
theorem StructEntry.of_closure (hd : sig.Distinct) {n : Nat} (ih : StructClosure.Below sig ι n)
    {κ : Universe 0} (hκ : κ.level.closedValue ≤ n) {A B v w : Term 0 []}
    (hA : Computesι sig ι A v) (hB : Computesι sig ι B w) (h : StructClosure sig ι v w)
    (h₁ : v.IsTypeOfSort sig κ.quality κ.level.closedValue)
    (h₂ : w.IsTypeOfSort sig κ.quality κ.level.closedValue) : StructEntry sig ι n κ A B := by
  have key : ∀ {v w}, StructClosure sig ι v w →
      v.IsTypeOfSort sig κ.quality κ.level.closedValue →
      w.IsTypeOfSort sig κ.quality κ.level.closedValue →
      StructAt sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) κ v w := by
    intro v w h h₁ h₂
    cases hq : κ.quality with
    | type =>
      rw [hq] at h₁ h₂
      rcases Nat.eq_or_lt_of_le hκ with e | hlt
      · exact .univ hq e ⟨h, e ▸ h₁, e ▸ h₂⟩
      · exact .univBelow hq hlt (ih _ hlt _ _ ⟨h, h₁, h₂⟩)
    | prop =>
      rw [hq] at h₁ h₂
      have hp := (h.sameEquality hd).propStruct hd h₁ h₂
      rcases Nat.eq_or_lt_of_le hκ with e | hlt
      · subst e
        obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := hp
        exact .prop hq rfl ⟨b₁, b₂, levelRel_prop_iff.1 hb₁, levelRel_prop_iff.1 hb₂, hb⟩
      · exact .propBelow hq hlt hp
  obtain ⟨F, hF₁, hF₂⟩ := h.sameEquality hd _ _ h₁ h₂
  exact ⟨⟨v, w, hA, hB, key h h₁ h₂⟩, ⟨w, v, hB, hA, key (.symm h) h₂ h₁⟩,
    v, w, F, hA, hB, hF₁.levelLe hκ, hF₂.levelLe hκ⟩

/-- Two equal types of a sort compute to structurally equal types of this sort. -/
theorem ValidEqTerm₀.hasStruct {κ : Universe 0}
    {A B : Term 0 []} (h : ValidEqTerm₀ sig ι A B (.sort κ)) : EqTypeClauseAt sig ι κ A B := by
  have hd := h.1.1
  obtain ⟨v, hv, h₁⟩ := h.isTypeOfSort_exact
  obtain ⟨w, hw, h₂⟩ := h.symm.isTypeOfSort_exact
  refine ⟨v, w, hv, hw, h₁, h₂, ?_⟩
  obtain ⟨q, l⟩ := κ
  cases q with
  | type =>
    obtain ⟨v', w', hv', hw', hs⟩ := h.univType.2
    cases Computesι.det hd hv hv'
    cases Computesι.det hd hw hw'
    exact hs
  | prop =>
    obtain ⟨v', w', F, hv', hw', hF₁, hF₂, -⟩ := h.fieldRel id (Nat.le_refl _)
    cases Computesι.det hd hv hv'
    cases Computesι.det hd hw hw'
    refine .prop _ (SameEquality.propStruct hd (fun q k k₁ _ => ?_) h₁ h₂)
    obtain ⟨rfl, rfl⟩ := k₁.unique hd h₁
    exact ⟨F, hF₁, hF₂⟩

/-- Two equal types of a universe compute to types that have the same head at its sort. -/
theorem ValidEqTerm₀.sameHead {l : Level 0} {A B v w : Term 0 []}
    (h : ValidEqTerm₀ sig ι A B (.sort ⟨.type, l⟩)) (hA : Computesι sig ι A v)
    (hB : Computesι sig ι B w) : Term.SameHead sig ⟨.type, l⟩ v w := by
  have hd := h.1.1
  obtain ⟨_, _, hv, hw, h₁, -, hs⟩ := h.hasStruct
  cases Computesι.det hd hA hv
  cases Computesι.det hd hB hw
  cases hs with
  | prop _ hs =>
    obtain ⟨_, _, h, -⟩ := hs
    exact nomatch (h₁.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).1
  | univ n hs =>
    obtain ⟨_, hR⟩ := (levelRel_struct_iff.1 hs).left
    exact levelRel_struct_head hd (h₁.unique hd hR.isTypeOfSort).2 hs

/-- Two equal types of a sort are those of an entry. -/
theorem StructEntry.of_valid {n : Nat}
    (ih : StructClosure.Below sig ι n) {κ : Universe 0} (hκ : κ.level.closedValue ≤ n)
    {A B : Term 0 []} (h : ValidEqTerm₀ sig ι A B (.sort κ)) : StructEntry sig ι n κ A B :=
  have ⟨v, w, hv, hw, h₁, h₂, hs⟩ := h.hasStruct
  .of_closure h.1.1 ih hκ hv hw (.struct ⟨v, w, h₁.computes, h₂.computes, hs⟩) h₁ h₂

/-- Two types that `held` relates are those of an entry, when the closure relates the types that `E`
relates at the positions. -/
theorem NestPos.structEntry (hd : sig.Distinct) {n : Nat}
    (ih : StructClosure.Below sig ι n) {κ : Universe 0} (hκ : κ.level.closedValue ≤ n) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} (hE : ∀ a B₁ B₂, E a B₁ B₂ → StructClosure sig ι B₁ B₂)
    {use : NestUse} {τ : Nest α} {A₁ A₂ : Term 0 []} (h : NestPos sig ι E use κ τ τ A₁ A₂) :
    StructEntry sig ι n κ A₁ A₂ := by
  cases τ with
  | plain => cases h with | plain h => exact .of_valid ih hκ h
  | direct a =>
    cases h with
    | direct h h₁ h₂ => exact .of_closure hd ih hκ h₁.computes h₂.computes (hE _ _ _ h) h₁ h₂
  | inst νs =>
    have ⟨h₁, h₂⟩ := h.isTypeOfSort hd nofun
    exact .of_closure hd ih hκ h₁.computes h₂.computes (.held hE h) h₁ h₂

/-- The equal terms of the first type of an entry are, at the other order, equal terms of the
second. -/
theorem StructEntry.swap (hd : sig.Distinct) {n : Nat} {κ : Universe 0} {A B t u : Term 0 []}
    (h : StructEntry sig ι n κ A B) (ht : ValidEqTerm₀ sig ι t u B) : ValidEqTerm₀ sig ι u t A := by
  obtain ⟨v, w, F, hv, hw, hF₁, hF₂⟩ := h.rel
  exact hF₁.validEqTerm hd hv
    ((hF₁.isPer hd (levelRel_isPer_lt hd _)).symm (hF₂.of_validEqTerm hw ht))

/-! ## Telescopes and Destructors

The unfolding relates the telescopes and the destructors whose entries are as above, in both orders
at once, since the coinduction needs both. -/

/-- The unfolding of the closure at the level `n` relates two telescopes, in both orders. -/
def TelBoth (sig : Signature) (ι : Interpretation) (n : Nat) (κs : List (Universe 0))
    {ps : List Parameter} (Θ₁ Θ₂ : Telescope 0 [] ps) : Prop :=
  TelStruct sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) κs Θ₁ Θ₂ ∧
    TelStruct sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) κs Θ₂ Θ₁

/-- `(struct_Θ,)` in both orders. -/
theorem TelBoth.cons (hd : sig.Distinct) {n : Nat} {κ : Universe 0} {κs : List (Universe 0)}
    {q : Grade} {p : Parameter} {ps : List Parameter} {A₁ A₂ : Term 0 []}
    {Θ₁ Θ₂ : Telescope 0 [.var] ps} (hA : StructEntry sig ι n κ A₁ A₂)
    (hΘ : ∀ a₁ a₂, ValidEqTerm₀ sig ι a₁ a₂ A₁ →
      TelBoth sig ι n κs (Θ₁.subst₀ (Subst₀.single a₁)) (Θ₂.subst₀ (Subst₀.single a₂))) :
    TelBoth sig ι n (κ :: κs) (.cons q p A₁ Θ₁) (.cons q p A₂ Θ₂) := by
  obtain ⟨v, w, F, hv, hw, hF₁, hF₂⟩ := hA.rel
  exact ⟨.cons hA.fwd hv hF₁ fun _ _ ha => (hΘ _ _ (hF₁.validEqTerm hd hv ha)).1,
    .cons hA.bwd hw hF₂ fun _ _ ha =>
      (hΘ _ _ (hA.swap hd (hF₂.validEqTerm hd hw ha))).2⟩

/-- The unfolding of the closure at the level `n` relates destructors at two substitutions, in both
orders. -/
def DesBoth (sig : Signature) (ι : Interpretation) (n : Nat) {Γ : Scope} {ns : List Name}
    (ds : Destructors 0 Γ ns) (θ₁ θ₂ : Subst 0 [] Γ) : Prop :=
  DesStruct sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) ds ds @θ₁ @θ₂ ∧
    DesStruct sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) ds ds @θ₂ @θ₁

/-- The unfolding relates two telescopes equal at the sorts that a declaration records. -/
theorem ValidEqTelescopeSorts₀.telBoth (hd : sig.Distinct)
    {n : Nat} (ih : StructClosure.Below sig ι n) {l : Level 0} (hl : l.closedValue ≤ n) :
    {Γ : Scope} → {ps : List Parameter} →
      (Θ : Telescope 0 Γ ps) → {κs : List (Universe 0)} → {θ₁ θ₂ : Subst 0 [] Γ} →
      ValidEqTelescopeSorts₀ sig ι l (Θ.subst θ₁) (Θ.subst θ₂) κs →
      TelBoth sig ι n κs (Θ.subst θ₁) (Θ.subst θ₂)
  | _, [], .nil, [], _, _, _ => ⟨.nil, .nil⟩
  | _, [], .nil, _ :: _, _, _, h => by
    simp only [Telescope.subst, ValidEqTelescopeSorts₀] at h
  | _, _ :: _, .cons _ _ _ _, [], _, _, h => by
    simp only [Telescope.subst, ValidEqTelescopeSorts₀] at h
  | _, _ :: _, .cons q p A Θ, κ₁ :: κs, θ₁, θ₂, h => by
    simp only [Telescope.subst, ValidEqTelescopeSorts₀] at h ⊢
    obtain ⟨hκ₁, hA, -, hΘ⟩ := h
    refine .cons hd (.of_valid ih (Nat.le_trans (hκ₁.2 Fin.elim0) hl) hA) fun a₁ a₂ ha => ?_
    have h := hΘ a₁ a₂ ha
    rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc] at h ⊢
    exact ValidEqTelescopeSorts₀.telBoth hd ih hl Θ h

/-- A property of the closed substitutions of a telescope holds when it does at its arguments. -/
theorem Subst.forall_args {ps : List Parameter} {P : Subst 0 [] (Scope.extend [] ps.length) →
      Subst 0 [] (Scope.extend [] ps.length) → Prop}
    (h : ∀ ts us : Args 0 [] ps, P ts.toSubst us.toSubst) : ∀ τ₁ τ₂, P @τ₁ @τ₂ := fun τ₁ τ₂ => by
  obtain ⟨ts, e₁⟩ := Subst.exists_args _ τ₁
  obtain ⟨us, e₂⟩ := Subst.exists_args _ τ₂
  have := h ts us
  rw [e₁, e₂] at this
  exact this

/-- `(struct_d̄|)` in both orders. -/
theorem DesBoth.cons (hd : sig.Distinct) {n : Nat}
    (ih : StructClosure.Below sig ι n) {κ : Universe 0} (hκ : κ.level.closedValue ≤ n) {Γ : Scope}
    {d : Name} {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {κs : List (Universe 0)} {B : Term 0 (Γ.extend ps.length)} {κ₁ : Universe 0}
    {ψ : ResultOwnership Grade ps.length} {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {θ₁ θ₂ : Subst 0 [] Γ}
    (hΘ : ValidEqTelescopeSorts₀ sig ι κ.level (Θ.subst θ₁) (Θ.subst θ₂) κs)
    (hB : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      StructEntry sig ι n κ₁ (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂)))
    (hds : ∀ f₁ f₂, (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        ValidEqTerm₀ sig ι (f₁.subst τ₁) (f₂.subst τ₂) (B.subst (Subst.append θ₁ τ₁))) →
      DesBoth sig ι n ds (Subst.snoc (e := .secondOrder ps ψ) θ₁ f₁)
        (Subst.snoc (e := .secondOrder ps ψ) θ₂ f₂)) :
    DesBoth sig ι n (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₁ @θ₂ := by
  obtain ⟨G, hT₁, hT₂⟩ := hΘ.validEqTelescope.telRel hd
  have hT₁ := hT₁.levelLe hκ
  have hT₂ := hT₂.levelLe hκ
  have hG := TelRel.isPer hd (levelRel_isPer_lt hd _) (fun _ => .plain) hT₁
  have hE := TelRel.eqSubst_iff_plain hd hT₁
  have ht := hΘ.telBoth hd ih hκ Θ
  let F (θ : Subst 0 [] Γ) (ts : Terms 0 []) : TermRel := fun t u =>
    ∃ us : Args 0 [] ps, us.terms = ts ∧
      ValidEqTerm₀ sig ι t u (B.subst (Subst.append θ us.toSubst))
  have hF : ∀ {θ : Subst 0 [] Γ} {ts : Args 0 [] ps} {v F'},
      Computesι sig ι (B.subst (Subst.append θ ts.toSubst)) v →
      FieldRel sig ι n (fun m _ => levelRel sig ι m) κ₁.quality v F' →
      FieldRel sig ι n (fun m _ => levelRel sig ι m) κ₁.quality v (F θ ts.terms) := by
    intro θ ts v F' hv h
    have e : F' = F θ ts.terms := funext fun t => funext fun u => propext
      ⟨fun ht => ⟨ts, rfl, h.validEqTerm hd hv ht⟩, fun ⟨us, e, ht⟩ => by
        cases Args.terms_inj e
        exact h.of_validEqTerm hv ht⟩
    exact e ▸ h
  refine ⟨.cons ht.1 hT₁ (fun ts us h => (hB _ _ ((hE _ _).1 h)).fwd) (F @θ₁) (fun ts h => ?_)
      fun f₁ f₂ hf => (hds f₁ f₂ (Subst.forall_args fun ts us h => ?_)).1,
    .cons ht.2 hT₂ (fun ts us h => (hB _ _ ((hE _ _).1 (hG.symm h))).bwd) (F @θ₂) (fun ts h => ?_)
      fun f₁ f₂ hf => (hds f₂ f₁ (Subst.forall_args fun ts us h => ?_)).2⟩
  · obtain ⟨v, _, _, hv, -, h, -⟩ := (hB _ _ ((hE _ _).1 h)).rel
    exact ⟨v, hv, hF hv h⟩
  · obtain ⟨ts', e, h⟩ := hf ts us ((hE _ _).2 h)
    cases Args.terms_inj e
    exact h
  · obtain ⟨_, w, _, -, hw, -, h⟩ := (hB _ _ ((hE _ _).1 h)).rel
    exact ⟨w, hw, hF hw h⟩
  · obtain ⟨ts', e, h'⟩ := hf us ts (hG.symm ((hE _ _).2 h))
    cases Args.terms_inj e
    exact (hB _ _ h).swap hd h'

/-! ## Unfolding of the Closure

The clauses of `held` and the meaning of a declaration give the entries of the unfolding of the
instances that the closure relates. -/

/-- The unfolding of the closure relates the destructors that `held` relates. -/
theorem NestDesPos.desBoth (hd : sig.Distinct) {n : Nat}
    (ih : StructClosure.Below sig ι n) {κ : Universe 0} (hκ : κ.level.closedValue ≤ n) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} (hE : ∀ a B₁ B₂, E a B₁ B₂ → StructClosure sig ι B₁ B₂)
    {use : NestUse} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ} {ns : List Name}
    {ds : Destructors 0 Γ ns} {θ₁ θ₂ : Subst 0 [] Γ} :
    NestDesPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ ds @θ₁ @θ₂ → m₁ = m₂ → @Eq (Nesting α Γ) @ν₁ @ν₂ →
      DesBoth sig ι n ds @θ₁ @θ₂
  | .nil, _, _ => ⟨.nil, .nil⟩
  | .cons _ _ hΘ hκ₁ hB hG, hm, hν =>
    .cons hd ih hκ hΘ
      (fun τ₁ τ₂ hτ => .of_valid ih (Nat.le_trans (hκ₁.2 Fin.elim0) hκ) (hB τ₁ τ₂ hτ))
      fun f₁ f₂ hf => NestDesPos.desBoth hd ih hκ hE (hG f₁ f₂ hf) hm (by cases hν; rfl)
  | .nested hΘ hκ₁ hB hG, hm, hν =>
    .cons hd ih hκ hΘ
      (fun τ₁ τ₂ hτ => by
        cases hm
        cases hν
        exact (hB τ₁ τ₂ hτ).structEntry hd ih (Nat.le_trans (hκ₁.2 Fin.elim0) hκ) hE)
      fun f₁ f₂ _ => NestDesPos.desBoth hd ih hκ hE (hG f₁ f₂) hm (by cases hν; rfl)
termination_by structural h => h

/-- The unfolding of the closure relates the fields that `held` relates. -/
theorem NestTelPos.telBoth (hd : sig.Distinct) {n : Nat}
    (ih : StructClosure.Below sig ι n) {κ : Universe 0} (hκ : κ.level.closedValue ≤ n) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} (hE : ∀ a B₁ B₂, E a B₁ B₂ → StructClosure sig ι B₁ B₂)
    {use : NestUse} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
    {ps : List Parameter} {Θ : Telescope 0 Γ ps} {κs : List (Universe 0)} {θ₁ θ₂ : Subst 0 [] Γ} :
    NestTelPos sig ι E use κ m₁ m₂ @ν₁ @ν₂ Θ κs @θ₁ @θ₂ → m₁ = m₂ → @Eq (Nesting α Γ) @ν₁ @ν₂ →
      TelBoth sig ι n κs (Θ.subst θ₁) (Θ.subst θ₂)
  | .nil, _, _ => ⟨.nil, .nil⟩
  | .cons _ _ hκ₁ hA _ hΘ, hm, hν =>
    .cons hd (.of_valid ih (Nat.le_trans (hκ₁.2 Fin.elim0) hκ) hA) fun a₁ a₂ ha => by
      rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
      exact NestTelPos.telBoth hd ih hκ hE (hΘ a₁ a₂ ha) hm (by cases hν; rfl)
  | .nested hκ₁ hA _ hΘ, hm, hν =>
    .cons hd
      (by
        cases hm
        cases hν
        exact hA.structEntry hd ih (Nat.le_trans (hκ₁.2 Fin.elim0) hκ) hE)
      fun a₁ a₂ _ => by
        rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc]
        exact NestTelPos.telBoth hd ih hκ hE (hΘ a₁ a₂) hm (by cases hν; rfl)
termination_by structural h => h

/-- The relation `P` between the instances of the types `names` of a block at the sort `κ` is in the
closure. -/
def BlockInClosure (sig : Signature) (ι : Interpretation) (κ : Universe 0) (names : List Name)
    (P : IndexRel (Term 0 [])) : Prop :=
  ∀ D ∈ names, ∀ B₁ B₂, P D B₁ B₂ → StructClosure sig ι B₁ B₂ ∧
    B₁.IsTypeOfSort sig κ.quality κ.level.closedValue ∧
    B₂.IsTypeOfSort sig κ.quality κ.level.closedValue

/-- The unfolding of the closure relates the fields of a meaningful constructor. -/
theorem ValidEqFields₀.telBoth (hd : sig.Distinct) {n : Nat}
    (ih : StructClosure.Below sig ι n) {κ : Universe 0} (hκ : κ.level.closedValue ≤ n)
    {names : List Name} {E P : IndexRel (Term 0 [])} (hP : BlockInClosure sig ι κ names P) :
    {Γ : Scope} → {ps : List Parameter} → {rs : Nat → Nest Name} →
      (∀ i, Nest.All (· ∈ names) (rs i)) → (Θ : Telescope 0 Γ ps) →
      {κs : List (Universe 0)} → {θ₁ θ₂ : Subst 0 [] Γ} →
      ValidEqFields₀ sig ι κ E P rs (Θ.subst θ₁) (Θ.subst θ₂) κs →
      TelBoth sig ι n κs (Θ.subst θ₁) (Θ.subst θ₂)
  | _, [], _, _, .nil, [], _, _, _ => ⟨.nil, .nil⟩
  | _, [], _, _, .nil, _ :: _, _, _, h => by
    simp only [Telescope.subst, ValidEqFields₀] at h
  | _, _ :: _, _, _, .cons _ _ _ _, [], _, _, h => by
    simp only [Telescope.subst, ValidEqFields₀] at h
  | _, _ :: _, rs, hrs, .cons q p A Θ, κ₁ :: κs, θ₁, θ₂, h => by
    simp only [Telescope.subst, ValidEqFields₀] at h ⊢
    have next : ∀ a₁ a₂, ValidEqFields₀ sig ι κ E P (fun i => rs (i + 1))
        ((Θ.subst (Subst.lift θ₁)).subst₀ (Subst₀.single a₁))
        ((Θ.subst (Subst.lift θ₂)).subst₀ (Subst₀.single a₂)) κs →
        TelBoth sig ι n κs ((Θ.subst (Subst.lift θ₁)).subst₀ (Subst₀.single a₁))
          ((Θ.subst (Subst.lift θ₂)).subst₀ (Subst₀.single a₂)) := fun a₁ a₂ h => by
      rw [Telescope.subst_lift_single_snoc, Telescope.subst_lift_single_snoc] at h ⊢
      exact ValidEqFields₀.telBoth hd ih hκ hP (fun i => hrs (i + 1)) Θ h
    have hrs₀ := hrs 0
    split at h
    · obtain ⟨hκ₁, hA, -, hΘ⟩ := h
      exact .cons hd (.of_valid ih (Nat.le_trans (hκ₁.2 Fin.elim0) hκ) hA)
        fun a₁ a₂ ha => next a₁ a₂ (hΘ a₁ a₂ ha)
    · rename_i hr
      obtain ⟨rfl, hA, hΘ⟩ := h
      rw [hr] at hrs₀
      cases hrs₀ with | direct hD =>
      obtain ⟨hA, h₁, h₂⟩ := hP _ hD _ _ hA
      exact .cons hd (.of_closure hd ih hκ h₁.computes h₂.computes hA h₁ h₂)
        fun a₁ a₂ _ => next a₁ a₂ (hΘ a₁ a₂)
    · rename_i hr
      obtain ⟨hκ₁, -, -, hA, -, hΘ⟩ := h
      rw [hr] at hrs₀
      exact .cons hd ((hA.restrict hrs₀ hrs₀).structEntry hd ih
          (Nat.le_trans (hκ₁.2 Fin.elim0) hκ) fun D B₁ B₂ h => (hP D h.1 B₁ B₂ h.2).1)
        fun a₁ a₂ _ => next a₁ a₂ (hΘ a₁ a₂)

/-- The unfolding of the closure relates the destructors of a meaningful codata type. -/
theorem ValidEqDestructors₀.desBoth (hd : sig.Distinct)
    {n : Nat} (ih : StructClosure.Below sig ι n) {κ : Universe 0} (hκ : κ.level.closedValue ≤ n)
    {names : List Name} {E P : IndexRel (Term 0 [])} (hP : BlockInClosure sig ι κ names P) :
    {Γ : Scope} → {ns : List Name} → {rs : Nat → Nest Name} → {nested : Nat → Bool} →
      (∀ i, Nest.All (· ∈ names) (rs i)) → (ds : Destructors 0 Γ ns) → {θ₁ θ₂ : Subst 0 [] Γ} →
      ValidEqDestructors₀ sig ι κ E P rs nested ds θ₁ θ₂ → DesBoth sig ι n ds @θ₁ @θ₂
  | _, _, _, _, _, .nil, _, _, _ => ⟨.nil, .nil⟩
  | Γ, _, rs, nested, hrs, .cons (ps := ps) _ _ _ _ _ _ κ₁ ψ ds, θ₁, θ₂, h => by
    have next : ∀ {θ₁ θ₂ : Subst 0 [] (.secondOrder ps ψ :: Γ)},
        ValidEqDestructors₀ sig ι κ E P (fun i => rs (i + 1)) (fun i => nested (i + 1)) ds θ₁ θ₂ →
          DesBoth sig ι n ds @θ₁ @θ₂ :=
      ValidEqDestructors₀.desBoth hd ih hκ hP (fun i => hrs (i + 1)) ds
    have hrs₀ := hrs 0
    rw [ValidEqDestructors₀] at h
    obtain ⟨hΘ, h⟩ := h
    split at h
    · obtain ⟨⟨hκ₁, hB⟩, hds⟩ := h
      exact .cons hd ih hκ hΘ
        (fun τ₁ τ₂ hτ => .of_valid ih (Nat.le_trans (hκ₁.2 Fin.elim0) hκ) (hB τ₁ τ₂ hτ))
        fun f₁ f₂ hf => next (hds f₁ f₂ hf)
    · obtain ⟨⟨hκ₁, hB⟩, hds⟩ := h
      exact .cons hd ih hκ hΘ
        (fun τ₁ τ₂ hτ => .of_valid ih (Nat.le_trans (hκ₁.2 Fin.elim0) hκ) (hB τ₁ τ₂ hτ))
        fun f₁ f₂ _ => next (hds f₁ f₂)
    · rename_i hr
      obtain ⟨rfl, hB, hds⟩ := h
      rw [hr] at hrs₀
      cases hrs₀ with | direct hD =>
      exact .cons hd ih hκ hΘ
        (fun τ₁ τ₂ hτ => by
          obtain ⟨hB, h₁, h₂⟩ := hP _ hD _ _ (hB τ₁ τ₂ hτ)
          exact .of_closure hd ih hκ h₁.computes h₂.computes hB h₁ h₂)
        fun f₁ f₂ _ => next (hds f₁ f₂)
    · rename_i hr
      obtain ⟨hκ₁, hB, hds⟩ := h
      rw [hr] at hrs₀
      exact .cons hd ih hκ hΘ
        (fun τ₁ τ₂ hτ => ((hB τ₁ τ₂ hτ).2.2.restrict hrs₀ hrs₀).structEntry hd ih
          (Nat.le_trans (hκ₁.2 Fin.elim0) hκ) fun D B₁ B₂ h => (hP D h.1 B₁ B₂ h.2).1)
        fun f₁ f₂ _ => next (hds f₁ f₂)

/-- The closure does not depend on how the levels of a type are written. -/
theorem StructClosure.At.of_levelClosure {n : Nat} {v w : Term 0 []} :
    TermRel.levelClosure (StructClosure.At sig ι n) v w → StructClosure.At sig ι n v w
  | ⟨_, _, hv, hw, h, h₁, h₂⟩ => ⟨.levels h hv hw, h₁.levelEquiv hv, h₂.levelEquiv hw⟩

/-- The unfolding of the closure relates two types of the level `n`, in both orders. -/
def UnivBoth (sig : Signature) (ι : Interpretation) (n : Nat) (v w : Term 0 []) : Prop :=
  UnivStruct sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) v w ∧
    UnivStruct sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) w v

/-- The unfolding of the closure does not depend on how the levels of two types are written. -/
theorem UnivStruct.closure_levelEquiv (hd : sig.Distinct) {n : Nat} {v v' w w' : Term 0 []}
    (h : UnivStruct sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) v w)
    (hv : Term.LevelEquiv v v') (hw : Term.LevelEquiv w w') :
    UnivStruct sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) v' w' :=
  (h.levelEquiv hd (levelRel_levelInvariant_lt hd n) hv hw).mono .of_levelClosure

/-- The unfolding of the closure relates two telescopes at any levels of the same values. -/
theorem TelBoth.levelEquiv (hd : sig.Distinct) {n : Nat} {κs κs' κs'' : List (Universe 0)}
    {ps : List Parameter} {Θ₁ Θ₁' Θ₂ Θ₂' : Telescope 0 [] ps} (h : TelBoth sig ι n κs Θ₁ Θ₂)
    (hκ : Universe.ListEquiv κs κs') (hκ' : Universe.ListEquiv κs κs'')
    (h₁ : Telescope.LevelEquiv Θ₁ Θ₁') (h₂ : Telescope.LevelEquiv Θ₂ Θ₂') :
    TelStruct sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) κs' Θ₁' Θ₂' ∧
      TelStruct sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) κs'' Θ₂' Θ₁' :=
  have hi := levelRel_levelInvariant_lt (ι := ι) hd n
  ⟨(h.1.levelEquiv hd hi hκ h₁ h₂).mono .of_levelClosure,
    (h.2.levelEquiv hd hi hκ' h₂ h₁).mono .of_levelClosure⟩

/-- The unfolding of the closure relates destructors at any levels of the same values. -/
theorem DesBoth.levelEquiv (hd : sig.Distinct) {n : Nat} {Γ : Scope} {ns : List Name}
    {ds ds₁ ds₂ : Destructors 0 Γ ns} {θ₁ θ₂ : Subst 0 [] Γ} (h : DesBoth sig ι n ds @θ₁ @θ₂)
    (h₁ : Destructors.LevelEquiv ds ds₁) (h₂ : Destructors.LevelEquiv ds ds₂) :
    DesStruct sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) ds₁ ds₂ @θ₁ @θ₂ ∧
      DesStruct sig ι n (fun m _ => levelRel sig ι m) (StructClosure.At sig ι n) ds₂ ds₁
        @θ₂ @θ₁ :=
  have hi := levelRel_levelInvariant_lt (ι := ι) hd n
  ⟨(h.1.levelEquiv hd hi h₁ h₂ (Subst.LevelEquiv.refl θ₁) (Subst.LevelEquiv.refl θ₂)).mono
      .of_levelClosure,
    (h.2.levelEquiv hd hi h₂ h₁ (Subst.LevelEquiv.refl θ₂) (Subst.LevelEquiv.refl θ₁)).mono
      .of_levelClosure⟩

section Instances

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls ls₁ ls₂ : List (Level 0)}
  {ps : List Grade} {n : Nat}

/-- The unfolding of the closure relates two instances of a data type whose fields it relates. -/
theorem UnivBoth.data (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps) (hls₁ : Level.ListEquiv ls ls₁) (hls₂ : Level.ListEquiv ls ls₂)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (h₁ : ∃ R, UnivRel sig ι n (fun m _ => levelRel sig ι m) (.inst D qs ls₁ ps as₁) R)
    (h₂ : ∃ R, UnivRel sig ι n (fun m _ => levelRel sig ι m) (.inst D qs ls₂ ps as₂) R)
    (hΘ : ∀ c ∈ T.constructors, TelBoth sig ι n
      ((c.fieldSorts hI.inst).map (Universe.atLevels fun i => (hI.levelSubst i).closedValue))
      (((c.fields hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).subst as₁.toSubst)
      (((c.fields hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).subst as₂.toSubst)) :
    UnivBoth sig ι n (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) := by
  have hI₁ := hI.levelEquiv hls₁
  have hI₂ := hI.levelEquiv hls₂
  have side : ∀ {ls' : List (Level 0)} (hl : Level.ListEquiv ls ls'), ∀ i,
      Level.ofNat (hI.levelSubst i).closedValue ≈ (hI.levelEquiv hl).levelSubst i := fun hl i =>
    Level.equivalence.trans (Level.ofNat_closedValue _) (hl.getFin hI.levels _ i)
  have hκ₁ := fun c : Constructor decl.sorts decl.grades decl.levels decl.scope =>
    Universe.ListEquiv.map_subst (side hls₁) (c.fieldSorts hI.inst)
  have hκ₂ := fun c : Constructor decl.sorts decl.grades decl.levels decl.scope =>
    Universe.ListEquiv.map_subst (side hls₂) (c.fieldSorts hI.inst)
  have key := fun c hc => (hΘ c hc).levelEquiv hd (hκ₁ c) (hκ₂ c)
    (c.fieldsAt_levelEquiv _ (side hls₁) (.refl as₁))
    (c.fieldsAt_levelEquiv _ (side hls₂) (.refl as₂))
  exact ⟨.data h hI₁ hI₂ h₁ h₂ (fun c _ => (hκ₁ c).symm.trans (hκ₂ c)) fun c hc => (key c hc).1,
    .data h hI₂ hI₁ h₂ h₁ (fun c _ => (hκ₂ c).symm.trans (hκ₁ c)) fun c hc => (key c hc).2⟩

/-- The unfolding of the closure relates two instances of a codata type whose destructors it
relates. -/
theorem UnivBoth.codata (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasCodataType D decl T)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (h₁ : ∃ R, UnivRel sig ι n (fun m _ => levelRel sig ι m) (.inst D qs ls₁ ps as₁) R)
    (h₂ : ∃ R, UnivRel sig ι n (fun m _ => levelRel sig ι m) (.inst D qs ls₂ ps as₂) R)
    {L : Fin decl.levels → Level 0} (hL₁ : ∀ i, L i ≈ hI₁.levelSubst i)
    (hL₂ : ∀ i, L i ≈ hI₂.levelSubst i)
    (hds : DesBoth sig ι n ((T.body hI₁.inst).substLevels L) as₁.toSubst as₂.toSubst) :
    UnivBoth sig ι n (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) := by
  have e₁ := Destructors.substLevels_levelEquiv hL₁ (T.body hI₁.inst)
  have e₂ := Destructors.substLevels_levelEquiv hL₂ (T.body hI₁.inst)
  have key := hds.levelEquiv hd e₁ e₂
  exact ⟨.codata h hI₁ hI₂ h₁ h₂ (e₁.sorts.symm.trans e₂.sorts) key.1,
    .codata h hI₂ hI₁ h₂ h₁ (e₂.sorts.symm.trans e₁.sorts) key.2⟩

end Instances

/-- The relation between the instances of a meaningful block is in the closure. -/
theorem ValidTypeDeclaration.blockInClosure {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hdecl : .typeDeclaration decl ∈ sig)
    (hv : ValidTypeDeclaration sig ι decl) (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) (n : Nat) (σ₁ σ₂ : Subst 0 [] decl.scope) :
    BlockInClosure sig ι ((decl.sort hI.inst).atLevels fun i => (hI.levelSubst i).closedValue)
      decl.names
      (((decl.params hI.inst).atLevels fun i => (hI.levelSubst i).closedValue).positionRel sig ι
        (fun D => (decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
          fun i => (hI.levelSubst i).closedValue) n σ₁ σ₂) := fun D hD B₁ B₂ h => by
  obtain ⟨_, _, -, e₁, e₂⟩ := id h.1
  exact ⟨.block hdecl hv hI hadm hD h.1,
    (decl.blockInstance_isTypeOfSort hdecl hI.inst hD _ _ _).levelEquiv e₁,
    (decl.blockInstance_isTypeOfSort hdecl hI.inst hD _ _ _).levelEquiv e₂⟩

/-- The closure is contained in its unfolding, in both orders. -/
theorem StructClosure.unfold (hd : sig.Distinct) {n : Nat}
    (ih : StructClosure.Below sig ι n) {v w : Term 0 []} (h : StructClosure sig ι v w) :
    v.IsTypeOfSort sig .type n → w.IsTypeOfSort sig .type n → UnivBoth sig ι n v w := by
  have hR := fun h₁ h₂ => (h.sameEquality hd).univRel hd (k := n) h₁ h₂
  induction h with
  | @struct v w h =>
    intro h₁ h₂
    obtain ⟨_, _, hv, hw, h⟩ := h
    cases Computesι.det hd h₁.computes hv
    cases Computesι.det hd h₂.computes hw
    cases h with
    | univ m h =>
      have h := levelRel_struct_iff.1 h
      obtain ⟨_, k₁⟩ := h.left
      cases (h₁.unique hd k₁.isTypeOfSort).2
      have hm : ∀ {v w}, StructRel sig ι n (fun m _ => levelRel sig ι m) v w →
          StructClosure.At sig ι n v w := fun h => by
        obtain ⟨_, k₁⟩ := h.left
        obtain ⟨_, k₂⟩ := h.symm.left
        exact ⟨.struct ⟨_, _, k₁.isTypeOfSort.computes, k₂.isTypeOfSort.computes,
          .univ _ (levelRel_struct_iff.2 h)⟩, k₁.isTypeOfSort, k₂.isTypeOfSort⟩
      exact ⟨h.unfold.mono hm, h.symm.unfold.mono hm⟩
    | prop m h =>
      obtain ⟨_, _, h, -⟩ := h
      exact nomatch (h₁.unique hd (levelRel_prop_iff.1 h).isTypeOfSort).1
  | symm h ih' => exact fun h₁ h₂ =>
      (ih' (fun h₁ h₂ => (h.sameEquality hd).univRel hd h₁ h₂) h₂ h₁).symm
  | levels h hv hw ih' =>
    intro h₁ h₂
    have ⟨k₁, k₂⟩ := ih' (fun h₁ h₂ => (h.sameEquality hd).univRel hd h₁ h₂)
      (h₁.levelEquiv hv.symm) (h₂.levelEquiv hw.symm)
    exact ⟨k₁.closure_levelEquiv hd hv hw, k₂.closure_levelEquiv hd hw hv⟩
  | @block decl qs ls ps hdecl hv hI hadm D hD v w h =>
    intro k₁ k₂
    have ⟨hR₁, hR₂⟩ := hR k₁ k₂
    obtain ⟨ls₁, ls₂, as₁, as₂, rfl, rfl, hls₁, hls₂, has⟩ :=
      TypeDeclaration.instanceRel_inv hI (hv.params hI.inst hadm _) h
    have hn : ((decl.sort hI.inst).atLevels
        fun i => (hI.levelSubst i).closedValue).level.closedValue ≤ n := by
      rw [decl.sort_atLevels_closedValue hI, Level.equal_closed_iff.1
        (hI.sort_levelEquiv (hI.levelEquiv hls₁) rfl hls₁).2]
      exact Nat.le_of_eq (k₁.unique hd (.inst hdecl hD (hI.levelEquiv hls₁) rfl)).2.symm
    have hP := hv.blockInClosure hdecl hI hadm decl.varying as₁.toSubst as₂.toSubst
    rcases TypeDeclaration.mem_names_cases hD with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
    · exact .data hd ⟨hdecl, hT, rfl⟩ hI hls₁ hls₂ hR₁ hR₂ fun c hc =>
        (hv.fieldsAtClosedLevels hI hadm has T hT c hc).telBoth hd ih hn hP
          (Telescope.nestAt_all _ _) _
    · exact .codata hd ⟨hdecl, hT, rfl⟩ (hI.levelEquiv hls₁) (hI.levelEquiv hls₂) hR₁ hR₂
        (fun i => Level.equivalence.trans (Level.ofNat_closedValue _)
          (hls₁.getFin hI.levels (hI.levelEquiv hls₁).levels i))
        (fun i => Level.equivalence.trans (Level.ofNat_closedValue _)
          (hls₂.getFin hI.levels (hI.levelEquiv hls₂).levels i))
        ((hv.destructorsAtClosedLevels hI hadm has T hT).desBoth hd ih hn hP
          (Destructors.nestAt_all _ _) _)
  | @codata α E use νs decl D T qs ls ps v w hE h hI hadm P hF hS' hP _ =>
    intro k₁ k₂
    have ⟨hR₁, hR₂⟩ := hR k₁ k₂
    have hE' : ∀ a B₁ B₂, Sum.elim E P a B₁ B₂ → StructClosure sig ι B₁ B₂ := by
      rintro (a | y) B₁ B₂ hB
      · exact hE a _ _ hB
      · obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes h.2.1 (hF _ _ _ hB).1
        exact .codata hE ⟨h.1, hT', rfl⟩ hI hadm P hF hS' hB
    obtain ⟨hD, ls₁, ls₂, as₁, as₂, hls₁, hls₂, rfl, rfl⟩ := hF _ _ _ hP
    obtain ⟨hdecl, hT, rfl⟩ := h
    have hI₁ := hI.levelEquiv hls₁.symm
    have hn : hI.sort.level.closedValue ≤ n := by
      rw [Level.equal_closed_iff.1 (hI.sort_levelEquiv hI₁ rfl hls₁.symm).2]
      exact Nat.le_of_eq (k₁.unique hd (.inst hdecl hD hI₁ rfl)).2.symm
    exact .codata hd ⟨hdecl, hT, rfl⟩ hI₁ (hI.levelEquiv hls₂.symm) hR₁ hR₂
      (fun _ => Level.equivalence.refl _)
      (fun i => (hls₁.trans hls₂.symm).getFin hI₁.levels (hI.levelEquiv hls₂.symm).levels i)
      ((hS' T hT ls₁ ls₂ hI₁ as₁ as₂ hP).desBoth hd ih hn hE' rfl rfl)
  | @data α E use νs decl D T qs ls ps v w hE h hI hadm as₁ as₂ a₁ a₂ hS' hP _ =>
    intro k₁ k₂
    have ⟨hR₁, hR₂⟩ := hR k₁ k₂
    have hE' : ∀ a B₁ B₂, Sum.elim (fun _ => True) (· ∈ decl.names) a ∧
        Sum.elim E (decl.EqualInstances sig ι hI.toAsMany
          (fun x => (hI.levelSubst x).closedValue) as₁ as₂ a₁ a₂) a B₁ B₂ →
        StructClosure sig ι B₁ B₂ := by
      rintro (a | y) B₁ B₂ ⟨hy, hB⟩
      · exact hE a _ _ hB
      · obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes h.2.1 hy
        exact .data hE ⟨h.1, hT', rfl⟩ hI hadm as₁ as₂ a₁ a₂ hS' hB
    have hD := h.hasDeclaredType.mem_names
    obtain ⟨bs₁, bs₂, hbs, e₁, e₂⟩ := hP
    have e₁ := (decl.blockInstance_atLevels_subst hI _ D).symm.trans e₁.symm
    have e₂ := (decl.blockInstance_atLevels_subst hI _ D).symm.trans e₂.symm
    have k := Term.IsTypeOfSort.inst (as := (as₁.uniform decl.varying).withVarying bs₁) h.1 hD hI
      rfl
    have hn : hI.sort.level.closedValue ≤ n :=
      Nat.le_of_eq (k₁.unique hd (k.levelEquiv e₁)).2.symm
    have hr : ∀ a b b' : α ⊕ Name, a = b ∧ Sum.elim (fun _ => True) (· ∈ decl.names) a →
        a = b' ∧ Sum.elim (fun _ => True) (· ∈ decl.names) a → b = b' :=
      fun _ _ _ h h' => h.1.symm.trans h'.1
    have hm : Nest.MarksRel₃ (fun a b _ => a = b ∧ Sum.elim (fun _ => True) (· ∈ decl.names) a)
        (Nest.marks decl.names (Sum.inr (α := α))) (Nest.marks decl.names Sum.inr)
        (Nest.marks decl.names (Sum.inr (α := α))) := Nest.marks_rel₃_of_mem fun _ h => ⟨rfl, h⟩
    have hν : Nesting.Rel (Γ := decl.scope)
        (fun a b => a = b ∧ Sum.elim (fun _ => True) (· ∈ decl.names) a)
        (innerNesting νs) (innerNesting νs) := fun _ x =>
      Nest.All.rel₃ (p := Sum.elim (fun _ => True) (· ∈ decl.names)) (fun _ h => ⟨rfl, h⟩)
        (innerNesting_all (Nest.listRel₃_refl (fun _ => trivial) νs) _ x)
    have key : UnivBoth sig ι n (.inst D qs ls ps ((as₁.uniform decl.varying).withVarying bs₁))
        (.inst D qs ls ps ((as₂.uniform decl.varying).withVarying bs₂)) := by
      refine .data hd h hI (.refl _) (.refl _)
        (hR₁.imp fun _ h => h.levelEquiv e₁.symm) (hR₂.imp fun _ h => h.levelEquiv e₂.symm)
        fun c hc => ?_
      exact (NestTelPos.transport hr (fun _ _ _ _ e h => e.1 ▸ ⟨e.2, h⟩) hm hm hν hν
        (hS' T h.2.1 c hc bs₁ bs₂ hbs)).telBoth hd ih hn hE' rfl rfl
    exact ⟨key.1.closure_levelEquiv hd e₁ e₂, key.2.closure_levelEquiv hd e₂ e₁⟩

/-! ## Structural Equality

The closure is contained in the structural equality of each level, by induction on the level. -/

/-- The types of a universe that the closure relates are structurally equal. -/
theorem StructClosure.struct_below (hd : sig.Distinct) :
    ∀ n, StructClosure.Below sig ι n
  | 0 => fun _ h => absurd h (Nat.not_lt_zero _)
  | n + 1 => fun m hm _ _ h => by
    have ih := StructClosure.struct_below hd n
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
    · exact ih m hlt _ _ h
    · exact levelRel_struct_iff.2 ⟨StructClosure.At sig ι m, .symm,
        fun h => (h.1.unfold hd ih h.2.1 h.2.2).1, h⟩

/-- Two types of one sort that the closure relates are structurally equal. -/
theorem StructClosure.hasStruct (hd : sig.Distinct)
    {v w : Term 0 []} (h : StructClosure sig ι v w) {q : Quality} {k : Nat}
    (h₁ : v.IsTypeOfSort sig q k) (h₂ : w.IsTypeOfSort sig q k) : HasStruct sig ι v w := by
  cases q with
  | type =>
    exact .univ k (StructClosure.struct_below hd (k + 1) k (Nat.lt_succ_self k) _ _ ⟨h, h₁, h₂⟩)
  | prop => exact .prop k ((h.sameEquality hd).propStruct hd h₁ h₂)

/-- Two instances of a type of a meaningful block at equal arguments of its parameters are
structurally equal.
RFC: `\mathsf{struct}.\mathsf{inst}` -/
theorem ValidTypeDeclaration.hasStruct (hd : sig.Distinct)
    {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst) {D : Name} (hD : D ∈ decl.names)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params as₁.toSubst as₂.toSubst) :
    HasStruct sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) :=
  (StructClosure.block hdecl hv hI hadm hD (decl.instanceRel_inst hI D has)).hasStruct hd
    (.inst hdecl hD hI rfl) (.inst hdecl hD hI rfl)

/-- Two types that `held` relates at a sort compute to structurally equal types of exactly this
sort, when the types that `E` relates at the positions compute to structurally equal types.
RFC: `\mathsf{struct}.\mathsf{held}` -/
theorem NestPos.hasStruct (hd : sig.Distinct) {α : Type}
    {E : α → Term 0 [] → Term 0 [] → Prop} {use : NestUse} {κ : Universe 0} {τ : Nest α}
    {A₁ A₂ : Term 0 []} {p : α → Prop} (hτ : Nest.All p τ)
    (hE : ∀ a, p a → ∀ B₁ B₂, E a B₁ B₂ → EqTypeClause sig ι B₁ B₂)
    (h : NestPos sig ι E use κ τ τ A₁ A₂) : EqTypeClauseAt sig ι κ A₁ A₂ := by
  have h := h.restrict hτ hτ
  have hE : ∀ a B₁ B₂, p a ∧ E a B₁ B₂ → StructClosure sig ι B₁ B₂ :=
    fun a B₁ B₂ h => .struct (hE a h.1 B₁ B₂ h.2)
  cases τ with
  | plain =>
    cases h with
    | plain h => exact h.hasStruct
  | direct a =>
    cases h with
    | direct h h₁ h₂ =>
      exact ⟨_, _, h₁.computes, h₂.computes, h₁, h₂, (hE _ _ _ h).hasStruct hd h₁ h₂⟩
  | inst νs =>
    have ⟨h₁, h₂⟩ := h.isTypeOfSort hd nofun
    exact ⟨_, _, h₁.computes, h₂.computes, h₁, h₂, (StructClosure.held hE h).hasStruct hd h₁ h₂⟩

/-! ## Equality of the Types

Structurally equal types of a universe are equal types of it when they have a relation of run time
in common, and propositions of the same truth are equal types of theirs. -/

/-- Two types that compute to structurally equal types of a sort are equal in it when these have a
relation of run time in common in each program, which only the types of a universe need. -/
theorem ValidEqTerm₀.of_hasStruct (hd : sig.Distinct) {κ : Universe 0} {A B v w : Term 0 []}
    (hv : Computesι sig ι A v) (hw : Computesι sig ι B w) (h : HasStruct sig ι v w)
    (h₁ : v.IsTypeOfSort sig κ.quality κ.level.closedValue)
    (h₂ : w.IsTypeOfSort sig κ.quality κ.level.closedValue)
    (hR : κ.quality = .type → ∀ P, ∃ Q, (levelRel sig ι κ.level.closedValue).run P v Q ∧
      (levelRel sig ι κ.level.closedValue).run P w Q) :
    ValidEqTerm₀ sig ι A B (.sort κ) := by
  obtain ⟨q, l⟩ := κ
  cases q with
  | type =>
    cases h with
    | univ n h =>
      obtain ⟨_, hU⟩ := (levelRel_struct_iff.1 h).left
      cases (h₁.unique hd hU.isTypeOfSort).2
      exact .ofUniv hd hv hw h (hR rfl)
    | prop n h =>
      obtain ⟨_, _, hP, -⟩ := h
      exact nomatch (h₁.unique hd (levelRel_prop_iff.1 hP).isTypeOfSort).1
  | prop =>
    obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := (h.sameEquality hd).propStruct hd h₁ h₂
    cases propext hb
    exact .ofProp hd hv hw hb₁ hb₂

/-- The closed case of `(D)`. -/
theorem ValidEqTerm₀.inst (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params as₁.toSubst as₂.toSubst) :
    ValidEqTerm₀ sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) (.sort hI.sort) := by
  have hD := h.hasDeclaredType.mem_names
  obtain ⟨hdecl, hT, rfl⟩ := h
  refine .of_hasStruct hd (Whnf.inst _ _ _ _ _).computes (Whnf.inst _ _ _ _ _).computes
    (hv.hasStruct hd hdecl hI hadm hD has) (.inst hdecl hD hI rfl) (.inst hdecl hD hI rfl)
    fun hs P => ?_
  have ⟨_, hQ₁, hQ₂⟩ := hv.runUnivRel hd hdecl hI hadm has hs P T hT
  exact ⟨_, levelRel_run_iff.2 hQ₁, levelRel_run_iff.2 hQ₂⟩

/-- The closed case of `(D)`, for a codata type. -/
theorem ValidEqTerm₀.instCodata (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params as₁.toSubst as₂.toSubst) :
    ValidEqTerm₀ sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) (.sort hI.sort) := by
  have hD := h.hasDeclaredType.mem_names
  obtain ⟨hdecl, hT, rfl⟩ := h
  refine .of_hasStruct hd (Whnf.inst _ _ _ _ _).computes (Whnf.inst _ _ _ _ _).computes
    (hv.hasStruct hd hdecl hI hadm hD has) (.inst hdecl hD hI rfl) (.inst hdecl hD hI rfl)
    fun hs P => ?_
  have ⟨_, hQ₁, hQ₂⟩ := hv.codataRunUnivRel hd hdecl hI hadm has hs P T hT
  exact ⟨_, levelRel_run_iff.2 hQ₁, levelRel_run_iff.2 hQ₂⟩

/-- The instances of the types of a block that the relation between its instances relates are equal
types of the sort of the block at the values of its levels. -/
theorem ValidTypeDeclaration.instanceRel_sort (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) :
    ∀ D ∈ decl.names, ∀ B₁ B₂,
      decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D B₁ B₂ →
      ValidEqTerm₀ sig ι B₁ B₂
        (.sort ((decl.sort hI.inst).atLevels fun i => (hI.levelSubst i).closedValue)) :=
  fun D hD B₁ B₂ hB => by
    obtain ⟨_, _, b₁, b₂, rfl, rfl, h₁, h₂, hb⟩ :=
      decl.instanceRel_inv hI (hv.params hI.inst hadm _) hB
    have h : ValidEqTerm₀ sig ι (.inst D qs ls ps b₁) (.inst D qs ls ps b₂) (.sort hI.sort) := by
      rcases TypeDeclaration.mem_names_cases hD with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
      · exact .inst hd ⟨hdecl, hT, rfl⟩ hv hI hadm hb
      · exact .instCodata hd ⟨hdecl, hT, rfl⟩ hv hI hadm hb
    exact h.levelEquiv (.inst _ _ _ h₁ (InstanceArgs.LevelEquiv.refl _))
      (.inst _ _ _ h₂ (InstanceArgs.LevelEquiv.refl _))
      (.sort _ (Level.equal_closed_iff.2 (decl.sort_atLevels_closedValue hI).symm))

/-- Two instances of a data type that the relation between the instances of its block relates are
equal types. -/
theorem ValidEqType₀.of_instanceRel (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    (hadm : decl.constraint hI.inst) {A B : Term 0 []}
    (hAB : decl.instanceRel sig ι hI.inst (fun i => (hI.levelSubst i).closedValue) D A B) :
    ValidEqType₀ sig ι A B := by
  obtain ⟨_, _, a₁, a₂, rfl, rfl, h₁, h₂, ha⟩ :=
    decl.instanceRel_inv hI (hv.params hI.inst hadm _) hAB
  have hs := ValidEqTerm₀.inst hd h hv hI hadm ha
  have hT : ValidEqType₀ sig ι (.inst D qs ls ps a₁) (.inst D qs ls ps a₂) := by
    generalize hI.sort = κ at hs
    obtain ⟨q, l⟩ := κ
    cases q with
    | type => exact hs.univType
    | prop => exact hs.propType
  exact hT.levelEquiv (.inst _ _ _ h₁ (InstanceArgs.LevelEquiv.refl _))
    (.inst _ _ _ h₂ (InstanceArgs.LevelEquiv.refl _))

end

end Sic.Core
