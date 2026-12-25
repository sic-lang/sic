module

public import Sic.Core.Meaning
import Sic.Core.Meaning.StructuralEquality.RunTime
import Sic.Core.Meaning.StructuralEquality.Transitivity
import Sic.Core.Meaning.StructuralEquality.Unfolding
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Syntax.Signature

/-!
# Laws of the Structural Equality

This module states the properties of the structural equality of the types of annex 21 of RFC 36.

The structural equality is symmetric because its unfolding is taken among the symmetric relations,
which `Sic/Core/Meaning/StructuralEquality.lean` explains.
Two types that it relates have the same terms, equal by the same equality, and the same relation of
run time, which `Sic/Core/Meaning/StructuralEquality/Terms.lean` and
`Sic/Core/Meaning/StructuralEquality/RunTime.lean` prove on the graphs of a level, and it is
transitive, which `Sic/Core/Meaning/StructuralEquality/Transitivity.lean` proves from it.
Two types of a universe that it relates have the same head, which this module defines, and two sorts
are equal only at the same quality and the same value of their levels.
Two instances that are not propositions are equal only when they are of the same declared type, at
the same qualities and grades, whether it has constructors or not.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation} {v₁ v₂ v₃ : Term 0 []}

/-! ## Partial Equivalence Relation -/

/-- The symmetry of the structural equality.
RFC: `\mathsf{per}_{\mathsf{struct}}.\mathsf{symm}` -/
theorem HasStruct.symm : HasStruct sig ι v₁ v₂ → HasStruct sig ι v₂ v₁
  | .univ n h => .univ n (levelRel_struct_iff.2 (levelRel_struct_iff.1 h).symm)
  | .prop n ⟨b₁, b₂, h₁, h₂, hb⟩ => .prop n ⟨b₂, b₁, h₂, h₁, hb.symm⟩

/-- The transitivity of the structural equality.
RFC: `\mathsf{per}_{\mathsf{struct}}.\mathsf{trans}` -/
theorem HasStruct.trans (hd : sig.Distinct) :
    HasStruct sig ι v₁ v₂ → HasStruct sig ι v₂ v₃ → HasStruct sig ι v₁ v₃
  | .univ n h, .univ n' h' => by
    obtain ⟨_, h₁⟩ := (levelRel_struct_iff.1 h).symm.left
    obtain ⟨_, h₂⟩ := (levelRel_struct_iff.1 h').left
    cases h₁.level hd h₂
    exact .univ n (levelRel_struct_trans hd n (levelRel_isPer_lt hd n) h h')
  | .univ n h, .prop _ ⟨_, _, h₂, _⟩ => by
    obtain ⟨_, h₁⟩ := (levelRel_struct_iff.1 h).symm.left
    exact (h₁.not_prop hd (levelRel_prop_iff.1 h₂)).elim
  | .prop _ ⟨_, _, _, h₁, _⟩, .univ n h => by
    obtain ⟨_, h₂⟩ := (levelRel_struct_iff.1 h).left
    exact (h₂.not_prop hd (levelRel_prop_iff.1 h₁)).elim
  | .prop n ⟨b₁, b₂, h₁, h₂, hb⟩, .prop n' ⟨b₂', b₃, h₂', h₃, hb'⟩ => by
    cases (levelRel_prop_iff.1 h₂).level hd (levelRel_prop_iff.1 h₂')
    exact .prop n ⟨b₁, b₃, h₁, h₃,
      hb.trans (((levelRel_isPer hd n).prop_unique h₂ h₂').trans hb')⟩

/-! ## Equal Terms -/

theorem HasStruct.exists_hasEq (hd : sig.Distinct) :
    HasStruct sig ι v₁ v₂ → ∃ R, HasEq sig ι v₁ R ∧ HasEq sig ι v₂ R
  | .univ n h => by
    obtain ⟨R₁, h₁⟩ := (levelRel_struct_iff.1 h).left
    obtain ⟨R₂, h₂⟩ := (levelRel_struct_iff.1 h).symm.left
    have hR : R₁ = R₂ := funext fun t => funext fun u =>
      propext (UnivRel.struct_iff hd (levelRel_isPer_lt hd n) h₁ h₂ h t u)
    subst hR
    exact ⟨R₁, .univ n (levelRel_univ_iff.2 h₁), .univ n (levelRel_univ_iff.2 h₂)⟩
  | .prop n ⟨b₁, b₂, h₁, h₂, hb⟩ =>
    ⟨fun _ _ => b₁, .prop n b₁ h₁ fun _ _ => .rfl, .prop n b₂ h₂ fun _ _ => hb⟩

/-- Two structurally equal types have the same equality of their terms.
RFC: `\mathsf{struct}.\mathsf{eq}` -/
theorem HasStruct.eq (hd : sig.Distinct) (h : HasStruct sig ι v₁ v₂) (R : TermRel) :
    HasEq sig ι v₁ R ↔ HasEq sig ι v₂ R := by
  obtain ⟨R', h₁, h₂⟩ := h.exists_hasEq hd
  have hR : ∀ {v}, HasEq sig ι v R → HasEq sig ι v R' → R = R' := fun h h' =>
    funext fun t => funext fun u => propext (h.unique hd h' t u)
  exact ⟨fun h => hR h h₁ ▸ h₂, fun h => hR h h₂ ▸ h₁⟩

/-! ## Run Time -/

/-- Two structurally equal types have the same relation of run time.
The RFC states that the relation of the one is that of the other, while the two relations are given
here: the structural equality compares what follows an entry at the equal terms of this entry only,
so that it says nothing of the types after an entry without term, which may have no relation.
RFC: `\mathsf{struct}.\circledR` -/
theorem HasStruct.run (hd : sig.Distinct) {P : Program} {Q₁ Q₂ : RunRel}
    (h : HasStruct sig ι v₁ v₂) (h₁ : HasRun sig ι P v₁ Q₁) (h₂ : HasRun sig ι P v₂ Q₂) :
    Q₁ = Q₂ := by
  refine funext fun H => funext fun t => funext fun a => propext ?_
  cases h with
  | univ n h =>
    obtain ⟨R₁, hR₁⟩ := (levelRel_struct_iff.1 h).left
    obtain ⟨R₂, hR₂⟩ := (levelRel_struct_iff.1 h).symm.left
    cases h₁ with
    | prop _ _ hp => exact (hR₁.not_prop hd (levelRel_prop_iff.1 hp)).elim
    | univ _ h₁ =>
      have h₁ := levelRel_run_iff.1 h₁
      cases (hR₁.isTypeOfSort.unique hd h₁.isTypeOfSort).2
      cases h₂ with
      | prop _ _ hp => exact (hR₂.not_prop hd (levelRel_prop_iff.1 hp)).elim
      | univ _ h₂ =>
        have h₂ := levelRel_run_iff.1 h₂
        cases (hR₂.isTypeOfSort.unique hd h₂.isTypeOfSort).2
        exact RunUnivRel.struct_iff hd (levelRel_isPer_lt hd n) h₁ h₂ h H t a
  | prop n h =>
    obtain ⟨_, _, hp₁, hp₂, -⟩ := h
    exact ⟨fun _ => (HasRun.prop_iff hd hp₂ Q₂).1 h₂ H t a,
      fun _ => (HasRun.prop_iff hd hp₁ Q₁).1 h₁ H t a⟩

/-! ## Heads -/

/-- `(head_=)`: `w₁` and `w₂` have the same head at the sort `κ`: they are two sorts of the same
quality at equal levels, or two instances of a declared type at the same qualities and grades, at
which its declaration has the sort `κ` and records the same sorts, for the fields of all its
constructors, or for the arguments and the results of all its destructors.
RFC: `\mathsf{head}_=` -/
inductive Term.SameHead (sig : Signature) (κ : Universe 0) : Term 0 [] → Term 0 [] → Prop where
  /-- Two sorts of the same quality at equal levels. -/
  | sort {s : Quality} {l₁ l₂ : Level 0} (hl : l₁ ≈ l₂) :
      SameHead sig κ (.sort ⟨s, l₁⟩) (.sort ⟨s, l₂⟩)
  /-- Two instances of a data type. -/
  | data {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
      (h : sig.HasDataType D decl T) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hs₁ : Universe.ListEquiv [hI₁.sort] [κ]) (hs₂ : Universe.ListEquiv [hI₂.sort] [κ])
      (hκ : ∀ c ∈ T.constructors, Universe.ListEquiv (c.sortsAt hI₁.inst hI₁.levelSubst)
        (c.sortsAt hI₂.inst hI₂.levelSubst)) :
      SameHead sig κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)
  /-- Two instances of a codata type. -/
  | codata {decl : TypeDeclaration} {D : Name}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls₁ ls₂ : List (Level 0)} {ps : List Grade} {as₁ as₂ : InstanceArgs 0 [] decl.scope}
      (h : sig.HasCodataType D decl T) (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps)
      (hs₁ : Universe.ListEquiv [hI₁.sort] [κ]) (hs₂ : Universe.ListEquiv [hI₂.sort] [κ])
      (hκ : Universe.ListEquiv ((T.body hI₁.inst).substLevels hI₁.levelSubst).sorts
        ((T.body hI₂.inst).substLevels hI₂.levelSubst).sorts) :
      SameHead sig κ (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂)

/-- The declaration of an instance of `U_n` has the sort `U_l` at it, for each level `l` of
the value `n`. -/
theorem UnivRel.sort_equiv (hd : sig.Distinct) {n : Nat} {l : Level 0} (hl : l.closedValue = n)
    {decl : TypeDeclaration} {D : Name} (h : .typeDeclaration decl ∈ sig) (hD : D ∈ decl.names)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope}
    (hR : ∃ R, UnivRel sig ι n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R) :
    Universe.ListEquiv [hI.sort] [⟨.type, l⟩] := by
  obtain ⟨_, hR⟩ := hR
  obtain ⟨hq, hn⟩ := (Term.IsTypeOfSort.inst (as := as) h hD hI rfl).unique hd hR.isTypeOfSort
  generalize hI.sort = κ at hq hn
  obtain ⟨s, l'⟩ := κ
  cases hq
  exact .cons _ (Level.equal_closed_iff.2 (hn.trans hl.symm)) .nil

/-- Two structurally equal types of the universe `U_n` have the same head at each sort `U_l` whose
level has the value `n`.
RFC: `\mathsf{struct}.\mathsf{head}` -/
theorem levelRel_struct_head (hd : sig.Distinct) {n : Nat} {l : Level 0} (hl : l.closedValue = n)
    (h : (levelRel sig ι n).struct v₁ v₂) : Term.SameHead sig ⟨.type, l⟩ v₁ v₂ := by
  cases (levelRel_struct_iff.1 h).unfold with
  | sort hl' => exact .sort (Level.equal_closed_iff.2 hl')
  | data hT hI₁ hI₂ h₁ h₂ hκ =>
    have hD := hT.2.2 ▸ TypeDeclaration.name_mem_names hT.2.1
    exact .data hT hI₁ hI₂ (UnivRel.sort_equiv hd hl hT.1 hD hI₁ h₁)
      (UnivRel.sort_equiv hd hl hT.1 hD hI₂ h₂) hκ
  | codata hT hI₁ hI₂ h₁ h₂ hκ =>
    have hD := hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1
    exact .codata hT hI₁ hI₂ (UnivRel.sort_equiv hd hl hT.1 hD hI₁ h₁)
      (UnivRel.sort_equiv hd hl hT.1 hD hI₂ h₂) hκ

/-! ## Types That Are Not Equal

These statements read no equality of terms and no property of the declarations: they say what the
structural equality tells apart. -/

/-- Two sorts are structurally equal exactly when they have the same quality and levels of the same
value. -/
theorem hasStruct_sort_iff {κ₁ κ₂ : Universe 0} :
    HasStruct sig ι (.sort κ₁) (.sort κ₂) ↔
      κ₁.quality = κ₂.quality ∧ κ₁.level.closedValue = κ₂.level.closedValue := by
  constructor
  · rintro (⟨n, h⟩ | ⟨n, _, _, h, _⟩)
    · cases (levelRel_struct_iff.1 h).unfold with
      | sort hl _ => exact ⟨rfl, hl⟩
    · cases levelRel_prop_iff.1 h with
      | data _ _ hv | codata _ _ hv => cases hv
  · obtain ⟨s, l₁⟩ := κ₁
    obtain ⟨s', l₂⟩ := κ₂
    rintro ⟨rfl, hl⟩
    exact .univ _ (levelRel_struct_iff.2
      (StructRel.iff_unfold.2 ⟨.sort hl rfl, .sort hl.symm (hl ▸ rfl)⟩))

/-- Two structurally equal instances that are not propositions are of the same declared type, at the
same qualities and grades: two instances of two declared types are never equal, even when neither
has a constructor, nor are two instances at different grades.
Two propositions are equal as soon as they have the same truth, whatever their declarations. -/
theorem HasStruct.inst_inv {D₁ D₂ : Name} {Δ₁ Δ₂ : Scope} {qs₁ qs₂ : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps₁ ps₂ : List Grade} {as₁ : InstanceArgs 0 [] Δ₁}
    {as₂ : InstanceArgs 0 [] Δ₂} (hp : ¬ IsProp sig ι (.inst D₁ qs₁ ls₁ ps₁ as₁))
    (h : HasStruct sig ι (.inst D₁ qs₁ ls₁ ps₁ as₁) (.inst D₂ qs₂ ls₂ ps₂ as₂)) :
    D₁ = D₂ ∧ qs₁ = qs₂ ∧ ps₁ = ps₂ := by
  cases h with
  | univ n h =>
    cases (levelRel_struct_iff.1 h).unfold with
    | data | codata => exact ⟨rfl, rfl, rfl⟩
  | prop n h => obtain ⟨b, _, h, _⟩ := h; exact absurd ⟨n, b, h⟩ hp

/-- A sort and an instance are never structurally equal. -/
theorem not_hasStruct_sort_inst {κ : Universe 0} {D : Name} {Δ : Scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] Δ} :
    ¬ HasStruct sig ι (.sort κ) (.inst D qs ls ps as) := by
  rintro (⟨n, h⟩ | ⟨n, _, _, h, _⟩)
  · exact nomatch (levelRel_struct_iff.1 h).unfold
  · cases levelRel_prop_iff.1 h with
    | data _ _ hv | codata _ _ hv => cases hv

end Sic.Core
