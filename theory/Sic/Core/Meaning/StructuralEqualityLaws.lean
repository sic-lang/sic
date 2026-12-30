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
Two types of a universe that it relates have the same head, which `Sic/Core/Reduction.lean` defines,
and two sorts are equal only at the same quality and the same value of their levels.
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

/-- A structurally equal type is a type of a sort. -/
theorem HasStruct.left : HasStruct sig ι v₁ v₂ → ∃ R, HasEq sig ι v₁ R
  | .univ n h =>
    have ⟨R, hR⟩ := (levelRel_struct_iff.1 h).left
    ⟨R, .univ n (levelRel_univ_iff.2 hR)⟩
  | .prop n ⟨b, _, h, _⟩ => ⟨fun _ _ => b, .prop n b h fun _ _ => .rfl⟩

/-- A type structurally equal to a proposition is a proposition. -/
theorem HasStruct.isProp (hd : sig.Distinct) :
    HasStruct sig ι v₁ v₂ → IsProp sig ι v₁ → IsProp sig ι v₂
  | .univ _ h, ⟨_, _, hp⟩ =>
    have ⟨_, hR⟩ := (levelRel_struct_iff.1 h).left
    (UnivRel.not_prop hd hR (levelRel_prop_iff.1 hp)).elim
  | .prop n ⟨_, b, _, h, _⟩, _ => ⟨n, b, h⟩

/-- The graph of the terms of `U_n` gives two structurally equal types of it one equality. -/
theorem levelRel_struct_univ (hd : sig.Distinct) {n : Nat} (h : (levelRel sig ι n).struct v₁ v₂) :
    ∃ R, (levelRel sig ι n).univ v₁ R ∧ (levelRel sig ι n).univ v₂ R := by
  obtain ⟨R₁, h₁⟩ := (levelRel_struct_iff.1 h).left
  obtain ⟨R₂, h₂⟩ := (levelRel_struct_iff.1 h).symm.left
  have hR : R₁ = R₂ := funext fun t => funext fun u =>
    propext (UnivRel.struct_iff hd (levelRel_isPer_lt hd n) h₁ h₂ h t u)
  subst hR
  exact ⟨R₁, levelRel_univ_iff.2 h₁, levelRel_univ_iff.2 h₂⟩

theorem HasStruct.exists_hasEq (hd : sig.Distinct) :
    HasStruct sig ι v₁ v₂ → ∃ R, HasEq sig ι v₁ R ∧ HasEq sig ι v₂ R
  | .univ n h => have ⟨R, h₁, h₂⟩ := levelRel_struct_univ hd h; ⟨R, .univ n h₁, .univ n h₂⟩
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

/-- The relations of run time of two structurally equal types relate alike two terms that are the
same or equal in the first type, when both types have one. -/
theorem HasStruct.run_iff (hd : sig.Distinct) {P : Program} {Q₁ Q₂ : RunRel}
    (h : HasStruct sig ι v₁ v₂) (h₁ : HasRun sig ι P v₁ Q₁) (h₂ : HasRun sig ι P v₂ Q₂)
    {t u : Term 0 []} (htu : t = u ∨ ∃ R, HasEq sig ι v₁ R ∧ R t u) (H : Heap) (a : Nat) :
    Q₁ H t a ↔ Q₂ H u a := by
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
        refine RunUnivRel.struct_iff hd (levelRel_isPer_lt hd n) h₁ h₂ h H a
          (htu.imp_right fun ⟨R, hR, htu⟩ => ⟨R, ?_, htu⟩)
        cases hR with
        | univ _ hR => cases hR₁.level hd (levelRel_univ_iff.1 hR); exact hR
        | prop _ _ hp => exact (hR₁.not_prop hd (levelRel_prop_iff.1 hp)).elim
  | prop n h =>
    obtain ⟨_, _, hp₁, hp₂, -⟩ := h
    exact ⟨fun _ => (HasRun.prop_iff hd hp₂ Q₂).1 h₂ H u a,
      fun _ => (HasRun.prop_iff hd hp₁ Q₁).1 h₁ H t a⟩

/-- The relations of run time of two structurally equal types are the same when both types have one.
The structural equality does not ensure that one of them has a relation when the other has one: it
compares what follows an entry at the equal terms of this entry only, so that it says nothing of the
types after an entry whose type has no term.
RFC: `\mathsf{struct}.\circledR` -/
theorem HasStruct.run (hd : sig.Distinct) {P : Program} {Q₁ Q₂ : RunRel}
    (h : HasStruct sig ι v₁ v₂) (h₁ : HasRun sig ι P v₁ Q₁) (h₂ : HasRun sig ι P v₂ Q₂) :
    Q₁ = Q₂ :=
  funext fun H => funext fun _ => funext fun a => propext (h.run_iff hd h₁ h₂ (.inl rfl) H a)

/-! ## Heads -/

/-- The declaration of an instance of `U_n` has the sort `U_l` at it, for each level `l` of
the value `n`. -/
theorem UnivRel.sort_equiv (hd : sig.Distinct) {n : Nat} {l : Level 0} (hl : l.closedValue = n)
    {decl : TypeDeclaration} {D : Name} (h : .typeDeclaration decl ∈ sig) (hD : D ∈ decl.names)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {as : InstanceArgs 0 [] decl.scope}
    (hR : ∃ R, UnivRel sig ι n (fun m _ => levelRel sig ι m) (.inst D qs ls ps as) R) :
    Universe.LevelEquiv hI.sort ⟨.type, l⟩ := by
  obtain ⟨_, hR⟩ := hR
  obtain ⟨hq, hn⟩ := (Term.IsTypeOfSort.inst (as := as) h hD hI rfl).unique hd hR.isTypeOfSort
  exact ⟨hq, Level.equal_closed_iff.2 (hn.trans hl.symm)⟩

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
