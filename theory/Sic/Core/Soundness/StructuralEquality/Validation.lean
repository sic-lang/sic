module

public import Sic.Core.Meaning
import Sic.Core.Meaning.StructuralEqualityLaws
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.StructuralEquality

/-!
# Validation of the Equality of the Types

This module states what a reader expects of the equality of the closed types of annex 21 of RFC 36,
which reads the structural equality, on the judgments themselves.

It tells apart the sorts of different qualities or levels, a sort and an instance of a declared
type, and the instances that are not of the same declared type at the same qualities and grades,
unless they are propositions, which are equal as soon as they have the same truth.
Two instances of two declared types without constructor that are not propositions are thus told
apart, though neither has a term, and so are two instances of one type at two different grades.
It also tells apart a type that has a term and one that has none: in
`codata T (B) = { tail : T B | head : B }`, whose `tail` comes first, it is what separates
`T Unit` from `T Empty`.

It relates the instances of a declared type at equal arguments, whether the type is recursive, a
codata type, or nested in itself.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation}

/-! ## Types That Are Not Equal -/

/-- Two sorts are equal types exactly when they have the same quality and levels of the same
value. -/
theorem validEqType₀_sort_iff (hd : sig.Distinct) {κ₁ κ₂ : Universe 0} :
    ValidEqType₀ sig ι (.sort κ₁) (.sort κ₂) ↔
      κ₁.quality = κ₂.quality ∧ κ₁.level.closedValue = κ₂.level.closedValue := by
  refine ⟨fun ⟨_, _, _, h₁, h₂, h⟩ => ?_, fun h =>
    ⟨hd, _, _, (Whnf.sort _).computes, (Whnf.sort _).computes, hasStruct_sort_iff.2 h⟩⟩
  cases h₁.det hd (Whnf.sort _).computes
  cases h₂.det hd (Whnf.sort _).computes
  exact hasStruct_sort_iff.1 h

/-- A sort and an instance of a declared type are never equal types. -/
theorem not_validEqType₀_sort_inst {κ : Universe 0} {D : Name} {Δ : Scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 [] Δ} :
    ¬ ValidEqType₀ sig ι (.sort κ) (.inst D qs ls ps as) := by
  rintro ⟨hd, _, _, h₁, h₂, h⟩
  cases h₁.det hd (Whnf.sort _).computes
  cases h₂.det hd (Whnf.inst _ _ _ _ _).computes
  exact not_hasStruct_sort_inst h

/-- Two instances that are equal types and not propositions are of the same declared type, at the
same qualities and grades: two such instances of two declared types are never equal, even when
neither has a constructor, nor are two such instances at different grades.
Two propositions are equal as soon as they have the same truth, whatever their declarations. -/
theorem ValidEqType₀.inst_inv {D₁ D₂ : Name} {Δ₁ Δ₂ : Scope} {qs₁ qs₂ : List Quality}
    {ls₁ ls₂ : List (Level 0)} {ps₁ ps₂ : List Grade} {as₁ : InstanceArgs 0 [] Δ₁}
    {as₂ : InstanceArgs 0 [] Δ₂} (hp : ¬ ComputesToProp sig ι (.inst D₁ qs₁ ls₁ ps₁ as₁))
    (h : ValidEqType₀ sig ι (.inst D₁ qs₁ ls₁ ps₁ as₁) (.inst D₂ qs₂ ls₂ ps₂ as₂)) :
    D₁ = D₂ ∧ qs₁ = qs₂ ∧ ps₁ = ps₂ := by
  obtain ⟨hd, _, _, h₁, h₂, h⟩ := h
  cases h₁.det hd (Whnf.inst _ _ _ _ _).computes
  cases h₂.det hd (Whnf.inst _ _ _ _ _).computes
  exact h.inst_inv fun hv => hp ⟨_, h₁, hv⟩

/-- Two instances that are equal types of a universe are of the same declared type, at the same
qualities and grades. -/
theorem ValidEqTerm₀.inst_inv {l : Level 0} {D₁ D₂ : Name} {Δ₁ Δ₂ : Scope}
    {qs₁ qs₂ : List Quality} {ls₁ ls₂ : List (Level 0)} {ps₁ ps₂ : List Grade}
    {as₁ : InstanceArgs 0 [] Δ₁} {as₂ : InstanceArgs 0 [] Δ₂}
    (h : ValidEqTerm₀ sig ι (.inst D₁ qs₁ ls₁ ps₁ as₁) (.inst D₂ qs₂ ls₂ ps₂ as₂)
      (.sort ⟨.type, l⟩)) : D₁ = D₂ ∧ qs₁ = qs₂ ∧ ps₁ = ps₂ := by
  have hd := h.1.1
  obtain ⟨w, hw, hs⟩ := h.isTypeOfSort_exact
  cases hw.det hd (Whnf.inst _ _ _ _ _).computes
  refine h.univType.inst_inv fun ⟨_, hv, _, _, hp⟩ => ?_
  cases hv.det hd (Whnf.inst _ _ _ _ _).computes
  exact nomatch (hs.unique hd (levelRel_prop_iff.1 hp).isTypeOfSort).1

/-- Of two equal types, the one has a term when the other has one. -/
theorem ValidEqType₀.inhabited_iff {A B : Term 0 []} (h : ValidEqType₀ sig ι A B) :
    (∃ t, ValidTerm₀ sig ι t A) ↔ ∃ t, ValidTerm₀ sig ι t B :=
  ⟨fun ⟨t, ht⟩ => ⟨t, ht.conv h⟩, fun ⟨t, ht⟩ => ⟨t, ht.conv h.symm⟩⟩

/-! ## Types That Are Equal -/

/-- Two instances of a type of a meaningful block at equal arguments of its parameters are equal
types, whether it is a data type or a codata type, recursive or nested in itself. -/
theorem ValidEqType₀.inst (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hD : D ∈ decl.names) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params as₁.toSubst as₂.toSubst) :
    ValidEqType₀ sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) :=
  ⟨hd, _, _, (Whnf.inst _ _ _ _ _).computes, (Whnf.inst _ _ _ _ _).computes,
    hv.hasStruct hd hdecl hI hadm hD has⟩

end Sic.Core
