module

public import Sic.Core.Syntax.Signature
public import Sic.Core.Typing
import Sic.Core.Typing.Extension
import Sic.Core.Typing.Presuppositions

/-!
# Well-Formed Signatures

This module proves properties of the well-formed signatures of annex 15 of RFC 36.
Each type declaration of a well-formed signature is well formed in the signature before it, so that
its parameters form a context of the signature, at each instance that its constraint admits.
A destructor of a block of propositions has a grade without use at run time, as a premise of the
rules `(d̄_κ|)` and `(d̄_κrec)` requires.

ADE have no type declarations: their types are built in.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

theorem WfSig.wfTypeDeclaration {decl : TypeDeclaration} :
    {sig : Signature} → WfSig sig → .typeDeclaration decl ∈ sig →
      ∃ sig', (.typeDeclaration decl :: sig') <:+ sig ∧ WfTypeDeclaration sig' decl
  | [], _, he => nomatch he
  | _ :: _, h, he => by
    rcases List.mem_cons.1 he with he | he
    · subst he
      exact ⟨_, List.suffix_refl _, h.typeDeclaration_inv.1⟩
    · obtain ⟨sig', hs, hdecl⟩ :=
        (Presuppositions.tail presuppositions h).wfTypeDeclaration he
      exact ⟨sig', hs.trans (List.suffix_cons _ _), hdecl⟩

theorem WfSig.of_suffix {sig' : Signature} :
    {sig : Signature} → WfSig sig → sig' <:+ sig → WfSig sig'
  | [], h, hs => List.eq_nil_of_suffix_nil hs ▸ h
  | _ :: _, h, hs => by
    rcases List.suffix_cons_iff.1 hs with rfl | hs
    · exact h
    · exact (Presuppositions.tail presuppositions h).of_suffix hs

theorem Signature.subset_of_cons_suffix {e : Entry} {sig' sig : Signature}
    (h : (e :: sig') <:+ sig) : sig' ⊆ sig :=
  fun _ he => h.subset (List.mem_cons_of_mem _ he)

theorem WfSig.wfCtx_params {sig : Signature} (h : WfSig sig) {decl : TypeDeclaration}
    (hd : .typeDeclaration decl ∈ sig) {I : Instance decl.sorts decl.grades}
    (hI : decl.constraint I) : WfCtx sig (decl.params I) := by
  obtain ⟨_, hs, hdecl⟩ := h.wfTypeDeclaration hd
  cases hdecl with
  | data _ _ hΔ _ _ _ =>
    exact stableUnderExtension.wfCtx (Signature.subset_of_cons_suffix hs) h (hΔ _ hI)
  | codata _ _ hΔ _ _ _ =>
    exact stableUnderExtension.wfCtx (Signature.subset_of_cons_suffix hs) h (hΔ _ hI)

theorem WfDestructors.mode_of_grade {sig : Signature} {decl : TypeDeclaration}
    {I : Instance decl.sorts decl.grades} {d : Name} {p : Grade} :
    {Γ : Scope} → {ns : List Name} → {ν : Nesting Nat Γ} →
      {as : InstanceArgs decl.levels Γ decl.scope} →
      {ctx : Context decl.levels Γ} → {ds : Destructors decl.levels Γ ns} →
      {κ : Universe decl.levels} → WfDestructors sig decl I @ν as ctx ds κ → ds.grade d = some p →
        κ.quality = .prop → p.mode ≠ .oneOne
  | _, _, _, _, _, _, _, .nil _, hg, _ => nomatch hg
  | _, d' :: _, _, _, _, _, _, .cons _ _ _ _ hκ hp hds, hg, hq => by
    simp only [Destructors.grade] at hg
    split at hg
    · cases hg
      exact hp (hκ.1 hq)
    · exact hds.mode_of_grade hg hq
  | _, d' :: _, _, _, _, _, _, .nested _ _ _ _ hκ hp hds, hg, hq => by
    simp only [Destructors.grade, Destructors.grade_rename] at hg
    split at hg
    · cases hg
      exact hp (hκ.1 hq)
    · exact hds.mode_of_grade hg hq
  | _, d' :: _, _, _, _, _, _, .recursive _ _ _ hp hds, hg, hq => by
    simp only [Destructors.grade, Destructors.grade_rename] at hg
    split at hg
    · cases hg
      exact hp hq
    · exact hds.mode_of_grade hg hq
  | _, d' :: _, _, _, _, _, _, .nestedBlock _ _ _ hκ _ _ _ hp hds, hg, hq => by
    simp only [Destructors.grade, Destructors.grade_rename] at hg
    split at hg
    · cases hg
      exact hp (hκ.1 hq)
    · exact hds.mode_of_grade hg hq

/-- A destructor that records its result in a sort of propositions has an erased grade, by the
premise of the formation of each destructor. -/
theorem WfDestructors.mode_of_resultSort {sig : Signature} {decl : TypeDeclaration}
    {I : Instance decl.sorts decl.grades} {d : Name} {p : Grade} {κ_B : Universe decl.levels} :
    {Γ : Scope} → {ns : List Name} → {ν : Nesting Nat Γ} →
      {as : InstanceArgs decl.levels Γ decl.scope} →
      {ctx : Context decl.levels Γ} → {ds : Destructors decl.levels Γ ns} →
      {κ : Universe decl.levels} → WfDestructors sig decl I @ν as ctx ds κ → ds.grade d = some p →
        ds.resultSort d = some κ_B → κ_B.quality = .prop → p.mode ≠ .oneOne
  | _, _, _, _, _, _, _, .nil _, hg, _, _ => nomatch hg
  | _, d' :: _, _, _, _, _, _, .cons _ _ _ _ _ hp hds, hg, hs, hq => by
    simp only [Destructors.grade] at hg
    simp only [Destructors.resultSort] at hs
    split at hg
    · next he =>
      cases hg
      simp only [he, ↓reduceIte] at hs
      cases hs
      exact hp hq
    · next he =>
      simp only [he, ↓reduceIte] at hs
      exact hds.mode_of_resultSort hg hs hq
  | _, d' :: _, _, _, _, _, _, .nested _ _ _ _ _ hp hds, hg, hs, hq => by
    simp only [Destructors.grade, Destructors.grade_rename] at hg
    simp only [Destructors.resultSort, Destructors.resultSort_rename] at hs
    split at hg
    · next he =>
      cases hg
      simp only [he, ↓reduceIte] at hs
      cases hs
      exact hp hq
    · next he =>
      simp only [he, ↓reduceIte] at hs
      exact hds.mode_of_resultSort hg hs hq
  | _, d' :: _, _, _, _, _, _, .recursive _ _ _ hp hds, hg, hs, hq => by
    simp only [Destructors.grade, Destructors.grade_rename] at hg
    simp only [Destructors.resultSort, Destructors.resultSort_rename] at hs
    split at hg
    · next he =>
      cases hg
      simp only [he, ↓reduceIte] at hs
      cases hs
      exact hp hq
    · next he =>
      simp only [he, ↓reduceIte] at hs
      exact hds.mode_of_resultSort hg hs hq
  | _, d' :: _, _, _, _, _, _, .nestedBlock _ _ _ _ _ _ _ hp hds, hg, hs, hq => by
    simp only [Destructors.grade, Destructors.grade_rename] at hg
    simp only [Destructors.resultSort, Destructors.resultSort_rename] at hs
    split at hg
    · next he =>
      cases hg
      simp only [he, ↓reduceIte] at hs
      cases hs
      exact hp hq
    · next he =>
      simp only [he, ↓reduceIte] at hs
      exact hds.mode_of_resultSort hg hs hq

/-- A destructor of a codata type of a well-formed signature that records its result in a sort of
propositions has an erased grade. -/
theorem WfSig.destructor_sort_mode {sig : Signature} (h : WfSig sig) {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) {I : Instance decl.sorts decl.grades}
    (hI : decl.constraint I) {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps} {B : Term decl.levels (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grade ps.length} (hpos : (T.body I).Pos d p q ς Ξ Θ B ψ) :
    hpos.sort.quality = .prop → p.mode ≠ .oneOne := by
  obtain ⟨_, _, hdecl⟩ := h.wfTypeDeclaration hT.1
  cases hdecl with
  | data hb _ _ _ _ _ _ => exact absurd hT.2.1 (by simp [TypeDeclaration.codataTypes, hb])
  | codata hb _ _ hds _ _ _ =>
    exact (hds I hI T hT.2.1).mode_of_resultSort
      (hpos.grade (h.distinct.destructors_nodup hT))
      (hpos.resultSort (h.distinct.destructors_nodup hT))

theorem WfSig.destructor_mode {sig : Signature} (h : WfSig sig) {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) {I : Instance decl.sorts decl.grades}
    (hI : decl.constraint I) {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps} {B : Term decl.levels (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grade ps.length} (hpos : (T.body I).Pos d p q ς Ξ Θ B ψ) :
    (decl.sort I).quality = .prop → p.mode ≠ .oneOne := by
  obtain ⟨_, _, hdecl⟩ := h.wfTypeDeclaration hT.1
  cases hdecl with
  | data hb _ _ _ _ _ _ => exact absurd hT.2.1 (by simp [TypeDeclaration.codataTypes, hb])
  | codata hb _ _ hds _ _ _ =>
    exact (hds I hI T hT.2.1).mode_of_grade
      (hpos.grade (h.distinct.destructors_nodup hT))

theorem WfSig.destructor_erased {sig : Signature} (h : WfSig sig) {D : Name}
    {decl : TypeDeclaration} {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hT : sig.HasCodataType D decl T) {I : Instance decl.sorts decl.grades}
    (hI : decl.constraint I) {d : Name} {p q ς : Grade} {ps : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps} {B : Term decl.levels (Ξ.extend ps.length)}
    {ψ : ResultOwnership Grade ps.length} (hpos : (T.body I).Pos d p q ς Ξ Θ B ψ)
    (hκ : (decl.sort I).quality = .prop) : p ∈ Mode.oneOne.erased :=
  Mode.oneOne_erased_of_mode_ne (h.destructor_mode hT hI hpos hκ)

/-- The quality `s` is `type` at a grade `p` that run time uses, when the quality `prop` asks of `p`
a mode other than `1₁`, as the rules of the fields and of the destructors do. -/
theorem Quality.eq_type_of_not_erased {s : Quality} {p : Grade}
    (hp : s = .prop → p.mode ≠ .oneOne) (hu : p ∉ Mode.oneOne.erased) : s = .type := by
  cases s with
  | type => rfl
  | prop => exact absurd (Mode.oneOne_erased_of_mode_ne (hp rfl)) hu

theorem WfSig.erasesPropDestructors {sig : Signature} (h : WfSig sig) :
    sig.ErasesPropDestructors :=
  fun {_ _ _} hT {_ _} _ hI hκ {_ _ _ _ _ _ _ _ _} hpos => h.destructor_erased hT hI hpos hκ

end Sic.Core
