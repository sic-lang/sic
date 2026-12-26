module

public import Sic.Core.Meaning
public import Sic.Core.Nesting.Relation
public import Sic.Core.Projections
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Levels
import Sic.Core.Meaning.StructuralEquality.RunTime
import Sic.Core.Meaning.Uniqueness.Per
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.Nesting.Common.Types
import Sic.Core.Soundness.Packing
import Sic.Core.Soundness.Projections
import Sic.Core.Soundness.StructuralEquality
import Sic.Core.Soundness.Substitution
import Sic.Core.Soundness.Transport

/-!
# Entries of Two Equal Instances

This module proves that two equal instances of a declared type of a universe have equal telescopes
of fields and of arguments of destructors, and equal results, at the sorts that the declaration
records for them.

The projections of the structural equality of the two instances give the structural equality of the
types of the entries, and not the relation of run time that two equal terms of a universe have in
common.
The meaning of the declaration at each instance makes each of these types a type of its sort, which
has a relation of run time in each program, and two structurally equal types have the same one, by
`(struct.ⓡ)`.

The casts of the terms of a telescope are equal to them whatever the types and the proofs that they
carry, so that the entries over the casts are those over the terms.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {ι : Interpretation}

/-- A type of a universe computes to a type that this universe gives a relation of run time in each
program. -/
theorem ValidEqTerm₀.run_exists {l : Level 0} {A B v : Term 0 []}
    (h : ValidEqTerm₀ sig ι A B (.sort ⟨.type, l⟩)) (hv : Computesι sig ι A v) (P : Program) :
    ∃ Q, (levelRel sig ι l.closedValue).run P v Q := by
  obtain ⟨w₁, _, R, hw₁, -, hR, hvw⟩ := h.2.sort_inv
  cases Computesι.det h.1.1 hv hw₁
  cases hR with
  | prop _ _ hp => exact absurd ⟨_, _, hp⟩ not_isProp_sort
  | univ k hk =>
    cases levelRel_univ_iff.1 hk with
    | data _ _ hv => cases hv
    | codata _ _ hv => cases hv
    | univ hl _ =>
      subst hl
      obtain ⟨Q, hQ, -⟩ := hvw.2 P
      exact ⟨Q, hQ⟩

/-- Two types that compute to structurally equal types of a sort are equal in it when each one is a
type of a sort: the structural equality of two types of a universe gives them the same relation of
run time, by `(struct.ⓡ)`. -/
theorem EqTypeClauseAt.validEqTerm (hd : sig.Distinct) {κ κ₁ κ₂ : Universe 0} {A B : Term 0 []}
    (h : EqTypeClauseAt sig ι κ A B) (hA : ValidTerm₀ sig ι A (.sort κ₁))
    (hB : ValidTerm₀ sig ι B (.sort κ₂)) : ValidEqTerm₀ sig ι A B (.sort κ) := by
  obtain ⟨v, w, hv, hw, h₁, h₂, hs⟩ := h
  refine .of_hasStruct hd hv hw hs h₁ h₂ fun hκ P => ?_
  have side : ∀ {κ' : Universe 0} {X x : Term 0 []}, ValidTerm₀ sig ι X (.sort κ') →
      Computesι sig ι X x → x.IsTypeOfSort sig κ.quality κ.level.closedValue →
      ∃ Q, (levelRel sig ι κ.level.closedValue).run P x Q := fun {κ' _ _} hX hx hk => by
    obtain ⟨_, hx', hk'⟩ := hX.isTypeOfSort_exact
    cases Computesι.det hd hx hx'
    obtain ⟨hq, hl⟩ := hk.unique hd hk'
    obtain ⟨q, l'⟩ := κ'
    cases hq.symm.trans hκ
    exact hl ▸ hX.run_exists hx P
  obtain ⟨Q₁, hQ₁⟩ := side hA hv h₁
  obtain ⟨Q₂, hQ₂⟩ := side hB hw h₂
  cases hs with
  | prop n h =>
    obtain ⟨_, _, hP, -⟩ := h
    exact nomatch hκ.symm.trans (h₁.unique hd (levelRel_prop_iff.1 hP).isTypeOfSort).1
  | univ n h =>
    obtain ⟨_, hU⟩ := (levelRel_struct_iff.1 h).left
    cases (h₁.unique hd hU.isTypeOfSort).2
    have e : Q₁ = Q₂ := Math.Rel₃.ext_of_iff (RunUnivRel.struct_iff hd (levelRel_isPer_lt hd _)
      (levelRel_run_iff.1 hQ₁) (levelRel_run_iff.1 hQ₂) h)
    exact ⟨Q₁, hQ₁, e ▸ hQ₂⟩

/-! ## Telescopes -/

/-- The types of an entry of two telescopes equal at given sorts are equal at the sort of this
entry, at equal terms of the entries before it. -/
theorem ValidEqTelescopeSorts₀.entry {l : Level 0} :
    {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} → {κs : List (Universe 0)} →
      ValidEqTelescopeSorts₀ sig ι l Θ₁ Θ₂ κs → {i : Nat} → {κ : Universe 0} →
      {A₁ A₂ : Term 0 (Scope.extend [] (ps.take i).length)} →
      κs[i]? = some κ → Θ₁.entry i = some A₁ → Θ₂.entry i = some A₂ →
      {bs₁ bs₂ : Args 0 [] (ps.take i)} →
      EqSubst sig ι (Context.empty.append (Θ₁.before i)) bs₁.toSubst bs₂.toSubst →
      ValidEqTerm₀ sig ι (A₁.instantiate bs₁) (A₂.instantiate bs₂) (.sort κ)
  | [], .nil, .nil, _, _, _, _, _, _, _, h, _, _, _, _ => nomatch h
  | _ :: _, .cons .., .cons .., [], h, _, _, _, _, _, _, _, _, _, _ => h.elim
  | _ :: _, .cons .., .cons .., _ :: _, h, 0, _, _, _, hκ, h₁, h₂, .nil, .nil, _ => by
    cases hκ
    cases h₁
    cases h₂
    exact h.2.1
  | _ :: _, .cons _ _ _ Θ₁, .cons _ _ _ Θ₂, _ :: _, h, i + 1, _, _, _, hκ, h₁, h₂, .cons t ts,
      .cons u us, hbs => by
    obtain ⟨ht, hts⟩ := EqSubst.args_cons_iff.1 hbs
    refine (h.2.2.2 t u ht).entry (i := i) hκ ?_ ?_ (bs₁ := ts) (bs₂ := us) ?_
    · rw [Telescope.entry_subst₀, show Θ₁.entry i = _ from h₁]; rfl
    · rw [Telescope.entry_subst₀, show Θ₂.entry i = _ from h₂]; rfl
    · rw [Telescope.before_subst₀]; exact hts

/-- The entries before a position of two telescopes equal at given sorts are equal at their
sorts. -/
theorem ValidEqTelescopeSorts₀.before {l : Level 0} :
    {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} → {κs : List (Universe 0)} →
      sig.Distinct → ValidEqTelescopeSorts₀ sig ι l Θ₁ Θ₂ κs → (i : Nat) →
      ValidEqTelescopeSorts₀ sig ι l (Θ₁.before i) (Θ₂.before i) (κs.take i)
  | [], .nil, .nil, [], _, h, 0 | [], .nil, .nil, [], _, h, _ + 1 => h
  | [], .nil, .nil, _ :: _, _, h, _ => h.elim
  | _ :: _, .cons .., .cons .., _, hd, _, 0 => hd
  | _ :: _, .cons .., .cons .., [], _, h, _ + 1 => h.elim
  | _ :: _, .cons _ _ _ Θ₁, .cons _ _ _ Θ₂, _ :: _, hd, h, i + 1 => by
    refine ⟨h.1, h.2.1, h.2.2.1, fun v₁ v₂ hv => ?_⟩
    have ih := (h.2.2.2 v₁ v₂ hv).before hd i
    rw [Telescope.before_subst₀, Telescope.before_subst₀] at ih
    exact ih

/-- Two telescopes, each meaningful at given sorts, are equal at the sorts `κ̄` when the types of
each of their entries are structurally equal at its sort of `κ̄`, at equal terms of the entries
before it. -/
theorem ValidEqTelescopeSorts₀.of_entries (hd : sig.Distinct) {l l₂ : Level 0} :
    {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} → {κs κs₁ κs₂ : List (Universe 0)} →
      κs.length = κs₁.length → ValidEqTelescopeSorts₀ sig ι l Θ₁ Θ₁ κs₁ →
      ValidEqTelescopeSorts₀ sig ι l₂ Θ₂ Θ₂ κs₂ →
      (∀ {i : Nat} {κ : Universe 0} {A₁ A₂ : Term 0 (Scope.extend [] (ps.take i).length)},
        κs[i]? = some κ → Θ₁.entry i = some A₁ → Θ₂.entry i = some A₂ →
        ∀ {bs₁ bs₂ : Args 0 [] (ps.take i)},
          EqSubst sig ι (Context.empty.append (Θ₁.before i)) bs₁.toSubst bs₂.toSubst →
          EqTypeClauseAt sig ι κ (A₁.instantiate bs₁) (A₂.instantiate bs₂)) →
      ValidEqTelescopeSorts₀ sig ι l Θ₁ Θ₂ κs
  | [], .nil, .nil, [], _, _, _, _, _, _ => hd
  | [], .nil, .nil, _ :: _, [], _, hl, _, _, _ => nomatch hl
  | [], .nil, .nil, _ :: _, _ :: _, _, _, h, _, _ => h.elim
  | _ :: _, .cons .., .cons .., _, [], _, _, h, _, _ => h.elim
  | _ :: _, .cons .., .cons .., [], _ :: _, _, hl, _, _, _ => nomatch hl
  | _ :: _, .cons .., .cons .., _ :: _, _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, .cons _ _ A₁ Θ₁, .cons _ _ A₂ Θ₂, κ :: κs, κ₁ :: κs₁, κ₂ :: κs₂, hl, h₁, h₂, H => by
    obtain ⟨hκ₁, hA₁, hu, hΘ₁⟩ := h₁
    obtain ⟨-, hA₂, -, hΘ₂⟩ := h₂
    have hS : EqTypeClauseAt sig ι κ A₁ A₂ :=
      H (i := 0) rfl rfl rfl (bs₁ := .nil) (bs₂ := .nil) ((EqSubst.empty_iff _ _).2 trivial)
    have hA := hS.validEqTerm hd hA₁ hA₂
    obtain ⟨hq, hv⟩ : κ₁.quality = κ.quality ∧ κ₁.level.closedValue = κ.level.closedValue := by
      obtain ⟨_, hx, hk⟩ := hA₁.isTypeOfSort_exact
      obtain ⟨_, hy, hk'⟩ := hA.isTypeOfSort_exact
      cases Computesι.det hd hx hy
      exact hk.unique hd hk'
    refine ⟨⟨fun h => (nomatch h), fun ρ => ?_⟩, hA, fun h => hq.symm.trans (hu h),
      fun v₁ v₂ hv => ?_⟩
    · have := hκ₁.2 ρ
      exact (Level.equal_closed_iff.2 hv ρ) ▸ this
    refine .of_entries hd (Nat.succ.inj hl) (hΘ₁ v₁ v₁ hv.left)
      (hΘ₂ v₂ v₂ (hv.right.conv hA.ofSort)) fun {i κ B₁ B₂} hκ hB₁ hB₂ bs₁ bs₂ hbs => ?_
    rw [Telescope.entry_subst₀] at hB₁ hB₂
    obtain ⟨C₁, hC₁, rfl⟩ := Option.map_eq_some_iff.1 hB₁
    obtain ⟨C₂, hC₂, rfl⟩ := Option.map_eq_some_iff.1 hB₂
    rw [Telescope.before_subst₀] at hbs
    exact H (i := i + 1) hκ hC₁ hC₂ (bs₁ := .cons v₁ bs₁) (bs₂ := .cons v₂ bs₂)
      (EqSubst.args_cons_iff.2 ⟨hv, hbs⟩)

/-- The fields of a meaningful constructor of a block in a universe are equal telescopes at the
sorts that it records, once the instances of the block at their positions are equal types. -/
theorem ValidEqFields₀.telescopeSorts (hd : sig.Distinct) {κ : Universe 0}
    (hκ : κ.quality = .type) {names : List Name} {E P : IndexRel (Term 0 [])}
    (hP : ∀ D ∈ names, ∀ B₁ B₂, P D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ)) :
    {ps : List Parameter} → {rs : Nat → Nest Name} → {Θ₁ Θ₂ : Telescope 0 [] ps} →
      {κs : List (Universe 0)} → (∀ i, Nest.All (· ∈ names) (rs i)) →
      ValidEqFields₀ sig ι κ E P rs Θ₁ Θ₂ κs → ValidEqTelescopeSorts₀ sig ι κ.level Θ₁ Θ₂ κs
  | [], _, .nil, .nil, [], _, h => h
  | [], _, .nil, .nil, _ :: _, _, h => h.elim
  | _ :: _, _, .cons .., .cons .., [], _, h => h.elim
  | _ :: _, rs, .cons _ _ A₁ Θ₁, .cons _ _ A₂ Θ₂, κ₁ :: κs, hrs, h => by
    have hrs₀ := hrs 0
    have hrs' : ∀ i, Nest.All (· ∈ names) (rs (i + 1)) := fun i => hrs (i + 1)
    have hle : ∀ {κ' : Universe 0}, κ' ≼ κ → κ' ≼ ⟨.type, κ.level⟩ := fun h => ⟨nofun, h.2⟩
    rw [ValidEqFields₀] at h
    split at h
    · obtain ⟨hκ₁, hA, hu, hΘ⟩ := h
      exact ⟨hle hκ₁, hA, hu, fun v₁ v₂ hv => (hΘ v₁ v₂ hv).telescopeSorts hd hκ hP hrs'⟩
    · rename_i hr
      obtain ⟨rfl, hA, hΘ⟩ := h
      rw [hr] at hrs₀
      cases hrs₀ with | direct hD =>
      exact ⟨hle (Universe.preorder.refl _), hP _ hD _ _ hA, fun _ => hκ, fun v₁ v₂ _ =>
        (hΘ v₁ v₂).telescopeSorts hd hκ hP hrs'⟩
    · rename_i hr
      obtain ⟨hκ₁, -, -, hA, hu, hΘ⟩ := h
      rw [hr] at hrs₀
      exact ⟨hle hκ₁, hA.validEqTerm hd hrs₀ hP, hu, fun v₁ v₂ _ =>
        (hΘ v₁ v₂).telescopeSorts hd hκ hP hrs'⟩

/-! ## Arguments of a Telescope -/

theorem EqSubst.args_left {l : Level 0} :
    {ps : List Parameter} → {Θ Θ' : Telescope 0 [] ps} → {κs : List (Universe 0)} →
      ValidEqTelescopeSorts₀ sig ι l Θ Θ' κs → {ts us : Args 0 [] ps} →
      EqSubst sig ι (Context.empty.append Θ) ts.toSubst us.toSubst →
      EqSubst sig ι (Context.empty.append Θ) ts.toSubst ts.toSubst
  | [], .nil, .nil, _, _, .nil, .nil, h => h
  | _ :: _, .cons .., .cons .., [], h, _, _, _ => h.elim
  | _ :: _, .cons .., .cons .., _ :: _, hΘ, .cons t _, .cons _ _, h =>
    have ⟨ht, hts⟩ := EqSubst.args_cons_iff.1 h
    EqSubst.args_cons_iff.2 ⟨ht.left, EqSubst.args_left (hΘ.2.2.2 t t ht.left) hts⟩

theorem EqSubst.args_symm {l : Level 0} :
    {ps : List Parameter} → {Θ : Telescope 0 [] ps} → {κs : List (Universe 0)} →
      ValidEqTelescopeSorts₀ sig ι l Θ Θ κs → {ts us : Args 0 [] ps} →
      EqSubst sig ι (Context.empty.append Θ) ts.toSubst us.toSubst →
      EqSubst sig ι (Context.empty.append Θ) us.toSubst ts.toSubst
  | [], .nil, _, _, .nil, .nil, h => h
  | _ :: _, .cons .., [], h, _, _, _ => h.elim
  | _ :: _, .cons .., _ :: _, hΘ, .cons t _, .cons u _, h =>
    have ⟨ht, hts⟩ := EqSubst.args_cons_iff.1 h
    EqSubst.args_cons_iff.2 ⟨ht.symm, (EqSubst.args_symm (hΘ.2.2.2 t t ht.left)
      hts).of_validEqTelescope (hΘ.2.2.2 t u ht).validEqTelescope⟩

/-! ## Casts -/

/-- The casts of the terms of a telescope meaningful at the sorts of the casts are equal to them,
whatever the types and the proofs that the casts carry. -/
theorem EqSubst.cast_right {l : Level 0} :
    {ps : List Parameter} → {Θ Θ' : Telescope 0 [] ps} → {κs : List (Universe 0)} →
      ValidEqTelescopeSorts₀ sig ι l Θ Θ' κs → {e : Terms 0 [] → Term 0 []} →
      {Θ₁ Θ₂ : Telescope 0 [] ps} → {ts us : Args 0 [] ps} →
      EqSubst sig ι (Context.empty.append Θ) ts.toSubst us.toSubst →
      EqSubst sig ι (Context.empty.append Θ) ts.toSubst (us.cast e Θ₁ Θ₂ κs).toSubst
  | [], .nil, .nil, _, _, _, .nil, .nil, .nil, .nil, h => h
  | _ :: _, .cons .., .cons .., [], h, _, .cons .., .cons .., .cons .., .cons .., _ => h.elim
  | _ :: _, .cons .., .cons .., _ :: _, hΘ, _, .cons .., .cons .., .cons t _, .cons _ _, h => by
    obtain ⟨ht, hts⟩ := EqSubst.args_cons_iff.1 h
    obtain ⟨-, hA, -, hΘ⟩ := hΘ
    exact EqSubst.args_cons_iff.2 ⟨(ht.symm.cast_left (hA.trans hA.symm) _ _ _).symm,
      EqSubst.cast_right (hΘ t t ht.left) hts⟩

/-! ## Entries of Two Equal Instances -/

section

variable {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls₁ ls₂ : List (Level 0)}
  {ps : List Grade} {l : Level 0}

/-- The fields of a constructor of a meaningful block in a universe are meaningful at the sorts that
it records. -/
theorem ValidTypeDeclaration.fieldsAt (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    (hv : ValidTypeDeclaration sig ι decl)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {ls : List (Level 0)} (hI : decl.AsMany qs ls ps) (hadm : decl.constraint hI.inst)
    (hκ : hI.sort.quality = .type) {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι hI.params as₁.toSubst as₂.toSubst) :
    ValidEqTelescopeSorts₀ sig ι hI.sort.level (c.fieldsAt hI.inst hI.levelSubst as₁)
      (c.fieldsAt hI.inst hI.levelSubst as₂) (c.sortsAt hI.inst hI.levelSubst) := by
  have hΘ := hv.fieldsAtClosedLevels hI hadm has T h.2.1 c hc
  refine ((hΘ.telescopeSorts hd ?_ ?_ (Telescope.nestAt_all decl.names _))).levelEquiv
    (Level.equal_closed_iff.2 (decl.sort_atLevels_closedValue hI))
    (c.fields_atLevels_subst hI as₁) (c.fields_atLevels_subst hI as₂)
    (Universe.ListEquiv.map_subst (fun _ => Level.ofNat_closedValue _) _)
  · exact hκ
  · exact fun D hD B₁ B₂ hP => hv.instanceRel_sort hd h.1 hI hadm D hD B₁ B₂ hP.1

/-- The fields of a constructor at two equal instances of a data type in a universe are equal
telescopes at the sorts that it records at the first. -/
theorem ValidEqTerm₀.fields (hd : sig.Distinct)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    (hv : ValidTypeDeclaration sig ι decl)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    (hI₁ : decl.AsMany qs ls₁ ps) (hI₂ : decl.AsMany qs ls₂ ps) (hadm : decl.constraint hI₁.inst)
    (hκ : hI₁.sort.quality = .type) {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has₁ : EqSubst sig ι hI₁.params as₁.toSubst as₁.toSubst)
    (has₂ : EqSubst sig ι hI₂.params as₂.toSubst as₂.toSubst)
    (hT : ValidEqTerm₀ sig ι (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) (.sort ⟨.type, l⟩)) :
    ValidEqTelescopeSorts₀ sig ι hI₁.sort.level (c.fieldsAt hI₁.inst hI₁.levelSubst as₁)
      (c.fieldsAt hI₂.inst hI₂.levelSubst as₂) (c.sortsAt hI₁.inst hI₁.levelSubst) := by
  obtain ⟨_, _, hv₁, hv₂, -, -, hS⟩ := hT.hasStruct
  cases Computesι.det hd computesι_inst hv₁
  cases Computesι.det hd computesι_inst hv₂
  exact .of_entries hd rfl (hv.fieldsAt hd h hc hI₁ hadm hκ has₁)
    (hv.fieldsAt hd h hc hI₂ hadm hκ has₂)
    fun hκᵢ hA₁ hA₂ _ _ hbs => hS.field hd h hc hI₁ hI₂ hκ hκᵢ hA₁ hA₂ hbs

variable {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name} {p q ς : Grade}
  {ps' : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
  {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}
  {u₁ u₂ : Term 0 []} {as₁ as₂ : InstanceArgs 0 [] decl.scope}

/-- The arguments of a destructor at equal terms of two equal instances of a codata type in a
universe are equal telescopes, from the second instance to the first, at the sorts that it records
at the first. -/
theorem ValidEqTerm₀.arguments (hd : sig.Distinct) (h : sig.HasCodataType D decl T)
    (hv : ValidTypeDeclaration sig ι decl) (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps) (hadm : decl.constraint hI₁.inst)
    (hκ : hI₁.sort.quality = .type) (hpos : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
    (has₁ : EqSubst sig ι hI₁.params as₁.toSubst as₁.toSubst)
    (has₂ : EqSubst sig ι hI₂.params as₂.toSubst as₂.toSubst)
    (hT : ValidEqTerm₀ sig ι (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) (.sort ⟨.type, l⟩))
    (hu : ValidEqTerm₀ sig ι u₁ u₂ (.inst D qs ls₁ ps as₁)) :
    ValidEqTelescopeSorts₀ sig ι hI₂.sort.level
      (hpos.argumentsAt D hI₂ as₂ u₂) (hpos.argumentsAt D hI₁ as₁ u₁)
      (hpos.argumentSortsAt hI₁) := by
  obtain ⟨_, _, hv₁, hv₂, -, -, hS⟩ := hT.hasStruct
  cases Computesι.det hd computesι_inst hv₁
  cases Computesι.det hd computesι_inst hv₂
  exact .of_entries hd (((List.length_map _).trans (List.length_map _).symm))
    (ValidEqTerm₀.destructor hd h hv hI₂ hadm hpos has₂ (hu.right.conv hT.ofSort)).1
    (ValidEqTerm₀.destructor hd h hv hI₁ hadm hpos has₁ hu.left).1
    fun hκᵢ hA₂ hA₁ _ _ hbs => hS.argument hd h hI₁ hI₂ hκ hpos hu hκᵢ hA₁ hA₂ hbs

/-- The results of a destructor at equal terms of two equal instances of a codata type in a
universe, and at equal arguments of the second, are equal types of the sort that it records at the
first. -/
theorem ValidEqTerm₀.result (hd : sig.Distinct) (h : sig.HasCodataType D decl T)
    (hv : ValidTypeDeclaration sig ι decl) (hI₁ : decl.AsMany qs ls₁ ps)
    (hI₂ : decl.AsMany qs ls₂ ps) (hadm : decl.constraint hI₁.inst)
    (hκ : hI₁.sort.quality = .type) (hpos : (T.body hI₁.inst).Pos d p q ς Ξ Θ B ψ)
    (has₁ : EqSubst sig ι hI₁.params as₁.toSubst as₁.toSubst)
    (has₂ : EqSubst sig ι hI₂.params as₂.toSubst as₂.toSubst)
    (hT : ValidEqTerm₀ sig ι (.inst D qs ls₁ ps as₁) (.inst D qs ls₂ ps as₂) (.sort ⟨.type, l⟩))
    (hu : ValidEqTerm₀ sig ι u₁ u₂ (.inst D qs ls₁ ps as₁)) {bs₁ bs₂ : Args 0 [] ps'}
    (hbs : EqSubst sig ι (Context.empty.append (hpos.argumentsAt D hI₂ as₂ u₂)) bs₂.toSubst
      bs₁.toSubst) :
    ValidEqTerm₀ sig ι ((hpos.resultAt D hI₁ as₁ u₁).instantiate bs₁)
      ((hpos.resultAt D hI₂ as₂ u₂).instantiate bs₂) (.sort (hpos.sortAt hI₁)) := by
  have hΘ := ValidEqTerm₀.arguments hd h hv hI₁ hI₂ hadm hκ hpos has₁ has₂ hT hu
  obtain ⟨_, _, hv₁, hv₂, -, -, hS⟩ := hT.hasStruct
  cases Computesι.det hd computesι_inst hv₁
  cases Computesι.det hd computesι_inst hv₂
  obtain ⟨hΘ₁, hB₁⟩ := ValidEqTerm₀.destructor hd h hv hI₁ hadm hpos has₁ hu.left
  obtain ⟨hΘ₂, hB₂⟩ := ValidEqTerm₀.destructor hd h hv hI₂ hadm hpos has₂
    (hu.right.conv hT.ofSort)
  have hbs₁ := (hbs.of_validEqTelescope hΘ.validEqTelescope).args_symm hΘ₁
  exact (hS.result hd h hI₁ hI₂ hκ hpos hu hbs₁).validEqTerm hd (hB₁ (hbs₁.args_left hΘ₁)).2
    (hB₂ (hbs.args_left hΘ₂)).2

end

end Sic.Core
