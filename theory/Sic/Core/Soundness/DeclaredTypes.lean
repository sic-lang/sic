module

public import Sic.Core.Meaning.Equality.Properties
public import Sic.Core.Meaning.RunTime.Properties
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Substitution
import Sic.Core.Syntax.Signature

/-!
# Soundness of the Declared Types

This module gives the meaning of the instances and of the constructors of the declared types at
closed terms, from which `Sic/Core/Soundness/Rules.lean` states that the rules of the declared types
of annex 15 of RFC 36 keep the meaning of annex 21.
The proofs take the premises at two equal closed substitutions of the context, as those of
`Sic/Core/Soundness/Rules.lean` do.

ADE have no declared types.
Their types are those of the theory.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading
open Sic.Math (IsPer)

section

variable {sig : Signature} {ι : Interpretation}

/-! ## Levels Without Variables

The meaning of a type declaration holds at the values of its levels, which the proofs on its data
types and its codata types read at the values of levels without variables.
The facts that relate the two are stated once. -/

/-! ### Syntax

The instances of the block, the fields of the constructors and the level of the sort at the values
of the levels are those at the levels, up to the levels, at any arguments. -/

theorem TypeDeclaration.blockInstance_atLevels_subst (decl : TypeDeclaration) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (as : InstanceArgs 0 [] decl.scope) (D : Name) :
    Term.LevelEquiv (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as.toSubst) (.inst D qs ls ps as) := by
  show Term.LevelEquiv (.inst D (List.ofFn (qs.getFin hqp.sorts))
    ((List.ofFn Level.var).map (Level.subst fun i => Level.ofNat (ls.getFin hl i).closedValue))
    (List.ofFn (ps.getFin hqp.grades))
    (((InstanceArgs.identity decl.scope).substLevels
      fun i => Level.ofNat (ls.getFin hl i).closedValue).subst as.toSubst)) _
  rw [List.ofFn_getFin, List.ofFn_getFin, InstanceArgs.identity_substLevels,
    InstanceArgs.identity_subst_toSubst]
  exact .inst D qs ps (Level.ListEquiv.of_getFin (by simp) hl fun i => by
      simp only [List.getFin, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn,
        Fin.val_cast, Level.subst]
      exact Level.ofNat_closedValue _) (InstanceArgs.LevelEquiv.refl as)

/-- An instance of a type of a block of the signature, at the values of the levels, has the sort of
the block at its instance, `κ[T]`, which the signature gives it. -/
theorem TypeDeclaration.blockInstance_atLevels_subst_isTypeOfSort {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) (as : InstanceArgs 0 [] decl.scope) {D : Name}
    (hD : D ∈ decl.names) :
    ∃ k, (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as.toSubst).IsTypeOfSort sig
      (decl.sort hqp.inst).quality k :=
  (Term.IsTypeOfSort.inst hdecl hD hqp hl rfl).levelEquiv
    (decl.blockInstance_atLevels_subst hqp hl as D).symm

/-- An instance of a type of a block of the signature, at values of the levels and at any closed
substitution of the scope of its arguments, has the quality of the sort of the block at its
instance. -/
theorem TypeDeclaration.blockInstance_isTypeOfSort {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (I : Instance decl.sorts decl.grades) {D : Name}
    (hD : D ∈ decl.names) {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope)
    (ρ : Fin decl.levels → Nat) (σ : Subst 0 [] Γ) :
    ∃ k, (((decl.blockInstance I D as).atLevels ρ).subst σ).IsTypeOfSort sig (decl.sort I).quality k
    := by
  have hqp : Instance.AsMany decl.sorts decl.grades (List.ofFn I.sorts) (List.ofFn I.grades) :=
    ⟨List.length_ofFn, List.length_ofFn⟩
  have hl : ((List.ofFn (Level.var (k := decl.levels))).map
      (Level.subst (k' := 0) fun i => Level.ofNat (ρ i))).length = decl.levels := by simp
  have h := Term.IsTypeOfSort.inst (sig := sig)
    (v := ((decl.blockInstance I D as).atLevels ρ).subst σ) hdecl hD hqp hl rfl
  have h' : ∃ k, (((decl.blockInstance I D as).atLevels ρ).subst σ).IsTypeOfSort sig
      (decl.sort hqp.inst).quality k := ⟨_, h⟩
  rw [hqp.inst_ofFn] at h'
  exact h'

theorem Constructor.fields_atLevels_subst {decl : TypeDeclaration}
    (c : Constructor decl.sorts decl.grades decl.levels decl.scope) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (as : InstanceArgs 0 [] decl.scope) :
    Telescope.LevelEquiv (((c.fields hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as.toSubst)
      (c.fieldsAt hqp.inst (ls.getFin hl) as) :=
  ((c.fields _).closedValues_levelEquiv (ls.getFin hl) (Subst.LevelEquiv.refl _)).symm

theorem TypeDeclaration.sort_atLevels_closedValue (decl : TypeDeclaration) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) :
    ((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue =
      (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue :=
  Level.closedValue_subst_equiv (fun _ => Level.ofNat_closedValue _) _

/-! ### Equalities

Two substitutions are equal for the fields of a constructor at the values of the levels if and only
if they are for its fields at the levels, and equal instances of the block at the levels are equal
at their values. -/

theorem Constructor.eqSubst_fields_atLevels {decl : TypeDeclaration}
    (c : Constructor decl.sorts decl.grades decl.levels decl.scope) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (as : InstanceArgs 0 [] decl.scope) {σ₁ σ₂ : Subst 0 [] _} :
    EqSubst sig ι (Context.empty.append (((c.fields hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as.toSubst)) σ₁ σ₂ ↔
      EqSubst sig ι (Context.empty.append (c.fieldsAt hqp.inst (ls.getFin hl) as))
        σ₁ σ₂ :=
  (EqSubst.substLevels_iff_atLevels (ls.getFin hl) _ (Subst.LevelEquiv.refl _)).symm

theorem ValidEqTerm₀.blockInstance_atLevels {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) {D : Name}
    {as₁ as₂ : InstanceArgs 0 [] decl.scope} {A : Term 0 []}
    (h : ValidEqTerm₀ sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) A) :
    ValidEqTerm₀ sig ι
      (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as₁.toSubst)
      (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as₂.toSubst) A :=
  h.levelEquiv (decl.blockInstance_atLevels_subst hqp hl as₁ D).symm
    (decl.blockInstance_atLevels_subst hqp hl as₂ D).symm (Term.LevelEquiv.refl _)

theorem ValidEqTerm₀.blockInstance_atLevels_sort {decl : TypeDeclaration} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) {D : Name}
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (h : ValidEqTerm₀ sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂)
      (.sort (decl.sortAt hqp.inst (ls.getFin hl)))) :
    ValidEqTerm₀ sig ι
      (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as₁.toSubst)
      (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as₂.toSubst)
      (.sort ((decl.sort hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue)) :=
  (h.blockInstance_atLevels hqp hl).levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
    (.sort _ (Level.equivalence.symm (Level.subst_equiv (fun _ => Level.ofNat_closedValue _) _)))

section

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
  {hqp : Instance.AsMany decl.sorts decl.grades qs ps} {hl : ls.length = decl.levels}

/-! ### Meaning

The destructors and the fields of a meaningful declaration are meaningful at equal arguments of the
parameters, whose equality moves to the values of the levels. -/

theorem ValidTypeDeclaration.destructorsAtClosedLevels (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      a₁.toSubst a₂.toSubst) :
    ∀ T ∈ decl.codataTypes,
      ValidEqDestructors₀ sig ι
        ((decl.sort hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue)
        (fun D => (decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
          fun i => (ls.getFin hl i).closedValue)
        ((T.body hqp.inst).recursionAt decl.names)
        ((T.body hqp.inst).nestedAt (Nesting.ofPositive T.positive))
        ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue)
        a₁.toSubst a₂.toSubst := fun _ hT =>
  (hv.destructors _ hadm hT _).2 _ _ (EqSubst.atLevels_of_substLevels (ls.getFin hl) has)

theorem ValidTypeDeclaration.fieldsAtClosedLevels (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      a₁.toSubst a₂.toSubst) :
    ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
      ValidEqFields₀ sig ι
        ((decl.sort hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue)
        decl.names
        (fun D => ((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
          fun i => (ls.getFin hl i).closedValue).subst a₁.toSubst)
        (fun D => ((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
          fun i => (ls.getFin hl i).closedValue).subst a₂.toSubst)
        ((c.fields hqp.inst).nestAt decl.names)
        (((c.fields hqp.inst).atLevels
          fun i => (ls.getFin hl i).closedValue).subst a₁.toSubst)
        (((c.fields hqp.inst).atLevels
          fun i => (ls.getFin hl i).closedValue).subst a₂.toSubst) := fun _ hT _ hc =>
  (hv.fields _ hadm hT hc _).2 _ _ (EqSubst.atLevels_of_substLevels (ls.getFin hl) has)

/-! ### Graphs

In a signature whose names are distinct, the relations of the destructors, plain and of run time, go
from the levels to their values and back, the level of the sort with them on the way back.
Those at nestings, plain and of run time, only come back from the values to the levels.
The relations of the fields of the instances of the block go to the values of the levels, and the
telescopes of the fields of a constructor at the values of the levels are ones at the levels, with
the positions of their instances at run time. -/

theorem DesRel.atLevels_of_substLevels (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {n : Nat} {s : Quality}
    {rs : Nat → Option TermRel} {θ : Subst 0 [] decl.scope} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s rs
      ((T.body hqp.inst).substLevels (ls.getFin hl)) θ S) :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s rs
      ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) θ S :=
  DesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
    (Destructors.substLevels_levelEquiv
      (fun _ => Level.equivalence.symm (Level.ofNat_closedValue _)) _)
    (Subst.LevelEquiv.refl _)

theorem RunDesRel.atLevels_of_substLevels (hd : sig.Distinct) {P : Program}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {n : Nat} {D : Name}
    {rs : Nat → Option RunRel} {θ : Subst 0 [] decl.scope} {S : RunObsRel}
    (h : RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs
      ((T.body hqp.inst).substLevels (ls.getFin hl)) θ S) :
    RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs
      ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) θ S :=
  RunDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
    (Destructors.substLevels_levelEquiv
      (fun _ => Level.equivalence.symm (Level.ofNat_closedValue _)) _)
    (Subst.LevelEquiv.refl _)

theorem DesRel.substLevels_of_atLevels (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {s : Quality}
    {rs : Nat → Option TermRel} {θ : Subst 0 [] decl.scope} {S : ObsRel}
    (h : DesRel sig ι (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue) (fun m _ => levelRel sig ι m) s
      rs ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) θ S) :
    DesRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) s rs
      ((T.body hqp.inst).substLevels (ls.getFin hl)) θ S := by
  rw [← decl.sort_atLevels_closedValue hqp hl]
  exact DesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
    (Destructors.substLevels_levelEquiv (fun _ => Level.ofNat_closedValue _) _)
    (Subst.LevelEquiv.refl _)

theorem RunDesRel.substLevels_of_atLevels (hd : sig.Distinct) {P : Program}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {D : Name}
    {rs : Nat → Option RunRel} {θ : Subst 0 [] decl.scope} {S : RunObsRel}
    (h : RunDesRel sig ι P (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue) (fun m _ => levelRel sig ι m) D
      rs ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) θ S) :
    RunDesRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) D rs
      ((T.body hqp.inst).substLevels (ls.getFin hl)) θ S := by
  rw [← decl.sort_atLevels_closedValue hqp hl]
  exact RunDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
    (Destructors.substLevels_levelEquiv (fun _ => Level.ofNat_closedValue _) _)
    (Subst.LevelEquiv.refl _)

theorem NestDesRel.substLevels_of_atLevels (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {n : Nat} {s : Quality}
    {ν : Nesting NestLeaf decl.scope} {θ : Subst 0 [] decl.scope} {S : ObsRel}
    (h : NestDesRel sig ι n (fun m _ => levelRel sig ι m) s @ν
      ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) @θ S) :
    NestDesRel sig ι n (fun m _ => levelRel sig ι m) s @ν
      ((T.body hqp.inst).substLevels (ls.getFin hl)) @θ S :=
  NestDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
    (Destructors.substLevels_levelEquiv (fun _ => Level.ofNat_closedValue _) _)
    (Subst.LevelEquiv.refl _) (fun _ _ => Nest.rel₃_refl (fun _ => ⟨Term.LevelEquiv.refl _, rfl⟩) _)

theorem RunNestDesRel.substLevels_of_atLevels (hd : sig.Distinct) {P : Program}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {n : Nat} {D : Name}
    {ν : Nesting RunNestLeaf decl.scope} {θ : Subst 0 [] decl.scope} {S : RunObsRel}
    (h : RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν
      ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) @θ S) :
    RunNestDesRel sig ι P n (fun m _ => levelRel sig ι m) D @ν
      ((T.body hqp.inst).substLevels (ls.getFin hl)) @θ S :=
  RunNestDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
    (Destructors.substLevels_levelEquiv (fun _ => Level.ofNat_closedValue _) _)
    (Subst.LevelEquiv.refl _) (fun _ _ => Nest.rel₃_refl (fun _ => ⟨Term.LevelEquiv.refl _, rfl⟩) _)

theorem FieldRel.blockInstance_atLevels (hd : sig.Distinct) {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) {D : Name}
    {as : InstanceArgs 0 [] decl.scope} {n : Nat} {s : Quality} {F : TermRel}
    (h : FieldRel sig ι n (fun m _ => levelRel sig ι m) s (.inst D qs ls ps as) F) :
    FieldRel sig ι n (fun m _ => levelRel sig ι m) s
      (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as.toSubst) F :=
  FieldRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
    (decl.blockInstance_atLevels_subst hqp hl as D).symm

theorem TelRel.fieldsAt_of_atLevels (hd : sig.Distinct)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope}
    {as : InstanceArgs 0 [] decl.scope} {s : Quality} {Rf : Name → TermRel} {S : FieldsRel}
    (h : TelRel sig ι (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue)
      (fun m _ => levelRel sig ι m) s
      (fun i => ((c.fields hqp.inst).nestAt decl.names i).map fun D =>
        (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
          fun i => (ls.getFin hl i).closedValue).subst as.toSubst, Rf D))
      (((c.fields hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as.toSubst) S) :
    TelRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) s
      (fun i => ((c.fields hqp.inst).nestAt decl.names i).map
        fun D => (.inst D qs ls ps as, Rf D))
      (c.fieldsAt hqp.inst (ls.getFin hl) as) S :=
  decl.sort_atLevels_closedValue hqp hl ▸ TelRel.levelEquiv hd
    (levelRel_levelInvariant_lt hd _) h
    (c.fields_atLevels_subst hqp hl as)
    (fun _ => Nest.map_rel₃ (r := fun (x y _ : NestLeaf) => Term.LevelEquiv x.1 y.1 ∧ x.2 = y.2)
      (f := fun D => (((decl.blockInstance hqp.inst D
        (.identity decl.scope)).atLevels fun i => (ls.getFin hl i).closedValue).subst
        as.toSubst, Rf D))
      (g := fun D => (.inst D qs ls ps as, Rf D)) (h := fun D => (.inst D qs ls ps as, Rf D))
      (fun D => ⟨decl.blockInstance_atLevels_subst hqp hl as D, rfl⟩) _)

theorem RunTelRel.fieldsAt_of_atLevels (hd : sig.Distinct) {P : Program}
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope}
    {as : InstanceArgs 0 [] decl.scope} {Rf : Name → RunRel} {S : RunFieldsRel}
    (h : RunTelRel sig ι P (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue)
      (fun m _ => levelRel sig ι m)
      (fun i => ((c.fields hqp.inst).nestAt decl.names i).map fun D =>
        (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
          fun i => (ls.getFin hl i).closedValue).subst as.toSubst, Rf D))
      (((c.fields hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as.toSubst) S) :
    RunTelRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m)
      (fun i => ((c.fields hqp.inst).nestAt decl.names i).map
        fun D => (.inst D qs ls ps as, Rf D))
      (c.fieldsAt hqp.inst (ls.getFin hl) as) S :=
  decl.sort_atLevels_closedValue hqp hl ▸ RunTelRel.levelEquiv hd
    (levelRel_levelInvariant_lt hd _) h
    (c.fields_atLevels_subst hqp hl as)
    (fun _ => Nest.map_rel₃ (r := fun (x y _ : RunNestLeaf) => Term.LevelEquiv x.1 y.1 ∧ x.2 = y.2)
      (f := fun D => (((decl.blockInstance hqp.inst D
        (.identity decl.scope)).atLevels fun i => (ls.getFin hl i).closedValue).subst
        as.toSubst, Rf D))
      (g := fun D => (.inst D qs ls ps as, Rf D)) (h := fun D => (.inst D qs ls ps as, Rf D))
      (fun D => ⟨decl.blockInstance_atLevels_subst hqp hl as D, rfl⟩) _)

theorem Constructor.runNestRel_instances (hd : sig.Distinct) {P : Program}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    (c : Constructor decl.sorts decl.grades decl.levels decl.scope)
    {as : InstanceArgs 0 [] decl.scope} {X : Name → RunRel}
    (hU : ∀ T' ∈ decl.dataTypes,
      RunUnivRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T'.name qs ls ps as) (X T'.name)) :
    ∀ j, Nest.All
      (fun x : RunNestLeaf => RunNestRel sig ι P
        (((decl.sort hqp.inst).atLevels
          fun i => (ls.getFin hl i).closedValue).level.closedValue)
        (fun m _ => levelRel sig ι m) .plain x.1 x.2)
      (((c.fields hqp.inst).nestAt decl.names j).map fun D' =>
          (((decl.blockInstance hqp.inst D' (.identity decl.scope)).atLevels
            fun i => (ls.getFin hl i).closedValue).subst as.toSubst,
            (X D').computed sig ι)) := fun j =>
  Nest.All.map_rel₃ (fun D' hD' => by
      obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD'
      exact decl.sort_atLevels_closedValue hqp hl ▸
        RunNestRel.levelEquiv hd (levelRel_levelInvariant_lt hd _)
          (.plain (Whnf.inst ..).computes (.univ (hU T' hT')))
          (decl.blockInstance_atLevels_subst hqp hl as T'.name).symm .plain)
    (Telescope.nestAt_all decl.names _ j)

end

/-! ## Fields and Telescopes Read by the Graphs

The graphs of the sorts read equal closed types of a sort as the equality of their terms, and equal
closed telescopes of fields as the equality of the terms of their fields, as the meaning of the
closed judgments reads them.
The equality of the terms of the rest of a telescope is the one that the graph gives it at each term
of its first type.
It is defined from the graph, as the relation that some equality of the terms of the rest relates,
since the graph gives one at most. -/

theorem ValidEqTerm₀.fieldRel {A₁ A₂ : Term 0 []} {κ₁ : Universe 0} {n : Nat} {s : Quality}
    (hκs : κ₁.quality ≤ s) (hκn : κ₁.level.closedValue ≤ n)
    (h : ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁)) :
    ∃ w₁ w₂ F, Computesι sig ι A₁ w₁ ∧ Computesι sig ι A₂ w₂ ∧
      FieldRel sig ι n (fun m _ => levelRel sig ι m) s w₁ F ∧
      FieldRel sig ι n (fun m _ => levelRel sig ι m) s w₂ F ∧
      ∀ a₁ a₂, F a₁ a₂ → ValidEqTerm₀ sig ι a₁ a₂ A₁ := by
  obtain ⟨s₁, l₁⟩ := κ₁
  have hd := h.1.1
  have hm : l₁.closedValue ≤ n := hκn
  obtain ⟨w₁, w₂, R, hw₁, hw₂, hR, hvw⟩ := h.2.sort_inv
  cases hR with
  | prop _ _ hp => exact absurd ⟨_, _, hp⟩ not_isProp_sort
  | univ k hk =>
    cases levelRel_univ_iff.1 hk with
    | data _ _ _ hv => cases hv
    | codata _ _ _ hv => cases hv
    | univ hl _ =>
      subst hl
      obtain ⟨⟨R', h₁, h₂⟩, -⟩ := hvw
      have hs : s = .type := by
        cases hq : s with
        | type => rfl
        | prop => exact nomatch hκs hq
      have hF : ∀ w, (levelRel sig ι l₁.closedValue).univ w R' →
          FieldRel sig ι n (fun m _ => levelRel sig ι m) s w
            (R'.computed sig ι) := fun w hw => by
        rcases Nat.lt_or_eq_of_le hm with hlt | heq
        · exact .univBelow hs _ hlt hw
        · exact .univ hs (heq ▸ levelRel_univ_iff.1 hw)
      refine ⟨w₁, w₂, R'.computed sig ι, hw₁, hw₂, hF w₁ h₁, hF w₂ h₂,
        fun a₁ a₂ ⟨v, w, ha₁, ha₂, hR'⟩ => ⟨(ValidEqTerm₀.univType h).left, fun _ =>
          ⟨w₁, v, w, R', hw₁, ha₁, ha₂, .univ _ h₁, hR'⟩,
          fun hp => (Computesι.not_computesToProp hd hw₁ h₁ hp).elim⟩⟩
    | prop hl _ =>
      subst hl
      obtain ⟨b₁, b₂, h₁, h₂, hb⟩ := hvw
      cases propext hb
      have hF : ∀ w, (levelRel sig ι l₁.closedValue).prop w b₁ →
          FieldRel sig ι n (fun m _ => levelRel sig ι m) s w
            (fun _ _ => b₁) := fun w hw => by
        rcases Nat.lt_or_eq_of_le hm with hlt | heq
        · exact .propBelow _ hlt hw
        · exact .prop (heq ▸ levelRel_prop_iff.1 hw)
      refine ⟨w₁, w₂, fun _ _ => b₁, hw₁, hw₂, hF w₁ h₁, hF w₂ h₂,
        fun a₁ a₂ hb₁ => ⟨(ValidEqTerm₀.propType h).left, fun hn => absurd ⟨w₁, hw₁, _, _, h₁⟩ hn,
          fun _ => ⟨w₁, fun _ _ => b₁, hw₁, .prop _ b₁ h₁ fun _ _ => .rfl, hb₁⟩⟩⟩

/-- A type of the sort `κ₁` computes to a type of a sort of the quality of `κ₁`. -/
theorem ValidEqTerm₀.isTypeOfSort {A₁ A₂ : Term 0 []} {κ₁ : Universe 0}
    (h : ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁)) :
    ∃ w, Computesι sig ι A₁ w ∧ ∃ k, w.IsTypeOfSort sig κ₁.quality k := by
  obtain ⟨s₁, l₁⟩ := κ₁
  obtain ⟨w₁, w₂, R, hw₁, -, hR, hvw⟩ := h.2.sort_inv
  refine ⟨w₁, hw₁, ?_⟩
  cases hR with
  | prop _ _ hp => exact absurd ⟨_, _, hp⟩ not_isProp_sort
  | univ k hk =>
    cases levelRel_univ_iff.1 hk with
    | data _ _ _ hv => cases hv
    | codata _ _ _ hv => cases hv
    | univ hl _ =>
      subst hl
      obtain ⟨⟨R', h₁, -⟩, -⟩ := hvw
      exact ⟨_, (levelRel_univ_iff.1 h₁).isTypeOfSort⟩
    | prop hl _ =>
      subst hl
      obtain ⟨b₁, -, h₁, -⟩ := hvw
      exact ⟨_, (levelRel_prop_iff.1 h₁).isTypeOfSort⟩

/-- A type of the sort `κ₁` computes only to types of sorts of the quality of `κ₁`. -/
theorem ValidEqTerm₀.computes_isTypeOfSort {A₁ A₂ : Term 0 []} {κ₁ : Universe 0}
    (h : ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁)) :
    ∀ v, Computesι sig ι A₁ v → ∃ k, v.IsTypeOfSort sig κ₁.quality k := fun _ hv =>
  have ⟨_, hw, hk⟩ := h.isTypeOfSort
  Computesι.det h.1.1 hw hv ▸ hk

theorem ValidEqTerm₀.runFieldRel (P : Program) {A₁ A₂ : Term 0 []} {κ₁ : Universe 0} {n : Nat}
    (hκn : κ₁.level.closedValue ≤ n) (h : ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁)) :
    ∃ w₁ w₂ R, Computesι sig ι A₁ w₁ ∧ Computesι sig ι A₂ w₂ ∧
      RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) w₁ R ∧
      RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) w₂ R := by
  obtain ⟨s₁, l₁⟩ := κ₁
  have hm : l₁.closedValue ≤ n := hκn
  obtain ⟨w₁, w₂, R, hw₁, hw₂, hR, hvw⟩ := h.2.sort_inv
  cases hR with
  | prop _ _ hp => exact absurd ⟨_, _, hp⟩ not_isProp_sort
  | univ k hk =>
    cases levelRel_univ_iff.1 hk with
    | data _ _ _ hv => cases hv
    | codata _ _ _ hv => cases hv
    | univ hl _ =>
      subst hl
      obtain ⟨-, hr⟩ := hvw
      obtain ⟨Q, h₁, h₂⟩ := hr P
      have hF : ∀ w, (levelRel sig ι l₁.closedValue).run P w Q →
          RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) w
            (Q.computed sig ι) := fun w hw => by
        rcases Nat.lt_or_eq_of_le hm with hlt | heq
        · exact .univBelow _ hlt hw
        · exact .univ (heq ▸ levelRel_run_iff.1 hw)
      exact ⟨w₁, w₂, _, hw₁, hw₂, hF w₁ h₁, hF w₂ h₂⟩
    | prop hl _ =>
      subst hl
      obtain ⟨b₁, b₂, h₁, h₂, -⟩ := hvw
      have hF : ∀ w b, (levelRel sig ι l₁.closedValue).prop w b →
          RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) w
            fun _ _ _ => True := fun w b hw => by
        rcases Nat.lt_or_eq_of_le hm with hlt | heq
        · exact .propBelow _ hlt hw
        · exact .prop (heq ▸ levelRel_prop_iff.1 hw)
      exact ⟨w₁, w₂, _, hw₁, hw₂, hF w₁ b₁ h₁, hF w₂ b₂ h₂⟩

theorem ValidEqTelescope₀.toFields {κ : Universe 0} (names : List Name)
    (inst₁ inst₂ : Name → Term 0 []) :
    {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} → ValidEqTelescope₀ sig ι κ Θ₁ Θ₂ →
      ValidEqFields₀ sig ι κ names inst₁ inst₂ (fun _ => .plain) Θ₁ Θ₂
  | [], .nil, .nil, h => h
  | _ :: _, .cons _ _ _ _, .cons _ _ _ _, h => by
    rw [ValidEqTelescope₀] at h
    rw [ValidEqFields₀]
    exact ⟨h.1, fun v₁ v₂ hv => ValidEqTelescope₀.toFields names inst₁ inst₂ (h.2 v₁ v₂ hv)⟩

theorem ValidEqFields₀.telRel (hd : sig.Distinct) {κ : Universe 0} {names : List Name}
    {inst₁ inst₂ : Name → Term 0 []} (Rf : Name → TermRel) :
    {ps : List Parameter} → {rs : Nat → Nest Name} → {Θ₁ Θ₂ : Telescope 0 [] ps} →
      (∀ i D, rs i = .direct D → (∃ k, (inst₁ D).IsTypeOfSort sig κ.quality k) ∧
        ∃ k, (inst₂ D).IsTypeOfSort sig κ.quality k) →
      ValidEqFields₀ sig ι κ names inst₁ inst₂ rs Θ₁ Θ₂ →
      ∃ S, TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
          (fun i => (rs i).map fun D => (inst₁ D, Rf D)) Θ₁ S ∧
        TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
          (fun i => (rs i).map fun D => (inst₂ D, Rf D)) Θ₂ S
  | [], _, .nil, .nil, _, _ => ⟨FieldsRel.nil, .nil, .nil⟩
  | _ :: _, rs, .cons q₁ p A₁ Θ₁, .cons q₂ _ A₂ Θ₂, hdir, h => by
    have ih := levelRel_isPer_lt (ι := ι) hd κ.level.closedValue
    have hdir' : ∀ i D, rs (i + 1) = .direct D → _ := fun i D => hdir (i + 1) D
    have hnested : rs 0 ≠ .plain →
        (∃ F, NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            ((rs 0).map fun D => (inst₁ D, Rf D)) A₁ F ∧
          NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            ((rs 0).map fun D => (inst₂ D, Rf D)) A₂ F) →
        (∀ v₁ v₂, ValidEqFields₀ sig ι κ names inst₁ inst₂ (fun i => rs (i + 1))
          (Θ₁.subst₀ (Subst₀.single v₁)) (Θ₂.subst₀ (Subst₀.single v₂))) →
        ∃ S, TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            (fun i => (rs i).map fun D => (inst₁ D, Rf D)) (.cons q₁ p A₁ Θ₁) S ∧
          TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            (fun i => (rs i).map fun D => (inst₂ D, Rf D)) (.cons q₂ p A₂ Θ₂) S := by
      intro hr ⟨F, hF₁, hF₂⟩ hΘ
      let a₀ : Term 0 [] := .sort ⟨.type, .zero⟩
      have hcommon : ∀ a₁ a₂, ∃ S,
          TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            (fun i => (rs (i + 1)).map fun D => (inst₁ D, Rf D))
            (Θ₁.subst₀ (Subst₀.single a₁)) S ∧
          TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            (fun i => (rs (i + 1)).map fun D => (inst₂ D, Rf D))
            (Θ₂.subst₀ (Subst₀.single a₂)) S :=
        fun a₁ a₂ => ValidEqFields₀.telRel hd Rf hdir' (hΘ a₁ a₂)
      obtain ⟨G, h₀₁, h₀₂⟩ := hcommon a₀ a₀
      refine ⟨FieldsRel.cons F fun _ => G,
        .nested (fun h => hr (Nest.map_eq_plain.1 h)) hF₁ G fun a => ?_,
        .nested (fun h => hr (Nest.map_eq_plain.1 h)) hF₂ G fun a => ?_⟩
      · obtain ⟨S, h₁, h₂⟩ := hcommon a a₀
        have hSG : S = G := Math.Rel₂.ext_of_iff (TelRel.unique hd ih h₂ _ _ h₀₂)
        exact hSG ▸ h₁
      · obtain ⟨S, h₁, h₂⟩ := hcommon a₀ a
        have hSG : S = G := Math.Rel₂.ext_of_iff (TelRel.unique hd ih h₁ _ _ h₀₁)
        exact hSG ▸ h₂
    rw [ValidEqFields₀] at h
    split at h
    · rename_i hr
      obtain ⟨⟨κ₁, hκ, hA⟩, hΘ⟩ := h
      obtain ⟨w₁, w₂, F, hc₁, hc₂, hF₁, hF₂, hFv⟩ := hA.fieldRel hκ.1 (hκ.2 Fin.elim0)
      have hcommon : ∀ a₁ a₂, F a₁ a₂ → ∃ S,
          TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            (fun i => (rs (i + 1)).map fun D => (inst₁ D, Rf D))
            (Θ₁.subst₀ (Subst₀.single a₁)) S ∧
          TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            (fun i => (rs (i + 1)).map fun D => (inst₂ D, Rf D))
            (Θ₂.subst₀ (Subst₀.single a₂)) S :=
        fun a₁ a₂ ha => ValidEqFields₀.telRel hd Rf hdir' (hΘ a₁ a₂ (hFv a₁ a₂ ha))
      let G : Term 0 [] → FieldsRel := Math.Rel₂.ofGraph fun a S =>
        TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
          (fun i => (rs (i + 1)).map fun D => (inst₁ D, Rf D))
            (Θ₁.subst₀ (Subst₀.single a)) S
      have hG : ∀ a S, TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
          (fun i => (rs (i + 1)).map fun D => (inst₁ D, Rf D))
            (Θ₁.subst₀ (Subst₀.single a)) S → G a = S :=
        fun a S hS => Math.Rel₂.ofGraph_eq hS fun _ hS' => TelRel.unique hd ih hS' _ _ hS
      have hresp : ∀ a₁ a₂, F a₁ a₂ → ∀ ts us, G a₁ ts us ↔ G a₂ ts us := fun a₁ a₂ ha ts us => by
        have hFp := FieldRel.isPer hd ih hF₁
        obtain ⟨S, h₁, h₂⟩ := hcommon a₁ a₂ ha
        obtain ⟨S', h₁', h₂'⟩ := hcommon a₂ a₂ (hFp.right ha)
        rw [hG a₁ S h₁, hG a₂ S' h₁']
        exact TelRel.unique hd ih h₂ _ _ h₂' ts us
      refine ⟨FieldsRel.cons F G,
        .cons hc₁ hF₁ G (fun a ha => ?_) hresp (by show (rs 0).map _ = _; rw [hr]; rfl),
        .cons hc₂ hF₂ G (fun a ha => ?_) hresp (by show (rs 0).map _ = _; rw [hr]; rfl)⟩
      · obtain ⟨S, h₁, -⟩ := hcommon a a ha
        rw [hG a S h₁]
        exact h₁
      · obtain ⟨S, h₁, h₂⟩ := hcommon a a ha
        rw [hG a S h₁]
        exact h₂
    · rename_i D hr
      obtain ⟨hA₁, hA₂, hΘ⟩ := h
      refine hnested (fun h => nomatch hr.symm.trans h) ⟨Rf D, ?_, ?_⟩ hΘ
      · rw [hr, hA₁]
        exact .direct (hdir 0 D hr).1 (Term.LevelEquiv.refl _)
      · rw [hr, hA₂]
        exact .direct (hdir 0 D hr).2 (Term.LevelEquiv.refl _)
    · rename_i νs hr
      obtain ⟨hN, -, -, hΘ⟩ := h
      exact hnested (fun h => nomatch hr.symm.trans h) (hr ▸ hN Rf) hΘ

theorem ValidEqTelescope₀.telRel (hd : sig.Distinct) {κ : Universe 0} {ps : List Parameter}
    {Θ₁ Θ₂ : Telescope 0 [] ps} (h : ValidEqTelescope₀ sig ι κ Θ₁ Θ₂) :
    ∃ S, TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality (fun _ => .plain)
        Θ₁ S ∧
      TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality (fun _ => .plain)
        Θ₂ S :=
  ValidEqFields₀.telRel hd (fun _ _ _ => False) (fun _ _ h => by cases h)
    (h.toFields [] (fun _ => .sort ⟨.type, .zero⟩)
    (fun _ => .sort ⟨.type, .zero⟩))

theorem ValidEqFields₀.runTelRel (hd : sig.Distinct) (P : Program) {κ : Universe 0}
    (hs : κ.quality = .type) {names : List Name} {inst₁ inst₂ : Name → Term 0 []}
    (Rf : Name → RunRel) :
    {ps : List Parameter} → {rs : Nat → Nest Name} → {Θ₁ Θ₂ : Telescope 0 [] ps} →
      ValidEqFields₀ sig ι κ names inst₁ inst₂ rs Θ₁ Θ₂ →
      ∃ S, RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
          (fun i => (rs i).map fun D => (inst₁ D, Rf D)) Θ₁ S ∧
        RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
          (fun i => (rs i).map fun D => (inst₂ D, Rf D)) Θ₂ S
  | [], _, .nil, .nil, _ => ⟨RunFieldsRel.nil, .nil, .nil⟩
  | _ :: _, rs, .cons q₁ p A₁ Θ₁, .cons q₂ _ A₂ Θ₂, h => by
    have ihm := levelRel_isPer_lt (ι := ι) hd κ.level.closedValue
    have ih : ∀ m, m < κ.level.closedValue → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
      levelRel_run_unique_lt hd _
    have hrr : ∀ (inst : Name → Term 0 []) i,
        Nest.Rel (fun x y : RunNestLeaf => ∀ H t a, x.2 H t a ↔ y.2 H t a)
          ((rs (i + 1)).map fun D => (inst D, Rf D))
          ((rs (i + 1)).map fun D => (inst D, Rf D)) :=
      fun _ _ => Nest.rel₃_refl (fun _ _ _ _ => .rfl) _
    have hnested : rs 0 ≠ .plain →
        (∃ R, RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            ((rs 0).map fun D => (inst₁ D, Rf D)) A₁ R ∧
          RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            ((rs 0).map fun D => (inst₂ D, Rf D)) A₂ R) →
        (∀ v₁ v₂, ValidEqFields₀ sig ι κ names inst₁ inst₂ (fun i => rs (i + 1))
          (Θ₁.subst₀ (Subst₀.single v₁)) (Θ₂.subst₀ (Subst₀.single v₂))) →
        ∃ S, RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            (fun i => (rs i).map fun D => (inst₁ D, Rf D)) (.cons q₁ p A₁ Θ₁) S ∧
          RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            (fun i => (rs i).map fun D => (inst₂ D, Rf D)) (.cons q₂ p A₂ Θ₂) S := by
      intro hr ⟨R, hR₁, hR₂⟩ hΘ
      let a₀ : Term 0 [] := .sort ⟨.type, .zero⟩
      have hcommon : ∀ a₁ a₂, ∃ S,
          RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            (fun i => (rs (i + 1)).map fun D => (inst₁ D, Rf D))
            (Θ₁.subst₀ (Subst₀.single a₁)) S ∧
          RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            (fun i => (rs (i + 1)).map fun D => (inst₂ D, Rf D))
            (Θ₂.subst₀ (Subst₀.single a₂)) S :=
        fun a₁ a₂ => ValidEqFields₀.runTelRel hd P hs Rf (hΘ a₁ a₂)
      obtain ⟨G, h₀₁, h₀₂⟩ := hcommon a₀ a₀
      refine ⟨RunFieldsRel.cons (RunRel.atGrade _ R) fun _ => G,
        .nested (fun h => hr (Nest.map_eq_plain.1 h)) hR₁ G fun a => ?_,
        .nested (fun h => hr (Nest.map_eq_plain.1 h)) hR₂ G fun a => ?_⟩
      · obtain ⟨S, h₁, h₂⟩ := hcommon a a₀
        have hSG : S = G :=
          Math.Rel₃.ext_of_iff (RunTelRel.congr hd ihm ih h₂ _ _ h₀₂ (hrr inst₂))
        exact hSG ▸ h₁
      · obtain ⟨S, h₁, h₂⟩ := hcommon a₀ a
        have hSG : S = G :=
          Math.Rel₃.ext_of_iff (RunTelRel.congr hd ihm ih h₁ _ _ h₀₁ (hrr inst₁))
        exact hSG ▸ h₂
    rw [ValidEqFields₀] at h
    split at h
    · rename_i hr
      obtain ⟨⟨κ₁, hκ, hA⟩, hΘ⟩ := h
      obtain ⟨w₁, w₂, F, hc₁, hc₂, hF₁, hF₂, hFv⟩ := hA.fieldRel hκ.1 (hκ.2 Fin.elim0)
      obtain ⟨w₁', w₂', R, hc₁', hc₂', hR₁, hR₂⟩ := hA.runFieldRel P (hκ.2 Fin.elim0)
      cases Computesι.det hd hc₁ hc₁'
      cases Computesι.det hd hc₂ hc₂'
      rw [hs] at hF₁ hF₂
      have hcommon : ∀ a₁ a₂, F a₁ a₂ → ∃ S,
          RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            (fun i => (rs (i + 1)).map fun D => (inst₁ D, Rf D))
            (Θ₁.subst₀ (Subst₀.single a₁)) S ∧
          RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            (fun i => (rs (i + 1)).map fun D => (inst₂ D, Rf D))
            (Θ₂.subst₀ (Subst₀.single a₂)) S :=
        fun a₁ a₂ ha => ValidEqFields₀.runTelRel hd P hs Rf (hΘ a₁ a₂ (hFv a₁ a₂ ha))
      let G : Term 0 [] → RunFieldsRel := Math.Rel₃.ofGraph fun a S =>
        RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
          (fun i => (rs (i + 1)).map fun D => (inst₁ D, Rf D))
            (Θ₁.subst₀ (Subst₀.single a)) S
      have hG : ∀ a S, RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
          (fun i => (rs (i + 1)).map fun D => (inst₁ D, Rf D))
            (Θ₁.subst₀ (Subst₀.single a)) S → G a = S :=
        fun a S hS => Math.Rel₃.ofGraph_eq hS fun _ hS' =>
          RunTelRel.congr hd ihm ih hS' _ _ hS (hrr inst₁)
      refine ⟨_,
        .cons hc₁ hF₁ hR₁ G (fun a ha => ?_) (by show (rs 0).map _ = _; rw [hr]; rfl),
        .cons hc₂ hF₂ hR₂ G (fun a ha => ?_) (by show (rs 0).map _ = _; rw [hr]; rfl)⟩
      · obtain ⟨S, h₁, -⟩ := hcommon a a ha
        rw [hG a S h₁]
        exact h₁
      · obtain ⟨S, h₁, h₂⟩ := hcommon a a ha
        rw [hG a S h₁]
        exact h₂
    · rename_i D hr
      obtain ⟨hA₁, hA₂, hΘ⟩ := h
      refine hnested (fun h => nomatch hr.symm.trans h) ⟨Rf D, ?_, ?_⟩ hΘ
      · rw [hr, hA₁]
        exact .direct (Term.LevelEquiv.refl _)
      · rw [hr, hA₂]
        exact .direct (Term.LevelEquiv.refl _)
    · rename_i νs hr
      obtain ⟨-, hN, -, hΘ⟩ := h
      exact hnested (fun h => nomatch hr.symm.trans h) (hr ▸ hN hs P Rf) hΘ

theorem ValidEqTelescope₀.runTelRel (hd : sig.Distinct) (P : Program) {κ : Universe 0}
    (hs : κ.quality = .type) {ps : List Parameter} {Θ₁ Θ₂ : Telescope 0 [] ps}
    (h : ValidEqTelescope₀ sig ι κ Θ₁ Θ₂) :
    ∃ S, RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ₁
        S ∧
      RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ₂
        S :=
  ValidEqFields₀.runTelRel hd P hs (fun _ _ _ _ => False)
    (h.toFields [] (fun _ => .sort ⟨.type, .zero⟩) (fun _ => .sort ⟨.type, .zero⟩))

/-- The types of the fields of a closed telescope at the positions that `nested` holds of, those
whose nesting is that of an instance, are terms of a sort that the sort of the quality `s` at the
level `n` bounds.
The graph of the nestings does not tell that such a type is a type without position, while the
meaning of a declaration does. -/
def Telescope.NestHeads (sig : Signature) (ι : Interpretation) (n : Nat) (s : Quality) :
    {ps : List Parameter} → (Nat → Prop) → Telescope 0 [] ps → Prop
  | [], _, .nil => True
  | _ :: _, nested, .cons _ _ A Θ =>
    (nested 0 → ∃ κ₁ : Universe 0, κ₁.quality ≤ s ∧ κ₁.level.closedValue ≤ n ∧
      ValidEqTerm₀ sig ι A A (.sort κ₁)) ∧
    ∀ a, ValidEqTerm₀ sig ι a a A →
      Telescope.NestHeads sig ι n s (fun i => nested (i + 1)) (Θ.subst₀ (Subst₀.single a))

theorem Telescope.nestHeads_of_not {n : Nat} {s : Quality} :
    {ps : List Parameter} → {nested : Nat → Prop} → (Θ : Telescope 0 [] ps) →
      (∀ i, ¬ nested i) → Θ.NestHeads sig ι n s nested
  | [], _, .nil, _ => trivial
  | _ :: _, _, .cons _ _ _ _, h => by
    rw [Telescope.NestHeads]
    exact ⟨fun h₀ => (h 0 h₀).elim, fun _ _ => Telescope.nestHeads_of_not _ fun i => h (i + 1)⟩

theorem Telescope.NestHeads.imp {n : Nat} {s : Quality} :
    {ps : List Parameter} → {nested nested' : Nat → Prop} → {Θ : Telescope 0 [] ps} →
      Θ.NestHeads sig ι n s nested → (∀ i, nested' i → nested i) → Θ.NestHeads sig ι n s nested'
  | [], _, _, .nil, _, _ => trivial
  | _ :: _, _, _, .cons _ _ _ _, h, hi => by
    rw [Telescope.NestHeads] at h ⊢
    exact ⟨fun h₀ => h.1 (hi 0 h₀), fun a ha => (h.2 a ha).imp fun i => hi (i + 1)⟩

theorem ValidEqFields₀.nestHeads {κ : Universe 0} {names : List Name}
    {inst₁ inst₂ : Name → Term 0 []} :
    {ps : List Parameter} → {rs : Nat → Nest Name} → {Θ₁ Θ₂ : Telescope 0 [] ps} →
      ValidEqFields₀ sig ι κ names inst₁ inst₂ rs Θ₁ Θ₂ →
      (∀ D ∈ names, ValidEqTerm₀ sig ι (inst₁ D) (inst₂ D) (.sort κ)) →
      Θ₁.NestHeads sig ι κ.level.closedValue κ.quality (fun i => ∃ νs, rs i = .inst νs)
  | [], _, .nil, .nil, _, _ => trivial
  | _ :: _, rs, .cons _ _ A₁ Θ₁, .cons _ _ A₂ Θ₂, h, hI => by
    rw [ValidEqFields₀] at h
    rw [Telescope.NestHeads]
    split at h
    · rename_i hr
      exact ⟨fun ⟨_, h'⟩ => (nomatch hr.symm.trans h'), fun a ha =>
        ValidEqFields₀.nestHeads (h.2 a a ha) hI⟩
    · rename_i D hr
      exact ⟨fun ⟨_, h'⟩ => (nomatch hr.symm.trans h'), fun a _ =>
        ValidEqFields₀.nestHeads (h.2.2 a a) hI⟩
    · rename_i νs hr
      obtain ⟨-, -, hS, hΘ⟩ := h
      refine ⟨fun _ => ?_, fun a _ => ValidEqFields₀.nestHeads (hΘ a a) hI⟩
      obtain ⟨κ₁, hκ, hA⟩ := hS hI
      exact ⟨κ₁, hκ.1, hκ.2 Fin.elim0, hA.trans hA.symm⟩

theorem FieldRel.of_validEqTerm {n : Nat} {s : Quality} {A v t u : Term 0 []} {F : TermRel}
    (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F) (hA : Computesι sig ι A v)
    (h : ValidEqTerm₀ sig ι t u A) : F t u := by
  have hd := h.1.1
  have huniv : ∀ m R, (levelRel sig ι m).univ v R → R.computed sig ι t u := fun m R hR => by
    have hnp := Computesι.not_computesToProp hd hA hR
    obtain ⟨v', w₁, w₂, R', hv', ht, hu, hR', hw⟩ := h.2.1 hnp
    cases Computesι.det hd hA hv'
    exact ⟨w₁, w₂, ht, hu, (HasEq.unique hd hR' (.univ m hR) w₁ w₂).1 hw⟩
  have hprop : ∀ m b, (levelRel sig ι m).prop v b → b := fun m b hb => by
    obtain ⟨v', R', hv', hR', hR⟩ := h.2.2 ⟨v, hA, m, b, hb⟩
    cases Computesι.det hd hA hv'
    exact (HasEq.unique hd hR' (.prop m b hb fun _ _ => .rfl) t u).1 hR
  cases hF with
  | univ _ hU => exact huniv n _ (levelRel_univ_iff.2 hU)
  | univBelow _ m _ hU => exact huniv m _ hU
  | prop hP => exact hprop n _ (levelRel_prop_iff.2 hP)
  | propBelow m _ hP => exact hprop m _ hP

theorem FieldRel.validEqTerm (hd : sig.Distinct) {n : Nat} {s : Quality} {A v t u : Term 0 []}
    {F : TermRel} (hF : FieldRel sig ι n (fun m _ => levelRel sig ι m) s v F)
    (hA : Computesι sig ι A v) (htu : F t u) : ValidEqTerm₀ sig ι t u A := by
  have huniv : ∀ m R, (levelRel sig ι m).univ v R → R.computed sig ι t u →
      ValidEqTerm₀ sig ι t u A := fun m R hR ⟨w₁, w₂, h₁, h₂, hw⟩ =>
    ⟨⟨hd, v, v, R, hA, hA, .univ m hR, .univ m hR, fun _ _ => .rfl⟩,
      fun _ => ⟨v, w₁, w₂, R, hA, h₁, h₂, .univ m hR, hw⟩,
      fun hp => (Computesι.not_computesToProp hd hA hR hp).elim⟩
  have hprop : ∀ m b, (levelRel sig ι m).prop v b → b → ValidEqTerm₀ sig ι t u A :=
    fun m b hP hb =>
      ⟨⟨hd, v, v, fun _ _ => b, hA, hA, .prop m b hP fun _ _ => .rfl,
        .prop m b hP fun _ _ => .rfl, fun _ _ => .rfl⟩, fun hn => absurd ⟨v, hA, m, b, hP⟩ hn,
        fun _ => ⟨v, fun _ _ => b, hA, .prop m b hP fun _ _ => .rfl, hb⟩⟩
  cases hF with
  | univ _ hU => exact huniv n _ (levelRel_univ_iff.2 hU) htu
  | univBelow _ m _ hU => exact huniv m _ hU htu
  | prop hP => exact hprop n _ (levelRel_prop_iff.2 hP) htu
  | propBelow m _ hP => exact hprop m _ hP htu

theorem NestRel.plain_of_leaves (hd : sig.Distinct) {n : Nat} {s : Quality}
    {τ : Nest NestLeaf} {A : Term 0 []} {F : TermRel}
    (h : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F)
    (hτ : Nest.All
      (fun x => NestRel sig ι n (fun m _ => levelRel sig ι m) .type .plain x.1 x.2) τ)
    (hA : (∃ νs, τ = .inst νs) → ∃ κ₁ : Universe 0, κ₁.quality ≤ s ∧ κ₁.level.closedValue ≤ n ∧
      ValidEqTerm₀ sig ι A A (.sort κ₁)) :
    ∃ s' F', NestRel sig ι n (fun m _ => levelRel sig ι m) s' .plain A F' := by
  have hsort : (∃ κ₁ : Universe 0, κ₁.quality ≤ s ∧ κ₁.level.closedValue ≤ n ∧
      ValidEqTerm₀ sig ι A A (.sort κ₁)) →
      ∃ s' F', NestRel sig ι n (fun m _ => levelRel sig ι m) s' .plain A F' :=
    fun ⟨_, hs, hn, hv⟩ =>
      have ⟨_, _, F', hc, _, hF, _, _⟩ := hv.fieldRel hs hn
      ⟨s, F', .plain hc hF⟩
  cases h with
  | plain hc hF => exact ⟨s, F, .plain hc hF⟩
  | direct _ hT =>
    cases hτ with
    | direct hx =>
      exact ⟨.type, _, NestRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) hx hT
        .plain⟩
  | codata => exact hsort (hA ⟨_, rfl⟩)
  | codataProp => exact hsort (hA ⟨_, rfl⟩)

theorem NestRel.validEqTerm_iff (hd : sig.Distinct) {n : Nat} {s : Quality} {τ : Nest NestLeaf}
    {A : Term 0 []} {F : TermRel} (h : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F)
    (hτ : Nest.All
      (fun x => NestRel sig ι n (fun m _ => levelRel sig ι m) .type .plain x.1 x.2) τ)
    (hA : (∃ νs, τ = .inst νs) → ∃ κ₁ : Universe 0, κ₁.quality ≤ s ∧ κ₁.level.closedValue ≤ n ∧
      ValidEqTerm₀ sig ι A A (.sort κ₁)) (t u : Term 0 []) :
    F t u ↔ ValidEqTerm₀ sig ι t u A := by
  obtain ⟨_, _, h'⟩ := h.plain_of_leaves hd hτ hA
  refine (levelRel_nest_agree hd h hτ h' t u).trans ?_
  cases h' with
  | plain hc hF => exact ⟨hF.validEqTerm hd hc, hF.of_validEqTerm hc⟩

theorem TelRel.of_eqSubst {n : Nat} {s : Quality} :
    {ps : List Parameter} → {Θ : Telescope 0 [] ps} → {S : FieldsRel} →
      {rs : Nat → Nest NestLeaf} →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S →
      Θ.NestHeads sig ι n s (fun i => ∃ νs, rs i = .inst νs) →
      (∀ i, Nest.All
        (fun x => NestRel sig ι n (fun m _ => levelRel sig ι m) .type .plain x.1 x.2)
        (rs i)) →
      (ts us : Args 0 [] ps) →
      EqSubst sig ι (Context.empty.append Θ) ts.toSubst us.toSubst → S ts.terms us.terms
  | [], .nil, _, _, .nil, _, _, .nil, .nil, _ => trivial
  | _ :: ps, .cons q p A Θ, _, _, h', hH, hτ, .cons t ts, .cons u us, h => by
    obtain ⟨ht, hts⟩ := EqSubst.args_cons_iff.1 h
    have hd : sig.Distinct := ht.1.1
    have htt := ht.trans ht.symm
    rw [Telescope.NestHeads] at hH
    cases h' with
    | cons hA hF G hG _ _ =>
      have hFtu := hF.of_validEqTerm hA ht
      have hFp := FieldRel.isPer hd (levelRel_isPer_lt hd _) hF
      exact ⟨hFtu, TelRel.of_eqSubst (hG t (hFp.left hFtu)) (hH.2 t htt)
        (fun i => hτ (i + 1)) ts us hts⟩
    | nested hrs hF G hG =>
      exact ⟨(hF.validEqTerm_iff hd (hτ 0) hH.1 t u).2 ht, TelRel.of_eqSubst (hG t) (hH.2 t htt)
        (fun i => hτ (i + 1)) ts us hts⟩

theorem TelRel.to_eqSubst (hd : sig.Distinct) {n : Nat} {s : Quality} :
    {ps : List Parameter} → {Θ : Telescope 0 [] ps} → {S : FieldsRel} →
      {rs : Nat → Nest NestLeaf} →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S →
      Θ.NestHeads sig ι n s (fun i => ∃ νs, rs i = .inst νs) →
      (∀ i, Nest.All
        (fun x => NestRel sig ι n (fun m _ => levelRel sig ι m) .type .plain x.1 x.2)
        (rs i)) →
      (ts us : Terms 0 []) → S ts us →
        ∃ ts' us' : Args 0 [] ps, ts'.terms = ts ∧ us'.terms = us ∧
          EqSubst sig ι (Context.empty.append Θ) ts'.toSubst us'.toSubst
  | [], .nil, _, _, .nil, _, _, .nil, .nil, _ =>
    ⟨.nil, .nil, rfl, rfl, (EqSubst.empty_iff _ _).2 trivial⟩
  | [], .nil, _, _, .nil, _, _, .nil, .cons .., h => nomatch h
  | [], .nil, _, _, .nil, _, _, .cons .., _, h => nomatch h
  | _ :: ps, .cons q p A Θ, _, _, h', hH, hτ, ts₀, us₀, hS => by
    have key : ∀ t u (ts us : Terms 0 []) (htu : ValidEqTerm₀ sig ι t u A),
        (∃ ts' us' : Args 0 [] ps, ts'.terms = ts ∧ us'.terms = us ∧
          EqSubst sig ι (Context.empty.append (Θ.subst₀ (Subst₀.single t))) ts'.toSubst
            us'.toSubst) →
        ∃ ts' us' : Args 0 [] (_ :: ps), ts'.terms = .cons t ts ∧ us'.terms = .cons u us ∧
          EqSubst sig ι (Context.empty.append (.cons q p A Θ)) ts'.toSubst us'.toSubst := by
      intro t u ts us htu ⟨ts', us', h₁, h₂, hτ⟩
      subst h₁ h₂
      exact ⟨.cons t ts', .cons u us', rfl, rfl, EqSubst.args_cons_iff.2 ⟨htu, hτ⟩⟩
    rw [Telescope.NestHeads] at hH
    cases h' with
    | cons hA hF G hG _ _ =>
      match ts₀, us₀, hS with
      | .nil, _, h => exact h.elim
      | .cons _ _, .nil, h => exact h.elim
      | .cons t ts, .cons u us, ⟨htu, hts⟩ =>
        have hFp := FieldRel.isPer hd (levelRel_isPer_lt hd _) hF
        have hv := hF.validEqTerm hd hA htu
        exact key t u ts us hv (TelRel.to_eqSubst hd (hG t (hFp.left htu))
          (hH.2 t (hv.trans hv.symm)) (fun i => hτ (i + 1)) ts us hts)
    | nested hrs hF G hG =>
      match ts₀, us₀, hS with
      | .nil, _, h => exact h.elim
      | .cons _ _, .nil, h => exact h.elim
      | .cons t ts, .cons u us, ⟨htu, hts⟩ =>
        have hv : ValidEqTerm₀ sig ι t u A := (hF.validEqTerm_iff hd (hτ 0) hH.1 t u).1 htu
        exact key t u ts us hv (TelRel.to_eqSubst hd (hG t) (hH.2 t (hv.trans hv.symm))
          (fun i => hτ (i + 1)) ts us hts)

theorem TelRel.to_eqSubst_plain (hd : sig.Distinct) {n : Nat} {s : Quality} {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {S : FieldsRel}
    (h : TelRel sig ι n (fun m _ => levelRel sig ι m) s (fun _ => .plain) Θ S)
    (ts us : Terms 0 []) (hS : S ts us) :
    ∃ ts' us' : Args 0 [] ps, ts'.terms = ts ∧ us'.terms = us ∧
      EqSubst sig ι (Context.empty.append Θ) ts'.toSubst us'.toSubst :=
  h.to_eqSubst hd (Telescope.nestHeads_of_not _ fun _ ⟨_, h⟩ => nomatch h) (fun _ => .plain) ts us
    hS

/-- The terms `ts₁` and `ts₂` of fields are related by `Q D` at each recursive field of the type `D`
that the types `rs` of the block mark. -/
def Terms.RecRel (Q : Name → TermRel) : List (Option Name) → Terms 0 [] → Terms 0 [] → Prop
  | some D :: rs, .cons t₁ ts₁, .cons t₂ ts₂ => Q D t₁ t₂ ∧ Terms.RecRel Q rs ts₁ ts₂
  | none :: rs, .cons _ ts₁, .cons _ ts₂ => Terms.RecRel Q rs ts₁ ts₂
  | [], _, _ | _ :: _, .nil, _ | _ :: _, .cons _ _, .nil => True

theorem TelRel.recRel (hd : sig.Distinct) {n : Nat} {s : Quality} {Rf : Name → TermRel} :
    {ps : List Parameter} → {Θ : Telescope 0 [] ps} → {S : FieldsRel} →
      {rs' : Nat → Nest NestLeaf} →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s rs' Θ S → (rs : List (Option Name)) →
      (∀ i D, rs[i]?.join = some D → ∃ T, rs' i = .direct (T, Rf D)) →
      (ts us : Terms 0 []) → S ts us →
        Terms.RecRel Rf rs ts us
  | [], .nil, _, _, .nil, rs, _, .nil, .nil, _ => by
    cases rs with
    | nil => trivial
    | cons o _ => cases o <;> trivial
  | [], .nil, _, _, .nil, _, _, .nil, .cons .., h => nomatch h
  | [], .nil, _, _, .nil, _, _, .cons .., _, h => nomatch h
  | _ :: ps, .cons q p A Θ, _, rs', h', rs, hrs, ts₀, us₀, hS => by
    have htail : ∀ i D, rs.tail[i]?.join = some D → ∃ T, rs' (i + 1) = .direct (T, Rf D) :=
      fun i D h => hrs (i + 1) D (by
        cases rs with
        | nil => exact nomatch h
        | cons _ _ => exact h)
    cases h' with
    | cons hA hF G hG _ hrs₀ =>
      match ts₀, us₀, hS with
      | .nil, _, h => exact h.elim
      | .cons _ _, .nil, h => exact h.elim
      | .cons t ts, .cons u us, ⟨htu, hts⟩ =>
        have hFp := FieldRel.isPer hd (levelRel_isPer_lt hd _) hF
        have ih := TelRel.recRel hd (hG t (hFp.left htu)) rs.tail htail ts us hts
        match rs, hrs with
        | [], _ => trivial
        | none :: _, _ => exact ih
        | some D :: _, hrs =>
          obtain ⟨_, hR⟩ := hrs 0 D rfl
          exact nomatch hR.symm.trans hrs₀
    | nested hrs₀ hF G hG =>
      match ts₀, us₀, hS with
      | .nil, _, h => exact h.elim
      | .cons _ _, .nil, h => exact h.elim
      | .cons t ts, .cons u us, ⟨htu, hts⟩ =>
        have ih := TelRel.recRel hd (hG t) rs.tail htail ts us hts
        match rs, hrs with
        | [], _ => trivial
        | none :: _, _ => exact ih
        | some D :: _, hrs =>
          obtain ⟨_, hR⟩ := hrs 0 D rfl
          rw [hR] at hF
          cases hF with
          | direct _ _ => exact ⟨htu, ih⟩

/-- The terms `ts₁` and `ts₂` of the fields of the closed telescope `Θ`, whose nestings are `λ̄`,
are related, at each field whose nesting has a position, by an equality that the graph of the
nestings of the sort of the quality `s` at the level `n` gives the type of the field, at the terms
`ts₁` of the fields before it, where `L` gives each type of the block its closed instance and the
relation of its terms. -/
def Terms.NestedRel (sig : Signature) (ι : Interpretation) (n : Nat) (s : Quality)
    (L : Name → NestLeaf) :
    List (Nest Name) → {ps : List Parameter} → Telescope 0 [] ps → Terms 0 [] → Terms 0 [] → Prop
  | ν :: ns, _ :: _, .cons _ _ A Θ, .cons t₁ ts₁, .cons t₂ ts₂ =>
    (ν ≠ .plain → ∃ F, NestRel sig ι n (fun m _ => levelRel sig ι m) s (ν.map L) A F ∧ F t₁ t₂) ∧
      Terms.NestedRel sig ι n s L ns (Θ.subst₀ (Subst₀.single t₁)) ts₁ ts₂
  | _, _, _, _, _ => True

theorem TelRel.nestedRel (hd : sig.Distinct) {n : Nat} {s : Quality} {L : Name → NestLeaf} :
    {ps : List Parameter} → {Θ : Telescope 0 [] ps} → {S : FieldsRel} →
      {rs' : Nat → Nest NestLeaf} →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s rs' Θ S → (ns : List (Nest Name)) →
      (∀ i, rs' i = ((ns[i]?).getD .plain).map L) →
      (ts us : Terms 0 []) → S ts us →
        Terms.NestedRel sig ι n s L ns Θ ts us
  | [], .nil, _, _, .nil, ns, _, ts, us, _ => by
    cases ns <;> cases ts <;> cases us <;> trivial
  | _ :: ps, .cons q p A Θ, _, rs', h', ns, hrs, ts₀, us₀, hS => by
    have htail : ∀ i, rs' (i + 1) = ((ns.tail[i]?).getD .plain).map L := fun i => by
      rw [hrs (i + 1)]
      cases ns <;> rfl
    cases h' with
    | cons hA hF G hG _ hrs₀ =>
      match ts₀, us₀, hS with
      | .nil, _, h => exact h.elim
      | .cons _ _, .nil, h => exact h.elim
      | .cons t ts, .cons u us, ⟨htu, hts⟩ =>
        have hFp := FieldRel.isPer hd (levelRel_isPer_lt hd _) hF
        have ih := TelRel.nestedRel hd (L := L) (hG t (hFp.left htu)) ns.tail
          htail ts us hts
        match ns, hrs with
        | [], _ => trivial
        | ν :: _, hrs =>
          refine ⟨fun hν => ?_, ih⟩
          have h0 := (hrs 0).symm.trans hrs₀
          cases ν with
          | plain => exact absurd rfl hν
          | direct _ => exact nomatch h0
          | inst _ => exact nomatch h0
    | nested hrs₀ hF G hG =>
      match ts₀, us₀, hS with
      | .nil, _, h => exact h.elim
      | .cons _ _, .nil, h => exact h.elim
      | .cons t ts, .cons u us, ⟨htu, hts⟩ =>
        have ih := TelRel.nestedRel hd (L := L) (hG t) ns.tail htail ts us hts
        match ns, hrs with
        | [], _ => trivial
        | ν :: _, hrs => exact ⟨fun _ => ⟨_, (hrs 0) ▸ hF, htu⟩, ih⟩

theorem TelRel.eqSubst_iff (hd : sig.Distinct) {n : Nat} {s : Quality} {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {S : FieldsRel} {rs : Nat → Nest NestLeaf}
    (h : TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S)
    (hH : Θ.NestHeads sig ι n s (fun i => ∃ νs, rs i = .inst νs))
    (hτ : ∀ i, Nest.All
      (fun x => NestRel sig ι n (fun m _ => levelRel sig ι m) .type .plain x.1 x.2) (rs i))
    (ts us : Args 0 [] ps) :
    S ts.terms us.terms ↔ EqSubst sig ι (Context.empty.append Θ) ts.toSubst us.toSubst :=
  ⟨fun hS => by
    obtain ⟨ts', us', h₁, h₂, hE⟩ := h.to_eqSubst hd hH hτ _ _ hS
    rw [Args.terms_inj h₁, Args.terms_inj h₂] at hE
    exact hE,
  h.of_eqSubst hH hτ ts us⟩

theorem TelRel.eqSubst_iff_plain (hd : sig.Distinct) {n : Nat} {s : Quality} {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {S : FieldsRel}
    (h : TelRel sig ι n (fun m _ => levelRel sig ι m) s (fun _ => .plain) Θ S)
    (ts us : Args 0 [] ps) :
    S ts.terms us.terms ↔ EqSubst sig ι (Context.empty.append Θ) ts.toSubst us.toSubst :=
  h.eqSubst_iff hd (Telescope.nestHeads_of_not _ fun _ ⟨_, h⟩ => nomatch h) (fun _ => .plain) ts us

/-- The result type of a destructor of the sort `κ₁`, at the two substitutions of its scope and at
equal arguments, computes only to types of sorts of the quality of `κ₁`. -/
theorem ValidEqTerm₀.isTypeOfSort_atArgs (hd : sig.Distinct) {m : Nat} {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {SΘ : FieldsRel}
    (hT₁ : TelRel sig ι m (fun k _ => levelRel sig ι k) .type (fun _ => .plain) Θ SΘ) {Γ : Scope}
    {B : Term 0 (Γ.extend ps.length)} {θ₁ θ₂ : Subst 0 [] Γ} {κ₁ : Universe 0}
    (hB : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append Θ) τ₁ τ₂ →
      ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))
        (.sort κ₁)) :
    (∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v,
      Computesι sig ι (B.subst (Subst.append θ₁ ts.toSubst)) v →
        ∃ k, v.IsTypeOfSort sig κ₁.quality k) ∧
    ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms → ∀ v,
      Computesι sig ι (B.subst (Subst.append θ₂ ts.toSubst)) v →
        ∃ k, v.IsTypeOfSort sig κ₁.quality k :=
  ⟨fun ts hts => (hB _ _ ((TelRel.eqSubst_iff_plain hd hT₁ ts ts).1 hts)).computes_isTypeOfSort,
    fun ts hts =>
      (hB _ _ ((TelRel.eqSubst_iff_plain hd hT₁ ts ts).1 hts)).symm.computes_isTypeOfSort⟩

theorem FieldRel.atArgs_head (hd : sig.Distinct) {m n : Nat} {s : Quality} {ps : List Parameter}
    {Θ : Telescope 0 [] ps} {SΘ : FieldsRel}
    (hT₁ : TelRel sig ι m (fun k _ => levelRel sig ι k) .type (fun _ => .plain) Θ SΘ) {Γ : Scope}
    {B : Term 0 (Γ.extend ps.length)} {θ₁ θ₂ : Subst 0 [] Γ} {κ₁ : Universe 0}
    (hq : κ₁.quality ≤ s) (hn : κ₁.level.closedValue ≤ n)
    (hB : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append Θ) τ₁ τ₂ →
      ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))
        (.sort κ₁)) :
    (∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      (∃ v, Computesι sig ι (B.subst (Subst.append θ₁ ts.toSubst)) v) ∧
      ∀ v, Computesι sig ι (B.subst (Subst.append θ₁ ts.toSubst)) v →
        FieldRel sig ι n (fun k _ => levelRel sig ι k) s v
          (FieldRel.atArgs sig ι n s (fun ts => B.subst (Subst.append θ₁ ts.toSubst)) ts.terms)) ∧
    (∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      (∃ v, Computesι sig ι (B.subst (Subst.append θ₂ ts.toSubst)) v) ∧
      ∀ v, Computesι sig ι (B.subst (Subst.append θ₂ ts.toSubst)) v →
        FieldRel sig ι n (fun k _ => levelRel sig ι k) s v
          (FieldRel.atArgs sig ι n s (fun ts => B.subst (Subst.append θ₁ ts.toSubst)) ts.terms)) ∧
    (∀ ts us, SΘ ts us → ∀ t u,
      FieldRel.atArgs sig ι n s (fun ts => B.subst (Subst.append θ₁ ts.toSubst)) ts t u ↔
        FieldRel.atArgs sig ι n s (fun ts => B.subst (Subst.append θ₁ ts.toSubst)) us t u) ∧
    ∀ f₁ f₂, AbstractionRel SΘ
        (FieldRel.atArgs sig ι n s (fun ts => B.subst (Subst.append θ₁ ts.toSubst))) f₁ f₂ →
      ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append Θ) τ₁ τ₂ →
        ValidEqTerm₀ sig ι (f₁.subst τ₁) (f₂.subst τ₂) (B.subst (Subst.append θ₁ τ₁)) := by
  have ih := levelRel_isPer_lt (ι := ι) hd n
  have hT := TelRel.eqSubst_iff_plain hd hT₁
  have hSp := TelRel.isPer hd (levelRel_isPer_lt hd m) (fun _ => .plain) hT₁
  have equal_type_has_eq : ∀ (ts : Args 0 [] ps) (A : Term 0 []),
      ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ ts.toSubst)) A (.sort κ₁) →
      (∃ v, Computesι sig ι (B.subst (Subst.append θ₁ ts.toSubst)) v) ∧
      (∀ v, Computesι sig ι (B.subst (Subst.append θ₁ ts.toSubst)) v →
        FieldRel sig ι n (fun k _ => levelRel sig ι k) s v
          (FieldRel.atArgs sig ι n s (fun ts => B.subst (Subst.append θ₁ ts.toSubst)) ts.terms)) ∧
      ∀ v, Computesι sig ι A v → FieldRel sig ι n (fun k _ => levelRel sig ι k) s v
        (FieldRel.atArgs sig ι n s (fun ts => B.subst (Subst.append θ₁ ts.toSubst)) ts.terms) :=
    fun ts A hA => by
      obtain ⟨w₁, w₂, F₀, hw₁, hw₂, hF₁, hF₂, -⟩ := hA.fieldRel hq hn
      rw [FieldRel.atArgs_eq hd ih hw₁ hF₁]
      exact ⟨⟨w₁, hw₁⟩, fun v hv => (Computesι.det hd hw₁ hv) ▸ hF₁,
        fun v hv => (Computesι.det hd hw₂ hv) ▸ hF₂⟩
  have results_equal : ∀ ts us : Args 0 [] ps, SΘ ts.terms us.terms →
      ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ ts.toSubst))
        (B.subst (Subst.append θ₁ us.toSubst)) (.sort κ₁) := fun ts us hts =>
    have huu := hSp.right hts
    (hB _ _ ((hT ts us).1 hts)).trans (hB _ _ ((hT us us).1 huu)).symm
  refine ⟨fun ts hts => ⟨(equal_type_has_eq ts _ (results_equal ts ts hts)).1,
      (equal_type_has_eq ts _ (results_equal ts ts hts)).2.1⟩,
    fun ts hts => ?_, fun ts us hts t u => ?_, fun f₁ f₂ hf τ₁ τ₂ hτ => ?_⟩
  · have h := equal_type_has_eq ts _ (hB _ _ ((hT ts ts).1 hts))
    obtain ⟨w₁, w₂, -, -, hw₂, -⟩ := (hB _ _ ((hT ts ts).1 hts)).fieldRel hq hn
    exact ⟨⟨w₂, hw₂⟩, h.2.2⟩
  · obtain ⟨ts', us', rfl, rfl, -⟩ := hT₁.to_eqSubst_plain hd _ _ hts
    have huu := hSp.right hts
    obtain ⟨⟨w', hw'⟩, -⟩ := equal_type_has_eq us' _ (results_equal us' us' huu)
    rw [FieldRel.atArgs_eq hd ih (ts := us') hw'
      ((equal_type_has_eq ts' _ (results_equal ts' us' hts)).2.2 w' hw')]
  · obtain ⟨ts, rfl⟩ := Subst.exists_args ps @τ₁
    obtain ⟨us, rfl⟩ := Subst.exists_args ps @τ₂
    have hts := (hT ts us).2 hτ
    have htt := hSp.left hts
    obtain ⟨⟨w, hw⟩, hF, -⟩ := equal_type_has_eq ts _ (results_equal ts ts htt)
    exact (hF w hw).validEqTerm hd hw (hf _ _ hts)

theorem RunFieldRel.atArgs_head (hd : sig.Distinct) (P : Program) {m n : Nat}
    {ps : List Parameter} {Θ : Telescope 0 [] ps} {SΘ : FieldsRel}
    (hT₁ : TelRel sig ι m (fun k _ => levelRel sig ι k) .type (fun _ => .plain) Θ SΘ) {Γ : Scope}
    {B : Term 0 (Γ.extend ps.length)} {θ₁ θ₂ : Subst 0 [] Γ} {κ₁ : Universe 0}
    (hn : κ₁.level.closedValue ≤ n)
    (hB : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append Θ) τ₁ τ₂ →
      ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))
        (.sort κ₁)) :
    (∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      ∀ v, Computesι sig ι (B.subst (Subst.append θ₁ ts.toSubst)) v →
        RunFieldRel sig ι P n (fun k _ => levelRel sig ι k) v
          (RunFieldRel.atArgs sig ι P n (fun ts => B.subst (Subst.append θ₁ ts.toSubst))
            ts.terms)) ∧
    ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
      ∀ v, Computesι sig ι (B.subst (Subst.append θ₂ ts.toSubst)) v →
        RunFieldRel sig ι P n (fun k _ => levelRel sig ι k) v
          (RunFieldRel.atArgs sig ι P n (fun ts => B.subst (Subst.append θ₁ ts.toSubst))
            ts.terms) := by
  have ihm := levelRel_isPer_lt (ι := ι) hd n
  have ih : ∀ k, k < n → RunLevelRel.Unique ((levelRel sig ι k).run P) :=
    levelRel_run_unique_lt hd _
  have hT := TelRel.eqSubst_iff_plain hd hT₁
  have hrun : ∀ (ts : Args 0 [] ps) (A : Term 0 []),
      ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ ts.toSubst)) A (.sort κ₁) →
      (∀ v, Computesι sig ι (B.subst (Subst.append θ₁ ts.toSubst)) v →
        RunFieldRel sig ι P n (fun k _ => levelRel sig ι k) v
          (RunFieldRel.atArgs sig ι P n (fun ts => B.subst (Subst.append θ₁ ts.toSubst))
            ts.terms)) ∧
      ∀ v, Computesι sig ι A v → RunFieldRel sig ι P n (fun k _ => levelRel sig ι k) v
        (RunFieldRel.atArgs sig ι P n (fun ts => B.subst (Subst.append θ₁ ts.toSubst))
          ts.terms) :=
    fun ts A hA => by
      obtain ⟨w₁, w₂, R₀, hw₁, hw₂, hR₁, hR₂⟩ := hA.runFieldRel P hn
      rw [RunFieldRel.atArgs_eq hd ihm ih hw₁ hR₁]
      exact ⟨fun v hv => (Computesι.det hd hw₁ hv) ▸ hR₁,
        fun v hv => (Computesι.det hd hw₂ hv) ▸ hR₂⟩
  exact ⟨fun ts hts => (hrun ts _ ((hB _ _ ((hT ts ts).1 hts)).trans
      (hB _ _ ((hT ts ts).1 hts)).symm)).1,
    fun ts hts => (hrun ts _ (hB _ _ ((hT ts ts).1 hts))).2⟩

/-! ## Instances

An instance of a declared type is a type of the sort of its declaration, whose fields are those of
its declaration at its levels and its arguments.
The meaning of the declaration makes them closed telescopes equal in this sort for equal arguments,
which the graph of the sort gives the same equality of their terms, so that equal arguments give
instances with the same equality of their canonical terms, or the same truth.
The instance at levels of the same values then follows as for the constants. -/

theorem ValidEqTerm₀.ofUniv (hd : sig.Distinct) {t u v w : Term 0 []} {l : Level 0} {R : TermRel}
    (ht : Computesι sig ι t v) (hu : Computesι sig ι u w)
    (hv : (levelRel sig ι l.closedValue).univ v R) (hw : (levelRel sig ι l.closedValue).univ w R)
    (hr : ∀ P, ∃ Q, (levelRel sig ι l.closedValue).run P v Q ∧
      (levelRel sig ι l.closedValue).run P w Q) :
    ValidEqTerm₀ sig ι t u (.sort ⟨.type, l⟩) := by
  have hU := HasEq.univ (sig := sig) (ι := ι) (l.closedValue + 1)
    (levelRel_univ_iff.2 (.univ (l := l) rfl rfl))
  exact ⟨⟨hd, _, _, _, (Whnf.sort _).computes, (Whnf.sort _).computes, hU, hU, fun _ _ => .rfl⟩,
    fun _ => ⟨_, _, _, _, (Whnf.sort _).computes, ht, hu, hU, ⟨R, hv, hw⟩, hr⟩,
    fun hP => absurd hP not_computesToProp_sort⟩

theorem ValidEqTerm₀.ofProp (hd : sig.Distinct) {t u v w : Term 0 []} {l : Level 0} {b : Prop}
    (ht : Computesι sig ι t v) (hu : Computesι sig ι u w)
    (hv : (levelRel sig ι l.closedValue).prop v b) (hw : (levelRel sig ι l.closedValue).prop w b) :
    ValidEqTerm₀ sig ι t u (.sort ⟨.prop, l⟩) := by
  have hU : HasEq sig ι (.sort ⟨.prop, l⟩)
      (fun P Q => ∃ b₁ b₂, (levelRel sig ι l.closedValue).prop P b₁ ∧
        (levelRel sig ι l.closedValue).prop Q b₂ ∧ (b₁ ↔ b₂)) :=
    .univ (l.closedValue + 1) (levelRel_univ_iff.2 (.prop rfl rfl))
  exact ⟨⟨hd, _, _, _, (Whnf.sort _).computes, (Whnf.sort _).computes, hU, hU, fun _ _ => .rfl⟩,
    fun _ => ⟨_, _, _, _, (Whnf.sort _).computes, ht, hu, hU, b, b, hv, hw, .rfl⟩,
    fun hP => absurd hP not_computesToProp_sort⟩

theorem ValidTypeDeclaration.fieldsRel (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)}
    {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst) :
    ∃ S : (Name → TermRel) → Constructor decl.sorts decl.grades decl.levels decl.scope → FieldsRel,
      ∀ Rf, ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
        TelRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
          (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map
            fun D => (.inst D qs ls ps as₁, Rf D))
          (c.fieldsAt hqp.inst (ls.getFin hl) as₁) (S Rf c) ∧
        TelRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
          (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map
            fun D => (.inst D qs ls ps as₂, Rf D))
          (c.fieldsAt hqp.inst (ls.getFin hl) as₂) (S Rf c) ∧
        ((∀ D ∈ decl.names, NestRel sig ι
            (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
            (fun m _ => levelRel sig ι m) .type .plain (.inst D qs ls ps as₁) (Rf D)) →
          (∀ D ∈ decl.names, ValidEqTerm₀ sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂)
            (.sort (decl.sortAt hqp.inst (ls.getFin hl)))) →
          (∀ ts us : Args 0 [] (c.params hqp.inst),
            S Rf c ts.terms us.terms ↔ EqSubst sig ι
              (Context.empty.append (c.fieldsAt hqp.inst (ls.getFin hl) as₁))
              ts.toSubst us.toSubst) ∧
          ∀ fs₁ fs₂, S Rf c fs₁ fs₂ → ∃ ts us : Args 0 [] (c.params hqp.inst),
            ts.terms = fs₁ ∧ us.terms = fs₂ ∧ EqSubst sig ι
              (Context.empty.append (c.fieldsAt hqp.inst (ls.getFin hl) as₁))
              ts.toSubst us.toSubst) := by
  let S : (Name → TermRel) → Constructor decl.sorts decl.grades decl.levels decl.scope →
      FieldsRel := fun Rf => Math.Rel₂.ofGraph fun c S' =>
    TelRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
      (fun i => ((c.fields hqp.inst).nestAt decl.names i).map
        fun D => (.inst D qs ls ps as₁, Rf D))
      (c.fieldsAt hqp.inst (ls.getFin hl) as₁) S'
  refine ⟨S, fun Rf T hT c hc => ?_⟩
  have hF := hv.fieldsAtClosedLevels hqp hl hadm has T hT c hc
  have hdir : ∀ i D, (c.fields hqp.inst).nestAt decl.names i = .direct D →
      (∃ k, (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
          fun i => (ls.getFin hl i).closedValue).subst as₁.toSubst).IsTypeOfSort sig
        (decl.sort hqp.inst).quality k) ∧
      ∃ k, (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
          fun i => (ls.getFin hl i).closedValue).subst as₂.toSubst).IsTypeOfSort sig
        (decl.sort hqp.inst).quality k := fun i D hr => by
    have hD := Telescope.nestAt_all decl.names (c.fields hqp.inst) i
    rw [hr] at hD
    cases hD with
    | direct hD =>
      exact ⟨TypeDeclaration.blockInstance_atLevels_subst_isTypeOfSort hdecl hqp hl _ hD,
        TypeDeclaration.blockInstance_atLevels_subst_isTypeOfSort hdecl hqp hl _ hD⟩
  obtain ⟨S', h₁, h₂⟩ := hF.telRel hd Rf hdir
  have h₁' := TelRel.fieldsAt_of_atLevels hd h₁
  have h₂' := TelRel.fieldsAt_of_atLevels hd h₂
  have hS : S Rf c = S' := Math.Rel₂.ofGraph_eq h₁' fun _ h' =>
    TelRel.unique hd (levelRel_isPer_lt hd _) h' _ _ h₁'
  rw [hS]
  refine ⟨h₁', h₂', fun hRf hI => ?_⟩
  have positions_hold_block : ∀ i, Nest.All
      (fun x : NestLeaf => NestRel sig ι
        (((decl.sort hqp.inst).atLevels
          fun i => (ls.getFin hl i).closedValue).level.closedValue)
        (fun m _ => levelRel sig ι m) .type .plain x.1 x.2)
      (((c.fields hqp.inst).nestAt decl.names i).map fun D =>
        (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
          fun i => (ls.getFin hl i).closedValue).subst as₁.toSubst, Rf D)) := fun i =>
    Nest.All.map_rel₃ (fun D hD => decl.sort_atLevels_closedValue hqp hl ▸
        NestRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) (hRf D hD)
          (decl.blockInstance_atLevels_subst hqp hl as₁ D).symm .plain)
      (Telescope.nestAt_all decl.names _ i)
  have nested_in_sort := hF.nestHeads fun D hD => (hI D hD).blockInstance_atLevels_sort hqp hl
  refine ⟨fun ts us => (TelRel.eqSubst_iff hd h₁
    (nested_in_sort.imp fun _ h => h.elim fun _ h => Nest.map_eq_inst h) positions_hold_block
      ts us).trans
      (c.eqSubst_fields_atLevels hqp hl as₁),
    fun fs₁ fs₂ hs => ?_⟩
  obtain ⟨ts, us, rfl, rfl, hts⟩ := TelRel.to_eqSubst hd h₁
    (nested_in_sort.imp fun _ h => h.elim fun _ h => Nest.map_eq_inst h) positions_hold_block
    fs₁ fs₂ hs
  exact ⟨ts, us, rfl, rfl, (c.eqSubst_fields_atLevels hqp hl as₁).1 hts⟩

theorem ValidTypeDeclaration.runUnivRel (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst)
    (hs : (decl.sort hqp.inst).quality = .type) (P : Program) :
    ∃ S : (Name → RunRel) → Constructor decl.sorts decl.grades decl.levels decl.scope →
        RunFieldsRel,
      (∀ X, ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
        RunTelRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
          (fun m _ => levelRel sig ι m)
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map
            fun D' => (.inst D' qs ls ps as₁, (X D').computed sig ι))
          (c.fieldsAt hqp.inst (ls.getFin hl) as₁) (S X c)) ∧
      ∀ T ∈ decl.dataTypes,
        RunUnivRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
          (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₁)
          (DataType.runBlockRel sig hqp.inst decl.dataTypes S T.name) ∧
        RunUnivRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
          (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₂)
          (DataType.runBlockRel sig hqp.inst decl.dataTypes S T.name) := by
  have ih : ∀ m, m < (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue →
      RunLevelRel.Unique ((levelRel sig ι m).run P) := levelRel_run_unique_lt hd _
  let S : (Name → RunRel) → Constructor decl.sorts decl.grades decl.levels decl.scope →
      RunFieldsRel := fun X => Math.Rel₃.ofGraph fun c S' =>
    RunTelRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m)
      (fun i => ((c.fields hqp.inst).nestAt decl.names i).map
        fun D' => (.inst D' qs ls ps as₁, (X D').computed sig ι))
      (c.fieldsAt hqp.inst (ls.getFin hl) as₁) S'
  have hS : ∀ X, ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
      RunTelRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m)
        (fun i => ((c.fields hqp.inst).nestAt decl.names i).map
          fun D' => (.inst D' qs ls ps as₁, (X D').computed sig ι))
        (c.fieldsAt hqp.inst (ls.getFin hl) as₁) (S X c) ∧
      RunTelRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m)
        (fun i => ((c.fields hqp.inst).nestAt decl.names i).map
          fun D' => (.inst D' qs ls ps as₂, (X D').computed sig ι))
        (c.fieldsAt hqp.inst (ls.getFin hl) as₂) (S X c) := fun X T hT c hc => by
    obtain ⟨S', h₁, h₂⟩ := (hv.fieldsAtClosedLevels hqp hl hadm has T hT c hc).runTelRel hd P hs
      fun D' => (X D').computed sig ι
    have h₁' := RunTelRel.fieldsAt_of_atLevels hd h₁
    have h₂' := RunTelRel.fieldsAt_of_atLevels hd h₂
    have hSS : S X c = S' := Math.Rel₃.ofGraph_eq h₁' fun _ h' =>
      RunTelRel.congr hd (levelRel_isPer_lt hd _) ih h' _ _ h₁'
        (fun _ => Nest.rel₃_refl (fun _ _ _ _ => .rfl) _)
    rw [hSS]
    exact ⟨h₁', h₂'⟩
  exact ⟨S, fun X T hT c hc => (hS X T hT c hc).1, fun T hT =>
    ⟨.data ⟨hdecl, hT, rfl⟩ hqp hl rfl hs rfl S fun X T' hT' c hc => (hS X T' hT' c hc).1,
      .data ⟨hdecl, hT, rfl⟩ hqp hl rfl hs rfl S fun X T' hT' c hc => (hS X T' hT' c hc).2⟩⟩

theorem ValidTypeDeclaration.univRel (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst)
    (hs : (decl.sort hqp.inst).quality = .type) :
    ∃ S : (Name → TermRel) → Constructor decl.sorts decl.grades decl.levels decl.scope → FieldsRel,
      (∀ T ∈ decl.dataTypes,
        UnivRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
          (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₁)
          (DataType.blockRel decl.dataTypes S T.name) ∧
        UnivRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
          (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₂)
          (DataType.blockRel decl.dataTypes S T.name)) ∧
      (∀ T ∈ decl.dataTypes, ∀ a b, (DataType.blockRel decl.dataTypes S T.name).computed sig ι a b →
        ValidEqTerm₀ sig ι a b (.inst T.name qs ls ps as₁)) ∧
      DataType.BlockMono decl.dataTypes S ∧
      (∀ X, ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors, ∀ ts us, S X c ts us →
        Terms.RecRel (fun D => (X D).computed sig ι)
          ((c.fields hqp.inst).recursion decl.names) ts us) ∧
      (∀ X, ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors, ∀ ts us, S X c ts us →
        Terms.NestedRel sig ι
          (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue .type
          (fun D => (.inst D qs ls ps as₁, (X D).computed sig ι))
          ((c.fields hqp.inst).nest decl.names)
          (c.fieldsAt hqp.inst (ls.getFin hl) as₁) ts us) ∧
      ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
        (∀ ts us : Args 0 [] (c.params hqp.inst),
          S (DataType.blockRel decl.dataTypes S) c ts.terms us.terms ↔ EqSubst sig ι
            (Context.empty.append (c.fieldsAt hqp.inst (ls.getFin hl) as₁))
            ts.toSubst us.toSubst) ∧
        (∀ fs₁ fs₂, S (DataType.blockRel decl.dataTypes S) c fs₁ fs₂ →
          ∃ ts us : Args 0 [] (c.params hqp.inst), ts.terms = fs₁ ∧ us.terms = fs₂ ∧
            EqSubst sig ι
              (Context.empty.append (c.fieldsAt hqp.inst (ls.getFin hl) as₁))
              ts.toSubst us.toSubst) ∧
        ∀ fs₁ fs₂, S (DataType.blockRel decl.dataTypes S) c fs₁ fs₂ →
          S (DataType.blockRel decl.dataTypes S) c fs₁ fs₁ := by
  obtain ⟨S₀, hS₀⟩ := ValidTypeDeclaration.fieldsRel hd hdecl hv hqp hl hadm has
  have ih := levelRel_isPer_lt (ι := ι) hd
    (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
  let S : (Name → TermRel) → Constructor decl.sorts decl.grades decl.levels decl.scope →
      FieldsRel := fun X => S₀ fun D => (X D).computed sig ι
  have hU : ∀ T ∈ decl.dataTypes,
      UnivRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₁)
        (DataType.blockRel decl.dataTypes S T.name) ∧
      UnivRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₂)
        (DataType.blockRel decl.dataTypes S T.name) := fun T hT =>
    ⟨.data ⟨hdecl, hT, rfl⟩ hqp hl rfl hs rfl S fun X T' hT' c hc => hs ▸ (hS₀ _ T' hT' c hc).1,
      .data ⟨hdecl, hT, rfl⟩ hqp hl rfl hs rfl S fun X T' hT' c hc =>
        hs ▸ (hS₀ _ T' hT' c hc).2.1⟩
  have hmono : DataType.BlockMono decl.dataTypes S :=
    DataType.BlockMono.of_telRel hd ih (Θ := fun c => ⟨_, c.fieldsAt _ _ as₁⟩)
      (inst := fun D => .inst D qs ls ps as₁)
      (fun X T hT c hc => (hS₀ (fun D => (X D).computed sig ι) T hT c hc).1)
  have hI : ∀ D, Computesι sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₁) :=
    fun _ => (Whnf.inst ..).computes
  have hF : ∀ T ∈ decl.dataTypes, FieldRel sig ι
      (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) .type (.inst T.name qs ls ps as₁)
      ((DataType.blockRel decl.dataTypes S T.name).computed sig ι) := fun T hT =>
    .univ rfl (hU T hT).1
  refine ⟨S, hU, fun T hT _ _ hab => (hF T hT).validEqTerm hd (hI _) hab, hmono,
    fun X T hT c hc ts us h => TelRel.recRel hd (hS₀ _ T hT c hc).1 _
      (fun i D h => ⟨_, by rw [(Telescope.nestAt_eq_direct _ i).2 h]; rfl⟩) ts us h,
    fun X T hT c hc ts us h =>
      TelRel.nestedRel hd (hs ▸ (hS₀ _ T hT c hc).1) _ (fun _ => rfl) ts us h,
    fun T hT c hc => ?_⟩
  have hRf : ∀ D ∈ decl.names, NestRel sig ι
      (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) .type .plain (.inst D qs ls ps as₁)
      ((DataType.blockRel decl.dataTypes S D).computed sig ι) := fun D hD => by
    obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
    exact .plain (hI _) (hF T' hT')
  have block_equal_types : ∀ D ∈ decl.names,
      ValidEqTerm₀ sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂)
        (.sort (decl.sortAt hqp.inst (ls.getFin hl))) := fun D hD => by
    obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
    show ValidEqTerm₀ sig ι _ _ (.sort ⟨(decl.sort hqp.inst).quality,
      (decl.sortAt hqp.inst (ls.getFin hl)).level⟩)
    rw [hs]
    exact ValidEqTerm₀.ofUniv hd (Whnf.inst ..).computes (Whnf.inst ..).computes
      (levelRel_univ_iff.2 (hU T' hT').1) (levelRel_univ_iff.2 (hU T' hT').2) fun P =>
        have ⟨_, _, hR⟩ := hv.runUnivRel hd hdecl hqp hl hadm has hs P
        ⟨_, levelRel_run_iff.2 (hR T' hT').1, levelRel_run_iff.2 (hR T' hT').2⟩
  obtain ⟨-, -, hiff⟩ :=
    hS₀ (fun D => (DataType.blockRel decl.dataTypes S D).computed sig ι) T hT c hc
  obtain ⟨hof, hto⟩ := hiff hRf block_equal_types
  refine ⟨hof, hto, fun fs₁ fs₂ h => ?_⟩
  have hper : IsPer (S (DataType.blockRel decl.dataTypes S) c) :=
    TelRel.isPer hd ih (fun i => Nest.All.map_rel₃ (fun D hD => by
        obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
        exact FieldRel.isPer hd ih (hF T' hT')) (Telescope.nestAt_all decl.names _ i))
      (hS₀ _ T hT c hc).1
  exact hper.left h

theorem ValidTypeDeclaration.propRel (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst)
    (hs : (decl.sort hqp.inst).quality = .prop) :
    ∃ S : (Name → Prop) → Constructor decl.sorts decl.grades decl.levels decl.scope → FieldsRel,
      (∀ T ∈ decl.dataTypes,
        PropRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
          (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₁)
          (DataType.blockTruth decl.dataTypes S T.name) ∧
        PropRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
          (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₂)
          (DataType.blockTruth decl.dataTypes S T.name)) ∧
      DataType.BlockTruthMono decl.dataTypes S ∧
      (∀ B, ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors, ∀ ts us, S B c ts us →
        Terms.RecRel (fun D _ _ => B D)
          ((c.fields hqp.inst).recursion decl.names) ts us) ∧
      (∀ B, ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors, ∀ ts us, S B c ts us →
        Terms.NestedRel sig ι
          (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue .prop
          (fun D => (.inst D qs ls ps as₁, fun _ _ => B D))
          ((c.fields hqp.inst).nest decl.names)
          (c.fieldsAt hqp.inst (ls.getFin hl) as₁) ts us) ∧
      ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
        (∀ ts us : Args 0 [] (c.params hqp.inst),
          S (DataType.blockTruth decl.dataTypes S) c ts.terms us.terms ↔ EqSubst sig ι
            (Context.empty.append (c.fieldsAt hqp.inst (ls.getFin hl) as₁))
            ts.toSubst us.toSubst) ∧
        (∀ fs₁ fs₂, S (DataType.blockTruth decl.dataTypes S) c fs₁ fs₂ →
          ∃ ts us : Args 0 [] (c.params hqp.inst), ts.terms = fs₁ ∧ us.terms = fs₂ ∧
            EqSubst sig ι
              (Context.empty.append (c.fieldsAt hqp.inst (ls.getFin hl) as₁))
              ts.toSubst us.toSubst) ∧
        ∀ fs₁ fs₂, S (DataType.blockTruth decl.dataTypes S) c fs₁ fs₂ →
          S (DataType.blockTruth decl.dataTypes S) c fs₁ fs₁ := by
  obtain ⟨S₀, hS₀⟩ := ValidTypeDeclaration.fieldsRel hd hdecl hv hqp hl hadm has
  have ih := levelRel_isPer_lt (ι := ι) hd
    (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
  let S : (Name → Prop) → Constructor decl.sorts decl.grades decl.levels decl.scope →
      FieldsRel := fun B => S₀ fun D _ _ => B D
  have hP : ∀ T ∈ decl.dataTypes,
      PropRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₁)
        (DataType.blockTruth decl.dataTypes S T.name) ∧
      PropRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₂)
        (DataType.blockTruth decl.dataTypes S T.name) := fun T hT =>
    ⟨.data ⟨hdecl, hT, rfl⟩ hqp hl rfl hs rfl S fun B T' hT' c hc => hs ▸ (hS₀ _ T' hT' c hc).1,
      .data ⟨hdecl, hT, rfl⟩ hqp hl rfl hs rfl S fun B T' hT' c hc =>
        hs ▸ (hS₀ _ T' hT' c hc).2.1⟩
  have hmono : DataType.BlockTruthMono decl.dataTypes S := fun B B' hB =>
    TelRel.block_mono hd ih (Θ := fun c => ⟨_, c.fieldsAt _ _ as₁⟩)
      (F := fun B D => (.inst D qs ls ps as₁, fun _ _ => B D))
      (fun B T hT c hc => (hS₀ (fun D _ _ => B D) T hT c hc).1) B B' fun D _ _ => hB D
  have hI : ∀ D, Computesι sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₁) :=
    fun _ => (Whnf.inst ..).computes
  refine ⟨S, hP, hmono, fun B T hT c hc ts us h =>
    TelRel.recRel hd (hS₀ _ T hT c hc).1 _
      (fun i D h => ⟨_, by rw [(Telescope.nestAt_eq_direct _ i).2 h]; rfl⟩) ts us h,
    fun B T hT c hc ts us h =>
      TelRel.nestedRel hd (hs ▸ (hS₀ _ T hT c hc).1) _ (fun _ => rfl) ts us h,
    fun T hT c hc => ?_⟩
  have hRf : ∀ D ∈ decl.names, NestRel sig ι
      (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) .type .plain (.inst D qs ls ps as₁)
      (fun _ _ => DataType.blockTruth decl.dataTypes S D) := fun D hD => by
    obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
    exact .plain (hI _) (.prop (hP T' hT').1)
  have block_equal_props : ∀ D ∈ decl.names,
      ValidEqTerm₀ sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂)
        (.sort (decl.sortAt hqp.inst (ls.getFin hl))) := fun D hD => by
    obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
    show ValidEqTerm₀ sig ι _ _ (.sort ⟨(decl.sort hqp.inst).quality,
      (decl.sortAt hqp.inst (ls.getFin hl)).level⟩)
    rw [hs]
    exact ValidEqTerm₀.ofProp hd (Whnf.inst ..).computes (Whnf.inst ..).computes
      (levelRel_prop_iff.2 (hP T' hT').1) (levelRel_prop_iff.2 (hP T' hT').2)
  obtain ⟨hof, hto⟩ :=
    (hS₀ (fun D _ _ => DataType.blockTruth decl.dataTypes S D) T hT c hc).2.2 hRf block_equal_props
  have hper : IsPer (S (DataType.blockTruth decl.dataTypes S) c) :=
    TelRel.isPer hd ih (fun i => Nest.map_rel₃ (r := fun (x : NestLeaf) _ _ => IsPer x.2)
      (fun _ => ⟨id, fun h _ => h⟩) _) (hS₀ _ T hT c hc).1
  exact ⟨hof, hto, fun _ _ h => hper.left h⟩

/-- The closed case of `(D)`. -/
theorem ValidEqTerm₀.inst (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst) :
    ValidEqTerm₀ sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂)
      (.sort (decl.sortAt hqp.inst (ls.getFin hl))) := by
  obtain ⟨hdecl, hT, rfl⟩ := h
  have hw : ∀ as : InstanceArgs 0 [] decl.scope,
      Computesι sig ι (.inst T.name qs ls ps as) (.inst T.name qs ls ps as) :=
    fun as => (Whnf.inst _ _ _ _ as).computes
  show ValidEqTerm₀ sig ι _ _ (.sort ⟨(decl.sort hqp.inst).quality,
    (decl.sortAt hqp.inst (ls.getFin hl)).level⟩)
  cases hs : (decl.sort hqp.inst).quality
  · obtain ⟨S, hU, -⟩ := hv.univRel hd hdecl hqp hl hadm has hs
    exact ValidEqTerm₀.ofUniv hd (hw as₁) (hw as₂) (levelRel_univ_iff.2 (hU T hT).1)
      (levelRel_univ_iff.2 (hU T hT).2) fun P =>
        have ⟨S', _, hR⟩ := hv.runUnivRel hd hdecl hqp hl hadm has hs P
        ⟨_, levelRel_run_iff.2 (hR T hT).1, levelRel_run_iff.2 (hR T hT).2⟩
  · obtain ⟨S, hP, -⟩ := hv.propRel hd hdecl hqp hl hadm has hs
    exact ValidEqTerm₀.ofProp hd (hw as₁) (hw as₂) (levelRel_prop_iff.2 (hP T hT).1)
      (levelRel_prop_iff.2 (hP T hT).2)

theorem ValidTypeDeclaration.nestHeads (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst) :
    Telescope.NestHeads sig ι
      (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue)
      (decl.sort hqp.inst).quality
      (fun i => ∃ νs, (c.fields hqp.inst).nestAt decl.names i = .inst νs)
      (((c.fields hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as₁.toSubst) := by
  exact (hv.fieldsAtClosedLevels hqp hl hadm has T hT c hc).nestHeads fun D hD => by
    obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
    exact (ValidEqTerm₀.inst hd ⟨hdecl, hT', rfl⟩ hv hqp hl hadm has).blockInstance_atLevels_sort
      hqp hl

/-! ## Constructors

The equality of the terms of an instance of a data type is that of its block, which relates two
constructors at fields that the telescopes of their fields relate.
A constructor at equal fields is then a term of its instance, as `(c)` and `(c_≡)` say, and two
equal terms of an instance whose fields are not nested compute to the same constructor.
An instance of a data type is a proposition only when its declaration has the quality of the
propositions. -/

/-- The closed case of `(c)` and `(c_≡)`. -/
theorem ValidEqTerm₀.ctor (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) (hv : ValidTypeDeclaration sig ι decl)
    (hc : con ∈ T.constructors) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst)
    {ts us : Args 0 [] (con.params hqp.inst)}
    (hts : EqSubst sig ι (Context.empty.append (con.fieldsAt hqp.inst (ls.getFin hl) as₁))
      ts.toSubst us.toSubst) :
    ValidEqTerm₀ sig ι (.ctor D qs ls ps as₁ con.name ts.terms)
      (.ctor D qs ls ps as₂ con.name us.terms) (.inst D qs ls ps as₁) := by
  have hI : ValidEqTerm₀ sig ι (.inst D qs ls ps as₁) (.inst D qs ls ps as₂)
      (.sort ⟨(decl.sort hqp.inst).quality,
        (decl.sortAt hqp.inst (ls.getFin hl)).level⟩) :=
    ValidEqTerm₀.inst hd h hv hqp hl hadm has
  obtain ⟨hdecl, hT, rfl⟩ := h
  have hw : Computesι sig ι (.inst T.name qs ls ps as₁) (.inst T.name qs ls ps as₁) :=
    (Whnf.inst ..).computes
  have hct : ∀ (as : InstanceArgs 0 [] decl.scope) (ts : Terms 0 []),
      Computesι sig ι (.ctor T.name qs ls ps as con.name ts)
        (.ctor T.name qs ls ps as con.name ts) :=
    fun _ _ => (Whnf.ctor ..).computes
  cases hs : (decl.sort hqp.inst).quality
  · rw [hs] at hI
    obtain ⟨S, hU, -, hmono, hrec, -, hiff⟩ := hv.univRel hd hdecl hqp hl hadm has hs
    have hU' := levelRel_univ_iff.2 (hU T hT).1
    have hrel : DataType.blockRel decl.dataTypes S T.name
        (.ctor T.name qs ls ps as₁ con.name ts.terms)
        (.ctor T.name qs ls ps as₂ con.name us.terms) :=
      DataType.blockRel_closed hmono hT ⟨con, hc, ts.terms, us.terms, ⟨qs, ls, ps, _, as₁, rfl⟩,
        ⟨qs, ls, ps, _, as₂, rfl⟩, ((hiff T hT con hc).1 ts us).2 hts⟩
    refine ⟨(ValidEqTerm₀.univType hI).left,
      fun _ => ⟨_, _, _, _, hw, hct _ _, hct _ _, .univ _ hU', hrel⟩,
      fun hp => (Computesι.not_computesToProp hd hw hU' hp).elim⟩
  · rw [hs] at hI
    obtain ⟨S, hP, hmono, hrec, -, hiff⟩ := hv.propRel hd hdecl hqp hl hadm has hs
    have hP' := levelRel_prop_iff.2 (hP T hT).1
    have htrue : DataType.blockTruth decl.dataTypes S T.name :=
      DataType.blockTruth_closed hmono hT ⟨con, hc, ts.terms,
        (hiff T hT con hc).2.2 _ _ (((hiff T hT con hc).1 ts us).2 hts)⟩
    refine ⟨(ValidEqTerm₀.propType hI).left, fun hn => absurd ⟨_, hw, _, _, hP'⟩ hn,
      fun _ => ⟨_, fun _ _ => DataType.blockTruth decl.dataTypes S T.name, hw,
        .prop _ _ hP' fun _ _ => .rfl, htrue⟩⟩

theorem HasEq.dataInst (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hs : (decl.sort hqp.inst).quality = .type) {as : InstanceArgs 0 [] decl.scope}
    {R : TermRel} (hR : HasEq sig ι (.inst D qs ls ps as) R) :
    ∃ (n : Nat) (S : (Name → TermRel) → Constructor decl.sorts decl.grades decl.levels decl.scope →
        FieldsRel),
      (∀ X, ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map
            fun D' => (.inst D' qs ls ps as, (X D').computed sig ι))
          (c.fieldsAt hqp.inst (ls.getFin hl) as) (S X c)) ∧
      ∀ t u, R t u ↔ DataType.blockRel decl.dataTypes S D t u := by
  cases hR with
  | univ n hU =>
    rw [levelRel_univ_iff] at hU
    cases hU with
    | data h' _ _ hv _ _ S hS =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv
      exact ⟨n, S, hS, fun _ _ => .rfl⟩
    | codata h' _ _ hv => exact (hd.inst_data_codata h h' hv).elim
  | prop n b hP _ =>
    rw [levelRel_prop_iff] at hP
    cases hP with
    | data h' _ _ hv hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv
      exact nomatch hs.symm.trans hs'
    | codata h' _ _ hv => exact (hd.inst_data_codata h h' hv).elim

theorem PropRel.dataInst_quality (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    {as : InstanceArgs 0 [] decl.scope} {n : Nat} {b : Prop}
    (hP : (levelRel sig ι n).prop (.inst D qs ls ps as) b) :
    (decl.sort hqp.inst).quality = .prop := by
  rw [levelRel_prop_iff] at hP
  cases hP with
  | data h' _ _ hv hs' =>
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv
    exact hs'
  | codata h' _ _ hv => exact (hd.inst_data_codata h h' hv).elim

theorem ValidEqTerm₀.ctor_inv {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hs : (decl.sort hqp.inst).quality = .type)
    (hnr : ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ i,
      (c.fields hqp.inst).nestAt decl.names i = .plain)
    {as : InstanceArgs 0 [] decl.scope} {t₁ t₂ : Term 0 []}
    (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps as)) :
    ∃ T' ∈ decl.dataTypes, T'.name = D ∧ ∃ con ∈ T'.constructors,
      ∃ ts₁ ts₂ : Args 0 [] (con.params hqp.inst),
        (∃ (qs' : List Quality) (ls' : List (Level 0)) (ps' : List Grade) (Δ' : Scope)
          (as' : InstanceArgs 0 [] Δ'),
          Computesι sig ι t₁ (.ctor D qs' ls' ps' as' con.name ts₁.terms)) ∧
        (∃ (qs' : List Quality) (ls' : List (Level 0)) (ps' : List Grade) (Δ' : Scope)
          (as' : InstanceArgs 0 [] Δ'),
          Computesι sig ι t₂ (.ctor D qs' ls' ps' as' con.name ts₂.terms)) ∧
        EqSubst sig ι
          (Context.empty.append (con.fieldsAt hqp.inst (ls.getFin hl) as))
          ts₁.toSubst ts₂.toSubst := by
  obtain ⟨⟨hd, v, -, R, hv, -, hR, -⟩, hne, -⟩ := ht
  have hw : Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
    (Whnf.inst ..).computes
  cases Computesι.det hd hw hv
  obtain ⟨n, S, hS, hiff⟩ := HasEq.dataInst hd h hqp hl hs hR
  have hmono : DataType.BlockMono decl.dataTypes S :=
    DataType.BlockMono.of_telRel hd (levelRel_isPer_lt hd _)
      (Θ := fun c => ⟨_, c.fieldsAt _ _ as⟩)
      (inst := fun D => .inst D qs ls ps as) hS
  obtain ⟨v', w₁, w₂, R', hv', hw₁, hw₂, hR', hrel⟩ := hne fun ⟨v', hv', _, _, hP⟩ => by
    cases Computesι.det hd hw hv'
    exact nomatch hs.symm.trans (PropRel.dataInst_quality hd h hqp hP)
  cases Computesι.det hd hw hv'
  have hrel' := (hiff w₁ w₂).1 ((HasEq.unique hd hR' hR w₁ w₂).1 hrel)
  obtain ⟨T', hT', hn, c, hc, fs₁, fs₂, ⟨qs₁, ls₁, ps₁, Δ₁, as₁, rfl⟩,
    ⟨qs₂, ls₂, ps₂, Δ₂, as₂, rfl⟩, hfs⟩ := DataType.blockRel_inv hmono hrel'
  obtain ⟨ts₁, ts₂, rfl, rfl, hts⟩ := (hS _ T' hT' c hc).to_eqSubst hd
    (Telescope.nestHeads_of_not _ fun i ⟨_, h⟩ => by rw [hnr T' hT' c hc i] at h; exact nomatch h)
    (fun i => by rw [hnr T' hT' c hc i]; exact .plain) _ _ hfs
  exact ⟨T', hT', hn, c, hc, ts₁, ts₂, ⟨_, _, _, _, _, hn ▸ hw₁⟩, ⟨_, _, _, _, _, hn ▸ hw₂⟩, hts⟩

end
end Sic.Core
