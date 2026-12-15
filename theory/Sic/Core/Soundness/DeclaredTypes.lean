module

public import Sic.Core.Meaning.Equality.Properties
public import Sic.Core.Meaning.Levels.Substitution
public import Sic.Core.Meaning.RunTime.Properties
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.RunTime.Monotonicity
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

theorem TypeDeclaration.blockInstance_atLevels_subst_identity (decl : TypeDeclaration)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (σ : Subst 0 [] decl.scope) (D : Name) :
    Term.LevelEquiv (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue).subst σ)
      (.inst D qs ls ps ((InstanceArgs.identity decl.scope).subst σ)) := by
  show Term.LevelEquiv (.inst D (List.ofFn (qs.getFin hqp.sorts))
    ((List.ofFn Level.var).map (Level.subst fun i => Level.ofNat (ls.getFin hl i).closedValue))
    (List.ofFn (ps.getFin hqp.grades))
    (((InstanceArgs.identity decl.scope).substLevels
      fun i => Level.ofNat (ls.getFin hl i).closedValue).subst σ)) _
  rw [List.ofFn_getFin, List.ofFn_getFin, InstanceArgs.identity_substLevels]
  exact .inst D qs ps (Level.ListEquiv.of_getFin (by simp) hl fun i => by
      simp only [List.getFin, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn,
        Fin.val_cast, Level.subst]
      exact Level.ofNat_closedValue _) (InstanceArgs.LevelEquiv.refl _)

theorem TypeDeclaration.blockInstance_atLevels_subst (decl : TypeDeclaration) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (as : InstanceArgs 0 [] decl.scope) (D : Name) :
    Term.LevelEquiv (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as.toSubst) (.inst D qs ls ps as) := by
  have h := decl.blockInstance_atLevels_subst_identity hqp hl as.toSubst D
  rwa [InstanceArgs.identity_subst_toSubst] at h

/-- An instance of a type of the block at values of the levels and at closed arguments is the
instance at these values and at these arguments. -/
theorem TypeDeclaration.blockInstance_atLevels_toSubst (decl : TypeDeclaration)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (ρ : Fin decl.levels → Nat) (D : Name) (as : InstanceArgs 0 [] decl.scope) :
    ((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels ρ).subst as.toSubst =
      .inst D qs (List.ofFn fun i => Level.ofNat (ρ i)) ps as := by
  show Term.inst D (List.ofFn (qs.getFin hqp.sorts))
    ((List.ofFn Level.var).map (Level.subst fun i => Level.ofNat (ρ i)))
    (List.ofFn (ps.getFin hqp.grades))
    (((InstanceArgs.identity decl.scope).substLevels fun i => Level.ofNat (ρ i)).subst
      as.toSubst) = _
  rw [List.ofFn_getFin, List.ofFn_getFin, InstanceArgs.identity_substLevels,
    InstanceArgs.identity_subst_toSubst, List.map_ofFn]
  rfl

/-- An instance of a type of the block, at the values of the levels and at a closed substitution
of the parameters, is an instance at levels of the same values and at arguments that give the
substitution up to their levels. -/
theorem TypeDeclaration.blockInstance_atLevels_subst_inv (decl : TypeDeclaration)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    {σ : Subst 0 [] decl.scope} {D : Name} {B : Term 0 []}
    (h : Term.LevelEquiv (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue).subst σ) B) :
    ∃ (ls' : List (Level 0)) (as' : InstanceArgs 0 [] decl.scope),
      B = .inst D qs ls' ps as' ∧ Level.ListEquiv ls ls' ∧ Subst.LevelEquiv σ as'.toSubst := by
  have h' := (decl.blockInstance_atLevels_subst_identity hqp hl σ D).symm.trans h
  cases h' with
  | inst _ _ _ hls has =>
    exact ⟨_, _, rfl, hls, fun x => by
      have h := has.toSubst x
      simp only [InstanceArgs.identity_subst] at h
      exact h⟩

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

/-- The instances of the types of the block of `decl` at two equal arguments of its parameters, at
the instance `I` of its sorts and grades and at the values `ρ` of its levels, up to the values of
their levels. -/
abbrev TypeDeclaration.instanceRel (sig : Signature) (ι : Interpretation) (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) (ρ : Fin decl.levels → Nat) : IndexRel (Term 0 []) :=
  ((decl.params I).atLevels ρ).instanceRel sig ι fun D =>
    (decl.blockInstance I D (.identity decl.scope)).atLevels ρ

/-- An instance of a declared type whose last `n` parameters vary has its own uniform arguments. -/
theorem Term.UniformEquiv.inst_refl {n : Nat} {Δ : Scope} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (as : InstanceArgs 0 [] (Δ.extend n)) :
    Term.UniformEquiv n (.inst D qs ls ps as) (.inst D qs ls ps as) :=
  ⟨Δ, D, qs, ls, ls, ps, as, as, rfl, rfl, Level.ListEquiv.refl _, InstanceArgs.LevelEquiv.refl _⟩

/-- Two instances at the same uniform arguments stay so when the second changes up to the values of
its levels. -/
theorem Term.UniformEquiv.levelEquiv {n : Nat} {A B B' : Term 0 []} (h : Term.UniformEquiv n A B)
    (hB : Term.LevelEquiv B B') : Term.UniformEquiv n A B' := by
  obtain ⟨Δ, D, qs, ls₁, ls₂, ps, as₁, as₂, rfl, rfl, hls, has⟩ := h
  cases hB with
  | inst _ _ _ hls' has' =>
    exact ⟨Δ, D, qs, ls₁, _, ps, as₁, _, rfl, rfl, hls.trans hls', has.trans (has'.split n).1⟩

/-- Two instances at the same uniform arguments stay so when the first changes up to the values of
its levels. -/
theorem Term.UniformEquiv.levelEquiv_left {n : Nat} {A A' B : Term 0 []}
    (h : Term.UniformEquiv n A B) (hA : Term.LevelEquiv A A') : Term.UniformEquiv n A' B := by
  obtain ⟨Δ, D, qs, ls₁, ls₂, ps, as₁, as₂, rfl, rfl, hls, has⟩ := h
  cases hA with
  | inst _ _ _ hls' has' =>
    exact ⟨Δ, D, qs, _, ls₂, ps, _, as₂, rfl, rfl, hls'.symm.trans hls,
      (has'.split n).1.symm.trans has⟩

/-- The instances at the positions of the fields, related, stay so when they change up to the
values of their levels. -/
theorem Context.positionRel_levelEquiv {Γ : Scope} {ctx : Context 0 Γ} {inst : Name → Term 0 Γ}
    {n : Nat} {σ₁ σ₂ : Subst 0 [] Γ} {D : Name} {A₁ A₂ A₁' A₂' : Term 0 []}
    (h : ctx.positionRel sig ι inst n σ₁ σ₂ D A₁ A₂) (h₁ : Term.LevelEquiv A₁ A₁')
    (h₂ : Term.LevelEquiv A₂ A₂') : ctx.positionRel sig ι inst n σ₁ σ₂ D A₁' A₂' :=
  let ⟨⟨τ₁, τ₂, hτ, hA₁, hA₂⟩, hu₁, hu₂⟩ := h
  ⟨⟨τ₁, τ₂, hτ, hA₁.trans h₁, hA₂.trans h₂⟩, hu₁.levelEquiv h₁, hu₂.levelEquiv h₂⟩

/-- A type of the block of `decl` at arguments `ā` of its parameters, at values `ρ` of its levels
and at a closed substitution `σ`, is the type of the block over the parameters at the arguments `ā`
at `σ`. -/
theorem TypeDeclaration.blockInstance_atLevels_subst_args (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) (D : Name) {Γ : Scope}
    (as : InstanceArgs decl.levels Γ decl.scope) (ρ : Fin decl.levels → Nat) (σ : Subst 0 [] Γ) :
    ((decl.blockInstance I D as).atLevels ρ).subst σ =
      ((decl.blockInstance I D (.identity decl.scope)).atLevels ρ).subst
        ((as.atLevels ρ).subst σ).toSubst := by
  show _ = Term.inst _ _ _ _ (((InstanceArgs.identity decl.scope).substLevels _).subst _)
  rw [InstanceArgs.identity_substLevels, InstanceArgs.identity_subst_toSubst]
  rfl

/-- A type of the block of `decl` at the uniform arguments of `a₁` and of `a₂`, two equal closed
arguments of its parameters, at values `ρ` of its levels, followed at each side by arguments `b₁`
and `b₂` of the parameters that vary, equal in the parameters that vary at the uniform arguments of
`a₁`, is at a position of the fields at `a₁` and `a₂`. -/
theorem TypeDeclaration.positionRel_withVarying_args (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) (D : Name) (ρ : Fin decl.levels → Nat)
    {a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params I).atLevels ρ) a₁.toSubst a₂.toSubst)
    {b₁ b₂ : Args 0 [] decl.varyingParams}
    (hbs : EqSubst sig ι (Context.empty.append
      ((((decl.params I).atLevels ρ).split decl.varying).2.subst
        (a₁.uniform decl.varying).toSubst)) b₁.toSubst b₂.toSubst) :
    ((decl.params I).atLevels ρ).positionRel sig ι
      (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
      a₁.toSubst a₂.toSubst D
      (((decl.blockInstance I D (.identity decl.scope)).atLevels ρ).subst
        ((a₁.uniform decl.varying).withVarying b₁).toSubst)
      (((decl.blockInstance I D (.identity decl.scope)).atLevels ρ).subst
        ((a₂.uniform decl.varying).withVarying b₂).toSubst) := by
  have hI : ∀ a : InstanceArgs 0 [] decl.scope,
      ((decl.blockInstance I D (.identity decl.scope)).atLevels ρ).subst a.toSubst =
        .inst D (List.ofFn I.sorts) ((List.ofFn Level.var).map (Level.subst fun i => .ofNat (ρ i)))
          (List.ofFn I.grades) a := fun a => by
    show Term.inst _ _ _ _ (((InstanceArgs.identity decl.scope).substLevels _).subst a.toSubst) = _
    rw [InstanceArgs.identity_substLevels, InstanceArgs.identity_subst_toSubst]
  have hu : ∀ a : InstanceArgs 0 [] decl.scope, ∀ b : Args 0 [] decl.varyingParams,
      Term.UniformEquiv decl.varying
        (((decl.blockInstance I D (.identity decl.scope)).atLevels ρ).subst a.toSubst)
        (((decl.blockInstance I D (.identity decl.scope)).atLevels ρ).subst
          ((a.uniform decl.varying).withVarying b).toSubst) := fun a b => by
    rw [hI, hI]
    exact ⟨_, D, _, _, _, _, a, _, rfl, rfl, Level.ListEquiv.refl _, by
      rw [InstanceArgs.uniform_withVarying]
      exact InstanceArgs.LevelEquiv.refl _⟩
  exact ⟨⟨_, _, EqSubst.withVarying decl.varying _ (EqSubst.split_varying decl.varying _ has).1 hbs,
    Term.LevelEquiv.refl _, Term.LevelEquiv.refl _⟩, hu _ _, hu _ _⟩

/-- The parameters that vary of `decl` at the uniform arguments of `ā`, at values `ρ` of its levels
and at a closed substitution `σ`, are those of the parameters at these values at the uniform
arguments of `ā` at `σ`. -/
theorem TypeDeclaration.varyingTelescope_atLevels_subst (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) {Γ : Scope}
    (as : InstanceArgs decl.levels Γ decl.scope) (ρ : Fin decl.levels → Nat) (σ : Subst 0 [] Γ) :
    ((decl.varyingTelescope I Level.var as).atLevels ρ).subst σ =
      (((decl.params I).atLevels ρ).split decl.varying).2.subst
        (((as.atLevels ρ).subst σ).uniform decl.varying).toSubst := by
  rw [Telescope.atLevels, TypeDeclaration.varyingTelescope_substLevels,
    TypeDeclaration.varyingTelescope_subst, Context.atLevels, Context.split_substLevels]
  rfl

/-- A type of the block of `decl` at the uniform arguments of `ā` and at arguments `b̄` of the
parameters that vary, at values `ρ` of its levels and at a closed substitution, is the type of the
block at the uniform arguments of `ā` and at the arguments `b̄` at these values and this
substitution. -/
theorem TypeDeclaration.blockInstance_withVarying_atLevels_subst (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) (D : Name) {Γ : Scope}
    (as : InstanceArgs decl.levels Γ decl.scope) (bs : Args decl.levels Γ decl.varyingParams)
    (ρ : Fin decl.levels → Nat) (σ : Subst 0 [] Γ) :
    ((decl.blockInstance I D ((as.uniform decl.varying).withVarying bs)).atLevels ρ).subst σ =
      ((decl.blockInstance I D (.identity decl.scope)).atLevels ρ).subst
        ((((as.atLevels ρ).subst σ).uniform decl.varying).withVarying
          ((bs.atLevels ρ).subst σ)).toSubst := by
  rw [decl.blockInstance_atLevels_subst_args]
  simp only [InstanceArgs.atLevels, Args.atLevels, InstanceArgs.withVarying_substLevels,
    InstanceArgs.withVarying_subst, InstanceArgs.uniform_subst, InstanceArgs.uniform_substLevels]

/-- A type of the block of `decl` at the parameters themselves `ā`, uniform, and at arguments `b̄`
of the parameters that vary, at values `ρ` of its levels and at two equal closed substitutions of
the scope of `ā`, is at a position of the fields when `ā` and `b̄` are equal at these
substitutions: the recursive field that `(fields_rec)` forms. -/
theorem TypeDeclaration.positionRel_withVarying (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) (D : Name) {Γ : Scope}
    (as : InstanceArgs decl.levels Γ decl.scope) (bs : Args decl.levels Γ decl.varyingParams)
    (ρ : Fin decl.levels → Nat) {σ₁ σ₂ : Subst 0 [] Γ}
    (has : EqSubst sig ι ((decl.params I).atLevels ρ) ((as.atLevels ρ).subst σ₁).toSubst
      ((as.atLevels ρ).subst σ₂).toSubst)
    (hbs : EqSubst sig ι
      (Context.empty.append (((decl.varyingTelescope I Level.var as).atLevels ρ).subst σ₁))
      ((bs.atLevels ρ).subst σ₁).toSubst ((bs.atLevels ρ).subst σ₂).toSubst) :
    ((decl.params I).atLevels ρ).positionRel sig ι
      (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
      ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst D
      (((decl.blockInstance I D ((as.uniform decl.varying).withVarying bs)).atLevels ρ).subst σ₁)
      (((decl.blockInstance I D ((as.uniform decl.varying).withVarying bs)).atLevels ρ).subst
        σ₂) := by
  rw [decl.varyingTelescope_atLevels_subst] at hbs
  rw [decl.blockInstance_withVarying_atLevels_subst, decl.blockInstance_withVarying_atLevels_subst]
  exact decl.positionRel_withVarying_args I D ρ has hbs

/-- A type of the block of `decl` at the uniform arguments of `ā` and at the new variables of the
parameters that vary, the abstraction that `(fields_λ)` gives its type variable, at values `ρ` of
its levels and at two equal closed substitutions of the scope of `ā` followed by equal arguments of
the parameters that vary, is at a position of the fields when `ā` is equal at these substitutions.
-/
theorem TypeDeclaration.positionRel_boundVarying (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) (D : Name) {Γ : Scope}
    (as : InstanceArgs decl.levels Γ decl.scope) (ρ : Fin decl.levels → Nat)
    {σ₁ σ₂ : Subst 0 [] Γ}
    (has : EqSubst sig ι ((decl.params I).atLevels ρ) ((as.atLevels ρ).subst σ₁).toSubst
      ((as.atLevels ρ).subst σ₂).toSubst)
    {τ₁ τ₂ : Subst 0 [] (Scope.extend [] decl.varyingParams.length)}
    (hτ : EqSubst sig ι
      (Context.empty.append (((decl.varyingTelescope I Level.var as).atLevels ρ).subst σ₁)) τ₁ τ₂) :
    ((decl.params I).atLevels ρ).positionRel sig ι
      (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
      ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst D
      (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
        (Subst.append σ₁ τ₁))
      (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
        (Subst.append σ₂ τ₂)) := by
  obtain ⟨b₁, rfl⟩ := Subst.exists_args _ @τ₁
  obtain ⟨b₂, rfl⟩ := Subst.exists_args _ @τ₂
  have hB : ∀ (σ : Subst 0 [] Γ) (b : Args 0 [] decl.varyingParams),
      ((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ b.toSubst) =
        ((decl.blockInstance I D (.identity decl.scope)).atLevels ρ).subst
          ((((as.atLevels ρ).subst σ).uniform decl.varying).withVarying b).toSubst :=
    fun σ b => by
      rw [decl.blockInstance_atLevels_subst_args, InstanceArgs.atLevels,
        InstanceArgs.boundVarying_substLevels, InstanceArgs.boundVarying_subst_append]
      rfl
  rw [decl.varyingTelescope_atLevels_subst] at hτ
  rw [hB, hB]
  exact decl.positionRel_withVarying_args I D ρ has hτ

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
        ((decl.sort hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) decl.names
        (((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).instanceRel sig ι
          (fun D => (decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
            fun i => (ls.getFin hl i).closedValue))
        (((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).positionRel sig ι
          (fun D => (decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
            fun i => (ls.getFin hl i).closedValue) decl.varying a₁.toSubst a₂.toSubst)
        ((T.body hqp.inst).nestAt decl.names)
        ((T.body hqp.inst).nestedAt (Nesting.ofPositive T.positive))
        ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue)
        a₁.toSubst a₂.toSubst := fun _ hT => by
  have h := (hv.destructors _ hadm hT _).2 _ _ (EqSubst.atLevels_of_substLevels (ls.getFin hl) has)
  rwa [InstanceArgs.atLevels, InstanceArgs.identity_substLevels,
    InstanceArgs.identity_subst_toSubst, InstanceArgs.identity_subst_toSubst] at h

theorem ValidTypeDeclaration.fieldsAtClosedLevels (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      a₁.toSubst a₂.toSubst) :
    ∀ T ∈ decl.dataTypes, ∀ c ∈ T.constructors,
      ValidEqFields₀ sig ι
        ((decl.sort hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue)
        decl.names (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
        (((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).positionRel sig ι
          (fun D => (decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
            fun i => (ls.getFin hl i).closedValue) decl.varying a₁.toSubst a₂.toSubst)
        ((c.fields hqp.inst).nestAt decl.names)
        (((c.fields hqp.inst).atLevels
          fun i => (ls.getFin hl i).closedValue).subst a₁.toSubst)
        (((c.fields hqp.inst).atLevels
          fun i => (ls.getFin hl i).closedValue).subst a₂.toSubst) := fun _ hT _ hc => by
  have h := (hv.fields _ hadm hT hc _).2 _ _ (EqSubst.atLevels_of_substLevels (ls.getFin hl) has)
  rwa [InstanceArgs.atLevels, InstanceArgs.identity_substLevels,
    InstanceArgs.identity_subst_toSubst, InstanceArgs.identity_subst_toSubst] at h

/-! ### The Relation Between the Instances

The meaning of the declaration relates the instances of the types of its block at two equal
arguments of its parameters, up to the values of their levels, which the clauses of the graph of the
sorts take as their relation between the instances.
It is a partial equivalence relation whose support holds instances of the types at levels of the
values of those of the declaration, and two instances that it relates are at equal arguments. -/


theorem Level.ListEquiv.closedValues {ls₁ ls₂ : List (Level 0)} {n : Nat}
    (h : Level.ListEquiv ls₁ ls₂) (h₁ : ls₁.length = n) (h₂ : ls₂.length = n) :
    (fun i => (ls₁.getFin h₁ i).closedValue) = fun i => (ls₂.getFin h₂ i).closedValue :=
  funext fun i => Level.equal_closed_iff.1 (h.getFin h₁ h₂ i)

theorem TypeDeclaration.instanceRel_inst (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) (D : Name) {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst) :
    decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D
      (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) :=
  ⟨_, _, EqSubst.atLevels_of_substLevels _ has, decl.blockInstance_atLevels_subst hqp hl as₁ D,
    decl.blockInstance_atLevels_subst hqp hl as₂ D⟩

/-- Two instances that the relation relates are at levels of the values of those of the
declaration and at equal arguments. -/
theorem TypeDeclaration.instanceRel_inv (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hctx : ValidCtx₀ sig ι ((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue))
    {D : Name} {B₁ B₂ : Term 0 []}
    (h : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D B₁ B₂) :
    ∃ (ls₁ ls₂ : List (Level 0)) (as₁ as₂ : InstanceArgs 0 [] decl.scope),
      B₁ = .inst D qs ls₁ ps as₁ ∧ B₂ = .inst D qs ls₂ ps as₂ ∧ Level.ListEquiv ls ls₁ ∧
      Level.ListEquiv ls ls₂ ∧
      EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
        as₁.toSubst as₂.toSubst := by
  obtain ⟨σ₁, σ₂, hσ, h₁, h₂⟩ := h
  obtain ⟨ls₁, as₁, rfl, hls₁, hσ₁⟩ := decl.blockInstance_atLevels_subst_inv hqp hl h₁
  obtain ⟨ls₂, as₂, rfl, hls₂, hσ₂⟩ := decl.blockInstance_atLevels_subst_inv hqp hl h₂
  exact ⟨ls₁, ls₂, as₁, as₂, rfl, rfl, hls₁, hls₂, EqSubst.levelEquiv
    (Context.substLevels_levelEquiv (fun _ => Level.ofNat_closedValue _) _)
    (EqSubst.levelEquiv_subst hctx hσ₁ hσ₂ hσ)⟩

/-- Two instances that the relation relates at a type of the block are types of sorts of the quality
of the sort of the block. -/
theorem TypeDeclaration.instanceRel_isTypeOfSort (hdecl : .typeDeclaration decl ∈ sig)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    {D : Name} (hD : D ∈ decl.names) {B₁ B₂ : Term 0 []}
    (h : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D B₁ B₂) :
    (∃ k, B₁.IsTypeOfSort sig (decl.sort hqp.inst).quality k) ∧
      ∃ k, B₂.IsTypeOfSort sig (decl.sort hqp.inst).quality k := by
  obtain ⟨σ₁, σ₂, _, h₁, h₂⟩ := h
  obtain ⟨_, hk₁⟩ := decl.blockInstance_isTypeOfSort hdecl hqp.inst hD (.identity decl.scope)
    (fun i => (ls.getFin hl i).closedValue) σ₁
  obtain ⟨_, hk₂⟩ := decl.blockInstance_isTypeOfSort hdecl hqp.inst hD (.identity decl.scope)
    (fun i => (ls.getFin hl i).closedValue) σ₂
  exact ⟨hk₁.levelEquiv h₁, hk₂.levelEquiv h₂⟩

/-- The relation is the data of the clauses of the graph. -/
theorem TypeDeclaration.instanceRel_indexData
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hctx : ValidCtx₀ sig ι
      ((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue)) :
    decl.IndexData qs ls ps (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
    where
  isPer _ := ⟨fun ⟨σ₁, σ₂, h, h₁, h₂⟩ => ⟨σ₂, σ₁, h.symm hctx, h₂, h₁⟩,
    fun ⟨σ₁, _, h, h₁, h₂⟩ ⟨_, σ₃, h', h₂', h₃⟩ => by
      obtain ⟨_, _, rfl, -, hσ₂⟩ := decl.blockInstance_atLevels_subst_inv hqp hl h₂
      obtain ⟨_, _, hB, -, hσ₂'⟩ := decl.blockInstance_atLevels_subst_inv hqp hl h₂'
      cases hB
      exact ⟨σ₁, σ₃, (h.levelEquiv_right fun x => (hσ₂ x).trans (hσ₂' x).symm).trans hctx h', h₁,
        h₃⟩⟩
  support _ _ := fun ⟨_, _, _, h₁, _⟩ => by
    obtain ⟨ls', as', rfl, hls, -⟩ := decl.blockInstance_atLevels_subst_inv hqp hl h₁
    exact ⟨ls', as', hls.symm, rfl⟩
  levelEquiv _ _ _ _ := fun ⟨σ₁, σ₂, h, h₁, h₂⟩ hB => ⟨σ₁, σ₂, h, h₁, h₂.trans hB⟩

/-- An instance of a type of the block whose uniform arguments are those of the type at the
arguments `a` has the uniform arguments of `a`, up to their levels. -/
theorem TypeDeclaration.uniform_of_uniformEquiv (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) {a b : InstanceArgs 0 [] decl.scope} {D : Name}
    {l : List (Level 0)}
    (hu : Term.UniformEquiv decl.varying
      (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue).subst a.toSubst) (.inst D qs l ps b)) :
    InstanceArgs.LevelEquiv (b.uniform decl.varying) (a.uniform decl.varying) := by
  obtain ⟨Δ, _, _, _, _, _, x₁, x₂, e₁, e₂, -, hx⟩ :=
    hu.levelEquiv_left (decl.blockInstance_atLevels_subst hqp hl a D)
  obtain ⟨hΔ, -, -, -, -, h₁⟩ := Term.inst.inj e₁
  obtain rfl := Scope.extend_inj decl.varying hΔ
  cases h₁
  obtain ⟨-, -, -, -, -, h₂⟩ := Term.inst.inj e₂
  cases h₂
  exact hx.symm

/-- Two instances that the relation at the positions relates, at two equal arguments `a₁` and `a₂`
of the parameters, are instances of the type of the position at equal arguments of the parameters,
at levels of the same values as those of the declaration, whose uniform arguments are those of `a₁`
and of `a₂`. -/
theorem TypeDeclaration.positionRel_inv_args (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hctx : ValidCtx₀ sig ι ((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue))
    {a₁ a₂ : InstanceArgs 0 [] decl.scope} {D : Name} {B₁ B₂ : Term 0 []}
    (h : ((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).positionRel sig ι
      (fun D => (decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue) decl.varying a₁.toSubst a₂.toSubst D B₁ B₂) :
    ∃ (ls₁ ls₂ : List (Level 0)) (b₁ b₂ : InstanceArgs 0 [] decl.scope),
      B₁ = .inst D qs ls₁ ps b₁ ∧ B₂ = .inst D qs ls₂ ps b₂ ∧ Level.ListEquiv ls ls₁ ∧
      Level.ListEquiv ls ls₂ ∧
      EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl)) b₁.toSubst b₂.toSubst ∧
      InstanceArgs.LevelEquiv (b₁.uniform decl.varying) (a₁.uniform decl.varying) ∧
      InstanceArgs.LevelEquiv (b₂.uniform decl.varying) (a₂.uniform decl.varying) := by
  obtain ⟨hE₁₂, hu₁, hu₂⟩ := h
  obtain ⟨ls₁, ls₂, b₁, b₂, rfl, rfl, hls₁, hls₂, hb⟩ := decl.instanceRel_inv hqp hl hctx hE₁₂
  exact ⟨ls₁, ls₂, b₁, b₂, rfl, rfl, hls₁, hls₂, hb, decl.uniform_of_uniformEquiv hqp hl hu₁,
    decl.uniform_of_uniformEquiv hqp hl hu₂⟩

/-- Two instances that the relation at the positions of the fields relates, at two equal arguments
`a₁` and `a₂` of the parameters, are instances of the type of the position that the relation
between the instances relates to the instances at the uniform arguments of `a₁` and of `a₂`, each
followed by the arguments that vary of its own side, at the levels of the declaration. -/
theorem TypeDeclaration.positionRel_inv (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels)
    (hctx : ValidCtx₀ sig ι ((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue))
    {a₁ a₂ : InstanceArgs 0 [] decl.scope} {D : Name} {B₁ B₂ : Term 0 []}
    (h : ((decl.params hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).positionRel sig ι
      (fun D => (decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue) decl.varying a₁.toSubst a₂.toSubst D B₁ B₂) :
    ∃ (ls₁ ls₂ : List (Level 0)) (b₁ b₂ : InstanceArgs 0 [] decl.scope),
      B₁ = .inst D qs ls₁ ps b₁ ∧ B₂ = .inst D qs ls₂ ps b₂ ∧
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D B₁
        (.inst D qs ls ps ((a₁.uniform decl.varying).withVarying (b₁.varying decl.varying))) ∧
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D B₁
        (.inst D qs ls ps ((a₂.uniform decl.varying).withVarying (b₂.varying decl.varying))) := by
  obtain ⟨hE₁₂, hu₁, hu₂⟩ := h
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl hctx
  have hE₁₁ := (hE.isPer D).left hE₁₂
  obtain ⟨ls₁, b₁, hls₁, rfl⟩ := hE.support D _ hE₁₁
  obtain ⟨ls₂, b₂, hls₂, rfl⟩ := hE.support D _ ((hE.isPer D).right hE₁₂)
  have key : ∀ {a b : InstanceArgs 0 [] decl.scope} {l : List (Level 0)}, Level.ListEquiv l ls →
      Term.UniformEquiv decl.varying
        (((decl.blockInstance hqp.inst D (.identity decl.scope)).atLevels
        fun i => (ls.getFin hl i).closedValue).subst a.toSubst) (.inst D qs l ps b) →
      Term.LevelEquiv (.inst D qs l ps b)
        (.inst D qs ls ps ((a.uniform decl.varying).withVarying (b.varying decl.varying))) :=
      fun {a b} {_} hl' hu => by
    obtain ⟨Δ, _, _, _, _, _, x₁, x₂, e₁, e₂, -, hx⟩ :=
      hu.levelEquiv_left (decl.blockInstance_atLevels_subst hqp hl a D)
    obtain ⟨hΔ, -, -, -, -, h₁⟩ := Term.inst.inj e₁
    obtain rfl := Scope.extend_inj decl.varying hΔ
    cases h₁
    obtain ⟨-, -, -, -, -, h₂⟩ := Term.inst.inj e₂
    cases h₂
    have hb := hx.symm.withVarying (Args.LevelEquiv.refl (b.varying decl.varying))
    rw [InstanceArgs.withVarying_split] at hb
    exact .inst D qs ps hl' hb
  exact ⟨ls₁, ls₂, b₁, b₂, rfl, rfl, hE.levelEquiv D _ _ _ hE₁₁ (key hls₁ hu₁),
    hE.levelEquiv D _ _ _ hE₁₂ (key hls₂ hu₂)⟩

end

section

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
  {hqp : Instance.AsMany decl.sorts decl.grades qs ps} {hl : ls.length = decl.levels}

/-! ### Graphs

In a signature whose names are distinct, the relations of the destructors, plain and of run time, go
from the levels to their values and back, the level of the sort with them on the way back.
Those at nestings, plain and of run time, only come back from the values to the levels.
The relations of the fields of the instances of the block go to the values of the levels, and the
telescopes of the fields of a constructor at the values of the levels are ones at the levels, with
the positions of their instances at run time. -/

theorem DesRel.atLevels_of_substLevels (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {n : Nat} {s : Quality}
    {rs : Nat → Nest NestLeaf}
    (hrs : ∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs i) (rs i))
    {θ : Subst 0 [] decl.scope} {S : ObsRel}
    (h : DesRel sig ι n (fun m _ => levelRel sig ι m) s rs
      ((T.body hqp.inst).substLevels (ls.getFin hl)) θ S) :
    DesRel sig ι n (fun m _ => levelRel sig ι m) s rs
      ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) θ S :=
  DesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
    (Destructors.substLevels_levelEquiv
      (fun _ => Level.equivalence.symm (Level.ofNat_closedValue _)) _)
    (Subst.LevelEquiv.refl _) hrs

theorem RunDesRel.atLevels_of_substLevels (hd : sig.Distinct) {P : Program}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {n : Nat} {D : Name}
    {rs : Nat → Nest RunNestLeaf}
    (hrs : ∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs i) (rs i))
    {θ : Subst 0 [] decl.scope} {S : RunObsRel}
    (h : RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs
      ((T.body hqp.inst).substLevels (ls.getFin hl)) θ S) :
    RunDesRel sig ι P n (fun m _ => levelRel sig ι m) D rs
      ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) θ S :=
  RunDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
    (Destructors.substLevels_levelEquiv
      (fun _ => Level.equivalence.symm (Level.ofNat_closedValue _)) _)
    (Subst.LevelEquiv.refl _) hrs

theorem DesRel.substLevels_of_atLevels (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {s : Quality}
    {rs : Nat → Nest NestLeaf}
    (hrs : ∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs i) (rs i))
    {θ : Subst 0 [] decl.scope} {S : ObsRel}
    (h : DesRel sig ι (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue) (fun m _ => levelRel sig ι m) s
      rs ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) θ S) :
    DesRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) s rs
      ((T.body hqp.inst).substLevels (ls.getFin hl)) θ S := by
  rw [← decl.sort_atLevels_closedValue hqp hl]
  exact DesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
    (Destructors.substLevels_levelEquiv (fun _ => Level.ofNat_closedValue _) _)
    (Subst.LevelEquiv.refl _) hrs

theorem RunDesRel.substLevels_of_atLevels (hd : sig.Distinct) {P : Program}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {D : Name}
    {rs : Nat → Nest RunNestLeaf}
    (hrs : ∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs i) (rs i))
    {θ : Subst 0 [] decl.scope} {S : RunObsRel}
    (h : RunDesRel sig ι P (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue) (fun m _ => levelRel sig ι m) D
      rs ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) θ S) :
    RunDesRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) D rs
      ((T.body hqp.inst).substLevels (ls.getFin hl)) θ S := by
  rw [← decl.sort_atLevels_closedValue hqp hl]
  exact RunDesRel.levelEquiv hd (levelRel_levelInvariant_lt hd _) h
    (Destructors.substLevels_levelEquiv (fun _ => Level.ofNat_closedValue _) _)
    (Subst.LevelEquiv.refl _) hrs

theorem TelRel.fieldsAt_of_atLevels (hd : sig.Distinct)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope}
    {as : InstanceArgs 0 [] decl.scope} {s : Quality} {R : Name → NestLeaf}
    (hR : ∀ D B B', Term.LevelEquiv B B' → R D B = R D B') {S : FieldsRel}
    (h : TelRel sig ι (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue)
      (fun m _ => levelRel sig ι m) s (fun i => ((c.fields hqp.inst).nestAt decl.names i).map R)
      (((c.fields hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as.toSubst) S) :
    TelRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) s (fun i => ((c.fields hqp.inst).nestAt decl.names i).map R)
      (c.fieldsAt hqp.inst (ls.getFin hl) as) S :=
  decl.sort_atLevels_closedValue hqp hl ▸ TelRel.levelEquiv hd
    (levelRel_levelInvariant_lt hd _) h
    (c.fields_atLevels_subst hqp hl as)
    (fun _ => Nest.map_rel₃
      (r := fun (x y _ : NestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
      (f := R) (g := R) (h := R) (fun D => hR D) _)

theorem RunTelRel.fieldsAt_of_atLevels (hd : sig.Distinct) {P : Program}
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope}
    {as : InstanceArgs 0 [] decl.scope} {Q : Name → RunNestLeaf}
    (hQ : ∀ D B B', Term.LevelEquiv B B' → Q D B = Q D B') {S : RunFieldsRel}
    (h : RunTelRel sig ι P (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue)
      (fun m _ => levelRel sig ι m) (fun i => ((c.fields hqp.inst).nestAt decl.names i).map Q)
      (((c.fields hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as.toSubst) S) :
    RunTelRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (fun i => ((c.fields hqp.inst).nestAt decl.names i).map Q)
      (c.fieldsAt hqp.inst (ls.getFin hl) as) S :=
  decl.sort_atLevels_closedValue hqp hl ▸ RunTelRel.levelEquiv hd
    (levelRel_levelInvariant_lt hd _) h
    (c.fields_atLevels_subst hqp hl as)
    (fun _ => Nest.map_rel₃
      (r := fun (x y _ : RunNestLeaf) => ∀ B B', Term.LevelEquiv B B' → x B = y B')
      (f := Q) (g := Q) (h := Q) (fun D => hQ D) _)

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

/-- Equal types of a sort of the quality `type` compute only to types of sorts of this quality. -/
theorem ValidEqTerm₀.computesToType {A₁ A₂ : Term 0 []} {κ₁ : Universe 0}
    (h : ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁)) (hs : κ₁.quality = .type) :
    A₁.ComputesToType sig ι ∧ A₂.ComputesToType sig ι :=
  ⟨fun v hv => hs ▸ h.computes_isTypeOfSort v hv,
    fun v hv => hs ▸ h.symm.computes_isTypeOfSort v hv⟩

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

/-! ## Telescopes Read at Two Nestings

Two telescopes have the same equality, or the same relation of run time, when their first types do
and their rests do at the terms that they relate, or at any terms after a type with a position. -/

/-- Two telescopes whose first types have no position and compute to types with the same equality,
and whose rests have the same equality at equal terms of them, have the same equality. -/
theorem TelRel.plain_both (hd : sig.Distinct) {n : Nat} {s : Quality}
    {rs₁ rs₂ : Nat → Nest NestLeaf} {q₁ q₂ : Grade} {p : Parameter} {ps : List Parameter}
    {A₁ A₂ w₁ w₂ : Term 0 []} {Θ₁ Θ₂ : Telescope 0 [.var] ps} {F : TermRel}
    (hr₁ : rs₁ 0 = .plain) (hr₂ : rs₂ 0 = .plain) (hc₁ : Computesι sig ι A₁ w₁)
    (hc₂ : Computesι sig ι A₂ w₂) (hF₁ : FieldRel sig ι n (fun m _ => levelRel sig ι m) s w₁ F)
    (hF₂ : FieldRel sig ι n (fun m _ => levelRel sig ι m) s w₂ F)
    (hΘ : ∀ a₁ a₂, F a₁ a₂ → ∃ S,
      TelRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => rs₁ (i + 1))
        (Θ₁.subst₀ (Subst₀.single a₁)) S ∧
      TelRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => rs₂ (i + 1))
        (Θ₂.subst₀ (Subst₀.single a₂)) S) :
    ∃ S, TelRel sig ι n (fun m _ => levelRel sig ι m) s rs₁ (.cons q₁ p A₁ Θ₁) S ∧
      TelRel sig ι n (fun m _ => levelRel sig ι m) s rs₂ (.cons q₂ p A₂ Θ₂) S := by
  have ih := levelRel_isPer_lt (ι := ι) hd n
  let G : Term 0 [] → FieldsRel := Math.Rel₂.ofGraph fun a S =>
    TelRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => rs₁ (i + 1))
      (Θ₁.subst₀ (Subst₀.single a)) S
  have hG : ∀ a S, TelRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => rs₁ (i + 1))
      (Θ₁.subst₀ (Subst₀.single a)) S → G a = S :=
    fun a S hS => Math.Rel₂.ofGraph_eq hS fun _ hS' => TelRel.unique hd ih hS' _ _ hS
  have hresp : ∀ a₁ a₂, F a₁ a₂ → ∀ ts us, G a₁ ts us ↔ G a₂ ts us := fun a₁ a₂ ha ts us => by
    have hFp := FieldRel.isPer hd ih hF₁
    obtain ⟨S, h₁, h₂⟩ := hΘ a₁ a₂ ha
    obtain ⟨S', h₁', h₂'⟩ := hΘ a₂ a₂ (hFp.right ha)
    rw [hG a₁ S h₁, hG a₂ S' h₁']
    exact TelRel.unique hd ih h₂ _ _ h₂' ts us
  refine ⟨FieldsRel.cons F G, .cons hc₁ hF₁ G (fun a ha => ?_) hresp hr₁,
    .cons hc₂ hF₂ G (fun a ha => ?_) hresp hr₂⟩
  · obtain ⟨S, h₁, -⟩ := hΘ a a ha
    rw [hG a S h₁]
    exact h₁
  · obtain ⟨S, h₁, h₂⟩ := hΘ a a ha
    rw [hG a S h₁]
    exact h₂

/-- Two telescopes whose first types are read, each at a nesting with a position, with the same
equality, and whose rests have the same equality at any terms, have the same equality. -/
theorem TelRel.nested_both (hd : sig.Distinct) {n : Nat} {s : Quality}
    {rs₁ rs₂ : Nat → Nest NestLeaf} {q₁ q₂ : Grade} {p : Parameter} {ps : List Parameter}
    {A₁ A₂ : Term 0 []} {Θ₁ Θ₂ : Telescope 0 [.var] ps}
    (hr₁ : rs₁ 0 ≠ .plain) (hr₂ : rs₂ 0 ≠ .plain)
    (hA : ∃ F, NestRel sig ι n (fun m _ => levelRel sig ι m) s (rs₁ 0) A₁ F ∧
      NestRel sig ι n (fun m _ => levelRel sig ι m) s (rs₂ 0) A₂ F)
    (hΘ : ∀ a₁ a₂, ∃ S,
      TelRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => rs₁ (i + 1))
        (Θ₁.subst₀ (Subst₀.single a₁)) S ∧
      TelRel sig ι n (fun m _ => levelRel sig ι m) s (fun i => rs₂ (i + 1))
        (Θ₂.subst₀ (Subst₀.single a₂)) S) :
    ∃ S, TelRel sig ι n (fun m _ => levelRel sig ι m) s rs₁ (.cons q₁ p A₁ Θ₁) S ∧
      TelRel sig ι n (fun m _ => levelRel sig ι m) s rs₂ (.cons q₂ p A₂ Θ₂) S := by
  have ih := levelRel_isPer_lt (ι := ι) hd n
  obtain ⟨F, hF₁, hF₂⟩ := hA
  let a₀ : Term 0 [] := .sort ⟨.type, .zero⟩
  obtain ⟨G, h₀₁, h₀₂⟩ := hΘ a₀ a₀
  refine ⟨FieldsRel.cons F fun _ => G, .nested hr₁ hF₁ G fun a => ?_,
    .nested hr₂ hF₂ G fun a => ?_⟩
  · obtain ⟨S, h₁, h₂⟩ := hΘ a a₀
    have hSG : S = G := Math.Rel₂.ext_of_iff (TelRel.unique hd ih h₂ _ _ h₀₂)
    exact hSG ▸ h₁
  · obtain ⟨S, h₁, h₂⟩ := hΘ a₀ a
    have hSG : S = G := Math.Rel₂.ext_of_iff (TelRel.unique hd ih h₁ _ _ h₀₁)
    exact hSG ▸ h₂

/-- `TelRel.plain_both` for the relations of run time. -/
theorem RunTelRel.plain_both (hd : sig.Distinct) (P : Program) {n : Nat}
    {rs₁ rs₂ : Nat → Nest RunNestLeaf} {q₁ q₂ : Grade} {p : Parameter} {ps : List Parameter}
    {A₁ A₂ w₁ w₂ : Term 0 []} {Θ₁ Θ₂ : Telescope 0 [.var] ps} {F : TermRel} {R : RunRel}
    (hr₁ : rs₁ 0 = .plain) (hr₂ : rs₂ 0 = .plain) (hc₁ : Computesι sig ι A₁ w₁)
    (hc₂ : Computesι sig ι A₂ w₂)
    (hF₁ : FieldRel sig ι n (fun m _ => levelRel sig ι m) .type w₁ F)
    (hF₂ : FieldRel sig ι n (fun m _ => levelRel sig ι m) .type w₂ F)
    (hR₁ : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) w₁ R)
    (hR₂ : RunFieldRel sig ι P n (fun m _ => levelRel sig ι m) w₂ R)
    (hΘ : ∀ a₁ a₂, F a₁ a₂ → ∃ S,
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun i => rs₁ (i + 1))
        (Θ₁.subst₀ (Subst₀.single a₁)) S ∧
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun i => rs₂ (i + 1))
        (Θ₂.subst₀ (Subst₀.single a₂)) S) :
    ∃ S, RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₁ (.cons q₁ p A₁ Θ₁) S ∧
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₂ (.cons q₂ p A₂ Θ₂) S := by
  have ihm := levelRel_isPer_lt (ι := ι) hd n
  have ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
    levelRel_run_unique_lt hd _
  have hrr : ∀ i, Nest.Rel (fun x y : RunNestLeaf => ∀ A H t a, x A H t a ↔ y A H t a)
      (rs₁ (i + 1)) (rs₁ (i + 1)) :=
    fun _ => Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) _
  let G : Term 0 [] → RunFieldsRel := Math.Rel₃.ofGraph fun a S =>
    RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun i => rs₁ (i + 1))
      (Θ₁.subst₀ (Subst₀.single a)) S
  have hG : ∀ a S, RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun i => rs₁ (i + 1))
      (Θ₁.subst₀ (Subst₀.single a)) S → G a = S :=
    fun a S hS => Math.Rel₃.ofGraph_eq hS fun _ hS' => RunTelRel.congr hd ihm ih hS' _ _ hS hrr
  refine ⟨_, .cons hc₁ hF₁ hR₁ G (fun a ha => ?_) hr₁, .cons hc₂ hF₂ hR₂ G (fun a ha => ?_) hr₂⟩
  · obtain ⟨S, h₁, -⟩ := hΘ a a ha
    rw [hG a S h₁]
    exact h₁
  · obtain ⟨S, h₁, h₂⟩ := hΘ a a ha
    rw [hG a S h₁]
    exact h₂

/-- `TelRel.nested_both` for the relations of run time. -/
theorem RunTelRel.nested_both (hd : sig.Distinct) (P : Program) {n : Nat}
    {rs₁ rs₂ : Nat → Nest RunNestLeaf} {q₁ q₂ : Grade} {p : Parameter} {ps : List Parameter}
    {A₁ A₂ : Term 0 []} {Θ₁ Θ₂ : Telescope 0 [.var] ps}
    (hr₁ : rs₁ 0 ≠ .plain) (hr₂ : rs₂ 0 ≠ .plain)
    (hA : ∃ R, RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (rs₁ 0) A₁ R ∧
      RunNestRel sig ι P n (fun m _ => levelRel sig ι m) (rs₂ 0) A₂ R)
    (hΘ : ∀ a₁ a₂, ∃ S,
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun i => rs₁ (i + 1))
        (Θ₁.subst₀ (Subst₀.single a₁)) S ∧
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun i => rs₂ (i + 1))
        (Θ₂.subst₀ (Subst₀.single a₂)) S)
    (hκ₁ : (∃ νs, rs₁ 0 = .inst νs) → p.usage ∉ Mode.oneOne.erased → A₁.ComputesToType sig ι)
    (hκ₂ : (∃ νs, rs₂ 0 = .inst νs) → p.usage ∉ Mode.oneOne.erased → A₂.ComputesToType sig ι) :
    ∃ S, RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₁ (.cons q₁ p A₁ Θ₁) S ∧
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs₂ (.cons q₂ p A₂ Θ₂) S := by
  have ihm := levelRel_isPer_lt (ι := ι) hd n
  have ih : ∀ m, m < n → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
    levelRel_run_unique_lt hd _
  have hrr : ∀ (rs : Nat → Nest RunNestLeaf) i,
      Nest.Rel (fun x y : RunNestLeaf => ∀ A H t a, x A H t a ↔ y A H t a)
        (rs (i + 1)) (rs (i + 1)) :=
    fun _ _ => Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) _
  obtain ⟨R, hR₁, hR₂⟩ := hA
  let a₀ : Term 0 [] := .sort ⟨.type, .zero⟩
  obtain ⟨G, h₀₁, h₀₂⟩ := hΘ a₀ a₀
  refine ⟨RunFieldsRel.cons (RunRel.atGrade _ R) fun _ => G,
    .nested hr₁ hR₁ G (fun a => ?_) hκ₁, .nested hr₂ hR₂ G (fun a => ?_) hκ₂⟩
  · obtain ⟨S, h₁, h₂⟩ := hΘ a a₀
    have hSG : S = G := Math.Rel₃.ext_of_iff (RunTelRel.congr hd ihm ih h₂ _ _ h₀₂ (hrr rs₂))
    exact hSG ▸ h₁
  · obtain ⟨S, h₁, h₂⟩ := hΘ a₀ a
    have hSG : S = G := Math.Rel₃.ext_of_iff (RunTelRel.congr hd ihm ih h₁ _ _ h₀₁ (hrr rs₁))
    exact hSG ▸ h₂

theorem ValidEqFields₀.telRel (hd : sig.Distinct) {κ : Universe 0} {names : List Name}
    {E P : IndexRel (Term 0 [])} (R₁ R₂ : Name → NestLeaf)
    (hR₁ : ∀ D, Term.LevelInvariant (R₁ D)) (hR₂ : ∀ D, Term.LevelInvariant (R₂ D))
    (hR : ∀ D B₁ B₂, E D B₁ B₂ → ∀ t u, R₁ D B₁ t u ↔ R₂ D B₂ t u)
    (hP : ∀ D B₁ B₂, P D B₁ B₂ → E D B₁ B₂) :
    {ps : List Parameter} → {rs : Nat → Nest Name} → {Θ₁ Θ₂ : Telescope 0 [] ps} →
      (∀ i D, rs i = .direct D → ∀ B₁ B₂, E D B₁ B₂ →
        (∃ k, B₁.IsTypeOfSort sig κ.quality k) ∧ ∃ k, B₂.IsTypeOfSort sig κ.quality k) →
      ValidEqFields₀ sig ι κ names E P rs Θ₁ Θ₂ →
      ∃ S, TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
          (fun i => (rs i).map R₁) Θ₁ S ∧
        TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
          (fun i => (rs i).map R₂) Θ₂ S
  | [], _, .nil, .nil, _, _ => ⟨FieldsRel.nil, .nil, .nil⟩
  | _ :: _, rs, .cons q₁ p A₁ Θ₁, .cons q₂ _ A₂ Θ₂, hdir, h => by
    have hdir' : ∀ i D, rs (i + 1) = .direct D → _ := fun i D => hdir (i + 1) D
    have hnested : rs 0 ≠ .plain →
        (∃ F, NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            ((rs 0).map R₁) A₁ F ∧
          NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            ((rs 0).map R₂) A₂ F) →
        (∀ v₁ v₂, ValidEqFields₀ sig ι κ names E P (fun i => rs (i + 1))
          (Θ₁.subst₀ (Subst₀.single v₁)) (Θ₂.subst₀ (Subst₀.single v₂))) →
        ∃ S, TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            (fun i => (rs i).map R₁) (.cons q₁ p A₁ Θ₁) S ∧
          TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            (fun i => (rs i).map R₂) (.cons q₂ p A₂ Θ₂) S := fun hr hA hΘ =>
      TelRel.nested_both hd (fun h => hr (Nest.map_eq_plain.1 h))
        (fun h => hr (Nest.map_eq_plain.1 h)) hA
        fun a₁ a₂ => ValidEqFields₀.telRel hd R₁ R₂ hR₁ hR₂ hR hP hdir' (hΘ a₁ a₂)
    rw [ValidEqFields₀] at h
    split at h
    · rename_i hr
      obtain ⟨⟨κ₁, hκ, hA⟩, -, hΘ⟩ := h
      obtain ⟨w₁, w₂, F, hc₁, hc₂, hF₁, hF₂, hFv⟩ := hA.fieldRel hκ.1 (hκ.2 Fin.elim0)
      exact TelRel.plain_both hd (by show (rs 0).map _ = _; rw [hr]; rfl)
        (by show (rs 0).map _ = _; rw [hr]; rfl) hc₁ hc₂ hF₁ hF₂ fun a₁ a₂ ha =>
          ValidEqFields₀.telRel hd R₁ R₂ hR₁ hR₂ hR hP hdir' (hΘ a₁ a₂ (hFv a₁ a₂ ha))
    · rename_i D hr
      obtain ⟨hE, hΘ⟩ := h
      have hE := hP _ _ _ hE
      obtain ⟨hk₁, hk₂⟩ := hdir 0 D hr A₁ A₂ hE
      refine hnested (fun h => nomatch hr.symm.trans h) ⟨R₁ D A₁, ?_, ?_⟩ hΘ
      · rw [hr]
        exact .direct hk₁
      · rw [hr, Math.Rel₂.ext_of_iff (hR D _ _ hE)]
        exact .direct hk₂
    · rename_i νs hr
      obtain ⟨hN, -, -, -, -, hΘ⟩ := h
      exact hnested (fun h => nomatch hr.symm.trans h) (hr ▸ hN R₁ R₂ hR₁ hR₂ hR) hΘ

theorem ValidEqTelescope₀.telRel (hd : sig.Distinct) {κ : Universe 0} :
    {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} → ValidEqTelescope₀ sig ι κ Θ₁ Θ₂ →
    ∃ S, TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality (fun _ => .plain)
        Θ₁ S ∧
      TelRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality (fun _ => .plain)
        Θ₂ S
  | [], .nil, .nil, _ => ⟨FieldsRel.nil, .nil, .nil⟩
  | _ :: _, .cons _ _ _ _, .cons _ _ _ _, h => by
    rw [ValidEqTelescope₀] at h
    obtain ⟨⟨κ₁, hκ, hA⟩, hΘ⟩ := h
    obtain ⟨w₁, w₂, F, hc₁, hc₂, hF₁, hF₂, hFv⟩ := hA.fieldRel hκ.1 (hκ.2 Fin.elim0)
    exact TelRel.plain_both hd rfl rfl hc₁ hc₂ hF₁ hF₂ fun a₁ a₂ ha =>
      ValidEqTelescope₀.telRel hd (hΘ a₁ a₂ (hFv a₁ a₂ ha))

theorem ValidEqFields₀.runTelRel (hd : sig.Distinct) (P : Program) {κ : Universe 0}
    (hs : κ.quality = .type) {names : List Name} {E P' : IndexRel (Term 0 [])}
    (R₁ R₂ : Name → RunNestLeaf)
    (hI₁ : ∀ D, Term.LevelInvariant (R₁ D)) (hI₂ : ∀ D, Term.LevelInvariant (R₂ D))
    (hR : ∀ D B₁ B₂, E D B₁ B₂ → ∀ H t a, R₁ D B₁ H t a ↔ R₂ D B₂ H t a)
    (hP : ∀ D B₁ B₂, P' D B₁ B₂ → E D B₁ B₂) :
    {ps : List Parameter} → {rs : Nat → Nest Name} → {Θ₁ Θ₂ : Telescope 0 [] ps} →
      ValidEqFields₀ sig ι κ names E P' rs Θ₁ Θ₂ →
      ∃ S, RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
          (fun i => (rs i).map R₁) Θ₁ S ∧
        RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
          (fun i => (rs i).map R₂) Θ₂ S
  | [], _, .nil, .nil, _ => ⟨RunFieldsRel.nil, .nil, .nil⟩
  | _ :: _, rs, .cons q₁ p A₁ Θ₁, .cons q₂ _ A₂ Θ₂, h => by
    have hnested : rs 0 ≠ .plain →
        (∃ R, RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            ((rs 0).map R₁) A₁ R ∧
          RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            ((rs 0).map R₂) A₂ R) →
        ((∃ νs, rs 0 = .inst νs) → p.usage ∉ Mode.oneOne.erased →
          A₁.ComputesToType sig ι ∧ A₂.ComputesToType sig ι) →
        (∀ v₁ v₂, ValidEqFields₀ sig ι κ names E P' (fun i => rs (i + 1))
          (Θ₁.subst₀ (Subst₀.single v₁)) (Θ₂.subst₀ (Subst₀.single v₂))) →
        ∃ S, RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            (fun i => (rs i).map R₁) (.cons q₁ p A₁ Θ₁) S ∧
          RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            (fun i => (rs i).map R₂) (.cons q₂ p A₂ Θ₂) S := fun hr hA hc hΘ =>
      RunTelRel.nested_both hd P (fun h => hr (Nest.map_eq_plain.1 h))
        (fun h => hr (Nest.map_eq_plain.1 h)) hA
        (fun a₁ a₂ => ValidEqFields₀.runTelRel hd P hs R₁ R₂ hI₁ hI₂ hR hP (hΘ a₁ a₂))
        (fun ⟨_, h⟩ hp => (hc (Nest.map_eq_inst h) hp).1)
        fun ⟨_, h⟩ hp => (hc (Nest.map_eq_inst h) hp).2
    rw [ValidEqFields₀] at h
    split at h
    · rename_i hr
      obtain ⟨⟨κ₁, hκ, hA⟩, -, hΘ⟩ := h
      obtain ⟨w₁, w₂, F, hc₁, hc₂, hF₁, hF₂, hFv⟩ := hA.fieldRel hκ.1 (hκ.2 Fin.elim0)
      obtain ⟨w₁', w₂', R, hc₁', hc₂', hR₁, hR₂⟩ := hA.runFieldRel P (hκ.2 Fin.elim0)
      cases Computesι.det hd hc₁ hc₁'
      cases Computesι.det hd hc₂ hc₂'
      rw [hs] at hF₁ hF₂
      exact RunTelRel.plain_both hd P (by show (rs 0).map _ = _; rw [hr]; rfl)
        (by show (rs 0).map _ = _; rw [hr]; rfl) hc₁ hc₂ hF₁ hF₂ hR₁ hR₂ fun a₁ a₂ ha =>
          ValidEqFields₀.runTelRel hd P hs R₁ R₂ hI₁ hI₂ hR hP (hΘ a₁ a₂ (hFv a₁ a₂ ha))
    · rename_i D hr
      obtain ⟨hE, hΘ⟩ := h
      refine hnested (fun h => nomatch hr.symm.trans h) ⟨R₁ D A₁, ?_, ?_⟩ ?_ hΘ
      · rw [hr]
        exact .direct
      · rw [hr, Math.Rel₃.ext_of_iff (hR D _ _ (hP _ _ _ hE))]
        exact .direct
      · exact fun ⟨_, h⟩ => nomatch hr.symm.trans h
    · rename_i νs hr
      obtain ⟨-, hN, -, hc, -, hΘ⟩ := h
      exact hnested (fun h => nomatch hr.symm.trans h) (hr ▸ hN hs P R₁ R₂ hI₁ hI₂ hR)
        (fun _ => hc) hΘ

theorem ValidEqTelescope₀.runTelRel (hd : sig.Distinct) (P : Program) {κ : Universe 0}
    (hs : κ.quality = .type) :
    {ps : List Parameter} → {Θ₁ Θ₂ : Telescope 0 [] ps} → ValidEqTelescope₀ sig ι κ Θ₁ Θ₂ →
    ∃ S, RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ₁
        S ∧
      RunTelRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m) (fun _ => .plain) Θ₂
        S
  | [], .nil, .nil, _ => ⟨RunFieldsRel.nil, .nil, .nil⟩
  | _ :: _, .cons _ _ _ _, .cons _ _ _ _, h => by
    rw [ValidEqTelescope₀] at h
    obtain ⟨⟨κ₁, hκ, hA⟩, hΘ⟩ := h
    obtain ⟨w₁, w₂, F, hc₁, hc₂, hF₁, hF₂, hFv⟩ := hA.fieldRel hκ.1 (hκ.2 Fin.elim0)
    obtain ⟨w₁', w₂', R, hc₁', hc₂', hR₁, hR₂⟩ := hA.runFieldRel P (hκ.2 Fin.elim0)
    cases Computesι.det hd hc₁ hc₁'
    cases Computesι.det hd hc₂ hc₂'
    rw [hs] at hF₁ hF₂
    exact RunTelRel.plain_both hd P rfl rfl hc₁ hc₂ hF₁ hF₂ hR₁ hR₂ fun a₁ a₂ ha =>
      ValidEqTelescope₀.runTelRel hd P hs (hΘ a₁ a₂ (hFv a₁ a₂ ha))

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
    {E P : IndexRel (Term 0 [])} :
    {ps : List Parameter} → {rs : Nat → Nest Name} → {Θ₁ Θ₂ : Telescope 0 [] ps} →
      ValidEqFields₀ sig ι κ names E P rs Θ₁ Θ₂ →
      (∀ D ∈ names, ∀ B₁ B₂, P D B₁ B₂ → ValidEqTerm₀ sig ι B₁ B₂ (.sort κ)) →
      Θ₁.NestHeads sig ι κ.level.closedValue κ.quality (fun i => ∃ νs, rs i = .inst νs)
  | [], _, .nil, .nil, _, _ => trivial
  | _ :: _, rs, .cons _ _ A₁ Θ₁, .cons _ _ A₂ Θ₂, h, hI => by
    rw [ValidEqFields₀] at h
    rw [Telescope.NestHeads]
    split at h
    · rename_i hr
      exact ⟨fun ⟨_, h'⟩ => (nomatch hr.symm.trans h'), fun a ha =>
        ValidEqFields₀.nestHeads (h.2.2 a a ha) hI⟩
    · rename_i D hr
      exact ⟨fun ⟨_, h'⟩ => (nomatch hr.symm.trans h'), fun a _ =>
        ValidEqFields₀.nestHeads (h.2 a a) hI⟩
    · rename_i νs hr
      obtain ⟨-, -, -, -, hS, hΘ⟩ := h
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

/-- The relation of run time of the fields of a telescope `x : A ▶ p, Θ` relates terms at which the
types of the entries that run time uses compute only to types of sorts of the quality `type`, when
`A` does so if run time uses `p` and the relations of the rest do so at each term of `A`, or at each
term when `A` has a position. -/
theorem RunTelRel.usedTypes_cons (hd : sig.Distinct) {P : Program} {n : Nat}
    {rs : Nat → Nest RunNestLeaf} {q : Grade} {p : Parameter} {ps : List Parameter}
    {A : Term 0 []} {Θ : Telescope 0 [.var] ps} {S : RunFieldsRel}
    (h : RunTelRel sig ι P n (fun m _ => levelRel sig ι m) rs (.cons q p A Θ) S)
    (hA : p.usage ∉ Mode.oneOne.erased → A.ComputesToType sig ι)
    (hΘ : ∀ a, (rs 0 = .plain → ValidEqTerm₀ sig ι a a A) → ∀ G,
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun i => rs (i + 1))
        (Θ.subst₀ (Subst₀.single a)) G →
      ∀ H ts bs, G H ts bs → (Θ.subst₀ (Subst₀.single a)).UsedTypes sig ι ts) :
    ∀ H ts bs, S H ts bs → (Telescope.cons q p A Θ).UsedTypes sig ι ts := by
  intro H ts bs hS
  cases h with
  | cons hc hF _ G hG hrs =>
    match ts, bs, hS with
    | .cons t ts, _ :: bs, ⟨⟨ht, _⟩, hS⟩ =>
      rw [Telescope.UsedTypes]
      exact ⟨hA, hΘ t (fun _ => FieldRel.validEqTerm hd hF hc ht) _ (hG t ht) H ts bs hS⟩
  | nested hrs _ G hG _ =>
    match ts, bs, hS with
    | .cons t ts, _ :: bs, ⟨_, hS⟩ =>
      rw [Telescope.UsedTypes]
      exact ⟨hA, hΘ t (fun h => absurd h hrs) _ (hG t) H ts bs hS⟩

/-- A relation of run time of the first of two equal fields relates terms at which the types of the
entries that run time uses compute only to types of sorts of the quality `type`, when the instances
that `P'` relates at the recursive fields do so. -/
theorem ValidEqFields₀.usedTypes (hd : sig.Distinct) {P : Program} {n : Nat} {κ : Universe 0}
    {names : List Name} {E P' : IndexRel (Term 0 [])} (Q : Name → RunNestLeaf) :
    {ps : List Parameter} → {rs : Nat → Nest Name} → {Θ₁ Θ₂ : Telescope 0 [] ps} →
      (∀ i D, rs i = .direct D → ∀ B₁ B₂, P' D B₁ B₂ → B₁.ComputesToType sig ι) →
      ValidEqFields₀ sig ι κ names E P' rs Θ₁ Θ₂ → ∀ S,
      RunTelRel sig ι P n (fun m _ => levelRel sig ι m) (fun i => (rs i).map Q) Θ₁ S →
      ∀ H ts bs, S H ts bs → Θ₁.UsedTypes sig ι ts
  | [], _, .nil, .nil, _, _, _, _ => fun _ _ _ _ => trivial
  | _ :: _, rs, .cons _ _ A₁ _, .cons _ _ A₂ _, hdir, h, _, hS => by
    have hdir' : ∀ i D, rs (i + 1) = .direct D → _ := fun i D => hdir (i + 1) D
    rw [ValidEqFields₀] at h
    split at h
    · rename_i hr
      obtain ⟨-, hc, hΘ⟩ := h
      exact RunTelRel.usedTypes_cons hd hS (fun hu => (hc hu).1) fun a ha G hG =>
        ValidEqFields₀.usedTypes hd Q hdir'
          (hΘ a a (ha (by show (rs 0).map Q = _; rw [hr]; rfl))) G hG
    · rename_i D hr
      obtain ⟨hP, hΘ⟩ := h
      exact RunTelRel.usedTypes_cons hd hS (fun _ => hdir 0 D hr A₁ A₂ hP) fun a _ G hG =>
        ValidEqFields₀.usedTypes hd Q hdir' (hΘ a a) G hG
    · obtain ⟨-, -, -, hc, -, hΘ⟩ := h
      exact RunTelRel.usedTypes_cons hd hS (fun hu => (hc hu).1) fun a _ G hG =>
        ValidEqFields₀.usedTypes hd Q hdir' (hΘ a a) G hG

theorem NestRel.plain_validEqTerm_iff (hd : sig.Distinct) {n : Nat} {s : Quality} {A : Term 0 []}
    {F : TermRel} (h : NestRel sig ι n (fun m _ => levelRel sig ι m) s .plain A F)
    (t u : Term 0 []) :
    F t u ↔ ValidEqTerm₀ sig ι t u A := by
  cases h with
  | plain hc hF => exact ⟨hF.validEqTerm hd hc, hF.of_validEqTerm hc⟩

/-- At a nesting whose positions give the equality of the terms of each instance, the graph of the
nestings gives the equality of the terms of the type, when the type of a nested instance is a type
of a sort. -/
theorem NestRel.validEqTerm_iff (hd : sig.Distinct) {n : Nat} {s : Quality} {τ : Nest NestLeaf}
    {A : Term 0 []} {F : TermRel} (h : NestRel sig ι n (fun m _ => levelRel sig ι m) s τ A F)
    (hτ : Nest.All (fun Y => ∀ A t u, Y A t u ↔ ValidEqTerm₀ sig ι t u A) τ)
    (hA : (∃ νs, τ = .inst νs) → ∃ κ₁ : Universe 0, κ₁.quality ≤ s ∧ κ₁.level.closedValue ≤ n ∧
      ValidEqTerm₀ sig ι A A (.sort κ₁)) (t u : Term 0 []) :
    F t u ↔ ValidEqTerm₀ sig ι t u A := by
  have hagree : ∀ s' F', NestRel sig ι n (fun m _ => levelRel sig ι m) s' .plain A F' →
      ∀ t u, F t u ↔ ValidEqTerm₀ sig ι t u A := fun _ _ h' t u =>
    (levelRel_nest_agree hd h (Nest.All.rel₃ (r := fun Y _ _ => ∀ A s' F',
        NestRel sig ι n (fun m _ => levelRel sig ι m) s' .plain A F' → ∀ t u, Y A t u ↔ F' t u)
      (fun _ hY A _ _ hP t u => (hY A t u).trans (hP.plain_validEqTerm_iff hd t u).symm) hτ) h'
        t u).trans
      (h'.plain_validEqTerm_iff hd t u)
  have hsort : (∃ νs, τ = .inst νs) → (F t u ↔ ValidEqTerm₀ sig ι t u A) := fun hi => by
    obtain ⟨_, hs, hn, hv⟩ := hA hi
    obtain ⟨_, _, F', hc, _, hF, _, _⟩ := hv.fieldRel hs hn
    exact hagree s F' (.plain hc hF) t u
  cases h with
  | plain hc hF => exact ⟨hF.validEqTerm hd hc, hF.of_validEqTerm hc⟩
  | direct _ =>
    cases hτ with
    | direct hY => exact hY A t u
  | codata | codataProp | data | dataProp => exact hsort ⟨_, rfl⟩

theorem TelRel.of_eqSubst {n : Nat} {s : Quality} :
    {ps : List Parameter} → {Θ : Telescope 0 [] ps} → {S : FieldsRel} →
      {rs : Nat → Nest NestLeaf} →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S →
      Θ.NestHeads sig ι n s (fun i => ∃ νs, rs i = .inst νs) →
      (∀ i, Nest.All (fun Y => ∀ A t u, Y A t u ↔ ValidEqTerm₀ sig ι t u A) (rs i)) →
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
      (∀ i, Nest.All (fun Y => ∀ A t u, Y A t u ↔ ValidEqTerm₀ sig ι t u A) (rs i)) →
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
      (∀ i D, rs[i]?.join = some D → ∃ Y, rs' i = .direct Y ∧ ∀ A t u, Y A t u → Rf D t u) →
      (ts us : Terms 0 []) → S ts us →
        Terms.RecRel Rf rs ts us
  | [], .nil, _, _, .nil, rs, _, .nil, .nil, _ => by
    cases rs with
    | nil => trivial
    | cons o _ => cases o <;> trivial
  | [], .nil, _, _, .nil, _, _, .nil, .cons .., h => nomatch h
  | [], .nil, _, _, .nil, _, _, .cons .., _, h => nomatch h
  | _ :: ps, .cons q p A Θ, _, rs', h', rs, hrs, ts₀, us₀, hS => by
    have htail : ∀ i D, rs.tail[i]?.join = some D →
        ∃ Y, rs' (i + 1) = .direct Y ∧ ∀ A t u, Y A t u → Rf D t u :=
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
          obtain ⟨_, hR, -⟩ := hrs 0 D rfl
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
          obtain ⟨_, hR, hY⟩ := hrs 0 D rfl
          rw [hR] at hF
          cases hF with
          | direct _ => exact ⟨hY _ _ _ htu, ih⟩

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
    (hτ : ∀ i, Nest.All (fun Y => ∀ A t u, Y A t u ↔ ValidEqTerm₀ sig ι t u A) (rs i))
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

section

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
  {hqp : Instance.AsMany decl.sorts decl.grades qs ps} {hl : ls.length = decl.levels}

/-- The equality of the terms of the fields of the constructor `c` of the block at a closed instance
`A` of one of its types, which the graph of the sort of the block gives its fields at the levels and
the arguments of `A`, where `R` gives the relations at the positions. -/
def TypeDeclaration.fieldsRelAt (sig : Signature) (ι : Interpretation) (decl : TypeDeclaration)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (R : Name → NestLeaf) (c : Constructor decl.sorts decl.grades decl.levels decl.scope) :
    Term 0 [] → FieldsRel :=
  Math.Rel₂.ofGraph fun A S => ∃ (D : Name) (ls' : List (Level 0)) (hl' : ls'.length = decl.levels)
    (as' : InstanceArgs 0 [] decl.scope), A = .inst D qs ls' ps as' ∧
    TelRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
      (fun i => ((c.fields hqp.inst).nestAt decl.names i).map R)
      (c.fieldsAt hqp.inst (ls'.getFin hl') as') S

theorem TypeDeclaration.fieldsRelAt_eq (hd : sig.Distinct) {R : Name → NestLeaf}
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} {D : Name}
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) {as' : InstanceArgs 0 [] decl.scope}
    {S : FieldsRel}
    (h : TelRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
      (fun i => ((c.fields hqp.inst).nestAt decl.names i).map R)
      (c.fieldsAt hqp.inst (ls'.getFin hl') as') S) :
    decl.fieldsRelAt sig ι hqp hl R c (.inst D qs ls' ps as') = S :=
  Math.Rel₂.ofGraph_eq ⟨D, ls', hl', as', rfl, h⟩ fun _ ⟨_, _, _, _, hA, h'⟩ => by
    cases hA
    exact TelRel.unique hd (levelRel_isPer_lt hd _) h' _ _ h

theorem TelRel.fieldsAt_of_atLevels_equiv (hd : sig.Distinct)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope}
    {as : InstanceArgs 0 [] decl.scope} {s : Quality} {R : Name → NestLeaf}
    (hR : ∀ D B B', Term.LevelEquiv B B' → R D B = R D B') {S : FieldsRel}
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) (hls : Level.ListEquiv ls ls')
    (h : TelRel sig ι (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue)
      (fun m _ => levelRel sig ι m) s (fun i => ((c.fields hqp.inst).nestAt decl.names i).map R)
      (((c.fields hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as.toSubst) S) :
    TelRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) s (fun i => ((c.fields hqp.inst).nestAt decl.names i).map R)
      (c.fieldsAt hqp.inst (ls'.getFin hl') as) S := by
  have hρ := hls.closedValues hl hl'
  rw [← decl.sort_atLevels_closedValue hqp hl, hρ]
  rw [hρ] at h
  have h' := TelRel.fieldsAt_of_atLevels (hqp := hqp) (hl := hl') hd hR h
  rwa [← decl.sort_atLevels_closedValue hqp hl'] at h'

/-- The graph of the sort of the block gives the fields of a constructor at two equal arguments of
the parameters, at the values of the levels, the same equality, for two relations given at the
positions that are the same at two instances that the relation between the instances relates and at
two instances equal up to the values of their levels. -/
theorem ValidTypeDeclaration.telRel_atLevels (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {R₁ R₂ : Name → NestLeaf}
    (hR₁ : ∀ D, Term.LevelInvariant (R₁ D)) (hR₂ : ∀ D, Term.LevelInvariant (R₂ D))
    (hR : ∀ D B₁ B₂, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D
      B₁ B₂ → ∀ t u, R₁ D B₁ t u ↔ R₂ D B₂ t u)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst) :
    ∃ S, TelRel sig ι (((decl.sort hqp.inst).atLevels
          fun i => (ls.getFin hl i).closedValue).level.closedValue)
        (fun m _ => levelRel sig ι m) ((decl.sort hqp.inst).atLevels
          fun i => (ls.getFin hl i).closedValue).quality
        (fun i => ((c.fields hqp.inst).nestAt decl.names i).map R₁)
        (((c.fields hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).subst as₁.toSubst)
        S ∧
      TelRel sig ι (((decl.sort hqp.inst).atLevels
          fun i => (ls.getFin hl i).closedValue).level.closedValue)
        (fun m _ => levelRel sig ι m) ((decl.sort hqp.inst).atLevels
          fun i => (ls.getFin hl i).closedValue).quality
        (fun i => ((c.fields hqp.inst).nestAt decl.names i).map R₂)
        (((c.fields hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).subst as₂.toSubst)
        S := by
  have hF := hv.fieldsAtClosedLevels hqp hl hadm has T hT c hc
  have hdir : ∀ i D, (c.fields hqp.inst).nestAt decl.names i = .direct D →
      ∀ B₁ B₂, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D B₁ B₂ →
        (∃ k, B₁.IsTypeOfSort sig
          ((decl.sort hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).quality k) ∧
        ∃ k, B₂.IsTypeOfSort sig
          ((decl.sort hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).quality k :=
      fun i D hr _ _ hB => by
    have hD := Telescope.nestAt_all decl.names (c.fields hqp.inst) i
    rw [hr] at hD
    cases hD with
    | direct hD => exact decl.instanceRel_isTypeOfSort hdecl hqp hl hD hB
  exact hF.telRel hd R₁ R₂ hR₁ hR₂ hR (fun _ _ _ h => by exact h.1) hdir

/-- Two relations given at the positions that are the same at two instances that the relation
between the instances relates and at two instances equal up to the values of their levels give the
fields of a constructor at two instances that it relates the same equality, which the graph of the
sort gives the fields at each of them. -/
theorem ValidTypeDeclaration.fieldsRelAt_iff (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {R₁ R₂ : Name → NestLeaf}
    (hR₁ : ∀ D, Term.LevelInvariant (R₁ D))
    (hR₂ : ∀ D, Term.LevelInvariant (R₂ D))
    (hR : ∀ D B₁ B₂, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D
      B₁ B₂ → ∀ t u, R₁ D B₁ t u ↔ R₂ D B₂ t u)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {A₁ A₂ : Term 0 []}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name A₁ A₂) :
    ∃ (ls₁ ls₂ : List (Level 0)) (hl₁ : ls₁.length = decl.levels)
      (hl₂ : ls₂.length = decl.levels) (as₁ as₂ : InstanceArgs 0 [] decl.scope),
      A₁ = .inst T.name qs ls₁ ps as₁ ∧ A₂ = .inst T.name qs ls₂ ps as₂ ∧
      TelRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
        (fun i => ((c.fields hqp.inst).nestAt decl.names i).map R₁)
        (c.fieldsAt hqp.inst (ls₁.getFin hl₁) as₁) (decl.fieldsRelAt sig ι hqp hl R₁ c A₁) ∧
      TelRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
        (fun i => ((c.fields hqp.inst).nestAt decl.names i).map R₂)
        (c.fieldsAt hqp.inst (ls₂.getFin hl₂) as₂) (decl.fieldsRelAt sig ι hqp hl R₂ c A₂) ∧
      ∀ ts us, decl.fieldsRelAt sig ι hqp hl R₁ c A₁ ts us ↔
        decl.fieldsRelAt sig ι hqp hl R₂ c A₂ ts us := by
  obtain ⟨ls₁, ls₂, as₁, as₂, rfl, rfl, hls₁, hls₂, has⟩ :=
    decl.instanceRel_inv hqp hl (hv.params hqp.inst hadm _) hA
  have hl₁ : ls₁.length = decl.levels := hls₁.length_eq.symm.trans hl
  have hl₂ : ls₂.length = decl.levels := hls₂.length_eq.symm.trans hl
  obtain ⟨S', h₁, h₂⟩ := hv.telRel_atLevels hd hdecl hqp hl hadm hR₁ hR₂ hR hT hc has
  have h₁' := TelRel.fieldsAt_of_atLevels_equiv hd hR₁ hl₁ hls₁ h₁
  have h₂' := TelRel.fieldsAt_of_atLevels_equiv hd hR₂ hl₂ hls₂ h₂
  rw [TypeDeclaration.fieldsRelAt_eq hd hl₁ h₁', TypeDeclaration.fieldsRelAt_eq hd hl₂ h₂']
  exact ⟨ls₁, ls₂, hl₁, hl₂, as₁, as₂, rfl, rfl, h₁', h₂', fun _ _ => .rfl⟩

/-- The premises of the clauses of the data types of the block, for the relations that a family
gives at the positions by `leaf`, which do not depend on how the levels of an instance are written
and are, at an instance of the support of the relation between the instances, a function `G` of the
family at it. -/
theorem ValidTypeDeclaration.fieldsRelAt_premises (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {α : Type} {leaf : Family (Term 0 []) α → Name → NestLeaf}
    (G : (α → Prop) → TermRel)
    (hinv : ∀ X D B B', Term.LevelEquiv B B' → leaf X D B = leaf X D B')
    (hleaf : ∀ X : Family (Term 0 []) α,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ D B, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D B B →
        leaf X D B = G (X D B)) :
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (ls' : List (Level 0))
        (hl' : ls'.length = decl.levels) (as' : InstanceArgs 0 [] decl.scope),
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name
        (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
      TelRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
        (fun i => ((c.fields hqp.inst).nestAt decl.names i).map (leaf X))
        (c.fieldsAt hqp.inst (ls'.getFin hl') as')
        (decl.fieldsRelAt sig ι hqp hl (leaf X) c (.inst T'.name qs ls' ps as'))) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ A,
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name A A →
      ∀ ts us, decl.fieldsRelAt sig ι hqp hl (leaf X) c A ts us ↔
        decl.fieldsRelAt sig ι hqp hl
          (leaf (X.restrict
            (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)))
          c A ts us) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ A A',
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name A A' →
      ∀ ts us, decl.fieldsRelAt sig ι hqp hl (leaf X) c A ts us ↔
        decl.fieldsRelAt sig ι hqp hl (leaf X) c A' ts us) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  have hresp : ∀ X : Family (Term 0 []) α,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ D B₁ B₂, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D B₁ B₂ →
        ∀ t u, leaf X D B₁ t u ↔ leaf X D B₂ t u := fun X hX D B₁ B₂ hB t u => by
    rw [hleaf X hX D B₁ ((hE.isPer D).left hB), hleaf X hX D B₂ ((hE.isPer D).right hB),
      hX.eq hB]
  refine ⟨fun X hX T' hT' c hc ls' hl' as' hA => ?_, fun X hX T' hT' c hc A hA => ?_,
    fun X hX T' hT' c hc A A' hA => ?_⟩
  · obtain ⟨_, _, _, _, _, _, h₁, -, ht, -, -⟩ := hv.fieldsRelAt_iff hd hdecl hqp hl hadm
      (hinv X) (hinv X) (hresp X hX) hT' hc hA
    cases h₁
    exact ht
  · have hX' := hX.restrict hE.isPer
    obtain ⟨_, _, _, _, _, _, -, -, -, -, h⟩ := hv.fieldsRelAt_iff hd hdecl hqp hl hadm
      (hinv X) (hinv (X.restrict _)) (fun D B₁ B₂ hB t u => by
        rw [hresp X hX D B₁ B₂ hB, hleaf X hX D B₂ ((hE.isPer D).right hB),
          hleaf _ hX' D B₂ ((hE.isPer D).right hB)]
        exact Iff.of_eq (congrArg (fun P => G P t u)
          (funext fun a => propext ⟨fun h => ⟨(hE.isPer D).right hB, h⟩, And.right⟩))) hT' hc hA
    exact h
  · obtain ⟨_, _, _, _, _, _, -, -, -, -, h⟩ := hv.fieldsRelAt_iff hd hdecl hqp hl hadm
      (hinv X) (hinv X) (hresp X hX) hT' hc hA
    exact h

theorem TypeDeclaration.IndexData.listEquiv {E : IndexRel (Term 0 [])}
    (h : decl.IndexData qs ls ps E) {ls' : List (Level 0)} (hls : Level.ListEquiv ls ls') :
    decl.IndexData qs ls' ps E where
  isPer := h.isPer
  support D A hA :=
    let ⟨ls'', as', h₁, h₂⟩ := h.support D A hA
    ⟨ls'', as', h₁.trans hls, h₂⟩
  levelEquiv := h.levelEquiv

theorem TypeDeclaration.sortAt_closedValue_listEquiv
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) {ls' : List (Level 0)} (hl' : ls'.length = decl.levels)
    (hls : Level.ListEquiv ls ls') :
    (decl.sortAt hqp.inst (ls'.getFin hl')).level.closedValue =
      (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue := by
  rw [← decl.sort_atLevels_closedValue hqp hl, ← decl.sort_atLevels_closedValue hqp hl',
    hls.closedValues hl hl']

/-- The relation of run time of the terms of the fields of the constructor `c` of the block to
addresses at a closed instance `A` of one of its types, which the graph of the sort of the block
gives its fields at the levels and the arguments of `A`, where `Q` gives the relations at the
positions. -/
def TypeDeclaration.runFieldsRelAt (sig : Signature) (ι : Interpretation) (decl : TypeDeclaration)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (P : Program) (Q : Name → RunNestLeaf)
    (c : Constructor decl.sorts decl.grades decl.levels decl.scope) : Term 0 [] → RunFieldsRel :=
  Math.Rel₃.ofGraph fun A S => ∃ (D : Name) (ls' : List (Level 0))
    (hl' : ls'.length = decl.levels) (as' : InstanceArgs 0 [] decl.scope),
    A = .inst D qs ls' ps as' ∧
    RunTelRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (fun i => ((c.fields hqp.inst).nestAt decl.names i).map Q)
      (c.fieldsAt hqp.inst (ls'.getFin hl') as') S

theorem TypeDeclaration.runFieldsRelAt_eq (hd : sig.Distinct) {P : Program}
    {Q : Name → RunNestLeaf} {c : Constructor decl.sorts decl.grades decl.levels decl.scope}
    {D : Name} {ls' : List (Level 0)} (hl' : ls'.length = decl.levels)
    {as' : InstanceArgs 0 [] decl.scope} {S : RunFieldsRel}
    (h : RunTelRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (fun i => ((c.fields hqp.inst).nestAt decl.names i).map Q)
      (c.fieldsAt hqp.inst (ls'.getFin hl') as') S) :
    decl.runFieldsRelAt sig ι hqp hl P Q c (.inst D qs ls' ps as') = S :=
  Math.Rel₃.ofGraph_eq ⟨D, ls', hl', as', rfl, h⟩ fun _ ⟨_, _, _, _, hA, h'⟩ => by
    cases hA
    exact RunTelRel.congr hd (levelRel_isPer_lt hd _) (levelRel_run_unique_lt hd _) h' _ _ h
      (fun _ => Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) _)

theorem RunTelRel.fieldsAt_of_atLevels_equiv (hd : sig.Distinct) {P : Program}
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope}
    {as : InstanceArgs 0 [] decl.scope} {Q : Name → RunNestLeaf}
    (hQ : ∀ D B B', Term.LevelEquiv B B' → Q D B = Q D B') {S : RunFieldsRel}
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) (hls : Level.ListEquiv ls ls')
    (h : RunTelRel sig ι P (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue)
      (fun m _ => levelRel sig ι m) (fun i => ((c.fields hqp.inst).nestAt decl.names i).map Q)
      (((c.fields hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).subst as.toSubst) S) :
    RunTelRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (fun i => ((c.fields hqp.inst).nestAt decl.names i).map Q)
      (c.fieldsAt hqp.inst (ls'.getFin hl') as) S := by
  have hρ := hls.closedValues hl hl'
  rw [← decl.sort_atLevels_closedValue hqp hl, hρ]
  rw [hρ] at h
  have h' := RunTelRel.fieldsAt_of_atLevels (hqp := hqp) (hl := hl') hd hQ h
  rwa [← decl.sort_atLevels_closedValue hqp hl'] at h'

/-- `runFieldsRelAt_iff`: the counterpart of `fieldsRelAt_iff` for the relations of run time. -/
theorem ValidTypeDeclaration.runFieldsRelAt_iff (hd : sig.Distinct)
    (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (P : Program) (hs : (decl.sort hqp.inst).quality = .type)
    {Q₁ Q₂ : Name → RunNestLeaf}
    (hQ₁ : ∀ D, Term.LevelInvariant (Q₁ D))
    (hQ₂ : ∀ D, Term.LevelInvariant (Q₂ D))
    (hQ : ∀ D B₁ B₂, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D
      B₁ B₂ → ∀ H t a, Q₁ D B₁ H t a ↔ Q₂ D B₂ H t a)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {A₁ A₂ : Term 0 []}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name A₁ A₂) :
    ∃ (ls₁ ls₂ : List (Level 0)) (hl₁ : ls₁.length = decl.levels)
      (as₁ as₂ : InstanceArgs 0 [] decl.scope),
      A₁ = .inst T.name qs ls₁ ps as₁ ∧ A₂ = .inst T.name qs ls₂ ps as₂ ∧
      RunTelRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (fun i => ((c.fields hqp.inst).nestAt decl.names i).map Q₁)
        (c.fieldsAt hqp.inst (ls₁.getFin hl₁) as₁) (decl.runFieldsRelAt sig ι hqp hl P Q₁ c A₁) ∧
      ∀ H ts as, decl.runFieldsRelAt sig ι hqp hl P Q₁ c A₁ H ts as ↔
        decl.runFieldsRelAt sig ι hqp hl P Q₂ c A₂ H ts as := by
  obtain ⟨ls₁, ls₂, as₁, as₂, rfl, rfl, hls₁, hls₂, has⟩ :=
    decl.instanceRel_inv hqp hl (hv.params hqp.inst hadm _) hA
  have hl₁ : ls₁.length = decl.levels := hls₁.length_eq.symm.trans hl
  have hl₂ : ls₂.length = decl.levels := hls₂.length_eq.symm.trans hl
  obtain ⟨S', h₁, h₂⟩ := (hv.fieldsAtClosedLevels hqp hl hadm has T hT c hc).runTelRel hd P hs
    Q₁ Q₂ hQ₁ hQ₂ hQ (fun _ _ _ h => by exact h.1)
  have h₁' := RunTelRel.fieldsAt_of_atLevels_equiv hd hQ₁ hl₁ hls₁ h₁
  have h₂' := RunTelRel.fieldsAt_of_atLevels_equiv hd hQ₂ hl₂ hls₂ h₂
  rw [TypeDeclaration.runFieldsRelAt_eq hd hl₁ h₁', TypeDeclaration.runFieldsRelAt_eq hd hl₂ h₂']
  exact ⟨ls₁, ls₂, hl₁, as₁, as₂, rfl, rfl, h₁', fun _ _ _ => .rfl⟩

/-! ### The Clauses

A meaningful declaration gives each instance of a type of its block, at each instance of the support
of the relation between the instances, the clause of the graph of its sort, whose relation between
the instances is that relation and whose equality of the fields is `fieldsRelAt`. -/

/-- The equality of the fields of each constructor grows with the family on the support of the
relation between the instances. -/
theorem ValidTypeDeclaration.fieldsMono (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) :
    DataType.BlockMono decl.dataTypes
      (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
      (fun X => decl.fieldsRelAt sig ι hqp hl (BlockFamily.leaf sig ι X)) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨hS, hr, -⟩ := hv.fieldsRelAt_premises hd hdecl hqp hl hadm
    (leaf := fun X : BlockFamily => X.leaf sig ι)
    (fun P => TermRel.computed sig ι fun v w => P (v, w))
    (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
    (fun X hX D B hB => funext fun t => funext fun u =>
      propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
  exact DataType.BlockMono.of_telRel hd (levelRel_isPer_lt hd _) hl hE
    (fun _ _ hXY D _ _ _ h B hB => TermRel.computed_mono (fun v w => hXY D B (v, w)) (h B hB))
    hS hr

/-- `(eq_c)` grows with the family on the support of the relation between the instances. -/
theorem ValidTypeDeclaration.blockMono (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) :
    Family.Mono (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
      (DataType.blockStep decl.dataTypes
        fun X => decl.fieldsRelAt sig ι hqp hl (BlockFamily.leaf sig ι X)) :=
  (hv.fieldsMono hd hdecl hqp hl hadm).step

/-- The equality of the fields of each constructor grows with the truths on the support of the
relation between the instances. -/
theorem ValidTypeDeclaration.truthFieldsMono (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) :
    DataType.BlockMono decl.dataTypes
      (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
      (fun B => decl.fieldsRelAt sig ι hqp hl (BlockTruths.leaf B)) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨hS, hr, -⟩ := hv.fieldsRelAt_premises hd hdecl hqp hl hadm
    (leaf := fun B : BlockTruths => B.leaf) (fun P _ _ => P ())
    (fun B D _ _ h => BlockTruths.leaf_levelEquiv B D h)
    (fun B hB D C hC => funext fun t => funext fun u =>
      propext (BlockTruths.leaf_iff hE.keepsSupport hB hC t u))
  exact DataType.BlockMono.of_telRel hd (levelRel_isPer_lt hd _) hl hE
    (fun _ _ hXY D _ _ _ h C hC => hXY D C () (h C hC)) hS hr

/-- `(true_D)` grows with the truths on the support of the relation between the instances. -/
theorem ValidTypeDeclaration.blockTruthMono (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) :
    Family.Mono (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
      (DataType.blockTruthStep decl.dataTypes fun B => decl.fieldsRelAt sig ι hqp hl B.leaf) :=
  (hv.truthFieldsMono hd hdecl hqp hl hadm).truthStep

theorem ValidTypeDeclaration.univRel_at (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .type)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) (hls : Level.ListEquiv ls ls')
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
      (.inst T.name qs ls' ps as) (.inst T.name qs ls' ps as)) :
    UnivRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (.inst T.name qs ls' ps as)
      (DataType.blockRel decl.dataTypes
        (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
        (fun X => decl.fieldsRelAt sig ι hqp hl (X.leaf sig ι)) T.name
        (.inst T.name qs ls' ps as)) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨hS, hr, hb⟩ := hv.fieldsRelAt_premises hd hdecl hqp hl hadm
    (leaf := fun X : BlockFamily => X.leaf sig ι)
    (fun P => TermRel.computed sig ι fun v w => P (v, w))
    (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
    (fun X hX D B hB => funext fun t => funext fun u =>
      propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
  exact .data ⟨hdecl, hT, rfl⟩ hqp hl' rfl hs (decl.sortAt_closedValue_listEquiv hqp hl hl' hls) _
    (hE.listEquiv hls) hA _ (fun X hX => hs ▸ hS X hX) hr hb (hv.blockMono hd hdecl hqp hl hadm)

theorem ValidTypeDeclaration.propRel_at (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .prop)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) (hls : Level.ListEquiv ls ls')
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
      (.inst T.name qs ls' ps as) (.inst T.name qs ls' ps as)) :
    PropRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (.inst T.name qs ls' ps as)
      (DataType.blockTruth decl.dataTypes
        (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
        (fun B => decl.fieldsRelAt sig ι hqp hl B.leaf) T.name (.inst T.name qs ls' ps as)) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨hS, hr, hb⟩ := hv.fieldsRelAt_premises hd hdecl hqp hl hadm
    (leaf := fun B : BlockTruths => B.leaf) (fun P _ _ => P ())
    (fun B D _ _ h => BlockTruths.leaf_levelEquiv B D h)
    (fun B hB D C hC => funext fun t => funext fun u =>
      propext (BlockTruths.leaf_iff hE.keepsSupport hB hC t u))
  exact .data ⟨hdecl, hT, rfl⟩ hqp hl' rfl hs (decl.sortAt_closedValue_listEquiv hqp hl hl' hls) _
    (hE.listEquiv hls) hA _ (fun B hB => hs ▸ hS B hB) hr hb
    (hv.blockTruthMono hd hdecl hqp hl hadm)

/-- The premises of the clause of run time of the data types of the block, for the relations that a
family gives at the positions. -/
theorem ValidTypeDeclaration.runFieldsRelAt_premises (hd : sig.Distinct)
    (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .type) (P : Program) :
    (∀ X : RunBlockFamily,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ (ls'' : List (Level 0))
        (hl'' : ls''.length = decl.levels) (as'' : InstanceArgs 0 [] decl.scope),
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name
        (.inst T'.name qs ls'' ps as'') (.inst T'.name qs ls'' ps as'') →
      RunTelRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m)
        (fun i => ((c.fields hqp.inst).nestAt decl.names i).map (X.leaf sig ι))
        (c.fieldsAt hqp.inst (ls''.getFin hl'') as'')
        (decl.runFieldsRelAt sig ι hqp hl P (X.leaf sig ι) c (.inst T'.name qs ls'' ps as''))) ∧
    (∀ X : RunBlockFamily,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ A,
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name A A →
      ∀ H ts as, decl.runFieldsRelAt sig ι hqp hl P (X.leaf sig ι) c A H ts as ↔
        decl.runFieldsRelAt sig ι hqp hl P
          (RunBlockFamily.leaf sig ι
            (X.restrict (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)))
          c A H ts as) ∧
    (∀ X : RunBlockFamily,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ A A',
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name A A' →
      ∀ H ts as, decl.runFieldsRelAt sig ι hqp hl P (X.leaf sig ι) c A H ts as ↔
        decl.runFieldsRelAt sig ι hqp hl P (X.leaf sig ι) c A' H ts as) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  have hleaf : ∀ X : RunBlockFamily,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ D B₁ B₂, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D B₁ B₂ →
        ∀ H t a, X.leaf sig ι D B₁ H t a ↔ X.leaf sig ι D B₂ H t a :=
      fun X hX D B₁ B₂ hB H t a => by
    rw [RunBlockFamily.leaf_iff hE.keepsSupport hX ((hE.isPer D).left hB),
      RunBlockFamily.leaf_iff hE.keepsSupport hX ((hE.isPer D).right hB), hX.eq hB]
  refine ⟨fun X hX T' hT' c hc _ _ _ hA' => ?_, fun X hX T' hT' c hc A hA' => ?_,
    fun X hX T' hT' c hc A A' hA' => ?_⟩
  · obtain ⟨_, _, _, _, _, h₁, -, ht, -⟩ := hv.runFieldsRelAt_iff hd hqp hl hadm P hs
      (fun D _ _ h => RunBlockFamily.leaf_levelEquiv X D h)
      (fun D _ _ h => RunBlockFamily.leaf_levelEquiv X D h)
      (hleaf X hX) hT' hc hA'
    cases h₁
    exact ht
  · have hX' := hX.restrict hE.isPer
    obtain ⟨_, _, _, _, _, -, -, -, h⟩ := hv.runFieldsRelAt_iff hd hqp hl hadm P hs
      (fun D _ _ h => RunBlockFamily.leaf_levelEquiv X D h)
      (fun D _ _ h => RunBlockFamily.leaf_levelEquiv (X.restrict _) D h)
      (fun D B₁ B₂ hB H t a => by
        rw [hleaf X hX D B₁ B₂ hB,
          RunBlockFamily.leaf_iff hE.keepsSupport hX ((hE.isPer D).right hB),
          RunBlockFamily.leaf_iff hE.keepsSupport hX' ((hE.isPer D).right hB)]
        exact RunRel.computed_congr (fun H v a => ⟨fun h => ⟨(hE.isPer D).right hB, h⟩, And.right⟩)
          H t a) hT' hc hA'
    exact h
  · obtain ⟨_, _, _, _, _, -, -, -, h⟩ := hv.runFieldsRelAt_iff hd hqp hl hadm P hs
      (fun D _ _ h => RunBlockFamily.leaf_levelEquiv X D h)
      (fun D _ _ h => RunBlockFamily.leaf_levelEquiv X D h)
      (hleaf X hX) hT' hc hA'
    exact h

/-- The relation of run time of the fields of a constructor at an instance of the support of the
relation between the instances relates terms at which the types of the fields that run time uses
compute only to types of sorts of the quality `type`. -/
theorem ValidTypeDeclaration.runFieldsRelAt_usedTypes (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .type) (P : Program)
    (X : RunBlockFamily)
    (hX : X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue))
    {T' : DataType decl.sorts decl.grades decl.levels decl.scope} (hT' : T' ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T'.constructors)
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) {as' : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name
      (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as'))
    {H : Heap} {ts : Terms 0 []} {bs : List Nat}
    (h : decl.runFieldsRelAt sig ι hqp hl P (X.leaf sig ι) c (.inst T'.name qs ls' ps as') H ts
      bs) :
    (c.fieldsAt hqp.inst (ls'.getFin hl') as').UsedTypes sig ι ts := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨ls₁, ls₂, as₁, as₂, e, -, hls₁, -, has⟩ := decl.instanceRel_inv hqp hl
    (hv.params hqp.inst hadm _) hA
  obtain ⟨-, -, -, rfl, -, rfl⟩ := Term.inst.inj e
  have hF := hv.fieldsAtClosedLevels hqp hl hadm has T' hT' c hc
  have hQ : ∀ D, Term.LevelInvariant (X.leaf sig ι D) :=
    fun D _ _ h => RunBlockFamily.leaf_levelEquiv X D h
  obtain ⟨S', h₁, -⟩ := hF.runTelRel hd P hs _ _ hQ hQ
    (fun D B₁ B₂ hB H t a => by
      rw [RunBlockFamily.leaf_iff hE.keepsSupport hX ((hE.isPer D).left hB),
        RunBlockFamily.leaf_iff hE.keepsSupport hX ((hE.isPer D).right hB), hX.eq hB])
    (fun _ _ _ h => h.1)
  rw [TypeDeclaration.runFieldsRelAt_eq hd hl'
    (RunTelRel.fieldsAt_of_atLevels_equiv hd hQ hl' hls₁ h₁)] at h
  have hu := hF.usedTypes hd (P := P) (X.leaf sig ι) (fun i D hr _ _ hB => by
      have hD := Telescope.nestAt_all decl.names (c.fields hqp.inst) i
      rw [hr] at hD
      cases hD with
      | direct hD =>
        obtain ⟨⟨_, hk⟩, -⟩ := decl.instanceRel_isTypeOfSort hdecl hqp hl hD hB.1
        rw [hs] at hk
        exact hk.computesToType hd)
    S' h₁ H ts bs h
  rw [hls₁.closedValues hl hl'] at hu
  exact Telescope.UsedTypes.levelEquiv hd (c.fields_atLevels_subst hqp hl' as') ts hu

/-- The relation of run time of the fields of a constructor at an instance of the support of the
relation between the instances grows with the family on the support. -/
theorem ValidTypeDeclaration.runFieldsRelAt_mono (hd : sig.Distinct)
    (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .type) (P : Program)
    {X Y : RunBlockFamily}
    (hX : X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue))
    (hY : Y.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue))
    (hXY : ∀ D b, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D b b →
      ∀ a, X D b a → Y D b a)
    {T' : DataType decl.sorts decl.grades decl.levels decl.scope} (hT' : T' ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T'.constructors)
    {A : Term 0 []}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name A A)
    {H : Heap} {ts : Terms 0 []} {as : List Nat}
    (h : decl.runFieldsRelAt sig ι hqp hl P (X.leaf sig ι) c A H ts as) :
    decl.runFieldsRelAt sig ι hqp hl P (Y.leaf sig ι) c A H ts as := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨hS, hr, -⟩ := hv.runFieldsRelAt_premises hd hqp hl hadm hs P
  obtain ⟨ls'', hl'', as'', rfl⟩ := hE.inst hl hA
  exact (hr Y hY T' hT' c hc _ hA H ts as).2 (RunTelRel.mono hd (levelRel_run_mono_lt hd _)
    (K := Eq) (fun h => h ▸ List.prefix_refl _) (fun _ => rfl)
    (hS _ (hX.restrict hE.isPer) T' hT' c hc ls'' hl'' as'' hA) _ _
    (hS _ (hY.restrict hE.isPer) T' hT' c hc ls'' hl'' as'' hA)
    (fun _ => Nest.map_rel₃ (fun D' _ _ _ hH _ _ h => by
      subst hH
      exact fun C hC => RunRel.computed_mono (fun _ _ ⟨hCC, hx⟩ => ⟨hCC, hXY D' C hCC _ hx⟩)
        (h C hC)) _) H H rfl ts as ((hr X hX T' hT' c hc _ hA H ts as).1 h))

/-- `(®_c)` grows with the family on the support of the relation between the instances. -/
theorem ValidTypeDeclaration.runBlockMono (hd : sig.Distinct)
    (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .type) (P : Program) :
    Family.Mono (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
      (DataType.runBlockStep sig hqp.inst decl.dataTypes
        fun X => decl.runFieldsRelAt sig ι hqp hl P (X.leaf sig ι)) :=
  fun _ _ hX hY hXY _ _ hA _ ⟨T', hT', hD, h⟩ => by
    subst hD
    exact ⟨T', hT', rfl, DataType.runCtorRel_mono (List.prefix_refl _)
      (fun c hc _ _ h' => hv.runFieldsRelAt_mono hd hqp hl hadm hs P hX hY hXY hT' hc hA h') h⟩

theorem ValidTypeDeclaration.runUnivRel_at (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .type) (P : Program)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) (hls : Level.ListEquiv ls ls')
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
      (.inst T.name qs ls' ps as) (.inst T.name qs ls' ps as)) :
    RunUnivRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (.inst T.name qs ls' ps as)
      (DataType.runBlockRel sig hqp.inst decl.dataTypes
        (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
        (fun X => decl.runFieldsRelAt sig ι hqp hl P (X.leaf sig ι)) T.name
        (.inst T.name qs ls' ps as)) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨hS, hr, hb⟩ := hv.runFieldsRelAt_premises hd hqp hl hadm hs P
  exact .data ⟨hdecl, hT, rfl⟩ hqp hl' rfl hs (decl.sortAt_closedValue_listEquiv hqp hl hl' hls) _
    (hE.listEquiv hls) hA _ hS hr hb (hv.runBlockMono hd hqp hl hadm hs P)
    fun X hX _ hT' _ hc _ hl'' _ hA' _ _ _ h =>
      hv.runFieldsRelAt_usedTypes hd hdecl hqp hl hadm hs P X hX hT' hc hl'' hA' h

/-- The types of the block at two equal arguments of its parameters are in `U_n`, with the
equality of the block at the first of them. -/
theorem ValidTypeDeclaration.univRel (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst)
    (hs : (decl.sort hqp.inst).quality = .type) :
    ∀ T ∈ decl.dataTypes,
      UnivRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₁)
        (DataType.blockRel decl.dataTypes
          (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
          (fun X => decl.fieldsRelAt sig ι hqp hl (X.leaf sig ι)) T.name
          (.inst T.name qs ls ps as₁)) ∧
      UnivRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₂)
        (DataType.blockRel decl.dataTypes
          (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
          (fun X => decl.fieldsRelAt sig ι hqp hl (X.leaf sig ι)) T.name
          (.inst T.name qs ls ps as₁)) := fun T hT => by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  have h₁₂ := decl.instanceRel_inst (sig := sig) (ι := ι) hqp hl T.name has
  rw [DataType.blockRel_eq h₁₂]
  exact ⟨DataType.blockRel_eq h₁₂ ▸ hv.univRel_at hd hdecl hqp hl hadm hs hT hl
      (Level.ListEquiv.refl _) ((hE.isPer _).left h₁₂),
    hv.univRel_at hd hdecl hqp hl hadm hs hT hl (Level.ListEquiv.refl _) ((hE.isPer _).right h₁₂)⟩

/-- The propositions of the block at two equal arguments of its parameters are in `Ω_n`, with the
truth of the block at the first of them. -/
theorem ValidTypeDeclaration.propRel (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst)
    (hs : (decl.sort hqp.inst).quality = .prop) :
    ∀ T ∈ decl.dataTypes,
      PropRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₁)
        (DataType.blockTruth decl.dataTypes
          (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
          (fun B => decl.fieldsRelAt sig ι hqp hl B.leaf) T.name (.inst T.name qs ls ps as₁)) ∧
      PropRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₂)
        (DataType.blockTruth decl.dataTypes
          (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
          (fun B => decl.fieldsRelAt sig ι hqp hl B.leaf) T.name (.inst T.name qs ls ps as₁)) :=
    fun T hT => by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  have h₁₂ := decl.instanceRel_inst (sig := sig) (ι := ι) hqp hl T.name has
  rw [DataType.blockTruth_eq h₁₂]
  exact ⟨DataType.blockTruth_eq h₁₂ ▸ hv.propRel_at hd hdecl hqp hl hadm hs hT hl
      (Level.ListEquiv.refl _) ((hE.isPer _).left h₁₂),
    hv.propRel_at hd hdecl hqp hl hadm hs hT hl (Level.ListEquiv.refl _) ((hE.isPer _).right h₁₂)⟩

/-- The types of the block at two equal arguments of its parameters are of run time in `U_n`, with
the same relation. -/
theorem ValidTypeDeclaration.runUnivRel (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst)
    (hs : (decl.sort hqp.inst).quality = .type) (P : Program) :
    ∀ T ∈ decl.dataTypes, ∃ Q : RunRel,
      RunUnivRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₁) Q ∧
      RunUnivRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₂) Q := fun T hT => by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  have h₁₂ := decl.instanceRel_inst (sig := sig) (ι := ι) hqp hl T.name has
  refine ⟨_, hv.runUnivRel_at hd hdecl hqp hl hadm hs P hT hl (Level.ListEquiv.refl _)
    ((hE.isPer _).left h₁₂), ?_⟩
  rw [DataType.runBlockRel_eq h₁₂]
  exact hv.runUnivRel_at hd hdecl hqp hl hadm hs P hT hl (Level.ListEquiv.refl _)
    ((hE.isPer _).right h₁₂)

end

/-- A relation of the terms of fields that a telescope gives relates only lists of as many terms as
the telescope has entries. -/
theorem TelRel.exists_args (hd : sig.Distinct) {n : Nat} {s : Quality} :
    {ps : List Parameter} → {Θ : Telescope 0 [] ps} → {S : FieldsRel} →
      {rs : Nat → Nest NestLeaf} →
      TelRel sig ι n (fun m _ => levelRel sig ι m) s rs Θ S → ∀ ts us, S ts us →
        ∃ ts' us' : Args 0 [] ps, ts'.terms = ts ∧ us'.terms = us
  | [], .nil, _, _, .nil, .nil, .nil, _ => ⟨.nil, .nil, rfl, rfl⟩
  | [], .nil, _, _, .nil, .nil, .cons _ _, h => nomatch h
  | [], .nil, _, _, .nil, .cons _ _, _, h => nomatch h
  | _ :: _, .cons _ _ _ _, _, _, .cons _ hF G hG _ _, .cons t ts, .cons u us, ⟨htu, h⟩ => by
    have hFp := FieldRel.isPer hd (levelRel_isPer_lt hd _) hF
    obtain ⟨ts', us', rfl, rfl⟩ := TelRel.exists_args hd (hG t (hFp.left htu)) ts us h
    exact ⟨.cons t ts', .cons u us', rfl, rfl⟩
  | _ :: _, .cons _ _ _ _, _, _, .nested _ _ G hG, .cons t ts, .cons u us, ⟨_, h⟩ => by
    obtain ⟨ts', us', rfl, rfl⟩ := TelRel.exists_args hd (hG t) ts us h
    exact ⟨.cons t ts', .cons u us', rfl, rfl⟩
  | _ :: _, .cons _ _ _ _, _, _, .cons .., .nil, _, h => nomatch h
  | _ :: _, .cons _ _ _ _, _, _, .cons .., .cons _ _, .nil, h => nomatch h
  | _ :: _, .cons _ _ _ _, _, _, .nested .., .nil, _, h => nomatch h
  | _ :: _, .cons _ _ _ _, _, _, .nested .., .cons _ _, .nil, h => nomatch h

/-! ## Codata Types Read by the Graphs

The graphs of the sorts read equal destructors of a meaningful declaration, plain and at run time,
as the relations of the codata types of its block, which give an instance of a codata type the
equality of its terms in the graph of its sort, or its truth. -/

/-- The equal destructors are read, at the two substitutions, with two relations given to the
positions of their results that are the same at the instances that the relation `E` between the
instances of the block relates, which relates those that the relation `P` of the positions relates,
and at the instances equal up to the values of their levels. -/
theorem ValidEqDestructors₀.desRel (hd : sig.Distinct) {κ : Universe 0} {names : List Name}
    {E P : IndexRel (Term 0 [])} :
    {Γ : Scope} → {ns : List Name} → {rs : Nat → Nest Name} →
      {nested : Nat → Bool} → {ds : Destructors 0 Γ ns} → {θ₁ θ₂ : Subst 0 [] Γ} →
      (R₁ R₂ : Name → NestLeaf) → (∀ D, Term.LevelInvariant (R₁ D)) →
      (∀ D, Term.LevelInvariant (R₂ D)) →
      (∀ D B₁ B₂, E D B₁ B₂ → ∀ t u, R₁ D B₁ t u ↔ R₂ D B₂ t u) →
      (∀ D B₁ B₂, P D B₁ B₂ → E D B₁ B₂) →
      ValidEqDestructors₀ sig ι κ names E P rs nested ds θ₁ θ₂ →
      ∃ S, DesRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
          (fun i => (rs i).map R₁) ds @θ₁ S ∧
        DesRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
          (fun i => (rs i).map R₂) ds @θ₂ S
  | _, _, _, _, .nil, _, _, _, _, _, _, _, _, _ => ⟨fun _ _ => True, .nil, .nil⟩
  | _, _, rs, _, .cons (d := d) (ps := ps) _ _ _ Θ B κ₁ ψ ds, θ₁, θ₂, R₁, R₂, hR₁, hR₂, hR, hP,
      h => by
    replace h := h.cons_inv
    obtain ⟨hΘ, h⟩ := h
    have ih := levelRel_isPer_lt (ι := ι) hd κ.level.closedValue
    obtain ⟨SΘ, hT₁, hT₂⟩ := hΘ.telRel hd
    have hSp := TelRel.isPer hd ih (fun _ => .plain) hT₁
    split at h
    · rename_i hr
      obtain ⟨⟨hκ, hB⟩, hds⟩ := h
      obtain ⟨hF₁, hF₂, hBresp, hcond⟩ :=
        FieldRel.atArgs_head hd hT₁ (fun h => h) (hκ.2 Fin.elim0) hB
      let F : Terms 0 [] → TermRel := FieldRel.atArgs sig ι κ.level.closedValue κ₁.quality fun ts =>
        B.subst (Subst.append θ₁ ts.toSubst)
      let G : Term 0 (Scope.extend [] ps.length) → ObsRel := Math.Rel₂.ofGraph fun f S' =>
        DesRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
          (fun i => (rs (i + 1)).map R₁) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁ f) S'
      have hGeq : ∀ f S', _ → G f = S' := fun _ _ hS' =>
        Math.Rel₂.ofGraph_eq hS' fun _ h' => DesRel.unique hd ih h' _ _ hS'
      have hG : ∀ f, AbstractionRel SΘ F f f →
          DesRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            (fun i => (rs (i + 1)).map R₁) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁ f) (G f) ∧
          DesRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            (fun i => (rs (i + 1)).map R₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₂ f) (G f) :=
          fun f hf => by
        obtain ⟨S', h₁, h₂⟩ :=
          ValidEqDestructors₀.desRel hd R₁ R₂ hR₁ hR₂ hR hP (hds f f (hcond f f hf))
        rw [hGeq f S' h₁]
        exact ⟨h₁, h₂⟩
      have hresp : ∀ f₁ f₂, AbstractionRel SΘ F f₁ f₂ → ∀ o₁ o₂, G f₁ o₁ o₂ ↔ G f₂ o₁ o₂ :=
        fun f₁ f₂ hf o₁ o₂ => by
          have hEp := AbstractionRel.isPer hSp (fun ts hts =>
            have ⟨⟨w, hw⟩, hF⟩ := hF₁ ts hts
            FieldRel.isPer hd ih (hF w hw)) hBresp
          obtain ⟨S', h₁, h₂⟩ :=
            ValidEqDestructors₀.desRel hd R₁ R₂ hR₁ hR₂ hR hP (hds f₁ f₂ (hcond f₁ f₂ hf))
          have hf₂ := hEp.right hf
          obtain ⟨S'', h₁', h₂'⟩ :=
            ValidEqDestructors₀.desRel hd R₁ R₂ hR₁ hR₂ hR hP (hds f₂ f₂ (hcond f₂ f₂ hf₂))
          rw [hGeq f₁ S' h₁, hGeq f₂ S'' h₁']
          exact DesRel.unique hd ih h₂ _ _ h₂' o₁ o₂
      have hr₁ : (rs 0).map R₁ = .plain := by rw [hr]; rfl
      have hr₂ : (rs 0).map R₂ = .plain := by rw [hr]; rfl
      have hκB := ValidEqTerm₀.isTypeOfSort_atArgs hd hT₁ hB
      exact ⟨_, .cons hT₁ F (fun ts hts => (hF₁ ts hts).1) (fun ts hts => (hF₁ ts hts).2) hκ.1
          hBresp G (fun f hf => (hG f hf).1) hresp hr₁ hκB.1,
        .cons hT₂ F (fun ts hts => (hF₂ ts hts).1) (fun ts hts => (hF₂ ts hts).2) hκ.1
          hBresp G (fun f hf => (hG f hf).2) hresp hr₂ hκB.2⟩
    · rename_i D hr
      obtain ⟨-, hBP, hds⟩ := h
      let f₀ : Term 0 (Scope.extend [] ps.length) := .sort ⟨.type, .zero⟩
      obtain ⟨G, h₀₁, h₀₂⟩ := ValidEqDestructors₀.desRel hd R₁ R₂ hR₁ hR₂ hR hP (hds f₀ f₀)
      have hr₁ : (rs 0).map R₁ = .direct (R₁ D) := by rw [hr]; rfl
      have hr₂ : (rs 0).map R₂ = .direct (R₂ D) := by rw [hr]; rfl
      have hT := TelRel.eqSubst_iff_plain hd hT₁
      let F : Terms 0 [] → TermRel := fun tms t u => ∃ ts : Args 0 [] ps, ts.terms = tms ∧
        R₁ D (B.subst (Subst.append θ₁ ts.toSubst)) t u
      have hFe : ∀ (ts : Args 0 [] ps) t u,
          F ts.terms t u ↔ R₁ D (B.subst (Subst.append θ₁ ts.toSubst)) t u := fun ts t u =>
        ⟨fun ⟨_, e, h⟩ => Args.terms_inj e ▸ h, fun h => ⟨ts, rfl, h⟩⟩
      have h₁₂ : ∀ ts us : Args 0 [] ps, SΘ ts.terms us.terms → ∀ t u,
          R₁ D (B.subst (Subst.append θ₁ ts.toSubst)) t u ↔
            R₂ D (B.subst (Subst.append θ₂ us.toSubst)) t u := fun ts us h =>
        hR D _ _ (hP _ _ _ (hBP _ _ ((hT ts us).1 h)))
      have hresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u := fun ts us h t u => by
        obtain ⟨ts, us, rfl, rfl⟩ := TelRel.exists_args hd hT₁ _ _ h
        rw [hFe, hFe]
        exact (h₁₂ ts us h t u).trans (h₁₂ us us (hSp.right h) t u).symm
      refine ⟨_, .recursive hr₁ hT₁ F (fun ts _ t u => hFe ts t u) hresp G fun f => ?_,
        .recursive hr₂ hT₂ F (fun ts hts t u => (hFe ts t u).trans (h₁₂ ts ts hts t u)) hresp G
          fun f => ?_⟩
      · obtain ⟨S, h₁, h₂⟩ := ValidEqDestructors₀.desRel hd R₁ R₂ hR₁ hR₂ hR hP (hds f f₀)
        have hSG : S = G := Math.Rel₂.ext_of_iff (DesRel.unique hd ih h₂ _ _ h₀₂)
        exact hSG ▸ h₁
      · obtain ⟨S, h₁, h₂⟩ := ValidEqDestructors₀.desRel hd R₁ R₂ hR₁ hR₂ hR hP (hds f₀ f)
        have hSG : S = G := Math.Rel₂.ext_of_iff (DesRel.unique hd ih h₁ _ _ h₀₁)
        exact hSG ▸ h₂
    · rename_i νs hr
      obtain ⟨-, hB, hds⟩ := h
      let f₀ : Term 0 (Scope.extend [] ps.length) := .sort ⟨.type, .zero⟩
      obtain ⟨G, h₀₁, h₀₂⟩ := ValidEqDestructors₀.desRel hd R₁ R₂ hR₁ hR₂ hR hP (hds f₀ f₀)
      have hT := TelRel.eqSubst_iff_plain hd hT₁
      -- The equality of the results at each argument, read at the first substitution.
      let F : Terms 0 [] → TermRel := Math.Rel₂.ofGraph fun tms F' => ∃ ts : Args 0 [] ps,
        ts.terms = tms ∧ NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m)
          κ.quality ((rs 0).map R₁) (B.subst (Subst.append θ₁ ts.toSubst)) F'
      have hFeq : ∀ (ts : Args 0 [] ps) F', NestRel sig ι κ.level.closedValue
          (fun m _ => levelRel sig ι m) κ.quality ((rs 0).map R₁)
          (B.subst (Subst.append θ₁ ts.toSubst)) F' → F ts.terms = F' := fun ts F' hF' =>
        Math.Rel₂.ofGraph_eq ⟨ts, rfl, hF'⟩ fun _ ⟨us, e, h'⟩ => by
          cases Args.terms_inj e
          exact NestRel.unique hd ih h' _ _ hF'
      have hN : ∀ ts us : Args 0 [] ps, SΘ ts.terms us.terms →
          NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            ((rs 0).map R₁) (B.subst (Subst.append θ₁ ts.toSubst)) (F ts.terms) ∧
          NestRel sig ι κ.level.closedValue (fun m _ => levelRel sig ι m) κ.quality
            ((rs 0).map R₂) (B.subst (Subst.append θ₂ us.toSubst)) (F ts.terms) :=
          fun ts us h' => by
        obtain ⟨F', h₁, h₂⟩ := (hB _ _ ((hT ts us).1 h')).1 R₁ R₂ hR₁ hR₂ hR
        rw [← hr] at h₁ h₂
        rw [hFeq ts F' h₁]
        exact ⟨h₁, h₂⟩
      have hresp : ∀ ts us, SΘ ts us → ∀ t u, F ts t u ↔ F us t u := fun ts us h' t u => by
        obtain ⟨ts, us, rfl, rfl⟩ := TelRel.exists_args hd hT₁ _ _ h'
        exact NestRel.unique hd ih (hN ts us h').2 _ _ (hN us us (hSp.right h')).2 t u
      have hr₁ : (rs 0).map R₁ = .inst (Nest.mapList R₁ νs) := by rw [hr]; rfl
      have hr₂ : (rs 0).map R₂ = .inst (Nest.mapList R₂ νs) := by rw [hr]; rfl
      refine ⟨_, .nested hr₁ hT₁ F (fun ts hts => (hN ts ts hts).1) hresp G fun f => ?_,
        .nested hr₂ hT₂ F (fun ts hts => (hN ts ts hts).2) hresp G fun f => ?_⟩
      · obtain ⟨S, h₁, h₂⟩ := ValidEqDestructors₀.desRel hd R₁ R₂ hR₁ hR₂ hR hP (hds f f₀)
        have hSG : S = G := Math.Rel₂.ext_of_iff (DesRel.unique hd ih h₂ _ _ h₀₂)
        exact hSG ▸ h₁
      · obtain ⟨S, h₁, h₂⟩ := ValidEqDestructors₀.desRel hd R₁ R₂ hR₁ hR₂ hR hP (hds f₀ f)
        have hSG : S = G := Math.Rel₂.ext_of_iff (DesRel.unique hd ih h₁ _ _ h₀₁)
        exact hSG ▸ h₂

/-- The equal destructors are read at run time, at the two substitutions, with two relations given
to the positions of their results that are the same at the instances that the relation `E` between
the instances of the block relates, which relates those that the relation `Pos` of the positions
relates, and at the instances equal up to the values of their levels. -/
theorem ValidEqDestructors₀.runDesRel (hd : sig.Distinct) (P : Program) {κ : Universe 0}
    (hs : κ.quality = .type) (D : Name) {names : List Name} {E Pos : IndexRel (Term 0 [])} :
    {Γ : Scope} → {ns : List Name} → {rs : Nat → Nest Name} →
      {nested : Nat → Bool} → {ds : Destructors 0 Γ ns} → {θ₁ θ₂ : Subst 0 [] Γ} →
      (Q₁ Q₂ : Name → RunNestLeaf) → (∀ D, Term.LevelInvariant (Q₁ D)) →
      (∀ D, Term.LevelInvariant (Q₂ D)) →
      (∀ D' B₁ B₂, E D' B₁ B₂ → ∀ H t a, Q₁ D' B₁ H t a ↔ Q₂ D' B₂ H t a) →
      (∀ D' B₁ B₂, Pos D' B₁ B₂ → E D' B₁ B₂) →
      (∀ d ∈ ns, ∃ i, sig.destructorCase D d = some i) →
      ValidEqDestructors₀ sig ι κ names E Pos rs nested ds θ₁ θ₂ →
      ∃ S, RunDesRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m) D
          (fun i => (rs i).map Q₁) ds @θ₁ S ∧
        RunDesRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m) D
          (fun i => (rs i).map Q₂) ds @θ₂ S
  | _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _ => ⟨fun _ _ _ => True, .nil, .nil⟩
  | _, _, rs, _, .cons (d := d) (ps := ps) _ _ _ Θ B κ₁ ψ ds, θ₁, θ₂, Q₁, Q₂, hQ₁, hQ₂, hQ, hP,
      hcase, h => by
    replace h := h.cons_inv
    obtain ⟨hΘ, h⟩ := h
    have ihm := levelRel_isPer_lt (ι := ι) hd κ.level.closedValue
    have ih : ∀ m, m < κ.level.closedValue → RunLevelRel.Unique ((levelRel sig ι m).run P) :=
      levelRel_run_unique_lt hd _
    have hrr : ∀ (Q : Name → RunNestLeaf) i,
        Nest.Rel (fun x y : RunNestLeaf => ∀ A H t a, x A H t a ↔ y A H t a)
          ((rs (i + 1)).map Q) ((rs (i + 1)).map Q) :=
      fun _ _ => Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) _
    obtain ⟨i, hi⟩ := hcase d List.mem_cons_self
    have hcase' := fun d' (hd' : d' ∈ _) => hcase d' (List.mem_cons_of_mem _ hd')
    obtain ⟨SΘ, hT₁, hT₂⟩ := hΘ.telRel hd
    obtain ⟨RΘ, hRT₁, hRT₂⟩ := hΘ.runTelRel hd P rfl
    split at h
    · rename_i hr
      obtain ⟨⟨hκ, hB⟩, hds⟩ := h
      obtain ⟨hF₁, hF₂, hBresp, hcond⟩ :=
        FieldRel.atArgs_head hd hT₁ (fun h => h) (hκ.2 Fin.elim0) hB
      obtain ⟨hR₁, hR₂⟩ := RunFieldRel.atArgs_head hd P hT₁ (hκ.2 Fin.elim0) hB
      let F : Terms 0 [] → TermRel := FieldRel.atArgs sig ι κ.level.closedValue κ₁.quality fun ts =>
        B.subst (Subst.append θ₁ ts.toSubst)
      let R : Terms 0 [] → RunRel := RunFieldRel.atArgs sig ι P κ.level.closedValue fun ts =>
        B.subst (Subst.append θ₁ ts.toSubst)
      let G : Term 0 (Scope.extend [] ps.length) → RunObsRel := Math.Rel₃.ofGraph fun f S' =>
        RunDesRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m) D
          (fun i => (rs (i + 1)).map Q₁) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁ f) S'
      have hGeq : ∀ f S', _ → G f = S' := fun _ _ hS' =>
        Math.Rel₃.ofGraph_eq hS' fun _ h' => RunDesRel.congr hd ihm ih h' _ _ hS' (hrr Q₁)
      have hG : ∀ f, AbstractionRel SΘ F f f →
          RunDesRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m) D
            (fun i => (rs (i + 1)).map Q₁) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁ f) (G f) ∧
          RunDesRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m) D
            (fun i => (rs (i + 1)).map Q₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₂ f) (G f) :=
          fun f hf => by
        obtain ⟨S', h₁, h₂⟩ := ValidEqDestructors₀.runDesRel hd P hs D Q₁ Q₂ hQ₁ hQ₂ hQ hP hcase'
          (hds f f (hcond f f hf))
        rw [hGeq f S' h₁]
        exact ⟨h₁, h₂⟩
      have hresp : ∀ f₁ f₂, AbstractionRel SΘ F f₁ f₂ → ∀ H o a, G f₁ H o a ↔ G f₂ H o a :=
        fun f₁ f₂ hf H o a => by
          have hEp := AbstractionRel.isPer (TelRel.isPer hd ihm (fun _ => .plain) hT₁)
            (fun ts hts =>
              have ⟨⟨w, hw⟩, hF⟩ := hF₁ ts hts
              FieldRel.isPer hd ihm (hF w hw)) hBresp
          obtain ⟨S', h₁, h₂⟩ := ValidEqDestructors₀.runDesRel hd P hs D Q₁ Q₂ hQ₁ hQ₂ hQ hP hcase'
            (hds f₁ f₂ (hcond f₁ f₂ hf))
          have hf₂ := hEp.right hf
          obtain ⟨S'', h₁', h₂'⟩ := ValidEqDestructors₀.runDesRel hd P hs D Q₁ Q₂ hQ₁ hQ₂ hQ hP
            hcase' (hds f₂ f₂ (hcond f₂ f₂ hf₂))
          rw [hGeq f₁ S' h₁, hGeq f₂ S'' h₁']
          exact RunDesRel.congr hd ihm ih h₂ _ _ h₂' (hrr Q₂) H o a
      have hr₁ : (rs 0).map Q₁ = .plain := by rw [hr]; rfl
      have hr₂ : (rs 0).map Q₂ = .plain := by rw [hr]; rfl
      have hκB := ValidEqTerm₀.isTypeOfSort_atArgs hd hT₁ hB
      exact ⟨_, .cons hi hT₁ hRT₁ F R (fun ts hts => (hF₁ ts hts).1)
          (fun ts hts => (hF₁ ts hts).2) hR₁ G (fun f hf => (hG f hf).1) hresp hr₁ hκB.1,
        .cons hi hT₂ hRT₂ F R (fun ts hts => (hF₂ ts hts).1)
          (fun ts hts => (hF₂ ts hts).2) hR₂ G (fun f hf => (hG f hf).2) hresp hr₂ hκB.2⟩
    · rename_i D' hr
      obtain ⟨-, hBP, hds⟩ := h
      let f₀ : Term 0 (Scope.extend [] ps.length) := .sort ⟨.type, .zero⟩
      obtain ⟨G, h₀₁, h₀₂⟩ :=
        ValidEqDestructors₀.runDesRel hd P hs D Q₁ Q₂ hQ₁ hQ₂ hQ hP hcase' (hds f₀ f₀)
      have hr₁ : (rs 0).map Q₁ = .direct (Q₁ D') := by rw [hr]; rfl
      have hr₂ : (rs 0).map Q₂ = .direct (Q₂ D') := by rw [hr]; rfl
      have hT := TelRel.eqSubst_iff_plain hd hT₁
      let R : Terms 0 [] → RunRel := fun tms H t a => ∃ ts : Args 0 [] ps, ts.terms = tms ∧
        Q₁ D' (B.subst (Subst.append θ₁ ts.toSubst)) H t a
      have hRe : ∀ (ts : Args 0 [] ps) H t a,
          R ts.terms H t a ↔ Q₁ D' (B.subst (Subst.append θ₁ ts.toSubst)) H t a :=
        fun ts H t a => ⟨fun ⟨_, e, h⟩ => Args.terms_inj e ▸ h, fun h => ⟨ts, rfl, h⟩⟩
      refine ⟨_, .recursive hi hr₁ hRT₁ R (fun ts _ _ _ H t a => hRe ts H t a) G fun f => ?_,
        .recursive hi hr₂ hRT₂ R (fun ts H bs hts H' t a => by
          have htt := RunTelRel.fieldsRel hd ihm hRT₂ (fun _ => rfl) _ _ hT₂ (fun _ => rfl) H
            ts.terms bs hts
          exact (hRe ts H' t a).trans (hQ D' _ _ (hP _ _ _ (hBP _ _ ((hT ts ts).1 htt))) H' t a)) G
          fun f => ?_⟩
      · obtain ⟨S, h₁, h₂⟩ :=
          ValidEqDestructors₀.runDesRel hd P hs D Q₁ Q₂ hQ₁ hQ₂ hQ hP hcase' (hds f f₀)
        have hSG : S = G :=
          Math.Rel₃.ext_of_iff (RunDesRel.congr hd ihm ih h₂ _ _ h₀₂ (hrr Q₂))
        exact hSG ▸ h₁
      · obtain ⟨S, h₁, h₂⟩ :=
          ValidEqDestructors₀.runDesRel hd P hs D Q₁ Q₂ hQ₁ hQ₂ hQ hP hcase' (hds f₀ f)
        have hSG : S = G :=
          Math.Rel₃.ext_of_iff (RunDesRel.congr hd ihm ih h₁ _ _ h₀₁ (hrr Q₁))
        exact hSG ▸ h₂
    · rename_i νs hr
      obtain ⟨-, hB, hds⟩ := h
      let f₀ : Term 0 (Scope.extend [] ps.length) := .sort ⟨.type, .zero⟩
      obtain ⟨G, h₀₁, h₀₂⟩ :=
        ValidEqDestructors₀.runDesRel hd P hs D Q₁ Q₂ hQ₁ hQ₂ hQ hP hcase' (hds f₀ f₀)
      have hT := TelRel.eqSubst_iff_plain hd hT₁
      have hrefl : Nest.Rel (fun x y : RunNestLeaf => ∀ A H t a, x A H t a ↔ y A H t a)
          ((rs 0).map Q₁) ((rs 0).map Q₁) := Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) _
      -- The relation of the results at each argument, read at the first substitution.
      let R : Terms 0 [] → RunRel := Math.Rel₃.ofGraph fun tms R' => ∃ ts : Args 0 [] ps,
        ts.terms = tms ∧ RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
          ((rs 0).map Q₁) (B.subst (Subst.append θ₁ ts.toSubst)) R'
      have hReq : ∀ (ts : Args 0 [] ps) R', RunNestRel sig ι P κ.level.closedValue
          (fun m _ => levelRel sig ι m) ((rs 0).map Q₁)
          (B.subst (Subst.append θ₁ ts.toSubst)) R' → R ts.terms = R' := fun ts R' hR' =>
        Math.Rel₃.ofGraph_eq ⟨ts, rfl, hR'⟩ fun _ ⟨us, e, h'⟩ => by
          cases Args.terms_inj e
          exact RunNestRel.congr hd ihm ih h' _ _ hR' hrefl
      have hN : ∀ ts : Args 0 [] ps, SΘ ts.terms ts.terms →
          RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            ((rs 0).map Q₁) (B.subst (Subst.append θ₁ ts.toSubst)) (R ts.terms) ∧
          RunNestRel sig ι P κ.level.closedValue (fun m _ => levelRel sig ι m)
            ((rs 0).map Q₂) (B.subst (Subst.append θ₂ ts.toSubst)) (R ts.terms) :=
          fun ts h' => by
        obtain ⟨R', h₁, h₂⟩ := (hB _ _ ((hT ts ts).1 h')).2.1 hs P Q₁ Q₂ hQ₁ hQ₂ hQ
        rw [← hr] at h₁ h₂
        rw [hReq ts R' h₁]
        exact ⟨h₁, h₂⟩
      have hr₁ : (rs 0).map Q₁ = .inst (Nest.mapList Q₁ νs) := by rw [hr]; rfl
      have hr₂ : (rs 0).map Q₂ = .inst (Nest.mapList Q₂ νs) := by rw [hr]; rfl
      refine ⟨_, .nested hi hr₁ hRT₁ R (fun ts H bs hts => (hN ts (RunTelRel.fieldsRel hd ihm
          hRT₁ (fun _ => rfl) _ _ hT₁ (fun _ => rfl) H ts.terms bs hts)).1) G fun f => ?_,
        .nested hi hr₂ hRT₂ R (fun ts H bs hts => (hN ts (RunTelRel.fieldsRel hd ihm
          hRT₂ (fun _ => rfl) _ _ hT₂ (fun _ => rfl) H ts.terms bs hts)).2) G fun f => ?_⟩
      · obtain ⟨S, h₁, h₂⟩ :=
          ValidEqDestructors₀.runDesRel hd P hs D Q₁ Q₂ hQ₁ hQ₂ hQ hP hcase' (hds f f₀)
        have hSG : S = G :=
          Math.Rel₃.ext_of_iff (RunDesRel.congr hd ihm ih h₂ _ _ h₀₂ (hrr Q₂))
        exact hSG ▸ h₁
      · obtain ⟨S, h₁, h₂⟩ :=
          ValidEqDestructors₀.runDesRel hd P hs D Q₁ Q₂ hQ₁ hQ₂ hQ hP hcase' (hds f₀ f)
        have hSG : S = G :=
          Math.Rel₃.ext_of_iff (RunDesRel.congr hd ihm ih h₁ _ _ h₀₁ (hrr Q₁))
        exact hSG ▸ h₂

section

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
  {hqp : Instance.AsMany decl.sorts decl.grades qs ps} {hl : ls.length = decl.levels}

/-- The equality of the destructors of the codata type `T` of the block at a closed instance `A` of
one of its types, which the graph of the sort of the block gives its destructors at the levels and
the arguments of `A`, where `R` gives the relations of the recursive destructors. -/
def TypeDeclaration.desRelAt (sig : Signature) (ι : Interpretation) (decl : TypeDeclaration)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (R : Name → NestLeaf) (T : CodataType decl.sorts decl.grades decl.levels decl.scope) :
    Term 0 [] → ObsRel :=
  Math.Rel₂.ofGraph fun A S => ∃ (D : Name) (ls' : List (Level 0)) (hl' : ls'.length = decl.levels)
    (as' : InstanceArgs 0 [] decl.scope), A = .inst D qs ls' ps as' ∧
    DesRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
      (fun i => ((T.body hqp.inst).nestAt decl.names i).map R)
      ((T.body hqp.inst).substLevels (ls'.getFin hl')) as'.toSubst S

theorem TypeDeclaration.desRelAt_eq (hd : sig.Distinct) {R : Name → NestLeaf}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {D : Name}
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) {as' : InstanceArgs 0 [] decl.scope}
    {S : ObsRel}
    (h : DesRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
      (fun i => ((T.body hqp.inst).nestAt decl.names i).map R)
      ((T.body hqp.inst).substLevels (ls'.getFin hl')) as'.toSubst S) :
    decl.desRelAt sig ι hqp hl R T (.inst D qs ls' ps as') = S :=
  Math.Rel₂.ofGraph_eq ⟨D, ls', hl', as', rfl, h⟩ fun _ ⟨_, _, _, _, hA, h'⟩ => by
    cases hA
    exact DesRel.unique hd (levelRel_isPer_lt hd _) h' _ _ h

/-- The relation of run time of the destructors of the codata type `T` of the block at a closed
instance `A` of one of its types, which the graph of the sort of the block gives its destructors at
the levels and the arguments of `A`, where `Q` gives the relations of the recursive destructors. -/
def TypeDeclaration.runDesRelAt (sig : Signature) (ι : Interpretation) (decl : TypeDeclaration)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (P : Program) (Q : Name → RunNestLeaf)
    (T : CodataType decl.sorts decl.grades decl.levels decl.scope) : Term 0 [] → RunObsRel :=
  Math.Rel₃.ofGraph fun A S => ∃ (D : Name) (ls' : List (Level 0))
    (hl' : ls'.length = decl.levels) (as' : InstanceArgs 0 [] decl.scope),
    A = .inst D qs ls' ps as' ∧
    RunDesRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) T.name
      (fun i => ((T.body hqp.inst).nestAt decl.names i).map Q)
      ((T.body hqp.inst).substLevels (ls'.getFin hl')) as'.toSubst S

theorem TypeDeclaration.runDesRelAt_eq (hd : sig.Distinct) {P : Program} {Q : Name → RunNestLeaf}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {D : Name}
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) {as' : InstanceArgs 0 [] decl.scope}
    {S : RunObsRel}
    (h : RunDesRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) T.name
      (fun i => ((T.body hqp.inst).nestAt decl.names i).map Q)
      ((T.body hqp.inst).substLevels (ls'.getFin hl')) as'.toSubst S) :
    decl.runDesRelAt sig ι hqp hl P Q T (.inst D qs ls' ps as') = S :=
  Math.Rel₃.ofGraph_eq ⟨D, ls', hl', as', rfl, h⟩ fun _ ⟨_, _, _, _, hA, h'⟩ => by
    cases hA
    exact RunDesRel.congr hd (levelRel_isPer_lt hd _) (levelRel_run_unique_lt hd _) h' _ _ h
      fun _ => Nest.rel₃_refl (fun _ _ _ _ _ => .rfl) _

theorem DesRel.substLevels_of_atLevels_equiv (hd : sig.Distinct)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {s : Quality}
    {rs : Nat → Nest NestLeaf}
    (hrs : ∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs i) (rs i))
    {θ : Subst 0 [] decl.scope} {S : ObsRel}
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) (hls : Level.ListEquiv ls ls')
    (h : DesRel sig ι (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue) (fun m _ => levelRel sig ι m) s
      rs ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) θ S) :
    DesRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) s rs
      ((T.body hqp.inst).substLevels (ls'.getFin hl')) θ S := by
  rw [← decl.sortAt_closedValue_listEquiv hqp hl hl' hls]
  rw [hls.closedValues hl hl'] at h
  exact DesRel.substLevels_of_atLevels (hqp := hqp) (hl := hl') hd hrs h

theorem RunDesRel.substLevels_of_atLevels_equiv (hd : sig.Distinct) {P : Program}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {D : Name}
    {rs : Nat → Nest RunNestLeaf}
    (hrs : ∀ i, Nest.Rel (fun x y => ∀ B B', Term.LevelEquiv B B' → x B = y B') (rs i) (rs i))
    {θ : Subst 0 [] decl.scope} {S : RunObsRel}
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) (hls : Level.ListEquiv ls ls')
    (h : RunDesRel sig ι P (((decl.sort hqp.inst).atLevels
        fun i => (ls.getFin hl i).closedValue).level.closedValue) (fun m _ => levelRel sig ι m) D
      rs ((T.body hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue) θ S) :
    RunDesRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) D rs
      ((T.body hqp.inst).substLevels (ls'.getFin hl')) θ S := by
  rw [← decl.sortAt_closedValue_listEquiv hqp hl hl' hls]
  rw [hls.closedValues hl hl'] at h
  exact RunDesRel.substLevels_of_atLevels (hqp := hqp) (hl := hl') hd hrs h

/-- Two relations given to the recursive destructors that are the same at two instances that the
relation between the instances relates and at two instances equal up to the values of their levels
give the destructors of a codata type at two instances that it relates the same equality, which the
graph of the sort gives the destructors at each of them. -/
theorem ValidTypeDeclaration.desRelAt_iff (hd : sig.Distinct)
    (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {R₁ R₂ : Name → NestLeaf}
    (hR₁ : ∀ D, Term.LevelInvariant (R₁ D))
    (hR₂ : ∀ D, Term.LevelInvariant (R₂ D))
    (hR : ∀ D B₁ B₂, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D
      B₁ B₂ → ∀ t u, R₁ D B₁ t u ↔ R₂ D B₂ t u)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    {A₁ A₂ : Term 0 []}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name A₁ A₂) :
    ∃ (ls₁ ls₂ : List (Level 0)) (hl₁ : ls₁.length = decl.levels)
      (hl₂ : ls₂.length = decl.levels) (as₁ as₂ : InstanceArgs 0 [] decl.scope),
      A₁ = .inst T.name qs ls₁ ps as₁ ∧ A₂ = .inst T.name qs ls₂ ps as₂ ∧
      DesRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
        (fun i => ((T.body hqp.inst).nestAt decl.names i).map R₁)
        ((T.body hqp.inst).substLevels (ls₁.getFin hl₁)) as₁.toSubst
        (decl.desRelAt sig ι hqp hl R₁ T A₁) ∧
      DesRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
        (fun i => ((T.body hqp.inst).nestAt decl.names i).map R₂)
        ((T.body hqp.inst).substLevels (ls₂.getFin hl₂)) as₂.toSubst
        (decl.desRelAt sig ι hqp hl R₂ T A₂) ∧
      ∀ o₁ o₂, decl.desRelAt sig ι hqp hl R₁ T A₁ o₁ o₂ ↔
        decl.desRelAt sig ι hqp hl R₂ T A₂ o₁ o₂ := by
  obtain ⟨ls₁, ls₂, as₁, as₂, rfl, rfl, hls₁, hls₂, has⟩ :=
    decl.instanceRel_inv hqp hl (hv.params hqp.inst hadm _) hA
  have hl₁ : ls₁.length = decl.levels := hls₁.length_eq.symm.trans hl
  have hl₂ : ls₂.length = decl.levels := hls₂.length_eq.symm.trans hl
  obtain ⟨S', h₁, h₂⟩ := (hv.destructorsAtClosedLevels hqp hl hadm has T hT).desRel hd R₁ R₂ hR₁
    hR₂ hR fun _ _ _ hB => hB.1
  have h₁' := DesRel.substLevels_of_atLevels_equiv hd
    (fun _ => Nest.map_rel₃ (fun D => hR₁ D) _) hl₁ hls₁ h₁
  have h₂' := DesRel.substLevels_of_atLevels_equiv hd
    (fun _ => Nest.map_rel₃ (fun D => hR₂ D) _) hl₂ hls₂ h₂
  rw [TypeDeclaration.desRelAt_eq hd hl₁ h₁', TypeDeclaration.desRelAt_eq hd hl₂ h₂']
  exact ⟨ls₁, ls₂, hl₁, hl₂, as₁, as₂, rfl, rfl, h₁', h₂', fun _ _ => .rfl⟩

/-- Two relations of run time given to the recursive destructors that are the same at two instances
that the relation between the instances relates and at two instances equal up to the values of their
levels give the destructors of a codata type at two instances that it relates the same relation of
run time, which the graph of the sort gives the destructors at each of them. -/
theorem ValidTypeDeclaration.runDesRelAt_iff (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (P : Program) (hs : (decl.sort hqp.inst).quality = .type)
    {Q₁ Q₂ : Name → RunNestLeaf}
    (hQ₁ : ∀ D, Term.LevelInvariant (Q₁ D))
    (hQ₂ : ∀ D, Term.LevelInvariant (Q₂ D))
    (hQ : ∀ D B₁ B₂, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D
      B₁ B₂ → ∀ H t a, Q₁ D B₁ H t a ↔ Q₂ D B₂ H t a)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    {A₁ A₂ : Term 0 []}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name A₁ A₂) :
    ∃ (ls₁ : List (Level 0)) (hl₁ : ls₁.length = decl.levels)
      (as₁ : InstanceArgs 0 [] decl.scope),
      A₁ = .inst T.name qs ls₁ ps as₁ ∧
      RunDesRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) T.name
        (fun i => ((T.body hqp.inst).nestAt decl.names i).map Q₁)
        ((T.body hqp.inst).substLevels (ls₁.getFin hl₁)) as₁.toSubst
        (decl.runDesRelAt sig ι hqp hl P Q₁ T A₁) ∧
      ∀ H o a, decl.runDesRelAt sig ι hqp hl P Q₁ T A₁ H o a ↔
        decl.runDesRelAt sig ι hqp hl P Q₂ T A₂ H o a := by
  obtain ⟨ls₁, ls₂, as₁, as₂, rfl, rfl, hls₁, hls₂, has⟩ :=
    decl.instanceRel_inv hqp hl (hv.params hqp.inst hadm _) hA
  have hl₁ : ls₁.length = decl.levels := hls₁.length_eq.symm.trans hl
  have hl₂ : ls₂.length = decl.levels := hls₂.length_eq.symm.trans hl
  obtain ⟨S', h₁, h₂⟩ := (hv.destructorsAtClosedLevels hqp hl hadm has T hT).runDesRel hd P hs
    T.name Q₁ Q₂ hQ₁ hQ₂ hQ (fun _ _ _ hB => hB.1)
    fun _ hdm => Signature.destructorCase_of_mem hdecl hT hdm
  have h₁' := RunDesRel.substLevels_of_atLevels_equiv hd
    (fun _ => Nest.map_rel₃ (fun D => hQ₁ D) _) hl₁ hls₁ h₁
  have h₂' := RunDesRel.substLevels_of_atLevels_equiv hd
    (fun _ => Nest.map_rel₃ (fun D => hQ₂ D) _) hl₂ hls₂ h₂
  rw [TypeDeclaration.runDesRelAt_eq hd hl₁ h₁', TypeDeclaration.runDesRelAt_eq hd hl₂ h₂']
  exact ⟨ls₁, hl₁, as₁, rfl, h₁', fun _ _ _ => .rfl⟩

/-- The premises of the clauses of the codata types of the block, for the relations that a family
gives to the recursive destructors by `leaf`, which do not depend on how the levels of an instance
are written and are, at an instance of the support of the relation between the instances, a
function `G` of the family at it. -/
theorem ValidTypeDeclaration.desRelAt_premises (hd : sig.Distinct)
    (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {α : Type} {leaf : Family (Term 0 []) α → Name → NestLeaf}
    (G : (α → Prop) → TermRel)
    (hinv : ∀ X D B B', Term.LevelEquiv B B' → leaf X D B = leaf X D B')
    (hleaf : ∀ X : Family (Term 0 []) α,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ D B, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D B B →
        leaf X D B = G (X D B)) :
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.codataTypes, ∀ (ls' : List (Level 0))
        (hl' : ls'.length = decl.levels) (as' : InstanceArgs 0 [] decl.scope),
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name
        (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
      DesRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (decl.sort hqp.inst).quality
        (fun i => ((T'.body hqp.inst).nestAt decl.names i).map (leaf X))
        ((T'.body hqp.inst).substLevels (ls'.getFin hl')) as'.toSubst
        (decl.desRelAt sig ι hqp hl (leaf X) T' (.inst T'.name qs ls' ps as'))) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.codataTypes, ∀ A,
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name A A →
      ∀ o₁ o₂, decl.desRelAt sig ι hqp hl (leaf X) T' A o₁ o₂ ↔
        decl.desRelAt sig ι hqp hl
          (leaf (X.restrict
            (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)))
          T' A o₁ o₂) ∧
    (∀ X : Family (Term 0 []) α,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.codataTypes, ∀ A A',
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name A A' →
      ∀ o₁ o₂, decl.desRelAt sig ι hqp hl (leaf X) T' A o₁ o₂ ↔
        decl.desRelAt sig ι hqp hl (leaf X) T' A' o₁ o₂) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  have hresp : ∀ X : Family (Term 0 []) α,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ D B₁ B₂, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D B₁ B₂ →
        ∀ t u, leaf X D B₁ t u ↔ leaf X D B₂ t u := fun X hX D B₁ B₂ hB t u => by
    rw [hleaf X hX D B₁ ((hE.isPer D).left hB), hleaf X hX D B₂ ((hE.isPer D).right hB),
      hX.eq hB]
  refine ⟨fun X hX T' hT' ls' hl' as' hA => ?_, fun X hX T' hT' A hA => ?_,
    fun X hX T' hT' A A' hA => ?_⟩
  · obtain ⟨_, _, _, _, _, _, h₁, -, ht, -, -⟩ := hv.desRelAt_iff hd hqp hl hadm
      (hinv X) (hinv X) (hresp X hX) hT' hA
    cases h₁
    exact ht
  · have hX' := hX.restrict hE.isPer
    obtain ⟨_, _, _, _, _, _, -, -, -, -, h⟩ := hv.desRelAt_iff hd hqp hl hadm
      (hinv X) (hinv (X.restrict _)) (fun D B₁ B₂ hB t u => by
        rw [hresp X hX D B₁ B₂ hB, hleaf X hX D B₂ ((hE.isPer D).right hB),
          hleaf _ hX' D B₂ ((hE.isPer D).right hB)]
        exact Iff.of_eq (congrArg (fun P => G P t u)
          (funext fun a => propext ⟨fun h => ⟨(hE.isPer D).right hB, h⟩, And.right⟩))) hT' hA
    exact h
  · obtain ⟨_, _, _, _, _, _, -, -, -, -, h⟩ := hv.desRelAt_iff hd hqp hl hadm
      (hinv X) (hinv X) (hresp X hX) hT' hA
    exact h

/-! ### The Clauses of the Codata Types

A meaningful declaration gives each instance of a codata type of its block, at each instance of the
support of the relation between the instances, the clause of the graph of its sort, whose relation
between the instances is that relation and whose equality of the destructors is `desRelAt`. -/

/-- `(eq_d)` grows with the family on the support of the relation between the instances. -/
theorem ValidTypeDeclaration.codataBlockMono (hd : sig.Distinct)
    (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) :
    Family.Mono (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
      (CodataType.blockStep decl.codataTypes
        fun X => decl.desRelAt sig ι hqp hl (BlockFamily.leaf sig ι X)) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨hS, hr, -⟩ := hv.desRelAt_premises hd hqp hl hadm
    (leaf := fun X : BlockFamily => X.leaf sig ι)
    (fun P => TermRel.computed sig ι fun v w => P (v, w))
    (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
    (fun X hX D B hB => funext fun t => funext fun u =>
      propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
  exact (CodataType.BlockMono.of_desRel hd (levelRel_isPer_lt hd _) hl hE
    (fun _ _ hXY D _ _ _ h B hB => TermRel.computed_mono (fun v w => hXY D B (v, w)) (h B hB))
    hS hr).step

/-- `(true_d)` grows with the truths on the support of the relation between the instances. -/
theorem ValidTypeDeclaration.codataBlockTruthMono (hd : sig.Distinct)
    (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) :
    Family.Mono (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
      (CodataType.blockTruthStep decl.codataTypes fun B => decl.desRelAt sig ι hqp hl B.leaf) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨hS, hr, -⟩ := hv.desRelAt_premises hd hqp hl hadm
    (leaf := fun B : BlockTruths => B.leaf) (fun P _ _ => P ())
    (fun B D _ _ h => BlockTruths.leaf_levelEquiv B D h)
    (fun B hB D C hC => funext fun t => funext fun u =>
      propext (BlockTruths.leaf_iff hE.keepsSupport hB hC t u))
  exact (CodataType.BlockMono.of_desRel hd (levelRel_isPer_lt hd _) hl hE
    (fun _ _ hXY D _ _ _ h C hC => hXY D C () (h C hC)) hS hr).truthStep

theorem ValidTypeDeclaration.codataUnivRel_at (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .type)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) (hls : Level.ListEquiv ls ls')
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
      (.inst T.name qs ls' ps as) (.inst T.name qs ls' ps as)) :
    UnivRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (.inst T.name qs ls' ps as)
      (CodataType.blockRel decl.codataTypes
        (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
        (fun X => decl.desRelAt sig ι hqp hl (X.leaf sig ι)) T.name
        (.inst T.name qs ls' ps as)) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨hS, hr, hb⟩ := hv.desRelAt_premises hd hqp hl hadm
    (leaf := fun X : BlockFamily => X.leaf sig ι)
    (fun P => TermRel.computed sig ι fun v w => P (v, w))
    (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
    (fun X hX D B hB => funext fun t => funext fun u =>
      propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
  exact .codata ⟨hdecl, hT, rfl⟩ hqp hl' rfl hs
    (decl.sortAt_closedValue_listEquiv hqp hl hl' hls) _ (hE.listEquiv hls) hA _
    (fun X hX => hs ▸ hS X hX) hr hb (hv.codataBlockMono hd hqp hl hadm)

theorem ValidTypeDeclaration.codataPropRel_at (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .prop)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) (hls : Level.ListEquiv ls ls')
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
      (.inst T.name qs ls' ps as) (.inst T.name qs ls' ps as)) :
    PropRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (.inst T.name qs ls' ps as)
      (CodataType.blockTruth decl.codataTypes
        (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
        (fun B => decl.desRelAt sig ι hqp hl B.leaf) T.name (.inst T.name qs ls' ps as)) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨hS, hr, hb⟩ := hv.desRelAt_premises hd hqp hl hadm
    (leaf := fun B : BlockTruths => B.leaf) (fun P _ _ => P ())
    (fun B D _ _ h => BlockTruths.leaf_levelEquiv B D h)
    (fun B hB D C hC => funext fun t => funext fun u =>
      propext (BlockTruths.leaf_iff hE.keepsSupport hB hC t u))
  exact .codata ⟨hdecl, hT, rfl⟩ hqp hl' rfl hs
    (decl.sortAt_closedValue_listEquiv hqp hl hl' hls) _ (hE.listEquiv hls) hA _
    (fun B hB => hs ▸ hS B hB) hr hb (hv.codataBlockTruthMono hd hqp hl hadm)

/-- At the instances of a block of codata types in a universe that the relation between its
instances relates, the leaves of the greatest family of the block are the equality of the terms of
the first instance, which `FieldRel` gives. -/
theorem ValidTypeDeclaration.gfpLeaf_fieldRel (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .type) :
    ∀ D' ∈ decl.names, ∀ B₁ B₂,
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D' B₁ B₂ →
      ∃ v, Computesι sig ι B₁ v ∧ FieldRel sig ι
        ((decl.sort hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).level.closedValue
        (fun m _ => levelRel sig ι m)
        ((decl.sort hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).quality v
        (BlockFamily.leaf sig ι
          (Family.gfp (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
            (CodataType.blockStep decl.codataTypes fun X =>
              decl.desRelAt sig ι hqp hl (X.leaf sig ι))) D' B₁) := by
  intro D' hD' B₁ B₂ hB
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT hD'
  obtain ⟨ls₁, -, b₁, -, rfl, -, hls₁, -, -⟩ :=
    decl.instanceRel_inv hqp hl (hv.params hqp.inst hadm _) hB
  have hA₁ := (hE.isPer T'.name).left hB
  have hU' := hv.codataUnivRel_at hd hdecl hqp hl hadm hs hT'
    (hls₁.length_eq.symm.trans hl) hls₁ hA₁
  refine ⟨_, (Whnf.inst ..).computes, ?_⟩
  rw [show BlockFamily.leaf sig ι _ T'.name (.inst T'.name qs ls₁ ps b₁) = _ from
    funext fun t => funext fun u =>
      propext (BlockFamily.leaf_iff hE.keepsSupport Family.gfp_respects hA₁ t u),
    decl.sort_atLevels_closedValue hqp hl]
  exact .univ hs hU'

/-- At the instances of a block of codata types of propositions that the relation between its
instances relates, the leaves of the greatest family of the block are the equality of the terms of
the first instance, which `FieldRel` gives. -/
theorem ValidTypeDeclaration.gfpTruthLeaf_fieldRel (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .prop) :
    ∀ D' ∈ decl.names, ∀ B₁ B₂,
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D' B₁ B₂ →
      ∃ v, Computesι sig ι B₁ v ∧ FieldRel sig ι
        ((decl.sort hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).level.closedValue
        (fun m _ => levelRel sig ι m)
        ((decl.sort hqp.inst).atLevels fun i => (ls.getFin hl i).closedValue).quality v
        (BlockTruths.leaf
          (Family.gfp (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
            (CodataType.blockTruthStep decl.codataTypes fun B =>
              decl.desRelAt sig ι hqp hl B.leaf)) D' B₁) := by
  intro D' hD' B₁ B₂ hB
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT hD'
  obtain ⟨ls₁, -, b₁, -, rfl, -, hls₁, -, -⟩ :=
    decl.instanceRel_inv hqp hl (hv.params hqp.inst hadm _) hB
  have hA₁ := (hE.isPer T'.name).left hB
  have hP' := hv.codataPropRel_at hd hdecl hqp hl hadm hs hT'
    (hls₁.length_eq.symm.trans hl) hls₁ hA₁
  refine ⟨_, (Whnf.inst ..).computes, ?_⟩
  rw [show BlockTruths.leaf _ T'.name (.inst T'.name qs ls₁ ps b₁) = _ from
    funext fun t => funext fun u =>
      propext (BlockTruths.leaf_iff hE.keepsSupport Family.gfp_respects hA₁ t u),
    decl.sort_atLevels_closedValue hqp hl]
  exact .prop hP'

/-- The premises of `(®_ν)` for the canonical relations of run time of the destructors of a
block whose sort is a universe: their meaning at each instance of the support, their restriction to
the support, their invariance along it and their monotonicity. -/
theorem ValidTypeDeclaration.codataRunPremises (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .type) (P : Program) :
    (∀ X : RunBlockFamily,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.codataTypes, ∀ (ls'' : List (Level 0))
        (hl'' : ls''.length = decl.levels) (as'' : InstanceArgs 0 [] decl.scope),
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name
        (.inst T'.name qs ls'' ps as'') (.inst T'.name qs ls'' ps as'') →
      RunDesRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) T'.name
        (fun i => ((T'.body hqp.inst).nestAt decl.names i).map (X.leaf sig ι))
        ((T'.body hqp.inst).substLevels (ls''.getFin hl'')) as''.toSubst
        (decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι) T' (.inst T'.name qs ls'' ps as''))) ∧
    (∀ X : RunBlockFamily,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.codataTypes, ∀ A,
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name A A →
      ∀ H o a, decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι) T' A H o a ↔
        decl.runDesRelAt sig ι hqp hl P
          (RunBlockFamily.leaf sig ι
            (X.restrict (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)))
          T' A H o a) ∧
    (∀ X : RunBlockFamily,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.codataTypes, ∀ A A',
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name A A' →
      ∀ H o a, decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι) T' A H o a ↔
        decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι) T' A' H o a) ∧
    Family.Mono (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
      (CodataType.runBlockStep decl.codataTypes
        fun X => decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι)) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  have hleaf : ∀ X : RunBlockFamily,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ D B₁ B₂, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D B₁ B₂ →
        ∀ H t a, X.leaf sig ι D B₁ H t a ↔ X.leaf sig ι D B₂ H t a :=
      fun X hX D B₁ B₂ hB H t a => by
    rw [RunBlockFamily.leaf_iff hE.keepsSupport hX ((hE.isPer D).left hB),
      RunBlockFamily.leaf_iff hE.keepsSupport hX ((hE.isPer D).right hB), hX.eq hB]
  have hS : ∀ X : RunBlockFamily,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.codataTypes, ∀ (ls'' : List (Level 0))
        (hl'' : ls''.length = decl.levels) (as'' : InstanceArgs 0 [] decl.scope),
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name
        (.inst T'.name qs ls'' ps as'') (.inst T'.name qs ls'' ps as'') →
      RunDesRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) T'.name
        (fun i => ((T'.body hqp.inst).nestAt decl.names i).map (X.leaf sig ι))
        ((T'.body hqp.inst).substLevels (ls''.getFin hl'')) as''.toSubst
        (decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι) T' (.inst T'.name qs ls'' ps as'')) :=
    fun X hX T' hT' _ _ _ hA' => by
      obtain ⟨_, _, _, h₁, ht, -⟩ := hv.runDesRelAt_iff hd hdecl hqp hl hadm P hs
        (fun D _ _ h => RunBlockFamily.leaf_levelEquiv X D h)
        (fun D _ _ h => RunBlockFamily.leaf_levelEquiv X D h)
        (hleaf X hX) hT' hA'
      cases h₁
      exact ht
  have hr : ∀ X : RunBlockFamily,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.codataTypes, ∀ A,
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name A A →
      ∀ H o a, decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι) T' A H o a ↔
        decl.runDesRelAt sig ι hqp hl P
          (RunBlockFamily.leaf sig ι
            (X.restrict (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)))
          T' A H o a := fun X hX T' hT' A hA' => by
    have hX' := hX.restrict hE.isPer
    obtain ⟨_, _, _, -, -, h⟩ := hv.runDesRelAt_iff hd hdecl hqp hl hadm P hs
      (fun D _ _ h => RunBlockFamily.leaf_levelEquiv X D h)
      (fun D _ _ h => RunBlockFamily.leaf_levelEquiv (X.restrict _) D h)
      (fun D B₁ B₂ hB H t a => by
        rw [hleaf X hX D B₁ B₂ hB,
          RunBlockFamily.leaf_iff hE.keepsSupport hX ((hE.isPer D).right hB),
          RunBlockFamily.leaf_iff hE.keepsSupport hX' ((hE.isPer D).right hB)]
        exact RunRel.computed_congr (fun H v a => ⟨fun h => ⟨(hE.isPer D).right hB, h⟩, And.right⟩)
          H t a) hT' hA'
    exact h
  have hb : ∀ X : RunBlockFamily,
      X.Respects (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue) →
      ∀ T' ∈ decl.codataTypes, ∀ A A',
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T'.name A A' →
      ∀ H o a, decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι) T' A H o a ↔
        decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι) T' A' H o a :=
    fun X hX T' hT' A A' hA' => by
      obtain ⟨_, _, _, -, -, h⟩ := hv.runDesRelAt_iff hd hdecl hqp hl hadm P hs
        (fun D _ _ h => RunBlockFamily.leaf_levelEquiv X D h)
        (fun D _ _ h => RunBlockFamily.leaf_levelEquiv X D h)
        (hleaf X hX) hT' hA'
      exact h
  have hm : Family.Mono (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
      (CodataType.runBlockStep decl.codataTypes
        fun X => decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι)) :=
    fun X Y hX hY hXY D A hA x ⟨T', hT', hD, o, ho, h⟩ => by
      subst hD
      obtain ⟨ls'', hl'', as'', rfl⟩ := hE.inst hl hA
      exact ⟨T', hT', rfl, o, ho, (hr Y hY T' hT' _ hA x.1 o x.2.2).2
        (RunDesRel.mono hd (levelRel_run_mono_lt hd _) (List.prefix_refl _)
          (hS _ (hX.restrict hE.isPer) T' hT' ls'' hl'' as'' hA) _ _
          (hS _ (hY.restrict hE.isPer) T' hT' ls'' hl'' as'' hA)
          (fun _ => Nest.map_rel₃ (fun D' _ _ _ _ h C hC =>
            RunRel.computed_mono (fun _ _ ⟨hCC, hx⟩ => ⟨hCC, hXY D' C hCC _ hx⟩) (h C hC)) _)
          o x.2.2 ((hr X hX T' hT' _ hA x.1 o x.2.2).1 h))⟩
  exact ⟨hS, hr, hb, hm⟩

theorem ValidTypeDeclaration.codataRunUnivRel_at (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .type) (P : Program)
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.codataTypes)
    {ls' : List (Level 0)} (hl' : ls'.length = decl.levels) (hls : Level.ListEquiv ls ls')
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
      (.inst T.name qs ls' ps as) (.inst T.name qs ls' ps as)) :
    RunUnivRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
      (fun m _ => levelRel sig ι m) (.inst T.name qs ls' ps as)
      (CodataType.runBlockRel decl.codataTypes
        (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
        (fun X => decl.runDesRelAt sig ι hqp hl P (X.leaf sig ι)) T.name
        (.inst T.name qs ls' ps as)) := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨hS, hr, hb, hm⟩ := hv.codataRunPremises hd hdecl hqp hl hadm hs P
  exact .codata ⟨hdecl, hT, rfl⟩ hqp hl' rfl hs
    (decl.sortAt_closedValue_listEquiv hqp hl hl' hls) _ (hE.listEquiv hls) hA _ hS hr hb hm

/-- The codata types of the block at two equal arguments of its parameters are in `U_n`, with the
equality of the block at the first of them. -/
theorem ValidTypeDeclaration.codataUnivRel (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst)
    (hs : (decl.sort hqp.inst).quality = .type) :
    ∀ T ∈ decl.codataTypes,
      UnivRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₁)
        (CodataType.blockRel decl.codataTypes
          (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
          (fun X => decl.desRelAt sig ι hqp hl (X.leaf sig ι)) T.name
          (.inst T.name qs ls ps as₁)) ∧
      UnivRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₂)
        (CodataType.blockRel decl.codataTypes
          (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
          (fun X => decl.desRelAt sig ι hqp hl (X.leaf sig ι)) T.name
          (.inst T.name qs ls ps as₁)) := fun T hT => by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  have h₁₂ := decl.instanceRel_inst (sig := sig) (ι := ι) hqp hl T.name has
  rw [CodataType.blockRel_eq h₁₂]
  exact ⟨CodataType.blockRel_eq h₁₂ ▸ hv.codataUnivRel_at hd hdecl hqp hl hadm hs hT hl
      (Level.ListEquiv.refl _) ((hE.isPer _).left h₁₂),
    hv.codataUnivRel_at hd hdecl hqp hl hadm hs hT hl (Level.ListEquiv.refl _)
      ((hE.isPer _).right h₁₂)⟩

/-- The codata propositions of the block at two equal arguments of its parameters are in `Ω_n`,
with the truth of the block at the first of them. -/
theorem ValidTypeDeclaration.codataPropRel (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst)
    (hs : (decl.sort hqp.inst).quality = .prop) :
    ∀ T ∈ decl.codataTypes,
      PropRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₁)
        (CodataType.blockTruth decl.codataTypes
          (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
          (fun B => decl.desRelAt sig ι hqp hl B.leaf) T.name (.inst T.name qs ls ps as₁)) ∧
      PropRel sig ι (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₂)
        (CodataType.blockTruth decl.codataTypes
          (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
          (fun B => decl.desRelAt sig ι hqp hl B.leaf) T.name (.inst T.name qs ls ps as₁)) :=
    fun T hT => by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  have h₁₂ := decl.instanceRel_inst (sig := sig) (ι := ι) hqp hl T.name has
  rw [CodataType.blockTruth_eq h₁₂]
  exact ⟨CodataType.blockTruth_eq h₁₂ ▸ hv.codataPropRel_at hd hdecl hqp hl hadm hs hT hl
      (Level.ListEquiv.refl _) ((hE.isPer _).left h₁₂),
    hv.codataPropRel_at hd hdecl hqp hl hadm hs hT hl (Level.ListEquiv.refl _)
      ((hE.isPer _).right h₁₂)⟩

/-- The codata types of the block at two equal arguments of its parameters are of run time in
`U_n`, with the same relation. -/
theorem ValidTypeDeclaration.codataRunUnivRel (hd : sig.Distinct)
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {as₁ as₂ : InstanceArgs 0 [] decl.scope}
    (has : EqSubst sig ι ((decl.params hqp.inst).substLevels (ls.getFin hl))
      as₁.toSubst as₂.toSubst)
    (hs : (decl.sort hqp.inst).quality = .type) (P : Program) :
    ∀ T ∈ decl.codataTypes, ∃ Q : RunRel,
      RunUnivRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₁) Q ∧
      RunUnivRel sig ι P (decl.sortAt hqp.inst (ls.getFin hl)).level.closedValue
        (fun m _ => levelRel sig ι m) (.inst T.name qs ls ps as₂) Q := fun T hT => by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  have h₁₂ := decl.instanceRel_inst (sig := sig) (ι := ι) hqp hl T.name has
  refine ⟨_, hv.codataRunUnivRel_at hd hdecl hqp hl hadm hs P hT hl (Level.ListEquiv.refl _)
    ((hE.isPer _).left h₁₂), ?_⟩
  rw [CodataType.runBlockRel_eq h₁₂]
  exact hv.codataRunUnivRel_at hd hdecl hqp hl hadm hs P hT hl (Level.ListEquiv.refl _)
    ((hE.isPer _).right h₁₂)

end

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
  · have hU := hv.univRel hd hdecl hqp hl hadm has hs T hT
    exact ValidEqTerm₀.ofUniv hd (hw as₁) (hw as₂) (levelRel_univ_iff.2 hU.1)
      (levelRel_univ_iff.2 hU.2) fun P =>
        have ⟨_, hQ₁, hQ₂⟩ := hv.runUnivRel hd hdecl hqp hl hadm has hs P T hT
        ⟨_, levelRel_run_iff.2 hQ₁, levelRel_run_iff.2 hQ₂⟩
  · have hP := hv.propRel hd hdecl hqp hl hadm has hs T hT
    exact ValidEqTerm₀.ofProp hd (hw as₁) (hw as₂) (levelRel_prop_iff.2 hP.1)
      (levelRel_prop_iff.2 hP.2)

/-- Two instances of a codata type at equal arguments are equal types of its sort. -/
theorem ValidEqTerm₀.codataInst (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasCodataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) (hadm : decl.constraint hqp.inst)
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
  · have hU := hv.codataUnivRel hd hdecl hqp hl hadm has hs T hT
    exact ValidEqTerm₀.ofUniv hd (hw as₁) (hw as₂) (levelRel_univ_iff.2 hU.1)
      (levelRel_univ_iff.2 hU.2) fun P =>
        have ⟨_, hQ₁, hQ₂⟩ := hv.codataRunUnivRel hd hdecl hqp hl hadm has hs P T hT
        ⟨_, levelRel_run_iff.2 hQ₁, levelRel_run_iff.2 hQ₂⟩
  · have hP := hv.codataPropRel hd hdecl hqp hl hadm has hs T hT
    exact ValidEqTerm₀.ofProp hd (hw as₁) (hw as₂) (levelRel_prop_iff.2 hP.1)
      (levelRel_prop_iff.2 hP.2)

/-- Two instances of a data type that the relation between the instances of its block relates are
equal types. -/
theorem ValidEqType₀.of_instanceRel (hd : sig.Distinct) {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) (hv : ValidTypeDeclaration sig ι decl) {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hl : ls.length = decl.levels) (hadm : decl.constraint hqp.inst) {A B : Term 0 []}
    (hAB : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D A B) :
    ValidEqType₀ sig ι A B := by
  obtain ⟨_, _, a₁, a₂, rfl, rfl, h₁, h₂, ha⟩ :=
    decl.instanceRel_inv hqp hl (hv.params hqp.inst hadm _) hAB
  have hs := ValidEqTerm₀.inst hd h hv hqp hl hadm ha
  have hT : ValidEqType₀ sig ι (.inst D qs ls ps a₁) (.inst D qs ls ps a₂) := by
    generalize decl.sortAt hqp.inst (ls.getFin hl) = κ at hs
    obtain ⟨q, l⟩ := κ
    cases q with
    | type => exact hs.univType
    | prop => exact hs.propType
  exact hT.levelEquiv (.inst _ _ _ h₁ (InstanceArgs.LevelEquiv.refl _))
    (.inst _ _ _ h₂ (InstanceArgs.LevelEquiv.refl _))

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
  exact (hv.fieldsAtClosedLevels hqp hl hadm has T hT c hc).nestHeads fun D hD B₁ B₂ hP => by
    obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
    obtain ⟨ls₁, ls₂, b₁, b₂, rfl, rfl, hls₁, hls₂, hb, -, -⟩ :=
      decl.positionRel_inv_args hqp hl (hv.params hqp.inst hadm _) hP
    exact ((ValidEqTerm₀.inst hd ⟨hdecl, hT', rfl⟩ hv hqp hl hadm hb).blockInstance_atLevels_sort
      hqp hl).levelEquiv
      ((decl.blockInstance_atLevels_subst hqp hl b₁ _).trans
        (.inst _ _ _ hls₁ (InstanceArgs.LevelEquiv.refl _)))
      ((decl.blockInstance_atLevels_subst hqp hl b₂ _).trans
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
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) {R : Name → NestLeaf}
    (hinv : ∀ D, Term.LevelInvariant (R D))
    (hresp : ∀ D B₁ B₂, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D
      B₁ B₂ → R D B₁ = R D B₂)
    (hval : ∀ D ∈ decl.names, ∀ B,
      decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D B B →
        ∀ t u, R D B t u ↔ ValidEqTerm₀ sig ι t u B)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
      (.inst T.name qs ls ps as) (.inst T.name qs ls ps as))
    (ts us : Args 0 [] (c.params hqp.inst)) :
    decl.fieldsRelAt sig ι hqp hl R c (.inst T.name qs ls ps as) ts.terms us.terms ↔
      EqSubst sig ι (Context.empty.append (c.fieldsAt hqp.inst (ls.getFin hl) as))
        ts.toSubst us.toSubst := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  obtain ⟨_, _, _, _, h₁, h₂, -, -, has⟩ :=
    decl.instanceRel_inv hqp hl (hv.params hqp.inst hadm _) hA
  cases h₁
  cases h₂
  let V : Name → NestLeaf := fun D B t u =>
    (D ∈ decl.names → ValidEqTerm₀ sig ι t u B) ∧ (D ∉ decl.names → R D B t u)
  have hR : ∀ D B₁ B₂, decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) D
      B₁ B₂ → ∀ t u, R D B₁ t u ↔ V D B₂ t u := fun D B₁ B₂ hB t u => by
    rw [hresp D B₁ B₂ hB]
    have h₂ := (hE.isPer D).right hB
    exact ⟨fun h => ⟨fun hD => (hval D hD B₂ h₂ t u).1 h, fun _ => h⟩,
      fun ⟨h, h'⟩ => if hD : D ∈ decl.names then (hval D hD B₂ h₂ t u).2 (h hD) else h' hD⟩
  obtain ⟨S', h₁, h₂⟩ := hv.telRel_atLevels hd hdecl hqp hl hadm hinv
    (NestLeaf.levelInvariant_validOr hinv) hR hT hc has
  rw [TypeDeclaration.fieldsRelAt_eq hd hl
    (TelRel.fieldsAt_of_atLevels_equiv hd hinv hl (Level.ListEquiv.refl _) h₁)]
  exact (TelRel.eqSubst_iff hd h₂ ((hv.nestHeads hd hdecl hT hc hqp hl hadm has).imp
      fun _ h => h.elim fun _ h => Nest.map_eq_inst h)
    (fun i => Nest.All.map_rel₃ (fun D hD _ _ _ => ⟨fun h => h.1 hD,
        fun h => ⟨fun _ => h, fun h' => absurd hD h'⟩⟩)
      (Telescope.nestAt_all decl.names _ i)) ts us).trans (c.eqSubst_fields_atLevels hqp hl as)

/-- `fieldsRelAt_eqSubst` at the equality of the block. -/
theorem ValidTypeDeclaration.fieldsRelAt_eqSubst_univ (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .type)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
      (.inst T.name qs ls ps as) (.inst T.name qs ls ps as))
    (ts us : Args 0 [] (c.params hqp.inst)) :
    decl.fieldsRelAt sig ι hqp hl
        (BlockFamily.leaf sig ι (Family.lfp
          (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
          (DataType.blockStep decl.dataTypes
            fun X => decl.fieldsRelAt sig ι hqp hl (BlockFamily.leaf sig ι X))))
        c (.inst T.name qs ls ps as) ts.terms us.terms ↔
      EqSubst sig ι (Context.empty.append (c.fieldsAt hqp.inst (ls.getFin hl) as))
        ts.toSubst us.toSubst := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  refine hv.fieldsRelAt_eqSubst hd hdecl hqp hl hadm
    (fun D _ _ h => BlockFamily.leaf_levelEquiv _ D h)
    (fun D B₁ B₂ hB => funext fun t => funext fun u => propext <| by
      rw [BlockFamily.leaf_iff hE.keepsSupport Family.lfp_respects ((hE.isPer D).left hB),
        BlockFamily.leaf_iff hE.keepsSupport Family.lfp_respects ((hE.isPer D).right hB),
        Family.lfp_respects.eq hB])
    (fun D hD B hB t u => ?_) hT hc hA ts us
  obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
  obtain ⟨ls', as', hls', rfl⟩ := hE.support _ _ hB
  rw [BlockFamily.leaf_iff hE.keepsSupport Family.lfp_respects hB]
  exact (NestRel.plain (Whnf.inst ..).computes (.univ rfl (hv.univRel_at hd hdecl hqp hl hadm hs
    hT' (hls'.length_eq.trans hl) hls'.symm hB))).plain_validEqTerm_iff hd t u

/-- `fieldsRelAt_eqSubst` at the truth of the block. -/
theorem ValidTypeDeclaration.fieldsRelAt_eqSubst_prop (hd : sig.Distinct) {decl : TypeDeclaration}
    (hdecl : .typeDeclaration decl ∈ sig) (hv : ValidTypeDeclaration sig ι decl)
    {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst) (hs : (decl.sort hqp.inst).quality = .prop)
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hT : T ∈ decl.dataTypes)
    {c : Constructor decl.sorts decl.grades decl.levels decl.scope} (hc : c ∈ T.constructors)
    {as : InstanceArgs 0 [] decl.scope}
    (hA : decl.instanceRel sig ι hqp.inst (fun i => (ls.getFin hl i).closedValue) T.name
      (.inst T.name qs ls ps as) (.inst T.name qs ls ps as))
    (ts us : Args 0 [] (c.params hqp.inst)) :
    decl.fieldsRelAt sig ι hqp hl
        (BlockTruths.leaf (Family.lfp
          (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
          (DataType.blockTruthStep decl.dataTypes
            fun B => decl.fieldsRelAt sig ι hqp hl B.leaf)))
        c (.inst T.name qs ls ps as) ts.terms us.terms ↔
      EqSubst sig ι (Context.empty.append (c.fieldsAt hqp.inst (ls.getFin hl) as))
        ts.toSubst us.toSubst := by
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  refine hv.fieldsRelAt_eqSubst hd hdecl hqp hl hadm
    (fun D _ _ h => BlockTruths.leaf_levelEquiv _ D h)
    (fun D B₁ B₂ hB => funext fun t => funext fun u => propext <| by
      rw [BlockTruths.leaf_iff hE.keepsSupport Family.lfp_respects ((hE.isPer D).left hB),
        BlockTruths.leaf_iff hE.keepsSupport Family.lfp_respects ((hE.isPer D).right hB),
        Family.lfp_respects.eq hB])
    (fun D hD B hB t u => ?_) hT hc hA ts us
  obtain ⟨T', hT', rfl⟩ := TypeDeclaration.mem_names_of_dataTypes hT hD
  obtain ⟨ls', as', hls', rfl⟩ := hE.support _ _ hB
  rw [BlockTruths.leaf_iff hE.keepsSupport Family.lfp_respects hB]
  exact (NestRel.plain (s := .prop) (Whnf.inst ..).computes (.prop (hv.propRel_at hd hdecl hqp hl
    hadm hs
    hT' (hls'.length_eq.trans hl) hls'.symm hB))).plain_validEqTerm_iff hd t u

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
  have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl (hv.params hqp.inst hadm _)
  have hA := (hE.isPer T.name).left (decl.instanceRel_inst (sig := sig) (ι := ι) hqp hl T.name has)
  cases hs : (decl.sort hqp.inst).quality
  · rw [hs] at hI
    have hU' := levelRel_univ_iff.2 (hv.univRel hd hdecl hqp hl hadm has hs T hT).1
    have hrel := DataType.blockRel_closed (hv.blockMono hd hdecl hqp hl hadm) hT hA
      ⟨con, hc, ts.terms, us.terms, ⟨qs, ls, ps, _, as₁, rfl⟩, ⟨qs, ls, ps, _, as₂, rfl⟩,
        (hv.fieldsRelAt_eqSubst_univ hd hdecl hqp hl hadm hs hT hc hA ts us).2 hts⟩
    refine ⟨(ValidEqTerm₀.univType hI).left,
      fun _ => ⟨_, _, _, _, hw, hct _ _, hct _ _, .univ _ hU', hrel⟩,
      fun hp => (Computesι.not_computesToProp hd hw hU' hp).elim⟩
  · rw [hs] at hI
    have hP' := levelRel_prop_iff.2 (hv.propRel hd hdecl hqp hl hadm has hs T hT).1
    obtain ⟨hS, -, -⟩ := hv.fieldsRelAt_premises hd hdecl hqp hl hadm
      (leaf := fun B : BlockTruths => B.leaf) (fun P _ _ => P ())
      (fun B D _ _ h => BlockTruths.leaf_levelEquiv B D h)
      (fun B hB D C hC => funext fun t => funext fun u =>
        propext (BlockTruths.leaf_iff hE.keepsSupport hB hC t u))
    have hper : IsPer (decl.fieldsRelAt sig ι hqp hl
        (BlockTruths.leaf (Family.lfp
          (decl.instanceRel sig ι hqp.inst fun i => (ls.getFin hl i).closedValue)
          (DataType.blockTruthStep decl.dataTypes fun B => decl.fieldsRelAt sig ι hqp hl B.leaf)))
        con (.inst T.name qs ls ps as₁)) := TelRel.isPer hd (levelRel_isPer_lt hd _)
      (fun _ => Nest.map_rel₃ (r := fun (x : NestLeaf) _ _ => ∀ A, IsPer (x A))
        (fun _ _ => ⟨fun h => h, fun h _ => h⟩) _)
      (hS _ Family.lfp_respects T hT con hc ls hl as₁ hA)
    have htrue := DataType.blockTruth_closed (hv.blockTruthMono hd hdecl hqp hl hadm) hT hA
      ⟨con, hc, ts.terms, hper.left
        ((hv.fieldsRelAt_eqSubst_prop hd hdecl hqp hl hadm hs hT hc hA ts us).2 hts)⟩
    refine ⟨(ValidEqTerm₀.propType hI).left, fun hn => absurd ⟨_, hw, _, _, hP'⟩ hn,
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
        ∀ (ls' : List (Level 0)) (hl' : ls'.length = decl.levels)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map (X.leaf sig ι))
          (c.fieldsAt hqp.inst (ls'.getFin hl') as') (S X c (.inst T'.name qs ls' ps as'))) ∧
      DataType.BlockBisim decl.dataTypes E S ∧ Family.Mono E (DataType.blockStep decl.dataTypes S) ∧
      ∀ t u, R t u ↔ DataType.blockRel decl.dataTypes E S D (.inst D qs ls ps as) t u := by
  cases hR with
  | univ n hU =>
    rw [levelRel_univ_iff] at hU
    cases hU with
    | data h' _ _ hv _ _ E hE hv₀ S hS _ hb hm =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv
      exact ⟨n, E, S, hE, hv₀, hS, hb, hm, fun _ _ => .rfl⟩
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
  obtain ⟨n, E, S, hE, hv₀, hS, hb, hm, hiff⟩ := HasEq.dataInst hd h hqp hs hR
  obtain ⟨v', w₁, w₂, R', hv', hw₁, hw₂, hR', hrel⟩ := hne fun ⟨v', hv', _, _, hP⟩ => by
    cases Computesι.det hd hw hv'
    exact nomatch hs.symm.trans (PropRel.dataInst_quality hd h hqp hP)
  cases Computesι.det hd hw hv'
  have hrel' := (hiff w₁ w₂).1 ((HasEq.unique hd hR' hR w₁ w₂).1 hrel)
  obtain ⟨T', hT', hn, c, hc, fs₁, fs₂, ⟨qs₁, ls₁, ps₁, Δ₁, as₁, rfl⟩,
    ⟨qs₂, ls₂, ps₂, Δ₂, as₂, rfl⟩, hfs⟩ := DataType.blockRel_inv hE.isPer hm hb hv₀ hrel'
  subst hn
  obtain ⟨ts₁, ts₂, rfl, rfl, hts⟩ :=
    (hS _ Family.lfp_respects T' hT' c hc ls hl as hv₀).to_eqSubst hd
    (Telescope.nestHeads_of_not _ fun i ⟨_, h⟩ => by rw [hnr T' hT' c hc i] at h; exact nomatch h)
    (fun i => by rw [hnr T' hT' c hc i]; exact .plain) _ _ hfs
  exact ⟨T', hT', rfl, c, hc, ts₁, ts₂, ⟨_, _, _, _, _, hw₁⟩, ⟨_, _, _, _, _, hw₂⟩, hts⟩

/-- The equality of the terms of a field in a sort of propositions relates two terms when it relates
any two: it is the truth of the proposition. -/
theorem FieldRel.prop_const {n : Nat} {below : LevelRel.Below n} {s : Quality} {v : Term 0 []}
    {F : TermRel} (hs : s = .prop) :
    FieldRel sig ι n below s v F → ∀ x₁ y₁ x₂ y₂, F x₁ y₁ → F x₂ y₂
  | .univ h _ | .univBelow h _ _ _ => nomatch hs.symm.trans h
  | .prop _ | .propBelow _ _ _ => fun _ _ _ _ h => h

/-- Two equal terms of an instance of a data type in a universe of types compute to values that the
equality `(eq_μ)` of its block relates, at the relation and the equalities of its fields that its
equality reads. -/
theorem ValidEqTerm₀.data_blockRel {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hs : (decl.sort hqp.inst).quality = .type) {as : InstanceArgs 0 [] decl.scope}
    {t₁ t₂ : Term 0 []} (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps as)) :
    ∃ (n : Nat) (E : IndexRel (Term 0 []))
      (S : BlockFamily → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        FieldsRel),
      decl.IndexData qs ls ps E ∧ E D (.inst D qs ls ps as) (.inst D qs ls ps as) ∧
      (∀ X : BlockFamily, X.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hl' : ls'.length = decl.levels)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        TelRel sig ι n (fun m _ => levelRel sig ι m) .type
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map (X.leaf sig ι))
          (c.fieldsAt hqp.inst (ls'.getFin hl') as') (S X c (.inst T'.name qs ls' ps as'))) ∧
      DataType.BlockBisim decl.dataTypes E S ∧ Family.Mono E (DataType.blockStep decl.dataTypes S) ∧
      ∃ v₁ v₂, Computesι sig ι t₁ v₁ ∧ Computesι sig ι t₂ v₂ ∧
        DataType.blockRel decl.dataTypes E S D (.inst D qs ls ps as) v₁ v₂ := by
  obtain ⟨⟨hd, v, -, R, hv, -, hR, -⟩, hne, -⟩ := ht
  have hw : Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
    (Whnf.inst ..).computes
  cases Computesι.det hd hw hv
  obtain ⟨n, E, S, hE, hv₀, hS, hb, hm, hiff⟩ := HasEq.dataInst hd h hqp hs hR
  obtain ⟨v', w₁, w₂, R', hv', hw₁, hw₂, hR', hrel⟩ := hne fun ⟨v', hv', _, _, hP⟩ => by
    cases Computesι.det hd hw hv'
    exact nomatch hs.symm.trans (PropRel.dataInst_quality hd h hqp hP)
  cases Computesι.det hd hw hv'
  exact ⟨n, E, S, hE, hv₀, hS, hb, hm, w₁, w₂, hw₁, hw₂,
    (hiff w₁ w₂).1 ((HasEq.unique hd hR' hR w₁ w₂).1 hrel)⟩

/-- A term of an instance of a proposition declared as a data type makes the instance true by
`(true_μ)`, at the relation and the equalities of its fields that its truth reads. -/
theorem ValidEqTerm₀.dataProp_truth {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {qs : List Quality} {ls : List (Level 0)} {ps : List Grade}
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps)
    (hs : (decl.sort hqp.inst).quality = .prop) {as : InstanceArgs 0 [] decl.scope}
    {t₁ t₂ : Term 0 []} (ht : ValidEqTerm₀ sig ι t₁ t₂ (.inst D qs ls ps as)) :
    ∃ (n : Nat) (E : IndexRel (Term 0 []))
      (S : BlockTruths → Constructor decl.sorts decl.grades decl.levels decl.scope → Term 0 [] →
        FieldsRel),
      decl.IndexData qs ls ps E ∧ E D (.inst D qs ls ps as) (.inst D qs ls ps as) ∧
      (∀ B : BlockTruths, B.Respects E → ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
        ∀ (ls' : List (Level 0)) (hl' : ls'.length = decl.levels)
          (as' : InstanceArgs 0 [] decl.scope),
        E T'.name (.inst T'.name qs ls' ps as') (.inst T'.name qs ls' ps as') →
        TelRel sig ι n (fun m _ => levelRel sig ι m) .prop
          (fun i => ((c.fields hqp.inst).nestAt decl.names i).map B.leaf)
          (c.fieldsAt hqp.inst (ls'.getFin hl') as') (S B c (.inst T'.name qs ls' ps as'))) ∧
      DataType.BlockBisim decl.dataTypes E S ∧
      Family.Mono E (DataType.blockTruthStep decl.dataTypes S) ∧
      DataType.blockTruth decl.dataTypes E S D (.inst D qs ls ps as) := by
  obtain ⟨⟨hd, v, -, R, hv, -, hR, -⟩, -, hprop⟩ := ht
  have hw : Computesι sig ι (.inst D qs ls ps as) (.inst D qs ls ps as) :=
    (Whnf.inst ..).computes
  cases Computesι.det hd hw hv
  cases hR with
  | univ n hU =>
    rw [levelRel_univ_iff] at hU
    cases hU with
    | data h' _ _ hv' hs' =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, -⟩ := hd.dataInst_unique h h' hv'
      exact nomatch hs.symm.trans hs'
    | codata h' _ _ hv' => exact (hd.inst_data_codata h h' hv').elim
  | prop n b hP hRb =>
    have hP' := hP
    rw [levelRel_prop_iff] at hP'
    cases hP' with
    | data h' _ _ hv' _ _ E hE hv₀ S hS _ hb hm =>
      obtain ⟨rfl, rfl, -, rfl, rfl, rfl, ⟨⟩⟩ := hd.dataInst_unique h h' hv'
      obtain ⟨v', R', hv', hR', hrel⟩ := hprop ⟨_, hw, _, _, hP⟩
      cases Computesι.det hd hw hv'
      exact ⟨n, E, S, hE, hv₀, hS, hb, hm,
        (hRb t₁ t₂).1 ((HasEq.unique hd hR' (.prop n _ hP hRb) t₁ t₂).1 hrel)⟩
    | codata h' _ _ hv' => exact (hd.inst_data_codata h h' hv').elim

end
end Sic.Core
