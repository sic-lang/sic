module

public import Sic.Core.Soundness.Nesting.Equality
public import Sic.Core.Soundness.Nesting.Positions
public import Sic.Core.Soundness.Nesting.RunTime
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Syntax.Signature
import Sic.Core.Typing.Lifting.Context
import Sic.Core.Typing.Presuppositions

/-!
# Nested Fields of a Block

This module states the meaning of the nested fields of a block, as annex 21 of RFC 36 gives it.
A nested field of a block, as annex 15 forms it, has the type `A₀[x̄. D̄(ā_u, x̄) / X̄]`, where
`A₀` is typed in the signature before the block, with a type variable of `X̄` for each type of the
block, a second-order variable over the parameters that vary, in which it is strictly positive.
Its meaning has five parts, proved here from the readings of the nested types, at two equal closed
substitutions of the context.
The graph of the nestings of the equality reads the two types with one equality, that of run time
with one relation, the relation between the instances of the block reads their positions, the two
types are of sorts of the quality of the sort of the field, and the two types are equal when the
instances of the types of the block at their positions are.

The types of the block have no meaning yet.
The readings are taken at the substitutions that give the type variables the abstraction of the
unit of the prelude, a type of every universe, at which `A₀` has its meaning, and at those that give
them the abstractions of the types of the block, whose instances at equal arguments of the
parameters that vary are at the positions that hold the relations given for these types.
The nesting of the field, read on the declaration with the names of the block, is that of `A₀` at
the nestings of the type variables, since no type of the block occurs in `A₀`, typed before the
block.

The soundness of the typing is proved from these properties, which take it as a hypothesis, as the
readings do.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Type Variables of a Block

The type variables of a block are second-order variables after the context, which a substitution
followed by an abstraction for each name of the block replaces, and whose context commutes with the
substitution of the levels. -/

section

variable {k : Nat}

theorem Var.cases_extendBy {Γ : Scope} {e : Scope.Entry} :
    (n : Nat) → {b : Scope.Entry} → (x : Var (Γ.extendBy e n) b) →
      (∃ y : Var Γ b, x = Ren.weakenBy e n y) ∨
        ∃ z : Var (Scope.extendBy [] e n) b, x = Ren.liftBy e n Ren.empty z
  | 0, _, x => .inl ⟨x, rfl⟩
  | _ + 1, _, .zero => .inr ⟨.zero, rfl⟩
  | n + 1, _, .succ x => by
    rcases Var.cases_extendBy n x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact .inl ⟨y, rfl⟩
    · exact .inr ⟨.succ z, rfl⟩

theorem Var.extendBy_entry {e : Scope.Entry} :
    (n : Nat) → {b : Scope.Entry} → Var (Scope.extendBy [] e n) b → b = e
  | 0, _, x => nomatch x
  | _ + 1, _, .zero => rfl
  | n + 1, _, .succ x => Var.extendBy_entry n x

theorem Subst.snocNames_weakenBy {Γ Δ : Scope} {e : Scope.Entry} (θ : Subst k Γ Δ)
    (f : Name → Term k (Γ.extend e.params.length)) :
    (names : List Name) → {b : Scope.Entry} → (y : Var Δ b) →
      Subst.snocNames θ f names (Ren.weakenBy e names.length y) = θ y
  | [], _, _ => rfl
  | _ :: names, _, y => Subst.snocNames_weakenBy θ f names y

theorem Subst.snocNames_liftBy {e : Scope.Entry} :
    (names : List Name) → (z : Var (Scope.extendBy [] e names.length) e) →
      ∃ D, D ∈ names ∧ ∀ {k' : Nat} {Γ Δ : Scope} (θ : Subst k' Γ Δ)
        (f : Name → Term k' (Γ.extend e.params.length)),
        Subst.snocNames θ f names (Ren.liftBy e names.length Ren.empty z) = f D
  | [], z => nomatch z
  | D :: _, .zero => ⟨D, List.mem_cons_self, fun _ _ => rfl⟩
  | _ :: names, .succ z =>
    let ⟨D, hD, h⟩ := Subst.snocNames_liftBy names z
    ⟨D, List.mem_cons_of_mem _ hD, h⟩

theorem Telescope.subst_snocNames_weakenBy {Γ Δ : Scope} {e : Scope.Entry} {ps : List Parameter}
    (θ : Subst k Γ Δ) (f : Name → Term k (Γ.extend e.params.length)) (names : List Name)
    (Θ : Telescope k Δ ps) :
    (Θ.rename (Ren.weakenBy e names.length)).subst (Subst.snocNames θ f names) = Θ.subst θ :=
  Telescope.subst_rename_of (fun y => Subst.snocNames_weakenBy θ f names y) Θ

theorem Context.blockVariables_substLevels {k' : Nat} {Γ : Scope} {ps : List Parameter}
    (ls' : Fin k → Level k') (ctx : Context k Γ) (Θ : Telescope k Γ ps) (κ : Universe k) :
    (n : Nat) → (ctx.blockVariables Θ κ n).substLevels ls' =
      (ctx.substLevels ls').blockVariables (Θ.substLevels ls') (κ.substLevels ls') n
  | 0 => rfl
  | n + 1 => by
    show Context.secondOrder ((ctx.blockVariables Θ κ n).substLevels ls')
      ((Θ.rename (Ren.weakenBy _ n)).substLevels ls') ((Term.sort κ).substLevels ls') _ = _
    rw [Context.blockVariables_substLevels ls' ctx Θ κ n, Telescope.substLevels_rename]
    rfl

theorem Context.SecondOrderIn.blockVariables {Γ : Scope} {ps : List Parameter}
    {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κ : Universe k} :
    (n : Nat) → (z : Var (Scope.extendBy [] (.family ps) n) (.family ps)) →
      {Θ' : Telescope k (Γ.extendBy (.family ps) n) ps} →
      {A' : Term k ((Γ.extendBy (.family ps) n).extend ps.length)} →
      (ctx.blockVariables Θ κ n).SecondOrderIn (Ren.liftBy _ n Ren.empty z) Θ' A' →
        Θ' = Θ.rename (Ren.weakenBy _ n)
  | 0, z, _, _, _ => nomatch z
  | n + 1, .zero, _, _, h => by
    change ((ctx.blockVariables Θ κ n).secondOrder (Θ.rename (Ren.weakenBy _ n)) (.sort κ)
      ⟨none, fun _ => none⟩).SecondOrderIn .zero _ _ at h
    cases h
    exact Telescope.rename_rename_of (fun _ => rfl) Θ
  | n + 1, .succ z, _, _, h => by
    change ((ctx.blockVariables Θ κ n).secondOrder (Θ.rename (Ren.weakenBy _ n)) (.sort κ)
      ⟨none, fun _ => none⟩).SecondOrderIn (Ren.liftBy _ n Ren.empty z).succ _ _ at h
    cases h with
    | succSecondOrder h =>
      rw [Context.SecondOrderIn.blockVariables n z h]
      exact Telescope.rename_rename_of (fun _ => rfl) Θ

theorem WfCtx.of_blockVariables {sig : Signature} {Γ : Scope} {ps : List Parameter}
    {ctx : Context k Γ} {Θ : Telescope k Γ ps} {κ : Universe k} :
    (n : Nat) → WfCtx sig (ctx.blockVariables Θ κ n) → WfCtx sig ctx
  | 0, h => h
  | n + 1, h =>
    match h with
    | .secondOrder hA => WfCtx.of_blockVariables n
        (WfCtx.of_append (contextPresuppositions.wfType hA))

/-- A type over the type variables of a block, at the abstractions of the types of the block, at
values `ρ` of its levels and at a closed substitution `σ`, is the type at these values at `σ`
followed by the abstractions at these values at `σ`. -/
theorem TypeDeclaration.blockFamilies_atLevels_subst (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope)
    (ρ : Fin decl.levels → Nat) (σ : Subst 0 [] Γ)
    (A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)) :
    ((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ =
      (A₀.atLevels ρ).subst (Subst.snocNames (e := .family decl.varyingParams) σ
        (fun D => ((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.liftN decl.varyingParams.length σ)) decl.names) := by
  have h : ∀ {a : Scope.Entry} (x : Var (Γ.extendBy (.family decl.varyingParams)
      decl.names.length) a),
      ((decl.blockFamilies I as x).substLevels fun i => .ofNat (ρ i)).subst
          (Subst.liftN a.params.length σ) =
        Subst.snocNames (e := .family decl.varyingParams) σ (fun D => ((decl.blockInstance I D
          (as.boundVarying decl.varying)).atLevels
          ρ).subst (Subst.liftN decl.varyingParams.length σ)) decl.names x := by
    intro a x
    rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [TypeDeclaration.blockFamilies, Subst.snocNames_weakenBy, Subst.snocNames_weakenBy,
        Var.eta_substLevels, Var.eta_subst]
    · obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, -, hz⟩ := Subst.snocNames_liftBy decl.names z
      rw [TypeDeclaration.blockFamilies, hz, hz]
      rfl
  rw [Term.atLevels, Term.substLevels_subst_of (fun _ => rfl), Term.subst_subst_of h]
  rfl

end

/-! ## Nested Fields

The abstractions of the types of the block, whose instances at equal arguments of the parameters
that vary are equal, are equal substitutions of the type variables, at which a nested field has the
five parts of its meaning. -/

section

variable {sig : Signature} {ι : Interpretation}

theorem EqSubst.blockVariables {Γ : Scope} {ps : List Parameter} {ctx : Context 0 Γ}
    {Θ : Telescope 0 Γ ps} {κ : Universe 0} {σ₁ σ₂ : Subst 0 [] Γ}
    (hσ : EqSubst sig ι ctx σ₁ σ₂) {g₁ g₂ : Name → Term 0 (Scope.extend [] ps.length)} :
    (names : List Name) → (∀ D ∈ names, ∀ τ₁ τ₂,
      EqSubst sig ι (Context.empty.append (Θ.subst σ₁)) τ₁ τ₂ →
        ValidEqTerm₀ sig ι ((g₁ D).subst τ₁) ((g₂ D).subst τ₂) (.sort κ)) →
      EqSubst sig ι (ctx.blockVariables Θ κ names.length)
        (Subst.snocNames (e := .family ps) σ₁ g₁ names)
        (Subst.snocNames (e := .family ps) σ₂ g₂ names)
  | [], _ => hσ
  | D :: names, h => by
    refine (EqSubst.secondOrder_iff _ _ _ _ _ _).2
      ⟨EqSubst.blockVariables hσ names fun D' hD' => h D' (List.mem_cons_of_mem _ hD'),
        fun τ₁ τ₂ hτ => ?_⟩
    have e := Telescope.subst_snocNames_weakenBy (e := .family ps) σ₁ g₁ names Θ
    exact h D List.mem_cons_self τ₁ τ₂ (by rw [← e]; exact hτ)

/-- The reading `R` reads the type `A₀` of a nested field or of the result of a nested destructor of
a block at the use `use`: at the nestings that give a position to the type variables of the block
only, at two pairs of substitutions read by `R` at the inner use, `A₀` is read by `R` at the use at
its nesting, at the second pair, when its nesting has a position and it is read without position at
the first pair. -/
def Reading.ReadsFieldType {sig : Signature} {ι : Interpretation} {α J : Type}
    (R : Reading sig ι α J) (use : NestUse) {decl : TypeDeclaration}
    (I : Instance decl.sorts decl.grades) {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope)
    (ctx : Context decl.levels Γ) (κ : Universe decl.levels)
    (A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length))
    (ρ : Fin decl.levels → Nat) : Prop :=
  ∀ {ν₁ ν₂ : Nesting α (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] (Γ.extendBy (.family decl.varyingParams) decl.names.length)},
    (∀ {e : Scope.Entry} (y : Var Γ e), (ν₁ (Ren.weakenBy _ decl.names.length y)).isPlain = true) →
    EqSubst sig ι
      ((ctx.blockVariables (decl.varyingTelescope I Level.var as) κ decl.names.length).atLevels ρ)
      θ₁ θ₂ →
    NestSubst sig ι (R.rd use.inner)
      ((ctx.blockVariables (decl.varyingTelescope I Level.var as) κ decl.names.length).atLevels ρ)
      (fun x => x) @ν₁ @ν₂ θ₁ θ₂ θ₁' θ₂' →
    (A₀.nest (fun _ => none) @ν₁).isPlain = false → ∀ s,
    R.rd use.inner s .plain .plain ((A₀.atLevels ρ).subst θ₁) ((A₀.atLevels ρ).subst θ₂) →
    R.rd use s (A₀.nest (fun _ => none) @ν₁) (A₀.nest (fun _ => none) @ν₂)
      ((A₀.atLevels ρ).subst θ₁') ((A₀.atLevels ρ).subst θ₂')

theorem Term.readsBlockNest {α J : Type} (R : Reading sig ι α J) (use : NestUse) {sigT : Signature}
    (hS : TypingSound sig ι) (hent : sig.ValidEntries ι sigT) {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) (I : Instance decl.sorts decl.grades)
    {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope) {ctx : Context decl.levels Γ}
    {κ κ₁ : Universe decl.levels}
    {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    (hA₀ : HasType sigT
      (ctx.blockVariables (decl.varyingTelescope I Level.var as) κ decl.names.length) A₀
      (.sort κ₁))
    {marks : Name → Nat → Prop}
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      Term.Positive marks (Ren.liftBy _ _ Ren.empty z) A₀)
    (ρ : Fin decl.levels → Nat) (hread : R.ReadsFieldType use I as ctx κ A₀ ρ)
    {σ₁ σ₂ : Subst 0 [] Γ}
    (hσ : EqSubst sig ι (ctx.atLevels ρ) σ₁ σ₂) (f₁ f₂ : Name → α) (j : J)
    {U₁ U₂ : Term 0 []} (hU : ValidEqTerm₀ sig ι U₁ U₂ (.sort (κ.atLevels ρ)))
    (hpl : ∀ A₁ A₂, ValidEqTerm₀ sig ι A₁ A₂ (.sort (κ₁.atLevels ρ)) →
      R.rd use.inner j .plain .plain A₁ A₂)
    (hplH : ∀ A₁ A₂, ValidEqTerm₀ sig ι A₁ A₂ (.sort (κ₁.atLevels ρ)) →
      R.rd use j .plain .plain A₁ A₂)
    (hdir : ∀ D ∈ decl.names, ∀ s τ₁ τ₂, EqSubst sig ι
        (Context.empty.append (((decl.varyingTelescope I Level.var as).atLevels ρ).subst σ₁))
        τ₁ τ₂ →
      R.rd use.inner s .plain .plain U₁ U₂ → R.rd use.inner s (.direct (f₁ D)) (.direct (f₂ D))
        (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₁ τ₁))
        (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₂ τ₂)))
    (hdq : ∀ D ∈ decl.names, ∀ τ₁ τ₂, EqSubst sig ι
        (Context.empty.append (((decl.varyingTelescope I Level.var as).atLevels ρ).subst σ₁))
        τ₁ τ₂ → ∀ q v k, Computesι sig ι U₁ v → v.IsTypeOfSort sig q k →
      (∃ k, (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₁ τ₁)).IsTypeOfSort sig q k) ∧
        ∃ k, (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₂ τ₂)).IsTypeOfSort sig q k) :
    R.rd use j (((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map f₁)
        (((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map f₂)
        (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁)
        (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂) ∧
      ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names ≠ .plain →
        (∃ k, (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁).IsTypeOfSort sig
          (κ₁.atLevels ρ).quality k) ∧
        ∃ k, (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂).IsTypeOfSort sig
          (κ₁.atLevels ρ).quality k) := by
  let mark : Name → Option Name := Nest.marks decl.names id
  let νX : Nesting Name (Γ.extendBy (.family decl.varyingParams) decl.names.length) :=
    fun x => (decl.blockFamilies I as x).nest mark Nesting.plain
  let θ : Subst 0 [] Γ →
      Subst 0 [] (Γ.extendBy (.family decl.varyingParams) decl.names.length) :=
    fun σ => Subst.snocNames (e := .family decl.varyingParams) σ (fun D => ((decl.blockInstance I D
      (as.boundVarying decl.varying)).atLevels ρ).subst (Subst.liftN decl.varyingParams.length σ))
      decl.names
  let θE : Subst 0 [] Γ → Term 0 [] →
      Subst 0 [] (Γ.extendBy (.family decl.varyingParams) decl.names.length) :=
    fun σ U => Subst.snocNames (e := .family decl.varyingParams) σ (fun _ => U.weakenClosed)
      decl.names
  have context_plain : ∀ {e : Scope.Entry} (y : Var Γ e),
      νX (Ren.weakenBy _ decl.names.length y) = .plain := fun y => by
    show (decl.blockFamilies I as _).nest mark Nesting.plain = _
    rw [TypeDeclaration.blockFamilies, Subst.snocNames_weakenBy]
    rfl
  have type_var : ∀ (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length)
      (.family decl.varyingParams)),
      ∃ D, D ∈ decl.names ∧ νX (Ren.liftBy _ _ Ren.empty z) = .direct D ∧
        ∀ {k' : Nat} {Γ' Δ' : Scope} (θ' : Subst k' Γ' Δ')
          (f : Name → Term k' (Γ'.extend decl.varyingParams.length)),
          Subst.snocNames (e := .family decl.varyingParams) θ' f decl.names
            (Ren.liftBy _ _ Ren.empty z) = f D := fun z => by
    obtain ⟨D, hD, h⟩ := Subst.snocNames_liftBy decl.names z
    refine ⟨D, hD, ?_, h⟩
    show (decl.blockFamilies I as _).nest mark Nesting.plain = _
    rw [TypeDeclaration.blockFamilies, h, TypeDeclaration.blockInstance, Term.nest]
    have hm : mark D = some D := by
      show (if D ∈ decl.names then some D else none) = some D
      simp only [hD, ite_true]
    rw [hm]
  have hNM : Subst.NestsMarked mark (decl.blockFamilies I as) νX Nesting.plain := by
    intro b x
    rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact .inr ⟨y, Args.bound _, Subst.snocNames_weakenBy (fun x => Var.eta x) _ decl.names y,
        (context_plain y).symm⟩
    · obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, hD, hν, h⟩ := type_var z
      refine .inl ⟨_, D, _, _, _, _, D, h (fun x => Var.eta x) _, ?_, hν⟩
      show (if D ∈ decl.names then some D else none) = some D
      simp only [hD, ite_true]
  have hmp : ∀ (g : Name → α) (n : Nest Name), (n.map g).isPlain = n.isPlain := fun g n => by
    cases n <;> rfl
  have type_vars_eqSubst : EqSubst sig ι
      ((ctx.blockVariables (decl.varyingTelescope I Level.var as) κ
        decl.names.length).atLevels ρ) (θE σ₁ U₁) (θE σ₂ U₂) := by
    rw [Context.atLevels, Context.blockVariables_substLevels]
    exact EqSubst.blockVariables hσ decl.names fun _ _ τ₁ τ₂ _ => by
      rw [Term.subst_weakenClosed, Term.subst_weakenClosed]
      exact hU
  have hval := (hS.hasType hent hA₀ ρ).2 _ _ type_vars_eqSubst
  have hplain := hpl _ _ hval
  have hτ' : ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append
      ((((decl.varyingTelescope I Level.var as).atLevels ρ).rename (Ren.weakenBy _ _)).subst
        (θE σ₁ U₁))) τ₁ τ₂ →
      EqSubst sig ι
        (Context.empty.append (((decl.varyingTelescope I Level.var as).atLevels ρ).subst σ₁))
        τ₁ τ₂ := fun τ₁ τ₂ hτ => by
    rwa [Telescope.subst_snocNames_weakenBy] at hτ
  have hNS : NestSubst sig ι (R.rd use.inner)
      ((ctx.blockVariables (decl.varyingTelescope I Level.var as) κ
        decl.names.length).atLevels ρ)
      (fun x => x) (fun x => (νX x).map f₁) (fun x => (νX x).map f₂)
      (θE σ₁ U₁) (θE σ₂ U₂) (θ σ₁) (θ σ₂) :=
    { isPlain := fun x => (hmp f₁ _).trans (hmp f₂ _).symm
      left := fun x hx => by
        rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
        · exact (Subst.snocNames_weakenBy _ _ _ y).trans (Subst.snocNames_weakenBy _ _ _ y).symm
        · obtain rfl := Var.extendBy_entry _ z
          obtain ⟨D, -, hD, -⟩ := type_var z
          rw [hmp, hD] at hx
          exact nomatch hx
      right := fun x hx => by
        rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
        · exact (Subst.snocNames_weakenBy _ _ _ y).trans (Subst.snocNames_weakenBy _ _ _ y).symm
        · obtain rfl := Var.extendBy_entry _ z
          obtain ⟨D, -, hD, -⟩ := type_var z
          rw [hmp, hD] at hx
          exact nomatch hx
      var := fun x hx _ _ => by
        rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
        · rw [hmp, context_plain] at hx
          exact nomatch hx
        · exact nomatch Var.extendBy_entry _ z
      secondOrder := by
        intro ps ψ X Θ A hX hp s τ₁ τ₂ hτ hr
        rcases Var.cases_extendBy _ X with ⟨y, rfl⟩ | ⟨z, rfl⟩
        · rw [hmp, context_plain] at hp
          exact nomatch hp
        · cases Var.extendBy_entry _ z
          obtain ⟨D, hDm, hD, h⟩ := type_var z
          rw [Context.atLevels, Context.blockVariables_substLevels] at hX
          obtain rfl := Context.SecondOrderIn.blockVariables _ z hX
          change R.rd use.inner s .plain .plain ((θE σ₁ U₁ (Ren.liftBy _ _ Ren.empty z)).subst τ₁)
            ((θE σ₂ U₂ (Ren.liftBy _ _ Ren.empty z)).subst τ₂) at hr
          have e₁ : θE σ₁ U₁ (Ren.liftBy _ _ Ren.empty z) = U₁.weakenClosed := h _ _
          have e₂ : θE σ₂ U₂ (Ren.liftBy _ _ Ren.empty z) = U₂.weakenClosed := h _ _
          rw [e₁, e₂, Term.subst_weakenClosed, Term.subst_weakenClosed] at hr
          show R.rd use.inner s ((νX (Ren.liftBy _ _ Ren.empty z)).map f₁)
            ((νX (Ren.liftBy _ _ Ren.empty z)).map f₂)
            ((θ σ₁ (Ren.liftBy _ _ Ren.empty z)).subst τ₁)
            ((θ σ₂ (Ren.liftBy _ _ Ren.empty z)).subst τ₂)
          have f₁' : θ σ₁ (Ren.liftBy _ _ Ren.empty z) = ((decl.blockInstance I D
              (as.boundVarying decl.varying)).atLevels ρ).subst
                (Subst.liftN decl.varyingParams.length σ₁) := h _ _
          have f₂' : θ σ₂ (Ren.liftBy _ _ Ren.empty z) = ((decl.blockInstance I D
              (as.boundVarying decl.varying)).atLevels ρ).subst
                (Subst.liftN decl.varyingParams.length σ₂) := h _ _
          rw [hD, f₁', f₂', Term.subst_append, Term.subst_append]
          exact hdir D hDm s τ₁ τ₂ (hτ' τ₁ τ₂ hτ) hr
      varQuality := fun x hx _ _ _ _ => by
        rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
        · rw [hmp, context_plain] at hx
          exact nomatch hx
        · exact nomatch Var.extendBy_entry _ z
      secondOrderQuality := by
        intro ps ψ X Θ A hX hp τ₁ τ₂ hτ q v k hv hk
        rcases Var.cases_extendBy _ X with ⟨y, rfl⟩ | ⟨z, rfl⟩
        · rw [hmp, context_plain] at hp
          exact nomatch hp
        · cases Var.extendBy_entry _ z
          obtain ⟨D, hDm, -, h⟩ := type_var z
          rw [Context.atLevels, Context.blockVariables_substLevels] at hX
          obtain rfl := Context.SecondOrderIn.blockVariables _ z hX
          change Computesι sig ι ((θE σ₁ U₁ (Ren.liftBy _ _ Ren.empty z)).subst τ₁) v at hv
          have e₁ : θE σ₁ U₁ (Ren.liftBy _ _ Ren.empty z) = U₁.weakenClosed := h _ _
          rw [e₁, Term.subst_weakenClosed] at hv
          show (∃ k, ((θ σ₁ (Ren.liftBy _ _ Ren.empty z)).subst τ₁).IsTypeOfSort sig q k) ∧
            ∃ k, ((θ σ₂ (Ren.liftBy _ _ Ren.empty z)).subst τ₂).IsTypeOfSort sig q k
          have f₁' : θ σ₁ (Ren.liftBy _ _ Ren.empty z) = ((decl.blockInstance I D
              (as.boundVarying decl.varying)).atLevels ρ).subst
                (Subst.liftN decl.varyingParams.length σ₁) := h _ _
          have f₂' : θ σ₂ (Ren.liftBy _ _ Ren.empty z) = ((decl.blockInstance I D
              (as.boundVarying decl.varying)).atLevels ρ).subst
                (Subst.liftN decl.varyingParams.length σ₂) := h _ _
          rw [f₁', f₂', Term.subst_append, Term.subst_append]
          exact hdq D hDm τ₁ τ₂ (hτ' τ₁ τ₂ hτ) q v k hv hk }
  have hpos' : ∀ (e : Scope.Entry) (x : Var _ e), ((νX x).map f₁).isPlain = false →
      Term.Positive marks x A₀ := fun e x hx => by
    rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [hmp, context_plain] at hx
      exact nomatch hx
    · exact hpos z
  have hr : R.rd use j (A₀.nest (fun _ => none) fun x => (νX x).map f₁)
      (A₀.nest (fun _ => none) fun x => (νX x).map f₂) ((A₀.atLevels ρ).subst (θ σ₁))
      ((A₀.atLevels ρ).subst (θ σ₂)) := by
    cases hn : (A₀.nest (fun _ => none) fun x => (νX x).map f₁).isPlain with
    | true =>
      obtain ⟨e₁, e₂⟩ := hNS.plain_eq ρ hpos' hn
      have hn₂ : (A₀.nest (fun _ => none) fun x => (νX x).map f₂).isPlain = true :=
        (Term.nest_isPlain_congr (fun _ x => hNS.isPlain x) A₀).symm.trans hn
      rw [Nest.isPlain_iff.1 hn, Nest.isPlain_iff.1 hn₂, e₁, e₂]
      exact hplH _ _ hval
    | false =>
      exact hread (fun y => by
          show ((νX _).map f₁).isPlain = true
          rw [hmp, context_plain]
          rfl)
        type_vars_eqSubst hNS hn j hplain
  have hmark : ∀ (g : Name → α), ∀ e ∈ sigT, ∀ D ∈ e.names, (mark D).map g = none :=
    fun g e he D hD => by
      have hn : D ∉ decl.names := fun h => fresh e he D h hD
      show (if D ∈ decl.names then some D else none).map g = none
      simp only [hn, ite_false, Option.map_none]
  have field_nest_eq : ∀ (g : Name → α),
      ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map g =
        A₀.nest (fun _ => none) (fun x => (νX x).map g) := fun g => by
    rw [Term.blockNest, Term.nest_subst_marked hNM, Term.nest_map g mark (fun _ _ => rfl) A₀]
    exact Term.nest_of_fresh _ (hmark g) A₀ hA₀
  refine ⟨?_, fun hn => ?_⟩
  · rw [field_nest_eq, field_nest_eq, decl.blockFamilies_atLevels_subst I as ρ σ₁,
      decl.blockFamilies_atLevels_subst I as ρ σ₂]
    exact hr
  · obtain ⟨w, hw, k, hk⟩ := hval.isTypeOfSort
    have hn' : (A₀.nest (fun _ => none) (fun x => (νX x).map f₁)).isPlain = false := by
      rw [← field_nest_eq]
      exact Nest.isPlain_eq_false fun h => hn (Nest.map_eq_plain.1 h)
    have h := Term.nestQuality hS hent ρ (fun x => x) A₀ hA₀
      (fun e x hx => by rw [Term.rename_id]; exact hpos' e x hx) type_vars_eqSubst hNS
      (by rw [Term.rename_id]; exact hn') _ w k (by rw [Term.rename_id]; exact hw) hk
    rw [Term.rename_id, ← decl.blockFamilies_atLevels_subst I as ρ σ₁,
      ← decl.blockFamilies_atLevels_subst I as ρ σ₂] at h
    exact h

/-- The reading of the positions of two nested types by the relation `E` between the instances of
a block, in any sort, which reads the fields of a data type at a relation between their recursive
instances.
The relation holds of instances equal to related ones up to the values of their levels, so that the
destructors of a codata type, read at the values of the levels of its instance, hold related
instances at their positions at the levels of the instance, at which `NestPos` reads them. -/
def posReading (sig : Signature) (ι : Interpretation) (hd : sig.Distinct) (E : IndexRel (Term 0 []))
    (hE : ∀ D A₁ A₂ A₁' A₂', E D A₁ A₂ → Term.LevelEquiv A₁ A₁' → Term.LevelEquiv A₂ A₂' →
      E D A₁' A₂') :
    Reading sig ι Name (Name → Term 0 [] → Term 0 [] → Prop) where
  rd use _ := NestPos sig ι E use
  dr use := fun P m₁ m₂ _ _ ν₁ ν₂ ds θ₁ θ₂ => m₁ = m₂ →
    NestDesPos sig ι (Sum.elim E P) use (fun D => (m₁ D).map .inr) (fun D => (m₂ D).map .inr)
      (Nesting.map .inl @ν₁) (Nesting.map .inl @ν₂) ds @θ₁ @θ₂
  ok := fun _ _ => True
  plain := fun _ _ _ => .plain
  nil := fun _ => .nil
  plain_head := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hν₁ hν₂ _ hΘ₁ _ _ _ hB₁ _ hds e
    refine .cons (Term.nest_map_plain _ hν₁) (Term.nest_map_plain _ hν₂) fun f₁ f₂ hf => ?_
    rw [← Nesting.map_lift, ← Nesting.map_lift]
    exact hds f₁ f₂ (fun τ₁ τ₂ hτ => by
      have h := hf τ₁ τ₂ (hΘ₁ ▸ hτ)
      rwa [hB₁] at h) e
  nested_head := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm₁ hm₂ _ _ _ hΘ₁ _ _ hrd _ hds e
    refine .nested (fun τ₁ τ₂ hτ => ?_) fun f₁ f₂ => ?_
    · rw [← Nesting.map_liftN, ← Nesting.map_liftN, Term.nest_map_of_nest_eq _ hm₁,
        Term.nest_map_of_nest_eq _ hm₂]
      exact NestPos.map (F := Sum.elim E _)
        (hrd (fun _ _ _ => True) trivial τ₁ τ₂ (hΘ₁ ▸ hτ))
    · rw [← Nesting.map_lift, ← Nesting.map_lift]
      exact hds f₁ f₂ e
  blk := fun P y _ B₁ B₂ => P y B₁ B₂
  recursive_head := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hy₁ hy₂ _ hΘ₁ _ hB _ hds e
    subst e
    refine .nested (fun τ₁ τ₂ hτ => ?_) fun f₁ f₂ => ?_
    · rw [Term.nest, Term.nest, hy₁]
      exact .direct (hB τ₁ τ₂ (hΘ₁ ▸ hτ))
    · rw [← Nesting.map_lift, ← Nesting.map_lift]
      exact hds f₁ f₂ rfl
  inst := by
    intro _ _ decl D T qs ls ps as₁ as₂ as₁' as₂' νs₁ νs₂ hT hI hrec hdir hcl hadm _ hargs _
    have hinst : ∀ a : InstanceArgs 0 [] decl.scope, Term.LevelEquiv
        (((decl.blockInstance hI.inst D (.identity decl.scope)).atLevels
          fun x => (hI.levelSubst x).closedValue).subst
          ((a.uniform decl.varying).withVarying (a.varying decl.varying)).toSubst)
        (.inst D qs ls ps a) := fun a => by
      rw [InstanceArgs.withVarying_split]
      exact decl.blockInstance_atLevels_subst hI a D
    refine ⟨(decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').only D, trivial, fun hfin => ?_⟩
    refine .codata hT hI hadm (Level.ListEquiv.refl _) hrec hdir (fun h => (hcl h).1)
      ((decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').only D)
      ⟨rfl, _, _, hargs, hinst as₁', hinst as₂'⟩
      (fun _ _ _ _ ⟨rfl, bs₁, bs₂, _, e₁, e₂⟩ => ⟨bs₁, bs₂,
        e₁.symm.trans (decl.blockInstance_atLevels_subst hI
          ((as₁'.uniform decl.varying).withVarying bs₁) _),
        e₂.symm.trans (decl.blockInstance_atLevels_subst hI
          ((as₂'.uniform decl.varying).withVarying bs₂) _)⟩)
      fun T' hT' ls₁' ls₂' hI' a₁ a₂ ⟨hD, bs₁, bs₂, hbs, e₁, e₂⟩ => ?_
    cases eq_of_heq (hd.hasCodataType_unique ⟨hT.1, hT', hD⟩ hT).2
    subst hD
    obtain ⟨_, _, he₁, hls, hσ₁⟩ := decl.blockInstance_atLevels_subst_inv hI e₁
    obtain ⟨-, -, -, rfl, -, he₁⟩ := Term.inst.inj he₁
    cases he₁
    obtain ⟨_, _, he₂, -, hσ₂⟩ := decl.blockInstance_atLevels_subst_inv hI e₂
    obtain ⟨-, -, -, rfl, -, he₂⟩ := Term.inst.inj he₂
    cases he₂
    refine NestDesPos.levelEquiv
      (E := Sum.elim E ((decl.varyingRel sig ι hI as₁ as₁' as₂ as₂').only T.name))
      (elim_levelEquiv hE fun _ _ _ _ _ h h₁ h₂ => ⟨h.1, h.2.levelEquiv h₁ h₂⟩) ?_
      (Destructors.substLevels_levelEquiv (fun i => Level.equivalence.trans
        (Level.ofNat_closedValue _) (hls.getFin hI.levels hI'.levels i)) _) hσ₁ hσ₂
    rw [← Nest.marks_id_map]
    exact hfin id id (fun bs₁ bs₂ hbs =>
        ⟨rfl, bs₁, bs₂, hbs, Term.LevelEquiv.refl _, Term.LevelEquiv.refl _⟩)
      bs₁ bs₂ hbs rfl
  tr P m₁ m₂ _ _ ν₁ ν₂ Θ θ₁ θ₂ := m₁ = m₂ →
    NestTelPos sig ι (Sum.elim E P) .map (fun D => (m₁ D).map .inr) (fun D => (m₂ D).map .inr)
      (Nesting.map .inl @ν₁) (Nesting.map .inl @ν₂) Θ @θ₁ @θ₂
  tr_nil := fun _ => .nil
  plain_field := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hν₁ hν₂ _ _ _ hΘ e
    refine .cons (Term.nest_map_plain 0 hν₁) (Term.nest_map_plain 0 hν₂) fun a₁ a₂ ha => ?_
    rw [← Nesting.map_lift, ← Nesting.map_lift]
    exact hΘ a₁ a₂ ha e
  nested_field := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hm₁ hm₂ _ _ hA _ hΘ e
    refine .nested ?_ fun a₁ a₂ => ?_
    · rw [Term.nest_map_of_nest_eq _ hm₁, Term.nest_map_of_nest_eq _ hm₂, ← hm₁, ← hm₂]
      exact NestPos.map (F := Sum.elim E _) hA
    · rw [← Nesting.map_lift, ← Nesting.map_lift]
      exact hΘ a₁ a₂ e
  recursive_field := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hy₁ hy₂ hP hΘ e
    subst e
    refine .nested ?_ fun a₁ a₂ => ?_
    · rw [Term.nest, Term.nest, hy₁]
      exact .direct hP
    · rw [← Nesting.map_lift, ← Nesting.map_lift]
      exact hΘ a₁ a₂ rfl
  instData := fun hT hI hdir _ hctx hargs _ =>
    ⟨_, trivial, fun h => .data hT hI (Level.ListEquiv.refl _) hdir _ _ hctx hargs
      fun T' hT' c hc bs₁ bs₂ hbs => by
        rw [← Nest.marks_id_map]
        exact h id id (fun _ _ bs₁ bs₂ hbs =>
            ⟨bs₁, bs₂, hbs, Term.LevelEquiv.refl _, Term.LevelEquiv.refl _⟩)
          T' hT' c hc bs₁ bs₂ hbs rfl⟩

/-- A reading reads at the inner use the type of a nested field or of the result of a nested
destructor of a block that is strictly positive in the type variables of the block at the marks of
this use. -/
theorem Reading.readsFieldType {α J : Type} (R : Reading sig ι α J) (hS : TypingSound sig ι)
    (hd : sig.Distinct) (use : NestUse) {sigT : Signature} (hent : sig.ValidEntries ι sigT)
    (hpre : sigT.HasPrelude) {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) (I : Instance decl.sorts decl.grades)
    {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope) {ctx : Context decl.levels Γ}
    {κ κ₁ : Universe decl.levels}
    {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    (hA₀ : HasType sigT
      (ctx.blockVariables (decl.varyingTelescope I Level.var as) κ decl.names.length) A₀
      (.sort κ₁))
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      Term.Positive (use.inner.marks sigT decl) (Ren.liftBy _ _ Ren.empty z) A₀)
    (ρ : Fin decl.levels → Nat) : R.ReadsFieldType use.inner I as ctx κ A₀ ρ := by
  intro ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν hE hNS _ s hr
  rw [use.inner_inner] at hNS hr
  have h := ReadsInstances.readsNested hS hent
    (R.readsInstances hS hd (fun e he => (hent e (hpre e he)).1) use sigT hent) hA₀ decl fresh ρ
    (fun x => x)
    (fun e x hx => by
      rw [Term.rename_id]
      rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
      · rw [hν y] at hx
        exact nomatch hx
      · exact hpos z)
    hE hNS s (by rw [Term.rename_id]; exact hr)
  rwa [Term.rename_id] at h

/-- A reading reads at the use `field` the type of a nested field of a block that is an instance of
a codata type whose destructors may be recursive, whose arguments are strictly positive in the type
variables of the block at the marks of the types below the head of the type of a nested field. -/
theorem Reading.readsFieldType_head {α J : Type} (R : Reading sig ι α J) (hS : TypingSound sig ι)
    (hd : sig.Distinct) {sigT : Signature} (hent : sig.ValidEntries ι sigT)
    (hpre : sigT.HasPrelude) {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) (I : Instance decl.sorts decl.grades)
    {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope) {ctx : Context decl.levels Γ}
    {κ κ₁ : Universe decl.levels} {D : Name} {qs : List Quality} {ls : List (Level decl.levels)}
    {ps : List Grade} {Δ : Scope}
    {as₀ : InstanceArgs decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length) Δ}
    (hA₀ : HasType sigT
      (ctx.blockVariables (decl.varyingTelescope I Level.var as) κ decl.names.length)
      (.inst D qs ls ps as₀) (.sort κ₁))
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      InstanceArgs.Positive (sigT.PositiveIn decl) (sigT.RecursiveAt D) (Ren.liftBy _ _ Ren.empty z)
        as₀)
    (ρ : Fin decl.levels → Nat) : R.ReadsFieldType .field I as ctx κ (.inst D qs ls ps as₀) ρ := by
  intro ν₁ ν₂ θ₁ θ₂ θ₁' θ₂' hν hE hNS hn s hr
  have hposA : ∀ (e : Scope.Entry) (x : Var _ e), (ν₁ x).isPlain = false →
      InstanceArgs.Positive (sigT.PositiveIn decl) (sigT.RecursiveAt D) x
        (as₀.rename fun x => x) := fun e x hx => by
    rw [InstanceArgs.rename_id_of (fun _ => rfl)]
    rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [hν y] at hx
      exact nomatch hx
    · exact hpos z
  have hpre' : sig.HasPrelude := fun e he => (hent e (hpre e he)).1
  have h := R.readsHeads hS hd hpre' .field sigT hent hA₀
    decl fresh ρ (fun x => x) hposA hE (fun x => hNS.isPlain x)
    (fun has => InstanceArgs.nestSubst hS hent
      (R.readsInstances hS hd hpre' .field sigT hent) decl fresh ρ
      (fun x => x) (sigT.RecursiveAt D) as₀ has hposA hE hNS)
    (by rw [Term.rename_id]; exact hn) s (by rw [Term.rename_id]; exact hr)
  rwa [Term.rename_id] at h

/-- The meaning of a nested field of a block, as annex 21 of RFC 36 gives it, for a type of the
field that a reading reads at the use `use`: the graphs of the nestings of the equality and of
run time read it, the relation between the instances of the block reads its positions, it is of a
sort of the quality of the sort of the field, and it is equal at two substitutions when the
instances of the types of the block at its positions are. -/
theorem Term.validBlockNest {sigT : Signature} (hS : TypingSound sig ι) (hd : sig.Distinct)
    (hent : sig.ValidEntries ι sigT) (hpre : sigT.HasPrelude) {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sigT, ∀ D ∈ decl.names, D ∉ e.names) (I : Instance decl.sorts decl.grades)
    {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope) {ctx : Context decl.levels Γ}
    {κ κ₁ : Universe decl.levels}
    {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    (hA₀ : HasType sigT
      (ctx.blockVariables (decl.varyingTelescope I Level.var as) κ decl.names.length) A₀
      (.sort κ₁))
    (hκ : κ₁ ≼ κ) (hq : κ.quality = .type) (hdecl : .typeDeclaration decl ∈ sig)
    (hκI : κ = decl.sort I) {marks : Name → Nat → Prop}
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      Term.Positive marks (Ren.liftBy _ _ Ren.empty z) A₀)
    (ρ : Fin decl.levels → Nat) (use : NestUse)
    (hread : ∀ {α J : Type} (R : Reading sig ι α J), R.ReadsFieldType use I as ctx κ A₀ ρ)
    {σ₁ σ₂ : Subst 0 [] Γ}
    (hσ : EqSubst sig ι (ctx.atLevels ρ) σ₁ σ₂)
    (has : EqSubst sig ι ((decl.params I).atLevels ρ) ((as.atLevels ρ).subst σ₁).toSubst
      ((as.atLevels ρ).subst σ₂).toSubst) :
    (∀ R₁ R₂ : Name → NestLeaf, (∀ D, Term.LevelInvariant (R₁ D)) →
      (∀ D, Term.LevelInvariant (R₂ D)) → (∀ D B₁ B₂, ((decl.params I).atLevels ρ).instanceRel sig ι
        (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) D B₁ B₂ → ∀ t u,
          R₁ D B₁ t u ↔ R₂ D B₂ t u) →
      ∃ F, NestRel sig ι (κ.atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m)
          (κ.atLevels ρ).quality
          (((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map R₁)
          (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁) F ∧
        NestRel sig ι (κ.atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m)
          (κ.atLevels ρ).quality
          (((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map R₂)
          (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂) F) ∧
    (∀ (P : Program) (Q₁ Q₂ : Name → RunNestLeaf), (∀ D, Term.LevelInvariant (Q₁ D)) →
      (∀ D, Term.LevelInvariant (Q₂ D)) → (∀ D B₁ B₂,
        ((decl.params I).atLevels ρ).instanceRel sig ι
          (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) D B₁ B₂ →
        ∀ H t a, Q₁ D B₁ H t a ↔ Q₂ D B₂ H t a) →
      ∃ R, RunNestRel sig ι P (κ.atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m)
          (((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map Q₁)
          (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁) R ∧
        RunNestRel sig ι P (κ.atLevels ρ).level.closedValue (fun m _ => levelRel sig ι m)
          (((A₀.subst (decl.blockFamilies I as)).blockNest decl.names).map Q₂)
          (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂) R) ∧
    NestPos sig ι (((decl.params I).atLevels ρ).positionRel sig ι
        (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
        ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst)
      use ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names)
      ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names)
      (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁)
      (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂) ∧
    ((A₀.subst (decl.blockFamilies I as)).blockNest decl.names ≠ .plain →
      (∃ k, (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁).IsTypeOfSort sig
        (κ₁.atLevels ρ).quality k) ∧
      ∃ k, (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂).IsTypeOfSort sig
        (κ₁.atLevels ρ).quality k) ∧
    ((∀ D ∈ decl.names, ∀ B₁ B₂, ((decl.params I).atLevels ρ).positionRel sig ι
        (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
        ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst D B₁ B₂ →
        ValidEqTerm₀ sig ι B₁ B₂ (.sort (κ.atLevels ρ))) →
      ValidEqTerm₀ sig ι (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₁)
        (((A₀.subst (decl.blockFamilies I as)).atLevels ρ).subst σ₂) (.sort (κ₁.atLevels ρ))) := by
  obtain ⟨q, l⟩ := κ
  obtain rfl : q = .type := hq
  have hκρ : κ₁.atLevels ρ ≼ Universe.atLevels ρ ⟨.type, l⟩ := Universe.substLevels_bounded _ hκ
  have hctx : WfCtx sigT ctx :=
    WfCtx.of_blockVariables _ (contextPresuppositions.hasType hA₀)
  have hUnit : HasType sigT ctx (.inst "Unit" [] [l] [] .nil) (.sort ⟨.type, l⟩) :=
    .inst hpre.unit.hasDeclaredType
      ⟨⟨rfl, rfl⟩, rfl⟩ trivial (by exact .nil hctx)
  have hU : ValidEqTerm₀ sig ι (((Term.inst "Unit" [] [l] [] .nil).atLevels ρ).subst σ₁)
      (((Term.inst "Unit" [] [l] [] .nil).atLevels ρ).subst σ₂)
      (.sort (Universe.atLevels ρ ⟨.type, l⟩)) := (hS.hasType hent hUnit ρ).2 σ₁ σ₂ hσ
  have hsort : (decl.sort I).quality = .type := by rw [← hκI]
  have hblock : ∀ D ∈ decl.names, ∀ σ : Subst 0 [] (Γ.extend decl.varyingParams.length),
      ∃ k, (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
        σ).IsTypeOfSort sig .type k :=
    fun D hD σ => hsort ▸ decl.blockInstance_isTypeOfSort hdecl I hD _ ρ σ
  have hdq : ∀ D ∈ decl.names, ∀ τ₁ τ₂, EqSubst sig ι
      (Context.empty.append (((decl.varyingTelescope I Level.var as).atLevels ρ).subst σ₁))
      τ₁ τ₂ → ∀ q v k,
      Computesι sig ι (((Term.inst "Unit" [] [l] [] .nil).atLevels ρ).subst σ₁) v →
      v.IsTypeOfSort sig q k →
      (∃ k, (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
        (Subst.append σ₁ τ₁)).IsTypeOfSort sig q k) ∧
        ∃ k, (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₂ τ₂)).IsTypeOfSort sig q k :=
    fun D hD τ₁ τ₂ _ q v k hv hk => by
      obtain ⟨w, hw, k', hk'⟩ := hU.isTypeOfSort
      cases Computesι.det hd hw hv
      obtain ⟨rfl, -⟩ := hk.unique hd hk'
      exact ⟨hblock D hD _, hblock D hD _⟩
  have hrelPos : ∀ D τ₁ τ₂, EqSubst sig ι
      (Context.empty.append (((decl.varyingTelescope I Level.var as).atLevels ρ).subst σ₁))
      τ₁ τ₂ → ((decl.params I).atLevels ρ).positionRel sig ι
        (fun D => (decl.blockInstance I D (.identity decl.scope)).atLevels ρ) decl.varying
        ((as.atLevels ρ).subst σ₁).toSubst ((as.atLevels ρ).subst σ₂).toSubst D
        (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₁ τ₁))
        (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
          (Subst.append σ₂ τ₂)) :=
    fun D _ _ hτ => decl.positionRel_boundVarying I D as ρ has hτ
  have hP := Term.readsBlockNest (posReading sig ι hd _
    (by exact fun _ _ _ _ _ h h₁ h₂ => Context.positionRel_levelEquiv h h₁ h₂)) use hS hent fresh
    I as hA₀ hpos ρ (hread _) hσ id id (fun _ _ _ => True) hU (fun _ _ _ => NestPos.plain)
    (fun _ _ _ => NestPos.plain) (fun D _ _ τ₁ τ₂ hτ _ => NestPos.direct (hrelPos D τ₁ τ₂ hτ)) hdq
  refine ⟨fun R₁ R₂ hR₁ hR₂ hR => ?_, fun P Q₁ Q₂ hQ₁ hQ₂ hQ => ?_, ?_, hP.2, fun hinst => ?_⟩
  · refine (Term.readsBlockNest (nestReading sig ι hd _) use hS hent fresh I as hA₀ hpos ρ
      (hread _) hσ _ _ (Universe.atLevels ρ ⟨.type, l⟩).quality hU
      (fun _ _ h => (nestReading sig ι hd _).plain ⟨Nat.le_refl _, rfl⟩ hκρ h)
      (fun _ _ h => (nestReading sig ι hd _).plain ⟨Nat.le_refl _, rfl⟩ hκρ h)
      (fun D hD _ τ₁ τ₂ hτ hr _ _ => by
        obtain rfl := hr.quality_of_univ rfl hU
        have heq : R₂ D (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels
              ρ).subst (Subst.append σ₂ τ₂)) =
            R₁ D (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
              (Subst.append σ₁ τ₁)) :=
          funext fun t => funext fun u =>
            propext (hR D _ _ (hrelPos D τ₁ τ₂ hτ).1 t u).symm
        exact ⟨_, .direct (hblock D hD _), heq ▸ .direct (hblock D hD _)⟩)
      hdq).1 (Nest.map_rel₃ (fun D => hR₁ D) _) (Nest.map_rel₃ (fun D => hR₂ D) _)
  · refine (Term.readsBlockNest (runNestReading sig ι hd P _) use hS hent fresh I as hA₀ hpos ρ
      (hread _) hσ _ _ () hU
      (fun _ _ h => (runNestReading sig ι hd P _).plain (i := ()) (Nat.le_refl _) hκρ h)
      (fun _ _ h => (runNestReading sig ι hd P _).plain (i := ()) (Nat.le_refl _) hκρ h)
      (fun D _ _ τ₁ τ₂ hτ _ _ _ => by
        have heq : Q₂ D (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels
              ρ).subst (Subst.append σ₂ τ₂)) =
            Q₁ D (((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
              (Subst.append σ₁ τ₁)) :=
          funext fun H => funext fun t => funext fun a =>
            propext (hQ D _ _ (hrelPos D τ₁ τ₂ hτ).1 H t a).symm
        exact ⟨_, .direct, heq ▸ .direct⟩) hdq).1 (Nest.map_rel₃ (fun D => hQ₁ D) _)
      (Nest.map_rel₃ (fun D => hQ₂ D) _)
  · have h := hP.1
    rwa [Nest.map_id] at h
  · have hE : EqSubst sig ι
        ((ctx.blockVariables (decl.varyingTelescope I Level.var as) ⟨.type, l⟩
          decl.names.length).atLevels ρ)
        (Subst.snocNames (e := .family decl.varyingParams) σ₁
          (fun D => ((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
            (Subst.liftN decl.varyingParams.length σ₁)) decl.names)
        (Subst.snocNames (e := .family decl.varyingParams) σ₂
          (fun D => ((decl.blockInstance I D (as.boundVarying decl.varying)).atLevels ρ).subst
            (Subst.liftN decl.varyingParams.length σ₂)) decl.names) := by
      rw [Context.atLevels, Context.blockVariables_substLevels]
      exact EqSubst.blockVariables hσ decl.names fun D hD τ₁ τ₂ hτ => by
        rw [Term.subst_append, Term.subst_append]
        exact hinst D hD _ _ (hrelPos D τ₁ τ₂ hτ)
    have h := (hS.hasType hent hA₀ ρ).2 _ _ hE
    rw [← decl.blockFamilies_atLevels_subst, ← decl.blockFamilies_atLevels_subst] at h
    exact h

end

end Sic.Core
