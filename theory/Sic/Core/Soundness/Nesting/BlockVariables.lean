module

public import Sic.Core.Soundness.Nesting.Substitutions
public import Sic.Core.Typing.Block
import Sic.Core.Soundness.Substitution
import Sic.Core.Typing.Lifting.Context
import Sic.Core.Typing.Presuppositions

/-!
# Type Variables of a Block

This module states what the type variables of a block are for the readings of the nested types.
A type nested in a block, that of a field or the result of a destructor, is a type over a
second-order variable for each type of the block, which its substitutions give an abstraction for
each name of the block.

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

/-! ## Nestings of the Type Variables

A type over the type variables of a block, at the abstractions of the types of the block, has the
nesting that it has when each type variable is at the position of its type. -/

/-- The nestings `ν` followed by the nesting `f D` for a new entry `e` for each name `D` of `names`,
the first name for the last entry. -/
def Nesting.snocNames {α : Type} {Γ : Scope} (e : Scope.Entry) (ν : Nesting α Γ)
    (f : Name → Nest α) :
    (names : List Name) → Nesting α (Γ.extendBy e names.length)
  | [] => ν
  | D :: names => fun x =>
    match x with
    | .zero => f D
    | .succ x => Nesting.snocNames e ν f names x

theorem Nesting.snocNames_weakenBy {α : Type} {Γ : Scope} (e : Scope.Entry) (ν : Nesting α Γ)
    (f : Name → Nest α) : (names : List Name) → {b : Scope.Entry} → (y : Var Γ b) →
      Nesting.snocNames e ν f names (Ren.weakenBy e names.length y) = ν y
  | [], _, _ => rfl
  | _ :: names, _, y => Nesting.snocNames_weakenBy e ν f names y

/-- An entry that names follow has a name, whose nesting and whose term it is given. -/
theorem Nesting.snocNames_liftBy {e : Scope.Entry} :
    (names : List Name) → (z : Var (Scope.extendBy [] e names.length) e) →
      ∃ D, D ∈ names ∧ (∀ {α : Type} {Γ : Scope} (ν : Nesting α Γ) (f : Name → Nest α),
          Nesting.snocNames e @ν f names (Ren.liftBy e names.length Ren.empty z) = f D) ∧
        ∀ {k : Nat} {Γ Δ : Scope} (θ : Subst k Γ Δ) (g : Name → Term k (Γ.extend e.params.length)),
          Subst.snocNames θ g names (Ren.liftBy e names.length Ren.empty z) = g D
  | [], z => nomatch z
  | D :: _, .zero => ⟨D, List.mem_cons_self, fun _ _ => rfl, fun _ _ => rfl⟩
  | _ :: names, .succ z =>
    let ⟨D, hD, hν, hθ⟩ := Nesting.snocNames_liftBy names z
    ⟨D, List.mem_cons_of_mem _ hD, hν, hθ⟩

theorem Subst.NestsMarked.snocNames {k : Nat} {α : Type} {Γ Δ : Scope} {mark : Name → Option α}
    {e : Scope.Entry} {θ : Subst k Γ Δ} {ν : Nesting α Δ} {ν' : Nesting α Γ}
    (h : Subst.NestsMarked mark θ @ν @ν') {f : Name → α}
    {g : Name → Term k (Γ.extend e.params.length)}
    (hg : ∀ D, ∃ (Ξ : Scope) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
      (as : InstanceArgs k (Γ.extend e.params.length) Ξ), g D = .inst D qs ls ps as) :
    (names : List Name) → (∀ D ∈ names, mark D = some (f D)) →
      Subst.NestsMarked mark (Subst.snocNames θ g names)
        (Nesting.snocNames e @ν (fun D => .direct (f D)) names) @ν'
  | [], _ => h
  | D :: names, hm => fun x => by
    cases x with
    | zero =>
      obtain ⟨_, _, _, _, _, hD⟩ := hg D
      exact .inl ⟨_, D, _, _, _, _, _, hD, hm D List.mem_cons_self, rfl⟩
    | succ x =>
      exact Subst.NestsMarked.snocNames h hg names
        (fun D' hD' => hm D' (List.mem_cons_of_mem _ hD')) x

/-- The type `A₀` over the type variables of a block, at the abstractions of the types of the block,
has at the marks `f` of the types of the block the nesting that `A₀` has at the nestings that give
each type variable the mark of its type, when no name of the block names a declared type of `A₀`. -/
theorem Term.Instanced.nest_blockFamilies {α : Type} {sig : Signature} {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) (I : Instance decl.sorts decl.grades)
    {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope)
    {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    (hA₀ : A₀.Instanced sig) (f : Name → α) (ν : Nesting α Γ) :
    (A₀.subst (decl.blockFamilies I as)).nest (Nest.marks decl.names f) @ν =
      A₀.nest (fun _ => none)
        (Nesting.snocNames (.family decl.varyingParams) @ν (fun D => .direct (f D))
          decl.names) := by
  have h : Subst.NestsMarked (Nest.marks decl.names f) (decl.blockFamilies I as)
      (Nesting.snocNames (.family decl.varyingParams) @ν (fun D => .direct (f D)) decl.names) @ν :=
    Subst.NestsMarked.snocNames (fun x => .inr ⟨x, Args.bound _, rfl, rfl⟩)
      (fun D => ⟨_, _, _, _, _, rfl⟩) decl.names fun D hD => by simp [Nest.marks, hD]
  rw [Term.nest_subst_marked h]
  exact hA₀.nest_of_fresh _ (Nest.marks_of_fresh fresh)

/-- The pairs of substitutions of a reading extend to the type variables of a block, given equal
closed types at the first pair, and, at the second pair, the same types for the type variables
without position, and for the others abstractions whose instances at equal arguments of the
parameters that vary are read at their nestings. -/
theorem NestSubst.blockVariables {α J : Type}
    {rd : J → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop} {Γ : Scope} {ps : List Parameter}
    {ctx : Context 0 Γ} {Θ : Telescope 0 Γ ps} {κ : Universe 0} {ν₁ ν₂ : Nesting α Γ}
    {σ₁ σ₂ σ₁' σ₂' : Subst 0 [] Γ}
    (h : NestSubst sig ι rd ctx (fun x => x) @ν₁ @ν₂ @σ₁ @σ₂ @σ₁' @σ₂')
    {f₁ f₂ : Name → Nest α} (hf : ∀ D, (f₁ D).isPlain = (f₂ D).isPlain) {U₁ U₂ : Term 0 []}
    {g₁ g₂ : Name → Term 0 (Scope.extend [] ps.length)} :
    (hg : ∀ D, (f₁ D).isPlain = true → g₁ D = U₁.weakenClosed ∧ g₂ D = U₂.weakenClosed) →
    (names : List Name) →
    (∀ D ∈ names, (f₁ D).isPlain = false →
      ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst σ₁)) τ₁ τ₂ →
      (∀ s, rd s .plain .plain U₁ U₂ →
        rd s (f₁ D) (f₂ D) ((g₁ D).subst τ₁) ((g₂ D).subst τ₂)) ∧
      ∀ q v k, Computesι sig ι U₁ v → v.IsTypeOfSort sig q k →
        (∃ k, ((g₁ D).subst τ₁).IsTypeOfSort sig q k) ∧
          ∃ k, ((g₂ D).subst τ₂).IsTypeOfSort sig q k) →
    NestSubst sig ι rd (ctx.blockVariables Θ κ names.length) (fun x => x)
      (Nesting.snocNames (.family ps) @ν₁ f₁ names) (Nesting.snocNames (.family ps) @ν₂ f₂ names)
      (Subst.snocNames (e := .family ps) σ₁ (fun _ => U₁.weakenClosed) names)
      (Subst.snocNames (e := .family ps) σ₂ (fun _ => U₂.weakenClosed) names)
      (Subst.snocNames (e := .family ps) σ₁' g₁ names)
      (Subst.snocNames (e := .family ps) σ₂' g₂ names)
  | _, [], _ => h
  | hpl, D :: names, hg => by
    have e := Telescope.subst_snocNames_weakenBy (e := .family ps) σ₁
      (fun _ => U₁.weakenClosed) names Θ
    exact (NestSubst.blockVariables h hf hpl names fun D' hD' =>
        hg D' (List.mem_cons_of_mem _ hD')).snocSecondOrder _ _ _ rfl (fun _ => rfl)
      (Λ₁ := Nesting.snocNames (.family ps) @ν₁ f₁ (D :: names))
      (Λ₂ := Nesting.snocNames (.family ps) @ν₂ f₂ (D :: names)) (fun _ => rfl) (fun _ => rfl)
      (hf D) (fun h => (hpl D h).1) (fun h => (hpl D h).2)
      (fun h s τ₁ τ₂ hτ hr => by
        rw [Term.subst_weakenClosed, Term.subst_weakenClosed] at hr
        exact (hg D List.mem_cons_self h τ₁ τ₂ (e ▸ hτ)).1 s hr)
      (fun h τ₁ τ₂ hτ q v k hv => by
        rw [Term.subst_weakenClosed] at hv
        exact (hg D List.mem_cons_self h τ₁ τ₂ (e ▸ hτ)).2 q v k hv)

end

end Sic.Core
