module

public import Sic.Core.Typing.Lifting.Block
public import Sic.Core.Typing.Renaming
import Sic.Core.Syntax.Signature
import Sic.Core.Typing.Extension
import Sic.Core.Typing.Identity
import Sic.Core.Typing.Levels
import Sic.Core.Typing.Lifting.Context
import Sic.Core.Typing.Lifting.Types
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Reflexivity

/-!
# Typing at the Observations of a Term

This module proves that the arguments and the result of a destructor of a codata type of annex 15 of
RFC 36, in which the destructors before it are the observations of a term of an instance of the type
at variables, are typed in the context of the term: the lifting of a codata type declares each of
its destructors at the arguments of the destructor that it lifts, and lifts its result, both at the
observations of the parameter `y`.

The substitution of the destructors before a position by the observations of a term is a
substitution of the second order, which gives a destructor an abstraction that is not a variable.
The substitutions that give each parameter a variable, and each destructor before a position the
observation of a term by it, are a family that `Subst.Liftable` accepts: the rules `(d)` and `(d_≡)`
type the observation at arguments of the telescope of the destructor, substituted.
The arguments of the instance are variables, so that an application of a parameter stays one: the
stability of the typing under the substitutions that give a parameter any abstraction would need the
equality of a type substituted by equal substitutions.

The judgment of the destructors of a block types each destructor in the context of the destructors
before it that are not recursive, while a position has them all: the proof follows this judgment, at
the destructors renamed in the scope of the position, where the substitution of the position gives
each variable what the substitution of the judgment gives the variable that it renames.
The result of a nested destructor is typed there over the type variables of the block, which the
substitution gives the types of the block at the uniform arguments of the instance: this result is
thus a type over the types of the block, `Term.OverBlock`.

ADE have no declared types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat} {decl : TypeDeclaration} {D : Name}
  {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
  {ls : List (Level k)} {ps : List Grade} {hI : decl.AsMany qs ls ps}

/-! ## Substitutions of Observations

A substitution that observes a term gives each variable a variable and each second-order variable a
variable, the observation of the term by a destructor, or a type of the block at the uniform
arguments of the instance of the term, and such substitutions extend under new variables. -/

/-- The abstraction of a type of the block of `decl` at the uniform arguments of `ā`, over the
parameters that vary at them, in the sort of the block. -/
inductive TypeDeclaration.AsMany.BlockImage (hI : decl.AsMany qs ls ps) {Γ : Scope}
    (as : InstanceArgs k Γ decl.scope) : {ps' : List Parameter} → Term k (Γ.extend ps'.length) →
      Telescope k Γ ps' → Term k (Γ.extend ps'.length) → Prop where
  /-- The abstraction of the type `E`. -/
  | intro {E : Name} (hE : E ∈ decl.names) :
      hI.BlockImage as (hI.typeAt E as) (hI.varyingTelescope as) (.sort hI.sort)

theorem TypeDeclaration.AsMany.BlockImage.subst {Γ Δ : Scope} {as : InstanceArgs k Γ decl.scope}
    (θ : Subst k Δ Γ) {ps' : List Parameter} {B : Term k (Γ.extend ps'.length)}
    {Θ : Telescope k Γ ps'} {A : Term k (Γ.extend ps'.length)} (h : hI.BlockImage as B Θ A) :
    hI.BlockImage (as.subst θ) (B.subst (Subst.liftN _ θ)) (Θ.subst θ)
      (A.subst (Subst.liftN _ θ)) := by
  cases h with
  | intro hE =>
    rw [hI.typeAt_subst, hI.varyingTelescope_subst]
    exact .intro hE

theorem TypeDeclaration.AsMany.BlockImage.rename {Γ Δ : Scope} {as : InstanceArgs k Γ decl.scope}
    (α : Ren Δ Γ) {ps' : List Parameter} {B : Term k (Γ.extend ps'.length)}
    {Θ : Telescope k Γ ps'} {A : Term k (Γ.extend ps'.length)} (h : hI.BlockImage as B Θ A) :
    hI.BlockImage (as.rename α) (B.rename (Ren.liftN _ α)) (Θ.rename α)
      (A.rename (Ren.liftN _ α)) := by
  have h' := h.subst (Ren.toSubst α)
  have e (C : Term k (Γ.extend ps'.length)) :
      C.subst (Subst.liftN _ (Ren.toSubst α)) = C.rename (Ren.liftN _ α) :=
    (Term.rename_eq_subst_of (Subst.liftN_eta_of _ fun _ => rfl) C).symm
  rwa [← InstanceArgs.rename_eq_subst, ← Telescope.rename_eq_subst, e, e] at h'

theorem TypeDeclaration.AsMany.typeAt_instantiate (hI : decl.AsMany qs ls ps) {Γ : Scope}
    (E : Name) (as : InstanceArgs k Γ decl.scope) (bs : Args k Γ decl.varyingParams) :
    (hI.typeAt E as).instantiate bs =
      .inst E qs ls ps ((as.uniform decl.varying).withVarying bs) := by
  rw [Term.instantiate_eq_subst₀, TypeDeclaration.AsMany.typeAt, Term.subst₀]
  exact congrArg _ (InstanceArgs.boundVarying_toSubst₀ _ as bs)

theorem TypeDeclaration.AsMany.BlockImage.hasType (hdecl : .typeDeclaration decl ∈ sig)
    (hadm : decl.constraint hI.inst) {Γ : Scope} {ctx : Context k Γ}
    {as : InstanceArgs k Γ decl.scope} (has : HasInstanceArgs sig ctx as hI.params)
    {ps' : List Parameter} {B : Term k (Γ.extend ps'.length)} {Θ : Telescope k Γ ps'}
    {A : Term k (Γ.extend ps'.length)} (h : hI.BlockImage as B Θ A) {ts : Args k Γ ps'}
    (hts : HasArgs sig ctx ts Θ) : HasType sig ctx (B.instantiate ts) (A.instantiate ts) := by
  cases h with
  | intro hE =>
    rw [hI.typeAt_instantiate, Term.instantiate_eq_subst₀, Term.subst₀]
    refine .inst (.of_mem_names hdecl hE) hI hadm (HasInstanceArgs.withVarying _ (has.uniform _) ?_)
    rw [Context.split_substLevels]
    exact hts

theorem TypeDeclaration.AsMany.BlockImage.eqTerm (hdecl : .typeDeclaration decl ∈ sig)
    (hadm : decl.constraint hI.inst) {Γ : Scope} {ctx : Context k Γ}
    {as : InstanceArgs k Γ decl.scope} (has : HasInstanceArgs sig ctx as hI.params)
    {ps' : List Parameter} {B : Term k (Γ.extend ps'.length)} {Θ : Telescope k Γ ps'}
    {A : Term k (Γ.extend ps'.length)} (h : hI.BlockImage as B Θ A) {ts us : Args k Γ ps'}
    (hts : EqArgs sig ctx ts us Θ) :
    EqTerm sig ctx (B.instantiate ts) (B.instantiate us) (A.instantiate ts) := by
  cases h with
  | intro hE =>
    rw [hI.typeAt_instantiate, hI.typeAt_instantiate, Term.instantiate_eq_subst₀, Term.subst₀]
    refine .inst (.of_mem_names hdecl hE) hI hI hadm
      (EqInstanceArgs.withVarying _ (.refl (has.uniform _)) ?_) fun _ _ => rfl
    rw [Context.split_substLevels]
    exact hts

theorem TypeDeclaration.AsMany.BlockImage.injective {Γ Ψ : Scope}
    {as : InstanceArgs k Γ decl.scope} {ps' : List Parameter} {B : Term k (Γ.extend ps'.length)}
    {Θ : Telescope k Γ ps'} {A : Term k (Γ.extend ps'.length)} (h : hI.BlockImage as B Θ A)
    (w : Ren Ψ Γ) {us₁ us₂ : Args k Ψ ps'}
    (eq : (B.rename (Ren.liftN _ w)).instantiate us₁ = (B.rename (Ren.liftN _ w)).instantiate us₂) :
    us₁ = us₂ := by
  have h' := h.rename w
  generalize B.rename (Ren.liftN _ w) = B' at h' eq
  generalize Telescope.rename w Θ = Θ' at h'
  generalize A.rename (Ren.liftN _ w) = A' at h'
  cases h' with
  | intro hE =>
    rw [hI.typeAt_instantiate, hI.typeAt_instantiate] at eq
    simp only [Term.inst.injEq, heq_eq_eq, true_and] at eq
    have := congrArg (InstanceArgs.varying decl.varying) eq
    rwa [InstanceArgs.varying_withVarying, InstanceArgs.varying_withVarying] at this

/-- The substitution `θ` of the context `Ξ` in the context `Γ` observes the term `t` of the instance
`D.{s̄; l̄; p̄} ā` of the codata type `T`. -/
structure Subst.Observes (sig : Signature) {k : Nat} {decl : TypeDeclaration} (D : Name)
    (T : CodataType decl.sorts decl.grades decl.levels decl.scope) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (hI : decl.AsMany qs ls ps) {Γ Ξ : Scope}
    (as : InstanceArgs k Γ decl.scope) (t : Term k Γ) (ctx' : Context k Γ) (θ : Subst k Γ Ξ)
    (ctx : Context k Ξ) : Prop where
  /-- The arguments of the instance are arguments of its parameters. -/
  args : HasInstanceArgs sig ctx' as
    hI.params
  /-- The term is a term of the instance. -/
  term : HasType sig ctx' t (.inst D qs ls ps as)
  /-- The substitution gives neutral abstractions and types of the block at the uniform arguments of
  the instance. -/
  overBlock : Subst.OverBlock decl qs ls ps as θ
  /-- The image of a variable is a variable, declared with its type, substituted. -/
  varIn : ∀ {x : Var Ξ .var} {A : Term k Ξ}, ctx.VarIn x A →
    ∃ y, θ x = Var.eta y ∧ ctx'.VarIn y (A.subst θ)
  /-- The image of a second-order variable is a variable, declared with its telescope and its type,
  substituted, a type of the block, or the observation of the term by a destructor, whose telescope
  and result are this telescope and this type, substituted. -/
  secondOrderIn : ∀ {ps' : List Parameter} {ψ : ResultOwnership Grade ps'.length}
    {X : Var Ξ (.secondOrder ps' ψ)} {Θ : Telescope k Ξ ps'} {A : Term k (Ξ.extend ps'.length)},
    ctx.SecondOrderIn X Θ A →
      (∃ Y, θ X = Var.eta Y ∧ ctx'.SecondOrderIn Y (Θ.subst θ) (A.subst (Subst.liftN _ θ))) ∨
      hI.BlockImage as (θ X) (Θ.subst θ) (A.subst (Subst.liftN _ θ)) ∨
      ∃ (d : Name) (p q ς : Grade) (Ξ' : Scope) (Θ' : Telescope decl.levels Ξ' ps')
        (B' : Term decl.levels (Ξ'.extend ps'.length))
        (hd : (T.body hI.inst).Pos d p q ς Ξ' Θ' B' ψ),
        θ X = t.observation D qs ls ps as d ps' ∧
        Θ.subst θ = (Θ'.substLevels hI.levelSubst).subst
          (hd.obsSubstOf D qs ls ps as t) ∧
        A.subst (Subst.liftN _ θ) = (B'.substLevels hI.levelSubst).subst
          (Subst.liftN _ (hd.obsSubstOf D qs ls ps as t))

/-- The substitutions that observe a term of an instance of the codata type `T`. -/
def Subst.Observes.Base (sig : Signature) {k : Nat} {decl : TypeDeclaration} (D : Name)
    (T : CodataType decl.sorts decl.grades decl.levels decl.scope) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (hI : decl.AsMany qs ls ps) {Γ Ξ : Scope}
    (ctx' : Context k Γ) (θ : Subst k Γ Ξ) (ctx : Context k Ξ) : Prop :=
  ∃ (as : InstanceArgs k Γ decl.scope) (t : Term k Γ),
    Subst.Observes sig D T qs ls ps hI as t ctx' @θ ctx

theorem Subst.Observes.snoc {Γ Ξ : Scope} {as : InstanceArgs k Γ decl.scope} {t : Term k Γ}
    {ctx' : Context k Γ} {θ : Subst k Γ Ξ} {ctx : Context k Ξ}
    (h : Subst.Observes sig D T qs ls ps hI as t ctx' @θ ctx) {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {ψ : ResultOwnership Grade ps'.length} {Ξ' : Scope}
    {Θ' : Telescope decl.levels Ξ' ps'} {B' : Term decl.levels (Ξ'.extend ps'.length)}
    (hd : (T.body hI.inst).Pos d p q ς Ξ' Θ' B' ψ) {Θ : Telescope k Ξ ps'}
    {B : Term k (Ξ.extend ps'.length)}
    (hΘ : Θ.subst θ = (Θ'.substLevels hI.levelSubst).subst
      (hd.obsSubstOf D qs ls ps as t))
    (hB : B.subst (Subst.liftN _ θ) = (B'.substLevels hI.levelSubst).subst
      (Subst.liftN _ (hd.obsSubstOf D qs ls ps as t))) :
    Subst.Observes sig D T qs ls ps hI as t ctx'
      (Subst.snoc (e := .secondOrder ps' ψ) θ (t.observation D qs ls ps as d ps'))
      (ctx.secondOrder Θ B ψ) where
  args := h.args
  term := h.term
  overBlock := fun x =>
    match x with
    | .zero => .inl (.obs ..)
    | .succ x => h.overBlock x
  varIn := fun
    | .succSecondOrder (A := A) hx => by
      obtain ⟨y, hy, hyin⟩ := h.varIn hx
      refine ⟨y, hy, ?_⟩
      rw [Term.subst_snoc_rename_weaken]
      exact hyin
  secondOrderIn := fun
    | .zero => by
      refine .inr (.inr ⟨d, p, q, ς, Ξ', Θ', B', hd, rfl, ?_, ?_⟩)
      · rw [Telescope.subst_snoc_rename_weaken]
        exact hΘ
      · rw [Term.subst_liftN_snoc_rename_weaken]
        exact hB
    | .succSecondOrder hX => by
      rw [Telescope.subst_snoc_rename_weaken, Term.subst_liftN_snoc_rename_weaken]
      exact h.secondOrderIn hX

/-- A substitution that observes a term followed by a type of the block for a type variable. -/
theorem Subst.Observes.snocBlock {Γ Ξ : Scope} {as : InstanceArgs k Γ decl.scope} {t : Term k Γ}
    {ctx' : Context k Γ} {θ : Subst k Γ Ξ} {ctx : Context k Ξ}
    (h : Subst.Observes sig D T qs ls ps hI as t ctx' @θ ctx) {E : Name} (hE : E ∈ decl.names)
    {Θ : Telescope k Ξ decl.varyingParams} {κ : Universe k}
    {ψ : ResultOwnership Grade decl.varyingParams.length}
    (hΘ : Θ.subst θ = hI.varyingTelescope as) (hκ : κ = hI.sort) :
    Subst.Observes sig D T qs ls ps hI as t ctx'
      (Subst.snoc (e := .secondOrder decl.varyingParams ψ) θ (hI.typeAt E as))
      (ctx.secondOrder Θ (.sort κ) ψ) where
  args := h.args
  term := h.term
  overBlock := fun x =>
    match x with
    | .zero => .inr ⟨E, hE, Args.bound _, by rw [InstanceArgs.uniform_rename]; rfl⟩
    | .succ x => h.overBlock x
  varIn := fun
    | .succSecondOrder (A := A) hx => by
      obtain ⟨y, hy, hyin⟩ := h.varIn hx
      refine ⟨y, hy, ?_⟩
      rw [Term.subst_snoc_rename_weaken]
      exact hyin
  secondOrderIn := fun
    | .zero => by
      refine .inr (.inl ?_)
      rw [Telescope.subst_snoc_rename_weaken, hΘ, hκ]
      exact .intro hE
    | .succSecondOrder hX => by
      rw [Telescope.subst_snoc_rename_weaken, Term.subst_liftN_snoc_rename_weaken]
      exact h.secondOrderIn hX

/-- A substitution that observes a term followed by the types of the block of the names `names` for
as many type variables. -/
theorem Subst.Observes.snocNames {Γ Ξ : Scope} {as : InstanceArgs k Γ decl.scope} {t : Term k Γ}
    {ctx' : Context k Γ} {θ : Subst k Γ Ξ} {ctx : Context k Ξ}
    (h : Subst.Observes sig D T qs ls ps hI as t ctx' @θ ctx)
    {Θ : Telescope k Ξ decl.varyingParams} {κ : Universe k}
    (hΘ : Θ.subst θ = hI.varyingTelescope as) (hκ : κ = hI.sort) :
    (names : List Name) → (∀ E ∈ names, E ∈ decl.names) →
      Subst.Observes sig D T qs ls ps hI as t ctx'
        (Subst.snocNames (e := .family decl.varyingParams) θ (fun E => hI.typeAt E as) names)
        (ctx.blockVariables Θ κ names.length)
  | [], _ => h
  | E :: names, hn =>
    (h.snocNames hΘ hκ names fun E' hE' => hn E' (List.mem_cons_of_mem _ hE')).snocBlock
      (hn E List.mem_cons_self) ((Telescope.subst_snocNames_weakenBy _ _ names Θ).trans hΘ) hκ

/-- A substitution that observes a term observes it, weakened, under a new variable. -/
theorem Subst.Observes.lift {Γ Ξ : Scope} {as : InstanceArgs k Γ decl.scope} {t : Term k Γ}
    {ctx' : Context k Γ} {θ : Subst k Γ Ξ} {ctx : Context k Ξ} {B : Term k Ξ}
    (hO : Subst.Observes sig D T qs ls ps hI as t ctx' @θ ctx)
    (hB : WfCtx sig (ctx'.var (B.subst θ))) :
    Subst.Observes sig D T qs ls ps hI (as.rename Ren.weaken) (t.rename Ren.weaken)
      (ctx'.var (B.subst θ)) (Subst.lift θ) (ctx.var B) := by
  have hw := TypedRen.weaken hB
  refine ⟨stableUnderRenaming.hasInstanceArgs hO.args hw, stableUnderRenaming.hasType hO.term hw,
    Subst.OverBlock.lift hO.overBlock, ?_, ?_⟩
  · intro x A hx
    cases hx with
    | zero => exact ⟨.zero, rfl, by rw [Term.subst_lift_rename_weaken]; exact .zero⟩
    | succVar hx =>
      obtain ⟨y, hy, hyin⟩ := hO.varIn hx
      refine ⟨y.succ, ?_, by rw [Term.subst_lift_rename_weaken]; exact .succVar hyin⟩
      show Term.rename _ _ = _
      dsimp only
      rw [hy]
      exact Var.eta_rename Ren.weaken y
  · intro ps' ψ X Θ A hX
    cases hX with
    | succVar hX =>
      rw [Telescope.subst_lift_rename_weaken, Term.subst_liftN_lift_rename_weaken]
      rcases hO.secondOrderIn hX with
        ⟨Y, hY, hYin⟩ | hB | ⟨d, p, q, ς, Ξ', Θ', B', hd, hθ, hΘ, hA⟩
      · refine .inl ⟨Y.succ, ?_, .succVar hYin⟩
        show Term.rename _ _ = _
        dsimp only
        rw [hY]
        exact Var.eta_rename Ren.weaken Y
      · exact .inr (.inl (hB.rename Ren.weaken))
      · refine .inr (.inr ⟨d, p, q, ς, Ξ', Θ', B', hd, ?_, ?_, ?_⟩)
        · show Term.rename _ _ = _
          dsimp only
          rw [hθ]
          exact Term.observation_rename Ren.weaken D qs ls ps as t d ps'
        · rw [hΘ]
          exact Telescope.rename_subst_of
            (fun x => hd.obsSubstOf_rename Ren.weaken D qs ls ps as t x) _
        · rw [hA]
          exact Term.rename_subst_of (Subst.liftN_rename_after_of ps'.length
            (fun x => hd.obsSubstOf_rename Ren.weaken D qs ls ps as t x)) _

theorem Subst.Observes.append {Γ Ξ : Scope} : {ps' : List Parameter} →
    {as : InstanceArgs k Γ decl.scope} → {t : Term k Γ} → {ctx' : Context k Γ} →
    {θ : Subst k Γ Ξ} → {ctx : Context k Ξ} → {Θ : Telescope k Ξ ps'} →
      Subst.Observes sig D T qs ls ps hI as t ctx' @θ ctx →
      WfCtx sig (ctx'.append (Θ.subst θ)) →
        Subst.Observes sig D T qs ls ps hI (as.rename (Ren.weakenN ps'.length))
          (t.rename (Ren.weakenN ps'.length)) (ctx'.append (Θ.subst θ))
          (Subst.liftN ps'.length θ) (ctx.append Θ)
  | [], as, t, ctx', θ, ctx, .nil, h, _ => by
    have e₁ : as.rename (Ren.weakenN 0) = as := InstanceArgs.rename_id_of (fun _ => rfl) as
    have e₂ : t.rename (Ren.weakenN 0) = t := Term.rename_id_of (fun _ => rfl) t
    have h' : Subst.Observes sig D T qs ls ps hI (as.rename (Ren.weakenN 0))
        (t.rename (Ren.weakenN 0)) ctx' @θ ctx := by
      rw [e₁, e₂]
      exact h
    exact h'
  | _ :: ps', as, t, _, _, _, .cons _ _ A Θ, h, hΘ => by
    have h' := Subst.Observes.append (Γ := .var :: Γ) (Ξ := .var :: Ξ) (Θ := Θ)
      (h.lift (B := A) (WfCtx.of_append (Γ := .var :: Γ) hΘ)) hΘ
    rwa [InstanceArgs.rename_rename_of (α₁ := Ren.weakenN (Γ := .var :: Γ) ps'.length)
        (α₂ := Ren.weaken) (α₃ := Ren.weakenN (ps'.length + 1)) (fun _ => rfl),
      Term.rename_rename_of (α₁ := Ren.weakenN (Γ := .var :: Γ) ps'.length)
        (α₂ := Ren.weaken) (α₃ := Ren.weakenN (ps'.length + 1)) (fun _ => rfl)] at h'

theorem Subst.Observes.Base.lifted {Γ Ξ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Ξ}
    {ctx : Context k Ξ} :
    Subst.Lifted (@Subst.Observes.Base sig k decl D T qs ls ps hI) ctx' @θ ctx →
      WfCtx sig ctx' → Subst.Observes.Base sig D T qs ls ps hI ctx' @θ ctx
  | .base h, _ => h
  | .var (θ := θ) _ h, .var hB => by
    obtain ⟨as, t, hO⟩ := Subst.Observes.Base.lifted h (contextPresuppositions.wfType hB)
    exact ⟨_, _, hO.lift (.var hB)⟩

theorem Subst.Observes.liftable (hT : sig.HasCodataType D decl T)
    (hadm : decl.constraint hI.inst) :
    Subst.Liftable sig (@Subst.Observes.Base sig k decl D T qs ls ps hI) where
  wfCtx := fun ⟨_, _, h⟩ => contextPresuppositions.hasType h.term
  secondOrder := fun hθ hX hts => by
    obtain ⟨as, t, hO⟩ := Subst.Observes.Base.lifted hθ (contextPresuppositions.hasArgs hts)
    rcases hO.secondOrderIn hX with
      ⟨Y, hY, hYin⟩ | hB | ⟨d, p, q, ς, Ξ', Θ', B', hd, hθX, hΘ, hA⟩
    · rw [hY, Var.eta_instantiate]
      exact .secondOrder hYin hts
    · exact hB.hasType hT.1 hadm hO.args hts
    · rw [hθX, Term.observation_instantiate, hA]
      exact .obs hT hI hadm hd hO.args hO.term (hΘ ▸ hts)
  eqSecondOrder := fun hθ hX hts => by
    obtain ⟨as, t, hO⟩ := Subst.Observes.Base.lifted hθ (contextPresuppositions.eqArgs hts)
    rcases hO.secondOrderIn hX with
      ⟨Y, hY, hYin⟩ | hB | ⟨d, p, q, ς, Ξ', Θ', B', hd, hθX, hΘ, hA⟩
    · rw [hY, Var.eta_instantiate, Var.eta_instantiate]
      exact .secondOrder hYin hts
    · exact hB.eqTerm hT.1 hadm hO.args hts
    · rw [hθX, Term.observation_instantiate, Term.observation_instantiate, hA]
      exact .obs hT hI hI hadm hd (EqInstanceArgs.refl hO.args) (fun _ _ => rfl)
        (.refl hO.term) (hΘ ▸ hts)
  varIn := fun hθ hx hctx => by
    obtain ⟨as, t, hO⟩ := Subst.Observes.Base.lifted hθ hctx
    obtain ⟨y, hy, hyin⟩ := hO.varIn hx
    rw [Term.var_subst_of hy]
    exact .var hctx hyin
  injective := fun {_ _ _ _ ctx} ⟨_, _, hO⟩ e y _ w us₁ us₂ eq => by
    cases e with
    | var =>
      cases us₁
      cases us₂
      rfl
    | secondOrder ps' ψ =>
      obtain ⟨Θ, A, hX⟩ := ctx.exists_secondOrderIn y
      rcases hO.secondOrderIn hX with ⟨Y, hY, -⟩ | hB | ⟨d, -, -, -, -, -, -, -, hθX, -, -⟩
      · exact Var.eta_instantiate_inj Y w (hY ▸ eq)
      · exact hB.injective w eq
      · dsimp only at eq
        rw [hθX, Term.observation_rename, Term.observation_instantiate,
          Term.observation_instantiate] at eq
        simp only [Term.obs.injEq, true_and] at eq
        exact Args.terms_inj eq.2

/-! ## Destructors at the Observations of a Term

The arguments and the result of a destructor, at the observations of a term by the destructors
before it, are typed in the context of the term.
The result of a recursive destructor is a type of the block at the uniform arguments of the instance
of the term and at arguments of the parameters that vary at them. -/

theorem TypeDeclaration.AsMany.blockInstance_substLevels_subst (hI : decl.AsMany qs ls ps)
    {Γ Δ : Scope} (θ : Subst k Γ Δ) {as₀ : InstanceArgs decl.levels Δ decl.scope}
    {as : InstanceArgs k Γ decl.scope} (hU : (as₀.substLevels hI.levelSubst).subst θ = as)
    (n : Nat) (E : Name) (bs : Args decl.levels (Δ.extend n) decl.varyingParams) :
    ((decl.blockInstance hI.inst E (((as₀.rename (Ren.weakenN n)).uniform decl.varying).withVarying
        bs)).substLevels hI.levelSubst).subst (Subst.liftN n θ) =
      .inst E qs ls ps (((as.rename (Ren.weakenN n)).uniform decl.varying).withVarying
        ((bs.substLevels hI.levelSubst).subst (Subst.liftN n θ))) := by
  show Term.inst E (List.ofFn hI.inst.sorts) ((List.ofFn Level.var).map (Level.subst hI.levelSubst))
    (List.ofFn hI.inst.grades) _ = _
  rw [hI.ofFn_inst_sorts, hI.ofFn_inst_grades, List.map_ofFn]
  have hl : List.ofFn (Level.subst hI.levelSubst ∘ Level.var) = ls := List.ofFn_getFin ls hI.levels
  rw [hl]
  congr 1
  rw [InstanceArgs.withVarying_substLevels, InstanceArgs.withVarying_subst,
    ← InstanceArgs.uniform_substLevels, ← InstanceArgs.uniform_subst,
    InstanceArgs.substLevels_rename, InstanceArgs.subst_liftN_rename_weakenN, hU]

/-- The types of the block for the type variables of a type `A₀`, at the levels of the instance and
under a substitution, are the types of the block at the instance for its type variables. -/
theorem TypeDeclaration.AsMany.blockFamilies_substLevels_subst (hI : decl.AsMany qs ls ps)
    {Γ Δ : Scope} (θ : Subst k Γ Δ) {as₀ : InstanceArgs decl.levels Δ decl.scope}
    {as : InstanceArgs k Γ decl.scope} (hU : (as₀.substLevels hI.levelSubst).subst θ = as)
    (A₀ : Term decl.levels (Δ.extendBy (.family decl.varyingParams) decl.names.length)) :
    ((A₀.subst (decl.blockFamilies hI.inst as₀)).substLevels hI.levelSubst).subst θ =
      (A₀.substLevels hI.levelSubst).subst
        (Subst.snocNames (e := .family decl.varyingParams) θ (fun E => hI.typeAt E as)
          decl.names) := by
  rw [Term.substLevels_subst_of (fun _ => rfl)]
  refine Term.subst_subst_of (fun x => ?_) _
  rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · rw [TypeDeclaration.blockFamilies, Subst.snocNames_weakenBy, Subst.snocNames_weakenBy,
      Var.eta_substLevels]
    exact Var.eta_subst θ y
  · obtain rfl := Var.extendBy_entry _ z
    obtain ⟨E, _, h⟩ := Subst.snocNames_liftBy decl.names z
    rw [TypeDeclaration.blockFamilies, h, h]
    show Term.inst E (List.ofFn hI.inst.sorts)
      ((List.ofFn Level.var).map (Level.subst hI.levelSubst)) (List.ofFn hI.inst.grades) _ = _
    have hl : List.ofFn (Level.subst hI.levelSubst ∘ Level.var) = ls :=
      List.ofFn_getFin ls hI.levels
    rw [hI.ofFn_inst_sorts, hI.ofFn_inst_grades, List.map_ofFn, hl,
      InstanceArgs.boundVarying_substLevels]
    exact congrArg (Term.inst E qs ls ps)
      ((InstanceArgs.boundVarying_subst θ _ _).trans (by rw [hU]))

theorem WfTelescope.wfCtx_append {Γ : Scope} {κ : Universe k} : {ps : List Parameter} →
    {ctx : Context k Γ} → {Θ : Telescope k Γ ps} → WfTelescope sig ctx Θ κ →
      WfCtx sig (ctx.append Θ)
  | _, _, _, .nil hctx => hctx
  | _, _, _, .cons _ _ hΘ _ => WfTelescope.wfCtx_append (Γ := .var :: Γ) hΘ

/-- The observations are those of the destructors of `T`, of which the destructors renamed are the
last ones, as `link` states. -/
theorem WfDestructors.observations {sig₀ : Signature} (hs : sig₀ ⊆ sig) (hsig : WfSig sig)
    (hT : sig.HasCodataType D decl T) (hadm : decl.constraint hI.inst) {Γ : Scope}
    {ctx' : Context k Γ}
    {as : InstanceArgs k Γ decl.scope} {t : Term k Γ} :
    {Δ : Scope} → {ns : List Name} → {ν : Nesting Nat Δ} →
      {as₀ : InstanceArgs decl.levels Δ decl.scope} →
      {ctx : Context decl.levels Δ} → {ds : Destructors decl.levels Δ ns} →
      {κ : Universe decl.levels} → WfDestructors sig₀ decl hI.inst @ν as₀ ctx ds κ →
      κ = decl.sort hI.inst →
      ∀ (Ξ₀ : Scope) (ds' : Destructors decl.levels Ξ₀ ns) (β : Ren Ξ₀ Δ), ds' = ds.rename β →
      ∀ (θ' : Subst k Γ Ξ₀) (θ : Subst k Γ Δ), (∀ {a} (x : Var Δ a), θ' (β x) = θ x) →
      Subst.Observes sig D T qs ls ps hI as t ctx' @θ (ctx.substLevels hI.levelSubst) →
      (as₀.substLevels hI.levelSubst).subst θ = as →
      (∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
        {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
        {ψ : ResultOwnership Grade ps'.length} (h : Destructors.Pos d p q ς ds' Ξ Θ B ψ),
        ∃ hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ, ∀ {a} (x : Var Ξ a),
          hd.obsSubstOf D qs ls ps as t x =
            h.obsSubst (t.observation D qs ls ps as) @θ' x) →
      ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
        {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
        {ψ : ResultOwnership Grade ps'.length} (h : Destructors.Pos d p q ς ds' Ξ Θ B ψ),
        WfTelescopeSorts sig ctx'
            ((Θ.substLevels hI.levelSubst).subst
              (h.obsSubst (t.observation D qs ls ps as) @θ'))
            (h.argumentSorts.map (Universe.substLevels hI.levelSubst))
            (κ.substLevels hI.levelSubst).level ∧
          ((∀ E, B.blockNest decl.names ≠ .direct E) →
            (∃ κ₁, κ₁ ≼ κ ∧
              HasType sig
                (ctx'.append ((Θ.substLevels hI.levelSubst).subst
                  (h.obsSubst (t.observation D qs ls ps as) @θ')))
                ((B.substLevels hI.levelSubst).subst
                  (Subst.liftN _ (h.obsSubst (t.observation D qs ls ps as) @θ')))
                (.sort (κ₁.substLevels hI.levelSubst))) ∧
              ((B.substLevels hI.levelSubst).subst
                (Subst.liftN _ (h.obsSubst (t.observation D qs ls ps as) @θ'))).OverBlock sig₀ decl
                  qs ls ps (as.rename (Ren.weakenN ps'.length))) ∧
          (∀ νs, B.blockNest decl.names = .inst νs → sig.HasPrelude) ∧
          ∀ E, B.blockNest decl.names = .direct E →
            ∃ bs : Args k (Γ.extend ps'.length) decl.varyingParams,
              (B.substLevels hI.levelSubst).subst
                  (Subst.liftN _ (h.obsSubst (t.observation D qs ls ps as) @θ')) =
                .inst E qs ls ps
                  (((as.rename (Ren.weakenN ps'.length)).uniform decl.varying).withVarying bs) ∧
                HasArgs sig
                  (ctx'.append ((Θ.substLevels hI.levelSubst).subst
                    (h.obsSubst (t.observation D qs ls ps as) @θ')))
                  bs (hI.varyingTelescope (as.rename (Ren.weakenN ps'.length)))
  | _, _, _, _, _, _, _, .nil _ =>
    fun hκ₀ Ξ₀ ds' β e θ' θ hβ hO hU link {d p q ς ps' Ξ Θ B ψ} h => by
    rw [Destructors.rename] at e
    subst e
    nomatch h
  | _, _, _, _, ctx, _, κ, .cons (d := d₀) (ps := ps₀) (Θ := Θ₀) (B := B₀) (ψ := ψ₀) (ds := ds₀)
      (κ₁ := κ₁) hn₀ _ hΘ hB hκ _ hds =>
    fun hκ₀ Ξ₀ ds' β e θ' θ hβ hO hU link {d p q ς ps' Ξ Θ B ψ} h => by
    rw [Destructors.rename] at e
    subst e
    have hΘ' : ((Θ₀.rename β).substLevels hI.levelSubst).subst @θ' =
        (Θ₀.substLevels hI.levelSubst).subst @θ := by
      rw [Telescope.substLevels_rename]
      exact Telescope.subst_rename_of hβ _
    have hB' : ((B₀.rename (Ren.liftN ps₀.length β)).substLevels hI.levelSubst).subst
          (Subst.liftN ps₀.length @θ') =
        (B₀.substLevels hI.levelSubst).subst (Subst.liftN ps₀.length @θ) := by
      rw [Term.substLevels_rename]
      exact Term.subst_rename_of (Subst.liftN_rename_of ps₀.length hβ) _
    cases h with
    | here =>
      refine ⟨?_, fun _ => ⟨⟨κ₁, hκ, ?_⟩, ?_⟩, fun νs hE => ?_, fun E hE => ?_⟩
      · have h₁ := (Subst.Observes.liftable hT hadm).stable.wfTelescopeSorts
          (stableUnderLevels.wfTelescopeSorts hI.levelSubst
            (stableUnderExtension.wfTelescopeSorts hs hsig hΘ)) (.base ⟨as, t, hO⟩)
        rw [← hΘ'] at h₁
        exact h₁
      · have h₂ := stableUnderLevels.hasType hI.levelSubst
          (stableUnderExtension.hasType hs hsig hB)
        rw [Context.substLevels_append] at h₂
        have h₃ := (Subst.Observes.liftable hT hadm).stable.hasType h₂
          (Subst.Lifted.append (Θ₀.substLevels hI.levelSubst) (.base ⟨as, t, hO⟩))
        rw [← hΘ', ← hB'] at h₃
        exact h₃
      · exact ⟨_, _, _, Subst.OverBlock.liftN _ hO.overBlock,
          HasType.instanced (stableUnderLevels.hasType hI.levelSubst hB), hB'⟩
      · rw [Term.blockNest_rename, hn₀] at hE
        cases hE
      · rw [Term.blockNest_rename, hn₀] at hE
        cases hE
    | there h' =>
      obtain ⟨hd, hθ⟩ := link (.here (ds := ds₀.rename (Ren.lift β)))
      refine WfDestructors.observations hs hsig hT hadm hds hκ₀ _ _ (Ren.lift β) rfl
        (Subst.snoc (e := .secondOrder ps₀ ψ₀) @θ' (t.observation D qs ls ps as d₀ ps₀))
        (Subst.snoc (e := .secondOrder ps₀ ψ₀) @θ (t.observation D qs ls ps as d₀ ps₀))
        (fun x => match x with
          | .zero => rfl
          | .succ x => hβ x)
        (hO.snoc hd ?_ ?_) ?_ (fun h'' => link (.there h'')) h'
      · rw [Telescope.substLevels_rename]
        exact (Telescope.subst_rename_of (fun x => (hθ (β x)).trans (hβ x)) _).symm
      · rw [Term.substLevels_rename]
        exact (Term.subst_rename_of
          (Subst.liftN_rename_of ps₀.length (fun x => (hθ (β x)).trans (hβ x))) _).symm
      · rw [InstanceArgs.substLevels_rename, InstanceArgs.subst_rename_of (fun _ => rfl)]
        exact hU
  | _, _, _, _, ctx, _, κ, .nested (d := d₀) (ps := ps₀) (Θ := Θ₀) (B := B₀) (ψ := ψ₀) (ds := ds₀)
      (κ₁ := κ₁) hn₀ _ hΘ hB hκ _ hds =>
    fun hκ₀ Ξ₀ ds' β e θ' θ hβ hO hU link {d p q ς ps' Ξ Θ B ψ} h => by
    rw [Destructors.rename,
      Destructors.rename_rename_of (α₁ := Ren.lift β) (α₂ := Ren.weaken)
        (α₃ := fun x => (β x).succ) (fun _ => rfl)] at e
    subst e
    have hΘ' : ((Θ₀.rename β).substLevels hI.levelSubst).subst @θ' =
        (Θ₀.substLevels hI.levelSubst).subst @θ := by
      rw [Telescope.substLevels_rename]
      exact Telescope.subst_rename_of hβ _
    have hB' : ((B₀.rename (Ren.liftN ps₀.length β)).substLevels hI.levelSubst).subst
          (Subst.liftN ps₀.length @θ') =
        (B₀.substLevels hI.levelSubst).subst (Subst.liftN ps₀.length @θ) := by
      rw [Term.substLevels_rename]
      exact Term.subst_rename_of (Subst.liftN_rename_of ps₀.length hβ) _
    cases h with
    | here =>
      refine ⟨?_, fun _ => ⟨⟨κ₁, hκ, ?_⟩, ?_⟩, fun νs hE => ?_, fun E hE => ?_⟩
      · have h₁ := (Subst.Observes.liftable hT hadm).stable.wfTelescopeSorts
          (stableUnderLevels.wfTelescopeSorts hI.levelSubst
            (stableUnderExtension.wfTelescopeSorts hs hsig hΘ)) (.base ⟨as, t, hO⟩)
        rw [← hΘ'] at h₁
        exact h₁
      · have h₂ := stableUnderLevels.hasType hI.levelSubst
          (stableUnderExtension.hasType hs hsig hB)
        rw [Context.substLevels_append] at h₂
        have h₃ := (Subst.Observes.liftable hT hadm).stable.hasType h₂
          (Subst.Lifted.append (Θ₀.substLevels hI.levelSubst) (.base ⟨as, t, hO⟩))
        rw [← hΘ', ← hB'] at h₃
        exact h₃
      · exact ⟨_, _, _, Subst.OverBlock.liftN _ hO.overBlock,
          HasType.instanced (stableUnderLevels.hasType hI.levelSubst hB), hB'⟩
      · rw [Term.blockNest_rename, hn₀] at hE
        cases hE
      · rw [Term.blockNest_rename, hn₀] at hE
        cases hE
    | there h' =>
      exact WfDestructors.observations hs hsig hT hadm hds hκ₀ _ _ (fun x => (β x).succ) rfl
        (Subst.snoc (e := .secondOrder ps₀ ψ₀) @θ' (t.observation D qs ls ps as d₀ ps₀)) @θ
        (fun x => hβ x) hO hU (fun h'' => link (.there h'')) h'
  | _, _, _, _, ctx, _, κ, .recursive (d := d₀) (ps := ps₀) (Θ := Θ₀) (ψ := ψ₀) (D := D₀)
      (ds := ds₀) (bs := bs₀) hD hΘ hbs₀ _ hds =>
    fun hκ₀ Ξ₀ ds' β e θ' θ hβ hO hU link {d p q ς ps' Ξ Θ B ψ} h => by
    rw [Destructors.rename,
      Destructors.rename_rename_of (α₁ := Ren.lift β) (α₂ := Ren.weaken)
        (α₃ := fun x => (β x).succ) (fun _ => rfl)] at e
    subst e
    cases h with
    | here =>
      refine ⟨?_, fun hn => ?_, fun νs hE => ?_, fun E hE => ?_⟩
      · have h₁ := (Subst.Observes.liftable hT hadm).stable.wfTelescopeSorts
          (stableUnderLevels.wfTelescopeSorts hI.levelSubst
            (stableUnderExtension.wfTelescopeSorts hs hsig hΘ)) (.base ⟨as, t, hO⟩)
        rw [← Telescope.subst_rename_of hβ, ← Telescope.substLevels_rename] at h₁
        exact h₁
      · exact absurd (by
          simp [TypeDeclaration.blockInstance, Term.rename, Term.blockNest, Term.nest, Nest.marks,
            hD]) (hn D₀)
      · simp [TypeDeclaration.blockInstance, Term.rename, Term.blockNest, Term.nest, Nest.marks,
          hD] at hE
      · obtain rfl : D₀ = E := by
          simp [TypeDeclaration.blockInstance, Term.rename, Term.blockNest, Term.nest, Nest.marks,
            hD] at hE
          exact hE
        refine ⟨(bs₀.substLevels hI.levelSubst).subst (Subst.liftN _ θ), ?_, ?_⟩
        · rw [Term.substLevels_rename]
          exact (Term.subst_rename_of (Subst.liftN_rename_of ps₀.length hβ) _).trans
            (hI.blockInstance_substLevels_subst θ hU _ _ _)
        · have h₂ := stableUnderLevels.hasArgs hI.levelSubst
            (stableUnderExtension.hasArgs hs hsig hbs₀)
          rw [Context.substLevels_append] at h₂
          have h₃ := (Subst.Observes.liftable hT hadm).stable.hasArgs h₂
            (Subst.Lifted.append (Θ₀.substLevels hI.levelSubst) (.base ⟨as, t, hO⟩))
          rw [TypeDeclaration.varyingTelescope_substLevels, TypeDeclaration.varyingTelescope_subst,
            InstanceArgs.substLevels_rename, InstanceArgs.subst_liftN_rename_weakenN, hU,
            ← Telescope.subst_rename_of hβ, ← Telescope.substLevels_rename] at h₃
          exact h₃
    | there h' =>
      exact WfDestructors.observations hs hsig hT hadm hds hκ₀ _ _ (fun x => (β x).succ) rfl
        (Subst.snoc (e := .secondOrder ps₀ ψ₀) @θ' (t.observation D qs ls ps as d₀ ps₀)) @θ
        (fun x => hβ x) hO hU (fun h'' => link (.there h'')) h'
  | _, _, _, as₀, ctx, _, κ, .nestedBlock (d := d₀) (ps := ps₀) (Θ := Θ₀) (A₀ := A₀)
      (ψ := ψ₀) (ds := ds₀) (κ₁ := κ₁) hn₀ hΘ hA₀ hκ _ _ hpre _ hds =>
    fun hκ₀ Ξ₀ ds' β e θ' θ hβ hO hU link {d p q ς ps' Ξ Θ B ψ} h => by
    rw [Destructors.rename,
      Destructors.rename_rename_of (α₁ := Ren.lift β) (α₂ := Ren.weaken)
        (α₃ := fun x => (β x).succ) (fun _ => rfl)] at e
    subst e
    cases h with
    | here =>
      have h₁ := (Subst.Observes.liftable hT hadm).stable.wfTelescopeSorts
        (stableUnderLevels.wfTelescopeSorts hI.levelSubst
          (stableUnderExtension.wfTelescopeSorts hs hsig hΘ)) (.base ⟨as, t, hO⟩)
      refine ⟨?_, fun hn => ?_, fun νs hE => ?_, fun E hE => ?_⟩
      · rw [← Telescope.subst_rename_of hβ, ← Telescope.substLevels_rename] at h₁
        exact h₁
      · have hθ' := (hO.append (Θ := Θ₀.substLevels hI.levelSubst)
            h₁.wfTelescope.wfCtx_append).snocNames
          (Θ := (decl.varyingTelescope hI.inst Level.var
            (as₀.rename (Ren.weakenN ps₀.length))).substLevels hI.levelSubst)
          (κ := κ.substLevels hI.levelSubst)
          (by rw [TypeDeclaration.varyingTelescope_substLevels,
            TypeDeclaration.varyingTelescope_subst, InstanceArgs.substLevels_rename,
            InstanceArgs.subst_liftN_rename_weakenN, hU]; rfl)
          (hκ₀ ▸ rfl) decl.names fun _ h => h
        have h₂ := stableUnderLevels.hasType hI.levelSubst
          (stableUnderExtension.hasType hs hsig hA₀)
        rw [Context.blockVariables_substLevels, Context.substLevels_append] at h₂
        have h₃ := (Subst.Observes.liftable hT hadm).stable.hasType h₂ (.base ⟨_, _, hθ'⟩)
        have hB' : (((A₀.subst (decl.blockFamilies hI.inst
              (as₀.rename (Ren.weakenN ps₀.length)))).rename
                (Ren.liftN ps₀.length β)).substLevels hI.levelSubst).subst
              (Subst.liftN ps₀.length @θ') = (A₀.substLevels hI.levelSubst).subst
                (Subst.snocNames (e := .family decl.varyingParams) (Subst.liftN ps₀.length @θ)
                  (fun E => hI.typeAt E (as.rename (Ren.weakenN ps₀.length))) decl.names) := by
          rw [Term.substLevels_rename]
          refine (Term.subst_rename_of (Subst.liftN_rename_of ps₀.length hβ) _).trans ?_
          exact hI.blockFamilies_substLevels_subst _
            (by rw [InstanceArgs.substLevels_rename, InstanceArgs.subst_liftN_rename_weakenN, hU])
            A₀
        refine ⟨⟨κ₁, hκ, ?_⟩, _, _, _, hθ'.overBlock,
          HasType.instanced (stableUnderLevels.hasType hI.levelSubst hA₀), hB'⟩
        rw [← Telescope.subst_rename_of hβ, ← Telescope.substLevels_rename, ← hB'] at h₃
        exact h₃
      · exact fun e he => hs (hpre e he)
      · rw [Term.blockNest_rename, hn₀] at hE
        cases hE
    | there h' =>
      exact WfDestructors.observations hs hsig hT hadm hds hκ₀ _ _ (fun x => (β x).succ) rfl
        (Subst.snoc (e := .secondOrder ps₀ ψ₀) @θ' (t.observation D qs ls ps as d₀ ps₀)) @θ
        (fun x => hβ x) hO hU (fun h'' => link (.there h'')) h'

theorem Destructors.Pos.hasType_observations (hT : sig.HasCodataType D decl T)
    (hadm : decl.constraint hI.inst) {Γ : Scope} {ctx' : Context k Γ}
    {α : Ren Γ decl.scope}
    (hα : TypedRen sig ctx' α hI.params)
    {t : Term k Γ}
    (ht : HasType sig ctx' t (.inst D qs ls ps ((InstanceArgs.identity decl.scope).rename α)))
    {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
    {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length}
    (hd : (T.body hI.inst).Pos d p q ς Ξ Θ B ψ) {sig₀ : Signature} (hs : sig₀ ⊆ sig)
    (hdecl : WfTypeDeclaration sig₀ decl) :
    WfTelescopeSorts sig ctx'
        ((Θ.substLevels hI.levelSubst).subst
          (hd.obsSubstOf D qs ls ps ((InstanceArgs.identity decl.scope).rename α) t))
        (hd.argumentSorts.map (Universe.substLevels hI.levelSubst)) hI.sort.level ∧
      ((∀ E, B.blockNest decl.names ≠ .direct E) →
        (∃ κ₁, κ₁ ≼ decl.sort hI.inst ∧
          HasType sig
            (ctx'.append ((Θ.substLevels hI.levelSubst).subst
              (hd.obsSubstOf D qs ls ps ((InstanceArgs.identity decl.scope).rename α) t)))
            ((B.substLevels hI.levelSubst).subst
              (Subst.liftN _
                (hd.obsSubstOf D qs ls ps ((InstanceArgs.identity decl.scope).rename α) t)))
            (.sort (κ₁.substLevels hI.levelSubst))) ∧
          ((B.substLevels hI.levelSubst).subst
            (Subst.liftN _
              (hd.obsSubstOf D qs ls ps ((InstanceArgs.identity decl.scope).rename α) t))).OverBlock
            sig₀ decl qs ls ps
            (((InstanceArgs.identity decl.scope).rename α).rename (Ren.weakenN ps'.length))) ∧
      (∀ νs, B.blockNest decl.names = .inst νs → sig.HasPrelude) ∧
      ∀ E, B.blockNest decl.names = .direct E →
        ∃ bs : Args k (Γ.extend ps'.length) decl.varyingParams,
          (B.substLevels hI.levelSubst).subst
              (Subst.liftN _ (hd.obsSubstOf D qs ls ps ((InstanceArgs.identity decl.scope).rename α)
                t)) =
            .inst E qs ls ps
              (((((InstanceArgs.identity decl.scope).rename α).rename
                (Ren.weakenN ps'.length)).uniform decl.varying).withVarying bs) ∧
          HasArgs sig
            (ctx'.append ((Θ.substLevels hI.levelSubst).subst
              (hd.obsSubstOf D qs ls ps ((InstanceArgs.identity decl.scope).rename α) t)))
            bs (hI.varyingTelescope
              (((InstanceArgs.identity decl.scope).rename α).rename (Ren.weakenN ps'.length))) := by
  have hsig := presuppositions.wfCtx hα.wfCtx
  cases hdecl with
  | data hb _ _ _ _ _ _ => exact absurd hT.2.1 (by simp [TypeDeclaration.codataTypes, hb])
  | codata hb _ hΔ hds _ _ _ =>
    have hP := stableUnderLevels.wfCtx hI.levelSubst
      (stableUnderExtension.wfCtx hs hsig (hΔ _ hadm))
    have hθ : ∀ {a} (x : Var decl.scope a),
        ((InstanceArgs.identity (k := k) decl.scope).rename α).toSubst x = Var.eta (α x) :=
      fun x => InstanceArgs.identity_rename_toSubst α x
    refine WfDestructors.observations hs hsig hT hadm (hds _ hadm T hT.2.1) rfl
      _ _ (fun x => x) (Destructors.rename_id_of (fun _ => rfl) _).symm _ _ (fun _ => rfl)
      ⟨stableUnderRenaming.hasInstanceArgs (HasInstanceArgs.identity hP) hα, ht, fun x => .inl (by
        show Term.Neutral _ (((InstanceArgs.identity decl.scope).rename α).toSubst x)
        rw [hθ x]
        exact .var ..), ?_, ?_⟩
      (by rw [InstanceArgs.identity_substLevels, InstanceArgs.identity_subst_toSubst])
      (fun h => ⟨h, fun _ => rfl⟩) hd
    · intro x A hx
      refine ⟨α x, hθ x, ?_⟩
      rw [← Term.rename_eq_subst_of hθ]
      exact hα.varIn hx
    · intro ps' ψ X Θ A hX
      refine .inl ⟨α X, hθ X, ?_⟩
      rw [← Telescope.rename_eq_subst_of hθ, ← Term.rename_eq_subst_of (Subst.liftN_eta_of _ hθ)]
      exact hα.secondOrderIn hX

end Sic.Core
