module

public import Sic.Core.Typing.Lifting.Context
public import Sic.Core.Typing.Lifting.Types
import Sic.Core.Lifting.Substitution
import Sic.Core.Typing.Identity
import Sic.Core.Typing.Levels
import Sic.Core.Typing.Prelude
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Typed Lifting of the Parameters

This module proves that the lifting of the parameters of a codata type in the parameters of its
lifting, of annex 13 of RFC 36, is typed, `Lifting.Typed`, when the parameters are well formed and
each parameter lifted is a type: the motive of each parameter lifted is declared over the telescope
of the parameter, followed by a term of it, in the sort of its level.
The parameters of the lifting, the uniform parameters lifted followed by the parameters that vary
and the term `y` of the type at the parameters, are then well formed, at each instance that the
constraint of the type declaration admits.

The proof is by structural recursion on the parameters, as for their renaming: a parameter that is
not lifted lifts the typed lifting of the parameters before it, and a parameter lifted declares its
motive after it.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat}

/-! ## Parameters Whose Type Is a Sort

A parameter of a well-formed context whose type is written as a sort, over its telescope, is a type
at the variables of this telescope, which the marks of the nested fields ask for. -/

theorem WfCtx.liftsTypes {S : List Nat} : {Δ : Scope} → {ctx : Context k Δ} → WfCtx sig ctx →
    (∀ i ∈ S, ctx.SortAt i) → ctx.LiftsTypes sig S
  | _, .empty, _, _ => trivial
  | _, .var _ _, .var hA, h => by
    refine ⟨(contextPresuppositions.wfType hA).liftsTypes fun i hi => (h i hi).1, fun hi => ?_⟩
    obtain ⟨κ, rfl⟩ := (h _ hi).2 rfl
    exact .ofSort (κ := κ) (.var (.var hA) .zero)
  | _, .secondOrder _ _ _ ψ, .secondOrder hA, h => by
    have hΘ := contextPresuppositions.wfType hA
    refine ⟨(WfCtx.of_append hΘ).liftsTypes fun i hi => (h i hi).1, fun hi => ?_⟩
    obtain ⟨κ, rfl⟩ := (h _ hi).2 rfl
    exact .ofSort (κ := κ) (HasType.eta .zero
      ((TypedRen.weakenSecondOrder (ψ := ψ) (.secondOrder hA)).liftN hΘ).wfCtx)

/-! ## Parameters Lifted at Other Levels

The parameters lifted stay types at instantiated levels. -/

theorem Context.LiftsTypes.substLevels {k' : Nat} (ls' : Fin k → Level k') {S : List Nat} :
    {Δ : Scope} → {ctx : Context k Δ} → ctx.LiftsTypes sig S →
      (ctx.substLevels ls').LiftsTypes sig S
  | _, .empty, _ => trivial
  | _, .var _ _, h => ⟨h.1.substLevels ls', fun hS => stableUnderLevels.wfType ls' (h.2 hS)⟩
  | _, .secondOrder ctx Θ A ψ, h =>
    ⟨h.1.substLevels ls', fun hS => by
      have hX := stableUnderLevels.wfType ls' (h.2 hS)
      rw [Context.substLevels_append, Telescope.substLevels_rename, Var.eta_substLevels] at hX
      exact hX⟩

/-! ## Typed Lifting Extended by a Parameter

A typed lifting extends by a variable or by a second-order variable, lifted or not, followed by its
motive when it is lifted. -/

theorem Lifting.Typed.liftedVar {Δ' Δ : Scope} {ctx' : Context k Δ'} {ρ : Lifting k Δ' Δ}
    {ctx : Context k Δ} {A : Term k Δ} (s : Quality) (l : Lifting.Result k)
    (h : Lifting.Typed sig s ctx' ρ ctx) (hA : WfType sig ctx A) :
    (b : Bool) → (b = true → WfType sig (ctx.var A) (.var₀ .zero)) →
      Lifting.Typed sig s (Context.liftedVar ⟨s, l.level⟩ b ctx' (A.rename ρ.ren))
        (Lifting.cons l b ρ) (ctx.var A)
  | false, _ => h.lift hA
  | true, hx =>
    have hρ := TypedRen.liftedVar s l h.ren hA true hx
    have hw := (h.lift hA).weakenSecondOrder hρ.wfCtx
    { ren := hρ
      block := fun {D b} hD => by
        rw [Lifting.cons_true_ren]
        exact hw.block hD
      var := fun {x y l'} hm =>
        match x, hm with
        | .zero, hm => by
          cases hm
          exact ⟨hx rfl, .zero⟩
        | .succ x, hm => by
          obtain ⟨⟨y₀, l₀⟩, hx₀, he⟩ := Option.map_eq_some_iff.1 hm
          cases he
          exact hw.var (x := .succ x) (y := .succ (.succ y₀))
            (show Option.map _ (Option.map _ (ρ.motive x)) = _ by rw [hx₀]; rfl)
      secondOrder := fun {ps ψ X y l' Θ A'} hm hX =>
        match X, hX, hm with
        | .succ X, hX, hm => by
          obtain ⟨⟨y₀, l₀⟩, hx₀, he⟩ := Option.map_eq_some_iff.1 hm
          cases he
          have hy := hw.secondOrder (X := .succ X) (y := .succ (.succ y₀))
            (show Option.map _ (Option.map _ (ρ.motive X)) = _ by rw [hx₀]; rfl) hX
          rw [Lifting.cons_true_ren]
          exact hy }

theorem Lifting.Typed.liftedSecondOrder {Δ' Δ : Scope} {ps : List Parameter}
    {ψ : ResultOwnership Grade ps.length} {ctx' : Context k Δ'} {ρ : Lifting k Δ' Δ}
    {ctx : Context k Δ} {Θ : Telescope k Δ ps} {A : Term k (Δ.extend ps.length)} (s : Quality)
    (l : Lifting.Result k) (h : Lifting.Typed sig s ctx' ρ ctx) (hA : WfType sig (ctx.append Θ) A) :
    (b : Bool) →
      (b = true →
        WfType sig ((ctx.secondOrder Θ A ψ).append (Θ.rename Ren.weaken)) (Var.eta .zero)) →
        Lifting.Typed sig s
          (Context.liftedSecondOrder ⟨s, l.level⟩ b ctx' (Θ.rename ρ.ren)
            (A.rename (Ren.liftN ps.length ρ.ren)) ψ)
          (Lifting.cons l b ρ) (ctx.secondOrder Θ A ψ)
  | false, _ => h.liftSecondOrder hA
  | true, hx =>
    have hρ := TypedRen.liftedSecondOrder s l h.ren hA true hx
    have hw := (h.liftSecondOrder (ψ := ψ) hA).weakenSecondOrder hρ.wfCtx
    { ren := hρ
      block := fun {D b} hD => by
        rw [Lifting.cons_true_ren]
        exact hw.block hD
      var := fun {x y l'} hm =>
        match x, hm with
        | .succ x, hm => by
          obtain ⟨⟨y₀, l₀⟩, hx₀, he⟩ := Option.map_eq_some_iff.1 hm
          cases he
          exact hw.var (x := .succ x) (y := .succ (.succ y₀))
            (show Option.map _ (Option.map _ (ρ.motive x)) = _ by rw [hx₀]; rfl)
      secondOrder := fun {ps' ψ' X y l' Θ' A'} hm hX =>
        match X, hX, hm with
        | .zero, .zero, hm => by
          cases hm
          refine ⟨hx rfl, ?_⟩
          have hy := Context.SecondOrderIn.zero (ctx := ctx'.secondOrder (Θ.rename ρ.ren)
              (A.rename (Ren.liftN ps.length ρ.ren)) ψ)
            (Θ := ((Θ.rename ρ.ren).rename Ren.weaken).snoc (p := Lifting.termParam)
              .unrestrictedUnrestricted (Var.eta .zero))
            (A := .sort ⟨s, l.level⟩) (ψ := Lifting.resultOwnership .unrestrictedUnrestricted _)
          rw [Telescope.rename_snoc, Var.eta_rename (e := .secondOrder ps ψ),
            Telescope.rename_rename_of (α₁ := Ren.weaken) (α₂ := Ren.weaken)
              (α₃ := fun x => Ren.weaken (Ren.weaken x)) (fun _ => rfl),
            Telescope.rename_rename_of (α₁ := fun x => Ren.weaken (Ren.weaken x)) (α₂ := ρ.ren)
              (α₃ := (Lifting.cons (e := .secondOrder ps ψ) l true ρ).ren ∘ Ren.weaken)
              (fun _ => rfl)] at hy
          rw [Telescope.rename_rename_of
            (α₁ := (Lifting.cons (e := .secondOrder ps ψ) l true ρ).ren) (α₂ := Ren.weaken)
            (α₃ := (Lifting.cons (e := .secondOrder ps ψ) l true ρ).ren ∘ Ren.weaken)
            (fun _ => rfl)]
          exact hy
        | .succ X, hX, hm => by
          obtain ⟨⟨y₀, l₀⟩, hx₀, he⟩ := Option.map_eq_some_iff.1 hm
          cases he
          have hy := hw.secondOrder (X := .succ X) (y := .succ (.succ y₀))
            (show Option.map _ (Option.map _ (ρ.motive X)) = _ by rw [hx₀]; rfl) hX
          rw [Lifting.cons_true_ren]
          exact hy }

/-! ## Typed Lifting of the Parameters

The lifting of the parameters in the parameters lifted is typed when the parameters are well formed
and each parameter lifted is a type. -/

theorem Context.lifted_typed (S : List Nat) (s : Quality) (mv : Nat → Lifting.Result k) :
    {Δ : Scope} → {ctx : Context k Δ} → WfCtx sig ctx → ctx.LiftsTypes sig S →
      Lifting.Typed sig s (ctx.lifted S s mv) (Lifting.base S mv Δ) ctx
  | _, .empty, h, _ =>
    ⟨⟨h, fun hx => (nomatch hx), fun hX => (nomatch hX)⟩, fun {x} => (nomatch x),
      fun hD => (nomatch hD), fun {_ _ X} => (nomatch X)⟩
  | _, .var _ _, .var hA, hS =>
    Lifting.Typed.liftedVar s _
      (Context.lifted_typed S s mv (contextPresuppositions.wfType hA) hS.1) hA _
      fun hb => hS.2 (of_decide_eq_true hb)
  | _, .secondOrder _ _ _ _, .secondOrder hA, hS =>
    Lifting.Typed.liftedSecondOrder s _
      (Context.lifted_typed S s mv (WfCtx.of_append (contextPresuppositions.wfType hA)) hS.1)
      hA _ fun hb => hS.2 (of_decide_eq_true hb)

/-! ## Parameters That Vary

The parameters that vary of a context, followed by a variable `y`, extend its uniform parameters:
the variables that vary and `y` lift the typed lifting of the uniform parameters, and skipping `y`
is a typed renaming of the context. -/

/-- The uniform parameters of a context are well formed when the context extended by its parameters
that vary and a variable is. -/
theorem WfCtx.of_snocVarying : {Δ : Scope} → {n : Nat} → {ctx : Context k Δ} →
    {Θ : Telescope k Δ (List.replicate n ⟨.zero, .zero⟩)} → {A : Term k (Δ.extend n)} →
      WfCtx sig (ctx.snocVarying Θ A) → WfCtx sig ctx
  | _, 0, _, .nil, _, h => by
    cases h with
    | var hA => exact contextPresuppositions.wfType hA
  | Δ, n + 1, ctx, .cons _ _ A₀ Θ, A, h => by
    have h' := WfCtx.of_snocVarying (Δ := .var :: Δ) (n := n) (ctx := ctx.var A₀) (Θ := Θ)
      (A := A) h
    cases h' with
    | var hA => exact contextPresuppositions.wfType hA

/-- Skipping the variable `y`, which follows the parameters that vary of a context, is a typed
renaming of the context. -/
theorem TypedRen.weakenTop_split : {Δ : Scope} → (n : Nat) → {ctx : Context k (Δ.extend n)} →
    {A : Term k (Δ.extend n)} → WfType sig ctx A →
      TypedRen sig ((ctx.split n).1.snocVarying (ctx.split n).2 A) (Ren.weakenTop n) ctx
  | _, 0, _, _, hA => TypedRen.weaken (.var hA)
  | Δ, n + 1, ctx, _, hA => by
    have ih := TypedRen.weakenTop_split (Δ := .var :: Δ) n hA
    simp only [Context.split]
    generalize Context.split (Δ := .var :: Δ) n ctx = q at ih ⊢
    obtain ⟨c, Θ⟩ := q
    cases c with
    | var c B => exact ih

/-- The variable `y`, which follows the parameters that vary of a context, is of its type, skipping
`y`. -/
theorem HasType.var_top : {Δ : Scope} → {n : Nat} → {ctx : Context k Δ} →
    {Θ : Telescope k Δ (List.replicate n ⟨.zero, .zero⟩)} → {A : Term k (Δ.extend n)} →
      WfCtx sig (ctx.snocVarying Θ A) →
        HasType sig (ctx.snocVarying Θ A) (.var₀ (Var.top n)) (A.rename (Ren.weakenTop n))
  | _, 0, _, .nil, _, h => .var h .zero
  | Δ, n + 1, ctx, .cons _ _ A₀ Θ, A, h =>
    HasType.var_top (Δ := .var :: Δ) (n := n) (ctx := ctx.var A₀) (Θ := Θ) (A := A) h

/-- A typed lifting stays typed under the parameters that vary and a variable `y`, none of them
lifted. -/
theorem Lifting.Typed.snocVarying {s : Quality} {Γ' Γ : Scope} {ctx' : Context k Γ'}
    {ρ : Lifting k Γ' Γ} : {n : Nat} → {ctx : Context k Γ} →
      {Θ : Telescope k Γ (List.replicate n ⟨.zero, .zero⟩)} → {A : Term k (Γ.extend n)} →
      Lifting.Typed sig s ctx' ρ ctx → WfCtx sig (ctx.snocVarying Θ A) →
        Lifting.Typed sig s (ctx'.snocVarying (Θ.rename ρ.ren) (A.rename (Ren.liftN n ρ.ren)))
          (ρ.liftN (n + 1)) (ctx.snocVarying Θ A)
  | 0, _, .nil, _, hρ, h => by
    cases h with
    | var hA => exact hρ.lift hA
  | n + 1, ctx, .cons _ _ A₀ Θ, A, hρ, h => by
    have h₀ := WfCtx.of_snocVarying (n := n) (ctx := ctx.var A₀) (Θ := Θ) (A := A) h
    cases h₀ with
    | var hA₀ => exact Lifting.Typed.snocVarying (n := n) (hρ.lift hA₀) h

/-! ## Parameters of a Lifting

The parameters of the lifting of a codata type, the uniform parameters lifted followed by the
parameters that vary and the term `y` of the type at them, are well formed, and the lifting of the
parameters is typed in them. -/

theorem TypeDeclaration.liftedInstance_wfType {decl : TypeDeclaration} {F : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hsig : WfSig sig)
    (hT : sig.HasCodataType F decl T) (n : Nat) {ι : Instance decl.sorts decl.grades}
    (hadm : decl.constraint ι) :
    WfType sig ((decl.params ι).substLevels (Level.lifted n))
      (decl.liftedInstance F n ι (.identity decl.scope)) := by
  have hP := stableUnderLevels.wfCtx (Level.lifted n) (hsig.wfCtx_params hT.1 hadm)
  have hI : decl.AsMany (List.ofFn ι.sorts) (List.ofFn (Level.lifted (k := decl.levels) n))
      (List.ofFn ι.grades) :=
    ⟨⟨List.length_ofFn, List.length_ofFn⟩, List.length_ofFn⟩
  have has : HasInstanceArgs sig ((decl.params ι).substLevels (Level.lifted n))
      (.identity decl.scope) hI.params := by
    simp only [TypeDeclaration.AsMany.params, TypeDeclaration.AsMany.inst,
      TypeDeclaration.AsMany.levelSubst, List.getFin_ofFn, Instance.AsMany.inst_ofFn]
    exact HasInstanceArgs.identity hP
  have hadm' : decl.constraint hI.inst := by
    rw [TypeDeclaration.AsMany.inst, Instance.AsMany.inst_ofFn]
    exact hadm
  exact .ofSort (.inst ⟨hT.1, .inr ⟨T, hT.2.1, hT.2.2⟩⟩ hI hadm' has)

theorem TypeDeclaration.lifting_typed {decl : TypeDeclaration} {F : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} (hsig : WfSig sig)
    (hT : sig.HasCodataType F decl T) (S : List Nat) {ns : List Name}
    (body : decl.LiftingBody S ns)
    (I : Instance (decl.sorts + 1) (decl.liftingGrades S)) (hadm : decl.constraint I.lifted)
    (hS : (decl.params I.lifted).LiftsTypes sig S) :
    Lifting.Typed sig (I.sorts (Fin.last decl.sorts)) ((decl.lifting F S ns body).params I)
      (decl.liftingScope F S I).withoutBlocks
      ((((decl.params I.lifted).substLevels
        (Level.lifted S.length)).split decl.varying).1.snocVarying
        (((decl.params I.lifted).substLevels (Level.lifted S.length)).split decl.varying).2
        (decl.liftedInstance F S.length I.lifted (.identity decl.scope))) := by
  have hw := (TypedRen.weakenTop_split decl.varying
    (decl.liftedInstance_wfType hsig hT S.length hadm)).wfCtx
  have h := (Context.lifted_typed S (I.sorts (Fin.last decl.sorts)) (decl.liftingMotive S I)
    (WfCtx.of_snocVarying hw) ((hS.substLevels _).split decl.varying)).snocVarying hw
  have h' : Lifting.Typed sig (I.sorts (Fin.last decl.sorts)) (decl.liftingParams F S I)
      ((decl.liftingUniform S I).liftN (decl.varying + 1))
      ((((decl.params I.lifted).substLevels
        (Level.lifted S.length)).split decl.varying).1.snocVarying
        (((decl.params I.lifted).substLevels (Level.lifted S.length)).split decl.varying).2
        (decl.liftedInstance F S.length I.lifted (.identity decl.scope))) := by
    rw [TypeDeclaration.liftingParams, Lifting.liftN_ren]
    exact h
  exact { h' with block := fun hD => nomatch hD }

end Sic.Core
