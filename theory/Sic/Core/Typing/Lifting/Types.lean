module

public import Sic.Core.Typing.Lifting.Block
public import Sic.Core.Typing.Renaming
import Sic.Core.Lifting.Functionality
import Sic.Core.Lifting.Instantiation
import Sic.Core.Typing.Inversion
import Sic.Core.Typing.Lifting.Context
import Sic.Core.Typing.Prelude
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Substitution

/-!
# Typing of the Types Lifted

This module proves that a type lifted of annex 13 of RFC 36 is a type of the sort of its level, in
the context of the lifting, when the type that it lifts is typed and the term at which it is lifted
is a term of this type.

The contexts of a lifting are those of a typed lifting, `Lifting.Typed`: the renaming of the lifting
is typed, each variable lifted is a type, at the variables of its telescope, and its motive is
declared over this telescope followed by a term of the variable, in the sort of its level.

The proof is by structural recursion on the relation of the lifting: the inversion of the rule of
the type gives its premises, which the rule of the type lifted takes, renamed, with those that the
recursion gives for the arguments lifted.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat}

/-! ## Telescopes Followed by an Entry

A telescope followed by an entry types the arguments of the telescope followed by a term of the
entry, and extends a context as the telescope and then the entry do. -/

theorem HasArgs.snoc {Γ : Scope} {ctx : Context k Γ} {p : Parameter} {q : Grade} {e : Term k Γ} :
    {ps : List Parameter} → {ts : Args k Γ ps} → {Θ : Telescope k Γ ps} →
      {T : Term k (Γ.extend ps.length)} → HasArgs sig ctx ts Θ →
        HasType sig ctx e (T.instantiate ts) → HasArgs sig ctx (ts.snoc (p := p) e) (Θ.snoc q T)
  | [], .nil, .nil, _, .nil hctx, he => .cons he (.nil hctx)
  | _ :: ps, .cons t _, .cons _ _ _ Θ, T, .cons ht hts, he =>
    .cons ht (Telescope.subst₀_snoc (ps := ps) q (Subst₀.single t) Θ T ▸
      HasArgs.snoc (T := Term.subst₀ (Subst₀.liftN ps.length (Subst₀.single t)) T) hts he)

theorem HasType.append_snoc {Γ : Scope} {p : Parameter} {q : Grade} {κ : Universe k} :
    {ps : List Parameter} → {ctx : Context k Γ} → {Θ : Telescope k Γ ps} →
      {A : Term k (Γ.extend ps.length)} → {B : Term k (.var :: Γ.extend ps.length)} →
        HasType sig ((ctx.append Θ).var A) B (.sort κ) →
          HasType sig (ctx.append (Θ.snoc (p := p) q A)) (Scope.extend_snoc Γ ps p ▸ B) (.sort κ)
  | [], _, .nil, _, _, h => h
  | _ :: _, _, .cons _ _ _ _, _, _, h => HasType.append_snoc (Γ := .var :: Γ) h

/-! ## Typed Liftings

A typed lifting gives each variable lifted a type and a motive over it, and extends under new
variables, lifted or not. -/

/-- `Σ; Γ' ⊢ ρ : Γ`: the lifting `ρ` of the scope `Γ` in the scope `Γ'` is typed, with motives in
the sorts of the quality `s`. -/
structure Lifting.Typed (sig : Signature) (s : Quality) {Γ' Γ : Scope} (ctx' : Context k Γ')
    (ρ : Lifting k Γ' Γ) (ctx : Context k Γ) : Prop where
  /-- The renaming of the lifting is typed. -/
  ren : TypedRen sig ctx' ρ.ren ctx
  /-- A variable lifted is a type, and its motive is declared over a term of it. -/
  var : ∀ {x : Var Γ .var} {y : Var Γ' Scope.Entry.var.motive} {l : Lifting.Result k},
    ρ.motive x = some (y, l) →
      WfType sig ctx (.var₀ x) ∧
        ctx'.SecondOrderIn y
          (Telescope.snoc (p := Lifting.termParam) .unrestrictedUnrestricted .nil
            (.var₀ (ρ.ren x)))
          (.sort ⟨s, l.level⟩)
  /-- The motive of a type of the block lifted is a type over the parameters that vary and a term
  of the instance of this type at them, in the sort of its level. -/
  block : ∀ {D : Name} {b : Lifting.BlockMotive k Γ' Γ}, ρ.block D = some b →
    HasType sig ((ctx'.append (b.telescope.rename ρ.ren)).var
      (b.type.rename (Ren.liftN _ ρ.ren))) b.motive (.sort ⟨s, b.level⟩)
  /-- A second-order variable lifted is a type, at the variables of its telescope, and its motive is
  declared over this telescope followed by a term of the variable at them. -/
  secondOrder : ∀ {ps : List Parameter} {ψ : ResultOwnership Grade ps.length}
    {X : Var Γ (.secondOrder ps ψ)} {y : Var Γ' (Scope.Entry.secondOrder ps ψ).motive}
    {l : Lifting.Result k} {Θ : Telescope k Γ ps} {A : Term k (Γ.extend ps.length)},
    ρ.motive X = some (y, l) → ctx.SecondOrderIn X Θ A →
      WfType sig (ctx.append Θ) (Var.eta X) ∧
        ctx'.SecondOrderIn y
          ((Θ.rename ρ.ren).snoc (p := Lifting.termParam) .unrestrictedUnrestricted
            (Var.eta (ρ.ren X)))
          (.sort ⟨s, l.level⟩)

theorem Lifting.motiveTelescope_weaken {Γ' Γ : Scope} {e : Scope.Entry} {ps : List Parameter}
    {ψ : ResultOwnership Grade ps.length} (α : Ren Γ' Γ) (X : Var Γ (.secondOrder ps ψ))
    (Θ : Telescope k Γ ps) :
    ((Θ.rename α).snoc (p := Lifting.termParam) .unrestrictedUnrestricted
        (Var.eta (α X))).rename (Ren.weaken (e := e)) =
      (Θ.rename fun x => Ren.weaken (e := e) (α x)).snoc .unrestrictedUnrestricted
        (Var.eta (Ren.weaken (e := e) (α X))) := by
  rw [Telescope.rename_snoc, Telescope.rename_rename_of (α₃ := fun x => Ren.weaken (e := e) (α x))
    (fun _ => rfl), Var.eta_rename (e := .secondOrder ps ψ)]

/-- A motive over the parameters that vary of a block and a term of its instance, renamed by a
typed renaming, is a motive over them renamed. -/
theorem Lifting.Typed.block_rename {Γ'' Γ' Γ : Scope} {ctx'' : Context k Γ''}
    {ctx' : Context k Γ'} {n : Nat} {β : Ren Γ'' Γ'} {α : Ren Γ' Γ} {γ : Ren Γ'' Γ}
    {Θ : Telescope k Γ (List.replicate n ⟨.zero, .zero⟩)}
    {T : Term k (Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length)}
    {M : Term k ((Γ'.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length).extend 1)}
    {κ : Universe k} (hβ : TypedRen sig ctx'' β ctx') (hγ : ∀ {a} (x : Var Γ a), β (α x) = γ x)
    (hC : HasType sig ((ctx'.append (Θ.rename α)).var (T.rename (Ren.liftN _ α))) M (.sort κ)) :
    HasType sig ((ctx''.append (Θ.rename γ)).var (T.rename (Ren.liftN _ γ)))
      (M.rename (Ren.liftN 1 (Ren.liftN _ β))) (.sort κ) := by
  have hT := match contextPresuppositions.hasType hC with | .var hT => hT
  have hβN := hβ.liftN (contextPresuppositions.wfType hT)
  have := stableUnderRenaming.hasType hC (hβN.lift (stableUnderRenaming.wfType hT hβN))
  rw [Telescope.rename_rename_of hγ, Term.rename_rename_of (Ren.liftN_comp_of _ hγ)] at this
  exact this

theorem Lifting.Typed.weaken {s : Quality} {Γ' Γ : Scope} {ctx' : Context k Γ'}
    {ρ : Lifting k Γ' Γ} {ctx : Context k Γ} {B : Term k Γ'} (h : Lifting.Typed sig s ctx' ρ ctx)
    (hB : WfCtx sig (ctx'.var B)) : Lifting.Typed sig s (ctx'.var B) ρ.weaken ctx where
  ren := (TypedRen.weaken hB).comp h.ren
  var := fun {x y l} hx => by
    obtain ⟨⟨y₀, l₀⟩, hx₀, he⟩ := Option.map_eq_some_iff.1 hx
    cases he
    exact ⟨(h.var hx₀).1, .succVar (h.var hx₀).2⟩
  block := fun {D b} hD => by
    obtain ⟨b₀, hD₀, rfl⟩ := Option.map_eq_some_iff.1 hD
    exact Lifting.Typed.block_rename (TypedRen.weaken hB) (fun _ => rfl) (h.block hD₀)
  secondOrder := fun {ps ψ X y l Θ A} hx hX => by
    obtain ⟨⟨y₀, l₀⟩, hx₀, he⟩ := Option.map_eq_some_iff.1 hx
    cases he
    refine ⟨(h.secondOrder hx₀ hX).1, ?_⟩
    have hy := Context.SecondOrderIn.succVar (B := B) (h.secondOrder hx₀ hX).2
    rw [Lifting.motiveTelescope_weaken] at hy
    exact hy

theorem Lifting.Typed.weakenSecondOrder {s : Quality} {Γ' Γ : Scope} {ps : List Parameter}
    {ψ : ResultOwnership Grade ps.length} {ctx' : Context k Γ'} {ρ : Lifting k Γ' Γ}
    {ctx : Context k Γ} {Θ : Telescope k Γ' ps} {B : Term k (Γ'.extend ps.length)}
    (h : Lifting.Typed sig s ctx' ρ ctx) (hB : WfCtx sig (ctx'.secondOrder Θ B ψ)) :
    Lifting.Typed sig s (ctx'.secondOrder Θ B ψ) ρ.weaken ctx where
  ren := (TypedRen.weakenSecondOrder hB).comp h.ren
  var := fun {x y l} hx => by
    obtain ⟨⟨y₀, l₀⟩, hx₀, he⟩ := Option.map_eq_some_iff.1 hx
    cases he
    exact ⟨(h.var hx₀).1, .succSecondOrder (h.var hx₀).2⟩
  block := fun {D b} hD => by
    obtain ⟨b₀, hD₀, rfl⟩ := Option.map_eq_some_iff.1 hD
    exact Lifting.Typed.block_rename (TypedRen.weakenSecondOrder hB) (fun _ => rfl) (h.block hD₀)
  secondOrder := fun {ps' ψ' X y l Θ' A} hx hX => by
    obtain ⟨⟨y₀, l₀⟩, hx₀, he⟩ := Option.map_eq_some_iff.1 hx
    cases he
    refine ⟨(h.secondOrder hx₀ hX).1, ?_⟩
    have hy := Context.SecondOrderIn.succSecondOrder (Θ' := Θ) (B := B) (ψ' := ψ)
      (h.secondOrder hx₀ hX).2
    rw [Lifting.motiveTelescope_weaken] at hy
    exact hy

/-- The motive of a type of a block under a new entry of both scopes is that of the block in the
scope extended. -/
theorem Lifting.Typed.block_lift {s : Quality} {Γ' Γ : Scope} {e : Scope.Entry}
    {ctx' : Context k (e :: Γ')} {ρ : Lifting k Γ' Γ} {b : Lifting.BlockMotive k Γ' Γ}
    (hC : HasType sig ((ctx'.append (b.telescope.rename (ρ.weaken (e := e)).ren)).var
      (b.type.rename (Ren.liftN _ (ρ.weaken (e := e)).ren))) (b.weaken (e := e)).motive
      (.sort ⟨s, b.level⟩)) :
    HasType sig ((ctx'.append ((b.lift (e := e)).telescope.rename (ρ.lift (e := e)).ren)).var
      ((b.lift (e := e)).type.rename (Ren.liftN _ (ρ.lift (e := e)).ren))) (b.lift (e := e)).motive
      (.sort ⟨s, b.level⟩) := by
  show HasType sig ((ctx'.append ((b.telescope.rename Ren.weaken).rename (Ren.lift ρ.ren))).var
    ((b.type.rename (Ren.liftN _ Ren.weaken)).rename (Ren.liftN _ (Ren.lift ρ.ren)))) _ _
  rw [Telescope.rename_rename_of (α₁ := Ren.lift ρ.ren) (α₂ := Ren.weaken)
      (α₃ := (ρ.weaken (e := e)).ren) (fun _ => rfl),
    Term.rename_rename_of (Ren.liftN_comp_of _ (α₁ := Ren.lift ρ.ren) (α₂ := Ren.weaken)
      (α₃ := (ρ.weaken (e := e)).ren) (fun _ => rfl))]
  exact hC

theorem Lifting.Typed.lift {s : Quality} {Γ' Γ : Scope} {ctx' : Context k Γ'}
    {ρ : Lifting k Γ' Γ} {ctx : Context k Γ} {A : Term k Γ} (h : Lifting.Typed sig s ctx' ρ ctx)
    (hA : WfType sig ctx A) :
    Lifting.Typed sig s (ctx'.var (A.rename ρ.ren)) ρ.lift (ctx.var A) :=
  have hρ := h.ren.lift (stableUnderRenaming.wfType hA h.ren)
  have hw := h.weaken hρ.wfCtx
  { ren := hρ
    var := fun {x y l} hx =>
      match x, hx with
      | .succ x, hx =>
        ⟨stableUnderRenaming.wfType (hw.var hx).1 (TypedRen.weaken (.var hA)), (hw.var hx).2⟩
    block := fun {D b} hD => by
      obtain ⟨b₀, hD₀, rfl⟩ := Option.map_eq_some_iff.1 hD
      have hC := hw.block (b := b₀.weaken) (show Option.map _ (ρ.block D) = _ by rw [hD₀]; rfl)
      exact Lifting.Typed.block_lift hC
    secondOrder := fun {ps ψ X y l Θ A} hx hX =>
      match X, hX, hx with
      | .succ X, .succVar (Θ := Θ) hX, hx => by
        obtain ⟨hw₁, hw₂⟩ := hw.secondOrder hx hX
        refine ⟨?_, ?_⟩
        · have := stableUnderRenaming.wfType hw₁
            ((TypedRen.weaken (.var hA)).liftN (contextPresuppositions.wfType hw₁))
          rw [Var.eta_rename (e := .secondOrder ps ψ)] at this
          exact this
        · have e : (Θ.rename (Ren.weaken (e := .var))).rename ρ.lift.ren = Θ.rename ρ.weaken.ren :=
            Telescope.rename_rename_of (fun _ => rfl) Θ
          rw [e]
          exact hw₂ }

theorem Lifting.Typed.liftSecondOrder {s : Quality} {Γ' Γ : Scope} {ps : List Parameter}
    {ψ : ResultOwnership Grade ps.length} {ctx' : Context k Γ'} {ρ : Lifting k Γ' Γ}
    {ctx : Context k Γ} {Θ : Telescope k Γ ps} {A : Term k (Γ.extend ps.length)}
    (h : Lifting.Typed sig s ctx' ρ ctx) (hA : WfType sig (ctx.append Θ) A) :
    Lifting.Typed sig s
      (ctx'.secondOrder (Θ.rename ρ.ren) (A.rename (Ren.liftN ps.length ρ.ren)) ψ) ρ.lift
      (ctx.secondOrder Θ A ψ) :=
  have hρ := h.ren.liftSecondOrder (ψ := ψ)
    (stableUnderRenaming.wfType hA (h.ren.liftN (contextPresuppositions.wfType hA)))
  have hw := h.weakenSecondOrder hρ.wfCtx
  have hα := TypedRen.weakenSecondOrder (ψ := ψ) (.secondOrder hA)
  { ren := hρ
    var := fun {x y l} hx =>
      match x, hx with
      | .succ x, hx => ⟨stableUnderRenaming.wfType (hw.var hx).1 hα, (hw.var hx).2⟩
    block := fun {D b} hD => by
      obtain ⟨b₀, hD₀, rfl⟩ := Option.map_eq_some_iff.1 hD
      have hC := hw.block (b := b₀.weaken) (show Option.map _ (ρ.block D) = _ by rw [hD₀]; rfl)
      exact Lifting.Typed.block_lift hC
    secondOrder := fun {ps' ψ' X y l Θ' A'} hx hX =>
      match X, hX, hx with
      | .succ X, .succSecondOrder (Θ := Θ₀) hX, hx => by
        obtain ⟨hw₁, hw₂⟩ := hw.secondOrder hx hX
        refine ⟨?_, ?_⟩
        · have := stableUnderRenaming.wfType hw₁
            (hα.liftN (contextPresuppositions.wfType hw₁))
          rw [Var.eta_rename (e := .secondOrder ps' ψ')] at this
          exact this
        · have e : (Θ₀.rename (Ren.weaken (e := .secondOrder ps ψ))).rename ρ.lift.ren =
              Θ₀.rename ρ.weaken.ren :=
            Telescope.rename_rename_of (fun _ => rfl) Θ₀
          rw [e]
          exact hw₂ }

theorem Lifting.Typed.liftN {s : Quality} {Γ' Γ : Scope} : {ps : List Parameter} →
    {ctx' : Context k Γ'} → {ρ : Lifting k Γ' Γ} → {ctx : Context k Γ} → {Θ : Telescope k Γ ps} →
      Lifting.Typed sig s ctx' ρ ctx → WfCtx sig (ctx.append Θ) →
        Lifting.Typed sig s (ctx'.append (Θ.rename ρ.ren)) (ρ.liftN ps.length) (ctx.append Θ)
  | [], _, _, _, .nil, h, _ => h
  | _ :: ps, _, _, _, .cons _ _ _ _, h, hΘ =>
    match WfCtx.of_append (Γ := .var :: Γ) hΘ with
    | .var hA => Lifting.Typed.liftN (Γ' := .var :: Γ') (Γ := .var :: Γ) (ps := ps) (h.lift hA) hΘ

/-! ## Types That Are Lifted

A type that is lifted, and typed, is a type. -/

/-- An instance that is typed is a type. -/
theorem HasType.wfType_inst {Γ Δ : Scope} {ctx : Context k Γ} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {T : Term k Γ}
    (hA : HasType sig ctx (.inst D qs ls ps as) T) : WfType sig ctx (.inst D qs ls ps as) := by
  obtain ⟨decl, hΔ, hI, hD, hadm, has⟩ := hA.inst_inv
  subst hΔ
  exact .ofSort (.inst hD hI hadm has)

/-- The variables lifted are those of a typed lifting, in any context. -/
theorem Term.Lifts.wfType {s : Quality} {v : Lifting.Variables} {Γ'' Γ' Γ : Scope}
    {ctx' : Context k Γ'} {ρ' : Lifting k Γ' Γ} {ρ : Lifting k Γ'' Γ} {ctx : Context k Γ}
    {n : Nest Name} {e A' : Term k Γ''} {A T : Term k Γ} {m : Lifting.Result k}
    (hρ : Lifting.Typed sig s ctx' ρ' ctx)
    (hm : ∀ {a} (x : Var Γ a), (ρ.motive x).isSome → (ρ'.motive x).isSome) :
    Term.Lifts sig v ρ n e A A' m → HasType sig ctx A T → WfType sig ctx A
  | .var (a := .var) (x := x) (ts := .nil) hx _, _ => by
    obtain ⟨⟨y, l⟩, hx'⟩ := Option.isSome_iff_exists.1 (hm x (hx ▸ rfl))
    exact (hρ.var hx').1
  | .var (a := .secondOrder _ _) (x := X) (ts := ts) hx _, hA => by
    obtain ⟨⟨y, l⟩, hx'⟩ := Option.isSome_iff_exists.1 (hm X (hx ▸ rfl))
    obtain ⟨Θ, A₀, hX, hts⟩ := hA.secondOrder_inv
    rw [← Var.eta_instantiate X ts]
    exact (hρ.secondOrder hx' hX).1.instantiate hts
  | .block _, hA => HasType.wfType_inst hA
  | .inst hd hD .., hA => by
    obtain ⟨hI, hD, hadm, has⟩ := hA.inst_inv_of_mem hd hD
    exact .ofSort (.inst hD hI hadm has)

/-! ## Arguments That Are Lifted

The arguments of an instance lifted, followed by the argument of a variable, lifted or not, are
arguments of the parameters lifted. -/

theorem HasInstanceArgs.liftedVar_false {s : Quality} {Γ' Γ Δ₁ Δ : Scope} {ctx' : Context k Γ'}
    {ρ : Lifting k Γ' Γ} {ctx : Context k Γ} {as : InstanceArgs k Γ Δ}
    {as' : InstanceArgs k Γ' Δ₁} {params' : Context k Δ₁} {ρ₀ : Lifting k Δ₁ Δ} {A : Term k Δ}
    {B : Term k Γ} (κ : Universe k) (m : Lifting.Result k) (hρ : Lifting.Typed sig s ctx' ρ ctx)
    (has' : HasInstanceArgs sig ctx' as' params')
    (hc : ∀ {a} (x : Var Δ a),
      as'.toSubst (ρ₀.ren x) = (as.toSubst x).rename (Ren.liftN a.params.length ρ.ren))
    (hB : HasType sig ctx B (A.subst as.toSubst)) (b : Bool) (hb : b = false) :
    ∃ hΔ : .var :: Δ₁ = Scope.liftedCons b .var Δ₁,
      HasInstanceArgs sig ctx' (hΔ ▸ InstanceArgs.snoc (e := .var) as' (B.rename ρ.ren))
          (Context.liftedVar κ b params' (A.rename ρ₀.ren)) ∧
        ∀ {a} (x : Var (.var :: Δ) a),
          (hΔ ▸ InstanceArgs.snoc (e := .var) as' (B.rename ρ.ren)).toSubst
              ((Lifting.cons m b ρ₀).ren x) =
            ((InstanceArgs.snoc (e := .var) as B).toSubst x).rename
              (Ren.liftN a.params.length ρ.ren) := by
  subst hb
  refine ⟨rfl, .var has' ?_, fun x => ?_⟩
  · rw [Term.subst_rename_comm_of hc A]
    exact stableUnderRenaming.hasType hB hρ.ren
  · cases x with
    | zero => rfl
    | succ x => exact hc x

theorem HasInstanceArgs.liftedSecondOrder_false {s : Quality} {Γ' Γ Δ₁ Δ : Scope}
    {ps : List Parameter} {ψ : ResultOwnership Grade ps.length} {ctx' : Context k Γ'}
    {ρ : Lifting k Γ' Γ} {ctx : Context k Γ} {as : InstanceArgs k Γ Δ}
    {as' : InstanceArgs k Γ' Δ₁} {params' : Context k Δ₁} {ρ₀ : Lifting k Δ₁ Δ}
    {Θ : Telescope k Δ ps} {A : Term k (Δ.extend ps.length)} {B : Term k (Γ.extend ps.length)}
    (κ : Universe k) (m : Lifting.Result k) (hρ : Lifting.Typed sig s ctx' ρ ctx)
    (has' : HasInstanceArgs sig ctx' as' params')
    (hc : ∀ {a} (x : Var Δ a),
      as'.toSubst (ρ₀.ren x) = (as.toSubst x).rename (Ren.liftN a.params.length ρ.ren))
    (hB : HasType sig (ctx.append (Θ.subst as.toSubst)) B (A.subst (Subst.liftN _ as.toSubst)))
    (b : Bool) (hb : b = false) :
    ∃ hΔ : .secondOrder ps ψ :: Δ₁ = Scope.liftedCons b (.secondOrder ps ψ) Δ₁,
      HasInstanceArgs sig ctx'
          (hΔ ▸ InstanceArgs.snoc (e := .secondOrder ps ψ) as'
            (B.rename (Ren.liftN ps.length ρ.ren)))
          (Context.liftedSecondOrder κ b params' (Θ.rename ρ₀.ren)
            (A.rename (Ren.liftN ps.length ρ₀.ren)) ψ) ∧
        ∀ {a} (x : Var (.secondOrder ps ψ :: Δ) a),
          (hΔ ▸ InstanceArgs.snoc (e := .secondOrder ps ψ) as'
              (B.rename (Ren.liftN ps.length ρ.ren))).toSubst ((Lifting.cons m b ρ₀).ren x) =
            ((InstanceArgs.snoc (e := .secondOrder ps ψ) as B).toSubst x).rename
              (Ren.liftN a.params.length ρ.ren) := by
  subst hb
  refine ⟨rfl, .secondOrder has' ?_, fun x => ?_⟩
  · rw [Telescope.subst_rename_comm_of hc Θ,
      Term.subst_rename_comm_of (Subst.liftN_rename_comm_of _ hc) A]
    exact stableUnderRenaming.hasType hB (hρ.ren.liftN (contextPresuppositions.hasType hB))
  · cases x with
    | zero => rfl
    | succ x => exact hc x

theorem HasInstanceArgs.liftedVar_true {s : Quality} {Γ' Γ Δ₁ Δ : Scope} {ctx' : Context k Γ'}
    {ρ : Lifting k Γ' Γ} {ctx : Context k Γ} {as : InstanceArgs k Γ Δ}
    {as' : InstanceArgs k Γ' Δ₁} {params' : Context k Δ₁} {ρ₀ : Lifting k Δ₁ Δ} {A : Term k Δ}
    {B : Term k Γ} {B' : Term k (Γ'.extend (Scope.Entry.var.motive).params.length)}
    (m : Lifting.Result k) (hρ : Lifting.Typed sig s ctx' ρ ctx)
    (has' : HasInstanceArgs sig ctx' as' params')
    (hc : ∀ {a} (x : Var Δ a),
      as'.toSubst (ρ₀.ren x) = (as.toSubst x).rename (Ren.liftN a.params.length ρ.ren))
    (hB : HasType sig ctx B (A.subst as.toSubst))
    (hB' : HasType sig (ctx'.var (B.rename ρ.ren)) B' (.sort ⟨s, m.level⟩)) (b : Bool)
    (hb : b = true) :
    ∃ hΔ : Scope.Entry.var.motive :: .var :: Δ₁ = Scope.liftedCons b .var Δ₁,
      HasInstanceArgs sig ctx'
          (hΔ ▸ InstanceArgs.snoc (e := Scope.Entry.var.motive)
            (InstanceArgs.snoc (e := .var) as' (B.rename ρ.ren)) B')
          (Context.liftedVar ⟨s, m.level⟩ b params' (A.rename ρ₀.ren)) ∧
        ∀ {a} (x : Var (.var :: Δ) a),
          (hΔ ▸ InstanceArgs.snoc (e := Scope.Entry.var.motive)
              (InstanceArgs.snoc (e := .var) as' (B.rename ρ.ren)) B').toSubst
              ((Lifting.cons m b ρ₀).ren x) =
            ((InstanceArgs.snoc (e := .var) as B).toSubst x).rename
              (Ren.liftN a.params.length ρ.ren) := by
  subst hb
  have hB₁ : HasType sig ctx' (B.rename ρ.ren) ((A.rename ρ₀.ren).subst as'.toSubst) := by
    rw [Term.subst_rename_comm_of hc A]
    exact stableUnderRenaming.hasType hB hρ.ren
  refine ⟨rfl, .secondOrder (.var has' hB₁) hB', fun x => ?_⟩
  cases x with
  | zero => rfl
  | succ x => exact hc x

theorem HasInstanceArgs.liftedSecondOrder_true {s : Quality} {Γ' Γ Δ₁ Δ : Scope}
    {ps : List Parameter} {ψ : ResultOwnership Grade ps.length} {ctx' : Context k Γ'}
    {ρ : Lifting k Γ' Γ} {ctx : Context k Γ} {as : InstanceArgs k Γ Δ}
    {as' : InstanceArgs k Γ' Δ₁} {params' : Context k Δ₁} {ρ₀ : Lifting k Δ₁ Δ}
    {Θ : Telescope k Δ ps} {A : Term k (Δ.extend ps.length)} {B : Term k (Γ.extend ps.length)}
    {B' : Term k (Γ'.extend ((Scope.Entry.secondOrder ps ψ).motive).params.length)}
    (m : Lifting.Result k) (hρ : Lifting.Typed sig s ctx' ρ ctx)
    (has' : HasInstanceArgs sig ctx' as' params')
    (hc : ∀ {a} (x : Var Δ a),
      as'.toSubst (ρ₀.ren x) = (as.toSubst x).rename (Ren.liftN a.params.length ρ.ren))
    (hB : HasType sig (ctx.append (Θ.subst as.toSubst)) B (A.subst (Subst.liftN _ as.toSubst)))
    (hB' : HasType sig
      (ctx'.append ((((Θ.subst as.toSubst).rename ρ.ren).snoc (p := Lifting.termParam)
        .unrestrictedUnrestricted (B.rename (Ren.liftN ps.length ρ.ren)))))
      B' (.sort ⟨s, m.level⟩)) (b : Bool) (hb : b = true) :
    ∃ hΔ : (Scope.Entry.secondOrder ps ψ).motive :: .secondOrder ps ψ :: Δ₁ =
        Scope.liftedCons b (.secondOrder ps ψ) Δ₁,
      HasInstanceArgs sig ctx'
          (hΔ ▸ InstanceArgs.snoc (e := (Scope.Entry.secondOrder ps ψ).motive)
            (InstanceArgs.snoc (e := .secondOrder ps ψ) as'
              (B.rename (Ren.liftN ps.length ρ.ren))) B')
          (Context.liftedSecondOrder ⟨s, m.level⟩ b params' (Θ.rename ρ₀.ren)
            (A.rename (Ren.liftN ps.length ρ₀.ren)) ψ) ∧
        ∀ {a} (x : Var (.secondOrder ps ψ :: Δ) a),
          (hΔ ▸ InstanceArgs.snoc (e := (Scope.Entry.secondOrder ps ψ).motive)
              (InstanceArgs.snoc (e := .secondOrder ps ψ) as'
                (B.rename (Ren.liftN ps.length ρ.ren))) B').toSubst
              ((Lifting.cons m b ρ₀).ren x) =
            ((InstanceArgs.snoc (e := .secondOrder ps ψ) as B).toSubst x).rename
              (Ren.liftN a.params.length ρ.ren) := by
  subst hb
  have hB₁ : HasType sig (ctx'.append ((Θ.rename ρ₀.ren).subst as'.toSubst))
      (B.rename (Ren.liftN ps.length ρ.ren))
      ((A.rename (Ren.liftN ps.length ρ₀.ren)).subst (Subst.liftN _ as'.toSubst)) := by
    rw [Telescope.subst_rename_comm_of hc Θ,
      Term.subst_rename_comm_of (Subst.liftN_rename_comm_of _ hc) A]
    exact stableUnderRenaming.hasType hB (hρ.ren.liftN (contextPresuppositions.hasType hB))
  refine ⟨rfl, .secondOrder (.secondOrder has' hB₁) ?_, fun x => ?_⟩
  · rw [Telescope.subst_snoc,
      Telescope.subst_rename_of (α := Ren.weaken) (θ' := as'.toSubst) (fun _ => rfl),
      Telescope.subst_rename_comm_of hc Θ]
    have he : (Var.eta (k := k) (.zero : Var (.secondOrder ps ψ :: Δ₁) (.secondOrder ps ψ))).subst
        (Subst.liftN ps.length (InstanceArgs.snoc (e := .secondOrder ps ψ) as'
          (B.rename (Ren.liftN ps.length ρ.ren))).toSubst) =
        B.rename (Ren.liftN ps.length ρ.ren) :=
      Var.eta_subst (e := .secondOrder ps ψ)
        (InstanceArgs.snoc (e := .secondOrder ps ψ) as'
          (B.rename (Ren.liftN ps.length ρ.ren))).toSubst .zero
    rw [he]
    exact hB'
  · cases x with
    | zero => rfl
    | succ x => exact hc x

/-! ## Arguments That Vary

The parameters of a lifting end with the parameters that vary of the type that it lifts, followed by
the term `y`: the uniform arguments of an instance are of its uniform parameters, and the arguments
that vary, renamed, followed by a term of the instance, are of the parameters of the lifting that
vary. -/

/-- The uniform arguments of an instance are of the uniform parameters. -/
theorem HasInstanceArgs.uniform {Γ : Scope} {ctx : Context k Γ} :
    {Δ : Scope} → (n : Nat) → {params : Context k (Δ.extend n)} →
      {as : InstanceArgs k Γ (Δ.extend n)} → HasInstanceArgs sig ctx as params →
        HasInstanceArgs sig ctx (as.uniform n) (params.split n).1
  | _, 0, _, _, h => h
  | Δ, n + 1, params, as, h => by
    have ih := HasInstanceArgs.uniform (Δ := .var :: Δ) n h
    unfold InstanceArgs.uniform at ih ⊢
    simp only [InstanceArgs.split, Context.split]
    generalize InstanceArgs.split (Δ := .var :: Δ) n as = p at ih ⊢
    generalize Context.split (Δ := .var :: Δ) n params = q at ih ⊢
    obtain ⟨as₀, bs⟩ := p
    obtain ⟨c, Θ⟩ := q
    cases as₀ with
    | snoc as₀ b =>
      cases c with
      | var c B =>
        cases ih with
        | var has _ => exact has

theorem Telescope.subst_lift_subst₀_single {Γ Δ : Scope} {ps : List Parameter}
    (as : InstanceArgs k Γ Δ) (b : Term k Γ) (Θ : Telescope k (.var :: Δ) ps) :
    (Θ.subst (Subst.lift as.toSubst)).subst₀ (Subst₀.single b) =
      Θ.subst (InstanceArgs.snoc (e := .var) as b).toSubst := by
  rw [Telescope.subst₀_eq_subst]
  refine Telescope.subst_subst_of (fun x => ?_) Θ
  cases x with
  | zero => exact Var.eta_subst _ .zero
  | succ x =>
    show ((as.toSubst x).rename (Ren.liftN _ Ren.weaken)).subst (Subst.liftN _ _) = as.toSubst x
    refine (Term.subst_rename_of (α := Ren.liftN _ Ren.weaken)
      (θ' := Subst.liftN _ fun y => Var.eta y) (Subst.liftN_rename_of _ fun _ => rfl) _).trans ?_
    exact Term.subst_id_of (Subst.liftN_id_of _ fun _ => rfl) _

/-- Arguments of an instance whose last parameters vary are uniform arguments of the uniform
parameters and arguments that vary of the parameters that vary at them. -/
theorem HasInstanceArgs.withVarying_inv {Γ : Scope} {ctx : Context k Γ} :
    (n : Nat) → {Δ : Scope} → {params : Context k (Δ.extend n)} →
      (as : InstanceArgs k Γ Δ) → (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      HasInstanceArgs sig ctx (as.withVarying bs) params →
        HasInstanceArgs sig ctx as (params.split n).1 ∧
          HasArgs sig ctx bs ((params.split n).2.subst as.toSubst)
  | 0, _, _, _, .nil, h => ⟨h, .nil (contextPresuppositions.hasInstanceArgs h)⟩
  | n + 1, Δ, params, as, .cons b bs, h => by
    have ih := HasInstanceArgs.withVarying_inv (Δ := .var :: Δ) n (.snoc (e := .var) as b) bs h
    simp only [Context.split]
    generalize Context.split (Δ := .var :: Δ) n params = q at ih ⊢
    obtain ⟨c, Θ⟩ := q
    cases c with
    | var c B =>
      obtain ⟨hc, hbs⟩ := ih
      cases hc with
      | var has hb =>
        refine ⟨has, .cons hb ?_⟩
        rw [Telescope.subst_lift_subst₀_single]
        exact hbs

/-- Uniform arguments of the uniform parameters, followed by arguments that vary of the parameters
that vary at them, are arguments of an instance. -/
theorem HasInstanceArgs.withVarying {Γ : Scope} {ctx : Context k Γ} :
    (n : Nat) → {Δ : Scope} → {params : Context k (Δ.extend n)} →
      {as : InstanceArgs k Γ Δ} → {bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)} →
      HasInstanceArgs sig ctx as (params.split n).1 →
        HasArgs sig ctx bs ((params.split n).2.subst as.toSubst) →
          HasInstanceArgs sig ctx (as.withVarying bs) params
  | 0, _, _, _, .nil, has, _ => has
  | n + 1, Δ, params, as, .cons b bs, has, hbs => by
    have ih := fun has' hbs' =>
      HasInstanceArgs.withVarying (ctx := ctx) (Δ := .var :: Δ) n (params := params)
        (as := .snoc (e := .var) as b) (bs := bs) has' hbs'
    simp only [Context.split] at has hbs
    generalize Context.split (Δ := .var :: Δ) n params = q at has hbs ih
    obtain ⟨c, Θ⟩ := q
    cases c with
    | var c B =>
      cases hbs with
      | cons hb hbs =>
        rw [Telescope.subst_lift_subst₀_single] at hbs
        exact ih (.var has hb) hbs

/-- Uniform arguments of the uniform parameters, followed by equal arguments that vary of the
parameters that vary at them, are equal arguments of an instance. -/
theorem EqInstanceArgs.withVarying {Γ : Scope} {ctx : Context k Γ} :
    (n : Nat) → {Δ : Scope} → {params : Context k (Δ.extend n)} →
      {as₁ as₂ : InstanceArgs k Γ Δ} → {bs cs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)} →
      EqInstanceArgs sig ctx as₁ as₂ (params.split n).1 →
        EqArgs sig ctx bs cs ((params.split n).2.subst as₁.toSubst) →
          EqInstanceArgs sig ctx (as₁.withVarying bs) (as₂.withVarying cs) params
  | 0, _, _, _, _, .nil, .nil, has, _ => has
  | n + 1, Δ, params, as₁, as₂, .cons b bs, .cons c cs, has, hbs => by
    have ih := fun has' hbs' =>
      EqInstanceArgs.withVarying (ctx := ctx) (Δ := .var :: Δ) n (params := params)
        (as₁ := .snoc (e := .var) as₁ b) (as₂ := .snoc (e := .var) as₂ c) (bs := bs) (cs := cs)
        has' hbs'
    simp only [Context.split] at has hbs
    generalize Context.split (Δ := .var :: Δ) n params = q at has hbs ih
    obtain ⟨c, Θ⟩ := q
    cases c with
    | var c B =>
      cases hbs with
      | cons hb hbs =>
        rw [Telescope.subst_lift_subst₀_single] at hbs
        exact ih (.var has hb) hbs

/-- Arguments of uniform parameters that agree with the uniform arguments of an instance through
the renaming `β` of the parameters, followed by its arguments that vary renamed by `α` and by a
term `t`, are of these parameters followed by the parameters that vary renamed by `β` and by the
type of `t`. -/
theorem HasInstanceArgs.withVarying_snocVarying {Γ' Γ : Scope} {ctx' : Context k Γ'}
    {ctx : Context k Γ} {α : Ren Γ' Γ} (hα : TypedRen sig ctx' α ctx) :
    {Δ : Scope} → (n : Nat) → {params : Context k (Δ.extend n)} →
      {as : InstanceArgs k Γ (Δ.extend n)} → HasInstanceArgs sig ctx as params →
      ⦃Δ₁ : Scope⦄ → ⦃params₁ : Context k Δ₁⦄ → ⦃as₁ : InstanceArgs k Γ' Δ₁⦄ →
      ⦃β : Ren Δ₁ Δ⦄ → HasInstanceArgs sig ctx' as₁ params₁ →
      (∀ {a} (x : Var Δ a), as₁.toSubst (β x) =
        ((as.uniform n).toSubst x).rename (Ren.liftN a.params.length α)) →
      (A : Term k (Δ₁.extend n)) → (t : Term k Γ') →
      HasType sig ctx' t (A.subst (as₁.withVarying ((as.varying n).rename α)).toSubst) →
        HasInstanceArgs sig ctx' (as₁.withVarying (((as.varying n).rename α).snocVarying t))
          (params₁.snocVarying (((params.split n).2).rename β) A)
  | _, 0, _, _, _, _, _, _, _, has₁, _, _, _, ht => .var has₁ ht
  | Δ, n + 1, params, as, has, Δ₁, params₁, as₁, β, has₁, hc, A, t, ht => by
    have hu := HasInstanceArgs.uniform (Δ := .var :: Δ) n has
    have ih := HasInstanceArgs.withVarying_snocVarying hα (Δ := .var :: Δ) n has
    unfold InstanceArgs.uniform at hu hc ih
    unfold InstanceArgs.varying at ht ih ⊢
    simp only [InstanceArgs.split, Context.split] at hc ht ⊢
    generalize InstanceArgs.split (Δ := .var :: Δ) n as = p at hu hc ht ih ⊢
    generalize Context.split (Δ := .var :: Δ) n params = q at hu ih ⊢
    obtain ⟨as₀, bs⟩ := p
    obtain ⟨c, Θ⟩ := q
    cases as₀ with
    | snoc as₀ b =>
      cases c with
      | var c B =>
        cases hu with
        | var _ hb =>
          have hb' : HasType sig ctx' (b.rename α) ((B.rename β).subst as₁.toSubst) := by
            rw [Term.subst_rename_comm_of hc B]
            exact stableUnderRenaming.hasType hb hα
          exact ih (params₁ := params₁.var (B.rename β))
            (as₁ := .snoc (e := .var) as₁ (b.rename α)) (β := Ren.lift β) (.var has₁ hb')
            (fun x => match x with
              | .zero => rfl
              | .succ x => hc x) A t ht

/-! ## Typing of the Types Lifted

A type lifted at a term of the type that it lifts is a type of the sort of its level. -/

/-- An instance lifted at a term of the instance is a type of the sort of its level, once the
uniform arguments lifted are typed by `args`. -/
theorem Term.Lifts.hasType_inst {v : Lifting.Variables} {Γ' Γ : Scope} {ctx' : Context k Γ'}
    {ρ : Lifting k Γ' Γ} {ctx : Context k Γ} {e : Term k Γ'} {T : Term k Γ}
    {decl : TypeDeclaration} {D : Name} {qs : List Quality} {ls : List (Level k)}
    {ps : List Grade} {as : InstanceArgs k Γ decl.scope} {S : List Nat}
    {ms : List (Lifting.Result k)} {Δ' : Scope} {as' : InstanceArgs k Γ' Δ'} {ns : List Name}
    {body : decl.LiftingBody S ns} {νs : List (Nest Name)}
    {asu : InstanceArgs k Γ decl.uniformScope} (hρ : Lifting.Typed sig v.quality ctx' ρ ctx)
    (hd : .typeDeclaration decl ∈ sig) (hD : D ∈ decl.names) (hI : decl.AsMany qs ls ps)
    (hasu : as.uniform decl.varying = asu) (has : InstanceArgs.Lifts sig v ρ νs asu S ms as')
    (hq : decl.DirectCodata D ∨ v.quality = .type)
    (hL : .typeDeclaration (decl.lifting D S ns body) ∈ sig)
    (hA : HasType sig ctx (.inst D qs ls ps as) T)
    (he : HasType sig ctx' e ((Term.inst D qs ls ps as).rename ρ.ren))
    (args : ∀ {params : Context k decl.uniformScope}, HasInstanceArgs sig ctx asu params →
      ∀ (S₂ : List Nat) (mv : Nat → Lifting.Result k),
        (∀ i, i < decl.uniformScope.length → (i ∈ S₂ ↔ i ∈ S)) →
          (∀ j (h₁ : j < S.length) (h₂ : j < ms.length), mv S[j] = ms[j]) →
            ∃ hΔ : Δ' = decl.uniformScope.lifted S₂,
              HasInstanceArgs sig ctx' (hΔ ▸ as') (params.lifted S₂ v.quality mv) ∧
                ∀ {a} (x : Var decl.uniformScope a),
                  (hΔ ▸ as').toSubst ((Lifting.base S₂ mv decl.uniformScope).ren x) =
                    (asu.toSubst x).rename (Ren.liftN a.params.length ρ.ren)) :
    HasType sig ctx'
      (.inst (Lifting.name D S) (qs ++ [v.quality]) (ls ++ ms.map (·.level)) (v.grades ps ms)
        (as'.withVarying (((as.varying decl.varying).rename ρ.ren).snocVarying e)))
      (.sort ⟨v.quality,
        ((decl.sort hI.inst).level.subst hI.levelSubst).joins (ms.map (·.level))⟩) := by
    obtain ⟨_, hDT, hadm, hargs⟩ := hA.inst_inv_of_mem hd hD
    have hlen := has.length_eq
    have hqp' := hI.lifting v hlen
    have hIL := hI.lifted D ns body v hlen
    let I' : Instance (decl.sorts + 1) (decl.liftingGrades S) :=
      hqp'.inst
    obtain ⟨hΔ, has', hc⟩ := args
      (by rw [← hasu]; exact HasInstanceArgs.uniform decl.varying hargs) S
      (fun i => (decl.liftingMotive S I' i).substLevels
        ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hlen)))
      (fun _ _ => Iff.rfl)
      (fun j h₁ h₂ =>
        TypeDeclaration.liftingMotive_inst has.nodup hI hlen j h₁ h₂)
    subst hΔ
    have hlift := hI.lifted_inst hqp'
    have hadm' : decl.constraint I'.lifted ∧
        (decl.DirectCodata D ∨ I'.sorts (Fin.last decl.sorts) = .type) :=
      ⟨hlift ▸ hadm, hq.imp_right (Instance.AsMany.sorts_last_inst hqp').trans⟩
    have hc' : ∀ {a} (x : Var decl.uniformScope a),
        as'.toSubst ((decl.liftingUniform S I').ren x) =
          ((as.uniform decl.varying).toSubst x).rename (Ren.liftN a.params.length ρ.ren) :=
      fun x => by
        rw [TypeDeclaration.liftingUniform, Lifting.base_ren S (decl.liftingMotive S I')
          (fun i => (decl.liftingMotive S I' i).substLevels
            ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hlen))), hasu]
        exact hc x
    have e₀ : ((InstanceArgs.identity (k := k) decl.scope).rename
          ((decl.liftingUniform S I').liftN decl.varying).ren).subst
        (as'.withVarying ((as.varying decl.varying).rename ρ.ren)).toSubst =
          as.rename ρ.ren :=
      InstanceArgs.toSubst_inj fun x => by
        rw [InstanceArgs.subst_rename_of (θ' := fun y =>
            (as'.withVarying ((as.varying decl.varying).rename ρ.ren)).toSubst
              (((decl.liftingUniform S I').liftN decl.varying).ren y))
            (fun _ => rfl),
          InstanceArgs.identity_subst, ← InstanceArgs.toSubst_rename, Lifting.liftN_ren,
          InstanceArgs.toSubst_withVarying_liftN ρ.ren hc' (as.varying decl.varying) x,
          InstanceArgs.withVarying_split]
    have he' : HasType sig ctx' e
        (Term.subst (as'.withVarying ((as.varying decl.varying).rename ρ.ren)).toSubst
          (Term.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hlen))
            (decl.liftedInstance D S.length I'.lifted
              ((InstanceArgs.identity decl.scope).rename
                ((decl.liftingUniform S I').liftN decl.varying).ren)))) := by
      rw [hlift, decl.liftedInstance_substLevels D hI (hI.length_lifted hlen),
        InstanceArgs.substLevels_rename, InstanceArgs.identity_substLevels]
      show HasType sig ctx' e (.inst D qs ls ps _)
      rw [e₀]
      exact he
    have hP := Context.split_substLevels
      ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hlen)) decl.varying
      ((decl.params I'.lifted).substLevels (Level.lifted S.length))
    have hP₁ : ((((decl.params I'.lifted).substLevels (Level.lifted S.length)).substLevels
          ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hlen))).split decl.varying).1 =
        ((((decl.params I'.lifted).substLevels (Level.lifted S.length)).split
          decl.varying).1.substLevels
            ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hlen))) :=
      congrArg Prod.fst hP
    have hP₂ : ((((decl.params I'.lifted).substLevels (Level.lifted S.length)).substLevels
          ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hlen))).split decl.varying).2 =
        ((((decl.params I'.lifted).substLevels (Level.lifted S.length)).split
          decl.varying).2.substLevels
            ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hlen))) :=
      congrArg Prod.snd hP
    have hPI : ((decl.params I'.lifted).substLevels (Level.lifted S.length)).substLevels
        ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hlen)) = hI.params := by
      rw [hlift, Context.substLevels_substLevels,
        Level.lifted_subst ls (ms.map fun m : Lifting.Result k => m.level) hI.levels
          (hI.length_lifted hlen)]
    have hargs' : HasInstanceArgs sig ctx'
        (as'.withVarying (((as.varying decl.varying).rename ρ.ren).snocVarying e))
        (Context.substLevels ((ls ++ ms.map (·.level)).getFin (hI.length_lifted hlen))
          (decl.liftingParams D S I')) := by
      rw [TypeDeclaration.liftingParams, Context.snocVarying_substLevels,
        Context.lifted_substLevels, Telescope.substLevels_rename, ← hP₁, ← hP₂, hPI,
          Instance.AsMany.sorts_last_inst hqp']
      exact HasInstanceArgs.withVarying_snocVarying hρ.ren decl.varying hargs has' hc' _ e he'
    rw [← decl.liftingSort_substLevels S hI ((List.length_map _).trans hlen) hqp'
      (hI.length_lifted hlen)]
    exact HasType.inst (decl := decl.lifting D S ns body)
      ⟨hL, .inr ⟨_, List.mem_singleton_self _, rfl⟩⟩ hIL hadm' hargs'

/-- The motive of a type of the block, at arguments that vary, renamed, and at a term of this type
at the uniform arguments and at them, is a type of the sort of its level. -/
theorem Lifting.Typed.motiveAt {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)}
    {ps : List Grade} {hI : decl.AsMany qs ls ps} {s : Quality} {Γ' Γ : Scope}
    {ctx' : Context k Γ'} {ρ : Lifting k Γ' Γ} {ctx : Context k Γ}
    {as : InstanceArgs k Γ decl.scope} {E : Name}
    {M : Term k ((Γ'.extend decl.varyingParams.length).extend 1)} {l : Level k} {π χ : Grade}
    (hρ : Lifting.Typed sig s ctx' ρ ctx)
    (hE : ρ.block E = some ⟨decl.varying, hI.varyingTelescope as, hI.typeAt E as, M, l, π, χ⟩)
    {bs : Args k Γ decl.varyingParams} (hbs : HasArgs sig ctx bs (hI.varyingTelescope as))
    {e : Term k Γ'} (he : HasType sig ctx' e
      ((Term.inst E qs ls ps ((as.uniform decl.varying).withVarying bs)).rename ρ.ren)) :
    HasType sig ctx' (M.motiveAt (bs.rename ρ.ren) e) (.sort ⟨s, l⟩) := by
  have hM := HasType.append_snoc (p := Lifting.termParam) (q := .unrestrictedUnrestricted)
    (hρ.block hE)
  rw [Term.motiveAt_eq_instantiate_snoc Lifting.termParam e M (bs.rename ρ.ren)]
  refine Term.sort_instantiate _ _ ▸ hM.instantiate
    (HasArgs.snoc (stableUnderRenaming.hasArgs hbs hρ.ren) ?_)
  rw [← Term.instantiate_rename, Term.instantiate_eq_subst₀]
  show HasType sig ctx' e (((Term.inst E qs ls ps (as.boundVarying decl.varying)).subst₀
    bs.toSubst₀).rename ρ.ren)
  rw [Term.subst₀, InstanceArgs.boundVarying_toSubst₀]
  exact he

/-- The type lifted is over the types of a block at an instance and at the uniform arguments of
`ā`, those that the motives of the lifting are over, and the lifting follows its nesting in the
block, so that a motive of the block is at a term of the type that it is over. -/
theorem Term.Lifts.hasType {v : Lifting.Variables} {sig₀ : Signature} {decl : TypeDeclaration}
    (fresh : ∀ e ∈ sig₀, ∀ D ∈ decl.names, D ∉ e.names) (hdecl : .typeDeclaration decl ∈ sig)
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} (hI : decl.AsMany qs ls ps)
    {Γ' Γ : Scope} {ctx' : Context k Γ'} {ρ : Lifting k Γ' Γ} {ctx : Context k Γ}
    {as : InstanceArgs k Γ decl.scope} {e A' : Term k Γ'} {A T : Term k Γ}
    {m : Lifting.Result k} (hρ : Lifting.Typed sig v.quality ctx' ρ ctx)
    (hb : Lifting.BlocksOver hI as ρ) (h : Term.Lifts sig v ρ (A.blockNest decl.names) e A A' m)
    (hO : A.OverBlock sig₀ decl qs ls ps as) (hA : HasType sig ctx A T)
    (he : HasType sig ctx' e (A.rename ρ.ren)) : HasType sig ctx' A' (.sort ⟨v.quality, m.level⟩) :=
  type h hρ hb rfl hO hA he
where
  type {Γ' Γ : Scope} {ctx' : Context k Γ'} {ρ : Lifting k Γ' Γ} {ctx : Context k Γ}
      {as : InstanceArgs k Γ decl.scope}
      {n : Nest Name} {e A' : Term k Γ'} {A T : Term k Γ} {m : Lifting.Result k} :
      Term.Lifts sig v ρ n e A A' m → Lifting.Typed sig v.quality ctx' ρ ctx →
        Lifting.BlocksOver hI as ρ → n = A.blockNest decl.names →
        A.OverBlock sig₀ decl qs ls ps as → HasType sig ctx A T →
        HasType sig ctx' e (A.rename ρ.ren) → HasType sig ctx' A' (.sort ⟨v.quality, m.level⟩)
    | .var (a := .var) (ts := .nil) hx _, hρ, _, _, _, _, he =>
      Term.sort_instantiate _ _ ▸
        HasType.secondOrder (hρ.var hx).2 (HasArgs.snoc (.nil hρ.ren.wfCtx) he)
    | .var (a := .secondOrder _ _) (x := X) (ts := ts) hx _, hρ, _, _, _, hA, he => by
      obtain ⟨Θ, A₀, hX, hts⟩ := hA.secondOrder_inv
      have he' : HasType sig ctx' e ((Var.eta (ρ.ren X)).instantiate (ts.rename ρ.ren)) := by
        rw [Var.eta_instantiate]
        exact he
      exact Term.sort_instantiate _ _ ▸ HasType.secondOrder (hρ.secondOrder hx hX).2
        (HasArgs.snoc (stableUnderRenaming.hasArgs hts hρ.ren) he')
    | .block (E := E) hE, hρ, hb, hn, hO, hA, he => by
      obtain ⟨M, l, π, χ, rfl⟩ := hb E _ hE
      rcases hO.inst_inv fresh with ⟨hD, bs, h⟩ | ⟨hD, -⟩
      · rw [Term.blockNest, Term.nest, Nest.marks, ite_eq_left hD] at hn
        cases hn
        injection h with _ hΔ _ hqs hls hps has
        subst hqs hls hps
        obtain rfl := Scope.extend_inj _ hΔ
        cases eq_of_heq has
        obtain ⟨_, _, _, has⟩ := hA.inst_inv_of_mem hdecl hD
        have hbs := (HasInstanceArgs.withVarying_inv decl.varying _ _ has).2
        rw [congrArg Prod.snd (Context.split_substLevels hI.levelSubst decl.varying
          (decl.params hI.inst))] at hbs
        rw [InstanceArgs.varying_withVarying]
        exact hρ.motiveAt hE hbs he
      · rw [Term.blockNest, Term.nest, Nest.marks, ite_eq_right hD] at hn
        exact absurd hn.symm (Nest.ofArgs_ne_direct _ E)
    | .inst (D := D) hd hD hn' hI' hνs hasu has _ _ _ hq hL _, hρ, hb, hn, hO, hA, he => by
      rcases hO.inst_inv fresh with ⟨hD', -⟩ | ⟨hD', hO⟩
      · rw [Term.blockNest, Term.nest, Nest.marks, ite_eq_left hD'] at hn
        exact absurd hn (hn' D)
      · exact Term.Lifts.hasType_inst hρ hd hD hI' hasu has hq hL hA he
          (fun hargs S₂ mv hS hlv => args has hρ hb
            (Nesting.ofArgs_uniform hn (ite_eq_right hD') hνs hasu) (hasu ▸ hO.uniform _) hargs S₂
            mv hS hlv)
  args {Γ' Γ : Scope} {ctx' : Context k Γ'} {ρ : Lifting k Γ' Γ} {ctx : Context k Γ} {Δ : Scope}
      {as₀ : InstanceArgs k Γ decl.scope}
      {ns : List (Nest Name)} {as : InstanceArgs k Γ Δ} {S : List Nat}
      {ms : List (Lifting.Result k)} {Δ' : Scope} {as' : InstanceArgs k Γ' Δ'}
      {params : Context k Δ} :
      InstanceArgs.Lifts sig v ρ ns as S ms as' → Lifting.Typed sig v.quality ctx' ρ ctx →
        Lifting.BlocksOver hI as₀ ρ →
        (∀ (a : Scope.Entry) (x : Var Δ a), Nesting.ofArgs ns x =
          Nesting.ofArgs (as.nest (Nest.marks decl.names id) Nesting.plain) x) →
        as.OverBlock sig₀ decl qs ls ps as₀ → HasInstanceArgs sig ctx as params →
          ∀ (S₂ : List Nat) (mv : Nat → Lifting.Result k),
          (∀ i, i < Δ.length → (i ∈ S₂ ↔ i ∈ S)) →
            (∀ j (h₁ : j < S.length) (h₂ : j < ms.length), mv S[j] = ms[j]) →
              ∃ hΔ : Δ' = Δ.lifted S₂,
                HasInstanceArgs sig ctx' (hΔ ▸ as') (params.lifted S₂ v.quality mv) ∧
                  ∀ {a} (x : Var Δ a),
                    (hΔ ▸ as').toSubst ((Lifting.base S₂ mv Δ).ren x) =
                      (as.toSubst x).rename (Ren.liftN a.params.length ρ.ren)
    | .nil, hρ, _, _, _, .nil _, _, _, _, _ => ⟨rfl, .nil hρ.ren.wfCtx, fun x => nomatch x⟩
    | .absent (a := .var) (Δ := Δ₀) has _ _, hρ, hk, hns, hO, .var hps ha, S₂, mv, hS,
        hlv => by
      obtain ⟨hΔ, has', hc⟩ :=
        args has hρ hk (Nesting.ofArgs_nest_snoc hns).2 hO.snoc_inv.1 hps S₂ mv
          (fun i hi => hS i (Nat.lt_succ_of_lt hi)) hlv
      subst hΔ
      exact HasInstanceArgs.liftedVar_false _ (mv Δ₀.length) hρ has' hc ha _
        (decide_eq_false fun h =>
          Nat.lt_irrefl _ (has.lt _ ((hS _ (Nat.lt_succ_self _)).1 h)))
    | .absent (a := .secondOrder _ _) (Δ := Δ₀) has _ _, hρ, hk, hns, hO, .secondOrder hps hb, S₂,
        mv, hS, hlv => by
      obtain ⟨hΔ, has', hc⟩ :=
        args has hρ hk (Nesting.ofArgs_nest_snoc hns).2 hO.snoc_inv.1 hps S₂ mv
          (fun i hi => hS i (Nat.lt_succ_of_lt hi)) hlv
      subst hΔ
      exact HasInstanceArgs.liftedSecondOrder_false _ (mv Δ₀.length) hρ has' hc hb _
        (decide_eq_false fun h =>
          Nat.lt_irrefl _ (has.lt _ ((hS _ (Nat.lt_succ_self _)).1 h)))
    | .lifted (a := .var) (Δ := Δ₀) (S := S) (ms := ms) (m := l) (B := B) has hB, hρ,
        hk, hns, hO, .var hps ha, S₂, mv, hS, hlv => by
      have hlen := has.length_eq
      obtain ⟨hz, hs⟩ := Nesting.ofArgs_nest_snoc hns
      obtain ⟨hOs, hOB⟩ := hO.snoc_inv
      obtain ⟨hΔ, has', hc⟩ := args has hρ hk hs hOs hps S₂ mv
        (fun i hi => (hS i (Nat.lt_succ_of_lt hi)).trans
          ⟨fun h => (List.mem_append.1 h).elim id fun h' =>
            absurd (List.mem_singleton.1 h') (Nat.ne_of_lt hi), List.mem_append_left _⟩)
        (fun j h₁ h₂ => by
          have h := hlv j (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
          rwa [List.getElem_append_left h₁, List.getElem_append_left h₂] at h)
      subst hΔ
      have hl : mv Δ₀.length = l := by
        have h := hlv S.length (by simp) (by simp [hlen])
        simpa [hlen] using h
      have hw := stableUnderRenaming.wfType
        (hB.wfType hρ (fun x h => Lifting.isSome_of_weaken ρ x h) ha) hρ.ren
      have ih := type hB (hρ.weaken (.var hw)) (hk.liftN 0).weaken hz hOB ha
        (Term.rename_rename_of (α₁ := Ren.weaken) (α₂ := ρ.ren) (fun _ => rfl) B ▸
          HasType.var (.var hw) .zero)
      rw [← hl] at ih
      exact HasInstanceArgs.liftedVar_true _ hρ has' hc ha ih _
        (decide_eq_true ((hS _ (Nat.lt_succ_self _)).2 (List.mem_append_right _ (.head _))))
    | .lifted (a := .secondOrder ps _) (Δ := Δ₀) (S := S) (ms := ms) (m := l) (B := B) has hB,
        hρ, hk, hns, hO, .secondOrder hps hb, S₂, mv, hS, hlv => by
      have hlen := has.length_eq
      obtain ⟨hz, hs⟩ := Nesting.ofArgs_nest_snoc hns
      obtain ⟨hOs, hOB⟩ := hO.snoc_inv
      obtain ⟨hΔ, has', hc⟩ := args has hρ hk hs hOs hps S₂ mv
        (fun i hi => (hS i (Nat.lt_succ_of_lt hi)).trans
          ⟨fun h => (List.mem_append.1 h).elim id fun h' =>
            absurd (List.mem_singleton.1 h') (Nat.ne_of_lt hi), List.mem_append_left _⟩)
        (fun j h₁ h₂ => by
          have h := hlv j (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
          rwa [List.getElem_append_left h₁, List.getElem_append_left h₂] at h)
      subst hΔ
      have hl : mv Δ₀.length = l := by
        have h := hlv S.length (by simp) (by simp [hlen])
        simpa [hlen] using h
      have hρn := hρ.liftN (contextPresuppositions.hasType hb)
      have hw := stableUnderRenaming.wfType
        (hB.wfType hρn (fun x h => Lifting.isSome_of_weaken _ x h) hb) hρn.ren
      have ih := type hB (hρn.weaken (.var hw))
        (hk.liftN ps.length).weaken hz hOB hb
        (Term.rename_rename_of (α₁ := Ren.weaken) (α₂ := (ρ.liftN ps.length).ren)
          (fun _ => rfl) B ▸ HasType.var (.var hw) .zero)
      rw [Lifting.liftN_ren, ← hl] at ih
      exact HasInstanceArgs.liftedSecondOrder_true _ hρ has' hc hb (HasType.append_snoc ih) _
        (decide_eq_true ((hS _ (Nat.lt_succ_self _)).2 (List.mem_append_right _ (.head _))))

end Sic.Core
