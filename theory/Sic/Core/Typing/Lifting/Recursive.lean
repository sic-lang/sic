module

public import Sic.Core.Lifting.Strengthening
public import Sic.Core.Typing
public import Sic.Core.Typing.Renaming
import Sic.Core.Lifting.Substitution
import Sic.Core.Substitution.Closed
import Sic.Core.Substitution.Composition
import Sic.Core.Substitution.Levels
import Sic.Core.Typing.Identity
import Sic.Core.Typing.Lifting.Types
import Sic.Core.Typing.Presuppositions

/-!
# Typing of the Recursive Destructors Lifted

This module proves what the typing of a recursive destructor of the lifting of a codata type of
annex 13 of RFC 36 reads: the arguments that vary of an instance are of the parameters that vary at
its uniform arguments.
The lifting gives its own type the motive of the lifting itself, which an instance of the type, at a
position that holds it, is lifted to: the lifting at the arguments that vary of the instance and at
the term, whose arguments are of the parameters that vary of the lifting.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat}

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

theorem InstanceArgs.uniform_toSubst {Γ Δ : Scope} (n : Nat) (as : InstanceArgs k Γ (Δ.extend n))
    {a : Scope.Entry} (x : Var Δ a) : (as.uniform n).toSubst x = as.toSubst (x.weakenN n) := by
  conv => rhs; rw [← InstanceArgs.withVarying_split n as]
  exact (InstanceArgs.toSubst_withVarying_weakenN _ _ x).symm

/-! ## Contexts Extended by a Telescope Used More

A telescope used more extends a context with the same types, so that a judgment in the context
extended by the telescope holds in the context extended by the telescope used more. -/

theorem Args.cast_extend_succ {Γ : Scope} {ps : List Parameter} {n m : Nat} (h' : n = m)
    (h : n + 1 = m + 1) (ts : Args k (Γ.extend (n + 1)) ps) :
    (h ▸ ts : Args k (Γ.extend (m + 1)) ps) =
      (h' ▸ ts : Args k (Scope.extend (.var :: Γ) m) ps) := by
  subst h'
  rfl

theorem Telescope.cast_extend_succ {Γ : Scope} {ps : List Parameter} {n m : Nat} (h' : n = m)
    (h : n + 1 = m + 1) (Θ : Telescope k (Γ.extend (n + 1)) ps) :
    (h ▸ Θ : Telescope k (Γ.extend (m + 1)) ps) =
      (h' ▸ Θ : Telescope k (Scope.extend (.var :: Γ) m) ps) := by
  subst h'
  rfl

theorem HasArgs.append_scale {Γ : Scope} (r : Grade) {qs : List Parameter} :
    {ps : List Parameter} → {ctx : Context k Γ} → {Θ : Telescope k Γ ps} →
      {ts : Args k (Γ.extend ps.length) qs} → {T : Telescope k (Γ.extend ps.length) qs} →
      (h : ps.length = (ps.map (Parameter.scale r)).length) →
      HasArgs sig (ctx.append Θ) ts T →
        HasArgs sig (ctx.append (Θ.scale r)) (h ▸ ts) (h ▸ T)
  | [], _, .nil, _, _, _, hts => hts
  | _ :: ps, _, .cons _ _ _ _, ts, T, h, hts => by
    have h' : ps.length = (ps.map (Parameter.scale r)).length := (List.length_map _).symm
    rw [Args.cast_extend_succ h' h ts, Telescope.cast_extend_succ h' h T]
    exact HasArgs.append_scale (Γ := .var :: Γ) r h' hts

theorem Context.split_snocVarying_fst :
    {Δ : Scope} → {n : Nat} → (c : Context k Δ) →
      (Θ : Telescope k Δ (List.replicate n ⟨.zero, .zero⟩)) → (A : Term k (Δ.extend n)) →
        ((Context.snocVarying c Θ A).split (n + 1)).1 = c
  | _, 0, _, .nil, _ => rfl
  | Δ, n + 1, c, .cons _ _ A₀ Θ, A => by
    have ih := Context.split_snocVarying_fst (c.var A₀) Θ A
    show (Context.split (n + 2) (@Context.snocVarying k (.var :: Δ) n (c.var A₀) Θ A)).1 = c
    simp only [Context.split] at ih ⊢
    generalize Context.split n (@Context.snocVarying k (.var :: Δ) n (c.var A₀) Θ A) = q at ih ⊢
    obtain ⟨c', T⟩ := q
    cases c' with
    | var c'' B =>
      cases ih
      rfl

/-! ## Types of the Block Lifted

An instance of a type of the block lifted, at a position that holds this type, is the motive of
this type at the arguments that vary of the instance and at the term. -/

theorem Term.Lifts.direct_inv {v : Lifting.Variables} {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    {D : Name} {u : Term k Γ'} {A : Term k Γ} {A' : Term k Γ'} {m : Lifting.Result k}
    (h : Term.Lifts sig v ρ (.direct D) u A A' m) {b : Lifting.BlockMotive k Γ' Γ}
    (hb : ρ.block D = some b) {Δ : Scope} {qs : List Quality} {ls : List (Level k)}
    {ps : List Grade} {as : InstanceArgs k Γ (Δ.extend b.varying)}
    (hA : A = .inst D qs ls ps as) :
    A' = b.motive.motiveAt ((as.varying b.varying).rename ρ.ren) u ∧
      m = ⟨b.level, b.factor, b.ownership⟩ := by
  generalize hn : Nest.direct D = n at h
  cases h with
  | var => cases hn
  | block hD =>
    cases hn
    rw [hb] at hD
    cases hD
    injection hA with _ hΔ _ _ _ _ has
    obtain rfl := Scope.extend_inj _ hΔ
    cases eq_of_heq has
    exact ⟨rfl, rfl⟩
  | inst _ _ hn' => exact absurd hn.symm (hn' D)

/-! ## Motive of the Lifting Itself

The motive that the lifting gives its own type, in a scope renamed, at arguments that vary and at a
term, is the lifting at the uniform parameters renamed, these arguments and this term. -/

theorem Lifting.BlockMotive.rename_rename {Γ₃ Γ₂ Γ' Γ : Scope} (α₁ : Ren Γ₃ Γ₂) (α₂ : Ren Γ₂ Γ')
    (b : Lifting.BlockMotive k Γ' Γ) :
    (b.rename α₂).rename α₁ = b.rename fun x => α₁ (α₂ x) :=
  Lifting.BlockMotive.mk_congr _ _ _ rfl rfl
    (Term.rename_rename_of (Ren.liftN_comp_of 1 (Ren.liftN_comp_of _ fun _ => rfl)) b.motive)

theorem Lifting.BlockMotive.rename_id {Γ' Γ : Scope} (b : Lifting.BlockMotive k Γ' Γ) :
    b.rename (fun x => x) = b :=
  Lifting.BlockMotive.mk_congr _ _ _ rfl rfl
    (Term.rename_id_of (Ren.liftN_id_of 1 (Ren.liftN_id_of _ fun _ => rfl)) b.motive)

theorem TypeDeclaration.liftingBound_motiveAt (decl : TypeDeclaration) (S : List Nat)
    {Γ₂ : Scope} (α : Ren Γ₂ ((decl.uniformScope.lifted S).extend (decl.varying + 1)))
    (N : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
    (bs : Args k Γ₂ decl.varyingParams) (e : Term k Γ₂) :
    ((Term.inst N qs ls ps (decl.liftingBound S)).rename
        (Ren.liftN 1 (Ren.liftN decl.varyingParams.length α))).motiveAt bs e =
      .inst N qs ls ps
        ((((InstanceArgs.identity _).rename α).uniform (decl.varying + 1)).withVarying
          (bs.snocVarying e)) := by
  rw [Term.motiveAt, Term.instantiate_eq_subst₀]
  simp only [Term.rename, Term.subst₀]
  congr 1
  refine (InstanceArgs.subst₀_subst₀_of (fun _ => rfl) _).trans ?_
  refine (InstanceArgs.subst₀_rename_of (fun _ => rfl) _).trans ?_
  refine (InstanceArgs.withVarying_subst₀ _ _ _).trans ?_
  refine congr (congrArg InstanceArgs.withVarying ?_) ((Args.snocVarying_subst₀ _ _ _).trans ?_)
  · refine (InstanceArgs.subst₀_rename_of (fun _ => rfl) _).trans ?_
    refine (InstanceArgs.subst₀_isVar (α := α) (fun x => ?_) _).trans
      (InstanceArgs.uniform_rename α _ _).symm
    show Val.IsVar (α x) (bs.toSubst₀ (Ren.liftN _ α (x.weakenN _)))
    rw [Ren.liftN_weakenN, Args.toSubst₀_weakenN]
    exact .var _
  · refine congr (congrArg Args.snocVarying ?_) ?_
    · refine (Args.subst₀_rename_of (α := Ren.weaken)
        (σ' := fun y => bs.toSubst₀ (Ren.liftN _ α y)) (fun _ => rfl) _).trans ?_
      rw [← Args.subst₀_rename_of (σ := bs.toSubst₀) (α := Ren.liftN _ α) (fun _ => rfl),
        Args.bound_rename, Args.bound_toSubst₀]
    · show (e.rename (Ren.weakenN _)).subst₀ bs.toSubst₀ = e
      refine (Term.subst₀_rename_of (α := Ren.weakenN _) (σ' := fun y => .var y)
        (fun y => Args.toSubst₀_weakenN bs y) e).trans ?_
      exact Term.subst₀_id e

/-! ## Arguments of the Lifting Itself

The arguments that vary of an instance of the type lifted, renamed, followed by a term of this
instance, are arguments of the parameters that vary of the lifting, at the uniform parameters of the
lifting that agree with those of the instance. -/

theorem TypeDeclaration.lifting_hasArgs_varying {decl : TypeDeclaration} {D : Name}
    {S : List Nat} {ns₀ : List Name} {body : decl.LiftingBody S ns₀}
    {I : Instance (decl.sorts + 1) (decl.liftingGrades S)}
    (hI : decl.AsMany (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted (k := decl.levels)
      S.length)) (List.ofFn I.lifted.grades))
    (hL : WfCtx sig (decl.liftingParams D S I))
    {Γ₁ Γ₂ : Scope} {ctx₁ : Context (decl.levels + S.length) Γ₁}
    {ctx₂ : Context (decl.levels + S.length) Γ₂} {γ : Ren Γ₂ Γ₁} (hγ : TypedRen sig ctx₂ γ ctx₁)
    {β' : Ren Γ₂ ((decl.uniformScope.lifted S).extend (decl.varying + 1))}
    (hβ' : TypedRen sig ctx₂ β' (decl.liftingParams D S I))
    {as' : InstanceArgs (decl.levels + S.length) Γ₂
      ((decl.uniformScope.lifted S).extend (decl.varying + 1))}
    (has' : as' = (InstanceArgs.identity _).rename β')
    {as : InstanceArgs (decl.levels + S.length) Γ₁ decl.scope}
    (has : HasInstanceArgs sig ctx₁ as hI.params)
    (hU : ∀ {a} (x : Var decl.uniformScope a),
      (as'.uniform (decl.varying + 1)).toSubst ((decl.liftingUniform S I).ren x) =
        ((as.uniform decl.varying).toSubst x).rename (Ren.liftN _ γ))
    {bs : Args (decl.levels + S.length) Γ₁ decl.varyingParams}
    (hbs : HasArgs sig ctx₁ bs (hI.varyingTelescope as)) {u : Term (decl.levels + S.length) Γ₁}
    (hu : HasType sig ctx₁ u (.inst D (List.ofFn I.lifted.sorts) (List.ofFn (Level.lifted S.length))
      (List.ofFn I.lifted.grades) ((as.uniform decl.varying).withVarying bs))) :
    HasArgs sig ctx₂ ((bs.rename γ).snocVarying (u.rename γ))
      ((decl.lifting D S ns₀ body).varyingTelescope I Level.var as') := by
  subst has'
  have hP : hI.params = (decl.params I.lifted).substLevels (Level.lifted S.length) := by
    simp only [TypeDeclaration.AsMany.params, TypeDeclaration.AsMany.inst,
      TypeDeclaration.AsMany.levelSubst, List.getFin_ofFn, Instance.AsMany.inst_ofFn]
  have hbs' : HasArgs sig ctx₁ bs
      ((hI.params.split decl.varying).2.subst (as.uniform decl.varying).toSubst) := by
    rw [congrArg Prod.snd (Context.split_substLevels hI.levelSubst decl.varying
      (decl.params hI.inst))]
    exact hbs
  have hasB : HasInstanceArgs sig ctx₁ ((as.uniform decl.varying).withVarying bs)
      ((decl.params I.lifted).substLevels (Level.lifted S.length)) :=
    hP ▸ HasInstanceArgs.withVarying decl.varying (HasInstanceArgs.uniform decl.varying has) hbs'
  have has₁ := HasInstanceArgs.uniform (decl.varying + 1)
    (stableUnderRenaming.hasInstanceArgs (HasInstanceArgs.identity hL) hβ')
  rw [TypeDeclaration.liftingParams, Context.split_snocVarying_fst] at has₁
  have hc : ∀ {a} (x : Var decl.uniformScope a),
      (((InstanceArgs.identity _).rename β').uniform (decl.varying + 1)).toSubst
          ((decl.liftingUniform S I).ren x) =
        ((((as.uniform decl.varying).withVarying bs).uniform decl.varying).toSubst x).rename
          (Ren.liftN _ γ) := fun x => by
    rw [InstanceArgs.uniform_withVarying]
    exact hU x
  have e₀ : ((InstanceArgs.identity decl.scope).rename
        ((decl.liftingUniform S I).liftN decl.varying).ren).subst
      ((((InstanceArgs.identity _).rename β').uniform (decl.varying + 1)).withVarying
        ((((as.uniform decl.varying).withVarying bs).varying decl.varying).rename γ)).toSubst =
        ((as.uniform decl.varying).withVarying bs).rename γ :=
    InstanceArgs.toSubst_inj fun x => by
      rw [InstanceArgs.subst_rename_of (θ' := fun y =>
          ((((InstanceArgs.identity _).rename β').uniform (decl.varying + 1)).withVarying
            ((((as.uniform decl.varying).withVarying bs).varying decl.varying).rename γ)).toSubst
            (((decl.liftingUniform S I).liftN decl.varying).ren y))
          (fun _ => rfl),
        InstanceArgs.identity_subst, ← InstanceArgs.toSubst_rename, Lifting.liftN_ren,
        InstanceArgs.toSubst_withVarying_liftN γ hc _ x, InstanceArgs.withVarying_split]
  have ht : HasType sig ctx₂ (u.rename γ)
      ((decl.liftedInstance D S.length I.lifted ((InstanceArgs.identity decl.scope).rename
          ((decl.liftingUniform S I).liftN decl.varying).ren)).subst
        ((((InstanceArgs.identity _).rename β').uniform (decl.varying + 1)).withVarying
          ((((as.uniform decl.varying).withVarying bs).varying decl.varying).rename
            γ)).toSubst) := by
    show HasType sig ctx₂ (u.rename γ) (.inst D _ _ _ _)
    rw [e₀]
    exact stableUnderRenaming.hasType hu hγ
  have hall := HasInstanceArgs.withVarying_snocVarying hγ decl.varying hasB has₁ hc _ _ ht
  rw [InstanceArgs.varying_withVarying] at hall
  have h := (HasInstanceArgs.withVarying_inv (decl.varying + 1) _ _
    (hall : HasInstanceArgs sig ctx₂ _ (decl.liftingParams D S I))).2
  show HasArgs sig ctx₂ _ (((((decl.liftingParams D S I).split (decl.varying + 1)).2).substLevels
    Level.var).subst _)
  rw [Telescope.substLevels_var]
  exact h

/-- An instance at arguments of a scope extended by `n` variables, cast to the scope extended by as
many variables, is the instance at these arguments cast. -/
theorem Term.inst_cast {Γ Δ : Scope} {n n' : Nat} (h : n = n') (D : Name) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) {j : Nat}
    (as : (m : Nat) → InstanceArgs k (Γ.extend m) Δ)
    (bs : Args k (Γ.extend n) (List.replicate j ⟨.zero, .zero⟩)) :
    (h ▸ Term.inst D qs ls ps ((as n).withVarying bs) : Term k (Γ.extend n')) =
      .inst D qs ls ps ((as n').withVarying (h ▸ bs)) := by
  subst h
  rfl

theorem TypeDeclaration.varyingTelescope_cast {Γ : Scope} {n n' : Nat} (h : n = n')
    (decl : TypeDeclaration) (I : Instance decl.sorts decl.grades)
    (ls : Fin decl.levels → Level k) (as : (m : Nat) → InstanceArgs k (Γ.extend m) decl.scope) :
    (h ▸ decl.varyingTelescope I ls (as n) : Telescope k (Γ.extend n') decl.varyingParams) =
      decl.varyingTelescope I ls (as n') := by
  subst h
  rfl

end Sic.Core
