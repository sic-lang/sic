module

public import Sic.Core.Typing.Renaming
import Sic.Core.Lifting.Substitution
import Sic.Core.Typing.Identity
import Sic.Core.Typing.Lifting.Types

/-!
# Typing of the Recursive Destructors Lifted

This module proves what the typing of a recursive destructor of the lifting of a codata type of
annex 13 of RFC 36 reads.
The lifting gives its own type the motive of the lifting itself, which an instance of the type, at a
position that holds it, is lifted to: the lifting at the arguments that vary of the instance and at
the term, whose arguments are of the parameters that vary of the lifting.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {k : Nat}

theorem InstanceArgs.uniform_toSubst {Γ Δ : Scope} (n : Nat) (as : InstanceArgs k Γ (Δ.extend n))
    {a : Scope.Entry} (x : Var Δ a) : (as.uniform n).toSubst x = as.toSubst (x.weakenN n) := by
  conv => rhs; rw [← InstanceArgs.withVarying_split n as]
  exact (InstanceArgs.toSubst_withVarying_weakenN _ _ x).symm

/-! ## Contexts Extended by a Telescope Used More

A telescope used more extends a context with the same types, so that a judgment in the context
extended by the telescope holds in the context extended by the telescope used more. -/

theorem Context.cast_extend_succ {Γ : Scope} {n m : Nat} (h' : n = m) (h : n + 1 = m + 1)
    (ctx : Context k (Γ.extend (n + 1))) :
    (h ▸ ctx : Context k (Γ.extend (m + 1))) =
      (h' ▸ ctx : Context k (Scope.extend (.var :: Γ) m)) := by
  subst h'
  rfl

theorem Context.append_scale {Γ : Scope} (r : Grade) :
    {ps : List Parameter} → {ctx : Context k Γ} → {Θ : Telescope k Γ ps} →
      (h : ps.length = (ps.map (Parameter.scale r)).length) →
      ctx.append (Θ.scale r) = h ▸ ctx.append Θ
  | [], _, .nil, _ => rfl
  | _ :: ps, ctx, .cons _ _ A Θ, h => by
    have h' : ps.length = (ps.map (Parameter.scale r)).length := (List.length_map _).symm
    exact (Context.append_scale (Γ := .var :: Γ) r (ctx := ctx.var A) (Θ := Θ) h').trans
      (Context.cast_extend_succ h' h _).symm

theorem HasArgs.append_scale {Γ : Scope} (r : Grade) {qs ps : List Parameter} {ctx : Context k Γ}
    {Θ : Telescope k Γ ps} {ts : Args k (Γ.extend ps.length) qs}
    {T : Telescope k (Γ.extend ps.length) qs}
    (h : ps.length = (ps.map (Parameter.scale r)).length) (hts : HasArgs sig (ctx.append Θ) ts T) :
    HasArgs sig (ctx.append (Θ.scale r)) (h ▸ ts) (h ▸ T) := by
  rw [Context.append_scale r h]
  generalize (ps.map (Parameter.scale r)).length = n at h
  subst h
  exact hts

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
