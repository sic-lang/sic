module

public import Sic.Core.Coinduction.Substitution
public import Sic.Core.Typing
import Sic.Core.Results.Substitution
import Sic.Core.Resumption.Substitution
import Sic.Core.Substitution.Nesting
import Sic.Core.Typing.Induction

/-!
# Lifted Substitutions of the Typing

This module proves that the judgments of typing and of equality of annex 15 of RFC 36 are stable
under the substitutions of the second order that a family of typed substitutions gives and that the
rules lift under their binders: a judgment in a context, substituted, holds in the context of the
substitution.
The renamings and the substitutions of the first order are two such families, whose stability
follows from this one, so that the proof by cases on the rules is written once.

A family gives the context of each of its substitutions well formed, the image of each second-order
variable, at arguments of its telescope, substituted, a term of its type, substituted, at these
arguments, equal at equal arguments, and the image of each variable a term of its type, substituted,
in the context lifted when it is well formed.
A family whose substitutions give each second-order variable a variable declared with its telescope
and its type, substituted, is one, by the rules `(var_X)` and `(var_X≡)`.
The proof is by the induction on the derivations, `Derivations.induction`, with the fields of
`Subst.Stable` as its motives.
Under the binders of a rule, the substitution is lifted, and the context extended by the type
substituted is well formed: the relation `Subst.Lifted` lifts a substitution under variables without
this condition, and the clause of the judgment `Σ ⊢ Γ` builds the context extended at the leaves of
the derivation, from the derivation of the context extended, which the rule `(ctx_x)` gives with a
derivation of its type, a subderivation substituted by the substitution before the lift.

ADE prove the weakening and the substitution apart, each by cases on the rules, and build the
context extended from the derivation of the type, which the rules of a binder do not always have, by
a well-founded recursion on the sizes of the derivations.
Here the induction is on the derivations.
-/

@[expose] public section

namespace Sic.Core

variable {sig : Signature} {k : Nat}

/-- A substitution `θ` of the family `Base`, lifted under variables, whose contexts are extended by
a type and by the type substituted, without the condition that the context extended be well formed,
which the leaves of a derivation in the context extended give.
The substitution is lifted as the substitutions of the rules are, so that the judgments under the
binders of a rule hold at the substitution of the rule without conversion.
It has the constructor [`lift`][ADE] of its counterpart in ADE.

ADE: [`_∷_⊇_`][ADE], in `Definition/Typed/Weakening.agda`. -/
inductive Subst.Lifted (Base : ∀ {Γ Δ : Scope}, Context k Γ → Subst k Γ Δ → Context k Δ → Prop) :
    {Γ Δ : Scope} → Context k Γ → Subst k Γ Δ → Context k Δ → Prop where
  /-- A substitution of the family. -/
  | base {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
      (h : Base ctx' @θ ctx) : Lifted @Base ctx' @θ ctx
  /-- A lifted substitution, lifted under a variable. -/
  | var {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
      (A : Term k Δ) (h : Lifted @Base ctx' @θ ctx) :
      Lifted @Base (ctx'.var (A.subst θ)) (Subst.lift θ) (ctx.var A)

/-- What a family `Base` of substitutions gives for the typing to be stable under them. -/
structure Subst.Liftable (sig : Signature)
    (Base : ∀ {Γ Δ : Scope}, Context k Γ → Subst k Γ Δ → Context k Δ → Prop) : Prop where
  /-- The context of a substitution of the family is well formed. -/
  wfCtx : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ},
    Base ctx' @θ ctx → WfCtx sig ctx'
  /-- The image of a second-order variable by a lifted substitution, at arguments of its telescope,
  substituted, is a term of its type, substituted, at these arguments. -/
  secondOrder : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
    {ps : List Parameter} {ψ : ResultOwnership Grading.Grade ps.length}
    {X : Var Δ (.secondOrder ps ψ)}
    {Θ : Telescope k Δ ps} {A : Term k (Δ.extend ps.length)} {ts : Args k Γ ps},
    Subst.Lifted @Base ctx' @θ ctx → ctx.SecondOrderIn X Θ A → HasArgs sig ctx' ts (Θ.subst θ) →
      HasType sig ctx' ((θ X).instantiate ts) ((A.subst (Subst.liftN _ θ)).instantiate ts)
  /-- The images of a second-order variable by a lifted substitution, at equal arguments of its
  telescope, substituted, are equal at its type, substituted, at the first arguments. -/
  eqSecondOrder : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
    {ps : List Parameter} {ψ : ResultOwnership Grading.Grade ps.length}
    {X : Var Δ (.secondOrder ps ψ)}
    {Θ : Telescope k Δ ps} {A : Term k (Δ.extend ps.length)} {ts us : Args k Γ ps},
    Subst.Lifted @Base ctx' @θ ctx → ctx.SecondOrderIn X Θ A → EqArgs sig ctx' ts us (Θ.subst θ) →
      EqTerm sig ctx' ((θ X).instantiate ts) ((θ X).instantiate us)
        ((A.subst (Subst.liftN _ θ)).instantiate ts)
  /-- The image of a variable by a lifted substitution is a term of its type, substituted, when the
  context of the substitution is well formed. -/
  varIn : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
    {x : Var Δ .var} {A : Term k Δ},
    Subst.Lifted @Base ctx' @θ ctx → ctx.VarIn x A → WfCtx sig ctx' →
      HasType sig ctx' ((Term.var₀ x).subst θ) (A.subst θ)
  /-- A substitution of the family gives each variable an abstraction that, renamed, instantiates
  injectively, so that it keeps the tests of the rule `(coind)`. -/
  injective : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ},
    Base ctx' @θ ctx → Subst.Injective θ

variable {Base : ∀ {Γ Δ : Scope}, Context k Γ → Subst k Γ Δ → Context k Δ → Prop}

theorem Subst.Lifted.append {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ}
    {ctx : Context k Δ} :
    {ps : List Parameter} → (Θ : Telescope k Δ ps) → Lifted @Base ctx' @θ ctx →
      Lifted @Base (ctx'.append (Θ.subst θ)) (Subst.liftN ps.length θ) (ctx.append Θ)
  | [], .nil, h => h
  | _ :: _, .cons _ _ A Θ, h => Subst.Lifted.append Θ (h.var A)

theorem Subst.Lifted.injective
    (hB : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ},
      Base ctx' @θ ctx → Subst.Injective θ)
    {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ} :
    Lifted @Base ctx' @θ ctx → Subst.Injective θ
  | .base h => hB h
  | .var _ h => Subst.Injective.lift (Subst.Lifted.injective hB h)

/-- Each second-order variable of a context is declared in it. -/
theorem Context.exists_secondOrderIn : {Γ : Scope} → (ctx : Context k Γ) →
    {ps : List Parameter} → {ψ : ResultOwnership Grading.Grade ps.length} →
    (X : Var Γ (.secondOrder ps ψ)) → ∃ Θ A, ctx.SecondOrderIn X Θ A
  | _, .var ctx _, _, _, .succ X =>
    let ⟨_, _, h⟩ := Context.exists_secondOrderIn ctx X
    ⟨_, _, .succVar h⟩
  | _, .secondOrder _ _ _ _, _, _, .zero => ⟨_, _, .zero⟩
  | _, .secondOrder ctx _ _ _, _, _, .succ X =>
    let ⟨_, _, h⟩ := Context.exists_secondOrderIn ctx X
    ⟨_, _, .succSecondOrder h⟩

theorem Subst.Lifted.secondOrderIn
    (hB : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
      {ps : List Parameter} {ψ : ResultOwnership Grading.Grade ps.length}
      {X : Var Δ (.secondOrder ps ψ)} {Θ : Telescope k Δ ps} {A : Term k (Δ.extend ps.length)},
      Base ctx' @θ ctx → ctx.SecondOrderIn X Θ A →
        ∃ Y, θ X = Var.eta Y ∧ ctx'.SecondOrderIn Y (Θ.subst θ) (A.subst (Subst.liftN _ θ)))
    {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ}
    {ctx : Context k Δ} {ps : List Parameter} {ψ : ResultOwnership Grading.Grade ps.length}
    {X : Var Δ (.secondOrder ps ψ)} {Θ : Telescope k Δ ps} {A : Term k (Δ.extend ps.length)} :
    Lifted @Base ctx' @θ ctx → ctx.SecondOrderIn X Θ A →
      ∃ Y, θ X = Var.eta Y ∧ ctx'.SecondOrderIn Y (Θ.subst θ) (A.subst (Subst.liftN _ θ))
  | .base h, hX => hB h hX
  | .var B h, .succVar hX => by
    obtain ⟨Y, hY, hYin⟩ := Subst.Lifted.secondOrderIn hB h hX
    refine ⟨Y.succ, ?_, ?_⟩
    · show Term.rename _ _ = _
      dsimp only
      rw [hY]
      exact Var.eta_rename Ren.weaken Y
    · rw [Telescope.subst_lift_rename_weaken, Term.subst_liftN_lift_rename_weaken]
      exact .succVar hYin

theorem Subst.Liftable.ofSecondOrderIn
    (wfCtx : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ},
      Base ctx' @θ ctx → WfCtx sig ctx')
    (secondOrderIn : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
      {ps : List Parameter} {ψ : ResultOwnership Grading.Grade ps.length}
      {X : Var Δ (.secondOrder ps ψ)} {Θ : Telescope k Δ ps} {A : Term k (Δ.extend ps.length)},
      Base ctx' @θ ctx → ctx.SecondOrderIn X Θ A →
        ∃ Y, θ X = Var.eta Y ∧ ctx'.SecondOrderIn Y (Θ.subst θ) (A.subst (Subst.liftN _ θ)))
    (varIn : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
      {x : Var Δ .var} {A : Term k Δ},
      Subst.Lifted @Base ctx' @θ ctx → ctx.VarIn x A → WfCtx sig ctx' →
        HasType sig ctx' ((Term.var₀ x).subst θ) (A.subst θ)) :
    Subst.Liftable sig @Base where
  wfCtx := wfCtx
  secondOrder := fun hθ hX hts => by
    obtain ⟨Y, hY, hYin⟩ := hθ.secondOrderIn secondOrderIn hX
    rw [hY, Var.eta_instantiate]
    exact .secondOrder hYin hts
  eqSecondOrder := fun hθ hX hts => by
    obtain ⟨Y, hY, hYin⟩ := hθ.secondOrderIn secondOrderIn hX
    rw [hY, Var.eta_instantiate, Var.eta_instantiate]
    exact .secondOrder hYin hts
  varIn := varIn
  injective := fun {_ _ _ _ ctx} hθ e y _ w us₁ us₂ eq => by
    cases e with
    | var =>
      cases us₁
      cases us₂
      rfl
    | secondOrder ps ψ =>
      obtain ⟨Θ, A, hX⟩ := ctx.exists_secondOrderIn y
      obtain ⟨Y, hY, _⟩ := secondOrderIn hθ hX
      exact Var.eta_instantiate_inj Y w (hY ▸ eq)

/-- A branch of the rule `(coind)` at telescopes substituted by `θ`, which are the same only if the
telescopes are, is a branch at the telescopes, substituted by `θ` lifted under its variables, in its
context lifted, and whose test of the results reflects that of the branch substituted. -/
theorem Subst.Lifted.coindBranch {Γ Δ : Scope} {ps' : List Parameter}
    {ctx' : Context k (Γ.extend 3)} {θ : Subst k Γ Δ} {ctx : Context k (Δ.extend 3)}
    (hθ : Subst.Lifted @Base ctx' (Subst.liftN 3 θ) ctx) (hinj : Subst.Injective θ)
    {Θ₁ Θ₂ : Telescope k (Δ.extend 2) ps'} {κs : List (Universe k)}
    {cb' : CoindBranch k Γ ps'.length}
    (hr : Θ₁.subst (Subst.liftN 2 θ) = Θ₂.subst (Subst.liftN 2 θ) → Θ₁ = Θ₂)
    (h : CoindBranch.Of ctx' (Θ₁.subst (Subst.liftN 2 θ)) (Θ₂.subst (Subst.liftN 2 θ)) κs cb') :
    ∃ (cb : CoindBranch k Δ ps'.length) (θcb : Subst k cb'.scope cb.scope),
      CoindBranch.Of ctx Θ₁ Θ₂ κs cb ∧ CoindBranch.SubstOf @θ cb' cb @θcb ∧
      Subst.Lifted @Base cb'.ctx @θcb cb.ctx ∧
      ∀ t : Term k ((Δ.extend 2).extend ps'.length),
        (t.subst (Subst.liftN _ (Subst.liftN 2 θ))).rename cb'.emb₁ =
            (t.subst (Subst.liftN _ (Subst.liftN 2 θ))).rename
              (fun x => cb'.emb₂ (Ren.liftN _ Ren.swap x)) →
          t.rename cb.emb₁ = t.rename (fun x => cb.emb₂ (Ren.liftN _ Ren.swap x)) := by
  have cast : ∀ {Ξ Ξ' : Scope} {c₁ c₂ : Context k Ξ'} {θ' : Subst k Ξ' Ξ} {c : Context k Ξ},
      c₁ = c₂ → Subst.Lifted @Base c₁ @θ' c → Subst.Lifted @Base c₂ @θ' c :=
    fun e h => e ▸ h
  have hw : ∀ {ps : List Parameter} (Θ : Telescope k (Δ.extend 2) ps),
      (Θ.rename Ren.weaken).subst (Subst.liftN 3 θ) =
        (Θ.subst (Subst.liftN 2 θ)).rename (Ren.weaken (e := .var)) :=
    fun Θ => Telescope.subst_lift_rename_weaken _ Θ
  cases h with
  | same e =>
    refine ⟨ctx.coindSame Θ₁, _, .same (hr e), Context.coindSame_substOf θ ctx Θ₁ ctx' _, ?_,
      Context.coindSame_rename_eq_of_subst hinj ctx Θ₁ ctx' _⟩
    exact cast (congrArg ctx'.append (hw Θ₁)) (hθ.append (Θ₁.rename Ren.weaken))
  | differ e =>
    refine ⟨ctx.coindDiffer Θ₁ Θ₂ κs, _, .differ fun h' => e (congrArg _ h'),
      Context.coindDiffer_substOf θ ctx Θ₁ Θ₂ κs ctx' _ _ κs, ?_,
      Context.coindDiffer_rename_eq_of_subst hinj ctx Θ₁ Θ₂ κs ctx' _ _ κs⟩
    refine cast ?_ ((((hθ.append (Θ₁.rename Ren.weaken)).append
      ((Θ₂.rename Ren.weaken).rename (Ren.weakenN ps'.length))).var _).var _)
    have hT : ∀ (Θ : Telescope k (Δ.extend 2) ps'),
        ((Θ.rename Ren.weaken).rename (Ren.weakenN ps'.length)).subst
            (Subst.liftN ps'.length (Subst.liftN 3 θ)) =
          ((Θ.subst (Subst.liftN 2 θ)).rename (Ren.weaken (e := .var))).rename
            (Ren.weakenN ps'.length) := fun Θ =>
      (Telescope.subst_rename_comm_of (fun x => Subst.liftN_weakenN _ _ x) _).trans
        (congrArg (Telescope.rename _) (hw Θ))
    have hpk : ∀ {Ξ : Scope} {ts ts' : Args k Ξ ps'} {Θ Θ' : Telescope k Ξ ps'}, ts = ts' →
        Θ = Θ' → Args.pack ts Θ κs (Telescope.packLevel κs .zero) =
          Args.pack ts' Θ' κs (Telescope.packLevel κs .zero) :=
      fun h₁ h₂ => h₁ ▸ h₂ ▸ rfl
    have hP : ∀ (Θ : Telescope k (Δ.extend 2) ps'),
        ((((Θ.rename Ren.weaken).pack κs (Telescope.packLevel κs .zero)).rename
            (fun x => Var.weakenN ps'.length (Var.weakenN ps'.length x))).subst
            (Subst.liftN ps'.length (Subst.liftN ps'.length (Subst.liftN 3 θ)))) =
          (((Θ.subst (Subst.liftN 2 θ)).rename (Ren.weaken (e := .var))).pack κs
            (Telescope.packLevel κs .zero)).rename
            (fun x => Var.weakenN ps'.length (Var.weakenN ps'.length x)) := fun Θ =>
      (Term.subst_rename_comm_of (θ₂ := Subst.liftN 3 θ)
        (α₂ := fun x => Var.weakenN ps'.length (Var.weakenN ps'.length x))
        (fun x => (Subst.liftN_weakenN _ _ _).trans
          ((congrArg (Term.rename _) (Subst.liftN_weakenN _ _ _)).trans
            (Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl) _))) _).trans
        (congrArg (Term.rename _) ((Telescope.pack_subst _ _ _ _).trans
          (congrArg (fun Θ => Telescope.pack Θ κs _) (hw Θ))))
    have hB₁ : ∀ (Θ : Telescope k (Δ.extend 2) ps'),
        (((Args.bound ps').pack ((Θ.rename Ren.weaken).rename (Ren.weakenN ps'.length)) κs
            (Telescope.packLevel κs .zero)).rename (Ren.weakenN ps'.length)).subst
            (Subst.liftN ps'.length (Subst.liftN ps'.length (Subst.liftN 3 θ))) =
          ((Args.bound ps').pack (((Θ.subst (Subst.liftN 2 θ)).rename
            (Ren.weaken (e := .var))).rename (Ren.weakenN ps'.length)) κs
            (Telescope.packLevel κs .zero)).rename (Ren.weakenN ps'.length) := fun Θ =>
      (Term.subst_liftN_rename_weakenN _ _ _).trans (congrArg (Term.rename _)
        ((Args.pack_subst _ _ _ _ _).trans (hpk (Args.bound_subst _ _) (hT Θ))))
    have hB₂ : ∀ (Θ : Telescope k (Δ.extend 2) ps'),
        ((Args.bound ps').pack (((Θ.rename Ren.weaken).rename (Ren.weakenN ps'.length)).rename
            (Ren.weakenN ps'.length)) κs (Telescope.packLevel κs .zero)).subst
            (Subst.liftN ps'.length (Subst.liftN ps'.length (Subst.liftN 3 θ))) =
          (Args.bound ps').pack ((((Θ.subst (Subst.liftN 2 θ)).rename
            (Ren.weaken (e := .var))).rename (Ren.weakenN ps'.length)).rename
            (Ren.weakenN ps'.length)) κs (Telescope.packLevel κs .zero) := fun Θ =>
      (Args.pack_subst _ _ _ _ _).trans (hpk (Args.bound_subst _ _)
        ((Telescope.subst_rename_comm_of (fun x => Subst.liftN_weakenN _ _ x) _).trans
          (congrArg (Telescope.rename _) (hT Θ))))
    have heq : ∀ {Ξ : Scope} {q : Quality} {l₀ : Level k} {A A' t t' u u' : Term k Ξ},
        A = A' → t = t' → u = u' → Term.equality q l₀ A t u = Term.equality q l₀ A' t' u' :=
      fun h₁ h₂ h₃ => h₁ ▸ h₂ ▸ h₃ ▸ rfl
    have htr : ∀ {Ξ : Scope} {S : Term k Ξ} {C : Term k (Ξ.extend 1)} {κ : Universe k}
        {V a a' b b' c c' : Term k Ξ}, a = a' → b = b' → c = c' →
        Term.transp S a b C κ V c = Term.transp S a' b' C κ V c' :=
      fun h₁ h₂ h₃ => h₁ ▸ h₂ ▸ h₃ ▸ rfl
    have hwk : ∀ {Ξ Ξ' : Scope} {θ' : Subst k Ξ' Ξ} {t : Term k Ξ} {t' : Term k Ξ'},
        t.subst θ' = t' → (t.rename (Ren.weaken (e := .var))).subst (Subst.lift θ') =
          t'.rename Ren.weaken :=
      fun h => (Term.subst_lift_rename_weaken _ _).trans (congrArg _ h)
    have hvar : ∀ {Ξ : Scope} {c c' : Context k Ξ} {A A' : Term k Ξ}, c = c' → A = A' →
        c.var A = c'.var A' :=
      fun h₁ h₂ => h₁ ▸ h₂ ▸ rfl
    have happ : ∀ {Ξ : Scope} {c c' : Context k Ξ} {Θ Θ' : Telescope k Ξ ps'}, c = c' →
        Θ = Θ' → c.append Θ = c'.append Θ' :=
      fun h₁ h₂ => h₁ ▸ h₂ ▸ rfl
    exact hvar (hvar (happ (congrArg ctx'.append (hw Θ₁)) (hT Θ₂)) (heq rfl (hP Θ₁) (hP Θ₂)))
      (heq (hwk (hP Θ₂)) (htr (hwk (hP Θ₁)) (hwk (hP Θ₂)) (hwk (hB₁ Θ₁))) (hwk (hB₂ Θ₂)))

/-- The context of the branches of a type of a block at an instance, at the arguments substituted,
is the context of the substitution, lifted under the parameters that vary and the two terms. -/
theorem Subst.Lifted.coindContext {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ}
    {ctx : Context k Δ} (hθ : Lifted @Base ctx' @θ ctx) {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grading.Grade}
    (hI : decl.AsMany qs ls ps) (as : InstanceArgs k Δ decl.scope) (D : Name) :
    Lifted @Base (hI.coindContext ctx' (as.subst θ) D)
      (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ)) (hI.coindContext ctx as D) := by
  have h := ((hθ.append (hI.varyingTelescope as)).var (hI.typeAt D as)).var
    ((hI.typeAt D as).rename Ren.weaken)
  rw [Term.subst_lift_rename_weaken, hI.typeAt_subst, hI.varyingTelescope_subst] at h
  exact h

/-- A branch of the rule at the arguments substituted is the substitution of a branch at the
arguments, whose results at the two terms are the same exactly when they are substituted. -/
theorem CoindBranchAt.subst_cases {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ}
    {ctx : Context k Δ} (hθ : Subst.Lifted @Base ctx' @θ ctx) {decl : TypeDeclaration}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grading.Grade}
    {hI : decl.AsMany qs ls ps} {as : InstanceArgs k Δ decl.scope}
    {As : Terms k ((Δ.extend decl.varyingParams.length).extend 2)}
    {κΘs : Nat → List (Universe k)}
    (hinj : Subst.Injective (Subst.liftN decl.varyingParams.length θ))
    {motive : CoindBranchAt ctx' hI (as.subst θ)
      (As.subst (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ))) κΘs → Prop}
    (h : ∀ (c : decl.CoindCase hI.inst)
      (A₀ : Term k ((Δ.extend decl.varyingParams.length).extend 2)), As.get c.j = some A₀ →
      ∀ (cb : CoindBranch k (Δ.extend decl.varyingParams.length) c.ps₁.length),
      CoindBranch.Of ((hI.coindContext ctx as c.T'.name).var A₀)
        (hI.coindTelescope c as (.succ .zero)) (hI.coindTelescope c as .zero) (κΘs c.i) cb →
      ∀ (cb' : CoindBranch k (Γ.extend decl.varyingParams.length) c.ps₁.length)
      (θcb : Subst k cb'.scope cb.scope) hA hcb',
      CoindBranch.SubstOf (Subst.liftN decl.varyingParams.length θ) cb' cb θcb →
      Subst.Lifted @Base cb'.ctx θcb cb.ctx →
      ((hI.coindResult c (as.subst θ) (.succ .zero)).rename cb'.emb₁ =
          (hI.coindResult c (as.subst θ) .zero).rename cb'.emb₂ ↔
        (hI.coindResult c as (.succ .zero)).rename cb.emb₁ =
          (hI.coindResult c as .zero).rename cb.emb₂) →
      motive ⟨c, A₀.subst (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ)), hA, cb',
        hcb'⟩)
    (b' : CoindBranchAt ctx' hI (as.subst θ)
      (As.subst (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ))) κΘs) :
    motive b' := by
  obtain ⟨c, A', hA', cb', hcb'⟩ := b'
  obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_subst_inv _ hA'
  have hcb₀ := hcb'
  erw [← hI.coindTelescope_subst θ c as (.succ .zero) (.succ .zero) rfl,
    ← hI.coindTelescope_subst θ c as .zero .zero rfl] at hcb₀
  obtain ⟨cb, θcb, hcb, hS, hLcb, hr⟩ := Subst.Lifted.coindBranch
    ((hθ.coindContext hI as c.T'.name).var A₀) hinj
    (c.hd.coindTelescope_eq_of_subst _ c.T'.name qs ls ps _ hinj) hcb₀
  refine h c A₀ hA₀ cb hcb cb' θcb hA' hcb' hS hLcb ⟨fun e => ?_, fun e => ?_⟩
  · simp only [TypeDeclaration.AsMany.coindResult, ← InstanceArgs.boundVarying_subst] at e ⊢
    exact c.hd.coindResult_rename_eq_of_subst _ c.T'.name qs ls ps _ hr e
  · exact (congrArg (Term.rename _)
      (hI.coindResult_subst θ c as (.succ .zero) (.succ .zero) rfl)).symm.trans
      ((hS.emb₁_subst _).symm.trans ((congrArg (Term.subst θcb) e).trans
        ((hS.emb₂_subst _).trans (congrArg (Term.rename _)
          (hI.coindResult_subst θ c as .zero .zero rfl)))))

/-- The judgments in a context are stable under the lifted substitutions of a family.

ADE: [`wk`][ADE], in `Definition/Typed/Weakening.agda`.

ADE: [`wkEq`][ADE], in `Definition/Typed/Weakening.agda`.

ADE: [`wkTerm`][ADE], in `Definition/Typed/Weakening.agda`.

ADE: [`wkEqTerm`][ADE], in `Definition/Typed/Weakening.agda`.

ADE: [`subst-⊢`][ADE], in `Definition/Typed/Substitution/Primitive/Primitive.agda`.

ADE: [`subst-⊢≡`][ADE], in `Definition/Typed/Substitution/Primitive/Primitive.agda`.

ADE: [`subst-⊢∷`][ADE], in `Definition/Typed/Substitution/Primitive/Primitive.agda`.

ADE: [`subst-⊢≡∷`][ADE], in `Definition/Typed/Substitution/Primitive/Primitive.agda`. -/
structure Subst.Stable (sig : Signature)
    (Base : ∀ {Γ Δ : Scope}, Context k Γ → Subst k Γ Δ → Context k Δ → Prop) : Prop where
  /-- A type, substituted, is a type. -/
  wfType : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
    {A : Term k Δ},
    WfType sig ctx A → Lifted @Base ctx' @θ ctx → WfType sig ctx' (A.subst θ)
  /-- Equal types, substituted, are equal. -/
  eqType : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
    {A B : Term k Δ},
    EqType sig ctx A B → Lifted @Base ctx' @θ ctx → EqType sig ctx' (A.subst θ) (B.subst θ)
  /-- A term of a type, substituted, is a term of the type, substituted. -/
  hasType : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
    {t A : Term k Δ},
    HasType sig ctx t A → Lifted @Base ctx' @θ ctx → HasType sig ctx' (t.subst θ) (A.subst θ)
  /-- Equal terms of a type, substituted, are equal at the type, substituted. -/
  eqTerm : ∀ {Γ Δ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
    {t u A : Term k Δ},
    EqTerm sig ctx t u A → Lifted @Base ctx' @θ ctx →
      EqTerm sig ctx' (t.subst θ) (u.subst θ) (A.subst θ)
  /-- Arguments of a telescope, substituted, are arguments of the telescope, substituted. -/
  hasArgs : ∀ {Γ Δ : Scope} {ps : List Parameter} {ctx' : Context k Γ} {θ : Subst k Γ Δ}
    {ctx : Context k Δ} {ts : Args k Δ ps} {Θ : Telescope k Δ ps},
    HasArgs sig ctx ts Θ → Lifted @Base ctx' @θ ctx → HasArgs sig ctx' (ts.subst θ) (Θ.subst θ)
  /-- Equal arguments of a telescope, substituted, are equal arguments of the telescope,
  substituted. -/
  eqArgs : ∀ {Γ Δ : Scope} {ps : List Parameter} {ctx' : Context k Γ} {θ : Subst k Γ Δ}
    {ctx : Context k Δ} {ts us : Args k Δ ps} {Θ : Telescope k Δ ps},
    EqArgs sig ctx ts us Θ → Lifted @Base ctx' @θ ctx →
      EqArgs sig ctx' (ts.subst θ) (us.subst θ) (Θ.subst θ)
  /-- Arguments of an instance, substituted, are arguments of its parameters. -/
  hasInstanceArgs : ∀ {Γ Δ Ψ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
    {as : InstanceArgs k Δ Ψ} {params : Context k Ψ},
    HasInstanceArgs sig ctx as params → Lifted @Base ctx' @θ ctx →
      HasInstanceArgs sig ctx' (as.subst θ) params
  /-- Equal arguments of instances, substituted, are equal arguments of the parameters. -/
  eqInstanceArgs : ∀ {Γ Δ Ψ : Scope} {ctx' : Context k Γ} {θ : Subst k Γ Δ} {ctx : Context k Δ}
    {as₁ as₂ : InstanceArgs k Δ Ψ} {params : Context k Ψ},
    EqInstanceArgs sig ctx as₁ as₂ params → Lifted @Base ctx' @θ ctx →
      EqInstanceArgs sig ctx' (as₁.subst θ) (as₂.subst θ) params
  /-- A telescope in a sort, substituted, is in the sort. -/
  wfTelescope : ∀ {Γ Δ : Scope} {ps : List Parameter} {ctx' : Context k Γ} {θ : Subst k Γ Δ}
    {ctx : Context k Δ} {Θ : Telescope k Δ ps} {κ : Universe k},
    WfTelescope sig ctx Θ κ → Lifted @Base ctx' @θ ctx → WfTelescope sig ctx' (Θ.subst θ) κ
  /-- A telescope in sorts, substituted, is in the sorts. -/
  wfTelescopeSorts : ∀ {Γ Δ : Scope} {ps : List Parameter} {ctx' : Context k Γ}
    {θ : Subst k Γ Δ} {ctx : Context k Δ} {Θ : Telescope k Δ ps} {κs : List (Universe k)}
    {l : Level k}, WfTelescopeSorts sig ctx Θ κs l → Lifted @Base ctx' @θ ctx →
      WfTelescopeSorts sig ctx' (Θ.subst θ) κs l
  /-- Equal telescopes in a sort, substituted, are equal in the sort. -/
  eqTelescope : ∀ {Γ Δ : Scope} {ps : List Parameter} {ctx' : Context k Γ} {θ : Subst k Γ Δ}
    {ctx : Context k Δ} {Θ₁ Θ₂ : Telescope k Δ ps} {κ : Universe k},
    EqTelescope sig ctx Θ₁ Θ₂ κ → Lifted @Base ctx' @θ ctx →
      EqTelescope sig ctx' (Θ₁.subst θ) (Θ₂.subst θ) κ

/-- ADE: [`wk`][ADE], in `Definition/Typed/Weakening.agda`.

ADE: [`wkEq`][ADE], in `Definition/Typed/Weakening.agda`.

ADE: [`wkTerm`][ADE], in `Definition/Typed/Weakening.agda`.

ADE: [`wkEqTerm`][ADE], in `Definition/Typed/Weakening.agda`.

ADE: [`subst-⊢`][ADE], in `Definition/Typed/Substitution/Primitive/Primitive.agda`.

ADE: [`subst-⊢≡`][ADE], in `Definition/Typed/Substitution/Primitive/Primitive.agda`.

ADE: [`subst-⊢∷`][ADE], in `Definition/Typed/Substitution/Primitive/Primitive.agda`.

ADE: [`subst-⊢≡∷`][ADE], in `Definition/Typed/Substitution/Primitive/Primitive.agda`. -/
theorem Subst.Liftable.stable (hB : Subst.Liftable sig @Base) : Subst.Stable sig @Base := by
  suffices H : Derivations.Conclusion
      (wfCtx := fun sig {k Δ} ctx _ => ∀ {Base Γ ctx'} {θ : Subst k Γ Δ},
        Subst.Liftable sig @Base → Subst.Lifted @Base ctx' @θ ctx → WfCtx sig ctx')
      (wfType := fun sig {k Δ} ctx A _ => ∀ {Base Γ ctx'} {θ : Subst k Γ Δ},
        Subst.Liftable sig @Base → Subst.Lifted @Base ctx' @θ ctx → WfType sig ctx' (A.subst θ))
      (eqType := fun sig {k Δ} ctx A B _ => ∀ {Base Γ ctx'} {θ : Subst k Γ Δ},
        Subst.Liftable sig @Base → Subst.Lifted @Base ctx' @θ ctx →
          EqType sig ctx' (A.subst θ) (B.subst θ))
      (hasType := fun sig {k Δ} ctx t A _ => ∀ {Base Γ ctx'} {θ : Subst k Γ Δ},
        Subst.Liftable sig @Base → Subst.Lifted @Base ctx' @θ ctx →
          HasType sig ctx' (t.subst θ) (A.subst θ))
      (eqTerm := fun sig {k Δ} ctx t u A _ => ∀ {Base Γ ctx'} {θ : Subst k Γ Δ},
        Subst.Liftable sig @Base → Subst.Lifted @Base ctx' @θ ctx →
          EqTerm sig ctx' (t.subst θ) (u.subst θ) (A.subst θ))
      (hasArgs := fun sig {k Δ _} ctx ts Θ _ => ∀ {Base Γ ctx'} {θ : Subst k Γ Δ},
        Subst.Liftable sig @Base → Subst.Lifted @Base ctx' @θ ctx →
          HasArgs sig ctx' (ts.subst θ) (Θ.subst θ))
      (eqArgs := fun sig {k Δ _} ctx ts us Θ _ => ∀ {Base Γ ctx'} {θ : Subst k Γ Δ},
        Subst.Liftable sig @Base → Subst.Lifted @Base ctx' @θ ctx →
          EqArgs sig ctx' (ts.subst θ) (us.subst θ) (Θ.subst θ))
      (hasInstanceArgs := fun sig {k Δ _} ctx as params _ => ∀ {Base Γ ctx'} {θ : Subst k Γ Δ},
        Subst.Liftable sig @Base → Subst.Lifted @Base ctx' @θ ctx →
          HasInstanceArgs sig ctx' (as.subst θ) params)
      (eqInstanceArgs := fun sig {k Δ _} ctx as₁ as₂ params _ =>
        ∀ {Base Γ ctx'} {θ : Subst k Γ Δ},
          Subst.Liftable sig @Base → Subst.Lifted @Base ctx' @θ ctx →
            EqInstanceArgs sig ctx' (as₁.subst θ) (as₂.subst θ) params)
      (wfTelescope := fun sig {k Δ _} ctx Θ κ _ => ∀ {Base Γ ctx'} {θ : Subst k Γ Δ},
        Subst.Liftable sig @Base → Subst.Lifted @Base ctx' @θ ctx →
          WfTelescope sig ctx' (Θ.subst θ) κ)
      (wfTelescopeSorts := fun sig {k Δ _} ctx Θ κs l _ => ∀ {Base Γ ctx'} {θ : Subst k Γ Δ},
        Subst.Liftable sig @Base → Subst.Lifted @Base ctx' @θ ctx →
          WfTelescopeSorts sig ctx' (Θ.subst θ) κs l)
      (eqTelescope := fun sig {k Δ _} ctx Θ₁ Θ₂ κ _ => ∀ {Base Γ ctx'} {θ : Subst k Γ Δ},
        Subst.Liftable sig @Base → Subst.Lifted @Base ctx' @θ ctx →
          EqTelescope sig ctx' (Θ₁.subst θ) (Θ₂.subst θ) κ) from
    ⟨fun h => H.wfType h hB, fun h => H.eqType h hB, fun h => H.hasType h hB,
      fun h => H.eqTerm h hB, fun h => H.hasArgs h hB, fun h => H.eqArgs h hB,
      fun h => H.hasInstanceArgs h hB, fun h => H.eqInstanceArgs h hB,
      fun h => H.wfTelescope h hB, fun h => H.wfTelescopeSorts h hB,
      fun h => H.eqTelescope h hB⟩
  apply Derivations.induction
  case wfCtx_empty =>
    refine fun h h_ih => fun hL hθ => ?_
    cases hθ with
    | base hθ => exact hL.wfCtx hθ
  case wfCtx_var =>
    refine fun h h_ih => fun hL hθ => ?_
    cases hθ with
    | base hθ => exact hL.wfCtx hθ
    | var _ hθ => exact .var (h_ih hL hθ)
  case wfCtx_secondOrder =>
    refine fun h h_ih => fun hL hθ => ?_
    cases hθ with
    | base hθ => exact hL.wfCtx hθ
  case wfType_univType => exact fun h h_ih => fun hL hθ => .univType (h_ih hL hθ)
  case wfType_propType => exact fun h h_ih => fun hL hθ => .propType (h_ih hL hθ)
  case eqType_refl => exact fun h h_ih => fun hL hθ => .refl (h_ih hL hθ)
  case eqType_symm => exact fun h h_ih => fun hL hθ => .symm (h_ih hL hθ)
  case eqType_trans =>
    exact fun h₁ h₂ h₁_ih h₂_ih => fun hL hθ =>
      .trans (h₁_ih hL hθ) (h₂_ih hL hθ)
  case eqType_univType => exact fun h h_ih => fun hL hθ => .univType (h_ih hL hθ)
  case eqType_propType => exact fun h h_ih => fun hL hθ => .propType (h_ih hL hθ)
  case hasType_var => exact fun hctx hx hctx_ih => fun hL hθ => hL.varIn hθ hx (hctx_ih hL hθ)
  case hasType_secondOrder =>
    refine fun hX hts hts_ih => fun hL hθ => ?_
    rw [Term.subst, Term.instantiate_subst]
    exact hL.secondOrder hθ hX (hts_ih hL hθ)
  case hasType_const =>
    refine fun hctx h hqp hl hctx_ih => fun hL hθ => ?_
    rw [Signature.instanceType, Term.weakenClosed_subst]
    exact .const (hctx_ih hL hθ) h hqp hl
  case hasType_univ => exact fun hctx hctx_ih => fun hL hθ => .univ (hctx_ih hL hθ)
  case hasType_prop => exact fun hctx hctx_ih => fun hL hθ => .prop (hctx_ih hL hθ)
  case hasType_inst =>
    exact fun h hI hadm has has_ih => fun hL hθ =>
      .inst h hI hadm (has_ih hL hθ)
  case hasType_equality =>
    exact fun hA ht hu hA_ih ht_ih hu_ih => fun hL hθ =>
      .equality (hA_ih hL hθ) (ht_ih hL hθ) (hu_ih hL hθ)
  case hasType_reflProof =>
    exact fun hA ht hA_ih ht_ih => fun hL hθ =>
      .reflProof (hA_ih hL hθ) (ht_ih hL hθ)
  case hasType_transp =>
    intro sig k Δ ctx s l κ A t₁ t₂ t u C hA ht₁ ht₂ hC ht hu hA_ih ht₁_ih ht₂_ih hC_ih ht_ih hu_ih
      Base Γ ctx' θ hL hθ
    have hu' := hu_ih hL hθ
    rw [Term.subst_subst₀_of (Subst₀.Swaps.single t₁ θ)] at hu'
    rw [Term.subst_subst₀_of (Subst₀.Swaps.single t₂ θ)]
    exact .transp (hA_ih hL hθ) (ht₁_ih hL hθ) (ht₂_ih hL hθ) (hC_ih hL (hθ.var _))
      (ht_ih hL hθ) hu'
  case hasType_propExt =>
    refine fun hA hB ht hu hA_ih hB_ih ht_ih hu_ih => fun hL hθ => ?_
    have ht' := ht_ih hL (hθ.var _)
    have hu' := hu_ih hL (hθ.var _)
    rw [Term.subst_lift_rename_weaken] at ht' hu'
    exact .propExt (hA_ih hL hθ) (hB_ih hL hθ) ht' hu'
  case hasType_coind =>
    intro sig k Δ ctx decl D T qs ls ps as l' t₁ t₂ t As gs h' A κs κΘs h hI hadm hpre has hh
      hA hAl hAt ht₁ ht₂ ht hΘt hgl hgs hgsB hBt hBt₂ hgt hgtB hgr hgrB has_ih hAt_ih ht₁_ih
      ht₂_ih ht_ih hΘt_ih hBt_ih hBt₂_ih hgt_ih hgtB_ih hgr_ih hgrB_ih Base Γ ctx' θ hL hθ
    -- The substitution lifted under the parameters that vary, in the contexts extended by them.
    have hθV := hθ.append (hI.varyingTelescope as)
    have hinj : Subst.Injective (Subst.liftN decl.varyingParams.length θ) :=
      Subst.Injective.liftN _ (Subst.Lifted.injective (fun h => hL.injective h) hθ)
    have hρ : ∀ {a} (x : Var Δ a), Subst.liftN decl.varyingParams.length θ
        (Ren.weakenN decl.varyingParams.length x) =
          (θ x).rename (Ren.liftN _ (Ren.weakenN decl.varyingParams.length)) :=
      fun x => Subst.liftN_weakenN _ θ x
    have hB := InstanceArgs.boundVarying_subst θ decl.varying as
    have hVt := hI.varyingTelescope_subst θ as
    have ht' := ht_ih hL hθ
    rw [Term.relationAt_subst, ← InstanceArgs.varying_subst] at ht'
    rw [Term.subst]
    generalize hgV : ctx'.append ((hI.varyingTelescope as).subst θ) =
      ctxV' at *
    -- The telescopes, the results and the observations of a destructor, substituted.
    have eΘ := fun {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
        {B : Term decl.levels (Ξ.extend ps₁.length)}
        {ψ : ResultOwnership Grading.Grade ps₁.length}
        {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
        {p q ς : Grading.Grade} (hd : (T'.body hI.inst).Pos d p q ς Ξ Θ B ψ)
        (x : Var ((Δ.extend decl.varyingParams.length).extend 2) .var)
        (x' : Var ((Γ.extend decl.varyingParams.length).extend 2) .var)
        (hx : (Term.var₀ x).subst (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ)) =
          Term.var₀ x') =>
      hd.coindTelescope_subst hI.levelSubst T'.name qs ls ps (as.boundVarying decl.varying) x
        (Subst.liftN decl.varyingParams.length θ) x' hx
    have eB := fun {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
        {B : Term decl.levels (Ξ.extend ps₁.length)}
        {ψ : ResultOwnership Grading.Grade ps₁.length}
        {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
        {p q ς : Grading.Grade} (hd : (T'.body hI.inst).Pos d p q ς Ξ Θ B ψ)
        (x : Var ((Δ.extend decl.varyingParams.length).extend 2) .var)
        (x' : Var ((Γ.extend decl.varyingParams.length).extend 2) .var)
        (hx : (Term.var₀ x).subst (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ)) =
          Term.var₀ x') =>
      hd.coindResult_subst hI.levelSubst T'.name qs ls ps (as.boundVarying decl.varying) x
        (Subst.liftN decl.varyingParams.length θ) x' hx
    have eo : ∀ (D' d : Name) (ps₁ : List Parameter)
        (x : Var ((Δ.extend decl.varyingParams.length).extend 2) .var)
        (x' : Var ((Γ.extend decl.varyingParams.length).extend 2) .var),
        (Term.var₀ x).subst (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ))
          = Term.var₀ x' →
        ((Term.var₀ x : Term k ((Δ.extend decl.varyingParams.length).extend 2)).observation D' qs
          ls ps ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁).subst
            (Subst.liftN ps₁.length (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ))) =
        (Term.var₀ x' : Term k ((Γ.extend decl.varyingParams.length).extend 2)).observation D'
          qs ls ps (((as.boundVarying decl.varying).subst
            (Subst.liftN decl.varyingParams.length θ)).rename (Ren.weakenN 2)) d ps₁ :=
              fun D' d ps₁ x x' hx => by
      rw [Term.observation_subst, InstanceArgs.subst_liftN_rename_weakenN, hx]
    have hL2 : ∀ (T' : CodataType decl.sorts decl.grades decl.levels decl.scope),
        Subst.Lifted @Base
          ((ctxV'.var (hI.typeAt T'.name (as.subst θ))).var
            ((hI.typeAt T'.name (as.subst θ)).rename Ren.weaken))
          (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ))
          (((ctx.append (hI.varyingTelescope as)).var (hI.typeAt T'.name as)).var
            ((hI.typeAt T'.name as).rename Ren.weaken)) := fun T' => by
      have h₂ := (hθV.var (hI.typeAt T'.name as)).var ((hI.typeAt T'.name as).rename Ren.weaken)
      rw [Term.subst_lift_rename_weaken, hI.typeAt_subst] at h₂
      exact h₂
    have hL3 : ∀ (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (A₀ : Term k ((Δ.extend decl.varyingParams.length).extend 2)),
        Subst.Lifted @Base
          (((ctxV'.var (hI.typeAt T'.name (as.subst θ))).var
            ((hI.typeAt T'.name (as.subst θ)).rename Ren.weaken)).var
            (A₀.subst (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ))))
          (Subst.liftN 3 (Subst.liftN decl.varyingParams.length θ))
          ((((ctx.append (hI.varyingTelescope as)).var (hI.typeAt T'.name as)).var
            ((hI.typeAt T'.name as).rename Ren.weaken)).var A₀) :=
      fun T' A₀ => (hL2 T').var A₀
    have cast : ∀ {Ψ : Scope} {c c' : Context k Ψ} {t t' B B' : Term k Ψ},
        HasType sig c t B → c = c' → t = t' → B = B' → HasType sig c' t' B' :=
      fun h e₀ e₁ e₂ => e₀ ▸ e₁ ▸ e₂ ▸ h
    -- The branch of a destructor at the telescopes substituted.
    have hbranch := fun {i : Nat} {T' : CodataType decl.sorts decl.grades decl.levels decl.scope}
        {d : Name} {p q ς : Grading.Grade} {ps₁ : List Parameter} {Ξ : Scope}
        {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
        {ψ : ResultOwnership Grading.Grade ps₁.length}
        (A₀ : Term k ((Δ.extend decl.varyingParams.length).extend 2))
        (hd : (T'.body hI.inst).Pos d p q ς Ξ Θ B ψ)
        {cb' : CoindBranch k (Γ.extend decl.varyingParams.length) ps₁.length}
        (hcb' : CoindBranch.Of
          (((ctxV'.var (hI.typeAt T'.name (as.subst θ))).var
            ((hI.typeAt T'.name (as.subst θ)).rename Ren.weaken)).var
              (A₀.subst (Subst.liftN 2 (Subst.liftN decl.varyingParams.length θ))))
          (hd.coindTelescope hI.levelSubst T'.name qs ls ps
            ((as.boundVarying decl.varying).subst
              (Subst.liftN decl.varyingParams.length θ)) (.succ .zero))
          (hd.coindTelescope hI.levelSubst T'.name qs ls ps
            ((as.boundVarying decl.varying).subst
              (Subst.liftN decl.varyingParams.length θ)) .zero) (κΘs i)
          cb') =>
      Subst.Lifted.coindBranch (hL3 T' A₀) hinj
        (hd.coindTelescope_eq_of_subst hI.levelSubst T'.name qs ls ps
          (as.boundVarying decl.varying) hinj)
        ((eΘ hd (.succ .zero) (.succ .zero) rfl) ▸ (eΘ hd .zero .zero rfl) ▸ hcb')
    -- The tests of the results at the branch substituted and at the branch.
    have htest := fun {T' : CodataType decl.sorts decl.grades decl.levels decl.scope}
        {d : Name} {p q ς : Grading.Grade} {ps₁ : List Parameter} {Ξ : Scope}
        {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
        {ψ : ResultOwnership Grading.Grade ps₁.length}
        (hd : (T'.body hI.inst).Pos d p q ς Ξ Θ B ψ)
        {cb' : CoindBranch k (Γ.extend decl.varyingParams.length) ps₁.length}
        {cb : CoindBranch k (Δ.extend decl.varyingParams.length) ps₁.length}
        {θcb : Subst k cb'.scope cb.scope}
        (hS : CoindBranch.SubstOf (@Subst.liftN k _ _ decl.varyingParams.length @θ) cb' cb @θcb)
        (e : (hd.coindResult hI.levelSubst T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ =
          (hd.coindResult hI.levelSubst T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂) =>
      (congrArg (Term.rename _) (eB hd (.succ .zero) (.succ .zero) rfl)).symm.trans
        ((hS.emb₁_subst _).symm.trans ((congrArg (Term.subst θcb) e).trans
          ((hS.emb₂_subst _).trans (congrArg (Term.rename _) (eB hd .zero .zero rfl)))))
    refine .coind (l' := l') (κs := κs) (κΘs := κΘs) h hI hadm ?_ (has_ih hL hθ) hh
      (Terms.get_subst _ hA) ((Terms.length_subst _ As).trans hAl) ?_ (ht₁_ih hL hθ)
      (ht₂_ih hL hθ) ht' ?_ ((DestructorBranches.length_subst _ gs).trans hgl) ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_
    all_goals try rw [← hB]
    all_goals try rw [← hVt, hgV]
    · rintro ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, hi, hne⟩
      exact hpre ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, hi, fun e =>
        hne ((eΘ hd _ _ rfl).symm.trans ((congrArg _ e).trans (eΘ hd _ _ rfl)))⟩
    · intro j T' A' hj hA'
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_subst_inv _ hA'
      exact hAt_ih j T' A₀ hj hA₀ hL (hL2 T')
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ hi hd hne
      have ih := hΘt_ih i j T' d p q ς ps₁ Ξ Θ B ψ hi hd (fun e =>
        hne ((eΘ hd _ _ rfl).symm.trans ((congrArg _ e).trans (eΘ hd _ _ rfl)))) hL (hL2 T')
      exact (eΘ hd (.succ .zero) (.succ .zero) rfl) ▸ ih
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' hi hA' hd hcb' he
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_subst_inv _ hA'
      obtain ⟨cb, θcb, hcb, hS, -, hr⟩ := hbranch A₀ hd hcb'
      obtain ⟨g, hg⟩ := hgs i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb hi hA₀ hd hcb
        (hd.coindResult_rename_eq_of_subst _ T'.name qs ls ps (as.boundVarying decl.varying) hr he)
      cases hS
      exact ⟨_, DestructorBranches.get_subst _ hg⟩
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' hi hA' hd hcb' hne
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_subst_inv _ hA'
      obtain ⟨cb, θcb, hcb, hS, -, -⟩ := hbranch A₀ hd hcb'
      obtain ⟨g, hg⟩ := hgsB i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb hi hA₀ hd hcb fun e =>
        hne (htest hd hS e)
      cases hS
      exact ⟨_, DestructorBranches.get_subst _ hg⟩
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' hi hA' hd hcb' hn
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_subst_inv _ hA'
      obtain ⟨cb, θcb, hcb, hS, hLcb, -⟩ := hbranch A₀ hd hcb'
      have ih := hBt_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb hi hA₀ hd hcb hn hL hLcb
      exact cast ih rfl ((hS.emb₁_subst _).trans (congrArg (Term.rename _)
        (eB hd (.succ .zero) (.succ .zero) rfl))) rfl
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' hi hA' hd hcb' hn hne
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_subst_inv _ hA'
      obtain ⟨cb, θcb, hcb, hS, hLcb, -⟩ := hbranch A₀ hd hcb'
      have ih := hBt₂_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ cb hi hA₀ hd hcb hn
        (fun e => hne (htest hd hS e)) hL hLcb
      exact cast ih rfl ((hS.emb₂_subst _).trans (congrArg (Term.rename _)
        (eB hd .zero .zero rfl))) rfl
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' g hi hA' hd hcb' hn heq hg
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_subst_inv _ hA'
      obtain ⟨cb, θcb, hcb, hS, hLcb, hr⟩ := hbranch A₀ hd hcb'
      have hS₀ := hS
      cases hS with
      | mk hren _ _ =>
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv _ hg
        have ih := hgt_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ _ _ hi hA₀ hd hcb hn
          (hd.coindResult_rename_eq_of_subst _ T'.name qs ls ps (as.boundVarying decl.varying) hr
            heq) hg₀ hL hLcb
        exact cast ih rfl (Term.subst_rename_comm_of hren g₀)
          ((hS₀.obsEq_subst _ _ _ _).trans (congr (congr (congrArg
            (CoindBranch.obsEq _ _) (eB hd _ _ rfl)) (eo _ _ _ _ _ rfl)) (eo _ _ _ _ _ rfl)))
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' cb' g hi hA' hd hcb' hn hne hg
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_subst_inv _ hA'
      obtain ⟨cb, θcb, hcb, hS, hLcb, -⟩ := hbranch A₀ hd hcb'
      have hS₀ := hS
      cases hS with
      | mk hren _ _ =>
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv _ hg
        have ih := hgtB_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ _ _ hi hA₀ hd hcb hn
          (fun e => hne (htest hd hS₀ e)) hg₀ hL (hLcb.var _)
        exact cast ih (congrArg (Context.var _) ((hS₀.resultEq_subst _ _ _).trans
            (congr (congrArg (CoindBranch.resultEq _ _) (eB hd _ _ rfl)) (eB hd _ _ rfl))))
          (Term.subst_rename_comm_of (CoindBranch.SubstOf.castRen_var hren) g₀)
          ((hS₀.castEq_subst _ _ _ _ _).trans (congr (congr (congr (congrArg
            (CoindBranch.castEq _ _) (eB hd _ _ rfl)) (eB hd _ _ rfl)) (eo _ _ _ _ _ rfl))
            (eo _ _ _ _ _ rfl)))
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' D' j' A'' cb' qsR lsR psR asR g hi hA' hd hcb' hn hj'
        hA'' hR he hg
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_subst_inv _ hA'
      obtain ⟨A₀', hA₀', rfl⟩ := Terms.get_subst_inv _ hA''
      obtain ⟨cb, θcb, hcb, hS, hLcb, hr⟩ := hbranch A₀ hd hcb'
      obtain ⟨asR₀, hR₀, rfl⟩ := Term.eq_inst_of_subst
        (hd.coindResult_isInst (Term.isInst_of_blockName hn) _ _ _ _ _ _ _)
        ((eB hd .zero .zero rfl).trans hR)
      have hS₀ := hS
      cases hS with
      | mk hren _ _ =>
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv _ hg
        have ih := hgr_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ D' j' A₀' _ qsR lsR psR asR₀ _ hi hA₀
          hd hcb hn hj' hA₀' hR₀
            (hd.coindResult_rename_eq_of_subst _ T'.name qs ls ps
              (as.boundVarying decl.varying) hr he)
          hg₀ hL hLcb
        exact cast ih rfl (Term.subst_rename_comm_of hren g₀)
          ((hS₀.relAt_subst hρ _ _ _ _).trans (by
            erw [InstanceArgs.varying_subst, eo _ _ _ _ _ rfl, eo _ _ _ _ _ rfl]
            rfl))
    · intro i j T' d p q ς ps₁ Ξ Θ B ψ A' D' j' A'' cb' qsR lsR psR asR g hi hA' hd hcb' hn hj'
        hA'' hR hne hg
      obtain ⟨A₀, hA₀, rfl⟩ := Terms.get_subst_inv _ hA'
      obtain ⟨A₀', hA₀', rfl⟩ := Terms.get_subst_inv _ hA''
      obtain ⟨cb, θcb, hcb, hS, hLcb, -⟩ := hbranch A₀ hd hcb'
      obtain ⟨asR₀, hR₀, rfl⟩ := Term.eq_inst_of_subst
        (hd.coindResult_isInst (Term.isInst_of_blockName hn) _ _ _ _ _ _ _)
        ((eB hd .zero .zero rfl).trans hR)
      have hS₀ := hS
      cases hS with
      | mk hren _ _ =>
        obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv _ hg
        have ih := hgrB_ih i j T' d p q ς ps₁ Ξ Θ B ψ A₀ D' j' A₀' _ qsR lsR psR asR₀ _ hi hA₀
          hd hcb hn hj' hA₀' hR₀ (fun e => hne (htest hd hS₀ e)) hg₀ hL (hLcb.var _)
        exact cast ih (congrArg (Context.var _) ((hS₀.resultEq_subst _ _ _).trans
            (congr (congrArg (CoindBranch.resultEq _ _) (eB hd _ _ rfl)) (eB hd _ _ rfl))))
          (Term.subst_rename_comm_of (CoindBranch.SubstOf.castRen_var hren) g₀)
          ((hS₀.castRel_subst hρ _ _ _ _ _ _ _).trans (by
            erw [InstanceArgs.varying_subst, eB hd (.succ .zero) (.succ .zero) rfl,
              eB hd .zero .zero rfl, eo _ _ _ _ _ rfl, eo _ _ _ _ _ rfl]
            rfl))
  case hasType_ctor =>
    refine fun h hc hI hadm has _ hts has_ih hts_ih => fun hL hθ => ?_
    rw [Term.ctor_subst]
    refine .ctor h hc hI hadm (has_ih hL hθ) ?_
    rw [← Constructor.fieldsAt_subst]
    exact hts_ih hL hθ
  case hasType_recursor =>
    intro sig k Δ ctx decl D T qs ls ps as r ς χ t Cs us κ h' C h hI hadm has ht hh hC hCl hCs
      hCt hul hus Rs hRs hut hκ has_ih ht_ih hCt_ih hut_ih Base Γ ctx' θ hL hθ
    have hθV := hθ.append (hI.varyingTelescope as)
    have hB := InstanceArgs.boundVarying_subst θ decl.varying as
    have hVt := hI.varyingTelescope_subst θ as
    rw [Term.motiveAt_subst, ← InstanceArgs.varying_subst]
    refine .recursor (Rs := fun con => (Rs con).subst (Subst.liftN _ (Subst.liftN _ θ))) h hI hadm
      (has_ih hL hθ) (ht_ih hL hθ) hh
      (Motives.get_subst _ hC) ((Motives.length_subst _ Cs).trans hCl) ?_ ?_
      ((Branches.length_subst _ us).trans hul) ?_ ?_ ?_ hκ
    all_goals try rw [← hB]
    all_goals try rw [← hVt]
    · intro j T' hj
      obtain ⟨C', hC'⟩ := hCs j T' hj
      exact ⟨_, Motives.get_subst _ hC'⟩
    · intro j T' C' hj hC'
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_subst_inv _ hC'
      have ih := hCt_ih j T' C₀ hj hC₀ hL (hθV.var _)
      exact (hI.typeAt_subst θ T'.name as) ▸ ih
    · intro i j T' con hi
      obtain ⟨u, hu⟩ := hus i j T' con hi
      exact ⟨_, Branches.get_subst _ hu⟩
    · intro i j T' con hi
      exact (hRs i j T' con hi).imp fun _ h => Constructor.ResultTypes.subst h
        (TypeDeclaration.motivesLifting_substitutes θ decl _ _ _ _ _)
    · intro i j T' con C' u hi hC' hu
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_subst_inv _ hC'
      obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_subst_inv _ hu
      have ih := hut_ih i j T' con C₀ u₀ hi hC₀ hu₀ hL ((hθV.append _).append _)
      rw [Constructor.fieldsAt_subst, Term.subst_liftN_rename_weakenN, Term.atCtor_subst _ C₀] at ih
      exact ih
  case hasType_obs =>
    intro sig k Δ ctx decl D T qs ls ps as t d p q ς ps' Ξ Θ B ψ bs h hI hadm hd has ht hbs
      has_ih ht_ih hbs_ih Base Γ ctx' θ hL hθ
    rw [Term.instantiate_subst, Term.subst_subst_of (Subst.liftN_subst_of _
      (hd.obsSubstOf_subst θ D qs ls ps as t)), Term.obs_subst]
    refine .obs h hI hadm hd (has_ih hL hθ) (ht_ih hL hθ) ?_
    rw [← Telescope.subst_subst_of (hd.obsSubstOf_subst θ D qs ls ps as t)]
    exact hbs_ih hL hθ
  case hasType_corec =>
    intro sig k Δ ctx decl D T qs ls ps as r Ss gs h' ps' S ss h hI hadm hpre hlev has hh hS
      hss hSl hSs hSt hgl hgs hgt has_ih hss_ih hSt_ih hgt_ih Base Γ ctx' θ hL hθ
    have hθV := hθ.append (hI.varyingTelescope as)
    have hB := InstanceArgs.boundVarying_subst θ decl.varying as
    have hVt := hI.varyingTelescope_subst θ as
    have hss' := hss_ih hL hθ
    rw [Telescope.subst_subst₀_toSubst₀, ← InstanceArgs.varying_subst] at hss'
    rw [Term.corec_subst]
    refine .corec h hI hadm hpre (fun hn => (hlev hn).subst θ) (has_ih hL hθ) hh
      (States.get_subst _ hS) hss' ((States.length_subst _ Ss).trans hSl) ?_ ?_
      ((DestructorBranches.length_subst _ gs).trans hgl) ?_ ?_
    all_goals try rw [← hB]
    all_goals try rw [← hVt]
    · intro j T' hj
      obtain ⟨ps'', S', hS'⟩ := hSs j T' hj
      exact ⟨ps'', _, States.get_subst _ hS'⟩
    · intro j T' ps'' S' hj hS'
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_subst_inv _ hS'
      rw [States.sorts_subst]
      exact hSt_ih j T' ps'' S₀ hj hS₀ hL hθV
    · intro i j T' d ps'' S' hi hS' p q ς ps₁ Ξ Θ B ψ hd
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_subst_inv _ hS'
      obtain ⟨g, hg⟩ := hgs i j T' d ps'' S₀ hi hS₀ p q ς ps₁ Ξ Θ B ψ hd
      exact ⟨_, DestructorBranches.get_subst _ hg⟩
    · intro i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hi hS' hd hg
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_subst_inv _ hS'
      obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv _ hg
      have ih := hgt_ih i j T' d ps'' S₀ p q ς ps₁ Ξ Θ B ψ g₀ hi hS₀ hd hg₀ hL
        ((hθV.append S₀).append _)
      have ho {a : Scope.Entry} (x : Var Ξ a) :=
        hd.obsSubstOf_corecAt_subst (Subst.liftN _ θ) r T'.name qs ls ps
          (as.boundVarying decl.varying) (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _))
          ps'' x
      rw [Term.branchResult_subst, States.subst_liftN_rename_weakenN,
        States.subst_liftN_rename_weakenN, States.subst_liftN_rename_weakenN] at ih
      rw [Telescope.subst_subst_of ho, Term.subst_subst_of (Subst.liftN_subst_of _ ho),
        States.subst_liftN_rename_weakenN, DestructorBranches.subst_liftN_rename_weakenN] at ih
      exact ih
      exact Term.instancesAt_subst _ (Term.instancesAt_substLevels _
        (Term.instancesAt_blockNest _ _))
  case hasType_conv => exact fun ht h ht_ih h_ih => fun hL hθ => .conv (ht_ih hL hθ) (h_ih hL hθ)
  case eqTerm_refl => exact fun h h_ih => fun hL hθ => .refl (h_ih hL hθ)
  case eqTerm_symm => exact fun h h_ih => fun hL hθ => .symm (h_ih hL hθ)
  case eqTerm_trans =>
    exact fun h₁ h₂ h₁_ih h₂_ih => fun hL hθ =>
      .trans (h₁_ih hL hθ) (h₂_ih hL hθ)
  case eqTerm_conv => exact fun h hA h_ih hA_ih => fun hL hθ => .conv (h_ih hL hθ) (hA_ih hL hθ)
  case eqTerm_irr =>
    exact fun ht hu hA ht_ih hu_ih hA_ih => fun hL hθ =>
      .irr (ht_ih hL hθ) (hu_ih hL hθ) (hA_ih hL hθ)
  case eqTerm_secondOrder =>
    refine fun hX hts hts_ih => fun hL hθ => ?_
    rw [Term.subst, Term.subst, Term.instantiate_subst]
    exact hL.eqSecondOrder hθ hX (hts_ih hL hθ)
  case eqTerm_delta =>
    refine fun hctx h hqp hl hctx_ih => fun hL hθ => ?_
    rw [Signature.instanceType, Signature.instanceType, Term.weakenClosed_subst,
      Term.weakenClosed_subst]
    exact .delta (hctx_ih hL hθ) h hqp hl
  case eqTerm_const =>
    refine fun hctx h hqp hl₁ hl₂ hls hctx_ih => fun hL hθ => ?_
    rw [Signature.instanceType, Term.weakenClosed_subst]
    exact .const (hctx_ih hL hθ) h hqp hl₁ hl₂ hls
  case eqTerm_univ => exact fun hctx hl hctx_ih => fun hL hθ => .univ (hctx_ih hL hθ) hl
  case eqTerm_prop => exact fun hctx hl hctx_ih => fun hL hθ => .prop (hctx_ih hL hθ) hl
  case eqTerm_inst =>
    exact fun h hI₁ hI₂ hadm has hls has_ih => fun hL hθ =>
      .inst h hI₁ hI₂ hadm (has_ih hL hθ) hls
  case eqTerm_equality =>
    exact fun hA ht hu hl hA_ih ht_ih hu_ih => fun hL hθ =>
      .equality (hA_ih hL hθ) (ht_ih hL hθ) (hu_ih hL hθ) hl
  case eqTerm_transp =>
    intro sig k Δ ctx s l κ A A' t₁ t₁' t₂ t₂' t t' u u' C C' hA ht₁ ht₂ hC ht hu hA_ih ht₁_ih
      ht₂_ih hC_ih ht_ih hu_ih Base Γ ctx' θ hL hθ
    have hu' := hu_ih hL hθ
    rw [Term.subst_subst₀_of (Subst₀.Swaps.single t₁ θ)] at hu'
    rw [Term.subst_subst₀_of (Subst₀.Swaps.single t₂ θ)]
    exact .transp (hA_ih hL hθ) (ht₁_ih hL hθ) (ht₂_ih hL hθ) (hC_ih hL (hθ.var _))
      (ht_ih hL hθ) hu'
  case eqTerm_transpSame =>
    intro sig k Δ ctx s l κ A t₁ t₂ t u C hA ht₁ ht₂ hC ht hu hCC hA_ih ht₁_ih ht₂_ih hC_ih ht_ih
      hu_ih hCC_ih Base Γ ctx' θ hL hθ
    have hu' := hu_ih hL hθ
    have hCC' := hCC_ih hL hθ
    rw [Term.subst_subst₀_of (Subst₀.Swaps.single t₁ θ)] at hu' hCC'
    rw [Term.subst_subst₀_of (Subst₀.Swaps.single t₂ θ)] at hCC' ⊢
    exact .transpSame (hA_ih hL hθ) (ht₁_ih hL hθ) (ht₂_ih hL hθ) (hC_ih hL (hθ.var _))
      (ht_ih hL hθ) hu' hCC'
  case eqTerm_ctor =>
    refine fun h hc hI₁ hI₂ hadm has hls _ _ hts has_ih hts_ih => fun hL hθ => ?_
    rw [Term.ctor_subst, Term.ctor_subst]
    refine .ctor h hc hI₁ hI₂ hadm (has_ih hL hθ) hls ?_
    rw [← Constructor.fieldsAt_subst]
    exact hts_ih hL hθ
  case eqTerm_recursor =>
    intro sig k Δ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ r ς χ t₁ t₂ Cs₁ Cs₂ us₁ us₂ κ h' C₁ h hI₁
      hI₂ hadm has hls ht hh hC hCl₁ hCl₂ hCs₁ hCs₂ hCt hul₁ hul₂ hus₁ hus₂ hes Rs₁ Rs₂ hRs₁ hRs₂
      hut hκ has_ih ht_ih hCt_ih hut_ih Base Γ ctx' θ hL hθ
    have hθV := hθ.append (hI₁.varyingTelescope as₁)
    have hB₁ := InstanceArgs.boundVarying_subst θ decl.varying as₁
    have hB₂ := InstanceArgs.boundVarying_subst θ decl.varying as₂
    have hVt₁ := hI₁.varyingTelescope_subst θ as₁
    have hVt₂ := hI₂.varyingTelescope_subst θ as₂
    rw [Term.motiveAt_subst, ← InstanceArgs.varying_subst]
    refine .recursor (Rs₁ := fun con => (Rs₁ con).subst (Subst.liftN _ (Subst.liftN _ θ)))
      (Rs₂ := fun con => (Rs₂ con).subst (Subst.liftN _ (Subst.liftN _ θ))) h hI₁ hI₂ hadm
      (has_ih hL hθ) hls
      (ht_ih hL hθ) hh
      (Motives.get_subst θ hC) ((Motives.length_subst θ Cs₁).trans hCl₁)
      ((Motives.length_subst θ Cs₂).trans hCl₂) ?_ ?_ ?_ ((Branches.length_subst θ us₁).trans hul₁)
      ((Branches.length_subst θ us₂).trans hul₂) ?_ ?_
      (by funext i; rw [Branches.grades_subst, Branches.grades_subst, hes]) ?_ ?_ ?_ hκ
    all_goals try rw [← hB₁]
    all_goals try rw [← hB₂]
    all_goals try rw [← hVt₁]
    all_goals try rw [← hVt₂]
    · intro j T' hj
      obtain ⟨C', hC'⟩ := hCs₁ j T' hj
      exact ⟨_, Motives.get_subst θ hC'⟩
    · intro j T' hj
      obtain ⟨C', hC'⟩ := hCs₂ j T' hj
      exact ⟨_, Motives.get_subst θ hC'⟩
    · intro j T' C₁' C₂' hj h₁ h₂
      obtain ⟨C₁₀, hC₁₀, rfl⟩ := Motives.get_subst_inv θ h₁
      obtain ⟨C₂₀, hC₂₀, rfl⟩ := Motives.get_subst_inv θ h₂
      have ih := hCt_ih j T' C₁₀ C₂₀ hj hC₁₀ hC₂₀ hL (hθV.var _)
      exact (hI₁.typeAt_subst θ T'.name as₁) ▸ ih
    · intro i j T' con hi
      obtain ⟨u, hu⟩ := hus₁ i j T' con hi
      exact ⟨_, Branches.get_subst θ hu⟩
    · intro i j T' con hi
      obtain ⟨u, hu⟩ := hus₂ i j T' con hi
      exact ⟨_, Branches.get_subst θ hu⟩
    · intro i j T' con hi
      exact (hRs₁ i j T' con hi).imp fun _ h => Constructor.ResultTypes.subst h
        (TypeDeclaration.motivesLifting_substitutes θ decl _ _ _ _ _)
    · intro i j T' con hi
      exact (hRs₂ i j T' con hi).imp fun _ h => Constructor.ResultTypes.subst h
        (TypeDeclaration.motivesLifting_substitutes θ decl _ _ _ _ _)
    · intro i j T' con C' u₁ u₂ hi hC' hu₁ hu₂
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_subst_inv θ hC'
      obtain ⟨u₁₀, hu₁₀, rfl⟩ := Branches.get_subst_inv θ hu₁
      obtain ⟨u₂₀, hu₂₀, rfl⟩ := Branches.get_subst_inv θ hu₂
      have ih := hut_ih i j T' con C₀ u₁₀ u₂₀ hi hC₀ hu₁₀ hu₂₀ hL
        ((hθV.append _).append _)
      rw [Constructor.fieldsAt_subst, Term.subst_liftN_rename_weakenN, Term.atCtor_subst _ C₀] at ih
      exact ih
  case eqTerm_obs =>
    intro sig k Δ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ t₁ t₂ d p q ς ps' Ξ Θ B ψ bs₁ bs₂ h hI₁ hI₂
      hadm hd has hls ht hbs has_ih ht_ih hbs_ih Base Γ ctx' θ hL hθ
    rw [Term.instantiate_subst, Term.subst_subst_of (Subst.liftN_subst_of _
      (hd.obsSubstOf_subst θ D qs ls₁ ps as₁ t₁)), Term.obs_subst, Term.obs_subst]
    refine .obs h hI₁ hI₂ hadm hd (has_ih hL hθ) hls (ht_ih hL hθ) ?_
    rw [← Telescope.subst_subst_of (hd.obsSubstOf_subst θ D qs ls₁ ps as₁ t₁)]
    exact hbs_ih hL hθ
  case eqTerm_corec =>
    intro sig k Δ ctx decl D T qs ls₁ ls₂ ps as₁ as₂ r Ss₁ Ss₂ gs₁ gs₂ h' ps' S₁ S₂ ss₁ ss₂ h hI₁
      hI₂ hadm hpre hlev has hls hh hS₁ hS₂ hss hSl₁ hSl₂ hSs hSk hSt hSe hgl₁ hgl₂ hgs hgt
      has_ih hss_ih hSt_ih hSe_ih hgt_ih Base Γ ctx' θ hL hθ
    have hθV := hθ.append (hI₁.varyingTelescope as₁)
    have hB := InstanceArgs.boundVarying_subst θ decl.varying as₁
    have hVt := hI₁.varyingTelescope_subst θ as₁
    have hss' := hss_ih hL hθ
    rw [Telescope.subst_subst₀_toSubst₀, ← InstanceArgs.varying_subst] at hss'
    rw [Term.corec_subst, Term.corec_subst]
    refine .corec h hI₁ hI₂ hadm hpre (fun hn => (hlev hn).subst θ) (has_ih hL hθ) hls hh
      (States.get_subst θ hS₁) (States.get_subst θ hS₂) hss'
      ((States.length_subst θ Ss₁).trans hSl₁) ((States.length_subst θ Ss₂).trans hSl₂) ?_
      (fun j => by rw [States.sorts_subst, States.sorts_subst]; exact hSk j) ?_ ?_
      ((DestructorBranches.length_subst θ gs₁).trans hgl₁)
      ((DestructorBranches.length_subst θ gs₂).trans hgl₂)
      ?_ ?_
    all_goals try rw [← hB]
    all_goals try rw [← hVt]
    · intro j T' hj
      obtain ⟨ps'', S₁', S₂', h₁, h₂⟩ := hSs j T' hj
      exact ⟨ps'', _, _, States.get_subst θ h₁, States.get_subst θ h₂⟩
    · intro j T' ps'' S₁' hj h₁
      obtain ⟨S₁₀, hS₁₀, rfl⟩ := States.get_subst_inv θ h₁
      rw [States.sorts_subst]
      exact hSt_ih j T' ps'' S₁₀ hj hS₁₀ hL hθV
    · intro j T' ps'' S₁' S₂' hj h₁ h₂
      obtain ⟨S₁₀, hS₁₀, rfl⟩ := States.get_subst_inv θ h₁
      obtain ⟨S₂₀, hS₂₀, rfl⟩ := States.get_subst_inv θ h₂
      rw [States.sorts_subst]
      exact hSe_ih j T' ps'' S₁₀ S₂₀ hj hS₁₀ hS₂₀ hL hθV
    · intro i j T' d ps'' S' hi hS' p q ς ps₁ Ξ Θ B ψ hd
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_subst_inv θ hS'
      obtain ⟨g₁, g₂, hg₁, hg₂⟩ := hgs i j T' d ps'' S₀ hi hS₀ p q ς ps₁ Ξ Θ B ψ hd
      exact ⟨_, _, DestructorBranches.get_subst θ hg₁, DestructorBranches.get_subst θ hg₂⟩
    · intro i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g₁ g₂ hi hS' hd hg₁ hg₂
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_subst_inv θ hS'
      obtain ⟨g₁₀, hg₁₀, rfl⟩ := DestructorBranches.get_subst_inv θ hg₁
      obtain ⟨g₂₀, hg₂₀, rfl⟩ := DestructorBranches.get_subst_inv θ hg₂
      have ih := hgt_ih i j T' d ps'' S₀ p q ς ps₁ Ξ Θ B ψ g₁₀ g₂₀ hi hS₀ hd hg₁₀ hg₂₀ hL
        ((hθV.append S₀).append _)
      have ho {a : Scope.Entry} (x : Var Ξ a) :=
        hd.obsSubstOf_corecAt_subst (Subst.liftN _ θ) r T'.name qs ls₁ ps
          (as₁.boundVarying decl.varying) (Ss₁.rename (Ren.weakenN _))
          (gs₁.rename (Ren.weakenN _)) ps'' x
      rw [Term.branchResult_subst, States.subst_liftN_rename_weakenN,
        States.subst_liftN_rename_weakenN, States.subst_liftN_rename_weakenN] at ih
      rw [Telescope.subst_subst_of ho, Term.subst_subst_of (Subst.liftN_subst_of _ ho),
        States.subst_liftN_rename_weakenN, DestructorBranches.subst_liftN_rename_weakenN] at ih
      exact ih
      exact Term.instancesAt_subst _ (Term.instancesAt_substLevels _
        (Term.instancesAt_blockNest _ _))
  case eqTerm_iota =>
    intro sig k Δ ctx decl D T con qs ls ps as r ς χ Cs us κ i j C h hc hI hadm u has ts hts
      hi hC hu rs hrs hCl hCs hCt hul hus Rs hRs hut hκ has_ih hts_ih hCt_ih hut_ih Base Γ ctx' θ
      hL hθ
    have hθV := hθ.append (hI.varyingTelescope as)
    have hB := InstanceArgs.boundVarying_subst θ decl.varying as
    have hVt := hI.varyingTelescope_subst θ as
    have hrs' := Constructor.ResultTerms.subst_recursorAt θ hrs
    rw [hVt] at hrs'
    rw [Term.motiveAt_subst]
    repeat rw [Term.instantiate_subst]
    repeat rw [Args.subst_liftN_rename_weakenN]
    rw [← InstanceArgs.varying_subst]
    show EqTerm sig ctx' (.recursor _ _ _ _ _ _ _ _ (Term.subst θ (.ctor _ _ _ _ _ _ _)) _ _ _) _ _
    rw [Term.ctor_subst]
    refine .iota (Rs := fun con => (Rs con).subst (Subst.liftN _ (Subst.liftN _ θ))) h hc hI
      hadm (has_ih hL hθ) ?_ hi (Motives.get_subst θ hC) (Branches.get_subst θ hu)
      hrs' ((Motives.length_subst θ Cs).trans hCl)
      ?_ ?_ ((Branches.length_subst θ us).trans hul) ?_ ?_ ?_ hκ
    all_goals try rw [← hB]
    all_goals try rw [← hVt]
    · rw [← Constructor.fieldsAt_subst]
      exact hts_ih hL hθ
    · intro j T' hj
      obtain ⟨C', hC'⟩ := hCs j T' hj
      exact ⟨_, Motives.get_subst θ hC'⟩
    · intro j T' C' hj hC'
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_subst_inv θ hC'
      have ih := hCt_ih j T' C₀ hj hC₀ hL (hθV.var _)
      exact (hI.typeAt_subst θ T'.name as) ▸ ih
    · intro i j T' con hi
      obtain ⟨u, hu⟩ := hus i j T' con hi
      exact ⟨_, Branches.get_subst θ hu⟩
    · intro i j T' con hi
      exact (hRs i j T' con hi).imp fun _ h => Constructor.ResultTypes.subst h
        (TypeDeclaration.motivesLifting_substitutes θ decl _ _ _ _ _)
    · intro i j T' con C' u hi hC' hu
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_subst_inv θ hC'
      obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_subst_inv θ hu
      have ih := hut_ih i j T' con C₀ u₀ hi hC₀ hu₀ hL ((hθV.append _).append _)
      rw [Constructor.fieldsAt_subst, Term.subst_liftN_rename_weakenN, Term.atCtor_subst _ C₀] at ih
      exact ih
  case eqTerm_etaCtor =>
    intro sig k Δ ctx decl D T con qs ls ps as r ς χ t Cs us κ i j C e h hc hI hadm hr has ht
      he hi hC hu hCl hCs hCt hul hus Rs hRs hut hκ has_ih ht_ih he_ih hCt_ih hut_ih Base Γ ctx' θ
      hL hθ
    have hθV := hθ.append (hI.varyingTelescope as)
    have hB := InstanceArgs.boundVarying_subst θ decl.varying as
    have hVt := hI.varyingTelescope_subst θ as
    have hu' := Branches.get_subst θ hu
    erw [show ((e.atCtor T.name qs ls ps (as.boundVarying decl.varying) con.name
          (con.params hI.inst)).subst
          (Subst.liftN 0 (Subst.liftN _ (Subst.liftN decl.varyingParams.length θ))) :
            Term k (((Γ.extend decl.varyingParams.length).extend
              (con.params hI.inst).length).extend 0)) =
        (e.subst (Subst.lift (Subst.liftN _ θ))).atCtor T.name qs ls ps
          ((as.boundVarying decl.varying).subst (Subst.liftN _ θ)) con.name
          (con.params hI.inst) from Term.atCtor_subst _ e _ _ _ _ _ _ _] at hu'
    have he' := he_ih hL (hθV.var (hI.typeAt D as))
    rw [Term.motiveAt_subst, Term.motiveAt_subst, ← InstanceArgs.varying_subst]
    refine .etaCtor (Rs := fun con => (Rs con).subst (Subst.liftN _ (Subst.liftN _ θ))) h hc hI hadm
      hr (has_ih hL hθ) (ht_ih hL hθ) ?_ hi (Motives.get_subst θ hC) ?_
      ((Motives.length_subst θ Cs).trans hCl) ?_ ?_ ((Branches.length_subst θ us).trans hul) ?_
      ?_ ?_ hκ
    all_goals try rw [← hB]
    all_goals try rw [← hVt]
    · exact (hI.typeAt_subst θ D as) ▸ he'
    · exact hu'
    · intro j T' hj
      obtain ⟨C', hC'⟩ := hCs j T' hj
      exact ⟨_, Motives.get_subst θ hC'⟩
    · intro j T' C' hj hC'
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_subst_inv θ hC'
      have ih := hCt_ih j T' C₀ hj hC₀ hL (hθV.var _)
      exact (hI.typeAt_subst θ T'.name as) ▸ ih
    · intro i j T' con hi
      obtain ⟨u, hu⟩ := hus i j T' con hi
      exact ⟨_, Branches.get_subst θ hu⟩
    · intro i j T' con hi
      exact (hRs i j T' con hi).imp fun _ h => Constructor.ResultTypes.subst h
        (TypeDeclaration.motivesLifting_substitutes θ decl _ _ _ _ _)
    · intro i j T' con C' u hi hC' hu
      obtain ⟨C₀, hC₀, rfl⟩ := Motives.get_subst_inv θ hC'
      obtain ⟨u₀, hu₀, rfl⟩ := Branches.get_subst_inv θ hu
      have ih := hut_ih i j T' con C₀ u₀ hi hC₀ hu₀ hL ((hθV.append _).append _)
      rw [Constructor.fieldsAt_subst, Term.subst_liftN_rename_weakenN, Term.atCtor_subst _ C₀] at ih
      exact ih
  case eqTerm_beta =>
    intro sig k Δ ctx decl D T qs ls ps as r Ss gs h' i ps' S ss d p q ς ps₀ Ξ₀ Θ₀ B₀ ψ₀ g bs w h
      hI hadm hpre hlev has hh hS hss hi hd hg hbs hSl hSs hSt hgl hgs hgt hres has_ih hss_ih
      hbs_ih hSt_ih hgt_ih Base Γ ctx' θ hL hθ
    have hθV := hθ.append (hI.varyingTelescope as)
    have hB := InstanceArgs.boundVarying_subst θ decl.varying as
    have hVt := hI.varyingTelescope_subst θ as
    have hss' := hss_ih hL hθ
    rw [Telescope.subst_subst₀_toSubst₀, ← InstanceArgs.varying_subst] at hss'
    have hr := hres.subst θ
    repeat rw [Term.instantiate_subst] at hr
    repeat rw [Args.subst_liftN_rename_weakenN] at hr
    rw [← InstanceArgs.varying_subst, Term.subst_subst_of
        (Subst.liftN_subst_of _ (hd.obsSubstOf_subst θ D qs ls ps as _)),
      Term.corec_subst] at hr
    rw [Term.obs_subst, Term.corec_subst, Term.instantiate_subst, Term.subst_subst_of
        (Subst.liftN_subst_of _ (hd.obsSubstOf_subst θ D qs ls ps as _)),
      Term.corec_subst]
    refine .beta h hI hadm hpre (fun hn => (hlev hn).subst θ) (has_ih hL hθ) hh
      (States.get_subst θ hS)
      hss' hi hd (DestructorBranches.get_subst θ hg) ?_
      ((States.length_subst θ Ss).trans hSl) ?_ ?_
      ((DestructorBranches.length_subst θ gs).trans hgl)
      ?_ ?_ hr
    all_goals try rw [← hB]
    all_goals try rw [← hVt]
    · rw [← Term.corec_subst,
        ← Telescope.subst_subst_of (hd.obsSubstOf_subst θ D qs ls ps as _)]
      exact hbs_ih hL hθ
    · intro j T' hj
      obtain ⟨ps'', S', hS'⟩ := hSs j T' hj
      exact ⟨ps'', _, States.get_subst θ hS'⟩
    · intro j T' ps'' S' hj hS'
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_subst_inv θ hS'
      rw [States.sorts_subst]
      exact hSt_ih j T' ps'' S₀ hj hS₀ hL hθV
    · intro i j T' d ps'' S' hi hS' p q ς ps₁ Ξ Θ B ψ hd
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_subst_inv θ hS'
      obtain ⟨g, hg⟩ := hgs i j T' d ps'' S₀ hi hS₀ p q ς ps₁ Ξ Θ B ψ hd
      exact ⟨_, DestructorBranches.get_subst θ hg⟩
    · intro i j T' d ps'' S' p q ς ps₁ Ξ Θ B ψ g hi hS' hd hg
      obtain ⟨S₀, hS₀, rfl⟩ := States.get_subst_inv θ hS'
      obtain ⟨g₀, hg₀, rfl⟩ := DestructorBranches.get_subst_inv θ hg
      have ih := hgt_ih i j T' d ps'' S₀ p q ς ps₁ Ξ Θ B ψ g₀ hi hS₀ hd hg₀ hL
        ((hθV.append S₀).append _)
      have ho {a : Scope.Entry} (x : Var Ξ a) :=
        hd.obsSubstOf_corecAt_subst (Subst.liftN _ θ) r T'.name qs ls ps
          (as.boundVarying decl.varying) (Ss.rename (Ren.weakenN _)) (gs.rename (Ren.weakenN _))
          ps'' x
      rw [Term.branchResult_subst, States.subst_liftN_rename_weakenN,
        States.subst_liftN_rename_weakenN, States.subst_liftN_rename_weakenN] at ih
      rw [Telescope.subst_subst_of ho, Term.subst_subst_of (Subst.liftN_subst_of _ ho),
        States.subst_liftN_rename_weakenN, DestructorBranches.subst_liftN_rename_weakenN] at ih
      exact ih
      exact Term.instancesAt_subst _ (Term.instancesAt_substLevels _
        (Term.instancesAt_blockNest _ _))
  case eqTerm_etaObs =>
    intro sig k Δ ctx decl D T qs ls ps as t u h hI hadm hr has ht hu hobs has_ih ht_ih hu_ih
      hobs_ih Base Γ ctx' θ hL hθ
    refine .etaObs h hI hadm hr (has_ih hL hθ) (ht_ih hL hθ) (hu_ih hL hθ) ?_
    intro d p q ς ps' Ξ Θ B ψ hd
    have ih := hobs_ih d p q ς ps' Ξ Θ B ψ hd hL (hθ.append _)
    rw [Telescope.subst_subst_of (hd.obsSubstOf_subst θ D qs ls ps as t),
      Term.observation_subst θ D qs ls ps as t, Term.observation_subst θ D qs ls ps as u,
      Term.subst_subst_of (Subst.liftN_subst_of _
        (hd.obsSubstOf_subst θ D qs ls ps as t))] at ih
    exact ih
  case hasArgs_nil => exact fun hctx hctx_ih => fun hL hθ => .nil (hctx_ih hL hθ)
  case hasArgs_cons =>
    intro sig k Δ ps ctx q p t A ts Θ ht hts ht_ih hts_ih Base Γ ctx' θ hL hθ
    refine .cons (ht_ih hL hθ) ?_
    rw [← Telescope.subst_subst₀_of (Subst₀.Swaps.single t _)]
    exact hts_ih hL hθ
  case eqArgs_nil => exact fun hctx hctx_ih => fun hL hθ => .nil (hctx_ih hL hθ)
  case eqArgs_cons =>
    intro sig k Δ ps ctx q p t u A ts us Θ ht hts ht_ih hts_ih Base Γ ctx' θ hL hθ
    refine .cons (ht_ih hL hθ) ?_
    rw [← Telescope.subst_subst₀_of (Subst₀.Swaps.single t _)]
    exact hts_ih hL hθ
  case hasInstanceArgs_nil => exact fun hctx hctx_ih => fun hL hθ => .nil (hctx_ih hL hθ)
  case hasInstanceArgs_var =>
    intro sig k Δ Ψ ctx as params a A has ha has_ih ha_ih Base Γ ctx' θ hL hθ
    refine .var (has_ih hL hθ) ?_
    rw [← Term.subst_subst_of (InstanceArgs.toSubst_subst θ as) A]
    exact ha_ih hL hθ
  case hasInstanceArgs_secondOrder =>
    intro sig k Δ Ψ ps ψ ctx as params Θ A B has hB has_ih hB_ih Base Γ ctx' θ hL hθ
    refine .secondOrder (has_ih hL hθ) ?_
    have ih := hB_ih hL (hθ.append _)
    rw [Telescope.subst_subst_of (InstanceArgs.toSubst_subst θ as),
      Term.subst_subst_of (Subst.liftN_subst_of _ (InstanceArgs.toSubst_subst θ as))] at ih
    exact ih
  case eqInstanceArgs_nil => exact fun hctx hctx_ih => fun hL hθ => .nil (hctx_ih hL hθ)
  case eqInstanceArgs_var =>
    intro sig k Δ Ψ ctx as₁ as₂ params a₁ a₂ A has ha has_ih ha_ih Base Γ ctx' θ hL hθ
    refine .var (has_ih hL hθ) ?_
    rw [← Term.subst_subst_of (InstanceArgs.toSubst_subst θ as₁) A]
    exact ha_ih hL hθ
  case eqInstanceArgs_secondOrder =>
    intro sig k Δ Ψ ps ψ ctx as₁ as₂ params Θ A B₁ B₂ has hB has_ih hB_ih Base Γ ctx' θ hL hθ
    refine .secondOrder (has_ih hL hθ) ?_
    have ih := hB_ih hL (hθ.append _)
    rw [Telescope.subst_subst_of (InstanceArgs.toSubst_subst θ as₁),
      Term.subst_subst_of (Subst.liftN_subst_of _ (InstanceArgs.toSubst_subst θ as₁))] at ih
    exact ih
  case wfTelescope_nil => exact fun hctx hctx_ih => fun hL hθ => .nil (hctx_ih hL hθ)
  case wfTelescope_cons =>
    intro sig k Δ ps ctx q p A Θ κ₁ κ₂ hA hκ hΘ hp hA_ih hΘ_ih Base Γ ctx' θ hL hθ
    refine .cons (hA_ih hL hθ) hκ ?_ hp
    exact hΘ_ih hL (hθ.var A)
  case wfTelescopeSorts_nil => exact fun hctx hctx_ih => fun hL hθ => .nil (hctx_ih hL hθ)
  case wfTelescopeSorts_cons =>
    intro sig k Δ ps ctx q p A Θ κ κs l hA hl hΘ hp hA_ih hΘ_ih Base Γ ctx' θ hL hθ
    refine .cons (hA_ih hL hθ) hl ?_ hp
    exact hΘ_ih hL (hθ.var A)
  case eqTelescope_nil => exact fun hctx hctx_ih => fun hL hθ => .nil (hctx_ih hL hθ)
  case eqTelescope_cons =>
    intro sig k Δ ps ctx q p A₁ A₂ Θ₁ Θ₂ κ₁ κ₂ hA hκ hΘ hp hA_ih hΘ_ih Base Γ ctx' θ hL hθ
    refine .cons (hA_ih hL hθ) hκ ?_ hp
    exact hΘ_ih hL (hθ.var A₁)
  all_goals intros; trivial

end Sic.Core
