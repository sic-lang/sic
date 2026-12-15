module

public import Sic.Core.Coinduction
public import Sic.Core.Soundness.Packing
public import Sic.Core.Soundness.Signature
import Sic.Core.Meaning.Exactness
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Uniqueness
import Sic.Core.Soundness.Closed
import Sic.Core.Soundness.Corecursors
import Sic.Core.Soundness.DeclaredTypes
import Sic.Core.Soundness.Levels
import Sic.Core.Soundness.Rules
import Sic.Core.Soundness.Substitution
import Sic.Core.Soundness.Transport
import Sic.Core.Syntax.Signature

/-!
# Soundness of the Rule of the Coinduction

This module states that the rule `(coind)` of annex 15 of RFC 36 keeps the meaning of annex 21, as
`Sic/Core/Soundness/Rules.lean` states it of the other rules.
At a closed substitution of the context, the two terms are equal terms of their instance by
`(eq_ν)`, which relates two terms when some relations, one for each type of the block, relate them
and are consistent with the clauses of the destructors.
The relations are those of the pairs of canonical terms that two closed terms of each type compute
to, which its relation `A_j` makes true.
The context of the branch of a destructor has a closed substitution that gives the arguments of the
destructor at the first term to the arguments at both terms, and the hypotheses `y_Θ`, `y_t̄` and
`y_B` proofs of their types, which equal telescopes and equal results make true.
A branch of a destructor that is not recursive then makes the observations of the two terms equal,
and a branch of a recursive destructor makes the relation of the type of its result true at the
observations, which compute to a pair of these relations.
On a proposition, any two proofs are equal.

ADE have no codata types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Closed Notations

At a closed substitution of the scope `Γ, x₁, x₂`, the telescope, the result and the observations
of a destructor at a term are those at the closed term that the substitution gives it. -/

section

variable {k' : Nat} {Γ Δ : Scope} {d : Name} {p q ς : Grade} {ps' : List Parameter}
  {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope} {Θ : Telescope k' Ξ ps'}
  {B : Term k' (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}

theorem Destructors.Pos.coindTelescope_closed (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (L : Fin k' → Level 0) (D : Name) (qs : List Quality) (ls : List (Level 0)) (ps : List Grade)
    (as : InstanceArgs 0 Γ Δ) (x : Var (Γ.extend 2) .var) (σ : Subst 0 [] (Γ.extend 2)) :
    (hd.coindTelescope L D qs ls ps as x).subst σ =
      (Θ.substLevels L).subst
        (hd.obsSubstOf D qs ls ps ((as.rename (Ren.weakenN 2)).subst σ) (σ x)) :=
  Telescope.subst_subst_of (hd.obsSubstOf_subst σ D qs ls ps _ _) _

theorem Destructors.Pos.coindResult_closed (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (L : Fin k' → Level 0) (D : Name) (qs : List Quality) (ls : List (Level 0)) (ps : List Grade)
    (as : InstanceArgs 0 Γ Δ) (x : Var (Γ.extend 2) .var) (σ : Subst 0 [] (Γ.extend 2))
    (ts : Args 0 [] ps') :
    (hd.coindResult L D qs ls ps as x).subst (Subst.append σ ts.toSubst) =
      (B.substLevels L).subst (Subst.append
        (hd.obsSubstOf D qs ls ps ((as.rename (Ren.weakenN 2)).subst σ) (σ x)) ts.toSubst) := by
  rw [← Term.subst_append, Destructors.Pos.coindResult,
    Term.subst_subst_of (Subst.liftN_subst_of _ (hd.obsSubstOf_subst σ D qs ls ps _ _)),
    Term.subst_append]
  rfl

end

theorem Term.observation_closed {Γ Δ : Scope} (D : Name) (qs : List Quality)
    (ls : List (Level 0)) (ps : List Grade) (as : InstanceArgs 0 Γ Δ) (x : Var Γ .var)
    (σ : Subst 0 [] Γ) (d : Name) {ps' : List Parameter} (ts : Args 0 [] ps') :
    ((Term.var₀ x).observation D qs ls ps as d ps').subst (Subst.append σ ts.toSubst) =
      .obs D qs ls ps (as.subst σ) (σ x) d ts.terms := by
  rw [← Term.subst_append, Term.observation_subst, Term.observation_subst_args]
  rfl

/-! ## Closed Substitutions of the Context of a Branch

The context `Γ_ji` of a branch has a closed substitution that follows a closed substitution
`θ, z` of `Γ, x₁, x₂, y` by the arguments `t̄` of the telescope at the first term, for the
arguments at both terms, and by proofs of the hypotheses `y_Θ` and `y_t̄`, which equal telescopes
and equal packings of the arguments make true.
Both embeddings of the arguments then give the substitution `θ, t̄`. -/

section

variable {sig : Signature} {ι : Interpretation}

theorem CoindBranch.closed_same {Γ : Scope} {ps : List Parameter} {ctx : Context 0 (Γ.extend 3)}
    {Θ₁ : Telescope 0 (Γ.extend 2) ps} {σ : Subst 0 [] (Γ.extend 2)} {z : Term 0 []}
    (hσ : EqSubst sig ι ctx (Subst.snoc (e := .var) σ z) (Subst.snoc (e := .var) σ z))
    {ts us : Args 0 [] ps}
    (hτ : EqSubst sig ι (Context.empty.append (Θ₁.subst σ)) ts.toSubst us.toSubst) :
    EqSubst sig ι (ctx.coindSame Θ₁).ctx (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst)
      (Subst.append (Subst.snoc (e := .var) σ z) us.toSubst) ∧
    (∀ {a} (v : Var ((Γ.extend 2).extend ps.length) a),
      Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst ((ctx.coindSame Θ₁).emb₁ v) =
        Subst.append σ ts.toSubst v) ∧
    ∀ {a} (v : Var ((Γ.extend 2).extend ps.length) a),
      Subst.append (Subst.snoc (e := .var) σ z) us.toSubst ((ctx.coindSame Θ₁).emb₁ v) =
        Subst.append σ us.toSubst v := by
  refine ⟨(EqSubst.append_append_iff ctx _ _ _ _ _).2 ⟨hσ, ?_⟩,
    fun v => Subst.append_liftN_rename Ren.weaken (fun _ => rfl) _ v,
    fun v => Subst.append_liftN_rename Ren.weaken (fun _ => rfl) _ v⟩
  have e : (Θ₁.rename Ren.weaken).subst (Subst.snoc (e := .var) σ z) = Θ₁.subst σ :=
    Telescope.subst_rename_of (fun _ => rfl) Θ₁
  erw [e]
  exact hτ

theorem CoindBranch.closed_differ (hd : sig.Distinct) {Γ : Scope} {ps : List Parameter}
    {ctx : Context 0 (Γ.extend 3)} {Θ₁ Θ₂ : Telescope 0 (Γ.extend 2) ps}
    {κs : List (Universe 0)} {σ : Subst 0 [] (Γ.extend 2)} {z : Term 0 []}
    (hσ : EqSubst sig ι ctx (Subst.snoc (e := .var) σ z) (Subst.snoc (e := .var) σ z))
    {ts us : Args 0 [] ps}
    (hτ₁ : EqSubst sig ι (Context.empty.append (Θ₁.subst σ)) ts.toSubst us.toSubst)
    (hτ₂ : EqSubst sig ι (Context.empty.append (Θ₂.subst σ)) ts.toSubst us.toSubst)
    (hP : ValidEqTerm₀ sig ι ((Θ₁.subst σ).pack κs (Telescope.packLevel κs .zero))
      ((Θ₂.subst σ).pack κs (Telescope.packLevel κs .zero))
      (.sort ⟨.type, Telescope.packLevel κs .zero⟩))
    (hP' : ValidEqTerm₀ sig ι (ts.pack (Θ₁.subst σ) κs (Telescope.packLevel κs .zero))
      (ts.pack (Θ₂.subst σ) κs (Telescope.packLevel κs .zero))
      ((Θ₂.subst σ).pack κs (Telescope.packLevel κs .zero))) :
    ∃ σ₁ σ₂, EqSubst sig ι (ctx.coindDiffer Θ₁ Θ₂ κs).ctx σ₁ σ₂ ∧
      (∀ {a} (v : Var ((Γ.extend 2).extend ps.length) a),
        σ₁ ((ctx.coindDiffer Θ₁ Θ₂ κs).emb₁ v) = Subst.append σ ts.toSubst v) ∧
      (∀ {a} (v : Var ((Γ.extend 2).extend ps.length) a),
        σ₁ ((ctx.coindDiffer Θ₁ Θ₂ κs).emb₂ v) = Subst.append σ ts.toSubst v) ∧
      (∀ {a} (v : Var ((Γ.extend 2).extend ps.length) a),
        σ₂ ((ctx.coindDiffer Θ₁ Θ₂ κs).emb₁ v) = Subst.append σ us.toSubst v) ∧
      ∀ {a} (v : Var ((Γ.extend 2).extend ps.length) a),
        σ₂ ((ctx.coindDiffer Θ₁ Θ₂ κs).emb₂ v) = Subst.append σ us.toSubst v := by
  have hw : ∀ {a} (v : Var (Γ.extend 3) a),
      (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst)
      ((v.weakenN (ps.length)).weakenN (ps.length)) = (Subst.snoc (e := .var) σ z) v := fun v => by
    erw [Subst.append_weakenN, Subst.append_weakenN]
  have eΘ₁ : (Θ₁.rename Ren.weaken).subst (Subst.snoc (e := .var) σ z) = Θ₁.subst σ :=
    Telescope.subst_rename_of (fun _ => rfl) Θ₁
  have eΘ₂' : (Θ₂.rename Ren.weaken).subst (Subst.snoc (e := .var) σ z) = Θ₂.subst σ :=
    Telescope.subst_rename_of (fun _ => rfl) Θ₂
  have eΘ₂ : ((Θ₂.rename Ren.weaken).rename (Ren.weakenN (ps.length))).subst
      (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) = Θ₂.subst σ :=
    (Telescope.subst_rename_of (fun v => Subst.append_weakenN _ _ v) _).trans eΘ₂'
  have eP₁ : (((Θ₁.rename Ren.weaken).pack κs (Telescope.packLevel κs .zero)).rename
      (fun x => (x.weakenN (ps.length)).weakenN (ps.length))).subst
          (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst) =
          (Θ₁.subst σ).pack κs (Telescope.packLevel κs .zero) := by
    erw [Term.subst_rename_of (θ' := (Subst.snoc (e := .var) σ z)) hw, Telescope.pack_subst, eΘ₁]
  have eP₂ : (((Θ₂.rename Ren.weaken).pack κs (Telescope.packLevel κs .zero)).rename
      (fun x => (x.weakenN (ps.length)).weakenN (ps.length))).subst
          (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst) =
          (Θ₂.subst σ).pack κs (Telescope.packLevel κs .zero) := by
    erw [Term.subst_rename_of (θ' := (Subst.snoc (e := .var) σ z)) hw, Telescope.pack_subst, eΘ₂']
  have et₁ : (((Args.bound ps).pack ((Θ₁.rename Ren.weaken).rename (Ren.weakenN (ps.length))) κs
      (Telescope.packLevel κs .zero)).rename
      (Ren.weakenN (ps.length))).subst
          (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst) =
          ts.pack (Θ₁.subst σ) κs (Telescope.packLevel κs .zero) := by
    erw [Term.subst_rename_of (θ' := Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst)
        (fun v => Subst.append_weakenN _ _ v), Args.pack_subst, ← Args.subst_append,
      Args.bound_subst, Args.bound_subst_toSubst,
      Telescope.subst_rename_of (θ' := (Subst.snoc (e := .var) σ z))
          (fun v => Subst.append_weakenN _ _ v), eΘ₁]
  have et₂ : ((Args.bound ps).pack
      (((Θ₂.rename Ren.weaken).rename (Ren.weakenN (ps.length))).rename (Ren.weakenN (ps.length)))
          κs (Telescope.packLevel κs .zero)).subst
          (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst) =
        ts.pack (Θ₂.subst σ) κs (Telescope.packLevel κs .zero) := by
    erw [Args.pack_subst, ← Args.subst_append, Args.bound_subst, Args.bound_subst_toSubst,
      Telescope.subst_rename_of (θ' := Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst)
        (fun v => Subst.append_weakenN _ _ v), eΘ₂]
  have hT : ValidEqTerm₀ sig ι
      (.transp (.sort ⟨.type, (Telescope.packLevel κs .zero)⟩)
      ((Θ₁.subst σ).pack κs (Telescope.packLevel κs .zero))
      ((Θ₂.subst σ).pack κs (Telescope.packLevel κs .zero)) (.var₀ .zero)
          ⟨.type, (Telescope.packLevel κs .zero)⟩ (.sort ⟨.type, .zero⟩)
          (ts.pack (Θ₁.subst σ) κs (Telescope.packLevel κs .zero)))
      (ts.pack (Θ₂.subst σ) κs (Telescope.packLevel κs .zero))
          ((Θ₂.subst σ).pack κs (Telescope.packLevel κs .zero)) :=
    (ValidEqTerm₀.red_iff hd (.transp rfl)).2 hP'
  have er : ∀ R : Term 0 (((Γ.extend 3).extend (ps.length)).extend (ps.length)),
      (R.rename Ren.weaken).subst
          (Subst.snoc (e := .var)
          (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst)
          (.sort ⟨.type, .zero⟩)) = R.subst
          (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst) :=
    fun R => Term.subst_rename_of (fun _ => rfl) R
  refine ⟨Subst.snoc (e := .var)
      (Subst.snoc (e := .var)
      (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst)
      (.sort ⟨.type, .zero⟩)) (.sort ⟨.type, .zero⟩),
    Subst.snoc (e := .var)
        (Subst.snoc (e := .var)
        (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) us.toSubst) us.toSubst)
        (.sort ⟨.type, .zero⟩)) (.sort ⟨.type, .zero⟩), ?_,
    fun v => (Subst.append_weakenN _ _ _).trans
      (Subst.append_liftN_rename Ren.weaken (fun _ => rfl) _ v),
    fun v => (Subst.append_liftN_rename (Ren.weakenN (ps.length))
      (fun y => Subst.append_weakenN _ _ y) _ _).trans
      (Subst.append_liftN_rename Ren.weaken (fun _ => rfl) _ v),
    fun v => (Subst.append_weakenN _ _ _).trans
      (Subst.append_liftN_rename Ren.weaken (fun _ => rfl) _ v),
    fun v => (Subst.append_liftN_rename (Ren.weakenN (ps.length))
      (fun y => Subst.append_weakenN _ _ y) _ _).trans
      (Subst.append_liftN_rename Ren.weaken (fun _ => rfl) _ v)⟩
  refine (EqSubst.var_iff _ _ _ _).2 ⟨(EqSubst.var_iff _ _ _ _).2
    ⟨(EqSubst.append_append_iff _ _ _ _ _ _).2 ⟨(EqSubst.append_append_iff _ _ _ _ _ _).2
      ⟨hσ, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · erw [eΘ₁]
    exact hτ₁
  · erw [eΘ₂]
    exact hτ₂
  · show ValidEqTerm₀ sig ι (.sort ⟨.type, .zero⟩) (.sort ⟨.type, .zero⟩)
      (.equality .type (.succ (Telescope.packLevel κs .zero))
      (.sort ⟨.type, (Telescope.packLevel κs .zero)⟩)
      ((((Θ₁.rename Ren.weaken).pack κs (Telescope.packLevel κs .zero)).rename
          (fun x => (x.weakenN (ps.length)).weakenN (ps.length))).subst
          (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst))
      ((((Θ₂.rename Ren.weaken).pack κs (Telescope.packLevel κs .zero)).rename
          (fun x => (x.weakenN (ps.length)).weakenN (ps.length))).subst
          (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst)))
    erw [eP₁, eP₂]
    exact ValidEqTerm₀.of_equality_eq (ValidEqTerm₀.equality
      (ValidEqTerm₀.sort hd (Level.equivalence.refl _)) hP.left hP.right
      (Level.equivalence.refl _)) hP.2
  · show ValidEqTerm₀ sig ι (.sort ⟨.type, .zero⟩) (.sort ⟨.type, .zero⟩)
      (.equality .type (Telescope.packLevel κs .zero)
      (((((Θ₂.rename Ren.weaken).pack κs (Telescope.packLevel κs .zero)).rename
        (fun x => (x.weakenN (ps.length)).weakenN (ps.length))).rename Ren.weaken).subst
          (Subst.snoc (e := .var)
              (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst)
              (.sort ⟨.type, .zero⟩)))
      (.transp (.sort ⟨.type, (Telescope.packLevel κs .zero)⟩)
        (((((Θ₁.rename Ren.weaken).pack κs (Telescope.packLevel κs .zero)).rename
          (fun x => (x.weakenN (ps.length)).weakenN (ps.length))).rename Ren.weaken).subst
            (Subst.snoc (e := .var)
                (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst)
                (.sort ⟨.type, .zero⟩)))
        (((((Θ₂.rename Ren.weaken).pack κs (Telescope.packLevel κs .zero)).rename
          (fun x => (x.weakenN (ps.length)).weakenN (ps.length))).rename Ren.weaken).subst
            (Subst.snoc (e := .var)
                (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst)
                (.sort ⟨.type, .zero⟩)))
        (.var₀ .zero) ⟨.type, (Telescope.packLevel κs .zero)⟩ (.sort ⟨.type, .zero⟩)
        (((((Args.bound ps).pack ((Θ₁.rename Ren.weaken).rename (Ren.weakenN (ps.length))) κs
            (Telescope.packLevel κs .zero)).rename
          (Ren.weakenN (ps.length))).rename Ren.weaken).subst
              (Subst.snoc (e := .var)
              (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst)
              (.sort ⟨.type, .zero⟩))))
      ((((Args.bound ps).pack
        (((Θ₂.rename Ren.weaken).rename (Ren.weakenN (ps.length))).rename
            (Ren.weakenN (ps.length))) κs (Telescope.packLevel κs .zero)).rename
          Ren.weaken).subst (Subst.snoc (e := .var)
              (Subst.append (Subst.append (Subst.snoc (e := .var) σ z) ts.toSubst) ts.toSubst)
              (.sort ⟨.type, .zero⟩))))
    erw [er, er, er, er, eP₁, eP₂, et₁, et₂]
    exact ValidEqTerm₀.of_equality_eq (ValidEqTerm₀.equality hP.right hT.left hP'.right
      (Level.equivalence.refl _)) hT.2

end


/-! ## Relations at Closed Arguments -/

/-- The relation `A` at arguments that vary `b̄` and at two terms, under a closed substitution, is
`A` under the substitution extended by the arguments and the two terms. -/
theorem Term.relationAt_subst_closed {Γ : Scope} {ps : List Parameter} (σ : Subst 0 [] Γ)
    (A : Term 0 ((Γ.extend ps.length).extend 2)) (bs : Args 0 Γ ps) (t₁ t₂ : Term 0 Γ) :
    (A.relationAt bs t₁ t₂).subst σ =
      A.subst (Subst.snoc (e := .var) (Subst.snoc (e := .var)
        (Subst.append σ (bs.subst σ).toSubst) (t₁.subst σ)) (t₂.subst σ)) := by
  let p₀ : Parameter := ⟨Grade.one, Grade.one⟩
  let θ : Subst 0 [] (Γ.extend ps.length) := Subst.append σ (bs.subst σ).toSubst
  have hw : ∀ t : Term 0 Γ, (t.rename (Ren.weakenN ps.length)).subst θ = t.subst σ :=
    fun t => Term.subst_rename_of (fun y => Subst.append_weakenN _ _ y) t
  have hsnoc : ∀ c₁ c₂ : Term 0 [],
      @Eq (Subst 0 [] ((Γ.extend ps.length).extend 2))
        (Subst.append θ (Args.cons (p := p₀) c₁ (Args.cons (p := p₀) c₂ .nil)).toSubst)
        (Subst.snoc (e := .var) (Subst.snoc (e := .var) θ c₁) c₂) := fun c₁ c₂ =>
    Subst.ext fun {b} (v : Var (.var :: .var :: Γ.extend ps.length) b) => match b, v with
      | _, .zero => rfl
      | _, .succ .zero => rfl
      | _, .succ (.succ _) => rfl
  show (Term.instantiate (Term.instantiate (ps := [p₀, p₀]) A
      (.cons (t₁.rename (Ren.weakenN ps.length))
        (.cons (t₂.rename (Ren.weakenN ps.length)) .nil))) bs).subst σ = _
  rw [Term.instantiate_subst, Term.instantiate_eq_subst, Term.subst_append,
    Term.instantiate_subst, Term.instantiate_eq_subst, Term.subst_append]
  show A.subst (Subst.append θ (Args.cons (p := p₀) _ (Args.cons (p := p₀) _ .nil)).toSubst) = _
  rw [hsnoc, hw, hw]
  rfl

/-- The relation `A`, renamed into the scope `Ξ`, at arguments that vary and at two terms, under a
closed substitution of `Ξ` that the renaming takes to `θ`, is `A` under `θ` extended by the
arguments and the two terms. -/
theorem Term.relationAt_rename_subst_closed {Δ Ξ : Scope} {ps : List Parameter} (f : Ren Ξ Δ)
    (A : Term 0 ((Δ.extend ps.length).extend 2)) (bs : Args 0 Ξ ps) (t₁ t₂ : Term 0 Ξ)
    (σ₁ : Subst 0 [] Ξ) {θ : Subst 0 [] Δ} (hf : ∀ {a} (x : Var Δ a), σ₁ (f x) = θ x) :
    ((A.rename (Ren.liftN 2 (Ren.liftN ps.length f))).relationAt bs t₁ t₂).subst σ₁ =
      A.subst (Subst.snoc (e := .var) (Subst.snoc (e := .var)
        (Subst.append θ (bs.subst σ₁).toSubst) (t₁.subst σ₁)) (t₂.subst σ₁)) := by
  rw [Term.relationAt_subst_closed]
  refine Term.subst_rename_of (fun {b} v => ?_) A
  match b, v with
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ v) => exact Subst.append_liftN_rename f hf _ v

/-! ## The Rule -/

section

variable {sig : Signature} {ι : Interpretation}

/-- `(coind)` keeps the meaning. -/
theorem ValidTermΓ.coind {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ} {decl : TypeDeclaration}
      {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 Γ decl.scope} {l' : Level 0}
      {t₁ t₂ t : Term 0 Γ} {As : Terms 0 ((Γ.extend decl.varyingParams.length).extend 2)}
        {gs : DestructorBranches 0 Γ} {h' : Nat}
      {A : Term 0 ((Γ.extend decl.varyingParams.length).extend 2)} {κs : Nat → Universe 0}
        {κΘs : Nat → List (Universe 0)}
      (hent : sig.ValidEntries ι sigT) (h : sigT.HasCodataType D decl T)
      (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
      (hadm : decl.constraint hqp.inst)
      (hpre : (∃ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length) (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ),
        decl.codataCases[i]? = some (j, T', d) ∧
          hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero) ≠
            hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero)
              → sigT.HasPrelude)
      (has : ValidInstanceArgsΓ sig ι ctx as
        ((decl.params hqp.inst).substLevels (ls.getFin hl)))
      (hh : decl.codataTypes[h']? = some T) (hA : As.get h' = some A)
      (hAl : As.length = decl.codataTypes.length)
      (hAt : ∀ j T' A', decl.codataTypes[j]? = some T' → As.get j = some A' →
        ValidTermΓ sig ι (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
          ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)) A'
            (.sort ⟨.prop, l'⟩))
      (ht₁ : ValidTermΓ sig ι ctx t₁ (.inst D qs ls ps as))
      (ht₂ : ValidTermΓ sig ι ctx t₂ (.inst D qs ls ps as))
      (ht : ValidTermΓ sig ι ctx t (A.relationAt (as.varying decl.varying) t₁ t₂))
      (hΘt : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length),
        decl.codataCases[i]? = some (j, T', d) →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
          (as.boundVarying decl.varying) (.succ .zero) ≠
          hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero →
        ValidEqTelescopeSortsΓ sig ι
          (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            (.succ .zero)) (κΘs i))
      (hgs : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term 0 ((Γ.extend decl.varyingParams.length).extend 2))
          (cb : CoindBranch 0 (Γ.extend decl.varyingParams.length) ps₁.length),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ =
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        ∃ g, gs.get i = some ⟨decl.varyingParams.length, 3, cb.arity, g⟩)
      (hgsB : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term 0 ((Γ.extend decl.varyingParams.length).extend 2))
          (cb : CoindBranch 0 (Γ.extend decl.varyingParams.length) ps₁.length),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ ≠
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        ∃ g, gs.get i = some ⟨decl.varyingParams.length, 3, 1 + cb.arity, g⟩)
      (hBt : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term 0 ((Γ.extend decl.varyingParams.length).extend 2))
          (cb : CoindBranch 0 (Γ.extend decl.varyingParams.length) ps₁.length),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        B.blockName decl.names = none →
        ValidTermΓ sig ι cb.ctx
          ((hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            (.succ .zero)).rename cb.emb₁)
          (.sort (κs i)))
      (hBt₂ : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term 0 ((Γ.extend decl.varyingParams.length).extend 2))
          (cb : CoindBranch 0 (Γ.extend decl.varyingParams.length) ps₁.length),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        B.blockName decl.names = none →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ ≠
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        ValidTermΓ sig ι cb.ctx
          ((hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂)
          (.sort (κs i)))
      (hgt : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term 0 ((Γ.extend decl.varyingParams.length).extend 2))
          (cb : CoindBranch 0 (Γ.extend decl.varyingParams.length) ps₁.length)
            (g : Term 0 (((Γ.extend decl.varyingParams.length).extend 3).extend cb.arity)),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        B.blockName decl.names = none →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ =
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        gs.get i = some ⟨decl.varyingParams.length, 3, cb.arity, g⟩ →
        ValidTermΓ sig ι cb.ctx (g.rename cb.ren)
          (cb.obsEq (κs i)
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps
              (as.boundVarying decl.varying) (.succ .zero))
            ((Term.var₀ (.succ .zero) : Term 0
              ((Γ.extend decl.varyingParams.length).extend 2)).observation T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)
            ((Term.var₀ .zero : Term 0 ((Γ.extend decl.varyingParams.length).extend 2)).observation
              T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)))
      (hgtB : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term 0 ((Γ.extend decl.varyingParams.length).extend 2))
          (cb : CoindBranch 0 (Γ.extend decl.varyingParams.length) ps₁.length)
            (g : Term 0 (((Γ.extend decl.varyingParams.length).extend 3).extend (1 + cb.arity))),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        B.blockName decl.names = none →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ ≠
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        gs.get i = some ⟨decl.varyingParams.length, 3, 1 + cb.arity, g⟩ →
        ValidTermΓ sig ι (cb.ctx.var (cb.resultEq (κs i)
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps
              (as.boundVarying decl.varying) (.succ .zero))
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero)))
          (g.rename cb.castRen)
          (cb.castEq (κs i)
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps
              (as.boundVarying decl.varying) (.succ .zero))
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero)
            ((Term.var₀ (.succ .zero) : Term 0
              ((Γ.extend decl.varyingParams.length).extend 2)).observation T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)
            ((Term.var₀ .zero : Term 0 ((Γ.extend decl.varyingParams.length).extend 2)).observation
              T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)))
      (hgr : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term 0 ((Γ.extend decl.varyingParams.length).extend 2)) (D' : Name) (j' : Nat)
          (A'' : Term 0 ((Γ.extend decl.varyingParams.length).extend 2))
            (cb : CoindBranch 0 (Γ.extend decl.varyingParams.length) ps₁.length)
          (qsR : List Quality) (lsR : List (Level 0)) (psR : List Grade)
          (asR : InstanceArgs 0 (((Γ.extend decl.varyingParams.length).extend 2).extend ps₁.length)
            decl.scope) (g : Term 0
              (((Γ.extend decl.varyingParams.length).extend 3).extend cb.arity)),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        B.blockName decl.names = some D' → decl.names.idxOf? D' = some j' →
        As.get j' = some A'' →
          hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero =
          .inst D' qsR lsR psR asR →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ =
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        gs.get i = some ⟨decl.varyingParams.length, 3, cb.arity, g⟩ →
        ValidTermΓ sig ι cb.ctx (g.rename cb.ren)
          (cb.relAt (Ren.weakenN _) A'' (asR.varying decl.varying)
            ((Term.var₀ (.succ .zero) : Term 0
              ((Γ.extend decl.varyingParams.length).extend 2)).observation T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)
            ((Term.var₀ .zero : Term 0 ((Γ.extend decl.varyingParams.length).extend 2)).observation
              T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)))
      (hgrB : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
          (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length)
            (A' : Term 0 ((Γ.extend decl.varyingParams.length).extend 2)) (D' : Name) (j' : Nat)
          (A'' : Term 0 ((Γ.extend decl.varyingParams.length).extend 2))
            (cb : CoindBranch 0 (Γ.extend decl.varyingParams.length) ps₁.length)
          (qsR : List Quality) (lsR : List (Level 0)) (psR : List Grade)
          (asR : InstanceArgs 0 (((Γ.extend decl.varyingParams.length).extend 2).extend ps₁.length)
            decl.scope) (g : Term 0
              (((Γ.extend decl.varyingParams.length).extend 3).extend (1 + cb.arity))),
        decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
        (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
        CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps
            (as.boundVarying decl.varying) (.succ .zero))
          (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero) (κΘs i) cb →
        B.blockName decl.names = some D' → decl.names.idxOf? D' = some j' →
        As.get j' = some A'' →
          hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero =
          .inst D' qsR lsR psR asR →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
          (.succ .zero)).rename cb.emb₁ ≠
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
            .zero).rename cb.emb₂ →
        gs.get i = some ⟨decl.varyingParams.length, 3, 1 + cb.arity, g⟩ →
        ValidTermΓ sig ι (cb.ctx.var (cb.resultEq ((decl.sort hqp.inst).substLevels (ls.getFin hl))
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps
              (as.boundVarying decl.varying) (.succ .zero))
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero)))
          (g.rename cb.castRen)
          (cb.castRel ((decl.sort hqp.inst).substLevels (ls.getFin hl)) (Ren.weakenN _) A''
            (asR.varying decl.varying)
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps
              (as.boundVarying decl.varying) (.succ .zero))
            (hd.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying) .zero)
            ((Term.var₀ (.succ .zero) : Term 0
              ((Γ.extend decl.varyingParams.length).extend 2)).observation T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁)
            ((Term.var₀ .zero : Term 0 ((Γ.extend decl.varyingParams.length).extend 2)).observation
              T'.name qs ls ps
              ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁))) :
      ValidTermΓ sig ι ctx (.coind D qs ls ps as t₁ t₂ decl.varyingParams.length As t gs)
        (.equality ((decl.sort hqp.inst).substLevels (ls.getFin hl)).quality
          ((decl.sort hqp.inst).substLevels (ls.getFin hl)).level
          (.inst D qs ls ps as) t₁ t₂) := by
  obtain ⟨⟨hdecl, hT, rfl⟩, hv⟩ := hent.hasCodataType h
  have hctx := ht₁.1.1
  have hd := hctx.distinct
  have inst_in_sort : ValidEqTermΓ sig ι ctx (.inst T.name qs ls ps as) (.inst T.name qs ls ps as)
      (.sort ((decl.sort hqp.inst).substLevels (ls.getFin hl))) :=
    ValidEqTermΓ.inst hent h.hasDeclaredType hqp hl hl hadm has
      (fun _ => Level.equivalence.refl _)
  refine ValidTermΓ.of_equality_eq
    (ValidEqTermΓ.equality inst_in_sort ht₁ ht₂ (Level.equivalence.refl _)) fun σ hσ => ?_
  cases hs : (decl.sort hqp.inst).quality
  · let I : Instance decl.sorts decl.grades := hqp.inst
    let L := ls.getFin hl
    let a := as.subst σ
    have has' : EqSubst sig ι ((decl.params I).substLevels L) a.toSubst a.toSubst := has.2 σ σ hσ
    have hnames := hd.nodup hdecl
    have hn := TypeDeclaration.codataTypes_nodup hnames
    let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
    let Lρ : Fin decl.levels → Level 0 := fun i => .ofNat (ρ i)
    have hpar := ValidTypeDeclaration.params hv I hadm (fun i => (ls.getFin hl i).closedValue)
    have hE := decl.instanceRel_indexData (sig := sig) (ι := ι) hqp hl hpar
    have hAI : ∀ D' {a₁ a₂ : InstanceArgs 0 [] decl.scope},
        EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₂.toSubst →
        decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps a₁) (.inst D' qs ls ps a₁) :=
      fun D' _ _ has => (hE.isPer D').left (decl.instanceRel_inst hqp hl D' has)
    -- The arguments of an instance that the relation relates to some instance are equal.
    have has_of : ∀ D' {a₁ : InstanceArgs 0 [] decl.scope} {B : Term 0 []},
        decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps a₁) B →
        EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₁.toSubst := fun D' _ _ hB => by
      obtain ⟨ls₁, ls₂, a₁', a₂', e₁, e₂, -, -, has₁⟩ := decl.instanceRel_inv hqp hl hpar
        ((hE.isPer D').left hB)
      cases e₁
      cases e₂
      exact has₁
    obtain ⟨hS, -, hb⟩ := hv.desRelAt_premises hd hqp hl hadm
      (leaf := fun X : BlockFamily => X.leaf sig ι)
      (fun P => TermRel.computed sig ι fun v w => P (v, w))
      (fun X D _ _ h => BlockFamily.leaf_levelEquiv X D h)
      (fun X hX D B hB => funext fun t => funext fun u =>
        propext (BlockFamily.leaf_iff hE.keepsSupport hX hB t u))
    have hmono := hv.codataBlockMono hd hqp hl hadm
    have hcI : ∀ D' (a₁ : InstanceArgs 0 [] decl.scope),
        Computesι sig ι (.inst D' qs ls ps a₁) (.inst D' qs ls ps a₁) :=
      fun _ _ => (Whnf.inst ..).computes
    have hU : ∀ T' ∈ decl.codataTypes, ∀ {a₁ : InstanceArgs 0 [] decl.scope},
        EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₁.toSubst →
        (levelRel sig ι (decl.sortAt I L).level.closedValue).univ (.inst T'.name qs ls ps a₁)
          (CodataType.blockRel decl.codataTypes (decl.instanceRel sig ι I ρ)
            (fun X => decl.desRelAt sig ι hqp hl (X.leaf sig ι)) T'.name
            (.inst T'.name qs ls ps a₁)) := fun T' hT' _ has₁ =>
      levelRel_univ_iff.2 (hv.codataUnivRel_at hd hdecl hqp hl hadm hs hT' hl
        (Level.ListEquiv.refl _) (hAI _ has₁))
    have block_not_prop : ∀ T' ∈ decl.codataTypes, ∀ {a₁ : InstanceArgs 0 [] decl.scope},
        EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₁.toSubst →
        ¬ ComputesToProp sig ι (.inst T'.name qs ls ps a₁) :=
      fun T' hT' _ has₁ => Computesι.not_computesToProp hd (hcI _ _) (hU T' hT' has₁)
    have computes_to_corec : ∀ T' ∈ decl.codataTypes, ∀ {a₁ : InstanceArgs 0 [] decl.scope},
        EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₁.toSubst → ∀ {x v : Term 0 []},
        ValidEqTerm₀ sig ι x x (.inst T'.name qs ls ps a₁) → Computesι sig ι x v →
        ∃ o, v.CorecObservations T'.name o := fun T' hT' _ has₁ {x v} hx hxv => by
      obtain ⟨w, o, hw, hc⟩ := ValidEqTerm₀.computes_corec hd hmono hn hT' (hAI _ has₁) (hcI _ _)
        (hU T' hT' has₁) hx
      cases Computesι.det hd hw hxv
      exact ⟨o, hc⟩
    have inst_term_computes : ∀ T' ∈ decl.codataTypes, ∀ {a₁ : InstanceArgs 0 [] decl.scope},
        EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₁.toSubst → ∀ {x y : Term 0 []},
        ValidEqTerm₀ sig ι x y (.inst T'.name qs ls ps a₁) → ∃ v, Computesι sig ι x v :=
      fun T' hT' _ has₁ {x y} hx => by
        obtain ⟨-, w₁, -, -, -, hw₁, -⟩ := hx.2.1 (block_not_prop T' hT' has₁)
        exact ⟨w₁, hw₁⟩
    -- The substitution of the scope extended by the parameters that vary, at an instance whose
    -- uniform arguments are those of the rule.
    have hbound : ∀ a₁ : InstanceArgs 0 [] decl.scope,
        a₁.uniform decl.varying = a.uniform decl.varying →
        (as.boundVarying decl.varying).subst
          (Subst.append σ (a₁.varying decl.varying).toSubst) = a₁ :=
      fun a₁ hu => by
        rw [InstanceArgs.boundVarying_subst_append, ← hu, InstanceArgs.withVarying_split]
    have rel_ctx_eqSubst : ∀ (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (a₁ : InstanceArgs 0 [] decl.scope) (x x' y y' : Term 0 []),
        a₁.uniform decl.varying = a.uniform decl.varying →
        EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₁.toSubst →
        ValidEqTerm₀ sig ι x x' (.inst T'.name qs ls ps a₁) →
        ValidEqTerm₀ sig ι y y' (.inst T'.name qs ls ps a₁) →
        EqSubst sig ι (((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken))
          (Subst.snoc (e := .var) (Subst.snoc (e := .var)
            (Subst.append σ (a₁.varying decl.varying).toSubst) x) y)
          (Subst.snoc (e := .var) (Subst.snoc (e := .var)
            (Subst.append σ (a₁.varying decl.varying).toSubst) x') y') :=
      fun T' a₁ x x' y y' hu has₁ hx hy => by
        refine (EqSubst.var_iff _ _ _ _).2 ⟨(EqSubst.var_iff _ _ _ _).2
          ⟨EqSubst.append_varyingTelescope I L as hσ has₁
            (by rw [hu]; exact InstanceArgs.LevelEquiv.refl _), ?_⟩, ?_⟩
        · show ValidEqTerm₀ sig ι x x' (.inst T'.name qs ls ps ((as.boundVarying decl.varying).subst
            (Subst.append σ (a₁.varying decl.varying).toSubst)))
          rw [hbound a₁ hu]
          exact hx
        · rw [Term.subst_weaken]
          show ValidEqTerm₀ sig ι y y' (.inst T'.name qs ls ps ((as.boundVarying decl.varying).subst
            (Subst.append σ (a₁.varying decl.varying).toSubst)))
          rw [hbound a₁ hu]
          exact hy
    let Pair : Name → InstanceArgs 0 [] decl.scope → TermRel := fun D' a₁ v w =>
      ∃ (j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (A' : Term 0 ((Γ.extend decl.varyingParams.length).extend 2)) (x y z : Term 0 []),
        decl.codataTypes[j]? = some T' ∧ T'.name = D' ∧ As.get j = some A' ∧
        a₁.uniform decl.varying = a.uniform decl.varying ∧
        ValidEqTerm₀ sig ι x x (.inst D' qs ls ps a₁) ∧
        ValidEqTerm₀ sig ι y y (.inst D' qs ls ps a₁) ∧
        ValidEqTerm₀ sig ι z z (A'.subst (Subst.snoc (e := .var) (Subst.snoc (e := .var)
          (Subst.append σ (a₁.varying decl.varying).toSubst) x) y)) ∧
        Computesι sig ι x v ∧ Computesι sig ι y w
    let Z : BlockFamily := fun D' A x => (∃ T' ∈ decl.codataTypes, T'.name = D') ∧
      ∃ a₁, decl.instanceRel sig ι I ρ D' (.inst D' qs ls ps a₁) A ∧ Pair D' a₁ x.1 x.2
    have hZ : Z.Respects (decl.instanceRel sig ι I ρ) := fun D' _ _ hbb _ =>
      and_congr_right fun _ => exists_congr fun _ => and_congr_left'
        ⟨fun h => (hE.isPer D').trans h hbb,
          fun h => (hE.isPer D').trans h ((hE.isPer D').symm hbb)⟩
    have hXr : Family.Respects (decl.instanceRel sig ι I ρ) (fun D b a =>
        Family.gfp (decl.instanceRel sig ι I ρ) (CodataType.blockStep decl.codataTypes
          fun X => decl.desRelAt sig ι hqp hl (X.leaf sig ι)) D b a ∨ Z D b a) :=
      fun D b b' hbb a => or_congr (Family.gfp_respects D b b' hbb a) (hZ D b b' hbb a)
    have hcons : ∀ D' b, decl.instanceRel sig ι I ρ D' b b → ∀ x, Z D' b x →
        CodataType.blockStep decl.codataTypes
          (fun X => decl.desRelAt sig ι hqp hl (X.leaf sig ι))
          (fun D b a => Family.gfp (decl.instanceRel sig ι I ρ) (CodataType.blockStep
            decl.codataTypes fun X => decl.desRelAt sig ι hqp hl (X.leaf sig ι)) D b a ∨
            Z D b a) D' b x := by
      rintro D' b - ⟨v, w⟩ ⟨-, a₁, hAb, j, T', A', x, y, z, hj, rfl, hA', hu, hx, hy, hz, hxv, hyw⟩
      have hT' := List.mem_of_getElem? hj
      have has₁ := has_of T'.name hAb
      refine ⟨T', hT', rfl, corecRel_mono (fun o₁ o₂ => (hb _ hXr T' hT' _ _ hAb o₁ o₂).1) _ _ ?_⟩
      obtain ⟨o₁, hc₁⟩ := computes_to_corec T' hT' has₁ hx hxv
      obtain ⟨o₂, hc₂⟩ := computes_to_corec T' hT' has₁ hy hyw
      have hDs := hv.destructorsAtClosedLevels hqp hl hadm has₁ T' hT'
      have hDS := DesRel.atLevels_of_substLevels hd (fun _ => Nest.map_rel₃
        (fun D' _ _ hB => BlockFamily.leaf_levelEquiv _ D' hB) _)
        (hS _ hXr T' hT' ls hl a₁ (hAI T'.name has₁))
      have obs_related : decl.desRelAt sig ι hqp hl (BlockFamily.leaf sig ι fun D b a =>
          Family.gfp (decl.instanceRel sig ι I ρ) (CodataType.blockStep decl.codataTypes
            fun X => decl.desRelAt sig ι hqp hl (X.leaf sig ι)) D b a ∨ Z D b a) T'
          (.inst T'.name qs ls ps a₁)
          (x.observation T'.name qs ls ps a₁) (y.observation T'.name qs ls ps a₁) := by
        have h'' : sig.HasCodataType T'.name decl T' := ⟨hdecl, hT', rfl⟩
        -- The substitution of the scope `Γ, w̄` at the arguments that vary of the instance.
        let θ : Subst 0 [] (Γ.extend decl.varyingParams.length) :=
          Subst.append σ (a₁.varying decl.varying).toSubst
        have hσ3 : EqSubst sig ι
          ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
            (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
            ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename Ren.weaken)).var A')
            (Subst.snoc (e := .var) (Subst.snoc (e := .var) (Subst.snoc (e := .var) θ x) y) z)
            (Subst.snoc (e := .var) (Subst.snoc (e := .var) (Subst.snoc (e := .var) θ x) y) z) :=
          (EqSubst.var_iff _ _ _ _).2 ⟨rel_ctx_eqSubst T' a₁ x x y y hu has₁ hx hy, hz⟩
        have has2 : ∀ (c₁ c₂ : Term 0 []), ((as.boundVarying decl.varying).rename
            (Ren.weakenN 2)).subst (Subst.snoc (e := .var) (Subst.snoc (e := .var) θ c₁) c₂) = a₁ :=
          fun _ _ => (InstanceArgs.subst_rename_of (fun _ => rfl) _).trans (hbound a₁ hu)
        have hcase : ∀ (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
            (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
            (ψ : ResultOwnership Grade ps₁.length), (T'.body I).Pos d p q ς Ξ Θ B ψ →
            ∃ i, decl.codataCases[i]? = some (j, T', d) := fun d p q ς ps₁ Ξ Θ B ψ hpos =>
          List.mem_iff_getElem?.1 (TypeDeclaration.mem_codataCases_of hj hpos.mem)
        have tel_closed : ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
            {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
            {ψ : ResultOwnership Grade ps₁.length} (hpos : (T'.body I).Pos d p q ς Ξ Θ B ψ)
            (c₁ c₂ : Term 0 []),
            (hpos.coindTelescope L T'.name qs ls ps (as.boundVarying decl.varying)
                (.succ .zero)).subst (Subst.snoc (e := .var) (Subst.snoc (e := .var) θ c₁) c₂) =
              (Θ.substLevels L).subst (hpos.obsSubstOf T'.name qs ls ps a₁ c₁) ∧
            (hpos.coindTelescope L T'.name qs ls ps (as.boundVarying decl.varying) .zero).subst
                (Subst.snoc (e := .var) (Subst.snoc (e := .var) θ c₁) c₂) =
              (Θ.substLevels L).subst (hpos.obsSubstOf T'.name qs ls ps a₁ c₂) :=
          fun hpos c₁ c₂ => by
            erw [hpos.coindTelescope_closed, hpos.coindTelescope_closed, has2]
            exact ⟨rfl, rfl⟩
        have res_closed : ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
            {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
            {ψ : ResultOwnership Grade ps₁.length} (hpos : (T'.body I).Pos d p q ς Ξ Θ B ψ)
            (ts : Args 0 [] ps₁),
            (hpos.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
                (.succ .zero)).subst (Subst.append (Subst.snoc (e := .var)
                  (Subst.snoc (e := .var) θ x) y) ts.toSubst) =
              (B.substLevels L).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ x) ts.toSubst) ∧
            (hpos.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
                .zero).subst (Subst.append (Subst.snoc (e := .var)
                  (Subst.snoc (e := .var) θ x) y) ts.toSubst) =
              (B.substLevels L).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ y) ts.toSubst) :=
          fun hpos ts => by
            erw [hpos.coindResult_closed, hpos.coindResult_closed, has2]
            exact ⟨rfl, rfl⟩
        have obs_closed : ∀ (d : Name) {ps₁ : List Parameter} (ts : Args 0 [] ps₁),
            ((Term.var₀ (.succ .zero) : Term 0
              ((Γ.extend decl.varyingParams.length).extend 2)).observation
                T'.name qs ls ps
                  ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁).subst
                (Subst.append (Subst.snoc (e := .var) (Subst.snoc (e := .var) θ x) y) ts.toSubst) =
              .obs T'.name qs ls ps a₁ x d ts.terms ∧
            ((Term.var₀ .zero : Term 0 ((Γ.extend decl.varyingParams.length).extend 2)).observation
                T'.name qs ls ps
                  ((as.boundVarying decl.varying).rename (Ren.weakenN 2)) d ps₁).subst
                (Subst.append (Subst.snoc (e := .var) (Subst.snoc (e := .var) θ x) y) ts.toSubst) =
              .obs T'.name qs ls ps a₁ y d ts.terms := fun d ps₁ ts => by
          erw [Term.observation_closed, Term.observation_closed, has2]
          exact ⟨rfl, rfl⟩
        have hpre' : (∃ (i : Nat) (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
            (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
            (ψ : ResultOwnership Grade ps₁.length) (hpos : (T'.body I).Pos d p q ς Ξ Θ B ψ),
            decl.codataCases[i]? = some (j, T', d) ∧
              hpos.coindTelescope L T'.name qs ls ps (as.boundVarying decl.varying) (.succ .zero) ≠
                hpos.coindTelescope L T'.name qs ls ps (as.boundVarying decl.varying) .zero) →
            sig.HasPrelude ∧ ValidTypeDeclaration sig ι Prelude.pair ∧
              ValidTypeDeclaration sig ι Prelude.unit :=
          fun ⟨i, d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, hi, hne⟩ => by
            have hpT := hpre ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, hi, hne⟩
            exact ⟨fun e he => (hent e (hpT e he)).1, (hent.hasDataType hpT.pair).2,
              (hent.hasDataType hpT.unit).2⟩
        have branch : ∀ (i : Nat) (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
            (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
            (ψ : ResultOwnership Grade ps₁.length) (hpos : (T'.body I).Pos d p q ς Ξ Θ B ψ)
            {κ₀ : Universe 0} (ts us : Args 0 [] ps₁),
            decl.codataCases[i]? = some (j, T', d) →
            EqSubst sig ι (Context.empty.append
              ((Θ.substLevels L).subst (hpos.obsSubstOf T'.name qs ls ps a₁ x)))
              ts.toSubst us.toSubst →
            ValidEqTelescope₀ sig ι κ₀
              ((Θ.substLevels L).subst (hpos.obsSubstOf T'.name qs ls ps a₁ x))
              ((Θ.substLevels L).subst (hpos.obsSubstOf T'.name qs ls ps a₁ y)) →
            ∃ (cb : CoindBranch 0 (Γ.extend decl.varyingParams.length) ps₁.length)
              (σ₁ σ₂ : Subst 0 [] cb.scope),
              CoindBranch.Of ((((ctx.append (decl.varyingTelescope hqp.inst (ls.getFin hl) as)).var
                  (.inst T'.name qs ls ps (as.boundVarying decl.varying))).var
                  ((Term.inst T'.name qs ls ps (as.boundVarying decl.varying)).rename
                    Ren.weaken)).var A')
                (hpos.coindTelescope L T'.name qs ls ps (as.boundVarying decl.varying)
                  (.succ .zero))
                (hpos.coindTelescope L T'.name qs ls ps (as.boundVarying decl.varying) .zero)
                (κΘs i) cb ∧
              EqSubst sig ι cb.ctx σ₁ σ₂ ∧
              (∀ {e} (u : Var (((Γ.extend decl.varyingParams.length).extend
                2).extend ps₁.length) e),
                σ₁ (cb.emb₁ u) = Subst.append (Subst.snoc (e := .var)
                  (Subst.snoc (e := .var) θ x) y) ts.toSubst u) ∧
              (∀ {e} (u : Var (((Γ.extend decl.varyingParams.length).extend
                2).extend ps₁.length) e),
                σ₁ (cb.emb₂ u) = Subst.append (Subst.snoc (e := .var)
                  (Subst.snoc (e := .var) θ x) y) ts.toSubst u) ∧
              (∀ {e} (u : Var (((Γ.extend decl.varyingParams.length).extend
                2).extend ps₁.length) e),
                σ₂ (cb.emb₂ u) = Subst.append (Subst.snoc (e := .var)
                  (Subst.snoc (e := .var) θ x) y) us.toSubst u) ∧
              EqSubst sig ι (Context.empty.append
                ((Θ.substLevels L).subst (hpos.obsSubstOf T'.name qs ls ps a₁ y)))
                ts.toSubst us.toSubst := by
          intro i d p q ς ps₁ Ξ Θ B ψ hpos κ₀ ts us hi hτ hΘe
          have hτy := EqSubst.of_validEqTelescope hΘe hτ
          obtain ⟨eΘ₁, eΘ₂⟩ := tel_closed hpos x y
          by_cases hΘ12 : hpos.coindTelescope L T'.name qs ls ps (as.boundVarying decl.varying)
              (.succ .zero) = hpos.coindTelescope L T'.name qs ls ps
                (as.boundVarying decl.varying) .zero
          · obtain ⟨hσ', he₁, he₂⟩ := CoindBranch.closed_same hσ3 (eΘ₁ ▸ hτ)
            exact ⟨_, _, _, .same hΘ12, hσ', he₁, he₁, he₂, hτy⟩
          · obtain ⟨hpS, hvp, hvu⟩ := hpre' ⟨i, d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, hi, hΘ12⟩
            have hS' := hΘt i j T' d p q ς ps₁ Ξ Θ B ψ hi hpos hΘ12
            have hSx := hS'.2 _ _ (rel_ctx_eqSubst T' a₁ x x y y hu has₁ hx hy)
            have hSy := hS'.2 _ _ (rel_ctx_eqSubst T' a₁ y y x x hu has₁ hy hx)
            rw [eΘ₁] at hSx
            rw [(tel_closed hpos y x).1] at hSy
            have hSxy := ValidEqTelescopeSorts₀.of_validEqTelescope hSx hSy hΘe
            have hP := (ValidEqTerm₀.pack hpS hvp hvu (Telescope.packLevel (κΘs i) .zero)
              hSxy).levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
                (.sort .type (Telescope.packLevel_packLevel _))
            have hA₁ := ValidEqTerm₀.packArgs hpS hvp hvu (Telescope.packLevel (κΘs i) .zero)
              hSxy hτ
            have hA₂ := ValidEqTerm₀.packArgs hpS hvp hvu (Telescope.packLevel (κΘs i) .zero)
              hSy hτy
            have hP' := (hA₁.conv hP.ofSort).trans hA₂.symm
            rw [← eΘ₁, ← eΘ₂] at hP hP'
            obtain ⟨σ₁, σ₂, hσ', he₁, he₂, -, he₂'⟩ :=
              CoindBranch.closed_differ hd hσ3 (eΘ₁ ▸ hτ) (eΘ₂ ▸ hτy) hP hP'
            exact ⟨_, σ₁, σ₂, .differ hΘ12, hσ', he₁, he₂, he₂', hτy⟩
        have hvB : ∀ (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
            (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
            (ψ : ResultOwnership Grade ps₁.length) (hpos : (T'.body I).Pos d p q ς Ξ Θ B ψ)
            (ts us : Args 0 [] ps₁),
            EqSubst sig ι (Context.empty.append ((Θ.substLevels Lρ).subst
              (hpos.obsSubst (x.observation T'.name qs ls ps a₁) a₁.toSubst)))
              ts.toSubst us.toSubst →
            B.blockName decl.names = none →
            ValidEqTelescope₀ sig ι ⟨.type, ((decl.sort I).atLevels ρ).level⟩
              ((Θ.substLevels Lρ).subst
                (hpos.obsSubst (x.observation T'.name qs ls ps a₁) a₁.toSubst))
              ((Θ.substLevels Lρ).subst
                (hpos.obsSubst (y.observation T'.name qs ls ps a₁) a₁.toSubst)) →
            (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append ((Θ.substLevels Lρ).subst
                (hpos.obsSubst (x.observation T'.name qs ls ps a₁) a₁.toSubst))) τ₁ τ₂ →
              ValidEqTerm₀ sig ι
                ((B.substLevels Lρ).subst (Subst.append
                  (hpos.obsSubst (x.observation T'.name qs ls ps a₁) a₁.toSubst) τ₁))
                ((B.substLevels Lρ).subst (Subst.append
                  (hpos.obsSubst (y.observation T'.name qs ls ps a₁) a₁.toSubst) τ₂))
                (.sort (hpos.sort.substLevels Lρ))) →
            ValidEqTerm₀ sig ι (((x.observation T'.name qs ls ps a₁) d ps₁).subst ts.toSubst)
              (((y.observation T'.name qs ls ps a₁) d ps₁).subst us.toSubst)
              ((B.substLevels Lρ).subst (Subst.append
                (hpos.obsSubst (x.observation T'.name qs ls ps a₁) a₁.toSubst) ts.toSubst)) := by
          intro d p q ς ps₁ Ξ Θ B ψ hpos ts us hτ hB0 hΘe hBe
          rw [Term.observation_subst_args, Term.observation_subst_args]
          have hτL := (EqSubst.substLevels_iff_atLevels L Θ (Subst.LevelEquiv.refl _)).2 hτ
          have hΘeL := ValidEqTelescope₀.levelEquiv rfl (Level.equivalence.refl _) hΘe
            (Telescope.closedValues_levelEquiv L Θ (Subst.LevelEquiv.refl _)).symm
            (Telescope.closedValues_levelEquiv L Θ (Subst.LevelEquiv.refl _)).symm
          have hBeL := (hBe ts.toSubst us.toSubst hτ).levelEquiv
            (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)).symm
            (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _)).symm
            (Term.LevelEquiv.refl _)
          obtain ⟨i, hi⟩ := hcase d p q ς ps₁ Ξ Θ B ψ hpos
          obtain ⟨cb, σ₁, σ₂, hcb, hσ', he₁, he₂, he₂', hτy⟩ :=
            branch i d p q ς ps₁ Ξ Θ B ψ hpos ts us hi hτL hΘeL
          have hox := (ValidEqTerm₀.obs hd h'' hv hqp hl hadm hpos has₁ hx
            (bs₁ := ts) (bs₂ := us) hτL).1
          have hoy := (ValidEqTerm₀.obs hd h'' hv hqp hl hadm hpos has₁ hy
            (bs₁ := ts) (bs₂ := us) hτy).1
          rw [Term.instantiate_eq_subst, Term.subst_append] at hox hoy
          obtain ⟨hrx, hry⟩ := res_closed hpos ts
          have hryu := (res_closed hpos us).2
          obtain ⟨hox₁, hoy₁⟩ := obs_closed d ts
          have hB₁ := (Term.subst_rename_of he₁ _).trans hrx
          have hB₂ := (Term.subst_rename_of he₂ _).trans hry
          have ho₁ := (Term.subst_rename_of he₁ _).trans hox₁
          have ho₂ := (Term.subst_rename_of he₂ _).trans hoy₁
          have hBv := (hBt i j T' d p q ς ps₁ Ξ Θ B ψ A' cb hi hA' hpos hcb hB0).2 σ₁ σ₂ hσ'
          have hBxv := hBv.left
          erw [Term.subst_rename_of he₁, hrx] at hBxv
          by_cases hB12 : (hpos.coindResult (ls.getFin hl) T'.name qs ls ps
              (as.boundVarying decl.varying) (.succ .zero)).rename cb.emb₁ =
              (hpos.coindResult (ls.getFin hl) T'.name qs ls ps
                (as.boundVarying decl.varying) .zero).rename cb.emb₂
          · obtain ⟨g, hg⟩ := hgs i j T' d p q ς ps₁ Ξ Θ B ψ A' cb hi hA' hpos hcb hB12
            have hgv := (hgt i j T' d p q ς ps₁ Ξ Θ B ψ A' cb g hi hA' hpos hcb hB0 hB12 hg).2
              σ₁ σ₂ hσ'
            have hBxy := hB₁.symm.trans ((congrArg (fun t => Term.subst σ₁ t) hB12).trans hB₂)
            have hgv' : ValidEqTerm₀ sig ι ((g.rename cb.ren).subst σ₁)
                ((g.rename cb.ren).subst σ₂) (.equality (κs i).quality (κs i).level
                ((B.substLevels L).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ x) ts.toSubst))
                (.obs T'.name qs ls ps a₁ x d ts.terms)
                  (.obs T'.name qs ls ps a₁ y d ts.terms)) :=
                    by
              refine (congrArg (ValidEqTerm₀ sig ι _ _) ?_).mp hgv
              rw [← hB₁, ← ho₁, ← ho₂]
              rfl
            rw [← hBxy] at hoy
            have hE := ValidEqTerm₀.equality hBxv hox.left hoy.left (Level.equivalence.refl _)
            have hxy : ValidEqTerm₀ sig ι (.obs T'.name qs ls ps a₁ x d ts.terms)
                (.obs T'.name qs ls ps a₁ y d ts.terms) _ :=
              ⟨hox.1, ValidEqTerm₀.equality_eq hE hgv'⟩
            exact (hxy.trans hoy).levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
              (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _))
          · obtain ⟨g, hg⟩ := hgsB i j T' d p q ς ps₁ Ξ Θ B ψ A' cb hi hA' hpos hcb hB12
            have hBv₂ :=
              (hBt₂ i j T' d p q ς ps₁ Ξ Θ B ψ A' cb hi hA' hpos hcb hB0 hB12).2 σ₁ σ₂ hσ'
            erw [Term.subst_rename_of he₂, Term.subst_rename_of he₂', hry, hryu] at hBv₂
            have hBB := (hBeL.sort_transfer hBxv hBv₂.symm.left).trans hBv₂.symm
            refine ValidEqTerm₀.levelEquiv ?_ (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
              (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _))
            cases hq : (κs i).quality
            · have hyB : ValidEqTerm₀ sig ι (.sort ⟨.type, .zero⟩) (.sort ⟨.type, .zero⟩)
                  (.equality .type (.succ (κs i).level) (.sort (κs i))
                    ((B.substLevels L).subst
                      (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ x) ts.toSubst))
                    ((B.substLevels L).subst
                      (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ y) ts.toSubst))) :=
                ValidEqTerm₀.of_equality_eq (ValidEqTerm₀.equality
                  (ValidEqTerm₀.sort hd (Level.equivalence.refl _)) hBB.left hBB.symm.left
                  (Level.equivalence.refl _)) hBB.2
              have hσ'' : EqSubst sig ι (cb.ctx.var (cb.resultEq (κs i)
                  (hpos.coindResult (ls.getFin hl) T'.name qs ls ps
                    (as.boundVarying decl.varying) (.succ .zero))
                  (hpos.coindResult (ls.getFin hl) T'.name qs ls ps
                    (as.boundVarying decl.varying) .zero)))
                  (Subst.snoc (e := .var) σ₁ (.sort ⟨.type, .zero⟩))
                  (Subst.snoc (e := .var) σ₂ (.sort ⟨.type, .zero⟩)) := by
                refine (EqSubst.var_iff _ _ _ _).2 ⟨hσ', ?_⟩
                refine (congrArg (ValidEqTerm₀ sig ι _ _) ?_).mpr hyB
                rw [← hB₁, ← hB₂]
                rfl
              have hgv := (hgtB i j T' d p q ς ps₁ Ξ Θ B ψ A' cb g hi hA' hpos hcb hB0 hB12
                hg).2 _ _ hσ''
              have hgv' : ValidEqTerm₀ sig ι
                  ((g.rename cb.castRen).subst (Subst.snoc (e := .var) σ₁ (.sort ⟨.type, .zero⟩)))
                  ((g.rename cb.castRen).subst (Subst.snoc (e := .var) σ₂ (.sort ⟨.type, .zero⟩)))
                  (.equality (κs i).quality (κs i).level
                  ((B.substLevels L).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ y) ts.toSubst))
                  (.transp (.sort (κs i)) ((B.substLevels L).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ x) ts.toSubst))
                    ((B.substLevels L).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ y) ts.toSubst))
                    (.var₀ .zero) (κs i) (.sort ⟨.type, .zero⟩)
                    (.obs T'.name qs ls ps a₁ x d ts.terms))
                  (.obs T'.name qs ls ps a₁ y d ts.terms)) := by
                have hw : ∀ t : Term 0 cb.scope, (t.rename Ren.weaken).subst
                    (Subst.snoc (e := .var) σ₁ (.sort ⟨.type, .zero⟩)) = t.subst σ₁ :=
                  fun t => Term.subst_rename_of (fun _ => rfl) t
                refine (congrArg (ValidEqTerm₀ sig ι _ _) ?_).mp hgv
                rw [← hB₁, ← hB₂, ← ho₁, ← ho₂, ← hw, ← hw, ← hw, ← hw]
                rfl
              have hred := Red.transp (sig := sig.interpret ι) (A := .sort (κs i))
                (t₁ := (B.substLevels L).subst
                  (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ x) ts.toSubst))
                (t₂ := (B.substLevels L).subst
                  (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ y) ts.toSubst))
                (C := .var₀ .zero) (t := .sort ⟨.type, .zero⟩)
                (u := .obs T'.name qs ls ps a₁ x d ts.terms) hq
              have hxB := hox.left.conv hBB.ofSort
              have htr := (ValidEqTerm₀.red_iff hd hred).2
                ((ValidEqTerm₀.red_iff hd hred).2 hxB).symm
              have hE := ValidEqTerm₀.equality hBv₂.left htr hoy.left (Level.equivalence.refl _)
              have hxy := (ValidEqTerm₀.red_iff hd hred).1
                ⟨htr.1, ValidEqTerm₀.equality_eq hE hgv'⟩
              exact (hxy.trans hoy).conv hBB.symm.ofSort
            · exact ValidEqTerm₀.prop_any hd hox (ValidEqTerm₀.computesToProp hBxv hq)
        exact DesRel.of_obsRel hd (decl.sort_atLevels_closedValue hqp hl).symm rfl
          (fun D _ _ h => (hE.isPer D).left h) (fun _ _ _ h => h.1)
          (hv.gfpLeaf_fieldRel hd hdecl hT' hqp hl hadm hs)
          (fun _ _ _ h t u =>
            BlockFamily.leaf_respects hE.keepsSupport hE.isPer Family.gfp_respects h t u)
          (fun D _ _ h => BlockFamily.leaf_levelEquiv _ D h)
          (fun _ _ _ _ h A' hA' => TermRel.computed_mono (fun _ _ h => .inl h) (h A' hA'))
          (hv.codataInstanceRel_sort hd hdecl hT' hqp hl hadm) Lρ (T'.body I) hDs
          (Destructors.nestAt_all decl.names _) hDS
          (fun d p q ς ps₁ Ξ Θ B ψ hpos ts us hτ hr _ hΘe hBe =>
            hvB d p q ς ps₁ Ξ Θ B ψ hpos ts us hτ
              (Term.blockName_eq_none_of_plain ((hpos.nestAt_index _).symm.trans hr)) hΘe hBe)
          (fun d p q ς ps₁ Ξ Θ B ψ hpos ts us hτ νs hr hΘe hBe _ =>
            have hN := (hpos.nestAt_index _).symm.trans hr
            have hbn : B.blockName decl.names = none := by
              cases hb : B.blockName decl.names with
              | none => rfl
              | some _ => exact nomatch hN.symm.trans ((Term.blockNest_eq_direct B).2 hb)
            .inl (hvB d p q ς ps₁ Ξ Θ B ψ hpos ts us hτ hbn hΘe hBe))
          (fun d p q ς ps₁ Ξ Θ B ψ hpos ts us hτ D' hD₀ _ hΘe hBP => by
            have hD' := (Destructors.nestAt_eq_direct _ _).1 hD₀
            rw [Term.observation_subst_args, Term.observation_subst_args]
            have hτL := (EqSubst.substLevels_iff_atLevels L Θ (Subst.LevelEquiv.refl _)).2 hτ
            have hΘeL := ValidEqTelescope₀.levelEquiv rfl (Level.equivalence.refl _) hΘe
              (Telescope.closedValues_levelEquiv L Θ (Subst.LevelEquiv.refl _)).symm
              (Telescope.closedValues_levelEquiv L Θ (Subst.LevelEquiv.refl _)).symm
            obtain ⟨i, hi⟩ := hcase d p q ς ps₁ Ξ Θ B ψ hpos
            obtain ⟨cb, σ₁, σ₂, hcb, hσ', he₁, he₂, -, hτy⟩ :=
              branch i d p q ς ps₁ Ξ Θ B ψ hpos ts us hi hτL hΘeL
            have hox := (ValidEqTerm₀.obs hd h'' hv hqp hl hadm hpos has₁ hx
              (bs₁ := ts) (bs₂ := us) hτL).1
            have hoy := (ValidEqTerm₀.obs hd h'' hv hqp hl hadm hpos has₁ hy
              (bs₁ := ts) (bs₂ := us) hτy).1
            rw [Term.instantiate_eq_subst, Term.subst_append] at hox hoy
            have hBD : B.blockName decl.names = some D' :=
              (hpos.recursionAt_index decl.names).symm.trans hD'
            obtain ⟨T'', hT'', rfl⟩ := TypeDeclaration.mem_names_of_codataTypes hT'
              (Destructors.recursionAt_mem hD')
            obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hT''
            have hidx := TypeDeclaration.idxOf?_codataTypes hnames hj'
            obtain ⟨A'', hA''⟩ := Terms.get_of_lt_length
              (hAl ▸ (List.getElem?_eq_some_iff.1 hj').1)
            -- The results at the two terms are instances of the block at a position of the
            -- arguments, at the arguments `bx` and `by'`.
            obtain ⟨SΘ, hΘ₁, -⟩ := hΘe.telRel hd
            have hTΘ := TelRel.eqSubst_iff_plain hd hΘ₁
            have hτtt := (hTΘ ts ts).1 ((TelRel.isPer hd (levelRel_isPer_lt hd _)
              (fun _ => .plain) hΘ₁).left ((hTΘ ts us).2 hτ))
            have hPos := hBP ts.toSubst ts.toSubst hτtt
            obtain ⟨lsx, lsy, bx, by', ex, ey, hlsx, hlsy, hbxy, -, huy⟩ :=
              decl.positionRel_inv_args hqp hl hpar hPos
            have hxy := hPos.1
            rw [ex, ey] at hxy
            have hbyy := has_of T''.name ((hE.isPer _).symm (hE.levelEquiv _ _ _ _ hxy
              (.inst _ _ _ hlsy.symm (InstanceArgs.LevelEquiv.refl _))))
            have hBDx : Term.LevelEquiv ((B.substLevels L).subst (Subst.append
                (hpos.obsSubstOf T'.name qs ls ps a₁ x) ts.toSubst))
                (.inst T''.name qs ls ps bx) := by
              have hE' := Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl (Subst.append
                  (hpos.obsSubstOf T'.name qs ls ps a₁ x) ts.toSubst))
              rw [Term.atLevels, Destructors.Pos.obsSubstOf_def, ex] at hE'
              exact hE'.trans (.inst _ _ _ hlsx.symm (InstanceArgs.LevelEquiv.refl _))
            have hBDy : Term.LevelEquiv ((B.substLevels L).subst
                (Subst.append (hpos.obsSubstOf T'.name qs ls ps a₁ y) ts.toSubst))
                (.inst T''.name qs ls ps by') := by
              have hE' := Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl (Subst.append
                  (hpos.obsSubstOf T'.name qs ls ps a₁ y) ts.toSubst))
              rw [Term.atLevels, Destructors.Pos.obsSubstOf_def, ey] at hE'
              exact hE'.trans (.inst _ _ _ hlsy.symm (InstanceArgs.LevelEquiv.refl _))
            have hIxy := ValidEqTerm₀.instCodata hd ⟨hdecl, hT'', rfl⟩ hv hqp hl hadm hbxy
            rw [TypeDeclaration.sortAt] at hIxy
            have hxD := hox.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hBDx
            have hyD := hoy.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hBDy
            -- The result is an instance of the block, at arguments `asR`.
            have hRform : ∃ (qsR : List Quality) (lsR : List (Level 0)) (psR : List Grade)
                (asR : InstanceArgs 0 (((Γ.extend decl.varyingParams.length).extend
                2).extend ps₁.length) decl.scope), hpos.coindResult (ls.getFin hl) T'.name qs ls ps
                (as.boundVarying decl.varying) .zero = .inst T''.name qsR lsR psR asR := by
              unfold Destructors.Pos.coindResult
              cases B with
              | inst D₀ qsB lsB psB asB =>
                have hD₀ : D₀ = T''.name := by
                  simp only [Term.blockName] at hBD
                  split at hBD
                  · exact Option.some.inj hBD
                  · cases hBD
                cases hD₀
                obtain ⟨_, _, e', _, _⟩ := Term.LevelEquiv.inst_inv_right hBDx
                simp only [Term.substLevels, Term.subst] at e'
                cases e'
                exact ⟨_, _, _, _, by simp only [Term.substLevels, Term.subst]; rfl⟩
              | _ => simp [Term.blockName] at hBD
            obtain ⟨qsR, lsR, psR, asR, hRe⟩ := hRform
            let τ : Subst 0 []
              (((Γ.extend decl.varyingParams.length).extend 2).extend ps₁.length) :=
              Subst.append (Subst.snoc (e := .var) (Subst.snoc (e := .var) θ x) y) ts.toSubst
            have hasR : InstanceArgs.LevelEquiv (asR.subst τ) by' := by
              have h₀ := (res_closed hpos ts).2
              have h₁ := hBDy
              rw [← h₀, hRe] at h₁
              obtain ⟨ls'', a', e', hls'', ha'⟩ := Term.LevelEquiv.inst_inv_right h₁
              cases e'
              exact ha'
            let a₁' : InstanceArgs 0 [] decl.scope :=
              (a.uniform decl.varying).withVarying ((asR.subst τ).varying decl.varying)
            have hu' : a₁'.uniform decl.varying = a.uniform decl.varying :=
              InstanceArgs.uniform_withVarying _ _
            have hv' : a₁'.varying decl.varying = (asR.subst τ).varying decl.varying :=
              InstanceArgs.varying_withVarying _ _
            have hle' : InstanceArgs.LevelEquiv a₁' by' := by
              have h₀ : InstanceArgs.LevelEquiv a₁' ((by'.uniform decl.varying).withVarying
                  (by'.varying decl.varying)) := InstanceArgs.LevelEquiv.withVarying
                (by rw [← hu]; exact huy.symm) (hasR.split decl.varying).2
              rwa [InstanceArgs.withVarying_split] at h₀
            have hinst : Term.LevelEquiv (.inst T''.name qs ls ps a₁')
                (.inst T''.name qs ls ps by') := .inst _ qs ps (Level.ListEquiv.refl _) hle'
            have has₁' := has_of T''.name ((hE.isPer _).symm
              (hE.levelEquiv _ _ _ _ (hAI T''.name hbyy) hinst.symm))
            have hx'v := (hxD.left.conv hIxy.ofSort).levelEquiv (Term.LevelEquiv.refl _)
              (Term.LevelEquiv.refl _) hinst.symm
            have hyD' := hyD.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
              hinst.symm
            have hy'v := hyD'.symm.left
            obtain ⟨v', hv''⟩ := inst_term_computes T'' hT'' has₁' hx'v
            obtain ⟨w', hw''⟩ := inst_term_computes T'' hT'' has₁' hy'v
            have hAtv := (hAt j' T'' A'' hj' hA'').2 _ _
              (rel_ctx_eqSubst T'' a₁' _ _ _ _ hu' has₁' hx'v hyD')
            -- The branch proves the relation of the type of the result.
            have hz : ValidEqTerm₀ sig ι (.obs T'.name qs ls ps a₁ x d ts.terms)
                (.obs T'.name qs ls ps a₁ x d ts.terms) (.inst T''.name qs ls ps a₁') →
                ∃ z, ValidEqTerm₀ sig ι z z (A''.subst (Subst.snoc (e := .var)
                  (Subst.snoc (e := .var) (Subst.append σ (a₁'.varying decl.varying).toSubst)
                    (.obs T'.name qs ls ps a₁ x d ts.terms))
                  (.obs T'.name qs ls ps a₁ y d us.terms))) := fun hxx => by
              have hout : ∀ {e} (x' : Var Γ e),
                  σ₁ (cb.outer (Ren.weakenN decl.varyingParams.length x')) = σ x' := fun x' =>
                (he₁ _).trans ((Subst.append_weakenN _ _ _).trans (Subst.append_weakenN _ _ _))
              have hbs : ((asR.varying decl.varying).rename cb.emb₂).subst σ₁ =
                  (asR.subst τ).varying decl.varying := by
                rw [Args.subst_rename_of he₂]
                exact (InstanceArgs.varying_subst _ _ _).symm
              obtain ⟨hox₁, hoy₁⟩ := obs_closed d ts
              have ho₁ := (Term.subst_rename_of he₁ _).trans hox₁
              have ho₂ := (Term.subst_rename_of he₂ _).trans hoy₁
              by_cases hB12 : (hpos.coindResult (ls.getFin hl) T'.name qs ls ps
                  (as.boundVarying decl.varying) (.succ .zero)).rename cb.emb₁ =
                  (hpos.coindResult (ls.getFin hl) T'.name qs ls ps
                    (as.boundVarying decl.varying) .zero).rename cb.emb₂
              · obtain ⟨g, hg⟩ := hgs i j T' d p q ς ps₁ Ξ Θ B ψ A' cb hi hA' hpos hcb hB12
                have hgv := (hgr i j T' d p q ς ps₁ Ξ Θ B ψ A' T''.name j' A'' cb qsR lsR psR asR g
                  hi hA' hpos hcb hBD hidx hA'' hRe hB12 hg).2 σ₁ σ₂ hσ'
                unfold CoindBranch.relAt at hgv
                rw [Term.relationAt_rename_subst_closed _ _ _ _ _ σ₁ hout, hbs] at hgv
                erw [ho₁, ho₂] at hgv
                rw [← hv'] at hgv
                exact ⟨_, hgv.left.conv (ValidEqTerm₀.propType hAtv)⟩
              · obtain ⟨g, hg⟩ := hgsB i j T' d p q ς ps₁ Ξ Θ B ψ A' cb hi hA' hpos hcb hB12
                have hBB := hIxy.levelEquiv hBDx.symm hBDy.symm (Term.LevelEquiv.refl _)
                have hyB := ValidEqTerm₀.of_equality_eq (p := .sort ⟨.type, .zero⟩)
                  (p' := .sort ⟨.type, .zero⟩) (ValidEqTerm₀.equality
                    (ValidEqTerm₀.sort hd (Level.equivalence.refl _)) hBB.left hBB.symm.left
                    (Level.equivalence.refl _)) hBB.2
                have hB₁ := (Term.subst_rename_of he₁ _).trans (res_closed hpos ts).1
                have hB₂ := (Term.subst_rename_of he₂ _).trans (res_closed hpos ts).2
                have hσ'' : EqSubst sig ι (cb.ctx.var (cb.resultEq
                    ((decl.sort hqp.inst).substLevels (ls.getFin hl))
                    (hpos.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
                      (.succ .zero))
                    (hpos.coindResult (ls.getFin hl) T'.name qs ls ps (as.boundVarying decl.varying)
                      .zero)))
                    (Subst.snoc (e := .var) σ₁ (.sort ⟨.type, .zero⟩))
                    (Subst.snoc (e := .var) σ₂ (.sort ⟨.type, .zero⟩)) := by
                  refine (EqSubst.var_iff _ _ _ _).2 ⟨hσ', ?_⟩
                  refine (congrArg (ValidEqTerm₀ sig ι _ _) ?_).mpr hyB
                  rw [← hB₁, ← hB₂]
                  rfl
                have hgv := (hgrB i j T' d p q ς ps₁ Ξ Θ B ψ A' T''.name j' A'' cb qsR lsR psR asR g
                  hi hA' hpos hcb hBD hidx hA'' hRe hB12 hg).2 _ _ hσ''
                unfold CoindBranch.castRel at hgv
                erw [Term.relationAt_rename_subst_closed
                  (fun x' => Ren.weaken
                    (cb.outer (Ren.weakenN decl.varyingParams.length x'))) _ _ _ _
                  _ (θ := σ) fun x' => hout x'] at hgv
                have hw : ∀ t : Term 0 cb.scope, (t.rename Ren.weaken).subst
                    (Subst.snoc (e := .var) σ₁ (.sort ⟨.type, .zero⟩)) = t.subst σ₁ :=
                  Term.subst_rename_of fun _ => rfl
                erw [Args.subst_rename_of (fun _ => rfl), hbs, hw, ho₂] at hgv
                rw [← hv'] at hgv
                have hred := Red.transp (sig := sig.interpret ι)
                  (A := .sort ((decl.sort hqp.inst).substLevels (ls.getFin hl)))
                  (t₁ := (((hpos.coindResult (ls.getFin hl) T'.name qs ls ps
                    (as.boundVarying decl.varying) (.succ .zero)).rename cb.emb₁).rename
                    Ren.weaken).subst (Subst.snoc (e := .var) σ₁ (.sort ⟨.type, .zero⟩)))
                  (t₂ := (((hpos.coindResult (ls.getFin hl) T'.name qs ls ps
                    (as.boundVarying decl.varying) .zero).rename cb.emb₂).rename
                    Ren.weaken).subst (Subst.snoc (e := .var) σ₁ (.sort ⟨.type, .zero⟩)))
                  (C := .var₀ .zero) (t := .sort ⟨.type, .zero⟩)
                  (u := .obs T'.name qs ls ps a₁ x d ts.terms)
                  (κ := (decl.sort hqp.inst).substLevels (ls.getFin hl)) hs
                have hX₀ := (ValidEqTerm₀.red_iff hd hred).2 hx'v
                have hAtv' := (hAt j' T'' A'' hj' hA'').2 _ _
                  (rel_ctx_eqSubst T'' a₁' _ _ _ _ hu' has₁' hX₀ hyD')
                refine ⟨_, (congrArg
                  (fun X => ValidEqTerm₀ sig ι _ _ (A''.subst (Subst.snoc (e := .var)
                  (Subst.snoc (e := .var) (Subst.append σ (a₁'.varying decl.varying).toSubst) X)
                  (.obs T'.name qs ls ps a₁ y d ts.terms)))) ?_).mp hgv.left |>.conv
                  (ValidEqTerm₀.propType hAtv')⟩
                exact congrArg (Term.transp _ _ _ _ _ _) ((hw _).trans ho₁)
            obtain ⟨z', hz'⟩ := hz hx'v
            intro A₀ hA₀
            have hA₁' := (hE.isPer _).trans (hE.levelEquiv _ _ _ _ (hAI T''.name has₁')
              (hinst.trans (.inst _ _ _ hlsy (InstanceArgs.LevelEquiv.refl _))))
              ((hE.isPer _).symm hxy)
            refine ⟨v', w', hv'', hw'', .inr ⟨⟨T'', hT'', rfl⟩, a₁',
              hE.levelEquiv _ _ _ _ hA₁' (by rw [← ex]; exact hA₀),
              j', T'', A'', _, _, z', hj', rfl, hA'', hu', hx'v, hy'v, hz', hv'', hw''⟩⟩)
      exact ⟨o₁, o₂, hc₁, hc₂,
        DesRel.obsEquiv hd (.inr hs)
          (fun D hD _ _ hP => hv.codataInstanceRel_sort hd hdecl hT' hqp hl hadm D hD _ _ hP.1)
          (.inr ⟨hDs, _, fun _ => rfl⟩)
          (fun i Y hi A a a' b b' hc => by
            rcases hc with hp | ⟨ha, hb'⟩
            · exact absurd (hs.symm.trans hp) nofun
            cases hn : (T'.body hqp.inst).nestAt decl.names i <;> simp [hn, Nest.map] at hi
            subst hi
            exact BlockFamily.leaf_congr_computes ha hb')
        hDS obs_related
        (ObsEquiv.of_computes hd ⟨hdecl, hT', rfl⟩ hqp Lρ hxv hc₁)
        (ObsEquiv.of_computes hd ⟨hdecl, hT', rfl⟩ hqp Lρ hyw hc₂)⟩
    have hT1 := ht₁.2 σ σ hσ
    have hT2 := ht₂.2 σ σ hσ
    obtain ⟨v, hv₁⟩ := inst_term_computes T hT has' hT1
    obtain ⟨w, hw₂⟩ := inst_term_computes T hT has' hT2
    have htv := ht.2 σ σ hσ
    rw [Term.relationAt_subst_closed, ← InstanceArgs.varying_subst] at htv
    have hrel := Family.gfp_coind hE.isPer hmono hZ hcons (hAI T.name has') (a := (v, w))
      ⟨⟨T, hT, rfl⟩, a, hAI T.name has', h', T, A, _, _, _, hh, rfl, hA, rfl, hT1, hT2, htv.left,
        hv₁, hw₂⟩
    exact ⟨fun _ => ⟨_, v, w, _, hcI _ _, hv₁, hw₂, .univ _ (hU T hT has'), hrel⟩,
      fun hp => absurd hp (block_not_prop T hT has')⟩
  · have e : (decl.sort hqp.inst).substLevels (ls.getFin hl) =
        ⟨.prop, ((decl.sort hqp.inst).substLevels (ls.getFin hl)).level⟩ := by
      rw [Universe.substLevels, hs]
    rw [e] at inst_in_sort
    exact ((ValidEqTermΓ.irr ht₁ ht₂ inst_in_sort).2 σ σ hσ).2

end

end Sic.Core
