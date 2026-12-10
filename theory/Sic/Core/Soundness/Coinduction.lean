module

public import Sic.Core.Coinduction
public import Sic.Core.Soundness.Packing
public import Sic.Core.Soundness.Signature
import Sic.Core.Meaning.Exactness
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


/-! ## The Rule -/

section

variable {sig : Signature} {ι : Interpretation}

/-- `(coind)` keeps the meaning. -/
theorem ValidTermΓ.coind {sigT : Signature} {Γ : Scope} {ctx : Context 0 Γ} {decl : TypeDeclaration}
    {D : Name} {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as : InstanceArgs 0 Γ decl.scope} {l' : Level 0}
    {t₁ t₂ t : Term 0 Γ} {As : Terms 0 (Γ.extend 2)} {gs : DestructorBranches 0 Γ} {h' : Nat}
    {A : Term 0 (Γ.extend 2)} {κs : Nat → Universe 0} {κΘs : Nat → List (Universe 0)}
    (hent : sig.ValidEntries ι sigT) (h : sigT.HasCodataType D decl T)
    (hqp : Instance.AsMany decl.sorts decl.grades qs ps) (hl : ls.length = decl.levels)
    (hadm : decl.constraint hqp.inst)
    (hpre : (∃ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length) (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ),
      decl.codataCases[i]? = some (j, T', d) ∧
        hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as (.succ .zero) ≠
          hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as .zero) → sigT.HasPrelude)
    (has : ValidInstanceArgsΓ sig ι ctx as
      ((decl.params hqp.inst).substLevels (ls.getFin hl)))
    (hh : decl.codataTypes[h']? = some T) (hA : As.get h' = some A)
    (hAl : As.length = decl.codataTypes.length)
    (hAt : ∀ j T' A', decl.codataTypes[j]? = some T' → As.get j = some A' →
      ValidTermΓ sig ι ((ctx.var (.inst T'.name qs ls ps as)).var
        ((Term.inst T'.name qs ls ps as).rename Ren.weaken)) A' (.sort ⟨.prop, l'⟩))
    (ht₁ : ValidTermΓ sig ι ctx t₁ (.inst D qs ls ps as))
    (ht₂ : ValidTermΓ sig ι ctx t₂ (.inst D qs ls ps as))
    (ht : ValidTermΓ sig ι ctx t ((A.subst₀ (Subst₀.liftN 1 (Subst₀.single t₁))).subst₀
      (Subst₀.single t₂)))
    (hΘt : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length),
      decl.codataCases[i]? = some (j, T', d) →
      (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
      hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as (.succ .zero) ≠
        hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as .zero →
      ValidEqTelescopeSortsΓ sig ι ((ctx.var (.inst T'.name qs ls ps as)).var
          ((Term.inst T'.name qs ls ps as).rename Ren.weaken))
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as (.succ .zero))
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as (.succ .zero)) (κΘs i))
    (hgs : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length) (A' : Term 0 (Γ.extend 2))
        (cb : CoindBranch 0 Γ ps₁.length),
      decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
      (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
      CoindBranch.Of (((ctx.var (.inst T'.name qs ls ps as)).var
          ((Term.inst T'.name qs ls ps as).rename Ren.weaken)).var A')
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as (.succ .zero))
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as .zero) (κΘs i) cb →
      (B.blockName decl.names = none →
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps as (.succ .zero)).rename cb.emb₁ =
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps as .zero).rename cb.emb₂) →
      ∃ g, gs.get i = some ⟨0, 3, cb.arity, g⟩)
    (hgsB : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length) (A' : Term 0 (Γ.extend 2))
        (cb : CoindBranch 0 Γ ps₁.length),
      decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
      (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
      CoindBranch.Of (((ctx.var (.inst T'.name qs ls ps as)).var
          ((Term.inst T'.name qs ls ps as).rename Ren.weaken)).var A')
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as (.succ .zero))
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as .zero) (κΘs i) cb →
      B.blockName decl.names = none →
      (hd.coindResult (ls.getFin hl) T'.name qs ls ps as (.succ .zero)).rename cb.emb₁ ≠
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps as .zero).rename cb.emb₂ →
      ∃ g, gs.get i = some ⟨0, 3, 1 + cb.arity, g⟩)
    (hBt : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length) (A' : Term 0 (Γ.extend 2))
        (cb : CoindBranch 0 Γ ps₁.length),
      decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
      (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
      CoindBranch.Of (((ctx.var (.inst T'.name qs ls ps as)).var
          ((Term.inst T'.name qs ls ps as).rename Ren.weaken)).var A')
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as (.succ .zero))
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as .zero) (κΘs i) cb →
      B.blockName decl.names = none →
      ValidTermΓ sig ι cb.ctx
        ((hd.coindResult (ls.getFin hl) T'.name qs ls ps as (.succ .zero)).rename cb.emb₁)
        (.sort (κs i)))
    (hBt₂ : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length) (A' : Term 0 (Γ.extend 2))
        (cb : CoindBranch 0 Γ ps₁.length),
      decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
      (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
      CoindBranch.Of (((ctx.var (.inst T'.name qs ls ps as)).var
          ((Term.inst T'.name qs ls ps as).rename Ren.weaken)).var A')
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as (.succ .zero))
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as .zero) (κΘs i) cb →
      B.blockName decl.names = none →
      (hd.coindResult (ls.getFin hl) T'.name qs ls ps as (.succ .zero)).rename cb.emb₁ ≠
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps as .zero).rename cb.emb₂ →
      ValidTermΓ sig ι cb.ctx
        ((hd.coindResult (ls.getFin hl) T'.name qs ls ps as .zero).rename cb.emb₂)
        (.sort (κs i)))
    (hgt : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length) (A' : Term 0 (Γ.extend 2))
        (cb : CoindBranch 0 Γ ps₁.length) (g : Term 0 ((Γ.extend 3).extend cb.arity)),
      decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
      (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
      CoindBranch.Of (((ctx.var (.inst T'.name qs ls ps as)).var
          ((Term.inst T'.name qs ls ps as).rename Ren.weaken)).var A')
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as (.succ .zero))
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as .zero) (κΘs i) cb →
      B.blockName decl.names = none →
      (hd.coindResult (ls.getFin hl) T'.name qs ls ps as (.succ .zero)).rename cb.emb₁ =
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps as .zero).rename cb.emb₂ →
      gs.get i = some ⟨0, 3, cb.arity, g⟩ →
      ValidTermΓ sig ι cb.ctx (g.rename cb.ren)
        (cb.obsEq (κs i) (hd.coindResult (ls.getFin hl) T'.name qs ls ps as (.succ .zero))
          ((Term.var₀ (.succ .zero) : Term 0 (Γ.extend 2)).observation T'.name qs ls ps
            (as.rename (Ren.weakenN 2)) d ps₁)
          ((Term.var₀ .zero : Term 0 (Γ.extend 2)).observation T'.name qs ls ps
            (as.rename (Ren.weakenN 2)) d ps₁)))
    (hgtB : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length) (A' : Term 0 (Γ.extend 2))
        (cb : CoindBranch 0 Γ ps₁.length) (g : Term 0 ((Γ.extend 3).extend (1 + cb.arity))),
      decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
      (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
      CoindBranch.Of (((ctx.var (.inst T'.name qs ls ps as)).var
          ((Term.inst T'.name qs ls ps as).rename Ren.weaken)).var A')
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as (.succ .zero))
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as .zero) (κΘs i) cb →
      B.blockName decl.names = none →
      (hd.coindResult (ls.getFin hl) T'.name qs ls ps as (.succ .zero)).rename cb.emb₁ ≠
        (hd.coindResult (ls.getFin hl) T'.name qs ls ps as .zero).rename cb.emb₂ →
      gs.get i = some ⟨0, 3, 1 + cb.arity, g⟩ →
      ValidTermΓ sig ι (cb.ctx.var (cb.resultEq (κs i)
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps as (.succ .zero))
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps as .zero)))
        (g.rename cb.castRen)
        (cb.castEq (κs i) (hd.coindResult (ls.getFin hl) T'.name qs ls ps as (.succ .zero))
          (hd.coindResult (ls.getFin hl) T'.name qs ls ps as .zero)
          ((Term.var₀ (.succ .zero) : Term 0 (Γ.extend 2)).observation T'.name qs ls ps
            (as.rename (Ren.weakenN 2)) d ps₁)
          ((Term.var₀ .zero : Term 0 (Γ.extend 2)).observation T'.name qs ls ps
            (as.rename (Ren.weakenN 2)) d ps₁)))
    (hgr : ∀ (i j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
        (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
        (ψ : ResultOwnership Grade ps₁.length) (A' : Term 0 (Γ.extend 2)) (D' : Name) (j' : Nat)
        (A'' : Term 0 (Γ.extend 2)) (cb : CoindBranch 0 Γ ps₁.length)
        (g : Term 0 ((Γ.extend 3).extend cb.arity)),
      decl.codataCases[i]? = some (j, T', d) → As.get j = some A' →
      (hd : (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ) →
      CoindBranch.Of (((ctx.var (.inst T'.name qs ls ps as)).var
          ((Term.inst T'.name qs ls ps as).rename Ren.weaken)).var A')
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as (.succ .zero))
        (hd.coindTelescope (ls.getFin hl) T'.name qs ls ps as .zero) (κΘs i) cb →
      B.blockName decl.names = some D' → decl.names.idxOf? D' = some j' →
      As.get j' = some A'' →
      gs.get i = some ⟨0, 3, cb.arity, g⟩ →
      ValidTermΓ sig ι cb.ctx (g.rename cb.ren)
        (cb.relAt A''
          ((Term.var₀ (.succ .zero) : Term 0 (Γ.extend 2)).observation T'.name qs ls ps
            (as.rename (Ren.weakenN 2)) d ps₁)
          ((Term.var₀ .zero : Term 0 (Γ.extend 2)).observation T'.name qs ls ps
            (as.rename (Ren.weakenN 2)) d ps₁))) :
    ValidTermΓ sig ι ctx (.coind D qs ls ps as t₁ t₂ As t gs)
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
    obtain ⟨S, hS, hU⟩ := hv.codataUnivRel hd hdecl hqp hl hadm has' hs
    have hnames := hd.nodup hdecl
    have hn := TypeDeclaration.codataTypes_nodup hnames
    let ρ : Fin decl.levels → Nat := fun i => (L i).closedValue
    let Lρ : Fin decl.levels → Level 0 := fun i => .ofNat (ρ i)
    have hmono := CodataType.BlockMono.of_desRel hd hS
    have hcI : ∀ D', Computesι sig ι (.inst D' qs ls ps a) (.inst D' qs ls ps a) :=
      fun _ => (Whnf.inst ..).computes
    have block_not_prop :
        ∀ T' ∈ decl.codataTypes, ¬ ComputesToProp sig ι (.inst T'.name qs ls ps a) :=
      fun T' hT' => Computesι.not_computesToProp hd (hcI _) (levelRel_univ_iff.2 (hU T' hT').1)
    have computes_to_corec : ∀ T' ∈ decl.codataTypes, ∀ {x v : Term 0 []},
        ValidEqTerm₀ sig ι x x (.inst T'.name qs ls ps a) → Computesι sig ι x v →
        ∃ o, v.CorecObservations T'.name o := fun T' hT' {x v} hx hxv => by
      obtain ⟨w, o, hw, hc⟩ := ValidEqTerm₀.computes_corec hd hmono hT' (hcI _)
        (levelRel_univ_iff.2 (hU T' hT').1) hx
      cases Computesι.det hd hw hxv
      exact ⟨o, hc⟩
    have inst_term_computes : ∀ T' ∈ decl.codataTypes, ∀ {x y : Term 0 []},
        ValidEqTerm₀ sig ι x y (.inst T'.name qs ls ps a) → ∃ v, Computesι sig ι x v :=
      fun T' hT' {x y} hx => by
        obtain ⟨-, w₁, -, -, -, hw₁, -⟩ := hx.2.1 (block_not_prop T' hT')
        exact ⟨w₁, hw₁⟩
    let p₀ : Parameter := ⟨Grade.one, Grade.one⟩
    have hsnoc : ∀ c₁ c₂ : Term 0 [],
        @Eq (Subst 0 [] (Γ.extend 2))
          (Subst.append σ (Args.cons (p := p₀) c₁ (Args.cons (p := p₀) c₂ .nil)).toSubst)
          (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ c₁) c₂) := fun c₁ c₂ =>
      Subst.ext fun {b} (v : Var (.var :: .var :: Γ) b) => match b, v with
        | _, .zero => rfl
        | _, .succ .zero => rfl
        | _, .succ (.succ _) => rfl
    have instantiate_two_subst : ∀ (B : Term 0 (Γ.extend 2)) (c₁ c₂ : Term 0 []),
        (B.subst (Subst.liftN 2 σ)).instantiate
            (Args.cons (p := p₀) c₁ (Args.cons (p := p₀) c₂ .nil)) =
          B.subst (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ c₁) c₂) := fun B c₁ c₂ =>
      (Term.instantiate_eq_subst _ _).trans ((Term.subst_append (n := 2) σ
        (Args.cons (p := p₀) c₁ (Args.cons (p := p₀) c₂ .nil)).toSubst B).trans
        (congrArg (fun θ : Subst 0 [] (Γ.extend 2) => B.subst θ) (hsnoc c₁ c₂)))
    have rel_ctx_eqSubst : ∀ (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (x y y' : Term 0 []),
        ValidEqTerm₀ sig ι x x (.inst T'.name qs ls ps a) →
        ValidEqTerm₀ sig ι y y' (.inst T'.name qs ls ps a) →
        EqSubst sig ι ((ctx.var (.inst T'.name qs ls ps as)).var
          ((Term.inst T'.name qs ls ps as).rename Ren.weaken))
          (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y)
          (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y') := fun T' x y y' hx hy =>
      (EqSubst.var_iff _ _ _ _).2 ⟨(EqSubst.var_iff _ _ _ _).2 ⟨hσ, hx⟩,
        by rw [Term.subst_weaken]; exact hy⟩
    have branch_ctx_eqSubst : ∀ (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (A' : Term 0 (Γ.extend 2)) (x y z : Term 0 []),
        ValidEqTerm₀ sig ι x x (.inst T'.name qs ls ps a) →
        ValidEqTerm₀ sig ι y y (.inst T'.name qs ls ps a) →
        ValidEqTerm₀ sig ι z z (A'.subst (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y)) →
        EqSubst sig ι (((ctx.var (.inst T'.name qs ls ps as)).var
          ((Term.inst T'.name qs ls ps as).rename Ren.weaken)).var A')
          (Subst.snoc (e := .var) (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y) z)
          (Subst.snoc (e := .var) (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y) z) :=
      fun T' A' x y z hx hy hz => (EqSubst.var_iff _ _ _ _).2 ⟨rel_ctx_eqSubst T' x y y hx hy, hz⟩
    let canonicalPairs : Name → TermRel := fun D' v w =>
      ∃ (j : Nat) (T' : CodataType decl.sorts decl.grades decl.levels decl.scope)
        (A' : Term 0 (Γ.extend 2)) (x y z : Term 0 []),
        decl.codataTypes[j]? = some T' ∧ T'.name = D' ∧ As.get j = some A' ∧
        ValidEqTerm₀ sig ι x x (.inst D' qs ls ps a) ∧
        ValidEqTerm₀ sig ι y y (.inst D' qs ls ps a) ∧
        ValidEqTerm₀ sig ι z z (A'.subst (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y)) ∧
        Computesι sig ι x v ∧ Computesι sig ι y w
    let Y : Name → TermRel := fun D' v w =>
      CodataType.blockRel decl.codataTypes S D' v w ∨ canonicalPairs D' v w
    have rec_rels_congr : ∀ (T' : CodataType decl.sorts decl.grades decl.levels decl.scope) i R,
        ((T'.body I).recursionAt decl.names i).map (fun D' => (Y D').computed sig ι) = some R →
        ∀ {a₁ a₁' b₁ b₁' : Term 0 []}, (Quality.type = .prop ∨
          ((∀ w, Computesι sig ι a₁ w ↔ Computesι sig ι a₁' w) ∧
            ∀ w, Computesι sig ι b₁ w ↔ Computesι sig ι b₁' w)) → (R a₁ b₁ ↔ R a₁' b₁') := by
      intro T' i R hi a₁ a₁' b₁ b₁' hab
      cases hr : (T'.body I).recursionAt decl.names i with
      | none => rw [hr] at hi; cases hi
      | some D' =>
        rw [hr] at hi
        cases hi
        rcases hab with hab | ⟨ha, hb⟩
        · cases hab
        · exact ⟨fun ⟨v, w, hv, hw, h⟩ => ⟨v, w, (ha v).1 hv, (hb w).1 hw, h⟩,
            fun ⟨v, w, hv, hw, h⟩ => ⟨v, w, (ha v).2 hv, (hb w).2 hw, h⟩⟩
    have consistent : ∀ T' ∈ decl.codataTypes, ∀ v w, canonicalPairs T'.name v w →
        corecRel T'.name (S Y T') v w := by
      intro T' hT' v w hvw
      obtain ⟨j, T'', A', x, y, z, hj, hn', hA', hx, hy, hz, hxv, hyw⟩ := hvw
      cases List.eq_of_nodup_map hn (List.mem_of_getElem? hj) hT' hn'
      have h'' : sig.HasCodataType T'.name decl T' := ⟨hdecl, hT', rfl⟩
      have hσ3 : EqSubst sig ι (((ctx.var (.inst T'.name qs ls ps as)).var
          ((Term.inst T'.name qs ls ps as).rename Ren.weaken)).var A')
          (Subst.snoc (e := .var) (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y) z)
              (Subst.snoc (e := .var) (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y) z) :=
        branch_ctx_eqSubst T' A' x y z hx hy hz
      have has2 : ∀ (c₁ c₂ : Term 0 []), (as.rename (Ren.weakenN 2)).subst
          (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ c₁) c₂) = a :=
        fun _ _ => InstanceArgs.subst_rename_of (fun _ => rfl) as
      have hcase : ∀ (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length), (T'.body I).Pos d p q ς Ξ Θ B ψ →
          ∃ i, decl.codataCases[i]? = some (j, T', d) := fun d p q ς ps₁ Ξ Θ B ψ hpos =>
        List.mem_iff_getElem?.1 (TypeDeclaration.mem_codataCases_of hj hpos.mem)
      -- The telescope and the result of a destructor at each term, at the closed substitution.
      have tel_closed : ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
          {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
          {ψ : ResultOwnership Grade ps₁.length} (hpos : (T'.body I).Pos d p q ς Ξ Θ B ψ)
          (c₁ c₂ : Term 0 []),
          (hpos.coindTelescope L T'.name qs ls ps as (.succ .zero)).subst
              (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ c₁) c₂) =
            (Θ.substLevels L).subst (hpos.obsSubstOf T'.name qs ls ps a c₁) ∧
          (hpos.coindTelescope L T'.name qs ls ps as .zero).subst
              (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ c₁) c₂) =
            (Θ.substLevels L).subst (hpos.obsSubstOf T'.name qs ls ps a c₂) :=
        fun hpos c₁ c₂ => by
          erw [hpos.coindTelescope_closed, hpos.coindTelescope_closed, has2]
          exact ⟨rfl, rfl⟩
      have res_closed : ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
          {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
          {ψ : ResultOwnership Grade ps₁.length} (hpos : (T'.body I).Pos d p q ς Ξ Θ B ψ)
          (ts : Args 0 [] ps₁),
          (hpos.coindResult (ls.getFin hl) T'.name qs ls ps as (.succ .zero)).subst
              (Subst.append (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y) ts.toSubst) =
            (B.substLevels L).subst
              (Subst.append (hpos.obsSubstOf T'.name qs ls ps a x) ts.toSubst) ∧
          (hpos.coindResult (ls.getFin hl) T'.name qs ls ps as .zero).subst
              (Subst.append (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y) ts.toSubst) =
            (B.substLevels L).subst
              (Subst.append (hpos.obsSubstOf T'.name qs ls ps a y) ts.toSubst) :=
        fun hpos ts => by
          erw [hpos.coindResult_closed, hpos.coindResult_closed, has2]
          exact ⟨rfl, rfl⟩
      have obs_closed : ∀ (d : Name) {ps₁ : List Parameter} (ts : Args 0 [] ps₁),
          ((Term.var₀ (.succ .zero) : Term 0 (Γ.extend 2)).observation T'.name qs ls ps
              (as.rename (Ren.weakenN 2)) d ps₁).subst
                  (Subst.append (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y) ts.toSubst)
                  =
            .obs T'.name qs ls ps a x d ts.terms ∧
          ((Term.var₀ .zero : Term 0 (Γ.extend 2)).observation T'.name qs ls ps
              (as.rename (Ren.weakenN 2)) d ps₁).subst
                  (Subst.append (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y) ts.toSubst)
                  =
            .obs T'.name qs ls ps a y d ts.terms := fun d ps₁ ts => by
        erw [Term.observation_closed, Term.observation_closed, has2]
        exact ⟨rfl, rfl⟩
      have hpre' : (∃ (i : Nat) (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length) (hpos : (T'.body I).Pos d p q ς Ξ Θ B ψ),
          decl.codataCases[i]? = some (j, T', d) ∧
            hpos.coindTelescope L T'.name qs ls ps as (.succ .zero) ≠
              hpos.coindTelescope L T'.name qs ls ps as .zero) →
          sig.HasPrelude ∧ ValidTypeDeclaration sig ι Prelude.pair ∧
            ValidTypeDeclaration sig ι Prelude.unit :=
        fun ⟨i, d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, hi, hne⟩ => by
          have hpT := hpre ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, hi, hne⟩
          exact ⟨fun e he => (hent e (hpT e he)).1, (hent.hasDataType hpT.pair).2,
            (hent.hasDataType hpT.unit).2⟩
      -- The context of the branch of a destructor has a closed substitution.
      have branch : ∀ (i : Nat) (d : Name) (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
          (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
          (ψ : ResultOwnership Grade ps₁.length) (hpos : (T'.body I).Pos d p q ς Ξ Θ B ψ)
          {κ₀ : Universe 0} (ts us : Args 0 [] ps₁),
          decl.codataCases[i]? = some (j, T', d) →
          EqSubst sig ι (Context.empty.append
            ((Θ.substLevels L).subst (hpos.obsSubstOf T'.name qs ls ps a x))) ts.toSubst us.toSubst
                →
          ValidEqTelescope₀ sig ι κ₀
            ((Θ.substLevels L).subst (hpos.obsSubstOf T'.name qs ls ps a x))
            ((Θ.substLevels L).subst (hpos.obsSubstOf T'.name qs ls ps a y)) →
          ∃ (cb : CoindBranch 0 Γ ps₁.length) (σ₁ σ₂ : Subst 0 [] cb.scope),
            CoindBranch.Of (((ctx.var (.inst T'.name qs ls ps as)).var
                ((Term.inst T'.name qs ls ps as).rename Ren.weaken)).var A')
              (hpos.coindTelescope L T'.name qs ls ps as (.succ .zero))
              (hpos.coindTelescope L T'.name qs ls ps as .zero) (κΘs i) cb ∧
            EqSubst sig ι cb.ctx σ₁ σ₂ ∧
            (∀ {e} (u : Var ((Γ.extend 2).extend ps₁.length) e),
              σ₁ (cb.emb₁ u) = Subst.append (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y)
                  ts.toSubst u) ∧
            (∀ {e} (u : Var ((Γ.extend 2).extend ps₁.length) e),
              σ₁ (cb.emb₂ u) = Subst.append (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y)
                  ts.toSubst u) ∧
            (∀ {e} (u : Var ((Γ.extend 2).extend ps₁.length) e),
              σ₂ (cb.emb₂ u) = Subst.append (Subst.snoc (e := .var) (Subst.snoc (e := .var) σ x) y)
                  us.toSubst u) ∧
            EqSubst sig ι (Context.empty.append
              ((Θ.substLevels L).subst (hpos.obsSubstOf T'.name qs ls ps a y)))
              ts.toSubst us.toSubst := by
        intro i d p q ς ps₁ Ξ Θ B ψ hpos κ₀ ts us hi hτ hΘe
        have hτy := EqSubst.of_validEqTelescope hΘe hτ
        obtain ⟨eΘ₁, eΘ₂⟩ := tel_closed hpos x y
        by_cases hΘ12 : hpos.coindTelescope L T'.name qs ls ps as (.succ .zero) =
            hpos.coindTelescope L T'.name qs ls ps as .zero
        · obtain ⟨hσ', he₁, he₂⟩ := CoindBranch.closed_same hσ3 (eΘ₁ ▸ hτ)
          exact ⟨_, _, _, .same hΘ12, hσ', he₁, he₁, he₂, hτy⟩
        · obtain ⟨hpS, hvp, hvu⟩ := hpre' ⟨i, d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hpos, hi, hΘ12⟩
          have hS := hΘt i j T' d p q ς ps₁ Ξ Θ B ψ hi hpos hΘ12
          have hSx := hS.2 _ _ (rel_ctx_eqSubst T' x y y hx hy)
          have hSy := hS.2 _ _ (rel_ctx_eqSubst T' y x x hy hx)
          rw [eΘ₁] at hSx
          rw [(tel_closed hpos y x).1] at hSy
          have hSxy := ValidEqTelescopeSorts₀.of_validEqTelescope hSx hSy hΘe
          have hP := (ValidEqTerm₀.pack hpS hvp hvu (Telescope.packLevel (κΘs i) .zero)
            hSxy).levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
              (.sort .type (Telescope.packLevel_packLevel _))
          have hA₁ := ValidEqTerm₀.packArgs hpS hvp hvu (Telescope.packLevel (κΘs i) .zero) hSxy hτ
          have hA₂ := ValidEqTerm₀.packArgs hpS hvp hvu (Telescope.packLevel (κΘs i) .zero) hSy hτy
          have hP' := (hA₁.conv hP.ofSort).trans hA₂.symm
          rw [← eΘ₁, ← eΘ₂] at hP hP'
          obtain ⟨σ₁, σ₂, hσ', he₁, he₂, -, he₂'⟩ :=
            CoindBranch.closed_differ hd hσ3 (eΘ₁ ▸ hτ) (eΘ₂ ▸ hτy) hP hP'
          exact ⟨_, σ₁, σ₂, .differ hΘ12, hσ', he₁, he₂, he₂', hτy⟩
      have obs_related :
          S Y T' (x.observation T'.name qs ls ps a) (y.observation T'.name qs ls ps a) :=
        DesRel.of_obsRel hd Lρ (T'.body I) (hv.destructorsAtClosedLevels hqp hl hadm has' T' hT')
          (fun i hi => by rw [hi]; rfl)
          (fun i D' hi => by rw [hi]; exact ⟨_, rfl⟩)
          (DesRel.atLevels_of_substLevels hd (hS Y T' hT'))
          (fun d p q ς ps₁ Ξ Θ B ψ hpos ts us hτ hr _ hΘe hBe => by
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
            have hB0 : B.blockName decl.names = none :=
              (hpos.recursionAt_index decl.names).symm.trans hr
            have hox := (ValidEqTerm₀.obs hd h'' hv hqp hl hadm hpos has' hx
              (bs₁ := ts) (bs₂ := us) hτL).1
            have hoy := (ValidEqTerm₀.obs hd h'' hv hqp hl hadm hpos has' hy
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
            by_cases hB12 : (hpos.coindResult (ls.getFin hl) T'.name qs ls ps as
                (.succ .zero)).rename cb.emb₁ =
                (hpos.coindResult (ls.getFin hl) T'.name qs ls ps as .zero).rename cb.emb₂
            · obtain ⟨g, hg⟩ := hgs i j T' d p q ς ps₁ Ξ Θ B ψ A' cb hi hA' hpos hcb fun _ => hB12
              have hgv := (hgt i j T' d p q ς ps₁ Ξ Θ B ψ A' cb g hi hA' hpos hcb hB0 hB12 hg).2
                σ₁ σ₂ hσ'
              have hBxy := hB₁.symm.trans ((congrArg (fun t => Term.subst σ₁ t) hB12).trans hB₂)
              have hgv' : ValidEqTerm₀ sig ι ((g.rename cb.ren).subst σ₁)
                  ((g.rename cb.ren).subst σ₂) (.equality (κs i).quality (κs i).level
                  ((B.substLevels L).subst
                  (Subst.append (hpos.obsSubstOf T'.name qs ls ps a x) ts.toSubst))
                  (.obs T'.name qs ls ps a x d ts.terms) (.obs T'.name qs ls ps a y d ts.terms)) :=
                      by
                refine (congrArg (ValidEqTerm₀ sig ι _ _) ?_).mp hgv
                rw [← hB₁, ← ho₁, ← ho₂]
                rfl
              rw [← hBxy] at hoy
              have hE := ValidEqTerm₀.equality hBxv hox.left hoy.left (Level.equivalence.refl _)
              have hxy : ValidEqTerm₀ sig ι (.obs T'.name qs ls ps a x d ts.terms)
                  (.obs T'.name qs ls ps a y d ts.terms) _ :=
                ⟨hox.1, ValidEqTerm₀.equality_eq hE hgv'⟩
              exact (hxy.trans hoy).levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _)
                (Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl _))
            · obtain ⟨g, hg⟩ := hgsB i j T' d p q ς ps₁ Ξ Θ B ψ A' cb hi hA' hpos hcb hB0 hB12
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
                        (Subst.append (hpos.obsSubstOf T'.name qs ls ps a x) ts.toSubst))
                      ((B.substLevels L).subst
                        (Subst.append (hpos.obsSubstOf T'.name qs ls ps a y) ts.toSubst))) :=
                  ValidEqTerm₀.of_equality_eq (ValidEqTerm₀.equality
                    (ValidEqTerm₀.sort hd (Level.equivalence.refl _)) hBB.left hBB.symm.left
                    (Level.equivalence.refl _)) hBB.2
                have hσ'' : EqSubst sig ι (cb.ctx.var (cb.resultEq (κs i)
                    (hpos.coindResult (ls.getFin hl) T'.name qs ls ps as (.succ .zero))
                    (hpos.coindResult (ls.getFin hl) T'.name qs ls ps as .zero)))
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
                  (Subst.append (hpos.obsSubstOf T'.name qs ls ps a y) ts.toSubst))
                    (.transp (.sort (κs i)) ((B.substLevels L).subst
                  (Subst.append (hpos.obsSubstOf T'.name qs ls ps a x) ts.toSubst))
                      ((B.substLevels L).subst
                  (Subst.append (hpos.obsSubstOf T'.name qs ls ps a y) ts.toSubst))
                      (.var₀ .zero) (κs i) (.sort ⟨.type, .zero⟩)
                      (.obs T'.name qs ls ps a x d ts.terms))
                    (.obs T'.name qs ls ps a y d ts.terms)) := by
                  have hw : ∀ t : Term 0 cb.scope, (t.rename Ren.weaken).subst
                      (Subst.snoc (e := .var) σ₁ (.sort ⟨.type, .zero⟩)) = t.subst σ₁ :=
                    fun t => Term.subst_rename_of (fun _ => rfl) t
                  refine (congrArg (ValidEqTerm₀ sig ι _ _) ?_).mp hgv
                  rw [← hB₁, ← hB₂, ← ho₁, ← ho₂, ← hw, ← hw, ← hw, ← hw]
                  rfl
                have hred := Red.transp (sig := sig.interpret ι) (A := .sort (κs i))
                  (t₁ := (B.substLevels L).subst
                    (Subst.append (hpos.obsSubstOf T'.name qs ls ps a x) ts.toSubst))
                  (t₂ := (B.substLevels L).subst
                    (Subst.append (hpos.obsSubstOf T'.name qs ls ps a y) ts.toSubst))
                  (C := .var₀ .zero) (t := .sort ⟨.type, .zero⟩)
                  (u := .obs T'.name qs ls ps a x d ts.terms) hq
                have hxB := hox.left.conv hBB.ofSort
                have htr := (ValidEqTerm₀.red_iff hd hred).2
                  ((ValidEqTerm₀.red_iff hd hred).2 hxB).symm
                have hE := ValidEqTerm₀.equality hBv₂.left htr hoy.left (Level.equivalence.refl _)
                have hxy := (ValidEqTerm₀.red_iff hd hred).1
                  ⟨htr.1, ValidEqTerm₀.equality_eq hE hgv'⟩
                exact (hxy.trans hoy).conv hBB.symm.ofSort
              · exact ValidEqTerm₀.prop_any hd hox (ValidEqTerm₀.computesToProp hBxv hq))
          (fun d p q ς ps₁ Ξ Θ B ψ hpos ts us hτ D' R hD' hR e _ hΘe hBr => by
            rw [hD'] at hR
            cases hR
            rw [Term.observation_subst_args, Term.observation_subst_args]
            have hτL := (EqSubst.substLevels_iff_atLevels L Θ (Subst.LevelEquiv.refl _)).2 hτ
            have hΘeL := ValidEqTelescope₀.levelEquiv rfl (Level.equivalence.refl _) hΘe
              (Telescope.closedValues_levelEquiv L Θ (Subst.LevelEquiv.refl _)).symm
              (Telescope.closedValues_levelEquiv L Θ (Subst.LevelEquiv.refl _)).symm
            obtain ⟨i, hi⟩ := hcase d p q ς ps₁ Ξ Θ B ψ hpos
            obtain ⟨cb, σ₁, σ₂, hcb, hσ', he₁, he₂, -, hτy⟩ :=
              branch i d p q ς ps₁ Ξ Θ B ψ hpos ts us hi hτL hΘeL
            have hox := (ValidEqTerm₀.obs hd h'' hv hqp hl hadm hpos has' hx
              (bs₁ := ts) (bs₂ := us) hτL).1
            have hoy := (ValidEqTerm₀.obs hd h'' hv hqp hl hadm hpos has' hy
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
            obtain ⟨g, hg⟩ := hgs i j T' d p q ς ps₁ Ξ Θ B ψ A' cb hi hA' hpos hcb
              fun h => by rw [hBD] at h; cases h
            have hBDx : Term.LevelEquiv ((B.substLevels L).subst (Subst.append
                (hpos.obsSubstOf T'.name qs ls ps a x) ts.toSubst))
                (.inst T''.name qs ls ps a) := by
              have hE := Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl (Subst.append
                  (hpos.obsSubstOf T'.name qs ls ps a x) ts.toSubst))
              rw [Term.atLevels, Destructors.Pos.obsSubstOf_def, e] at hE
              exact hE.trans (decl.blockInstance_atLevels_subst hqp hl a _)
            have hBDy : Term.LevelEquiv ((B.substLevels L).subst (Subst.append
                (hpos.obsSubstOf T'.name qs ls ps a y) ts.toSubst))
                (.inst T''.name qs ls ps a) := by
              have hE := Term.closedValues_levelEquiv L B (Subst.LevelEquiv.refl (Subst.append
                  (hpos.obsSubstOf T'.name qs ls ps a y) ts.toSubst))
              rw [Term.atLevels, Destructors.Pos.obsSubstOf_def, hBr ts.toSubst] at hE
              exact hE.trans (decl.blockInstance_atLevels_subst hqp hl a _)
            have hxD := hox.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hBDx
            have hyD := hoy.levelEquiv (Term.LevelEquiv.refl _) (Term.LevelEquiv.refl _) hBDy
            have hx'v := hxD.left
            have hy'v := hyD.symm.left
            obtain ⟨v', hv'⟩ := inst_term_computes T'' hT'' hx'v
            obtain ⟨w', hw'⟩ := inst_term_computes T'' hT'' hy'v
            have hgv := (hgr i j T' d p q ς ps₁ Ξ Θ B ψ A' T''.name j' A'' cb g hi hA' hpos hcb
              hBD hidx hA'' hg).2 σ₁ σ₂ hσ'
            have hout : ∀ {e} (u : Var Γ e), σ₁ (cb.outer u) = σ u := fun u =>
              (he₁ _).trans (Subst.append_weakenN _ _ _)
            have hgv' : ValidEqTerm₀ sig ι ((g.rename cb.ren).subst σ₁)
                ((g.rename cb.ren).subst σ₂) (A''.subst (Subst.snoc (e := .var)
                (Subst.snoc (e := .var) σ (.obs T'.name qs ls ps a x d ts.terms))
                (.obs T'.name qs ls ps a y d ts.terms))) := by
              refine (congrArg (ValidEqTerm₀ sig ι _ _) ?_).mp hgv
              refine (Term.instantiate_subst (ps := [p₀, p₀]) σ₁
                (A''.rename (Ren.liftN 2 cb.outer))
                (Args.cons (((Term.var₀ (.succ .zero) : Term 0 (Γ.extend 2)).observation T'.name
                  qs ls ps (as.rename (Ren.weakenN 2)) d ps₁).rename cb.emb₁)
                  (Args.cons (((Term.var₀ .zero : Term 0 (Γ.extend 2)).observation T'.name
                    qs ls ps (as.rename (Ren.weakenN 2)) d ps₁).rename cb.emb₂) .nil))).trans ?_
              erw [Term.subst_rename_of (Subst.liftN_rename_of 2 hout)]
              obtain ⟨hox₁, hoy₁⟩ := obs_closed d ts
              refine Eq.trans ?_ (instantiate_two_subst A'' _ _)
              exact congrArg _ (congr (congrArg Args.cons ((Term.subst_rename_of he₁ _).trans hox₁))
                (congr (congrArg Args.cons ((Term.subst_rename_of he₂ _).trans hoy₁)) rfl))
            have hAtv := (hAt j' T'' A'' hj' hA'').2 _ _ (rel_ctx_eqSubst T'' _ _ _ hx'v hyD)
            have rel_at_second := hgv'.left.conv (ValidEqTerm₀.propType hAtv)
            exact ⟨v', w', hv', hw', .inr ⟨j', T'', A'', _, _, _, hj', rfl, hA'', hx'v, hy'v,
              rel_at_second, hv', hw'⟩⟩)
      obtain ⟨o₁, hc₁⟩ := computes_to_corec T' hT' hx hxv
      obtain ⟨o₂, hc₂⟩ := computes_to_corec T' hT' hy hyw
      exact ⟨o₁, o₂, hc₁, hc₂, DesRel.obsEquiv hd (.inr hs)
        (.inr ⟨hv.destructorsAtClosedLevels hqp hl hadm has' T' hT', fun i hi => by rw [hi]; rfl⟩)
        (rec_rels_congr T') (DesRel.atLevels_of_substLevels hd (hS Y T' hT')) obs_related
        (ObsEquiv.of_computes hd ⟨hdecl, hT', rfl⟩ hqp Lρ hxv hc₁)
        (ObsEquiv.of_computes hd ⟨hdecl, hT', rfl⟩ hqp Lρ hyw hc₂)⟩
    have hT1 := ht₁.2 σ σ hσ
    have hT2 := ht₂.2 σ σ hσ
    obtain ⟨v, hv₁⟩ := inst_term_computes T hT hT1
    obtain ⟨w, hw₂⟩ := inst_term_computes T hT hT2
    have htv := (congrArg (ValidEqTerm₀ sig ι _ _)
      ((Term.instantiate_subst (ps := [p₀, p₀]) σ A (Args.cons t₁ (Args.cons t₂ .nil))).trans
        (instantiate_two_subst A _ _))).mp (ht.2 σ σ hσ)
    have canonical_related : CodataType.blockRel decl.codataTypes S T.name v w :=
      CodataType.blockRel_coind hmono consistent
        ⟨h', T, A, _, _, _, hh, rfl, hA, hT1, hT2, htv.left, hv₁, hw₂⟩
    exact ⟨fun _ => ⟨_, v, w, _, hcI _, hv₁, hw₂, .univ _ (levelRel_univ_iff.2 (hU T hT).1),
      canonical_related⟩, fun hp => absurd hp (block_not_prop T hT)⟩
  · have e : (decl.sort hqp.inst).substLevels (ls.getFin hl) =
        ⟨.prop, ((decl.sort hqp.inst).substLevels (ls.getFin hl)).level⟩ := by
      rw [Universe.substLevels, hs]
    rw [e] at inst_in_sort
    exact ((ValidEqTermΓ.irr ht₁ ht₂ inst_in_sort).2 σ σ hσ).2

end

end Sic.Core
