module

public import Sic.Core.Meaning
import Sic.Core.Meaning.Judgments
import Sic.Core.Meaning.Levels.Substitution
import Sic.Core.Soundness.Closed

/-!
# Equal Substitutions

This module states the properties of the equal closed substitutions `eq(Γ)` of a context that the
soundness of the rules uses.

ADE prove the symmetry and the transitivity of their equal substitutions in
`Definition/LogicalRelation/Substitution.agda`, by recursion on the context, whose variables are of
the first order only, so that no telescope occurs there.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Substitutions of a Context Extended by a Telescope

A substitution of the context `Γ, Θ` is a substitution `θ` of `Γ` followed by a substitution `σ` of
the variables of `Θ`, written `(θ, σ)`, which `Subst.append` builds and `Subst.dropN` and
`Subst.topN` take apart. -/

/-- The substitution `σ` of the scope `Γ` extended by `n` variables, on the variables of `Γ`. -/
def Subst.dropN {Ξ Γ : Scope} (n : Nat) (σ : Subst k Ξ (Γ.extend n)) : Subst k Ξ Γ :=
  fun x => σ (x.weakenN n)

/-- The substitution `σ` of the scope `Γ` extended by `n` variables, on these variables. -/
def Subst.topN {Ξ Γ : Scope} (n : Nat) (σ : Subst k Ξ (Γ.extend n)) :
    Subst k Ξ (Scope.extend [] n) :=
  fun x => σ (Ren.liftN n Ren.empty x)

theorem Subst.ext {Ξ Γ : Scope} {σ σ' : Subst k Ξ Γ} (h : ∀ {a} (x : Var Γ a), σ x = σ' x) :
    @Eq (Subst k Ξ Γ) σ σ' := by
  funext a x
  exact h x

theorem Term.subst_append {Γ : Scope} {n : Nat} (σ : Subst k [] Γ)
    (τ : Subst k [] (Scope.extend [] n)) (t : Term k (Γ.extend n)) :
    (t.subst (Subst.liftN n σ)).subst τ = t.subst (Subst.append σ τ) :=
  Term.subst_subst_of (fun x => (Subst.append_eq_liftN σ τ x).symm) t

theorem Args.subst_append {Γ : Scope} {n : Nat} (σ : Subst k [] Γ)
    (τ : Subst k [] (Scope.extend [] n)) {ps : List Parameter} (ts : Args k (Γ.extend n) ps) :
    (ts.subst (Subst.liftN n σ)).subst τ = ts.subst (Subst.append σ τ) :=
  Args.subst_subst_of (fun x => (Subst.append_eq_liftN σ τ x).symm) ts

theorem Args.bound_subst_toSubst :
    {ps : List Parameter} → (ts : Args k [] ps) → (Args.bound (Γ := []) ps).subst ts.toSubst = ts
  | [], .nil => rfl
  | _ :: ps, .cons t ts => by
    show Args.cons ((Term.var₀ (Var.weakenN ps.length .zero)).subst
        (Subst.append (Subst.closedSingle t) ts.toSubst))
      ((Args.bound (Γ := [.var]) ps).subst (Subst.append (Subst.closedSingle t) ts.toSubst)) = _
    rw [← Args.subst_append, Args.bound_subst, Args.bound_subst_toSubst ts]
    congr 1
    show (Subst.append (Subst.closedSingle t) ts.toSubst (Var.weakenN ps.length .zero)).instantiate
      .nil = t
    rw [Subst.append_weakenN]
    rfl

theorem Term.subst_append_rename_weakenN {Γ : Scope} {n : Nat} (σ : Subst k [] Γ)
    (τ : Subst k [] (Scope.extend [] n)) (t : Term k Γ) :
    (t.rename (Ren.weakenN n)).subst (Subst.append σ τ) = t.subst σ :=
  Term.subst_rename_of (fun x => Subst.append_weakenN σ τ x) t

theorem Subst.dropN_append {Γ : Scope} {n : Nat} (σ : Subst k [] Γ)
    (τ : Subst k [] (Scope.extend [] n)) {a : Scope.Entry} (x : Var Γ a) :
    Subst.dropN n (Subst.append σ τ) x = σ x :=
  Subst.append_weakenN σ τ x

theorem Subst.topN_append {Γ : Scope} {n : Nat} (σ : Subst k [] Γ)
    (τ : Subst k [] (Scope.extend [] n)) {a : Scope.Entry} (x : Var (Scope.extend [] n) a) :
    Subst.topN n (Subst.append σ τ) x = τ x :=
  Subst.append_liftN_empty σ τ x

theorem Subst.dropN_append_succ {Γ : Scope} {n : Nat} (σ : Subst k [] Γ)
    (τ : Subst k [] (Scope.extend [.var] n)) {a : Scope.Entry} (x : Var (.var :: Γ) a) :
    (Subst.lift σ x).subst (Subst.liftN a.params.length (Subst.dropN n τ)) =
      Subst.dropN n (Subst.append (n := n + 1) σ τ) x := by
  refine Eq.trans ?_
    (Subst.append_eq_liftN (n := n + 1) σ τ (Var.weakenN (Γ := .var :: Γ) n x)).symm
  show _ = (Subst.liftN n (Subst.lift σ) (x.weakenN n)).subst (Subst.liftN a.params.length τ)
  rw [Subst.liftN_weakenN, Term.subst_rename_of (Subst.liftN_rename_of a.params.length
    (α := Ren.weakenN n) (θ' := Subst.dropN n τ) fun _ => rfl)]

theorem Subst.dropN_append_zero {Γ : Scope} {n : Nat} (σ : Subst k [] Γ)
    (τ : Subst k [] (Scope.extend [.var] n)) :
    Subst.dropN n (Subst.append (n := n + 1) σ τ) .zero = Subst.dropN n τ .zero :=
  (Subst.dropN_append_succ σ τ .zero).symm

theorem Subst.dropN_topN_zero {Γ : Scope} {n : Nat} (σ : Subst k [] (Scope.extend (.var :: Γ) n)) :
    Subst.dropN n (Subst.topN (Γ := Γ) (n + 1) σ) .zero = Subst.dropN n σ .zero := by
  show σ (Ren.liftN n (Ren.lift Ren.empty) (Var.weakenN n .zero)) = σ (Var.weakenN n .zero)
  rw [Ren.liftN_weakenN]
  rfl

theorem Subst.topN_topN {Γ : Scope} {n : Nat} (σ : Subst k [] (Scope.extend (.var :: Γ) n)) :
    @Eq (Subst k [] (Scope.extend [] n)) (Subst.topN n (Subst.topN (Γ := Γ) (n + 1) σ))
      (Subst.topN n σ) :=
  Subst.ext fun x => congrArg (fun y => σ y)
    (Ren.liftN_comp_of n (α₃ := Ren.empty) (fun y => by cases y) x)

/-- The arguments of a telescope that a closed substitution of its variables gives them, the first
one first. -/
def Subst.args : (ps : List Parameter) → Subst k [] (Scope.extend [] ps.length) → Args k [] ps
  | [], _ => .nil
  | _ :: ps, τ =>
    .cons (Subst.dropN (Γ := [.var]) ps.length τ .zero) (Subst.args ps (Subst.topN ps.length τ))

theorem Subst.args_toSubst : (ps : List Parameter) → (τ : Subst k [] (Scope.extend [] ps.length)) →
    @Eq (Subst k [] (Scope.extend [] ps.length)) (Subst.args ps τ).toSubst τ
  | [], _ => Subst.ext fun x => nomatch x
  | _ :: ps, τ => Subst.ext fun x => by
    show Subst.append (Subst.closedSingle _) (Subst.args ps _).toSubst x = τ x
    rcases Var.cases_extend (Γ := [.var]) ps.length x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [Subst.append_weakenN]
      cases y with
      | zero => rfl
      | succ y => nomatch y
    · rw [Subst.append_liftN_empty]
      exact congrArg (fun θ : Subst k [] (Scope.extend [] ps.length) => θ z)
        (Subst.args_toSubst ps (Subst.topN ps.length τ))

theorem Subst.exists_args (ps : List Parameter) (τ : Subst k [] (Scope.extend [] ps.length)) :
    ∃ ts : Args k [] ps, @Eq (Subst k [] (Scope.extend [] ps.length)) ts.toSubst @τ :=
  ⟨_, Subst.args_toSubst ps τ⟩

/-! ## Corecursors at Closed States

A closed substitution followed by the terms of a state commutes with the corecursor at this state
and with the instantiations of the branches. -/

theorem Term.corecAt_subst_append {Γ Δ : Scope} (σ : Subst k [] Γ) (r : Grade) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ Δ)
    (Ss : States k Γ) (gs : DestructorBranches k Γ) {ps' : List Parameter} (ss : Args k [] ps') :
    (Term.corecAt r D qs ls ps as Ss gs ps').subst (Subst.append σ ss.toSubst) =
      .corec r D qs ls ps (as.subst σ) ss.terms (Ss.subst σ) (gs.subst σ) := by
  rw [← Term.subst_append, Term.corecAt_subst, ← Term.instantiate_eq_subst,
    Term.corecAt_instantiate]

theorem Args.rename_weakenN_subst {ps ps' : List Parameter} (ts : Args k [] ps)
    (ss : Args k [] ps') : (ts.rename (Ren.weakenN ps'.length)).subst ss.toSubst = ts :=
  (Args.subst_rename_of (θ' := fun x => Var.eta x) (fun x => by cases x) ts).trans
    (Args.subst_id_of (fun _ => rfl) ts)

theorem Motives.get_rename {Γ Δ : Scope} (α : Ren Γ Δ) :
    {Cs : Motives k Δ} → {j n : Nat} → {C : Term k ((Δ.extend n).extend 1)} →
      Cs.get j = some ⟨n, C⟩ →
        (Cs.rename α).get j = some ⟨n, C.rename (Ren.liftN 1 (Ren.liftN n α))⟩
  | .nil, _, _, _, h => nomatch h
  | .cons .., 0, _, _, h => by cases h; rfl
  | .cons _ _ Cs, _ + 1, _, _, h => Motives.get_rename α (Cs := Cs) h

theorem Term.instantiate_instantiate_subst {Γ : Scope} (σ : Subst k [] Γ) {ps' ps₁ : List Parameter}
    (g : Term k ((Γ.extend ps'.length).extend ps₁.length)) (ss : Args k [] ps')
    (ts : Args k [] ps₁) :
    ((g.subst (Subst.liftN ps₁.length (Subst.liftN ps'.length σ))).instantiate
        (ts.rename (Ren.weakenN ps'.length))).instantiate ss =
      g.subst (Subst.append (Subst.append σ ss.toSubst) ts.toSubst) := by
  rw [Term.instantiate_eq_subst, Term.instantiate_subst, Args.rename_weakenN_subst,
    Term.instantiate_eq_subst,
    Term.subst_subst_of (Subst.liftN_subst_of ps₁.length
      (fun x => (Subst.append_eq_liftN σ ss.toSubst x).symm)),
    Term.subst_append]

theorem Term.instantiateTerms₂_subst_append {Γ : Scope} (σ : Subst k [] Γ)
    {ps' ps₁ : List Parameter} (g : Term k ((Γ.extend ps'.length).extend ps₁.length))
    (ss : Args k [] ps') (ts : Args k [] ps₁) :
    (g.subst (Subst.liftN ps₁.length (Subst.liftN ps'.length σ))).instantiateTerms₂ ss.terms
        ts.terms = some (g.subst (Subst.append (Subst.append σ ss.toSubst) ts.toSubst)) := by
  rw [Term.instantiateTerms₂, ← Args.terms_rename, Term.instantiateTerms_terms, Option.bind_some,
    Term.instantiateTerms_terms, Term.instantiate_instantiate_subst]

/-- A branch over the parameters that vary, substituted under its variables, at closed arguments
that vary, closed terms of its fields and closed terms of its recursive results, is the branch
substituted by them. -/
theorem Term.instantiateTerms₃_subst_append {Γ : Scope} (σ : Subst k [] Γ)
    {pv ps' ps₁ : List Parameter}
    (u : Term k (((Γ.extend pv.length).extend ps'.length).extend ps₁.length))
    (bs : Args k [] pv) (ss : Args k [] ps') (ts : Args k [] ps₁) :
    (u.subst (Subst.liftN ps₁.length
      (Subst.liftN ps'.length (Subst.liftN pv.length σ)))).instantiateTerms₃
        bs.terms ss.terms ts.terms =
      some (u.subst (Subst.append (Subst.append (Subst.append σ bs.toSubst) ss.toSubst)
        ts.toSubst)) := by
  have hA : ((ts.rename (Ren.weakenN pv.length)).rename (Ren.weakenN ps'.length)).subst
      (Subst.liftN ps'.length bs.toSubst) = ts.rename (Ren.weakenN ps'.length) := by
    rw [Args.subst_liftN_rename_weakenN, Args.rename_weakenN_subst]
  rw [Term.instantiateTerms₃, ← Args.terms_rename, ← Args.terms_rename, Term.instantiateTerms₂,
    ← Args.terms_rename, Term.instantiateTerms_terms, Option.bind_some,
    Term.instantiateTerms_terms, Option.bind_some, Term.instantiateTerms_terms,
    Term.instantiate_eq_subst, Term.instantiate_subst, Term.instantiate_subst,
    Args.rename_weakenN_subst, hA,
    Term.subst_subst_of (Subst.liftN_subst_of ps₁.length (Subst.liftN_subst_of ps'.length
      (fun x => (Subst.append_eq_liftN σ bs.toSubst x).symm))),
    Term.instantiate_instantiate_subst]

/-- A branch over no parameter that varies and no recursive result, at terms of its fields, is the
branch instantiated by them. -/
theorem Term.instantiateTerms₃_fields {Γ : Scope} {ps : List Parameter}
    (u : Term k (((Γ.extend 0).extend ps.length).extend 0)) (fs : Args k Γ ps) :
    u.instantiateTerms₃ .nil fs.terms .nil = some (u.instantiate fs) := by
  have h : fs.terms.rename (Ren.weakenN (Γ := Γ) 0) = fs.terms :=
      Terms.rename_id_of (fun _ => rfl) _
  unfold Term.instantiateTerms₃ Term.instantiateTerms₂
  rw [h]
  exact congrArg (·.bind (·.instantiateTerms .nil)) (Term.instantiateTerms_terms u fs)

/-- The terms of the arguments `ā` followed by the terms `ū`. -/
private def Args.termsOnto {Γ : Scope} : {ps : List Parameter} → Args k Γ ps → Terms k Γ → Terms k Γ
  | _, .nil, us => us
  | _, .cons t ts, us => .cons t (ts.termsOnto us)

private theorem Args.termsOnto_nil {Γ : Scope} :
    {ps : List Parameter} → (bs : Args k Γ ps) → bs.termsOnto .nil = bs.terms
  | _, .nil => rfl
  | _, .cons _ bs => congrArg (Terms.cons _) (Args.termsOnto_nil bs)

private theorem InstanceArgs.varyingTerms_zero {Γ Δ : Scope} (as : InstanceArgs k Γ Δ)
    (ts : Terms k Γ) : as.varyingTerms 0 ts = ts := by
  cases as <;> rfl

private theorem InstanceArgs.varyingTerms_withVarying_add {Γ : Scope} :
    {Δ : Scope} → {n : Nat} → (as : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) → (ts : Terms k Γ) → (j : Nat) →
      (as.withVarying bs).varyingTerms (n + j) ts = as.varyingTerms j (bs.termsOnto ts)
  | _, 0, _, .nil, _, j => by rw [Nat.zero_add]; rfl
  | Δ, n + 1, as, .cons B bs, ts, j => by
    rw [Nat.add_right_comm, Nat.add_assoc]
    exact InstanceArgs.varyingTerms_withVarying_add (Δ := .var :: Δ) (.snoc (e := .var) as B) bs
      ts (j + 1)

/-- The arguments that vary of arguments whose last `n` parameters vary are their last `n`
arguments. -/
theorem InstanceArgs.varyingTerms_eq {Γ Δ : Scope} (n : Nat) (as : InstanceArgs k Γ (Δ.extend n)) :
    as.varyingTerms n .nil = (as.varying n).terms := by
  have h := InstanceArgs.varyingTerms_withVarying_add (as.uniform n) (as.varying n) .nil 0
  rw [InstanceArgs.withVarying_split, InstanceArgs.varyingTerms_zero, Args.termsOnto_nil] at h
  exact h

/-- The arguments that vary of arguments followed by `n` arguments that vary are these arguments. -/
theorem InstanceArgs.varyingTerms_withVarying {Γ Δ : Scope} {n : Nat} (as : InstanceArgs k Γ Δ)
    (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) :
    (as.withVarying bs).varyingTerms (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length .nil =
      bs.terms := by
  rw [List.length_replicate, InstanceArgs.varyingTerms_eq, InstanceArgs.varying,
    InstanceArgs.split_withVarying]

/-- The arguments that vary of the arguments of an instance of a declaration, read for the binders
of its parameters that vary, are its last arguments. -/
theorem InstanceArgs.varyingTerms_varyingParams {Γ : Scope} (decl : TypeDeclaration)
    (as : InstanceArgs k Γ decl.scope) :
    as.varyingTerms decl.varyingParams.length .nil = (as.varying decl.varying).terms := by
  rw [List.length_replicate]
  exact InstanceArgs.varyingTerms_eq _ as

/-- A telescope over new variables, at terms of arguments, is the telescope at the substitution of
these arguments. -/
theorem Telescope.instantiateTerms_terms {Γ : Scope} {ps : List Parameter} :
    {pv : List Parameter} → (S : Telescope k (Γ.extend pv.length) ps) → (bs : Args k Γ pv) →
      S.instantiateTerms bs.terms = some (S.subst₀ bs.toSubst₀)
  | [], S, .nil => congrArg some (Telescope.subst₀_id_of (fun _ => rfl) S).symm
  | _ :: _, S, .cons _ bs =>
    (Telescope.instantiateTerms_terms _ bs).trans
      (congrArg some (Telescope.subst₀_subst₀_of (fun _ => rfl) S))

theorem Telescope.subst₀_liftN_single_closed {ps : List Parameter} (n : Nat) (t : Term k [])
    (Θ : Telescope k (Scope.extend [.var] n) ps) :
    Θ.subst₀ (Subst₀.liftN n (Subst₀.single t)) = Θ.subst (Subst.liftN n (Subst.closedSingle t)) :=
  (Telescope.subst_id_of (Subst.liftN_id_of n fun x => by cases x) _).symm.trans
    ((Telescope.subst_subst₀_of (Subst₀.Swaps.liftN n (Subst₀.Swaps.closedSingle t)) Θ).trans
      (Telescope.subst₀_id_of (Subst₀.liftN_id_of n fun _ => rfl) _))

/-- A telescope over the new variables of closed arguments, at these arguments, is the telescope
substituted by them. -/
theorem Telescope.subst₀_toSubst₀_closed {ps : List Parameter} :
    {pv : List Parameter} → (Θ : Telescope k (Scope.extend [] pv.length) ps) →
      (bs : Args k [] pv) → Θ.subst₀ bs.toSubst₀ = Θ.subst bs.toSubst
  | [], Θ, .nil =>
    (Telescope.subst₀_id_of (fun _ => rfl) Θ).trans
      (Telescope.subst_id_of (fun x => by cases x) Θ).symm
  | _ :: pv, Θ, .cons t ts =>
    (Telescope.subst₀_subst₀_of (fun _ => rfl) Θ).symm.trans
      ((Telescope.subst₀_toSubst₀_closed _ ts).trans
        ((congrArg (Telescope.subst ts.toSubst)
          (Telescope.subst₀_liftN_single_closed pv.length t Θ)).trans
          (Telescope.subst_subst_of
            (fun x => (Subst.append_eq_liftN (Subst.closedSingle t) ts.toSubst x).symm) Θ)))

/-- A telescope over new variables, substituted under them, at closed arguments, is the telescope
substituted by the substitution followed by the arguments. -/
theorem Telescope.subst_liftN_subst₀_closed {Γ : Scope} {ps pv : List Parameter}
    (σ : Subst k [] Γ) (S : Telescope k (Γ.extend pv.length) ps) (bs : Args k [] pv) :
    (S.subst (Subst.liftN pv.length σ)).subst₀ bs.toSubst₀ = S.subst (Subst.append σ bs.toSubst) :=
  (Telescope.subst₀_toSubst₀_closed _ bs).trans
    (Telescope.subst_subst_of (fun x => (Subst.append_eq_liftN σ bs.toSubst x).symm) S)

/-- The arguments of an instance at the new variables of its parameters that vary, substituted by a
substitution followed by closed arguments, are its uniform arguments substituted, followed by these
arguments. -/
theorem InstanceArgs.boundVarying_subst_append {Γ Δ : Scope} {n : Nat} (σ : Subst k [] Γ)
    (as : InstanceArgs k Γ (Δ.extend n)) (bs : Args k [] (List.replicate n ⟨.zero, .zero⟩)) :
    (as.boundVarying n).subst (Subst.append σ bs.toSubst) =
      ((as.subst σ).uniform n).withVarying bs := by
  rw [InstanceArgs.boundVarying, InstanceArgs.withVarying_subst, ← Args.subst_append,
    Args.bound_subst, Args.bound_subst_toSubst,
    InstanceArgs.subst_rename_of (α := Ren.weakenN _) (θ' := σ)
      (fun y => Subst.append_weakenN σ bs.toSubst y),
    InstanceArgs.uniform_subst]

theorem Term.instantiate_instantiate_subst_closed {Γ : Scope} (σ : Subst k [] Γ)
    {ps' ps₁ : List Parameter} (g : Term k ((Γ.extend ps'.length).extend ps₁.length))
    (ss : Args k Γ ps') (ts : Args k Γ ps₁) :
    ((g.instantiate (ts.rename (Ren.weakenN ps'.length))).instantiate ss).subst σ =
      g.subst (Subst.append (Subst.append σ (ss.subst σ).toSubst) (ts.subst σ).toSubst) := by
  have h : (ts.rename (Ren.weakenN ps'.length)).subst (Subst.liftN ps'.length σ) =
      (ts.subst σ).rename (Ren.weakenN ps'.length) :=
    (Args.subst_rename_of (fun x => Subst.liftN_weakenN _ σ x) ts).trans
      (Args.rename_subst_of (fun _ => rfl) ts).symm
  rw [Term.instantiate_subst, Term.instantiate_subst, h, Term.instantiate_instantiate_subst]

/-! ## Equal Substitutions

The relation `eq(Γ, Θ)` relates `(θ₁, σ₁)` and `(θ₂, σ₂)` when `eq(Γ)` relates `θ₁` and `θ₂` and
`eq(Θ[θ₁])` relates `σ₁` and `σ₂`, as the clause `(eq_X)` of a second-order variable reads it.
The relation `eq(Γ)` of a meaningful context is a partial equivalence relation, as the meaning of a
hypothetical judgment needs for the rules `(sym)` and `(trans)`.
The clause `(eq_X)` takes the arguments of a second-order variable in `eq(Θ[θ₁])`, at the first of
the two substitutions, so that its symmetry needs `eq(Θ[θ₁]) = eq(Θ[θ₂])`.
A meaningful telescope has the same equal substitutions at equal substitutions of its context. -/

section

variable {sig : Signature} {ι : Interpretation}

/-- A branch over the parameters that vary, the fields or the state and the arguments, at
arguments, substituted by a closed substitution, is the branch substituted by the substitution
followed by the arguments substituted. -/
theorem Term.instantiate₃_subst_closed {Γ : Scope} (σ : Subst k [] Γ)
    {pv ps' ps₁ : List Parameter}
    (g : Term k (((Γ.extend pv.length).extend ps'.length).extend ps₁.length))
    (bv : Args k Γ pv) (ss : Args k Γ ps') (bs : Args k Γ ps₁) :
    (((g.instantiate
      ((bs.rename (Ren.weakenN pv.length)).rename (Ren.weakenN ps'.length))).instantiate
        (ss.rename (Ren.weakenN pv.length))).instantiate bv).subst σ =
      g.subst (Subst.append (Subst.append (Subst.append σ (bv.subst σ).toSubst)
        (ss.subst σ).toSubst) (bs.subst σ).toSubst) := by
  have hw : ∀ {ps : List Parameter} (xs : Args k Γ ps),
      (xs.rename (Ren.weakenN pv.length)).subst (Subst.append σ (bv.subst σ).toSubst) =
        xs.subst σ := fun xs =>
    Args.subst_rename_of (α := Ren.weakenN _) (θ' := σ)
      (fun y => Subst.append_weakenN σ _ y) xs
  rw [Term.instantiate_subst, Term.instantiate_eq_subst, Term.subst_append,
    Term.instantiate_instantiate_subst_closed, hw, hw]

/-- The clause `(eq_ε)`. -/
theorem EqSubst.empty_iff (σ₁ σ₂ : Subst 0 [] []) : EqSubst sig ι .empty σ₁ σ₂ ↔ True := by
  rw [EqSubst]

/-- The clause `(eq_x)`.

ADE: [`⊩ˢ≡∷∙⇔`][ADE], in `Definition/LogicalRelation/Substitution.agda`. -/
theorem EqSubst.var_iff {Γ : Scope} (ctx : Context 0 Γ) (A : Term 0 Γ)
    (σ₁ σ₂ : Subst 0 [] (.var :: Γ)) :
    EqSubst sig ι (ctx.var A) σ₁ σ₂ ↔ EqSubst sig ι ctx (Subst.tail σ₁) (Subst.tail σ₂) ∧
      ValidEqTerm₀ sig ι (σ₁ .zero) (σ₂ .zero) (A.subst (Subst.tail σ₁)) := by
  rw [EqSubst]

/-- The clause `(eq_X)`. -/
theorem EqSubst.secondOrder_iff {Γ : Scope} {ps : List Parameter} (ctx : Context 0 Γ)
    (Θ : Telescope 0 Γ ps) (A : Term 0 (Γ.extend ps.length)) (ψ : ResultOwnership Grade ps.length)
    (σ₁ σ₂ : Subst 0 [] (.secondOrder ps ψ :: Γ)) :
    EqSubst sig ι (ctx.secondOrder Θ A ψ) σ₁ σ₂ ↔
      EqSubst sig ι ctx (Subst.tail σ₁) (Subst.tail σ₂) ∧
      ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst (Subst.tail σ₁))) τ₁ τ₂ →
        ValidEqTerm₀ sig ι ((σ₁ .zero).subst τ₁) ((σ₂ .zero).subst τ₂)
          ((A.subst (Subst.liftN _ (Subst.tail σ₁))).subst τ₁) := by
  rw [EqSubst]

theorem EqSubst.congr {Γ : Scope} {ctx : Context 0 Γ} {σ₁ σ₁' σ₂ σ₂' : Subst 0 [] Γ}
    (h₁ : @Eq (Subst 0 [] Γ) σ₁ σ₁') (h₂ : @Eq (Subst 0 [] Γ) σ₂ σ₂') :
    EqSubst sig ι ctx σ₁ σ₂ ↔ EqSubst sig ι ctx σ₁' σ₂' :=
  h₁ ▸ h₂ ▸ Iff.rfl

theorem EqSubst.append_iff :
    {Γ : Scope} → {ps : List Parameter} → (ctx : Context 0 Γ) → (Θ : Telescope 0 Γ ps) →
      (σ₁ σ₂ : Subst 0 [] (Γ.extend ps.length)) →
      (EqSubst sig ι (ctx.append Θ) σ₁ σ₂ ↔
        EqSubst sig ι ctx (Subst.dropN _ σ₁) (Subst.dropN _ σ₂) ∧
          EqSubst sig ι (Context.empty.append (Θ.subst (Subst.dropN _ σ₁)))
            (Subst.topN _ σ₁) (Subst.topN _ σ₂))
  | _, [], ctx, .nil, σ₁, σ₂ => by
    exact ⟨fun h => ⟨h, (EqSubst.empty_iff _ _).2 trivial⟩, fun h => h.1⟩
  | Γ, _ :: ps, ctx, .cons q p A Θ, σ₁, σ₂ => by
    have h₁ := EqSubst.append_iff (ctx.var A) Θ σ₁ σ₂
    have h₂ := EqSubst.append_iff (Context.empty.var (A.subst (Subst.dropN (ps.length + 1) σ₁)))
      (Θ.subst (Subst.lift (Subst.dropN (ps.length + 1) σ₁)))
      (Subst.topN (Γ := Γ) (ps.length + 1) σ₁) (Subst.topN (Γ := Γ) (ps.length + 1) σ₂)
    have hΘ : (Θ.subst (Subst.lift (Subst.dropN (ps.length + 1) σ₁))).subst
        (Subst.dropN ps.length (Subst.topN (Γ := Γ) (ps.length + 1) σ₁)) =
          Θ.subst (Subst.dropN ps.length σ₁) := by
      refine Telescope.subst_subst_of (fun x => ?_) Θ
      cases x with
      | zero => exact Subst.dropN_topN_zero σ₁
      | succ y =>
        show ((Subst.dropN (ps.length + 1) σ₁ y).rename (Ren.liftN _ Ren.weaken)).subst _ = _
        rw [Term.subst_rename_of (Subst.liftN_rename_of _ (α := Ren.weaken)
          (θ' := Subst.tail (Subst.dropN ps.length (Subst.topN (Γ := Γ) (ps.length + 1) σ₁)))
          fun _ => rfl)]
        exact Term.subst_liftN_empty _ _
    show EqSubst sig ι ((ctx.var A).append Θ) σ₁ σ₂ ↔
      EqSubst sig ι ctx (Subst.dropN (ps.length + 1) σ₁) (Subst.dropN (ps.length + 1) σ₂) ∧
      EqSubst sig ι ((Context.empty.var (A.subst (Subst.dropN (ps.length + 1) σ₁))).append
        (Θ.subst (Subst.lift (Subst.dropN (ps.length + 1) σ₁))))
        (Subst.topN (Γ := Γ) (ps.length + 1) σ₁) (Subst.topN (Γ := Γ) (ps.length + 1) σ₂)
    have hv : ∀ A' : Term 0 [],
        ValidEqTerm₀ sig ι (Subst.dropN ps.length (Subst.topN (Γ := Γ) (ps.length + 1) σ₁) .zero)
          (Subst.dropN ps.length (Subst.topN (Γ := Γ) (ps.length + 1) σ₂) .zero) A' ↔
        ValidEqTerm₀ sig ι (Subst.dropN ps.length σ₁ .zero) (Subst.dropN ps.length σ₂ .zero)
          A' := by
      intro A'
      rw [Subst.dropN_topN_zero σ₁, Subst.dropN_topN_zero σ₂]
    have hA : (A.subst (Subst.dropN (ps.length + 1) σ₁)).subst
        (Subst.tail (Subst.dropN ps.length (Subst.topN (Γ := Γ) (ps.length + 1) σ₁))) =
          A.subst (Subst.tail (Subst.dropN ps.length σ₁)) :=
      Term.subst_empty _ _
    have hτ := EqSubst.congr (sig := sig) (ι := ι)
      (ctx := Context.empty.append (Θ.subst (Subst.dropN ps.length σ₁)))
      (Subst.topN_topN σ₁) (Subst.topN_topN σ₂)
    rw [h₁, h₂, EqSubst.var_iff, EqSubst.var_iff, EqSubst.empty_iff, hΘ, hτ, hA, hv]
    exact ⟨fun ⟨⟨hσ, hv⟩, hτ⟩ => ⟨hσ, ⟨trivial, hv⟩, hτ⟩, fun ⟨hσ, ⟨_, hv⟩, hτ⟩ => ⟨⟨hσ, hv⟩, hτ⟩⟩

theorem EqSubst.append_append_iff {Γ : Scope} {ps : List Parameter} (ctx : Context 0 Γ)
    (Θ : Telescope 0 Γ ps) (σ₁ σ₂ : Subst 0 [] Γ) (τ₁ τ₂ : Subst 0 [] (Scope.extend [] ps.length)) :
    EqSubst sig ι (ctx.append Θ) (Subst.append σ₁ τ₁) (Subst.append σ₂ τ₂) ↔
      EqSubst sig ι ctx σ₁ σ₂ ∧ EqSubst sig ι (Context.empty.append (Θ.subst σ₁)) τ₁ τ₂ := by
  have e₁ : @Eq (Subst 0 [] Γ) (Subst.dropN _ (Subst.append σ₁ τ₁)) σ₁ :=
    Subst.ext (Subst.dropN_append σ₁ τ₁)
  have e₂ : @Eq (Subst 0 [] Γ) (Subst.dropN _ (Subst.append σ₂ τ₂)) σ₂ :=
    Subst.ext (Subst.dropN_append σ₂ τ₂)
  have f₁ : @Eq (Subst 0 [] (Scope.extend [] ps.length)) (Subst.topN _ (Subst.append σ₁ τ₁)) τ₁ :=
    Subst.ext (Subst.topN_append σ₁ τ₁)
  have f₂ : @Eq (Subst 0 [] (Scope.extend [] ps.length)) (Subst.topN _ (Subst.append σ₂ τ₂)) τ₂ :=
    Subst.ext (Subst.topN_append σ₂ τ₂)
  rw [EqSubst.append_iff, e₁, e₂, f₁, f₂]

theorem EqSubst.telescope_cons_iff {Γ : Scope} {ps : List Parameter} (q : Grade) (p : Parameter)
    (A : Term 0 Γ) (Θ : Telescope 0 (.var :: Γ) ps) (σ : Subst 0 [] Γ)
    (τ₁ τ₂ : Subst 0 [] (Scope.extend [.var] ps.length)) :
    EqSubst sig ι (Context.empty.append ((Telescope.cons q p A Θ).subst σ)) τ₁ τ₂ ↔
      ValidEqTerm₀ sig ι (Subst.dropN _ τ₁ .zero) (Subst.dropN _ τ₂ .zero) (A.subst σ) ∧
        EqSubst sig ι
          (Context.empty.append (Θ.subst
            (Subst.dropN (Γ := .var :: Γ) ps.length (Subst.append (n := ps.length + 1) σ τ₁))))
          (Subst.topN _ τ₁) (Subst.topN _ τ₂) := by
  have hΘ : (Θ.subst (Subst.lift σ)).subst (Subst.dropN ps.length τ₁) =
      Θ.subst (Subst.dropN (Γ := .var :: Γ) ps.length (Subst.append (n := ps.length + 1) σ τ₁)) :=
    Telescope.subst_subst_of (Subst.dropN_append_succ σ τ₁) Θ
  have hA : (A.subst σ).subst (Subst.tail (Subst.dropN ps.length τ₁)) = A.subst σ :=
    Term.subst_empty _ _
  show EqSubst sig ι ((Context.empty.var (A.subst σ)).append (Θ.subst (Subst.lift σ))) τ₁ τ₂ ↔ _
  rw [EqSubst.append_iff, EqSubst.var_iff, EqSubst.empty_iff, hΘ, hA, true_and]

theorem ValidCtx₀.append_left :
    {Γ : Scope} → {ps : List Parameter} → {ctx : Context 0 Γ} → {Θ : Telescope 0 Γ ps} →
      ValidCtx₀ sig ι (ctx.append Θ) → ValidCtx₀ sig ι ctx
  | _, [], _, .nil, h => h
  | _, _ :: _, ctx, .cons _ _ A _, h => ((validCtx₀_var ctx A).1 (ValidCtx₀.append_left h)).1

theorem EqSubst.telescope_iff :
    {Γ : Scope} → {ps : List Parameter} → {ctx : Context 0 Γ} → {Θ : Telescope 0 Γ ps} →
      ValidCtx₀ sig ι (ctx.append Θ) → {σ₁ σ₂ : Subst 0 [] Γ} → EqSubst sig ι ctx σ₁ σ₂ →
      (τ₁ τ₂ : Subst 0 [] (Scope.extend [] ps.length)) →
      (EqSubst sig ι (Context.empty.append (Θ.subst σ₁)) τ₁ τ₂ ↔
        EqSubst sig ι (Context.empty.append (Θ.subst σ₂)) τ₁ τ₂)
  | _, [], _, .nil, _, _, _, _, _, _ => Iff.rfl
  | _, _ :: ps, ctx, .cons q p A Θ, hV, σ₁, σ₂, hσ, τ₁, τ₂ => by
    have hA := ((validCtx₀_var ctx A).1 (ValidCtx₀.append_left (Θ := Θ) hV)).2 σ₁ σ₂ hσ
    have hv : ValidEqTerm₀ sig ι (Subst.dropN ps.length τ₁ .zero) (Subst.dropN ps.length τ₁ .zero)
          (A.subst σ₁) →
        (EqSubst sig ι (Context.empty.append (Θ.subst
            (Subst.dropN (Γ := .var :: _) ps.length (Subst.append (n := ps.length + 1) σ₁ τ₁))))
            (Subst.topN (Γ := [.var]) ps.length τ₁) (Subst.topN (Γ := [.var]) ps.length τ₂) ↔
          EqSubst sig ι (Context.empty.append (Θ.subst
            (Subst.dropN (Γ := .var :: _) ps.length (Subst.append (n := ps.length + 1) σ₂ τ₁))))
            (Subst.topN (Γ := [.var]) ps.length τ₁) (Subst.topN (Γ := [.var]) ps.length τ₂)) := by
      intro hv
      refine EqSubst.telescope_iff (ctx := ctx.var A) (Θ := Θ) hV
        ((EqSubst.var_iff ctx A _ _).2 ⟨?_, ?_⟩) _ _
      · exact (EqSubst.congr (Subst.ext (Subst.dropN_append σ₁ τ₁)).symm
          (Subst.ext (Subst.dropN_append σ₂ τ₁)).symm).1 hσ
      · show ValidEqTerm₀ sig ι
          (Subst.dropN ps.length (Subst.append (n := ps.length + 1) σ₁ τ₁) .zero)
          (Subst.dropN ps.length (Subst.append (n := ps.length + 1) σ₂ τ₁) .zero)
          (A.subst (Subst.dropN (ps.length + 1) (Subst.append (n := ps.length + 1) σ₁ τ₁)))
        rw [Subst.dropN_append_zero σ₁ τ₁, Subst.dropN_append_zero σ₂ τ₁,
          Term.subst_congr (Subst.dropN_append (n := ps.length + 1) σ₁ τ₁) A]
        exact hv
    refine (EqSubst.telescope_cons_iff q p A Θ σ₁ τ₁ τ₂).trans
      (Iff.trans ⟨fun ⟨h, e⟩ => ⟨h.conv hA, (hv h.left).1 e⟩,
        fun ⟨h, e⟩ => ⟨h.conv hA.symm, (hv (h.conv hA.symm).left).2 e⟩⟩
        (EqSubst.telescope_cons_iff q p A Θ σ₂ τ₁ τ₂).symm)

theorem EqSubst.isPer : {Γ : Scope} → (ctx : Context 0 Γ) → ValidCtx₀ sig ι ctx →
    (∀ σ₁ σ₂, EqSubst sig ι ctx σ₁ σ₂ → EqSubst sig ι ctx σ₂ σ₁) ∧
      ∀ σ₁ σ₂ σ₃, EqSubst sig ι ctx σ₁ σ₂ → EqSubst sig ι ctx σ₂ σ₃ → EqSubst sig ι ctx σ₁ σ₃
  | _, .empty, _ =>
    ⟨fun _ _ _ => (EqSubst.empty_iff _ _).2 trivial,
      fun _ _ _ _ _ => (EqSubst.empty_iff _ _).2 trivial⟩
  | _, .var ctx A, hV => by
    obtain ⟨hctx, hA⟩ := (validCtx₀_var ctx A).1 hV
    obtain ⟨symmΓ, transΓ⟩ := EqSubst.isPer ctx hctx
    refine ⟨fun σ₁ σ₂ h => ?_, fun σ₁ σ₂ σ₃ h₁₂ h₂₃ => ?_⟩
    · obtain ⟨hσ, hv⟩ := (EqSubst.var_iff ctx A σ₁ σ₂).1 h
      exact (EqSubst.var_iff ctx A σ₂ σ₁).2 ⟨symmΓ _ _ hσ, hv.symm.conv (hA _ _ hσ)⟩
    · obtain ⟨hσ₁₂, hv₁₂⟩ := (EqSubst.var_iff ctx A σ₁ σ₂).1 h₁₂
      obtain ⟨hσ₂₃, hv₂₃⟩ := (EqSubst.var_iff ctx A σ₂ σ₃).1 h₂₃
      exact (EqSubst.var_iff ctx A σ₁ σ₃).2
        ⟨transΓ _ _ _ hσ₁₂ hσ₂₃, hv₁₂.trans (hv₂₃.conv (hA _ _ hσ₁₂).symm)⟩
  | _, .secondOrder (ps := ps) ctx Θ A ψ, hV => by
    obtain ⟨hΘ, hA⟩ := (validCtx₀_secondOrder ctx Θ A ψ).1 hV
    obtain ⟨symmΓ, transΓ⟩ := EqSubst.isPer ctx (ValidCtx₀.append_left hΘ)
    obtain ⟨symmΓΘ, transΓΘ⟩ := EqSubst.isPer (ctx.append Θ) hΘ
    have app := fun {σ₁ σ₂ τ₁ τ₂} h hτ =>
      (EqSubst.append_append_iff (sig := sig) (ι := ι) ctx Θ σ₁ σ₂ τ₁ τ₂).2 ⟨h, hτ⟩
    have unapp := fun {σ₁ σ₂ τ₁ τ₂} h =>
      ((EqSubst.append_append_iff (sig := sig) (ι := ι) ctx Θ σ₁ σ₂ τ₁ τ₂).1 h).2
    have symΘ : ∀ {σ τ₁ τ₂}, EqSubst sig ι ctx σ σ →
        EqSubst sig ι (Context.empty.append (Θ.subst σ)) τ₁ τ₂ →
        EqSubst sig ι (Context.empty.append (Θ.subst σ)) τ₂ τ₁ :=
      fun hσ hτ => unapp (symmΓΘ _ _ (app hσ hτ))
    have transΘ : ∀ {σ τ₁ τ₂ τ₃}, EqSubst sig ι ctx σ σ →
        EqSubst sig ι (Context.empty.append (Θ.subst σ)) τ₁ τ₂ →
        EqSubst sig ι (Context.empty.append (Θ.subst σ)) τ₂ τ₃ →
        EqSubst sig ι (Context.empty.append (Θ.subst σ)) τ₁ τ₃ :=
      fun hσ h₁₂ h₂₃ => unapp (transΓΘ _ _ _ (app hσ h₁₂) (app hσ h₂₃))
    have hAapp : ∀ {σ₁ σ₂ τ₁ τ₂}, EqSubst sig ι ctx σ₁ σ₂ →
        EqSubst sig ι (Context.empty.append (Θ.subst σ₁)) τ₁ τ₂ →
        ValidEqType₀ sig ι ((A.subst (Subst.liftN ps.length σ₁)).subst τ₁)
          ((A.subst (Subst.liftN ps.length σ₂)).subst τ₂) := by
      intro σ₁ σ₂ τ₁ τ₂ h hτ
      rw [Term.subst_append σ₁ τ₁ A, Term.subst_append σ₂ τ₂ A]
      exact hA _ _ (app h hτ)
    refine ⟨fun σ₁ σ₂ h => ?_, fun σ₁ σ₂ σ₃ h₁₂ h₂₃ => ?_⟩
    · obtain ⟨hσ, hB⟩ := (EqSubst.secondOrder_iff ctx Θ A _ σ₁ σ₂).1 h
      have hσ₁ := transΓ _ _ _ hσ (symmΓ _ _ hσ)
      refine (EqSubst.secondOrder_iff ctx Θ A _ σ₂ σ₁).2 ⟨symmΓ _ _ hσ, fun τ₁ τ₂ hτ => ?_⟩
      have hτ' := symΘ hσ₁ ((EqSubst.telescope_iff hΘ hσ τ₁ τ₂).2 hτ)
      exact (hB τ₂ τ₁ hτ').symm.conv (hAapp hσ hτ')
    · obtain ⟨hσ₁₂, hB₁₂⟩ := (EqSubst.secondOrder_iff ctx Θ A _ σ₁ σ₂).1 h₁₂
      obtain ⟨hσ₂₃, hB₂₃⟩ := (EqSubst.secondOrder_iff ctx Θ A _ σ₂ σ₃).1 h₂₃
      have hσ₁ := transΓ _ _ _ hσ₁₂ (symmΓ _ _ hσ₁₂)
      refine (EqSubst.secondOrder_iff ctx Θ A _ σ₁ σ₃).2
        ⟨transΓ _ _ _ hσ₁₂ hσ₂₃, fun τ₁ τ₂ hτ => ?_⟩
      have hτ₂ := (EqSubst.telescope_iff hΘ hσ₁₂ τ₂ τ₂).1 (transΘ hσ₁ (symΘ hσ₁ hτ) hτ)
      exact (hB₁₂ τ₁ τ₂ hτ).trans ((hB₂₃ τ₂ τ₂ hτ₂).conv (hAapp hσ₁₂ hτ).symm)
termination_by _ ctx => ctx.size
decreasing_by
  all_goals first
    | (simp only [Context.size]; omega)
    | (rw [Context.size_append]; simp only [Context.size]; omega)

/-- ADE: [`sym-⊩ˢ≡∷`][ADE], in `Definition/LogicalRelation/Substitution.agda`. -/
theorem EqSubst.symm {Γ : Scope} {ctx : Context 0 Γ} {σ₁ σ₂ : Subst 0 [] Γ}
    (hctx : ValidCtx₀ sig ι ctx) (h : EqSubst sig ι ctx σ₁ σ₂) : EqSubst sig ι ctx σ₂ σ₁ :=
  (EqSubst.isPer ctx hctx).1 _ _ h

/-- ADE: [`trans-⊩ˢ≡`][ADE], in `Definition/LogicalRelation/Substitution.agda`. -/
theorem EqSubst.trans {Γ : Scope} {ctx : Context 0 Γ} {σ₁ σ₂ σ₃ : Subst 0 [] Γ}
    (hctx : ValidCtx₀ sig ι ctx) (h : EqSubst sig ι ctx σ₁ σ₂) (h' : EqSubst sig ι ctx σ₂ σ₃) :
    EqSubst sig ι ctx σ₁ σ₃ :=
  (EqSubst.isPer ctx hctx).2 _ _ _ h h'

theorem EqSubst.left {Γ : Scope} {ctx : Context 0 Γ} {σ₁ σ₂ : Subst 0 [] Γ}
    (hctx : ValidCtx₀ sig ι ctx) (h : EqSubst sig ι ctx σ₁ σ₂) : EqSubst sig ι ctx σ₁ σ₁ :=
  h.trans hctx (h.symm hctx)

theorem EqSubst.right {Γ : Scope} {ctx : Context 0 Γ} {σ₁ σ₂ : Subst 0 [] Γ}
    (hctx : ValidCtx₀ sig ι ctx) (h : EqSubst sig ι ctx σ₁ σ₂) : EqSubst sig ι ctx σ₂ σ₂ :=
  (h.symm hctx).trans hctx h

/-! ## Arguments of a Telescope

The arguments `t̄` of a telescope `Θ` in a context `Γ` mean, at two equal closed substitutions `θ₁`
and `θ₂` of `Γ`, equal substitutions `[t̄[θ₁] / x̄]` and `[ū[θ₂] / x̄]` of the context that `Θ[θ₁]`
forms, as `(⊨Γ_tel≡)` says.
The substitution of the first argument `t` then of `θ₁` is the substitution of `θ₁` followed by
`t[θ₁]`, as the rule `(tel_,≡)` needs.
-/

theorem Telescope.subst_lift_single_snoc {Γ : Scope} {ps : List Parameter} (σ : Subst 0 [] Γ)
    (v : Term 0 []) (Θ : Telescope 0 (.var :: Γ) ps) :
    (Θ.subst (Subst.lift σ)).subst₀ (Subst₀.single v) = Θ.subst (Subst.snoc (e := .var) σ v) := by
  rw [Telescope.subst_lift_single]
  congr 1
  apply Subst.ext
  intro a x
  cases x <;> rfl

/-- The rest of two telescopes equal up to their levels, at a first term. -/
theorem Telescope.LevelEquiv.rest_snoc {Γ : Scope} {ps : List Parameter} {σ : Subst 0 [] Γ}
    {Θ : Telescope 0 (.var :: Γ) ps} {Θ' : Telescope 0 [.var] ps}
    (h : Telescope.LevelEquiv (Θ.subst (Subst.lift σ)) Θ') (t : Term 0 []) :
    Telescope.LevelEquiv (Θ.subst (Subst.snoc (e := .var) σ t)) (Θ'.subst₀ (Subst₀.single t)) := by
  rw [← Telescope.subst_lift_single_snoc]
  exact h.subst₀ (Subst₀.LevelEquiv.single (Term.LevelEquiv.refl t))

theorem Telescope.subst₀_single_subst {Γ : Scope} {ps : List Parameter}
    (Θ : Telescope 0 (.var :: Γ) ps)
    (t : Term 0 Γ) (σ : Subst 0 [] Γ) (τ : Subst 0 [] (Scope.extend [.var] ps.length))
    (ht : Subst.dropN ps.length τ .zero = t.subst σ) :
    Θ.subst (Subst.dropN (Γ := .var :: Γ) ps.length (Subst.append (n := ps.length + 1) σ τ)) =
      (Θ.subst₀ (Subst₀.single t)).subst σ := by
  refine Eq.symm ((Telescope.subst_subst₀_of (σ' := Subst₀.id) ⟨fun x y e => ?_, fun x u e => ?_⟩
    Θ).trans (Telescope.subst₀_id_of (fun _ => rfl) _))
  · cases x with
    | zero => cases e
    | succ x =>
      cases e
      exact (Term.subst₀_id_of (Subst₀.liftN_id_of _ fun _ => rfl) _).trans
        ((Subst.dropN_append_succ σ τ y.succ).symm.trans
          ((Term.subst_rename_of (Subst.liftN_rename_of _
            (θ' := fun y => Subst.dropN ps.length τ y.succ) fun _ => rfl) (σ y)).trans
            (Term.subst_liftN_empty _ _)))
  · cases x with
    | zero =>
      cases e
      exact (Term.subst₀_id _).trans ((Subst.dropN_append_zero σ τ).trans ht)
    | succ x => cases e

theorem EqSubst.args_cons_iff {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term 0 []}
    {Θ : Telescope 0 [.var] ps} {t u : Term 0 []} {ts us : Args 0 [] ps} :
    EqSubst sig ι (Context.empty.append (.cons q p A Θ)) (Args.cons t ts).toSubst
        (Args.cons u us).toSubst ↔
      ValidEqTerm₀ sig ι t u A ∧
        EqSubst sig ι (Context.empty.append (Θ.subst₀ (Subst₀.single t))) ts.toSubst
          us.toSubst := by
  let σ : Subst 0 [] [] := fun x => nomatch x
  have hc : Telescope.subst σ (.cons q p A Θ) = .cons q p A Θ :=
    Telescope.subst_id_of (fun x => by cases x) _
  have d₁ : Subst.dropN ps.length (Subst.append (Subst.closedSingle t) ts.toSubst) .zero = t :=
    Subst.dropN_append _ _ .zero
  have d₂ : Subst.dropN ps.length (Subst.append (Subst.closedSingle u) us.toSubst) .zero = u :=
    Subst.dropN_append _ _ .zero
  show EqSubst sig ι (Context.empty.append (.cons q p A Θ))
    (Subst.append (Subst.closedSingle t) ts.toSubst)
    (Subst.append (Subst.closedSingle u) us.toSubst) ↔ _
  rw [← hc, EqSubst.telescope_cons_iff, d₁, d₂, Term.subst_empty,
    Telescope.subst₀_single_subst Θ t σ _ (d₁.trans (Term.subst_empty σ t).symm),
    Telescope.subst_id_of (fun x => by cases x),
    EqSubst.congr (Subst.ext (Subst.topN_append _ _)) (Subst.ext (Subst.topN_append _ _))]

theorem Subst.dropN_append_cons {Γ : Scope} {ps : List Parameter} (σ : Subst k [] Γ)
    (t : Term k []) (ts : Args k [] ps) :
    @Eq (Subst k [] (.var :: Γ))
      (Subst.dropN ps.length
        (Subst.append (n := ps.length + 1) σ (Subst.append (Subst.closedSingle t) ts.toSubst)))
      (Subst.snoc (e := .var) σ t) :=
  Subst.ext fun x => by
    cases x with
    | zero => exact (Subst.dropN_append_zero σ _).trans (Subst.dropN_append _ _ .zero)
    | succ y => exact Subst.append_weakenN σ _ y

theorem EqSubst.args_cons_subst_iff {Γ : Scope} {ps : List Parameter} {q : Grade} {p : Parameter}
    {A : Term 0 Γ} {Θ : Telescope 0 (.var :: Γ) ps} (σ : Subst 0 [] Γ) {t u : Term 0 []}
    {ts us : Args 0 [] ps} :
    EqSubst sig ι (Context.empty.append ((Telescope.cons q p A Θ).subst σ)) (Args.cons t ts).toSubst
        (Args.cons u us).toSubst ↔
      ValidEqTerm₀ sig ι t u (A.subst σ) ∧
        EqSubst sig ι (Context.empty.append (Θ.subst (Subst.snoc (e := .var) σ t))) ts.toSubst
          us.toSubst := by
  have d₁ : Subst.dropN ps.length (Subst.append (Subst.closedSingle t) ts.toSubst) .zero = t :=
    Subst.dropN_append _ _ .zero
  have d₂ : Subst.dropN ps.length (Subst.append (Subst.closedSingle u) us.toSubst) .zero = u :=
    Subst.dropN_append _ _ .zero
  show EqSubst sig ι (Context.empty.append ((Telescope.cons q p A Θ).subst σ))
    (Subst.append (Subst.closedSingle t) ts.toSubst)
    (Subst.append (Subst.closedSingle u) us.toSubst) ↔ _
  rw [EqSubst.telescope_cons_iff, d₁, d₂, Subst.dropN_append_cons,
    EqSubst.congr (Subst.ext (Subst.topN_append _ _)) (Subst.ext (Subst.topN_append _ _))]

/-- Equal closed arguments of a context whose last `n` variables vary are equal arguments of the
context before these variables, and their last `n` arguments are equal arguments of the telescope of
these variables at the first uniform arguments. -/
theorem EqSubst.split_varying : {Δ : Scope} → (n : Nat) → (ctx : Context 0 (Δ.extend n)) →
    {a₁ a₂ : InstanceArgs 0 [] (Δ.extend n)} → EqSubst sig ι ctx a₁.toSubst a₂.toSubst →
    EqSubst sig ι (ctx.split n).1 (a₁.uniform n).toSubst (a₂.uniform n).toSubst ∧
      EqSubst sig ι (Context.empty.append ((ctx.split n).2.subst (a₁.uniform n).toSubst))
        (a₁.varying n).toSubst (a₂.varying n).toSubst
  | _, 0, _, _, _, h => ⟨h, (EqSubst.empty_iff _ _).2 trivial⟩
  | Δ, n + 1, ctx, a₁, a₂, h => by
    have ih := EqSubst.split_varying (Δ := .var :: Δ) n ctx h
    unfold InstanceArgs.uniform InstanceArgs.varying at ih ⊢
    simp only [Context.split, InstanceArgs.split]
    revert ih
    generalize Context.split (Δ := .var :: Δ) n ctx = pc
    generalize InstanceArgs.split (Δ := .var :: Δ) n a₁ = p₁
    generalize InstanceArgs.split (Δ := .var :: Δ) n a₂ = p₂
    obtain ⟨ctx₀, Θ⟩ := pc
    obtain ⟨a₁', bs₁⟩ := p₁
    obtain ⟨a₂', bs₂⟩ := p₂
    cases ctx₀ with
    | var ctx' A =>
    cases a₁' with
    | snoc a₁' B₁ =>
    cases a₂' with
    | snoc a₂' B₂ =>
    rintro ⟨hu, hv⟩
    obtain ⟨hu', hB⟩ := (EqSubst.var_iff ctx' A _ _).1 hu
    dsimp only at hv hB ⊢
    have e : @Eq (Subst 0 [] (.var :: Δ)) (InstanceArgs.snoc (e := .var) a₁' B₁).toSubst
        (Subst.snoc (e := .var) a₁'.toSubst B₁) :=
      Subst.ext fun x => by cases x <;> rfl
    rw [e] at hv
    exact ⟨hu', (EqSubst.args_cons_subst_iff a₁'.toSubst (t := B₁)).2 ⟨hB, hv⟩⟩

/-- Equal closed arguments of a context before its last `n` variables, followed by equal arguments
of the telescope of these variables at the first ones, are equal arguments of the context. -/
theorem EqSubst.withVarying : {Δ : Scope} → (n : Nat) → (ctx : Context 0 (Δ.extend n)) →
    {a₁ a₂ : InstanceArgs 0 [] Δ} → {bs₁ bs₂ : Args 0 [] (List.replicate n ⟨.zero, .zero⟩)} →
    EqSubst sig ι (ctx.split n).1 a₁.toSubst a₂.toSubst →
    EqSubst sig ι (Context.empty.append ((ctx.split n).2.subst a₁.toSubst)) bs₁.toSubst
      bs₂.toSubst →
    EqSubst sig ι ctx (a₁.withVarying bs₁).toSubst (a₂.withVarying bs₂).toSubst
  | _, 0, _, _, _, .nil, .nil, h, _ => h
  | Δ, n + 1, ctx, a₁, a₂, .cons B₁ bs₁, .cons B₂ bs₂, hu, hv => by
    show EqSubst sig ι ctx ((InstanceArgs.snoc (e := .var) a₁ B₁).withVarying bs₁).toSubst
      ((InstanceArgs.snoc (e := .var) a₂ B₂).withVarying bs₂).toSubst
    have e : ∀ (a : InstanceArgs 0 [] Δ) (B : Term 0 []),
        @Eq (Subst 0 [] (.var :: Δ)) (InstanceArgs.snoc (e := .var) a B).toSubst
          (Subst.snoc (e := .var) a.toSubst B) :=
      fun _ _ => Subst.ext fun x => by cases x <;> rfl
    revert hu hv
    simp only [Context.split]
    generalize hpc : Context.split (Δ := .var :: Δ) n ctx = pc
    obtain ⟨ctx₀, Θ⟩ := pc
    cases ctx₀ with
    | var ctx' A =>
    intro hu hv
    obtain ⟨hB, hv'⟩ := (EqSubst.args_cons_subst_iff a₁.toSubst (t := B₁)).1 hv
    refine EqSubst.withVarying (Δ := .var :: Δ) n ctx ?_ ?_ <;> rw [hpc]
    · exact (EqSubst.var_iff ctx' A _ _).2 ⟨by rw [e, e]; exact hu, hB⟩
    · rw [e]
      exact hv'

/-- Equal closed arguments of the parameters of a block give equal arguments of its parameters that
vary. -/
theorem EqSubst.varyingTelescope {decl : TypeDeclaration} (I : Instance decl.sorts decl.grades)
    (L : Fin decl.levels → Level 0) {a₁ a₂ : InstanceArgs 0 [] decl.scope}
    (h : EqSubst sig ι ((decl.params I).substLevels L) a₁.toSubst a₂.toSubst) :
    EqSubst sig ι (Context.empty.append (decl.varyingTelescope I L a₁))
      (a₁.varying decl.varying).toSubst (a₂.varying decl.varying).toSubst := by
  have h' := (EqSubst.split_varying decl.varying _ h).2
  rw [Context.split_substLevels] at h'
  exact h'

/-! ## Entries of a Context under Equal Substitutions

A closed substitution of a context extended by an entry substitutes its tail in a term or a
telescope weakened past this entry. -/

theorem Term.subst_weaken {Γ : Scope} {e : Scope.Entry} (σ : Subst k [] (e :: Γ)) (A : Term k Γ) :
    (A.rename Ren.weaken).subst σ = A.subst (Subst.tail σ) :=
  Term.subst_rename_of (fun _ => rfl) A

theorem Term.subst_liftN_weaken {Γ : Scope} {e : Scope.Entry} (n : Nat) (σ : Subst k [] (e :: Γ))
    (A : Term k (Γ.extend n)) :
    (A.rename (Ren.liftN n Ren.weaken)).subst (Subst.liftN n σ) =
      A.subst (Subst.liftN n (Subst.tail σ)) :=
  Term.subst_rename_of (Subst.liftN_rename_of n fun _ => rfl) A

theorem Telescope.subst_weaken {Γ : Scope} {e : Scope.Entry} {qs : List Parameter}
    (σ : Subst k [] (e :: Γ))
    (Θ : Telescope k Γ qs) : (Θ.rename Ren.weaken).subst σ = Θ.subst (Subst.tail σ) :=
  Telescope.subst_rename_of (fun _ => rfl) Θ

end

end Sic.Core
