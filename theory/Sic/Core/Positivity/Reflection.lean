module

public import Sic.Core.Positivity
public import Sic.Core.Substitution.Reflection
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Substitution.Closed
import Sic.Core.Substitution.Levels

/-!
# Reflection of the Strict Positivity by the Substitutions

This module proves that a type is strictly positive in a variable, in the sense of annex 15 of RFC
36, when it is so substituted, for a substitution that keeps the variable and gives the others
abstractions that hold the arguments at which they are instantiated.
The result of a nested destructor is a type over the type variables of its block, at the
abstractions of the types of the block, and the strict positivity of the destructors in a parameter
is read on the result, while the meaning reads the type over the type variables.

A variable does not occur in a term when the term is the same after two renamings that differ at
this variable only, which the substitutions reflect.

ADE have no declared types.
-/

@[expose] public section

namespace Sic.Core

variable {k : Nat}

/-! ## Variables That Do Not Occur

The two renamings are the weakening past a new variable, and the one that sends the variable to the
new one. -/

/-- The renaming into the scope with a new variable that gives the variable `x` the new variable,
and weakens the others past it. -/
def Var.fresh : {Γ : Scope} → {e : Scope.Entry} → (x : Var Γ e) → Ren (e :: Γ) Γ
  | _ :: _, _, .zero => fun y =>
    match y with
    | .zero => .zero
    | .succ y => .succ (.succ y)
  | _ :: _, _, .succ x => fun y =>
    match y with
    | .zero => .succ .zero
    | .succ y =>
      match Var.fresh x y with
      | .zero => .zero
      | .succ z => .succ (.succ z)

theorem Var.fresh_self : {Γ : Scope} → {e : Scope.Entry} → (x : Var Γ e) → Var.fresh x x = .zero
  | _ :: _, _, .zero => rfl
  | _ :: _, _, .succ x => by simp only [Var.fresh, Var.fresh_self x]

theorem Var.fresh_of_ne : {Γ : Scope} → {e e' : Scope.Entry} → (x : Var Γ e) → (y : Var Γ e') →
    y.level ≠ x.level → Var.fresh x y = .succ y
  | _ :: _, _, _, .zero, .zero, h => absurd rfl h
  | _ :: _, _, _, .zero, .succ _, _ => rfl
  | _ :: _, _, _, .succ _, .zero, _ => rfl
  | _ :: _, _, _, .succ x, .succ y, h => by simp only [Var.fresh, Var.fresh_of_ne x y h]

/-- The substitution of a sort for the last variable, which keeps the others. -/
def Subst.dropLast {Γ : Scope} {e : Scope.Entry} : Subst k Γ (e :: Γ) :=
  Subst.snoc (fun y => Var.eta y) (.sort ⟨.type, .zero⟩)

/-- The substitution of a sort for the variable `x`, which keeps the others. -/
def Subst.drop : {Γ : Scope} → {e : Scope.Entry} → (x : Var Γ e) →
    Subst k (Scope.remove Γ x) Γ
  | _ :: _, _, .zero => Subst.dropLast
  | _ :: _, _, .succ x => Subst.lift (Subst.drop x)

theorem Subst.drop_skip : {Γ : Scope} → {e e' : Scope.Entry} → (x : Var Γ e) → (y : Var Γ e') →
    (Subst.drop (k := k) x y).rename (Ren.liftN _ x.skip) = Subst.dropLast (Var.fresh x y)
  | _ :: _, _, _, .zero, .zero => rfl
  | _ :: _, _, _, .zero, .succ y => Var.eta_rename (α := Ren.weaken) y
  | _ :: _, _, _, .succ x, .zero => Var.eta_rename (α := Ren.lift x.skip) .zero
  | _ :: _, _, _, .succ x, .succ y => by
    show ((Subst.drop x y).rename (Ren.liftN _ Ren.weaken)).rename (Ren.liftN _ (Ren.lift x.skip)) =
      _
    refine (Term.rename_rename_of (α₁ := Ren.liftN _ (Ren.lift x.skip))
      (α₂ := Ren.liftN _ Ren.weaken) (α₃ := Ren.liftN _ fun z => .succ (x.skip z))
      (Ren.liftN_comp_of _ fun _ => rfl) _).trans ?_
    refine (Term.rename_rename_of (α₁ := Ren.liftN _ Ren.weaken) (α₂ := Ren.liftN _ x.skip)
      (Ren.liftN_comp_of _ fun _ => rfl) _).symm.trans ?_
    rw [Subst.drop_skip x y]
    simp only [Var.fresh]
    cases Var.fresh x y with
    | zero => rfl
    | succ z => exact Var.eta_rename (α := Ren.weaken) z

theorem Term.Avoids.rename_eq {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} {t : Term k Γ} :
    t.Avoids x → t.rename Ren.weaken = t.rename (Var.fresh x)
  | ⟨t', ht⟩ => by
    rw [ht, Term.rename_rename_of (α₁ := Ren.weaken) (α₂ := x.skip)
        (α₃ := fun y => .succ (x.skip y)) (fun _ => rfl),
      Term.rename_rename_of (α₁ := Var.fresh x) (α₂ := x.skip) (α₃ := fun y => .succ (x.skip y))
        fun y => Var.fresh_of_ne x _ (Var.skip_level_ne x y)]

theorem Args.Avoids.rename_eq {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} {ps : List Parameter}
    {ts : Args k Γ ps} : ts.Avoids x → ts.rename Ren.weaken = ts.rename (Var.fresh x)
  | ⟨ts', hts⟩ => by
    rw [hts, Args.rename_rename_of (α₁ := Ren.weaken) (α₂ := x.skip)
        (α₃ := fun y => .succ (x.skip y)) (fun _ => rfl),
      Args.rename_rename_of (α₁ := Var.fresh x) (α₂ := x.skip) (α₃ := fun y => .succ (x.skip y))
        fun y => Var.fresh_of_ne x _ (Var.skip_level_ne x y)]

theorem Term.avoids_of_rename_eq {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} {t : Term k Γ}
    (h : t.rename Ren.weaken = t.rename (Var.fresh x)) : t.Avoids x := by
  refine ⟨t.subst (Subst.drop x), ?_⟩
  rw [Term.rename_subst_of (Subst.drop_skip x), ← Term.subst_rename_of (fun _ => rfl), ← h,
    Term.subst_rename_of (α := Ren.weaken) (θ' := fun y => Var.eta y) (fun _ => rfl),
    Term.subst_id_of fun _ => rfl]

theorem Args.avoids_of_rename_eq {Γ : Scope} {e : Scope.Entry} {x : Var Γ e} {ps : List Parameter}
    {ts : Args k Γ ps} (h : ts.rename Ren.weaken = ts.rename (Var.fresh x)) : ts.Avoids x := by
  refine ⟨ts.subst (Subst.drop x), ?_⟩
  rw [Args.rename_subst_of (Subst.drop_skip x), ← Args.subst_rename_of (fun _ => rfl), ← h,
    Args.subst_rename_of (α := Ren.weaken) (θ' := fun y => Var.eta y) (fun _ => rfl),
    Args.subst_id_of fun _ => rfl]

/-! ## Substitutions That Keep a Variable

A type over the type variables of a block, at the abstractions of the types of the block, holds each
argument of a type variable in the arguments that vary of an instance of the block, in which no
strictly positive variable occurs. -/

/-- The substitution `θ` gives the variable `x` the variable `x'`, and each variable an abstraction
that, renamed, instantiates injectively, and in whose arguments no variable occurs in which its
instances are strictly positive at the marks `marks`. -/
structure Subst.KeepsVar (marks : Name → Nat → Prop) {Γ Γ' : Scope} (θ : Subst k Γ' Γ)
    {e : Scope.Entry} (x : Var Γ e) (x' : Var Γ' e) : Prop where
  /-- The variable `x` is given the variable `x'`. -/
  var : θ x = Var.eta x'
  /-- The abstractions instantiate injectively. -/
  inj : ∀ {a : Scope.Entry} (y : Var Γ a) {Ψ : Scope} (w₁ w₂ : Ren Ψ Γ')
    (us₁ us₂ : Args k Ψ a.params),
    ((θ y).rename (Ren.liftN _ w₁)).instantiate us₁ =
      ((θ y).rename (Ren.liftN _ w₂)).instantiate us₂ → us₁ = us₂
  /-- No variable in which an instance is strictly positive occurs in its arguments. -/
  args : ∀ {a : Scope.Entry} (y : Var Γ a) {Ψ : Scope} (w : Ren Ψ Γ') (us : Args k Ψ a.params)
    {b : Scope.Entry} (z : Var Ψ b),
    Term.Positive marks z (((θ y).rename (Ren.liftN _ w)).instantiate us) → us.Avoids z

section

variable {marks : Name → Nat → Prop}

theorem Subst.KeepsVar.lift {Γ Γ' : Scope} {θ : Subst k Γ' Γ} {e e₀ : Scope.Entry} {x : Var Γ e}
    {x' : Var Γ' e} (h : θ.KeepsVar marks x x') :
    Subst.KeepsVar marks (Subst.lift (e := e₀) θ) (.succ x) (.succ x') where
  var := by
    show (θ x).rename _ = _
    rw [show θ x = _ from h.var]
    exact Var.eta_rename (α := Ren.weaken) x'
  inj y Ψ w₁ w₂ us₁ us₂ eq := by
    cases y with
    | zero =>
      simp only [Subst.lift] at eq
      rw [Var.eta_rename, Var.eta_rename, Var.eta_instantiate, Var.eta_instantiate] at eq
      simp only [Term.var.injEq, heq_eq_eq, true_and] at eq
      exact eq.2
    | succ y =>
      simp only [Subst.lift] at eq
      rw [Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl),
        Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl)] at eq
      exact h.inj y _ _ us₁ us₂ eq
  args y Ψ w us b z hz := by
    cases y with
    | zero =>
      simp only [Subst.lift] at hz
      rw [Var.eta_rename, Var.eta_instantiate] at hz
      exact hz.var_args
    | succ y =>
      simp only [Subst.lift] at hz
      rw [Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl)] at hz
      exact h.args y _ us z hz

theorem Subst.KeepsVar.liftN : (n : Nat) → {Γ Γ' : Scope} → {θ : Subst k Γ' Γ} →
    {e : Scope.Entry} → {x : Var Γ e} → {x' : Var Γ' e} → θ.KeepsVar marks x x' →
      Subst.KeepsVar marks (Subst.liftN n θ) (x.weakenN n) (x'.weakenN n)
  | 0, _, _, _, _, _, _, h => h
  | n + 1, Γ, Γ', _, _, _, _, h =>
    Subst.KeepsVar.liftN n (Γ := .var :: Γ) (Γ' := .var :: Γ') h.lift

theorem Subst.KeepsVar.reflects {Γ Γ' : Scope} {θ : Subst k Γ' Γ} {e : Scope.Entry} {x : Var Γ e}
    {x' : Var Γ' e} (h : θ.KeepsVar marks x x') :
    Subst.Reflects θ Ren.weaken (Var.fresh x) Ren.weaken (Var.fresh x') := by
  intro n a y us₁ us₂ eq
  refine ⟨?_, h.inj y _ _ us₁ us₂ eq⟩
  by_cases hy : y.level = x.level
  · cases Var.eq_of_level x y hy.symm
    dsimp only at eq
    rw [show θ x = _ from h.var, Var.eta_rename, Var.eta_rename, Var.eta_instantiate,
      Var.eta_instantiate] at eq
    simp only [Term.var.injEq, heq_eq_eq, true_and] at eq
    have := Var.weakenN_inj n eq.1
    rw [Var.fresh_self] at this
    exact nomatch this
  · exact (Var.fresh_of_ne x y hy).symm

theorem Term.Avoids.of_subst {Γ Γ' : Scope} {θ : Subst k Γ' Γ} {e : Scope.Entry} {x : Var Γ e}
    {x' : Var Γ' e} (h : θ.KeepsVar marks x x') {t : Term k Γ} (ht : (t.subst θ).Avoids x') :
    t.Avoids x :=
  Term.avoids_of_rename_eq
    (Term.rename_eq_of_reflects (L := Level.var) h.reflects t (by
      rw [Term.substLevels_var]
      exact ht.rename_eq))

theorem Args.Avoids.of_subst {Γ Γ' : Scope} {θ : Subst k Γ' Γ} {e : Scope.Entry} {x : Var Γ e}
    {x' : Var Γ' e} (h : θ.KeepsVar marks x x') {ps : List Parameter} {ts : Args k Γ ps}
    (ht : (ts.subst θ).Avoids x') : ts.Avoids x :=
  Args.avoids_of_rename_eq
    (Args.rename_eq_of_reflects (L := Level.var) h.reflects ts (by
      rw [Args.substLevels_var]
      exact ht.rename_eq))

mutual

/-- A type is strictly positive in a variable that a substitution keeps when the type substituted is
strictly positive in the variable that it is given. -/
theorem Term.Positive.of_subst :
    {Γ Γ' : Scope} → {θ : Subst k Γ' Γ} → {e : Scope.Entry} → {x : Var Γ e} → {x' : Var Γ' e} →
      θ.KeepsVar marks x x' → {A : Term k Γ} → Term.Positive marks x' (A.subst θ) →
      Term.Positive marks x A
  | _, Γ', _, _, x, _, h, .var y ts, hA => by
    rw [Term.subst] at hA
    have hts := Args.Avoids.of_subst h (h.args y (fun z => z) (ts.subst _) _ (by
      rwa [Term.rename_id_of (Ren.liftN_id_of _ fun _ => rfl)]))
    by_cases hy : y.level = x.level
    · cases Var.eq_of_level x y hy.symm
      exact .var hts
    · refine .absent (Term.avoids_of_rename_eq ?_)
      rw [Term.rename, Term.rename, Var.fresh_of_ne x y hy, hts.rename_eq]
      rfl
  | _, _, _, _, _, _, h, .inst _ _ _ _ _, hA => by
    rw [Term.subst] at hA
    exact .inst (InstanceArgs.Positive.of_subst h hA.inst_args)
  | _, _, _, _, _, _, h, .sort _, hA | _, _, _, _, _, _, h, .const .., hA
  | _, _, _, _, _, _, h, .ctor .., hA | _, _, _, _, _, _, h, .recursor .., hA
  | _, _, _, _, _, _, h, .obs .., hA | _, _, _, _, _, _, h, .corec .., hA
  | _, _, _, _, _, _, h, .equality .., hA | _, _, _, _, _, _, h, .refl .., hA
  | _, _, _, _, _, _, h, .transp .., hA | _, _, _, _, _, _, h, .propExt .., hA
  | _, _, _, _, _, _, h, .proj .., hA
  | _, _, _, _, _, _, h, .coind .., hA => by
    refine .absent (Term.Avoids.of_subst h ?_)
    rw [Term.subst] at hA ⊢
    cases hA with
    | absent h => exact h

theorem InstanceArgs.Positive.of_subst {head : Nat → Prop} :
    {Γ Γ' Δ : Scope} → {θ : Subst k Γ' Γ} → {e : Scope.Entry} → {x : Var Γ e} → {x' : Var Γ' e} →
      θ.KeepsVar marks x x' → {as : InstanceArgs k Γ Δ} →
      InstanceArgs.Positive marks head x' (as.subst θ) → InstanceArgs.Positive marks head x as
  | _, _, _, _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, _, _, h, .snoc _ _, has => by
    rw [InstanceArgs.subst] at has
    cases has with
    | positive hm has hB =>
      exact .positive hm (InstanceArgs.Positive.of_subst h has)
        (Term.Positive.of_subst (h.liftN _) hB)
    | absent has hB =>
      exact .absent (InstanceArgs.Positive.of_subst h has) (Term.Avoids.of_subst (h.liftN _) hB)

end

/-! ## Types of a Block

The abstractions of the types of a block, which are strictly positive only in uniform parameters,
keep each variable of the scope of their arguments. -/

variable (decl : TypeDeclaration)

theorem TypeDeclaration.blockInstance_boundVarying_instantiate
    (I : Instance decl.sorts decl.grades) (D : Name) {Γ Ψ : Scope}
    (as : InstanceArgs decl.levels Γ decl.scope) (w : Ren Ψ Γ)
    (us : Args decl.levels Ψ decl.varyingParams) :
    ((decl.blockInstance I D (as.boundVarying decl.varying)).rename (Ren.liftN _ w)).instantiate
        us =
      decl.blockInstance I D (((as.uniform decl.varying).rename w).withVarying us) := by
  rw [Term.instantiate_eq_subst₀, TypeDeclaration.blockInstance, Term.rename, Term.subst₀,
    InstanceArgs.boundVarying, InstanceArgs.withVarying_rename, InstanceArgs.withVarying_subst₀]
  refine congrArg (Term.inst D _ _ _) ?_
  refine congr (congrArg InstanceArgs.withVarying ?_) ?_
  · rw [InstanceArgs.rename_liftN_weakenN]
    exact InstanceArgs.rename_weakenN_instantiate _ us
  · rw [Args.bound_rename]
    exact Args.bound_toSubst₀ us

/-- A type over the type variables of a block is strictly positive in a variable of the scope of the
arguments of the block when it is so at the abstractions of the types of the block, renamed. -/
theorem Term.Positive.of_blockFamilies
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, marks D j →
      j < decl.uniformScope.length)
    (I : Instance decl.sorts decl.grades) {Γ Γ' : Scope}
    (as : InstanceArgs decl.levels Γ decl.scope) (α : Ren Γ' Γ) {e : Scope.Entry} (y : Var Γ e)
    {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    (h : Term.Positive marks (α y) ((A₀.subst (decl.blockFamilies I as)).rename α)) :
    Term.Positive marks (Ren.weakenBy _ decl.names.length y) A₀ := by
  rw [Term.rename_subst_of (fun _ => rfl)] at h
  refine Term.Positive.of_subst
    { var := ?_, inj := fun z Ψ w₁ w₂ us₁ us₂ eq => ?_, args := fun z Ψ w us b v hv => ?_ } h
  · rw [TypeDeclaration.blockFamilies, Subst.snocNames_weakenBy]
    exact Var.eta_rename (α := α) y
  · rw [Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl),
      Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl)] at eq
    rcases Var.cases_extendBy _ z with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [TypeDeclaration.blockFamilies, Subst.snocNames_weakenBy, Var.eta_rename, Var.eta_rename,
        Var.eta_instantiate, Var.eta_instantiate] at eq
      simp only [Term.var.injEq, heq_eq_eq, true_and] at eq
      exact eq.2
    · obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, -, hz⟩ := Subst.snocNames_liftBy decl.names z
      rw [TypeDeclaration.blockFamilies, hz, decl.blockInstance_boundVarying_instantiate,
        decl.blockInstance_boundVarying_instantiate] at eq
      simp only [TypeDeclaration.blockInstance, Term.inst.injEq, heq_eq_eq, true_and] at eq
      have h := congrArg (InstanceArgs.varying decl.varying) eq
      rwa [InstanceArgs.varying_withVarying, InstanceArgs.varying_withVarying] at h
  · rw [Term.rename_rename_of (Ren.liftN_comp_of _ fun _ => rfl)] at hv
    rcases Var.cases_extendBy _ z with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [TypeDeclaration.blockFamilies, Subst.snocNames_weakenBy, Var.eta_rename,
        Var.eta_instantiate] at hv
      exact hv.var_args
    · obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, hD, hz⟩ := Subst.snocNames_liftBy decl.names z
      rw [TypeDeclaration.blockFamilies, hz, decl.blockInstance_boundVarying_instantiate] at hv
      exact (InstanceArgs.Positive.withVarying_avoids _ _ (hu D hD) hv.inst_args).1

end

end Sic.Core
