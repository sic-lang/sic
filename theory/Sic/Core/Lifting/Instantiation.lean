module

public import Sic.Core.Lifting.Substitution
public import Sic.Core.Substitution.Closed
import Sic.Core.Lifting.Functionality
import Sic.Core.Substitution.Nesting

/-!
# Instantiation of the Liftings

This module states that a type lifted by a lifting that lifts variables, as the result of a
destructor of the lifting of a codata type of annex 13 of RFC 36 is, substituted by a substitution
that gives each variable lifted an abstraction lifted, at its nesting, and its motive this
abstraction lifted, is the type substituted, lifted at the term substituted: the motive of a
variable applied to arguments becomes the abstraction lifted at these arguments.

The type lifted has no position, since the lifting has no type of a block, while the type
substituted has the positions of the abstractions for its variables: its nesting is that of the
type, where each variable has the nesting at which its abstraction is lifted.

The lifting of the scope of the type substituted lifts no variable, as the one of the block of a
recursor: the abstraction lifted of a variable is lifted under the variables of its telescope, and
the stability of the lifting under the substitutions brings it under the entries that the relation
goes under, and to the arguments of the variable.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat} {sig : Signature} {v : Lifting.Variables}

/-! ## Arguments Followed by a Term

The substitutions and the renamings commute with the extension of arguments, or of a scope, by one
entry at its end. -/

theorem Args.subst_snoc {Γ Δ : Scope} {p : Parameter} (θ : Subst k Γ Δ) :
    {ps : List Parameter} → (ts : Args k Δ ps) → (t : Term k Δ) →
      (ts.snoc (p := p) t).subst θ = (ts.subst θ).snoc (t.subst θ)
  | [], .nil, _ => rfl
  | _ :: _, .cons u us, t => congrArg (Args.cons (u.subst θ)) (Args.subst_snoc θ us t)

theorem Term.rename_extend_snoc : {Γ Δ : Scope} → (ps : List Parameter) → (p : Parameter) →
    (α : Ren Γ Δ) → (B : Term k (.var :: Δ.extend ps.length)) →
      (Scope.extend_snoc Δ ps p ▸ B).rename (Ren.liftN (ps ++ [p]).length α) =
        Scope.extend_snoc Γ ps p ▸ B.rename (Ren.lift (Ren.liftN ps.length α))
  | _, _, [], _, _, _ => rfl
  | Γ, Δ, _ :: ps, p, α, B =>
    Term.rename_extend_snoc (Γ := .var :: Γ) (Δ := .var :: Δ) ps p (Ren.lift α) B

/-! ## Substitutions That Undo a Renaming

A substitution that maps each variable renamed back to itself undoes the renaming, under new
variables too. -/

theorem Subst.liftN_rename_cancel_of {Γ Δ : Scope} (n : Nat) {θ : Subst k Γ Δ} {α : Ren Δ Γ}
    (h : ∀ {a} (x : Var Γ a), θ (α x) = Var.eta x) :
    ∀ {a} (x : Var (Γ.extend n) a), Subst.liftN n θ (Ren.liftN n α x) = Var.eta x :=
  fun x => (Subst.liftN_rename_of n (θ' := fun x => Var.eta x) h x).trans
    (Subst.liftN_id_of n (fun _ => rfl) x)

theorem Term.subst_rename_cancel_of {Γ Δ : Scope} {θ : Subst k Γ Δ} {α : Ren Δ Γ}
    (h : ∀ {a} (x : Var Γ a), θ (α x) = Var.eta x) (t : Term k Γ) : (t.rename α).subst θ = t :=
  (Term.subst_rename_of (θ' := fun x => Var.eta x) h t).trans (Term.subst_id_of (fun _ => rfl) t)

theorem Telescope.subst_rename_cancel_of {Γ Δ : Scope} {ps : List Parameter} {θ : Subst k Γ Δ}
    {α : Ren Δ Γ} (h : ∀ {a} (x : Var Γ a), θ (α x) = Var.eta x) (Θ : Telescope k Γ ps) :
    (Θ.rename α).subst θ = Θ :=
  (Telescope.subst_rename_of (θ' := fun x => Var.eta x) h Θ).trans
    (Telescope.subst_id_of (fun _ => rfl) Θ)

theorem Lifting.BlockMotive.subst_rename_cancel_of {Γ' Γ Δ' Δ : Scope} {θ : Subst k Γ Δ}
    {θ' : Subst k Γ' Δ'} {α : Ren Δ Γ} {α' : Ren Δ' Γ'}
    (h : ∀ {a} (x : Var Γ a), θ (α x) = Var.eta x)
    (h' : ∀ {a} (x : Var Γ' a), θ' (α' x) = Var.eta x) (b : Lifting.BlockMotive k Γ' Γ) :
    Lifting.BlockMotive.subst θ θ' ⟨b.varying, b.telescope.rename α,
      b.type.rename (Ren.liftN _ α), b.motive.rename (Ren.liftN 1 (Ren.liftN _ α')), b.level,
      b.factor, b.ownership⟩ = b :=
  Lifting.BlockMotive.mk_congr b.level b.factor b.ownership (Telescope.subst_rename_cancel_of h _)
    (Term.subst_rename_cancel_of (Subst.liftN_rename_cancel_of _ h) _)
    (Term.subst_rename_cancel_of (Subst.liftN_rename_cancel_of 1
      (Subst.liftN_rename_cancel_of _ h')) _)

/-! ## Liftings That Lift No Variable, Substituted

A lifting that lifts no variable is substituted into another one that lifts none by the
substitutions that the instantiation of an abstraction lifted goes through: the substitution of one
term, the weakenings, and the substitutions that keep the variables before new entries. -/

theorem Lifting.Substitutes.single {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) (u : Term k Γ) :
    Lifting.Substitutes (Subst₀.toSubst (Subst₀.single u))
      (Subst₀.toSubst (Subst₀.single (u.rename ρ.ren)))
      (ρ.lift (e := .var)) ρ where
  ren := fun x =>
    match x with
    | .zero => rfl
    | .succ x => (Var.eta_rename ρ.ren x).symm
  motive := fun x =>
    match x with
    | .zero => rfl
    | .succ x => by
      show (ρ.motive x).map _ = none
      rw [hρ x]
      rfl
  motive' := hρ
  block := fun D => by
    show ρ.block D = ((ρ.block D).map _).map _
    cases ρ.block D with
    | none => rfl
    | some b =>
      exact congrArg some (Lifting.BlockMotive.subst_rename_cancel_of
        (θ := Subst₀.toSubst (Subst₀.single u)) (α := Ren.weaken)
        (θ' := Subst₀.toSubst (Subst₀.single (u.rename ρ.ren))) (α' := Ren.weaken)
        (fun _ => rfl) (fun _ => rfl) b).symm

theorem Lifting.Substitutes.weakenSingle {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) (e : Term k Γ') :
    Lifting.Substitutes (fun x => Var.eta x) (Subst₀.toSubst (Subst₀.single e))
      (ρ.weaken (e := .var)) ρ where
  ren := fun x => (Var.eta_rename ρ.ren x).symm
  motive := fun x => by
    show (ρ.motive x).map _ = none
    rw [hρ x]
    rfl
  motive' := hρ
  block := fun D => by
    show ρ.block D = ((ρ.block D).map _).map _
    cases ρ.block D with
    | none => rfl
    | some b =>
      exact congrArg some (Lifting.BlockMotive.mk_congr b.level b.factor b.ownership
        (Telescope.subst_id_of (fun _ => rfl) b.telescope)
        (Term.subst_id_of (Subst.liftN_id_of _ fun _ => rfl) b.type)
        (Term.subst_rename_cancel_of (Subst.liftN_rename_cancel_of 1
          (Subst.liftN_rename_cancel_of _ (θ := Subst₀.toSubst (Subst₀.single e))
            (α := Ren.weaken) fun _ => rfl)) b.motive)).symm

theorem Lifting.Substitutes.ofLift {Γ' Γ : Scope} {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) :
    Lifting.Substitutes (Ren.toSubst Ren.weaken) (Ren.toSubst Ren.weaken) ρ (ρ.lift (e := e)) where
  ren := fun x => by
    show Var.eta (.succ (ρ.ren x)) = (Var.eta (.succ x)).rename (Ren.liftN _ (Ren.lift ρ.ren))
    exact (Var.eta_rename (k := k) (Ren.lift (e := e) ρ.ren) (.succ x)).symm
  motive := hρ
  motive' := fun x =>
    match x with
    | .zero => rfl
    | .succ x => by
      show (ρ.motive x).map _ = none
      rw [hρ x]
      rfl
  block := fun D => by
    show (ρ.block D).map _ = (ρ.block D).map _
    refine congrArg (fun f => Option.map f (ρ.block D)) (funext fun b => ?_)
    exact Lifting.BlockMotive.mk_congr b.level b.factor b.ownership
      (Telescope.rename_eq_subst _ b.telescope)
      (Term.rename_eq_subst_of (Subst.liftN_eta_of _ fun _ => rfl) b.type)
      (Term.rename_eq_subst_of (Subst.liftN_eta_of 1 (Subst.liftN_eta_of _ fun _ => rfl)) b.motive)

theorem Lifting.Substitutes.ofWeaken {Γ' Γ : Scope} {e : Scope.Entry} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) :
    Lifting.Substitutes (Ren.toSubst fun x => x) (Ren.toSubst Ren.weaken) ρ
      (ρ.weaken (e := e)) where
  ren := fun x => by
    show Var.eta (.succ (ρ.ren x)) = (Var.eta x).rename (Ren.liftN _ fun y => (ρ.ren y).succ)
    exact (Var.eta_rename (fun y => (ρ.ren y).succ) x).symm
  motive := hρ
  motive' := fun x => by
    show (ρ.motive x).map _ = none
    rw [hρ x]
    rfl
  block := fun D => by
    show (ρ.block D).map _ = (ρ.block D).map _
    refine congrArg (fun f => Option.map f (ρ.block D)) (funext fun b => ?_)
    exact Lifting.BlockMotive.mk_congr b.level b.factor b.ownership
      (Telescope.subst_id_of (fun _ => rfl) b.telescope).symm
      (Term.subst_id_of (Subst.liftN_id_of _ fun _ => rfl) b.type).symm
      (Term.rename_eq_subst_of (Subst.liftN_eta_of 1 (Subst.liftN_eta_of _ fun _ => rfl)) b.motive)

theorem Lifting.Substitutes.ofLiftN {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) (n : Nat) {τ : Subst k Γ (Γ.extend n)}
    {τ' : Subst k Γ' (Γ'.extend n)} (hτ : ∀ {a} (x : Var Γ a), τ (x.weakenN n) = Var.eta x)
    (hτ' : ∀ {a} (x : Var Γ' a), τ' (x.weakenN n) = Var.eta x)
    (hren : ∀ {a} (x : Var (Γ.extend n) a),
      τ' ((ρ.liftN n).ren x) = (τ x).rename (Ren.liftN a.params.length ρ.ren)) :
    Lifting.Substitutes τ τ' (ρ.liftN n) ρ where
  ren := hren
  motive := fun x => by
    cases h : (ρ.liftN n).motive x with
    | none => rfl
    | some _ =>
      obtain ⟨y, -, hy⟩ := Lifting.isSome_of_liftN n ρ x (h ▸ rfl)
      rw [hρ y] at hy
      exact nomatch hy
  motive' := hρ
  block := fun D => by
    rw [Lifting.liftN_block n ρ D]
    cases ρ.block D with
    | none => rfl
    | some b =>
      exact congrArg some (Lifting.BlockMotive.subst_rename_cancel_of (α := Ren.weakenN n)
        (α' := Ren.weakenN n) (fun x => hτ x) (fun x => hτ' x) b).symm

theorem Lifting.Substitutes.closedArgs (ρ : Lifting 0 [] []) {ps : List Parameter}
    (ts : Args 0 [] ps) :
    Lifting.Substitutes ts.toSubst ts.toSubst (ρ.liftN ps.length) ρ :=
  Lifting.Substitutes.ofLiftN (ρ := ρ) (fun x => nomatch x) ps.length (fun x => nomatch x)
    (fun x => nomatch x) fun x => by
      have hid : ∀ {a} (y : Var [] a), ρ.ren y = y := fun y => nomatch y
      have e₁ : (ρ.liftN ps.length).ren x = x := by
        rw [Lifting.liftN_ren]
        exact Ren.liftN_id_of ps.length hid x
      rw [e₁, Term.rename_id_of (Ren.liftN_id_of _ hid)]

/-- The weakening under `n` new variables is a substitution of a lifting that lifts no variable,
in the lifting under these variables. -/
theorem Lifting.Substitutes.weakenN {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) (n : Nat) :
    Lifting.Substitutes (Ren.toSubst (Ren.weakenN n)) (Ren.toSubst (Ren.weakenN n)) ρ
      (ρ.liftN n) where
  ren := fun x => by
    show Var.eta ((ρ.ren x).weakenN n) = (Var.eta (x.weakenN n)).rename _
    rw [Var.eta_rename, Lifting.liftN_ren]
    exact congrArg Var.eta (Ren.liftN_weakenN n ρ.ren x).symm
  motive := hρ
  motive' := Lifting.liftN_motive_eq_none hρ n
  block := fun D => by
    rw [Lifting.liftN_block n ρ D]
    refine congrArg (fun f => Option.map f (ρ.block D)) (funext fun b => ?_)
    exact Lifting.BlockMotive.mk_congr b.level b.factor b.ownership
      (Telescope.rename_eq_subst _ b.telescope)
      (Term.rename_eq_subst_of (Subst.liftN_eta_of _ fun _ => rfl) b.type)
      (Term.rename_eq_subst_of (Subst.liftN_eta_of 1 (Subst.liftN_eta_of _ fun _ => rfl)) b.motive)

/-! ## Abstractions Lifted

An abstraction lifted at the variable that it binds stays one under the substitutions of a lifting
that lifts no variable, and its instantiation at arguments is the body instantiated, lifted at a
term. -/

theorem Term.Lifts.congr {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ} {n₁ n₂ : Nest Name}
    {e₁ e₂ : Term k Γ'} {A₁ A₂ : Term k Γ} {A₁' A₂' : Term k Γ'} {m : Lifting.Result k}
    (h : Term.Lifts sig v ρ n₁ e₁ A₁ A₁' m) (hn : n₁ = n₂) (he : e₁ = e₂) (hA : A₁ = A₂)
    (hA' : A₁' = A₂') : Term.Lifts sig v ρ n₂ e₂ A₂ A₂' m :=
  hn ▸ he ▸ hA ▸ hA' ▸ h

theorem Term.subst₀_extend_snoc {Γ Δ : Scope} (ps : List Parameter) (p : Parameter)
    (σ : Subst₀ k Γ Δ) (B : Term k (.var :: Δ.extend ps.length)) :
    (Scope.extend_snoc Δ ps p ▸ B).subst₀ (Subst₀.liftN (ps ++ [p]).length σ) =
      Scope.extend_snoc Γ ps p ▸
        B.subst (Subst.lift (Subst.liftN ps.length (Subst₀.toSubst σ))) := by
  rw [Term.subst₀_liftN_eq_subst]
  exact Term.subst_extend_snoc ps p (Subst₀.toSubst σ) B

/-- A motive at arguments that vary and at a term is the motive as an abstraction over a telescope
followed by an entry, at the arguments followed by the term. -/
theorem Term.motiveAt_eq_instantiate_snoc {Γ : Scope} (p : Parameter) (t : Term k Γ) :
    {ps : List Parameter} → (C : Term k (.var :: Γ.extend ps.length)) → (bs : Args k Γ ps) →
      Term.motiveAt (Γ := Γ) (ps := ps) C bs t =
        (Scope.extend_snoc Γ ps p ▸ C : Term k (Γ.extend (ps ++ [p]).length)).instantiate
          (bs.snoc (p := p) t)
  | [], C, .nil => by
    exact congrArg (fun t' => Term.subst₀ (Subst₀.single t') C)
      (Term.rename_id_of (fun _ => rfl) t)
  | _ :: ps, C, .cons u us => by
    have h := Term.subst₀_extend_snoc (Γ := Γ) (Δ := .var :: Γ) ps p (Subst₀.single u) C
    refine Eq.trans ?_ ((Term.motiveAt_eq_instantiate_snoc p t _ us).trans
      (congrArg (fun B => Term.instantiate B (us.snoc (p := p) t)) h.symm))
    have ht : t.rename (Ren.weakenN (ps.length + 1)) =
        (t.rename Ren.weaken).rename (Ren.weakenN (Γ := .var :: Γ) ps.length) :=
      (Term.rename_rename_of (α₁ := Ren.weakenN (Γ := .var :: Γ) ps.length) (α₂ := Ren.weaken)
        (α₃ := Ren.weakenN (ps.length + 1)) (fun _ => rfl) t).symm
    refine congrArg (fun B => Term.instantiate B us) ((congrArg (fun t' => Term.subst₀
      (Subst₀.liftN ps.length (Subst₀.single u)) (Term.subst₀
        (Γ := Scope.extend (.var :: Γ) ps.length) (Subst₀.single t') C)) ht).trans ?_)
    refine (Term.subst₀_liftN_eq_subst (Γ := Γ) (Δ := .var :: Γ) ps.length (Subst₀.single u)
      (Term.subst₀ (Γ := Scope.extend (.var :: Γ) ps.length) (Subst₀.single
        ((t.rename Ren.weaken).rename (Ren.weakenN (Γ := .var :: Γ) ps.length))) C)).trans ?_
    refine (Term.subst_subst₀_of (Subst₀.Swaps.single _ _) C).trans ?_
    refine congrArg (fun t' => Term.subst₀ (Subst₀.single t') _) ?_
    exact (Term.subst_liftN_rename_weakenN ps.length (Subst₀.toSubst (Subst₀.single u)) _).trans
      (congrArg (Term.rename (Ren.weakenN ps.length)) ((Term.subst₀_eq_subst _ _).symm.trans
        (Term.subst₀_single_rename_weaken t u)))

theorem Term.Lifts.substWeaken {Γ' Γ Δ' Δ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ' Δ'}
    {ρ : Lifting k Δ' Δ} {ρ' : Lifting k Γ' Γ} (hs : Lifting.Substitutes θ θ' ρ ρ')
    {n : Nest Name} {A : Term k Δ} {B' : Term k (.var :: Δ')} {m : Lifting.Result k}
    (h : Term.Lifts sig v ρ.weaken n (.var₀ .zero) A B' m) :
    Term.Lifts sig v ρ'.weaken n (.var₀ .zero) (A.subst θ) (B'.subst (Subst.lift θ')) m := by
  have h' := h.subst hs.weaken
  rwa [Term.var₀_zero_subst_lift] at h'

theorem Term.Lifts.renameAbstraction {Γ₂' Γ₂ Γ' Γ : Scope} {α : Ren Γ₂ Γ} {α' : Ren Γ₂' Γ'}
    {ρ : Lifting k Γ' Γ} {ρ₂ : Lifting k Γ₂' Γ₂}
    (hs : Lifting.Substitutes (Ren.toSubst α) (Ren.toSubst α') ρ ρ₂) (m : Nat) {n : Nest Name}
    {A : Term k (Γ.extend m)} {B' : Term k (.var :: Γ'.extend m)} {r : Lifting.Result k}
    (h : Term.Lifts sig v (ρ.liftN m).weaken n (.var₀ .zero) A B' r) :
    Term.Lifts sig v (ρ₂.liftN m).weaken n (.var₀ .zero) (A.rename (Ren.liftN m α))
      (B'.rename (Ren.lift (Ren.liftN m α'))) r := by
  have h' := h.substWeaken (hs.liftN m)
  have e₁ : A.subst (Subst.liftN m (Ren.toSubst α)) = A.rename (Ren.liftN m α) :=
    (Term.rename_eq_subst_of (Subst.liftN_eta_of m fun _ => rfl) A).symm
  have e₂ : B'.subst (Subst.lift (Subst.liftN m (Ren.toSubst α'))) =
      B'.rename (Ren.lift (Ren.liftN m α')) :=
    (Term.rename_eq_subst_of (Subst.lift_eta_of (Subst.liftN_eta_of m fun _ => rfl)) B').symm
  rw [e₁, e₂] at h'
  exact h'

theorem Term.Lifts.instantiateAbstraction {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    (hρ : ∀ {a} (x : Var Γ a), ρ.motive x = none) {n : Nest Name} (e : Term k Γ')
    {m : Lifting.Result k} :
    {ps : List Parameter} → {A : Term k (Γ.extend ps.length)} →
      {B' : Term k (.var :: Γ'.extend ps.length)} → (us : Args k Γ ps) →
      Term.Lifts sig v (ρ.liftN ps.length).weaken n (.var₀ .zero) A B' m →
        Term.Lifts sig v ρ n e (A.instantiate us)
          ((Scope.extend_snoc Γ' ps Lifting.termParam ▸ B').instantiate
            ((us.rename ρ.ren).snoc e)) m
  | [], A, B', .nil, h => by
    exact (h.subst (Lifting.Substitutes.weakenSingle hρ e)).congr rfl rfl
      (Term.subst_id_of (fun _ => rfl) A) (Term.subst₀_eq_subst (Subst₀.single e) B').symm
  | _ :: ps, A, B', .cons u us, h => by
    have h' : Term.Lifts sig v (ρ.liftN ps.length).weaken n (.var₀ .zero)
        (A.subst (Subst.liftN ps.length (Subst₀.toSubst (Subst₀.single u))))
        (B'.subst (Subst.lift (Subst.liftN ps.length
          (Subst₀.toSubst (Subst₀.single (u.rename ρ.ren)))))) m :=
      Term.Lifts.substWeaken ((Lifting.Substitutes.single hρ u).liftN ps.length) h
    exact (Term.Lifts.instantiateAbstraction hρ e us h').congr rfl rfl
      (congrArg (fun t => Term.instantiate t us)
        (Term.subst₀_liftN_eq_subst ps.length (Subst₀.single u) A).symm)
      (congrArg (fun t => Term.instantiate t ((us.rename ρ.ren).snoc e))
        (Term.subst₀_extend_snoc (Γ := Γ') (Δ := .var :: Γ') ps Lifting.termParam
          (Subst₀.single (u.rename ρ.ren)) B').symm)

/-! ## Liftings Instantiated

A lifting instantiated gives each variable lifted an abstraction lifted, while a variable that is
not lifted has no position, so that an argument in which no variable lifted occurs has none.
It stays a lifting instantiated under new entries of both scopes. -/

/-- The lifting `ρ'` is the lifting `ρ` instantiated by `θ` in the scope that it lifts and by `θ'`
in the scope in which it lifts it, where `Λ` gives the nestings of the variables of `ρ`. -/
structure Lifting.Instantiates (sig : Signature) (v : Lifting.Variables) {Γ' Γ Δ' Δ : Scope}
    (θ : Subst k Γ Δ) (θ' : Subst k Γ' Δ') (ρ : Lifting k Δ' Δ) (ρ' : Lifting k Γ' Γ)
    (Λ : Nesting Name Δ) : Prop where
  /-- The substitutions commute with the renamings of the liftings. -/
  ren : ∀ {a} (x : Var Δ a), θ' (ρ.ren x) = (θ x).rename (Ren.liftN a.params.length ρ'.ren)
  /-- The lifting instantiated lifts no variable. -/
  motive' : ∀ {a} (x : Var Γ a), ρ'.motive x = none
  /-- A variable that is not lifted has no position. -/
  plain : ∀ {a} (x : Var Δ a), ρ.motive x = none → Λ x = .plain
  /-- The motive of a variable lifted is given the abstraction for the variable, lifted. -/
  lifted : ∀ {a} (x : Var Δ a) (y : Var Δ' a.motive) (m : Lifting.Result k),
    ρ.motive x = some (y, m) →
    ∃ B' : Term k (.var :: Γ'.extend a.params.length),
      θ' y = Scope.extend_snoc Γ' a.params Lifting.termParam ▸ B' ∧
        Term.Lifts sig v (ρ'.liftN a.params.length).weaken (Λ x) (.var₀ .zero) (θ x) B' m

namespace Lifting.Instantiates

variable {Γ' Γ Δ' Δ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ' Δ'} {ρ : Lifting k Δ' Δ}
  {ρ' : Lifting k Γ' Γ} {ν : Nesting Name Δ}

theorem lift {e : Scope.Entry} (h : Lifting.Instantiates sig v θ θ' ρ ρ' @ν) :
    Lifting.Instantiates sig v (Subst.lift (e := e) θ) (Subst.lift θ') ρ.lift ρ'.lift
      (Nesting.lift @ν) where
  ren := Subst.lift_rename_comm_of h.ren
  motive' := fun x =>
    match x with
    | .zero => rfl
    | .succ x => by
      show (ρ'.motive x).map _ = none
      rw [h.motive' x]
      rfl
  plain := fun x =>
    match x with
    | .zero => fun _ => rfl
    | .succ x => fun hx =>
      h.plain x (Option.map_eq_none_iff.1 (hx : (ρ.motive x).map _ = none))
  lifted := fun x =>
    match x with
    | .zero => fun _ _ hx => nomatch hx
    | .succ x => fun y m hx => by
      obtain ⟨⟨y₀, l₀⟩, hy₀, he⟩ := Option.map_eq_some_iff.1
        (hx : (ρ.motive x).map (Prod.map .succ id) = some (y, m))
      cases he
      obtain ⟨B', hB', hL⟩ := h.lifted x y₀ l₀ hy₀
      refine ⟨B'.rename (Ren.lift (Ren.liftN _ Ren.weaken)), ?_,
        hL.renameAbstraction (α := Ren.weaken) (α' := Ren.weaken)
          (Lifting.Substitutes.ofLift (e := e) h.motive') _⟩
      show (θ' y₀).rename (Ren.liftN _ Ren.weaken) = _
      rw [hB']
      exact Term.rename_extend_snoc _ _ Ren.weaken B'

theorem liftN : (n : Nat) → {Γ' Γ Δ' Δ : Scope} → {θ : Subst k Γ Δ} → {θ' : Subst k Γ' Δ'} →
    {ρ : Lifting k Δ' Δ} → {ρ' : Lifting k Γ' Γ} → {ν : Nesting Name Δ} →
      Lifting.Instantiates sig v θ θ' ρ ρ' @ν →
        Lifting.Instantiates sig v (Subst.liftN n θ) (Subst.liftN n θ') (ρ.liftN n) (ρ'.liftN n)
          (Nesting.liftN n @ν)
  | 0, _, _, _, _, _, _, _, _, _, h => h
  | n + 1, Γ', Γ, Δ', Δ, _, _, _, _, _, h =>
    liftN (Γ' := .var :: Γ') (Γ := .var :: Γ) (Δ' := .var :: Δ') (Δ := .var :: Δ) n h.lift

theorem weaken {e : Scope.Entry} (h : Lifting.Instantiates sig v θ θ' ρ ρ' @ν) :
    Lifting.Instantiates sig v θ (Subst.lift (e := e) θ') ρ.weaken ρ'.weaken @ν where
  ren := fun {a} x => by
    show (θ' (ρ.ren x)).rename (Ren.liftN a.params.length Ren.weaken) = _
    rw [h.ren x]
    exact Term.rename_rename_of (Ren.liftN_comp_of _ (α₁ := Ren.weaken) (α₂ := ρ'.ren)
      (α₃ := fun y => (ρ'.ren y).succ) fun _ => rfl) _
  motive' := fun x => by
    show (ρ'.motive x).map _ = none
    rw [h.motive' x]
    rfl
  plain := fun x hx => h.plain x (Option.map_eq_none_iff.1 (hx : (ρ.motive x).map _ = none))
  lifted := fun x y m hx => by
    obtain ⟨⟨y₀, l₀⟩, hy₀, he⟩ := Option.map_eq_some_iff.1
      (hx : (ρ.motive x).map (Prod.map .succ id) = some (y, m))
    cases he
    obtain ⟨B', hB', hL⟩ := h.lifted x y₀ l₀ hy₀
    refine ⟨B'.rename (Ren.lift (Ren.liftN _ Ren.weaken)), ?_, ?_⟩
    · show (θ' y₀).rename (Ren.liftN _ Ren.weaken) = _
      rw [hB']
      exact Term.rename_extend_snoc _ _ Ren.weaken B'
    · have h' := hL.renameAbstraction (α := fun x => x) (α' := Ren.weaken)
        (Lifting.Substitutes.ofWeaken (e := e) h.motive') _
      rwa [Term.rename_id_of (Ren.liftN_id_of _ fun _ => rfl)] at h'

theorem subst_rename (h : Lifting.Instantiates sig v θ θ' ρ ρ' @ν) (n : Nat)
    (t : Term k (Δ.extend n)) :
    (t.rename (Ren.liftN n ρ.ren)).subst (Subst.liftN n θ') =
      (t.subst (Subst.liftN n θ)).rename (Ren.liftN n ρ'.ren) :=
  (Term.subst_rename_of (fun _ => rfl) t).trans
    (Term.rename_subst_of (fun x => (Subst.liftN_rename_comm_of n h.ren x).symm) t).symm

end Lifting.Instantiates

/-! ## Arguments Without Position

The arguments of an instance whose nestings have no position are lifted as the arguments without
nestings are. -/

theorem InstanceArgs.Lifts.of_all_isPlain :
    {Γ' Γ : Scope} → {ρ : Lifting k Γ' Γ} → {ns : List (Nest Name)} → {Δ : Scope} →
      {as : InstanceArgs k Γ Δ} → {S : List Nat} → {ms : List (Lifting.Result k)} → {Δ' : Scope} →
      {as' : InstanceArgs k Γ' Δ'} → InstanceArgs.Lifts sig v ρ ns as S ms as' →
        ns.all Nest.isPlain = true → InstanceArgs.Lifts sig v ρ [] as S ms as'
  | _, _, _, _, _, _, _, _, _, _, .nil, _ => .nil
  | _, _, _, ns, _, _, _, _, _, _, .lifted has hB, hns => by
    cases ns with
    | nil => exact .lifted has hB
    | cons n ns =>
      rw [List.all_cons, Bool.and_eq_true] at hns
      have hn : n = .plain := Nest.isPlain_iff.1 hns.1
      subst hn
      exact .lifted (has.of_all_isPlain hns.2) hB
  | _, _, _, ns, _, _, _, _, _, _, .absent has hB hn, hns => by
    cases ns with
    | nil => exact .absent has hB hn
    | cons n ns =>
      rw [List.all_cons, Bool.and_eq_true] at hns
      exact .absent (has.of_all_isPlain hns.2) hB rfl

theorem InstanceArgs.Lifts.ofArgs_args {Γ' Γ : Scope} {ρ : Lifting k Γ' Γ}
    {ns : List (Nest Name)} {Δ : Scope} {as : InstanceArgs k Γ Δ} {S : List Nat}
    {ms : List (Lifting.Result k)} {Δ' : Scope} {as' : InstanceArgs k Γ' Δ'}
    (h : InstanceArgs.Lifts sig v ρ ns as S ms as') :
    InstanceArgs.Lifts sig v ρ (Nest.ofArgs ns).args as S ms as' := by
  unfold Nest.ofArgs
  split
  · next hns => exact h.of_all_isPlain hns
  · exact h

/-- The lifting of the uniform arguments of an instance at their nestings lifts them at the
nestings of the uniform parameters that the nesting of the instance gives. -/
theorem InstanceArgs.Lifts.ofArgs_drop {Γ' Γ Ξ Δ Δ' : Scope} {ρ : Lifting k Γ' Γ} {n : Nat}
    {mark : Name → Option Name} {Λ : Nesting Name Ξ} {as : InstanceArgs k Ξ (Δ.extend n)}
    {bs : InstanceArgs k Γ Δ} {S : List Nat} {ms : List (Lifting.Result k)}
    {bs' : InstanceArgs k Γ' Δ'}
    (h : InstanceArgs.Lifts sig v ρ ((as.uniform n).nest mark Λ) bs S ms bs') :
    InstanceArgs.Lifts sig v ρ ((Nest.ofArgs (as.nest mark Λ)).args.drop n) bs S ms bs' := by
  unfold Nest.ofArgs
  split
  · next hns =>
    rw [InstanceArgs.all_nest_split _ _ _ n, Bool.and_eq_true] at hns
    simpa only [Nest.args, List.drop_nil] using h.of_all_isPlain hns.2
  · rw [Nest.args, InstanceArgs.drop_nest]
    exact h

/-- The nestings of the parameters that vary that the nesting of an instance gives have no
position when those of its arguments that vary have none. -/
theorem Nest.ofArgs_take_plain {Ξ Δ : Scope} {n : Nat} {mark : Name → Option Name}
    {Λ : Nesting Name Ξ} {as : InstanceArgs k Ξ (Δ.extend n)}
    (h : ∀ ν ∈ (as.varying n).nest mark Λ, ν = .plain) :
    ∀ ν ∈ (Nest.ofArgs (as.nest mark Λ)).args.take n, ν = .plain := by
  unfold Nest.ofArgs
  split
  · simp [Nest.args]
  · rw [Nest.args, InstanceArgs.take_nest]
    exact fun ν hν => h ν (List.mem_reverse.1 hν)

/-- The nestings of the uniform parameters that the nesting of an instance gives are those of its
uniform arguments. -/
theorem Nesting.ofArgs_args_drop {α : Type} {Ξ Δ : Scope} (n : Nat) (mark : Name → Option α)
    (Λ : Nesting α Ξ) (as : InstanceArgs k Ξ (Δ.extend n)) {a : Scope.Entry} (x : Var Δ a) :
    Nesting.ofArgs ((Nest.ofArgs (as.nest mark Λ)).args.drop n) x =
      Nesting.ofArgs ((as.uniform n).nest mark Λ) x := by
  unfold Nest.ofArgs
  split
  · next hns =>
    rw [InstanceArgs.all_nest_split _ _ _ n, Bool.and_eq_true] at hns
    simp only [Nest.args, List.drop_nil]
    rw [Nesting.ofArgs_nil]
    exact (Nest.isPlain_iff.1 (Nesting.isPlain_ofArgs_of_all hns.2 x)).symm
  · rw [Nest.args, InstanceArgs.drop_nest]

/-- The nesting of an instance of a type without mark gives its uniform parameters the nestings of
its uniform arguments. -/
theorem Nesting.ofArgs_uniform {α : Type} {Ξ Δ : Scope} {n : Nat} {mark : Name → Option α}
    {Λ : Nesting α Ξ} {ν : Nest α} {νs : List (Nest α)} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Ξ (Δ.extend n)}
    {asu : InstanceArgs k Ξ Δ} (hν : ν = (Term.inst D qs ls ps as).nest mark Λ)
    (hD : mark D = none) (hνs : ν.args.drop n = νs) (hasu : as.uniform n = asu)
    (a : Scope.Entry) (x : Var Δ a) :
    Nesting.ofArgs νs x = Nesting.ofArgs (asu.nest mark Λ) x := by
  rw [← hνs, hν, ← hasu, Term.nest, hD]
  exact Nesting.ofArgs_args_drop n mark Λ as x

/-- The nestings of the parameters that vary that the nesting of an instance gives are those of its
arguments that vary, when they have no position. -/
theorem Nest.varying_plain_of_ofArgs {α : Type} {Ξ Δ : Scope} {n : Nat} {mark : Name → Option α}
    {Λ : Nesting α Ξ} {as : InstanceArgs k Ξ (Δ.extend n)}
    (h : ∀ ν ∈ (Nest.ofArgs (as.nest mark Λ)).args.take n, ν = .plain) :
    ∀ ν ∈ (as.varying n).nest mark Λ, ν = .plain := by
  unfold Nest.ofArgs at h
  split at h
  · next hns =>
    rw [InstanceArgs.all_nest_split _ _ _ n, Bool.and_eq_true] at hns
    exact fun ν hν => Nest.isPlain_iff.1 (List.all_eq_true.1 hns.1 ν hν)
  · rw [Nest.args, InstanceArgs.take_nest] at h
    exact fun ν hν => h ν (List.mem_reverse.2 hν)

/-! ## Motives of the Types of the Block Instantiated

The type lifted may hold the types of a block, whose motives are instantiated with the lifting.
The type instantiated may mark these types by other names, those of the motives of the lifting
instantiated, which keeps them apart from the types that the variables bring. -/

/-- The lifting `ρ'` gives the types that `mark'` marks the motives that the lifting `ρ` gives those
that `mark` marks, instantiated by `θ` and `θ'`: a type that `mark` does not mark is marked by
neither, and one whose mark has a motive in `ρ` has a mark whose motive in `ρ'` is this motive
instantiated. -/
structure Lifting.InstantiatesBlocks {Γ' Γ Δ' Δ : Scope} (θ : Subst k Γ Δ) (θ' : Subst k Γ' Δ')
    (ρ : Lifting k Δ' Δ) (ρ' : Lifting k Γ' Γ) (mark mark' : Name → Option Name) : Prop where
  /-- A type that `mark` does not mark is not marked by `mark'`. -/
  unmarked : ∀ D, mark D = none → mark' D = none
  /-- The motive of a type marked is instantiated. -/
  marked : ∀ D E b, mark D = some E → ρ.block E = some b →
    ∃ E', mark' D = some E' ∧ ρ'.block E' = some (b.subst θ θ')

namespace Lifting.InstantiatesBlocks

variable {Γ' Γ Δ' Δ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ' Δ'} {ρ : Lifting k Δ' Δ}
  {ρ' : Lifting k Γ' Γ} {mark mark' : Name → Option Name}

/-- Without marks, no motive is instantiated. -/
theorem none : Lifting.InstantiatesBlocks θ θ' ρ ρ' (fun _ => Option.none) fun _ => Option.none :=
  ⟨fun _ _ => rfl, fun _ _ _ h => nomatch h⟩

theorem lift {e : Scope.Entry} (h : Lifting.InstantiatesBlocks θ θ' ρ ρ' mark mark') :
    Lifting.InstantiatesBlocks (Subst.lift (e := e) θ) (Subst.lift θ') ρ.lift ρ'.lift mark
      mark' where
  unmarked := h.unmarked
  marked := fun D E b hD hb => by
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 (show (ρ.block E).map _ = some b from hb)
    obtain ⟨E', hE', hb'⟩ := h.marked D E b₀ hD hb₀
    refine ⟨E', hE', ?_⟩
    show (ρ'.block E').map _ = _
    rw [hb', b₀.lift_subst]
    rfl

theorem liftN : (n : Nat) → {Γ' Γ Δ' Δ : Scope} → {θ : Subst k Γ Δ} → {θ' : Subst k Γ' Δ'} →
    {ρ : Lifting k Δ' Δ} → {ρ' : Lifting k Γ' Γ} →
      Lifting.InstantiatesBlocks θ θ' ρ ρ' mark mark' →
        Lifting.InstantiatesBlocks (Subst.liftN n θ) (Subst.liftN n θ') (ρ.liftN n) (ρ'.liftN n)
          mark mark'
  | 0, _, _, _, _, _, _, _, _, h => h
  | n + 1, Γ', Γ, Δ', Δ, _, _, _, _, h =>
    liftN (Γ' := .var :: Γ') (Γ := .var :: Γ) (Δ' := .var :: Δ') (Δ := .var :: Δ) n h.lift

theorem weaken {e : Scope.Entry} (h : Lifting.InstantiatesBlocks θ θ' ρ ρ' mark mark') :
    Lifting.InstantiatesBlocks θ (Subst.lift (e := e) θ') ρ.weaken ρ'.weaken mark mark' where
  unmarked := h.unmarked
  marked := fun D E b hD hb => by
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.1 (show (ρ.block E).map _ = some b from hb)
    obtain ⟨E', hE', hb'⟩ := h.marked D E b₀ hD hb₀
    refine ⟨E', hE', ?_⟩
    show (ρ'.block E').map _ = _
    rw [hb', b₀.weaken_subst]
    rfl

/-- The nesting of an instance that is not a position marks neither its type nor the type
instantiated. -/
theorem of_not_direct (h : Lifting.InstantiatesBlocks θ θ' ρ ρ' mark mark') {D : Name}
    {ν : Nest Name} (hn : ∀ E, ν ≠ .direct E) {qs : List Quality} {ls : List (Level k)}
    {ps : List Grade} {Ξ : Scope} {as : InstanceArgs k Δ Ξ}
    (hν : ν = (Term.inst D qs ls ps as).nest mark Nesting.plain) :
    mark D = Option.none ∧ mark' D = Option.none := by
  cases hD : mark D with
  | none => exact ⟨rfl, h.unmarked D hD⟩
  | some E => exact absurd (hν.trans (by simp only [Term.nest, hD])) (hn E)

end Lifting.InstantiatesBlocks

/-! ## Instantiation

The lifting of a type commutes with the substitution of the variables lifted by abstractions lifted,
at the term substituted. -/

mutual

theorem Term.Lifts.instantiate {mark mark' : Name → Option Name} :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {n : Nest Name} → {e : Term k Δ'} → {A : Term k Δ} →
      {A' : Term k Δ'} → {m : Lifting.Result k} → Term.Lifts sig v ρ n e A A' m →
      n = A.nest mark Nesting.plain →
      ∀ {Γ' Γ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ' Δ'} {ρ' : Lifting k Γ' Γ}
        {ν : Nesting Name Δ}, Lifting.Instantiates sig v θ θ' ρ ρ' @ν →
          Lifting.InstantiatesBlocks θ θ' ρ ρ' mark mark' →
          Term.Lifts sig v ρ' (A.nest mark' @ν) (e.subst θ') (A.subst θ) (A'.subst θ') m
  | _, _, ρ, _, e, _, _, _, .var (x := x) (y := y) (m := m) (ts := ts) hx _, _, _, _, θ, θ', ρ',
      _, hI, _ => by
    obtain ⟨B', hB', hL⟩ := hI.lifted x y m hx
    have e₁ : (ts.rename ρ.ren).subst θ' = (ts.subst θ).rename ρ'.ren :=
      (Args.subst_rename_of (fun _ => rfl) ts).trans
        (Args.rename_subst_of (fun x => (hI.ren x).symm) ts).symm
    rw [Term.subst, Term.subst, Args.subst_snoc, e₁, hB']
    exact hL.instantiateAbstraction hI.motive' (e.subst θ') (ts.subst θ)
  | _, _, _, _, _, _, _, _, .block (E := E) (D := D) (b := b) (as := as) hE, hn, _, _, θ, θ', ρ',
      _, hI, hB => by
    obtain ⟨E', hE', hb⟩ := hB.marked D E b (Term.mark_of_nest_direct hn.symm) hE
    rw [Term.motiveAt_subst, Args.subst_rename_comm_of hI.ren, ← InstanceArgs.varying_subst]
    simp only [Term.subst, Term.nest, hE']
    exact Term.Lifts.block (b := b.subst θ θ') hb
  | _, _, ρ, _, _, _, _, _, .inst (decl := decl) (as := as) (νs := νs) (asu := asu) h hD hn hInst
      hνs hasu has hv hvn hS hq hL hπ, hn₀, _, _, θ, θ', ρ', ν, hI, hB => by
    obtain ⟨hm, hm'⟩ := hB.of_not_direct hn hn₀
    have e₁ : ((as.varying decl.varying).rename ρ.ren).subst θ' =
        ((as.subst θ).varying decl.varying).rename ρ'.ren := by
      rw [InstanceArgs.varying_subst]
      exact (Args.subst_rename_of (fun _ => rfl) _).trans
        (Args.rename_subst_of (fun x => (hI.ren x).symm) _).symm
    have hns := Nesting.ofArgs_uniform hn₀ hm hνs hasu
    simp only [Term.subst, Term.nest, hm', InstanceArgs.withVarying_subst, Args.snocVarying_subst,
      e₁]
    refine Term.Lifts.inst h hD (fun E => Nest.ofArgs_ne_direct _ E) hInst rfl rfl
      (InstanceArgs.Lifts.ofArgs_drop ?_) (fun x hx => absurd hx (by simp [hI.motive' x]))
      ?_ hS hq hL (hπ.inst_congr _ _ _ fun _ => rfl)
    · rw [InstanceArgs.uniform_subst, hasu]
      exact has.instantiate hns hI hB
    · refine Nest.ofArgs_take_plain ?_
      rw [Args.nest_of_unmarked hB.unmarked _ _ (Nest.varying_plain_of_ofArgs
        (by rwa [hn₀, Term.nest, hm] at hvn))]
      refine Args.nest_eq_plain_of_avoids fun x hx => hv x ?_
      cases hm : ρ.motive x with
      | none => exact absurd (hI.plain x hm) hx
      | some _ => rfl

theorem InstanceArgs.Lifts.instantiate {mark mark' : Name → Option Name} :
    {Δ' Δ : Scope} → {ρ : Lifting k Δ' Δ} → {ns : List (Nest Name)} → {Ξ : Scope} →
      {as : InstanceArgs k Δ Ξ} → {S : List Nat} → {ms : List (Lifting.Result k)} → {Ξ' : Scope} →
      {as' : InstanceArgs k Δ' Ξ'} → InstanceArgs.Lifts sig v ρ ns as S ms as' →
      (∀ (a : Scope.Entry) (x : Var Ξ a),
        Nesting.ofArgs ns x = Nesting.ofArgs (as.nest mark Nesting.plain) x) →
      ∀ {Γ' Γ : Scope} {θ : Subst k Γ Δ} {θ' : Subst k Γ' Δ'} {ρ' : Lifting k Γ' Γ}
        {ν : Nesting Name Δ}, Lifting.Instantiates sig v θ θ' ρ ρ' @ν →
          Lifting.InstantiatesBlocks θ θ' ρ ρ' mark mark' →
          InstanceArgs.Lifts sig v ρ' (as.nest mark' @ν) (as.subst θ) S ms (as'.subst θ')
  | _, _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _ => .nil
  | _, _, _, ns, _, _, _, _, _, _, .lifted (a := a) (as := as) (B := B) (B' := B') has hB, hns, _,
      _, θ, θ', _, _, hI, hBl => by
    obtain ⟨hz, hs⟩ := Nesting.ofArgs_nest_snoc hns
    have hB' := hB.instantiate hz (hI.liftN a.params.length).weaken
      (hBl.liftN a.params.length).weaken
    rw [Term.var₀_zero_subst_lift] at hB'
    rw [InstanceArgs.subst, InstanceArgs.subst, InstanceArgs.subst,
      hI.subst_rename a.params.length B,
      Term.subst_extend_snoc a.params Lifting.termParam θ' B']
    exact InstanceArgs.Lifts.lifted (has.instantiate hs hI hBl) hB'
  | _, _, _, ns, _, _, _, _, _, _, .absent (a := a) (as := as) (B := B) has hB hn, hns, _, _, _, _,
      _, ν, hI, hBl => by
    obtain ⟨hz, hs⟩ := Nesting.ofArgs_nest_snoc hns
    have hN := hI.liftN a.params.length
    rw [InstanceArgs.subst, InstanceArgs.subst, hI.subst_rename a.params.length B]
    refine InstanceArgs.Lifts.absent (has.instantiate hs hI hBl)
      (fun y hy => nomatch (hN.motive' y).symm.trans (Option.eq_some_of_isSome hy))
      ((Term.nest_of_unmarked hBl.unmarked (fun _ _ => rfl) _ B (hz.symm.trans hn)).trans
        (Term.nest_eq_plain_of_avoids fun z hz => hB z ?_))
    cases hm : (Lifting.liftN a.params.length _).motive z with
    | none => exact absurd (hN.plain z hm) hz
    | some _ => rfl

end

end Sic.Core
