module

public import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Reflection
import Sic.Core.Positivity.Substitution
import Sic.Core.Substitution.Composition

/-!
# Variables in the Arguments of an Instance

This module states that a variable that does not occur in the parts of a term or of the arguments of
an instance does not occur in them, nor a variable that a renaming does not reach in what it
renames, and that such arguments keep the strict positivity of an instance.
The lifting of a codata type builds its types from such arguments, so that its strict positivity in
its motives reads these laws.

ADE have no declared types, and no strict positivity.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Terms in Which a Variable Does Not Occur

A variable out of the image of a renaming occurs in no term renamed, and a term that a constructor
builds has the variables of its parts. -/

theorem Term.avoids_rename {Γ Δ : Scope} {α : Ren Γ Δ} {e : Scope.Entry} {y : Var Γ e}
    (hα : ∀ {a : Scope.Entry} (z : Var Δ a), (α z).level ≠ y.level) (t : Term k Δ) :
    (t.rename α).Avoids y :=
  Term.avoids_of_rename_eq (by
    rw [Term.rename_rename_of (α₁ := Ren.weaken) (α₃ := fun z => .succ (α z)) fun _ => rfl,
      Term.rename_rename_of (α₃ := fun z => .succ (α z)) fun z => Var.fresh_of_ne y _ (hα z)])

theorem Args.avoids_rename {Γ Δ : Scope} {α : Ren Γ Δ} {e : Scope.Entry} {y : Var Γ e}
    (hα : ∀ {a : Scope.Entry} (z : Var Δ a), (α z).level ≠ y.level) {ps : List Parameter}
    (ts : Args k Δ ps) : (ts.rename α).Avoids y :=
  Args.avoids_of_rename_eq (by
    rw [Args.rename_rename_of (α₁ := Ren.weaken) (α₃ := fun z => .succ (α z)) fun _ => rfl,
      Args.rename_rename_of (α₃ := fun z => .succ (α z)) fun z => Var.fresh_of_ne y _ (hα z)])

theorem Term.Avoids.of_var {Γ : Scope} {e e' : Scope.Entry} {y : Var Γ e} {z : Var Γ e'}
    {ts : Args k Γ e'.params} (hz : z.level ≠ y.level) (hts : ts.Avoids y) :
    (Term.var z ts).Avoids y :=
  Term.avoids_of_rename_eq (by
    rw [Term.rename, Term.rename, hts.rename_eq, Var.fresh_of_ne y z hz]
    rfl)

theorem Term.Avoids.of_inst {Γ Δ : Scope} {e : Scope.Entry} {y : Var Γ e} {D : Name}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} :
    as.Avoids y → (Term.inst D qs ls ps as).Avoids y
  | ⟨as', h⟩ => ⟨.inst D qs ls ps as', by rw [Term.rename, h]⟩

theorem Args.Avoids.snocVarying {Γ : Scope} {e : Scope.Entry} {y : Var Γ e} {t : Term k Γ}
    (ht : t.Avoids y) {n : Nat} {ts : Args k Γ (List.replicate n ⟨.zero, .zero⟩)} :
    ts.Avoids y → (Args.snocVarying ts t).Avoids y := fun ⟨ts', hts⟩ => by
  obtain ⟨t', rfl⟩ := ht
  exact ⟨Args.snocVarying ts' t', by rw [Args.snocVarying_rename, hts]⟩

theorem InstanceArgs.Avoids.withVarying {Γ Δ : Scope} {e : Scope.Entry} {y : Var Γ e} {n : Nat}
    {as : InstanceArgs k Γ Δ} {ts : Args k Γ (List.replicate n ⟨.zero, .zero⟩)} :
    as.Avoids y → ts.Avoids y → (as.withVarying ts).Avoids y
  | ⟨as', has⟩, ⟨ts', hts⟩ =>
    ⟨as'.withVarying ts', by rw [InstanceArgs.withVarying_rename, has, hts]⟩

theorem Ren.lift_avoids {Γ Δ : Scope} {α : Ren Γ Δ} {e e₀ : Scope.Entry} {y : Var Γ e}
    (hα : ∀ {a : Scope.Entry} (z : Var Δ a), (α z).level ≠ y.level) {a : Scope.Entry}
    (z : Var (e₀ :: Δ) a) : (Ren.lift α z).level ≠ (Var.succ (e' := e₀) y).level := by
  cases z with
  | zero => exact Nat.ne_of_gt y.level_lt
  | succ z => exact hα z

theorem Telescope.avoids_rename {Γ Δ : Scope} {α : Ren Γ Δ} {e : Scope.Entry} {y : Var Γ e}
    (hα : ∀ {a : Scope.Entry} (z : Var Δ a), (α z).level ≠ y.level) {ps : List Parameter}
    (Θ : Telescope k Δ ps) : (Θ.rename α).Avoids y :=
  go hα Θ
where
  go : {Γ Δ : Scope} → {α : Ren Γ Δ} → {y : Var Γ e} →
      (∀ {a : Scope.Entry} (z : Var Δ a), (α z).level ≠ y.level) → {ps : List Parameter} →
        (Θ : Telescope k Δ ps) → (Θ.rename α).Avoids y
    | _, _, _, _, _, _, .nil => ⟨.nil, rfl⟩
    | _, _, _, y, hα, _, .cons q p A Θ => by
      obtain ⟨A', hA⟩ := Term.avoids_rename hα A
      obtain ⟨Θ', hΘ⟩ := go (y := .succ y) (Ren.lift_avoids hα) Θ
      exact ⟨.cons q p A' Θ', by
        show Telescope.cons q p _ _ = Telescope.cons q p _ _
        rw [hA]
        exact congrArg _ hΘ⟩

theorem Args.Avoids.of_liftN {ps : List Parameter} :
    (n : Nat) → {Γ : Scope} → {e : Scope.Entry} → {x : Var Γ e} → {ts : Args k (Γ.extend n) ps} →
      (∃ ts' : Args k ((Scope.remove Γ x).extend n) ps, ts = ts'.rename (Ren.liftN n x.skip)) →
      ts.Avoids (x.weakenN n)
  | 0, _, _, _, _, h => h
  | n + 1, Γ, _, x, _, h => Args.Avoids.of_liftN n (Γ := .var :: Γ) (x := .succ x) h

/-! ## Arguments Strictly Positive in a Variable

The uniform arguments of an instance are strictly positive where the arguments are, and arguments
that vary in which the variable does not occur keep them so. -/

theorem InstanceArgs.Positive.withVarying {marks : Name → Nat → Prop} {head : Nat → Prop}
    {Γ : Scope} {e : Scope.Entry} {y : Var Γ e} :
    {n : Nat} → {Δ : Scope} → {as : InstanceArgs k Γ Δ} →
      {ts : Args k Γ (List.replicate n ⟨.zero, .zero⟩)} → InstanceArgs.Positive marks head y as →
      ts.Avoids y → InstanceArgs.Positive marks head y (as.withVarying ts)
  | 0, _, _, .nil, h, _ => h
  | _ + 1, Δ, as, .cons B _, h, hts =>
    InstanceArgs.Positive.withVarying (Δ := .var :: Δ) (as := .snoc (e := .var) as B)
      (.absent (e' := .var) h hts.cons_inv.1) hts.cons_inv.2

theorem InstanceArgs.Positive.uniform {marks : Name → Nat → Prop} {head : Nat → Prop}
    {Γ : Scope} {e : Scope.Entry} {y : Var Γ e} :
    (n : Nat) → {Δ : Scope} → {as : InstanceArgs k Γ (Δ.extend n)} →
      InstanceArgs.Positive marks head y as → InstanceArgs.Positive marks head y (as.uniform n)
  | 0, _, _, h => h
  | n + 1, Δ, as, h => by
    have h' := InstanceArgs.Positive.uniform n (Δ := .var :: Δ) h
    unfold InstanceArgs.uniform at h' ⊢
    rw [InstanceArgs.split]
    generalize InstanceArgs.split (Δ := .var :: Δ) n as = q at h'
    obtain ⟨as', bs⟩ := q
    cases as' with
    | snoc as' B =>
      cases h' with
      | positive _ has _ => exact has
      | absent has _ => exact has

/-- The parameters of a scope, renamed, are strictly positive in a variable when the type that they
are the arguments of is in each parameter renamed to this variable. -/
theorem InstanceArgs.Positive.identity_rename {marks : Name → Nat → Prop} {head : Nat → Prop}
    {Γ : Scope} {e : Scope.Entry} {y : Var Γ e} :
    (Δ : Scope) → (α : Ren Γ Δ) →
      (∀ {a : Scope.Entry} (z : Var Δ a), (α z).level = y.level → head z.level) →
        InstanceArgs.Positive marks head y ((InstanceArgs.identity (k := k) Δ).rename α)
  | [], _, _ => .nil
  | e₀ :: Δ, α, h => by
    have ih := InstanceArgs.Positive.identity_rename (marks := marks) (y := y) Δ
      (fun z => α (.succ z)) (fun z hz => h (.succ z) hz)
    rw [InstanceArgs.identity, InstanceArgs.rename, Var.eta_rename,
      InstanceArgs.rename_rename_of (α₁ := α) (α₂ := Ren.weaken) (α₃ := fun z => α (.succ z))
        fun _ => rfl]
    by_cases hl : (α (.zero : Var (e₀ :: Δ) e₀)).level = y.level
    · refine .positive (h .zero hl) ih ?_
      generalize α (.zero : Var (e₀ :: Δ) e₀) = y₀ at hl
      cases Var.eq_of_level y₀ y hl
      exact .var (.of_liftN _ ⟨Args.bound _, (Args.bound_rename _ _).symm⟩)
    · refine .absent ih (.of_var (by rwa [Var.level_weakenN, Var.level_weakenN])
        (.of_liftN _ ⟨Args.bound _, (Args.bound_rename _ _).symm⟩))

end Sic.Core
