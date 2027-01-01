module

public import Sic.Core.Syntax

/-!
# Substitution

This module defines the substitutions of annex 09 of RFC 36: the substitutions of the first order,
among them the substitution `B[t̄ / Θ]` of the arguments of a telescope for its variables, the
substitutions of the second order, which replace each application `X[t̄]` by `B[t̄ / x̄]` where
`x̄. B` is the abstraction given to `X`, among them the substitution `[ā / Δ]` of the arguments of
an instance for its parameters and the substitution `[ā / Δ, t.T / d̄₁]`, which also gives the
destructors before a destructor the observations of a term by them, and the instantiation
`[l̄' / l̄]` of the level variables; the entries of the contexts, `x : A ∈ Γ` and `X : (Θ ⊢ A) ∈ Γ`,
give the types of the variables weakened to the scope of the context.

A substitution of the second order replaces a second-order variable by an abstraction, so that it
substitutes the arguments of each application in the abstraction, which is not a subterm of the
term.
It is therefore built on a substitution of the first order, `subst₀`, which replaces each variable
`x : A` by a term and each second-order variable by a second-order variable of the same entry, and
which recurses on the term alone.
The RFC names the variables, so that a substitution of the first order leaves the second-order
variables, whatever their telescopes are; with de Bruijn indices, it renames them, as the lifts
under binders need.
The modules of `Sic/Core/Substitution/` give the composition of the renamings and of the
substitutions of both orders, the closed substitutions, the laws of the instantiation of the levels
and the substitutions that the rules build.

ADE substitute terms for variables of the first order only, in `Definition/Untyped.agda`.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Renamings

A renaming gives each variable of a scope a variable of another scope with the same entry, and
renames every part of the syntax under the variables that it binds. -/

/-- A renaming of the scope `Δ` in the scope `Γ`, which keeps the entry of each variable.

ADE: [`Wk`][ADE], in `Definition/Untyped/NotParametrised.agda`. -/
abbrev Ren (Γ Δ : Scope) : Type := ∀ {e : Scope.Entry}, Var Δ e → Var Γ e

namespace Ren

/-- The renaming `α` under a new entry. -/
def lift {Γ Δ : Scope} {e : Scope.Entry} (α : Ren Γ Δ) : Ren (e :: Γ) (e :: Δ) := fun x =>
  match x with
  | .zero => .zero
  | .succ x => .succ (α x)

/-- The renaming `α` under `n` new variables. -/
def liftN {Γ Δ : Scope} : (n : Nat) → Ren Γ Δ → Ren (Γ.extend n) (Δ.extend n)
  | 0, α => α
  | n + 1, α => liftN n (lift α)

/-- The renaming that skips a new entry. -/
def weaken {Γ : Scope} {e : Scope.Entry} : Ren (e :: Γ) Γ := fun x => .succ x

end Ren

/-- The variable `x` in the scope extended by `n` new variables. -/
def Var.weakenN {Γ : Scope} {e : Scope.Entry} : (n : Nat) → Var Γ e → Var (Γ.extend n) e
  | 0, x => x
  | n + 1, x => Var.weakenN n (.succ x)

/-- The renaming that skips `n` new variables. -/
def Ren.weakenN {Γ : Scope} (n : Nat) : Ren (Γ.extend n) Γ := fun x => x.weakenN n

/-- The last of `n + 1` new variables of the scope `Γ`. -/
def Var.top {Γ : Scope} : (n : Nat) → Var (Γ.extend (n + 1)) .var
  | 0 => .zero
  | n + 1 => Var.top (Γ := .var :: Γ) n

/-- The renaming that skips the last of `n + 1` new variables. -/
def Ren.weakenTop {Γ : Scope} : (n : Nat) → Ren (Γ.extend (n + 1)) (Γ.extend n)
  | 0 => Ren.weaken
  | n + 1 => Ren.weakenTop (Γ := .var :: Γ) n

/-- The renaming that keeps each variable of the scope `Γ` extended by `m + n` variables in the
scope `Γ` extended by `n` variables, then by `m`: both scopes are `Γ` with the same new variables,
which `Scope.extend` adds one at a time, so that only the representation of the variables needs it.
-/
def Ren.extendAdd {Γ : Scope} (m : Nat) : (n : Nat) → Ren ((Γ.extend n).extend m) (Γ.extend (m + n))
  | 0 => fun x => x
  | n + 1 => Ren.extendAdd (Γ := .var :: Γ) m n

mutual

/-- The term `t` renamed by `α`.

ADE: [`wk`][ADE], in `Definition/Untyped.agda`. -/
def Term.rename {Γ Δ : Scope} (α : Ren Γ Δ) : Term k Δ → Term k Γ
  | .var x ts => .var (α x) (ts.rename α)
  | .sort κ => .sort κ
  | .const c qs ls ps => .const c qs ls ps
  | .inst D qs ls ps as => .inst D qs ls ps (as.rename α)
  | .ctor D qs ls ps as c ts => .ctor D qs ls ps (as.rename α) c (ts.rename α)
  | .recursor r ς χ D qs ls ps as t κ Cs us =>
    .recursor r ς χ D qs ls ps (as.rename α) (t.rename α) κ (Cs.rename α) (us.rename α)
  | .obs D qs ls ps as t d bs => .obs D qs ls ps (as.rename α) (t.rename α) d (bs.rename α)
  | .corec r D qs ls ps as ss Ss vs =>
    .corec r D qs ls ps (as.rename α) (ss.rename α) (Ss.rename α) (vs.rename α)
  | .equality s l A t u => .equality s l (A.rename α) (t.rename α) (u.rename α)
  | .refl s l A t => .refl s l (A.rename α) (t.rename α)
  | .transp A t₁ t₂ C κ t u =>
    .transp (A.rename α) (t₁.rename α) (t₂.rename α) (C.rename (Ren.liftN 1 α)) κ (t.rename α)
      (u.rename α)
  | .propExt l A B t u =>
    .propExt l (A.rename α) (B.rename α) (t.rename (Ren.liftN 1 α)) (u.rename (Ren.liftN 1 α))
  | .proj ζ T₁ T₂ t ts => .proj ζ (T₁.rename α) (T₂.rename α) (t.rename α) (ts.rename α)
  | .coind D qs ls ps as t₁ t₂ n As t gs =>
    .coind D qs ls ps (as.rename α) (t₁.rename α) (t₂.rename α) n
      (As.rename (Ren.liftN 2 (Ren.liftN n α))) (t.rename α) (gs.rename α)

/-- The arguments `t̄` renamed by `α`. -/
def Args.rename {Γ Δ : Scope} {a : List Parameter} (α : Ren Γ Δ) : Args k Δ a → Args k Γ a
  | .nil => .nil
  | .cons t ts => .cons (t.rename α) (ts.rename α)

/-- The arguments `ā` renamed by `α`, under the variables of each abstraction. -/
def InstanceArgs.rename {Γ Δ Ξ : Scope} (α : Ren Γ Δ) : InstanceArgs k Δ Ξ → InstanceArgs k Γ Ξ
  | .nil => .nil
  | .snoc as B => .snoc (as.rename α) (B.rename (Ren.liftN _ α))

/-- The terms `t̄` renamed by `α`. -/
def Terms.rename {Γ Δ : Scope} (α : Ren Γ Δ) : Terms k Δ → Terms k Γ
  | .nil => .nil
  | .cons t ts => .cons (t.rename α) (ts.rename α)

/-- The motives `C̄` renamed by `α`, under the variables of each motive. -/
def Motives.rename {Γ Δ : Scope} (α : Ren Γ Δ) : Motives k Δ → Motives k Γ
  | .nil => .nil
  | .cons n C Cs => .cons n (C.rename (Ren.liftN 1 (Ren.liftN n α))) (Cs.rename α)

/-- The branches `ū` renamed by `α`, under the variables of each branch. -/
def Branches.rename {Γ Δ : Scope} (α : Ren Γ Δ) : Branches k Δ → Branches k Γ
  | .nil => .nil
  | .cons v n m es u us =>
    .cons v n m es (u.rename (Ren.liftN m (Ren.liftN n (Ren.liftN v α)))) (us.rename α)

/-- The telescope `Θ` renamed by `α`. -/
def Telescope.rename {Γ Δ : Scope} {ps : List Parameter} (α : Ren Γ Δ) :
    Telescope k Δ ps → Telescope k Γ ps
  | .nil => .nil
  | .cons q p A Θ => .cons q p (A.rename α) (Θ.rename (Ren.lift α))

/-- The states `Θ̄` renamed by `α`, under the variables of each state. -/
def States.rename {Γ Δ : Scope} (α : Ren Γ Δ) : States k Δ → States k Γ
  | .nil => .nil
  | .cons n S κs Ss => .cons n (S.rename (Ren.liftN _ α)) κs (Ss.rename α)

/-- The branches `ḡ` of the destructors renamed by `α`, under the variables of each branch. -/
def DestructorBranches.rename {Γ Δ : Scope} (α : Ren Γ Δ) : DestructorBranches k Δ →
    DestructorBranches k Γ
  | .nil => .nil
  | .cons n m a v vs =>
    .cons n m a (v.rename (Ren.liftN a (Ren.liftN m (Ren.liftN n α)))) (vs.rename α)

end

/-- The arguments `(x₁, …, xₙ)`: the new variables of the scope `Γ.extend n`, in order, for a
telescope whose entries have the parameters `ps`. -/
def Args.bound {Γ : Scope} : (ps : List Parameter) → Args k (Γ.extend ps.length) ps
  | [] => .nil
  | _ :: ps => .cons (.var₀ (Var.weakenN ps.length .zero)) (Args.bound (Γ := .var :: Γ) ps)

/-- `(ā_u, x̄)`: the uniform arguments of the arguments `ā` of an instance whose `n` last parameters
vary, at the new variables `x̄` of the parameters that vary, the instance of the motives, the states
and the branches over these variables. -/
def InstanceArgs.boundVarying {Γ Δ : Scope} (n : Nat) (as : InstanceArgs k Γ (Δ.extend n)) :
    InstanceArgs k (Γ.extend (List.replicate n (⟨.zero, .zero⟩ : Parameter)).length) (Δ.extend n) :=
  ((as.uniform n).rename (Ren.weakenN _)).withVarying (Args.bound _)

/-- `x̄. x[x̄]`: the variable `x` as an abstraction over a variable for each entry of its telescope,
which the identity of the second order gives `x`.
RFC: `\mathsf{identity}_\theta` -/
def Var.eta {Γ : Scope} {e : Scope.Entry} (x : Var Γ e) : Term k (Γ.extend e.params.length) :=
  .var (x.weakenN e.params.length) (Args.bound e.params)

/-- `x̄_Δ`: the parameters `Δ` themselves, as the arguments of an instance in their own scope, each
one an abstraction over its telescope.
RFC: `\mathsf{args}_\Delta` -/
def InstanceArgs.identity : (Δ : Scope) → InstanceArgs k Δ Δ
  | [] => .nil
  | _ :: Δ => .snoc ((InstanceArgs.identity Δ).rename Ren.weaken) (Var.eta .zero)

/-- `D.{s̄; l̄; p̄} ā`: the type `D` of the block of the type declaration `decl` at the instance `ι`
of its sort and grade variables, at its level variables and at the arguments `ā`, the type of a
recursive field when `ā` are the parameters themselves. -/
def TypeDeclaration.blockInstance {Γ : Scope} (decl : TypeDeclaration)
    (ι : Instance decl.sorts decl.grades) (D : Name) (as : InstanceArgs decl.levels Γ decl.scope) :
    Term decl.levels Γ :=
  .inst D (List.ofFn ι.sorts) (List.ofFn Level.var) (List.ofFn ι.grades) as

theorem Term.blockName_rename {Γ Δ : Scope} (names : List Name) (α : Ren Γ Δ) :
    (A : Term k Δ) → (A.rename α).blockName names = A.blockName names
  | .var .. | .sort _ | .const .. | .inst .. | .ctor .. | .recursor .. | .obs .. | .corec ..
  | .equality .. | .refl .. | .transp .. | .propExt .. | .proj .. | .coind .. => rfl

theorem Telescope.recursion_rename {Γ Δ : Scope} (names : List Name) :
    {ps : List Parameter} → (α : Ren Γ Δ) → (Θ : Telescope k Δ ps) →
      (Θ.rename α).recursion names = Θ.recursion names
  | [], _, .nil => rfl
  | _ :: _, α, .cons _ _ A Θ => by
    rw [Telescope.rename, Telescope.recursion, Telescope.recursion, Term.blockName_rename,
      Telescope.recursion_rename names (Ren.lift α) Θ]

/-- The destructors `d̄` renamed by `α`, the arguments and the result of each under the destructors
before it, and the result under its arguments. -/
def Destructors.rename {Γ Δ : Scope} (α : Ren Γ Δ) :
    {ns : List Name} → Destructors k Δ ns → Destructors k Γ ns
  | _, .nil => .nil
  | _, .cons p q ς Θ κs B κ ψ ds =>
    .cons p q ς (Θ.rename α) κs (B.rename (Ren.liftN _ α)) κ ψ (ds.rename (Ren.lift α))

theorem Destructors.recursion_rename {Γ Δ : Scope} (names : List Name) :
    {ns : List Name} → (α : Ren Γ Δ) → (ds : Destructors k Δ ns) →
      (ds.rename α).recursion names = ds.recursion names
  | _, _, .nil => rfl
  | _, α, .cons _ _ _ _ _ B _ _ ds => by
    rw [Destructors.rename, Destructors.recursion, Destructors.recursion, Term.blockName_rename,
      Destructors.recursion_rename names (Ren.lift α) ds]

theorem Destructors.grade_rename {Γ Δ : Scope} (d : Name) :
    {ns : List Name} → (α : Ren Γ Δ) → (ds : Destructors k Δ ns) →
      (ds.rename α).grade d = ds.grade d
  | _, _, .nil => rfl
  | _, α, .cons _ _ _ _ _ _ _ _ ds => by
    rw [Destructors.rename, Destructors.grade, Destructors.grade,
      Destructors.grade_rename d (Ren.lift α) ds]

theorem Destructors.resultSort_rename {Γ Δ : Scope} (d : Name) :
    {ns : List Name} → (α : Ren Γ Δ) → (ds : Destructors k Δ ns) →
      (ds.rename α).resultSort d = ds.resultSort d
  | _, _, .nil => rfl
  | _, α, .cons _ _ _ _ _ _ _ _ ds => by
    rw [Destructors.rename, Destructors.resultSort, Destructors.resultSort,
      Destructors.resultSort_rename d (Ren.lift α) ds]

/-! ## Substitutions of the First Order

A substitution of the first order gives each variable a variable with the same entry, or a term for
a variable, and substitutes every part of the syntax under the variables that it binds. -/

/-- What a substitution of the first order gives a variable whose entry is `e`. -/
inductive Val (k : Nat) (Γ : Scope) : Scope.Entry → Type where
  /-- A variable. -/
  | var {e : Scope.Entry} (x : Var Γ e) : Val k Γ e
  /-- A term, for a variable. -/
  | term (t : Term k Γ) : Val k Γ .var

/-- The value `v` renamed by `α`. -/
def Val.rename {Γ Δ : Scope} {a : Scope.Entry} (α : Ren Γ Δ) : Val k Δ a → Val k Γ a
  | .var x => .var (α x)
  | .term t => .term (t.rename α)

/-- A substitution of the first order of the scope `Δ` in the scope `Γ`.

ADE: [`Subst`][ADE], in `Definition/Untyped.agda`. -/
abbrev Subst₀ (k : Nat) (Γ Δ : Scope) : Type := ∀ {e : Scope.Entry}, Var Δ e → Val k Γ e

namespace Subst₀

/-- The identity, which gives each variable itself.
RFC: `\mathsf{identity}_\sigma` -/
def id {Γ : Scope} : Subst₀ k Γ Γ := fun x => .var x

/-- The substitution `σ` under a new entry. -/
def lift {Γ Δ : Scope} {e : Scope.Entry} (σ : Subst₀ k Γ Δ) : Subst₀ k (e :: Γ) (e :: Δ) :=
  fun x =>
  match x with
  | .zero => .var .zero
  | .succ x => (σ x).rename Ren.weaken

/-- The substitution `σ` under `n` new variables. -/
def liftN {Γ Δ : Scope} : (n : Nat) → Subst₀ k Γ Δ → Subst₀ k (Γ.extend n) (Δ.extend n)
  | 0, σ => σ
  | n + 1, σ => liftN n (lift σ)

/-- `[t / x]`: the substitution of `t` for the last variable, which gives each other variable
itself.
RFC: `\mathsf{single}_\sigma`

ADE: [`sgSubst`][ADE], in `Definition/Untyped.agda`. -/
def single {Γ : Scope} (t : Term k Γ) : Subst₀ k Γ (.var :: Γ) := fun x =>
  match x with
  | .zero => .term t
  | .succ x => .var x

end Subst₀

mutual

/-- The term `t` substituted by `σ`.
RFC: `\mathsf{subst}_\sigma.t`

ADE: [`_[_]`][ADE], in `Definition/Untyped.agda`. -/
def Term.subst₀ {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) : Term k Δ → Term k Γ
  | .var x ts =>
    match σ x, ts.subst₀ σ with
    | .var y, us => .var y us
    | .term t, _ => t
  | .sort κ => .sort κ
  | .const c qs ls ps => .const c qs ls ps
  | .inst D qs ls ps as => .inst D qs ls ps (as.subst₀ σ)
  | .ctor D qs ls ps as c ts => .ctor D qs ls ps (as.subst₀ σ) c (ts.subst₀ σ)
  | .recursor r ς χ D qs ls ps as t κ Cs us =>
    .recursor r ς χ D qs ls ps (as.subst₀ σ) (t.subst₀ σ) κ (Cs.subst₀ σ) (us.subst₀ σ)
  | .obs D qs ls ps as t d bs => .obs D qs ls ps (as.subst₀ σ) (t.subst₀ σ) d (bs.subst₀ σ)
  | .corec r D qs ls ps as ss Ss vs =>
    .corec r D qs ls ps (as.subst₀ σ) (ss.subst₀ σ) (Ss.subst₀ σ) (vs.subst₀ σ)
  | .equality s l A t u => .equality s l (A.subst₀ σ) (t.subst₀ σ) (u.subst₀ σ)
  | .refl s l A t => .refl s l (A.subst₀ σ) (t.subst₀ σ)
  | .transp A t₁ t₂ C κ t u =>
    .transp (A.subst₀ σ) (t₁.subst₀ σ) (t₂.subst₀ σ) (C.subst₀ (Subst₀.liftN 1 σ)) κ
      (t.subst₀ σ) (u.subst₀ σ)
  | .propExt l A B t u =>
    .propExt l (A.subst₀ σ) (B.subst₀ σ) (t.subst₀ (Subst₀.liftN 1 σ)) (u.subst₀ (Subst₀.liftN 1 σ))
  | .proj ζ T₁ T₂ t ts => .proj ζ (T₁.subst₀ σ) (T₂.subst₀ σ) (t.subst₀ σ) (ts.subst₀ σ)
  | .coind D qs ls ps as t₁ t₂ n As t gs =>
    .coind D qs ls ps (as.subst₀ σ) (t₁.subst₀ σ) (t₂.subst₀ σ) n
      (As.subst₀ (Subst₀.liftN 2 (Subst₀.liftN n σ))) (t.subst₀ σ) (gs.subst₀ σ)

/-- The arguments `t̄` substituted by `σ`.
RFC: `\mathsf{subst}_\sigma.\bar t` -/
def Args.subst₀ {Γ Δ : Scope} {a : List Parameter} (σ : Subst₀ k Γ Δ) : Args k Δ a → Args k Γ a
  | .nil => .nil
  | .cons t ts => .cons (t.subst₀ σ) (ts.subst₀ σ)

/-- The arguments `ā` substituted by `σ`, under the variables of each abstraction.
RFC: `\mathsf{subst}_\sigma.\bar a` -/
def InstanceArgs.subst₀ {Γ Δ Ξ : Scope} (σ : Subst₀ k Γ Δ) :
    InstanceArgs k Δ Ξ → InstanceArgs k Γ Ξ
  | .nil => .nil
  | .snoc as B => .snoc (as.subst₀ σ) (B.subst₀ (Subst₀.liftN _ σ))

/-- The terms `t̄` substituted by `σ`.
RFC: `\mathsf{subst}_\sigma.\bar t` -/
def Terms.subst₀ {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) : Terms k Δ → Terms k Γ
  | .nil => .nil
  | .cons t ts => .cons (t.subst₀ σ) (ts.subst₀ σ)

/-- The motives `C̄` substituted by `σ`, under the variables of each motive.
RFC: `\mathsf{subst}_\sigma.\bar C` -/
def Motives.subst₀ {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) : Motives k Δ → Motives k Γ
  | .nil => .nil
  | .cons n C Cs => .cons n (C.subst₀ (Subst₀.liftN 1 (Subst₀.liftN n σ))) (Cs.subst₀ σ)

/-- The branches `ū` substituted by `σ`, under the variables of each branch.
RFC: `\mathsf{subst}_\sigma.\bar u` -/
def Branches.subst₀ {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) : Branches k Δ → Branches k Γ
  | .nil => .nil
  | .cons v n m es u us =>
    .cons v n m es (u.subst₀ (Subst₀.liftN m (Subst₀.liftN n (Subst₀.liftN v σ)))) (us.subst₀ σ)

/-- `Θ[σ]`: the telescope `Θ` substituted by `σ`.
RFC: `\mathsf{subst}_\sigma.\Theta` -/
def Telescope.subst₀ {Γ Δ : Scope} {ps : List Parameter} (σ : Subst₀ k Γ Δ) :
    Telescope k Δ ps → Telescope k Γ ps
  | .nil => .nil
  | .cons q p A Θ => .cons q p (A.subst₀ σ) (Θ.subst₀ (Subst₀.lift σ))

/-- The states `Θ̄` substituted by `σ`, under the variables of each state.
RFC: `\mathsf{subst}_\sigma.\bar\Theta` -/
def States.subst₀ {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) : States k Δ → States k Γ
  | .nil => .nil
  | .cons n S κs Ss => .cons n (S.subst₀ (Subst₀.liftN _ σ)) κs (Ss.subst₀ σ)

/-- The branches `ḡ` of the destructors substituted by `σ`, under the variables of each branch.
RFC: `\mathsf{subst}_\sigma.\bar g` -/
def DestructorBranches.subst₀ {Γ Δ : Scope} (σ : Subst₀ k Γ Δ) : DestructorBranches k Δ →
    DestructorBranches k Γ
  | .nil => .nil
  | .cons n m a v vs =>
    .cons n m a (v.subst₀ (Subst₀.liftN a (Subst₀.liftN m (Subst₀.liftN n σ)))) (vs.subst₀ σ)

end

/--
`B[t̄ / Θ]`: the term `B`, over the new variables of a telescope, in which the arguments `t̄` are
substituted for these variables, the first one first.
RFC: `\mathsf{subst}_\Theta`
-/
def Term.instantiate {Γ : Scope} :
    {ps : List Parameter} → Term k (Γ.extend ps.length) → Args k Γ ps → Term k Γ
  | [], B, .nil => B
  | _ :: ps, B, .cons t ts =>
    Term.instantiate (B.subst₀ (Subst₀.liftN ps.length (Subst₀.single t))) ts

/-- The types of the entries of the telescope `Θ` at the arguments `t̄`, in order: the type of each
entry, at the arguments of the entries before it. -/
def Telescope.typesAt {Γ : Scope} :
    {ps : List Parameter} → Telescope k Γ ps → Args k Γ ps → Terms k Γ
  | [], .nil, .nil => .nil
  | _ :: _, .cons _ _ A Θ, .cons t ts =>
    .cons A (Telescope.typesAt (Θ.subst₀ (Subst₀.single t)) ts)

/-- `B[t̄ / x̄]`, for the terms `t̄` of the fields of a constructor, which do not carry the
parameters of their entries, when there are as many terms as new variables. -/
def Term.instantiateTerms {Γ : Scope} :
    {n : Nat} → Term k (Γ.extend n) → Terms k Γ → Option (Term k Γ)
  | 0, B, .nil => some B
  | n + 1, B, .cons t ts =>
    Term.instantiateTerms (B.subst₀ (Subst₀.liftN n (Subst₀.single t))) ts
  | _, _, _ => none

/-- `g[t̄ / ȳ, ū / z̄]`, for the branch `g` of a corecursor, over the new variables `ȳ` of a state
and then `z̄` of the arguments of a destructor: the terms `t̄` are substituted for `ȳ` and `ū` for
`z̄`, when there are as many terms as variables, the variables `z̄` first, at the terms `ū` in the
scope of `ȳ`. -/
def Term.instantiateTerms₂ {Γ : Scope} {m a : Nat} (g : Term k ((Γ.extend m).extend a))
    (ts us : Terms k Γ) : Option (Term k Γ) :=
  (g.instantiateTerms (us.rename (Ren.weakenN m))).bind (·.instantiateTerms ts)

/-- `u[b̄ / w̄, t̄ / x̄, ū / ȳ]`, for the branch `u` of a recursor or of a corecursor over the new
variables `w̄` of the parameters that vary, `x̄` of its fields or of its state and `ȳ` of its
recursive results or of the arguments of its destructor: the terms `b̄`, `t̄` and `ū` are
substituted for them, when there are as many terms as variables. -/
def Term.instantiateTerms₃ {Γ : Scope} {v m a : Nat} (u : Term k (((Γ.extend v).extend m).extend a))
    (bs ts us : Terms k Γ) : Option (Term k Γ) :=
  (u.instantiateTerms₂ (ts.rename (Ren.weakenN v)) (us.rename (Ren.weakenN v))).bind
    (·.instantiateTerms bs)

/-- `Θ[b̄ / x̄]`: the telescope `Θ` over `n` new variables, at the terms `b̄`, when there are as
many terms as variables, the first term for the first variable. -/
def Telescope.instantiateTerms {Γ : Scope} {ps : List Parameter} :
    {n : Nat} → Telescope k (Γ.extend n) ps → Terms k Γ → Option (Telescope k Γ ps)
  | 0, Θ, .nil => some Θ
  | n + 1, Θ, .cons t ts =>
    Telescope.instantiateTerms (Θ.subst₀ (Subst₀.liftN n (Subst₀.single t))) ts
  | _, _, _ => none

/-- `C[b̄ / x̄, t / z]`: the motive `C`, over the new variables `x̄` of the parameters that vary,
whose entries have the parameters `ps`, and the term `z` that it eliminates, at the arguments `b̄`
and the term `t`. -/
def Term.motiveAt {Γ : Scope} {ps : List Parameter} (C : Term k ((Γ.extend ps.length).extend 1))
    (bs : Args k Γ ps) (t : Term k Γ) : Term k Γ :=
  (C.subst₀ (Subst₀.single (t.rename (Ren.weakenN ps.length)))).instantiate bs

/-- `A[b̄ / w̄, t₁ / x₁, t₂ / x₂]`: the relation `A`, over the new variables `w̄` of the parameters
that vary, whose entries have the parameters `ps`, and the two terms `x₁` and `x₂` that it relates,
at the arguments `b̄` and the terms `t₁` and `t₂`. -/
def Term.relationAt {Γ : Scope} {ps : List Parameter} (A : Term k ((Γ.extend ps.length).extend 2))
    (bs : Args k Γ ps) (t₁ t₂ : Term k Γ) : Term k Γ :=
  ((A.subst₀ (Subst₀.liftN 1 (Subst₀.single (t₁.rename (Ren.weakenN ps.length))))).subst₀
    (Subst₀.single (t₂.rename (Ren.weakenN ps.length)))).instantiate bs

/-! ## Substitutions of the Second Order

A substitution of the second order gives each variable an abstraction, which it instantiates at the
arguments of each application of the variable. -/

/-- A substitution of the second order of the scope `Δ` in the scope `Γ`, which gives each variable
an abstraction over a variable for each entry of its telescope.
A closed substitution is one in the empty scope, `Subst k [] Δ`, whose abstractions are in the empty
scope extended by their variables.
RFC: `\mathsf{closedness}_\theta` -/
abbrev Subst (k : Nat) (Γ Δ : Scope) : Type :=
  ∀ {e : Scope.Entry}, Var Δ e → Term k (Γ.extend e.params.length)

namespace Subst

/-- The substitution `θ` under a new entry. -/
def lift {Γ Δ : Scope} {e : Scope.Entry} (θ : Subst k Γ Δ) : Subst k (e :: Γ) (e :: Δ) := fun x =>
  match x with
  | .zero => Var.eta .zero
  | .succ x => (θ x).rename (Ren.liftN _ Ren.weaken)

/-- The substitution `θ` under `n` new variables. -/
def liftN {Γ Δ : Scope} : (n : Nat) → Subst k Γ Δ → Subst k (Γ.extend n) (Δ.extend n)
  | 0, θ => θ
  | n + 1, θ => liftN n (lift θ)

end Subst

mutual

/-- The term `t` substituted by `θ`: an application `x[t̄]` becomes `B[t̄' / x̄]`, where `x̄. B` is
what `θ` gives `x`, and `t̄'` are the arguments substituted.
RFC: `\mathsf{subst}_\theta.t` -/
def Term.subst {Γ Δ : Scope} (θ : Subst k Γ Δ) : Term k Δ → Term k Γ
  | .var x ts => (θ x).instantiate (ts.subst θ)
  | .sort κ => .sort κ
  | .const c qs ls ps => .const c qs ls ps
  | .inst D qs ls ps as => .inst D qs ls ps (as.subst θ)
  | .ctor D qs ls ps as c ts => .ctor D qs ls ps (as.subst θ) c (ts.subst θ)
  | .recursor r ς χ D qs ls ps as t κ Cs us =>
    .recursor r ς χ D qs ls ps (as.subst θ) (t.subst θ) κ (Cs.subst θ) (us.subst θ)
  | .obs D qs ls ps as t d bs => .obs D qs ls ps (as.subst θ) (t.subst θ) d (bs.subst θ)
  | .corec r D qs ls ps as ss Ss vs =>
    .corec r D qs ls ps (as.subst θ) (ss.subst θ) (Ss.subst θ) (vs.subst θ)
  | .equality s l A t u => .equality s l (A.subst θ) (t.subst θ) (u.subst θ)
  | .refl s l A t => .refl s l (A.subst θ) (t.subst θ)
  | .transp A t₁ t₂ C κ t u =>
    .transp (A.subst θ) (t₁.subst θ) (t₂.subst θ) (C.subst (Subst.liftN 1 θ)) κ (t.subst θ)
      (u.subst θ)
  | .propExt l A B t u =>
    .propExt l (A.subst θ) (B.subst θ) (t.subst (Subst.liftN 1 θ)) (u.subst (Subst.liftN 1 θ))
  | .proj ζ T₁ T₂ t ts => .proj ζ (T₁.subst θ) (T₂.subst θ) (t.subst θ) (ts.subst θ)
  | .coind D qs ls ps as t₁ t₂ n As t gs =>
    .coind D qs ls ps (as.subst θ) (t₁.subst θ) (t₂.subst θ) n
      (As.subst (Subst.liftN 2 (Subst.liftN n θ)))
      (t.subst θ) (gs.subst θ)

/-- The arguments `t̄` substituted by `θ`.
RFC: `\mathsf{subst}_\theta.\bar t` -/
def Args.subst {Γ Δ : Scope} {a : List Parameter} (θ : Subst k Γ Δ) : Args k Δ a → Args k Γ a
  | .nil => .nil
  | .cons t ts => .cons (t.subst θ) (ts.subst θ)

/-- The arguments `ā` substituted by `θ`, under the variables of each abstraction.
RFC: `\mathsf{subst}_\theta.\bar a` -/
def InstanceArgs.subst {Γ Δ Ξ : Scope} (θ : Subst k Γ Δ) :
    InstanceArgs k Δ Ξ → InstanceArgs k Γ Ξ
  | .nil => .nil
  | .snoc as B => .snoc (as.subst θ) (B.subst (Subst.liftN _ θ))

/-- The terms `t̄` substituted by `θ`.
RFC: `\mathsf{subst}_\theta.\bar t` -/
def Terms.subst {Γ Δ : Scope} (θ : Subst k Γ Δ) : Terms k Δ → Terms k Γ
  | .nil => .nil
  | .cons t ts => .cons (t.subst θ) (ts.subst θ)

/-- The motives `C̄` substituted by `θ`, under the variables of each motive.
RFC: `\mathsf{subst}_\theta.\bar C` -/
def Motives.subst {Γ Δ : Scope} (θ : Subst k Γ Δ) : Motives k Δ → Motives k Γ
  | .nil => .nil
  | .cons n C Cs => .cons n (C.subst (Subst.liftN 1 (Subst.liftN n θ))) (Cs.subst θ)

/-- The branches `ū` substituted by `θ`, under the variables of each branch.
RFC: `\mathsf{subst}_\theta.\bar u` -/
def Branches.subst {Γ Δ : Scope} (θ : Subst k Γ Δ) : Branches k Δ → Branches k Γ
  | .nil => .nil
  | .cons v n m es u us =>
    .cons v n m es (u.subst (Subst.liftN m (Subst.liftN n (Subst.liftN v θ)))) (us.subst θ)

/-- `Θ[θ]`: the telescope `Θ` substituted by `θ`.
RFC: `\mathsf{subst}_\theta.\Theta` -/
def Telescope.subst {Γ Δ : Scope} {ps : List Parameter} (θ : Subst k Γ Δ) :
    Telescope k Δ ps → Telescope k Γ ps
  | .nil => .nil
  | .cons q p A Θ => .cons q p (A.subst θ) (Θ.subst (Subst.lift θ))

/-- The states `Θ̄` substituted by `θ`, under the variables of each state.
RFC: `\mathsf{subst}_\theta.\bar\Theta` -/
def States.subst {Γ Δ : Scope} (θ : Subst k Γ Δ) : States k Δ → States k Γ
  | .nil => .nil
  | .cons n S κs Ss => .cons n (S.subst (Subst.liftN _ θ)) κs (Ss.subst θ)

/-- The branches `ḡ` of the destructors substituted by `θ`, under the variables of each branch.
RFC: `\mathsf{subst}_\theta.\bar g` -/
def DestructorBranches.subst {Γ Δ : Scope} (θ : Subst k Γ Δ) : DestructorBranches k Δ →
    DestructorBranches k Γ
  | .nil => .nil
  | .cons n m a v vs =>
    .cons n m a (v.subst (Subst.liftN a (Subst.liftN m (Subst.liftN n θ)))) (vs.subst θ)

end

/-- `[ā / Δ]`: the substitution that gives each parameter of `Δ` its argument in `ā`.
RFC: `\mathsf{params}_\theta` -/
def InstanceArgs.toSubst {Γ : Scope} : {Δ : Scope} → InstanceArgs k Γ Δ → Subst k Γ Δ
  | _, .snoc _ B, _, .zero => B
  | _, .snoc as _, _, .succ x => as.toSubst x

/-- `(θ, x̄. B)`: the substitution `θ` of the scope `Δ` followed by the abstraction `x̄. B` for a
new entry. -/
def Subst.snoc {Γ Δ : Scope} {e : Scope.Entry} (θ : Subst k Γ Δ)
    (B : Term k (Γ.extend e.params.length)) : Subst k Γ (e :: Δ) := fun x =>
  match x with
  | .zero => B
  | .succ x => θ x

/-- `x̄. t.(T.d)(x̄)`: the observation of the term `t` of the instance `T = D.{s̄; l̄; p̄} ā` by the
destructor `d`, as an abstraction over a variable for each of its arguments, whose parameters are
`ps'`. -/
def Term.observation {Γ Δ : Scope} (D : Name) (qs : List Quality) (ls : List (Level k))
    (ps : List Grade) (as : InstanceArgs k Γ Δ) (t : Term k Γ) (d : Name) (ps' : List Parameter) :
    Term k (Γ.extend ps'.length) :=
  .obs D qs ls ps (as.rename (Ren.weakenN ps'.length)) (t.rename (Ren.weakenN ps'.length)) d
    (Args.bound ps').terms

/-- `[ā / Δ, t.T / d̄₁]`: at the position of a destructor `d` in the destructors
`d̄ = (d̄₁ | d | d̄₂)` of the scope `Δ`, the substitution `θ = [ā / Δ]` of the scope, followed by
the observation `o d' = x̄. t.(T.d')(x̄)` of a term for each destructor `d'` of `d̄₁`, in the scope
of the telescope and of the result of `d`.
RFC: `\mathsf{obs}_\theta` -/
def Destructors.Pos.obsSubst {k' : Nat} {Γ' : Scope} {d : Name} {p q ς : Grade}
    {ps : List Parameter} (o : Name → (ps' : List Parameter) → Term k (Γ'.extend ps'.length)) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → Destructors.Pos d p q ς ds Ξ Θ B ψ → Subst k Γ' Γ →
        Subst k Γ' Ξ
  | _, _, _, _, _, _, _, .here, θ => θ
  | _, _, _, _, _, _, _, .there (d' := d') (ps' := ps') h, θ =>
    h.obsSubst o (Subst.snoc (e := .secondOrder ps' _) θ (o d' ps'))

/-- `[ā / Δ, t.T / d̄₁]`: at the position of a destructor `d` in the destructors
`d̄ = (d̄₁ | d | d̄₂)` of the scope `Δ` of the instance `T = D.{s̄; l̄; p̄} ā`, the substitution
`[ā / Δ]` of the scope, followed by the observation `x̄. t.(T.d')(x̄)` of the term `t` for each
destructor `d'` of `d̄₁`. -/
def Destructors.Pos.obsSubstOf {k' : Nat} {Γ' Δ : Scope} {d : Name} {p q ς : Grade}
    {ps' : List Parameter} {ns : List Name} {ds : Destructors k' Δ ns} {Ξ : Scope}
    {Θ : Telescope k' Ξ ps'} {B : Term k' (Ξ.extend ps'.length)}
    {ψ : ResultOwnership Grade ps'.length} (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (D : Name)
    (qs : List Quality) (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k Γ' Δ)
    (t : Term k Γ') : Subst k Γ' Ξ :=
  hd.obsSubst (t.observation D qs ls ps as) as.toSubst

/-! ## Instantiation of the Level Variables

The instantiation replaces the level variables by levels in every part of the syntax. -/

/-- `l[l̄' / l̄]`: the level `l` in which the level `ls' i` replaces the variable `i`.
RFC: `\mathsf{subst}_l` -/
def Level.subst {k k' : Nat} (ls' : Fin k → Level k') : Level k → Level k'
  | .zero => .zero
  | .succ l => .succ (l.subst ls')
  | .max l₁ l₂ => .max (l₁.subst ls') (l₂.subst ls')
  | .var i => ls' i

/-- The sort `κ` in which the levels `ls'` replace the level variables.
RFC: `\mathsf{inst}_l.\kappa` -/
def Universe.substLevels {k k' : Nat} (ls' : Fin k → Level k') (κ : Universe k) : Universe k' :=
  ⟨κ.quality, κ.level.subst ls'⟩

mutual

/-- `t[l̄' / l̄]`: the term `t` in which the levels `ls'` replace the level variables.
RFC: `\mathsf{inst}_l.t` -/
def Term.substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') : Term k Γ → Term k' Γ
  | .var x ts => .var x (ts.substLevels ls')
  | .sort κ => .sort (κ.substLevels ls')
  | .const c qs ls ps => .const c qs (ls.map (Level.subst ls')) ps
  | .inst D qs ls ps as => .inst D qs (ls.map (Level.subst ls')) ps (as.substLevels ls')
  | .ctor D qs ls ps as c ts =>
    .ctor D qs (ls.map (Level.subst ls')) ps (as.substLevels ls') c (ts.substLevels ls')
  | .recursor r ς χ D qs ls ps as t κ Cs us =>
    .recursor r ς χ D qs (ls.map (Level.subst ls')) ps (as.substLevels ls') (t.substLevels ls')
      (κ.substLevels ls') (Cs.substLevels ls') (us.substLevels ls')
  | .obs D qs ls ps as t d bs =>
    .obs D qs (ls.map (Level.subst ls')) ps (as.substLevels ls') (t.substLevels ls') d
      (bs.substLevels ls')
  | .corec r D qs ls ps as ss Ss vs =>
    .corec r D qs (ls.map (Level.subst ls')) ps (as.substLevels ls') (ss.substLevels ls')
      (Ss.substLevels ls') (vs.substLevels ls')
  | .equality s l A t u =>
    .equality s (Level.subst ls' l) (A.substLevels ls') (t.substLevels ls') (u.substLevels ls')
  | .refl s l A t => .refl s (Level.subst ls' l) (A.substLevels ls') (t.substLevels ls')
  | .transp A t₁ t₂ C κ t u =>
    .transp (A.substLevels ls') (t₁.substLevels ls') (t₂.substLevels ls') (C.substLevels ls')
      (κ.substLevels ls') (t.substLevels ls') (u.substLevels ls')
  | .propExt l A B t u =>
    .propExt (Level.subst ls' l) (A.substLevels ls') (B.substLevels ls') (t.substLevels ls')
      (u.substLevels ls')
  | .proj ζ T₁ T₂ t ts =>
    .proj ζ (T₁.substLevels ls') (T₂.substLevels ls') (t.substLevels ls') (ts.substLevels ls')
  | .coind D qs ls ps as t₁ t₂ n As t gs =>
    .coind D qs (ls.map (Level.subst ls')) ps (as.substLevels ls') (t₁.substLevels ls')
      (t₂.substLevels ls') n (As.substLevels ls') (t.substLevels ls') (gs.substLevels ls')

/-- The arguments `t̄` in which the levels `ls'` replace the level variables.
RFC: `\mathsf{inst}_l.\bar t` -/
def Args.substLevels {k' : Nat} {Γ : Scope} {a : List Parameter} (ls' : Fin k → Level k') :
    Args k Γ a → Args k' Γ a
  | .nil => .nil
  | .cons t ts => .cons (t.substLevels ls') (ts.substLevels ls')

/-- The arguments `ā` in which the levels `ls'` replace the level variables.
RFC: `\mathsf{inst}_l.\bar a` -/
def InstanceArgs.substLevels {k' : Nat} {Γ Δ : Scope} (ls' : Fin k → Level k') :
    InstanceArgs k Γ Δ → InstanceArgs k' Γ Δ
  | .nil => .nil
  | .snoc as B => .snoc (as.substLevels ls') (B.substLevels ls')

/-- The terms `t̄` in which the levels `ls'` replace the level variables.
RFC: `\mathsf{inst}_l.\bar t` -/
def Terms.substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') : Terms k Γ → Terms k' Γ
  | .nil => .nil
  | .cons t ts => .cons (t.substLevels ls') (ts.substLevels ls')

/-- The motives `C̄` in which the levels `ls'` replace the level variables.
RFC: `\mathsf{inst}_l.\bar C` -/
def Motives.substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    Motives k Γ → Motives k' Γ
  | .nil => .nil
  | .cons n C Cs => .cons n (C.substLevels ls') (Cs.substLevels ls')

/-- The branches `ū` in which the levels `ls'` replace the level variables.
RFC: `\mathsf{inst}_l.\bar u` -/
def Branches.substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    Branches k Γ → Branches k' Γ
  | .nil => .nil
  | .cons v n m es u us => .cons v n m es (u.substLevels ls') (us.substLevels ls')

/-- The telescope `Θ` in which the levels `ls'` replace the level variables.
RFC: `\mathsf{inst}_l.\Theta` -/
def Telescope.substLevels {k' : Nat} {Γ : Scope} {ps : List Parameter} (ls' : Fin k → Level k') :
    Telescope k Γ ps → Telescope k' Γ ps
  | .nil => .nil
  | .cons q p A Θ => .cons q p (A.substLevels ls') (Θ.substLevels ls')

/-- The states `Θ̄` in which the levels `ls'` replace the level variables, under the variables of
each state.
RFC: `\mathsf{inst}_l.\bar\Theta` -/
def States.substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') : States k Γ → States k' Γ
  | .nil => .nil
  | .cons n S κs Ss =>
    .cons n (S.substLevels ls') (κs.map (Universe.substLevels ls')) (Ss.substLevels ls')

/-- The branches `ḡ` of the destructors in which the levels `ls'` replace the level variables, under
the variables of each branch.
RFC: `\mathsf{inst}_l.\bar g` -/
def DestructorBranches.substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    DestructorBranches k Γ → DestructorBranches k' Γ
  | .nil => .nil
  | .cons n m a v vs => .cons n m a (v.substLevels ls') (vs.substLevels ls')

end

/-! ## Telescopes and Contexts

A context instantiates its level variables and extends by the entries of a telescope, and a type
declaration gives its sort and the fields of its constructors at an instance. -/

/-- The context `Γ` in which the levels `ls'` replace the level variables.
RFC: `\mathsf{inst}_l.\Gamma` -/
def Context.substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    Context k Γ → Context k' Γ
  | .empty => .empty
  | .var ctx A => .var (ctx.substLevels ls') (A.substLevels ls')
  | .secondOrder ctx Θ A ψ => .secondOrder (ctx.substLevels ls')
      (Θ.substLevels ls') (A.substLevels ls') ψ

/-- `Γ, Θ`: the context `Γ` extended by the entries of the telescope `Θ`, whose grades and
parameters it ignores.
RFC: `\mathsf{append}_\Gamma` -/
def Context.append : {Γ : Scope} → {ps : List Parameter} → Context k Γ → Telescope k Γ ps →
    Context k (Γ.extend ps.length)
  | _, [], ctx, .nil => ctx
  | _, _ :: _, ctx, .cons _ _ A Θ => Context.append (Γ := .var :: _) (ctx.var A) Θ

/-- The number of the entries of a context, those of the telescope of a second-order variable
included. -/
def Context.size {k : Nat} : {Γ : Scope} → Context k Γ → Nat
  | _, .empty => 0
  | _, .var ctx _ => ctx.size + 1
  | _, .secondOrder (ps := ps) ctx _ _ _ => ctx.size + ps.length + 1

/-- `κ[T]`: the sort of the type declaration at the instance `I` of the sort and grade variables and
the levels `ls`.
RFC: `\mathsf{inst}_T` -/
def TypeDeclaration.sortAt (decl : TypeDeclaration) (I : Instance decl.sorts decl.grades)
    (ls : Fin decl.levels → Level k) : Universe k :=
  (decl.sort I).substLevels ls

/-- `Θ_c[T]`: the fields of the constructor `c` at the instance `I` of the sort and grade variables,
the levels `ls` and the arguments `ā` of the parameters, in the scope `Γ` of the arguments.
RFC: `\mathsf{inst}_T` -/
def Constructor.fieldsAt {j g k' : Nat} {Γ Δ : Scope} (c : Constructor j g k' Δ) (I : Instance j g)
    (ls : Fin k' → Level k) (as : InstanceArgs k Γ Δ) : Telescope k Γ (c.params I) :=
  ((c.fields I).substLevels ls).subst as.toSubst

/-- `κ̄_c[T]`: the sorts of the fields of the constructor `c` at the instance `I` of the sort and
grade variables and the levels `ls`.
RFC: `\mathsf{inst}_T` -/
def Constructor.sortsAt {j g k' : Nat} {Δ : Scope} (c : Constructor j g k' Δ) (I : Instance j g)
    (ls : Fin k' → Level k) : List (Universe k) :=
  (c.fieldSorts I).map (Universe.substLevels ls)

section

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
  {d : Name} {p q ς : Grade} {ps' : List Parameter} {ns : List Name}
  {ds : Destructors decl.levels decl.scope ns} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps'}
  {B : Term decl.levels (Ξ.extend ps'.length)} {ψ : ResultOwnership Grade ps'.length}

/-- `Θ`, at the terms `ā` and `u`: the arguments of the destructor `d` at an instance
`D.{s̄; l̄; p̄} ā` of its codata type and at the term `u` of this instance that it observes. -/
def Destructors.Pos.argumentsAt (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (D : Name)
    (hI : decl.AsMany qs ls ps) {Γ : Scope} (as : InstanceArgs k Γ decl.scope) (u : Term k Γ) :
    Telescope k Γ ps' :=
  (Θ.substLevels hI.levelSubst).subst (hd.obsSubstOf D qs ls ps as u)

/-- `B`, at the terms `ā` and `u`: the result of the destructor `d` at an instance
`D.{s̄; l̄; p̄} ā` of its codata type and at the term `u` of this instance that it observes, over
its arguments. -/
def Destructors.Pos.resultAt (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) (D : Name)
    (hI : decl.AsMany qs ls ps) {Γ : Scope} (as : InstanceArgs k Γ decl.scope) (u : Term k Γ) :
    Term k (Γ.extend ps'.length) :=
  (B.substLevels hI.levelSubst).subst (Subst.liftN _ (hd.obsSubstOf D qs ls ps as u))

/-- `κ̄`, at the levels `l̄`: the sorts that the destructor `d` records for its arguments, at an
instance of its codata type. -/
def Destructors.Pos.argumentSortsAt (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (hI : decl.AsMany qs ls ps) : List (Universe k) :=
  hd.argumentSorts.map (Universe.substLevels hI.levelSubst)

/-- `κ_B`, at the levels `l̄`: the sort that the destructor `d` records for its result, at an
instance of its codata type. -/
def Destructors.Pos.sortAt (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ)
    (hI : decl.AsMany qs ls ps) : Universe k :=
  hd.sort.substLevels hI.levelSubst

end

/-- `Δ_nu[ā_u]`: the parameters that vary of the type declaration `decl` at the instance `I` of the
sort and grade variables, the levels `ls` and the uniform arguments of `ā`, the telescope over which
the motives, the states and the branches bind the parameters that vary. -/
def TypeDeclaration.varyingTelescope {Γ : Scope} (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) (ls : Fin decl.levels → Level k)
    (as : InstanceArgs k Γ decl.scope) : Telescope k Γ decl.varyingParams :=
  ((((decl.params I).split decl.varying).2).substLevels ls).subst (as.uniform decl.varying).toSubst

/-! ## Instances of a Type Declaration

A rule reads a type declaration at the qualities, the levels and the grades of an instance, as many
as its variables, which give its parameters, its sort, the parameters that vary and the types of its
block at the parameters that vary. -/

namespace TypeDeclaration.AsMany

variable {decl : TypeDeclaration} {qs : List Quality} {ls : List (Level k)} {ps : List Grade}

/-- `Δ[s̄' / s̄, l̄' / l̄, p̄' / p̄]`: the parameters of the declaration at the instance. -/
abbrev params (hI : decl.AsMany qs ls ps) : Context k decl.scope :=
  (decl.params hI.inst).substLevels hI.levelSubst

/-- `κ[T]`: the sort of the declaration at the instance. -/
abbrev sort (hI : decl.AsMany qs ls ps) : Universe k :=
  decl.sortAt hI.inst hI.levelSubst

/-- `Δ'_nu`: the parameters that vary of the declaration at the instance and at the uniform
arguments of `ā`. -/
abbrev varyingTelescope {Γ : Scope} (hI : decl.AsMany qs ls ps) (as : InstanceArgs k Γ decl.scope) :
    Telescope k Γ decl.varyingParams :=
  decl.varyingTelescope hI.inst hI.levelSubst as

/-- `T_j = D_j.{s̄'; l̄'; p̄'} (ā_u, x̄)`: the type `D` of the block at the instance, at the uniform
arguments of `ā` and at the variables `x̄` of the parameters that vary. -/
abbrev typeAt {Γ : Scope} (_ : decl.AsMany qs ls ps) (D : Name) (as : InstanceArgs k Γ decl.scope) :
    Term k (Γ.extend decl.varyingParams.length) :=
  .inst D qs ls ps (as.boundVarying decl.varying)

/-- The levels of an instance, instantiated, are as many as the level variables. -/
theorem substLevels {k' : Nat} (hI : decl.AsMany qs ls ps) (ls' : Fin k → Level k') :
    decl.AsMany qs (ls.map (Level.subst ls')) ps :=
  ⟨hI.toAsMany, (List.length_map _).trans hI.levels⟩

end TypeDeclaration.AsMany

/-! ## Type Variables of a Block

A nested field is a type over a type variable for each type of the block, a second-order variable
over the parameters that vary, which the abstraction `x̄. D(ā_u, x̄)` of the type `D` replaces. -/

/-- The renaming that skips `n` new entries `e`. -/
def Ren.weakenBy {Γ : Scope} (e : Scope.Entry) : (n : Nat) → Ren (Γ.extendBy e n) Γ
  | 0 => fun x => x
  | n + 1 => fun x => .succ (Ren.weakenBy e n x)

/-- The renaming `α` under `n` new entries `e`. -/
def Ren.liftBy {Γ Δ : Scope} (e : Scope.Entry) :
    (n : Nat) → Ren Γ Δ → Ren (Γ.extendBy e n) (Δ.extendBy e n)
  | 0, α => α
  | n + 1, α => Ren.lift (Ren.liftBy e n α)

/-- `Γ, X̄ : (Θ ⊢ κ)`: the context `Γ` extended by `n` second-order variables over the telescope
`Θ`, each of the sort `κ`, whose results own nothing. -/
def Context.blockVariables {Γ : Scope} {ps : List Parameter} (ctx : Context k Γ)
    (Θ : Telescope k Γ ps) (κ : Universe k) : (n : Nat) → Context k (Γ.extendBy (.family ps) n)
  | 0 => ctx
  | n + 1 =>
    (ctx.blockVariables Θ κ n).secondOrder (Θ.rename (Ren.weakenBy _ n)) (.sort κ)
      ⟨none, fun _ => none⟩

/-- `(θ, x̄. f D̄)`: the substitution `θ` followed by the abstraction `f D` for a new entry `e` for
each name `D` of `names`, the first name for the last entry. -/
def Subst.snocNames {Γ Δ : Scope} {e : Scope.Entry} (θ : Subst k Γ Δ)
    (f : Name → Term k (Γ.extend e.params.length)) :
    (names : List Name) → Subst k Γ (Δ.extendBy e names.length)
  | [] => θ
  | D :: names => Subst.snoc (θ.snocNames f names) (f D)

/-- `[x̄. D̄(ā_u, x̄) / X̄]`: the substitution that keeps each variable of the scope `Γ` and gives
the type variable of each type `D` of the block of the type declaration `decl` the abstraction of
`D`, at the instance `ι` of its sort and grade variables, at its level variables and at the uniform
arguments of `ā`, over the parameters that vary. -/
def TypeDeclaration.blockFamilies {Γ : Scope} (decl : TypeDeclaration)
    (ι : Instance decl.sorts decl.grades) (as : InstanceArgs decl.levels Γ decl.scope) :
    Subst decl.levels Γ (Γ.extendBy (.family decl.varyingParams) decl.names.length) :=
  Subst.snocNames (fun x => Var.eta x)
    (fun D => decl.blockInstance ι D (as.boundVarying decl.varying)) decl.names

/-- The destructors `d̄` in which the levels `ls'` replace the level variables.
RFC: `\mathsf{inst}_l.\bar d` -/
def Destructors.substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    {ns : List Name} → Destructors k Γ ns → Destructors k' Γ ns
  | _, .nil => .nil
  | _, .cons p q ς Θ κs B κ ψ ds =>
    .cons p q ς (Θ.substLevels ls') (κs.map (Universe.substLevels ls')) (B.substLevels ls')
      (κ.substLevels ls') ψ (ds.substLevels ls')

/-- A closed term in the scope `Γ`, which it does not use. -/
def Term.weakenClosed {Γ : Scope} (t : Term k []) : Term k Γ := t.rename fun x => by cases x

/-! ## Entries of Contexts

A context declares each of its variables with its type, and each second-order variable with its
telescope and its type, weakened to the scope of the context. -/

/-- `x : A ∈ Γ`: the variable `x` is declared in the context with the type `A`, weakened to the
scope of the context. -/
inductive Context.VarIn {k : Nat} : {Γ : Scope} → Context k Γ → Var Γ .var → Term k Γ → Prop where
  /-- The last entry.
  RFC: `\in_\Gamma.x` -/
  | zero {Γ : Scope} {ctx : Context k Γ} {A : Term k Γ} :
      VarIn (ctx.var A) .zero (A.rename Ren.weaken)
  /-- An entry before a variable.
  RFC: `\in_\Gamma.x,y` -/
  | succVar {Γ : Scope} {ctx : Context k Γ} {x : Var Γ .var} {A B : Term k Γ} (h : VarIn ctx x A) :
      VarIn (ctx.var B) x.succ (A.rename Ren.weaken)
  /-- An entry before a second-order variable.
  RFC: `\in_\Gamma.x,Y` -/
  | succSecondOrder {Γ : Scope} {ps : List Parameter} {ψ : ResultOwnership Grade ps.length}
      {ctx : Context k Γ}
      {x : Var Γ .var} {A : Term k Γ} {Θ : Telescope k Γ ps} {B : Term k (Γ.extend ps.length)}
      (h : VarIn ctx x A) : VarIn (ctx.secondOrder Θ B ψ) x.succ (A.rename Ren.weaken)

/-- `X : (Θ ⊢ A) ∈ Γ`: the second-order variable `X` is declared in the context with the telescope
`Θ` and the type `A`, weakened to the scope of the context. -/
inductive Context.SecondOrderIn {k : Nat} : {Γ : Scope} → {ps : List Parameter} →
    {ψ : ResultOwnership Grade ps.length} → Context k Γ → Var Γ (.secondOrder ps ψ) →
    Telescope k Γ ps → Term k (Γ.extend ps.length) → Prop where
  /-- The last entry.
  RFC: `\in_\Gamma.X` -/
  | zero {Γ : Scope} {ps : List Parameter} {ψ : ResultOwnership Grade ps.length} {ctx : Context k Γ}
      {Θ : Telescope k Γ ps} {A : Term k (Γ.extend ps.length)} :
      SecondOrderIn (ctx.secondOrder Θ A ψ) .zero (Θ.rename Ren.weaken)
        (A.rename (Ren.liftN _ Ren.weaken))
  /-- An entry before a variable.
  RFC: `\in_\Gamma.X,y` -/
  | succVar {Γ : Scope} {ps : List Parameter} {ψ : ResultOwnership Grade ps.length}
      {ctx : Context k Γ}
      {X : Var Γ (.secondOrder ps ψ)} {Θ : Telescope k Γ ps} {A : Term k (Γ.extend ps.length)}
      {B : Term k Γ} (h : SecondOrderIn ctx X Θ A) :
      SecondOrderIn (ctx.var B) X.succ (Θ.rename Ren.weaken) (A.rename (Ren.liftN _ Ren.weaken))
  /-- An entry before a second-order variable.
  RFC: `\in_\Gamma.X,Y` -/
  | succSecondOrder {Γ : Scope} {ps qs : List Parameter} {ψ : ResultOwnership Grade ps.length}
      {ψ' : ResultOwnership Grade qs.length}
      {ctx : Context k Γ} {X : Var Γ (.secondOrder ps ψ)} {Θ : Telescope k Γ ps}
      {A : Term k (Γ.extend ps.length)} {Θ' : Telescope k Γ qs} {B : Term k (Γ.extend qs.length)}
      (h : SecondOrderIn ctx X Θ A) :
      SecondOrderIn (ctx.secondOrder Θ' B ψ') X.succ (Θ.rename Ren.weaken)
        (A.rename (Ren.liftN _ Ren.weaken))

/-! ## Properties

The renamings and the substitutions of the first order that give each variable itself change
nothing, under the new variables of every abstraction. -/

theorem Ren.lift_id_of {Γ : Scope} {b : Scope.Entry} {α : Ren Γ Γ}
    (h : ∀ {a} (x : Var Γ a), α x = x) :
    ∀ {a} (x : Var (b :: Γ) a), Ren.lift α x = x
  | _, .zero => rfl
  | _, .succ x => congrArg Var.succ (h x)

theorem Ren.liftN_id_of {Γ : Scope} :
    ∀ (n : Nat) {α : Ren Γ Γ}, (∀ {a} (x : Var Γ a), α x = x) →
      ∀ {a} (x : Var (Γ.extend n) a), Ren.liftN n α x = x
  | 0, _, h => h
  | n + 1, _, h => Ren.liftN_id_of (Γ := .var :: Γ) n (Ren.lift_id_of h)

mutual

theorem Term.rename_id_of {Γ : Scope} {α : Ren Γ Γ} (h : ∀ {a} (x : Var Γ a), α x = x) :
    (t : Term k Γ) → t.rename α = t
  | .var x ts => by rw [Term.rename, h x, Args.rename_id_of h ts]
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by rw [Term.rename, InstanceArgs.rename_id_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.rename, InstanceArgs.rename_id_of h as, Terms.rename_id_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.rename, InstanceArgs.rename_id_of h as, Term.rename_id_of h t,
      Motives.rename_id_of h Cs, Branches.rename_id_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.rename, InstanceArgs.rename_id_of h as, Term.rename_id_of h t,
      Terms.rename_id_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.rename, InstanceArgs.rename_id_of h as, Terms.rename_id_of h ss,
      States.rename_id_of h Ss, DestructorBranches.rename_id_of h vs]
  | .equality s l A t u => by
    rw [Term.rename, Term.rename_id_of h A, Term.rename_id_of h t, Term.rename_id_of h u]
  | .refl s l A t => by rw [Term.rename, Term.rename_id_of h A, Term.rename_id_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.rename, Term.rename_id_of h A, Term.rename_id_of h t₁, Term.rename_id_of h t₂,
      Term.rename_id_of (Ren.liftN_id_of _ h) C, Term.rename_id_of h t, Term.rename_id_of h u]
  | .propExt l A B t u => by
    rw [Term.rename, Term.rename_id_of h A, Term.rename_id_of h B,
      Term.rename_id_of (Ren.liftN_id_of _ h) t, Term.rename_id_of (Ren.liftN_id_of _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.rename, Term.rename_id_of h T₁, Term.rename_id_of h T₂, Term.rename_id_of h t,
      Terms.rename_id_of h ts]
  | .coind D qs ls ps as t₁ t₂ n As t gs => by
    rw [Term.rename, InstanceArgs.rename_id_of h as, Term.rename_id_of h t₁,
      Term.rename_id_of h t₂, Terms.rename_id_of (Ren.liftN_id_of _ (Ren.liftN_id_of _ h)) As,
        Term.rename_id_of h t,
      DestructorBranches.rename_id_of h gs]

theorem Args.rename_id_of {Γ : Scope} {a : List Parameter} {α : Ren Γ Γ}
    (h : ∀ {a} (x : Var Γ a), α x = x) :
    (ts : Args k Γ a) → ts.rename α = ts
  | .nil => rfl
  | .cons t ts => by rw [Args.rename, Term.rename_id_of h t, Args.rename_id_of h ts]

theorem InstanceArgs.rename_id_of {Γ Ξ : Scope} {α : Ren Γ Γ} (h : ∀ {a} (x : Var Γ a), α x = x) :
    (as : InstanceArgs k Γ Ξ) → as.rename α = as
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.rename, InstanceArgs.rename_id_of h as,
      Term.rename_id_of (Ren.liftN_id_of _ h) B]

theorem Terms.rename_id_of {Γ : Scope} {α : Ren Γ Γ} (h : ∀ {a} (x : Var Γ a), α x = x) :
    (ts : Terms k Γ) → ts.rename α = ts
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.rename, Terms.rename_id_of h ts, Term.rename_id_of h t]

theorem Motives.rename_id_of {Γ : Scope} {α : Ren Γ Γ} (h : ∀ {a} (x : Var Γ a), α x = x) :
    (Cs : Motives k Γ) → Cs.rename α = Cs
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.rename, Motives.rename_id_of h Cs,
      Term.rename_id_of (Ren.liftN_id_of _ (Ren.liftN_id_of _ h)) C]

theorem Branches.rename_id_of {Γ : Scope} {α : Ren Γ Γ} (h : ∀ {a} (x : Var Γ a), α x = x) :
    (us : Branches k Γ) → us.rename α = us
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.rename, Branches.rename_id_of h us,
      Term.rename_id_of (Ren.liftN_id_of _ (Ren.liftN_id_of _ (Ren.liftN_id_of _ h))) u]

theorem Telescope.rename_id_of {Γ : Scope} {ps : List Parameter}
    {α : Ren Γ Γ} (h : ∀ {a} (x : Var Γ a), α x = x) :
    (Θ : Telescope k Γ ps) → Θ.rename α = Θ
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.rename, Telescope.rename_id_of (Ren.lift_id_of h) Θ, Term.rename_id_of h A]

theorem States.rename_id_of {Γ : Scope} {α : Ren Γ Γ} (h : ∀ {a} (x : Var Γ a), α x = x) :
    (Ss : States k Γ) → Ss.rename α = Ss
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.rename, States.rename_id_of h Ss, Telescope.rename_id_of (Ren.liftN_id_of _ h) S]

theorem DestructorBranches.rename_id_of {Γ : Scope} {α : Ren Γ Γ}
    (h : ∀ {a} (x : Var Γ a), α x = x) :
    (vs : DestructorBranches k Γ) → vs.rename α = vs
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.rename, DestructorBranches.rename_id_of h vs,
      Term.rename_id_of (Ren.liftN_id_of _ (Ren.liftN_id_of _ (Ren.liftN_id_of _ h))) v]

end

theorem Term.rename_id {Γ : Scope} (t : Term k Γ) : t.rename (fun x => x) = t :=
  Term.rename_id_of (fun _ => rfl) t

theorem Destructors.rename_id_of : {Γ : Scope} → {ns : List Name} → {α : Ren Γ Γ} →
    (∀ {a} (x : Var Γ a), α x = x) → (ds : Destructors k Γ ns) → ds.rename α = ds
  | _, _, _, _, .nil => rfl
  | _, _, _, h, .cons p q ς Θ _ B _ ψ ds => by
    rw [Destructors.rename, Telescope.rename_id_of h Θ, Term.rename_id_of (Ren.liftN_id_of _ h) B,
      Destructors.rename_id_of (Ren.lift_id_of h) ds]

theorem Subst₀.lift_id_of {Γ : Scope} {b : Scope.Entry} {σ : Subst₀ k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), σ x = .var x) :
    ∀ {a} (x : Var (b :: Γ) a), Subst₀.lift σ x = .var x
  | _, .zero => rfl
  | _, .succ x => by rw [Subst₀.lift, h x]; rfl

theorem Subst₀.liftN_id_of {Γ : Scope} :
    ∀ (n : Nat) {σ : Subst₀ k Γ Γ}, (∀ {a} (x : Var Γ a), σ x = .var x) →
      ∀ {a} (x : Var (Γ.extend n) a), Subst₀.liftN n σ x = .var x
  | 0, _, h => h
  | n + 1, _, h => Subst₀.liftN_id_of (Γ := .var :: Γ) n (Subst₀.lift_id_of h)

mutual

/-- A substitution of the first order that renames each variable to itself changes no term.
RFC: `\mathsf{id}_\sigma.t` -/
theorem Term.subst₀_id_of {Γ : Scope} {σ : Subst₀ k Γ Γ} (h : ∀ {a} (x : Var Γ a), σ x = .var x) :
    (t : Term k Γ) → t.subst₀ σ = t
  | .var x ts => by unfold Term.subst₀; simp only [h x, Args.subst₀_id_of h ts]
  | .sort _ => rfl
  | .const .. => rfl
  | .inst D qs ls ps as => by rw [Term.subst₀, InstanceArgs.subst₀_id_of h as]
  | .ctor D qs ls ps as c ts => by
    rw [Term.subst₀, InstanceArgs.subst₀_id_of h as, Terms.subst₀_id_of h ts]
  | .recursor r ς χ D qs ls ps as t κ Cs us => by
    rw [Term.subst₀, InstanceArgs.subst₀_id_of h as, Term.subst₀_id_of h t,
      Motives.subst₀_id_of h Cs, Branches.subst₀_id_of h us]
  | .obs D qs ls ps as t d bs => by
    rw [Term.subst₀, InstanceArgs.subst₀_id_of h as, Term.subst₀_id_of h t,
      Terms.subst₀_id_of h bs]
  | .corec r D qs ls ps as ss Ss vs => by
    rw [Term.subst₀, InstanceArgs.subst₀_id_of h as, Terms.subst₀_id_of h ss,
      States.subst₀_id_of h Ss, DestructorBranches.subst₀_id_of h vs]
  | .equality s l A t u => by
    rw [Term.subst₀, Term.subst₀_id_of h A, Term.subst₀_id_of h t, Term.subst₀_id_of h u]
  | .refl s l A t => by rw [Term.subst₀, Term.subst₀_id_of h A, Term.subst₀_id_of h t]
  | .transp A t₁ t₂ C κ t u => by
    rw [Term.subst₀, Term.subst₀_id_of h A, Term.subst₀_id_of h t₁, Term.subst₀_id_of h t₂,
      Term.subst₀_id_of (Subst₀.liftN_id_of _ h) C, Term.subst₀_id_of h t, Term.subst₀_id_of h u]
  | .propExt l A B t u => by
    rw [Term.subst₀, Term.subst₀_id_of h A, Term.subst₀_id_of h B,
      Term.subst₀_id_of (Subst₀.liftN_id_of _ h) t, Term.subst₀_id_of (Subst₀.liftN_id_of _ h) u]
  | .proj ζ T₁ T₂ t ts => by
    rw [Term.subst₀, Term.subst₀_id_of h T₁, Term.subst₀_id_of h T₂, Term.subst₀_id_of h t,
      Terms.subst₀_id_of h ts]
  | .coind D qs ls ps as t₁ t₂ n As t gs => by
    rw [Term.subst₀, InstanceArgs.subst₀_id_of h as, Term.subst₀_id_of h t₁,
      Term.subst₀_id_of h t₂, Terms.subst₀_id_of (Subst₀.liftN_id_of _ (Subst₀.liftN_id_of _ h)) As,
      Term.subst₀_id_of h t, DestructorBranches.subst₀_id_of h gs]

theorem Args.subst₀_id_of {Γ : Scope} {a : List Parameter} {σ : Subst₀ k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), σ x = .var x) : (ts : Args k Γ a) → ts.subst₀ σ = ts
  | .nil => rfl
  | .cons t ts => by rw [Args.subst₀, Term.subst₀_id_of h t, Args.subst₀_id_of h ts]

theorem InstanceArgs.subst₀_id_of {Γ Ξ : Scope} {σ : Subst₀ k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), σ x = .var x) : (as : InstanceArgs k Γ Ξ) → as.subst₀ σ = as
  | .nil => rfl
  | .snoc as B => by
    rw [InstanceArgs.subst₀, InstanceArgs.subst₀_id_of h as,
      Term.subst₀_id_of (Subst₀.liftN_id_of _ h) B]

theorem Terms.subst₀_id_of {Γ : Scope} {σ : Subst₀ k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), σ x = .var x) : (ts : Terms k Γ) → ts.subst₀ σ = ts
  | .nil => rfl
  | .cons t ts => by
    rw [Terms.subst₀, Terms.subst₀_id_of h ts, Term.subst₀_id_of h t]

theorem Motives.subst₀_id_of {Γ : Scope} {σ : Subst₀ k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), σ x = .var x) : (Cs : Motives k Γ) → Cs.subst₀ σ = Cs
  | .nil => rfl
  | .cons n C Cs => by
    rw [Motives.subst₀, Motives.subst₀_id_of h Cs,
      Term.subst₀_id_of (Subst₀.liftN_id_of _ (Subst₀.liftN_id_of _ h)) C]

theorem Branches.subst₀_id_of {Γ : Scope} {σ : Subst₀ k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), σ x = .var x) : (us : Branches k Γ) → us.subst₀ σ = us
  | .nil => rfl
  | .cons v n m es u us => by
    rw [Branches.subst₀, Branches.subst₀_id_of h us,
      Term.subst₀_id_of (Subst₀.liftN_id_of _ (Subst₀.liftN_id_of _ (Subst₀.liftN_id_of _ h))) u]

/-- A substitution of the first order that renames each variable to itself changes no telescope.
RFC: `\mathsf{id}_\sigma.\Theta` -/
theorem Telescope.subst₀_id_of {Γ : Scope} {ps : List Parameter}
    {σ : Subst₀ k Γ Γ} (h : ∀ {a} (x : Var Γ a), σ x = .var x) :
    (Θ : Telescope k Γ ps) → Θ.subst₀ σ = Θ
  | .nil => rfl
  | .cons q p A Θ => by
    rw [Telescope.subst₀, Telescope.subst₀_id_of (Subst₀.lift_id_of h) Θ, Term.subst₀_id_of h A]

theorem States.subst₀_id_of {Γ : Scope} {σ : Subst₀ k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), σ x = .var x) : (Ss : States k Γ) → Ss.subst₀ σ = Ss
  | .nil => rfl
  | .cons n S κs Ss => by
    rw [States.subst₀, States.subst₀_id_of h Ss, Telescope.subst₀_id_of (Subst₀.liftN_id_of _ h) S]

theorem DestructorBranches.subst₀_id_of {Γ : Scope} {σ : Subst₀ k Γ Γ}
    (h : ∀ {a} (x : Var Γ a), σ x = .var x) : (vs : DestructorBranches k Γ) → vs.subst₀ σ = vs
  | .nil => rfl
  | .cons n m a v vs => by
    rw [DestructorBranches.subst₀, DestructorBranches.subst₀_id_of h vs,
      Term.subst₀_id_of (Subst₀.liftN_id_of _ (Subst₀.liftN_id_of _ (Subst₀.liftN_id_of _ h))) v]

end

theorem Term.subst₀_id {Γ : Scope} (t : Term k Γ) : t.subst₀ Subst₀.id = t :=
  Term.subst₀_id_of (fun _ => rfl) t

/-- The value `v` substituted by `σ`. -/
def Val.subst₀ {Γ Δ : Scope} {a : Scope.Entry} (σ : Subst₀ k Γ Δ) : Val k Δ a → Val k Γ a
  | .var x => σ x
  | .term t => .term (t.subst₀ σ)

/-- The application of a value to arguments. -/
def Val.apply {Γ : Scope} {a : Scope.Entry} : Val k Γ a → Args k Γ a.params → Term k Γ
  | .var y, us => .var y us
  | .term t, _ => t

theorem Term.subst₀_var {Γ Δ : Scope} {a : Scope.Entry} (σ : Subst₀ k Γ Δ) (x : Var Δ a)
    (ts : Args k Δ a.params) : (Term.var x ts).subst₀ σ = (σ x).apply (ts.subst₀ σ) := by
  unfold Term.subst₀
  generalize σ x = v
  cases v <;> rfl

/-! ## Parameters That Vary under the Substitutions

The arguments that vary of an instance are split from its uniform arguments, and rejoined to them,
alike before and after a renaming, a substitution or an instantiation of the levels.
The uniform arguments followed by arguments of the parameters that vary give a variable of the
uniform parameters its uniform argument, and the others the argument that varies. -/

theorem InstanceArgs.split_withVarying {Γ : Scope} : {Δ : Scope} → {n : Nat} →
    (as : InstanceArgs k Γ Δ) → (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
    (as.withVarying bs).split n = (as, bs)
  | _, 0, _, .nil => rfl
  | Δ, n + 1, as, .cons B bs => by
    have ih := InstanceArgs.split_withVarying (Δ := .var :: Δ) (n := n) (.snoc (e := .var) as B) bs
    show InstanceArgs.split (n + 1)
      (InstanceArgs.withVarying (Δ := .var :: Δ) (n := n) (.snoc (e := .var) as B) bs) = _
    simp only [InstanceArgs.split, ih]
    rfl

theorem InstanceArgs.uniform_withVarying {Γ Δ : Scope} {n : Nat} (as : InstanceArgs k Γ Δ)
    (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) : (as.withVarying bs).uniform n = as :=
  congrArg Prod.fst (InstanceArgs.split_withVarying as bs)

theorem InstanceArgs.varying_withVarying {Γ Δ : Scope} {n : Nat} (as : InstanceArgs k Γ Δ)
    (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) : (as.withVarying bs).varying n = bs :=
  congrArg Prod.snd (InstanceArgs.split_withVarying as bs)

theorem InstanceArgs.withVarying_split {Γ : Scope} : {Δ : Scope} → (n : Nat) →
    (as : InstanceArgs k Γ (Δ.extend n)) → (as.uniform n).withVarying (as.varying n) = as
  | _, 0, _ => rfl
  | Δ, n + 1, as => by
    have ih := InstanceArgs.withVarying_split (Δ := .var :: Δ) n as
    unfold InstanceArgs.uniform InstanceArgs.varying at ih ⊢
    rw [InstanceArgs.split]
    generalize InstanceArgs.split (Δ := .var :: Δ) n as = p at ih ⊢
    obtain ⟨as₀, bs⟩ := p
    cases as₀ with
    | snoc as' B => exact ih

/-- Two uniform arguments followed by arguments of the parameters that vary give the same
abstraction to a variable below a level under which the uniform arguments agree. -/
theorem InstanceArgs.toSubst_withVarying_of_lt {Γ : Scope} (m : Nat) :
    {Δ : Scope} → {n : Nat} → (as as' : InstanceArgs k Γ Δ) →
      (bs bs' : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      (∀ {e : Scope.Entry} (y : Var Δ e), y.level < m → as.toSubst y = as'.toSubst y) →
      m ≤ Δ.length → ∀ {e : Scope.Entry} (x : Var (Δ.extend n) e), x.level < m →
        (as.withVarying bs).toSubst x = (as'.withVarying bs').toSubst x
  | _, 0, _, _, .nil, .nil, h, _, _, x, hx => h x hx
  | Δ, n + 1, as, as', .cons B bs, .cons B' bs', h, hm, _, x, hx =>
    InstanceArgs.toSubst_withVarying_of_lt m (Δ := .var :: Δ) (.snoc (e := .var) as B)
      (.snoc (e := .var) as' B') bs bs'
      (fun y hy => match y, hy with
        | .zero, hy => absurd hy (Nat.not_lt.2 hm)
        | .succ y, hy => h y hy)
      (Nat.le_succ_of_le hm) x hx

/-- Arguments of the parameters that vary after the uniform arguments of `a` give a uniform
parameter the abstraction of `a`. -/
theorem InstanceArgs.toSubst_uniform_withVarying {Γ Δ : Scope} {n : Nat}
    (a : InstanceArgs k Γ (Δ.extend n)) (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩))
    {e : Scope.Entry} (y : Var (Δ.extend n) e) (hy : y.level < Δ.length) :
    ((a.uniform n).withVarying bs).toSubst y = a.toSubst y :=
  (InstanceArgs.toSubst_withVarying_of_lt Δ.length (a.uniform n) (a.uniform n) bs (a.varying n)
    (fun _ _ => rfl) (Nat.le_refl _) y hy).trans
    (congrArg (fun a' => InstanceArgs.toSubst a' y) (InstanceArgs.withVarying_split n a))

/-- Two uniform arguments followed by the same arguments of the parameters that vary give the same
abstraction to a variable from a level from which the uniform arguments agree. -/
theorem InstanceArgs.toSubst_withVarying_of_le {Γ : Scope} (m : Nat) :
    {Δ : Scope} → {n : Nat} → (as as' : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      (∀ {e : Scope.Entry} (y : Var Δ e), m ≤ y.level → as.toSubst y = as'.toSubst y) →
      ∀ {e : Scope.Entry} (x : Var (Δ.extend n) e), m ≤ x.level →
        (as.withVarying bs).toSubst x = (as'.withVarying bs).toSubst x
  | _, 0, _, _, .nil, h, _, x, hx => h x hx
  | Δ, n + 1, as, as', .cons B bs, h, _, x, hx =>
    InstanceArgs.toSubst_withVarying_of_le m (Δ := .var :: Δ) (.snoc (e := .var) as B)
      (.snoc (e := .var) as' B) bs
      (fun y hy => match y, hy with
        | .zero, _ => rfl
        | .succ y, hy => h y hy) x hx

theorem InstanceArgs.toSubst_withVarying_weakenN {Γ : Scope} :
    {Δ : Scope} → {n : Nat} → (as : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) → ∀ {a} (x : Var Δ a),
        (as.withVarying bs).toSubst (x.weakenN n) = as.toSubst x
  | _, 0, _, .nil, _, _ => rfl
  | Δ, n + 1, as, .cons B bs, _, x =>
    InstanceArgs.toSubst_withVarying_weakenN (Δ := .var :: Δ) (.snoc (e := .var) as B) bs x.succ

theorem InstanceArgs.uniform_toSubst {Γ Δ : Scope} (n : Nat) (as : InstanceArgs k Γ (Δ.extend n))
    {a : Scope.Entry} (x : Var Δ a) : (as.uniform n).toSubst x = as.toSubst (x.weakenN n) := by
  conv => rhs; rw [← InstanceArgs.withVarying_split n as]
  exact (InstanceArgs.toSubst_withVarying_weakenN _ _ x).symm

/-- Arguments that agree with the uniform arguments `ā` through the renaming `β` of their scopes,
followed by the arguments `b̄` that vary renamed by `α`, agree with `ā` followed by `b̄` through `β`
under the variables that vary. -/
theorem InstanceArgs.toSubst_withVarying_liftN {Γ' Γ : Scope} (α : Ren Γ' Γ) :
    {Δ₁ Δ : Scope} → {n : Nat} → {β : Ren Δ₁ Δ} → {as₁ : InstanceArgs k Γ' Δ₁} →
      {as : InstanceArgs k Γ Δ} →
      (∀ {a} (x : Var Δ a), as₁.toSubst (β x) = (as.toSubst x).rename
        (Ren.liftN a.params.length α)) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      ∀ {a} (x : Var (Δ.extend n) a), (as₁.withVarying (bs.rename α)).toSubst (Ren.liftN n β x) =
        ((as.withVarying bs).toSubst x).rename (Ren.liftN a.params.length α)
  | _, _, 0, _, _, _, hc, .nil, _, x => hc x
  | _, _, n + 1, β, as₁, as, hc, .cons b bs, _, x =>
    InstanceArgs.toSubst_withVarying_liftN α (n := n) (β := Ren.lift β)
      (as₁ := .snoc (e := .var) as₁ (b.rename α)) (as := .snoc (e := .var) as b)
      (fun y => match y with
        | .zero => rfl
        | .succ y => hc y) bs x

/-- The arguments of an instance at the new variables of its parameters that vary read only its
uniform arguments. -/
theorem InstanceArgs.boundVarying_of_uniform {Γ Δ : Scope} {n : Nat}
    {as as' : InstanceArgs k Γ (Δ.extend n)} (h : as.uniform n = as'.uniform n) :
    as.boundVarying n = as'.boundVarying n := by
  unfold InstanceArgs.boundVarying
  rw [h]

/-- The telescope of the parameters that vary reads only the uniform arguments. -/
theorem TypeDeclaration.varyingTelescope_of_uniform {Γ : Scope} (decl : TypeDeclaration)
    (I : Instance decl.sorts decl.grades) (ls : Fin decl.levels → Level k)
    {as as' : InstanceArgs k Γ decl.scope}
      (h : as.uniform decl.varying = as'.uniform decl.varying) :
    decl.varyingTelescope I ls as = decl.varyingTelescope I ls as' := by
  unfold TypeDeclaration.varyingTelescope
  rw [h]

theorem InstanceArgs.withVarying_rename {Γ Γ' : Scope} (α : Ren Γ' Γ) :
    {Δ : Scope} → {n : Nat} → (as : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      (as.withVarying bs).rename α = (as.rename α).withVarying (bs.rename α)
  | _, 0, _, .nil => rfl
  | Δ, n + 1, as, .cons B bs =>
    InstanceArgs.withVarying_rename α (Δ := .var :: Δ) (n := n) (.snoc (e := .var) as B) bs

theorem InstanceArgs.split_rename {Γ Γ' : Scope} (α : Ren Γ' Γ) {Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) :
    (as.rename α).split n = ((as.uniform n).rename α, (as.varying n).rename α) := by
  conv => lhs; rw [← InstanceArgs.withVarying_split n as]
  rw [InstanceArgs.withVarying_rename, InstanceArgs.split_withVarying]

theorem InstanceArgs.withVarying_subst₀ {Γ Γ' : Scope} (σ : Subst₀ k Γ' Γ) :
    {Δ : Scope} → {n : Nat} → (as : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      (as.withVarying bs).subst₀ σ = (as.subst₀ σ).withVarying (bs.subst₀ σ)
  | _, 0, _, .nil => rfl
  | Δ, n + 1, as, .cons B bs =>
    InstanceArgs.withVarying_subst₀ σ (Δ := .var :: Δ) (n := n) (.snoc (e := .var) as B) bs

theorem InstanceArgs.split_subst₀ {Γ Γ' : Scope} (σ : Subst₀ k Γ' Γ) {Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) :
    (as.subst₀ σ).split n = ((as.uniform n).subst₀ σ, (as.varying n).subst₀ σ) := by
  conv => lhs; rw [← InstanceArgs.withVarying_split n as]
  rw [InstanceArgs.withVarying_subst₀, InstanceArgs.split_withVarying]

theorem InstanceArgs.withVarying_subst {Γ Γ' : Scope} (θ : Subst k Γ' Γ) :
    {Δ : Scope} → {n : Nat} → (as : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      (as.withVarying bs).subst θ = (as.subst θ).withVarying (bs.subst θ)
  | _, 0, _, .nil => rfl
  | Δ, n + 1, as, .cons B bs =>
    InstanceArgs.withVarying_subst θ (Δ := .var :: Δ) (n := n) (.snoc (e := .var) as B) bs

theorem InstanceArgs.split_subst {Γ Γ' : Scope} (θ : Subst k Γ' Γ) {Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) :
    (as.subst θ).split n = ((as.uniform n).subst θ, (as.varying n).subst θ) := by
  conv => lhs; rw [← InstanceArgs.withVarying_split n as]
  rw [InstanceArgs.withVarying_subst, InstanceArgs.split_withVarying]

theorem InstanceArgs.withVarying_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    {Δ : Scope} → {n : Nat} → (as : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) →
      (as.withVarying bs).substLevels ls' = (as.substLevels ls').withVarying (bs.substLevels ls')
  | _, 0, _, .nil => rfl
  | Δ, n + 1, as, .cons B bs =>
    InstanceArgs.withVarying_substLevels ls' (Δ := .var :: Δ) (n := n) (.snoc (e := .var) as B) bs

theorem InstanceArgs.split_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k')
    {Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) :
    (as.substLevels ls').split n =
      ((as.uniform n).substLevels ls', (as.varying n).substLevels ls') := by
  conv => lhs; rw [← InstanceArgs.withVarying_split n as]
  rw [InstanceArgs.withVarying_substLevels, InstanceArgs.split_withVarying]

/-- A variable of the scope before `n` new variables skips them and the last of `n + 1`. -/
theorem Ren.weakenTop_weakenN {Γ : Scope} : (n : Nat) → ∀ {e : Scope.Entry} (x : Var Γ e),
    Ren.weakenTop n (x.weakenN n) = x.weakenN (n + 1)
  | 0, _, _ => rfl
  | n + 1, _, x => Ren.weakenTop_weakenN (Γ := .var :: Γ) n x.succ

/-- The arguments `ā, (b̄, t)` give the last variable that varies the term `t`. -/
theorem InstanceArgs.toSubst_snocVarying_top {Γ : Scope} :
    {Δ : Scope} → {n : Nat} → (as : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) → (t : Term k Γ) →
        (as.withVarying (bs.snocVarying t)).toSubst (Var.top n) = t
  | _, 0, _, .nil, _ => rfl
  | Δ, _ + 1, as, .cons B bs, t =>
    InstanceArgs.toSubst_snocVarying_top (Δ := .var :: Δ) (.snoc (e := .var) as B) bs t

/-- The arguments `ā, (b̄, t)` give the other variables what the arguments `ā, b̄` give them. -/
theorem InstanceArgs.toSubst_snocVarying_weakenTop {Γ : Scope} :
    {Δ : Scope} → {n : Nat} → (as : InstanceArgs k Γ Δ) →
      (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) → (t : Term k Γ) →
        ∀ {e : Scope.Entry} (x : Var (Δ.extend n) e),
          (as.withVarying (bs.snocVarying t)).toSubst (Ren.weakenTop n x) =
            (as.withVarying bs).toSubst x
  | _, 0, _, .nil, _, _, _ => rfl
  | Δ, _ + 1, as, .cons B bs, t, _, x =>
    InstanceArgs.toSubst_snocVarying_weakenTop (Δ := .var :: Δ) (.snoc (e := .var) as B) bs t x

theorem Args.snocVarying_rename {Γ Γ' : Scope} (α : Ren Γ' Γ) :
    {n : Nat} → (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) → (t : Term k Γ) →
      (bs.snocVarying t).rename α = (bs.rename α).snocVarying (t.rename α)
  | 0, .nil, _ => rfl
  | _ + 1, .cons _ bs, t => congrArg (Args.cons _) (Args.snocVarying_rename α bs t)

theorem Args.snocVarying_subst₀ {Γ Γ' : Scope} (σ : Subst₀ k Γ' Γ) :
    {n : Nat} → (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) → (t : Term k Γ) →
      (bs.snocVarying t).subst₀ σ = (bs.subst₀ σ).snocVarying (t.subst₀ σ)
  | 0, .nil, _ => rfl
  | _ + 1, .cons _ bs, t => congrArg (Args.cons _) (Args.snocVarying_subst₀ σ bs t)

theorem Args.snocVarying_subst {Γ Γ' : Scope} (θ : Subst k Γ' Γ) :
    {n : Nat} → (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) → (t : Term k Γ) →
      (bs.snocVarying t).subst θ = (bs.subst θ).snocVarying (t.subst θ)
  | 0, .nil, _ => rfl
  | _ + 1, .cons _ bs, t => congrArg (Args.cons _) (Args.snocVarying_subst θ bs t)

theorem Args.snocVarying_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k') :
    {n : Nat} → (bs : Args k Γ (List.replicate n ⟨.zero, .zero⟩)) → (t : Term k Γ) →
      (bs.snocVarying t).substLevels ls' = (bs.substLevels ls').snocVarying (t.substLevels ls')
  | 0, .nil, _ => rfl
  | _ + 1, .cons _ bs, t => congrArg (Args.cons _) (Args.snocVarying_substLevels ls' bs t)

theorem Context.snocVarying_substLevels {k' : Nat} (ls' : Fin k → Level k') :
    {Δ : Scope} → {n : Nat} → (ctx : Context k Δ) →
      (Θ : Telescope k Δ (List.replicate n ⟨.zero, .zero⟩)) → (A : Term k (Δ.extend n)) →
      (ctx.snocVarying Θ A).substLevels ls' =
        (ctx.substLevels ls').snocVarying (Θ.substLevels ls') (A.substLevels ls')
  | _, 0, _, .nil, _ => rfl
  | Δ, n + 1, ctx, .cons _ _ A₀ Θ, A =>
    Context.snocVarying_substLevels ls' (Δ := .var :: Δ) (n := n) (.var ctx A₀) Θ A

theorem Context.split_substLevels {k' : Nat} (ls' : Fin k → Level k') :
    {Δ : Scope} → (n : Nat) → (ctx : Context k (Δ.extend n)) →
      (ctx.substLevels ls').split n =
        ((ctx.split n).1.substLevels ls', (ctx.split n).2.substLevels ls')
  | _, 0, _ => rfl
  | Δ, n + 1, ctx => by
    have ih := Context.split_substLevels ls' (Δ := .var :: Δ) n ctx
    show Context.split (n + 1)
      (Context.substLevels (Γ := Scope.extend (.var :: Δ) n) ls' ctx) = _
    simp only [Context.split, ih]
    generalize Context.split (Δ := .var :: Δ) n ctx = p
    obtain ⟨ctx₀, Θ⟩ := p
    cases ctx₀ with
    | var ctx' A => rfl

theorem InstanceArgs.uniform_rename {Γ Γ' : Scope} (α : Ren Γ' Γ) {Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) : (as.rename α).uniform n = (as.uniform n).rename α :=
  congrArg Prod.fst (InstanceArgs.split_rename α n as)

theorem InstanceArgs.varying_rename {Γ Γ' : Scope} (α : Ren Γ' Γ) {Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) : (as.rename α).varying n = (as.varying n).rename α :=
  congrArg Prod.snd (InstanceArgs.split_rename α n as)

theorem InstanceArgs.uniform_subst₀ {Γ Γ' : Scope} (σ : Subst₀ k Γ' Γ) {Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) : (as.subst₀ σ).uniform n = (as.uniform n).subst₀ σ :=
  congrArg Prod.fst (InstanceArgs.split_subst₀ σ n as)

theorem InstanceArgs.varying_subst₀ {Γ Γ' : Scope} (σ : Subst₀ k Γ' Γ) {Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) : (as.subst₀ σ).varying n = (as.varying n).subst₀ σ :=
  congrArg Prod.snd (InstanceArgs.split_subst₀ σ n as)

theorem InstanceArgs.uniform_subst {Γ Γ' : Scope} (θ : Subst k Γ' Γ) {Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) : (as.subst θ).uniform n = (as.uniform n).subst θ :=
  congrArg Prod.fst (InstanceArgs.split_subst θ n as)

theorem InstanceArgs.varying_subst {Γ Γ' : Scope} (θ : Subst k Γ' Γ) {Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) : (as.subst θ).varying n = (as.varying n).subst θ :=
  congrArg Prod.snd (InstanceArgs.split_subst θ n as)

theorem InstanceArgs.uniform_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k')
    {Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) : (as.substLevels ls').uniform n =
      (as.uniform n).substLevels ls' :=
  congrArg Prod.fst (InstanceArgs.split_substLevels ls' n as)

theorem InstanceArgs.varying_substLevels {k' : Nat} {Γ : Scope} (ls' : Fin k → Level k')
    {Δ : Scope} (n : Nat)
    (as : InstanceArgs k Γ (Δ.extend n)) : (as.substLevels ls').varying n =
      (as.varying n).substLevels ls' :=
  congrArg Prod.snd (InstanceArgs.split_substLevels ls' n as)

end Sic.Core
