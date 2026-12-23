module

public import Sic.Core.Typing.Block
import Sic.Core.Nesting.Reaches
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Resumption.Positions
import Sic.Core.Resumption.Positivity
import Sic.Core.Typing.Induction
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Existence of the Resumption

This module proves that the branch of a destructor of a corecursor has a resumption,
`Term.Resumed`, when the type of its result holds the types of the block below declared types that
have a map, as a well-formed signature checks for a nested destructor.

A type has a resumption at a nesting when each of its instances by a substitution has one, at any
states, branches and term, `Term.Resumable`.
A position has one when its type is an instance.
An instance of a codata type that has a map has one when the arguments of its parameters with a
position have one: the result of each of its destructors is strictly positive in these parameters
below declared types that have a map, and has one by the same property, in the signature before the
type.
The proof is by recursion on the signature, as its well-formedness is, and on the type, as its
nesting is: the instances of a type read only the declared types that the signature checks before
it.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Resumable Types

A type is resumable at a nesting when each of its instances by a substitution has a resumption at
it, so that a substitution keeps it. -/

section

variable (sig : Signature) (names : List Name) (r : Grade) (qs : List Quality)
  (ls : List (Level k)) (ps : List Grade) (κ : Universe k) (χ : Grade)

/-- The type `T` has, at the nesting `λ`, after any substitution, a resumption of any term at any
states and branches, for a corecursor of the grade `r` of the block whose names are `names`, at
the instance `qs`, `ls`, `ps`, of the sort `κ`, with the constant `χ` of the ownership of the
result, in the signature. -/
def Term.Resumable {Γ : Scope} (ν : Nest Position) (T : Term k Γ) : Prop :=
  ∀ (Δ : Scope) (θ : Subst k Δ Γ) (Ss : States k Δ) (gs : DestructorBranches k Δ) (t : Term k Δ),
    ∃ w, Term.Resumed sig names r qs ls ps κ χ Ss gs ν (T.subst θ) t w

/-- Each of the arguments `ā` of an instance is resumable at its nesting in `λ̄`, the last one
first. -/
def InstanceArgs.Resumable : {Γ Δ : Scope} → List (Nest Position) → InstanceArgs k Γ Δ → Prop
  | _, _, ν :: νs, .snoc as B =>
    Term.Resumable sig names r qs ls ps κ χ ν B ∧ InstanceArgs.Resumable νs as
  | _, _, _, _ => True

end

variable {sig : Signature} {names : List Name} {r : Grade} {qs : List Quality}
  {ls : List (Level k)} {ps : List Grade} {κ : Universe k} {χ : Grade}

theorem Term.Resumable.plain {Γ : Scope} (T : Term k Γ) :
    Term.Resumable sig names r qs ls ps κ χ .plain T :=
  fun _ _ _ _ _ => ⟨_, .plain⟩

theorem Term.Resumable.direct_inst {Γ Δ : Scope} (D E : Name) (qs' : List Quality)
    (ls' : List (Level k)) (ps' : List Grade) (as : InstanceArgs k Γ Δ) :
    Term.Resumable sig names r qs ls ps κ χ (.direct (.corec D)) (.inst E qs' ls' ps' as) :=
  fun _ _ _ _ _ => ⟨_, .block (by rw [Term.subst]; trivial)⟩

theorem Term.Resumable.subst {Γ Δ : Scope} {ν : Nest Position} {T : Term k Γ}
    (h : Term.Resumable sig names r qs ls ps κ χ ν T) (θ : Subst k Δ Γ) :
    Term.Resumable sig names r qs ls ps κ χ ν (T.subst θ) := fun _ θ' Ss gs t => by
  rw [Term.subst_subst_of (θ₃ := fun x => (θ x).subst (Subst.liftN _ θ')) (fun _ => rfl)]
  exact h _ _ Ss gs t

theorem Term.Resumable.exists {Γ : Scope} {ν : Nest Position} {T : Term k Γ}
    (h : Term.Resumable sig names r qs ls ps κ χ ν T) (Ss : States k Γ)
    (gs : DestructorBranches k Γ) (t : Term k Γ) :
    ∃ w, Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w := by
  have h' := h _ (fun x => Var.eta x) Ss gs t
  rwa [Term.subst_id_of (fun _ => rfl)] at h'

/-- A type resumable at the constant `χ` of the ownership of the result is resumable at every
other constant. -/
theorem Term.Resumable.regrade {Γ : Scope} {ν : Nest Position} {T : Term k Γ}
    (h : Term.Resumable sig names r qs ls ps κ χ ν T) (χ' : Grade) :
    Term.Resumable sig names r qs ls ps κ χ' ν T := fun Δ θ Ss gs t =>
  let ⟨_, hw⟩ := h Δ θ Ss gs t
  hw.regrade χ'

theorem InstanceArgs.Resumable.regrade (χ' : Grade) :
    {Γ Δ : Scope} → {νs : List (Nest Position)} → {as : InstanceArgs k Γ Δ} →
      InstanceArgs.Resumable sig names r qs ls ps κ χ νs as →
        InstanceArgs.Resumable sig names r qs ls ps κ χ' νs as
  | _, _, [], _, _ | _, _, _ :: _, .nil, _ => trivial
  | _, _, _ :: _, .snoc _ _, h => ⟨h.1.regrade χ', InstanceArgs.Resumable.regrade χ' h.2⟩

theorem Term.Resumable.instancesAt {Γ : Scope} {ν : Nest Position} {T : Term k Γ}
    (h : Term.Resumable sig names r qs ls ps κ χ ν T) : T.InstancesAt ν.source :=
  let ⟨_, hw⟩ := h.exists .nil .nil T
  hw.instancesAt

theorem InstanceArgs.Resumable.instancesAt :
    {Γ Δ : Scope} → {νs : List (Nest Position)} → {as : InstanceArgs k Γ Δ} →
      InstanceArgs.Resumable sig names r qs ls ps κ χ νs as → as.InstancesAt (Nest.sources νs)
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, .nil, _ => trivial
  | _, _, _ :: _, .snoc _ _, h =>
    ⟨Term.Resumable.instancesAt h.1, InstanceArgs.Resumable.instancesAt h.2⟩

theorem InstanceArgs.Resumable.subst {Γ Γ' : Scope} (θ : Subst k Γ' Γ) :
    {Δ : Scope} → {νs : List (Nest Position)} → {as : InstanceArgs k Γ Δ} →
      InstanceArgs.Resumable sig names r qs ls ps κ χ νs as →
        InstanceArgs.Resumable sig names r qs ls ps κ χ νs (as.subst θ)
  | _, [], .nil, _ | _, [], .snoc _ _, _ | _, _ :: _, .nil, _ => trivial
  | _, _ :: _, .snoc _ _, h => ⟨Term.Resumable.subst h.1 _, InstanceArgs.Resumable.subst θ h.2⟩

theorem InstanceArgs.Resumable.toSubst {Γ : Scope} :
    {Δ : Scope} → {νs : List (Nest Position)} → {as : InstanceArgs k Γ Δ} →
      InstanceArgs.Resumable sig names r qs ls ps κ χ νs as → ∀ {e : Scope.Entry} (x : Var Δ e),
        Term.Resumable sig names r qs ls ps κ χ (Nesting.ofArgs νs x) (as.toSubst x)
  | _, [], _, _, _, x => by
    rw [show Nesting.ofArgs [] x = .plain by cases x <;> rfl]
    exact Term.Resumable.plain _
  | _, _ :: _, .snoc _ _, h, _, .zero => h.1
  | _, _ :: _, .snoc _ _, h, _, .succ x => InstanceArgs.Resumable.toSubst h.2 x

/-! ## Strict Positivity at a Destructor

The result of a destructor is strictly positive in the variables of its scope that stand for the
parameters in which the destructors are, and these variables have the nestings of the parameters and
the arguments of the instance. -/

theorem Destructors.Pos.obsSubst_of_nesting {α : Type} {k' : Nat} {Γ' : Scope} {d : Name}
    {p q ς : Grade} {ps' : List Parameter}
    (o : Name → (ps'' : List Parameter) → Term k (Γ'.extend ps''.length)) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps'} → {B : Term k' (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} → (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      (Λ : Nesting α Γ) → (θ : Subst k Γ' Γ) → ∀ {e : Scope.Entry} (z : Var Ξ e),
        hd.nesting @Λ z ≠ .plain → ∃ x : Var Γ e, hd.nesting @Λ z = Λ x ∧ hd.obsSubst o θ z = θ x
  | _, _, _, _, _, _, _, .here, _, _, _, z, _ => ⟨z, rfl, rfl⟩
  | _, _, _, _, _, _, _, .there hd, Λ, θ, _, z, hz => by
    obtain ⟨x, h₁, h₂⟩ := hd.obsSubst_of_nesting o (Nesting.lift @Λ) _ z hz
    cases x with
    | zero => exact absurd h₁ hz
    | succ x => exact ⟨x, h₁, h₂⟩

/-! ## Resumable Instances

The instances of the declared types that have a map are resumable at the nestings of their
arguments, which a well-formed signature gives by recursion on the signature. -/

section

variable (sig : Signature) (names : List Name) (r : Grade) (qs : List Quality)
  (ls : List (Level k)) (ps : List Grade) (κ : Universe k) (χ : Grade)

/-- Every instance of a declared type of the signature `Σ'`, at an admissible instance, that has a
map at the parameters whose arguments have a position, one of which has a position, is resumable at
the nestings of its arguments, one per parameter, when they are. -/
def Signature.InstancesResumable (sig' : Signature) : Prop :=
  ∀ {Γ Δ : Scope} {E : Name} {qs' : List Quality} {ls' : List (Level k)} {ps' : List Grade}
    {as : InstanceArgs k Γ Δ} {νs : List (Nest Position)},
    (∃ (decl : TypeDeclaration) (_ : Δ = decl.scope) (hI : decl.AsMany qs' ls' ps'),
      sig'.HasDeclaredType E decl ∧ decl.constraint hI.inst) →
    νs.length = Δ.length →
    (∀ (e : Scope.Entry) (y : Var Δ e), (Nesting.ofArgs νs y).isPlain = false →
      sig'.HasMapAt E y.level) →
    (∃ (e : Scope.Entry) (y : Var Δ e), (Nesting.ofArgs νs y).isPlain = false) →
    InstanceArgs.Resumable sig names r qs ls ps κ χ νs as →
    Term.Resumable sig names r qs ls ps κ χ (.inst νs) (.inst E qs' ls' ps' as)

end

/-- The instances of a signature resumable at the constant `χ` of the ownership of the result are
resumable at every other constant. -/
theorem Signature.InstancesResumable.regrade {sig' : Signature}
    (h : Signature.InstancesResumable sig names r qs ls ps κ χ sig') (χ' : Grade) :
    Signature.InstancesResumable sig names r qs ls ps κ χ' sig' :=
  fun hhead hlen hmark hne has => (h hhead hlen hmark hne (has.regrade χ)).regrade χ'

/-! ## Resumable Types of a Block

A type that satisfies `Term.InBlock`, whose variables with a position have resumable types at their
nestings, and which is strictly positive in them below the types of the block and the declared types
that have a map, is resumable at the nesting that marks the types of the block, when the instances
of the block at these marks are, and the instances of the declared types that have a map.
The instances of the block may use the nestings of the parameters of the block, which `R` relates
to those of the variables. -/

section

variable {sig' : Signature} {decl : TypeDeclaration} {k' : Nat} {f : Name → Position}
  {R : {Ψ : Scope} → InstanceArgs k' Ψ decl.scope → Nesting Position Ψ → Prop}

mutual

/-- A type `A` that satisfies `Term.InBlock`, strictly positive in the variables whose nestings in
`Λ` have a position, is resumable at its nesting where `f` marks the types of the block, once its
levels are instantiated by `L` and its variables substituted by `φ`, when the images of these
variables are resumable at their nestings, and the instances with a position are. -/
theorem Term.resumable_of
    (hI : Signature.InstancesResumable sig names r qs ls ps κ χ sig') (L : Fin k' → Level k)
    (hR : ∀ {Ψ : Scope} {e₀ : Scope.Entry} {as : InstanceArgs k' Ψ decl.scope}
      {Λ : Nesting Position Ψ}, R as @Λ → R (as.rename (Ren.weaken (e := e₀))) (Nesting.lift @Λ))
    (hf : ∀ {Ψ Γ : Scope} {as : InstanceArgs k' Ψ decl.scope} {Λ : Nesting Position Ψ}
      {φ : Subst k Γ Ψ} {D : Name} {qs' : List Quality} {ls' : List (Level k')} {ps' : List Grade}
      {bs : Args k' Ψ decl.varyingParams}, D ∈ decl.names → decl.AsMany qs' ls' ps' → R as @Λ →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive (sig'.MapsIn decl) x
        (.inst D qs' ls' ps' ((as.uniform decl.varying).withVarying bs))) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        Term.Resumable sig names r qs ls ps κ χ (Λ x) (φ x)) →
      Term.Resumable sig names r qs ls ps κ χ (.direct (f D))
        ((Term.substLevels L (.inst D qs' ls' ps'
          ((as.uniform decl.varying).withVarying bs))).subst φ)) :
    {Ψ Γ : Scope} → (A : Term k' Ψ) → {as : InstanceArgs k' Ψ decl.scope} →
      A.InBlock sig' decl as → (Λ : Nesting Position Ψ) → R as @Λ → (φ : Subst k Γ Ψ) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        Term.Positive (sig'.MapsIn decl) x A) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        Term.Resumable sig names r qs ls ps κ χ (Λ x) (φ x)) →
      Term.Resumable sig names r qs ls ps κ χ (A.nest (Nest.marks decl.names f) @Λ)
        ((A.substLevels L).subst φ)
  | _, _, .var x ts, _, _, Λ, _, φ, _, hφ => by
    by_cases hx : Λ x = .plain
    · rw [Term.nest, hx]
      exact Term.Resumable.plain _
    · rw [Term.nest, Term.substLevels, Term.subst, Term.instantiate_eq_subst₀,
        Term.subst₀_eq_subst]
      exact Term.Resumable.subst (hφ _ x hx) _
  | _, _, .inst E qs' ls' ps' as', as, hA, Λ, hΛ, φ, hpos, hφ => by
    simp only [Term.InBlock] at hA
    rcases hA with ⟨hE, hJ, bs, has⟩ | ⟨hE, hhead, has⟩
    · cases has
      simp only [Term.nest, Nest.marks, hE, ↓reduceIte]
      exact hf hE hJ hΛ hpos hφ
    · have hn : Term.nest (Nest.marks decl.names f) @Λ (.inst E qs' ls' ps' as') =
          Nest.ofArgs (as'.nest (Nest.marks decl.names f) @Λ) := by
        simp only [Term.nest, Nest.marks, hE, ↓reduceIte]
      rw [hn]
      cases hall : (as'.nest (Nest.marks decl.names f) @Λ).all Nest.isPlain with
      | true =>
        simp only [Nest.ofArgs, hall, ↓reduceIte]
        exact Term.Resumable.plain _
      | false =>
        simp only [Nest.ofArgs, hall, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨decl', hΔ, hJ, hD, hadm⟩ := hhead
        have hpos' : ∀ (e : Scope.Entry) (x : Var _ e), Λ x ≠ .plain →
            InstanceArgs.Positive (sig'.MapsIn decl) (sig'.MapsIn decl E) x as' :=
              fun e x hx => (hpos e x hx).inst_args
        rw [Term.substLevels, Term.subst]
        refine hI ⟨decl', hΔ, hJ.substLevels L, hD, hadm⟩
          (InstanceArgs.length_nest _ _ as')
          (fun e y hy => InstanceArgs.InBlock.hasMapAt hE has hpos' y fun h => by
            rw [h] at hy
            exact nomatch hy)
          (InstanceArgs.exists_ofArgs _ as' hall)
          (InstanceArgs.resumable_of hI L hR hf as' has Λ hΛ φ hpos' hφ)
  | _, _, .sort _, _, _, _, _, _, _, _ | _, _, .const .., _, _, _, _, _, _, _
  | _, _, .ctor .., _, _, _, _, _, _, _ | _, _, .recursor .., _, _, _, _, _, _, _
  | _, _, .obs .., _, _, _, _, _, _, _ | _, _, .corec .., _, _, _, _, _, _, _
  | _, _, .equality .., _, _, _, _, _, _, _ | _, _, .refl .., _, _, _, _, _, _, _
  | _, _, .transp .., _, _, _, _, _, _, _ | _, _, .propExt .., _, _, _, _, _, _, _
  | _, _, .coind .., _, _, _, _, _, _, _ => Term.Resumable.plain _
termination_by structural _ _ A => A

/-- The arguments `ā` of an instance of `E` are resumable at their nestings, as `Term.resumable_of`
states of a type. -/
theorem InstanceArgs.resumable_of
    (hI : Signature.InstancesResumable sig names r qs ls ps κ χ sig') (L : Fin k' → Level k)
    (hR : ∀ {Ψ : Scope} {e₀ : Scope.Entry} {as : InstanceArgs k' Ψ decl.scope}
      {Λ : Nesting Position Ψ}, R as @Λ → R (as.rename (Ren.weaken (e := e₀))) (Nesting.lift @Λ))
    (hf : ∀ {Ψ Γ : Scope} {as : InstanceArgs k' Ψ decl.scope} {Λ : Nesting Position Ψ}
      {φ : Subst k Γ Ψ} {D : Name} {qs' : List Quality} {ls' : List (Level k')} {ps' : List Grade}
      {bs : Args k' Ψ decl.varyingParams}, D ∈ decl.names → decl.AsMany qs' ls' ps' → R as @Λ →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive (sig'.MapsIn decl) x
        (.inst D qs' ls' ps' ((as.uniform decl.varying).withVarying bs))) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        Term.Resumable sig names r qs ls ps κ χ (Λ x) (φ x)) →
      Term.Resumable sig names r qs ls ps κ χ (.direct (f D))
        ((Term.substLevels L (.inst D qs' ls' ps'
          ((as.uniform decl.varying).withVarying bs))).subst φ)) {E : Name} :
    {Ψ Γ Δ : Scope} → (as' : InstanceArgs k' Ψ Δ) → {as : InstanceArgs k' Ψ decl.scope} →
      as'.InBlock sig' decl E as → (Λ : Nesting Position Ψ) → R as @Λ → (φ : Subst k Γ Ψ) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        InstanceArgs.Positive (sig'.MapsIn decl) (sig'.MapsIn decl E) x as') →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        Term.Resumable sig names r qs ls ps κ χ (Λ x) (φ x)) →
      InstanceArgs.Resumable sig names r qs ls ps κ χ (as'.nest (Nest.marks decl.names f) @Λ)
        ((as'.substLevels L).subst φ)
  | _, _, _, .nil, _, _, _, _, _, _, _ => by
    rw [InstanceArgs.nest]
    exact trivial
  | _, _, _, .snoc (e := e') as' B, _, has, Λ, hΛ, φ, hpos, hφ => by
    simp only [InstanceArgs.InBlock] at has
    rw [InstanceArgs.nest, InstanceArgs.substLevels, InstanceArgs.subst]
    refine ⟨Term.resumable_of hI L hR hf B has.2.1 (Nesting.liftN _ @Λ)
      (InstanceArgs.liftN_of hR _ hΛ) (Subst.liftN _ φ) (fun e z hz => ?_) (fun e z hz => ?_),
      InstanceArgs.resumable_of hI L hR hf as' has.2.2 Λ hΛ φ
        (fun e x hx => (hpos e x hx).snoc_inv.1) hφ⟩
    · obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      exact (hpos e x hx).snoc_inv.2
    · obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      rw [Nesting.liftN_weakenN, Subst.liftN_weakenN, Term.rename_eq_subst]
      exact Term.Resumable.subst (hφ e x hx) _
termination_by structural _ _ _ as' => as'

end

/-- A type that satisfies `Term.InBlock` is resumable as `Term.resumable_of` states, at the marks of
the types of the block in the corecursor of the block, whose positions are instances. -/
theorem Term.resumable_corec (hI : Signature.InstancesResumable sig names r qs ls ps κ χ sig')
    (L : Fin k' → Level k) {Ψ Γ : Scope} (A : Term k' Ψ) {as : InstanceArgs k' Ψ decl.scope}
    (hA : A.InBlock sig' decl as) (Λ : Nesting Position Ψ) (φ : Subst k Γ Ψ)
    (hpos : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
      Term.Positive (sig'.MapsIn decl) x A)
    (hφ : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
      Term.Resumable sig names r qs ls ps κ χ (Λ x) (φ x)) :
    Term.Resumable sig names r qs ls ps κ χ (A.nest (Nest.marks decl.names .corec) @Λ)
      ((A.substLevels L).subst φ) :=
  Term.resumable_of (R := fun _ _ => True) hI L (fun _ => trivial)
    (fun _ _ _ _ _ => by
      rw [Term.substLevels, Term.subst]
      exact Term.Resumable.direct_inst _ _ _ _ _ _) A hA Λ trivial φ hpos hφ

end

/-! ## Fields of a Data Type

The fields of a constructor of a block of data types none of whose fields is nested have terms that
rebuild them from any terms of their types and any recursive results, at the nestings of the
arguments of an instance: a field without position is kept, a field with a position is resumable
as a type is, and the instance of a recursive field has the nestings of the arguments, since its
uniform arguments are the parameters themselves and the types of the block are strictly positive in
none of the parameters that vary. -/

/-- The fields `Θ` of a constructor of a block of data types, none of which is nested, renamed by
`β`, at the levels `L` and the substitution `φ`, have terms that rebuild them from any terms `t̄`
and any recursive results `ȳ`, at the nestings `Λ` whose positions are those of the arguments of an
instance with the nestings `λ̄`, when the images by `φ` of the variables with a position are
resumable at their nestings. -/
theorem WfFields.exists_resumed {sigF : Signature} {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} {Ψ : Scope} {ν₀ : Nesting Nat Ψ}
    {as₀ : InstanceArgs decl.levels Ψ decl.scope} {ctx : Context decl.levels Ψ}
    {pts : List Parameter} {Θ : Telescope decl.levels Ψ pts} {κ₀ : Universe decl.levels}
    (h : WfFields sigF decl ι @ν₀ as₀ ctx Θ κ₀)
    (hI : Signature.InstancesResumable sig names r qs ls ps κ Grade.one sigF)
    (fresh : ∀ e ∈ sigF, ∀ D ∈ decl.names, D ∉ e.names)
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying,
      sigF.MapsIn decl D j → j < decl.uniformScope.length)
    (νs : List (Nest Position)) (hlen : νs.length = decl.scope.length)
    (hvar : ∀ (e : Scope.Entry) (y : Var decl.scope e), decl.uniformScope.length ≤ y.level →
      Nesting.ofArgs νs y = .plain)
    (L : Fin decl.levels → Level k) {Γ' : Scope} (β : Ren Γ' Ψ) (Λ : Nesting Position Γ')
    {Γ : Scope} (φ : Subst k Γ Γ') (ts : Args k Γ pts)
    (ys : Args k Γ (Telescope.nestResultParams (Θ.nest decl.names) pts)) (Ss : States k Γ)
    (gs : DestructorBranches k Γ) :
    (∀ ν ∈ Θ.nest decl.names, ∀ μs, ν ≠ .inst μs) →
    (∀ (e : Scope.Entry) (x : Var Ψ e), (ν₀ x).isPlain = true → (Λ (β x)).isPlain = true) →
    (∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
      Telescope.Positive (sigF.MapsIn decl) x (Θ.rename β)) →
    (∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
      Term.Resumable sig names r qs ls ps κ Grade.one (Λ x) (φ x)) →
    (∀ (e : Scope.Entry) (y : Var decl.scope e),
      ((as₀.rename β).toSubst y).nest (fun _ => none) (Nesting.liftN e.params.length @Λ) =
        Nesting.ofArgs νs y) →
    ∃ ws, Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs) Ss gs
      (Θ.nest decl.names) ((Θ.rename β).nestIn (fun _ => none) @Λ)
      ((((Θ.rename β).substLevels L).subst φ).typesAt ts) ts.terms ys.terms ws := by
  suffices H : Derivations.Conclusion
      (wfFields := fun sigF decl ι {Ψ} ν₀ as₀ _ {pts} Θ _ _ =>
        Signature.InstancesResumable sig names r qs ls ps κ Grade.one sigF →
        (∀ e ∈ sigF, ∀ D ∈ decl.names, D ∉ e.names) →
        (∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying,
          sigF.MapsIn decl D j → j < decl.uniformScope.length) →
        ∀ (νs : List (Nest Position)), νs.length = decl.scope.length →
        (∀ (e : Scope.Entry) (y : Var decl.scope e), decl.uniformScope.length ≤ y.level →
          Nesting.ofArgs νs y = .plain) →
        ∀ (L : Fin decl.levels → Level k) {Γ' : Scope} (β : Ren Γ' Ψ) (Λ : Nesting Position Γ')
          {Γ : Scope} (φ : Subst k Γ Γ') (ts : Args k Γ pts)
          (ys : Args k Γ (Telescope.nestResultParams (Θ.nest decl.names) pts)) (Ss : States k Γ)
          (gs : DestructorBranches k Γ),
        (∀ ν ∈ Θ.nest decl.names, ∀ μs, ν ≠ .inst μs) →
        (∀ (e : Scope.Entry) (x : Var Ψ e), (ν₀ x).isPlain = true →
          (Λ (β x)).isPlain = true) →
        (∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
          Telescope.Positive (sigF.MapsIn decl) x (Θ.rename β)) →
        (∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
          Term.Resumable sig names r qs ls ps κ Grade.one (Λ x) (φ x)) →
        (∀ (e : Scope.Entry) (y : Var decl.scope e),
          ((as₀.rename β).toSubst y).nest (fun _ => none) (Nesting.liftN e.params.length @Λ) =
            Nesting.ofArgs νs y) →
        ∃ ws, Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs) Ss gs
          (Θ.nest decl.names) ((Θ.rename β).nestIn (fun _ => none) @Λ)
          ((((Θ.rename β).substLevels L).subst φ).typesAt ts) ts.terms ys.terms ws) from
    H.wfFields h hI fresh hu νs hlen hvar L β Λ φ ts ys Ss gs
  apply Derivations.induction
  case wfFields_nil =>
    intro sigF decl ι Ψ ν₀ as₀ ctx κ₀ hctx _ hI fresh hu νs hlen hvar L Γ' β Λ Γ φ ts ys Ss gs
    intros
    cases ts
    cases ys
    exact ⟨_, .nil⟩
  case wfFields_cons =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A Θ κ₁ κ₀ hn hA hκ hν hΘ hp hA_ih hΘ_ih hI fresh hu νs
      hlen hvar L Γ' β Λ Γ φ ts ys Ss gs hnn hν₀ hpos hφ hA'
    cases ts with
    | cons t ts =>
    have hAp : (A.rename β).nest (fun _ => none) @Λ = .plain := by
      rw [Term.nest_rename _ β (ν := fun x => Λ (β x)) (fun _ _ => rfl)]
      exact Nest.isPlain_iff.1 (Term.nest_isPlain_mono hν₀ A (by rw [hν]; rfl))
    have hT : (((Θ.rename (Ren.lift β)).substLevels L).subst (Subst.lift φ)).subst₀
        (Subst₀.single t) = ((Θ.rename (Ren.lift β)).substLevels L).subst
          (fun x => (Subst.lift φ x).subst
            (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) := by
      rw [Telescope.subst₀_eq_subst]
      exact Telescope.subst_subst_of (fun _ => rfl) _
    revert ys
    rw [Telescope.nest, hn]
    intro ys
    obtain ⟨ws, hws⟩ := hΘ_ih hI fresh hu νs hlen hvar L (Ren.lift β) (Nesting.lift @Λ)
      (fun x => (Subst.lift φ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) ts ys
      Ss gs (fun ν hν' => hnn ν (List.mem_cons_of_mem _ hν'))
      (fun e x => match x with
        | .zero => fun _ => rfl
        | .succ x => hν₀ e x)
      (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => (hpos e x hx).cons_inv.2)
      (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => by
          show Term.Resumable sig names r qs ls ps κ Grade.one (Λ x)
            (((φ x).rename (Ren.liftN _ Ren.weaken)).subst _)
          rw [Term.rename_eq_subst]
          exact ((hφ e x hx).subst _).subst _)
      (fun e y => by
        have e1 : (as₀.rename Ren.weaken).rename (Ren.lift (e := .var) β) =
            (as₀.rename β).rename (Ren.weaken (e := .var)) :=
          (InstanceArgs.rename_rename_of (α₁ := Ren.lift β) (α₂ := Ren.weaken)
            (α₃ := fun x => .succ (β x)) (fun _ => rfl) as₀).trans
            (InstanceArgs.rename_rename_of (α₁ := Ren.weaken) (α₂ := β) (fun _ => rfl) as₀).symm
        rw [e1, ← InstanceArgs.toSubst_rename]
        exact (Term.nest_rename _ _ (Nesting.liftN_rename _ (ρ := Ren.weaken)
          (ν' := Nesting.lift (e := .var) @Λ) (ν := Λ) fun _ _ => rfl) _).trans (hA' e y))
    refine ⟨.cons t ws, ?_⟩
    simp only [Telescope.rename, Telescope.nestIn, Telescope.substLevels, Telescope.subst,
      Telescope.typesAt, Args.terms]
    rw [hAp, hT]
    exact .plain hws
  case wfFields_positioned =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A Θ κ₁ κ₀ hn hν hA hκ hΘ hp hA_ih hΘ_ih hI fresh hu νs
      hlen hvar L Γ' β Λ Γ φ ts ys Ss gs hnn hν₀ hpos hφ hA'
    cases ts with
    | cons t ts =>
    have hR : (Θ.rename Ren.weaken).rename (Ren.lift (e := .var) β) =
        Θ.rename (fun x => .succ (β x)) := Telescope.rename_rename_of (fun _ => rfl) Θ
    have hT : ((((Θ.rename Ren.weaken).rename (Ren.lift β)).substLevels L).subst
        (Subst.lift φ)).subst₀ (Subst₀.single t) =
        ((Θ.rename (fun x => .succ (β x))).substLevels L).subst
          (fun x => (Subst.lift φ x).subst
            (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) := by
      rw [hR, Telescope.subst₀_eq_subst]
      exact Telescope.subst_subst_of (fun _ => rfl) _
    have hw : (A.rename β).nest (fun _ => none) @Λ ≠ .plain → ∃ w,
        Term.Resumed sig names r qs ls ps κ Grade.one Ss gs ((A.rename β).nest (fun _ => none) @Λ)
          (((A.rename β).substLevels L).subst φ) t w := fun _ => by
      rw [← Term.nest_marks_of_blockNest decl.names .corec (Λ₀ := Nesting.plain) (fun _ _ => rfl)
        _ _ ((Term.blockNest_rename decl.names β A).trans hn)]
      exact (Term.resumable_corec hI L (A.rename β)
        (((HasType.instanced hA).inBlock fresh as₀).rename β) Λ φ
        (fun e x hx => (hpos e x hx).cons_inv.1) hφ).exists Ss gs t
    revert ys
    rw [Telescope.nest, hn, Telescope.nest_rename]
    intro ys
    obtain ⟨ws, hws⟩ := hΘ_ih hI fresh hu νs hlen hvar L (fun x => .succ (β x)) (Nesting.lift @Λ)
      (fun x => (Subst.lift φ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) ts ys
      Ss gs (fun ν hν' => hnn ν (List.mem_cons_of_mem _ (by rw [Telescope.nest_rename]; exact hν')))
      hν₀
      (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => hR ▸ (hpos e x hx).cons_inv.2)
      (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => by
          show Term.Resumable sig names r qs ls ps κ Grade.one (Λ x)
            (((φ x).rename (Ren.liftN _ Ren.weaken)).subst _)
          rw [Term.rename_eq_subst]
          exact ((hφ e x hx).subst _).subst _)
      (fun e y => by
        have e1 : as₀.rename (fun x => .succ (β x)) =
            (as₀.rename β).rename (Ren.weaken (e := .var)) :=
          (InstanceArgs.rename_rename_of (fun _ => rfl) as₀).symm
        rw [e1, ← InstanceArgs.toSubst_rename]
        exact (Term.nest_rename _ _ (Nesting.liftN_rename _ (ρ := Ren.weaken)
          (ν' := Nesting.lift (e := .var) @Λ) (ν := Λ) fun _ _ => rfl) _).trans (hA' e y))
    simp only [Telescope.rename, Telescope.nestIn, Telescope.substLevels, Telescope.subst,
      Telescope.typesAt, Args.terms]
    rw [hT, hR]
    cases hpl : ((A.rename β).nest (fun _ => none) @Λ).isPlain with
    | true =>
      rw [Nest.isPlain_iff.1 hpl]
      exact ⟨_, .plain hws⟩
    | false =>
      have hne : (A.rename β).nest (fun _ => none) @Λ ≠ .plain := fun h => by
        rw [h] at hpl
        exact nomatch hpl
      obtain ⟨w, hw⟩ := hw hne
      exact ⟨_, .positioned hne hw hws⟩
  case wfFields_recursive =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p D Θ κ₀ bs hD hbs hΘ hp hbs_ih hΘ_ih hI fresh hu νs hlen
      hvar L Γ' β Λ Γ φ ts ys Ss gs hnn hν₀ hpos hφ hA'
    cases ts with
    | cons t ts =>
    have hR : (Θ.rename Ren.weaken).rename (Ren.lift (e := .var) β) =
        Θ.rename (fun x => .succ (β x)) := Telescope.rename_rename_of (fun _ => rfl) Θ
    have hT : ((((Θ.rename Ren.weaken).rename (Ren.lift β)).substLevels L).subst
        (Subst.lift φ)).subst₀ (Subst₀.single t) =
        ((Θ.rename (fun x => .succ (β x))).substLevels L).subst
          (fun x => (Subst.lift φ x).subst
            (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) := by
      rw [hR, Telescope.subst₀_eq_subst]
      exact Telescope.subst_subst_of (fun _ => rfl) _
    have hb : (decl.blockInstance ι D ((as₀.uniform decl.varying).withVarying bs)).blockNest
        decl.names = .direct D := by
      simp [TypeDeclaration.blockInstance, Term.blockNest, Term.nest, Nest.marks, hD]
    have hbsav : ∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain → (bs.rename β).Avoids x :=
      fun e x hx => by
        have h0 := (hpos e x hx).cons_inv.1
        unfold TypeDeclaration.blockInstance at h0
        rw [Term.rename] at h0
        have h1 := Term.Positive.inst_args h0
        rw [InstanceArgs.withVarying_rename] at h1
        exact (InstanceArgs.Positive.withVarying_avoids _ _ (hu D hD) h1).1
    have hμ : ((decl.blockInstance ι D ((as₀.uniform decl.varying).withVarying bs)).rename
        β).nest (fun _ => none) @Λ = Nest.ofArgs νs := by
      show Nest.ofArgs ((((as₀.uniform decl.varying).withVarying bs).rename β).nest
        (fun _ => none) @Λ) = Nest.ofArgs νs
      rw [InstanceArgs.withVarying_rename, ← InstanceArgs.uniform_rename]
      refine congrArg Nest.ofArgs (InstanceArgs.nest_eq_of_toSubst _ _ νs hlen fun e y => ?_)
      rcases Nat.lt_or_ge y.level decl.uniformScope.length with hy | hy
      · rw [InstanceArgs.toSubst_uniform_withVarying (as₀.rename β) (bs.rename β) y hy]
        exact hA' e y
      · rw [hvar e y hy]
        exact InstanceArgs.nest_toSubst_withVarying _ _ _
          (fun _ y' hy' => absurd (Var.level_lt y') (Nat.not_lt.2 hy')) hbsav e y hy
    revert ys
    rw [Telescope.nest, hb, Telescope.nest_rename]
    intro ys
    cases ys with
    | cons y ys =>
    obtain ⟨ws, hws⟩ := hΘ_ih hI fresh hu νs hlen hvar L (fun x => .succ (β x)) (Nesting.lift @Λ)
      (fun x => (Subst.lift φ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) ts ys
      Ss gs (fun ν hν' => hnn ν (List.mem_cons_of_mem _ (by rw [Telescope.nest_rename]; exact hν')))
      hν₀
      (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => hR ▸ (hpos e x hx).cons_inv.2)
      (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => by
          show Term.Resumable sig names r qs ls ps κ Grade.one (Λ x)
            (((φ x).rename (Ren.liftN _ Ren.weaken)).subst _)
          rw [Term.rename_eq_subst]
          exact ((hφ e x hx).subst _).subst _)
      (fun e y => by
        have e1 : as₀.rename (fun x => .succ (β x)) =
            (as₀.rename β).rename (Ren.weaken (e := .var)) :=
          (InstanceArgs.rename_rename_of (fun _ => rfl) as₀).symm
        rw [e1, ← InstanceArgs.toSubst_rename]
        exact (Term.nest_rename _ _ (Nesting.liftN_rename _ (ρ := Ren.weaken)
          (ν' := Nesting.lift (e := .var) @Λ) (ν := Λ) fun _ _ => rfl) _).trans (hA' e y))
    refine ⟨.cons y ws, ?_⟩
    simp only [Telescope.rename, Telescope.nestIn, Telescope.substLevels, Telescope.subst,
      Telescope.typesAt, Args.terms]
    rw [hμ, hT, hR]
    exact .recursive ⟨_, rfl⟩ hws
  case wfFields_nested =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A₀ Θ κ₁ κ₀ μs hn hA₀ hκ hq hpos hpre hΘ hp hA₀_ih
      hΘ_ih hI fresh hu νs hlen hvar L Γ' β Λ Γ φ ts ys Ss gs hnn
    exact absurd hn (hnn _ List.mem_cons_self μs)
  all_goals intros; trivial

/-! ## Destructors of a Codata Type

The result of a destructor of a type of a block, at the nestings of the arguments of an instance,
holds these nestings at each instance of the block, which is the position of a new state of the map
of the type, and is resumable there. -/

section

variable {sig' : Signature} {decl : TypeDeclaration} {νs : List (Nest Position)}

mutual

/-- The nesting of the result `A` of a destructor holds the types of the block of the corecursor
that the positions of the result of the map hold, whose positions at the types of the block give a
new state at the nestings `λ̄` of the arguments of the map. -/
theorem Term.InBlock.nest_source (hlen : νs.length = decl.scope.length)
    (hvar : ∀ (e : Scope.Entry) (y : Var decl.scope e), decl.uniformScope.length ≤ y.level →
      Nesting.ofArgs νs y = .plain) (hne : νs.all Nest.isPlain = false)
    {marks : Name → Nat → Prop}
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, marks D j →
      j < decl.uniformScope.length) :
    {Γ : Scope} → {A : Term k Γ} → {as : InstanceArgs k Γ decl.scope} →
      A.InBlock sig' decl as → {Λ : Nesting Position Γ} → {Λ' : Nesting Name Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (Λ x).source = Λ' x) →
      InstanceArgs.UniformNests decl νs as @Λ →
      (∀ (e : Scope.Entry) (x : Var Γ e), Λ x ≠ .plain → Term.Positive marks x A) →
      A.nest (fun _ => none) @Λ' =
        (A.nest (Nest.marks decl.names fun _ => .next decl νs) @Λ).source
  | _, .var x _, _, _, _, _, h, _, _ => (h _ x).symm
  | _, .inst D _ _ _ as', _, hA, _, _, h, hΛ, hpos => by
    simp only [Term.InBlock] at hA
    rcases hA with ⟨hD, -, bs, has⟩ | ⟨hD, -, has⟩
    · cases has
      simp only [Term.nest, Nest.marks, hD, ↓reduceIte, Nest.source, Position.source]
      rw [InstanceArgs.nest_source h, hΛ.withVarying hlen hvar (hu D hD) hpos,
        ← Nest.source_ofArgs, Nest.ofArgs, hne]
      rfl
    · simp only [Term.nest, Nest.marks, hD, ↓reduceIte]
      rw [Nest.source_ofArgs, InstanceArgs.InBlock.nest_source hlen hvar hne hu has h hΛ
        fun e x hx => (hpos e x hx).inst_args]
  | _, .sort _, _, _, _, _, _, _, _ | _, .const .., _, _, _, _, _, _, _
  | _, .ctor .., _, _, _, _, _, _, _ | _, .recursor .., _, _, _, _, _, _, _
  | _, .obs .., _, _, _, _, _, _, _ | _, .corec .., _, _, _, _, _, _, _
  | _, .equality .., _, _, _, _, _, _, _ | _, .refl .., _, _, _, _, _, _, _
  | _, .transp .., _, _, _, _, _, _, _ | _, .propExt .., _, _, _, _, _, _, _
  | _, .coind .., _, _, _, _, _, _, _ => rfl

theorem InstanceArgs.InBlock.nest_source (hlen : νs.length = decl.scope.length)
    (hvar : ∀ (e : Scope.Entry) (y : Var decl.scope e), decl.uniformScope.length ≤ y.level →
      Nesting.ofArgs νs y = .plain) (hne : νs.all Nest.isPlain = false)
    {marks : Name → Nat → Prop}
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, marks D j →
      j < decl.uniformScope.length) {E : Name} {head : Nat → Prop} :
    {Γ Δ : Scope} → {as' : InstanceArgs k Γ Δ} → {as : InstanceArgs k Γ decl.scope} →
      as'.InBlock sig' decl E as → {Λ : Nesting Position Γ} → {Λ' : Nesting Name Γ} →
      (∀ (e : Scope.Entry) (x : Var Γ e), (Λ x).source = Λ' x) →
      InstanceArgs.UniformNests decl νs as @Λ →
      (∀ (e : Scope.Entry) (x : Var Γ e), Λ x ≠ .plain →
        InstanceArgs.Positive marks head x as') →
      as'.nest (fun _ => none) @Λ' =
        Nest.sources (as'.nest (Nest.marks decl.names fun _ => .next decl νs) @Λ)
  | _, _, .nil, _, _, _, _, _, _, _ => rfl
  | _, _, .snoc _ B, _, has, _, _, h, hΛ, hpos => by
    simp only [InstanceArgs.InBlock] at has
    rw [InstanceArgs.nest, InstanceArgs.nest, Nest.sources,
      InstanceArgs.InBlock.nest_source hlen hvar hne hu has.2.2 h hΛ
        fun e x hx => (hpos e x hx).snoc_inv.1,
      Term.InBlock.nest_source hlen hvar hne hu has.2.1 (Nesting.liftN_apply rfl _ h)
        (InstanceArgs.liftN_of (R := fun as Λ => InstanceArgs.UniformNests decl νs as @Λ)
          (fun h => h.weaken) _ hΛ) fun e z hz => ?_]
    obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
    exact (hpos e x hx).snoc_inv.2

end

/-- The result `A` of a destructor is resumable at the nesting whose positions at the types of the
block give a new state of the map at the nestings `λ̄`, once its levels are instantiated and its
variables substituted by types resumable at their nestings. -/
theorem Term.InBlock.resumable_next
    (hI : Signature.InstancesResumable sig names r qs ls ps κ χ sig')
    (hlen : νs.length = decl.scope.length)
    (hvar : ∀ (e : Scope.Entry) (y : Var decl.scope e), decl.uniformScope.length ≤ y.level →
      Nesting.ofArgs νs y = .plain)
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying,
      sig'.MapsIn decl D j → j < decl.uniformScope.length)
    {k' : Nat} (L : Fin k' → Level k) {Ψ Γ : Scope} {A : Term k' Ψ}
    {as : InstanceArgs k' Ψ decl.scope} (hA : A.InBlock sig' decl as) {Λ : Nesting Position Ψ}
    (hΛ : InstanceArgs.UniformNests decl νs as @Λ) (φ : Subst k Γ Ψ)
    (hpos : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
      Term.Positive (sig'.MapsIn decl) x A)
    (hφ : ∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
      Term.Resumable sig names r qs ls ps κ χ (Λ x) (φ x)) :
    Term.Resumable sig names r qs ls ps κ χ
      (A.nest (Nest.marks decl.names fun _ => .next decl νs) @Λ) ((A.substLevels L).subst φ) := by
  refine Term.resumable_of (R := fun as Λ => InstanceArgs.UniformNests decl νs as @Λ) hI L
    (fun h => h.weaken) (fun {_ _ as Λ φ D _ _ _ bs} hD hJ hΛ hpos hφ => ?_) A hA Λ hΛ φ hpos hφ
  rw [Term.substLevels, Term.subst]
  have hin := InstanceArgs.instancesAt_nest_subst (fun _ => none) φ (ν := fun x => (Λ x).source)
    (fun e x => by
      by_cases hx : Λ x = .plain
      · rw [hx]
        trivial
      · exact (hφ e x hx).instancesAt) (InstanceArgs.substLevels L
          ((as.uniform decl.varying).withVarying bs : InstanceArgs _ _ decl.scope))
  rw [InstanceArgs.nest_substLevels, InstanceArgs.nest_source (fun _ _ => rfl),
    hΛ.withVarying hlen hvar (hu D hD) hpos] at hin
  intro Δ θ Ss gs t
  rw [Term.subst]
  exact ⟨_, .next (hJ.substLevels L) (InstanceArgs.instancesAt_subst θ hin)⟩

end

/-- No destructor of the well-formed destructors `d̄` of a type, renamed by `β`, depends on a
destructor before it whose result has a position, at nestings that are plain wherever those that the
type declares are. -/
theorem WfDestructors.independent {sig : Signature} {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} :
    {Δ : Scope} → {ns : List Name} → {ν : Nesting Nat Δ} →
      {as₀ : InstanceArgs decl.levels Δ decl.scope} → {ctx : Context decl.levels Δ} →
      {ds : Destructors decl.levels Δ ns} → {κ : Universe decl.levels} →
      WfDestructors sig decl ι @ν as₀ ctx ds κ →
      ∀ (Ξ₀ : Scope) (ds' : Destructors decl.levels Ξ₀ ns) (β : Ren Ξ₀ Δ), ds' = ds.rename β →
      ∀ (Λ : Nesting Name Ξ₀),
      (∀ (e : Scope.Entry) (x : Var Δ e), (ν x).isPlain = true → (Λ (β x)).isPlain = true) →
      ds'.Independent @Λ
  | _, _, _, _, _, _, _, .nil _ => fun _ _ _ e _ _ => by
    rw [Destructors.rename] at e
    subst e
    trivial
  | _, _, _, _, _, _, _, .cons (ps := ps) (B := B) (ds := ds₀) _ hν _ _ _ _ hds =>
    fun Ξ₀ ds' β e Λ h => by
    rw [Destructors.rename] at e
    subst e
    refine ⟨fun hn => absurd ?_ hn, WfDestructors.independent hds _ _ (Ren.lift β) rfl _ ?_⟩
    · rw [Term.nest_rename _ _ (Nesting.liftN_rename ps.length (ν := fun x => Λ (β x))
        (fun _ _ => rfl))]
      exact Nest.isPlain_iff.1 (Term.nest_isPlain_mono (Nesting.liftN_isPlain_mono ps.length h) B
        (by rw [hν]; rfl))
    · intro e x hx
      cases x with
      | zero => rfl
      | succ x => exact h e x hx
  | _, _, _, _, _, _, _, .nested (ds := ds₀) _ _ _ _ _ _ hds
  | _, _, _, _, _, _, _, .recursive (ds := ds₀) _ _ _ _ hds
  | _, _, _, _, _, _, _, .nestedBlock (ds := ds₀) _ _ _ _ _ _ _ _ hds => fun Ξ₀ ds' β e Λ h => by
    rw [Destructors.rename,
      Destructors.rename_rename_of (α₁ := Ren.lift β) (α₂ := Ren.weaken)
        (α₃ := fun x => (β x).succ) (fun _ => rfl)] at e
    subst e
    refine ⟨fun _ => ⟨ds₀.rename β, (Destructors.rename_rename_of (fun _ => rfl) ds₀).symm⟩,
      WfDestructors.independent hds _ _ (fun x => (β x).succ) rfl _ h⟩

/-- The instances of the codata types of a well-formed signature that have a map are resumable at
the nestings of their arguments when these are: the corecursor of the type from the term resumes
the observation of its state by each of its destructors that is not recursive at the nesting of its
result, which is strictly positive below the declared types that have a map, in the signature before
the type, and resumable by recursion on this signature.
The result of a recursive destructor keeps the nestings of the arguments, since the type declares
strict positivity in uniform parameters only. -/
theorem Signature.instancesResumable (sig' : Signature) (hsig : WfSig sig')
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig' → Entry.typeDeclaration decl ∈ sig) :
    Signature.InstancesResumable sig names r qs ls ps κ χ sig' := by
  intro Γ Δ E qs' ls' ps' as νs hhead hlen hmark hne has
  obtain ⟨declF, hΔ, hI, hD, hadm⟩ := hhead
  subst hΔ
  have hd := hsig.distinct
  obtain ⟨e₀, y₀, hy₀⟩ := hne
  have hDn : E ∈ declF.names := by
    rcases hD.2 with ⟨T', hT', rfl⟩ | ⟨T', hT', rfl⟩
    · exact TypeDeclaration.name_mem_names hT'
    · exact TypeDeclaration.codata_name_mem_names hT'
  obtain ⟨decl, T, hT, -, hdir⟩ | ⟨decl, T, hT, hTmap⟩ := hmark e₀ y₀ hy₀
  case inr =>
    have he := hd.entry_unique hT.1 hD.1 (n := E)
      (hT.2.2 ▸ TypeDeclaration.name_mem_names hT.2.1) hDn
    injection he with he
    subst he
    have hTm : ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
        decl.DataMapAt y.level := fun y hy => by
      rcases hmark _ y hy with ⟨decl', T', hT', -, -⟩ | ⟨decl', T', hT', hm⟩
      · exact (hd.not_hasDataType_hasCodataType hT hT').elim
      · obtain ⟨rfl, -⟩ := hd.hasDataType_unique hT hT'
        exact hm
    obtain ⟨sigF, hsuf, hdecl⟩ := hsig.wfTypeDeclaration hT.1
    have hIF : Signature.InstancesResumable sig names r qs ls ps κ Grade.one sigF :=
      Signature.InstancesResumable.regrade (Signature.instancesResumable sigF
        (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf))
        (fun decl' h => hs decl' (Signature.subset_of_cons_suffix hsuf h))) Grade.one
    cases hdecl with
    | codata hb _ _ _ _ _ _ _ => exact absurd hT.2.1 (by simp [TypeDeclaration.dataTypes, hb])
    | data hb _ _ hΘF hpF _ freshF huF =>
    have hlt : ∀ T' ∈ decl.dataTypes, ∀ j < decl.uniformScope.length + decl.varying,
        T'.positive j → j < decl.uniformScope.length := fun T' hT' j hj hp => by
      have h := huF T' hT' j (by rw [Scope.length_extend]; exact hj) hp
      rw [Scope.length_extend] at h
      exact Nat.lt_of_add_lt_add_right h
    have hU : ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
        y.level < decl.uniformScope.length := fun y hy =>
      hlt T hT.2.1 y.level (Scope.length_extend _ _ ▸ Var.level_lt y) ((hTm y hy) T hT.2.1).1
    have hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying,
        Signature.MapsIn sigF decl D j → j < decl.uniformScope.length :=
      fun D hD j hj hm => by
      rcases hm with (⟨T', hT', -, hp'⟩ | ⟨T', hT', -, -⟩) | ⟨decl', T', hT', -⟩ |
        ⟨decl', T', hT', -⟩
      · exact hlt T' hT' j hj hp'
      · simp [TypeDeclaration.codataTypes, hb] at hT'
      · exact absurd (hT'.2.2 ▸ TypeDeclaration.codata_name_mem_names hT'.2.1)
          (freshF _ hT'.1 D hD)
      · exact absurd (hT'.2.2 ▸ TypeDeclaration.name_mem_names hT'.2.1)
          (freshF _ hT'.1 D hD)
    have hvar : ∀ (e : Scope.Entry) (y : Var decl.scope e), decl.uniformScope.length ≤ y.level →
        Nesting.ofArgs νs y = .plain := fun e y hy => by
      cases h : (Nesting.ofArgs νs y).isPlain with
      | true => exact Nest.isPlain_iff.1 h
      | false => exact absurd (hU y h) (Nat.not_lt.2 hy)
    intro Γ' θ Ss gs t
    rw [Term.subst]
    have has' := InstanceArgs.Resumable.subst θ has
    have hres : ∀ (e : Scope.Entry) (x : Var decl.scope e), Nesting.ofArgs νs x ≠ .plain →
        Term.Resumable sig names r qs ls ps κ Grade.one (Nesting.ofArgs νs x)
          (((as.subst θ).boundVarying decl.varying).toSubst x) := fun e x hx => by
      rw [InstanceArgs.boundVarying, ← InstanceArgs.uniform_rename,
        InstanceArgs.toSubst_uniform_withVarying _ _ x (hU x (Nest.isPlain_eq_false hx)),
        ← InstanceArgs.toSubst_rename, Term.rename_eq_subst]
      exact ((InstanceArgs.Resumable.toSubst has' x).regrade Grade.one).subst _
    have hcase : ∀ c : decl.DataCase, ∃ ws,
        Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs)
          (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          ((c.con.fields hI.inst).nest decl.names)
          ((c.con.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
          ((((c.con.fieldsAt hI.inst hI.levelSubst
            ((as.subst θ).boundVarying decl.varying)).rename
            (Ren.weakenN (c.con.params hI.inst).length)).typesAt (Args.bound _)).rename
            (Ren.weakenN (c.con.nestResultParams hI.inst decl.names).length))
          ((Args.bound (c.con.params hI.inst)).terms.rename (Ren.weakenN _))
          (Args.bound (c.con.nestResultParams hI.inst decl.names)).terms ws :=
      fun ⟨i, j, T', con, hi⟩ => by
        have hmem := List.mem_of_getElem? hi
        have hT'm : T' ∈ decl.dataTypes :=
          List.mem_of_getElem? (TypeDeclaration.dataTypes_getElem?_of_cases hmem)
        have hcon : con ∈ T'.constructors := (TypeDeclaration.mem_casesFrom hmem).2
        obtain ⟨ws, hws⟩ := WfFields.exists_resumed (hΘF hI.inst hadm T' hT'm con hcon) hIF freshF
          hu νs hlen hvar hI.levelSubst (fun x => x) (Nesting.ofArgs νs)
          (fun x => ((((as.subst θ).boundVarying decl.varying).toSubst x).rename
            (Ren.liftN _ (Ren.weakenN (con.params hI.inst).length))).rename
              (Ren.liftN _ (Ren.weakenN (con.nestResultParams hI.inst decl.names).length)))
          ((Args.bound (con.params hI.inst)).rename (Ren.weakenN _)) (Args.bound _) _ _
          (fun ν hν μs => ((hTm y₀ hy₀) T' hT'm).2 hI.inst con hcon ν hν μs)
          (fun e x hx => by
            cases h : (Nesting.ofArgs νs x).isPlain with
            | true => rfl
            | false =>
              have hp := ((hTm x h) T' hT'm).1
              simp only [Nesting.ofPositive, hp, ↓reduceIte, Nest.isPlain] at hx
              exact nomatch hx)
          (fun e x hx => by
            rw [Telescope.rename_id_of (fun _ => rfl)]
            exact hpF hI.inst hadm T' hT'm x ((hTm x (Nest.isPlain_eq_false hx)) T' hT'm).1 con
              hcon)
          (fun e x hx => by
            rw [Term.rename_eq_subst, Term.rename_eq_subst]
            exact ((hres e x hx).subst _).subst _)
          (fun e y => by
            rw [InstanceArgs.identity_rename_toSubst]
            exact Nesting.liftN_weakenN _ _ y)
        rw [Telescope.rename_id_of (fun _ => rfl), Args.terms_rename] at hws
        rw [Telescope.typesAt_rename, Constructor.fieldsAt,
          Telescope.rename_subst_of (fun _ => rfl), Telescope.rename_subst_of (fun _ => rfl)]
        exact ⟨ws, hws⟩
    obtain ⟨Cs, hCl, hCs⟩ := Motives.exists_of_forall decl.dataTypes.length
      (fun j b => ∀ T', decl.dataTypes[j]? = some T' → b = ⟨decl.varyingParams.length,
        (hI.typeAt T'.name (InstanceArgs.targetIn names κ r Ss νs (as.subst θ))).rename
          Ren.weaken⟩)
      (fun j hj => ⟨⟨decl.varyingParams.length, (hI.typeAt
        (decl.dataTypes[j]'hj).name (InstanceArgs.targetIn names κ r Ss νs (as.subst θ))).rename
          Ren.weaken⟩, fun T' h => by
          rw [List.getElem?_eq_getElem hj] at h
          cases h
          rfl⟩)
    obtain ⟨us, hul, hus⟩ := Branches.exists_of_forall decl.cases.length
      (fun i b G => ∀ c : decl.DataCase, c.i = i →
        G = (c.con.nestResultParams hI.inst decl.names).map Parameter.usage ∧ (∃ ws,
        b = ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
          (c.con.nestResultParams hI.inst decl.names).length,
          .ctor c.T'.name qs' ls' ps'
            ((((InstanceArgs.targetIn names κ r Ss νs (as.subst θ)).boundVarying
              decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
            c.con.name ws⟩) ∧ ∀ ws,
        b = ⟨decl.varyingParams.length, (c.con.params hI.inst).length,
          (c.con.nestResultParams hI.inst decl.names).length,
          .ctor c.T'.name qs' ls' ps'
            ((((InstanceArgs.targetIn names κ r Ss νs (as.subst θ)).boundVarying
              decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
            c.con.name ws⟩ →
        Terms.Resumed sig names r qs ls ps κ decl.varying (Nest.ofArgs νs)
          (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN _)).rename (Ren.weakenN _))
          ((c.con.fields hI.inst).nest decl.names)
          ((c.con.fields hI.inst).nestIn (fun _ => none) (Nesting.ofArgs νs))
          ((((c.con.fieldsAt hI.inst hI.levelSubst
            ((as.subst θ).boundVarying decl.varying)).rename
            (Ren.weakenN (c.con.params hI.inst).length)).typesAt (Args.bound _)).rename
            (Ren.weakenN (c.con.nestResultParams hI.inst decl.names).length))
          ((Args.bound (c.con.params hI.inst)).terms.rename (Ren.weakenN _))
          (Args.bound (c.con.nestResultParams hI.inst decl.names)).terms ws)
      (fun i hi => by
        obtain ⟨⟨j, T', con⟩, hc⟩ : ∃ c, decl.cases[i]? = some c :=
          ⟨_, List.getElem?_eq_getElem hi⟩
        obtain ⟨ws, hws⟩ := hcase ⟨i, j, T', con, hc⟩
        refine ⟨⟨decl.varyingParams.length, (con.params hI.inst).length,
          (con.nestResultParams hI.inst decl.names).length,
          .ctor T'.name qs' ls' ps'
            ((((InstanceArgs.targetIn names κ r Ss νs (as.subst θ)).boundVarying
              decl.varying).rename (Ren.weakenN _)).rename (Ren.weakenN _))
            con.name ws⟩,
          ⟨((con.nestResultParams hI.inst decl.names).map Parameter.usage).toArray, by simp⟩,
          fun ⟨_, j', T'', con', hc'⟩ hi' => ?_⟩
        subst hi'
        rw [hc] at hc'
        cases hc'
        refine ⟨by simp, ⟨ws, rfl⟩, fun ws' hb => ?_⟩
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Term.ctor.injEq] at hb
        subst hb
        exact hws)
    have hlt' : ∀ {i : Nat} {c : Nat × DataType decl.sorts decl.grades decl.levels decl.scope ×
        Constructor decl.sorts decl.grades decl.levels decl.scope},
        decl.cases[i]? = some c → i < decl.cases.length :=
      fun h => (List.getElem?_eq_some_iff.1 h).1
    refine ⟨_, .data ⟨hs _ hT.1, hT.2⟩ hI (InstanceArgs.Resumable.instancesAt has')
      (fun e x hx => by
        have hx := Nest.isPlain_eq_false (Nesting.source_ofArgs_ne_plain.1 hx)
        exact ⟨hU x hx, hTm x hx, fun T' hT' c hc => (hpF hI.inst hadm T' hT' x
          ((hTm x hx) T' hT').1 c hc).mono fun _ _ _ => trivial⟩)
      hCl (fun j T' h => ?_) hul (fun c => ?_) (fun c ws hu => ?_)⟩
    · obtain ⟨b, hb, hP⟩ := hCs j (List.getElem?_eq_some_iff.1 h).1
      exact hb.trans (congrArg some (hP T' h))
    · obtain ⟨b, hb, hP⟩ := hus c.i (hlt' c.hi)
      obtain ⟨hG, ⟨ws, hws⟩, -⟩ := hP c rfl
      exact ⟨hG, ws, hb.trans (congrArg some hws)⟩
    · obtain ⟨b, hb, hP⟩ := hus c.i (hlt' c.hi)
      exact (hP c rfl).2.2 ws (Option.some.inj (hb.symm.trans hu))
  have he := hd.entry_unique hT.1 hD.1 (n := E)
    (hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1) hDn
  injection he with he
  subst he
  -- Each type that the type reaches is strictly positive at the positions of the arguments.
  have hTmark : ∀ T' ∈ decl.codataTypes, decl.Reaches hI.inst E T'.name →
      ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
        T'.positive y.level = true := fun T' hT' hR _ y hy => by
    rcases hmark _ y hy with ⟨decl', T₁, hT₁, hp₁, -⟩ | ⟨decl', T', hT', -⟩
    · obtain ⟨rfl, hTT⟩ := hd.hasCodataType_unique hT hT₁
      cases hTT
      exact List.eq_of_nodup_map (TypeDeclaration.codataTypes_nodup (hd.nodup hT.1)) hT' hT.2.1
        (((TypeDeclaration.reaches_iff_of_direct fun T' h e => hdir T' h e _).1 hR).trans
          hT.2.2.symm) ▸ hp₁
    · exact (hd.not_hasDataType_hasCodataType hT' hT).elim
  obtain ⟨sigF, hsuf, hdecl⟩ := hsig.wfTypeDeclaration hT.1
  have hIF : Signature.InstancesResumable sig names r qs ls ps κ χ sigF :=
    Signature.instancesResumable sigF (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf))
    (fun decl' h => hs decl' (Signature.subset_of_cons_suffix hsuf h))
  cases hdecl with
  | data hb _ _ _ _ _ _ =>
    have hT' := hT.2.1
    simp [TypeDeclaration.codataTypes, hb] at hT'
  | codata hb _ _ hds hpF _ freshF huF =>
    have hF := hsig.of_suffix ((List.suffix_cons _ _).trans hsuf)
    have hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying,
        Signature.MapsIn sigF decl D j → j < decl.uniformScope.length :=
      fun D hD j hj hm => by
      rcases hm with (⟨T', hT', -, -⟩ | ⟨T', hT', -, hp'⟩) | ⟨decl', T', hT', -⟩ |
        ⟨decl', T', hT', -⟩
      · simp [TypeDeclaration.dataTypes, hb] at hT'
      · have h := huF T' hT' j (by rw [Scope.length_extend]; exact hj) hp'
        rw [Scope.length_extend] at h
        exact Nat.lt_of_add_lt_add_right h
      · exact absurd (hT'.2.2 ▸ TypeDeclaration.codata_name_mem_names hT'.2.1)
          (freshF _ hT'.1 D hD)
      · exact absurd (hT'.2.2 ▸ TypeDeclaration.name_mem_names hT'.2.1)
          (freshF _ hT'.1 D hD)
    have hU : ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
        y.level < decl.uniformScope.length := fun y hy => by
      have h := huF T hT.2.1 y.level (Var.level_lt y) (hTmark T hT.2.1 (hT.2.2 ▸ .refl) y hy)
      rw [Scope.length_extend] at h
      exact Nat.lt_of_add_lt_add_right h
    have hvar : ∀ (e : Scope.Entry) (y : Var decl.scope e), decl.uniformScope.length ≤ y.level →
        Nesting.ofArgs νs y = .plain := fun e y hy => by
      cases h : (Nesting.ofArgs νs y).isPlain with
      | true => exact Nest.isPlain_iff.1 h
      | false => exact absurd (hU y h) (Nat.not_lt.2 hy)
    have hall : νs.all Nest.isPlain = false := by
      cases h : νs.all Nest.isPlain with
      | true => rw [Nesting.isPlain_ofArgs_of_all h y₀] at hy₀; exact nomatch hy₀
      | false => rfl
    have hsrc : ∀ {e : Scope.Entry} (x : Var decl.scope e),
        Nesting.ofArgs (Nest.sources νs) x ≠ .plain → (Nesting.ofArgs νs x).isPlain = false :=
      fun x hx => Nest.isPlain_eq_false (Nesting.source_ofArgs_ne_plain.1 hx)
    have hmem : ∀ c : decl.CodataCase hI.inst, c.T' ∈ decl.codataTypes := fun c =>
      List.mem_of_getElem?
        (TypeDeclaration.codataTypes_getElem?_of_codataCases (List.mem_of_getElem? c.hi))
    -- The result of a destructor of a type reached, at the nestings of the arguments.
    have hres : ∀ c : decl.CodataCase hI.inst, decl.Reaches hI.inst E c.T'.name →
        ∃ as₁ : InstanceArgs decl.levels (c.Ξ.extend c.ps₁.length) decl.scope,
          c.B.InBlock sigF decl as₁ ∧
          InstanceArgs.UniformNests decl νs as₁
            (Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs νs))) ∧
          ∀ (e : Scope.Entry) (z : Var _ e),
            Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs νs)) z ≠ .plain →
              Term.Positive (Signature.MapsIn sigF decl) z c.B := fun c hR => by
      obtain ⟨as₁, hB, has₁⟩ :=
        ((hds hI.inst hadm c.T' (hmem c)).inBlock freshF).pos c.hd
      refine ⟨_, hB, InstanceArgs.liftN_of
        (R := fun as Λ => InstanceArgs.UniformNests decl νs as @Λ) (fun h => h.weaken) _
        (fun y _ => ?_), fun e z hz => (c.hd.positive (fun e x hx => hpF hI.inst hadm c.T' (hmem c)
          x (hTmark c.T' (hmem c) hR x (Nest.isPlain_eq_false hx))) e z hz).mono
          fun _ _ => Signature.PositiveIn.mapsIn hF.distinct⟩
      rw [has₁, ← InstanceArgs.rename_id_of (fun _ => rfl) (InstanceArgs.identity decl.scope),
        InstanceArgs.identity_rename_toSubst]
      exact Nesting.liftN_weakenN _ _ y
    have hnest : ∀ c : decl.CodataCase hI.inst, decl.Reaches hI.inst E c.T'.name →
        c.B.nest (fun _ => none)
          (Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs (Nest.sources νs)))) =
            (hI.mapNest c νs).source := fun c hR => by
      obtain ⟨_, hB, hΛ, hpos⟩ := hres c hR
      exact hB.nest_source hlen hvar hall hu (Nesting.liftN_apply rfl _
        (c.hd.nesting_apply rfl fun _ x => (Nesting.source_ofArgs νs x).symm)) hΛ hpos
    have hind : ∀ T' ∈ decl.codataTypes, decl.Reaches hI.inst E T'.name →
        (T'.body hI.inst).Independent (Nesting.ofArgs (Nest.sources νs)) := fun T' hT' hR =>
      WfDestructors.independent (hds hI.inst hadm T' hT') _ _ (fun x => x)
        (Destructors.rename_id_of (fun _ => rfl) _).symm _ fun e x hx => by
          cases h : (Nesting.ofArgs νs x).isPlain with
          | true => rw [Nesting.source_ofArgs, Nest.isPlain_iff.1 h, Nest.source, Nest.isPlain]
          | false => simp [Nesting.ofPositive, hTmark T' hT' hR x h, Nest.isPlain] at hx
    intro Γ' θ Ss gs t
    rw [Term.subst]
    have has' := InstanceArgs.Resumable.subst θ has
    have inner : ∀ c : decl.CodataCase hI.inst, decl.Reaches hI.inst E c.T'.name →
        ∃ g, Term.Resumed sig names r qs ls ps κ (hI.mapOwnership c)
          (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN 1)).rename (Ren.weakenN _))
          (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN 1)).rename (Ren.weakenN _))
          (hI.mapNest c νs) (hI.mapResult c (as.subst θ))
          (hI.mapObservation c
            (InstanceArgs.positionsIn names κ r Ss (Nest.sources νs) (as.subst θ))) g := by
      intro c hR
      obtain ⟨_, hB, hΛ, hpos⟩ := hres c hR
      refine Term.Resumable.exists ((hB.resumable_next hIF hlen hvar hu hI.levelSubst hΛ _ hpos
        fun e z hz => ?_).regrade _) _ _ _
      obtain ⟨x', rfl, hx'⟩ := Nesting.exists_of_liftN _ z hz
      obtain ⟨x, hnx, hox⟩ := c.hd.obsSubst_of_nesting _ _
        (hI.mapArgs (as.subst θ)).toSubst x' hx'
      have hx : Nesting.ofArgs νs x ≠ .plain := hnx ▸ hx'
      rw [Nesting.liftN_weakenN, Subst.liftN_weakenN, Destructors.Pos.obsSubstOf, hox, hnx,
        Term.rename_eq_subst, TypeDeclaration.AsMany.mapArgs, InstanceArgs.boundVarying,
        ← InstanceArgs.uniform_rename, ← InstanceArgs.toSubst_rename,
        InstanceArgs.toSubst_uniform_withVarying _ _ x (hU x (Nest.isPlain_eq_false hx)),
        ← InstanceArgs.toSubst_rename, Term.rename_eq_subst, Term.rename_eq_subst]
      exact ((Term.Resumable.subst (InstanceArgs.Resumable.toSubst has' x) _).subst _).subst _
    -- The branch `g` of the case `c`.
    let Branch (c : decl.CodataCase hI.inst)
        (g : Term k (((Γ'.extend decl.varyingParams.length).extend 1).extend c.ps₁.length)) :
        Prop :=
      (¬decl.Reaches hI.inst E c.T'.name →
        g = (Term.var₀ .zero).rename (Ren.weakenN c.ps₁.length)) ∧
      (decl.Reaches hI.inst E c.T'.name →
        Term.Resumed sig names r qs ls ps κ (hI.mapOwnership c)
          (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN 1)).rename (Ren.weakenN _))
          (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN 1)).rename (Ren.weakenN _))
          (hI.mapNest c νs) (hI.mapResult c (as.subst θ))
          (hI.mapObservation c
            (InstanceArgs.positionsIn names κ r Ss (Nest.sources νs) (as.subst θ))) g)
    obtain ⟨gs', hgl, hgs'⟩ := DestructorBranches.exists_of_forall decl.codataCases.length
      (fun i b => ∀ c : decl.CodataCase hI.inst, c.i = i →
        ∃ g, b = ⟨decl.varyingParams.length, 1, c.ps₁.length, g⟩ ∧ Branch c g)
      (fun i hi => by
        obtain ⟨c, rfl⟩ := TypeDeclaration.exists_codataCase hI.inst hi
        suffices ∃ g, Branch c g from
          let ⟨g, hg⟩ := this
          ⟨⟨_, _, _, g⟩, fun c' hc' => by
            cases TypeDeclaration.CodataCase.ext_index
              (hd.destructors_nodup ⟨hT.1, hmem c, rfl⟩) hc'
            exact ⟨g, rfl, hg⟩⟩
        by_cases hTT : decl.Reaches hI.inst E c.T'.name
        · obtain ⟨g, hg⟩ := inner c hTT
          exact ⟨g, fun h => absurd hTT h, fun _ => hg⟩
        · exact ⟨_, fun _ => rfl, fun h => absurd h hTT⟩)
    have hb : ∀ c : decl.CodataCase hI.inst, ∃ g,
        gs'.get c.i = some ⟨decl.varyingParams.length, 1, c.ps₁.length, g⟩ ∧ Branch c g :=
      fun c => by
        obtain ⟨b, hb, hP⟩ := hgs' c.i (List.getElem?_eq_some_iff.1 c.hi).1
        obtain ⟨g, rfl, hg⟩ := hP c rfl
        exact ⟨g, hb, hg⟩
    have hb' : ∀ (c : decl.CodataCase hI.inst)
        (g : Term k (((Γ'.extend decl.varyingParams.length).extend 1).extend c.ps₁.length)),
        gs'.get c.i = some ⟨decl.varyingParams.length, 1, c.ps₁.length, g⟩ → Branch c g :=
      fun c g hg => by
        obtain ⟨g', hg', hP⟩ := hb c
        cases hg.symm.trans hg'
        exact hP
    exact ⟨_, .codata ⟨hs _ hT.1, hT.2⟩ hI (InstanceArgs.Resumable.instancesAt has')
      (fun e x hx => ⟨hU x (hsrc x hx), fun T' hT' hR =>
        (hpF hI.inst hadm T' hT' x (hTmark T' hT' hR x (hsrc x hx))).mono fun _ _ _ => trivial⟩)
      hind hnest hgl
      (fun c => let ⟨g, hg, _⟩ := hb c; ⟨g, hg⟩) (fun c g hT hg => (hb' c g hg).1 hT)
      (fun c g hT hg => (hb' c g hg).2 hT)⟩
termination_by sig'.length
decreasing_by
  -- The order of `Nat` by `≤` gives the decrease; `omega` would bring `Classical.choice`.
  all_goals exact List.IsSuffix.length_le hsuf

end Sic.Core
