module

public import Sic.Core.Resumption.Shift
public import Sic.Core.Typing.Resumption
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Resumption.Positivity
import Sic.Core.Substitution.Nesting
import Sic.Core.Typing.Induction
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Agreement of the Resumed Nestings

This module proves that the resumed nesting of the result of each destructor of a codata type of a
well-formed signature, which the erasure of a corecursor reads, agrees with the nesting at which
the observation of the corecursor resumes its branch, `ResumedNest.Agrees`.

The resumed nesting reads the cases of a codata type that has a map, or the fields of the
constructors of a data type whose block has one, through the entries of the signature before its
declaration, and a well-formed signature checks a declaration in these entries,
so that each instance that the nesting of a type reads is an instance of a type that they declare.
The proof follows the existence of the resumption, `Term.resumable_of`: by recursion on the
signature, as its well-formedness is, and on the type, as its nesting is.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {names : List Name} {blocks : List (List Name)}

/-! ## Agreeable Types -/

theorem ResumedNest.Agrees.isPlain {ϰ : ResumedNest} {ν : Nest Name} {T : Term 0 []}
    (h : ResumedNest.Agrees sig names blocks ϰ ν T) : ϰ.isPlain = ν.isPlain := by
  cases h <;> rfl

theorem ResumedNest.Agreeable.plain {Γ : Scope} (T : Term 0 Γ) :
    ResumedNest.Agreeable sig names blocks .plain .plain T :=
  fun _ => .plain

theorem ResumedNest.Agreeable.isPlain {ϰ : ResumedNest} {ν : Nest Name} {Γ : Scope}
    {T : Term 0 Γ} (h : ResumedNest.Agreeable sig names blocks ϰ ν T) : ϰ.isPlain = ν.isPlain :=
  (h fun _ => .sort ⟨.type, .zero⟩).isPlain

theorem ResumedNest.Agreeable.closedAt {ϰ : ResumedNest} {ν : Nest Name} {Γ : Scope}
    {T : Term 0 Γ} (h : ResumedNest.Agreeable sig names blocks ϰ ν T) :
    ϰ.ClosedAt blocks.length :=
  (h fun _ => .sort ⟨.type, .zero⟩).closedAt

theorem ResumedNest.Agreeable.subst {ϰ : ResumedNest} {ν : Nest Name} {Γ Δ : Scope}
    {T : Term 0 Γ} (h : ResumedNest.Agreeable sig names blocks ϰ ν T) (σ : Subst 0 Δ Γ) :
    ResumedNest.Agreeable sig names blocks ϰ ν (T.subst σ) := fun θ => by
  rw [Term.subst_subst_of (θ₃ := fun x => (σ x).subst (Subst.liftN _ θ)) (fun _ => rfl)]
  exact h _

theorem ResumedNest.Agreeable.rename {ϰ : ResumedNest} {ν : Nest Name} {Γ Δ : Scope}
    {T : Term 0 Γ} (h : ResumedNest.Agreeable sig names blocks ϰ ν T) (α : Ren Δ Γ) :
    ResumedNest.Agreeable sig names blocks ϰ ν (T.rename α) := by
  rw [Term.rename_eq_subst]
  exact h.subst _

/-- Variables whose resumed nestings agree with their nestings at their images keep it under new
variables, which have no position. -/
theorem ResumedNest.Agreeable.liftN {Γ Δ : Scope} :
    (n : Nat) → {Λr : ResumedNesting Γ} → {Λ : Nesting Name Γ} → {φ : Subst 0 Δ Γ} →
      (∀ {e : Scope.Entry} (x : Var Γ e),
        ResumedNest.Agreeable sig names blocks (Λr x) (Λ x) (φ x)) →
      ∀ {e : Scope.Entry} (z : Var (Γ.extend n) e),
        ResumedNest.Agreeable sig names blocks (ResumedNesting.liftN n Λr z) (Nesting.liftN n @Λ z)
          (Subst.liftN n φ z)
  | 0, _, _, _, h, _, z => h z
  | n + 1, Λr, Λ, φ, h, _, z =>
    ResumedNest.Agreeable.liftN (Γ := .var :: Γ) (Δ := .var :: Δ) n
      (Λr := ResumedNesting.lift Λr) (Λ := Nesting.lift @Λ) (φ := Subst.lift φ)
      (fun y => match y with
        | .zero => ResumedNest.Agreeable.plain _
        | .succ y => (h y).rename _) z

theorem InstanceArgs.Agreeable.toSubst {Γ : Scope} :
    {Δ : Scope} → {ϰs : List ResumedNest} → {νs : List (Nest Name)} →
      {as : InstanceArgs 0 Γ Δ} → InstanceArgs.Agreeable sig names blocks ϰs νs as →
      ∀ {e : Scope.Entry} (x : Var Δ e),
        ResumedNest.Agreeable sig names blocks (ResumedNesting.ofArgs ϰs x) (Nesting.ofArgs νs x)
          (as.toSubst x)
  | _, [], [], .nil, _, _, x => nomatch x
  | _, _ :: _, _ :: _, .snoc _ _, h, _, .zero => h.1
  | _, _ :: _, _ :: _, .snoc _ _, h, _, .succ x => InstanceArgs.Agreeable.toSubst h.2 x

/-- Arguments whose positions are all uniform agree with the nestings of the arguments at any
arguments of the parameters that vary, since these have no position. -/
theorem InstanceArgs.Agreeable.toSubst_withVarying {Γ Δ : Scope} {n : Nat}
    {ϰs : List ResumedNest} {νs : List (Nest Name)} {as : InstanceArgs 0 Γ (Δ.extend n)}
    (h : InstanceArgs.Agreeable sig names blocks ϰs νs as)
    (hu : ∀ {e : Scope.Entry} (x : Var (Δ.extend n) e), (Nesting.ofArgs νs x).isPlain = false →
      x.level < Δ.length)
    (bs : Args 0 Γ (List.replicate n ⟨.zero, .zero⟩)) {e : Scope.Entry} (x : Var (Δ.extend n) e) :
    ResumedNest.Agreeable sig names blocks (ResumedNesting.ofArgs ϰs x) (Nesting.ofArgs νs x)
      (((as.uniform n).withVarying bs).toSubst x) := by
  cases hx : (Nesting.ofArgs νs x).isPlain with
  | false =>
    rw [InstanceArgs.toSubst_uniform_withVarying as bs x (hu x hx)]
    exact h.toSubst x
  | true =>
    have hϰ := (h.toSubst x).isPlain
    rw [hx] at hϰ
    rw [Nest.isPlain_iff.1 hx]
    cases hk : ResumedNesting.ofArgs ϰs x with
    | plain => exact ResumedNest.Agreeable.plain _
    | _ => rw [hk] at hϰ; exact nomatch hϰ

theorem InstanceArgs.Agreeable.subst {Γ Γ' : Scope} (θ : Subst 0 Γ' Γ) :
    {Δ : Scope} → {ϰs : List ResumedNest} → {νs : List (Nest Name)} →
      {as : InstanceArgs 0 Γ Δ} → InstanceArgs.Agreeable sig names blocks ϰs νs as →
        InstanceArgs.Agreeable sig names blocks ϰs νs (as.subst θ)
  | _, [], [], .nil, _ => trivial
  | _, _ :: _, _ :: _, .snoc _ _, h =>
    ⟨h.1.subst _, InstanceArgs.Agreeable.subst θ h.2⟩

/-- At the position of a destructor, the variables of its scope have resumed nestings that agree
with their nestings at their images by the substitution of the observations, when the variables of
the scope of the destructors do: those of the destructors before it have no position. -/
theorem Destructors.Pos.agreeable_obsSubst {k' : Nat} {Γ' : Scope} {d : Name} {p q ς : Grade}
    {ps : List Parameter} (o : Name → (ps' : List Parameter) → Term 0 (Γ'.extend ps'.length)) :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k' Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k' Ξ ps} → {B : Term k' (Ξ.extend ps.length)} →
      {ψ : ResultOwnership Grade ps.length} → (hpos : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      {Λr : ResumedNesting Γ} → {Λ : Nesting Name Γ} → {θ : Subst 0 Γ' Γ} →
      (∀ {e : Scope.Entry} (x : Var Γ e),
        ResumedNest.Agreeable sig names blocks (Λr x) (Λ x) (θ x)) →
      ∀ {e : Scope.Entry} (z : Var Ξ e),
        ResumedNest.Agreeable sig names blocks (hpos.resumedNesting Λr z) (hpos.nesting @Λ z)
          (hpos.obsSubst o θ z)
  | _, _, _, _, _, _, _, .here, _, _, _, h, _, z => h z
  | _, _, _, _, _, _, _, .there hpos, _, _, _, h, _, z =>
    hpos.agreeable_obsSubst o (fun y => match y with
      | .zero => ResumedNest.Agreeable.plain _
      | .succ y => h y) z

theorem InstanceArgs.Agreeable.all_isPlain {Γ : Scope} :
    {Δ : Scope} → {ϰs : List ResumedNest} → {νs : List (Nest Name)} →
      {as : InstanceArgs 0 Γ Δ} → InstanceArgs.Agreeable sig names blocks ϰs νs as →
        ϰs.all ResumedNest.isPlain = νs.all Nest.isPlain
  | _, [], [], .nil, _ => rfl
  | _, _ :: _, _ :: _, .snoc _ _, h => by
    rw [List.all_cons, List.all_cons, h.1.isPlain, InstanceArgs.Agreeable.all_isPlain h.2]

theorem InstanceArgs.Agreeable.closedAt {Γ : Scope} :
    {Δ : Scope} → {ϰs : List ResumedNest} → {νs : List (Nest Name)} →
      {as : InstanceArgs 0 Γ Δ} → InstanceArgs.Agreeable sig names blocks ϰs νs as →
        ∀ ϰ ∈ ϰs, ϰ.ClosedAt blocks.length
  | _, [], [], .nil, _, _, hϰ => nomatch hϰ
  | _, _ :: _, _ :: _, .snoc _ _, h, _, .head _ => h.1.closedAt
  | _, _ :: _, _ :: _, .snoc _ _, h, _, .tail _ hϰ => InstanceArgs.Agreeable.closedAt h.2 _ hϰ

/-! ## Substitutions by Instances of the Block

A substitution that gives each variable a variable of its scope with the same resumed nesting, or an
instance of a type of the block, whose resumed nesting `mark` gives, keeps the resumed nesting of a
type, as `Term.nest_subst_marked` keeps its nesting. -/

section

variable {k : Nat} {maps : ResumedMaps} {mark : Name → Option ResumedNest}

/-- The substitution `θ` gives each variable of its scope, at the resumed nesting `Λ`, a variable of
the other scope at the same resumed nesting in `Λ'`, at arguments, or an instance of a type of the
block, whose resumed nesting `mark` gives. -/
def Subst.ResumedNestsMarked {Γ Δ : Scope} (mark : Name → Option ResumedNest) (θ : Subst k Γ Δ)
    (Λ : ResumedNesting Δ) (Λ' : ResumedNesting Γ) : Prop :=
  ∀ {e : Scope.Entry} (x : Var Δ e),
    (∃ (Ξ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
      (as : InstanceArgs k (Γ.extend e.params.length) Ξ),
      θ x = .inst D qs ls ps as ∧ mark D = some (Λ x)) ∨
      ∃ (y : Var Γ e) (us : Args k (Γ.extend e.params.length) e.params),
        θ x = .var (y.weakenN e.params.length) us ∧ Λ' y = Λ x

theorem Subst.ResumedNestsMarked.lift {Γ Δ : Scope} {e₀ : Scope.Entry} {θ : Subst k Γ Δ}
    {Λ : ResumedNesting Δ} {Λ' : ResumedNesting Γ}
    (h : Subst.ResumedNestsMarked mark θ Λ Λ') :
    Subst.ResumedNestsMarked mark (Subst.lift (e := e₀) θ) (ResumedNesting.lift Λ)
      (ResumedNesting.lift Λ') := by
  intro e x
  cases x with
  | zero => exact .inr ⟨.zero, Args.bound _, rfl, rfl⟩
  | succ x =>
    have e' : Subst.lift (e := e₀) θ (.succ x) = (θ x).rename (Ren.liftN _ Ren.weaken) := rfl
    rcases h x with ⟨Ξ, D, qs, ls, ps, as, hθ, hm⟩ | ⟨y, us, hθ, hν⟩
    · rw [show θ x = _ from hθ, Term.rename] at e'
      exact .inl ⟨_, _, _, _, _, _, e', hm⟩
    · rw [show θ x = _ from hθ, Term.rename, Ren.liftN_weakenN] at e'
      exact .inr ⟨.succ y, _, e', hν⟩

theorem Subst.ResumedNestsMarked.liftN :
    (n : Nat) → {Γ Δ : Scope} → {θ : Subst k Γ Δ} → {Λ : ResumedNesting Δ} →
      {Λ' : ResumedNesting Γ} → Subst.ResumedNestsMarked mark θ Λ Λ' →
        Subst.ResumedNestsMarked mark (Subst.liftN n θ) (ResumedNesting.liftN n Λ)
          (ResumedNesting.liftN n Λ')
  | 0, _, _, _, _, _, h => h
  | n + 1, Γ, Δ, _, _, _, h =>
    Subst.ResumedNestsMarked.liftN n (Γ := .var :: Γ) (Δ := .var :: Δ) h.lift

mutual

theorem Term.resumedNest_subst_marked :
    {Γ Δ : Scope} → {θ : Subst k Γ Δ} → {Λ : ResumedNesting Δ} → {Λ' : ResumedNesting Γ} →
      Subst.ResumedNestsMarked mark θ Λ Λ' → (A : Term k Δ) →
        (A.subst θ).resumedNest maps mark Λ' = A.resumedNest maps mark Λ
  | _, _, θ, _, _, h, .var x ts => by
    rw [Term.subst]
    rcases h x with ⟨Ξ, D, qs, ls, ps, as, hθ, hm⟩ | ⟨y, us, hθ, hν⟩
    · rw [show θ x = _ from hθ, Term.instantiate_eq_subst₀, Term.subst₀]
      simp only [Term.resumedNest, hm]
    · rw [show θ x = _ from hθ, Term.instantiate_eq_subst₀, Term.subst₀_var,
        Args.toSubst₀_weakenN]
      exact hν
  | _, _, _, _, _, h, .inst _ _ _ _ as => by
    rw [Term.subst, Term.resumedNest, Term.resumedNest, InstanceArgs.resumedNests_subst_marked h as]
  | _, _, _, _, _, _, .sort _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .const _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .ctor _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .recursor _ _ _ _ _ _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .obs _ _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .corec _ _ _ _ _ _ _ _ _ => by rw [Term.subst]; rfl
  | _, _, _, _, _, _, .equality .. | _, _, _, _, _, _, .refl ..
  | _, _, _, _, _, _, .transp .. | _, _, _, _, _, _, .propExt .. | _, _, _, _, _, _, .coind .. => by
    rw [Term.subst]; rfl

theorem InstanceArgs.resumedNests_subst_marked :
    {Γ Δ Ξ : Scope} → {θ : Subst k Γ Δ} → {Λ : ResumedNesting Δ} → {Λ' : ResumedNesting Γ} →
      Subst.ResumedNestsMarked mark θ Λ Λ' → (as : InstanceArgs k Δ Ξ) →
        (as.subst θ).resumedNests maps mark Λ' = as.resumedNests maps mark Λ
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, h, .snoc as B => by
    rw [InstanceArgs.subst, InstanceArgs.resumedNests, InstanceArgs.resumedNests,
      Term.resumedNest_subst_marked (h.liftN _) B, InstanceArgs.resumedNests_subst_marked h as]

end

end

/-! ## Agreement of a Type

A type whose variables have resumed nestings that agree with their nestings at their images, and
which is strictly positive in the variables with a position below declared types that have a map,
has a resumed nesting that agrees with its nesting, when the instances with a position do: these
are the instances of the declared types that have a map, whose agreement a well-formed signature
gives by recursion on the signature. -/

/-- Every instance of a declared type of the signature `Σ'`, at an admissible instance, that has a
map at the parameters whose arguments have a position, one of which has a position, has the
resumed nesting that `maps` gives it, which agrees with its nesting, below any maps, when its
arguments do. -/
def Signature.InstancesAgree (sig : Signature) (names : List Name) (sig' : Signature)
    (maps : ResumedMaps) : Prop :=
  ∀ {blocks : List (List Name)} {Γ Δ : Scope} {E : Name} {qs' : List Quality}
    {ls' : List (Level 0)} {ps' : List Grade} {as : InstanceArgs 0 Γ Δ}
    {ϰs : List ResumedNest} {νs : List (Nest Name)},
    (∃ (decl : TypeDeclaration) (_ : Δ = decl.scope) (hI : decl.AsMany qs' ls' ps'),
      sig'.HasDeclaredType E decl ∧ decl.constraint hI.inst) →
    (∀ (e : Scope.Entry) (y : Var Δ e), (Nesting.ofArgs νs y).isPlain = false →
      sig'.HasMapAt E y.level) →
    (∃ (e : Scope.Entry) (y : Var Δ e), (Nesting.ofArgs νs y).isPlain = false) →
    InstanceArgs.Agreeable sig names blocks ϰs νs as →
    ResumedNest.Agreeable sig names blocks (maps E qs' ps' ϰs) (.inst νs) (.inst E qs' ls' ps' as)

mutual

/-- A type `A` that satisfies `Term.Instanced`, strictly positive below the declared types that have
a map in the variables whose nestings in `Λ` have a position, has a resumed nesting that agrees with
its nesting once its levels are instantiated by `L` and its variables substituted by `φ`, when the
resumed nestings of its variables agree with their nestings at their images, and those of the
instances with a position do. -/
theorem Term.agreeable_of {sig' : Signature} {maps : ResumedMaps}
    (hI : Signature.InstancesAgree sig names sig' maps) {k' : Nat} (L : Fin k' → Level 0) :
    {Ψ Γ : Scope} → (A : Term k' Ψ) → A.Instanced sig' → (Λr : ResumedNesting Ψ) →
      (Λ : Nesting Name Ψ) → (φ : Subst 0 Γ Ψ) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive sig'.HasMapAt x A) →
      (∀ {e : Scope.Entry} (x : Var Ψ e),
        ResumedNest.Agreeable sig names blocks (Λr x) (Λ x) (φ x)) →
      ResumedNest.Agreeable sig names blocks (A.resumedNest maps (fun _ => none) Λr)
        (A.nest (fun _ => none) @Λ) ((A.substLevels L).subst φ)
  | _, _, .var x ts, _, _, _, φ, _, hφ => by
    rw [Term.resumedNest, Term.nest, Term.substLevels, Term.subst, Term.instantiate_eq_subst₀,
      Term.subst₀_eq_subst]
    exact (hφ x).subst _
  | _, _, .inst E qs' ls' ps' as, hA, Λr, Λ, φ, hpos, hφ => by
    simp only [Term.Instanced] at hA
    have hpos' : ∀ (e : Scope.Entry) (x : Var _ e), Λ x ≠ .plain →
        InstanceArgs.Positive sig'.HasMapAt (sig'.HasMapAt E) x as :=
          fun e x hx => (hpos e x hx).inst_args
    have hargs := InstanceArgs.agreeable_of hI L as hA.2 Λr Λ φ hpos' hφ
    have hn : Term.nest (fun _ => none) @Λ (.inst E qs' ls' ps' as) =
        Nest.ofArgs (as.nest (fun _ => none) @Λ) := rfl
    rw [hn]
    simp only [Term.resumedNest, hargs.all_isPlain]
    cases hall : (as.nest (fun _ => none) @Λ).all Nest.isPlain with
    | true =>
      simp only [Nest.ofArgs, hall, ↓reduceIte]
      exact ResumedNest.Agreeable.plain _
    | false =>
      simp only [Nest.ofArgs, hall, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨decl, hΔ, hJ, hD, hadm⟩ := hA.1
      rw [Term.substLevels, Term.subst]
      exact hI ⟨decl, hΔ, hJ.substLevels L, hD, hadm⟩
        (fun e y hy => InstanceArgs.marks_of_nest hpos' y fun h => by
          rw [h] at hy
          exact nomatch hy)
        (InstanceArgs.exists_ofArgs _ as hall) hargs
  | _, _, .sort _, _, _, _, _, _, _ | _, _, .const .., _, _, _, _, _, _
  | _, _, .ctor .., _, _, _, _, _, _ | _, _, .recursor .., _, _, _, _, _, _
  | _, _, .obs .., _, _, _, _, _, _ | _, _, .corec .., _, _, _, _, _, _
  | _, _, .equality .., _, _, _, _, _, _ | _, _, .refl .., _, _, _, _, _, _
  | _, _, .transp .., _, _, _, _, _, _ | _, _, .propExt .., _, _, _, _, _, _
  | _, _, .coind .., _, _, _, _, _, _ => ResumedNest.Agreeable.plain _
termination_by structural _ _ A => A

/-- The arguments `ā` of an instance of `E` agree, as `Term.agreeable_of` states of a type. -/
theorem InstanceArgs.agreeable_of {sig' : Signature} {maps : ResumedMaps}
    (hI : Signature.InstancesAgree sig names sig' maps) {k' : Nat} (L : Fin k' → Level 0)
    {E : Name} :
    {Ψ Γ Δ : Scope} → (as : InstanceArgs k' Ψ Δ) → as.Instanced sig' →
      (Λr : ResumedNesting Ψ) → (Λ : Nesting Name Ψ) → (φ : Subst 0 Γ Ψ) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        InstanceArgs.Positive sig'.HasMapAt (sig'.HasMapAt E) x as) →
      (∀ {e : Scope.Entry} (x : Var Ψ e),
        ResumedNest.Agreeable sig names blocks (Λr x) (Λ x) (φ x)) →
      InstanceArgs.Agreeable sig names blocks (as.resumedNests maps (fun _ => none) Λr)
        (as.nest (fun _ => none) @Λ) ((as.substLevels L).subst φ)
  | _, _, _, .nil, _, _, _, _, _, _ => by
    rw [InstanceArgs.resumedNests, InstanceArgs.nest]
    exact trivial
  | _, _, _, .snoc (e := e') as B, has, Λr, Λ, φ, hpos, hφ => by
    simp only [InstanceArgs.Instanced] at has
    rw [InstanceArgs.resumedNests, InstanceArgs.nest, InstanceArgs.substLevels,
      InstanceArgs.subst]
    refine ⟨Term.agreeable_of hI L B has.1 (ResumedNesting.liftN _ Λr) (Nesting.liftN _ @Λ)
      (Subst.liftN _ φ) (fun e z hz => ?_) (ResumedNest.Agreeable.liftN _ hφ),
      InstanceArgs.agreeable_of hI L as has.2 Λr Λ φ (fun e x hx => (hpos e x hx).snoc_inv.1) hφ⟩
    obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
    exact (hpos e x hx).snoc_inv.2
termination_by structural _ _ _ as => as

end

/-! ## Fields of a Data Type

The fields of a constructor of a block of data types none of whose fields is nested have resumed
nestings that agree with their nestings at any of their terms: a recursive field resumes its type of
the block, and another field has a type whose resumed nesting agrees with its nesting, as
`Term.agreeable_of` gives it. -/

/-- Variables whose resumed nestings agree with their nestings at their images keep it under a new
variable, which has no position, at the image `t`. -/
theorem ResumedNest.Agreeable.lift_single {Γ' : Scope} {Λr : ResumedNesting Γ'}
    {Λ : Nesting Name Γ'} {φ : Subst 0 [] Γ'} (t : Term 0 [])
    (hφ : ∀ {e : Scope.Entry} (x : Var Γ' e),
      ResumedNest.Agreeable sig names blocks (Λr x) (Λ x) (φ x)) :
    ∀ {e : Scope.Entry} (x : Var (.var :: Γ') e),
      ResumedNest.Agreeable sig names blocks (ResumedNesting.lift Λr x) (Nesting.lift @Λ x)
        ((Subst.lift φ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t))))
  | _, .zero => ResumedNest.Agreeable.plain _
  | _, .succ x => ((hφ x).rename _).subst _

/-- A closed field without position in its block, which satisfies `Term.Instanced`, strictly
positive in the variables with a position below the types of the block and the declared types that
have a map, has a resumed nesting that agrees with its nesting, as `Term.agreeable_of` gives it. -/
theorem Term.agrees_field {sig' : Signature} {maps : ResumedMaps}
    (hI : Signature.InstancesAgree sig names sig' maps) {decl : TypeDeclaration}
    (L : Fin decl.levels → Level 0) {Γ' : Scope} {A : Term decl.levels Γ'}
    {Λr : ResumedNesting Γ'} {Λ : Nesting Name Γ'} {φ : Subst 0 [] Γ'} (hA : A.Instanced sig')
    (hn : A.blockNest decl.names = .plain)
    (hpos : ∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
      Term.Positive (sig'.MapsIn decl) x A)
    (hφ : ∀ {e : Scope.Entry} (x : Var Γ' e),
      ResumedNest.Agreeable sig names blocks (Λr x) (Λ x) (φ x)) :
    ResumedNest.Agrees sig names blocks (A.resumedNest maps (fun _ => none) Λr)
      (A.nest (fun _ => none) @Λ) ((A.substLevels L).subst φ) := by
  have h := Term.agreeable_of hI L _ hA Λr Λ φ
    (fun e x hx => Term.Positive.hasMapAt (Λ := Nesting.plain) (fun _ _ => rfl)
      (hpos e x hx) hn) hφ (fun x => nomatch x)
  rwa [Term.subst_empty] at h

/-- The fields `Θ` of a constructor of a block of data types, none of which is nested, renamed by
`β`, at the levels `L` and the substitution `φ`, have below the map of the block resumed nestings
that agree with their nestings at any terms `t̄`, where `Λr` and `Λ` give the resumed nestings and
the nestings of the variables, when those of the variables agree at their images, and the fields are
strictly positive in the variables with a position. -/
theorem WfFields.agreeable {sigF : Signature} {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} {Ψ : Scope} {ν₀ : Nesting Nat Ψ}
    {as₀ : InstanceArgs decl.levels Ψ decl.scope} {ctx : Context decl.levels Ψ}
    {pts : List Parameter} {Θ : Telescope decl.levels Ψ pts} {κ₀ : Universe decl.levels}
    (h : WfFields sigF decl ι @ν₀ as₀ ctx Θ κ₀) {maps : ResumedMaps}
    (hm : maps.Shifts) (hI : Signature.InstancesAgree sig names sigF maps)
    (L : Fin decl.levels → Level 0)
    {Γ' : Scope} (β : Ren Γ' Ψ) (Λr : ResumedNesting Γ') (Λ : Nesting Name Γ')
    (φ : Subst 0 [] Γ') (ts : Args 0 [] pts) :
    (∀ ν ∈ Θ.nest decl.names, ∀ μs, ν ≠ .inst μs) →
    (∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
      Telescope.Positive (sigF.MapsIn decl) x (Θ.rename β)) →
    (∀ {e : Scope.Entry} (x : Var Γ' e),
      ResumedNest.Agreeable sig names blocks (Λr x) (Λ x) (φ x)) →
    ResumedNestFields.Agrees sig names blocks decl.names
      ((Θ.rename β).resumedNestFields maps (ResumedNest.recursions decl.names) Λr.shift) pts
      (Θ.nest decl.names)
      ((Θ.rename β).nestIn (fun _ => none) @Λ) ((((Θ.rename β).substLevels L).subst φ).typesAt ts)
    := by
  suffices H : Derivations.Conclusion
      (wfFields := fun sigF decl _ {Ψ} _ _ _ {pts} Θ _ _ =>
        Signature.InstancesAgree sig names sigF maps →
        ∀ (L : Fin decl.levels → Level 0) {Γ' : Scope} (β : Ren Γ' Ψ) (Λr : ResumedNesting Γ')
          (Λ : Nesting Name Γ') (φ : Subst 0 [] Γ') (ts : Args 0 [] pts),
        (∀ ν ∈ Θ.nest decl.names, ∀ μs, ν ≠ .inst μs) →
        (∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
          Telescope.Positive (sigF.MapsIn decl) x (Θ.rename β)) →
        (∀ {e : Scope.Entry} (x : Var Γ' e),
          ResumedNest.Agreeable sig names blocks (Λr x) (Λ x) (φ x)) →
        ResumedNestFields.Agrees sig names blocks decl.names
          ((Θ.rename β).resumedNestFields maps (ResumedNest.recursions decl.names) Λr.shift) pts
          (Θ.nest decl.names)
          ((Θ.rename β).nestIn (fun _ => none) @Λ)
          ((((Θ.rename β).substLevels L).subst φ).typesAt ts)) from
    H.wfFields h hI L β Λr Λ φ ts
  apply Derivations.induction
  case wfFields_nil =>
    intro sigF decl ι Ψ ν₀ as₀ ctx κ₀ hctx _ hI L Γ' β Λr Λ φ ts
    intros
    cases ts
    exact .nil
  case wfFields_cons =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A Θ κ₁ κ₀ hn hA hκ hν hΘ hp hA_ih hΘ_ih hI L Γ' β Λr
      Λ φ ts hnn hpos hφ
    cases ts with
    | cons t ts =>
    have hT : (((Θ.rename (Ren.lift β)).substLevels L).subst (Subst.lift φ)).subst₀
        (Subst₀.single t) = ((Θ.rename (Ren.lift β)).substLevels L).subst
          (fun x => (Subst.lift φ x).subst
            (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) := by
      rw [Telescope.subst₀_eq_subst]
      exact Telescope.subst_subst_of (fun _ => rfl) _
    have hrest := hΘ_ih hI L (Ren.lift β) (ResumedNesting.lift Λr) (Nesting.lift @Λ)
      (fun x => (Subst.lift φ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) ts
      (fun ν hν' => hnn ν (List.mem_cons_of_mem _ hν'))
      (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => (hpos e x hx).cons_inv.2)
      (ResumedNest.Agreeable.lift_single t hφ)
    simp only [Telescope.rename, Telescope.resumedNestFields, Telescope.nestIn,
      Telescope.substLevels, Telescope.subst, Telescope.typesAt, Telescope.nest]
    rw [hn, hT]
    rw [Term.resumedNest_recursions hm Λr ((Term.blockNest_rename decl.names β A).trans hn),
      ← ResumedNesting.shift_lift]
    exact .field (Term.agrees_field hI L ((HasType.instanced hA).rename β)
      ((Term.blockNest_rename decl.names β A).trans hn) (fun e x hx => (hpos e x hx).cons_inv.1)
      hφ) hrest
  case wfFields_positioned =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A Θ κ₁ κ₀ hn hν hA hκ hΘ hp hA_ih hΘ_ih hI L Γ' β Λr
      Λ φ ts hnn hpos hφ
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
    have hrest := hΘ_ih hI L (fun x => .succ (β x)) (ResumedNesting.lift Λr) (Nesting.lift @Λ)
      (fun x => (Subst.lift φ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) ts
      (fun ν hν' => hnn ν (List.mem_cons_of_mem _ (by rw [Telescope.nest_rename]; exact hν')))
      (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => hR ▸ (hpos e x hx).cons_inv.2)
      (ResumedNest.Agreeable.lift_single t hφ)
    simp only [Telescope.rename, Telescope.resumedNestFields, Telescope.nestIn,
      Telescope.substLevels, Telescope.subst, Telescope.typesAt, Telescope.nest]
    rw [hn, hT, hR, Telescope.nest_rename]
    rw [Term.resumedNest_recursions hm Λr ((Term.blockNest_rename decl.names β A).trans hn),
      ← ResumedNesting.shift_lift]
    exact .field (Term.agrees_field hI L ((HasType.instanced hA).rename β)
      ((Term.blockNest_rename decl.names β A).trans hn) (fun e x hx => (hpos e x hx).cons_inv.1)
      hφ) hrest
  case wfFields_recursive =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p D Θ κ₀ bs hD hbs hΘ hp hbs_ih hΘ_ih hI L Γ' β Λr Λ φ
      ts hnn hpos hφ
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
    have hrest := hΘ_ih hI L (fun x => .succ (β x)) (ResumedNesting.lift Λr) (Nesting.lift @Λ)
      (fun x => (Subst.lift φ x).subst (Subst.liftN _ (Subst₀.toSubst (Subst₀.single t)))) ts
      (fun ν hν' => hnn ν (List.mem_cons_of_mem _ (by rw [Telescope.nest_rename]; exact hν')))
      (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => hR ▸ (hpos e x hx).cons_inv.2)
      (ResumedNest.Agreeable.lift_single t hφ)
    simp only [Telescope.rename, Telescope.resumedNestFields, Telescope.nestIn,
      Telescope.substLevels, Telescope.subst, Telescope.typesAt, Telescope.nest]
    rw [Term.resumedNest_of_blockName
        ((Term.blockNest_eq_direct _).1 ((Term.blockNest_rename decl.names β _).trans hb)),
      hb, hT, hR, Telescope.nest_rename, ← ResumedNesting.shift_lift]
    exact .recursive hrest
  case wfFields_nested =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A₀ Θ κ₁ κ₀ μs hn hA₀ hκ hq hpos hpre hΘ hp hA₀_ih
      hΘ_ih hI L Γ' β Λr Λ φ ts hnn
    exact absurd hn (hnn _ List.mem_cons_self μs)
  all_goals intros; trivial

/-- The instances of the declared types of a well-formed signature that have a map agree, at the
resumed nestings of the signature: the resumed nesting of each case of a codata type is that of the
result of its destructor, and that of each field of a constructor of a data type that of its type,
in the signature before the type, which agrees with its nesting by recursion on this signature. -/
theorem Signature.instancesAgree (sig' : Signature) (hsig : WfSig sig')
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig' → Entry.typeDeclaration decl ∈ sig) :
    Signature.InstancesAgree sig names sig' (Signature.resumedMaps sig') := by
  intro blocks Γ Δ E qs' ls' ps' as ϰs νs hhead hmark hne has
  obtain ⟨declF, hΔ, hI, hD, hadm⟩ := hhead
  subst hΔ
  have hd := hsig.distinct
  obtain ⟨e₀, y₀, hy₀⟩ := hne
  have hDn : E ∈ declF.names := by
    rcases hD.2 with ⟨T', hT', rfl⟩ | ⟨T', hT', rfl⟩
    · exact TypeDeclaration.name_mem_names hT'
    · exact TypeDeclaration.codata_name_mem_names hT'
  obtain ⟨decl, T, hT, -, -⟩ | ⟨decl, T, hT, -⟩ := hmark e₀ y₀ hy₀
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
    have hIF : Signature.InstancesAgree sig names sigF (Signature.resumedMaps sigF) :=
      Signature.instancesAgree sigF (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf))
      (fun decl' h => hs decl' (Signature.subset_of_cons_suffix hsuf h))
    cases hdecl with
    | codata hb _ _ _ _ _ _ _ => exact absurd hT.2.1 (by simp [TypeDeclaration.dataTypes, hb])
    | data hb _ _ hΘF hpF _ _ huF =>
    obtain ⟨hTd, hTm', rfl⟩ := hT
    rw [hd.resumedMaps_data hsuf hTm' hI.toAsMany ϰs]
    intro θ
    rw [Term.subst]
    refine .data ⟨hs _ hTd, hTm', rfl⟩ hI
      (hd.resumedMaps_data hsuf hTm' hI.toAsMany ϰs ▸ sig'.closedAt_resumedMaps has.closedAt)
      (fun ⟨_, _, _, _, hi⟩ => ⟨_, TypeDeclaration.resumedNestCtors_get hI.toAsMany _ _ hi⟩)
      (fun ⟨i, j, T', con, hi⟩ fs hget bs ts => ?_)
    rw [TypeDeclaration.resumedNestCtors_get hI.toAsMany _ _ hi] at hget
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget)
    have hmem := List.mem_of_getElem? hi
    have hT'm : T' ∈ decl.dataTypes :=
      List.mem_of_getElem? (TypeDeclaration.dataTypes_getElem?_of_cases hmem)
    have hcon : con ∈ T'.constructors := (TypeDeclaration.mem_casesFrom hmem).2
    -- The positions of the arguments are uniform, as the block is positive only in such parameters.
    have hU : ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
        y.level < decl.uniformScope.length := fun y hy => by
      have h := huF T' hT'm y.level (Var.level_lt y) ((hTm y hy) T' hT'm).1
      rw [Scope.length_extend] at h
      exact Nat.lt_of_add_lt_add_right h
    have hW := WfFields.agreeable (blocks := blocks) (hΘF hI.inst hadm T' hT'm con hcon)
      (Signature.shifts_resumedMaps sigF) hIF hI.levelSubst
      (fun x => x) (ResumedNesting.ofArgs ϰs) (Nesting.ofArgs νs)
      (((as.subst θ).uniform decl.varying).withVarying bs).toSubst ts
      (fun ν hν μs => ((hTm y₀ hy₀) T' hT'm).2 hI.inst con hcon ν hν μs)
      (fun e x hx => by
        rw [Telescope.rename_id_of (fun _ => rfl)]
        exact hpF hI.inst hadm T' hT'm x ((hTm x (Nest.isPlain_eq_false hx)) T' hT'm).1 con
          hcon)
      ((has.subst θ).toSubst_withVarying hU bs)
    rw [Telescope.rename_id_of (fun _ => rfl), ResumedNesting.shift_ofArgs] at hW
    exact hW
  have he := hd.entry_unique hT.1 hD.1 (n := E)
    (hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1) hDn
  injection he with he
  subst he
  -- A codata type that has a map reaches no other type of its block, and has no nested destructor.
  have hdirect : ∀ c : decl.CodataCase hI.inst, c.T' = T →
      (c.T'.body hI.inst).Direct decl.names E := fun c hT' => by
    rcases hmark _ y₀ hy₀ with ⟨decl', T', hT'', -, hdir⟩ | ⟨decl', T', hT'', -⟩
    · obtain ⟨rfl, -⟩ := hd.hasCodataType_unique hT hT''
      exact hT' ▸ hdir T hT.2.1 hT.2.2 hI.inst
    · exact (hd.not_hasDataType_hasCodataType hT'' hT).elim
  have hnn : ∀ (c : decl.CodataCase hI.inst) {μs : List (Nest Name)}, c.T' = T →
      c.B.blockNest decl.names ≠ .inst μs := fun c μs hT' hB => by
    rcases (hdirect c hT').pos c.hd with h | h <;> exact nomatch h.symm.trans hB
  have hTmark : ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
      T.positive y.level = true := fun y hy => by
    rcases hmark _ y hy with ⟨decl', T', hT', hp', -⟩ | ⟨decl', T', hT', -⟩
    · obtain ⟨rfl, hTT⟩ := hd.hasCodataType_unique hT hT'
      cases hTT
      exact hp'
    · exact (hd.not_hasDataType_hasCodataType hT' hT).elim
  obtain ⟨sigF, hsuf, hdecl⟩ := hsig.wfTypeDeclaration hT.1
  have hIF : Signature.InstancesAgree sig names sigF (Signature.resumedMaps sigF) :=
    Signature.instancesAgree sigF (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf))
    (fun decl' h => hs decl' (Signature.subset_of_cons_suffix hsuf h))
  cases hdecl with
  | data hb _ _ _ _ _ _ =>
    have hT' := hT.2.1
    simp [TypeDeclaration.codataTypes, hb] at hT'
  | codata hb _ _ hds hpF _ _ huF =>
    have hnd := hd.destructors_nodup hT
    obtain ⟨hTd, hTm, rfl⟩ := hT
    -- The positions of the arguments are uniform, as the block is positive only in such parameters.
    have hU : ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
        y.level < decl.uniformScope.length := fun y hy => by
      have h := huF T hTm y.level (Var.level_lt y) (hTmark y hy)
      rw [Scope.length_extend] at h
      exact Nat.lt_of_add_lt_add_right h
    rw [Signature.Distinct.resumedMaps hd hsuf hTm hI.toAsMany ϰs]
    intro θ
    rw [Term.subst]
    have hget : ∀ c : decl.CodataCase hI.inst, c.T' = T →
        (decl.resumedNestCases (Signature.resumedMaps sigF) hI.toAsMany (ϰs.map (·.shift))
          decl.codataCases).get c.i = some (c.j, c.p, c.B.resumedNest (Signature.resumedMaps sigF)
            (ResumedNest.recursions decl.names) (ResumedNesting.liftN c.ps₁.length
              (c.hd.resumedNesting (ResumedNesting.ofArgs (ϰs.map (·.shift)))))) :=
        fun ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hc, hpos⟩ hT' => by
      obtain rfl : T = T' := hT'.symm
      rw [TypeDeclaration.resumedNestCases_get hI.toAsMany _ _ hc, hpos.grade hnd,
        hpos.resultResumedNest hnd]
      rfl
    have htype : ∀ c : decl.CodataCase hI.inst, c.T'.name = T.name → c.T' = T :=
      fun c => List.eq_of_nodup_map (TypeDeclaration.codataTypes_nodup (hd.nodup hTd))
        (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? c.hi)).1 hTm
    refine .codata ⟨hs _ hTd, hTm, rfl⟩ hI
      (fun c => c.B.resumedNest (Signature.resumedMaps sigF) (fun _ => none)
        (ResumedNesting.liftN c.ps₁.length (c.hd.resumedNesting (ResumedNesting.ofArgs ϰs))))
      (· = T.name) rfl (fun c hT' => ?_)
      (Signature.Distinct.resumedMaps hd hsuf hTm hI.toAsMany ϰs ▸
        sig'.closedAt_resumedMaps has.closedAt)
      (fun c hT' hBpl => ?_)
      (fun ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hc, hpos⟩ hT' hBpl bs t θ' => ?_)
      (fun c D hT' hBd => ?_)
      (fun c μs hT' hBi => (hnn c (htype c hT') hBi).elim)
      (fun c μs hT' hBi => (hnn c (htype c hT') hBi).elim)
    · rcases (hdirect c (htype c hT')).pos c.hd with hB | hB <;> rw [hB]
      · exact .plain
      · exact .direct rfl
    · rw [hget c (htype c hT'), ← ResumedNesting.shift_ofArgs, c.hd.resumedNesting_shift,
        ← ResumedNesting.shift_liftN,
        Term.resumedNest_recursions (Signature.shifts_resumedMaps sigF) _ hBpl]
    · obtain rfl : T = T' := (htype _ hT').symm
      refine Term.agreeable_of hIF hI.levelSubst B
        (((hds hI.inst hadm T hTm).instanced.pos hpos).1 hBpl) _ _ _
        (fun e z hz => ?_) (ResumedNest.Agreeable.liftN _ ?_) θ'
      · exact Term.Positive.hasMapAt (Λ := Nesting.plain) (fun _ _ => rfl)
          ((hpos.positive (fun e x hx => hpF hI.inst hadm T hTm x
            (hTmark x (Nest.isPlain_eq_false hx))) e z hz).mono
            fun _ _ => Signature.PositiveIn.mapsIn
              (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf)).distinct) hBpl
      · exact hpos.agreeable_obsSubst _ ((has.subst θ).toSubst_withVarying hU bs)
    · rw [hget c (htype c hT'), Term.resumedNest_of_blockName ((Term.blockNest_eq_direct _).1 hBd)]
termination_by sig'.length
decreasing_by
  -- The order of `Nat` by `≤` gives the decrease; `omega` would bring `Classical.choice`.
  all_goals exact List.IsSuffix.length_le hsuf

/-- The resumed nesting of a type at plain nestings does not change under a renaming. -/
theorem Term.resumedNest_rename {k : Nat} {maps : ResumedMaps}
    {mark : Name → Option ResumedNest} {Γ Δ : Scope} (ρ : Ren Γ Δ) (A : Term k Δ) :
    (A.rename ρ).resumedNest maps mark ResumedNesting.plain =
      A.resumedNest maps mark ResumedNesting.plain := by
  rw [Term.rename_eq_subst]
  exact Term.resumedNest_subst_marked (fun x => .inr ⟨ρ x, _, rfl, rfl⟩) A

end Sic.Core
