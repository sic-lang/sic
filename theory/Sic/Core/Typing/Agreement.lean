module

public import Sic.Core.Resumption.Agreement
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

variable {sig : Signature} {β : Type} {G : β → ResumedNest → Prop}

/-! ## Agreeable Types -/

theorem ResumedNest.Agrees.isPlain (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false) {ϰ : ResumedNest}
    {ν : Nest β} {T : Term 0 []} (h : ResumedNest.Agrees sig G ϰ ν T) :
    ϰ.isPlain = ν.isPlain := by
  cases h with
  | direct h => exact hG _ _ h
  | _ => rfl

/-- The resumed nestings of the positions below a map are positions when those of the positions out
of it are. -/
theorem ResumedNest.innerLeaf_isPlain (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false) {S : Name → Prop}
    {names : List Name} : ∀ b ϰ, ResumedNest.innerLeaf G S names b ϰ → ϰ.isPlain = false
  | .inl b, _, ⟨ϰ₀, h, rfl⟩ => (ϰ₀.isPlain_shift 0).trans (hG b ϰ₀ h)
  | .inr _, _, ⟨_, rfl⟩ => rfl

theorem ResumedNest.Agreeable.plain {Γ : Scope} (T : Term 0 Γ) :
    ResumedNest.Agreeable sig G .plain .plain T :=
  fun _ => .plain

theorem ResumedNest.Agreeable.isPlain (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false) {ϰ : ResumedNest}
    {ν : Nest β} {Γ : Scope} {T : Term 0 Γ} (h : ResumedNest.Agreeable sig G ϰ ν T) :
    ϰ.isPlain = ν.isPlain :=
  (h fun _ => .sort ⟨.type, .zero⟩).isPlain hG

theorem ResumedNest.Agreeable.subst {ϰ : ResumedNest} {ν : Nest β} {Γ Δ : Scope}
    {T : Term 0 Γ} (h : ResumedNest.Agreeable sig G ϰ ν T) (σ : Subst 0 Δ Γ) :
    ResumedNest.Agreeable sig G ϰ ν (T.subst σ) := fun θ => by
  rw [Term.subst_subst_of (θ₃ := fun x => (σ x).subst (Subst.liftN _ θ)) (fun _ => rfl)]
  exact h _

theorem ResumedNest.Agreeable.rename {ϰ : ResumedNest} {ν : Nest β} {Γ Δ : Scope}
    {T : Term 0 Γ} (h : ResumedNest.Agreeable sig G ϰ ν T) (α : Ren Δ Γ) :
    ResumedNest.Agreeable sig G ϰ ν (T.rename α) := by
  rw [Term.rename_eq_subst]
  exact h.subst _

/-- Variables whose resumed nestings agree with their nestings at their images keep it under new
variables, which have no position. -/
theorem ResumedNest.Agreeable.liftN {Γ Δ : Scope} :
    (n : Nat) → {Λr : ResumedNesting Γ} → {Λ : Nesting β Γ} → {φ : Subst 0 Δ Γ} →
      (∀ {e : Scope.Entry} (x : Var Γ e),
        ResumedNest.Agreeable sig G (Λr x) (Λ x) (φ x)) →
      ∀ {e : Scope.Entry} (z : Var (Γ.extend n) e),
        ResumedNest.Agreeable sig G (ResumedNesting.liftN n Λr z) (Nesting.liftN n @Λ z)
          (Subst.liftN n φ z)
  | 0, _, _, _, h, _, z => h z
  | n + 1, Λr, Λ, φ, h, _, z =>
    ResumedNest.Agreeable.liftN (Γ := .var :: Γ) (Δ := .var :: Δ) n
      (Λr := ResumedNesting.lift Λr) (Λ := Nesting.lift @Λ) (φ := Subst.lift φ)
      (fun y => match y with
        | .zero => ResumedNest.Agreeable.plain _
        | .succ y => (h y).rename _) z

theorem InstanceArgs.Agreeable.toSubst {Γ : Scope} :
    {Δ : Scope} → {ϰs : List ResumedNest} → {νs : List (Nest β)} →
      {as : InstanceArgs 0 Γ Δ} → InstanceArgs.Agreeable sig G ϰs νs as →
      ∀ {e : Scope.Entry} (x : Var Δ e),
        ResumedNest.Agreeable sig G (ResumedNesting.ofArgs ϰs x) (Nesting.ofArgs νs x)
          (as.toSubst x)
  | _, [], [], .nil, _, _, x => nomatch x
  | _, _ :: _, _ :: _, .snoc _ _, h, _, .zero => h.1
  | _, _ :: _, _ :: _, .snoc _ _, h, _, .succ x => InstanceArgs.Agreeable.toSubst h.2 x

/-- Arguments whose positions are all uniform agree with the nestings of the arguments at any
arguments of the parameters that vary, since these have no position. -/
theorem InstanceArgs.Agreeable.toSubst_withVarying
    (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false) {Γ Δ : Scope} {n : Nat} {ϰs : List ResumedNest}
    {νs : List (Nest β)} {as : InstanceArgs 0 Γ (Δ.extend n)}
    (h : InstanceArgs.Agreeable sig G ϰs νs as)
    (hu : ∀ {e : Scope.Entry} (x : Var (Δ.extend n) e), (Nesting.ofArgs νs x).isPlain = false →
      x.level < Δ.length)
    (bs : Args 0 Γ (List.replicate n ⟨.zero, .zero⟩)) {e : Scope.Entry} (x : Var (Δ.extend n) e) :
    ResumedNest.Agreeable sig G (ResumedNesting.ofArgs ϰs x) (Nesting.ofArgs νs x)
      (((as.uniform n).withVarying bs).toSubst x) := by
  cases hx : (Nesting.ofArgs νs x).isPlain with
  | false =>
    rw [InstanceArgs.toSubst_uniform_withVarying as bs x (hu x hx)]
    exact h.toSubst x
  | true =>
    have hϰ := (h.toSubst x).isPlain hG
    rw [hx] at hϰ
    rw [Nest.isPlain_iff.1 hx]
    cases hk : ResumedNesting.ofArgs ϰs x with
    | plain => exact ResumedNest.Agreeable.plain _
    | _ => rw [hk] at hϰ; exact nomatch hϰ

theorem InstanceArgs.Agreeable.subst {Γ Γ' : Scope} (θ : Subst 0 Γ' Γ) :
    {Δ : Scope} → {ϰs : List ResumedNest} → {νs : List (Nest β)} →
      {as : InstanceArgs 0 Γ Δ} → InstanceArgs.Agreeable sig G ϰs νs as →
        InstanceArgs.Agreeable sig G ϰs νs (as.subst θ)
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
      {Λr : ResumedNesting Γ} → {Λ : Nesting β Γ} → {θ : Subst 0 Γ' Γ} →
      (∀ {e : Scope.Entry} (x : Var Γ e),
        ResumedNest.Agreeable sig G (Λr x) (Λ x) (θ x)) →
      ∀ {e : Scope.Entry} (z : Var Ξ e),
        ResumedNest.Agreeable sig G (hpos.resumedNesting Λr z) (hpos.nesting @Λ z)
          (hpos.obsSubst o θ z)
  | _, _, _, _, _, _, _, .here, _, _, _, h, _, z => h z
  | _, _, _, _, _, _, _, .there hpos, _, _, _, h, _, z =>
    hpos.agreeable_obsSubst o (fun y => match y with
      | .zero => ResumedNest.Agreeable.plain _
      | .succ y => h y) z

theorem InstanceArgs.Agreeable.all_isPlain (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false) {Γ : Scope} :
    {Δ : Scope} → {ϰs : List ResumedNest} → {νs : List (Nest β)} →
      {as : InstanceArgs 0 Γ Δ} → InstanceArgs.Agreeable sig G ϰs νs as →
        ϰs.all ResumedNest.isPlain = νs.all Nest.isPlain
  | _, [], [], .nil, _ => rfl
  | _, _ :: _, _ :: _, .snoc _ _, h => by
    rw [List.all_cons, List.all_cons, h.1.isPlain hG, InstanceArgs.Agreeable.all_isPlain hG h.2]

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
resumed nesting that `maps` gives it, which agrees with its nesting, at any positions, when its
arguments do. -/
def Signature.InstancesAgree (sig sig' : Signature) (maps : ResumedMaps) : Prop :=
  ∀ {β : Type} {G : β → ResumedNest → Prop}, (∀ b ϰ, G b ϰ → ϰ.isPlain = false) →
    ∀ {Γ Δ : Scope} {E : Name} {qs' : List Quality} {ls' : List (Level 0)} {ps' : List Grade}
      {as : InstanceArgs 0 Γ Δ} {ϰs : List ResumedNest} {νs : List (Nest β)},
    (∃ (decl : TypeDeclaration) (_ : Δ = decl.scope) (hI : decl.AsMany qs' ls' ps'),
      sig'.HasDeclaredType E decl ∧ decl.constraint hI.inst) →
    (∀ (e : Scope.Entry) (y : Var Δ e), (Nesting.ofArgs νs y).isPlain = false →
      sig'.HasMapAt E y.level) →
    (∃ (e : Scope.Entry) (y : Var Δ e), (Nesting.ofArgs νs y).isPlain = false) →
    InstanceArgs.Agreeable sig G ϰs νs as →
    ResumedNest.Agreeable sig G (maps E qs' ps' ϰs) (.inst νs) (.inst E qs' ls' ps' as)

mutual

/-- A type `A` that satisfies `Term.Instanced`, strictly positive below the declared types that have
a map in the variables whose nestings in `Λ` have a position, has a resumed nesting that agrees with
its nesting once its levels are instantiated by `L` and its variables substituted by `φ`, when the
resumed nestings of its variables agree with their nestings at their images, and those of the
instances with a position do. -/
theorem Term.agreeable_of {sig' : Signature} {maps : ResumedMaps}
    (hI : Signature.InstancesAgree sig sig' maps) (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false)
    {k' : Nat} (L : Fin k' → Level 0) :
    {Ψ Γ : Scope} → (A : Term k' Ψ) → A.Instanced sig' → (Λr : ResumedNesting Ψ) →
      (Λ : Nesting β Ψ) → (φ : Subst 0 Γ Ψ) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive sig'.HasMapAt x A) →
      (∀ {e : Scope.Entry} (x : Var Ψ e),
        ResumedNest.Agreeable sig G (Λr x) (Λ x) (φ x)) →
      ResumedNest.Agreeable sig G (A.resumedNest maps (fun _ => none) Λr)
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
    have hargs := InstanceArgs.agreeable_of hI hG L as hA.2 Λr Λ φ hpos' hφ
    have hn : Term.nest (fun _ => none) @Λ (.inst E qs' ls' ps' as) =
        Nest.ofArgs (as.nest (fun _ => none) @Λ) := rfl
    rw [hn]
    simp only [Term.resumedNest, hargs.all_isPlain hG]
    cases hall : (as.nest (fun _ => none) @Λ).all Nest.isPlain with
    | true =>
      simp only [Nest.ofArgs, hall, ↓reduceIte]
      exact ResumedNest.Agreeable.plain _
    | false =>
      simp only [Nest.ofArgs, hall, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨decl, hΔ, hJ, hD, hadm⟩ := hA.1
      rw [Term.substLevels, Term.subst]
      exact hI hG ⟨decl, hΔ, hJ.substLevels L, hD, hadm⟩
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
    (hI : Signature.InstancesAgree sig sig' maps) (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false)
    {k' : Nat} (L : Fin k' → Level 0) {E : Name} :
    {Ψ Γ Δ : Scope} → (as : InstanceArgs k' Ψ Δ) → as.Instanced sig' →
      (Λr : ResumedNesting Ψ) → (Λ : Nesting β Ψ) → (φ : Subst 0 Γ Ψ) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        InstanceArgs.Positive sig'.HasMapAt (sig'.HasMapAt E) x as) →
      (∀ {e : Scope.Entry} (x : Var Ψ e),
        ResumedNest.Agreeable sig G (Λr x) (Λ x) (φ x)) →
      InstanceArgs.Agreeable sig G (as.resumedNests maps (fun _ => none) Λr)
        (as.nest (fun _ => none) @Λ) ((as.substLevels L).subst φ)
  | _, _, _, .nil, _, _, _, _, _, _ => by
    rw [InstanceArgs.resumedNests, InstanceArgs.nest]
    exact trivial
  | _, _, _, .snoc (e := e') as B, has, Λr, Λ, φ, hpos, hφ => by
    simp only [InstanceArgs.Instanced] at has
    rw [InstanceArgs.resumedNests, InstanceArgs.nest, InstanceArgs.substLevels,
      InstanceArgs.subst]
    refine ⟨Term.agreeable_of hI hG L B has.1 (ResumedNesting.liftN _ Λr) (Nesting.liftN _ @Λ)
      (Subst.liftN _ φ) (fun e z hz => ?_) (ResumedNest.Agreeable.liftN _ hφ),
      InstanceArgs.agreeable_of hI hG L as has.2 Λr Λ φ (fun e x hx => (hpos e x hx).snoc_inv.1) hφ⟩
    obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
    exact (hpos e x hx).snoc_inv.2
termination_by structural _ _ _ as => as

end

/-! ## Agreement below a Map

A type below the map of a block has the positions of the arguments and the types of the block: when
it holds no type of the block, its resumed nesting out of the map gives that below it, and when it
is one, it resumes this type. -/

/-- A type that holds no type of the block whose types are named `names`, and whose resumed nesting
agrees with its nesting, has below the map of the block a resumed nesting that agrees with its
nesting. -/
theorem ResumedNest.Agrees.inner {k : Nat} {maps : ResumedMaps} (hm : maps.Shifts)
    {names : List Name} {Γ : Scope} {A : Term k Γ} (hn : A.blockNest names = .plain)
    {Λr : ResumedNesting Γ} {Λ : Nesting β Γ} {Λ' : Nesting (β ⊕ Name) Γ}
    (hΛ : ∀ (e : Scope.Entry) (x : Var Γ e), (Λ x).map .inl = Λ' x) {S : Name → Prop}
    {T : Term 0 []}
    (h : ResumedNest.Agrees sig G (A.resumedNest maps (fun _ => none) Λr)
      (A.nest (fun _ => none) @Λ) T) :
    ResumedNest.Agrees sig (ResumedNest.innerLeaf G S names)
      (A.resumedNest maps (ResumedNest.recursions names) Λr.shift)
      (A.nest (Nest.marks names .inr) @Λ') T := by
  rw [Term.resumedNest_recursions hm Λr hn,
    Term.nest_marks_of_blockNest names .inr (Λ₀ := Nesting.plain) (fun _ _ => rfl) Λ' A hn,
    ← show _ = A.nest (fun _ => none) @Λ' from Term.nest_map .inl (fun _ => none) hΛ A]
  exact h.op .shift_op Sum.inl 0
    (G' := ResumedNest.innerLeaf G S names) fun b ϰ h => ⟨ϰ, h, rfl⟩

/-- A type of the block whose types are named `names` has below the map of the block a resumed
nesting that agrees with its nesting. -/
theorem ResumedNest.Agrees.inner_direct {k : Nat} {maps : ResumedMaps} {names : List Name}
    {Γ : Scope} {A : Term k Γ} {D : Name} (hn : A.blockNest names = .direct D)
    (Λr : ResumedNesting Γ) (Λ : Nesting (β ⊕ Name) Γ) {S : Name → Prop} (hD : S D)
    (T : Term 0 []) :
    ResumedNest.Agrees sig (ResumedNest.innerLeaf G S names)
      (A.resumedNest maps (ResumedNest.recursions names) Λr) (A.nest (Nest.marks names .inr) @Λ)
      T := by
  rw [Term.resumedNest_of_blockName ((Term.blockNest_eq_direct A).1 hn),
    (Term.nest_marks_of_blockNest_direct names .inr Λ hn).1]
  exact .direct ⟨hD, rfl⟩

/-! ## Fields of a Data Type

The fields of a constructor of a block of data types none of whose fields is nested have resumed
nestings that agree with their nestings at any of their terms: a recursive field resumes its type of
the block, and another field has a type whose resumed nesting agrees with its nesting, as
`Term.agreeable_of` gives it. -/

/-- Variables whose resumed nestings agree with their nestings at their images keep it with a new
variable, which has no position, at the image `t`. -/
theorem ResumedNest.Agreeable.snoc {Γ : Scope} {Λr : ResumedNesting Γ} {Λ : Nesting β Γ}
    {φ : Subst 0 [] Γ} (t : Term 0 [])
    (hφ : ∀ {e : Scope.Entry} (x : Var Γ e),
      ResumedNest.Agreeable sig G (Λr x) (Λ x) (φ x)) :
    ∀ {e : Scope.Entry} (x : Var (.var :: Γ) e),
      ResumedNest.Agreeable sig G (ResumedNesting.lift Λr x) (Nesting.lift @Λ x)
        (Subst.snoc (e := .var) φ t x)
  | _, .zero => ResumedNest.Agreeable.plain _
  | _, .succ x => hφ x

/-- A closed field without position in its block, which satisfies `Term.Instanced`, strictly
positive in the variables with a position below the types of the block and the declared types that
have a map, has a resumed nesting that agrees with its nesting, as `Term.agreeable_of` gives it. -/
theorem Term.agrees_field {sig' : Signature} {maps : ResumedMaps}
    (hI : Signature.InstancesAgree sig sig' maps) (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false)
    {decl : TypeDeclaration} (L : Fin decl.levels → Level 0) {Γ' : Scope}
    {A : Term decl.levels Γ'} {Λr : ResumedNesting Γ'} {Λ : Nesting β Γ'} {φ : Subst 0 [] Γ'}
    (hA : A.Instanced sig') (hn : A.blockNest decl.names = .plain)
    (hpos : ∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
      Term.Positive (sig'.MapsIn decl) x A)
    (hφ : ∀ {e : Scope.Entry} (x : Var Γ' e),
      ResumedNest.Agreeable sig G (Λr x) (Λ x) (φ x)) :
    ResumedNest.Agrees sig G (A.resumedNest maps (fun _ => none) Λr)
      (A.nest (fun _ => none) @Λ) ((A.substLevels L).subst φ) := by
  have h := Term.agreeable_of hI hG L _ hA Λr Λ φ
    (fun e x hx => Term.Positive.hasMapAt (Λ := Nesting.plain) (fun _ _ => rfl)
      (hpos e x hx) hn) hφ (fun x => nomatch x)
  rwa [Term.subst_empty] at h

/-- The fields `Θ` of a constructor of a block of data types, none of which is nested, renamed by
`ρ`, at the levels `L` and the substitution `φ`, have below the map of the block resumed nestings
that agree with their nestings, where `Λr` and `Λ` give the resumed nestings and the nestings of the
variables out of the map, when those of the variables agree at their images, and the fields are
strictly positive in the variables with a position. -/
theorem WfFields.agreeable {sigF : Signature} {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} {Ψ : Scope} {ν₀ : Nesting Nat Ψ}
    {as₀ : InstanceArgs decl.levels Ψ decl.scope} {ctx : Context decl.levels Ψ}
    {pts : List Parameter} {Θ : Telescope decl.levels Ψ pts} {κ₀ : Universe decl.levels}
    (h : WfFields sigF decl ι @ν₀ as₀ ctx Θ κ₀) {maps : ResumedMaps} (hm : maps.Shifts)
    (hI : Signature.InstancesAgree sig sigF maps) (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false)
    (L : Fin decl.levels → Level 0) {Γ' : Scope} (ρ : Ren Γ' Ψ) (Λr : ResumedNesting Γ')
    (Λ : Nesting β Γ') (Λ' : Nesting (β ⊕ Name) Γ') (φ : Subst 0 [] Γ') :
    (∀ (e : Scope.Entry) (x : Var Γ' e), (Λ x).map .inl = Λ' x) →
    (∀ ν ∈ Θ.nest decl.names, ∀ μs, ν ≠ .inst μs) →
    (∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
      Telescope.Positive (sigF.MapsIn decl) x (Θ.rename ρ)) →
    (∀ {e : Scope.Entry} (x : Var Γ' e),
      ResumedNest.Agreeable sig G (Λr x) (Λ x) (φ x)) →
    ResumedNestFields.Agrees sig (ResumedNest.innerLeaf G (fun _ => True) decl.names)
      (Nest.marks decl.names .inr) @Λ' ((Θ.rename ρ).substLevels L) @φ
      ((Θ.rename ρ).resumedNestFields maps (ResumedNest.recursions decl.names) Λr.shift) := by
  suffices H : Derivations.Conclusion
      (wfFields := fun sigF decl _ {Ψ} _ _ _ {_} Θ _ _ =>
        Signature.InstancesAgree sig sigF maps →
        ∀ (L : Fin decl.levels → Level 0) {Γ' : Scope} (ρ : Ren Γ' Ψ) (Λr : ResumedNesting Γ')
          (Λ : Nesting β Γ') (Λ' : Nesting (β ⊕ Name) Γ') (φ : Subst 0 [] Γ'),
        (∀ (e : Scope.Entry) (x : Var Γ' e), (Λ x).map .inl = Λ' x) →
        (∀ ν ∈ Θ.nest decl.names, ∀ μs, ν ≠ .inst μs) →
        (∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
          Telescope.Positive (sigF.MapsIn decl) x (Θ.rename ρ)) →
        (∀ {e : Scope.Entry} (x : Var Γ' e),
          ResumedNest.Agreeable sig G (Λr x) (Λ x) (φ x)) →
        ResumedNestFields.Agrees sig (ResumedNest.innerLeaf G (fun _ => True) decl.names)
          (Nest.marks decl.names .inr) @Λ' ((Θ.rename ρ).substLevels L) @φ
          ((Θ.rename ρ).resumedNestFields maps (ResumedNest.recursions decl.names) Λr.shift)) from
    H.wfFields h hI L ρ Λr Λ Λ' φ
  apply Derivations.induction
  case wfFields_nil =>
    intros
    exact .nil
  case wfFields_cons =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A Θ κ₁ κ₀ hn hA hκ hν hΘ hp hA_ih hΘ_ih hI L Γ' ρ Λr
      Λ Λ' φ hΛ hnn hpos hφ
    have hn' := (Term.blockNest_rename decl.names ρ A).trans hn
    simp only [Telescope.rename, Telescope.resumedNestFields, Telescope.substLevels]
    refine .cons ?_ fun t => ?_
    · rw [Term.nest_substLevels]
      exact (Term.agrees_field hI hG L ((HasType.instanced hA).rename ρ) hn'
        (fun e x hx => (hpos e x hx).cons_inv.1) hφ).inner hm hn' hΛ
    · rw [← ResumedNesting.shift_lift]
      exact hΘ_ih hI L (Ren.lift ρ) (ResumedNesting.lift Λr) (Nesting.lift @Λ)
        (Nesting.lift @Λ') (Subst.snoc φ t) (Nesting.lift_map (.inl : β → β ⊕ Name) hΛ)
        (fun ν hν' => hnn ν (List.mem_cons_of_mem _ hν'))
        (fun e x hx => match x, hx with
          | .zero, hx => absurd rfl hx
          | .succ x, hx => (hpos e x hx).cons_inv.2)
        (ResumedNest.Agreeable.snoc t hφ)
  case wfFields_positioned =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A Θ κ₁ κ₀ hn hν hA hκ hΘ hp hA_ih hΘ_ih hI L Γ' ρ Λr
      Λ Λ' φ hΛ hnn hpos hφ
    have hn' := (Term.blockNest_rename decl.names ρ A).trans hn
    have hR : (Θ.rename Ren.weaken).rename (Ren.lift (e := .var) ρ) =
        Θ.rename (fun x => .succ (ρ x)) := Telescope.rename_rename_of (fun _ => rfl) Θ
    simp only [Telescope.rename, Telescope.resumedNestFields, Telescope.substLevels]
    refine .cons ?_ fun t => ?_
    · rw [Term.nest_substLevels]
      exact (Term.agrees_field hI hG L ((HasType.instanced hA).rename ρ) hn'
        (fun e x hx => (hpos e x hx).cons_inv.1) hφ).inner hm hn' hΛ
    · rw [← ResumedNesting.shift_lift, hR]
      exact hΘ_ih hI L (fun x => .succ (ρ x)) (ResumedNesting.lift Λr) (Nesting.lift @Λ)
        (Nesting.lift @Λ') (Subst.snoc φ t) (Nesting.lift_map (.inl : β → β ⊕ Name) hΛ)
        (fun ν hν' => hnn ν (List.mem_cons_of_mem _ (by rw [Telescope.nest_rename]; exact hν')))
        (fun e x hx => match x, hx with
          | .zero, hx => absurd rfl hx
          | .succ x, hx => hR ▸ (hpos e x hx).cons_inv.2)
        (ResumedNest.Agreeable.snoc t hφ)
  case wfFields_recursive =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p D Θ κ₀ bs hD hbs hΘ hp hbs_ih hΘ_ih hI L Γ' ρ Λr Λ
      Λ' φ hΛ hnn hpos hφ
    have hR : (Θ.rename Ren.weaken).rename (Ren.lift (e := .var) ρ) =
        Θ.rename (fun x => .succ (ρ x)) := Telescope.rename_rename_of (fun _ => rfl) Θ
    have hb : (decl.blockInstance ι D ((as₀.uniform decl.varying).withVarying bs)).blockNest
        decl.names = .direct D := by
      simp [TypeDeclaration.blockInstance, Term.blockNest, Term.nest, Nest.marks, hD]
    simp only [Telescope.rename, Telescope.resumedNestFields, Telescope.substLevels]
    refine .cons ?_ fun t => ?_
    · rw [Term.nest_substLevels]
      exact .inner_direct ((Term.blockNest_rename decl.names ρ _).trans hb) _ _ trivial _
    · rw [← ResumedNesting.shift_lift, hR]
      exact hΘ_ih hI L (fun x => .succ (ρ x)) (ResumedNesting.lift Λr) (Nesting.lift @Λ)
        (Nesting.lift @Λ') (Subst.snoc φ t) (Nesting.lift_map (.inl : β → β ⊕ Name) hΛ)
        (fun ν hν' => hnn ν (List.mem_cons_of_mem _ (by rw [Telescope.nest_rename]; exact hν')))
        (fun e x hx => match x, hx with
          | .zero, hx => absurd rfl hx
          | .succ x, hx => hR ▸ (hpos e x hx).cons_inv.2)
        (ResumedNest.Agreeable.snoc t hφ)
  case wfFields_nested =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A₀ Θ κ₁ κ₀ μs hn hA₀ hκ hq hpos hpre hΘ hp hA₀_ih
      hΘ_ih hI L Γ' ρ Λr Λ Λ' φ hΛ hnn
    exact absurd hn (hnn _ List.mem_cons_self μs)
  all_goals intros; trivial

/-- The instances of the declared types of a well-formed signature that have a map agree, at the
resumed nestings of the signature: the resumed nesting of each case of a codata type is that of the
result of its destructor, and that of each field of a constructor of a data type that of its type,
in the signature before the type, which agrees with its nesting by recursion on this signature. -/
theorem Signature.instancesAgree (sig' : Signature) (hsig : WfSig sig')
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig' → Entry.typeDeclaration decl ∈ sig) :
    Signature.InstancesAgree sig sig' (Signature.resumedMaps sig') := by
  intro β G hG Γ Δ E qs' ls' ps' as ϰs νs hhead hmark hne has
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
    have hIF : Signature.InstancesAgree sig sigF (Signature.resumedMaps sigF) :=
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
      rfl (fun ⟨_, _, _, _, hi⟩ => ⟨_, TypeDeclaration.resumedNestCtors_get hI.toAsMany _ _ hi⟩)
      (fun ⟨i, j, T', con, hi⟩ fs hget bs => ?_)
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
    have hW := WfFields.agreeable (hΘF hI.inst hadm T' hT'm con hcon)
      (Signature.shifts_resumedMaps sigF) hIF hG hI.levelSubst
      (fun x => x) (ResumedNesting.ofArgs ϰs) (Nesting.ofArgs νs) (innerNesting νs)
      (((as.subst θ).uniform decl.varying).withVarying bs).toSubst (fun _ _ => rfl)
      (fun ν hν μs => ((hTm y₀ hy₀) T' hT'm).2 hI.inst con hcon ν hν μs)
      (fun e x hx => by
        rw [Telescope.rename_id_of (fun _ => rfl)]
        exact hpF hI.inst hadm T' hT'm x ((hTm x (Nest.isPlain_eq_false hx)) T' hT'm).1 con
          hcon)
      ((has.subst θ).toSubst_withVarying hG hU bs)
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
  have hTmark : ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
      T.positive y.level = true := fun y hy => by
    rcases hmark _ y hy with ⟨decl', T', hT', hp', -⟩ | ⟨decl', T', hT', -⟩
    · obtain ⟨rfl, hTT⟩ := hd.hasCodataType_unique hT hT'
      cases hTT
      exact hp'
    · exact (hd.not_hasDataType_hasCodataType hT' hT).elim
  obtain ⟨sigF, hsuf, hdecl⟩ := hsig.wfTypeDeclaration hT.1
  have hIF : Signature.InstancesAgree sig sigF (Signature.resumedMaps sigF) :=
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
    refine .codata ⟨hs _ hTd, hTm, rfl⟩ hI rfl (· = T.name) rfl
      (fun c hT' => ⟨_, hget c (htype c hT')⟩)
      (fun ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hc, hpos⟩ hT' ϰ hϰ bs o ts => ?_)
    rw [hget _ (htype _ hT')] at hϰ
    obtain rfl := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hϰ)).2).2
    obtain rfl : T = T' := (htype _ hT').symm
    dsimp only
    rcases (hdirect ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc, hpos⟩ rfl).pos hpos with hB | hB
    · rw [← ResumedNesting.shift_ofArgs, hpos.resumedNesting_shift, ← ResumedNesting.shift_liftN]
      refine ResumedNest.Agrees.inner (Signature.shifts_resumedMaps sigF) hB
        (Nesting.liftN_map _ _ (hpos.nesting_map _ fun _ _ => rfl)) ?_
      have h := Term.agreeable_of hIF hG hI.levelSubst B
        (((hds hI.inst hadm T hTm).instanced.pos hpos).1 hB) _ _ _
        (fun e z hz => Term.Positive.hasMapAt (Λ := Nesting.plain) (fun _ _ => rfl)
          ((hpos.positive (fun e x hx => hpF hI.inst hadm T hTm x
            (hTmark x (Nest.isPlain_eq_false hx))) e z hz).mono
            fun _ _ => Signature.PositiveIn.mapsIn
              (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf)).distinct) hB)
        (ResumedNest.Agreeable.liftN _
          (hpos.agreeable_obsSubst o ((has.subst θ).toSubst_withVarying hG hU bs))) ts.toSubst
      rwa [Term.subst_subst_of fun x => (Subst.append_eq_liftN _ _ x).symm] at h
    · exact .inner_direct (S := (· = T.name)) hB _ _ rfl _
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
