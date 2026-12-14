module

public import Sic.Core.Typing.Resumption
import Sic.Core.Positivity.Nesting
import Sic.Core.Resumption.Positivity
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature

/-!
# Agreement of the Resumed Nestings

This module proves that the resumed nesting of the result of each destructor of a codata type of a
well-formed signature, which the erasure of a corecursor reads, agrees with the nesting at which
the observation of the corecursor resumes its branch, `ResumedNest.Agrees`.

The resumed nesting reads the cases of a codata type that has a map through the entries of the
signature before its declaration, and a well-formed signature checks a declaration in these entries,
so that each instance that the nesting of a type reads is an instance of a type that they declare.
The proof follows the existence of the resumption, `Term.resumable_of`: by recursion on the
signature, as its well-formedness is, and on the type, as its nesting is.

ADE have no declared types, and no corecursor.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {sig : Signature} {names : List Name}

/-! ## Agreeable Types -/

theorem ResumedNest.Agrees.isPlain {ϰ : ResumedNest} {ν : Nest Name} {T : Term 0 []}
    (h : ResumedNest.Agrees sig names ϰ ν T) : ϰ.isPlain = ν.isPlain := by
  cases h <;> rfl

theorem ResumedNest.Agreeable.plain {Γ : Scope} (T : Term 0 Γ) :
    ResumedNest.Agreeable sig names .plain .plain T :=
  fun _ => .plain

theorem ResumedNest.Agreeable.isPlain {ϰ : ResumedNest} {ν : Nest Name} {Γ : Scope}
    {T : Term 0 Γ} (h : ResumedNest.Agreeable sig names ϰ ν T) : ϰ.isPlain = ν.isPlain :=
  (h fun _ => .sort ⟨.type, .zero⟩).isPlain

theorem ResumedNest.Agreeable.subst {ϰ : ResumedNest} {ν : Nest Name} {Γ Δ : Scope}
    {T : Term 0 Γ} (h : ResumedNest.Agreeable sig names ϰ ν T) (σ : Subst 0 Δ Γ) :
    ResumedNest.Agreeable sig names ϰ ν (T.subst σ) := fun θ => by
  rw [Term.subst_subst_of (θ₃ := fun x => (σ x).subst (Subst.liftN _ θ)) (fun _ => rfl)]
  exact h _

theorem ResumedNest.Agreeable.rename {ϰ : ResumedNest} {ν : Nest Name} {Γ Δ : Scope}
    {T : Term 0 Γ} (h : ResumedNest.Agreeable sig names ϰ ν T) (α : Ren Δ Γ) :
    ResumedNest.Agreeable sig names ϰ ν (T.rename α) := by
  rw [Term.rename_eq_subst]
  exact h.subst _

/-- Variables whose resumed nestings agree with their nestings at their images keep it under new
variables, which have no position. -/
theorem ResumedNest.Agreeable.liftN {Γ Δ : Scope} :
    (n : Nat) → {Λr : ResumedNesting Γ} → {Λ : Nesting Name Γ} → {φ : Subst 0 Δ Γ} →
      (∀ {e : Scope.Entry} (x : Var Γ e), ResumedNest.Agreeable sig names (Λr x) (Λ x) (φ x)) →
      ∀ {e : Scope.Entry} (z : Var (Γ.extend n) e),
        ResumedNest.Agreeable sig names (ResumedNesting.liftN n Λr z) (Nesting.liftN n @Λ z)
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
      {as : InstanceArgs 0 Γ Δ} → InstanceArgs.Agreeable sig names ϰs νs as →
      ∀ {e : Scope.Entry} (x : Var Δ e),
        ResumedNest.Agreeable sig names (ResumedNesting.ofArgs ϰs x) (Nesting.ofArgs νs x)
          (as.toSubst x)
  | _, [], [], .nil, _, _, x => nomatch x
  | _, _ :: _, _ :: _, .snoc _ _, h, _, .zero => h.1
  | _, _ :: _, _ :: _, .snoc _ _, h, _, .succ x => InstanceArgs.Agreeable.toSubst h.2 x

theorem InstanceArgs.Agreeable.subst {Γ Γ' : Scope} (θ : Subst 0 Γ' Γ) :
    {Δ : Scope} → {ϰs : List ResumedNest} → {νs : List (Nest Name)} →
      {as : InstanceArgs 0 Γ Δ} → InstanceArgs.Agreeable sig names ϰs νs as →
        InstanceArgs.Agreeable sig names ϰs νs (as.subst θ)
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
      (∀ {e : Scope.Entry} (x : Var Γ e), ResumedNest.Agreeable sig names (Λr x) (Λ x) (θ x)) →
      ∀ {e : Scope.Entry} (z : Var Ξ e),
        ResumedNest.Agreeable sig names (hpos.resumedNesting Λr z) (hpos.nesting @Λ z)
          (hpos.obsSubst o θ z)
  | _, _, _, _, _, _, _, .here, _, _, _, h, _, z => h z
  | _, _, _, _, _, _, _, .there hpos, _, _, _, h, _, z =>
    hpos.agreeable_obsSubst o (fun y => match y with
      | .zero => ResumedNest.Agreeable.plain _
      | .succ y => h y) z

theorem InstanceArgs.Agreeable.all_isPlain {Γ : Scope} :
    {Δ : Scope} → {ϰs : List ResumedNest} → {νs : List (Nest Name)} →
      {as : InstanceArgs 0 Γ Δ} → InstanceArgs.Agreeable sig names ϰs νs as →
        ϰs.all ResumedNest.isPlain = νs.all Nest.isPlain
  | _, [], [], .nil, _ => rfl
  | _, _ :: _, _ :: _, .snoc _ _, h => by
    rw [List.all_cons, List.all_cons, h.1.isPlain, InstanceArgs.Agreeable.all_isPlain h.2]

/-! ## Substitutions by Instances of the Block

A substitution that gives each variable a variable of its scope with the same resumed nesting, or an
instance of a type of the block, whose resumed nesting is a position that holds it, keeps the
resumed nesting of a type, as `Term.nest_subst_marked` keeps its nesting. -/

section

variable {k : Nat} {maps : Name → List Quality → List Grade → List ResumedNest → ResumedNestCases}

/-- The substitution `θ` gives each variable of its scope, at the resumed nesting `Λ`, a variable of
the other scope at the same resumed nesting in `Λ'`, at arguments, or an instance of a type of the
block `names`, the variable being a position that holds it. -/
def Subst.ResumedNestsMarked {Γ Δ : Scope} (names : List Name) (θ : Subst k Γ Δ)
    (Λ : ResumedNesting Δ) (Λ' : ResumedNesting Γ) : Prop :=
  ∀ {e : Scope.Entry} (x : Var Δ e),
    (∃ (Ξ : Scope) (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
      (as : InstanceArgs k (Γ.extend e.params.length) Ξ),
      θ x = .inst D qs ls ps as ∧ D ∈ names ∧ Λ x = .direct (names.idxOf D)) ∨
      ∃ (y : Var Γ e) (us : Args k (Γ.extend e.params.length) e.params),
        θ x = .var (y.weakenN e.params.length) us ∧ Λ' y = Λ x

theorem Subst.ResumedNestsMarked.lift {Γ Δ : Scope} {e₀ : Scope.Entry} {θ : Subst k Γ Δ}
    {Λ : ResumedNesting Δ} {Λ' : ResumedNesting Γ}
    (h : Subst.ResumedNestsMarked names θ Λ Λ') :
    Subst.ResumedNestsMarked names (Subst.lift (e := e₀) θ) (ResumedNesting.lift Λ)
      (ResumedNesting.lift Λ') := by
  intro e x
  cases x with
  | zero => exact .inr ⟨.zero, Args.bound _, rfl, rfl⟩
  | succ x =>
    have e' : Subst.lift (e := e₀) θ (.succ x) = (θ x).rename (Ren.liftN _ Ren.weaken) := rfl
    rcases h x with ⟨Ξ, D, qs, ls, ps, as, hθ, hm, hν⟩ | ⟨y, us, hθ, hν⟩
    · rw [show θ x = _ from hθ, Term.rename] at e'
      exact .inl ⟨_, _, _, _, _, _, e', hm, hν⟩
    · rw [show θ x = _ from hθ, Term.rename, Ren.liftN_weakenN] at e'
      exact .inr ⟨.succ y, _, e', hν⟩

theorem Subst.ResumedNestsMarked.liftN :
    (n : Nat) → {Γ Δ : Scope} → {θ : Subst k Γ Δ} → {Λ : ResumedNesting Δ} →
      {Λ' : ResumedNesting Γ} → Subst.ResumedNestsMarked names θ Λ Λ' →
        Subst.ResumedNestsMarked names (Subst.liftN n θ) (ResumedNesting.liftN n Λ)
          (ResumedNesting.liftN n Λ')
  | 0, _, _, _, _, _, h => h
  | n + 1, Γ, Δ, _, _, _, h =>
    Subst.ResumedNestsMarked.liftN n (Γ := .var :: Γ) (Δ := .var :: Δ) h.lift

mutual

theorem Term.resumedNest_subst_marked :
    {Γ Δ : Scope} → {θ : Subst k Γ Δ} → {Λ : ResumedNesting Δ} → {Λ' : ResumedNesting Γ} →
      Subst.ResumedNestsMarked names θ Λ Λ' → (A : Term k Δ) →
        (A.subst θ).resumedNest maps names Λ' = A.resumedNest maps names Λ
  | _, _, θ, _, _, h, .var x ts => by
    rw [Term.subst]
    rcases h x with ⟨Ξ, D, qs, ls, ps, as, hθ, hm, hν⟩ | ⟨y, us, hθ, hν⟩
    · rw [show θ x = _ from hθ, Term.instantiate_eq_subst₀, Term.subst₀]
      simp only [Term.resumedNest, hm, ↓reduceIte]
      exact hν.symm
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
      Subst.ResumedNestsMarked names θ Λ Λ' → (as : InstanceArgs k Δ Ξ) →
        (as.subst θ).resumedNests maps names Λ' = as.resumedNests maps names Λ
  | _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, _, h, .snoc as B => by
    rw [InstanceArgs.subst, InstanceArgs.resumedNests, InstanceArgs.resumedNests,
      Term.resumedNest_subst_marked (h.liftN _) B, InstanceArgs.resumedNests_subst_marked h as]

end

/-! ## Resumed Nestings Without the Names of a Block

A type whose instances are of declared types of a signature none of whose entries declares a name
of the block has the same resumed nesting whether the block is `names` or empty. -/

mutual

theorem Term.resumedNest_of_fresh {sig' : Signature}
    (hfresh : ∀ e ∈ sig', ∀ D ∈ names, D ∉ e.names) :
    {Γ : Scope} → {Λ : ResumedNesting Γ} → (A : Term k Γ) → A.Instanced sig' →
      A.resumedNest maps names Λ = A.resumedNest maps [] Λ
  | _, _, .var _ _, _ => rfl
  | _, _, .inst D qs ls ps as, hA => by
    simp only [Term.Instanced] at hA
    obtain ⟨⟨decl, -, -, -, hD, -⟩, has⟩ := hA
    have hm : D ∈ decl.names := by
      rcases hD.2 with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
      · exact TypeDeclaration.name_mem_names hT
      · exact TypeDeclaration.codata_name_mem_names hT
    have hn : D ∉ names := fun h => hfresh _ hD.1 D h hm
    simp only [Term.resumedNest, hn, List.not_mem_nil, ↓reduceIte,
      InstanceArgs.resumedNests_of_fresh hfresh as has]
  | _, _, .sort _, _ | _, _, .const .., _ | _, _, .ctor .., _ | _, _, .recursor .., _
  | _, _, .obs .., _ | _, _, .corec .., _ | _, _, .equality .., _ | _, _, .refl .., _
  | _, _, .transp .., _ | _, _, .propExt .., _ | _, _, .coind .., _ => rfl

theorem InstanceArgs.resumedNests_of_fresh {sig' : Signature}
    (hfresh : ∀ e ∈ sig', ∀ D ∈ names, D ∉ e.names) :
    {Γ Δ : Scope} → {Λ : ResumedNesting Γ} → (as : InstanceArgs k Γ Δ) → as.Instanced sig' →
      as.resumedNests maps names Λ = as.resumedNests maps [] Λ
  | _, _, _, .nil, _ => rfl
  | _, _, _, .snoc as B, has => by
    simp only [InstanceArgs.Instanced] at has
    rw [InstanceArgs.resumedNests, InstanceArgs.resumedNests,
      Term.resumedNest_of_fresh hfresh B has.1, InstanceArgs.resumedNests_of_fresh hfresh as has.2]

end

end

/-! ## Agreement of a Type

A type whose variables have resumed nestings that agree with their nestings at their images, and
which is strictly positive in the variables with a position below declared types that have a map,
has a resumed nesting that agrees with its nesting, when the instances with a position do: these
are the instances of the codata types that have a map, whose agreement a well-formed signature
gives by recursion on the signature. -/

/-- Every instance of a declared type of the signature `Σ'`, at an admissible instance, that has a
map at the parameters whose arguments have a position, one of which has a position, has the
resumed nesting that `maps` gives its cases, which agrees with its nesting, when its arguments do.
-/
def Signature.InstancesAgree (sig : Signature) (names : List Name) (sig' : Signature)
    (maps : Name → List Quality → List Grade → List ResumedNest → ResumedNestCases) : Prop :=
  ∀ {Γ Δ : Scope} {E : Name} {qs' : List Quality} {ls' : List (Level 0)} {ps' : List Grade}
    {as : InstanceArgs 0 Γ Δ} {ϰs : List ResumedNest} {νs : List (Nest Name)},
    (∃ (decl : TypeDeclaration) (_ : Δ = decl.scope)
        (hqp : Instance.AsMany decl.sorts decl.grades qs' ps'),
      ls'.length = decl.levels ∧ sig'.HasDeclaredType E decl ∧ decl.constraint hqp.inst) →
    (∀ (e : Scope.Entry) (y : Var Δ e), (Nesting.ofArgs νs y).isPlain = false →
      sig'.HasMapAt E y.level) →
    (∃ (e : Scope.Entry) (y : Var Δ e), (Nesting.ofArgs νs y).isPlain = false) →
    InstanceArgs.Agreeable sig names ϰs νs as →
    ResumedNest.Agreeable sig names (.map (maps E qs' ps' ϰs)) (.inst νs) (.inst E qs' ls' ps' as)

mutual

/-- A type `A` that satisfies `Term.Instanced`, strictly positive below the declared types that have
a map in the variables whose nestings in `Λ` have a position, has a resumed nesting that agrees with
its nesting once its levels are instantiated by `L` and its variables substituted by `φ`, when the
resumed nestings of its variables agree with their nestings at their images, and those of the
instances with a position do. -/
theorem Term.agreeable_of {sig' : Signature}
    {maps : Name → List Quality → List Grade → List ResumedNest → ResumedNestCases}
    (hI : Signature.InstancesAgree sig names sig' maps) {k' : Nat} (L : Fin k' → Level 0) :
    {Ψ Γ : Scope} → (A : Term k' Ψ) → A.Instanced sig' → (Λr : ResumedNesting Ψ) →
      (Λ : Nesting Name Ψ) → (φ : Subst 0 Γ Ψ) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive sig'.HasMapAt x A) →
      (∀ {e : Scope.Entry} (x : Var Ψ e),
        ResumedNest.Agreeable sig names (Λr x) (Λ x) (φ x)) →
      ResumedNest.Agreeable sig names (A.resumedNest maps [] Λr) (A.nest (fun _ => none) @Λ)
        ((A.substLevels L).subst φ)
  | _, _, .var x ts, _, _, _, φ, _, hφ => by
    rw [Term.resumedNest, Term.nest, Term.substLevels, Term.subst, Term.instantiate_eq_subst₀,
      Term.subst₀_eq_subst]
    exact (hφ x).subst _
  | _, _, .inst E qs' ls' ps' as, hA, Λr, Λ, φ, hpos, hφ => by
    simp only [Term.Instanced] at hA
    have hpos' : ∀ (e : Scope.Entry) (x : Var _ e), Λ x ≠ .plain →
        InstanceArgs.Positive sig'.HasMapAt E x as := fun e x hx => (hpos e x hx).inst_args
    have hargs := InstanceArgs.agreeable_of hI L as hA.2 Λr Λ φ hpos' hφ
    have hn : Term.nest (fun _ => none) @Λ (.inst E qs' ls' ps' as) =
        Nest.ofArgs (as.nest (fun _ => none) @Λ) := rfl
    rw [hn]
    simp only [Term.resumedNest, List.not_mem_nil, ↓reduceIte, hargs.all_isPlain]
    cases hall : (as.nest (fun _ => none) @Λ).all Nest.isPlain with
    | true =>
      simp only [Nest.ofArgs, hall, ↓reduceIte]
      exact ResumedNest.Agreeable.plain _
    | false =>
      simp only [Nest.ofArgs, hall, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨decl, hΔ, hqp, hl, hD, hadm⟩ := hA.1
      rw [Term.substLevels, Term.subst]
      exact hI ⟨decl, hΔ, hqp, (List.length_map _).trans hl, hD, hadm⟩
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
theorem InstanceArgs.agreeable_of {sig' : Signature}
    {maps : Name → List Quality → List Grade → List ResumedNest → ResumedNestCases}
    (hI : Signature.InstancesAgree sig names sig' maps) {k' : Nat} (L : Fin k' → Level 0)
    {E : Name} :
    {Ψ Γ Δ : Scope} → (as : InstanceArgs k' Ψ Δ) → as.Instanced sig' →
      (Λr : ResumedNesting Ψ) → (Λ : Nesting Name Ψ) → (φ : Subst 0 Γ Ψ) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        InstanceArgs.Positive sig'.HasMapAt E x as) →
      (∀ {e : Scope.Entry} (x : Var Ψ e),
        ResumedNest.Agreeable sig names (Λr x) (Λ x) (φ x)) →
      InstanceArgs.Agreeable sig names (as.resumedNests maps [] Λr) (as.nest (fun _ => none) @Λ)
        ((as.substLevels L).subst φ)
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

/-- The instances of the codata types of a well-formed signature that have a map agree, at the
resumed nestings of the signature: the resumed nesting of each of its cases is that of the result
of its destructor in the signature before the type, which agrees with its nesting by recursion on
this signature. -/
theorem Signature.instancesAgree (sig' : Signature) (hsig : WfSig sig')
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig' → Entry.typeDeclaration decl ∈ sig) :
    Signature.InstancesAgree sig names sig' (Signature.resumedMaps sig') := by
  intro Γ Δ E qs' ls' ps' as ϰs νs hhead hmark hne has
  obtain ⟨declF, hΔ, hqp, hl, hD, hadm⟩ := hhead
  subst hΔ
  have hd := hsig.distinct
  obtain ⟨e₀, y₀, hy₀⟩ := hne
  obtain ⟨decl, T, hT, -, hTplain⟩ := hmark e₀ y₀ hy₀
  have hDn : E ∈ declF.names := by
    rcases hD.2 with ⟨T', hT', rfl⟩ | ⟨T', hT', rfl⟩
    · exact TypeDeclaration.name_mem_names hT'
    · exact TypeDeclaration.codata_name_mem_names hT'
  have he := hd.entry_unique hT.1 hD.1 (n := E)
    (hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1) hDn
  injection he with he
  subst he
  have hTmark : ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
      T.positive y.level = true := fun y hy => by
    obtain ⟨decl', T', hT', hp', -⟩ := hmark _ y hy
    obtain ⟨rfl, hTT⟩ := hd.hasCodataType_unique hT hT'
    cases hTT
    exact hp'
  obtain ⟨sigF, hsuf, hdecl⟩ := hsig.wfTypeDeclaration hT.1
  have hIF : Signature.InstancesAgree sig names sigF (Signature.resumedMaps sigF) :=
    Signature.instancesAgree sigF (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf))
    (fun decl' h => hs decl' (Signature.subset_of_cons_suffix hsuf h))
  cases hdecl with
  | data hb _ _ _ _ _ _ =>
    have hT' := hT.2.1
    simp [TypeDeclaration.codataTypes, hb] at hT'
  | codata hb _ _ hds hpF _ _ _ =>
    have hnd := hd.destructors_nodup hT
    obtain ⟨hTd, hTm, rfl⟩ := hT
    rw [Signature.Distinct.resumedMaps hd hsuf hTm hqp ϰs]
    intro θ
    rw [Term.subst]
    refine .map ⟨hs _ hTd, hTm, rfl⟩ hqp hl (fun i j d hc p q ς ps₁ Ξ Θ B ψ hpos => ?_)
      (fun i j d hc p q ς ps₁ Ξ Θ B ψ hpos ϰ hget t θ' => ?_)
    · rw [TypeDeclaration.resumedNestCases_get hqp ϰs _ hc, hpos.grade hnd]
      rfl
    · rw [TypeDeclaration.resumedNestCases_get hqp ϰs _ hc, hpos.grade hnd] at hget
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget)
      rw [hpos.resultResumedNest hnd]
      have hBpl := hpos.blockNest_plain (hTplain hqp.inst)
      refine Term.agreeable_of hIF (ls'.getFin hl) B
        (((hds hqp.inst hadm T hTm).instanced (hTplain _)).pos hpos) _ _ _
        (fun e z hz => ?_) (ResumedNest.Agreeable.liftN _ ?_) θ'
      · exact Term.Positive.hasMapAt (Λ := Nesting.plain) (fun _ _ => rfl)
          (hpos.positive (fun e x hx => hpF hqp.inst hadm T hTm x
            (hTmark x (Nest.isPlain_eq_false hx))) e z hz) hBpl
      · exact hpos.agreeable_obsSubst _ (InstanceArgs.Agreeable.toSubst (has.subst θ))
termination_by sig'.length
decreasing_by
  -- The order of `Nat` by `≤` gives the decrease; `omega` would bring `Classical.choice`.
  exact List.IsSuffix.length_le hsuf

/-- The resumed nesting of a type at plain nestings does not change under a renaming. -/
theorem Term.resumedNest_rename {k : Nat}
    {maps : Name → List Quality → List Grade → List ResumedNest → ResumedNestCases}
    {Γ Δ : Scope} (ρ : Ren Γ Δ) (A : Term k Δ) :
    (A.rename ρ).resumedNest maps names ResumedNesting.plain =
      A.resumedNest maps names ResumedNesting.plain := by
  rw [Term.rename_eq_subst]
  exact Term.resumedNest_subst_marked (fun x => .inr ⟨ρ x, _, rfl, rfl⟩) A

/-- The resumed nesting of the result of each case of the block of the codata type `D`, at the
instance of `hqp`, which the erasure of its corecursors reads, agrees with the nesting of the result
of its destructor, at any values of its levels and any substitution of its variables. -/
def Signature.ResumedNestsAgree (sig : Signature) (D : Name) (decl : TypeDeclaration)
    {qs : List Quality} {ps : List Grade} (hqp : Instance.AsMany decl.sorts decl.grades qs ps) :
    Prop :=
  ∀ {i j : Nat} {T' : CodataType decl.sorts decl.grades decl.levels decl.scope} {d : Name}
    {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope} {Θ : Telescope decl.levels Ξ ps₁}
    {B : Term decl.levels (Ξ.extend ps₁.length)} {ψ : ResultOwnership Grade ps₁.length},
    decl.codataCases[i]? = some (j, T', d) → (T'.body hqp.inst).Pos d p q ς Ξ Θ B ψ →
    ∀ (L : Fin decl.levels → Level 0) {Γ' : Scope} (φ : Subst 0 Γ' (Ξ.extend ps₁.length)),
      ResumedNest.Agreeable sig decl.names (sig.resumedNestAt D qs ps i)
        (B.blockNest decl.names) ((B.substLevels L).subst φ)

end Sic.Core
