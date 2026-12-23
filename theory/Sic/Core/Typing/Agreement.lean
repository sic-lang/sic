module

public import Sic.Core.Resumption.Agreement
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Resumption.Positivity
import Sic.Core.Typing.Induction
import Sic.Core.Typing.Presuppositions
import Sic.Core.Typing.Signature
public import Sic.Core.Typing.Block
import Sic.Core.Resumption.Shift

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

/-! ## Agreement of a Type

A type that satisfies `Term.InBlock`, whose variables have resumed nestings that agree with their
nestings at their images, and which is strictly positive in the variables with a position below the
types of the block and the declared types that have a map, has a resumed nesting that agrees with
its nesting, when the marks of the types of the block and the instances with a position do: these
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

section

variable {sig' : Signature} {maps : ResumedMaps} {decl : TypeDeclaration} {f : Name → β}
  {fr : Name → ResumedNest} {k' : Nat}

mutual

/-- A type `A` that satisfies `Term.InBlock`, strictly positive in the variables whose nestings in
`Λ` have a position, has a resumed nesting where `fr` marks the types of the block, which agrees
with its nesting where `f` marks them, once its levels are instantiated by `L` and its variables
substituted by `φ`, when the resumed nestings of its variables agree with their nestings at their
images, the marks of the types of the block that it holds agree, and the resumed nestings of the
instances of the declared types with a position agree with their nestings. -/
theorem Term.agreeable_of (hI : Signature.InstancesAgree sig sig' maps)
    (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false) (L : Fin k' → Level 0) :
    {Ψ Γ : Scope} → (A : Term k' Ψ) → {as : InstanceArgs k' Ψ decl.scope} →
      A.InBlock sig' decl as → (Λr : ResumedNesting Ψ) → (Λ : Nesting β Ψ) → (φ : Subst 0 Γ Ψ) →
      (∀ D ∈ decl.names, (A.blockNest decl.names).Holds D → G (f D) (fr D)) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        Term.Positive (sig'.MapsIn decl) x A) →
      (∀ {e : Scope.Entry} (x : Var Ψ e),
        ResumedNest.Agreeable sig G (Λr x) (Λ x) (φ x)) →
      ResumedNest.Agreeable sig G (A.resumedNest maps (Nest.marks decl.names fr) Λr)
        (A.nest (Nest.marks decl.names f) @Λ) ((A.substLevels L).subst φ)
  | _, _, .var x ts, _, _, _, _, φ, _, _, hφ => by
    rw [Term.resumedNest, Term.nest, Term.substLevels, Term.subst, Term.instantiate_eq_subst₀,
      Term.subst₀_eq_subst]
    exact (hφ x).subst _
  | _, _, .inst E qs' ls' ps' as', as, hA, Λr, Λ, φ, hf, hpos, hφ => by
    simp only [Term.InBlock] at hA
    rcases hA with ⟨hE, -⟩ | ⟨hE, hhead, has⟩
    · simp only [Term.resumedNest, Term.nest, Nest.marks, hE, ↓reduceIte]
      refine fun _ => .direct (hf E hE ?_)
      simp only [Term.blockNest, Term.nest, Nest.marks, hE, ↓reduceIte]
      exact .direct
    · have hpos' : ∀ (e : Scope.Entry) (x : Var _ e), Λ x ≠ .plain →
          InstanceArgs.Positive (sig'.MapsIn decl) (sig'.MapsIn decl E) x as' :=
            fun e x hx => (hpos e x hx).inst_args
      have hargs := InstanceArgs.agreeable_of hI hG L as' has Λr Λ φ (fun D hD ν hν h => hf D hD
        (Term.holds_of_mem_nest hE hν h)) hpos' hφ
      simp only [Term.resumedNest, Term.nest, Nest.marks, hE, ↓reduceIte]
      rw [hargs.all_isPlain hG]
      cases hall : (as'.nest (Nest.marks decl.names f) @Λ).all Nest.isPlain with
      | true =>
        simp only [Nest.ofArgs, hall, ↓reduceIte]
        exact ResumedNest.Agreeable.plain _
      | false =>
        simp only [Nest.ofArgs, hall, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨decl', hΔ, hJ, hD, hadm⟩ := hhead
        rw [Term.substLevels, Term.subst]
        exact hI hG ⟨decl', hΔ, hJ.substLevels L, hD, hadm⟩
          (fun e y hy => InstanceArgs.InBlock.hasMapAt hE has hpos' y fun h => by
            rw [h] at hy
            exact nomatch hy)
          (InstanceArgs.exists_ofArgs _ as' hall) hargs
  | _, _, .sort _, _, _, _, _, _, _, _, _ | _, _, .const .., _, _, _, _, _, _, _, _
  | _, _, .ctor .., _, _, _, _, _, _, _, _ | _, _, .recursor .., _, _, _, _, _, _, _, _
  | _, _, .obs .., _, _, _, _, _, _, _, _ | _, _, .corec .., _, _, _, _, _, _, _, _
  | _, _, .equality .., _, _, _, _, _, _, _, _ | _, _, .refl .., _, _, _, _, _, _, _, _
  | _, _, .transp .., _, _, _, _, _, _, _, _ | _, _, .propExt .., _, _, _, _, _, _, _, _
  | _, _, .coind .., _, _, _, _, _, _, _, _ => ResumedNest.Agreeable.plain _
termination_by structural _ _ A => A

/-- The arguments `ā'` of an instance of `E` agree, as `Term.agreeable_of` states of a type. -/
theorem InstanceArgs.agreeable_of (hI : Signature.InstancesAgree sig sig' maps)
    (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false) (L : Fin k' → Level 0) {E : Name} :
    {Ψ Γ Δ : Scope} → (as' : InstanceArgs k' Ψ Δ) → {as : InstanceArgs k' Ψ decl.scope} →
      as'.InBlock sig' decl E as → (Λr : ResumedNesting Ψ) → (Λ : Nesting β Ψ) →
      (φ : Subst 0 Γ Ψ) →
      (∀ D ∈ decl.names, ∀ ν ∈ as'.nest (Nest.marks decl.names id) Nesting.plain, ν.Holds D →
        G (f D) (fr D)) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        InstanceArgs.Positive (sig'.MapsIn decl) (sig'.MapsIn decl E) x as') →
      (∀ {e : Scope.Entry} (x : Var Ψ e),
        ResumedNest.Agreeable sig G (Λr x) (Λ x) (φ x)) →
      InstanceArgs.Agreeable sig G (as'.resumedNests maps (Nest.marks decl.names fr) Λr)
        (as'.nest (Nest.marks decl.names f) @Λ) ((as'.substLevels L).subst φ)
  | _, _, _, .nil, _, _, _, _, _, _, _, _ => by
    rw [InstanceArgs.resumedNests, InstanceArgs.nest]
    exact trivial
  | _, _, _, .snoc as' B, _, has, Λr, Λ, φ, hf, hpos, hφ => by
    simp only [InstanceArgs.InBlock] at has
    rw [InstanceArgs.resumedNests, InstanceArgs.nest, InstanceArgs.substLevels,
      InstanceArgs.subst]
    refine ⟨Term.agreeable_of hI hG L B has.2.1 (ResumedNesting.liftN _ Λr) (Nesting.liftN _ @Λ)
      (Subst.liftN _ φ) 
      (fun D hD => hf D hD _ (InstanceArgs.blockNest_mem_nest _ as' B)) (fun e z hz => ?_)
      (ResumedNest.Agreeable.liftN _ hφ),
      InstanceArgs.agreeable_of hI hG L as' has.2.2 Λr Λ φ
        (fun D hD ν hν => hf D hD ν (.tail _ hν))
        (fun e x hx => (hpos e x hx).snoc_inv.1) hφ⟩
    obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
    exact (hpos e x hx).snoc_inv.2
termination_by structural _ _ _ as' => as'

end

end

/-! ## Agreement below a Map

A type below the map of a block has the positions of the arguments and the types of the block. -/

/-- A type whose resumed nesting agrees with its nesting has below the map of a block a resumed
nesting that agrees with its nesting. -/
theorem ResumedNest.Agreeable.inner {ϰ : ResumedNest} {ν : Nest β} {Γ : Scope} {T : Term 0 Γ}
    (h : ResumedNest.Agreeable sig G ϰ ν T) (S : Name → Prop) (names : List Name) :
    ResumedNest.Agreeable sig (ResumedNest.innerLeaf G S names) ϰ.shift (ν.map .inl) T :=
  fun θ => (h θ).op .shift_op Sum.inl 0 fun _ ϰ h => ⟨ϰ, h, rfl⟩

theorem ResumedNest.innerLeaf_isPlain (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false) (S : Name → Prop)
    (names : List Name) : ∀ b ϰ, ResumedNest.innerLeaf G S names b ϰ → ϰ.isPlain = false
  | .inl _, _, ⟨ϰ₀, h, rfl⟩ => by
    have := hG _ _ h
    cases ϰ₀ with
    | plain => exact nomatch this
    | _ => rfl
  | .inr _, _, ⟨_, rfl⟩ => rfl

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

/-- A field of a constructor of a block that satisfies `Term.InBlock`, strictly positive in the
variables with a position, has a resumed nesting that agrees with its nesting, as
`Term.agreeable_of` gives it. -/
theorem Term.agrees_field {sig' : Signature} {maps : ResumedMaps}
    (hI : Signature.InstancesAgree sig sig' maps) (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false)
    {decl : TypeDeclaration} (L : Fin decl.levels → Level 0) {Γ' : Scope}
    {A : Term decl.levels Γ'} {as : InstanceArgs decl.levels Γ' decl.scope}
    (hA : A.InBlock sig' decl as) {f : Name → β} {fr : Name → ResumedNest}
    (hf : ∀ D ∈ decl.names, G (f D) (fr D)) {Λr : ResumedNesting Γ'} {Λ : Nesting β Γ'}
    {φ : Subst 0 [] Γ'}
    (hpos : ∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
      Term.Positive (sig'.MapsIn decl) x A)
    (hφ : ∀ {e : Scope.Entry} (x : Var Γ' e),
      ResumedNest.Agreeable sig G (Λr x) (Λ x) (φ x)) :
    ResumedNest.Agrees sig G (A.resumedNest maps (Nest.marks decl.names fr) Λr)
      ((A.substLevels L).nest (Nest.marks decl.names f) @Λ) ((A.substLevels L).subst φ) := by
  have h := Term.agreeable_of hI hG L A hA Λr Λ φ (fun D hD _ => hf D hD) hpos hφ
    (fun x => nomatch x)
  rwa [Term.subst_empty, ← Term.nest_substLevels _ L] at h

/-- The fields `Θ` of a constructor of a block of data types, none of which is nested, renamed by
`ρ`, at the levels `L` and the substitution `φ`, have resumed nestings that agree with their
nestings, where `Λr` and `Λ` give the resumed nestings and the nestings of the variables, when those
of the variables agree at their images, the marks of the types of the block agree, and the fields
are strictly positive in the variables with a position. -/
theorem WfFields.agreeable {sigF : Signature} {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} {Ψ : Scope} {ν₀ : Nesting Nat Ψ}
    {as₀ : InstanceArgs decl.levels Ψ decl.scope} {ctx : Context decl.levels Ψ}
    {pts : List Parameter} {Θ : Telescope decl.levels Ψ pts} {κ₀ : Universe decl.levels}
    (h : WfFields sigF decl ι @ν₀ as₀ ctx Θ κ₀) {maps : ResumedMaps} {f : Name → β}
    {fr : Name → ResumedNest} (hf : ∀ D ∈ decl.names, G (f D) (fr D))
    (hI : Signature.InstancesAgree sig sigF maps)
    (fresh : ∀ e ∈ sigF, ∀ D ∈ decl.names, D ∉ e.names) (hG : ∀ b ϰ, G b ϰ → ϰ.isPlain = false)
    (L : Fin decl.levels → Level 0) {Γ' : Scope} (ρ : Ren Γ' Ψ) (Λr : ResumedNesting Γ')
    (Λ : Nesting β Γ') (φ : Subst 0 [] Γ') :
    (∀ ν ∈ Θ.nest decl.names, ∀ μs, ν ≠ .inst μs) →
    (∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
      Telescope.Positive (sigF.MapsIn decl) x (Θ.rename ρ)) →
    (∀ {e : Scope.Entry} (x : Var Γ' e),
      ResumedNest.Agreeable sig G (Λr x) (Λ x) (φ x)) →
    ResumedNestFields.Agrees sig G (Nest.marks decl.names f) @Λ ((Θ.rename ρ).substLevels L) @φ
      ((Θ.rename ρ).resumedNestFields maps (Nest.marks decl.names fr) Λr) := by
  suffices H : Derivations.Conclusion
      (wfFields := fun sigF decl _ {Ψ} _ _ _ {_} Θ _ _ =>
        ∀ {f : Name → β} {fr : Name → ResumedNest},
        (∀ D ∈ decl.names, G (f D) (fr D)) → Signature.InstancesAgree sig sigF maps →
        (∀ e ∈ sigF, ∀ D ∈ decl.names, D ∉ e.names) →
        ∀ (L : Fin decl.levels → Level 0) {Γ' : Scope} (ρ : Ren Γ' Ψ) (Λr : ResumedNesting Γ')
          (Λ : Nesting β Γ') (φ : Subst 0 [] Γ'),
        (∀ ν ∈ Θ.nest decl.names, ∀ μs, ν ≠ .inst μs) →
        (∀ (e : Scope.Entry) (x : Var Γ' e), Λ x ≠ .plain →
          Telescope.Positive (sigF.MapsIn decl) x (Θ.rename ρ)) →
        (∀ {e : Scope.Entry} (x : Var Γ' e),
          ResumedNest.Agreeable sig G (Λr x) (Λ x) (φ x)) →
        ResumedNestFields.Agrees sig G (Nest.marks decl.names f) @Λ
          ((Θ.rename ρ).substLevels L) @φ
          ((Θ.rename ρ).resumedNestFields maps (Nest.marks decl.names fr) Λr)) from
    H.wfFields h hf hI fresh L ρ Λr Λ φ
  apply Derivations.induction
  case wfFields_nil =>
    intros
    exact .nil
  case wfFields_cons =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A Θ κ₁ κ₀ hn hA hκ hν hΘ hp hA_ih hΘ_ih f fr hf hI fresh
      L Γ' ρ Λr Λ φ hnn hpos hφ
    simp only [Telescope.rename, Telescope.resumedNestFields, Telescope.substLevels]
    refine .cons ?_ fun t => hΘ_ih hf hI fresh L (Ren.lift ρ) (ResumedNesting.lift Λr)
      (Nesting.lift @Λ) (Subst.snoc φ t) (fun ν hν' => hnn ν (List.mem_cons_of_mem _ hν'))
      (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => (hpos e x hx).cons_inv.2)
      (ResumedNest.Agreeable.snoc t hφ)
    exact Term.agrees_field hI hG L (((HasType.instanced hA).inBlock fresh as₀).rename ρ) hf
      (fun e x hx => (hpos e x hx).cons_inv.1) hφ
  case wfFields_positioned =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A Θ κ₁ κ₀ hn hν hA hκ hΘ hp hA_ih hΘ_ih f fr hf hI fresh
      L Γ' ρ Λr Λ φ hnn hpos hφ
    have hR : (Θ.rename Ren.weaken).rename (Ren.lift (e := .var) ρ) =
        Θ.rename (fun x => .succ (ρ x)) := Telescope.rename_rename_of (fun _ => rfl) Θ
    simp only [Telescope.rename, Telescope.resumedNestFields, Telescope.substLevels]
    rw [hR]
    refine .cons ?_ fun t => hΘ_ih hf hI fresh L (fun x => .succ (ρ x)) (ResumedNesting.lift Λr)
      (Nesting.lift @Λ) (Subst.snoc φ t)
      (fun ν hν' => hnn ν (List.mem_cons_of_mem _ (by rw [Telescope.nest_rename]; exact hν')))
      (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => hR ▸ (hpos e x hx).cons_inv.2)
      (ResumedNest.Agreeable.snoc t hφ)
    exact Term.agrees_field hI hG L (((HasType.instanced hA).inBlock fresh as₀).rename ρ) hf
      (fun e x hx => (hpos e x hx).cons_inv.1) hφ
  case wfFields_recursive =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p D Θ κ₀ bs hD hbs hΘ hp hbs_ih hΘ_ih f fr hf hI fresh
      L Γ' ρ Λr Λ φ hnn hpos hφ
    have hR : (Θ.rename Ren.weaken).rename (Ren.lift (e := .var) ρ) =
        Θ.rename (fun x => .succ (ρ x)) := Telescope.rename_rename_of (fun _ => rfl) Θ
    simp only [Telescope.rename, Telescope.resumedNestFields, Telescope.substLevels]
    rw [hR]
    refine .cons ?_ fun t => hΘ_ih hf hI fresh L (fun x => .succ (ρ x)) (ResumedNesting.lift Λr)
      (Nesting.lift @Λ) (Subst.snoc φ t)
      (fun ν hν' => hnn ν (List.mem_cons_of_mem _ (by rw [Telescope.nest_rename]; exact hν')))
      (fun e x hx => match x, hx with
        | .zero, hx => absurd rfl hx
        | .succ x, hx => hR ▸ (hpos e x hx).cons_inv.2)
      (ResumedNest.Agreeable.snoc t hφ)
    exact Term.agrees_field hI hG L ((TypeDeclaration.blockInstance_inBlock hD).rename ρ) hf
      (fun e x hx => (hpos e x hx).cons_inv.1) hφ
  case wfFields_nested =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A₀ Θ κ₁ κ₀ μs hn hA₀ hκ hq hpos hpre hΘ hp hA₀_ih
      hΘ_ih f fr hf hI fresh L Γ' ρ Λr Λ φ hnn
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
    | data hb _ _ hΘF hpF _ freshF huF =>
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
      (f := .inr) (fr := fun D => .self 0 (decl.names.idxOf D))
      (G := ResumedNest.innerLeaf G (fun _ => True) decl.names) (fun _ _ => ⟨trivial, rfl⟩) hIF
      freshF (ResumedNest.innerLeaf_isPlain hG _ _) hI.levelSubst
      (fun x => x) (ResumedNesting.shift (ResumedNesting.ofArgs ϰs)) (innerNesting νs)
      (((as.subst θ).uniform decl.varying).withVarying bs).toSubst
      (fun ν hν μs => ((hTm y₀ hy₀) T' hT'm).2 hI.inst con hcon ν hν μs)
      (fun e x hx => by
        rw [Telescope.rename_id_of (fun _ => rfl)]
        exact hpF hI.inst hadm T' hT'm x ((hTm x (Nest.isPlain_eq_false
          (mt (fun h => (congrArg (Nest.map _) h : _)) hx))) T' hT'm).1 con hcon)
      (fun x => ((has.subst θ).toSubst_withVarying hG hU bs x).inner _ _)
    rw [Telescope.rename_id_of (fun _ => rfl), ResumedNesting.shift_ofArgs] at hW
    exact hW
  have he := hd.entry_unique hT.1 hD.1 (n := E)
    (hT.2.2 ▸ TypeDeclaration.codata_name_mem_names hT.2.1) hDn
  injection he with he
  subst he
  -- Each type that the type reaches is strictly positive at the positions of the arguments.
  have hTmark : ∀ T' ∈ decl.codataTypes, decl.Reaches hI.inst E T'.name →
      ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
        T'.positive y.level = true := fun T' hT' hR _ y hy => by
    rcases hmark _ y hy with ⟨decl', T₁, hT₁, hp₁, hdir⟩ | ⟨decl', T', hT', -⟩
    · obtain ⟨rfl, hTT⟩ := hd.hasCodataType_unique hT hT₁
      cases hTT
      exact List.eq_of_nodup_map (TypeDeclaration.codataTypes_nodup (hd.nodup hT.1)) hT' hT.2.1
        (((TypeDeclaration.reaches_iff_of_direct fun T' h e => hdir T' h e _).1 hR).trans
          hT.2.2.symm) ▸ hp₁
    · exact (hd.not_hasDataType_hasCodataType hT' hT).elim
  obtain ⟨sigF, hsuf, hdecl⟩ := hsig.wfTypeDeclaration hT.1
  have hIF : Signature.InstancesAgree sig sigF (Signature.resumedMaps sigF) :=
    Signature.instancesAgree sigF (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf))
    (fun decl' h => hs decl' (Signature.subset_of_cons_suffix hsuf h))
  cases hdecl with
  | data hb _ _ _ _ _ _ =>
    have hT' := hT.2.1
    simp [TypeDeclaration.codataTypes, hb] at hT'
  | codata hb _ _ hds hpF _ freshF huF =>
    obtain ⟨hTd, hTm, rfl⟩ := hT
    -- The positions of the arguments are uniform, as the block is positive only in such parameters.
    have hU : ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
        y.level < decl.uniformScope.length := fun y hy => by
      have h := huF T hTm y.level (Var.level_lt y) (hTmark T hTm .refl y hy)
      rw [Scope.length_extend] at h
      exact Nat.lt_of_add_lt_add_right h
    rw [Signature.Distinct.resumedMaps hd hsuf hTm hI.toAsMany ϰs]
    intro θ
    rw [Term.subst]
    have hmem : ∀ c : decl.CodataCase hI.inst, c.T' ∈ decl.codataTypes := fun c =>
      (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? c.hi)).1
    have hget : ∀ c : decl.CodataCase hI.inst,
        (decl.resumedNestCases (Signature.resumedMaps sigF) hI.toAsMany (ϰs.map (·.shift))
          decl.codataCases).get c.i = some (c.j, c.p, c.B.resumedNest (Signature.resumedMaps sigF)
            (ResumedNest.recursions decl.names) (ResumedNesting.liftN c.ps₁.length
              (c.hd.resumedNesting (ResumedNesting.ofArgs (ϰs.map (·.shift)))))) := fun c => by
      have hnd := hd.destructors_nodup ⟨hTd, hmem c, rfl⟩
      rw [TypeDeclaration.resumedNestCases_get hI.toAsMany _ _ c.hi, c.hd.grade hnd,
        c.hd.resultResumedNest hnd]
      rfl
    refine .codata ⟨hs _ hTd, hTm, rfl⟩ hI rfl (decl.Reaches hI.inst T.name) .refl
      (fun c _ => ⟨_, hget c⟩) (fun c hR ϰ hϰ bs o ts => ?_)
    rw [hget c] at hϰ
    obtain rfl := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hϰ)).2).2
    obtain ⟨_, hB, -⟩ := ((hds hI.inst hadm c.T' (hmem c)).inBlock freshF).pos c.hd
    have h := Term.agreeable_of (f := .inr) (fr := fun D => .self 0 (decl.names.idxOf D))
      (G := ResumedNest.innerLeaf G (decl.Reaches hI.inst T.name) decl.names) hIF
      (ResumedNest.innerLeaf_isPlain hG _ _) hI.levelSubst c.B hB
      (ResumedNesting.liftN c.ps₁.length
        (c.hd.resumedNesting (ResumedNesting.ofArgs (ϰs.map (·.shift)))))
      (Nesting.liftN c.ps₁.length (c.hd.nesting (innerNesting νs))) _
      (fun D _ hD => ⟨hR.step (hmem c) (c.hd.mem_nest decl.names) hD, rfl⟩)
      (fun e z hz => (c.hd.positive (fun e x hx => hpF hI.inst hadm c.T' (hmem c) x
        (hTmark c.T' (hmem c) hR x (Nest.isPlain_eq_false
          fun h => hx (by rw [innerNesting, Nesting.map, h]; rfl)))) e z hz).mono
          fun _ _ => Signature.PositiveIn.mapsIn
            (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf)).distinct)
      (ResumedNest.Agreeable.liftN _ (c.hd.agreeable_obsSubst o fun x => by
        rw [← ResumedNesting.shift_ofArgs]
        exact ((has.subst θ).toSubst_withVarying hG hU bs x).inner _ _)) ts.toSubst
    rwa [Term.subst_subst_of fun x => (Subst.append_eq_liftN _ _ x).symm] at h
termination_by sig'.length
decreasing_by
  -- The order of `Nat` by `≤` gives the decrease; `omega` would bring `Classical.choice`.
  all_goals exact List.IsSuffix.length_le hsuf

end Sic.Core
