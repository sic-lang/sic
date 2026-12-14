module

public import Sic.Core.Typing
import Sic.Core.Positivity.Nesting
import Sic.Core.Resumption.Positivity
import Sic.Core.Substitution.Nesting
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
def Term.Resumable {Γ : Scope} (ν : Nest Name) (T : Term k Γ) : Prop :=
  ∀ (Δ : Scope) (θ : Subst k Δ Γ) (Ss : States k Δ) (gs : DestructorBranches k Δ) (t : Term k Δ),
    ∃ w, Term.Resumed sig names r qs ls ps κ χ Ss gs ν (T.subst θ) t w

/-- Each of the arguments `ā` of an instance is resumable at its nesting in `λ̄`, the last one
first. -/
def InstanceArgs.Resumable : {Γ Δ : Scope} → List (Nest Name) → InstanceArgs k Γ Δ → Prop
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
    Term.Resumable sig names r qs ls ps κ χ (.direct D) (.inst E qs' ls' ps' as) :=
  fun _ _ _ _ _ => ⟨_, .block (by rw [Term.subst]; trivial)⟩

theorem Term.Resumable.subst {Γ Δ : Scope} {ν : Nest Name} {T : Term k Γ}
    (h : Term.Resumable sig names r qs ls ps κ χ ν T) (θ : Subst k Δ Γ) :
    Term.Resumable sig names r qs ls ps κ χ ν (T.subst θ) := fun _ θ' Ss gs t => by
  rw [Term.subst_subst_of (θ₃ := fun x => (θ x).subst (Subst.liftN _ θ')) (fun _ => rfl)]
  exact h _ _ Ss gs t

theorem Term.Resumable.exists {Γ : Scope} {ν : Nest Name} {T : Term k Γ}
    (h : Term.Resumable sig names r qs ls ps κ χ ν T) (Ss : States k Γ)
    (gs : DestructorBranches k Γ) (t : Term k Γ) :
    ∃ w, Term.Resumed sig names r qs ls ps κ χ Ss gs ν T t w := by
  have h' := h _ (fun x => Var.eta x) Ss gs t
  rwa [Term.subst_id_of (fun _ => rfl)] at h'

/-- A type resumable at the constant `χ` of the ownership of the result is resumable at every
other constant. -/
theorem Term.Resumable.regrade {Γ : Scope} {ν : Nest Name} {T : Term k Γ}
    (h : Term.Resumable sig names r qs ls ps κ χ ν T) (χ' : Grade) :
    Term.Resumable sig names r qs ls ps κ χ' ν T := fun Δ θ Ss gs t =>
  let ⟨_, hw⟩ := h Δ θ Ss gs t
  hw.regrade χ'

theorem Term.Resumable.instancesAt {Γ : Scope} {ν : Nest Name} {T : Term k Γ}
    (h : Term.Resumable sig names r qs ls ps κ χ ν T) : T.InstancesAt ν :=
  let ⟨_, hw⟩ := h.exists .nil .nil T
  hw.instancesAt

theorem InstanceArgs.Resumable.instancesAt :
    {Γ Δ : Scope} → {νs : List (Nest Name)} → {as : InstanceArgs k Γ Δ} →
      InstanceArgs.Resumable sig names r qs ls ps κ χ νs as → as.InstancesAt νs
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, .nil, _ => trivial
  | _, _, _ :: _, .snoc _ _, h =>
    ⟨Term.Resumable.instancesAt h.1, InstanceArgs.Resumable.instancesAt h.2⟩

theorem InstanceArgs.Resumable.subst {Γ Γ' : Scope} (θ : Subst k Γ' Γ) :
    {Δ : Scope} → {νs : List (Nest Name)} → {as : InstanceArgs k Γ Δ} →
      InstanceArgs.Resumable sig names r qs ls ps κ χ νs as →
        InstanceArgs.Resumable sig names r qs ls ps κ χ νs (as.subst θ)
  | _, [], .nil, _ | _, [], .snoc _ _, _ | _, _ :: _, .nil, _ => trivial
  | _, _ :: _, .snoc _ _, h => ⟨Term.Resumable.subst h.1 _, InstanceArgs.Resumable.subst θ h.2⟩

theorem InstanceArgs.Resumable.toSubst {Γ : Scope} :
    {Δ : Scope} → {νs : List (Nest Name)} → {as : InstanceArgs k Γ Δ} →
      InstanceArgs.Resumable sig names r qs ls ps κ χ νs as → ∀ {e : Scope.Entry} (x : Var Δ e),
        Term.Resumable sig names r qs ls ps κ χ (Nesting.ofArgs νs x) (as.toSubst x)
  | _, [], _, _, _, x => by
    rw [show Nesting.ofArgs [] x = .plain by cases x <;> rfl]
    exact Term.Resumable.plain _
  | _, _ :: _, .snoc _ _, h, _, .zero => h.1
  | _, _ :: _, .snoc _ _, h, _, .succ x => InstanceArgs.Resumable.toSubst h.2 x

/-! ## Instances of Declared Types

The instances at the positions that the nesting of a type reads, through the arguments of the
instances, are instances of declared types of the signature at admissible instances, as in a typed
type, and in the results of the destructors of a codata type of a well-formed signature that are
neither recursive nor nested. -/

mutual

/-- Each instance of the type `A` that its nesting reads is an instance of a declared type of the
signature, at the number of levels of its declaration and at an admissible instance of its sort and
grade variables. -/
def Term.Instanced (sig : Signature) : {Γ : Scope} → Term k Γ → Prop
  | _, .inst (Δ := Δ) D qs ls ps as =>
    (∃ (decl : TypeDeclaration) (_ : Δ = decl.scope)
        (hqp : Instance.AsMany decl.sorts decl.grades qs ps),
      ls.length = decl.levels ∧ sig.HasDeclaredType D decl ∧ decl.constraint hqp.inst) ∧
      InstanceArgs.Instanced sig as
  | _, _ => True

/-- Each of the arguments `ā` of an instance satisfies `Term.Instanced`. -/
def InstanceArgs.Instanced (sig : Signature) : {Γ Δ : Scope} → InstanceArgs k Γ Δ → Prop
  | _, _, .nil => True
  | _, _, .snoc as B => Term.Instanced sig B ∧ InstanceArgs.Instanced sig as

end

/-- The result of each destructor of `d̄` satisfies `Term.Instanced`. -/
def Destructors.Instanced (sig : Signature) : {Γ : Scope} → {ns : List Name} →
    Destructors k Γ ns → Prop
  | _, _, .nil => True
  | _, _, .cons _ _ _ _ B _ _ ds => Term.Instanced sig B ∧ Destructors.Instanced sig ds

mutual

theorem Term.Instanced.rename {Γ Γ' : Scope} (α : Ren Γ' Γ) :
    {A : Term k Γ} → A.Instanced sig → (A.rename α).Instanced sig
  | .inst _ _ _ _ _, h => by
    simp only [Term.rename, Term.Instanced] at h ⊢
    exact ⟨h.1, InstanceArgs.Instanced.rename α h.2⟩
  | .var .., _ | .sort _, _ | .const .., _ | .ctor .., _ | .recursor .., _ | .obs .., _
  | .corec .., _ | .equality .., _ | .refl .., _ | .transp .., _ | .propExt .., _
  | .coind .., _ => trivial

theorem InstanceArgs.Instanced.rename {Γ Γ' : Scope} (α : Ren Γ' Γ) :
    {Δ : Scope} → {as : InstanceArgs k Γ Δ} → as.Instanced sig → (as.rename α).Instanced sig
  | _, .nil, _ => trivial
  | _, .snoc _ _, h => by
    simp only [InstanceArgs.rename, InstanceArgs.Instanced] at h ⊢
    exact ⟨Term.Instanced.rename (Ren.liftN _ α) h.1, InstanceArgs.Instanced.rename α h.2⟩

end

theorem Destructors.Instanced.rename {Γ Γ' : Scope} (α : Ren Γ' Γ) :
    {ns : List Name} → {ds : Destructors k Γ ns} → ds.Instanced sig →
      (ds.rename α).Instanced sig
  | _, .nil, _ => trivial
  | _, .cons .., h => by
    simp only [Destructors.rename, Destructors.Instanced] at h ⊢
    exact ⟨Term.Instanced.rename _ h.1, Destructors.Instanced.rename (Ren.lift α) h.2⟩

theorem Destructors.Instanced.pos {d : Name} {p q ς : Grade} {ps' : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps'} → {B : Term k (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} → ds.Instanced sig →
        Destructors.Pos d p q ς ds Ξ Θ B ψ → B.Instanced sig
  | _, _, _, _, _, _, _, h, .here => h.1
  | _, _, _, _, _, _, _, h, .there hd => Destructors.Instanced.pos h.2 hd

/-- A typed type satisfies `Term.Instanced`, and so do the results of the destructors of a codata
type that are neither recursive nor nested. -/
theorem HasType.instanced {Γ : Scope} {ctx : Context k Γ} {A T : Term k Γ}
    (h : HasType sig ctx A T) : A.Instanced sig := by
  suffices H : Derivations.Conclusion
      (hasType := fun sig {k Γ} _ t _ _ => Term.Instanced (k := k) (Γ := Γ) sig t)
      (hasInstanceArgs := fun sig {k Γ Δ} _ as _ _ =>
        InstanceArgs.Instanced (k := k) (Γ := Γ) (Δ := Δ) sig as) from
    H.hasType h
  apply Derivations.induction
  case hasType_inst =>
    exact fun h hqp hl hadm _ has_ih => ⟨⟨_, rfl, hqp, hl, h, hadm⟩, has_ih⟩
  case hasType_conv => exact fun _ _ ht_ih _ => ht_ih
  case hasInstanceArgs_var => exact fun _ _ has_ih ha_ih => ⟨ha_ih, has_ih⟩
  case hasInstanceArgs_secondOrder => exact fun _ _ has_ih hB_ih => ⟨hB_ih, has_ih⟩
  all_goals intros; trivial

theorem WfDestructors.instanced {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
    {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
    {ctx : Context decl.levels Γ} {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels}
    (h : WfDestructors sig decl ι @ν as ctx ds κ) (hp : ds.Plain decl.names) :
    ds.Instanced sig := by
  suffices H : Derivations.Conclusion
      (hasType := fun sig {k Γ} _ t _ _ => Term.Instanced (k := k) (Γ := Γ) sig t)
      (hasInstanceArgs := fun sig {k Γ Δ} _ as _ _ =>
        InstanceArgs.Instanced (k := k) (Γ := Γ) (Δ := Δ) sig as)
      (wfDestructors := fun sig decl _ {_ _} _ _ _ ds _ _ =>
        ds.Plain decl.names → ds.Instanced sig) from
    H.wfDestructors h hp
  apply Derivations.induction
  case hasType_inst =>
    exact fun h hqp hl hadm _ has_ih => ⟨⟨_, rfl, hqp, hl, h, hadm⟩, has_ih⟩
  case hasType_conv => exact fun _ _ ht_ih _ => ht_ih
  case hasInstanceArgs_var => exact fun _ _ has_ih ha_ih => ⟨ha_ih, has_ih⟩
  case hasInstanceArgs_secondOrder => exact fun _ _ has_ih hB_ih => ⟨hB_ih, has_ih⟩
  case wfDestructors_cons =>
    exact fun _ _ _ _ _ _ _ _ hB_ih hds_ih => fun hp => ⟨hB_ih, hds_ih hp.cons_inv.2⟩
  case wfDestructors_nested =>
    exact fun _ _ _ _ _ _ _ _ hB_ih hds_ih => fun hp =>
      ⟨hB_ih, (hds_ih (Destructors.Plain.of_rename _ hp.cons_inv.2)).rename _⟩
  case wfDestructors_recursive =>
    refine fun hD _ _ _ _ _ _ _ => fun hp => absurd hp.cons_inv.1 ?_
    simp [TypeDeclaration.blockInstance, Term.blockNest, Term.nest, hD]
  case wfDestructors_nestedBlock =>
    refine fun hn _ _ _ _ _ _ _ _ _ _ _ => fun hp => absurd hp.cons_inv.1 ?_
    rw [hn]
    exact nofun
  all_goals intros; trivial

/-! ## Strict Positivity at a Destructor

The result of a destructor is strictly positive in the variables of its scope that stand for the
parameters in which the destructors are, and these variables have the nestings of the parameters and
the arguments of the instance.
The result of a destructor that is neither recursive nor nested is strictly positive below the
declared types that have a map only, since a type of the block itself would give it a position. -/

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

theorem Destructors.Pos.blockNest_plain {names : List Name} {d : Name} {p q ς : Grade}
    {ps' : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps'} → {B : Term k (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} → ds.Plain names →
        Destructors.Pos d p q ς ds Ξ Θ B ψ → B.blockNest names = .plain
  | _, _, _, _, _, _, _, h, .here => h.cons_inv.1
  | _, _, _, _, _, _, _, h, .there hd => Destructors.Pos.blockNest_plain h.cons_inv.2 hd

theorem TypeDeclaration.Positive.mem_names {decl : TypeDeclaration} {D : Name} {i : Nat}
    (h : decl.Positive D i) : D ∈ decl.names := by
  rcases h with ⟨T, hT, rfl, -⟩ | ⟨T, hT, rfl, -⟩
  · exact TypeDeclaration.name_mem_names hT
  · exact TypeDeclaration.codata_name_mem_names hT

mutual

theorem Term.Positive.hasMapAt {decl : TypeDeclaration} {Γ : Scope} {e : Scope.Entry}
    {x : Var Γ e} {Λ : Nesting Name Γ} (hΛ : ∀ (e : Scope.Entry) (y : Var Γ e), Λ y = .plain) :
    {A : Term k Γ} → Term.Positive (sig.PositiveIn decl) x A →
      A.nest (fun D => if D ∈ decl.names then some D else none) @Λ = .plain →
        Term.Positive sig.HasMapAt x A
  | _, .absent h, _ => .absent h
  | _, .var h, _ => .var h
  | .inst D _ _ _ _, .inst h, hA => by
    rw [Term.nest] at hA
    by_cases hD : D ∈ decl.names
    · simp only [hD, ite_true] at hA
      exact nomatch hA
    · simp only [hD, ite_false] at hA
      exact .inst (InstanceArgs.Positive.hasMapAt hΛ hD h (Nest.all_isPlain_of_ofArgs hA))
termination_by structural _ h _ => h

theorem InstanceArgs.Positive.hasMapAt {decl : TypeDeclaration} {Γ : Scope} {e : Scope.Entry}
    {x : Var Γ e} {Λ : Nesting Name Γ} (hΛ : ∀ (e : Scope.Entry) (y : Var Γ e), Λ y = .plain)
    {D : Name} (hD : D ∉ decl.names) :
    {Δ : Scope} → {as : InstanceArgs k Γ Δ} → InstanceArgs.Positive (sig.PositiveIn decl) D x as →
      (as.nest (fun D => if D ∈ decl.names then some D else none) @Λ).all Nest.isPlain = true →
        InstanceArgs.Positive sig.HasMapAt D x as
  | _, _, .nil, _ => .nil
  | _, _, .positive hm has hB, h => by
    rw [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at h
    refine .positive (hm.resolve_left fun hm => hD hm.mem_names)
      (InstanceArgs.Positive.hasMapAt hΛ hD has h.2)
      (Term.Positive.hasMapAt (Nesting.liftN_plain _ hΛ) hB (Nest.eq_plain_of_isPlain h.1))
  | _, _, .absent has hB, h => by
    rw [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at h
    exact .absent (InstanceArgs.Positive.hasMapAt hΛ hD has h.2) hB
termination_by structural _ _ h _ => h

end

/-! ## Resumable Types

A type whose variables with a position have resumable types at their nestings, and which is strictly
positive in them below declared types that have a map, is resumable at its nesting, when its
instances with a position are: these are the instances of the codata types that have a map, which a
well-formed signature makes resumable by recursion on the signature. -/

section

variable (sig : Signature) (names : List Name) (r : Grade) (qs : List Quality)
  (ls : List (Level k)) (ps : List Grade) (κ : Universe k) (χ : Grade)

/-- Every instance of a declared type of the signature `Σ'`, at an admissible instance, that has a
map at the parameters whose arguments have a position, one of which has a position, is resumable at
the nestings of its arguments when they are. -/
def Signature.InstancesResumable (sig' : Signature) : Prop :=
  ∀ {Γ Δ : Scope} {E : Name} {qs' : List Quality} {ls' : List (Level k)} {ps' : List Grade}
    {as : InstanceArgs k Γ Δ} {νs : List (Nest Name)},
    (∃ (decl : TypeDeclaration) (_ : Δ = decl.scope)
        (hqp : Instance.AsMany decl.sorts decl.grades qs' ps'),
      ls'.length = decl.levels ∧ sig'.HasDeclaredType E decl ∧ decl.constraint hqp.inst) →
    (∀ (e : Scope.Entry) (y : Var Δ e), (Nesting.ofArgs νs y).isPlain = false →
      sig'.HasMapAt E y.level) →
    (∃ (e : Scope.Entry) (y : Var Δ e), (Nesting.ofArgs νs y).isPlain = false) →
    InstanceArgs.Resumable sig names r qs ls ps κ χ νs as →
    Term.Resumable sig names r qs ls ps κ χ (.inst νs) (.inst E qs' ls' ps' as)

end

mutual

/-- A type `A` that satisfies `Term.Instanced`, strictly positive below the declared types that have
a map in the variables whose nestings in `Λ` have a position, is resumable at its nesting once its
levels are instantiated by `L` and its variables substituted by `φ`, when the images of these
variables are resumable at their nestings, and the instances with a position are. -/
theorem Term.resumable_of {sig' : Signature}
    (hI : Signature.InstancesResumable sig names r qs ls ps κ χ sig') {k' : Nat}
    (L : Fin k' → Level k) :
    {Ψ Γ : Scope} → (A : Term k' Ψ) → A.Instanced sig' → (Λ : Nesting Name Ψ) →
      (φ : Subst k Γ Ψ) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain → Term.Positive sig'.HasMapAt x A) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        Term.Resumable sig names r qs ls ps κ χ (Λ x) (φ x)) →
      Term.Resumable sig names r qs ls ps κ χ (A.nest (fun _ => none) @Λ)
        ((A.substLevels L).subst φ)
  | _, _, .var x ts, _, Λ, φ, _, hφ => by
    by_cases hx : Λ x = .plain
    · rw [Term.nest, hx]
      exact Term.Resumable.plain _
    · rw [Term.nest, Term.substLevels, Term.subst, Term.instantiate_eq_subst₀,
        Term.subst₀_eq_subst]
      exact Term.Resumable.subst (hφ _ x hx) _
  | _, _, .inst E qs' ls' ps' as, hA, Λ, φ, hpos, hφ => by
    simp only [Term.Instanced] at hA
    have hn : Term.nest (fun _ => none) @Λ (.inst E qs' ls' ps' as) =
        Nest.ofArgs (as.nest (fun _ => none) @Λ) := rfl
    rw [hn]
    cases hall : (as.nest (fun _ => none) @Λ).all Nest.isPlain with
    | true =>
      simp only [Nest.ofArgs, hall, ↓reduceIte]
      exact Term.Resumable.plain _
    | false =>
      simp only [Nest.ofArgs, hall, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨decl, hΔ, hqp, hl, hD, hadm⟩ := hA.1
      have hpos' : ∀ (e : Scope.Entry) (x : Var _ e), Λ x ≠ .plain →
          InstanceArgs.Positive sig'.HasMapAt E x as := fun e x hx => (hpos e x hx).inst_args
      rw [Term.substLevels, Term.subst]
      refine hI ⟨decl, hΔ, hqp, (List.length_map _).trans hl, hD, hadm⟩
        (fun e y hy => InstanceArgs.marks_of_nest hpos' y fun h => by
          rw [h] at hy
          exact nomatch hy)
        (InstanceArgs.exists_ofArgs _ as hall)
        (InstanceArgs.resumable_of hI L as hA.2 Λ φ hpos' hφ)
  | _, _, .sort _, _, _, _, _, _ | _, _, .const .., _, _, _, _, _
  | _, _, .ctor .., _, _, _, _, _ | _, _, .recursor .., _, _, _, _, _
  | _, _, .obs .., _, _, _, _, _ | _, _, .corec .., _, _, _, _, _
  | _, _, .equality .., _, _, _, _, _ | _, _, .refl .., _, _, _, _, _
  | _, _, .transp .., _, _, _, _, _ | _, _, .propExt .., _, _, _, _, _
  | _, _, .coind .., _, _, _, _, _ => Term.Resumable.plain _
termination_by structural _ _ A => A

/-- The arguments `ā` of an instance of `E` are resumable at their nestings, as `Term.resumable_of`
states of a type. -/
theorem InstanceArgs.resumable_of {sig' : Signature}
    (hI : Signature.InstancesResumable sig names r qs ls ps κ χ sig') {k' : Nat}
    (L : Fin k' → Level k) {E : Name} :
    {Ψ Γ Δ : Scope} → (as : InstanceArgs k' Ψ Δ) → as.Instanced sig' → (Λ : Nesting Name Ψ) →
      (φ : Subst k Γ Ψ) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        InstanceArgs.Positive sig'.HasMapAt E x as) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        Term.Resumable sig names r qs ls ps κ χ (Λ x) (φ x)) →
      InstanceArgs.Resumable sig names r qs ls ps κ χ (as.nest (fun _ => none) @Λ)
        ((as.substLevels L).subst φ)
  | _, _, _, .nil, _, _, _, _, _ => by
    rw [InstanceArgs.nest]
    exact trivial
  | _, _, _, .snoc (e := e') as B, has, Λ, φ, hpos, hφ => by
    simp only [InstanceArgs.Instanced] at has
    rw [InstanceArgs.nest, InstanceArgs.substLevels, InstanceArgs.subst]
    refine ⟨Term.resumable_of hI L B has.1 (Nesting.liftN _ @Λ) (Subst.liftN _ φ)
      (fun e z hz => ?_) (fun e z hz => ?_),
      InstanceArgs.resumable_of hI L as has.2 Λ φ (fun e x hx => (hpos e x hx).snoc_inv.1) hφ⟩
    · obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      exact (hpos e x hx).snoc_inv.2
    · obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      rw [Nesting.liftN_weakenN, Subst.liftN_weakenN, Term.rename_eq_subst]
      exact Term.Resumable.subst (hφ e x hx) _
termination_by structural _ _ _ as => as

end

/-- The instances of the codata types of a well-formed signature that have a map are resumable at
the nestings of their arguments when these are: the corecursor without state of the type resumes
the observation by each of its destructors at the nesting of its result, which is strictly positive
below the declared types that have a map, in the signature before the type, and resumable by
recursion on this signature. -/
theorem Signature.instancesResumable (sig' : Signature) (hsig : WfSig sig')
    (hs : ∀ decl, Entry.typeDeclaration decl ∈ sig' → Entry.typeDeclaration decl ∈ sig) :
    Signature.InstancesResumable sig names r qs ls ps κ χ sig' := by
  intro Γ Δ E qs' ls' ps' as νs hhead hmark hne has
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
  have hIF : Signature.InstancesResumable sig names r qs ls ps κ χ sigF :=
    Signature.instancesResumable sigF (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf))
    (fun decl' h => hs decl' (Signature.subset_of_cons_suffix hsuf h))
  cases hdecl with
  | data hb _ _ _ _ _ _ =>
    have hT' := hT.2.1
    simp [TypeDeclaration.codataTypes, hb] at hT'
  | codata hb _ _ hds hpF _ _ _ =>
    have hnd := hd.destructors_nodup hT
    have hcn := TypeDeclaration.codataTypes_nodup (hd.nodup hT.1)
    intro Γ' θ Ss gs t
    rw [Term.subst]
    have has' := InstanceArgs.Resumable.subst θ has
    have inner : ∀ {d : Name} {p q ς : Grade} {ps₁ : List Parameter} {Ξ : Scope}
        {Θ : Telescope decl.levels Ξ ps₁} {B : Term decl.levels (Ξ.extend ps₁.length)}
        {ψ : ResultOwnership Grade ps₁.length} (hd₀ : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ),
        ∃ g, Term.Resumed sig names r qs ls ps κ Grade.one (Ss.rename (Ren.weakenN ps₁.length))
          (gs.rename (Ren.weakenN ps₁.length))
          (B.nest (fun _ => none) (Nesting.liftN ps₁.length (hd₀.nesting (Nesting.ofArgs νs))))
          ((B.substLevels (ls'.getFin hl)).subst
            (Subst.liftN _ (hd₀.obsSubstOf E qs' ls' ps' (as.subst θ) t)))
          (t.observation E qs' ls' ps' (InstanceArgs.positionsIn names κ r Ss νs (as.subst θ))
            d ps₁) g := fun hd₀ => by
      have hW := hds hqp.inst hadm T hT.2.1
      have hBpl := hd₀.blockNest_plain (hTplain hqp.inst)
      refine Term.Resumable.exists ((Term.resumable_of hIF (ls'.getFin hl) _
        ((hW.instanced (hTplain _)).pos hd₀) _ _ (fun e z hz => ?_) (fun e z hz => ?_)).regrade
          Grade.one) _ _ _
      · exact Term.Positive.hasMapAt (Λ := Nesting.plain) (fun _ _ => rfl)
          (hd₀.positive (fun e x hx => hpF hqp.inst hadm T hT.2.1 x
            (hTmark x (Nest.isPlain_eq_false hx))) e z hz) hBpl
      · obtain ⟨x', rfl, hx'⟩ := Nesting.exists_of_liftN _ z hz
        obtain ⟨x, hnx, hox⟩ := hd₀.obsSubst_of_nesting _ _ (as.subst θ).toSubst x' hx'
        rw [Nesting.liftN_weakenN, Subst.liftN_weakenN, Destructors.Pos.obsSubstOf, hox, hnx,
          Term.rename_eq_subst]
        exact Term.Resumable.subst (InstanceArgs.Resumable.toSubst has' x) _
    have hlt : ∀ {i : Nat} {c : Nat × CodataType decl.sorts decl.grades decl.levels decl.scope ×
        Name}, decl.codataCases[i]? = some c → i < decl.codataCases.length :=
      fun h => (List.getElem?_eq_some_iff.1 h).1
    obtain ⟨gs', hgl, hgs'⟩ := DestructorBranches.exists_of_forall decl.codataCases.length
      (fun i b =>
        (∀ j (T' : CodataType decl.sorts decl.grades decl.levels decl.scope) d,
          decl.codataCases[i]? = some (j, T', d) → T'.name ≠ E → b = ⟨0, 0, 0, t⟩) ∧
        ∀ j d, decl.codataCases[i]? = some (j, T, d) →
          (∃ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope)
            (Θ : Telescope decl.levels Ξ ps₁) (B : Term decl.levels (Ξ.extend ps₁.length))
            (ψ : ResultOwnership Grade ps₁.length)
            (_ : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ) (g : _), b = ⟨0, 0, ps₁.length, g⟩) ∧
          ∀ (p q ς : Grade) (ps₁ : List Parameter) (Ξ : Scope) (Θ : Telescope decl.levels Ξ ps₁)
            (B : Term decl.levels (Ξ.extend ps₁.length)) (ψ : ResultOwnership Grade ps₁.length)
            (g : Term k (Γ'.extend ps₁.length)) (hd : (T.body hqp.inst).Pos d p q ς Ξ Θ B ψ),
            b = ⟨0, 0, ps₁.length, g⟩ →
            Term.Resumed sig names r qs ls ps κ Grade.one (Ss.rename (Ren.weakenN ps₁.length))
              (gs.rename (Ren.weakenN ps₁.length))
              (B.nest (fun _ => none) (Nesting.liftN ps₁.length (hd.nesting (Nesting.ofArgs νs))))
              ((B.substLevels (ls'.getFin hl)).subst
                (Subst.liftN _ (hd.obsSubstOf E qs' ls' ps' (as.subst θ) t)))
              (t.observation E qs' ls' ps'
                (InstanceArgs.positionsIn names κ r Ss νs (as.subst θ)) d ps₁) g)
      (fun i hi => by
        obtain ⟨⟨j, T', d⟩, hc⟩ : ∃ c, decl.codataCases[i]? = some c :=
          ⟨_, List.getElem?_eq_getElem hi⟩
        by_cases hn : T'.name = E
        · obtain rfl : T' = T := List.eq_of_nodup_map hcn
            (List.mem_of_getElem? (TypeDeclaration.codataTypes_getElem?_of_codataCases
              (List.mem_of_getElem? hc))) hT.2.1 (hn.trans hT.2.2.symm)
          have hdm := (TypeDeclaration.mem_casesFrom (List.mem_of_getElem? hc)).2
          obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, ⟨hd₀⟩⟩ := Destructors.exists_pos _ hdm
          obtain ⟨g, hg⟩ := inner hd₀
          refine ⟨⟨0, 0, ps₁.length, g⟩, fun j' T'' d' hc' hn' => ?_, fun j' d' hc' => ?_⟩
          · rw [hc] at hc'
            cases hc'
            exact absurd hn hn'
          · rw [hc] at hc'
            cases hc'
            refine ⟨⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd₀, g, rfl⟩,
              fun p' q' ς' ps₂ Ξ' Θ' B' ψ' g' hd' hb => ?_⟩
            refine Destructors.Pos.forall_of hnd
              (motive := fun {_ _ _ ps₂ _ _ B₂ _} hd => ∀ g' : Term k (Γ'.extend ps₂.length),
                (⟨0, 0, ps₁.length, g⟩ : Σ n m a, Term k (((Γ'.extend n).extend m).extend a)) =
                  ⟨0, 0, ps₂.length, g'⟩ →
                Term.Resumed sig names r qs ls ps κ Grade.one (Ss.rename (Ren.weakenN ps₂.length))
                  (gs.rename (Ren.weakenN ps₂.length))
                  (B₂.nest (fun _ => none)
                    (Nesting.liftN ps₂.length (hd.nesting (Nesting.ofArgs νs))))
                  ((B₂.substLevels (ls'.getFin hl)).subst
                    (Subst.liftN _ (hd.obsSubstOf E qs' ls' ps' (as.subst θ) t)))
                  (t.observation E qs' ls' ps'
                    (InstanceArgs.positionsIn names κ r Ss νs (as.subst θ)) d ps₂) g')
              hd₀ (fun g' h => ?_) hd' g' hb
            cases h
            exact hg
        · refine ⟨⟨0, 0, 0, t⟩, fun _ _ _ _ _ => rfl, fun j' d' hc' => ?_⟩
          rw [hc] at hc'
          cases hc'
          exact absurd hT.2.2 hn)
    refine ⟨_, .codata ⟨hs _ hT.1, hT.2⟩ hqp hl (InstanceArgs.Resumable.instancesAt has')
      (fun e x hx => (hpF hqp.inst hadm T hT.2.1 x (hTmark x (Nest.isPlain_eq_false hx))).mono
        fun _ _ _ => trivial) hgl
      (fun i j T' d hc hn => ?_) (fun i j d hc => ?_)
      (fun i j d p q ς ps₁ Ξ Θ B ψ g hc hd hg => ?_)⟩
    · obtain ⟨b, hb, hP⟩ := hgs' i (hlt hc)
      exact hb.trans (congrArg some (hP.1 j T' d hc hn))
    · obtain ⟨b, hb, hP⟩ := hgs' i (hlt hc)
      obtain ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, g, hbe⟩ := (hP.2 j d hc).1
      exact ⟨p, q, ς, ps₁, Ξ, Θ, B, ψ, hd, g, hb.trans (congrArg some hbe)⟩
    · obtain ⟨b, hb, hP⟩ := hgs' i (hlt hc)
      exact (hP.2 j d hc).2 p q ς ps₁ Ξ Θ B ψ g hd (Option.some.inj (hb.symm.trans hg))
termination_by sig'.length
decreasing_by
  -- The order of `Nat` by `≤` gives the decrease; `omega` would bring `Classical.choice`.
  exact List.IsSuffix.length_le hsuf

end Sic.Core
