module

public import Sic.Core.Typing
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Resumption.Positions
import Sic.Core.Resumption.Positivity
import Sic.Core.Resumption.Substitution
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
    (∃ (decl : TypeDeclaration) (_ : Δ = decl.scope) (hI : decl.AsMany qs ls ps),
      sig.HasDeclaredType D decl ∧ decl.constraint hI.inst) ∧
      InstanceArgs.Instanced sig as
  | _, _ => True

/-- Each of the arguments `ā` of an instance satisfies `Term.Instanced`. -/
def InstanceArgs.Instanced (sig : Signature) : {Γ Δ : Scope} → InstanceArgs k Γ Δ → Prop
  | _, _, .nil => True
  | _, _, .snoc as B => Term.Instanced sig B ∧ InstanceArgs.Instanced sig as

end

/-- The result of each destructor of `d̄` that holds no type of the block of `decl` satisfies
`Term.Instanced`, and that of each recursive one is an instance of the block. -/
def Destructors.Instanced (sig : Signature) (decl : TypeDeclaration) : {Γ : Scope} →
    {ns : List Name} → Destructors k Γ ns → Prop
  | _, _, .nil => True
  | _, _, .cons _ _ _ _ B _ _ ds =>
    (B.blockNest decl.names = .plain → Term.Instanced sig B) ∧
      (∀ D, B.blockNest decl.names = .direct D →
        ∃ (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
          (as : InstanceArgs k _ decl.scope), B = .inst D qs ls ps as ∧ decl.AsMany qs ls ps) ∧
      Destructors.Instanced sig decl ds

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
    {decl : TypeDeclaration} → {ns : List Name} → {ds : Destructors k Γ ns} →
      ds.Instanced sig decl → (ds.rename α).Instanced sig decl
  | _, _, .nil, _ => trivial
  | _, _, .cons .., h => by
    simp only [Destructors.rename, Destructors.Instanced, Term.blockNest_rename] at h ⊢
    refine ⟨fun hB => Term.Instanced.rename _ (h.1 hB), fun D hB => ?_,
      Destructors.Instanced.rename (Ren.lift α) h.2.2⟩
    obtain ⟨qs, ls, ps, as, rfl, hI⟩ := h.2.1 D hB
    exact ⟨_, _, _, _, rfl, hI⟩

theorem Destructors.Instanced.pos {decl : TypeDeclaration} {d : Name} {p q ς : Grade}
    {ps' : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → {Ξ : Scope} →
      {Θ : Telescope k Ξ ps'} → {B : Term k (Ξ.extend ps'.length)} →
      {ψ : ResultOwnership Grade ps'.length} → ds.Instanced sig decl →
        Destructors.Pos d p q ς ds Ξ Θ B ψ →
        (B.blockNest decl.names = .plain → B.Instanced sig) ∧
        ∀ D, B.blockNest decl.names = .direct D →
          ∃ (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
            (as : InstanceArgs k _ decl.scope), B = .inst D qs ls ps as ∧ decl.AsMany qs ls ps
  | _, _, _, _, _, _, _, h, .here => ⟨h.1, h.2.1⟩
  | _, _, _, _, _, _, _, h, .there hd => Destructors.Instanced.pos h.2.2 hd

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
    exact fun h hI hadm _ has_ih => ⟨⟨_, rfl, hI, h, hadm⟩, has_ih⟩
  case hasType_conv => exact fun _ _ ht_ih _ => ht_ih
  case hasInstanceArgs_var => exact fun _ _ has_ih ha_ih => ⟨ha_ih, has_ih⟩
  case hasInstanceArgs_secondOrder => exact fun _ _ has_ih hB_ih => ⟨hB_ih, has_ih⟩
  all_goals intros; trivial

theorem WfDestructors.instanced {decl : TypeDeclaration} {ι : Instance decl.sorts decl.grades}
    {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ} {as : InstanceArgs decl.levels Γ decl.scope}
    {ctx : Context decl.levels Γ} {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels}
    (h : WfDestructors sig decl ι @ν as ctx ds κ) : ds.Instanced sig decl := by
  suffices H : Derivations.Conclusion
      (hasType := fun sig {k Γ} _ t _ _ => Term.Instanced (k := k) (Γ := Γ) sig t)
      (hasInstanceArgs := fun sig {k Γ Δ} _ as _ _ =>
        InstanceArgs.Instanced (k := k) (Γ := Γ) (Δ := Δ) sig as)
      (wfDestructors := fun sig decl _ {_ _} _ _ _ ds _ _ =>
        ds.Instanced sig decl) from
    H.wfDestructors h
  apply Derivations.induction
  case hasType_inst =>
    exact fun h hI hadm _ has_ih => ⟨⟨_, rfl, hI, h, hadm⟩, has_ih⟩
  case hasType_conv => exact fun _ _ ht_ih _ => ht_ih
  case hasInstanceArgs_var => exact fun _ _ has_ih ha_ih => ⟨ha_ih, has_ih⟩
  case hasInstanceArgs_secondOrder => exact fun _ _ has_ih hB_ih => ⟨hB_ih, has_ih⟩
  case wfDestructors_cons =>
    exact fun hn _ _ _ _ _ _ _ hB_ih hds_ih =>
      ⟨fun _ => hB_ih, fun _ hB => (nomatch hn.symm.trans hB), hds_ih⟩
  case wfDestructors_nested =>
    exact fun hn _ _ _ _ _ _ _ hB_ih hds_ih =>
      ⟨fun _ => hB_ih, fun _ hB => (nomatch hn.symm.trans hB), hds_ih.rename _⟩
  case wfDestructors_recursive =>
    refine fun hD _ _ _ _ _ _ hds_ih => ⟨fun hp => absurd hp ?_, fun D hB => ?_, hds_ih.rename _⟩
    · simp [TypeDeclaration.blockInstance, Term.blockNest, Term.nest, Nest.marks, hD]
    · simp only [TypeDeclaration.blockInstance, Term.blockNest, Term.nest, Nest.marks, hD, ite_true,
        id, Nest.direct.injEq] at hB
      subst hB
      exact ⟨_, _, _, _, rfl, ⟨⟨List.length_ofFn, List.length_ofFn⟩, List.length_ofFn⟩⟩
  case wfDestructors_nestedBlock =>
    exact fun hn _ _ _ _ _ _ _ _ _ _ hds_ih => ⟨fun hB => (nomatch hn.symm.trans hB),
      fun _ hB => (nomatch hn.symm.trans hB), hds_ih.rename _⟩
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

mutual

theorem Term.Positive.hasMapAt {decl : TypeDeclaration} {Γ : Scope} {e : Scope.Entry}
    {x : Var Γ e} {Λ : Nesting Name Γ} (hΛ : ∀ (e : Scope.Entry) (y : Var Γ e), Λ y = .plain) :
    {A : Term k Γ} → Term.Positive (sig.MapsIn decl) x A →
      A.nest (Nest.marks decl.names id) @Λ = .plain →
        Term.Positive sig.HasMapAt x A
  | _, .absent h, _ => .absent h
  | _, .var h, _ => .var h
  | .inst D _ _ _ _, .inst h, hA => by
    rw [Term.nest] at hA
    by_cases hD : D ∈ decl.names
    · simp only [Nest.marks, hD, ite_true] at hA
      exact nomatch hA
    · simp only [Nest.marks, hD, ite_false] at hA
      exact .inst (InstanceArgs.Positive.hasMapAt hΛ
        (fun _ hm => hm.resolve_left fun hm => hD hm.mem_names) h (Nest.all_isPlain_of_ofArgs hA))
termination_by structural _ h _ => h

theorem InstanceArgs.Positive.hasMapAt {decl : TypeDeclaration} {Γ : Scope} {e : Scope.Entry}
    {x : Var Γ e} {Λ : Nesting Name Γ} (hΛ : ∀ (e : Scope.Entry) (y : Var Γ e), Λ y = .plain)
    {head head' : Nat → Prop} (hh : ∀ i, head i → head' i) :
    {Δ : Scope} → {as : InstanceArgs k Γ Δ} → InstanceArgs.Positive (sig.MapsIn decl) head x as →
      (as.nest (Nest.marks decl.names id) @Λ).all Nest.isPlain = true →
        InstanceArgs.Positive sig.HasMapAt head' x as
  | _, _, .nil, _ => .nil
  | _, _, .positive hm has hB, h => by
    rw [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at h
    refine .positive (hh _ hm)
      (InstanceArgs.Positive.hasMapAt hΛ hh has h.2)
      (Term.Positive.hasMapAt (Nesting.liftN_plain _ hΛ) hB (Nest.isPlain_iff.1 h.1))
  | _, _, .absent has hB, h => by
    rw [InstanceArgs.nest, List.all_cons, Bool.and_eq_true] at h
    exact .absent (InstanceArgs.Positive.hasMapAt hΛ hh has h.2) hB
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

mutual

/-- A type `A` that satisfies `Term.Instanced`, strictly positive below the declared types that have
a map in the variables whose nestings in `Λ` have a position, is resumable at its nesting once its
levels are instantiated by `L` and its variables substituted by `φ`, when the images of these
variables are resumable at their nestings, and the instances with a position are. -/
theorem Term.resumable_of {sig' : Signature}
    (hI : Signature.InstancesResumable sig names r qs ls ps κ χ sig') {k' : Nat}
    (L : Fin k' → Level k) :
    {Ψ Γ : Scope} → (A : Term k' Ψ) → A.Instanced sig' → (Λ : Nesting Position Ψ) →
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
      obtain ⟨decl, hΔ, hJ, hD, hadm⟩ := hA.1
      have hpos' : ∀ (e : Scope.Entry) (x : Var _ e), Λ x ≠ .plain →
          InstanceArgs.Positive sig'.HasMapAt (sig'.HasMapAt E) x as :=
            fun e x hx => (hpos e x hx).inst_args
      rw [Term.substLevels, Term.subst]
      refine hI ⟨decl, hΔ, hJ.substLevels L, hD, hadm⟩
        (InstanceArgs.length_nest _ _ as)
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
    {Ψ Γ Δ : Scope} → (as : InstanceArgs k' Ψ Δ) → as.Instanced sig' → (Λ : Nesting Position Ψ) →
      (φ : Subst k Γ Ψ) →
      (∀ (e : Scope.Entry) (x : Var Ψ e), Λ x ≠ .plain →
        InstanceArgs.Positive sig'.HasMapAt (sig'.HasMapAt E) x as) →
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
    H.wfFields h hI hu νs hlen hvar L β Λ φ ts ys Ss gs
  apply Derivations.induction
  case wfFields_nil =>
    intro sigF decl ι Ψ ν₀ as₀ ctx κ₀ hctx _ hI hu νs hlen hvar L Γ' β Λ Γ φ ts ys Ss gs
    intros
    cases ts
    cases ys
    exact ⟨_, .nil⟩
  case wfFields_cons =>
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A Θ κ₁ κ₀ hn hA hκ hν hΘ hp hA_ih hΘ_ih hI hu νs hlen
      hvar L Γ' β Λ Γ φ ts ys Ss gs hnn hν₀ hpos hφ hA'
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
    obtain ⟨ws, hws⟩ := hΘ_ih hI hu νs hlen hvar L (Ren.lift β) (Nesting.lift @Λ)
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
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p A Θ κ₁ κ₀ hn hν hA hκ hΘ hp hA_ih hΘ_ih hI hu νs hlen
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
    have hw : (A.rename β).nest (fun _ => none) @Λ ≠ .plain → ∃ w,
        Term.Resumed sig names r qs ls ps κ Grade.one Ss gs ((A.rename β).nest (fun _ => none) @Λ)
          (((A.rename β).substLevels L).subst φ) t w := fun _ =>
      (Term.resumable_of hI L (A.rename β) ((HasType.instanced hA).rename β) Λ φ
        (fun e x hx => Term.Positive.hasMapAt (Λ := Nesting.plain) (fun _ _ => rfl)
          (hpos e x hx).cons_inv.1 ((Term.blockNest_rename decl.names β A).trans hn))
        hφ).exists Ss gs t
    revert ys
    rw [Telescope.nest, hn, Telescope.nest_rename]
    intro ys
    obtain ⟨ws, hws⟩ := hΘ_ih hI hu νs hlen hvar L (fun x => .succ (β x)) (Nesting.lift @Λ)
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
    intro sigF decl ι Ψ ν₀ as₀ ctx pts q p D Θ κ₀ bs hD hbs hΘ hp hbs_ih hΘ_ih hI hu νs hlen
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
    obtain ⟨ws, hws⟩ := hΘ_ih hI hu νs hlen hvar L (fun x => .succ (β x)) (Nesting.lift @Λ)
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
      hΘ_ih hI hu νs hlen hvar L Γ' β Λ Γ φ ts ys Ss gs hnn
    exact absurd hn (hnn _ List.mem_cons_self μs)
  all_goals intros; trivial

/-- The nesting of the abstraction to a variable of the arguments of an instance does not change
under a renaming that keeps the nestings. -/
theorem InstanceArgs.nest_toSubst_rename {α : Type} (mark : Name → Option α) {Γ Γ' Δ : Scope}
    (ρ : Ren Γ' Γ) {ν : Nesting α Γ} {ν' : Nesting α Γ'}
    (h : ∀ (e : Scope.Entry) (x : Var Γ e), ν' (ρ x) = ν x) (as : InstanceArgs k Γ Δ)
    {e : Scope.Entry} (y : Var Δ e) :
    ((as.rename ρ).toSubst y).nest mark (Nesting.liftN e.params.length @ν') =
      (as.toSubst y).nest mark (Nesting.liftN e.params.length @ν) := by
  rw [← InstanceArgs.toSubst_rename]
  exact Term.nest_rename _ _ (Nesting.liftN_rename _ h) _

/-- The nesting of the abstraction to a variable of the arguments of an instance does not change
under a renaming that keeps the nestings, followed by the weakening by a variable. -/
theorem InstanceArgs.nest_toSubst_rename_succ {α : Type} (mark : Name → Option α)
    {Γ Γ' Δ : Scope} {e₀ : Scope.Entry} (β : Ren Γ' Γ) {Λ : Nesting α Γ'}
    (as : InstanceArgs k Γ Δ) {e : Scope.Entry} (y : Var Δ e) :
    ((as.rename (fun x => (β x).succ (e' := e₀))).toSubst y).nest mark
        (Nesting.liftN e.params.length (Nesting.lift @Λ)) =
      ((as.rename β).toSubst y).nest mark (Nesting.liftN e.params.length @Λ) := by
  have h : as.rename (fun x => (β x).succ (e' := e₀)) = (as.rename β).rename Ren.weaken :=
    (InstanceArgs.rename_rename_of (fun _ => rfl) as).symm
  rw [h]
  exact InstanceArgs.nest_toSubst_rename _ Ren.weaken (fun _ _ => rfl) _ y

/-- The result of a recursive destructor of the destructors `d̄` of a type, renamed by `β`, has the
nestings `λ̄` of the arguments `ā₀` of the type, when these are plain at the parameters that vary
and the destructors are strictly positive in the variables with a position: its uniform arguments
are those of the type, and its arguments of the parameters that vary hold no position. -/
theorem WfDestructors.nest_recursive {sig : Signature} {decl : TypeDeclaration}
    {ι : Instance decl.sorts decl.grades} {marks : Name → Nat → Prop}
    (hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying, marks D j →
      j < decl.uniformScope.length)
    {νs : List (Nest Name)} (hlen : νs.length = decl.scope.length)
    (hvar : ∀ (e : Scope.Entry) (y : Var decl.scope e), decl.uniformScope.length ≤ y.level →
      Nesting.ofArgs νs y = .plain) :
    {Δ : Scope} → {ns : List Name} → {ν : Nesting Nat Δ} →
      {as₀ : InstanceArgs decl.levels Δ decl.scope} → {ctx : Context decl.levels Δ} →
      {ds : Destructors decl.levels Δ ns} → {κ : Universe decl.levels} →
      WfDestructors sig decl ι @ν as₀ ctx ds κ →
      ∀ (Ξ₀ : Scope) (ds' : Destructors decl.levels Ξ₀ ns) (β : Ren Ξ₀ Δ), ds' = ds.rename β →
      ∀ (Λ : Nesting Name Ξ₀),
      (∀ (e : Scope.Entry) (x : Var Ξ₀ e), Λ x ≠ .plain → Destructors.Positive marks x ds') →
      (∀ (e : Scope.Entry) (y : Var decl.scope e), ((as₀.rename β).toSubst y).nest (fun _ => none)
        (Nesting.liftN e.params.length @Λ) = Nesting.ofArgs νs y) →
      ∀ {d : Name} {p q ς : Grade} {ps' : List Parameter} {Ξ : Scope}
        {Θ : Telescope decl.levels Ξ ps'} {B : Term decl.levels (Ξ.extend ps'.length)}
        {ψ : ResultOwnership Grade ps'.length} (h : Destructors.Pos d p q ς ds' Ξ Θ B ψ) {D : Name},
        B.blockNest decl.names = .direct D →
        B.nest (fun _ => none) (Nesting.liftN ps'.length (h.nesting @Λ)) = Nest.ofArgs νs
  | _, _, _, _, _, _, _, .nil _ =>
    fun Ξ₀ ds' β e Λ hpos hA {d p q ς ps' Ξ Θ B ψ} h => by
    rw [Destructors.rename] at e
    subst e
    nomatch h
  | _, _, _, as₀, _, _, _, .cons (ds := ds₀) hn₀ _ _ _ _ _ hds =>
    fun Ξ₀ ds' β e Λ hpos hA {d p q ς ps' Ξ Θ B ψ} h D hB => by
    rw [Destructors.rename] at e
    subst e
    cases h with
    | here =>
      rw [Term.blockNest_rename, hn₀] at hB
      cases hB
    | there h' =>
      refine WfDestructors.nest_recursive hu hlen hvar hds _ _ (Ren.lift β) rfl (Nesting.lift @Λ)
        (fun e x hx => by
          cases x with
          | zero => exact absurd rfl hx
          | succ x => exact (hpos e x hx).cons_inv.2.2)
        (fun e y => ?_) h' hB
      refine (congrArg (fun a : InstanceArgs _ _ _ => (a.toSubst y).nest (fun _ => none)
        (Nesting.liftN e.params.length (Nesting.lift @Λ))) ?_).trans
        ((InstanceArgs.nest_toSubst_rename _ Ren.weaken (fun _ _ => rfl) _ y).trans (hA e y))
      exact (InstanceArgs.rename_rename_of (α₁ := Ren.lift β) (α₂ := Ren.weaken)
        (α₃ := fun x => (β x).succ) (fun _ => rfl) as₀).trans
        (InstanceArgs.rename_rename_of (fun _ => rfl) as₀).symm
  | _, _, _, as₀, _, _, _, .nested (ds := ds₀) hn₀ _ _ _ _ _ hds
  | _, _, _, as₀, _, _, _, .nestedBlock (ds := ds₀) hn₀ _ _ _ _ _ _ _ hds =>
    fun Ξ₀ ds' β e Λ hpos hA {d p q ς ps' Ξ Θ B ψ} h D hB => by
    rw [Destructors.rename,
      Destructors.rename_rename_of (α₁ := Ren.lift β) (α₂ := Ren.weaken)
        (α₃ := fun x => (β x).succ) (fun _ => rfl)] at e
    subst e
    cases h with
    | here =>
      rw [Term.blockNest_rename, hn₀] at hB
      cases hB
    | there h' =>
      exact WfDestructors.nest_recursive hu hlen hvar hds _ _ (fun x => (β x).succ) rfl
        (Nesting.lift @Λ) (fun e x hx => by
          cases x with
          | zero => exact absurd rfl hx
          | succ x => exact (hpos e x hx).cons_inv.2.2)
        (fun e y => (InstanceArgs.nest_toSubst_rename_succ _ β as₀ y).trans (hA e y)) h' hB
  | _, _, _, as₀, _, _, _, .recursive (ps := ps₀) (D := D₀) (ds := ds₀) (bs := bs₀) hD _ _ _ hds =>
    fun Ξ₀ ds' β e Λ hpos hA {d p q ς ps' Ξ Θ B ψ} h D hB => by
    rw [Destructors.rename,
      Destructors.rename_rename_of (α₁ := Ren.lift β) (α₂ := Ren.weaken)
        (α₃ := fun x => (β x).succ) (fun _ => rfl)] at e
    subst e
    cases h with
    | here =>
      have hbs : ∀ (e : Scope.Entry) (z : Var (Ξ₀.extend ps₀.length) e),
          Nesting.liftN ps₀.length @Λ z ≠ .plain →
            (bs₀.rename (Ren.liftN ps₀.length β)).Avoids z := fun e z hz => by
        obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
        have h0 := (hpos e x hx).cons_inv.2.1
        unfold TypeDeclaration.blockInstance at h0
        rw [Term.rename] at h0
        have h1 := Term.Positive.inst_args h0
        rw [InstanceArgs.withVarying_rename] at h1
        exact (InstanceArgs.Positive.withVarying_avoids _ _ (hu D₀ hD) h1).1
      show Nest.ofArgs (((((as₀.rename (Ren.weakenN ps₀.length)).uniform decl.varying).withVarying
        bs₀).rename (Ren.liftN ps₀.length β)).nest (fun _ => none)
          (Nesting.liftN ps₀.length @Λ)) = Nest.ofArgs νs
      rw [InstanceArgs.withVarying_rename, ← InstanceArgs.uniform_rename]
      refine congrArg Nest.ofArgs (InstanceArgs.nest_eq_of_toSubst _ _ νs hlen fun e y => ?_)
      rcases Nat.lt_or_ge y.level decl.uniformScope.length with hy | hy
      · rw [InstanceArgs.toSubst_uniform_withVarying _ _ y hy]
        rw [(InstanceArgs.rename_rename_of (α₁ := Ren.liftN ps₀.length β)
            (α₂ := Ren.weakenN ps₀.length) (fun x => Ren.liftN_weakenN ps₀.length β x) as₀).trans
          (InstanceArgs.rename_rename_of (α₁ := Ren.weakenN ps₀.length) (α₂ := β) (fun _ => rfl)
            as₀).symm]
        exact (InstanceArgs.nest_toSubst_rename _ (Ren.weakenN ps₀.length)
          (fun _ x => Nesting.liftN_weakenN _ _ x) _ y).trans (hA e y)
      · rw [hvar e y hy]
        exact InstanceArgs.nest_toSubst_withVarying _ _ _
          (fun _ y' hy' => absurd (Var.level_lt y') (Nat.not_lt.2 hy')) hbs e y hy
    | there h' =>
      exact WfDestructors.nest_recursive hu hlen hvar hds _ _ (fun x => (β x).succ) rfl
        (Nesting.lift @Λ) (fun e x hx => by
          cases x with
          | zero => exact absurd rfl hx
          | succ x => exact (hpos e x hx).cons_inv.2.2)
        (fun e y => (InstanceArgs.nest_toSubst_rename_succ _ β as₀ y).trans (hA e y)) h' hB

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
        obtain ⟨ws, hws⟩ := WfFields.exists_resumed (hΘF hI.inst hadm T' hT'm con hcon) hIF hu νs
          hlen hvar hI.levelSubst (fun x => x) (Nesting.ofArgs νs)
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
  have hTmark : ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
      T.positive y.level = true := fun y hy => by
    rcases hmark _ y hy with ⟨decl', T', hT', hp', -⟩ | ⟨decl', T', hT', -⟩
    · obtain ⟨rfl, hTT⟩ := hd.hasCodataType_unique hT hT'
      cases hTT
      exact hp'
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
    have hu : ∀ D ∈ decl.names, ∀ j < decl.uniformScope.length + decl.varying,
        Signature.PositiveIn sigF decl D j → j < decl.uniformScope.length :=
      fun D hD j hj hm => by
      rcases hm with (⟨T', hT', -, -⟩ | ⟨T', hT', -, hp'⟩) | ⟨decl', T', hT', -⟩
      · simp [TypeDeclaration.dataTypes, hb] at hT'
      · have h := huF T' hT' j (by rw [Scope.length_extend]; exact hj) hp'
        rw [Scope.length_extend] at h
        exact Nat.lt_of_add_lt_add_right h
      · exact absurd (hT'.2.2 ▸ TypeDeclaration.codata_name_mem_names hT'.2.1)
          (freshF _ hT'.1 D hD)
    have hU : ∀ {e : Scope.Entry} (y : Var decl.scope e), (Nesting.ofArgs νs y).isPlain = false →
        y.level < decl.uniformScope.length := fun y hy => by
      have h := huF T hT.2.1 y.level (Var.level_lt y) (hTmark y hy)
      rw [Scope.length_extend] at h
      exact Nat.lt_of_add_lt_add_right h
    have hsrc : ∀ {e : Scope.Entry} (x : Var decl.scope e),
        Nesting.ofArgs (Nest.sources νs) x ≠ .plain → (Nesting.ofArgs νs x).isPlain = false :=
      fun x hx => Nest.isPlain_eq_false (Nesting.source_ofArgs_ne_plain.1 hx)
    have hsame : ∀ c : decl.CodataCase hI.inst, decl.Reaches hI.inst E c.T'.name → c.T' = T :=
      fun c hR => List.eq_of_nodup_map (TypeDeclaration.codataTypes_nodup (hd.nodup hT.1))
        (List.mem_of_getElem?
          (TypeDeclaration.codataTypes_getElem?_of_codataCases (List.mem_of_getElem? c.hi)))
        hT.2.1 ((hdir.reaches_iff.1 hR).trans hT.2.2.symm)
    have hnest : ∀ c : decl.CodataCase hI.inst, c.T' = T →
        c.B.blockNest decl.names = .direct E → c.B.nest (fun _ => none)
          (Nesting.liftN c.ps₁.length (c.hd.nesting (Nesting.ofArgs (Nest.sources νs)))) =
            .inst (Nest.sources νs) := by
      rintro ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hi, hd₀⟩ hT' hB
      obtain rfl : T = T' := hT'.symm
      refine (WfDestructors.nest_recursive hu ((Nest.length_sources νs).trans hlen)
        (fun e y hy => ?_) (hds hI.inst hadm T hT.2.1) _ _ (fun x => x)
        (Destructors.rename_id_of (fun _ => rfl) _).symm (Nesting.ofArgs (Nest.sources νs))
        (fun e x hx => hpF hI.inst hadm T hT.2.1 x (hTmark x (hsrc x hx)))
        (fun e y => ?_) hd₀ hB).trans ?_
      · cases h : (Nesting.ofArgs νs y).isPlain with
        | true => rw [Nesting.source_ofArgs, Nest.isPlain_iff.1 h, Nest.source]
        | false => exact absurd (hU y h) (Nat.not_lt.2 hy)
      · rw [InstanceArgs.identity_rename_toSubst]
        exact Nesting.liftN_weakenN _ _ y
      · unfold Nest.ofArgs
        split
        · next h =>
          exact absurd (Nest.isPlain_iff.1 (Nesting.isPlain_ofArgs_of_all h y₀))
            (Nesting.source_ofArgs_ne_plain.2 fun h => by simp [h, Nest.isPlain] at hy₀)
        · rfl
    have hind : (T.body hI.inst).Independent (Nesting.ofArgs (Nest.sources νs)) :=
      WfDestructors.independent (hds hI.inst hadm T hT.2.1) _ _ (fun x => x)
        (Destructors.rename_id_of (fun _ => rfl) _).symm _ fun e x hx => by
          cases h : (Nesting.ofArgs νs x).isPlain with
          | true => rw [Nesting.source_ofArgs, Nest.isPlain_iff.1 h, Nest.source, Nest.isPlain]
          | false => simp [Nesting.ofPositive, hTmark x h, Nest.isPlain] at hx
    intro Γ' θ Ss gs t
    rw [Term.subst]
    have has' := InstanceArgs.Resumable.subst θ has
    have inner : ∀ c : decl.CodataCase hI.inst, c.T' = T →
        ∃ g, Term.Resumed sig names r qs ls ps κ (hI.mapOwnership c)
          (((Ss.rename (Ren.weakenN _)).rename (Ren.weakenN 1)).rename (Ren.weakenN _))
          (((gs.rename (Ren.weakenN _)).rename (Ren.weakenN 1)).rename (Ren.weakenN _))
          (hI.mapNest c νs) (hI.mapResult c (as.subst θ))
          (hI.mapObservation c
            (InstanceArgs.positionsIn names κ r Ss (Nest.sources νs) (as.subst θ))) g := by
      intro c hT'
      rcases (hdir c.T' (hT' ▸ hT.2.1) (hT' ▸ hT.2.2) hI.inst).pos c.hd with hB | hB
      · rw [hI.mapNest_of_plain c hB]
        obtain ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hi, hd₀⟩ := c
        obtain rfl : T = T' := hT'.symm
        refine Term.Resumable.exists ((Term.resumable_of hIF hI.levelSubst _
          (((hds hI.inst hadm T hT.2.1).instanced.pos hd₀).1 hB) _ _ (fun e z hz => ?_)
            (fun e z hz => ?_)).regrade _) _ _ _
        · exact Term.Positive.hasMapAt (Λ := Nesting.plain) (fun _ _ => rfl)
            ((hd₀.positive (fun e x hx => hpF hI.inst hadm T hT.2.1 x
              (hTmark x (Nest.isPlain_eq_false hx))) e z hz).mono
              fun _ _ => Signature.PositiveIn.mapsIn
                (hsig.of_suffix ((List.suffix_cons _ _).trans hsuf)).distinct) hB
        · obtain ⟨x', rfl, hx'⟩ := Nesting.exists_of_liftN _ z hz
          obtain ⟨x, hnx, hox⟩ := hd₀.obsSubst_of_nesting _ _
            (hI.mapArgs (as.subst θ)).toSubst x' hx'
          have hx : Nesting.ofArgs νs x ≠ .plain := hnx ▸ hx'
          rw [Nesting.liftN_weakenN, Subst.liftN_weakenN, Destructors.Pos.obsSubstOf, hox, hnx,
            Term.rename_eq_subst, TypeDeclaration.AsMany.mapArgs, InstanceArgs.boundVarying,
            ← InstanceArgs.uniform_rename, ← InstanceArgs.toSubst_rename,
            InstanceArgs.toSubst_uniform_withVarying _ _ x (hU x (Nest.isPlain_eq_false hx)),
            ← InstanceArgs.toSubst_rename, Term.rename_eq_subst, Term.rename_eq_subst]
          exact ((Term.Resumable.subst (InstanceArgs.Resumable.toSubst has' x) _).subst _).subst _
      · have hin := hI.mapResult_instancesAt c (InstanceArgs.Resumable.instancesAt has')
          fun _ x hx => hU x (hsrc x hx)
        rw [hI.mapNest_of_direct c hB]
        rw [hnest c hT' hB] at hin
        have hT₁ : c.T' ∈ decl.codataTypes := hT' ▸ hT.2.1
        obtain ⟨i, j, T', d, p, q, ς, ps₁, Ξ, Θ, B, ψ, hi, hd₀⟩ := c
        obtain ⟨_, _, _, _, rfl, hI₁⟩ := ((hds hI.inst hadm T' hT₁).instanced.pos hd₀).2 E hB
        rw [TypeDeclaration.AsMany.mapResult, Term.substLevels, Term.subst] at hin ⊢
        exact ⟨_, .next (hI₁.substLevels _) hin⟩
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
        have hT' := List.mem_of_getElem?
          (TypeDeclaration.codataTypes_getElem?_of_codataCases (List.mem_of_getElem? c.hi))
        suffices ∃ g, Branch c g from
          let ⟨g, hg⟩ := this
          ⟨⟨_, _, _, g⟩, fun c' hc' => by
            cases TypeDeclaration.CodataCase.ext_index
              (hd.destructors_nodup ⟨hT.1, hT', rfl⟩) hc'
            exact ⟨g, rfl, hg⟩⟩
        by_cases hn : c.T'.name = E
        · have hTT := (hdir.reaches_iff (I := hI.inst)).2 hn
          obtain ⟨g, hg⟩ := inner c (hsame c hTT)
          exact ⟨g, fun h => absurd hTT h, fun _ => hg⟩
        · have hTT := fun h => hn ((hdir.reaches_iff (I := hI.inst)).1 h)
          exact ⟨_, fun _ => rfl, fun h => absurd h hTT⟩)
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
    exact ⟨_, .codata ⟨hs _ hT.1, hT.2⟩ hI (InstanceArgs.Resumable.instancesAt has') hdir
      (fun e x hx => ⟨hU x (hsrc x hx),
        (hpF hI.inst hadm T hT.2.1 x (hTmark x (hsrc x hx))).mono fun _ _ _ => trivial⟩)
      hind (fun c hR => hnest c (hsame c hR)) hgl
      (fun c => let ⟨g, hg, _⟩ := hb c; ⟨g, hg⟩) (fun c g hT hg => (hb' c g hg).1 hT)
      (fun c g hT hg => (hb' c g hg).2 hT)⟩
termination_by sig'.length
decreasing_by
  -- The order of `Nat` by `≤` gives the decrease; `omega` would bring `Classical.choice`.
  all_goals exact List.IsSuffix.length_le hsuf

end Sic.Core
