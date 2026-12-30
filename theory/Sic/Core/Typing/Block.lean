module

public import Sic.Core.Substitution.Nesting
public import Sic.Core.Typing
import Sic.Core.Positivity.Nesting
import Sic.Core.Positivity.Substitution
import Sic.Core.Resumption.Positivity
import Sic.Core.Syntax.Signature
import Sic.Core.Typing.Induction

/-!
# Results of the Destructors of a Block

This module describes the results of the destructors of a codata type of a block, which a
well-formed signature checks before the block: the instances that their nestings read are those of
declared types that the signature has before the block, `Term.Instanced`, and those of the types of
the block at its uniform parameters, `Term.InBlock`.

A property of the nesting of such a result thus follows from the same property of the instances of
the signature before the block, and of the instances of the block, by recursion on the result.
Such a result is also strictly positive in the types of the block, which the strict positivity of
the lifting of the type reads.

ADE have no declared types.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-! ## Instances of the Declared Types

The instances at the positions that the nesting of a type reads, through the arguments of the
instances, are instances of declared types of the signature at admissible instances, as in a typed
type. -/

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

/-- A typed type satisfies `Term.Instanced`. -/
theorem HasType.instanced {sig : Signature} {Γ : Scope} {ctx : Context k Γ} {A T : Term k Γ}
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

/-- The marks of the types of a block give no position to the names of a signature that declares
none of them. -/
theorem Nest.marks_of_fresh {α : Type} {sig : Signature} {names : List Name} {f : Name → α}
    (fresh : ∀ e ∈ sig, ∀ D ∈ names, D ∉ e.names) (e : Entry) (he : e ∈ sig) (D : Name)
    (hD : D ∈ e.names) : Nest.marks names f D = none :=
  ite_eq_right fun h => fresh e he D h hD

mutual

/-- A type whose instances are those of a signature none of whose entries declares a name that
`mark` marks has the same nesting without the marks. -/
theorem Term.Instanced.nest_of_fresh {α : Type} {sig : Signature} (mark : Name → Option α)
    (hmark : ∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) :
    {Γ : Scope} → {ν : Nesting α Γ} → {A : Term k Γ} → A.Instanced sig →
      A.nest mark @ν = A.nest (fun _ => none) @ν
  | _, _, .inst D _ _ _ as, hA => by
    simp only [Term.Instanced] at hA
    obtain ⟨⟨decl, hΔ, _, hD, -⟩, has⟩ := hA
    rw [Term.nest, Term.nest, hmark _ hD.1 D hD.mem_names]
    exact congrArg Nest.ofArgs (InstanceArgs.Instanced.nest_of_fresh mark hmark has)
  | _, _, .var .., _ | _, _, .sort _, _ | _, _, .const .., _ | _, _, .ctor .., _
  | _, _, .recursor .., _ | _, _, .obs .., _ | _, _, .corec .., _ | _, _, .equality .., _
  | _, _, .refl .., _ | _, _, .transp .., _ | _, _, .propExt .., _ | _, _, .proj .., _
  | _, _, .coind .., _ => rfl

theorem InstanceArgs.Instanced.nest_of_fresh {α : Type} {sig : Signature} (mark : Name → Option α)
    (hmark : ∀ e ∈ sig, ∀ D ∈ e.names, mark D = none) :
    {Γ Δ : Scope} → {ν : Nesting α Γ} → {as : InstanceArgs k Γ Δ} → as.Instanced sig →
      as.nest mark @ν = as.nest (fun _ => none) @ν
  | _, _, _, .nil, _ => rfl
  | _, _, _, .snoc _ _, h => by
    simp only [InstanceArgs.Instanced] at h
    rw [InstanceArgs.nest, InstanceArgs.nest, Term.Instanced.nest_of_fresh mark hmark h.1,
      InstanceArgs.Instanced.nest_of_fresh mark hmark h.2]

end

/-! ## Instances of the Block

The result of a destructor of a type of a block holds, besides the instances of the declared types
of the signature before the block, instances of the types of the block at the uniform parameters of
the type, below declared types that some marks hold at the parameter.
In the result of a destructor, these types have a map at it; in the type of a field, they declare
it, and may have no map. -/

mutual

/-- Each instance of the type `A` that its nesting reads is an instance of a type of the block, at
the uniform arguments of `ā` and at any arguments of the parameters that vary, or an instance of a
declared type of the signature, at an admissible instance, which `marks` holds at each of its
parameters whose argument holds a type of the block. -/
def Term.InBlock (sig : Signature) (decl : TypeDeclaration) (marks : Name → Nat → Prop) :
    {Γ : Scope} → InstanceArgs k Γ decl.scope → Term k Γ → Prop
  | Γ, as, .inst (Δ := Δ) D qs ls ps as' =>
    (D ∈ decl.names ∧ decl.AsMany qs ls ps ∧ ∃ bs : Args k Γ decl.varyingParams,
      (⟨Δ, as'⟩ : (Δ : Scope) × InstanceArgs k Γ Δ) =
        ⟨decl.scope, (as.uniform decl.varying).withVarying bs⟩) ∨
    (D ∉ decl.names ∧ (∃ (decl' : TypeDeclaration) (_ : Δ = decl'.scope)
        (hI : decl'.AsMany qs ls ps), sig.HasDeclaredType D decl' ∧ decl'.constraint hI.inst) ∧
      InstanceArgs.InBlock sig decl marks D as' as)
  | _, _, _ => True

/-- Each of the arguments `ā'` of an instance of the declared type `E` satisfies `Term.InBlock`,
and `marks` holds `E` at the parameter of each one that holds a type of the block. -/
def InstanceArgs.InBlock (sig : Signature) (decl : TypeDeclaration) (marks : Name → Nat → Prop)
    (E : Name) : {Γ Δ : Scope} → InstanceArgs k Γ Δ → InstanceArgs k Γ decl.scope → Prop
  | _, _, .nil, _ => True
  | _, _, .snoc (Δ := Δ) (e := e) as' B, as =>
    (B.blockNest decl.names ≠ .plain → marks E Δ.length) ∧
      Term.InBlock sig decl marks (as.rename (Ren.weakenN e.params.length)) B ∧
      InstanceArgs.InBlock sig decl marks E as' as

end

/-- The result of each destructor of `d̄` satisfies `Term.InBlock`. -/
def Destructors.InBlock (sig : Signature) (decl : TypeDeclaration) (marks : Name → Nat → Prop) :
    {Γ : Scope} → {ns : List Name} → InstanceArgs k Γ decl.scope → Destructors k Γ ns → Prop
  | _, _, _, .nil => True
  | _, _, as, .cons (ps := ps) _ _ _ _ _ B _ _ ds =>
    Term.InBlock sig decl marks (as.rename (Ren.weakenN ps.length)) B ∧
      Destructors.InBlock sig decl marks (as.rename Ren.weaken) ds

variable {sig : Signature} {decl : TypeDeclaration} {marks : Name → Nat → Prop}

theorem InstanceArgs.rename_lift_weaken {Γ Γ' Δ : Scope} {e₀ : Scope.Entry} (α : Ren Γ' Γ)
    (as : InstanceArgs k Γ Δ) :
    (as.rename (Ren.weaken (e := e₀))).rename (Ren.lift α) = (as.rename α).rename Ren.weaken :=
  (InstanceArgs.rename_rename_of (α₁ := Ren.lift α) (α₂ := Ren.weaken (e := e₀))
    (α₃ := fun x => (α x).succ) (fun _ => rfl) as).trans
    (InstanceArgs.rename_rename_of (α₁ := Ren.weaken (e := e₀)) (fun _ => rfl) as).symm

/-- A property of arguments and of the nestings of the variables of their scope that a new variable
keeps holds under new variables. -/
theorem InstanceArgs.liftN_of {α : Type} {Δ : Scope}
    {R : {Γ : Scope} → InstanceArgs k Γ Δ → Nesting α Γ → Prop}
    (hR : ∀ {Γ : Scope} {e₀ : Scope.Entry} {as : InstanceArgs k Γ Δ} {Λ : Nesting α Γ}, R as @Λ →
      R (as.rename (Ren.weaken (e := e₀))) (Nesting.lift @Λ)) :
    (n : Nat) → {Γ : Scope} → {as : InstanceArgs k Γ Δ} → {Λ : Nesting α Γ} → R as @Λ →
      R (as.rename (Ren.weakenN n)) (Nesting.liftN n @Λ)
  | 0, _, as, _, h => by
    rw [show as.rename (Ren.weakenN 0) = as from InstanceArgs.rename_id_of (fun _ => rfl) as]
    exact h
  | n + 1, Γ, as, _, h => by
    have h' := InstanceArgs.liftN_of hR n (Γ := .var :: Γ) (hR h)
    rwa [InstanceArgs.rename_rename_of (α₁ := Ren.weakenN (Γ := .var :: Γ) n) (α₂ := Ren.weaken)
      (α₃ := Ren.weakenN (n + 1)) (fun _ => rfl)] at h'

mutual

theorem Term.InBlock.rename {Γ Γ' : Scope} (α : Ren Γ' Γ) {as : InstanceArgs k Γ decl.scope} :
    {A : Term k Γ} → A.InBlock sig decl marks as → (A.rename α).InBlock sig decl marks (as.rename α)
  | .inst _ _ _ _ _, h => by
    simp only [Term.rename, Term.InBlock] at h ⊢
    refine h.imp (fun ⟨hD, hI, bs, h⟩ => ⟨hD, hI, bs.rename α, ?_⟩)
      fun ⟨hD, hE, h⟩ => ⟨hD, hE, InstanceArgs.InBlock.rename α h⟩
    cases h
    rw [InstanceArgs.withVarying_rename, InstanceArgs.uniform_rename]
  | .var .., _ | .sort _, _ | .const .., _ | .ctor .., _ | .recursor .., _ | .obs .., _
  | .corec .., _ | .equality .., _ | .refl .., _ | .transp .., _ | .propExt .., _ | .proj .., _
  | .coind .., _ => trivial

theorem InstanceArgs.InBlock.rename {E : Name} {Γ Γ' : Scope} (α : Ren Γ' Γ)
    {as : InstanceArgs k Γ decl.scope} :
    {Δ : Scope} → {as' : InstanceArgs k Γ Δ} → as'.InBlock sig decl marks E as →
      (as'.rename α).InBlock sig decl marks E (as.rename α)
  | _, .nil, _ => trivial
  | _, .snoc _ _, h => by
    simp only [InstanceArgs.rename, InstanceArgs.InBlock, Term.blockNest_rename] at h ⊢
    refine ⟨h.1, ?_, InstanceArgs.InBlock.rename α h.2.2⟩
    rw [← InstanceArgs.rename_liftN_weakenN]
    exact Term.InBlock.rename (Ren.liftN _ α) h.2.1

end

theorem Destructors.InBlock.rename {Γ Γ' : Scope} (α : Ren Γ' Γ) :
    {ns : List Name} → {as : InstanceArgs k Γ decl.scope} → {ds : Destructors k Γ ns} →
      ds.InBlock sig decl marks as → (ds.rename α).InBlock sig decl marks (as.rename α)
  | _, _, .nil, _ => trivial
  | _, as, .cons .., h => by
    simp only [Destructors.rename, Destructors.InBlock] at h ⊢
    refine ⟨?_, ?_⟩
    · rw [← InstanceArgs.rename_liftN_weakenN]
      exact Term.InBlock.rename _ h.1
    · rw [← InstanceArgs.rename_lift_weaken]
      exact Destructors.InBlock.rename (Ren.lift α) h.2

/-! ## Substitution of the Types of the Block

The result of a nested destructor is a type over type variables for the types of the block, whose
instances are those of the signature before the block, at the abstractions of the types of the
block. -/

/-- The substitution `θ` gives each variable of its scope a variable of the other scope at
arguments, where `Λ` has no position, or an instance of a type `D` of the block at the uniform
arguments of `ā`, where `Λ` holds `D`. -/
def Subst.InBlock (decl : TypeDeclaration) {Γ Δ : Scope} (as : InstanceArgs k Γ decl.scope)
    (θ : Subst k Γ Δ) (Λ : Nesting Name Δ) : Prop :=
  ∀ {e : Scope.Entry} (x : Var Δ e),
    (∃ (D : Name) (qs : List Quality) (ls : List (Level k)) (ps : List Grade)
      (bs : Args k (Γ.extend e.params.length) decl.varyingParams), D ∈ decl.names ∧
      decl.AsMany qs ls ps ∧ Λ x = .direct D ∧ θ x = .inst D qs ls ps
        (((as.rename (Ren.weakenN e.params.length)).uniform decl.varying).withVarying bs)) ∨
      ∃ (y : Var Γ e) (us : Args k (Γ.extend e.params.length) e.params),
        θ x = .var (y.weakenN e.params.length) us ∧ Λ x = .plain

theorem Subst.InBlock.lift {Γ Δ : Scope} {as : InstanceArgs k Γ decl.scope} {θ : Subst k Γ Δ}
    {Λ : Nesting Name Δ} (h : Subst.InBlock decl as θ Λ) {e₀ : Scope.Entry} :
    Subst.InBlock decl (as.rename Ren.weaken) (Subst.lift (e := e₀) θ) (Nesting.lift @Λ) := by
  intro e x
  cases x with
  | zero => exact .inr ⟨.zero, Args.bound _, rfl, rfl⟩
  | succ x =>
    have e' : Subst.lift (e := e₀) θ (.succ x) = (θ x).rename (Ren.liftN _ Ren.weaken) := rfl
    rcases h x with ⟨D, qs, ls, ps, bs, hD, hI, hΛ, hθ⟩ | ⟨y, us, hθ, hΛ⟩
    · rw [show θ x = _ from hθ, Term.rename, InstanceArgs.withVarying_rename,
        ← InstanceArgs.uniform_rename, InstanceArgs.rename_liftN_weakenN] at e'
      exact .inl ⟨D, _, _, _, _, hD, hI, hΛ, e'⟩
    · rw [show θ x = _ from hθ, Term.rename, Ren.liftN_weakenN] at e'
      exact .inr ⟨.succ y, _, e', hΛ⟩

theorem Subst.InBlock.liftN : (n : Nat) → {Γ Δ : Scope} → {as : InstanceArgs k Γ decl.scope} →
    {θ : Subst k Γ Δ} → {Λ : Nesting Name Δ} → Subst.InBlock decl as θ Λ →
      Subst.InBlock decl (as.rename (Ren.weakenN n)) (Subst.liftN n θ) (Nesting.liftN n @Λ)
  | 0, _, _, as, _, _, h => by
    rw [show as.rename (Ren.weakenN 0) = as from InstanceArgs.rename_id_of (fun _ => rfl) as]
    exact h
  | n + 1, Γ, Δ, as, _, _, h => by
    intro x
    have h' := Subst.InBlock.liftN n (Γ := .var :: Γ) (Δ := .var :: Δ) h.lift x
    rwa [InstanceArgs.rename_rename_of (α₁ := Ren.weakenN (Γ := .var :: Γ) n) (α₂ := Ren.weaken)
      (α₃ := Ren.weakenN (n + 1)) (fun _ => rfl)] at h'

theorem Subst.InBlock.nestsMarked {Γ Δ : Scope} {as : InstanceArgs k Γ decl.scope}
    {θ : Subst k Γ Δ} {Λ : Nesting Name Δ} (h : Subst.InBlock decl as θ Λ) :
    Subst.NestsMarked (Nest.marks decl.names id) θ @Λ Nesting.plain := by
  intro e x
  rcases h x with ⟨D, qs, ls, ps, bs, hD, hI, hΛ, hθ⟩ | ⟨y, us, hθ, hΛ⟩
  · exact .inl ⟨_, D, _, _, _, _, D, hθ, by simp only [Nest.marks, hD, ↓reduceIte, id], hΛ⟩
  · exact .inr ⟨y, us, hθ, hΛ.symm⟩

mutual

/-- A type of a signature that declares no name of the block, at the abstractions of the types of
the block for variables in which it is strictly positive at the marks, has only the instances of
`Term.InBlock`. -/
theorem Term.Instanced.subst_inBlock (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) :
    {Γ Δ : Scope} → {as : InstanceArgs k Γ decl.scope} → {θ : Subst k Γ Δ} →
      {Λ : Nesting Name Δ} → Subst.InBlock decl as θ Λ → {A : Term k Δ} → A.Instanced sig →
      (∀ (e : Scope.Entry) (x : Var Δ e), Λ x ≠ .plain → Term.Positive marks x A) →
      (A.subst θ).InBlock sig decl marks as
  | _, _, as, θ, _, h, .var x ts, _, _ => by
    rw [Term.subst, Term.instantiate_eq_subst₀]
    rcases h x with ⟨D, qs, ls, ps, bs, hD, hI, -, hθ⟩ | ⟨y, us, hθ, -⟩
    · rw [show θ x = _ from hθ, Term.subst₀]
      refine .inl ⟨hD, hI, bs.subst₀ (Args.toSubst₀ (ts.subst θ)), ?_⟩
      rw [InstanceArgs.withVarying_subst₀, ← InstanceArgs.uniform_subst₀,
        InstanceArgs.rename_weakenN_instantiate]
    · rw [show θ x = _ from hθ, Term.subst₀_var, Args.toSubst₀_weakenN]
      trivial
  | _, _, _, _, _, h, .inst D _ _ _ as', hA, hpos => by
    simp only [Term.Instanced] at hA
    obtain ⟨_, _, _, hD', -⟩ := hA.1
    rw [Term.subst]
    exact .inr ⟨fun hD => fresh _ hD'.1 D hD hD'.mem_names, hA.1,
      InstanceArgs.Instanced.subst_inBlock fresh h hA.2 fun e x hx => (hpos e x hx).inst_args⟩
  | _, _, _, _, _, _, .sort _, _, _ | _, _, _, _, _, _, .const .., _, _
  | _, _, _, _, _, _, .ctor .., _, _ | _, _, _, _, _, _, .recursor .., _, _
  | _, _, _, _, _, _, .obs .., _, _ | _, _, _, _, _, _, .corec .., _, _
  | _, _, _, _, _, _, .equality .., _, _ | _, _, _, _, _, _, .refl .., _, _
  | _, _, _, _, _, _, .transp .., _, _ | _, _, _, _, _, _, .propExt .., _, _
  | _, _, _, _, _, _, .proj .., _, _
  | _, _, _, _, _, _, .coind .., _, _ => by
    rw [Term.subst]
    trivial

theorem InstanceArgs.Instanced.subst_inBlock
    (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) {E : Name} :
    {Γ Δ Ξ : Scope} → {as : InstanceArgs k Γ decl.scope} → {θ : Subst k Γ Δ} →
      {Λ : Nesting Name Δ} → Subst.InBlock decl as θ Λ → {as' : InstanceArgs k Δ Ξ} →
      as'.Instanced sig → (∀ (e : Scope.Entry) (x : Var Δ e), Λ x ≠ .plain →
        InstanceArgs.Positive marks (marks E) x as') →
      (as'.subst θ).InBlock sig decl marks E as
  | _, _, _, _, _, _, _, .nil, _, _ => trivial
  | _, _, _, _, _, _, h, .snoc as' B, hA, hpos => by
    simp only [InstanceArgs.Instanced] at hA
    rw [InstanceArgs.subst]
    refine ⟨fun hB => ?_, Term.Instanced.subst_inBlock fresh (h.liftN _) hA.1 fun e z hz => ?_,
      InstanceArgs.Instanced.subst_inBlock fresh h hA.2 fun e x hx => (hpos e x hx).snoc_inv.1⟩
    · rw [Term.blockNest, Term.nest_subst_marked (Subst.InBlock.nestsMarked (h.liftN _)),
        hA.1.nest_of_fresh _ (Nest.marks_of_fresh fresh)] at hB
      obtain ⟨e, z, hz, hB⟩ := Term.exists_of_nest B hB
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      cases hpos e x hx with
      | positive hm _ _ => exact hm
      | absent _ hB' => exact absurd hB' hB
    · obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      exact (hpos e x hx).snoc_inv.2

end

/-- A type of a signature that declares no name of the block holds no instance of the block. -/
theorem Term.Instanced.inBlock (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) {Γ : Scope}
    (as : InstanceArgs k Γ decl.scope) {A : Term k Γ} (hA : A.Instanced sig) :
    A.InBlock sig decl marks as := by
  rw [← Term.subst_id_of (θ := fun x => Var.eta x) (fun _ => rfl) A]
  exact Term.Instanced.subst_inBlock fresh (Λ := Nesting.plain)
    (fun x => .inr ⟨x, _, rfl, rfl⟩) hA fun _ _ h => absurd rfl h

/-- The abstractions of the types of the block give the type variables of the block instances of the
block, and each other variable itself. -/
theorem TypeDeclaration.blockFamilies_inBlock (decl : TypeDeclaration)
    (ι : Instance decl.sorts decl.grades) {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope) :
    ∃ Λ : Nesting Name (Γ.extendBy (.family decl.varyingParams) decl.names.length),
      Subst.InBlock decl as (decl.blockFamilies ι as) Λ ∧
      (∀ {e : Scope.Entry} (y : Var Γ e), Λ (Ren.weakenBy _ decl.names.length y) = .plain) ∧
      ∀ {e : Scope.Entry}
        (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
        Λ (Ren.liftBy _ _ Ren.empty z) ≠ .plain := by
  let Λ : Nesting Name (Γ.extendBy (.family decl.varyingParams) decl.names.length) :=
    fun x => (decl.blockFamilies ι as x).nest (Nest.marks decl.names id) Nesting.plain
  have context_plain : ∀ {e : Scope.Entry} (y : Var Γ e),
      Λ (Ren.weakenBy _ decl.names.length y) = .plain := fun y => by
    show (decl.blockFamilies ι as _).nest _ Nesting.plain = _
    rw [TypeDeclaration.blockFamilies, Subst.snocNames_weakenBy]
    rfl
  have block_direct : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      ∃ (D : Name) (qs : List Quality) (ls : List (Level decl.levels)) (ps : List Grade)
        (bs : Args decl.levels (Γ.extend e.params.length) decl.varyingParams), D ∈ decl.names ∧
        decl.AsMany qs ls ps ∧ Λ (Ren.liftBy _ _ Ren.empty z) = .direct D ∧
        decl.blockFamilies ι as (Ren.liftBy _ _ Ren.empty z) = .inst D qs ls ps
          (((as.rename (Ren.weakenN e.params.length)).uniform decl.varying).withVarying bs) :=
    fun z => by
      obtain rfl := Var.extendBy_entry _ z
      obtain ⟨D, hD, h⟩ := Subst.snocNames_liftBy decl.names z
      refine ⟨D, List.ofFn ι.sorts, List.ofFn Level.var, List.ofFn ι.grades, Args.bound _, hD,
        ⟨⟨List.length_ofFn, List.length_ofFn⟩, List.length_ofFn⟩, ?_, ?_⟩
      · show (decl.blockFamilies ι as _).nest _ Nesting.plain = _
        rw [TypeDeclaration.blockFamilies, h, TypeDeclaration.blockInstance, Term.nest]
        simp only [Nest.marks, hD, ↓reduceIte, id]
      · rw [InstanceArgs.uniform_rename]
        exact h _ _
  refine ⟨Λ, fun x => ?_, context_plain, fun z hz => ?_⟩
  · rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact .inr ⟨y, Args.bound _, Subst.snocNames_weakenBy (fun x => Var.eta x) _ decl.names y,
        context_plain y⟩
    · exact .inl (block_direct z)
  · obtain ⟨_, _, _, _, _, _, _, h, _⟩ := block_direct z
    exact nomatch h.symm.trans hz

mutual

/-- A type over the type variables of a block, strictly positive in a variable that stands for a
type of the block, is so at the marks at which it is strictly positive in the types of the block at
their abstractions. -/
theorem Term.Instanced.positive_of_blockPositive
    (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) {marks marks' : Name → Nat → Prop} :
    {Γ Δ : Scope} → {as : InstanceArgs k Γ decl.scope} → {θ : Subst k Γ Δ} →
      {Λ : Nesting Name Δ} → Subst.InBlock decl as θ Λ → {A : Term k Δ} → A.Instanced sig →
      (A.subst θ).BlockPositive marks' decl.names → {e : Scope.Entry} → {x : Var Δ e} →
      Λ x ≠ .plain → Term.Positive marks x A → Term.Positive marks' x A
  | _, _, _, _, _, _, _, _, _, _, _, _, .absent h => .absent h
  | _, _, _, _, _, _, _, _, _, _, _, _, .var h => .var h
  | _, _, _, _, _, hθ, .inst D _ _ _ _, hA, hB, _, _, hx, .inst h => by
    simp only [Term.Instanced] at hA
    obtain ⟨_, _, _, hD, -⟩ := hA.1
    rw [Term.subst] at hB
    exact .inst (InstanceArgs.Instanced.positive_of_blockPositive fresh hθ hA.2
      (hB.inst_args fun h => fresh _ hD.1 D h hD.mem_names) hx h)

theorem InstanceArgs.Instanced.positive_of_blockPositive
    (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) {marks marks' : Name → Nat → Prop}
    {head head' : Nat → Prop} :
    {Γ Δ Ξ : Scope} → {as : InstanceArgs k Γ decl.scope} → {θ : Subst k Γ Δ} →
      {Λ : Nesting Name Δ} → Subst.InBlock decl as θ Λ → {as' : InstanceArgs k Δ Ξ} →
      as'.Instanced sig → (as'.subst θ).BlockPositive marks' decl.names head' →
      {e : Scope.Entry} → {x : Var Δ e} → Λ x ≠ .plain → InstanceArgs.Positive marks head x as' →
      InstanceArgs.Positive marks' head' x as'
  | _, _, _, _, _, _, _, .nil, _, _, _, _, _, _ => .nil
  | _, _, _, _, θ, _, hθ, .snoc (e := e') _ B, hA, hB, _, x, hx, h => by
    simp only [InstanceArgs.Instanced] at hA
    rw [InstanceArgs.subst] at hB
    obtain ⟨hm, hB, has⟩ := hB.snoc_inv
    have hx' := fun h => hx ((Nesting.liftN_weakenN e'.params.length _ x).symm.trans h)
    cases h with
    | absent has' hB' =>
      exact .absent (InstanceArgs.Instanced.positive_of_blockPositive fresh hθ hA.2 has hx has') hB'
    | positive _ has' hB' =>
      have has' := InstanceArgs.Instanced.positive_of_blockPositive fresh hθ hA.2 has hx has'
      by_cases hpl : (B.subst (Subst.liftN _ @θ)).blockNest decl.names = .plain
      · refine .absent has' (hB'.avoids (mark := Nest.marks decl.names id) hx' ?_)
        rwa [Term.blockNest, Term.nest_subst_marked (Subst.InBlock.nestsMarked (hθ.liftN _))] at hpl
      · exact .positive (hm hpl) has'
          (Term.Instanced.positive_of_blockPositive fresh (hθ.liftN _) hA.1 hB hx' hB')

end

/-- The type `A₀` over the type variables of the block, at the abstractions of the types of the
block, has only the instances of `Term.InBlock`. -/
theorem Term.Instanced.blockFamilies_inBlock
    (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names) (ι : Instance decl.sorts decl.grades)
    {Γ : Scope} (as : InstanceArgs decl.levels Γ decl.scope)
    {A₀ : Term decl.levels (Γ.extendBy (.family decl.varyingParams) decl.names.length)}
    (hA₀ : A₀.Instanced sig)
    (hpos : ∀ {e : Scope.Entry}
      (z : Var (Scope.extendBy [] (.family decl.varyingParams) decl.names.length) e),
      Term.Positive (fun D i => decl.Positive D i ∨ marks D i) (Ren.liftBy _ _ Ren.empty z) A₀) :
    (A₀.subst (decl.blockFamilies ι as)).InBlock sig decl marks as := by
  obtain ⟨Λ, hθ, context_plain, -⟩ := decl.blockFamilies_inBlock ι as
  refine Term.Instanced.subst_inBlock fresh hθ hA₀ fun e x hx => ?_
  rcases Var.cases_extendBy _ x with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · exact absurd (context_plain y) hx
  · refine Term.Positive.outOfBlock (Λ := Nesting.plain) (fun _ _ => rfl) (hpos z) ?_
    rw [hA₀.nest_of_fresh _ (Nest.marks_of_fresh fresh)]
    exact Term.nest_plain (fun _ _ => rfl) A₀

/-- An instance of the block at the uniform arguments of `ā` satisfies `Term.InBlock`. -/
theorem TypeDeclaration.blockInstance_inBlock {ι : Instance decl.sorts decl.grades} {D : Name}
    (hD : D ∈ decl.names) {Γ : Scope} {as : InstanceArgs decl.levels Γ decl.scope}
    {bs : Args decl.levels Γ decl.varyingParams} :
    (decl.blockInstance ι D ((as.uniform decl.varying).withVarying bs)).InBlock sig decl marks as :=
  .inl ⟨hD, ⟨⟨List.length_ofFn, List.length_ofFn⟩, List.length_ofFn⟩, _, rfl⟩

/-- The results of the well-formed destructors of a type of a block, in a signature that declares no
name of the block, have only the instances of `Term.InBlock`, below declared types that have a
map. -/
theorem WfDestructors.inBlock (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names)
    {ι : Instance decl.sorts decl.grades} :
    {Γ : Scope} → {ns : List Name} → {ν : Nesting Nat Γ} →
      {as : InstanceArgs decl.levels Γ decl.scope} → {ctx : Context decl.levels Γ} →
      {ds : Destructors decl.levels Γ ns} → {κ : Universe decl.levels} →
      WfDestructors sig decl ι @ν as ctx ds κ → ds.InBlock sig decl sig.HasMapAt as
  | _, _, _, _, _, _, _, .nil _ => trivial
  | _, _, _, _, _, _, _, .cons _ _ _ hB _ _ hds =>
    ⟨(HasType.instanced hB).inBlock fresh _, WfDestructors.inBlock fresh hds⟩
  | _, _, _, _, _, _, _, .nested _ _ _ hB _ _ hds =>
    ⟨(HasType.instanced hB).inBlock fresh _, (WfDestructors.inBlock fresh hds).rename _⟩
  | _, _, _, _, _, _, _, .recursive hD _ _ _ hds =>
    ⟨TypeDeclaration.blockInstance_inBlock hD,
      (WfDestructors.inBlock fresh hds).rename _⟩
  | _, _, _, _, _, _, _, .nestedBlock _ _ hA₀ _ _ hpos _ _ hds =>
    ⟨(HasType.instanced hA₀).blockFamilies_inBlock fresh _ _ hpos,
      (WfDestructors.inBlock fresh hds).rename _⟩

mutual

/-- A type that satisfies `Term.InBlock` is strictly positive in the types of the block. -/
theorem Term.InBlock.blockPositive :
    {Γ : Scope} → {as : InstanceArgs k Γ decl.scope} → {A : Term k Γ} →
      A.InBlock sig decl marks as →
        A.BlockPositive (fun D i => decl.Positive D i ∨ marks D i) decl.names
  | _, _, .inst _ _ _ _ _, h => by
    simp only [Term.InBlock, Term.BlockPositive] at h ⊢
    exact h.imp (fun h => h.1) fun h => InstanceArgs.InBlock.blockPositive h.2.2
  | _, _, .var .., _ | _, _, .sort _, _ | _, _, .const .., _ | _, _, .ctor .., _
  | _, _, .recursor .., _ | _, _, .obs .., _ | _, _, .corec .., _ | _, _, .equality .., _
  | _, _, .refl .., _ | _, _, .transp .., _ | _, _, .propExt .., _ | _, _, .proj .., _
  | _, _, .coind .., _ => trivial

theorem InstanceArgs.InBlock.blockPositive {E : Name} :
    {Γ Δ : Scope} → {as : InstanceArgs k Γ decl.scope} → {as' : InstanceArgs k Γ Δ} →
      as'.InBlock sig decl marks E as →
        as'.BlockPositive (fun D i => decl.Positive D i ∨ marks D i) decl.names
          fun i => decl.Positive E i ∨ marks E i
  | _, _, _, .nil, _ => trivial
  | _, _, _, .snoc _ _, h => by
    simp only [InstanceArgs.InBlock, InstanceArgs.BlockPositive] at h ⊢
    exact ⟨fun hB => .inr (h.1 hB), Term.InBlock.blockPositive h.2.1,
      InstanceArgs.InBlock.blockPositive h.2.2⟩

end

theorem Destructors.InBlock.blockPositive :
    {Γ : Scope} → {ns : List Name} → {as : InstanceArgs k Γ decl.scope} →
      {ds : Destructors k Γ ns} → ds.InBlock sig decl marks as →
        ds.BlockPositive (fun D i => decl.Positive D i ∨ marks D i) decl.names
  | _, _, _, .nil, _ => trivial
  | _, _, _, .cons .., h => ⟨h.1.blockPositive, Destructors.InBlock.blockPositive h.2⟩

/-- The well-formed destructors of a type of a block, in a signature that declares no name of the
block, are strictly positive in the types of the block, as the lifting of the type requires. -/
theorem WfDestructors.blockPositive (fresh : ∀ e ∈ sig, ∀ D ∈ decl.names, D ∉ e.names)
    {ι : Instance decl.sorts decl.grades} {Γ : Scope} {ns : List Name} {ν : Nesting Nat Γ}
    {as : InstanceArgs decl.levels Γ decl.scope} {ctx : Context decl.levels Γ}
    {ds : Destructors decl.levels Γ ns} {κ : Universe decl.levels}
    (h : WfDestructors sig decl ι @ν as ctx ds κ) :
    ds.BlockPositive (sig.MapsIn decl) decl.names :=
  (h.inBlock fresh).blockPositive

/-- At the position of a destructor of a type, its result satisfies `Term.InBlock` at arguments
that have the nestings of the arguments of the type. -/
theorem Destructors.InBlock.pos {d : Name} {p q ς : Grade} {ps : List Parameter} :
    {Γ : Scope} → {ns : List Name} → {as : InstanceArgs k Γ decl.scope} →
      {ds : Destructors k Γ ns} → {Ξ : Scope} → {Θ : Telescope k Ξ ps} →
      {B : Term k (Ξ.extend ps.length)} → {ψ : ResultOwnership Grade ps.length} →
      ds.InBlock sig decl marks as → (hd : Destructors.Pos d p q ς ds Ξ Θ B ψ) →
      ∃ as' : InstanceArgs k Ξ decl.scope,
        B.InBlock sig decl marks (as'.rename (Ren.weakenN ps.length)) ∧
        ∀ {α : Type} (Λ : Nesting α Γ) {e : Scope.Entry} (y : Var decl.scope e),
          (as'.toSubst y).nest (fun _ => none) (Nesting.liftN e.params.length (hd.nesting @Λ)) =
            (as.toSubst y).nest (fun _ => none) (Nesting.liftN e.params.length @Λ)
  | _, _, as, _, _, _, _, _, h, .here => ⟨as, h.1, fun _ _ _ => rfl⟩
  | _, _, as, _, _, _, _, _, h, .there hd => by
    obtain ⟨as', hB, h'⟩ := Destructors.InBlock.pos h.2 hd
    refine ⟨as', hB, fun Λ _ y => (h' _ y).trans ?_⟩
    rw [← InstanceArgs.toSubst_rename]
    exact Term.nest_rename _ _ (Nesting.liftN_rename _ (fun _ _ => rfl)) _

/-! ## Nestings of the Instances of the Block

An instance of the block that the nesting of a result reads has the nestings of the parameters of
the type of the destructor: its uniform arguments are these parameters, and its arguments of the
parameters that vary hold no position, since the types of the block are strictly positive in none
of these parameters. -/

/-- The uniform arguments of the arguments `ā` of the block have the nestings `λ̄`. -/
def InstanceArgs.UniformNests {α : Type} (decl : TypeDeclaration) (νs : List (Nest α)) {Γ : Scope}
    (as : InstanceArgs k Γ decl.scope) (Λ : Nesting α Γ) : Prop :=
  ∀ {e : Scope.Entry} (y : Var decl.scope e), y.level < decl.uniformScope.length →
    (as.toSubst y).nest (fun _ => none) (Nesting.liftN e.params.length @Λ) = Nesting.ofArgs νs y

theorem InstanceArgs.UniformNests.weaken {α : Type} {νs : List (Nest α)} {Γ : Scope}
    {e₀ : Scope.Entry} {as : InstanceArgs k Γ decl.scope} {Λ : Nesting α Γ}
    (h : InstanceArgs.UniformNests decl νs as @Λ) :
    InstanceArgs.UniformNests decl νs (as.rename (Ren.weaken (e := e₀))) (Nesting.lift @Λ) :=
  fun y hy => by
    rw [← InstanceArgs.toSubst_rename]
    exact (Term.nest_rename _ _ (Nesting.liftN_rename _ (fun _ _ => rfl)) _).trans (h y hy)

/-- The arguments of an instance of the block at the uniform arguments of `ā`, strictly positive in
the variables with a position, have the nestings `λ̄`, plain at the parameters that vary, when the
uniform arguments of `ā` have them. -/
theorem InstanceArgs.UniformNests.withVarying {α : Type} {νs : List (Nest α)}
    (hlen : νs.length = decl.scope.length)
    (hvar : ∀ (e : Scope.Entry) (y : Var decl.scope e), decl.uniformScope.length ≤ y.level →
      Nesting.ofArgs νs y = .plain)
    {D : Name} (hu : ∀ j < decl.uniformScope.length + decl.varying, marks D j →
      j < decl.uniformScope.length)
    {Γ : Scope} {as : InstanceArgs k Γ decl.scope} {Λ : Nesting α Γ}
    (h : InstanceArgs.UniformNests decl νs as @Λ) {bs : Args k Γ decl.varyingParams}
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    (hpos : ∀ (e : Scope.Entry) (x : Var Γ e), Λ x ≠ .plain → Term.Positive marks x
      (.inst (Δ := decl.scope) D qs ls ps ((as.uniform decl.varying).withVarying bs))) :
    InstanceArgs.nest (fun _ => none) @Λ
      ((as.uniform decl.varying).withVarying bs : InstanceArgs k Γ decl.scope) = νs := by
  refine InstanceArgs.nest_eq_of_toSubst _ _ νs hlen fun e y => ?_
  rcases Nat.lt_or_ge y.level decl.uniformScope.length with hy | hy
  · rw [InstanceArgs.toSubst_uniform_withVarying _ _ y hy]
    exact h y hy
  · rw [hvar e y hy]
    exact InstanceArgs.nest_toSubst_withVarying _ _ _
      (fun _ y' hy' => absurd (Var.level_lt y') (Nat.not_lt.2 hy'))
      (fun e z hz => (InstanceArgs.Positive.withVarying_avoids _ _ hu
        (hpos e z hz).inst_args).1) e y hy

/-! ## Marks of the Instances

An instance of a declared type of the signature that the marks hold at its parameters whose
arguments hold a type of the block, and which is strictly positive in the variables with a position,
is held at each parameter whose argument has a position at the marks of the block. -/

/-- The marks hold the declared type `E`, out of the block, at each of its parameters whose argument
has a position, when its arguments satisfy `InstanceArgs.InBlock` and are strictly positive in the
variables with a position. -/
theorem InstanceArgs.InBlock.marked {α : Type} {f : Name → α} {E : Name} (hE : E ∉ decl.names)
    {Γ : Scope} {as : InstanceArgs k Γ decl.scope} {Λ : Nesting α Γ} :
    {Δ : Scope} → {as' : InstanceArgs k Γ Δ} → as'.InBlock sig decl marks E as →
      (∀ (e : Scope.Entry) (x : Var Γ e), Λ x ≠ .plain →
        InstanceArgs.Positive (fun D i => decl.Positive D i ∨ marks D i)
          (fun i => decl.Positive E i ∨ marks E i) x as') →
      ∀ {e : Scope.Entry} (y : Var Δ e),
        Nesting.ofArgs (as'.nest (Nest.marks decl.names f) @Λ) y ≠ .plain → marks E y.level
  | _, .snoc _ B, h, hpos, _, .zero, hy => by
    simp only [InstanceArgs.InBlock] at h
    by_cases hB : B.blockNest decl.names = .plain
    · have hy : B.nest (Nest.marks decl.names f) (Nesting.liftN _ @Λ) ≠ .plain := hy
      rw [Term.nest_marks_of_blockNest decl.names f (fun _ _ => rfl) _ _ hB] at hy
      obtain ⟨e, z, hz, hfree⟩ := Term.exists_of_nest B hy
      obtain ⟨x, rfl, hx⟩ := Nesting.exists_of_liftN _ z hz
      cases hpos e x hx with
      | positive hm _ _ => exact hm.resolve_left fun hm => hE hm.mem_names
      | absent _ hB => exact absurd hB hfree
    · exact h.1 hB
  | _, .snoc _ _, h, hpos, _, .succ y, hy => by
    simp only [InstanceArgs.InBlock] at h
    exact InstanceArgs.InBlock.marked hE h.2.2 (fun e x hx => (hpos e x hx).snoc_inv.1) y hy

end Sic.Core
