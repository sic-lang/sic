module

public import Sic.Core.Nesting
public import Sic.Core.Substitution

/-!
# Codata Types That May Be Lifted

This module defines the codata types whose liftings are a block of one type that the evaluation
computes: those whose destructors hold no other type of their block than themselves, and hold
themselves only below plain codata types of the signature, at every depth.

A type that reaches another type of its block has no lifting, since the lifting of several types
needs type parameters of its own for each of them.
The branch of a nested destructor in a corecursor of the lifting is a corecursor of the lifting of
each type above the position, which computes its fields from the observations of the term lifted.
Below a type with a recursive destructor, the results of this destructor would be corecursors of the
inner lifting, beside those of the outer one, which the shape of a lifting does not tell apart.

A codata type without nested destructor, as `TypeDeclaration.DirectCodata` states it, meets the
condition, and the formation of a signature lifts these types only.

ADE have no declared types, and no liftings.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

variable {k : Nat}

/-- The type `A`, the result of a destructor of a block whose types are named `names`, holds no type
of the block but `D`, which it is itself or holds below plain codata types of the signature only. -/
inductive Term.Liftable (sig : Signature) (names : List Name) (D : Name) :
    {Γ : Scope} → Term k Γ → Prop where
  /-- A type that holds no type of the block. -/
  | plain {Γ : Scope} {A : Term k Γ} (h : A.blockNest names = .plain) :
      Term.Liftable sig names D A
  /-- The type `D` itself. -/
  | direct {Γ : Scope} {A : Term k Γ} (h : A.blockNest names = .direct D) :
      Term.Liftable sig names D A
  /-- An instance of a plain codata type of the signature, none of whose destructors is recursive or
  nested, at arguments that hold `D` alone. -/
  | inst {Γ Δ : Scope} {E : Name} {decl : TypeDeclaration}
      {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} (hE : E ∉ names)
      (hT : sig.HasCodataType E decl T) (hplain : ∀ I, (T.body I).Plain decl.names)
      (has : ∀ {e : Scope.Entry} (x : Var Δ e), Term.Liftable sig names D (as.toSubst x)) :
      Term.Liftable sig names D (.inst E qs ls ps as)

/-- The result of each destructor of `d̄` holds no type of the block whose types are named `names`
but `D`, below plain codata types of the signature only. -/
def Destructors.Liftable (sig : Signature) (names : List Name) (D : Name) :
    {Γ : Scope} → {ns : List Name} → Destructors k Γ ns → Prop
  | _, _, .nil => True
  | _, _, .cons _ _ _ _ B _ _ ds => B.Liftable sig names D ∧ ds.Liftable sig names D

/-- The codata type `D` of the block has a lifting: at any instance, its destructors hold no other
type of the block, and hold `D` below plain codata types of the signature only. -/
def TypeDeclaration.LiftableCodata (sig : Signature) (decl : TypeDeclaration) (D : Name) : Prop :=
  ∀ T ∈ decl.codataTypes, T.name = D → ∀ I, (T.body I).Liftable sig decl.names D

/-! ## Laws -/

theorem Destructors.Liftable.cons_inv {sig : Signature} {names : List Name} {D d : Name}
    {Γ : Scope} {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope k Γ ps}
    {B : Term k (Γ.extend ps.length)} {κ : Universe k} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors k (.secondOrder ps ψ :: Γ) ns}
    (h : (Destructors.cons (d := d) p q ς Θ B κ ψ ds).Liftable sig names D) :
    B.Liftable sig names D ∧ ds.Liftable sig names D := h

theorem InstanceArgs.allHoldOnly_nest {names : List Name} {D : Name} {Γ : Scope} :
    {Δ : Scope} → {as : InstanceArgs k Γ Δ} →
      (∀ {e : Scope.Entry} (x : Var Δ e), ((as.toSubst x).blockNest names).HoldsOnly D) →
        Nest.AllHoldOnly D (as.nest (Nest.marks names id) Nesting.plain)
  | _, .nil, _ => trivial
  | _, .snoc as B, h => by
    refine ⟨?_, InstanceArgs.allHoldOnly_nest fun x => h (.succ x)⟩
    rw [Nesting.liftN_plain_eq]
    exact h .zero

/-- A type that a destructor may have as its result holds `D` alone among the types of the block. -/
theorem Term.Liftable.holdsOnly {sig : Signature} {names : List Name} {D : Name} {Γ : Scope}
    {A : Term k Γ} (h : A.Liftable sig names D) : (A.blockNest names).HoldsOnly D := by
  induction h with
  | plain h => rw [h]; trivial
  | direct h => rw [h]; rfl
  | @inst _ _ E _ _ qs ls ps as hE _ _ _ ih =>
    have hn : (Term.inst E qs ls ps as).blockNest names =
        Nest.ofArgs (as.nest (Nest.marks names id) Nesting.plain) := by
      simp only [Term.blockNest, Term.nest, Nest.marks, hE, ↓reduceIte]
    rw [hn, Nest.ofArgs]
    split
    · trivial
    · exact InstanceArgs.allHoldOnly_nest ih

theorem Destructors.Liftable.holdsOnly {sig : Signature} {names : List Name} {D : Name} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.Liftable sig names D →
      ds.HoldsOnly names D
  | _, _, .nil, _ => fun _ hν => nomatch hν
  | _, _, .cons .., h => fun ν hν => by
    obtain ⟨hB, hds⟩ := h.cons_inv
    rcases List.mem_cons.1 hν with rfl | hν
    · exact hB.holdsOnly
    · exact hds.holdsOnly ν hν

/-- Destructors without a nested one hold `D` below no type. -/
theorem Destructors.Direct.liftable (sig : Signature) {names : List Name} {D : Name} :
    {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} → ds.Direct names D →
      ds.Liftable sig names D
  | _, _, .nil, _ => trivial
  | _, _, .cons .., h => ⟨h.cons_inv.1.elim .plain .direct, h.cons_inv.2.liftable sig⟩

theorem TypeDeclaration.DirectCodata.liftableCodata (sig : Signature) {decl : TypeDeclaration}
    {D : Name} (h : decl.DirectCodata D) : decl.LiftableCodata sig D :=
  fun T hT hn I => (h T hT hn I).liftable sig

theorem Term.Liftable.mono {sig sig' : Signature} (hs : sig ⊆ sig') {names : List Name} {D : Name}
    {Γ : Scope} {A : Term k Γ} (h : A.Liftable sig names D) : A.Liftable sig' names D := by
  induction h with
  | plain h => exact .plain h
  | direct h => exact .direct h
  | inst hE hT hplain _ ih => exact .inst hE ⟨hs hT.1, hT.2⟩ hplain ih

theorem Destructors.Liftable.mono {sig sig' : Signature} (hs : sig ⊆ sig') {names : List Name}
    {D : Name} : {Γ : Scope} → {ns : List Name} → {ds : Destructors k Γ ns} →
      ds.Liftable sig names D → ds.Liftable sig' names D
  | _, _, .nil, _ => trivial
  | _, _, .cons .., h => ⟨h.cons_inv.1.mono hs, h.cons_inv.2.mono hs⟩

/-- A codata type that has a lifting in a signature has one in a signature with more entries. -/
theorem TypeDeclaration.LiftableCodata.mono {sig sig' : Signature} (hs : sig ⊆ sig')
    {decl : TypeDeclaration} {D : Name} (h : decl.LiftableCodata sig D) :
    decl.LiftableCodata sig' D :=
  fun T hT hn I => (h T hT hn I).mono hs

end Sic.Core
