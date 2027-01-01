module

public import Sic.Core.Reduction
public import Sic.Grading.GradeSet
import Sic.Core.Syntax.Signature

/-!
# Closure-Free Types

This module defines the closure-free types of annex 22 of RFC 36, closed types whose values hold no
closure at a position that run time uses, read from the type and the signature alone.
The constituents of a closed type are this type itself and, when it reduces to an instance of a data
type, the constituents of the types of the used fields of the constructors of this instance, a used
field being one whose grade run time uses, `p ∉ S^{11ᵐ}`.
A closed type is closure-free when each of its constituents reduces to an instance of a data type in
a universe of types, which excludes the codata types, the sorts and the propositions.
The type of a field is read at every closed term of the fields before it, typed or not, so that the
definition reads no judgment.

The condition is sufficient, and not necessary: it refuses a type that a recursor computes by cases
on an earlier field, since it does not reduce at every closed term, and a type with a used field of
a sort, whose terms are types, which the relation of run time relates to every address.

ADE have one data type whose closed terms they extract to numerals, the natural numbers, and need no
condition on a type.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-! ## Definitions -/

/-- `B ∈ used(Θ)`: `B` is the type of an entry of the closed telescope `Θ` whose grade run time
uses, at some closed terms of the entries before it.
RFC: `\mathsf{used}_\Theta` -/
inductive Telescope.UsedType {k : Nat} :
    {ps : List Parameter} → Telescope k [] ps → Term k [] → Prop where
  /-- The first entry. -/
  | head {q : Grade} {p : Parameter} {ps : List Parameter} {A : Term k []}
      {Θ : Telescope k [.var] ps} (hp : p.usage ∉ Mode.oneOne.erased) :
      Telescope.UsedType (.cons q p A Θ) A
  /-- An entry after the first one, at a closed term `t` of the first one. -/
  | tail {q : Grade} {p : Parameter} {ps : List Parameter} {A B : Term k []}
      {Θ : Telescope k [.var] ps} (t : Term k [])
      (h : Telescope.UsedType (Θ.subst₀ (Subst₀.single t)) B) :
      Telescope.UsedType (.cons q p A Θ) B

/-- `B ∈ constituents_Σ(A)`: the closed type `B` is a constituent of the closed type `A`. -/
inductive Term.Constituent (sig : Signature) {k : Nat} : Term k [] → Term k [] → Prop where
  /-- `A` is a constituent of itself.
  RFC: `\mathsf{constituent}.\mathsf{self}` -/
  | self (A : Term k []) : Term.Constituent sig A A
  /-- A constituent of the type of a used field of a constructor of the instance of a data type to
  which `A` reduces is a constituent of `A`.
  RFC: `\mathsf{constituent}.\mathsf{field}` -/
  | field {A B C : Term k []} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k [] decl.scope}
      (hA : RedStar sig A (.inst D qs ls ps as)) (hD : sig.HasDataType D decl T)
      (hc : con ∈ T.constructors) (hI : decl.AsMany qs ls ps)
      (hB : (con.fieldsAt hI.inst hI.levelSubst as).UsedType B) (h : Term.Constituent sig B C) :
      Term.Constituent sig A C

/-- The closed type `A` reduces to an instance of a data type in a universe of types. -/
def Term.ReducesToData (sig : Signature) {k : Nat} (A : Term k []) : Prop :=
  ∃ (decl : TypeDeclaration) (D : Name)
    (T : DataType decl.sorts decl.grades decl.levels decl.scope) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k [] decl.scope)
    (hI : decl.AsMany qs ls ps),
    RedStar sig A (.inst D qs ls ps as) ∧ sig.HasDataType D decl T ∧ hI.sort.quality = .type

/-- The closed type `A` is closure-free: each of its constituents reduces to an instance of a data
type in a universe of types.
The condition is sufficient for the values of `A` to hold no closure at a position that run time
uses, and not necessary: it refuses a type computed by cases on an earlier field, and a used field
of a sort.
RFC: `\mathsf{closurefree}_A` -/
def Term.IsClosureFree (sig : Signature) {k : Nat} (A : Term k []) : Prop :=
  ∀ B, A.Constituent sig B → B.ReducesToData sig

/-! ## Greatest Predicate

The closure-free types are the greatest predicate on the closed types that reduce to an instance of
a data type in a universe of types, and the types of whose used fields satisfy it. -/

/-- A closure-free type reduces to an instance of a data type in a universe of types, and the types
of the used fields of this instance are closure-free. -/
theorem Term.IsClosureFree.unfold {sig : Signature} {k : Nat} {A : Term k []}
    (h : A.IsClosureFree sig) :
    A.ReducesToData sig ∧
      ∀ {decl : TypeDeclaration} {D : Name}
        {T : DataType decl.sorts decl.grades decl.levels decl.scope}
        {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
        {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k [] decl.scope},
        RedStar sig A (.inst D qs ls ps as) → sig.HasDataType D decl T → con ∈ T.constructors →
          ∀ (hI : decl.AsMany qs ls ps) B,
            (con.fieldsAt hI.inst hI.levelSubst as).UsedType B → B.IsClosureFree sig :=
  ⟨h A (.self A), fun hA hD hc hI _ hB C hC => h C (.field hA hD hc hI hB hC)⟩

/-- A predicate that satisfies this property holds of closure-free types only. -/
theorem Term.IsClosureFree.coind {sig : Signature} {k : Nat} (X : Term k [] → Prop)
    (hX : ∀ A, X A → A.ReducesToData sig ∧
      ∀ {decl : TypeDeclaration} {D : Name}
        {T : DataType decl.sorts decl.grades decl.levels decl.scope}
        {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
        {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k [] decl.scope},
        RedStar sig A (.inst D qs ls ps as) → sig.HasDataType D decl T → con ∈ T.constructors →
          ∀ (hI : decl.AsMany qs ls ps) B,
            (con.fieldsAt hI.inst hI.levelSubst as).UsedType B → X B)
    {A : Term k []} (hA : X A) : A.IsClosureFree sig := by
  intro B hB
  induction hB with
  | self => exact (hX _ hA).1
  | field h hD hc hI hB _ ih => exact ih ((hX _ hA).2 h hD hc hI _ hB)

/-! ## Constituents -/

theorem Term.Constituent.trans {sig : Signature} {k : Nat} {A B C : Term k []}
    (h : A.Constituent sig B) (h' : B.Constituent sig C) : A.Constituent sig C := by
  induction h with
  | self => exact h'
  | field hA hD hc hI hB _ ih => exact .field hA hD hc hI hB (ih h')

/-- A constituent of a closure-free type is closure-free. -/
theorem Term.IsClosureFree.of_constituent {sig : Signature} {k : Nat} {A B : Term k []}
    (h : A.IsClosureFree sig) (hB : A.Constituent sig B) : B.IsClosureFree sig :=
  fun C hC => h C (hB.trans hC)

/-! ## Instances

An instance of a declared type takes no step, so that whether it is closure-free is read from the
fields of its constructors. -/

/-- A closure-free type reduces to an instance of a data type that is itself closure-free. -/
theorem Term.IsClosureFree.exists_inst {sig : Signature} {k : Nat} {A : Term k []}
    (h : A.IsClosureFree sig) :
    ∃ (decl : TypeDeclaration) (D : Name)
      (T : DataType decl.sorts decl.grades decl.levels decl.scope) (qs : List Quality)
      (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k [] decl.scope)
      (hI : decl.AsMany qs ls ps), RedStar sig A (.inst D qs ls ps as) ∧
        sig.HasDataType D decl T ∧ hI.sort.quality = .type ∧
          (Term.inst D qs ls ps as).IsClosureFree sig := by
  obtain ⟨decl, D, T, qs, ls, ps, as, hI, hr, hD, hs⟩ := h.unfold.1
  refine ⟨decl, D, T, qs, ls, ps, as, hI, hr, hD, hs, fun B hB => ?_⟩
  cases hB with
  | self => exact ⟨decl, D, T, qs, ls, ps, as, hI, .refl _, hD, hs⟩
  | field hA hD' hc hI' hB h' => exact h B (.field (hr.trans hA) hD' hc hI' hB h')

/-- An instance of a data type in a universe of types is closure-free when the type of each used
field of its constructors is this instance, as for a recursive field, or a closure-free type. -/
theorem Term.IsClosureFree.inst {sig : Signature} (hd : sig.Distinct) {k : Nat}
    {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hD : sig.HasDataType D decl T)
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k [] decl.scope}
    (hI : decl.AsMany qs ls ps) (hs : hI.sort.quality = .type)
    (h : ∀ con ∈ T.constructors, ∀ B, (con.fieldsAt hI.inst hI.levelSubst as).UsedType B →
      B = .inst D qs ls ps as ∨ B.IsClosureFree sig) :
    (Term.inst D qs ls ps as).IsClosureFree sig := by
  refine Term.IsClosureFree.coind (fun B => B = .inst D qs ls ps as ∨ B.IsClosureFree sig)
    (fun B hB => ?_) (.inl rfl)
  rcases hB with rfl | hB
  · refine ⟨⟨decl, D, T, qs, ls, ps, as, hI, .refl _, hD, hs⟩, fun hr hD' hc _ B hB => ?_⟩
    obtain ⟨rfl, rfl, hT, rfl, rfl, rfl, has⟩ := hd.dataInst_unique hD' hD hr.inst_inv
    cases hT
    cases has
    exact h _ hc _ hB
  · exact ⟨hB.unfold.1, fun h₁ h₂ h₃ hI B h₄ => .inr (hB.unfold.2 h₁ h₂ h₃ hI B h₄)⟩

/-- An instance of a codata type is not closure-free. -/
theorem Term.not_isClosureFree_codata {sig : Signature} (hd : sig.Distinct) {k : Nat}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hD : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {as : InstanceArgs k [] decl.scope} : ¬ (Term.inst D qs ls ps as).IsClosureFree sig := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, hr, hD', _⟩ := h.unfold.1
  obtain ⟨-, rfl, -⟩ := Term.inst.inj hr.inst_inv
  exact hd.not_hasDataType_hasCodataType hD' hD

end Sic.Core
