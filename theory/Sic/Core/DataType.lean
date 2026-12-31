module

public import Sic.Core.Reduction
public import Sic.Grading.GradeSet
import Sic.Core.Syntax.Signature

/-!
# Data Types

This module defines the closed types whose values hold no closure at a position that run time uses,
read from the type alone.
A closed type holds itself and what the used fields of the constructors of the instance of a data
type to which it reduces hold, a used field being one whose grade run time uses, `p ∉ S^{11ᵐ}`.
It is a type of data when each type that it holds reduces to an instance of a data type in a
universe of types, which excludes the codata types, the sorts and the propositions.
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

/-! ## Types of Data -/

/-- `Θ.UsedType B`: `B` is the type of an entry of the closed telescope `Θ` whose grade run time
uses, at some closed terms of the entries before it. -/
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

/-- `A.Holds sig B`: the closed type `A` holds the closed type `B`. -/
inductive Term.Holds (sig : Signature) {k : Nat} : Term k [] → Term k [] → Prop where
  /-- `A` holds itself. -/
  | refl (A : Term k []) : Term.Holds sig A A
  /-- `A`, which reduces to an instance of a data type, holds what the type of a used field of a
  constructor of this instance holds. -/
  | field {A B C : Term k []} {decl : TypeDeclaration} {D : Name}
      {T : DataType decl.sorts decl.grades decl.levels decl.scope}
      {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
      {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k [] decl.scope}
      (hA : RedStar sig A (.inst D qs ls ps as)) (hD : sig.HasDataType D decl T)
      (hc : con ∈ T.constructors) (hI : decl.AsMany qs ls ps)
      (hB : (con.fieldsAt hI.inst hI.levelSubst as).UsedType B) (h : Term.Holds sig B C) :
      Term.Holds sig A C

/-- The closed type `A` reduces to an instance of a data type in a universe of types. -/
def Term.ReducesToData (sig : Signature) {k : Nat} (A : Term k []) : Prop :=
  ∃ (decl : TypeDeclaration) (D : Name)
    (T : DataType decl.sorts decl.grades decl.levels decl.scope) (qs : List Quality)
    (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k [] decl.scope)
    (hI : decl.AsMany qs ls ps),
    RedStar sig A (.inst D qs ls ps as) ∧ sig.HasDataType D decl T ∧ hI.sort.quality = .type

/-- The closed type `A` is a type of data: each type that it holds reduces to an instance of a data
type in a universe of types.
The condition is sufficient for the values of `A` to hold no closure at a position that run time
uses, and not necessary: it refuses a type computed by cases on an earlier field, and a used field
of a sort. -/
def Term.IsDataType (sig : Signature) {k : Nat} (A : Term k []) : Prop :=
  ∀ B, A.Holds sig B → B.ReducesToData sig

/-! ## Greatest Predicate

The types of data are the greatest predicate on the closed types that reduce to an instance of a
data type in a universe of types, and the types of whose used fields satisfy it. -/

/-- A type of data reduces to an instance of a data type in a universe of types, and the types of
the used fields of this instance are types of data. -/
theorem Term.IsDataType.unfold {sig : Signature} {k : Nat} {A : Term k []} (h : A.IsDataType sig) :
    A.ReducesToData sig ∧
      ∀ {decl : TypeDeclaration} {D : Name}
        {T : DataType decl.sorts decl.grades decl.levels decl.scope}
        {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
        {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k [] decl.scope},
        RedStar sig A (.inst D qs ls ps as) → sig.HasDataType D decl T → con ∈ T.constructors →
          ∀ (hI : decl.AsMany qs ls ps) B,
            (con.fieldsAt hI.inst hI.levelSubst as).UsedType B → B.IsDataType sig :=
  ⟨h A (.refl A), fun hA hD hc hI _ hB C hC => h C (.field hA hD hc hI hB hC)⟩

/-- A predicate that satisfies this property holds of types of data only. -/
theorem Term.IsDataType.coind {sig : Signature} {k : Nat} (X : Term k [] → Prop)
    (hX : ∀ A, X A → A.ReducesToData sig ∧
      ∀ {decl : TypeDeclaration} {D : Name}
        {T : DataType decl.sorts decl.grades decl.levels decl.scope}
        {con : Constructor decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
        {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k [] decl.scope},
        RedStar sig A (.inst D qs ls ps as) → sig.HasDataType D decl T → con ∈ T.constructors →
          ∀ (hI : decl.AsMany qs ls ps) B,
            (con.fieldsAt hI.inst hI.levelSubst as).UsedType B → X B)
    {A : Term k []} (hA : X A) : A.IsDataType sig := by
  intro B hB
  induction hB with
  | refl => exact (hX _ hA).1
  | field h hD hc hI hB _ ih => exact ih ((hX _ hA).2 h hD hc hI _ hB)

/-! ## Types Held -/

theorem Term.Holds.trans {sig : Signature} {k : Nat} {A B C : Term k []} (h : A.Holds sig B)
    (h' : B.Holds sig C) : A.Holds sig C := by
  induction h with
  | refl => exact h'
  | field hA hD hc hI hB _ ih => exact .field hA hD hc hI hB (ih h')

/-- A type that a type of data holds is a type of data. -/
theorem Term.IsDataType.of_holds {sig : Signature} {k : Nat} {A B : Term k []}
    (h : A.IsDataType sig) (hB : A.Holds sig B) : B.IsDataType sig :=
  fun C hC => h C (hB.trans hC)

/-! ## Instances

An instance of a declared type takes no step, so that whether it is a type of data is read from the
fields of its constructors. -/

theorem RedStar.inst_inv {sig : Signature} {k : Nat} {Γ Δ : Scope} {D : Name} {qs : List Quality}
    {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k Γ Δ} {u : Term k Γ}
    (h : RedStar sig (.inst D qs ls ps as) u) : u = .inst D qs ls ps as := by
  cases h with
  | refl => rfl
  | step h _ => cases h

/-- A type of data reduces to an instance of a data type that is itself a type of data. -/
theorem Term.IsDataType.exists_inst {sig : Signature} {k : Nat} {A : Term k []}
    (h : A.IsDataType sig) :
    ∃ (decl : TypeDeclaration) (D : Name)
      (T : DataType decl.sorts decl.grades decl.levels decl.scope) (qs : List Quality)
      (ls : List (Level k)) (ps : List Grade) (as : InstanceArgs k [] decl.scope)
      (hI : decl.AsMany qs ls ps), RedStar sig A (.inst D qs ls ps as) ∧
        sig.HasDataType D decl T ∧ hI.sort.quality = .type ∧
          (Term.inst D qs ls ps as).IsDataType sig := by
  obtain ⟨decl, D, T, qs, ls, ps, as, hI, hr, hD, hs⟩ := h.unfold.1
  refine ⟨decl, D, T, qs, ls, ps, as, hI, hr, hD, hs, fun B hB => ?_⟩
  cases hB with
  | refl => exact ⟨decl, D, T, qs, ls, ps, as, hI, .refl _, hD, hs⟩
  | field hA hD' hc hI' hB h' => exact h B (.field (hr.trans hA) hD' hc hI' hB h')

/-- An instance of a data type in a universe of types is a type of data when the type of each used
field of its constructors is this instance, as for a recursive field, or a type of data. -/
theorem Term.IsDataType.inst {sig : Signature} (hd : sig.Distinct) {k : Nat}
    {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (hD : sig.HasDataType D decl T)
    {qs : List Quality} {ls : List (Level k)} {ps : List Grade} {as : InstanceArgs k [] decl.scope}
    (hI : decl.AsMany qs ls ps) (hs : hI.sort.quality = .type)
    (h : ∀ con ∈ T.constructors, ∀ B, (con.fieldsAt hI.inst hI.levelSubst as).UsedType B →
      B = .inst D qs ls ps as ∨ B.IsDataType sig) : (Term.inst D qs ls ps as).IsDataType sig := by
  refine Term.IsDataType.coind (fun B => B = .inst D qs ls ps as ∨ B.IsDataType sig)
    (fun B hB => ?_) (.inl rfl)
  rcases hB with rfl | hB
  · refine ⟨⟨decl, D, T, qs, ls, ps, as, hI, .refl _, hD, hs⟩, fun hr hD' hc _ B hB => ?_⟩
    obtain ⟨rfl, rfl, hT, rfl, rfl, rfl, has⟩ := hd.dataInst_unique hD' hD hr.inst_inv
    cases hT
    cases has
    exact h _ hc _ hB
  · exact ⟨hB.unfold.1, fun h₁ h₂ h₃ hI B h₄ => .inr (hB.unfold.2 h₁ h₂ h₃ hI B h₄)⟩

/-- An instance of a codata type is no type of data. -/
theorem Term.not_isDataType_codata {sig : Signature} (hd : sig.Distinct) {k : Nat}
    {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope}
    (hD : sig.HasCodataType D decl T) {qs : List Quality} {ls : List (Level k)} {ps : List Grade}
    {as : InstanceArgs k [] decl.scope} : ¬ (Term.inst D qs ls ps as).IsDataType sig := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, hr, hD', _⟩ := h.unfold.1
  obtain ⟨-, rfl, -⟩ := Term.inst.inj hr.inst_inv
  exact hd.not_hasDataType_hasCodataType hD' hD

end Sic.Core
