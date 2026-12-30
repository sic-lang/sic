module

public import Sic.Core.Meaning

/-!
# Clauses of a Reading of the Nested Types

This module states what a reading of the nested types is: a property of two closed types and of
their nestings, with the clauses that the two graphs of the nestings of annex 21 of RFC 36, that of
the equality and that of run time, both satisfy.
A reading has a clause for a destructor whose result has no position and one for a destructor whose
result has a position.
The clauses read the meaning only, and `Sic/Core/Soundness/Nesting/Reading.lean` proves from them
that a typed type is read at its nesting.

ADE have no declared types, and no nesting.
-/

@[expose] public section

namespace Sic.Core

open Sic.Grading

/-- The destructors of a codata type, read at two marks of the types of its block, at two nestings
of their scope and at two closed substitutions, with one relation. -/
abbrev Reading.Codata (α I : Type) : Type :=
  I → (Name → Option α) → (Name → Option α) → {Γ : Scope} → {ns : List Name} →
    Nesting α Γ → Nesting α Γ → Destructors 0 Γ ns → Subst 0 [] Γ → Subst 0 [] Γ → Prop

/-- The clause of a reading for a destructor whose result has no position, for the property `dr` of
the destructors and the sorts `ok` of the reading. -/
def Reading.PlainHead (sig : Signature) (ι : Interpretation) {α I : Type}
    (dr : Reading.Codata α I) (ok : I → Universe 0 → Prop) : Prop :=
  ∀ {i : I} {κ κ₁ : Universe 0}, ok i κ → ∀ {m₁ m₂ : Name → Option α} {Γ : Scope} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {ν₁ ν₂ : Nesting α Γ} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ},
    B.nest m₁ (Nesting.liftN ps.length @ν₁) = .plain →
    B.nest m₂ (Nesting.liftN ps.length @ν₂) = .plain →
    ValidEqTelescopeSorts₀ sig ι κ.level (Θ.subst θ₁) (Θ.subst θ₂) κs →
    Θ.subst θ₁' = Θ.subst θ₁ → Θ.subst θ₂' = Θ.subst θ₂ → κ₁ ≼ κ →
    (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      ValidEqTerm₀ sig ι (B.subst (Subst.append θ₁ τ₁)) (B.subst (Subst.append θ₂ τ₂))
        (.sort κ₁)) →
    (∀ τ, B.subst (Subst.append θ₁' τ) = B.subst (Subst.append θ₁ τ)) →
    (∀ τ, B.subst (Subst.append θ₂' τ) = B.subst (Subst.append θ₂ τ)) →
    (∀ f₁ f₂, (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
        ValidEqTerm₀ sig ι (f₁.subst τ₁) (f₂.subst τ₂) (B.subst (Subst.append θ₁ τ₁))) →
      dr i m₁ m₂ (Nesting.lift (e := .secondOrder ps ψ) @ν₁)
        (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
        (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂)) →
    dr i m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₁' @θ₂'

/-- The clause of a reading for a destructor whose result has a position, at the marks or in the
scope, for the property `rd` of the types, the property `dr` of the destructors and the sorts `ok`
of the reading.
The result is read in every sort of the reading that is the sort it records, and is a type of a sort
of the quality of that sort. -/
def Reading.NestedHead (sig : Signature) (ι : Interpretation) {α I : Type}
    (rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) (dr : Reading.Codata α I)
    (ok : I → Universe 0 → Prop) : Prop :=
  ∀ {i : I} {κ : Universe 0}, ok i κ → ∀ {m₁ m₂ : Name → Option α} {Γ : Scope} {d : Name}
    {ns : List Name} {ps : List Parameter} {p q ς : Grade} {Θ : Telescope 0 Γ ps}
    {κs : List (Universe 0)}
    {B : Term 0 (Γ.extend ps.length)} {κ₁ : Universe 0} {ψ : ResultOwnership Grade ps.length}
    {ds : Destructors 0 (.secondOrder ps ψ :: Γ) ns}
    {ν₁ ν₂ : Nesting α Γ} {θ₁ θ₂ θ₁' θ₂' : Subst 0 [] Γ},
    B.nest m₁ (Nesting.liftN ps.length @ν₁) ≠ .plain →
    B.nest m₂ (Nesting.liftN ps.length @ν₂) ≠ .plain →
    ValidEqTelescopeSorts₀ sig ι κ.level (Θ.subst θ₁) (Θ.subst θ₂) κs →
    Θ.subst θ₁' = Θ.subst θ₁ → Θ.subst θ₂' = Θ.subst θ₂ → κ₁ ≼ κ →
    (∀ j, ok j κ₁ → ∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      rd j (B.nest m₁ (Nesting.liftN ps.length @ν₁)) (B.nest m₂ (Nesting.liftN ps.length @ν₂))
        (B.subst (Subst.append θ₁' τ₁)) (B.subst (Subst.append θ₂' τ₂))) →
    (∀ τ₁ τ₂, EqSubst sig ι (Context.empty.append (Θ.subst θ₁)) τ₁ τ₂ →
      (∃ k, (B.subst (Subst.append θ₁' τ₁)).IsTypeOfSort sig κ₁.quality k) ∧
        ∃ k, (B.subst (Subst.append θ₂' τ₂)).IsTypeOfSort sig κ₁.quality k) →
    (∀ f₁ f₂, dr i m₁ m₂ (Nesting.lift (e := .secondOrder ps ψ) @ν₁)
      (Nesting.lift (e := .secondOrder ps ψ) @ν₂) ds (Subst.snoc (e := .secondOrder ps ψ) θ₁' f₁)
      (Subst.snoc (e := .secondOrder ps ψ) θ₂' f₂)) →
    dr i m₁ m₂ @ν₁ @ν₂ (.cons (d := d) p q ς Θ κs B κ₁ ψ ds) @θ₁' @θ₂'

/-- The fields of a constructor, read at two marks of the types of a block, at two nestings of their
scope, at the sorts that they record and at two closed substitutions, with one relation. -/
abbrev Reading.Fields (α I : Type) : Type :=
  I → (Name → Option α) → (Name → Option α) → {Γ : Scope} → {ps : List Parameter} →
    Nesting α Γ → Nesting α Γ → Telescope 0 Γ ps → List (Universe 0) → Subst 0 [] Γ →
      Subst 0 [] Γ → Prop

/-- The clause of a reading for a field whose type has no position, for the property `tr` of the
fields and the sorts `ok` of the reading: its types are equal types of the sort that it records,
which a sort of the reading bounds and which is a universe when run time uses the field, and the
fields after it are read at equal terms of them. -/
def Reading.PlainField (sig : Signature) (ι : Interpretation) {α I : Type}
    (tr : Reading.Fields α I) (ok : I → Universe 0 → Prop) : Prop :=
  ∀ {i : I} {κ κ₁ : Universe 0}, ok i κ → ∀ {m₁ m₂ : Name → Option α} {Γ : Scope}
    {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term 0 Γ}
    {Θ : Telescope 0 (.var :: Γ) ps} {κs : List (Universe 0)} {ν₁ ν₂ : Nesting α Γ}
    {θ₁ θ₂ : Subst 0 [] Γ},
    A.nest m₁ @ν₁ = .plain → A.nest m₂ @ν₂ = .plain → κ₁ ≼ κ →
    ValidEqTerm₀ sig ι (A.subst θ₁) (A.subst θ₂) (.sort κ₁) →
    (p.usage ∉ Mode.oneOne.erased → κ₁.quality = .type) →
    (∀ a₁ a₂, ValidEqTerm₀ sig ι a₁ a₂ (A.subst θ₁) →
      tr i m₁ m₂ (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂) Θ κs
        (Subst.snoc (e := .var) θ₁ a₁) (Subst.snoc (e := .var) θ₂ a₂)) →
    tr i m₁ m₂ @ν₁ @ν₂ (.cons q p A Θ) (κ₁ :: κs) θ₁ θ₂

/-- The clause of a reading for a field whose type has a position, for the property `rd` of the
types, the property `tr` of the fields and the sorts `ok` of the reading: its types, which no mark
reaches, are read at their nestings wherever the equal types of the sort that it records are read
without position, a sort of the reading bounds the sort that it records, which is a universe when
run time uses the field, so that its types compute only to types of universes, and the fields after
it, which do not depend on it, are read at any terms. -/
def Reading.NestedField (sig : Signature) (ι : Interpretation) {α I : Type}
    (rd : I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop) (tr : Reading.Fields α I)
    (ok : I → Universe 0 → Prop) : Prop :=
  ∀ {i : I} {κ κ₁ : Universe 0}, ok i κ → ∀ {m₁ m₂ : Name → Option α} {Γ : Scope}
    {ps : List Parameter} {q : Grade} {p : Parameter} {A : Term 0 Γ}
    {Θ : Telescope 0 (.var :: Γ) ps} {κs : List (Universe 0)} {ν₁ ν₂ : Nesting α Γ}
    {θ₁ θ₂ : Subst 0 [] Γ},
    A.nest m₁ @ν₁ = A.nest (fun _ => none) @ν₁ → A.nest m₂ @ν₂ = A.nest (fun _ => none) @ν₂ →
    A.nest m₁ @ν₁ ≠ .plain → A.nest m₂ @ν₂ ≠ .plain → κ₁ ≼ κ →
    (∀ j, (∀ A₁ A₂, ValidEqTerm₀ sig ι A₁ A₂ (.sort κ₁) → rd j .plain .plain A₁ A₂) →
      rd j (A.nest m₁ @ν₁) (A.nest m₂ @ν₂) (A.subst θ₁) (A.subst θ₂)) →
    (p.usage ∉ Mode.oneOne.erased → κ₁.quality = .type) →
    (p.usage ∉ Mode.oneOne.erased →
      (A.subst θ₁).ComputesToType sig ι ∧ (A.subst θ₂).ComputesToType sig ι) →
    (∀ a₁ a₂, tr i m₁ m₂ (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂) Θ κs
      (Subst.snoc (e := .var) θ₁ a₁) (Subst.snoc (e := .var) θ₂ a₂)) →
    tr i m₁ m₂ @ν₁ @ν₂ (.cons q p A Θ) (κ₁ :: κs) θ₁ θ₂

/-- The clause of a reading for a recursive field, for the property `blk` of the positions of the
block, the property `tr` of the fields and the sorts `ok` of the reading: its type is an instance of
a marked type of the block, whose instances are read at the marks by `blk` in a sort of the reading,
which the field records and which is a universe when run time uses the field, and the fields after
it, which do not depend on it, are read at any terms. -/
def Reading.RecursiveField {α I : Type}
    (blk : Universe 0 → α → α → Term 0 [] → Term 0 [] → Prop) (tr : Reading.Fields α I)
    (ok : I → Universe 0 → Prop) : Prop :=
  ∀ {i : I} {κ : Universe 0}, ok i κ → ∀ {m₁ m₂ : Name → Option α} {Γ : Scope}
    {ps : List Parameter} {q : Grade} {p : Parameter} {D : Name} {qs : List Quality}
    {ls : List (Level 0)} {ps' : List Grade}
    {Δ : Scope} {as : InstanceArgs 0 Γ Δ} {Θ : Telescope 0 (.var :: Γ) ps}
    {κs : List (Universe 0)} {ν₁ ν₂ : Nesting α Γ} {θ₁ θ₂ : Subst 0 [] Γ}
    {y₁ y₂ : α}, m₁ D = some y₁ → m₂ D = some y₂ →
    (p.usage ∉ Mode.oneOne.erased → κ.quality = .type) →
    blk κ y₁ y₂ ((Term.inst D qs ls ps' as).subst θ₁) ((Term.inst D qs ls ps' as).subst θ₂) →
    (∀ a₁ a₂, tr i m₁ m₂ (Nesting.lift (e := .var) @ν₁) (Nesting.lift (e := .var) @ν₂) Θ κs
      (Subst.snoc (e := .var) θ₁ a₁) (Subst.snoc (e := .var) θ₂ a₂)) →
    tr i m₁ m₂ @ν₁ @ν₂ (.cons q p (.inst D qs ls ps' as) Θ) (κ :: κs) θ₁ θ₂

/-- A reading of the nested types: a property of two closed types and of their nestings, such as the
graph of the nestings of the equality, or that of run time, reading both types with one relation,
with the clauses that these graphs satisfy. -/
structure Reading (sig : Signature) (ι : Interpretation) (α I : Type) where
  /-- Two closed types of the use are read at their nestings, with one relation. -/
  rd : NestUse → I → Nest α → Nest α → Term 0 [] → Term 0 [] → Prop
  /-- The destructors of a codata type are read at two marks of the types of its block, at two
  nestings of their scope and at two closed substitutions, with one relation, their results at the
  use. -/
  dr : NestUse → Reading.Codata α I
  /-- The sorts in which the destructors are read. -/
  ok : I → Universe 0 → Prop
  /-- Equal types of a sort of the reading are read without position. -/
  plain : ∀ {use : NestUse} {i : I} {κ : Universe 0} {A₁ A₂ : Term 0 []}, ok i κ →
    ValidEqTerm₀ sig ι A₁ A₂ (.sort κ) → rd use i .plain .plain A₁ A₂
  /-- No destructor is read. -/
  nil : ∀ {use : NestUse} {i : I} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
    {θ₁ θ₂ : Subst 0 [] Γ}, dr use i m₁ m₂ @ν₁ @ν₂ .nil @θ₁ @θ₂
  /-- A destructor whose result has no position is read with the destructors after it. -/
  plain_head : ∀ {use : NestUse}, Reading.PlainHead sig ι (dr use) ok
  /-- A destructor whose result has a position is read with the destructors after it. -/
  nested_head : ∀ {use : NestUse}, Reading.NestedHead sig ι (rd use) (dr use) ok
  /-- Two closed instances of the types of a block of a sort are read at the positions that two
  marks give them, with one relation. -/
  blk : Universe 0 → α → α → Term 0 [] → Term 0 [] → Prop
  /-- Two instances read at the positions of the block in the sort of the block are read at these
  positions as types, where this sort is a sort of the reading. -/
  direct : ∀ {use : NestUse} {j : I} {κ : Universe 0} {y₁ y₂ : α} {B₁ B₂ : Term 0 []},
    ok j κ → blk κ y₁ y₂ B₁ B₂ → rd use j (.direct y₁) (.direct y₂) B₁ B₂
  /-- A sort of types is a sort of the reading at an index at which equal types of this sort, the
  first of which has it exactly, are read without position, when it is one at another index. -/
  ok_of_plain : ∀ {use : NestUse} {i j : I} {κ : Universe 0} {A₁ A₂ : Term 0 []},
    ok i κ → κ.quality = .type → ValidEqTerm₀ sig ι A₁ A₂ (.sort κ) →
    A₁.IsTypeOfSort sig κ.quality κ.level.closedValue → rd use j .plain .plain A₁ A₂ → ok j κ
  /-- An instance of a codata type is read at the nestings of its arguments, when the destructors of
  each type of its block, at the use `map`, or of the type alone, at the other uses, are read at the
  instances of this type at the uniform arguments and at equal arguments of the parameters that
  vary, with the instances of the same types read, in the results of these destructors, by any
  relations that a reading of the positions gives them.
  Its destructors hold no other type of its block than itself, and hold it below plain codata types
  only, except at the use `map`, and at the use `below` they hold no type of its block.
  When a destructor has a position of the block, the signature has the prelude. -/
  inst : ∀ {i : I} (use : NestUse) {decl : TypeDeclaration} {D : Name}
    {T : CodataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    {νs₁ νs₂ : List (Nest α)} (_ : sig.HasCodataType D decl T)
    (hI : decl.AsMany qs ls ps),
    (use = .below → (T.body hI.inst).Plain decl.names) →
    (use ≠ .map → (T.body hI.inst).Liftable sig decl.names D) →
    (¬ (T.body hI.inst).Plain decl.names → sig.HasPrelude) →
    decl.constraint hI.inst →
    ValidCtx₀ sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) →
    EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      ((as₁.uniform decl.varying).withVarying (as₁'.varying decl.varying)).toSubst
      ((as₂.uniform decl.varying).withVarying (as₂'.varying decl.varying)).toSubst →
    rd use.inner i .plain .plain (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) →
    ∃ j, ok j ((decl.sort hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) ∧
      ((∀ m₁ m₂ : Name → α,
          (∀ D' ∈ decl.names, use = .map ∨ D' = D →
            ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
            blk ((decl.sort hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) (m₁ D')
              (m₂ D')
              (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
                fun x => (hI.levelSubst x).closedValue).subst
                ((as₁'.uniform decl.varying).withVarying bs₁).toSubst)
              (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
                fun x => (hI.levelSubst x).closedValue).subst
                ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
          ∀ T' ∈ decl.codataTypes, use = .map ∨ T'.name = D →
            ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
            dr use.inner j (Nest.marks decl.names m₁) (Nest.marks decl.names m₂)
              (Nesting.ofArgs νs₁) (Nesting.ofArgs νs₂)
              ((T'.body hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂'.uniform decl.varying).withVarying bs₂).toSubst) →
        rd use i (.inst νs₁) (.inst νs₂) (.inst D qs ls ps as₁') (.inst D qs ls ps as₂'))
  /-- The fields of a constructor are read at two marks of the types of a block, at two nestings of
  their scope and at two closed substitutions, with one relation, their types at the use `map`,
  the only one at which a type holds a data type of the signature. -/
  tr : Reading.Fields α I
  /-- No field is read. -/
  tr_nil : ∀ {i : I} {m₁ m₂ : Name → Option α} {Γ : Scope} {ν₁ ν₂ : Nesting α Γ}
    {θ₁ θ₂ : Subst 0 [] Γ}, tr i m₁ m₂ @ν₁ @ν₂ .nil [] θ₁ θ₂
  /-- A field whose type has no position is read with the fields after it. -/
  plain_field : Reading.PlainField sig ι tr ok
  /-- A field whose type has a position is read with the fields after it. -/
  nested_field : Reading.NestedField sig ι (rd .map) tr ok
  /-- A recursive field is read with the fields after it. -/
  recursive_field : Reading.RecursiveField blk tr ok
  /-- An instance of a data type none of whose fields is nested is read at the nestings of its
  arguments, when the fields of each constructor of its block are read at the instances of the
  block at the uniform arguments and at equal arguments of the parameters that vary, with the
  instances of the block at their positions read by any relations that a reading of the positions
  gives them. -/
  instData : ∀ {i : I} {decl : TypeDeclaration} {D : Name}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} {qs : List Quality}
    {ls : List (Level 0)} {ps : List Grade} {as₁ as₂ as₁' as₂' : InstanceArgs 0 [] decl.scope}
    {νs₁ νs₂ : List (Nest α)} (_ : sig.HasDataType D decl T)
    (hI : decl.AsMany qs ls ps),
    (∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors,
      ∀ ν ∈ (c.fields hI.inst).nest decl.names, ∀ νs, ν ≠ .inst νs) →
    decl.constraint hI.inst →
    ValidCtx₀ sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) →
    EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
      ((as₁.uniform decl.varying).withVarying (as₁'.varying decl.varying)).toSubst
      ((as₂.uniform decl.varying).withVarying (as₂'.varying decl.varying)).toSubst →
    rd .map i .plain .plain (.inst D qs ls ps as₁) (.inst D qs ls ps as₂) →
    ∃ j, ok j ((decl.sort hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) ∧
      ((∀ m₁ m₂ : Name → α,
          (∀ D' ∈ decl.names, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
            blk ((decl.sort hI.inst).atLevels fun x => (hI.levelSubst x).closedValue) (m₁ D')
              (m₂ D')
              (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
                fun x => (hI.levelSubst x).closedValue).subst
                ((as₁'.uniform decl.varying).withVarying bs₁).toSubst)
              (((decl.blockInstance hI.inst D' (.identity decl.scope)).atLevels
                fun x => (hI.levelSubst x).closedValue).subst
                ((as₂'.uniform decl.varying).withVarying bs₂).toSubst)) →
          ∀ T' ∈ decl.dataTypes, ∀ c ∈ T'.constructors, ∀ bs₁ bs₂ : Args 0 [] decl.varyingParams,
            EqSubst sig ι ((decl.params hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((as₁.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂.uniform decl.varying).withVarying bs₂).toSubst →
            tr j (Nest.marks decl.names m₁) (Nest.marks decl.names m₂) (Nesting.ofArgs νs₁)
              (Nesting.ofArgs νs₂)
              ((c.fields hI.inst).atLevels fun x => (hI.levelSubst x).closedValue)
              ((c.fieldSorts hI.inst).map
                (Universe.atLevels fun x => (hI.levelSubst x).closedValue))
              ((as₁'.uniform decl.varying).withVarying bs₁).toSubst
              ((as₂'.uniform decl.varying).withVarying bs₂).toSubst) →
        rd .map i (.inst νs₁) (.inst νs₂) (.inst D qs ls ps as₁') (.inst D qs ls ps as₂'))

end Sic.Core
