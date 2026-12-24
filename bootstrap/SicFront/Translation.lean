module

public import Sic.Core.Syntax
public import SicFront.Prelude

/-!
# Translation into the core

This module translates a file into a signature of the core: each term into the term of the core
that it stands for, each declaration into a type declaration, each definition into a constant
definition, and the file into the entries of its items, the last first.
It also states when a file is well formed: the conditions of the surface on each item, which the
core does not state, below the items above it.

A constant definition of the core has a mode and an ownership, which the surface does not write:
the translation gives each definition the mode `11ᵐ` of the terms that run, and takes the ownership
as a parameter, so that a statement on a file can quantify over the ownerships of its definitions
rather than depend on a particular choice of them.
The translation is total: a term whose name is not in scope stands for a constant that the
signature does not hold.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-! ## Names

A name of the surface stands for the name of the core of the same characters. -/

/-- The name of the core of a name: the string of its characters. -/
def Name.toCore (n : Name) : Sic.Core.Name :=
  .base n.toString

/-- Distinct names stand for distinct names of the core. -/
theorem Name.toCore_injective : Function.Injective Name.toCore := by
  intro n m h
  have hb := Name.bytes_of_toString_eq (Sic.Core.Name.base.inj h)
  rw [Name.toByteArray_toString] at hb
  exact Name.ext hb

/-! ## Denotations

A name that an item introduces denotes a declared type, a constructor of a declared type, or a
constant of a type. -/

/-- What a name that an item introduces denotes. -/
inductive Denotation where
  /-- A declared type. -/
  | type
  /-- A constructor of the declared type `D`. -/
  | ctor (D : Name)
  /-- A constant of the type `A`. -/
  | const (A : Name)
  deriving DecidableEq

/-- What the name `n` denotes in an item that introduces it, and `none` in another item. -/
def Item.denotation? (n : Name) : Item → Option Denotation
  | .declaration d =>
    if d.name = n then some .type
    else if n ∈ d.constructors.map (·.name) then some (.ctor d.name)
    else none
  | .definition d => if d.name = n then some (.const d.type.name) else none

/-- What the name `n` denotes in the first of the items `above` that introduces it. -/
def File.denotation? (above : File) (n : Name) : Option Denotation :=
  above.findSome? (Item.denotation? n)

/-! ## Terms -/

/-- The term of the core that a term stands for, below the items `above`: the universe of a term
of the prelude, the instance of a declared type, a constructor, or the constant of its name. -/
def Term.toCore (above : File) (t : Term) : Sic.Core.Term 0 [] :=
  match Prelude.universe? t with
  | some κ => .sort κ
  | none =>
    match above.denotation? t.name with
    | some .type => .inst t.name.toCore [] [] [] .nil
    | some (.ctor D) => .ctor D.toCore [] [] [] .nil t.name.toCore .nil
    | some (.const _) | none => .const t.name.toCore [] [] []

/-! ## Declarations

A declaration is a type declaration of the core without sort, level or grade variable, constraint or
parameter, of the universe that its sort stands for, whose one data type has the constructors of
the declaration, in order, without fields. -/

/-- `c : ε : ()`, a constructor of the core without fields. -/
def Constructor.toCore (c : Constructor) : Sic.Core.Constructor 0 0 0 [] :=
  { name := c.name.toCore, params := fun _ => [], fields := fun _ => .nil,
    fieldSorts := fun _ => [] }

/-- `D ⊕ ∅ ≔ c₁ : ε : () | … | cₙ : ε : ()`, the data type of a declaration, strictly positive in no
parameter. -/
def Declaration.dataType (d : Declaration) : DataType 0 0 0 [] :=
  { name := d.name.toCore, positive := fun _ => false,
    constructors := d.constructors.map Constructor.toCore }

/-- `data.{;;|⊤} ε : κ where D ⊕ ∅ ≔ c₁ : ε : () | … | cₙ : ε : ()`, the type declaration
of a declaration whose sort stands for the universe `κ`, and `U_0` when its sort stands for none. -/
def Declaration.typeDeclaration (d : Declaration) : TypeDeclaration where
  sorts := 0
  levels := 0
  grades := 0
  constraint _ := True
  uniformScope := []
  varying := 0
  params _ := .empty
  sort _ := (Prelude.universe? d.sort).getD ⟨.type, .zero⟩
  body := .data [d.dataType]

/-! ## Definitions -/

/-- `x : A : U_0 ▶ 11ᵐ ◀ p ≔ t`: the constant definition of the core of a definition below the
items `above`, at the ownership `p`. -/
def Definition.constantDefinition (above : File) (d : Definition) (p : Grade) :
    ConstantDefinition :=
  { name := d.name.toCore, sorts := 0, levels := 0, grades := 0, mode := .oneOne, ownership := p,
    type := fun _ => d.type.toCore above, sort := fun _ => ⟨.type, .zero⟩,
    body := fun _ => d.body.toCore above }

/-! ## Files -/

/-- The entry of the core of an item below the items `above`, at the ownership `p`, which a
declaration ignores. -/
def Item.entry (above : File) (item : Item) (p : Grade) : Entry :=
  match item with
  | .declaration d => .typeDeclaration d.typeDeclaration
  | .definition d => .constantDefinition (d.constantDefinition above p)

/-- The signature `sig` of the items `above`, followed by the entries of the items `file` whose
ownerships are `os`, the last first. -/
def File.signatureFrom (above : File) (sig : Signature) : File → List Grade → Signature
  | item :: file, p :: os =>
    File.signatureFrom (above ++ [item]) (item.entry above p :: sig) file os
  | _, _ => sig

/-- The signature of a file whose items have the ownerships `os`, in order: the entries of its
items, the last first. -/
def File.signature (file : File) (os : List Grade) : Signature :=
  File.signatureFrom [] [] file os

/-! ## Well-Formed Files

A file is well formed when each item satisfies the conditions of the surface below the items above
it, which the core does not state. -/

/-- The term has a name of the prelude or introduced by the items `above`, and is applied to a level
exactly when its name is a name of the prelude. -/
def Term.WellFormed (above : File) (t : Term) : Prop :=
  t.name.bytes ∈ Prelude.names ++ above.names ∧ (t.level.isSome ↔ t.name.bytes ∈ Prelude.names)

/-- The conditions of the surface on an item below the items `above`: the names that it introduces
are neither names of the prelude, nor introduced above, nor introduced earlier in the item; each
of its terms other than the type of a constructor is well formed; the sort of a declaration is a
term of the prelude, and the type of each of its constructors is its name, without a level; the
type of a definition is not a term of the prelude. -/
def Item.WellFormed (above : File) (item : Item) : Prop :=
  (∀ n ∈ item.names, n.bytes ∉ Prelude.names ++ above.names) ∧
    (item.names.map (·.bytes)).Nodup ∧
    match item with
    | .declaration d =>
      d.sort.WellFormed above ∧ (Prelude.universe? d.sort).isSome ∧
        ∀ c ∈ d.constructors, c.type = { name := d.name, level := none }
    | .definition d =>
      d.type.WellFormed above ∧ d.body.WellFormed above ∧ Prelude.universe? d.type = none

/-- Each item satisfies the conditions of the surface below the items above it. -/
def File.WellFormed (file : File) : Prop :=
  ∀ i (h : i < file.length), file[i].WellFormed (file.take i)

end SicFront
