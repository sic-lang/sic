module

public import Sic.Core.Syntax
public import SicFront.Prelude

/-!
# Translation into the core

This module translates a file into a signature of the core: each term into the term of the core
that it stands for, each item into a type declaration when it is a declaration and into a constant
definition when it is a definition, and the file into the entries of its items, the last first.
It also states when a file is well formed: the conditions of the surface on each item, which the
core does not state, below the items above it.

A constant definition of the core has a mode and an ownership, which the surface does not write:
the translation gives each definition the mode `11ᵐ` of the terms that run, and takes the ownership
as a parameter, so that a statement on a file can quantify over the ownerships of its definitions
rather than depend on a particular choice of them.
The translation is total: a term whose name is not in scope, or is `data`, stands for a constant
that the signature does not hold.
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

/-! ## Declarations and Definitions -/

/-- The item is a declaration, of a data type: its body has the name `data`.
Any other item is a definition, of a constant. -/
def Item.IsDeclaration (item : Item) : Prop := item.body.name = Prelude.data

instance : DecidablePred Item.IsDeclaration := fun _ => by
  unfold Item.IsDeclaration; infer_instance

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
def Item.denotation? (n : Name) (item : Item) : Option Denotation :=
  if item.IsDeclaration then
    if item.name = n then some .type
    else if n ∈ item.constructors.map (·.name) then some (.ctor item.name)
    else none
  else if item.name = n then some (.const item.type.name)
  else none

/-- What the name `n` denotes in the first of the items `above` that introduces it. -/
def File.denotation? (above : File) (n : Name) : Option Denotation :=
  above.findSome? (Item.denotation? n)

/-! ## Terms -/

/-- The term of the core that a term stands for, below the items `above`: its universe,
the instance of a declared type, a constructor, or the constant of its name. -/
def Term.toCore (above : File) (t : Term) : Sic.Core.Term 0 [] :=
  match Prelude.universe? t with
  | some κ => .sort κ
  | none =>
    match above.denotation? t.name with
    | some .type => .inst t.name.toCore [] [] [] .nil
    | some (.ctor D) => .ctor D.toCore [] [] [] .nil t.name.toCore .nil
    | some (.const _) | none => .const t.name.toCore [] [] []

/-! ## Type Declarations

A declaration stands for a type declaration of the core without sort, level or grade variable,
constraint or parameter, of the universe that its type, the sort of the declaration, stands for,
whose one data type has the constructors of the declaration, in order, without fields. -/

/-- `c : ε : ()`, a constructor of the core without fields. -/
def Constructor.toCore (c : Constructor) : Sic.Core.Constructor 0 0 0 [] :=
  { name := c.name.toCore, params := fun _ => [], fields := fun _ => .nil,
    fieldSorts := fun _ => [] }

/-- `D ⊕ ∅ ≔ c₁ : ε : () | … | cₙ : ε : ()`, the data type of a declaration, strictly positive in no
parameter. -/
def Item.dataType (item : Item) : DataType 0 0 0 [] :=
  { name := item.name.toCore, positive := fun _ => false,
    constructors := item.constructors.map Constructor.toCore }

/-- `data.{;;|⊤} ε : κ where D ⊕ ∅ ≔ c₁ : ε : () | … | cₙ : ε : ()`, the type declaration
of a declaration whose sort stands for the universe `κ`, and `U_0` when its sort stands for none. -/
def Item.typeDeclaration (item : Item) : TypeDeclaration where
  sorts := 0
  levels := 0
  grades := 0
  constraint _ := True
  uniformScope := []
  varying := 0
  params _ := .empty
  sort _ := (Prelude.universe? item.type).getD ⟨.type, .zero⟩
  body := .data [item.dataType]

/-! ## Constant Definitions -/

/-- `x : A : U_0 ▶ 11ᵐ ◀ p ≔ t`: the constant definition of the core of a definition below the
items `above`, at the ownership `p`. -/
def Item.constantDefinition (above : File) (item : Item) (p : Grade) : ConstantDefinition :=
  { name := item.name.toCore, sorts := 0, levels := 0, grades := 0, mode := .oneOne, ownership := p,
    type := fun _ => item.type.toCore above, sort := fun _ => ⟨.type, .zero⟩,
    body := fun _ => item.body.toCore above }

/-! ## Files -/

/-- The entry of the core of an item below the items `above`, at the ownership `p`, which a
declaration ignores. -/
def Item.entry (above : File) (item : Item) (p : Grade) : Entry :=
  if item.IsDeclaration then .typeDeclaration item.typeDeclaration
  else .constantDefinition (item.constantDefinition above p)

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
exactly when its name needs one. -/
def Term.WellFormed (above : File) (t : Term) : Prop :=
  t.name.bytes ∈ Prelude.names ++ above.names ∧ (t.level.isSome ↔ Prelude.NeedsLevel t.name)

/-- The conditions of the surface on an item below the items `above`: the names that it introduces
are neither names of the prelude, nor introduced above, nor introduced earlier in the item; its type
is well formed; the body of a declaration, which is `data`, has no level, its type, the sort of the
declaration, stands for a universe, and the type of each of its constructors is its name, without a
level; the body of a definition is well formed, it has no constructor, and its type neither stands
for a universe nor is `data`. -/
def Item.WellFormed (above : File) (item : Item) : Prop :=
  (∀ n ∈ item.names, n.bytes ∉ Prelude.names ++ above.names) ∧
    (item.names.map (·.bytes)).Nodup ∧ item.type.WellFormed above ∧
    if item.IsDeclaration then
      item.body.level = none ∧ (Prelude.universe? item.type).isSome ∧
        ∀ c ∈ item.constructors, c.type = { name := item.name, level := none }
    else
      item.body.WellFormed above ∧ item.constructors = [] ∧
        Prelude.universe? item.type = none ∧ item.type.name ≠ Prelude.data

/-- Each item satisfies the conditions of the surface below the items above it. -/
def File.WellFormed (file : File) : Prop :=
  ∀ i (h : i < file.length), file[i].WellFormed (file.take i)

/-! ## Validation

In a well-formed item, `data` is neither the type of the item nor the type of a constructor. -/

/-- The type of a well-formed item, the sort of a declaration or the type of a definition, is not
`data`. -/
theorem Item.WellFormed.type_ne_data {above : File} {item : Item} (h : item.WellFormed above) :
    item.type.name ≠ Prelude.data := by
  obtain ⟨-, -, -, h⟩ := h
  split at h
  · exact fun he => Prelude.not_needsLevel_data (he ▸ (Prelude.isSome_universe?_iff.1 h.2.1).1)
  · exact h.2.2.2

/-- The type of a constructor of a well-formed item is not `data`. -/
theorem Item.WellFormed.constructor_type_ne_data {above : File} {item : Item}
    (h : item.WellFormed above) : ∀ c ∈ item.constructors, c.type.name ≠ Prelude.data := by
  obtain ⟨hn, -, -, h⟩ := h
  intro c hc he
  split at h
  · rw [h.2.2 c hc] at he
    exact hn _ List.mem_cons_self (List.mem_append_left _ (Prelude.mem_names_iff.2 (.inr he)))
  · rw [h.2.1] at hc
    cases hc

end SicFront
