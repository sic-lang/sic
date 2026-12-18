module

/-!
# Syntax of a source file

This module defines the files of definitions of constants, and their printing in the layout of the
language, which is their grammar: the bytes of a file are the printing of its definitions, and
nothing else.
A definition reads `x : A := t`, where the defined name `x`, the type `A` and the body `t` are
names; each definition is on a line of its own, ended by a line feed, with exactly one space on each
side of `:` and of `:=`, and no other whitespace.

A source file is encoded in UTF-8, without a byte order mark.
The files of this module hold only ASCII letters, digits, `_`, `:`, `=`, the space and the line
feed, a subset of UTF-8 in which a byte is a character.
-/

@[expose] public section

namespace SicFront

/-- An ASCII letter, which starts a name. -/
def IsNameStart (b : UInt8) : Prop :=
  ('A'.toUInt8 ≤ b ∧ b ≤ 'Z'.toUInt8) ∨ ('a'.toUInt8 ≤ b ∧ b ≤ 'z'.toUInt8)

instance : DecidablePred IsNameStart := fun _ => by unfold IsNameStart; infer_instance

/-- An ASCII letter, digit or underscore, which continues a name. -/
def IsNameRest (b : UInt8) : Prop :=
  IsNameStart b ∨ ('0'.toUInt8 ≤ b ∧ b ≤ '9'.toUInt8) ∨ b = '_'.toUInt8

instance : DecidablePred IsNameRest := fun _ => by unfold IsNameRest; infer_instance

/-- A name: a letter, then letters, digits and underscores, in ASCII. -/
structure Name where
  /-- The bytes of the name. -/
  bytes : List UInt8
  /-- The bytes form a name. -/
  isName : ∃ b bs, bytes = b :: bs ∧ IsNameStart b ∧ ∀ b' ∈ bs, IsNameRest b'

/-- The characters of a name, one for each of its ASCII bytes. -/
def Name.toString (n : Name) : String :=
  String.ofList (n.bytes.map fun b => Char.ofNat b.toNat)

/-- `x : A := t`: the definition of the name `x`, of the type `A`, by the body `t`. -/
structure Definition where
  /-- The name `x` that it defines. -/
  name : Name
  /-- The name of its type `A`. -/
  type : Name
  /-- The name of its body `t`. -/
  body : Name

/-- A file: its definitions, in order. -/
abbrev File : Type := List Definition

/-- The bytes of a definition in the layout of the language. -/
def Definition.print (d : Definition) : List UInt8 :=
  d.name.bytes ++ [' ', ':', ' '].map Char.toUInt8 ++ d.type.bytes ++
    [' ', ':', '=', ' '].map Char.toUInt8 ++ d.body.bytes ++ [10]

/-- The bytes of a file. -/
def File.print (file : File) : List UInt8 := (file.map Definition.print).flatten

end SicFront
