module

/-!
# Syntax of a source file

This module defines the files of declarations of data types and definitions of constants, and their
printing in the layout of the language, which is their grammar: the bytes of a file are the printing
of its items, and nothing else.

A term is a name, or a name applied to a level, `n 0`, the only literal of a level.
A definition reads `x : A := t`, where the defined name `x` is a name and the type `A` and the body
`t` are terms, on a line of its own.
A declaration reads `D : s :=`, where the declared name `D` is a name and the sort `s` a term,
followed by a line for each of its constructors, `  | c : T`, where the constructor `c` is a name
and its type `T` a term.
Each line ends with a line feed; a constructor line starts with two spaces, `|` and a space; exactly
one space separates the other tokens of a line, `:`, `:=`, the names and the levels, and no other
whitespace occurs.

A source file is encoded in UTF-8, without a byte order mark.
The files of this module hold only ASCII letters, digits, `_`, `:`, `=`, `|`, the space and the
line feed, a subset of UTF-8 in which a byte is a character.
-/

@[expose] public section

namespace SicFront

/-! ## Names -/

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

/-- Two names are equal exactly when their bytes are. -/
theorem Name.ext {n m : Name} (h : n.bytes = m.bytes) : n = m := by
  cases n
  cases m
  simp only [Name.mk.injEq]
  exact h

instance : DecidableEq Name := fun n m =>
  if h : n.bytes = m.bytes then .isTrue (Name.ext h) else .isFalse fun e => h (e ▸ rfl)

/-- The characters of a name, one for each of its ASCII bytes. -/
def Name.toString (n : Name) : String :=
  String.ofList (n.bytes.map fun b => Char.ofNat b.toNat)

/-- A byte that continues a name is an ASCII character. -/
theorem IsNameRest.toNat_lt {b : UInt8} (h : IsNameRest b) : b.toNat < 128 := by
  simp only [IsNameRest, IsNameStart, UInt8.le_iff_toNat_le] at h
  have : ('Z'.toUInt8).toNat = 90 := by decide
  have : ('z'.toUInt8).toNat = 122 := by decide
  have : ('9'.toUInt8).toNat = 57 := by decide
  have : ('_'.toUInt8).toNat = 95 := by decide
  rcases h with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ | rfl <;> omega

/-- The character of an ASCII byte is encoded in UTF-8 by this byte. -/
theorem utf8EncodeChar_ofNat {b : UInt8} (h : b.toNat < 128) :
    String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
  have hv : b.toNat.isValidChar := Or.inl (by omega)
  have hn : (Char.ofNat b.toNat).val.toNat = b.toNat := by simp [Char.ofNat, hv, Char.ofNatAux]
  simp [String.utf8EncodeChar, hn, show b.toNat ≤ 127 by omega]

/-- The string of a name is encoded in UTF-8 by the bytes of the name. -/
theorem Name.toByteArray_toString (n : Name) : n.toString.toByteArray.data.toList = n.bytes := by
  obtain ⟨_, b, bs, rfl, hb, hbs⟩ := n
  have hlt : ∀ b' ∈ b :: bs, b'.toNat < 128 := fun b' h =>
    (List.mem_cons.1 h).elim (· ▸ IsNameRest.toNat_lt (Or.inl hb))
      fun h => IsNameRest.toNat_lt (hbs b' h)
  simp only [Name.toString, String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray,
    List.toList_toArray, List.flatMap_map]
  generalize b :: bs = l at hlt ⊢
  induction l with
  | nil => rfl
  | cons b' bs' ih =>
    rw [List.flatMap_cons, utf8EncodeChar_ofNat (hlt b' List.mem_cons_self),
      ih fun b'' h => hlt b'' (List.mem_cons_of_mem _ h)]
    rfl

/-- A name whose string is `s` has the bytes of `s` in UTF-8. -/
theorem Name.bytes_of_toString_eq {n : Name} {s : String} (h : n.toString = s) :
    n.bytes = s.toByteArray.data.toList :=
  h ▸ (Name.toByteArray_toString n).symm

/-! ## Files -/

/-- A level, written by a literal. -/
inductive Level where
  /-- `0`. -/
  | zero
  deriving DecidableEq

/-- `n` or `n l`: a name, applied to a level or not. -/
structure Term where
  /-- The name `n`. -/
  name : Name
  /-- The level `l`, if any. -/
  level : Option Level
  deriving DecidableEq

/-- `c : T`: a constructor `c` and its type `T`. -/
structure Constructor where
  /-- The name `c` of the constructor. -/
  name : Name
  /-- The type `T`. -/
  type : Term

/-- `D : s :=`, then its constructors, one per line: the declaration of the data type `D` of the
sort `s`. -/
structure Declaration where
  /-- The name `D` that it declares. -/
  name : Name
  /-- The sort `s`. -/
  sort : Term
  /-- The constructors, in order. -/
  constructors : List Constructor

/-- `x : A := t`: the definition of the name `x`, of the type `A`, by the body `t`. -/
structure Definition where
  /-- The name `x` that it defines. -/
  name : Name
  /-- The type `A`. -/
  type : Term
  /-- The body `t`. -/
  body : Term

/-- An item of a file: the declaration of a data type or the definition of a constant. -/
inductive Item where
  /-- The declaration of a data type. -/
  | declaration (d : Declaration)
  /-- The definition of a constant. -/
  | definition (d : Definition)

/-- A file: its items, in order. -/
abbrev File : Type := List Item

/-- The names that an item introduces: the declared type and its constructors, in order, or the
defined constant. -/
def Item.names : Item → List Name
  | .declaration d => d.name :: d.constructors.map (·.name)
  | .definition d => [d.name]

/-- The names that the items of a file introduce, by their bytes, in order. -/
def File.names (file : File) : List (List UInt8) :=
  file.flatMap fun item => item.names.map (·.bytes)

/-! ## Printing -/

/-- The bytes of a level. -/
def Level.print : Level → List UInt8
  | .zero => ['0'.toUInt8]

/-- The bytes of a term: its name, then a space and its level, if any. -/
def Term.print (t : Term) : List UInt8 :=
  t.name.bytes ++ match t.level with
    | none => []
    | some l => ' '.toUInt8 :: l.print

/-- The bytes of a constructor, on a line of its own after two spaces and `|`. -/
def Constructor.print (c : Constructor) : List UInt8 :=
  [' ', ' ', '|', ' '].map Char.toUInt8 ++ c.name.bytes ++ [' ', ':', ' '].map Char.toUInt8 ++
    c.type.print ++ [10]

/-- The bytes of a declaration: its line, which ends with `:=`, then those of its constructors. -/
def Declaration.print (d : Declaration) : List UInt8 :=
  d.name.bytes ++ [' ', ':', ' '].map Char.toUInt8 ++ d.sort.print ++
    [' ', ':', '='].map Char.toUInt8 ++ [10] ++ (d.constructors.map Constructor.print).flatten

/-- The bytes of a definition, on a line of its own. -/
def Definition.print (d : Definition) : List UInt8 :=
  d.name.bytes ++ [' ', ':', ' '].map Char.toUInt8 ++ d.type.print ++
    [' ', ':', '=', ' '].map Char.toUInt8 ++ d.body.print ++ [10]

/-- The bytes of an item. -/
def Item.print : Item → List UInt8
  | .declaration d => d.print
  | .definition d => d.print

/-- The bytes of a file. -/
def File.print (file : File) : List UInt8 := (file.map Item.print).flatten

end SicFront
