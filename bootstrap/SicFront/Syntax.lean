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
