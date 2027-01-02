module

public import SicFront.Prelude

/-!
# Refusals of a source file

This module defines why the front refuses a source file and where: the kind of the refusal, with the
names that it quotes, and the offset of its byte in the file.
Its message and the line and the column of its offset are functions of the refusal and of the bytes
of the file, which the command line only prints.
A message speaks of the names, the terms, the types, the constructors, the levels, the sorts and the
prelude of the file, and quotes each name and each term between backquotes, as the file writes it.
-/

@[expose] public section

namespace SicFront

/-- Why the front refuses a source file. -/
inductive Refusal.Kind where
  /-- At the start of the file, no name starts and the file does not end. -/
  | expectedNameOrEnd
  /-- At the start of a line after another, neither a space nor a name starts and the file does not
  end. -/
  | expectedSpaceNameOrEnd
  /-- After a name of a line or a token that a space follows in the layout, no space follows. -/
  | expectedSpace
  /-- After the space that follows the name of an item or of a constructor, no `:` follows. -/
  | expectedColon
  /-- After the space that follows the level of the type of an item, no `:=` follows. -/
  | expectedColonEquals
  /-- After the space that follows the name of the type of an item, neither `0` nor
  `:=` follows. -/
  | expectedZeroOrColonEquals
  /-- After the space that follows the name of a term at the end of a line, no `0` follows. -/
  | expectedZero
  /-- After the two spaces that start a constructor, no `|` follows. -/
  | expectedBar
  /-- After a space that follows `:`, `:=` or `|`, no name starts. -/
  | expectedName
  /-- After the name of a term at the end of a line, neither a space nor a line feed follows. -/
  | expectedSpaceOrLineFeed
  /-- After the level of a term at the end of a line, no line feed follows. -/
  | expectedLineFeed
  /-- A term whose name neither the prelude nor an item above introduces. -/
  | notDefinedAbove (name : Name)
  /-- A name that an item introduces is introduced above or earlier in the item. -/
  | alreadyDefined (name : Name)
  /-- A name that an item introduces is a name of the prelude. -/
  | definedByPrelude (name : Name)
  /-- A term whose name needs a level is not applied to one. -/
  | needsLevel (name : Name)
  /-- A term whose name takes no level is applied to one. -/
  | takesNoLevel (name : Name)
  /-- Constructors follow the line of an item whose body has another name than `data`. -/
  | constructorsWithoutData (body : Term)
  /-- The sort of a declaration stands for no universe. -/
  | notASort (sort : Term)
  /-- The type of a constructor is not the name of its declaration. -/
  | notTheDeclaredType (type : Term) (declared : Name)
  /-- The type of a definition stands for a universe. -/
  | notADataType (type : Term)
  /-- The type of a definition is not a declared type. -/
  | notAType (type : Term)
  /-- The body of a definition is not a term of its type. -/
  | notATermOfType (body type : Term)

/-- A refusal of a source file: why, and where. -/
structure Refusal where
  /-- Why the front refuses the file. -/
  kind : Refusal.Kind
  /-- The offset in the bytes of the file of the first byte at fault, or their length when the
  fault is their end. -/
  offset : Nat

/-- The name `n` between backquotes. -/
def Name.quote (n : Name) : String := s!"`{n.toString}`"

/-- The term `t` between backquotes, as the file writes it. -/
def Term.quote (t : Term) : String :=
  match t.level with
  | none => t.name.quote
  | some .zero => s!"`{t.name.toString} 0`"

/-- The message of a refusal. -/
def Refusal.message (refusal : Refusal) : String :=
  match refusal.kind with
  | .expectedNameOrEnd => "expected a name or the end of the file"
  | .expectedSpaceNameOrEnd => "expected a space, a name or the end of the file"
  | .expectedSpace => "expected a space"
  | .expectedColon => "expected `:`"
  | .expectedColonEquals => "expected `:=`"
  | .expectedZeroOrColonEquals => "expected `0` or `:=`"
  | .expectedZero => "expected `0`"
  | .expectedBar => "expected `|`"
  | .expectedName => "expected a name"
  | .expectedSpaceOrLineFeed => "expected a space or a line feed"
  | .expectedLineFeed => "expected a line feed"
  | .notDefinedAbove name => s!"{name.quote} is not defined above"
  | .alreadyDefined name => s!"{name.quote} is already defined"
  | .definedByPrelude name => s!"{name.quote} is already defined by the prelude"
  | .needsLevel name => s!"{name.quote} needs a level"
  | .takesNoLevel name => s!"{name.quote} takes no level"
  | .constructorsWithoutData body =>
    s!"constructors follow {body.quote}, which is not {Prelude.data.quote}"
  | .notASort sort => s!"{sort.quote} is not a sort"
  | .notTheDeclaredType type declared => s!"{type.quote} is not the declared type {declared.quote}"
  | .notADataType type => s!"{type.quote} is not a data type"
  | .notAType type => s!"{type.quote} is not a type"
  | .notATermOfType body type => s!"{body.quote} is not a term of the type {type.quote}"

/-- The line of the byte at `offset` in `bytes`, counted from 1. -/
def line (bytes : List UInt8) (offset : Nat) : Nat :=
  (bytes.take offset).count 10 + 1

/-- The column of the byte at `offset` in `bytes`, counted from 1, a column being a byte. -/
def column (bytes : List UInt8) (offset : Nat) : Nat :=
  ((bytes.take offset).reverse.takeWhile (· != 10)).length + 1

end SicFront
