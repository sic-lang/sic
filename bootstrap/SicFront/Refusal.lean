module

public import SicFront.Syntax

/-!
# Refusals of a source file

This module defines why the front refuses a source file and where: the kind of the refusal, with the
names that it quotes, and the offset of its byte in the file.
Its message and the line and the column of its offset are functions of the refusal and of the bytes
of the file, which the command line only prints.
A message speaks of the names, the definitions, the types, the terms and the prelude of the file,
and quotes each name between backquotes.
-/

@[expose] public section

namespace SicFront

/-- Why the front refuses a source file. -/
inductive Refusal.Kind where
  /-- At the start of a line, no name starts and the file does not end. -/
  | expectedNameOrEnd
  /-- After the defined name, the type, `:` or `:=`, no space follows. -/
  | expectedSpace
  /-- After the space that follows the defined name, no `:` follows. -/
  | expectedColon
  /-- After the space that follows the type, no `:=` follows. -/
  | expectedColonEquals
  /-- After the space that follows `:` or `:=`, no name starts. -/
  | expectedName
  /-- After the body, no line feed follows. -/
  | expectedLineFeed
  /-- The type or the body is a name that neither the prelude nor a definition above defines. -/
  | notDefinedAbove (name : Name)
  /-- The defined name is defined by a definition above. -/
  | alreadyDefined (name : Name)
  /-- The defined name is defined by the prelude. -/
  | definedByPrelude (name : Name)
  /-- The type is a name that is not a type. -/
  | notAType (type : Name)
  /-- The body is a name that is not a term of the type. -/
  | notATermOfType (body type : Name)

/-- A refusal of a source file: why, and where. -/
structure Refusal where
  /-- Why the front refuses the file. -/
  kind : Refusal.Kind
  /-- The offset in the bytes of the file of the first byte at fault, or their length when the
  fault is their end. -/
  offset : Nat

/-- The name `n` between backquotes. -/
def Name.quote (n : Name) : String := s!"`{n.toString}`"

/-- The message of a refusal. -/
def Refusal.message (refusal : Refusal) : String :=
  match refusal.kind with
  | .expectedNameOrEnd => "expected a name or the end of the file"
  | .expectedSpace => "expected a space"
  | .expectedColon => "expected `:`"
  | .expectedColonEquals => "expected `:=`"
  | .expectedName => "expected a name"
  | .expectedLineFeed => "expected a line feed"
  | .notDefinedAbove name => s!"{name.quote} is not defined above"
  | .alreadyDefined name => s!"{name.quote} is already defined"
  | .definedByPrelude name => s!"{name.quote} is already defined by the prelude"
  | .notAType type => s!"{type.quote} is not a type"
  | .notATermOfType body type => s!"{body.quote} is not a term of the type {type.quote}"

/-- The line of the byte at `offset` in `bytes`, counted from 1. -/
def line (bytes : List UInt8) (offset : Nat) : Nat :=
  (bytes.take offset).count 10 + 1

/-- The column of the byte at `offset` in `bytes`, counted from 1, a column being a byte. -/
def column (bytes : List UInt8) (offset : Nat) : Nat :=
  ((bytes.take offset).reverse.takeWhile (· != 10)).length + 1

end SicFront
