module

public import Sic.Core.Syntax

/-!
# Skeletons

This module defines the skeleton of a data type of annex 14, on whose term the erasure of a recursor
runs when its term is erased.
The definitions are those of RFC 36, with the skeletons, for which the only cases of
`Sic/Core/OnlyCase.lean` stand in the trial.
-/

@[expose] public section

namespace Sic.Core.Skeletal

open Sic.Grading

/-- `Z`: a skeleton, on which a recursor runs when it erases its term: nothing, or the constructor
of a case applied to a skeleton for each of its fields.
RFC: `\mathsf{syntax}_Z` -/
inductive Skeleton : Type where
  /-- `□`. -/
  | empty : Skeleton
  /-- `c_i⟨Z₁, …, Z_a⟩`. -/
  | ctor (case : Nat) (fields : List Skeleton) : Skeleton

/-- The skeleton of a data type of the block of the type declaration `decl`, at the instance `I`,
within a depth. -/
def TypeDeclaration.skeleton (decl : TypeDeclaration) (I : Instance decl.sorts decl.grades) :
    Nat → Name → Skeleton
  | 0, _ => .empty
  | d + 1, D =>
    match decl.dataTypes.find? (·.name == D) with
    | some T =>
      match T.constructors with
      | [con] =>
        match decl.cases.findIdx? (fun x => x.2.1.name == D && x.2.2.name == con.name) with
        | some i => .ctor i (((con.fields I).recursion decl.names).map fun
            | some D' => TypeDeclaration.skeleton decl I d D'
            | none => .empty)
        | none => .empty
      | _ => .empty
    | none => .empty

/-- The skeleton of the data type `D` at the instance of the qualities `qs` and of the grades `ps`,
within the depth of the number of the types of its block, when the entry declares it. -/
def Entry.skeleton (D : Name) (qs : List Quality) (ps : List Grade) :
    Entry → Option Skeleton :=
  Entry.lookup D fun decl =>
    if hqp : Instance.AsMany decl.sorts decl.grades qs ps then
      (decl.dataTypes.find? (·.name == D)).map fun _ =>
        TypeDeclaration.skeleton decl hqp.inst decl.names.length D
    else none

/-- The skeleton of the data type `D` at the instance of the qualities `qs` and of the grades `ps`,
in the last entry of the signature that declares it, on which a recursor runs when it erases its
term.
When the type is one of a universe, each type of its block has one constructor at most and the
constant declarations of the signature have a meaning, the recursor evaluates on the skeleton to a
value of this recursor on any closed term of the type.
The depth of the number of the types of the block ends the construction on a type that comes back
below itself along the recursive fields of constructors that are each the only one of their type.
RFC: `\mathsf{skeleton}_D` -/
def Signature.skeleton (sig : Signature) (D : Name) (qs : List Quality)
    (ps : List Grade) : Skeleton :=
  (sig.findSome? (Entry.skeleton D qs ps)).getD .empty

end Sic.Core.Skeletal
