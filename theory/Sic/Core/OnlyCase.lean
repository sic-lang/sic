module

public import Sic.Core.Syntax
import Sic.Core.Syntax.Signature

/-!
# Only Case

This module defines the only case of a data type: the case, in its block, of its only constructor.
A recursor that erases its term runs on `↯`, which holds no constructor, so that the only case of
the type of this term gives the branch that it runs.
The recursor of the target language of annex 19 of RFC 36 holds it, and so does each place from
which the evaluation builds a recursor: the recursive result of a recursive field, for the type of
this field, and the shape of a motive, for the type of this motive.

The trial departs here from annex 14 of RFC 36, whose skeleton of a data type stands for a term on
which the recursor runs in place of the one that it erases: the only case is the case at the head of
this skeleton.

ADE erase the eliminations of the pairs and of the unit whose grade is erased by running their
branch on erased fields, in `Graded/Erasure/Extraction.agda`: each of these types has one
constructor and a recursor of its own, so that its branch needs no case.
-/

@[expose] public section

namespace Sic.Core

/-- The only case of the data type `D`, when the entry declares it with exactly one constructor. -/
def Entry.onlyCase (D : Name) : Entry → Option Nat :=
  Entry.lookup D fun decl =>
    (decl.dataTypes.find? (·.name == D)).bind fun T =>
      match T.constructors with
      | [con] => Entry.constructorCase D con.name (.typeDeclaration decl)
      | _ => none

/-- `ı`: the only case of the data type `D`, the case in its block of its only constructor, in the
last entry of the signature that declares `D`, and none when `D` has no constructor or several. -/
def Signature.onlyCase (sig : Signature) (D : Name) : Option Nat :=
  sig.findSome? (Entry.onlyCase D)

/-! ## Properties

In a signature whose names are distinct, a data type has an only case exactly when its declaration
gives it one constructor, and this case is the one that the erasure of this constructor keeps. -/

theorem Entry.onlyCase_of_not_mem {D : Name} :
    {e : Entry} → D ∉ e.names → Entry.onlyCase D e = none :=
  fun h => Entry.lookup_of_not_mem h

theorem Signature.Distinct.onlyCase_eq_some_iff {sig : Signature} (hd : sig.Distinct) {D : Name}
    {decl : TypeDeclaration} {T : DataType decl.sorts decl.grades decl.levels decl.scope}
    (h : sig.HasDataType D decl T) {i : Nat} :
    sig.onlyCase D = some i ↔
      ∃ con, T.constructors = [con] ∧ sig.constructorCase D con.name = some i := by
  simp only [hd.constructorCase h]
  obtain ⟨hm, hT, rfl⟩ := h
  unfold Signature.onlyCase Entry.onlyCase
  rw [hd.findSome?_lookup hm (TypeDeclaration.name_mem_names hT),
    List.find?_of_nodup_map (TypeDeclaration.dataTypes_nodup (hd.nodup hm)) hT, Option.bind_some]
  split
  · next con hc => simp [hc]
  · next hc => exact ⟨nofun, fun ⟨con, h, _⟩ => absurd h (hc con)⟩

theorem Signature.Distinct.onlyCase_of_constructors_eq {sig : Signature} (hd : sig.Distinct)
    {D : Name} {decl : TypeDeclaration}
    {T : DataType decl.sorts decl.grades decl.levels decl.scope} (h : sig.HasDataType D decl T)
    {con : Constructor decl.sorts decl.grades decl.levels decl.scope}
    (hc : T.constructors = [con]) : ∃ i, sig.onlyCase D = some i := by
  obtain ⟨i, hi⟩ := hd.constructorCase_of_mem h (hc ▸ List.mem_singleton_self con)
  exact ⟨i, (hd.onlyCase_eq_some_iff h).2 ⟨con, hc, hi⟩⟩

end Sic.Core
