module

public import Sic.Core.Typing
public import SicFront.Translation
import Sic.Core.Canonicity
import Sic.Core.Typing.Presuppositions
import SicFront.Soundness.Declaration
import SicFront.Soundness.Signature

/-!
# Canonicity of the closed terms

This module supports `SicFront/Checking.lean` with the refutations by the canonicity of the closed
terms: a term of a declared type is no type, and is a term of no other declared type.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-- A closed term of the instance of a declaration in the signature of a file computes to one of
its constructors, under the interpretation of the constant declarations of the signature, which
holds none. -/
private theorem File.computes_ctor {file : File} {os : List Grade}
    (hos : os.length = file.length) {d : Item}
    (hd : .typeDeclaration d.typeDeclaration ∈ file.signature os) {t : Sic.Core.Term 0 []}
    (ht : HasType (file.signature os) .empty t (.inst d.name.toCore [] [] [] .nil)) :
    ValidInterpretation (fun _ _ => .sort ⟨.type, .zero⟩) (file.signature os) ∧
      ∃ c ∈ d.constructors, ∃ (qs : List Quality) (ls : List (Sic.Core.Level 0)) (ps : List Grade)
        (Δ : Scope) (as : InstanceArgs 0 [] Δ) (ts : Terms 0 []),
        Computesι (file.signature os) (fun _ _ => .sort ⟨.type, .zero⟩) (t.atLevels Fin.elim0)
          (.ctor d.name.toCore qs ls ps as c.name.toCore ts) := by
  have hι : ValidInterpretation (fun _ _ => .sort ⟨.type, .zero⟩) (file.signature os) :=
    fun c h => absurd h (File.not_mem_signature_constantDeclaration hos c)
  obtain ⟨c, hc, h⟩ := ht.computes_ctor hι (Item.hasDataType hd) (η := Fin.elim0)
    (Whnf.inst ..).computes (Item.asMany d) (by rw [Item.asMany_sort])
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 (show _ ∈ d.constructors.map Constructor.toCore from hc)
  exact ⟨hι, c', hc', h⟩

/-- No closed term of the instance of a declaration is a type, in the signature of a file: by the
canonicity of the closed terms, it computes to a constructor, and a term of a sort to none. -/
theorem File.not_hasType_inst_sort {file : File} {os : List Grade} (hos : os.length = file.length)
    {d : Item} (hd : .typeDeclaration d.typeDeclaration ∈ file.signature os)
    {t : Sic.Core.Term 0 []} {κ : Universe 0}
    (ht : HasType (file.signature os) .empty t (.inst d.name.toCore [] [] [] .nil))
    (hκ : HasType (file.signature os) .empty t (.sort κ)) : False := by
  obtain ⟨hι, _, _, _, _, _, _, _, _, hc⟩ := File.computes_ctor hos hd ht
  exact hκ.not_computes_ctor hι (Whnf.sort _).computes hc

/-- A closed term of the instances of two declarations, in the signature of a file, is a term of
the same declared type: by the canonicity of the closed terms, it computes to a constructor of
each. -/
theorem File.name_eq_of_hasType {file : File} {os : List Grade} (hos : os.length = file.length)
    (hsig : WfSig (file.signature os)) {d d' : Item}
    (hd : .typeDeclaration d.typeDeclaration ∈ file.signature os)
    (hd' : .typeDeclaration d'.typeDeclaration ∈ file.signature os) {t : Sic.Core.Term 0 []}
    (ht : HasType (file.signature os) .empty t (.inst d.name.toCore [] [] [] .nil))
    (ht' : HasType (file.signature os) .empty t (.inst d'.name.toCore [] [] [] .nil)) :
    d.name = d'.name := by
  obtain ⟨-, _, _, _, _, _, _, _, _, hc⟩ := File.computes_ctor hos hd ht
  obtain ⟨-, _, _, _, _, _, _, _, _, hc'⟩ := File.computes_ctor hos hd' ht'
  have he := Computesι.det hsig.distinct hc hc'
  exact Name.toCore_injective (Sic.Core.Term.ctor.inj he).2.1

end SicFront
