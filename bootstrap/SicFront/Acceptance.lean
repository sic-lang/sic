module

public import Sic.Core.Ownership
public import Sic.Core.Typing
public import Sic.Core.Usage
public import SicFront.Checking
public import SicFront.Parsing
public import SicFront.Translation
import SicFront.Soundness

/-!
# Acceptance of a source file

This module defines the files that the front accepts, `Accepted`, as the bytes of a well-formed
file of declarations and definitions whose signature is well formed, well used and well owned, and
the front itself, `accepts`, which parses the bytes of a file and checks its items; `accepts_iff`
proves that the front decides `Accepted`, from the theorems of the parser and of the checker, and
from `accepted_iff`, by which the core accepts the signature of every well-formed file.
-/

@[expose] public section

namespace SicFront

open Sic.Core Sic.Grading

/-- The files that the front accepts: the bytes of a well-formed file whose signature, the entries
of its items, is well formed, well used and well owned at some ownership of each item.

The front is complete for the typing rules of the surface, which `File.WellFormed` holds: it accepts
every file that satisfies them and the other conditions of the surface.
No theorem states that these rules refuse only files whose translation the core refuses. -/
def Accepted (bytes : ByteArray) : Prop :=
  ∃ (file : File) (os : List Grade), file.print = bytes.toList ∧ os.length = file.length ∧
    file.WellFormed ∧ WfSig (file.signature os) ∧ UsageSig (file.signature os) ∧
      OwnershipSig (file.signature os)

/-- Runs the front on the bytes of a file: nothing when it accepts them, the first refusal
otherwise. -/
def accepts (bytes : ByteArray) : Except Refusal Unit := do
  let file ← parse bytes.toList
  file.check

/-- The files that the front accepts are the bytes of the well-formed files. -/
theorem accepted_iff {bytes : ByteArray} :
    Accepted bytes ↔ ∃ file : File, file.print = bytes.toList ∧ file.WellFormed :=
  ⟨fun ⟨file, _, hp, _, hw, _⟩ => ⟨file, hp, hw⟩,
    fun ⟨file, hp, hw⟩ => ⟨file, _, hp, List.length_map _, hw, hw.core⟩⟩

/-- The front accepts exactly the files of declarations of data types and definitions of constants,
each well formed, well used and well owned in the items above it. -/
theorem accepts_iff {bytes : ByteArray} : accepts bytes = .ok () ↔ Accepted bytes := by
  simp only [accepted_iff, ← File.check_eq_ok_iff, accepts, bind, Except.bind]
  cases h : parse bytes.toList with
  | error refusal =>
    refine ⟨nofun, fun ⟨file, hp, _⟩ => ?_⟩
    rw [parse_eq_ok_iff.2 hp] at h
    cases h
  | ok file =>
    refine ⟨fun hc => ⟨file, parse_eq_ok_iff.1 h, hc⟩, fun ⟨file', hp, hc⟩ => ?_⟩
    rw [parse_eq_ok_iff.2 hp] at h
    cases h
    exact hc

/-- The list of the bytes of a byte array is the list of its data. -/
theorem ByteArray.toList_eq_data_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  suffices ∀ i r, i ≤ bs.size → ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i by
    simpa [ByteArray.toList] using this 0 [] (Nat.zero_le _)
  intro i r hi
  fun_induction ByteArray.toList.loop bs i r with
  | case1 i r h ih =>
    have hd : i < bs.data.toList.length := by rw [Array.length_toList]; exact h
    rw [ih h, List.drop_eq_getElem_cons hd, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    congr 2
    simp only [ByteArray.get!, Array.getElem_toList]
    exact getElem!_pos bs.data i h
  | case2 i r h =>
    rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt h)]
    exact (List.append_nil _).symm

/-! ## Validation -/

/-- The front accepts the empty file. -/
theorem accepted_empty : Accepted ByteArray.empty :=
  accepted_iff.2 ⟨[], by simp [File.print, ByteArray.toList_empty], nofun⟩

/-- The front accepts a file without its last item when it accepts the file. -/
theorem Accepted.dropLast {file : File} (h : Accepted file.print.toByteArray) :
    Accepted (File.print file.dropLast).toByteArray := by
  simp only [accepted_iff, ByteArray.toList_eq_data_toList, List.toList_data_toByteArray] at h ⊢
  obtain ⟨file', hp, hw⟩ := h
  obtain rfl := File.print_injective hp
  exact ⟨file'.dropLast, rfl, List.dropLast_eq_take ▸ hw.take _⟩

end SicFront
