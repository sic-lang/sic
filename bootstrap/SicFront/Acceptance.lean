module

/-! # Acceptance of a source file -/

@[expose] public section

namespace SicFront

/-- Whether the front accepts a source file, given its bytes. -/
def accepts (bytes : ByteArray) : Bool :=
  bytes.isEmpty

/-- The front accepts exactly the empty file. -/
theorem accepts_iff {bytes : ByteArray} : accepts bytes = true ↔ bytes = ByteArray.empty := by
  simp [accepts, ByteArray.isEmpty, ByteArray.size_eq_zero_iff]

end SicFront
