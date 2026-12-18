module

public import SicFront.Refusal

/-!
# Parsing of a source file

This module defines the parser of the source files, from their bytes to their definitions or to the
first refusal, and proves it the inverse of their printing: `parse_eq_ok_iff`.
The printing is thus injective, `File.print_injective`, so that the grammar of a file is
unambiguous.

The parser reads tokens: a name, the longest that the bytes start with, a space, `:`, `:=`, a line
feed, or a single byte of any other kind.
A refusal points to the first token that the grammar does not allow where it is, or to the end of
the file, and its kind says what the grammar allows there.
Each step of the parser takes the bytes that remain, and fails with the kind of its refusal and the
bytes from the token at fault on, whose offset `parse` computes.
-/

@[expose] public section

namespace SicFront

namespace Parsing

/-- The failure of a step of the parser: the kind of its refusal, and the bytes from the token at
fault on. -/
abbrev Failure : Type := Refusal.Kind × List UInt8

/-- The name that starts `bytes`, the longest, and the bytes after it, or the failure `kind` when no
name starts them. -/
def name (kind : Refusal.Kind) : List UInt8 → Except Failure (Name × List UInt8)
  | b :: bs =>
    if h : IsNameStart b then
      .ok (⟨b :: bs.takeWhile (fun c => decide (IsNameRest c)),
        b, _, rfl, h, fun _ h' => of_decide_eq_true
          (List.all_eq_true.mp (List.all_takeWhile (p := fun c => decide (IsNameRest c))) _ h')⟩,
        bs.dropWhile (fun c => decide (IsNameRest c)))
    else .error (kind, b :: bs)
  | [] => .error (kind, [])

/-- The bytes after the space that starts `bytes`. -/
def space : List UInt8 → Except Failure (List UInt8)
  | 32 :: bytes => .ok bytes
  | bytes => .error (.expectedSpace, bytes)

/-- The bytes after the token `:` that starts `bytes`, which `=` does not follow. -/
def colon : List UInt8 → Except Failure (List UInt8)
  | 58 :: 61 :: bytes => .error (.expectedColon, 58 :: 61 :: bytes)
  | 58 :: bytes => .ok bytes
  | bytes => .error (.expectedColon, bytes)

/-- The bytes after the token `:=` that starts `bytes`. -/
def colonEquals : List UInt8 → Except Failure (List UInt8)
  | 58 :: 61 :: bytes => .ok bytes
  | bytes => .error (.expectedColonEquals, bytes)

/-- The bytes after the line feed that starts `bytes`. -/
def lineFeed : List UInt8 → Except Failure (List UInt8)
  | 10 :: bytes => .ok bytes
  | bytes => .error (.expectedLineFeed, bytes)

/-- The definition that starts `bytes` and the bytes after it, or the first failure. -/
def definition (bytes : List UInt8) : Except Failure (Definition × List UInt8) := do
  let (name, bytes) ← Parsing.name .expectedNameOrEnd bytes
  let bytes ← space bytes
  let bytes ← colon bytes
  let bytes ← space bytes
  let (type, bytes) ← Parsing.name .expectedName bytes
  let bytes ← space bytes
  let bytes ← colonEquals bytes
  let bytes ← space bytes
  let (body, bytes) ← Parsing.name .expectedName bytes
  let bytes ← lineFeed bytes
  return ({ name, type, body }, bytes)

/-- A name that `name` reads is the start of the bytes. -/
theorem name_eq_ok {kind : Refusal.Kind} {bytes rest : List UInt8} {n : Name}
    (h : name kind bytes = .ok (n, rest)) : n.bytes ++ rest = bytes := by
  match bytes with
  | [] => simp [name] at h
  | b :: bs =>
    by_cases hb : IsNameStart b
    · simp only [name, hb, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [name, hb] at h

/-- `name` reads a name followed by a byte that does not continue it. -/
theorem name_append (kind : Refusal.Kind) (n : Name) {b : UInt8} (bs : List UInt8)
    (h : ¬ IsNameRest b) : name kind (n.bytes ++ b :: bs) = .ok (n, b :: bs) := by
  obtain ⟨bytes, c, cs, rfl, hc, hcs⟩ := n
  have hcs' : ∀ c ∈ cs, decide (IsNameRest c) = true := by simpa using hcs
  simp [name, hc, h, List.takeWhile_append_of_pos hcs', List.dropWhile_append_of_pos hcs']

/-- A step that succeeds is followed by the steps after it. -/
theorem bind_eq_ok {α β : Type} {x : Except Failure α} {f : α → Except Failure β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- A space that `space` reads is the start of the bytes. -/
theorem space_eq_ok {bytes rest : List UInt8} (h : space bytes = .ok rest) :
    32 :: rest = bytes := by
  unfold space at h
  split at h <;> simp_all

/-- A token `:` that `colon` reads is the start of the bytes. -/
theorem colon_eq_ok {bytes rest : List UInt8} (h : colon bytes = .ok rest) :
    58 :: rest = bytes := by
  unfold colon at h
  split at h <;> simp_all

/-- A token `:=` that `colonEquals` reads is the start of the bytes. -/
theorem colonEquals_eq_ok {bytes rest : List UInt8} (h : colonEquals bytes = .ok rest) :
    58 :: 61 :: rest = bytes := by
  unfold colonEquals at h
  split at h <;> simp_all

/-- A line feed that `lineFeed` reads is the start of the bytes. -/
theorem lineFeed_eq_ok {bytes rest : List UInt8} (h : lineFeed bytes = .ok rest) :
    10 :: rest = bytes := by
  unfold lineFeed at h
  split at h <;> simp_all

/-- The bytes of a printed definition, its separators written out. -/
theorem print_eq (d : Definition) :
    d.print = d.name.bytes ++ 32 :: 58 :: 32 :: d.type.bytes ++ 32 :: 58 :: 61 :: 32 ::
      d.body.bytes ++ [10] := by
  have colon : [' ', ':', ' '].map Char.toUInt8 = [32, 58, 32] := rfl
  have colonEquals : [' ', ':', '=', ' '].map Char.toUInt8 = [32, 58, 61, 32] := rfl
  rw [Definition.print, colon, colonEquals]
  simp

/-- A definition that `definition` reads is the start of the bytes. -/
theorem definition_eq_ok {bytes rest : List UInt8} {d : Definition}
    (h : definition bytes = .ok (d, rest)) : d.print ++ rest = bytes := by
  simp only [definition, bind_eq_ok] at h
  obtain ⟨⟨name, b₁⟩, h₁, b₂, h₂, b₃, h₃, b₄, h₄, ⟨type, b₅⟩, h₅, b₆, h₆, b₇, h₇, b₈, h₈,
    ⟨body, b₉⟩, h₉, b₁₀, h₁₀, h⟩ := h
  cases h
  dsimp only at h₂ h₆ h₁₀ ⊢
  rw [← name_eq_ok h₁, ← space_eq_ok h₂, ← colon_eq_ok h₃, ← space_eq_ok h₄, ← name_eq_ok h₅,
    ← space_eq_ok h₆, ← colonEquals_eq_ok h₇, ← space_eq_ok h₈, ← name_eq_ok h₉,
    ← lineFeed_eq_ok h₁₀, print_eq]
  simp

/-- `definition` reads a printed definition. -/
theorem definition_print_append (d : Definition) (rest : List UInt8) :
    definition (d.print ++ rest) = .ok (d, rest) := by
  have space : ¬ IsNameRest 32 := by decide
  have lineFeed : ¬ IsNameRest 10 := by decide
  rw [print_eq]
  simp [definition, name_append (h := space), name_append (h := lineFeed), bind, Except.bind,
    Parsing.space, colon, colonEquals, Parsing.lineFeed]
  rfl

/-- `definition` reads at least one byte. -/
theorem definition_length_lt {bytes rest : List UInt8} {d : Definition}
    (h : definition bytes = .ok (d, rest)) : rest.length < bytes.length := by
  rw [← definition_eq_ok h, List.length_append, print_eq]
  simp only [List.length_append, List.length_cons]
  omega

/-- The definitions that `bytes` hold, from the start of a line to the end of the file, or the first
failure. -/
def file (bytes : List UInt8) : Except Failure File :=
  if bytes.isEmpty then .ok []
  else
    match h : definition bytes with
    | .ok (d, rest) =>
      have : rest.length < bytes.length := definition_length_lt h
      (d :: ·) <$> file rest
    | .error failure => .error failure
termination_by bytes.length

/-- The definitions that `file` reads are printed as the bytes. -/
theorem file_eq_ok {bytes : List UInt8} {f : File} (h : file bytes = .ok f) : f.print = bytes := by
  fun_induction file generalizing f with
  | case1 bytes hempty =>
    cases h
    simp_all [File.print]
  | case2 bytes _ d rest hd _ ih =>
    cases hrest : file rest with
    | error => simp [hrest, Functor.map, Except.map] at h
    | ok f' =>
      simp only [hrest, Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      simp [File.print, ← definition_eq_ok hd, ← ih hrest]
  | case3 => simp_all

/-- `file` reads a printed file. -/
theorem file_print (f : File) : file f.print = .ok f := by
  induction f with
  | nil => rw [file]; rfl
  | cons d f ih =>
    have hne : (d.print ++ File.print f).isEmpty = false := by simp [print_eq]
    rw [show File.print (d :: f) = d.print ++ File.print f from rfl, file]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    split <;> rename_i h <;> rw [definition_print_append] at h <;> cases h
    simp [ih, Functor.map, Except.map]

end Parsing

/-- The definitions of a source file, given its bytes, or the first refusal. -/
def parse (bytes : List UInt8) : Except Refusal File :=
  (Parsing.file bytes).mapError fun (kind, rest) => ⟨kind, bytes.length - rest.length⟩

/-- The parser is the inverse of the printing: it reads exactly the printed files, each as the file
that it prints. -/
theorem parse_eq_ok_iff {bytes : List UInt8} {file : File} :
    parse bytes = .ok file ↔ file.print = bytes := by
  constructor
  · intro h
    apply Parsing.file_eq_ok
    cases hfile : Parsing.file bytes <;> simp_all [parse, Except.mapError]
  · rintro rfl
    simp [parse, Parsing.file_print, Except.mapError]

/-- Two files that print the same bytes are the same: the grammar is unambiguous. -/
theorem File.print_injective : Function.Injective File.print := by
  intro f₁ f₂ h
  simpa using (parse_eq_ok_iff.mpr rfl).symm.trans (parse_eq_ok_iff.mpr h.symm)

end SicFront
