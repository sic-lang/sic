module

public import SicFront.Refusal

/-!
# Parsing of a source file

This module defines the parser of the source files, from their bytes to their items or to the first
refusal, and proves it the inverse of their printing: `parse_eq_ok_iff`.
The printing is thus injective, `File.print_injective`, so that the grammar of a file is
unambiguous.

The parser reads tokens: a name, the longest that the bytes start with, a space, `:`, `:=`, `|`,
the level `0`, a line feed, or a single byte of any other kind.
It decides each choice of the grammar from one byte: after the name of a term, a space and `0`
start a level; after `:=`, a line feed starts the constructors of a declaration and a space the
body of a definition; at the start of a line after a declaration or a constructor, a space starts a
constructor.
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

/-- The bytes after the token `|` that starts `bytes`. -/
def bar : List UInt8 → Except Failure (List UInt8)
  | 124 :: bytes => .ok bytes
  | bytes => .error (.expectedBar, bytes)

/-- The level of the type or the sort of a line, after the space that follows its name, and the
bytes after the `:=` that ends the term. -/
def headLevel : List UInt8 → Except Failure (Option Level × List UInt8)
  | 48 :: bytes => do
    let bytes ← space bytes
    let bytes ← colonEquals bytes
    return (some .zero, bytes)
  | 58 :: 61 :: bytes => .ok (none, bytes)
  | bytes => .error (.expectedZeroOrColonEquals, bytes)

/-- The level of a term at the end of a line, after its name, and the bytes after the line feed
that ends the line. -/
def lineLevel : List UInt8 → Except Failure (Option Level × List UInt8)
  | 10 :: bytes => .ok (none, bytes)
  | 32 :: 48 :: bytes => do
    let bytes ← lineFeed bytes
    return (some .zero, bytes)
  | 32 :: bytes => .error (.expectedZero, bytes)
  | bytes => .error (.expectedSpaceOrLineFeed, bytes)

/-- The type or the sort that starts `bytes`, and the bytes after the ` :=` that follows it. -/
def headTerm (bytes : List UInt8) : Except Failure (Term × List UInt8) := do
  let (name, bytes) ← Parsing.name .expectedName bytes
  let bytes ← space bytes
  let (level, bytes) ← headLevel bytes
  return ({ name, level }, bytes)

/-- The term at the end of a line that starts `bytes`, and the bytes after the line feed that ends
the line. -/
def lineTerm (bytes : List UInt8) : Except Failure (Term × List UInt8) := do
  let (name, bytes) ← Parsing.name .expectedName bytes
  let (level, bytes) ← lineLevel bytes
  return ({ name, level }, bytes)

/-- The head `x : A :=` that starts `bytes`, whose name is refused with `kind` when none starts
them, and the bytes after it. -/
def head (kind : Refusal.Kind) (bytes : List UInt8) : Except Failure ((Name × Term) × List UInt8) :=
  do
  let (name, bytes) ← Parsing.name kind bytes
  let bytes ← space bytes
  let bytes ← colon bytes
  let bytes ← space bytes
  let (type, bytes) ← headTerm bytes
  return ((name, type), bytes)

/-- The constructor line that starts `bytes` and the bytes after it, or the first failure. -/
def constructor (bytes : List UInt8) : Except Failure (Constructor × List UInt8) := do
  let bytes ← space bytes
  let bytes ← space bytes
  let bytes ← bar bytes
  let bytes ← space bytes
  let (name, bytes) ← Parsing.name .expectedName bytes
  let bytes ← space bytes
  let bytes ← colon bytes
  let bytes ← space bytes
  let (type, bytes) ← lineTerm bytes
  return ({ name, type }, bytes)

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

/-- A token `|` that `bar` reads is the start of the bytes. -/
theorem bar_eq_ok {bytes rest : List UInt8} (h : bar bytes = .ok rest) :
    124 :: rest = bytes := by
  unfold bar at h
  split at h <;> simp_all

/-- The bytes of the level `0`. -/
theorem Level.print_zero : Level.print .zero = [48] := rfl

/-- The bytes of a level after the name of a term: nothing, or a space and the level. -/
def levelPrint : Option Level → List UInt8
  | none => []
  | some l => 32 :: l.print

/-- The bytes of a term are those of its name, then those of its level. -/
theorem Term.print_eq (t : Term) : t.print = t.name.bytes ++ levelPrint t.level := by
  obtain ⟨_, _ | _⟩ := t <;> rfl

/-- A level that `headLevel` reads, then ` :=`, is the start of the bytes after a space. -/
theorem headLevel_eq_ok {bytes rest : List UInt8} {l : Option Level}
    (h : headLevel bytes = .ok (l, rest)) :
    levelPrint l ++ 32 :: 58 :: 61 :: rest = 32 :: bytes := by
  unfold headLevel at h
  split at h
  · simp only [bind_eq_ok] at h
    obtain ⟨b₁, h₁, b₂, h₂, h⟩ := h
    cases h
    rw [← space_eq_ok h₁, ← colonEquals_eq_ok h₂]
    rfl
  · cases h
    rfl
  · cases h

/-- `headLevel` reads the level of a head, after its space. -/
theorem headLevel_print_append (l : Option Level) (rest : List UInt8) :
    ∃ bytes, levelPrint l ++ 32 :: 58 :: 61 :: rest = 32 :: bytes ∧
      headLevel bytes = .ok (l, rest) := by
  rcases l with _ | ⟨⟨⟩⟩ <;> exact ⟨_, rfl, rfl⟩

/-- A level that `lineLevel` reads, then a line feed, is the start of the bytes. -/
theorem lineLevel_eq_ok {bytes rest : List UInt8} {l : Option Level}
    (h : lineLevel bytes = .ok (l, rest)) : levelPrint l ++ 10 :: rest = bytes := by
  unfold lineLevel at h
  split at h
  · cases h
    rfl
  · simp only [bind_eq_ok] at h
    obtain ⟨b₁, h₁, h⟩ := h
    cases h
    rw [← lineFeed_eq_ok h₁]
    rfl
  · cases h
  · cases h

/-- `lineLevel` reads the level of a term at the end of a line. -/
theorem lineLevel_print_append (l : Option Level) (rest : List UInt8) :
    lineLevel (levelPrint l ++ 10 :: rest) = .ok (l, rest) := by
  rcases l with _ | ⟨⟨⟩⟩ <;> rfl

/-- A term that `headTerm` reads, then ` :=`, is the start of the bytes. -/
theorem headTerm_eq_ok {bytes rest : List UInt8} {t : Term}
    (h : headTerm bytes = .ok (t, rest)) : t.print ++ 32 :: 58 :: 61 :: rest = bytes := by
  simp only [headTerm, bind_eq_ok] at h
  obtain ⟨⟨name, b₁⟩, h₁, b₂, h₂, ⟨level, b₃⟩, h₃, h⟩ := h
  cases h
  rw [Term.print_eq, List.append_assoc, headLevel_eq_ok h₃, space_eq_ok h₂, name_eq_ok h₁]

/-- `name` reads a name followed by a space. -/
theorem name_append_space (kind : Refusal.Kind) (n : Name) (bs : List UInt8) :
    name kind (n.bytes ++ 32 :: bs) = .ok (n, 32 :: bs) :=
  name_append kind n bs (by decide)

/-- `name` reads a name followed by a line feed. -/
theorem name_append_lineFeed (kind : Refusal.Kind) (n : Name) (bs : List UInt8) :
    name kind (n.bytes ++ 10 :: bs) = .ok (n, 10 :: bs) :=
  name_append kind n bs (by decide)

/-- `headTerm` reads a printed term followed by ` :=`. -/
theorem headTerm_print_append (t : Term) (rest : List UInt8) :
    headTerm (t.print ++ 32 :: 58 :: 61 :: rest) = .ok (t, rest) := by
  obtain ⟨bytes, he, hl⟩ := headLevel_print_append t.level rest
  rw [Term.print_eq, List.append_assoc, he]
  simp [headTerm, name_append_space, bind, Except.bind, space, hl, pure, Except.pure]

/-- A term that `lineTerm` reads, then a line feed, is the start of the bytes. -/
theorem lineTerm_eq_ok {bytes rest : List UInt8} {t : Term}
    (h : lineTerm bytes = .ok (t, rest)) : t.print ++ 10 :: rest = bytes := by
  simp only [lineTerm, bind_eq_ok] at h
  obtain ⟨⟨name, b₁⟩, h₁, ⟨level, b₂⟩, h₂, h⟩ := h
  cases h
  rw [Term.print_eq, List.append_assoc, lineLevel_eq_ok h₂, name_eq_ok h₁]

/-- `lineTerm` reads a printed term at the end of a line. -/
theorem lineTerm_print_append (t : Term) (rest : List UInt8) :
    lineTerm (t.print ++ 10 :: rest) = .ok (t, rest) := by
  rw [Term.print_eq, List.append_assoc]
  rcases t with ⟨n, _ | ⟨⟨⟩⟩⟩
  · simp [lineTerm, levelPrint, name_append_lineFeed, bind, Except.bind, lineLevel, pure,
      Except.pure]
  · simp [lineTerm, levelPrint, name_append_space, bind, Except.bind, lineLevel, lineFeed,
      Level.print_zero, pure, Except.pure]

/-- The bytes of a printed constructor, its separators written out. -/
theorem Constructor.print_eq (c : Constructor) :
    c.print = 32 :: 32 :: 124 :: 32 :: c.name.bytes ++ 32 :: 58 :: 32 :: c.type.print ++ [10] := by
  have bar : [' ', ' ', '|', ' '].map Char.toUInt8 = [32, 32, 124, 32] := rfl
  have colon : [' ', ':', ' '].map Char.toUInt8 = [32, 58, 32] := rfl
  rw [Constructor.print, bar, colon]
  simp

/-- A constructor that `constructor` reads is the start of the bytes. -/
theorem constructor_eq_ok {bytes rest : List UInt8} {c : Constructor}
    (h : constructor bytes = .ok (c, rest)) : c.print ++ rest = bytes := by
  simp only [constructor, bind_eq_ok] at h
  obtain ⟨b₁, h₁, b₂, h₂, b₃, h₃, b₄, h₄, ⟨name, b₅⟩, h₅, b₆, h₆, b₇, h₇, b₈, h₈, ⟨type, b₉⟩, h₉,
    h⟩ := h
  cases h
  dsimp only at *
  rw [← space_eq_ok h₁, ← space_eq_ok h₂, ← bar_eq_ok h₃, ← space_eq_ok h₄, ← name_eq_ok h₅,
    ← space_eq_ok h₆, ← colon_eq_ok h₇, ← space_eq_ok h₈, ← lineTerm_eq_ok h₉,
    Constructor.print_eq]
  simp

/-- `constructor` reads a printed constructor. -/
theorem constructor_print_append (c : Constructor) (rest : List UInt8) :
    constructor (c.print ++ rest) = .ok (c, rest) := by
  rw [Constructor.print_eq]
  simp [constructor, name_append_space, bind, Except.bind, space, bar, colon,
    lineTerm_print_append, pure, Except.pure]

/-- `constructor` reads at least one byte. -/
theorem constructor_length_lt {bytes rest : List UInt8} {c : Constructor}
    (h : constructor bytes = .ok (c, rest)) : rest.length < bytes.length := by
  rw [← constructor_eq_ok h, List.length_append, Constructor.print_eq]
  simp only [List.length_append, List.length_cons]
  omega

/-- The constructor lines that start `bytes`, each opened by a space, and the bytes after them, or
the first failure. -/
def constructors (bytes : List UInt8) : Except Failure (List Constructor × List UInt8) :=
  match bytes with
  | 32 :: bs =>
    match h : constructor (32 :: bs) with
    | .ok (c, rest) =>
      have : rest.length < bs.length + 1 := constructor_length_lt h
      (fun (cs, rest) => (c :: cs, rest)) <$> constructors rest
    | .error failure => .error failure
  | bytes => .ok ([], bytes)
termination_by bytes.length

/-- The bytes of constructor lines. -/
def constructorsPrint (cs : List Constructor) : List UInt8 := (cs.map Constructor.print).flatten

/-- The constructors that `constructors` reads are the start of the bytes. -/
theorem constructors_eq_ok {bytes rest : List UInt8} {cs : List Constructor}
    (h : constructors bytes = .ok (cs, rest)) : constructorsPrint cs ++ rest = bytes := by
  fun_induction constructors generalizing cs with
  | case1 bs c rest' hc _ ih =>
    cases hr : constructors rest' with
    | error => simp [hr, Functor.map, Except.map] at h
    | ok r =>
      obtain ⟨cs', rest''⟩ := r
      simp only [hr, Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [constructorsPrint, ← constructor_eq_ok hc, ← ih hr]
  | case2 => simp_all
  | case3 bytes hb =>
    cases h
    rfl

/-- `constructors` reads printed constructor lines, followed by bytes that no space starts. -/
theorem constructors_print_append (cs : List Constructor) {rest : List UInt8}
    (hr : rest.head? ≠ some 32) : constructors (constructorsPrint cs ++ rest) = .ok (cs, rest) := by
  induction cs with
  | nil =>
    simp only [constructorsPrint, List.map_nil, List.flatten_nil, List.nil_append]
    unfold constructors
    split
    · simp at hr
    · rfl
  | cons c cs ih =>
    have he : constructorsPrint (c :: cs) ++ rest =
        32 :: (32 :: 124 :: 32 :: c.name.bytes ++ 32 :: 58 :: 32 :: c.type.print ++ [10] ++
          (constructorsPrint cs ++ rest)) := by
      simp [constructorsPrint, Constructor.print_eq]
    rw [he, constructors]
    split <;> rename_i h <;> rw [← he, constructorsPrint, List.map_cons, List.flatten_cons,
      List.append_assoc, constructor_print_append] at h <;> cases h
    unfold constructorsPrint at ih
    simp [ih, Functor.map, Except.map]

/-- The item that starts `bytes`, whose name is refused with `kind` when none starts them, and the
bytes after it, or the first failure: a declaration when a line feed follows its `:=`, and a
definition when a space does. -/
def item (kind : Refusal.Kind) (bytes : List UInt8) : Except Failure (Item × List UInt8) := do
  let ((name, type), bytes) ← head kind bytes
  match bytes with
  | 10 :: bytes =>
    let (constructors, bytes) ← Parsing.constructors bytes
    return (.declaration { name, sort := type, constructors }, bytes)
  | 32 :: bytes =>
    let (body, bytes) ← lineTerm bytes
    return (.definition { name, type, body }, bytes)
  | bytes => throw (.expectedSpaceOrLineFeed, bytes)

/-- A head that `head` reads is the start of the bytes. -/
theorem head_eq_ok {kind : Refusal.Kind} {bytes rest : List UInt8} {n : Name} {t : Term}
    (h : head kind bytes = .ok ((n, t), rest)) :
    n.bytes ++ 32 :: 58 :: 32 :: t.print ++ 32 :: 58 :: 61 :: rest = bytes := by
  simp only [head, bind_eq_ok] at h
  obtain ⟨⟨name, b₁⟩, h₁, b₂, h₂, b₃, h₃, b₄, h₄, ⟨type, b₅⟩, h₅, h⟩ := h
  cases h
  dsimp only at *
  rw [← name_eq_ok h₁, ← space_eq_ok h₂, ← colon_eq_ok h₃, ← space_eq_ok h₄, ← headTerm_eq_ok h₅]
  simp

/-- `head` reads a printed head. -/
theorem head_print_append (kind : Refusal.Kind) (n : Name) (t : Term) (rest : List UInt8) :
    head kind (n.bytes ++ 32 :: 58 :: 32 :: t.print ++ 32 :: 58 :: 61 :: rest) =
      .ok ((n, t), rest) := by
  simp [head, name_append_space, bind, Except.bind, space, colon, headTerm_print_append, pure,
    Except.pure]

/-- The bytes of a printed item, its separators written out. -/
theorem Item.print_eq (item : Item) :
    item.print = match item with
      | .declaration d => d.name.bytes ++ 32 :: 58 :: 32 :: d.sort.print ++ 32 :: 58 :: 61 :: 10 ::
          constructorsPrint d.constructors
      | .definition d => d.name.bytes ++ 32 :: 58 :: 32 :: d.type.print ++ 32 :: 58 :: 61 :: 32 ::
          d.body.print ++ [10] := by
  have colon : [' ', ':', ' '].map Char.toUInt8 = [32, 58, 32] := rfl
  have colonEquals : [' ', ':', '='].map Char.toUInt8 = [32, 58, 61] := rfl
  have colonEqualsSpace : [' ', ':', '=', ' '].map Char.toUInt8 = [32, 58, 61, 32] := rfl
  cases item <;>
    simp [Item.print, Declaration.print, Definition.print, constructorsPrint, colon, colonEquals,
      colonEqualsSpace]

/-- An item that `item` reads is the start of the bytes. -/
theorem item_eq_ok {kind : Refusal.Kind} {bytes rest : List UInt8} {it : Item}
    (h : item kind bytes = .ok (it, rest)) : it.print ++ rest = bytes := by
  simp only [item, bind_eq_ok] at h
  obtain ⟨⟨⟨name, type⟩, b₁⟩, h₁, h⟩ := h
  rw [← head_eq_ok h₁]
  split at h
  · rename_i heq
    dsimp only at heq
    subst heq
    simp only [bind_eq_ok] at h
    obtain ⟨⟨cs, b₂⟩, h₂, h⟩ := h
    cases h
    rw [Item.print_eq, ← constructors_eq_ok h₂]
    simp
  · rename_i heq
    dsimp only at heq
    subst heq
    simp only [bind_eq_ok] at h
    obtain ⟨⟨body, b₂⟩, h₂, h⟩ := h
    cases h
    rw [Item.print_eq, ← lineTerm_eq_ok h₂]
    simp
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- `item` reads a printed item, followed by bytes that no space starts. -/
theorem item_print_append (kind : Refusal.Kind) (it : Item) {rest : List UInt8}
    (hr : rest.head? ≠ some 32) : item kind (it.print ++ rest) = .ok (it, rest) := by
  cases it with
  | declaration d =>
    have he : (Item.declaration d).print ++ rest = d.name.bytes ++ 32 :: 58 :: 32 :: d.sort.print ++
        32 :: 58 :: 61 :: (10 :: (constructorsPrint d.constructors ++ rest)) := by
      simp [Item.print_eq]
    rw [he, item, head_print_append]
    simp [bind, Except.bind, constructors_print_append _ hr, pure, Except.pure]
  | definition d =>
    have he : (Item.definition d).print ++ rest = d.name.bytes ++ 32 :: 58 :: 32 :: d.type.print ++
        32 :: 58 :: 61 :: (32 :: (d.body.print ++ 10 :: rest)) := by
      simp [Item.print_eq]
    rw [he, item, head_print_append]
    simp [bind, Except.bind, lineTerm_print_append, pure, Except.pure]

/-- `item` reads at least one byte. -/
theorem item_length_lt {kind : Refusal.Kind} {bytes rest : List UInt8} {it : Item}
    (h : item kind bytes = .ok (it, rest)) : rest.length < bytes.length := by
  rw [← item_eq_ok h, List.length_append, Item.print_eq]
  cases it <;> simp only [List.length_append, List.length_cons] <;> omega

/-- The kind of the refusal at the start of the line after an item, which says what may start
there: after a declaration, a constructor too. -/
def nextKind : Item → Refusal.Kind
  | .declaration _ => .expectedSpaceNameOrEnd
  | .definition _ => .expectedNameOrEnd

/-- The items that `bytes` hold, from the start of a line to the end of the file, whose first
name is refused with `kind` when none starts them, or the first failure. -/
def file (kind : Refusal.Kind) (bytes : List UInt8) : Except Failure File :=
  if bytes.isEmpty then .ok []
  else
    match h : item kind bytes with
    | .ok (it, rest) =>
      have : rest.length < bytes.length := item_length_lt h
      (it :: ·) <$> file (nextKind it) rest
    | .error failure => .error failure
termination_by bytes.length

/-- The items that `file` reads are printed as the bytes. -/
theorem file_eq_ok {kind : Refusal.Kind} {bytes : List UInt8} {f : File}
    (h : file kind bytes = .ok f) : f.print = bytes := by
  fun_induction file generalizing f with
  | case1 kind bytes hempty =>
    cases h
    simp_all [File.print]
  | case2 kind bytes _ it rest hd _ ih =>
    cases hrest : file (nextKind it) rest with
    | error => simp [hrest, Functor.map, Except.map] at h
    | ok f' =>
      simp only [hrest, Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      simp [File.print, ← item_eq_ok hd, ← ih hrest]
  | case3 => simp_all

/-- A printed file starts with no space. -/
theorem File.head?_print_ne_space (f : File) : f.print.head? ≠ some 32 := by
  cases f with
  | nil => simp [File.print]
  | cons it f =>
    obtain ⟨n, bs, he⟩ : ∃ (n : Name) (bs : List UInt8), File.print (it :: f) = n.bytes ++ bs := by
      cases it with
      | declaration d => exact ⟨d.name, _, by simp [File.print, Item.print_eq]; rfl⟩
      | definition d => exact ⟨d.name, _, by simp [File.print, Item.print_eq]; rfl⟩
    obtain ⟨b, bs', hn, hb, -⟩ := n.isName
    rw [he, hn]
    rintro ⟨⟩
    exact absurd hb (by decide)

/-- `file` reads a printed file. -/
theorem file_print (kind : Refusal.Kind) (f : File) : file kind f.print = .ok f := by
  induction f generalizing kind with
  | nil => rw [file]; rfl
  | cons it f ih =>
    have hne : (it.print ++ File.print f).isEmpty = false := by
      rw [Item.print_eq]; cases it <;> simp
    rw [show File.print (it :: f) = it.print ++ File.print f from rfl, file]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    split <;> rename_i h <;> rw [item_print_append _ _ (File.head?_print_ne_space f)] at h <;>
      cases h
    simp [ih, Functor.map, Except.map]

end Parsing

/-- The items of a source file, given its bytes, or the first refusal. -/
def parse (bytes : List UInt8) : Except Refusal File :=
  (Parsing.file .expectedNameOrEnd bytes).mapError fun (kind, rest) =>
    ⟨kind, bytes.length - rest.length⟩

/-- The parser is the inverse of the printing: it reads exactly the printed files, each as the file
that it prints. -/
theorem parse_eq_ok_iff {bytes : List UInt8} {file : File} :
    parse bytes = .ok file ↔ file.print = bytes := by
  constructor
  · intro h
    apply Parsing.file_eq_ok
    cases hfile : Parsing.file .expectedNameOrEnd bytes <;> simp_all [parse, Except.mapError]
  · rintro rfl
    simp [parse, Parsing.file_print, Except.mapError]

/-- Two files that print the same bytes are the same: the grammar is unambiguous. -/
theorem File.print_injective : Function.Injective File.print := by
  intro f₁ f₂ h
  simpa using (parse_eq_ok_iff.mpr rfl).symm.trans (parse_eq_ok_iff.mpr h.symm)

end SicFront
