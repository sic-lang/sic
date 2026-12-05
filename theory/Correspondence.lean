import Lean.CoreM
import Lean.DeclarationRange
import Lean.DocString
import Lean.Parser.Command
import Lean.Util.Path
import Scripts.Library

/-!
Writes the pages of the correspondence between the RFCs and the formalization: for each file of the
RFCs that names definitions, formulas or rules, a page that gives each name with its formula, as the
RFC writes it, and the source of the declarations whose doc strings give it, as their files write
it, so that a reader compares them on one page; it fails if a doc string gives a name that no RFC
has, so that renaming a formula in an RFC cannot leave the pages behind.
A page of the progress, `correspondence.md`, gives for each of these files how many of its names
are formalized, as the parent chapter of their pages.

Run with the directory of the RFCs, the URL of their files, the directory of the pages and the
directories of the libraries, `Sic/` and `SicExample/`, whose modules it imports, as Lake builds
them; it prints the entries of the page of the progress and of the pages for the summary of the
book.
A name ends its line, which may break the formula after it: in the last column of a formula,
`&&(…)`, or after the fraction of a rule, `\;(…)`, as the check `names` of the RFCs requires.
The formula of a name is the part of its block of math between the separators, `\\[1em]` after a
formula and `\\[2em]` after a rule, that holds the line of the name, inside the environment of the
block.
A doc string gives the names on a line that starts with `RFC:`, each in a code span, written exactly
as the RFC writes it inside its parentheses, such as
``RFC: `\mathsf{op}_p.{+}`, `\mathsf{order}_p` ``.
-/

open Lean Scripts

/-- A name of an RFC, with the file and the anchor of the section where it appears. -/
structure RfcName where
  /-- The name, as the RFC writes it in LaTeX inside its parentheses, `\mathsf{op}_p`. -/
  name : String
  /-- The path of the file, from the directory of the RFCs. -/
  file : String
  /-- The anchor of the section, the identifier that GitHub and the book of the RFCs give it, empty
  before the first section, where the link leads to the file. -/
  anchor : String
  /-- The heading of the section. -/
  section_ : String
  /-- The formula or the rule of the name, as LaTeX for a block of math. -/
  formula : String
  deriving Inhabited

/-- The name that ends the line, after `&&(` or `\;(` and before `)`, if there is one. -/
def nameOfLine (line : String) : Option String := Id.run do
  let mut rest := line.trimAsciiEnd.toString
  for suffix in ["\\\\[1em]", "\\\\[2em]", "\\\\"] do
    if rest.endsWith suffix then
      rest := (rest.dropEnd suffix.length).trimAsciiEnd.toString
      break
  unless rest.endsWith ")" do return none
  for marker in ["&&(", "\\;("] do
    let parts := rest.splitOn marker
    if parts.length > 1 then
      let name := (parts.getLast!.dropEnd 1).toString
      if name.all (· != '(') && name.all (· != ')') then return some name
  return none

/-- The identifier that Asciidoctor gives a section, with the empty prefix and the separator `-`
that GitHub and the book of the RFCs set, from its heading in ASCII without markup: in lower case,
without the characters other than the letters, the digits, `_`, the spaces, `-` and `.`, with each
run of spaces, `-` and `.` replaced by one `-`, and no `-` at either end. -/
def idOf (heading : String) : String :=
  let kept := heading.toLower.toList.filter fun c =>
    c.isAlphanum || c == '_' || c == ' ' || c == '-' || c == '.'
  let joined := kept.foldl (init := "") fun id c =>
    if c == ' ' || c == '-' || c == '.' then
      if id.endsWith "-" then id else id.push '-'
    else id.push c
  ((joined.dropWhile (· == '-')).dropEndWhile (· == '-')).toString

/-- The identifier `id`, made unique among the identifiers `ids` of the sections before it in its
file as Asciidoctor makes it: followed by `-2`, `-3`, and so on, the first that is not taken. -/
def uniqueId (ids : Std.HashSet String) (id : String) : String := Id.run do
  unless ids.contains id do return id
  let mut n := 2
  while ids.contains s!"{id}-{n}" do n := n + 1
  return s!"{id}-{n}"

/-- The level and the text of a heading of AsciiDoc, from one to six `=` and a space before its
text, the title of the document being of level 0, if the line is one. -/
def headingOf (line : String) : Option (Nat × String) :=
  let marks := line.toList.takeWhile (· == '=')
  if marks.length ≥ 1 && marks.length ≤ 6 && (line.drop marks.length).startsWith " " then
    some (marks.length - 1, (line.drop marks.length).trimAscii.toString)
  else none

/-- Whether the line opens or closes a delimited block of AsciiDoc: an open block, `--`, four or
more of one of the characters `-`, `.`, `=`, `*`, `_`, `+` and `/`, or a table, one of `|`, `,`,
`:` and `!` before three or more `=`. -/
def isDelimiter (line : String) : Bool :=
  match line.toList with
  | ['-', '-'] => true
  | c :: rest =>
    rest.length ≥ 3 &&
      ((rest.all (· == c) && "-.=*_+/".contains c) ||
        (rest.all (· == '=') && "|,:!".contains c))
  | [] => false

/-- Whether the delimiter `delimiter` opens a block whose lines AsciiDoc does not parse, a listing,
a literal, a passthrough or a comment, so that only its closing delimiter ends it. -/
def isVerbatim (delimiter : String) : Bool :=
  delimiter != "--" && "-.+/".contains delimiter.front

/-- The names of a block of math, each with its formula: the part of the block between the
separators, `\\[1em]` after a formula and `\\[2em]` after a rule, that holds the line of the name,
inside the environment of the block, such as `\begin{aligned}`, if it has one; it fails if a part
holds several names. -/
def namesOfMath (block : Array String) : Except String (Array (String × String)) := do
  let (start, body, stop) :=
    if block.size ≥ 2 && block[0]!.trimAsciiStart.startsWith "\\begin{" then
      (#[block[0]!], block.extract 1 (block.size - 1), #[block.back!])
    else (#[], block, #[])
  let separators := ["\\\\[1em]", "\\\\[2em]"]
  let mut parts : Array (Array String) := #[]
  let mut part := #[]
  for line in body do
    let line := line.trimAsciiEnd.toString
    match separators.find? (line.endsWith ·) with
    | some separator =>
      parts := parts.push (part.push (line.dropEnd separator.length).trimAsciiEnd.toString)
      part := #[]
    | none => part := part.push line
  unless part.isEmpty do parts := parts.push part
  let mut names := #[]
  for lines in parts do
    match lines.filterMap nameOfLine with
    | #[name] => names := names.push (name, "\n".intercalate (start ++ lines ++ stop).toList)
    | #[] => pure ()
    | several => throw s!"one formula has several names: {", ".intercalate several.toList}"
  return names

/-- The title and the names of the file `file` of the directory `dir`, whose blocks of math are
passthrough blocks, between two lines `++++`, after a line `[latexmath]`. -/
def readNames (dir : System.FilePath) (file : String) : IO (String × Array RfcName) := do
  let mut title := file
  let mut heading := ""
  let mut anchor := ""
  let mut ids : Std.HashSet String := {}
  -- The delimiters of the blocks that hold the line, the innermost last.
  let mut blocks : Array String := #[]
  -- The lines of the current block of math.
  let mut math : Option (Array String) := none
  let mut previous := ""
  let mut names := #[]
  for line in (← IO.FS.lines (dir / file)) do
    let line := line.trimAsciiEnd.toString
    if blocks.back?.any isVerbatim && blocks.back? != some line then
      math := math.map (·.push line)
    else if isDelimiter line then
      if blocks.back? == some line then
        blocks := blocks.pop
        if let some lines := math then
          match namesOfMath lines with
          | .ok found =>
            for (name, formula) in found do
              names := names.push { name, file, anchor, section_ := heading, formula }
          | .error message => throw <| IO.userError s!"{file}, {heading}: {message}"
          math := none
      else
        blocks := blocks.push line
        if line == "++++" && previous == "[latexmath]" then math := some #[]
    else if blocks.isEmpty then
      if let some (level, text) := headingOf line then
        heading := text
        if level == 0 then
          title := text
          anchor := ""
        else
          anchor := uniqueId ids (idOf text)
          ids := ids.insert anchor
    previous := line
  return (title, names)

/-- The AsciiDoc files of the RFCs, in `text/` and its subdirectories, in the order of their
paths. -/
def rfcFiles (dir : System.FilePath) : IO (Array String) := do
  let files ← (dir / "text").walkDir
  let files := files.filterMap fun path =>
    if path.extension == some "adoc" then
      (path.toString.drop (dir.toString.length + 1)).toString
    else none
  return files.qsort (· < ·)

/-- A declaration that formalizes names of the RFCs, with its source. -/
structure Formalization where
  /-- The name of the declaration. -/
  name : Name
  /-- The module of the declaration. -/
  module : Name
  /-- The source of the declaration, as its file writes it. -/
  source : String

/-- The source of the declaration `decl` in the file `file`, as the file writes it: the lines of its
range, and for a theorem only the statement, which ends with the signature that the parser of Lean
reads in these lines, so that the page shows no proof; a field of a record has no proof. -/
def sourceOf (decl : Name) (file : System.FilePath) : CoreM String := do
  let some ranges ← findDeclarationRanges? decl
    | throwError "{decl} has no position in {file}"
  let lines ← IO.FS.lines file
  let text := "\n".intercalate
    (lines.extract (ranges.range.pos.line - 1) ranges.range.endPos.line).toList
  unless (← getConstInfo decl).isTheorem do return text
  -- A field of a record is a statement without proof, which no command parses alone.
  if (← getEnv).isProjectionFn decl then return text
  let stx ← match Parser.runParserCategory (← getEnv) `command text file.toString with
    | .ok stx => pure stx
    | .error message => throwError "the statement of {decl} does not parse: {message}"
  let some signature := stx.find? (·.isOfKind ``Parser.Command.declSig)
    | throwError "{decl} has no signature"
  let some stop := signature.getTailPos?
    | throwError "the signature of {decl} has no position"
  return (String.Pos.Raw.extract text 0 stop).trimAsciiEnd.toString

/-- The names of the RFCs that a doc string gives, one on each of its lines that start with `RFC:`,
as the only code span of the line; a line that gives a name otherwise is an error, since its name
would not count as formalized. -/
def namesOfDoc (doc : String) : Except String (Array String) := do
  let mut names := #[]
  for line in doc.splitOn "\n" do
    let line := line.trimAscii.toString
    unless line.startsWith "RFC:" do continue
    match line.splitOn "`" with
    | ["RFC: ", name, ""] => names := names.push name
    | _ => throw s!"the line `{line}` does not give exactly one name, in a code span"
  return names

/-- The declarations of the libraries in `dirs`, from their roots, that formalize each name. -/
def declarationsOf (dirs : List (Name × System.FilePath)) :
    CoreM (Std.HashMap String (Array Formalization)) := do
  let env ← getEnv
  let mut result := {}
  for (decl, _) in env.constants.map₁.toList do
    -- The declarations that Lean generates, such as the unary function of a definition by
    -- well-founded recursion, have the doc string of their definition but no position of their own.
    if decl.isInternal then continue
    let some idx := env.getModuleIdxFor? decl | continue
    let module := env.header.moduleNames[idx.toNat]!
    let some (root, dir) := dirs.find? (·.1.isPrefixOf module) | continue
    let some doc ← findDocString? env decl | continue
    let names ← match namesOfDoc doc with
      | .ok names => pure names
      | .error message => throwError "the doc string of {decl}: {message}"
    if names.isEmpty then continue
    let path := (module.components.drop root.components.length).map (·.toString)
    let file := (path.foldl (· / ·) dir).addExtension "lean"
    let declaration := { name := decl, module, source := ← sourceOf decl file }
    for name in names do
      result := result.insert name ((result.getD name #[]).push declaration)
  return result

/-- The link to the documentation of a declaration, from the page at `page` in the book. -/
def declarationLink (page : String) (decl : Formalization) : String :=
  let up := String.join (List.replicate ((page.splitOn "/").length - 1) "../")
  let path := "/".intercalate (decl.module.components.map (·.toString))
  s!"[`{decl.name}`]({up}theory/{path}.html#{decl.name})"

/-- The page at `path` in the book of the names of one file of an RFC: for each name, its formula,
then the source of each declaration that formalizes it. -/
def page (url path title : String) (names : Array RfcName)
    (decls : Std.HashMap String (Array Formalization)) : String := Id.run do
  let mut out := s!"# {title}\n\n"
  out := out ++ s!"Each name of [{title}]({url}/{names[0]!.file}) is given with its formula, then \
    with the source of the declarations that formalize it.\n"
  for n in names do
    out := out ++ s!"\n## $({n.name})$\n\n"
    let fragment := if n.anchor.isEmpty then "" else s!"#{n.anchor}"
    out := out ++ s!"In [{n.section_}]({url}/{n.file}{fragment}):\n\n$$\n{n.formula}\n$$\n"
    match decls.get? n.name with
      | some ds =>
        for d in ds do
          out := out ++ s!"\nIn {declarationLink path d}:\n\n```lean\n{d.source}\n```\n"
      | none => out := out ++ "\nNot yet formalized.\n"
  return out

/-- The progress of one file of an RFC: its title, the path of its page, how many names it has and
how many of them are formalized. -/
structure Progress where
  /-- The title of the file. -/
  title : String
  /-- The path of its page, from the directory of the pages. -/
  path : String
  /-- The number of its names. -/
  names : Nat
  /-- The number of its names that a declaration formalizes. -/
  formalized : Nat

/-- The page of the progress: for each file of an RFC, the number of its names that are formalized,
out of all its names, and their percentage, rounded down so that 100% means all of them. -/
def progressPage (files : Array Progress) : String := Id.run do
  let percentage (formalized names : Nat) := s!"{formalized * 100 / names}%"
  let mut out := "# Correspondence\n\n"
  out := out ++ "Each file of the RFCs that names definitions, formulas or rules has a page, which \
    gives each name with its formula and the declarations that formalize it.\n"
  out := out ++ "The table gives, for each of these pages, how many of its names are formalized, \
    out of all its names.\n\n"
  out := out ++ "| Page | Formalized | Percentage |\n|---|--:|--:|\n"
  for f in files do
    out := out ++ s!"| [{f.title}]({f.path}) | {f.formalized} / {f.names} | \
      {percentage f.formalized f.names} |\n"
  let names := files.foldl (· + ·.names) 0
  let formalized := files.foldl (· + ·.formalized) 0
  out := out ++ s!"| Total | {formalized} / {names} | {percentage formalized names} |\n"
  return out

/-- Unsafe, since the parser of the statements needs the notations of the imported modules, which
only their environment extensions hold, and loading these runs the initializers of the modules. -/
unsafe def main : List String → IO UInt32
  | rfcs :: url :: out :: dirs@(_ :: _) => do
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let dirs := dirs.map System.FilePath.mk
    let roots := dirs.map libraryRoot
    let modules ← dirs.toArray.flatMapM libraryModules
    let env ← importModules (modules.map ({ module := · })) {} (loadExts := true)
    let (decls, _) ←
      (declarationsOf (roots.zip dirs)).toIO
        { fileName := "<Correspondence>", fileMap := default } { env }
    let mut known : Std.HashSet String := {}
    let mut progress := #[]
    IO.FS.createDirAll out
    IO.println "- [Correspondence](correspondence.md)"
    for file in ← rfcFiles rfcs do
      let (title, names) ← readNames rfcs file
      if names.isEmpty then continue
      known := names.foldl (·.insert ·.name) known
      let path := (System.FilePath.mk (file.drop "text/".length).toString).withExtension "md"
        |>.toString
      let target := System.FilePath.mk out / path
      if let some parent := target.parent then IO.FS.createDirAll parent
      IO.FS.writeFile target (page url path title names decls)
      IO.println s!"  - [{title}]({path})"
      let formalized := (names.filter (decls.contains ·.name)).size
      progress := progress.push { title, path, names := names.size, formalized }
    IO.FS.writeFile (System.FilePath.mk out / "correspondence.md") (progressPage progress)
    let unknown := decls.toList.filter (!known.contains ·.1)
    for (name, ds) in unknown do
      for d in ds do
        IO.eprintln s!"{d.name} formalizes {name}, which no RFC names"
    return if unknown.isEmpty then 0 else 1
  | _ => do
    IO.eprintln "usage: lean --run Correspondence.lean <RFCs> <URL of their files> <pages> \
      <directory of a library>…"
    return 2
