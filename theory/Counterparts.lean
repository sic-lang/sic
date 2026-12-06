import Lean.Util.Path
import Scripts.Library

/-!
Checks the counterparts that the doc strings name in the formalizations that `Sic/` follows, and
fails on a counterpart that does not exist at the commit of its formalization.
A counterpart is a paragraph of its own in a doc string, so that it renders on a line of its own,
which starts with the key of the entry of its formalization in the bibliography of the
documentation, such as ``ADE: [`wkEq`][ADE], in `Definition/Typed/Weakening.agda`.``, and continues
on the next lines of its paragraph only when it is too long for one line of the source.
A line that starts with a key and a colon, or with a word, a colon and a link, starts a counterpart.

It fails, with the declaration and the counterpart, on a counterpart that is not a paragraph of its
own or that has another form, on a key that the bibliography does not have, on a file that the
formalization does not have, and on a name that does not start a line of the file.
A name starts a line when it follows the indentation of the line, after a keyword `data`, `record`,
`pattern` or `module` if the line has one, and precedes a character that no name of Agda holds, or
the end of the line: a line that uses the name rather than declaring it passes too, since only Agda
resolves the scopes of Agda.

Run with the directory of the formalizations, which holds the files of each in a directory named
after its key, and the directories of the libraries, `Sic/` and `SicExample/`, whose modules it
imports, as Lake builds them.
-/

open Lean Scripts

/-- A counterpart: the key of its formalization, the name and the path of its file in the
formalization. -/
structure Counterpart where
  /-- The key of the entry of the formalization in the bibliography, `ADE`. -/
  key : String
  /-- The name, as the formalization writes it. -/
  name : String
  /-- The path of the file that declares the name, from the root of the formalization. -/
  file : String

/-- The counterpart that a paragraph gives, if it has the form
``ADE: [`wkEq`][ADE], in `Definition/Typed/Weakening.agda`.``, the same key twice. -/
def parseCounterpart (paragraph : String) : Option Counterpart :=
  match paragraph.splitOn "`" with
  | [start, name, link, file, "."] => do
    let key := (start.dropEnd ": [".length).toString
    guard (start == s!"{key}: [" && link == s!"][{key}], in " && !name.isEmpty && !file.isEmpty)
    return { key, name, file }
  | _ => none

/-- Whether the line of a file of Agda starts with the name `name`, after its indentation and a
keyword `data`, `record`, `pattern` or `module`, if it has one, before a character that no name of
Agda holds, or the end of the line. -/
def startsWithName (name line : String) : Bool := Id.run do
  let mut rest := line.trimAsciiStart.toString
  for keyword in ["data ", "record ", "pattern ", "module "] do
    if rest.startsWith keyword then
      rest := (rest.drop keyword.length).trimAsciiStart.toString
      break
  unless rest.startsWith name do return false
  match (rest.drop name.length).toString.front? with
  | none => return true
  | some c => return c.isWhitespace || ".;{}()@\"".contains c

/-- The problem of the counterpart `c` in the formalizations of the directory `dir`, if it has one,
reading the lines of their files through the cache `files`, which it fills. -/
def problemOf (dir : System.FilePath) (keys : List String) (c : Counterpart)
    (files : IO.Ref (Std.HashMap String (Array String))) : IO (Option String) := do
  unless keys.contains c.key do
    return some s!"the bibliography has no entry {c.key}"
  let path := dir / c.key / c.file
  -- A path that leaves the directory of its formalization names no file of the formalization.
  let inside := !c.file.startsWith "/" && !(c.file.splitOn "/").contains ".."
  unless inside && (← path.pathExists) && !(← path.isDir) do
    return some s!"{c.key} has no file {c.file}"
  let lines ← match (← files.get).get? path.toString with
    | some lines => pure lines
    | none => do
      let lines ← IO.FS.lines path
      files.modify (·.insert path.toString lines)
      pure lines
  unless lines.any (startsWithName c.name) do
    return some s!"no line of {c.file} in {c.key} starts with {c.name}"
  return none

/-- The paragraphs of a doc string, each as its lines, without their indentation. -/
def paragraphs (doc : String) : Array (Array String) := Id.run do
  let mut result := #[]
  let mut current := #[]
  for line in (doc.splitOn "\n").map (·.trimAscii.toString) ++ [""] do
    if line.isEmpty then
      unless current.isEmpty do result := result.push current
      current := #[]
    else
      current := current.push line
  return result

/-- Whether a line of a doc string starts a counterpart: it starts with one of the `keys` and a
colon, or with a word, a colon and a link, since such a line names a counterpart whatever its
key. -/
def startsCounterpart (keys : List String) (line : String) : Bool :=
  -- The whole line when it has no colon followed by a link.
  let word := (line.splitOn ": [").head!
  keys.any (fun key => line.startsWith s!"{key}:") ||
    (word.length < line.length && !word.isEmpty && word.all fun c => !c.isWhitespace)

/-- The problems of the counterparts of a doc string, in the formalizations of the directory `dir`,
each with the text of its counterpart: a counterpart that is not a paragraph of its own, which
would render on the line of the text before it, or the problem of the counterpart that a paragraph
gives. -/
def problemsOf (dir : System.FilePath) (keys : List String) (doc : String)
    (files : IO.Ref (Std.HashMap String (Array String))) : IO (Array (String × String)) := do
  let mut problems := #[]
  for paragraph in paragraphs doc do
    for line in paragraph.toList.drop 1 do
      if startsCounterpart keys line then
        problems := problems.push (line, "it is not a paragraph of its own")
    unless startsCounterpart keys paragraph[0]! do continue
    let text := " ".intercalate paragraph.toList
    match parseCounterpart text with
    | some c =>
      if let some problem ← problemOf dir keys c files then
        problems := problems.push (text, problem)
    | none =>
      problems := problems.push
        (text, "it does not have the form ADE: [`name`][ADE], in `path/File.agda`.")
  return problems

def main : List String → IO UInt32
  | formalizations :: dirs@(_ :: _) => do
    initSearchPath (← findSysroot)
    let formalizations := System.FilePath.mk formalizations
    let keys := (← formalizations.readDir).toList.map (·.fileName)
    let dirs := dirs.map System.FilePath.mk
    let modules ← dirs.toArray.flatMapM libraryModules
    let env ← importModules (modules.map ({ module := · })) {}
    let files ← IO.mkRef {}
    let mut failed := false
    for (decl, _, doc) in ← libraryDocStrings env (dirs.map libraryRoot) do
      for (text, problem) in ← problemsOf formalizations keys doc files do
        IO.eprintln s!"{decl}: {problem}\n  {text}"
        failed := true
    return if failed then 1 else 0
  | _ => do
    IO.eprintln "usage: lean --run Counterparts.lean <directory of the formalizations> \
      <directory of a library>…"
    return 2
