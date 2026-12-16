module

public import Lean.Environment
import Lean.DocString

/-!
The libraries of the Lake packages of the repository, which the scripts of `theory/` take as the
directories of their sources.
-/

public section

open Lean

namespace Scripts

/-- The root of the modules of the library whose sources are in `dir`: the name of the directory,
as `Sic` for `theory/Sic`. -/
def libraryRoot (dir : System.FilePath) : Name :=
  Name.mkSimple dir.fileName.get!

/-- The modules of the library whose sources are in `dir`, one for each source below it, under the
root `libraryRoot dir`, as Lake builds them. -/
def libraryModules (dir : System.FilePath) : IO (Array Name) := do
  let modules ← IO.mkRef #[]
  forEachModuleInDir dir fun module => modules.modify (·.push (libraryRoot dir ++ module))
  modules.get

/-- The declarations of the libraries whose roots are `roots` that have a doc string, each with its
module and its doc string; the declarations that Lean generates, such as the unary function of a
definition by well-founded recursion, have the doc string of their definition but no position of
their own, and are left out. -/
def libraryDocStrings (env : Environment) (roots : List Name) :
    IO (Array (Name × Name × String)) := do
  let mut result := #[]
  for (decl, _) in env.constants.map₁.toList do
    if decl.isInternal then continue
    let some idx := env.getModuleIdxFor? decl | continue
    let module := env.header.moduleNames[idx.toNat]!
    unless roots.any (·.isPrefixOf module) do continue
    let some doc ← findDocString? env decl | continue
    result := result.push (decl, module, doc)
  return result

end Scripts
