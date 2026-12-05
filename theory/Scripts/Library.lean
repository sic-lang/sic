module

import Lean.Util.Path

/-!
The libraries of the package, which the scripts of `theory/` take as the directories of their
sources.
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

end Scripts
