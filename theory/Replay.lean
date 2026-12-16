import Lean.Replay
import Lean.Util.Path
import Scripts.Library

/-!
Replays in the kernel the declarations of each module of the libraries, in the environment of its
imports, and fails if the kernel rejects one, so that no declaration that a metaprogram added to the
environment without the kernel checking it passes for checked.
It replays only the modules that have a source, among the builds that Lake keeps.

Run with the directories of the libraries, `Sic/` and `SicExample/` of `theory/` and `SicFront/` of
`bootstrap/`, whose modules it reads as Lake builds them.
-/

open Lean Scripts

/-- Replays in the kernel the declarations of `module`, in the environment of its imports.
Unsafe, since it reads the compacted regions of the build of the module and frees them. -/
unsafe def replayModule (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  -- The parts of the build that exist, each with the declarations of the one before.
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  -- The imports of the first part, and the declarations of the last, which holds those of every
  -- part.
  let (some (first, _), some (last, _)) := (parts[0]?, parts.back?) |
    throw <| IO.userError s!"no data in the build of {module}"
  let (_, s) ← importModulesCore first.imports |>.run
  let env ← finalizeImport s first.imports {} 0 false false (isModule := true)
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for name in last.constNames, ci in last.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  env.freeRegions

unsafe def main : List String → IO UInt32
  | [] => do
    IO.eprintln "usage: lean --run Replay.lean <directory of a library>…"
    return 2
  | dirs => do
    initSearchPath (← findSysroot)
    let modules ← (dirs.map System.FilePath.mk).toArray.flatMapM libraryModules
    let tasks ← modules.mapM fun module => return (module, ← IO.asTask (replayModule module))
    let mut failed := false
    for (module, task) in tasks do
      if let .error e := task.get then
        IO.eprintln s!"{module}: {e}"
        failed := true
    return if failed then 1 else 0
