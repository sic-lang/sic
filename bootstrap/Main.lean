module

import SicFront.Acceptance

/-! # The command line of the bootstrap compiler -/

/-- Runs the front on the file named by the only argument, and returns the status of its outcome. -/
public def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: sic-bootstrap <file>"; return 2
  let bytes ← try IO.FS.readBinFile path catch error =>
    IO.eprintln s!"sic-bootstrap: {path}: {error}"; return 2
  if SicFront.accepts bytes then return 0
  IO.eprintln s!"{path}:1:1: error: expected the end of the file"
  return 1
