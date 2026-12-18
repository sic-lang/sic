module

import SicFront.Acceptance

/-! # The command line of the bootstrap compiler -/

/-- Runs the front on the file named by the only argument, and returns the status of its outcome. -/
public def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: sic-bootstrap <file>"; return 2
  let bytes ← try IO.FS.readBinFile path catch error =>
    IO.eprintln s!"sic-bootstrap: {path}: {error}"; return 2
  match SicFront.accepts bytes with
  | .ok () => return 0
  | .error refusal =>
    let line := SicFront.line bytes.toList refusal.offset
    let column := SicFront.column bytes.toList refusal.offset
    IO.eprintln s!"{path}:{line}:{column}: error: {refusal.message}"
    return 1
