# Sic

Metatheory and compilers for the Sic programming language.
Its design is decided by the RFCs of [`sic-lang/rfcs`](https://github.com/sic-lang/rfcs).

## Metatheory

The metatheory, in `theory/`, formalizes in Lean the type system of [RFC 36](https://github.com/sic-lang/rfcs/pull/36), still under review.

The core follows the graded type theory of the [formalization of Abel, Danielsson and Eriksson](https://github.com/graded-type-theory/graded-type-theory) (ADE), from which it differs by its three modes, its grades, which count the uses at run time and in total, and its levels, which are not terms.
The proofs follow most of the metatheory of ADE, from the logical relation to the properties of the usage.
Of the [formalization of the logical relation by Pujet](https://github.com/loic-p/logrel-mltt), the proofs follow the encoding of the logical relation as a predicate indexed by its interpretation, which needs no induction-recursion, absent from Lean.
The doc string of each declaration that has a counterpart in these formalizations, or is a step of one, names this counterpart, which the [bibliography of the documentation](https://sic-lang.github.io/sic/theory/references.html) gives at the commit that [`flake.nix`](https://github.com/sic-lang/sic/blob/main/flake.nix) pins.

## Bootstrap Compiler

The bootstrap compiler, in `bootstrap/`, is written in Lean, so that the theorems about its front are about the definitions that run.
It accepts a source file exactly when the file is empty, as the theorem [`SicFront.accepts_iff`](https://sic-lang.github.io/sic/theory/SicFront/Acceptance.html#SicFront.accepts_iff) states, and refuses every other file.
`nix run github:sic-lang/sic#sic-bootstrap -- <file>` runs it on a file.

## License

Licensed under the [Apache License, Version 2.0](LICENSES/Apache-2.0.txt) with [LLVM Exceptions](LICENSES/LLVM-exception.txt) (`Apache-2.0 WITH LLVM-exception`).
