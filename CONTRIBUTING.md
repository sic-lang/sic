# Contributing

These guidelines only describe what no tool checks: the conventions enforced by configuration files or by the checks of pull requests are not restated, and the messages of the checks explain how to fix failures.

## Principles

These principles guide every contribution:

- Keep every decision auditable: record its rationale once, where it belongs (the RFC for a design decision, the commit message for a change), and link to it elsewhere.
- Before adopting a new approach, check how established projects solve the same problem.
- Cite the source of every claim about other work (papers, documentation, languages, projects) with a link on its name in the text, so that it can be checked.
- Keep everything consistent: file layout, naming, wording and terms.
  When a convention or a term changes, apply it everywhere it is used in the same change.
- Never choose a solution that increases debt of any kind: technical, documentation, consistency or process.
  The extra work a better solution requires is not a reason to settle for a worse one.
  When some debt cannot be avoided, make it explicit in an issue.
- Favor the default configuration of tools and widely established conventions; only deviate from them with a clear reason, documented where the deviation is made.

## Style

Every text of the repository follows this style:

- Write in US English: documentation, comments, commit messages, issues and pull requests.
- In Markdown files, write one sentence per line, without wrapping lines at a fixed length, so that editing a sentence only changes its own line.
  A sentence too long to read on one line is probably too long.
- Give every section of a Markdown file, whatever its level, at least one sentence of its own before its first subsection, which tells what the section holds.
- Introduce every list, table and figure with a sentence before it.
- Sort alphabetically the lists whose order has no meaning.
- Start the [README](README.md) with one short sentence saying what the repository is, and copy it verbatim as the description of the repository on GitHub.

## Formalization

The Lean package of [`theory/`](theory) has three libraries:

- [`Scripts/`](theory/Scripts), for what the scripts of `theory/` share;
- [`Sic/`](theory/Sic), where each concept has a module `<Concept>.lean` for its definitions and its properties, as the RFCs state them, in the directory of its subject: [`Sic/Math/`](theory/Sic/Math) for the generic mathematics, [`Sic/Grading/`](theory/Sic/Grading) for the grades and [`Sic/Core/`](theory/Sic/Core) for the core;
- [`SicExample/`](theory/SicExample), for the examples.

The meaning of a concept, as the RFCs state it, is in its module too, unless it needs what the definitions do not, such as the sets of numbers of uses that the multiplicities and the grades stand for: it is then in a module of the directory `Meaning/` of the subject, such as [`Sic/Grading/Meaning/Grade.lean`](theory/Sic/Grading/Meaning/Grade.lean), so that the modules that use the concept do not import it.
An example of an annex of an RFC or of the literature has a module named after it in the directory of the concept it illustrates, such as `SicExample/Core/` for an example of the core.
Every definition of an RFC has a definition of `Sic/` with the same structure and the same cases, and every named formula a theorem, so that a reader compares them side by side; the Lean only adds what its representation of variables needs, such as de Bruijn indices and their renamings, and says so in a comment.
A formula that lists several laws is a structure with a named field per law, generic when several kinds of objects satisfy the same laws, rather than a conjunction, whose projections do not name the law that they take.
A declaration of `Sic/` that formalizes definitions, formulas or rules of the RFCs gives each of their names on its own line of its doc string, which starts with `RFC:` and has the name as its only code span, written exactly as in the RFC, inside its parentheses, such as ``RFC: `\mathsf{op}_p` ``; a formula that the representation of variables makes needless, such as a freshness condition with de Bruijn indices, is given to the declaration of this representation, whose doc string says why.
A declaration of `Sic/` that has a counterpart in the formalizations that `Sic/` follows, or is a step of one, names each such counterpart, with the file that declares it, on a line of its doc string after the rest of it, such as ``ADE: [`wkEq`][ADE], in `Definition/Typed/Weakening.agda`.``, while the header of its module says how the module differs from them; a declaration without a counterpart has no such line.
The name of a counterpart, and every name of these formalizations in the header of a module, links to the entry of its formalization in the [bibliography of the documentation](https://sic-lang.github.io/sic/theory/references.html), at the commit that the input of the formalization in [`flake.nix`](flake.nix) pins, so that the documentation does not link it to a declaration of Sic or of Lean of the same name.
Never copy the code of another project, these formalizations included, nor translate it line by line, so that the repository keeps its single license.
Every file is a module of the [module system of Lean](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/), so that a module only passes on the imports it declares public: an import is private, unless the type of a public declaration mentions what it imports (`public import`), and a module imports only the modules it uses that its other imports do not already bring, as the check `shake` requires.
The modules of `Sic/` import only what their concepts need: [`theory/imports.toml`](theory/imports.toml) groups them by subject and states, with its reason, each separation between concepts, such as a judgment that has no premise of another, as a rule on the imports, direct or not, which the check `imports` enforces; a new separation adds a rule there.
Add a dependency to the formalization, Batteries included, only on a concrete need, since the formalization depends on Lean alone, as the [draft of RFC 0045](https://github.com/sic-lang/rfcs/pull/45) states, and a dependency changes that statement.
A module of `Sic/` is either a module to read, which holds definitions, formulas or rules of the RFCs, or a support module, which holds none, such as the lemmas of a proof: a module to read is in the directory of its subject, and a support module in the directory named after the module that it supports, such as [`Sic/Core/Evaluation/Uniqueness/`](theory/Sic/Core/Evaluation/Uniqueness) for [`Sic/Core/Evaluation/Uniqueness.lean`](theory/Sic/Core/Evaluation/Uniqueness.lean).
A support module imports the module that it supports when this module defines, as [`Sic/Core/RunTime/Relation/`](theory/Sic/Core/RunTime/Relation) does for the relation of run time, and is imported by it when this module proves, as [`Sic/Core/Soundness/`](theory/Sic/Core/Soundness) is for the soundness of the typing.
Below the directory of a subject, a directory without a module of its own groups the modules to read of one proof, such as [`Sic/Core/RunTime/Uses/`](theory/Sic/Core/RunTime/Uses) for the uses at run time.
A module gives each construction one section, under a heading of its module documentation, with all the laws of the construction, rather than sections appended as the work grows, which scatter these laws.
The declarations of a module of `Sic/` are in the namespace of the directory of its subject, such as `Sic.Core` for [`Sic/Core/Typing.lean`](theory/Sic/Core/Typing.lean) and [`Sic/Core/Typing/Renaming.lean`](theory/Sic/Core/Typing/Renaming.lean), except those on a type of another namespace, which are in the namespace of that type so that its dot notation finds them.
A name that the core of Lean also declares at its root, such as `IsPreorder`, is written with its namespace, `Math.IsPreorder`, since an open namespace does not take precedence over the root, while the namespaces that enclose a declaration do.
The declarations of `Sic/` and `SicExample/` are public and expose their bodies (`@[expose] public section`), so that the other modules compute with them, and the documentation shows the statements that check a definition beside it.
A proof only shows what its statement says, so every definition of `Sic/` has its validation: statements close to the RFC, the properties that a reader expects of it, stated independently of it, and, where they exist, a semantic model with its soundness and its precision, and a comparison with another formalization.
What Sic claims of its theory is validated too, each claim with its exact hypotheses, since a limit that nobody suspects only shows when a check is attempted: when a validation fails, find its cause in the theory and in the literature, and record the limit rather than force the check.
The Lean commits no example that illustrates the type system: a verification may write examples, outside every commit and every pull request, and a counterexample that it finds goes on the issue of its task or in its report.
The rule of the [section Writing an RFC](https://github.com/sic-lang/rfcs/blob/main/CONTRIBUTING.md#writing-an-rfc) of the guide of the RFCs on reporting each use, as an ownership, of a constant without use at run time holds for the formalization too.
The Lean of the repository is the evidence for what Sic claims, and its kernel checks the proofs, so a reader only has to check the definitions and the statements: keep them simple enough that a reader convinces themselves easily that they say what is meant.
A proof may take any form the kernel accepts, but explain in the file how it works when its tactics do not show it.
Prove a property through a named lemma that holds for the whole system that the RFCs state, never through a fact of the fragment formalized so far, which a later increment of the system breaks.
In the definitions and the statements, write the parentheses wherever the associativity or the precedence of an operator decides the meaning, as in the associativity `(p + q) + r = p + (q + r)` and the distributivity `p * (q + r) = (p * q) + (p * r)`.

## Bootstrap Compiler

The Lake package of [`bootstrap/`](bootstrap) is the bootstrap compiler, which requires the package of `theory/` by its path, and has two parts:

- [`Main.lean`](bootstrap/Main.lean), the root module of the executable `sic-bootstrap`, which reads the file named on its command line, runs the front on its bytes and reports the outcome: it holds the only code of the program that no theorem covers, so keep it to that;
- [`SicFront/`](bootstrap/SicFront), the library of the front, which other tools reuse: it does no input or output, and each of its decisions is in the module of its concept, with the theorem that states what it accepts.

The rules of the section [Formalization](#formalization) on the module system of Lean, the imports and the proofs hold for these modules too, and their declarations are in the namespace `SicFront`.
`nix run '.#sic-bootstrap' -- <file>` builds the compiler and runs it on a file, and the check `bootstrap` runs it on the cases that its theorems do not cover: the command line, the reading of the file into the bytes that the front receives, and the message and the position of each kind of refusal.

## Pull Requests

Pull requests follow these rules:

- The merge queue merges a pull request with a merge commit once its merge with `main` passes the checks, and the commits it brings are exactly the ones that were reviewed.
- Never rewrite the history of a pull request once pushed: make every change, including those asked by the review, a new commit, meaningful on its own, so that the review stays readable.
- A pull request needs no update from `main`, since the merge queue checks its merge with `main`.
  When it conflicts with `main`, merge `main` into it (`git merge --signoff origin/main`) and resolve the conflict in that merge commit.

## Development Environment

Install [Nix](https://nixos.org/), with flakes enabled, on Linux (x86_64 or aarch64) or macOS (Apple silicon).
`nix develop` provides every tool the checks use, at the versions of the nixpkgs commit pinned by [`flake.lock`](flake.lock).
With [direnv](https://direnv.net/), [`.envrc`](.envrc) loads it when entering the repository, once allowed with `direnv allow` after reading it.

[`flake.nix`](flake.nix) builds its checks and setups with the modules of [devkit](https://github.com/sic-lang/devkit), whose [skills](https://github.com/sic-lang/devkit/tree/main/skills) describe those that the modules provide.
`nix run '.#setup'` runs every setup you confirm, and `nix run '.#setup-<name>'` one of them.
The flake adds `setup-vscode`, which writes the recommended extensions and settings of VS Code to `.vscode/`, a directory that Git ignores.
It never overwrites a file that differs from the recommended one unless given `--force`, so that the files are yours to customize.

[Claude Code](https://code.claude.com/docs/en/overview) reads devkit's skills from its plugin, which each clone installs as the [`claude-code` skill](https://github.com/sic-lang/devkit/blob/main/skills/claude-code/SKILL.md) describes.

## Checks

`nix run '.#check'` runs every check of the pull requests, and `nix run '.#check-<name>'` one of them, such as `nix run '.#check-reuse'`.

## Site

`nix run '.#build-site'` builds into `book/` the site that GitHub Pages publishes at each push to `main`, so that `book/index.html` shows it as it will be published.
The site has three parts, in this order:

- the book of the correspondence between the RFCs and the formalization, whose pages [`theory/Correspondence.lean`](theory/Correspondence.lean) writes, with each formula of the RFCs and the source of the declarations that formalize it, after a page of how many of the names of each page are formalized;
- the graph of the imports of the modules of `Sic/` with the rules of their imports, which [`theory/Imports.lean`](theory/Imports.lean) writes;
- the documentation of the metatheory and of the front of the bootstrap compiler, which `nix run '.#docs'` generates with [doc-gen4](https://github.com/leanprover/doc-gen4), in `book/theory/`.

The flake pins the commit of the RFCs whose names the pages list: `nix flake update rfcs` follows their changes.

## Contributions of Agents

Contributors may have AI agents prepare, submit and integrate contributions on their behalf.
The person for whom the agents work answers for everything that they submit and integrate.
Signing off a commit certifies the [Developer Certificate of Origin](#developer-certificate-of-origin), not a review of the commit.

## Developer Certificate of Origin

By signing off a commit, you certify that you have the right to submit it under the license of the repository, as described by the [Developer Certificate of Origin 1.1](https://developercertificate.org/).

Trailers end the commit message, sorted alphabetically (e.g. `Co-Authored-By`, then `Signed-off-by`): write the other trailers at the end of the message, and let `git commit -s` add the sign-off after them.
