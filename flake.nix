{
  description = "Development environment of Sic";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-parts = {
      url = "github:hercules-ci/flake-parts";
      inputs.nixpkgs-lib.follows = "nixpkgs";
    };
    devkit = {
      url = "github:sic-lang/devkit";
      inputs.flake-parts.follows = "flake-parts";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    # The RFCs that the metatheory formalizes, whose names the pages of the correspondence list.
    # The input follows the branch of RFC 36, which is under review.
    rfcs = {
      url = "github:sic-lang/rfcs/type-system";
      flake = false;
    };
    # The formalizations that Sic/ follows, at the commits of their counterparts in the doc strings.
    ade = {
      url = "github:graded-type-theory/graded-type-theory/1f720ee636cb16aec130cc1ddc1c32acea8809d0";
      flake = false;
    };
    pujet = {
      url = "github:loic-p/logrel-mltt/ef332527cb2203216ffe9d59b82e98ff13b2db3d";
      flake = false;
    };
  };

  outputs =
    inputs:
    inputs.flake-parts.lib.mkFlake { inherit inputs; } {
      imports = with inputs.devkit.flakeModules; [
        checks
        claude-code
        commands
        commits
        editorconfig
        envrc
        files
        github-actions
        licenses
        nix
        setups
        shell
        yaml
      ];
      # The popular systems for which all the tools are in nixpkgs' binary cache.
      systems = [
        "aarch64-darwin"
        "aarch64-linux"
        "x86_64-linux"
      ];
      perSystem =
        {
          config,
          lib,
          pkgs,
          ...
        }:
        let
          inherit (config.devkit) mkCommand mkSetup;
          inherit (config.devkit.formats) json;
          inherit (inputs) rfcs;
          # The Lean that Lake records in the traces of its builds, which it rebuilds when it
          # changes: Lake takes the hash that lean --githash prints, empty for the Lean of nixpkgs,
          # so it would keep the builds of another Lean, unless LEAN_GITHASH gives it.
          # Its path in the Nix store changes with its version, and with every other change of its
          # build by nixpkgs.
          leanEnv.LEAN_GITHASH = "${pkgs.lean4}";
          # The command that lists the sources of the libraries and the executables of each Lake
          # package, by its directory, each followed by a NUL character: those that Git does not
          # ignore, tracked or not, so that the checks read a new module before Git tracks it.
          leanSources =
            lib.mapAttrs
              (
                package: patterns:
                "git ls-files -z --cached --others --exclude-standard ${
                  lib.escapeShellArgs (map (pattern: "${package}/${pattern}") patterns)
                }"
              )
              {
                bootstrap = [
                  "SicFront/*.lean"
                  "Main.lean"
                ];
                theory = [
                  "Sic/*.lean"
                  "SicExample/*.lean"
                  "Scripts/*.lean"
                ];
              };
          # The command that runs the import minimizer of Lake on the modules of the Lake package of
          # the directory `package`, with the arguments of the check that runs it, after building
          # the package, since it refuses a package whose builds are out of date.
          # It reads every module, since the libraries have no root module that imports them all.
          shakePackage = package: ''
            lake --dir ${package} build --wfail
            ${leanSources.${package}} |
              sed -z 's#^${package}/##; s#\.lean$##; s#/#.#g' |
              xargs -0 lake --dir ${package} shake "$@"
          '';
          # The files of the RFCs at the pinned commit, to which the pages of the correspondence
          # link.
          rfcsUrl = "https://github.com/sic-lang/rfcs/blob/${rfcs.rev}";
          # The extension of Asciidoctor that prints, as JSON, the title of a document and its
          # blocks of math, those of its AsciiDoc table cells included, each with the heading and
          # the identifier of its section.
          # A cell of style AsciiDoc holds a document of its own, which has no parent: the walk up
          # from a block goes from such a document to its cell.
          mathBlocks = pkgs.writeText "math-blocks.rb" ''
            require 'json'

            Asciidoctor::Extensions.register do
              tree_processor do
                process do |document|
                  cells = document.find_by(context: :table_cell, traverse_documents: true)
                    .select { |cell| cell.style == :asciidoc }
                    .to_h { |cell| [cell.inner_document, cell] }
                  blocks = document
                    .find_by(context: :stem, style: 'latexmath', traverse_documents: true)
                    .map do |block|
                      section = block.parent
                      until section.nil? || section.context == :section
                        section = section.parent || cells[section]
                      end
                      { heading: section&.title, anchor: section&.id, source: block.source }
                    end
                  puts JSON.generate({ title: document.doctitle, blocks: blocks })
                  nil
                end
              end
            end
          '';
          # The title and the blocks of math of each AsciiDoc file of the RFCs, in a JSON file at
          # its path followed by .json, which Correspondence.lean reads.
          # Asciidoctor gives each section the identifier that the book of the RFCs and GitHub give
          # it.
          rfcsMath = pkgs.runCommand "rfcs-math" { nativeBuildInputs = [ pkgs.asciidoctor ]; } ''
            mkdir "$out"
            cd ${rfcs}
            find text -name '*.adoc' -print0 | while IFS= read -r -d "" file; do
              mkdir -p "$out/$(dirname "$file")"
              asciidoctor --failure-level=WARN -a idprefix= -a idseparator=- -r ${mathBlocks} \
                -o /dev/null "$file" >"$out/$file.json"
            done
          '';
          # The formalizations that Sic/ follows, by the key of their entry in the bibliography of
          # the documentation, which the counterparts of the doc strings cite.
          formalizations = {
            ADE = {
              source = inputs.ade;
              author = "Andreas Abel and Nils Anders Danielsson and Oskar Eriksson";
              title =
                "An Agda Formalization of Graded Modal Type Theory with Erasure, First-Class"
                + " Universe Levels, Quotient Types and Opaque Definitions";
              repository = "https://github.com/graded-type-theory/graded-type-theory";
            };
            Pujet = {
              source = inputs.pujet;
              author = "Loïc Pujet";
              title = "A Logical Relation for MLTT using Indexed Inductive Types";
              repository = "https://github.com/loic-p/logrel-mltt";
            };
          };
          # The files of each formalization, in a directory named after its key, which
          # Counterparts.lean reads.
          formalizationFiles = pkgs.linkFarm "formalizations" (
            lib.mapAttrs (_: formalization: formalization.source) formalizations
          );
          # The bibliography of the documentation, which doc-gen4 reads from docs/references.bib of
          # its package: an entry for each formalization, whose URL names the commit of its input,
          # and whose year is that of the commit.
          references = pkgs.writeText "references.bib" (
            lib.concatStrings (
              lib.mapAttrsToList (key: formalization: ''
                @misc{${key},
                  author = {${formalization.author}},
                  title = {${formalization.title}},
                  year = {${lib.substring 0 4 formalization.source.lastModifiedDate}},
                  url = {${formalization.repository}/tree/${formalization.source.rev}},
                }
              '') formalizations
            )
          );
          # Mermaid 12, in place of the Mermaid 11.6.0 that mdbook-mermaid 0.17.1 bundles, whose
          # layout stretches the boxes of the graph of the imports far wider than their modules.
          mermaidJs = pkgs.fetchurl {
            url = "https://cdn.jsdelivr.net/npm/mermaid@12.2.0/dist/mermaid.min.js";
            hash = "sha256-qKam+AWwdKgmGiglyG+ZyAVKyzs19Qu34kpPnyw8O58=";
          };
          # Lake fetches doc-gen4, whose libraries need a C compiler.
          docs = mkCommand {
            name = "docs";
            packages = [
              pkgs.findutils
              pkgs.gnused
              pkgs.lean4
              pkgs.stdenv.cc
            ];
            text = ''
              cd theory
              install -D -m 644 ${references} docbuild/docs/references.bib
              {
                find Sic SicExample ../bootstrap/SicFront -name "*.lean" |
                  sed 's|^\.\./bootstrap/||' | LC_ALL=C sort |
                  sed 's|\.lean$||; s|/|.|g; s|^|import |'
                echo
                echo "/-! The modules of the metatheory and of the front," \
                  "imported so that doc-gen4 documents them all. -/"
              } >docbuild/SicDocs.lean
              lake --dir docbuild build SicDocs:docs
              echo "The documentation is in $PWD/docbuild/.lake/build/doc."
            '';
          };
          buildSite = mkCommand {
            name = "build-site";
            packages = [
              pkgs.lean4
              pkgs.mdbook
              pkgs.mdbook-katex
              pkgs.mdbook-mermaid
            ];
            text = ''
              rm -rf site book
              mkdir site
              ln -s ../README.md site/introduction.md
              ln -s ../LICENSES site/LICENSES
              lake --dir theory build --wfail
              {
                printf '[Introduction](introduction.md)\n\n'
                lake --dir theory env lean --run theory/Correspondence.lean ${rfcsMath} ${rfcsUrl} \
                  site theory/Sic theory/SicExample
                lake --dir theory env lean --run theory/Imports.lean theory/imports.toml \
                  site/imports.md theory/Sic
                printf -- '- [Imports](imports.md)\n'
              } >site/SUMMARY.md
              # The install command of mdbook-mermaid writes its JavaScript files next to the
              # book.toml that it rewrites: a temporary one keeps that of the repository as it is.
              mermaid=$(mktemp -d)
              trap 'rm -rf "$mermaid"' EXIT
              touch "$mermaid/book.toml"
              RUST_LOG=warn mdbook-mermaid install "$mermaid"
              cp "$mermaid"/*.js .
              install -m 644 ${mermaidJs} mermaid.min.js
              mdbook build
              ${lib.getExe docs.run}
              cp -r theory/docbuild/.lake/build/doc book/theory
            '';
          };
          # The bootstrap compiler, built from bootstrap/ and from the modules of theory/ that the
          # front imports, which Lake builds for the dependency of bootstrap/ on theory/.
          sicBootstrap = pkgs.buildLakePackage (finalAttrs: {
            pname = "sic-bootstrap";
            version = "0";
            src = lib.fileset.toSource {
              root = ./.;
              fileset = lib.fileset.unions [
                ./bootstrap
                ./theory/Sic
                ./theory/lakefile.toml
                ./theory/lake-manifest.json
              ];
            };
            sourceRoot = "${finalAttrs.src.name}/bootstrap";
            # Lake writes the builds of theory/ into theory/.lake, and the unpacking makes only the
            # source root writable.
            postUnpack = ''
              chmod -R u+w "$sourceRoot/../theory"
            '';
            buildTargets = [ "sic-bootstrap" ];
            isLibrary = false;
            meta.mainProgram = "sic-bootstrap";
          });
        in
        {
          devkit.commandEnv = args: lib.optionalAttrs (lib.elem pkgs.lean4 args.packages) leanEnv;

          devkit.commands = {
            build-site = {
              command = buildSite;
              description = "Build the site that GitHub Pages serves into book/";
            };
            docs = {
              command = docs;
              description = "Generate the documentation of the metatheory and of the front";
            };
          };

          devkit.checks = {
            # The cases that the theorem SicFront.accepts_iff on the decision does not cover: the
            # command line; the reading of the file into the bytes that the decision receives, which
            # would accept a refused file if it dropped, converted or added bytes; the outcome of an
            # accepted file of declarations and definitions; and the message, the line and the
            # column of each kind of refusal.
            # The check writes the inputs, since the EditorConfig of the repository asks every
            # committed file for a final newline and valid UTF-8.
            bootstrap.command = ''
              program=${lib.getExe sicBootstrap}
              inputs=$(mktemp -d)
              outputs=$(mktemp -d)
              trap 'rm -rf "$inputs" "$outputs"' EXIT
              cd "$inputs"
              : >empty
              : >other-empty
              : >-
              : >-x
              # The declarations of the types Bool and Flag, which cases put at their head.
              bool=$'Bool : type 0 := data\n  | false : Bool\n  | true : Bool\n'
              flag=$'Flag : type 0 := data\n  | off : Flag\n  | on : Flag\n'
              printf '%sb : Bool := true\nc : Bool := b\n' "$bool" >bool
              printf 'Empty : type 0 := data\n' >empty-type
              printf '%s%sf : Flag := on\nb : Bool := false\n' "$bool" "$flag" >two-types
              printf '%sb : Bool := true\nFlag : type 0 := data\n  | on : Flag\n' "$bool" \
                >declaration-after-definition
              printf '%smatch : Bool := true\nwhere : Bool := match\n' "$bool" >other-languages
              printf a >letter
              printf '\0' >nul
              printf '\377' >invalid-utf-8
              printf '\357\273\277' >byte-order-mark
              printf '\n' >newline
              printf 'b : Bool := true\r\n' >carriage-return
              printf 'b : Bool := true' >no-final-line-feed
              printf 'b\t: Bool := true\n' >tab
              printf 'b  : Bool := true\n' >two-spaces
              printf 'b : Bool = true\n' >equal-sign
              printf 'b : 1 := true\n' >digit-as-type
              printf 'b : Bool := true\nc: Bool := b\n' >second-line
              printf 'Bool : type 0 := data\n | true : Bool\n' >one-space
              printf 'Bool : type 0 := data\n  true : Bool\n' >no-bar
              printf 'Bool : type 0 := data\n  |true : Bool\n' >no-space-after-bar
              printf 'Bool : type 0 := data\n   | true : Bool\n' >three-spaces
              printf 'Bool : type 0 := data\n\n  | true : Bool\n' >blank-line
              printf '%sb : Bool := true\n  | c : Bool\n' "$bool" >constructor-after-definition
              printf 'b : Bool :=\ntrue\n' >body-on-next-line
              printf 'Bool : type 0 := \n' >space-after-colon-equals
              printf 'Bool : type 0 :=\n' >no-body
              printf 'b : Bool :=true\n' >no-space-after-colon-equals
              printf 'Bool : type 1 := data\n' >level-other-than-0
              printf 'Bool : type 0 = data\n' >equal-sign-after-level
              printf 'b : Bool := true 1\n' >level-other-than-0-in-body
              printf 'Bool : type 0 := data x\n' >name-after-data
              printf 'b : Bool := true 00\n' >after-level
              printf 'b : Bool := true\n' >undeclared
              printf 'Bool : Type 0 := data\n' >keyword-case
              printf 'type : type 0 := data\n' >prelude-name-as-type
              printf 'Bool : type 0 := data\n  | type : Bool\n' >prelude-name-as-constructor
              printf '%stype : Bool := true\n' "$bool" >prelude-name-as-constant
              printf 'data : type 0 := data\n' >data-as-type-name
              printf 'Bool : type 0 := data\n  | data : Bool\n' >data-as-constructor-name
              printf '%sdata : Bool := true\n' "$bool" >data-as-constant-name
              printf 'Bool : type 0 := Data\n  | true : Bool\n' >constructor-after-another-body
              printf '%sb : Bool := true 0\n  | c : Bool\n' "$bool" >constructor-after-level
              printf 'Bool : type := data\n' >type-without-level
              printf '%sb : Bool 0 := true\n' "$bool" >level-on-type
              printf '%sb : Bool := true 0\n' "$bool" >level-on-constructor
              printf 'Bool : type 0 := data 0\n' >level-on-data
              printf '%sFlag : Bool := data\n' "$bool" >not-a-sort
              printf 'Flag : data := data\n' >data-as-sort
              printf 'Bool : type 0 := data\n  | true : Flag\n' >constructor-type
              printf 'Bool : type 0 := data\n  | true : type 0\n' >sort-as-constructor-type
              printf 'Bool : type 0 := data\n  | true : Bool 0\n' >level-on-constructor-type
              printf 'Bool : type 0 := data\n  | true : data\n' >data-as-constructor-type
              printf 'Bool : type 0 := data\n  | true : Bool\n  | true : Bool\n' >same-constructor
              printf 'Bool : type 0 := data\n  | Bool : Bool\n' >constructor-as-its-type
              printf '%strue : Bool := false\n' "$bool" >constant-as-constructor
              printf '%s%s' "$bool" "$bool" >redeclaration
              printf 'B : type 0 := Bool\n' >sort-as-type
              printf '%sb : Bool := type 0\n' "$bool" >sort-as-body
              printf 'Empty : type 0 := data\n%sx : Empty := true\n' "$bool" >term-of-empty-type
              printf '%s%sb : Flag := true\n' "$bool" "$flag" >term-of-another-type
              printf '%sb : Bool := c\n' "$bool" >not-defined
              printf '%sb : Bool := c\nc : Bool := true\n' "$bool" >defined-below
              printf '%sb : Bool := b\n' "$bool" >itself
              printf '%sb : Bool := true\nb : Bool := false\n' "$bool" >redefinition
              printf '%sb : true := true\n' "$bool" >constructor-as-type
              printf '%sb : Bool := true\nc : b := true\n' "$bool" >constant-as-type
              printf '%sd : data := true\n' "$bool" >data-as-type
              printf '%sb : Bool := Bool\n' "$bool" >type-as-body
              printf '%strue : c := Bool\n' "$bool" >three-faults
              printf '%sb : true := c\n' "$bool" >two-faults
              failed=0
              # Runs the program on the arguments after the fourth, and records the failure of the
              # case $1 unless the program exits with the status $2, writes nothing to its standard
              # output, and writes to its standard error the line $4 when $3 is exactly, or text
              # that starts with $4 when $3 is starting.
              check() {
                local name=$1 status=$2 match=$3 expected=$4 got=0 stdout stderr compared
                shift 4
                "$program" "$@" >"$outputs/stdout" 2>"$outputs/stderr" || got=$?
                # The streams keep their final newlines, which a command substitution removes.
                stdout=$(cat "$outputs/stdout" && echo .)
                stdout=''${stdout%.}
                stderr=$(cat "$outputs/stderr" && echo .)
                stderr=''${stderr%.}
                case $match in
                exactly)
                  compared=$stderr
                  if [[ -n $expected ]]; then
                    expected+=$'\n'
                  fi
                  ;;
                starting)
                  compared=''${stderr:0:''${#expected}}
                  ;;
                esac
                if [[ $got != "$status" || -n $stdout || $compared != "$expected" ]]; then
                  printf '%s: status %s, standard output %q, standard error %q\n' \
                    "$name" "$got" "$stdout" "$stderr" >&2
                  failed=1
                fi
              }
              # Checks that the program refuses the file $2, in the case $1, at the line and the
              # column $3 with the message $4.
              refused() {
                check "$1" 1 exactly "$2:$3: error: $4" "$2"
              }
              check empty 0 exactly "" empty
              check bool 0 exactly "" bool
              check "empty type" 0 exactly "" empty-type
              check "two types" 0 exactly "" two-types
              check "declaration after a definition" 0 exactly "" declaration-after-definition
              check "words of other languages" 0 exactly "" other-languages
              refused letter letter 1:2 "expected a space"
              start="expected a name or the end of the file"
              refused NUL nul 1:1 "$start"
              refused "invalid UTF-8" invalid-utf-8 1:1 "$start"
              refused "byte order mark" byte-order-mark 1:1 "$start"
              refused newline newline 1:1 "$start"
              end="expected a space or a line feed"
              refused "carriage return" carriage-return 1:17 "$end"
              refused "no final line feed" no-final-line-feed 1:17 "$end"
              refused tab tab 1:2 "expected a space"
              refused "two spaces" two-spaces 1:3 "expected \`:\`"
              refused "equal sign" equal-sign 1:10 "expected \`0\` or \`:=\`"
              refused "digit as type" digit-as-type 1:5 "expected a name"
              refused "second line" second-line 2:2 "expected a space"
              refused "one space" one-space 2:2 "expected a space"
              refused "no bar" no-bar 2:3 "expected \`|\`"
              refused "no space after the bar" no-space-after-bar 2:4 "expected a space"
              refused "three spaces" three-spaces 2:3 "expected \`|\`"
              refused "blank line" blank-line 2:1 "expected a space, a name or the end of the file"
              refused "constructor after a definition" constructor-after-definition 4:13 \
                "constructors follow \`true\`, which is not \`data\`"
              refused "body on the next line" body-on-next-line 1:12 "expected a space"
              refused "space after :=" space-after-colon-equals 1:18 "expected a name"
              refused "no body" no-body 1:17 "expected a space"
              refused "no space after :=" no-space-after-colon-equals 1:12 \
                "expected a space"
              refused "level other than 0" level-other-than-0 1:13 "expected \`0\` or \`:=\`"
              refused "equal sign after a level" equal-sign-after-level 1:15 "expected \`:=\`"
              refused "level other than 0 in a body" level-other-than-0-in-body 1:18 \
                "expected \`0\`"
              refused "name after data" name-after-data 1:23 "expected \`0\`"
              refused "after a level" after-level 1:19 "expected a line feed"
              refused undeclared undeclared 1:5 "\`Bool\` is not defined above"
              refused "keyword case" keyword-case 1:8 "\`Type\` is not defined above"
              prelude="\`type\` is already defined by the prelude"
              refused "prelude name as type" prelude-name-as-type 1:1 "$prelude"
              refused "prelude name as constructor" prelude-name-as-constructor 2:5 "$prelude"
              refused "prelude name as constant" prelude-name-as-constant 4:1 "$prelude"
              prelude="\`data\` is already defined by the prelude"
              refused "data as the name of a type" data-as-type-name 1:1 "$prelude"
              refused "data as the name of a constructor" data-as-constructor-name 2:5 "$prelude"
              refused "data as the name of a constant" data-as-constant-name 4:1 "$prelude"
              refused "constructor after another body" constructor-after-another-body 1:18 \
                "constructors follow \`Data\`, which is not \`data\`"
              refused "constructor after a level" constructor-after-level 4:13 \
                "constructors follow \`true 0\`, which is not \`data\`"
              refused "type without level" type-without-level 1:8 "\`type\` needs a level"
              refused "level on a type" level-on-type 4:5 "\`Bool\` takes no level"
              refused "level on a constructor" level-on-constructor 4:13 "\`true\` takes no level"
              refused "level on data" level-on-data 1:18 "\`data\` takes no level"
              refused "not a sort" not-a-sort 4:8 "\`Bool\` is not a sort"
              refused "data as sort" data-as-sort 1:8 "\`data\` is not a sort"
              declared="is not the declared type \`Bool\`"
              refused "constructor type" constructor-type 2:12 "\`Flag\` $declared"
              refused "sort as constructor type" sort-as-constructor-type 2:12 \
                "\`type 0\` $declared"
              refused "level on a constructor type" level-on-constructor-type 2:12 \
                "\`Bool 0\` $declared"
              refused "data as constructor type" data-as-constructor-type 2:12 "\`data\` $declared"
              refused "same constructor" same-constructor 3:5 "\`true\` is already defined"
              refused "constructor as its type" constructor-as-its-type 2:5 \
                "\`Bool\` is already defined"
              refused "constant as constructor" constant-as-constructor 4:1 \
                "\`true\` is already defined"
              refused redeclaration redeclaration 4:1 "\`Bool\` is already defined"
              refused "sort as type" sort-as-type 1:5 "\`type 0\` is not a data type"
              refused "sort as body" sort-as-body 4:13 \
                "\`type 0\` is not a term of the type \`Bool\`"
              refused "term of the empty type" term-of-empty-type 5:14 \
                "\`true\` is not a term of the type \`Empty\`"
              refused "term of another type" term-of-another-type 7:13 \
                "\`true\` is not a term of the type \`Flag\`"
              refused "not defined" not-defined 4:13 "\`c\` is not defined above"
              refused "defined below" defined-below 4:13 "\`c\` is not defined above"
              refused itself itself 4:13 "\`b\` is not defined above"
              refused redefinition redefinition 5:1 "\`b\` is already defined"
              refused "constructor as type" constructor-as-type 4:5 "\`true\` is not a type"
              refused "constant as type" constant-as-type 5:5 "\`b\` is not a type"
              refused "data as type" data-as-type 4:5 "\`data\` is not a type"
              refused "type as body" type-as-body 4:13 "\`Bool\` is not a term of the type \`Bool\`"
              refused "three faults" three-faults 4:1 "\`true\` is already defined"
              refused "two faults" two-faults 4:5 "\`true\` is not a type"
              check missing 2 starting "sic-bootstrap: missing: " missing
              check "no argument" 2 exactly "usage: sic-bootstrap <file>"
              check "two arguments" 2 exactly "usage: sic-bootstrap <file>" empty other-empty
              check dash 0 exactly "" -
              check "leading dash" 0 exactly "" -x
              exit "$failed"
            '';
            flake.command = "nix flake check --quiet";
            lean = {
              command = ''
                lake --dir theory build --wfail
                lake --dir theory env lean --run theory/Replay.lean theory/Sic theory/SicExample
                lake --dir theory env lean --run theory/CheckAxioms.lean \
                  theory/Sic theory/SicExample
                lake --dir bootstrap build --wfail
                lake --dir bootstrap env lean --run theory/Replay.lean bootstrap/SicFront
                lake --dir bootstrap env lean --run theory/CheckAxioms.lean bootstrap/SicFront
              '';
              # The executable of bootstrap/ is compiled to C, and the Lean of nixpkgs has no C
              # compiler of its own.
              packages = [
                pkgs.lean4
                pkgs.stdenv.cc
              ];
            };
            correspondence = {
              command = ''
                lake --dir theory build --wfail
                lake --dir theory env lean --run theory/Correspondence.lean ${rfcsMath} ${rfcsUrl} \
                  "$(mktemp -d)" theory/Sic theory/SicExample >/dev/null
              '';
              packages = [ pkgs.lean4 ];
            };
            counterparts = {
              command = ''
                lake --dir theory build --wfail
                lake --dir theory env lean --run theory/Counterparts.lean ${formalizationFiles} \
                  theory/Sic theory/SicExample
              '';
              packages = [ pkgs.lean4 ];
            };
            imports = {
              command = ''
                lake --dir theory build --wfail
                lake --dir theory env lean --run theory/Imports.lean theory/imports.toml \
                  "$(mktemp)" theory/Sic
              '';
              packages = [ pkgs.lean4 ];
            };
            # A single order of the imports, so that the place of an import never depends on who
            # added it.
            import-order = {
              command = ''
                { ${leanSources.theory} && ${leanSources.bootstrap}; } |
                  xargs -0 awk -f ${pkgs.writeText "import-order.awk" ''
                    function fail() {
                      if (!(FILENAME in failed)) {
                        failed[FILENAME]
                        print FILENAME
                      }
                    }
                    FNR == 1 { public = ""; private = "" }
                    /^public import / {
                      if (private != "" || $0 < public) fail()
                      public = $0
                    }
                    /^import / {
                      if ($0 < private) fail()
                      private = $0
                    }
                    END {
                      if (length(failed) > 0) {
                        print "These modules do not list their imports in order: move their" \
                          " public imports before their private ones, and sort the imports of" \
                          " each kind alphabetically."
                        exit 1
                      }
                    }
                  ''}
              '';
              packages = [
                pkgs.findutils
                pkgs.gawk
              ];
            };
            markdownlint = {
              command = "markdownlint-cli2 '**/*.md'";
              packages = [ pkgs.markdownlint-cli2 ];
            };
            # The import minimizer of Lake takes the arguments of the check, so that
            # `nix run '.#check-shake' -- --fix` applies its fixes.
            shake = {
              command = lib.concatMapStrings shakePackage [
                "theory"
                "bootstrap"
              ];
              # The executable of bootstrap/ is compiled to C, and the Lean of nixpkgs has no C
              # compiler of its own.
              packages = [
                pkgs.findutils
                pkgs.gnused
                pkgs.lean4
                pkgs.stdenv.cc
              ];
            };
            # The files Git does not ignore, since Taplo reads no .gitignore, while Lake fetches
            # packages with TOML files.
            taplo = {
              command = ''
                git ls-files -z --cached --others --exclude-standard '*.toml' |
                  xargs -0 taplo fmt --check
              '';
              packages = [
                pkgs.findutils
                pkgs.taplo
              ];
            };
            typos = {
              command = "typos";
              packages = [ pkgs.typos ];
            };
          };

          # Written by Lake, with its own indentation.
          devkit.editorconfig.settings.sections."lake-manifest.json".indent_size = "unset";

          # The builds of the Lake packages, which the Lean checks would otherwise redo from scratch
          # on every run.
          # They depend on the dependencies of each package, locked by its manifest, and on the Lean
          # of nixpkgs, locked by flake.lock, since the lean-toolchain files are not tracked.
          devkit.github-actions.cache = {
            directories = [
              "bootstrap/.lake"
              "theory/.lake"
            ];
            keyFiles = [
              "bootstrap/lake-manifest.json"
              "flake.lock"
              "theory/lake-manifest.json"
            ];
          };

          devkit.setups.vscode = {
            description = "Write the recommended VS Code configuration to .vscode/";
            command = mkSetup {
              name = "setup-vscode";
              mode = "644";
              files = {
                # One extension per tool of the checks, and the one that reviews the pull requests
                # in the editor, where the Lean extension shows the proofs.
                ".vscode/extensions.json" = json.generate "extensions.json" {
                  recommendations = [
                    "davidanson.vscode-markdownlint"
                    "editorconfig.editorconfig"
                    "github.vscode-github-actions"
                    "github.vscode-pull-request-github"
                    "jnoortheen.nix-ide"
                    "leanprover.lean4"
                    "mkhl.direnv"
                    "mkhl.shfmt"
                    "redhat.vscode-yaml"
                    "tamasfe.even-better-toml"
                    "tekumara.typos-vscode"
                    "timonwong.shellcheck"
                  ];
                };
                ".vscode/settings.json" = json.generate "settings.json" {
                  # Lines are not wrapped at a fixed length.
                  "[markdown]"."editor.wordWrap" = "on";
                  # The binaries of the development shell, loaded by direnv, instead of the bundled
                  # ones.
                  "evenBetterToml.taplo.bundled" = false;
                  "shellcheck.executablePath" = "shellcheck";
                  # The nixd language server, which then formats with nixfmt instead of
                  # nix.formatterPath.
                  "nix.enableLanguageServer" = true;
                  "nix.serverPath" = "nixd";
                  "nix.serverSettings".nixd.formatting.command = [ "nixfmt" ];
                  # Lean comes from the development shell, without its version manager elan, whose
                  # absence the extension would report at every start.
                  "lean4.showSetupWarnings" = false;
                };
              };
            };
          };

          devkit.shell = {
            packages = [ pkgs.nixd ];
            # Lake run in the shell, and the language server of Lean that the editors start from
            # it, trace the same Lean as the commands.
            env = leanEnv;
            # The Lean extension of VS Code requires the version of Lean in the lean-toolchain of
            # each Lake package, which Git ignores: written from the Lean of the shell, it always
            # matches flake.lock.
            shellHook = ''
              root=$(${lib.getExe pkgs.git} rev-parse --show-toplevel)
              for package in bootstrap theory; do
                echo "leanprover/lean4:v${pkgs.lean4.version}" >"$root/$package/lean-toolchain"
              done
            '';
          };

          # The flake check builds, and so lints, every command, even those that no check runs.
          checks = lib.mapAttrs (_: command: command.command.run) config.devkit.commands;

          packages.sic-bootstrap = sicBootstrap;
        };
    };
}
