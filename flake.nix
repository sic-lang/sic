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
    # The RFCs that the metatheory formalizes, whose names the pages of the correspondence list:
    # flake.lock pins the commit of the branch of RFC 36 until it is merged.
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
          # Lists the sources of the libraries of theory/, each followed by a NUL character: those
          # that Git does not ignore, tracked or not, so that the checks read a new module before
          # Git tracks it.
          librarySources = "git ls-files -z --cached --others --exclude-standard ${
            lib.escapeShellArgs [
              "theory/Sic/*.lean"
              "theory/SicExample/*.lean"
              "theory/Scripts/*.lean"
            ]
          }";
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
          # The title and the blocks of math of each AsciiDoc file of the RFCs, as Asciidoctor
          # parses them with the attributes on the identifiers of the book of the RFCs, which
          # GitHub sets too, failing on any warning: a JSON file at the path of each file followed
          # by .json, which Correspondence.lean reads.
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
          # Generates the documentation of the metatheory with doc-gen4, in
          # theory/docbuild/.lake/build/doc: Lake fetches doc-gen4, whose libraries need a C
          # compiler, and the facet docs of the module SicDocs documents every module it imports,
          # with the bibliography.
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
                find Sic SicExample -name "*.lean" | LC_ALL=C sort |
                  sed 's|\.lean$||; s|/|.|g; s|^|import |'
                echo
                echo "/-! The modules of the metatheory," \
                  "imported so that doc-gen4 documents them all. -/"
              } >docbuild/SicDocs.lean
              lake --dir docbuild build SicDocs:docs
              echo "The documentation is in $PWD/docbuild/.lake/build/doc."
            '';
          };
          # Builds into book/ the site that GitHub Pages serves: the book of the correspondence,
          # whose introduction is the README and whose pages Correspondence.lean writes into site/,
          # and the documentation of the metatheory in book/theory/.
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
              # The JavaScript files of mdbook-mermaid, which its install command writes next to the
              # book.toml it rewrites: a temporary one, which keeps that of the repository as it is.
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
              description = "Generate the documentation of the metatheory";
            };
          };

          devkit.checks = {
            flake.command = "nix flake check --quiet";
            # Builds the Lean package of the metatheory, whose proofs the kernel of Lean checks,
            # replays in the kernel the declarations of the modules that have a source, which
            # catches those added without checking them, and checks the axioms they depend on; a
            # warning fails it too.
            lean = {
              command = ''
                lake --dir theory build --wfail
                lake --dir theory env lean --run theory/Replay.lean theory/Sic theory/SicExample
                lake --dir theory env lean --run theory/CheckAxioms.lean \
                  theory/Sic theory/SicExample
              '';
              packages = [ pkgs.lean4 ];
            };
            # Relates the declarations of the metatheory to the names of the RFCs, which fails if
            # one of them gives a name that no RFC has.
            correspondence = {
              command = ''
                lake --dir theory build --wfail
                lake --dir theory env lean --run theory/Correspondence.lean ${rfcsMath} ${rfcsUrl} \
                  "$(mktemp -d)" theory/Sic theory/SicExample >/dev/null
              '';
              packages = [ pkgs.lean4 ];
            };
            # Checks the counterparts that the doc strings name in the formalizations that Sic/
            # follows, which fails with the declaration and the counterpart that is ill-formed, that
            # cites an entry that the bibliography does not have, or that names a file or a name
            # that the formalization does not have.
            counterparts = {
              command = ''
                lake --dir theory build --wfail
                lake --dir theory env lean --run theory/Counterparts.lean ${formalizationFiles} \
                  theory/Sic theory/SicExample
              '';
              packages = [ pkgs.lean4 ];
            };
            # Checks the imports of the modules of Sic/ against the rules of theory/imports.toml,
            # through the modules they import in turn, which fails with the path of the imports
            # that a rule forbids or does not allow, or with the groups that import each other in a
            # cycle.
            imports = {
              command = ''
                lake --dir theory build --wfail
                lake --dir theory env lean --run theory/Imports.lean theory/imports.toml \
                  "$(mktemp)" theory/Sic
              '';
              packages = [ pkgs.lean4 ];
            };
            # Checks that every module of the libraries of theory/ lists its public imports, then
            # its private ones, each in alphabetical order, so that the place of an import never
            # depends on who added it.
            import-order = {
              command = ''
                ${librarySources} |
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
            # Checks that every module of the libraries of theory/ imports only what it uses, and
            # publicly only what the types of its public declarations mention, with the import
            # minimizer of Lake, which takes the arguments of the check, so that
            # `nix run '.#check-shake' -- --fix` applies its fixes; it reads every module, since the
            # libraries have no root module that imports them all.
            shake = {
              command = ''
                lake --dir theory build --wfail
                ${librarySources} |
                  sed -z 's#^theory/##; s#\.lean$##; s#/#.#g' |
                  xargs -0 lake --dir theory shake "$@"
              '';
              packages = [
                pkgs.findutils
                pkgs.gnused
                pkgs.lean4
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
            # The Lean extension of VS Code requires the version of Lean in lean-toolchain, which
            # Git ignores: written from the Lean of the shell, it always matches flake.lock.
            shellHook = ''
              echo "leanprover/lean4:v${pkgs.lean4.version}" \
                >"$(${lib.getExe pkgs.git} rev-parse --show-toplevel)/theory/lean-toolchain"
            '';
          };

          # Every command, which the flake check builds, and so lints, even those that no check
          # runs.
          checks = lib.mapAttrs (_: command: command.command.run) config.devkit.commands;
        };
    };
}
