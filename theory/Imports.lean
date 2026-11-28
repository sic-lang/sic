import Lake.Toml
import Lean.Util.Path

/-!
Checks the imports of the modules of a library against the rules of `imports.toml`, and writes the
page of the graph of their imports.

A rule names modules, each with the modules below it, such as `Sic.Core.Usage.Renaming` below
`Sic.Core.Usage`, and either the modules they must not import or the only modules they may import,
and fails if one of them imports a module that it forbids or does not allow, directly or through
other modules, which it shows by the path of the imports from the one to the other; a rule or a
group that names no module fails too, so that renaming a module cannot leave a rule behind, and so
does a rule that names modules of several groups, since the page lists it in the section of its
group.
The imports are those of the modules as Lake builds them, so that the check reads the graph that
Lean uses, not a parse of the sources.

The page draws the direct imports of the library as Mermaid flowcharts, an arrow going up from each
module or group to each one it imports, so that the foundations are at the top: one flowchart of
the groups of `imports.toml`, then one for the modules of each group, with a node for each other
group that they import, and the rules of the group; every module belongs to exactly one group.
A group links to its section, and a module to the page of its documentation.
Each flowchart omits the arrows that a path of its other arrows replaces, its transitive reduction,
since a module brings the modules that it imports.

Run with the file of the rules, the file of the page and the directory of the library, `Sic/`,
whose modules it imports, as Lake builds them.
-/

open Lean Lake Toml

/-- A group of modules, drawn as a subgraph of the page. -/
structure Group where
  /-- The title of the subgraph. -/
  name : String
  /-- The modules of the group, each with the modules below it. -/
  modules : Array Name

/-- The imports that a rule constrains, by the modules it names, each with the modules below it. -/
inductive Imports where
  /-- The modules must not import these modules. -/
  | forbidden (names : Array Name)
  /-- The modules import only these modules. -/
  | allowed (names : Array Name)

/-- The modules that the imports name. -/
def Imports.names : Imports → Array Name
  | .forbidden names | .allowed names => names

/-- Whether the imports exclude the module: a module that they forbid, or that they do not allow. -/
def Imports.excludes : Imports → Name → Bool
  | .forbidden names, module => names.any (·.isPrefixOf module)
  | .allowed names, module => !names.any (·.isPrefixOf module)

/-- A rule: no module of `modules` imports, directly or not, a module that `imports` excludes. -/
structure Rule where
  /-- Why the rule holds, which the page and the failures give. -/
  reason : String
  /-- The modules that the rule constrains, each with the modules below it. -/
  modules : Array Name
  /-- The imports that the rule forbids or allows them. -/
  imports : Imports

/-- The groups and the rules of `imports.toml`. -/
structure Rules where
  /-- The groups, in the order of the file. -/
  groups : Array Group
  /-- The rules, in the order of the file. -/
  rules : Array Rule

instance : DecodeToml Group where
  decode v := do
    let t ← v.decodeTable
    return { name := ← t.decode `name, modules := ← t.decode `modules }

instance : DecodeToml Rule where
  decode v := do
    let t ← v.decodeTable
    let imports ← match ← t.decode? `forbidden, ← t.decode? `allowed with
      | some names, none => pure (Imports.forbidden names)
      | none, some names => pure (Imports.allowed names)
      | _, _ =>
        throwDecodeErrorAt v.ref "a rule needs exactly one of the keys forbidden and allowed"
    return { reason := ← t.decode `reason, modules := ← t.decode `modules, imports }

/-- Reads the groups and the rules of a TOML file. -/
def readRules (file : System.FilePath) : IO Rules := do
  let ictx := Parser.mkInputContext (← IO.FS.readFile file) file.toString
  let table ← match ← (loadToml ictx).toBaseIO with
    | .ok table => pure table
    | .error log => throw <| IO.userError s!"{file}: {← log.toList.mapM (·.toString)}"
  let decode : EDecodeM Rules := do
    return { groups := ← table.decode `group, rules := ← table.decode `rule }
  match decode #[] with
  | .ok rules _ => return rules
  | .error _ errors => throw <| IO.userError s!"{file}: {errors.toList.map (·.msg)}"

/-- Whether the module is `name` or below it. -/
def Lean.Name.covers (name module : Name) : Bool := name.isPrefixOf module

/-- The index of the group that holds the module, or every module below `name`, if there is one. -/
def Rules.groupOf (rules : Rules) (name : Name) : Option Nat :=
  rules.groups.findIdx? (·.modules.any (·.covers name))

/-- The path of the imports from `start` to a module that `target` holds, through the modules of
`graph`, if there is one: a breadth-first search, which gives a shortest path. -/
def pathTo (graph : Std.HashMap Name (Array Name)) (start : Name) (target : Name → Bool) :
    Option (List Name) := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  let mut queue := #[start]
  let mut index := 0
  while h : index < queue.size do
    let module := queue[index]
    index := index + 1
    for imported in graph.getD module #[] do
      if imported == start || parent.contains imported then continue
      parent := parent.insert imported module
      if target imported then
        let mut path := [imported]
        let mut current := imported
        while current != start do
          current := parent.getD current start
          path := current :: path
        return some path
      queue := queue.push imported
  return none

/-- The imports between the groups: an arrow from each group to each other group that one of its
modules imports a module of, in the order of the groups. -/
def Rules.groupArrows (rules : Rules) (modules : Array Name)
    (graph : Std.HashMap Name (Array Name)) : Array (Nat × Nat) := Id.run do
  let groupOf (module : Name) : Nat := (rules.groupOf module).getD rules.groups.size
  let mut arrows := #[]
  for index in [0:rules.groups.size] do
    let imported := modules.filter (groupOf · == index) |>.flatMap (graph.getD · #[])
      |>.map groupOf |>.filter (· != index)
    for target in [0:rules.groups.size] do
      if imported.contains target then
        arrows := arrows.push (index, target)
  return arrows

/-- A cycle of the arrows between the nodes `0` to `n - 1`, if there is one, as the nodes along it
from a node back to the same node: a depth-first search, which follows each arrow once. -/
def findCycle (n : Nat) (arrows : Array (Nat × Nat)) : Option (List Nat) := Id.run do
  let mut next : Array (Array Nat) := Array.replicate n #[]
  for (source, target) in arrows do
    next := next.modify source (·.push target)
  -- The state of each node: `0` before the search reaches it, `1` while it is on the path of the
  -- search, `2` once every arrow from it is followed.
  let mut state : Array Nat := Array.replicate n 0
  for root in [0:n] do
    if state[root]! != 0 then continue
    -- The path of the search from `root`, each node with the index of the next arrow to follow.
    let mut path : Array (Nat × Nat) := #[(root, 0)]
    state := state.set! root 1
    while 0 < path.size do
      let (node, index) := path.back!
      match next[node]![index]? with
      | none =>
        state := state.set! node 2
        path := path.pop
      | some target =>
        path := path.set! (path.size - 1) (node, index + 1)
        if state[target]! == 1 then
          let start := (path.findIdx? (·.1 == target)).getD 0
          return some ((path.extract start path.size).toList.map (·.1) ++ [target])
        if state[target]! == 0 then
          state := state.set! target 1
          path := path.push (target, 0)
  return none

/-- The failures of the rules on the graph of the modules: for each module of a rule, the path to
a module it must not import, if any, and a cycle of the imports between the groups, if any. -/
def checkRules (rules : Rules) (modules : Array Name) (graph : Std.HashMap Name (Array Name)) :
    Array String := Id.run do
  let mut failures := #[]
  for group in rules.groups do
    for name in group.modules do
      unless modules.any name.covers do
        failures := failures.push s!"the group {group.name} names {name}, which is no module"
  for module in modules do
    match (rules.groups.filter fun group => group.modules.any (·.covers module)).toList with
    | [_] => pure ()
    | [] => failures := failures.push s!"{module} belongs to no group"
    | groups =>
      failures := failures.push s!"{module} belongs to several groups: {groups.map (·.name)}"
  for rule in rules.rules do
    for name in rule.modules ++ rule.imports.names do
      unless modules.any name.covers do
        failures := failures.push s!"a rule names {name}, which is no module: {rule.reason}"
    match (rule.modules.map rules.groupOf).toList.eraseDups with
    | [some _] => pure ()
    | _ => failures := failures.push s!"a rule names modules of several groups: {rule.reason}"
    for module in modules do
      unless rule.modules.any (·.covers module) do continue
      if let some path := pathTo graph module rule.imports.excludes then
        failures := failures.push
          s!"{" → ".intercalate (path.map toString)}, which the rule excludes: {rule.reason}"
  -- The graph of the groups draws each group above the groups it imports, and its transitive
  -- reduction assumes that they import each other in no cycle.
  if let some cycle := findCycle rules.groups.size (rules.groupArrows modules graph) then
    let names := cycle.map fun index => (rules.groups[index]?.map (·.name)).getD ""
    failures := failures.push s!"the groups {" → ".intercalate names} import each other in a \
      cycle, while a group imports only groups below it"
  return failures

/-- The longest namespace of all the names, `anonymous` if there is none. -/
def commonPrefix (names : Array Name) : Name :=
  match names.toList with
  | [] => .anonymous
  | first :: rest =>
    let components := first.components
    let length := rest.foldl (init := components.length) fun length name =>
      min length ((components.zip name.components).takeWhile (fun (a, b) => a == b)).length
    (components.take length).foldl (· ++ ·) .anonymous

/-- The name of a module below the namespace `space`. -/
def shorten (space module : Name) : Name :=
  (module.components.drop space.components.length).foldl (· ++ ·) .anonymous

/-- Whether a path of the arrows goes from `start` to `target`, or `start` is `target`. -/
def reaches (arrows : Array (String × String)) (start target : String) : Bool := Id.run do
  let mut seen := #[start]
  let mut index := 0
  while h : index < seen.size do
    let node := seen[index]
    index := index + 1
    if node == target then return true
    for (source, next) in arrows do
      if source == node && !seen.contains next then
        seen := seen.push next
  return false

/-- The arrows of a graph without cycles, as `checkRules` requires the graph of the groups to be,
that no path of its other arrows replaces, its transitive reduction: they draw the same imports,
since a module brings the modules that it imports. -/
def reduce (arrows : Array (String × String)) : Array (String × String) :=
  arrows.filter fun (source, target) =>
    !arrows.any fun (source', next) =>
      source' == source && next != target && reaches arrows next target

/-- The page of the graphs: the imports between the groups as a Mermaid flowchart, then those of the
modules of each group, each without the arrows that a path of other arrows replaces, with the rules
of the group. -/
def page (rules : Rules) (modules : Array Name) (graph : Std.HashMap Name (Array Name)) : String :=
  Id.run do
  -- The index of the group of a module, which `checkRules` requires to be unique.
  let groupOf (module : Name) : Nat := (rules.groupOf module).getD rules.groups.size
  let id (module : Name) : String := s!"n{modules.idxOf module}"
  -- The anchor of the section of a group, which its heading gives so that the links to it do not
  -- depend on how mdBook derives an anchor from a heading.
  let anchor (group : Group) : String := "-".intercalate (group.name.toLower.splitOn " ")
  -- The page of the documentation of a module, which `build-site` publishes in `theory/`.
  let documentation (module : Name) : String :=
    s!"theory/{"/".intercalate (module.components.map toString)}.html"
  let flowchart := #["```mermaid", "flowchart BT"]
  let mut lines := #[
    "# Imports",
    "",
    "The modules of `Sic/` are grouped by subject, and import each other as the graphs of this \
      page show, an arrow going up from a module or a group to each one it imports, so that the \
      foundations are at the top, unless a path of other arrows already goes there, since a module \
      brings the modules that it imports.",
    "",
    "## Groups",
    "",
    "The groups import each other as the graph below shows, a group importing another when one of \
      its modules imports a module of the other, and each group leads to its section.",
    ""] ++ flowchart
  for (group, index) in rules.groups.zipIdx do
    lines := lines ++ #[
      s!"  g{index}[\"{group.name}\"]",
      s!"  click g{index} href \"#{anchor group}\""]
  let groupArrows := (rules.groupArrows modules graph).map fun (source, target) =>
    (s!"g{source}", s!"g{target}")
  for (source, target) in reduce groupArrows do
    lines := lines.push s!"  {source} --> {target}"
  lines := lines ++ #[
    "```",
    "",
    "## Modules",
    "",
    "The modules of each group import each other, and the modules of the other groups, as the \
      graph of its section shows, a rounded box standing for the modules of another group, which \
      leads to its section, while a module leads to its documentation.",
    "The section gives the rules of the imports of the group after its graph: the check `imports` \
      fails if a module imports, directly or through other modules, a module that a rule forbids \
      it or does not allow it, each module standing for the modules below it.",
    ""]
  for (group, index) in rules.groups.zipIdx do
    let members := modules.filter (groupOf · == index)
    let others := members.flatMap (graph.getD · #[]) |>.map groupOf |>.filter (· != index)
    -- The namespace of the modules of the group, which their names in the graph omit, so that it
    -- fits the width of the page; a module keeps the last component of its name.
    let space := commonPrefix (members.map (·.getPrefix))
    lines := lines ++ #[
      s!"### {group.name} \{#{anchor group}}",
      "",
      s!"The modules of the group {group.name}, whose names omit `{space}.`, import each other and \
        the other groups as the graph below shows.",
      ""] ++ flowchart
    for module in members do
      lines := lines ++ #[
        s!"  {id module}[\"{shorten space module}\"]",
        s!"  click {id module} href \"{documentation module}\""]
    for (other, otherIndex) in rules.groups.zipIdx do
      if others.contains otherIndex then
        lines := lines ++ #[
          s!"  g{otherIndex}([\"{other.name}\"])",
          s!"  click g{otherIndex} href \"#{anchor other}\""]
    let mut arrows := #[]
    for module in members do
      let imports := graph.getD module #[]
      for imported in imports do
        if groupOf imported == index then
          arrows := arrows.push (id module, id imported)
      for otherIndex in [0:rules.groups.size] do
        if otherIndex != index && imports.any (groupOf · == otherIndex) then
          arrows := arrows.push (id module, s!"g{otherIndex}")
    for (source, target) in reduce arrows do
      lines := lines.push s!"  {source} --> {target}"
    lines := lines ++ #["```", ""]
    let groupRules := rules.rules.filter (·.modules.any (groupOf · == index))
    -- The sentence of a rule.
    let sentence (rule : Rule) : String :=
      let names (ms : Array Name) := ", ".intercalate (ms.toList.map fun m => s!"`{m}`")
      match rule.imports with
      | .forbidden ms =>
        s!"No module of {names rule.modules} imports a module of {names ms}: {rule.reason}."
      | .allowed ms =>
        s!"The modules of {names rule.modules} import only modules of {names ms}: {rule.reason}."
    -- A single rule is a paragraph of its own, several a list.
    match groupRules.toList with
    | [] => pure ()
    | [rule] => lines := lines ++ #[sentence rule, ""]
    | _ =>
      lines := lines ++ #[s!"The imports of the group {group.name} follow these rules:", ""]
      for rule in groupRules do
        lines := lines.push s!"- {sentence rule}"
      lines := lines.push ""
  -- The empty line after the last list, which would end the page with two.
  if lines.back? == some "" then lines := lines.pop
  return "\n".intercalate lines.toList ++ "\n"

def main : List String → IO UInt32
  | [rulesFile, pageFile, dir] => do
    initSearchPath (← findSysroot)
    let rules ← readRules rulesFile
    -- The root of the modules of the directory is its name, as `Sic` for `theory/Sic`.
    let root := Name.mkSimple (System.FilePath.mk dir).fileName.get!
    let found ← IO.mkRef #[]
    forEachModuleInDir dir fun module => found.modify (·.push { module := root ++ module })
    let env ← importModules (← found.get) {}
    -- The modules of the library, sorted, and the modules of the library that each one imports.
    let modules := (env.header.moduleNames.filter root.isPrefixOf).qsort Name.lt
    let mut graph : Std.HashMap Name (Array Name) := {}
    for (module, data) in env.header.moduleNames.zip env.header.moduleData do
      if root.isPrefixOf module then
        let imports := (data.imports.map (·.module)).filter root.isPrefixOf
        graph := graph.insert module (imports.qsort Name.lt)
    IO.FS.writeFile pageFile (page rules modules graph)
    let failures := checkRules rules modules graph
    for failure in failures do IO.eprintln failure
    return if failures.isEmpty then 0 else 1
  | _ => do
    IO.eprintln "usage: lean --run Imports.lean <rules> <page> <directory of a library>"
    return 2
