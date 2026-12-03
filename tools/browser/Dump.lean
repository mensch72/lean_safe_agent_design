/-
Declaration dump: the data source of the declaration browser (`build.py`) and of the citation
checker (`scripts/check_cites.py`).

Usage, from the repository root, after `lake build`:

  lake env lean --run tools/browser/Dump.lean <out.json> [options] <Module> [<Module> ...]

Options:
  --root <Namespace>   only declarations under this namespace are dumped (default `SafeAgents`)
  --modules <file>     read further module names from a file, one per line (`#` starts a comment)
  --cap <n>            maximal length of a pretty-printed type in characters (default 4000)

The given modules are imported from their compiled `.olean` files; nothing is elaborated again.
The output is one JSON object with the fields
  `root`, `lean` (version), `modules`, `scalarTypes`,
  `decls`      one record per declaration written in a source file (see `record` below),
  `generated`  names of declarations that Lean generated without a source position of their own
               (recursors, `injEq`, `eq_def`, ...); they exist but cannot be cited by line.
-/
import Lean

open Lean Meta

namespace DeclDump

/-- Command-line settings. -/
structure Config where
  out : System.FilePath := "decls.json"
  root : Name := `SafeAgents
  cap : Nat := 4000
  modules : Array Name := #[]

/-- Concrete scalar types whose appearance in a statement is reported. The project states its core
over a generic ordered field, so these should appear only in examples and in the layers that need
them. -/
def scalarTypes : Array Name := #[`Rat, `Real, `NNRat, `NNReal, `ENNReal, `EReal]

/-- The name as written in the source (private names carry a module prefix internally). -/
def shown (n : Name) : Name := privateToUserName n

/-- Is `n` under the root namespace? -/
def underRoot (cfg : Config) (n : Name) : Bool := cfg.root.isPrefixOf (shown n)

/-- A declaration is listed when it is under the root namespace, its name is not a compiler detail
(`match_1`, `_proof_2`, `_unary`, ...) and it has a source position of its own. The last condition
separates what was written (or derived at a written `deriving` clause) from what Lean generates
around it (`rec`, `casesOn`, `noConfusion`, `sizeOf_spec`, `injEq`, `eq_def`, ...). -/
def isListed (env : Environment) (cfg : Config) (n : Name) : Bool :=
  underRoot cfg n && !(shown n).isInternalDetail &&
    (declRangeExt.find? (level := .server) env n).isSome

/-- Constants of the definition body. For an inductive type or structure these are the constants
of the constructor types, that is, of the fields. -/
def bodyConstants (env : Environment) (ci : ConstantInfo) : Array Name :=
  match ci with
  | .inductInfo v =>
    v.ctors.foldl (init := #[]) fun acc c =>
      match env.find? c with
      | some cc => acc ++ cc.type.getUsedConstants
      | none => acc
  | _ => match ci.value? (allowOpaque := true) with
    | some e => e.getUsedConstants
    | none => #[]

/-- The listed declarations reachable from `start` without passing through another listed
declaration. Auxiliary constants under the root namespace (matchers, abstracted proofs, the
`_unary` form of a recursive definition, equation lemmas, recursors) are looked through, so that
a recursive definition or a proof by `simp [f]` reports what it really refers to. -/
def listedUses (env : Environment) (cfg : Config) (self : Name) (start : Array Name) :
    Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut todo := start
  let mut fuel := 200000
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let c := todo.back!
    todo := todo.pop
    if c == self || seen.contains c then continue
    seen := seen.insert c
    unless underRoot cfg c do continue
    if isListed env cfg c then
      found := found.insert (shown c)
    else if let some ci := env.find? c then
      todo := todo ++ ci.type.getUsedConstants ++ bodyConstants env ci
  return found.toArray.qsort Name.lt

/-- Kind of a declaration, in the words of the source language where possible. -/
def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : String :=
  if isInstanceCore env n then "instance" else
  match ci with
  | .thmInfo _ => "theorem"
  | .defnInfo _ =>
    if env.isProjectionFn n then "field"
    else if getReducibilityStatusCore env n matches .reducible then "abbrev"
    else "def"
  | .inductInfo _ =>
    if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | .ctorInfo _ => "constructor"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

/-- Pretty-printed type, cut after `cfg.cap` characters. The flag says whether it was cut. -/
def typeString (cfg : Config) (e : Expr) : MetaM (String × Bool) := do
  let s ← try
      pure ((← ppExpr e).pretty (width := 100))
    catch _ =>
      pure "<pretty-printing failed>"
  if s.length ≤ cfg.cap then return (s, false)
  return ((s.take cfg.cap).toString ++ " …", true)

/-- Source file of a module, relative to the repository root. -/
def fileOf (mod : Name) : String :=
  "/".intercalate (mod.components.map fun c => c.toString (escape := false)) ++ ".lean"

/-- Those of the reported scalar types that occur among the given constants. -/
def scalarsIn (cs : Array Name) : Array Name :=
  scalarTypes.filter cs.contains

/-- The JSON record of one listed declaration.

`line` is the line of the declared name (the line to cite); `firstLine` to `lastLine` is the whole
declaration, including its documentation comment and attributes. `usesType` and `usesBody` list
the other listed declarations that the type, respectively the definition body or proof, refers
to. `scalars` lists the concrete scalar types in the type, `scalarsBody` those in the body of a
definition (not recorded for proofs). `axioms` is what `#print axioms` reports. -/
def record (env : Environment) (cfg : Config) (n : Name) (ci : ConstantInfo) : MetaM Json := do
  let kind := kindOf env n ci
  let (type, cut) ← typeString cfg ci.type
  let mod := match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx.toNat]!
    | none => Name.anonymous
  let typeConsts := ci.type.getUsedConstants
  let bodyConsts := bodyConstants env ci
  let axioms ← collectAxioms n
  let mut fields : List (String × Json) := [
    ("name", toJson (shown n).toString),
    ("kind", toJson kind),
    ("type", toJson type),
    ("module", toJson mod.toString),
    ("file", toJson (fileOf mod)),
    ("usesType", toJson ((listedUses env cfg n typeConsts).map (·.toString))),
    ("usesBody", toJson ((listedUses env cfg n bodyConsts).map (·.toString))),
    ("scalars", toJson ((scalarsIn typeConsts).map (·.toString))),
    ("axioms", toJson ((axioms.qsort Name.lt).map (·.toString)))]
  if cut then fields := fields ++ [("typeCut", toJson true)]
  if isPrivateName n then fields := fields ++ [("private", toJson true)]
  unless ci matches .thmInfo _ do
    let sb := scalarsIn bodyConsts
    unless sb.isEmpty do fields := fields ++ [("scalarsBody", toJson (sb.map (·.toString)))]
  if let some r := declRangeExt.find? (level := .server) env n then
    fields := fields ++ [
      ("line", toJson r.selectionRange.pos.line),
      ("firstLine", toJson r.range.pos.line),
      ("lastLine", toJson r.range.endPos.line)]
  if let some doc ← findDocString? env n then
    fields := fields ++ [("doc", toJson doc)]
  return Json.mkObj fields

def usage : String :=
  "usage: lake env lean --run tools/browser/Dump.lean <out.json> [--root <Namespace>] " ++
  "[--modules <file>] [--cap <n>] <Module> [<Module> ...]"

/-- Read the command line. -/
partial def parseArgs (cfg : Config) : List String → IO Config
  | [] => pure cfg
  | "--root" :: ns :: rest => parseArgs { cfg with root := ns.toName } rest
  | "--cap" :: k :: rest =>
    match k.toNat? with
    | some k => parseArgs { cfg with cap := k } rest
    | none => throw <| IO.userError s!"--cap needs a number, got '{k}'"
  | "--modules" :: file :: rest => do
    let lines ← IO.FS.lines file
    let names := lines.filterMap fun l =>
      let l := l.trimAscii.toString
      if l.isEmpty || l.startsWith "#" then none else some l.toName
    parseArgs { cfg with modules := cfg.modules ++ names } rest
  | arg :: rest =>
    if arg.startsWith "-" then throw <| IO.userError s!"unknown option '{arg}'\n{usage}"
    else parseArgs { cfg with modules := cfg.modules.push arg.toName } rest

end DeclDump

open DeclDump in
unsafe def main (args : List String) : IO UInt32 := do
  let out :: rest := args | IO.eprintln usage; return 2
  let cfg ← parseArgs { out := out } rest
  if cfg.modules.isEmpty then
    IO.eprintln s!"no modules given\n{usage}"
    return 2
  initSearchPath (← findSysroot)
  -- Needed so that notation and delaborators of the imported modules are available for printing.
  enableInitializersExecution
  let imports := cfg.modules.map fun m => ({ module := m } : Import)
  let env ← importModules imports {} (trustLevel := 1024) (loadExts := true)
  -- Names are printed relative to the root namespace; Lean keeps them unambiguous.
  let options : Options := (({} : Options).setBool `pp.unicode.fun true).setBool `pp.deepTerms true
  let ctx : Core.Context :=
    { fileName := "<dump>", fileMap := default, maxHeartbeats := 0, options,
      currNamespace := cfg.root }
  let (listed, generated) := env.constants.fold (init := (#[], #[])) fun (ls, gs) n ci =>
    if !underRoot cfg n || (shown n).isInternalDetail then (ls, gs)
    else if isListed env cfg n then (ls.push (n, ci), gs)
    else (ls, gs.push (shown n).toString)
  let act : MetaM (Array Json) := listed.mapM fun (n, ci) => record env cfg n ci
  let (records, _) ← (act.run' {} {}).toIO ctx { env }
  let result := Json.mkObj [
    ("root", toJson cfg.root.toString),
    ("lean", toJson Lean.versionString),
    ("modules", toJson (cfg.modules.map (·.toString))),
    ("scalarTypes", toJson (scalarTypes.map (·.toString))),
    ("decls", Json.arr records),
    ("generated", toJson (generated.qsort (· < ·)))]
  IO.FS.writeFile cfg.out result.compress
  IO.println s!"{records.size} declarations and {generated.size} generated names under \
    {cfg.root} written to {cfg.out}"
  return 0
