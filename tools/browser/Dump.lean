/-
Declaration dump: the data source of the project browser (`build.py`) and of the citation
checker (`scripts/check_cites.py`).

Usage, from the repository root, after `lake build`:

  lake env lean --run tools/browser/Dump.lean <out.json> [options] <Module> [<Module> ...]

Options:
  --root <Namespace>   only declarations under this namespace are dumped (default `SafeAgents`);
                       with `--by-module` it is only the namespace relative to which names are
                       printed
  --by-module          dump the declarations of the given modules, whatever their namespace
  --project <Prefix>   a module prefix of the project (may be repeated): with `--by-module`,
                       references to declarations of such modules are recorded, also across
                       libraries; default: the first components of the given modules
  --modules <file>     read further module names from a file, one per line (`#` starts a comment)
  --cap <n>            maximal length of a pretty-printed type in characters (default 4000)
  --no-analysis        leave out the structural records (fields, telescopes, ...)

The given modules are imported from their compiled `.olean` files; nothing is elaborated again.
The output is one JSON object with the fields
  `root`, `lean` (version), `modules`, `scalarTypes`, `byModule`,
  `imports`    for every given module, the modules it imports directly,
  `decls`      one record per declaration written in a source file (see `record` below), one per
               line,
  `generated`  names of declarations that Lean generated without a source position of their own
               (recursors, `injEq`, `eq_def`, ...); they exist but cannot be cited by line.

Everything is read from the elaborated terms (types, constructor types, structure information,
instance information, module headers), never from pretty-printed text.
-/
import Lean

open Lean Meta

namespace DeclDump

/-- Command-line settings. -/
structure Config where
  out : System.FilePath := "decls.json"
  root : Name := `SafeAgents
  byModule : Bool := false
  project : Array Name := #[]
  cap : Nat := 4000
  modules : Array Name := #[]
  analysis : Bool := true

/-- Concrete scalar types whose appearance in a statement is reported. The project states its core
over a generic ordered field, so these should appear only in examples and in the layers that need
them. -/
def scalarTypes : Array Name := #[`Rat, `Real, `NNRat, `NNReal, `ENNReal, `EReal]

/-- The name as written in the source (private names carry a module prefix internally). -/
def shown (n : Name) : Name := privateToUserName n

/-- What the dump needs to know about the environment besides the settings. -/
structure Scope where
  cfg : Config
  /-- indices of the given modules (used with `--by-module`) -/
  selected : Std.HashSet Nat
  /-- indices of the modules of the project (used with `--by-module`) -/
  projectMods : Std.HashSet Nat

/-- Is `n` under the root namespace? -/
def underRoot (cfg : Config) (n : Name) : Bool := cfg.root.isPrefixOf (shown n)

def moduleIdx (env : Environment) (n : Name) : Option Nat :=
  (env.getModuleIdxFor? n).map (·.toNat)

def hasRange (env : Environment) (n : Name) : Bool :=
  (declRangeExt.find? (level := .server) env n).isSome

/-- Is `n` a candidate of the selection: under the root namespace, or with `--by-module` declared
in one of the given modules; and not a compiler detail (`match_1`, `_proof_2`, `_unary`, ...)? -/
def inSelection (env : Environment) (sc : Scope) (n : Name) : Bool :=
  !(shown n).isInternalDetail &&
    if sc.cfg.byModule then
      match moduleIdx env n with
      | some i => sc.selected.contains i
      | none => false
    else underRoot sc.cfg n

/-- A declaration is listed when it is a candidate of the selection and has a source position of
its own. The last condition separates what was written (or derived at a written `deriving`
clause) from what Lean generates around it (`rec`, `casesOn`, `noConfusion`, `sizeOf_spec`,
`injEq`, `eq_def`, ...). -/
def isListed (env : Environment) (sc : Scope) (n : Name) : Bool :=
  inSelection env sc n && hasRange env n

/-- Is `c` a constant of the project, through which references are followed? Without
`--by-module`: under the root namespace (as before); with it: declared in a project module. -/
def inProject (env : Environment) (sc : Scope) (c : Name) : Bool :=
  if sc.cfg.byModule then
    match moduleIdx env c with
    | some i => sc.projectMods.contains i
    | none => false
  else underRoot sc.cfg c

/-- A declaration that a reference may name: a project constant with a source position of its
own that is not a compiler detail. Without `--by-module` these are the listed declarations. -/
def isKnown (env : Environment) (sc : Scope) (c : Name) : Bool :=
  inProject env sc c && !(shown c).isInternalDetail && hasRange env c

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

/-- The known declarations reachable from `start` without passing through another known
declaration. Auxiliary constants of the project (matchers, abstracted proofs, the `_unary` form
of a recursive definition, equation lemmas, recursors) are looked through, so that a recursive
definition or a proof by `simp [f]` reports what it really refers to. -/
def listedUses (env : Environment) (sc : Scope) (self : Name) (start : Array Name) :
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
    unless inProject env sc c do continue
    if isKnown env sc c then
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

/-! ### Structural records

All of these are read from expressions. A *head* is the constant at the head of an application
(`f` in `f a b`); the *type heads* of a type are the heads that are type formers (constants whose
type ends in a sort), collected from the result, the explicit domains of a function type and the
explicit arguments of an applied type former, to depth 2. -/

/-- For each leading binder of the type of `c`: is it explicit? -/
def explicitMask (env : Environment) (c : Name) : Array Bool := Id.run do
  let some ci := env.find? c | return #[]
  let mut e := ci.type
  let mut out := #[]
  while true do
    match e with
    | .forallE _ _ b bi => out := out.push bi.isExplicit; e := b
    | .mdata _ b => e := b
    | _ => break
  return out

/-- Is `c` a type former: a constant whose type ends in a sort (types, type families, classes,
structures, definitions of types)? -/
def isTypeFormer (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some ci => ci.type.getForallBody.consumeMData.isSort
  | none => false

/-- The explicit arguments of an application of the constant `c`. -/
def explicitArgs (env : Environment) (c : Name) (args : Array Expr) : Array Expr :=
  let mask := explicitMask env c
  (args.zipIdx.filter fun (_, i) => mask.getD i true).map (·.1)

/-- Type heads of a type (see above), added to `acc` without repetition. -/
partial def typeHeads (env : Environment) (depth : Nat) (e : Expr) (acc : Array Name) :
    Array Name :=
  match e with
  | .mdata _ b => typeHeads env depth b acc
  | .forallE _ dom b bi =>
    let acc := if bi.isInstImplicit || !bi.isExplicit || dom.consumeMData.isSort || depth == 0
      then acc else typeHeads env (depth - 1) dom acc
    typeHeads env depth b acc
  | _ =>
    match e.getAppFn.consumeMData.constName? with
    | some c =>
      if !isTypeFormer env c then acc else
      let acc := if acc.contains c then acc else acc.push c
      if depth == 0 then acc else
      (explicitArgs env c e.getAppArgs).foldl (init := acc) fun acc a =>
        typeHeads env (depth - 1) a acc
    | none => acc

def nameStrs (ns : Array Name) : Json := toJson (ns.map fun n => (shown n).toString)

/-- The head of each explicit argument of an application of `c` (`""` if it is not a constant). -/
def argHeads (env : Environment) (c : Name) (args : Array Expr) : Json :=
  toJson <| (explicitArgs env c args).map fun a =>
    match a.consumeMData.getAppFn.consumeMData.constName? with
    | some h => (shown h).toString
    | none => ""

/-- The body under leading `fun` binders: an argument of type `InfoModels K` elaborates to
`fun {I} [DecidableEq I] ↦ ownerInfos ℚ`. -/
partial def lamBody : Expr → Expr
  | .lam _ _ b _ => lamBody b
  | .mdata _ b => lamBody b
  | e => e

/-- A constant parameter: an application of a constant that is not a type former to types
only (`ownerInfos ℚ`), possibly under `fun` binders; numerals and other terms are not
parameters. -/
def param? (env : Environment) (b : Expr) : Option String := do
  let b := lamBody b
  let c ← b.getAppFn.consumeMData.constName?
  if isTypeFormer env c then none
  let types := (explicitArgs env c b.getAppArgs).all fun x =>
    match x.consumeMData.getAppFn.consumeMData with
    | .const d _ => isTypeFormer env d
    | .fvar _ | .bvar _ => true
    | _ => false
  if types then some (shown c).toString else none

/-- The subject of an argument with its constant parameters: for `odrsuw (ownerInfos ℚ)` the
string `odrsuw(ownerInfos)`; `""` if the argument has no constant head or no parameters. -/
def skeleton (env : Environment) (a : Expr) : String := Id.run do
  let a := a.consumeMData
  let some h := a.getAppFn.consumeMData.constName? | return ""
  let inner := (explicitArgs env h a.getAppArgs).filterMap (param? env)
  if inner.isEmpty then return ""
  return s!"{shown h}({", ".intercalate inner.toList})"

/-- The named predicates a proposition is about: its head, looking through `¬` (which flips the
polarity), `∧`, `↔`, `∃` and a `∀`/`→` (the conclusion of a nested implication), each marked in
`via`. Each entry is `[head, polarity, via, heads of the explicit arguments]`, with a fifth
element, the `skeleton`s of the explicit arguments, if one of them has constant parameters; a
proposition whose head is a variable gives nothing. -/
partial def propHeads (env : Environment) (e : Expr) (neg : Bool) (via : String)
    (acc : Array Json) : Array Json :=
  let mark (c : String) := if (via.splitOn c).length > 1 then via else via ++ c
  match e with
  | .mdata _ b => propHeads env b neg via acc
  | .forallE _ _ b _ => propHeads env b neg (mark "→") acc
  | _ =>
    let args := e.getAppArgs
    match e.getAppFn.consumeMData.constName?, args.size with
    | some ``Not, 1 => propHeads env args[0]! (!neg) via acc
    | some ``And, 2 =>
      propHeads env args[1]! neg (mark "∧") (propHeads env args[0]! neg (mark "∧") acc)
    | some ``Iff, 2 =>
      propHeads env args[1]! neg (mark "↔") (propHeads env args[0]! neg (mark "↔") acc)
    | some ``Exists, 2 =>
      match args[1]!.consumeMData with
      | .lam _ _ b _ => propHeads env b neg (mark "∃") acc
      | _ => acc
    | some c, _ =>
      let entry := #[toJson (shown c).toString, toJson (if neg then -1 else (1 : Int)),
        toJson via, argHeads env c args]
      let sks := (explicitArgs env c args).map (skeleton env)
      acc.push (Json.arr (if sks.any (· != "") then entry.push (toJson sks) else entry))
    | none, _ => acc

def safely (x : MetaM Bool) : MetaM Bool := try x catch _ => pure false

/-- Does the type end in `Prop` (a proposition or a predicate)? -/
def endsInProp (t : Expr) : Bool :=
  match t.getForallBody.consumeMData with
  | .sort u => u.isZero
  | _ => false

/-- The binder telescope of a type: the numbers of binders that are types and instances, the
classes of the instance binders, the hypotheses (binders whose type is a proposition) with their
predicate heads, the type heads of the explicit data binders, and the result: a sort (`"Prop"`
or `"Type"`), the predicate heads of a proposition, or the type heads of a type. Only the
binders written before the result are read; the type is not unfolded. -/
def telescope (env : Environment) (type : Expr) : MetaM (List (String × Json)) :=
  forallTelescope type fun xs body => do
    let mut nTypes := 0
    let mut insts : Array Name := #[]
    let mut hyps : Array Json := #[]
    let mut args : Array Json := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let t := d.type
      if d.binderInfo.isInstImplicit then
        if let some c := t.getForallBody.getAppFn.consumeMData.constName? then
          insts := insts.push c
      else if ← safely (isTypeFormerType t) then nTypes := nTypes + 1
      else if ← safely (isProp t) then hyps := propHeads env t false "" hyps
      else if d.binderInfo.isExplicit then args := args.push (nameStrs (typeHeads env 2 t #[]))
    let mut out : List (String × Json) := []
    if nTypes > 0 then out := out ++ [("tTypes", toJson nTypes)]
    unless insts.isEmpty do out := out ++ [("tInsts", nameStrs insts)]
    unless hyps.isEmpty do out := out ++ [("tHyps", Json.arr hyps)]
    unless args.isEmpty do out := out ++ [("tArgs", Json.arr args)]
    match body.consumeMData with
    | .sort u =>
      out := out ++ [("tSort", toJson (if u.isZero then "Prop" else "Type"))]
    | _ =>
      if ← safely (isProp body) then
        out := out ++ [("tConcl", Json.arr (propHeads env body false "" #[]))]
      else
        out := out ++ [("tRes", nameStrs (typeHeads env 2 body #[]))]
    return out

/-- The fields of a structure: `[name, kind, heads]` per direct field that is not a parent,
with kind `data`, `prop` (the heads are then predicate heads, as in `propHeads`), `type` or
`inst`, or `pred` (a field whose type ends in `Prop`); and the parents named in
`extends`. -/
def structureRecord (env : Environment) (n : Name) (v : InductiveVal) :
    MetaM (List (String × Json)) := do
  let some info := getStructureInfo? env n | return []
  let some ctor := v.ctors.head? | return []
  let some cc := env.find? ctor | return []
  let parents := info.parentInfo.map (·.structName)
  let fields ← forallTelescope cc.type fun xs _ => do
    let mut out : Array Json := #[]
    let fs := xs.extract v.numParams xs.size
    for h : i in [0:fs.size] do
      let x := fs[i]
      let fname := info.fieldNames.getD i Name.anonymous
      if (isSubobjectField? env n fname).isSome then continue
      let d ← x.fvarId!.getDecl
      let t := d.type
      let (kind, heads) ←
        if d.binderInfo.isInstImplicit then pure ("inst", nameStrs (typeHeads env 2 t #[]))
        else if ← safely (isTypeFormerType t) then
          pure (if endsInProp t then "pred" else "type", nameStrs (typeHeads env 2 t #[]))
        else if ← safely (isProp t) then pure ("prop", Json.arr (propHeads env t false "" #[]))
        else pure ("data", nameStrs (typeHeads env 2 t #[]))
      out := out.push (Json.arr #[toJson fname.toString, toJson kind, heads])
    return out
  return [("parents", nameStrs parents), ("fields", Json.arr fields)]

/-- The constructors of an inductive type that is not a structure: `[name, heads]` with the type
heads of the explicit arguments after the parameters. -/
def ctorRecord (env : Environment) (v : InductiveVal) : MetaM (List (String × Json)) := do
  let mut out : Array Json := #[]
  for c in v.ctors do
    let some cc := env.find? c | continue
    let heads ← forallTelescope cc.type fun xs _ => do
      let mut acc : Array Name := #[]
      for x in xs.extract v.numParams xs.size do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isInstImplicit then continue
        if ← safely (isTypeFormerType d.type) then continue
        acc := typeHeads env 2 d.type acc
      return acc
    out := out.push (Json.arr #[toJson (c.componentsRev.head!.toString), nameStrs heads])
  return [("ctors", Json.arr out)]

/-- The class of an instance and the heads of the explicit arguments of the class (its subject). -/
def instanceRecord (env : Environment) (type : Expr) : MetaM (List (String × Json)) :=
  forallTelescope type fun _ body => do
    let body := body.consumeMData
    match body.getAppFn.consumeMData.constName? with
    | some c => return [("instOf", Json.arr #[toJson (shown c).toString,
        argHeads env c body.getAppArgs])]
    | none => return []

/-- For a definition whose type ends in a sort: for a definition of a type (`alias`), the type
heads of its body after the abstractions; for a predicate or a proposition (`defProp`), the
predicate heads of its body, if the body is a combination of named predicates by `¬`, `∧` and
`↔` (no quantifier, no implication), so that the definition itself relates them. -/
def aliasRecord (env : Environment) (ci : ConstantInfo) : List (String × Json) := Id.run do
  unless ci.type.getForallBody.consumeMData.isSort do return []
  let some v := ci.value? (allowOpaque := true) | return []
  let mut e := v
  while true do
    match e with
    | .lam _ _ b _ => e := b
    | .mdata _ b => e := b
    | _ => break
  if endsInProp ci.type then
    let hs := propHeads env e false "" #[]
    let direct := hs.all fun j => match j with
      | Json.arr a => match a[2]? with
        | some (Json.str via) => (via.splitOn "→").length == 1 && (via.splitOn "∃").length == 1
        | _ => false
      | _ => false
    if hs.isEmpty || !direct then return []
    return [("defProp", Json.arr hs)]
  let hs := typeHeads env 2 e #[]
  if hs.isEmpty then return []
  return [("alias", nameStrs hs)]

/-- The structural records of one declaration (see the section header). -/
def analysis (env : Environment) (n : Name) (ci : ConstantInfo) : MetaM (List (String × Json)) := do
  let mut out ← telescope env ci.type
  match ci with
  | .inductInfo v =>
    if isStructure env n then out := out ++ (← structureRecord env n v)
    else out := out ++ (← ctorRecord env v)
  | .defnInfo _ | .opaqueInfo _ => out := out ++ aliasRecord env ci
  | _ => pure ()
  if isInstanceCore env n then out := out ++ (← instanceRecord env ci.type)
  return out

/-- The JSON record of one listed declaration.

`line` is the line of the declared name (the line to cite); `firstLine` to `lastLine` is the whole
declaration, including its documentation comment and attributes. `usesType` and `usesBody` list
the other known declarations that the type, respectively the definition body or proof, refers
to. `scalars` lists the concrete scalar types in the type, `scalarsBody` those in the body of a
definition (not recorded for proofs). `axioms` is what `#print axioms` reports. The structural
records follow (`analysis`). -/
def record (env : Environment) (sc : Scope) (n : Name) (ci : ConstantInfo) : MetaM Json := do
  let cfg := sc.cfg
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
    ("usesType", toJson ((listedUses env sc n typeConsts).map (·.toString))),
    ("usesBody", toJson ((listedUses env sc n bodyConsts).map (·.toString))),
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
  if cfg.analysis then
    let extra ← try analysis env n ci catch _ => pure [("analysisFailed", toJson true)]
    fields := fields ++ extra
  return Json.mkObj fields

def usage : String :=
  "usage: lake env lean --run tools/browser/Dump.lean <out.json> [--root <Namespace>] " ++
  "[--by-module] [--project <Prefix>] [--modules <file>] [--cap <n>] [--no-analysis] " ++
  "<Module> [<Module> ...]"

/-- Read the command line. -/
partial def parseArgs (cfg : Config) : List String → IO Config
  | [] => pure cfg
  | "--root" :: ns :: rest => parseArgs { cfg with root := ns.toName } rest
  | "--by-module" :: rest => parseArgs { cfg with byModule := true } rest
  | "--no-analysis" :: rest => parseArgs { cfg with analysis := false } rest
  | "--project" :: p :: rest => parseArgs { cfg with project := cfg.project.push p.toName } rest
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
  let project := if cfg.project.isEmpty then
      (cfg.modules.filterMap fun m => m.components.head?).toList.eraseDups.toArray
    else cfg.project
  let mut selected : Std.HashSet Nat := {}
  let mut projectMods : Std.HashSet Nat := {}
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if cfg.modules.contains m then selected := selected.insert i
    if project.any (·.isPrefixOf m) then projectMods := projectMods.insert i
  let sc : Scope := { cfg, selected, projectMods }
  -- Names are printed relative to the root namespace; Lean keeps them unambiguous.
  let options : Options := (({} : Options).setBool `pp.unicode.fun true).setBool `pp.deepTerms true
  let ctx : Core.Context :=
    { fileName := "<dump>", fileMap := default, maxHeartbeats := 0, options,
      currNamespace := cfg.root }
  let (listed, generated) := env.constants.fold (init := (#[], #[])) fun (ls, gs) n ci =>
    if !inSelection env sc n then (ls, gs)
    else if hasRange env n then (ls.push (n, ci), gs)
    else (ls, gs.push (shown n).toString)
  let listed := listed.qsort fun a b => Name.lt a.1 b.1
  -- Module headers: the direct imports of every given module.
  let importsJson := Json.mkObj <| cfg.modules.toList.filterMap fun m =>
    (env.getModuleIdx? m).map fun idx =>
      (m.toString, toJson ((env.header.moduleData[idx.toNat]!.imports.map
        (·.module.toString)).toList.eraseDups))
  let h ← IO.FS.Handle.mk cfg.out .write
  let head := Json.mkObj [
    ("root", toJson cfg.root.toString),
    ("byModule", toJson cfg.byModule),
    ("project", toJson (project.map (·.toString))),
    ("lean", toJson Lean.versionString),
    ("modules", toJson (cfg.modules.map (·.toString))),
    ("scalarTypes", toJson (scalarTypes.map (·.toString))),
    ("imports", importsJson)]
  -- The records are written one per line as they are made; caches are reset after each batch,
  -- so that the memory of a large library stays bounded.
  let s := head.compress
  h.putStrLn (s.take (s.length - 1)).toString
  h.putStrLn ",\"decls\":["
  let batch := 400
  let mut i := 0
  let mut first := true
  while i < listed.size do
    let part := listed.extract i (i + batch)
    let act : MetaM (Array Json) := part.mapM fun (n, ci) => record env sc n ci
    let (records, _) ← (act.run' {} {}).toIO ctx { env }
    for r in records do
      h.putStrLn ((if first then "" else ",") ++ r.compress)
      first := false
    i := i + batch
  h.putStrLn ("],\"generated\":" ++ (toJson (generated.qsort (· < ·))).compress ++ "}")
  h.flush
  IO.println s!"{listed.size} declarations and {generated.size} generated names \
    ({if cfg.byModule then "by module" else s!"under {cfg.root}"}) written to {cfg.out}"
  return 0
