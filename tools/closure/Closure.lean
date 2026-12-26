/-
The definitions on which the meaning of a theorem depends: the data source of `closure.py`.

Usage, from the repository root, after `lake build` and `lake build Trial`:

  lake env lean --run tools/closure/Closure.lean <out.json> <Theorem> <Module> [--project <Prefix>]...

The module is imported from its compiled `.olean` file; nothing is elaborated again. A declaration
of the project is in the list if the statement of the theorem mentions it, or if the meaning of a
declaration in the list does: its type, the body of a definition, the fields of a structure, the
constructors of an inductive type. Proofs are left out, since they do not change what is said.
Declarations of Lean and of Mathlib are named but not entered.

The output is one JSON object with the fields `theorem` and `decls`; there is one record for each
declaration that is written in a source file, dependencies first:
  `name`, `kind` (`def`, `structure`, `class`, `inductive`, `instance`, `field`, `constructor`),
  `module`, `first`, `last` (lines of the source, the documentation comment included),
  `signature` (the full signature as Lean reads it, with the arguments that a `variable` command
  adds), `uses` (the declarations of the project that it mentions), `outside` (those of Lean and
  Mathlib), `parent` (of a field or a constructor).
-/
import Lean

open Lean Meta

namespace Closure

/-- The project: a declaration belongs to it if its module begins with one of the prefixes. -/
def inProject (env : Environment) (prefixes : Array Name) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => prefixes.any (·.isPrefixOf env.header.moduleNames[i.toNat]!)
  | none => false

/-- The constants in the meaning of a declaration, without those of its proofs. -/
def parts (env : Environment) (ci : ConstantInfo) : Array Name :=
  match ci with
  | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .opaqueInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .inductInfo d => d.type.getUsedConstants ++ (d.ctors.toArray.flatMap fun c =>
      ((env.find? c).map fun cc => cc.type.getUsedConstants).getD #[])
  | _ => ci.type.getUsedConstants

/-- A name that Lean made up: a part of a compiled recursion or match. It is entered, and what it
mentions counts for the declaration that it belongs to. -/
def hidden (n : Name) : Bool := n.isInternalDetail || n.isInternal

/-- What has been found so far. -/
structure Found where
  seen : NameSet := {}
  order : Array Name := #[]

/-- Enter a declaration, dependencies first. -/
partial def visit (env : Environment) (prefixes : Array Name) (n : Name) :
    StateT Found MetaM Unit := do
  if (← get).seen.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  unless inProject env prefixes n do return
  let some ci := env.find? n | return
  if ← isProp ci.type then return
  for c in parts env ci do visit env prefixes c
  modify fun s => { s with order := s.order.push n }

/-- The constants that a declaration mentions, through the names that Lean made up. -/
partial def mentions (env : Environment) (prefixes : Array Name) (n : Name) : MetaM NameSet := do
  let rec go (todo : List Name) (seen out : NameSet) : MetaM NameSet := do
    match todo with
    | [] => return out
    | c :: rest =>
      if seen.contains c then go rest seen out else
      let seen := seen.insert c
      let some ci := env.find? c | go rest seen out
      if ← isProp ci.type then go rest seen out else
      if inProject env prefixes c && (hidden c || (← findDeclarationRanges? c).isNone) then
        go ((parts env ci).toList ++ rest) seen out
      else go rest seen (out.insert c)
  let some ci := env.find? n | return {}
  go (parts env ci).toList (NameSet.empty.insert n) {}

/-- The kind of a declaration, for the reader. -/
def kindOf (env : Environment) (n : Name) : MetaM (String × Option Name) := do
  if let some p := env.getProjectionFnInfo? n then return ("field", some p.ctorName.getPrefix)
  match env.find? n with
  | some (.ctorInfo c) => return ("constructor", some c.induct)
  | some (.inductInfo _) =>
    if isClass env n then return ("class", none)
    if isStructure env n then return ("structure", none)
    return ("inductive", none)
  | _ => return ((if ← isInstance n then "instance" else "def"), none)

/-- One record. -/
def record (env : Environment) (prefixes : Array Name) (n : Name) : MetaM (Option Json) := do
  if hidden n then return none
  let some r ← findDeclarationRanges? n | return none
  let some i := env.getModuleIdxFor? n | return none
  let (kind, parent) ← kindOf env n
  let ms := (← mentions env prefixes n).toArray
  let (inside, outside) := ms.partition (inProject env prefixes)
  let sig ← PrettyPrinter.ppSignature n
  return some <| Json.mkObj [
    ("name", toJson n.toString), ("kind", toJson kind),
    ("parent", match parent with | some p => toJson p.toString | none => Json.null),
    ("module", toJson env.header.moduleNames[i.toNat]!.toString),
    ("first", toJson r.range.pos.line), ("last", toJson r.range.endPos.line),
    ("signature", toJson (sig.fmt.pretty 100)),
    ("uses", toJson (inside.map (·.toString))),
    ("outside", toJson ((outside.filter fun c => !hidden c).map (·.toString)))]

end Closure

open Closure in
unsafe def main (args : List String) : IO UInt32 := do
  let out :: thm :: mod :: rest := args
    | IO.eprintln "usage: Closure.lean <out.json> <Theorem> <Module> [--project <Prefix>]..."
      return 2
  let rec prefixesOf : List String → Array Name
    | "--project" :: p :: more => #[p.toName] ++ prefixesOf more
    | _ => #[]
  let given := prefixesOf rest
  let prefixes := if given.isEmpty then #[`SafeAgents, `Trial] else given
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := mod.toName }] {} (trustLevel := 1024) (loadExts := true)
  let t := thm.toName
  let some ci := env.find? t | IO.eprintln s!"no declaration {t}"; return 1
  let options : Options := ({} : Options).setBool `pp.unicode.fun true
  let ctx : Core.Context :=
    { fileName := "<closure>", fileMap := default, maxHeartbeats := 0, options,
      currNamespace := `SafeAgents }
  let act : MetaM Json := do
    let ((), s) ← (ci.type.getUsedConstants.forM (visit env prefixes)).run {}
    let mut records := #[]
    for n in s.order do
      if let some r ← record env prefixes n then records := records.push r
    let some rt ← record env prefixes t | throwError "the theorem has no source position"
    return Json.mkObj [("theorem", rt), ("lean", toJson Lean.versionString),
      ("decls", Json.arr records)]
  let (j, _) ← (act.run' {} {}).toIO ctx { env }
  IO.FS.writeFile out j.compress
  let k := match j.getObjVal? "decls" with | .ok (.arr a) => a.size | _ => 0
  IO.println s!"{k} declarations written to {out}"
  return 0
