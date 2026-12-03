import SafeAgents
open Lean

/-!
# Semantic axiom audit (plan Section 9.1, task 0.6)

Collects every axiom reachable from the declarations of the `SafeAgents.*` modules (one shared
traversal of the used constants) and fails unless they are among `propext`, `Classical.choice` and
`Quot.sound`.  Build with `lake build Audit`; the build fails if the audit fails.  The textual
pre-check `scripts/audit.sh` stays; it cannot see axioms that enter through imported code.
-/

/-- the axioms the definition of done allows -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Audit the declarations of all modules whose root name is `root`. -/
def auditAxioms (root : Name) : CoreM Unit := do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]!.getRoot == root then
        roots := roots.push n
  let mut visited : NameSet := {}
  let mut axs : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    if let some ci := env.find? n then
      if ci matches .axiomInfo _ then axs := axs.insert n
      for c in ci.getUsedConstantsAsSet.toList do
        if !visited.contains c then stack := stack.push c
  let bad := axs.toList.filter (· ∉ allowedAxioms)
  IO.println s!"audit: {roots.size} declarations in {root}.*; axioms reached: {axs.toList}"
  unless bad.isEmpty do
    throwError "audit: FAILED, axioms outside the allowed set: {bad}"

#eval auditAxioms `SafeAgents
