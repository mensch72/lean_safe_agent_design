# S3TH, round 5: G6 on the Round models; the split anywhere; the two readings exclude each other
Branch `wave12-a`. Done by the session lead (the agent's usage limit). New file, 0 `sorry`:
`Trial/Power/CountActLink.lean`. In the other `CountAct*` and `CountRand*` files only missing
argument entries were added to docstrings.
## Meanings for review
    def ActTreeSplit (θ : ℝ) : (n : ℕ) → ActTreeN n → ActTreeN n → Prop
      | 0, _, _ => False
      | n + 1, t, t' =>
        (∃ v₁ v₂ cs rest, 0 < v₁ ∧ 0 < v₂ ∧ (∀ c ∈ cs, 0 < c.2.1) ∧
          List.Perm t ((v₁ + v₂, cs) :: rest) ∧
          List.Perm t' ((v₁, scaleAim θ (v₁ / (v₁ + v₂)) cs)
            :: (v₂, scaleAim θ (v₂ / (v₁ + v₂)) cs) :: rest)) ∨
        ∃ v m q u u' cs₁ cs₂ rest, ActTreeSplit θ n u u' ∧
          List.Perm t ((v, cs₁ ++ (m, q, u) :: cs₂) :: rest) ∧
          List.Perm t' ((v, cs₁ ++ (m, q, u') :: cs₂) :: rest)
    noncomputable def roundActTree M πr h a p₀ : (k : ℕ) → St → ActTreeN k
      | 0, _ => ()
      | k + 1, s => ActTreeN.mk [(1, (M.children s).toList.map fun c =>
          (p₀, a * M.aimProb πr h s c, roundActTree M πr h a p₀ k c))]
`ActTreeSplit` is a relation (ruling 107): one action of one state, anywhere in the tree, is split
into two copies. `roundActTree` gives each state one action of volume 1, because the goals of a
Round model are sets of states: the model distinguishes no action in the aim probabilities.
## Items (all in `CountActLink.lean`)
- proved `actTreeCount_of_split`: `actTreeCount θ` is invariant under the split of any action at
  any depth, read with the same `θ` (round 4 had the first action of the root only).
- proved `actTreeCount_split_cross`: for `θ ≠ θ'`, `ζ ≠ 0`, `p₀ ≠ 0` some split read with `θ'`
  changes `actTreeCount θ`. So no single exponent serves both readings of the split.
- proved `actTreeCount_roundActTree`: for a Round model with the laws of its form, any `θ`, and a
  depth at least the rank of `s`, the count on the tree of the model below `s` is the library's
  candidate `(n2Count a ζ).val M πr h s`: unit weights give back the count without weights.
- proved, helpers: `actTreeCount_actions_perm`, `actTreeCount_roundActTree_fold`.
- open: volumes on the actions of a Round model itself. They need goals of the form "action, then
  state", which the type `RoundModel` does not have (a design point, below); SemiMarkov models;
  `jointAim` wired into a model; a split where an aim probability is 0 (then `0 ^ ζ` matters).
## Checks
- `leancheck Trial/Power/CountActLink.lean`: 0 errors, 0 warnings; the `CountAct*` and
  `CountRand*` modules built. `#print axioms` of the three main theorems:
  `[propext, Classical.choice, Quot.sound]`. Names grepped for clashes: none.
- `check_argdocs.py` on the seven files: 0 arguments without an entry.
## To merge
`Trial.lean`: `import Trial.Power.CountActLink`. `Trial/README.md` row: "G6: split of any action
at any depth, the two readings exclude each other, unit weights give `n2Count` on Round models".
Note, Section 5.6, proposed sentence: "On the tree of a Round model the count with unit volumes is
`n2Count` (`actTreeCount_roundActTree`); the readings θ = 1 and θ = 0 of the split exclude each
other for ζ ≠ 0 (`actTreeCount_split_cross`)."
## Points for the user's review
1. As in rounds 3 and 4: θ = 1 or θ = 0 for the split of an action. New: they cannot be combined.
2. Whether G6 should add goals "action, then state" (a change of the model type) or keep volumes
   on a tree type of its own.
