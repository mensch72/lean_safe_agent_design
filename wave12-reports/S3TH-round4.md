# S3TH, round 4: the count with volumes on actions on a whole tree; the link to N2
Branch `wave12-a`. New file (0 `sorry`): `Trial/Power/CountActTree.lean`. No existing file
edited; `main` not merged; nothing about `Hierarchy.count` is stated here. Names grepped for
clashes before use (`ActTreeN`, `actTreeCount`, `scaleAim`, `actTreeCount_mk`, `scaleAim_sum`,
`actTreeCount_split`, `actTreeCount_unit`: none).
## Meanings for review (docstrings in the file)
    def ActTreeN : ℕ → Type
      | 0 => Unit
      | n + 1 => List (ℝ × List (ℝ × ℝ × ActTreeN n))
    -- a state: the list of the actions (volume, successors); a successor:
    -- (mass, discounted aim probability of the goal "action, then state", subtree)
    def ActTreeN.mk {n} (l : List (ℝ × List (ℝ × ℝ × ActTreeN n))) : ActTreeN (n + 1) := l
    noncomputable def actTreeCount (θ ζ p₀ : ℝ) : (n : ℕ) → ActTreeN n → ℝ
      | 0, _ => 1
      | n + 1, t => 1 + (List.map (fun a : ℝ × List (ℝ × ℝ × ActTreeN n) =>
          (a.2.map fun c => a.1 ^ (1 - θ * ζ) * (c.1 / p₀) ^ (1 - ζ) * c.2.1 ^ ζ
            * actTreeCount θ ζ p₀ n c.2.2).sum) t).sum
    noncomputable def scaleAim {n} (θ r : ℝ) (cs : List (ℝ × ℝ × ActTreeN n)) :=
      cs.map fun c => (c.1, c.2.1 * r ^ θ, c.2.2)
Both readings are kept side by side through the parameter `θ` (ruling 112): `actTreeCount 1`
(the tie rule of ruling 64, exponent `1 − ζ`) and `actTreeCount 0` (a copy can be aimed at,
exponent 1). None is chosen; every theorem below holds for every `θ`.
## Items
- proved `actTreeCount_mk` (the recursion at a state, by `rfl`).
- proved `scaleAim_sum` (helper: the successors' contributions through the two copies add up).
- proved `actTreeCount_split`: for `v₁, v₂ > 0` and positive aim probabilities of the action,
  `actTreeCount θ ζ p₀ (n+1) (mk ((v₁, scaleAim θ (v₁/(v₁+v₂)) cs) ::
  (v₂, scaleAim θ (v₂/(v₁+v₂)) cs) :: rest)) = actTreeCount θ ζ p₀ (n+1)
  (mk ((v₁+v₂, cs) :: rest))`: the whole-tree count is invariant under the split of the first
  action of the root, the subtrees of arbitrary depth.
- proved `actTreeCount_unit` (link to the library): one action of volume 1 with successors of
  mass `p₀ ≠ 0` gives `n2Rule 1 ζ` of the pairs (aim probability, count of the successor);
  the discount is inside the aim probability, hence the discount 1 of `n2Rule`.
- open (not stated in Lean): the split of an action that is not the first of the root, or at
  a deeper state (by hand: by permutation of the list and by congruence of the recursion in
  the counts of the successors); the case of an aim probability 0; the link to the library's
  model types proper (`n2Count` on the trees of `CountTree.lean`, `RoundCountObject`,
  `SemiMarkovModel`): only the link to the rule `n2Rule` is proved, no map from `ActTreeN`
  to a library model is built; the link of `ActTreeN` at depth 1 to `ActModel`/`actCount` of
  round 3; `jointAim` wired into the aim probabilities of a tree; random waits on the tree;
  the cross statements (`actTreeCount θ` under the split with `θ′ ≠ θ`).
## Checks
    leancheck Trial/Power/CountActTree.lean: rc=0 errors=0 warnings=0
    lake build Trial.Power.CountActTree: completed successfully
    actTreeCount_split, actTreeCount_unit: [propext, Classical.choice, Quot.sound]
## To merge
`Trial.lean`: `import Trial.Power.CountActTree`. `Trial/README.md` row: "G6 on trees with
volumes on actions (`ActTreeN`, `actTreeCount θ`): invariance under the split of an action,
unit weights give `n2Rule`; all proved; definitions for review".
Note, Section 5.6, proposed addition (not edited by me): "On trees
(`Trial/Power/CountActTree.lean`): `actTreeCount θ` is invariant under the split of an action
of the root (`actTreeCount_split`) and is `n2Rule` at unit weights (`actTreeCount_unit`)."
## Points for the user's review
1. `θ = 1` or `θ = 0` for the split of an action: both stated, none chosen (as in round 3).
2. `ActTreeN` is a tree type of its own (lists, depth bound), not a library model; whether G6
   should live on `RoundCountObject`/`SemiMarkovModel` with a volume field is a design point.
3. The discount is folded into the aim probability (`aim` = discounted `q`).
## Next round
The map from the library's trees to `ActTreeN` (unit volumes) with `n2Count` equal to
`actTreeCount`; the split at any action and depth.
