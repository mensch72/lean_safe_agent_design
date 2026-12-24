# S3TH, round 3: G6 on a model of one state; the aim probability with several robots
Branch `wave12-a`. New file (0 `sorry`): `Trial/Power/CountActModel.lean`. No existing file
edited. Names checked for clashes by grep before use (`ActModel`, `actCount`, `splitAct`,
`actSplit_term`, `actCount_splitAct`, `jointAim`, `profile_sum_one`, `jointAim_const`,
`jointAim_mem`: none).
## Meanings for review (docstrings in the file)
    structure ActModel (A S : Type) where
      vol : A → ℝ          -- the volume of each action of the human
      mass : S → ℝ         -- the mass of each successor
      aim : A → S → ℝ      -- discounted aim probability of the goal "action, then state"
      next : S → ℝ         -- the count of each successor
    noncomputable def actCount {A S : Type} [Fintype A] [Fintype S] (θ ζ p₀ : ℝ)
        (M : ActModel A S) : ℝ :=
      1 + ∑ a, ∑ s, M.vol a ^ (1 - θ * ζ) * (M.mass s / p₀) ^ (1 - ζ) * M.aim a s ^ ζ * M.next s
    splitAct θ M v₁ v₂ : ActModel (Option (Option B)) S   -- for M : ActModel (Option B) S:
      the action `none` is split into `some none` (volume v₁) and `none` (volume v₂); the copy
      i is aimed at with `M.aim none s * (vᵢ/(v₁+v₂))^θ`; the other actions are unchanged
    noncomputable def jointAim {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)]
        (π : ∀ i, B i → ℝ) (P : (∀ i, B i) → ℝ) : ℝ := ∑ b : ∀ i, B i, (∏ i, π i (b i)) * P b
**The two readings of the split of an action stand side by side (ruling 112), none chosen:**
`actCount 1` (copies chosen by volume, the tie rule of ruling 64; weight exponent `1 − ζ`, the
kernel `actKernel`) and `actCount 0` (a copy can be aimed at; the volume enters linearly);
`actCount θ` is the family between them.
## Items
- proved `actSplit_term`: the contributions of the two copies add up to that of the action.
- proved `actCount_splitAct`: for every `θ`, `ζ`, `p₀`, `actCount θ ζ p₀ (splitAct θ M v₁ v₂)
  = actCount θ ζ p₀ M`, for `v₁, v₂ > 0`, `v₁ + v₂ = M.vol none` and positive aim
  probabilities of the split action. Each reading is invariant under its own split.
- proved `profile_sum_one`, `jointAim_const` (a kernel that ignores the robots gives its own
  value: compatibility with no robot), `jointAim_mem` (`0 ≤ jointAim π P ≤ 1` for mixed
  actions and a kernel in `[0, 1]`).
- open: `actCount_splitAct` where an aim probability of the split action is 0 (by hand: both
  sides lose the term for `ζ ≠ 0`); the cross statements (by hand, by `actSplit_iff`:
  `actCount θ` is not invariant under the split with `θ′ ≠ θ` for `ζ ≠ 0`); the recursion over
  a whole model (here one state, `next` given); a link of `ActModel` to `SemiMarkovModel` or
  the Round models (none built); random waits on `ActModel` ("unit weights give G5" beyond the
  kernel); `jointAim` wired into `ActModel.aim` on a model with robots' kernels (only the
  definition and its two properties); correlated profiles of the robots.
## Checks
    leancheck Trial/Power/CountActModel.lean: rc=0 errors=0 warnings=0
    lake build Trial.Power.CountActModel: completed successfully
    actCount_splitAct, jointAim_mem, jointAim_const: [propext, Classical.choice, Quot.sound]
## To merge
`Trial.lean`: `import Trial.Power.CountActModel`. `Trial/README.md` row: "G6 on a model of
one state (`ActModel`, `actCount θ`), invariance under the split of an action; `jointAim` of
several robots; all proved; definitions for review".
Note, Section 5.6, proposed addition (not edited by me): "On a model of one state
(`Trial/Power/CountActModel.lean`): `actCount θ` is invariant under the split of an action
with share exponent `θ` (`actCount_splitAct`); `θ = 1` and `θ = 0` stand side by side."
Section 5.5: "`jointAim`: `q` under the product profile of all AI players; in `[0, 1]`."
## Points for the user's review
1. Which `θ` reads the split of an action: `θ = 1` (ruling 64: the human does not tell the
   copies apart, the tie rule spreads by volume; exponent `1 − ζ`) or `θ = 0` (each copy is a
   goal the human can aim at; exponent 1). Both are stated; none is chosen.
2. Goals as pairs "action, then state": with goals that are states only, the split of an
   action does not change `q` under ruling 64 and puts no condition on a weight [by hand].
3. `jointAim` takes independent mixed actions of the robots (a product profile).
