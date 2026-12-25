# S9B, round 1: active inference, the two open statements (task 2.7), branch `wave12-b`

Both are settled: one is false as stated and has proved repairs, one is proved unchanged. All files
are under `Trial/Mind/`; `Trial` is globbed: no import lines. In the Lean text `…` is as in the claim.
## The task
- **Disproved** `sophFixed_eq_linear`: kept verbatim as `SophFixedEqLinear`, with
  `not_sophFixedEqLinear` (`InferenceCounter.lean`). Counter-model `Phantom`: the chain 3 → 2 → 1 → 0
  from 2, horizon 2: linear value 2, sophisticated value 7/4. Cause: `hU` reads the list of a memory,
  `hbel` its measure; entries that cancel let one memory occur at two times.
- **Proved**, repairs side by side (`InferenceFixed.lean`): `sophFixed_eq_linear_of_rank_le`,
  `sophFixed_eq_linear_of_support`, `sophFixed_eq_linear_of_nonNeg`. In the first, `≤ n` is enough
  (`< n` is not needed) and `≤ n + 1` is not enough (`Phantom.rank_le_succ`).
- **Proved** `sophFixed_eq_linear_bayes`, statement unchanged (`InferenceBayes.lean`), without
  `Filter.exact` and `fwd_factor`, not even as hypotheses: the start memory lists the start only, so
  `hn` gives the repair's hypothesis. On the way `isBeliefAt_of_step` and
  `ownInput_bayes_isBeliefAt` (every memory is the belief given the memory, for every procedure).
- General facts: `InferenceOcc.lean`, `InferenceTower.lean`. `InferenceOpen.lean` is now a pointer
  without declarations; nothing imported it. **Open** in the task: nothing.

## Extensions, beyond the task (proved)
- `InferenceFuel.lean`: the horizon lemma for decision rules that read the menu only (its case
  `sophFixed_fuel` is used by the repairs).
- `InferenceRule.lean`: `sophV_eq_linear_bayes`: the value that a decision rule reads is the mean
  total cost of its own play (ruling 94 (a) in the path law); two doors, soft rule: 676/289.
- `InferenceSelf.lean`: plain `bayes` (finding 3 of the note), if the self-model gives a weight other
  than 0 to every action played (`sophFixed_eq_linear_bayes_self`) or of the menu
  (`sophV_eq_linear_bayes_self`). It is needed: `TwoDoors.fixed_bayes_uncovered`, 2 against 1.

## Statements that carry meaning
```lean
theorem sophFixed_eq_linear_general … (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (Poss : FinDist K X → X → Prop) (hPoss : ∀ b x, b.toFinsupp x ≠ 0 → Poss b x)
    (hU : ∀ b m x', G.IsMove m → Poss (U G σ see b (see.ofMove m)) x' → ∃ x, Poss b x ∧ G.Succ x x')
    (x₀ : X) (b₀ : FinDist K X) (hbel : IsBeliefAt (withMind G see (U G σ see))
      (mindPolicy G r pol σ) (x₀, b₀) Prod.snd Prod.fst id) (n : ℕ) (hn : ∀ x, Poss b₀ x → G.rank x ≤ n) :
    fixedValue G σ see U r cost pol (x₀, b₀) = sophFixed G σ see U r cost pol n b₀
-- the repairs are the claim with one change:  of_rank_le: (hn : ∀ x, b₀.Charges x → G.rank x ≤ n);
-- of_support: (hU : ∀ b ω x', (U G σ see b ω).toFinsupp x' ≠ 0 → ∃ x, b.toFinsupp x ≠ 0 ∧ G.Succ x x');
-- of_nonNeg: (hb₀ : b₀.NonNeg) added
def ReadsMenu {V : Type} (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) : Prop :=
  ∀ b e β q q', (∀ a ∈ S.menu e β, q a = q' a) → rule b e β q = rule b e β q'
theorem sophV_eq_linear_bayes … (hmenu : ReadsMenu rule) (hsee : SeesOwnPlay G r see dec)
    (hrule : ∀ b (q : S.E → S.B → S.A → V), Profile.IsPolicy fun e β => rule b e β (q e β))
    (x₀ : X) (n N : ℕ) (hn : G.rank x₀ ≤ n) (hN : n ≤ N + 1) :  -- U: UpdateRule.ownInput r dec bayes
    fixedValue G σ see U r cost (sophPol G σ see U r cost rule N) (x₀, FinDist.pure x₀)
      = sophV G σ see U r cost rule n (FinDist.pure x₀)
```
## Checks (merged tree, 51715c1)
`leancheck`: 0 errors, 0 warnings in each of the nine files. `#print axioms` of 17 main results (the
disproof, the repairs, the belief theorems, the extensions, their examples): `[propext,
Classical.choice, Quot.sound]`, no `sorryAx`. Memory per file: at most 1.2 GB private, beside the
6.3 GB of mapped library that every file has; no split needed.

## For the main session
- `InferenceOpen.lean` can go. `Trial/README.md`, `plan.md` (task 2.7), Sections 1.2, 3 and 10 of
  `notes/active-inference.md` and two docstrings of `Inference.lean` (lines 31, 2273) still use the
  old names. `fst_fibre_mass_apply` repeats `map_fst_fibre_apply` (`BeliefExact.lean`).
- For the user's review: `ReadsMenu`; and whether `BelievesSuccessors` should read the measure of a
  memory instead of its list. Next round: none; the task is finished.
