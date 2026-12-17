import SafeAgents.Power.Axioms.Chain
import SafeAgents.Power.Axioms.FirstPRound
import SafeAgents.Power.Axioms.T8b
import SafeAgents.Power.Axioms.TForms

/-!
# The first theorem of the level T on the Round domain: X8

Step X8 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.3). The candidate
`FirstTheoremTRound` (`Trial/Power/Axioms/FirstTRound.lean`) is false as stated (ruling 108):
every hypothesis on `T` but (T8-S) is kept by a continuous strictly increasing change of the
scale of `T`, and (T8-S) reads only sequences with one counted human, whose entries are `≥ 0`
under the log-sum aggregate; the note's sketch breaks at its steps (5) and (6), where (T8-S)
would fix the cardinal scale of `T` on all sequences. The same model refutes the statement with
`PPLogSumForm` in place of the hypotheses on `P`.

* **The certainty equivalent** `firstTCE γ η xs = −ld W / η` with
  `W = firstTW γ η xs = ∑_u γ^u 2^(−η x_u)`, and its lemmas: order (`firstTCE_lt_iff`,
  `firstTCE_mono`, `firstTCE_indep`, `firstTCE_cons_iff`, `firstTCE_swap`), shifts
  (`firstTCE_shift`), continuity in the entries (`firstTCE_near`) and the tail for `η > 0`
  (`firstTCE_tail`); the helpers `firstTW_cons`, `firstTW_append`, `firstTW_mid`,
  `firstTW_singleton`, `firstTW_pos`, `firstTW_shift`, `firstTW_near`, `firstT_exp_gap`,
  `firstT_near_comp`.
* **Trajectory-specific power `H ∘ E`**, `firstTTP P H γ η`: (T1a), (T2a), (T3a), (T5b), (T6),
  (T7a) and (T7d) for a strictly increasing continuous `H`, (T4a) for `η > 0`, (T8-S) from
  (P8-S) where `H` is additive on the values with one human; with `H` linear the third form
  (`η > 0`, `firstTTP_third`) or the second (`η < 0`, `firstTTP_second`).
* **Necessity** (Section 6.3, "Where the axioms do not select"): `firstTRound_necessity_third`,
  `firstTRound_necessity_second` and `firstTRound_second_not_T4a` (the second form fails (T4a),
  on the chain model of X7).
* **The counter-model** `firstTCounterTP I` (`firstTKink`): `firstTRound_counter`.
* **Independence of (T8-S)**: `firstTRound_indep_T8S`, with `firstTShiftTP`.
* **A repair (ruling 112)**: the candidate axiom `AxiomT8SC` ((T8-SC), as (P5-SC) for `T`);
  the linear forms satisfy it where `P` satisfies (P5-SC) (`firstTTP_axiomT8SC_lin`), and the
  counter-model fails it (`firstTCounter_not_T8SC`). The repaired claim `FirstTheoremTRoundSC`
  is proved in `SafeAgents/Power/Axioms/FirstTSC.lean` (`firstTheoremTRoundSC`).
* Helpers on the log-sum aggregate: `firstT_pp_single`, `firstT_static_pp`,
  `firstT_static_tpAt`, `firstT_logSumPP_axiomP8S`, `firstT_ppSeq_prodStatic`, `firstT_prod_pp`,
  `firstTW_half_lt_two`, `firstTCE_half_gt`.

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set Filter Topology

/-! ### The discounted certainty equivalent -/

section CE

/-- **the discounted sum of the forms of Proposition 5**: `W(xs) = ∑_u γ^u 2^(−η x_u)`.

* `γ`: the discount factor `γ_r`
* `η`: the rate `η`
* `xs`: the sequence `x₀, x₁, …` of values of present aggregate power

The result is the real number `∑_u γ^u 2^(−η x_u)`. -/
noncomputable def firstTW (γ η : ℝ) (xs : List ℝ) : ℝ :=
  discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x)))

/-- **the discounted certainty equivalent** of a sequence: `E(xs) = −ld W(xs) / η`, the constant
value whose sequence of one entry has the same `W` (`firstTCE_singleton`).  The second and the
third form of Proposition 5 are positive multiples of it (`firstTTP_second`, `firstTTP_third`).

* `γ`: the discount factor `γ_r`
* `η`: the rate `η` (meant to be `≠ 0`)
* `xs`: the sequence of values of present aggregate power

The result is the real number `−ld (∑_u γ^u 2^(−η x_u)) / η`. -/
noncomputable def firstTCE (γ η : ℝ) (xs : List ℝ) : ℝ :=
  -Real.logb 2 (firstTW γ η xs) / η

/-- `W` one entry at a time: `W(x :: xs) = 2^(−η x) + γ W(xs)`.

* `γ`: the discount factor
* `η`: the rate
* `x`: the first entry
* `xs`: the later entries

The result is that equation. -/
theorem firstTW_cons (γ η x : ℝ) (xs : List ℝ) :
    firstTW γ η (x :: xs) = (2 : ℝ) ^ (-(η * x)) + γ * firstTW γ η xs := by
  simp only [firstTW, List.map_cons, discSum_cons]

/-- `W` of a concatenation: `W(a ++ b) = W(a) + γ^|a| W(b)`.

* `γ`: the discount factor
* `η`: the rate
* `a`: the first part
* `b`: the second part

The result is that equation. -/
theorem firstTW_append (γ η : ℝ) (a b : List ℝ) :
    firstTW γ η (a ++ b) = firstTW γ η a + γ ^ a.length * firstTW γ η b := by
  induction a with
  | nil => simp [firstTW, discSum_nil]
  | cons x a ih =>
    rw [List.cons_append, firstTW_cons, firstTW_cons, ih, List.length_cons, pow_succ]
    ring

/-- `W` of a sequence with an entry at the place `|a|`: `W(a ++ z :: b) = W(a) + γ^|a| (2^(−η z) +
γ W(b))`.

* `γ`: the discount factor
* `η`: the rate
* `a`: the entries before the place
* `z`: the entry at the place
* `b`: the entries after it

The result is that equation. -/
theorem firstTW_mid (γ η : ℝ) (a : List ℝ) (z : ℝ) (b : List ℝ) :
    firstTW γ η (a ++ z :: b) =
      firstTW γ η a + γ ^ a.length * ((2 : ℝ) ^ (-(η * z)) + γ * firstTW γ η b) := by
  rw [firstTW_append, firstTW_cons]

/-- `W` of a sequence of one entry: `W([x]) = 2^(−η x)`.

* `γ`: the discount factor
* `η`: the rate
* `x`: the entry

The result is that equation. -/
theorem firstTW_singleton (γ η x : ℝ) : firstTW γ η [x] = (2 : ℝ) ^ (-(η * x)) := by
  simp only [firstTW, List.map_cons, List.map_nil, discSum_singleton]

/-- `W` of a sequence that is not empty is positive, for `γ > 0`.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `η`: the rate
* `xs`: the sequence (implicit)
* `hxs`: `xs ≠ []`

The result is `0 < W(xs)`. -/
theorem firstTW_pos {γ : ℝ} (hγ : 0 < γ) (η : ℝ) {xs : List ℝ} (hxs : xs ≠ []) :
    0 < firstTW γ η xs := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hxs
  rw [firstTW_cons]
  refine add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos two_pos _)
    (mul_nonneg hγ.le (discSum_nonneg hγ.le fun y hy => ?_))
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
  exact (Real.rpow_pos_of_pos two_pos _).le

/-- a shift of every entry by `δ` multiplies `W` by `2^(−η δ)`.

* `γ`: the discount factor
* `η`: the rate
* `δ`: the shift
* `xs`: the sequence

The result is `W(xs + δ) = 2^(−η δ) W(xs)`. -/
theorem firstTW_shift (γ η δ : ℝ) (xs : List ℝ) :
    firstTW γ η (xs.map fun x => x + δ) = (2 : ℝ) ^ (-(η * δ)) * firstTW γ η xs := by
  induction xs with
  | nil => simp [firstTW, discSum_nil]
  | cons x xs ih =>
    rw [List.map_cons, firstTW_cons, firstTW_cons, ih]
    have e : (2 : ℝ) ^ (-(η * (x + δ))) = (2 : ℝ) ^ (-(η * δ)) * (2 : ℝ) ^ (-(η * x)) := by
      rw [← Real.rpow_add two_pos]
      ring_nf
    rw [e]
    ring

/-- **the gap of the generator**: for `x < y` and `η ≠ 0`, `η (2^(−η x) − 2^(−η y)) > 0`.

* `η`: the rate (implicit)
* `x`, `y`: the two values (implicit)
* `hη`: `η ≠ 0`
* `hxy`: `x < y`

The result is `0 < η (2^(−η x) − 2^(−η y))`. -/
theorem firstT_exp_gap {η x y : ℝ} (hη : η ≠ 0) (hxy : x < y) :
    0 < η * ((2 : ℝ) ^ (-(η * x)) - (2 : ℝ) ^ (-(η * y))) := by
  rcases lt_or_gt_of_ne hη with h | h
  · have : (2 : ℝ) ^ (-(η * x)) < (2 : ℝ) ^ (-(η * y)) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
    nlinarith
  · have : (2 : ℝ) ^ (-(η * y)) < (2 : ℝ) ^ (-(η * x)) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
    nlinarith

/-- **the order of certainty equivalents is that of `η W`**: for sequences that are not empty,
`E(xs) < E(ys)` exactly when `η (W(xs) − W(ys)) > 0`.

* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`
* `xs`, `ys`: the two sequences (implicit)
* `hxs`: `xs ≠ []`
* `hys`: `ys ≠ []`

The result is `E(xs) < E(ys) ↔ 0 < η (W(xs) − W(ys))`. -/
theorem firstTCE_lt_iff {γ η : ℝ} (hγ : 0 < γ) (hη : η ≠ 0) {xs ys : List ℝ} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    firstTCE γ η xs < firstTCE γ η ys ↔ 0 < η * (firstTW γ η xs - firstTW γ η ys) := by
  have hx := firstTW_pos hγ η hxs
  have hy := firstTW_pos hγ η hys
  unfold firstTCE
  rcases lt_or_gt_of_ne hη with h | h
  · rw [div_lt_div_right_of_neg h, neg_lt_neg_iff, Real.logb_lt_logb_iff one_lt_two hx hy]
    constructor
    · intro H; nlinarith
    · intro H; nlinarith
  · rw [div_lt_div_iff_of_pos_right h, neg_lt_neg_iff, Real.logb_lt_logb_iff one_lt_two hy hx]
    constructor
    · intro H; nlinarith
    · intro H; nlinarith

/-- **the certainty equivalent of a sequence of one entry is that entry.**

* `γ`: the discount factor
* `η`: the rate (implicit)
* `hη`: `η ≠ 0`
* `x`: the entry

The result is `E([x]) = x`. -/
theorem firstTCE_singleton (γ : ℝ) {η : ℝ} (hη : η ≠ 0) (x : ℝ) : firstTCE γ η [x] = x := by
  rw [firstTCE, firstTW_singleton, Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- **a shift of every entry shifts the certainty equivalent by the same amount**:
`E(xs + δ) = E(xs) + δ` for `xs ≠ []`.

* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`
* `xs`: the sequence (implicit)
* `hxs`: `xs ≠ []`
* `δ`: the shift

The result is that equation. -/
theorem firstTCE_shift {γ η : ℝ} (hγ : 0 < γ) (hη : η ≠ 0) {xs : List ℝ} (hxs : xs ≠ [])
    (δ : ℝ) : firstTCE γ η (xs.map fun x => x + δ) = firstTCE γ η xs + δ := by
  unfold firstTCE
  rw [firstTW_shift, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne'
    (firstTW_pos hγ η hxs).ne', Real.logb_rpow two_pos (by norm_num)]
  field_simp
  ring

/-- **the certainty equivalent rises strictly in each entry.**

* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`
* `a`: the entries before the changed one
* `b`: the entries after it
* `x`, `y`: the old and the new entry (implicit)
* `hxy`: `x < y`

The result is `E(a ++ x :: b) < E(a ++ y :: b)`. -/
theorem firstTCE_mono {γ η : ℝ} (hγ : 0 < γ) (hη : η ≠ 0) (a b : List ℝ) {x y : ℝ}
    (hxy : x < y) : firstTCE γ η (a ++ x :: b) < firstTCE γ η (a ++ y :: b) := by
  rw [firstTCE_lt_iff hγ hη (by simp) (by simp), firstTW_mid, firstTW_mid]
  have := mul_pos (pow_pos hγ a.length) (firstT_exp_gap hη hxy)
  nlinarith

/-- **an entry common to two sequences at the same place does not decide their order** (the
step of (T3a)).

* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`
* `a`, `b`, `a'`, `b'`: the parts of the two sequences
* `z`, `z'`: the two common entries
* `hlen`: `|a| = |a'|`

The result is `E(a ++ z :: b) < E(a' ++ z :: b') ↔ E(a ++ z' :: b) < E(a' ++ z' :: b')`. -/
theorem firstTCE_indep {γ η : ℝ} (hγ : 0 < γ) (hη : η ≠ 0) (a b a' b' : List ℝ) (z z' : ℝ)
    (hlen : a.length = a'.length) :
    firstTCE γ η (a ++ z :: b) < firstTCE γ η (a' ++ z :: b') ↔
      firstTCE γ η (a ++ z' :: b) < firstTCE γ η (a' ++ z' :: b') := by
  rw [firstTCE_lt_iff hγ hη (by simp) (by simp), firstTCE_lt_iff hγ hη (by simp) (by simp),
    firstTW_mid, firstTW_mid, firstTW_mid, firstTW_mid, hlen]
  constructor <;> intro h <;> linarith

/-- **a common first entry keeps the order** (the step of (T5b)).

* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`
* `xs`, `ys`: the two sequences (implicit)
* `hxs`: `xs ≠ []`
* `hys`: `ys ≠ []`
* `z`: the common first entry

The result is `E(xs) < E(ys) ↔ E(z :: xs) < E(z :: ys)`. -/
theorem firstTCE_cons_iff {γ η : ℝ} (hγ : 0 < γ) (hη : η ≠ 0) {xs ys : List ℝ} (hxs : xs ≠ [])
    (hys : ys ≠ []) (z : ℝ) :
    firstTCE γ η xs < firstTCE γ η ys ↔ firstTCE γ η (z :: xs) < firstTCE γ η (z :: ys) := by
  rw [firstTCE_lt_iff hγ hη hxs hys, firstTCE_lt_iff hγ hη (by simp) (by simp), firstTW_cons,
    firstTW_cons]
  have e : η * ((2 : ℝ) ^ (-(η * z)) + γ * firstTW γ η xs -
      ((2 : ℝ) ^ (-(η * z)) + γ * firstTW γ η ys)) =
      γ * (η * (firstTW γ η xs - firstTW γ η ys)) := by ring
  rw [e]
  exact (mul_pos_iff_of_pos_left hγ).symm

/-- **impatience**: moving the larger of two first entries to the front raises the certainty
equivalent, for `γ < 1` (the step of (T6)).

* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hη`: `η ≠ 0`
* `zs`: the later entries
* `x`, `y`: the two first entries (implicit)
* `hxy`: `x < y`

The result is `E(x :: y :: zs) < E(y :: x :: zs)`. -/
theorem firstTCE_swap {γ η : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hη : η ≠ 0) (zs : List ℝ)
    {x y : ℝ} (hxy : x < y) : firstTCE γ η (x :: y :: zs) < firstTCE γ η (y :: x :: zs) := by
  rw [firstTCE_lt_iff hγ hη (by simp) (by simp), firstTW_cons, firstTW_cons, firstTW_cons,
    firstTW_cons]
  have := mul_pos (sub_pos.2 hγ1) (firstT_exp_gap hη hxy)
  nlinarith

/-- **continuity in the entries, composed**: if `F` is continuous at `xs` for sequences of the
same length (`NearList`) and `g` is continuous at `F(xs)`, so is `g ∘ F`.

* `F`: the function of sequences (implicit)
* `g`: the real function (implicit)
* `xs`: the sequence (implicit)
* `hg`: `g` is continuous at `F xs`
* `hF`: for every `ε > 0` some `δ > 0` has `|F ys − F xs| < ε` whenever `NearList δ xs ys`
* `ε`: the tolerance

The result is the same property for `g ∘ F` at the tolerance `ε`. -/
theorem firstT_near_comp {F : List ℝ → ℝ} {g : ℝ → ℝ} {xs : List ℝ}
    (hg : ContinuousAt g (F xs))
    (hF : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ ys, NearList δ xs ys → |F ys - F xs| < ε) :
    ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ ys, NearList δ xs ys → |g (F ys) - g (F xs)| < ε := by
  intro ε hε
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.continuousAt_iff.1 hg ε hε
  obtain ⟨δ, hδ, h₂⟩ := hF ε₁ hε₁
  refine ⟨δ, hδ, fun ys hys => ?_⟩
  have := h₁ (x := F ys) (by rw [Real.dist_eq]; exact h₂ ys hys)
  rwa [Real.dist_eq] at this

/-- **`W` is continuous in the entries** (sequences of the same length, `NearList`), for
`γ ≥ 0`.

* `γ`: the discount factor (implicit)
* `η`: the rate
* `hγ`: `0 ≤ γ`
* `xs`: the sequence
* `ε`: the tolerance

The result is: if `ε > 0`, some `δ > 0` has `|W(ys) − W(xs)| < ε` whenever
`NearList δ xs ys`. -/
theorem firstTW_near {γ : ℝ} (η : ℝ) (hγ : 0 ≤ γ) (xs : List ℝ) :
    ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ ys, NearList δ xs ys →
      |firstTW γ η ys - firstTW γ η xs| < ε := by
  induction xs with
  | nil =>
    intro ε hε
    refine ⟨1, one_pos, fun ys hys => ?_⟩
    cases hys
    simpa using hε
  | cons x xs ih =>
    intro ε hε
    have hc : ContinuousAt (fun y : ℝ => (2 : ℝ) ^ (-(η * y))) x :=
      (firstP_exp_continuous η).continuousAt
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih (ε / (2 * (γ + 1))) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ys hys => ?_⟩
    cases hys with
    | cons hxy htl =>
      rename_i y ys'
      have e1 := h₁ (x := y) (by
        rw [Real.dist_eq, abs_sub_comm]; exact lt_of_lt_of_le hxy (min_le_left _ _))
      rw [Real.dist_eq] at e1
      have e2 := h₂ ys' (htl.imp fun a b h => lt_of_lt_of_le h (min_le_right _ _))
      rw [firstTW_cons, firstTW_cons]
      have e3 : γ * |firstTW γ η ys' - firstTW γ η xs| ≤ γ * (ε / (2 * (γ + 1))) :=
        mul_le_mul_of_nonneg_left e2.le hγ
      have e4 : γ * (ε / (2 * (γ + 1))) < ε / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith
      calc |(2 : ℝ) ^ (-(η * y)) + γ * firstTW γ η ys' -
            ((2 : ℝ) ^ (-(η * x)) + γ * firstTW γ η xs)|
          = |((2 : ℝ) ^ (-(η * y)) - (2 : ℝ) ^ (-(η * x))) +
              γ * (firstTW γ η ys' - firstTW γ η xs)| := by ring_nf
        _ ≤ |(2 : ℝ) ^ (-(η * y)) - (2 : ℝ) ^ (-(η * x))| +
              |γ * (firstTW γ η ys' - firstTW γ η xs)| := abs_add_le _ _
        _ < ε := by rw [abs_mul, abs_of_nonneg hγ]; linarith

/-- **the certainty equivalent is continuous in the entries** at a sequence that is not empty.

* `γ`: the discount factor (implicit)
* `η`: the rate
* `hγ`: `0 < γ`
* `xs`: the sequence (implicit)
* `hxs`: `xs ≠ []`
* `ε`: the tolerance

The result is: if `ε > 0`, some `δ > 0` has `|E(ys) − E(xs)| < ε` whenever
`NearList δ xs ys`. -/
theorem firstTCE_near {γ : ℝ} (η : ℝ) (hγ : 0 < γ) {xs : List ℝ} (hxs : xs ≠ []) :
    ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ ys, NearList δ xs ys →
      |firstTCE γ η ys - firstTCE γ η xs| < ε := by
  have hg : ContinuousAt (fun w => -Real.logb 2 w / η) (firstTW γ η xs) :=
    ((Real.continuousAt_logb (firstTW_pos hγ η hxs).ne').neg).div_const η
  exact firstT_near_comp (F := firstTW γ η) hg (firstTW_near η hγ.le xs)

/-- **a large further final entry changes the certainty equivalent little**, for `η > 0`, and so
any continuous `H` of it: `H(E(xs ++ [y])) → H(E(xs))` as `y → ∞` (the step of (T4a)).

* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `hγ`: `0 < γ`
* `hη`: `0 < η`
* `H`: the outer function (implicit)
* `hH`: `H` is continuous
* `xs`: the sequence (implicit)
* `hxs`: `xs ≠ []`
* `ε`: the tolerance

The result is: if `ε > 0`, there is `B` with `|H(E(xs ++ [y])) − H(E(xs))| < ε` for every
`y > B`. -/
theorem firstTCE_tail {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) {H : ℝ → ℝ} (hH : Continuous H)
    {xs : List ℝ} (hxs : xs ≠ []) :
    ∀ ε, 0 < ε → ∃ B, ∀ y, B < y →
      |H (firstTCE γ η (xs ++ [y])) - H (firstTCE γ η xs)| < ε := by
  set W := firstTW γ η xs
  have hW := firstTW_pos hγ η hxs
  set g : ℝ → ℝ := fun t => H (-Real.logb 2 (W + γ ^ xs.length * t) / η)
  have hg : ContinuousAt g 0 := by
    refine hH.continuousAt.comp (f := fun t => -Real.logb 2 (W + γ ^ xs.length * t) / η) ?_
    refine (ContinuousAt.neg ?_).div_const η
    refine ContinuousAt.logb ?_ (by simp only [mul_zero, add_zero]; exact hW.ne')
    fun_prop
  have he : Tendsto (fun y : ℝ => (2 : ℝ) ^ (-(η * y))) atTop (𝓝 0) := by
    have hb : (2 : ℝ) ^ (-η) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have := tendsto_rpow_atTop_of_base_lt_one _
      (by linarith [Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) (-η)]) hb
    refine this.congr fun y => ?_
    rw [← Real.rpow_mul two_pos.le]
    ring_nf
  have ht := (hg.tendsto.comp he)
  have h0 : g 0 = H (firstTCE γ η xs) := by simp [g, firstTCE, W]
  rw [h0] at ht
  intro ε hε
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.1 ht ε hε
  refine ⟨B, fun y hy => ?_⟩
  have := hB y hy.le
  rw [Real.dist_eq] at this
  convert this using 3
  simp only [Function.comp, g, firstTCE, firstTW_append, firstTW_singleton, W]

end CE


/-! ### Trajectory-specific power as a function of the certainty equivalent -/

section Obj

/-- **trajectory-specific power as a function of the certainty equivalent** of the sequence of
present aggregate power along the trajectory: `T(s, rest) = H(E(P(s), P(s₁), …))`.  With
`H = μ ·`, `μ > 0`, it has the second form of Proposition 5 for `η < 0` (`firstTTP_second`) and the
third for `η > 0` (`firstTTP_third`).

* `P`: the object of present aggregate power on the Round domain over ℝ
* `H`: the outer function, applied to the certainty equivalent
* `γ`: the discount factor `γ_r`
* `η`: the rate `η`

The result is an object of trajectory-specific aggregate power on the Round domain over ℝ. -/
noncomputable def firstTTP (P : RoundPPObject ℝ) (H : ℝ → ℝ) (γ η : ℝ) : RoundTPObject ℝ :=
  ⟨fun M πr who s rest => H (firstTCE γ η (ppSeq P M πr who s rest))⟩

variable {P : RoundPPObject ℝ} {H : ℝ → ℝ} {γ η : ℝ} {𝒟 : RoundDomain ℝ}

/-- **the realised pairs of `firstTTP`**: the value is `H` of the certainty equivalent of the
sequence, and the sequence is not empty.

* `P`: present aggregate power (implicit)
* `H`: the outer function (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `xs`: the sequence (implicit)
* `v`: the value (implicit)
* `h`: `TPAt P (firstTTP P H γ η) 𝒟 xs v`

The result is `v = H(E(xs)) ∧ xs ≠ []`. -/
theorem firstTTP_tpAt {xs : List ℝ} {v : ℝ} (h : TPAt P (firstTTP P H γ η) 𝒟 xs v) :
    v = H (firstTCE γ η xs) ∧ xs ≠ [] := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, -, -, -, -, rfl, rfl⟩ := h
  exact ⟨rfl, by simp [ppSeq]⟩

/-- `firstTTP` satisfies (T1a): its value is a function of the sequence.

* `P`: present aggregate power (implicit)
* `H`: the outer function (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)

The result is `AxiomT1a P (firstTTP P H γ η) 𝒟`. -/
theorem firstTTP_axiomT1a : AxiomT1a P (firstTTP P H γ η) 𝒟 := fun _ _ _ h h' =>
  (firstTTP_tpAt h).1.trans (firstTTP_tpAt h').1.symm

/-- `firstTTP` satisfies (T2a) for a continuous strictly increasing `H`.

* `P`: present aggregate power (implicit)
* `H`: the outer function (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `hH`: `H` is strictly increasing
* `hHc`: `H` is continuous
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`

The result is `AxiomT2a P (firstTTP P H γ η) 𝒟`. -/
theorem firstTTP_axiomT2a (hH : StrictMono H) (hHc : Continuous H) (hγ : 0 < γ) (hη : η ≠ 0) :
    AxiomT2a P (firstTTP P H γ η) 𝒟 := by
  refine ⟨fun a b x y v w hv hw hxy => ?_, fun xs v hv ε hε => ?_⟩
  · rw [(firstTTP_tpAt hv).1, (firstTTP_tpAt hw).1]
    exact hH (firstTCE_mono hγ hη a b hxy)
  · obtain ⟨rfl, hxs⟩ := firstTTP_tpAt hv
    obtain ⟨δ, hδ, hδ'⟩ := firstT_near_comp (F := firstTCE γ η) hHc.continuousAt
      (firstTCE_near η hγ hxs) ε hε
    exact ⟨δ, hδ, fun ys v' hv' hys => by rw [(firstTTP_tpAt hv').1]; exact hδ' ys hys⟩

/-- `firstTTP` satisfies (T3a) for a strictly increasing `H`.

* `P`: present aggregate power (implicit)
* `H`: the outer function (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `hH`: `H` is strictly increasing
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`

The result is `AxiomT3a P (firstTTP P H γ η) 𝒟`. -/
theorem firstTTP_axiomT3a (hH : StrictMono H) (hγ : 0 < γ) (hη : η ≠ 0) :
    AxiomT3a P (firstTTP P H γ η) 𝒟 := by
  intro a b a' b' z z' v w v' w' hlen hv hw hv' hw'
  rw [(firstTTP_tpAt hv).1, (firstTTP_tpAt hw).1, (firstTTP_tpAt hv').1, (firstTTP_tpAt hw').1,
    hH.lt_iff_lt, hH.lt_iff_lt]
  exact firstTCE_indep hγ hη a b a' b' z z' hlen

/-- `firstTTP` satisfies (T5b) for a strictly increasing `H`.

* `P`: present aggregate power (implicit)
* `H`: the outer function (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `hH`: `H` is strictly increasing
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`

The result is `AxiomT5b P (firstTTP P H γ η) 𝒟`. -/
theorem firstTTP_axiomT5b (hH : StrictMono H) (hγ : 0 < γ) (hη : η ≠ 0) :
    AxiomT5b P (firstTTP P H γ η) 𝒟 := by
  intro xs ys z a b a' b' ha hb ha' hb'
  obtain ⟨rfl, hxs⟩ := firstTTP_tpAt ha
  obtain ⟨rfl, hys⟩ := firstTTP_tpAt hb
  rw [(firstTTP_tpAt ha').1, (firstTTP_tpAt hb').1, hH.lt_iff_lt, hH.lt_iff_lt]
  exact firstTCE_cons_iff hγ hη hxs hys z

/-- `firstTTP` satisfies (T6) for a strictly increasing `H` and `γ < 1`.

* `P`: present aggregate power (implicit)
* `H`: the outer function (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `hH`: `H` is strictly increasing
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hη`: `η ≠ 0`

The result is `AxiomT6 P (firstTTP P H γ η) 𝒟`. -/
theorem firstTTP_axiomT6 (hH : StrictMono H) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : η ≠ 0) :
    AxiomT6 P (firstTTP P H γ η) 𝒟 := by
  intro zs x y a b hxy ha hb
  rw [(firstTTP_tpAt ha).1, (firstTTP_tpAt hb).1]
  exact hH (firstTCE_swap hγ hγ1 hη zs hxy)

/-- `firstTTP` satisfies (T7a), and so (T7d), for a strictly increasing `H`: a shift of every entry
shifts the certainty equivalent by the same amount (`firstTCE_shift`).

* `P`: present aggregate power (implicit)
* `H`: the outer function (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `hH`: `H` is strictly increasing
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`

The result is `AxiomT7a P (firstTTP P H γ η) 𝒟`. -/
theorem firstTTP_axiomT7a (hH : StrictMono H) (hγ : 0 < γ) (hη : η ≠ 0) :
    AxiomT7a P (firstTTP P H γ η) 𝒟 := by
  intro xs ys δ a b a' b' _ ha hb ha' hb' hab
  obtain ⟨rfl, hxs⟩ := firstTTP_tpAt ha
  obtain ⟨rfl, hys⟩ := firstTTP_tpAt hb
  rw [(firstTTP_tpAt ha').1, (firstTTP_tpAt hb').1, firstTCE_shift hγ hη hxs,
    firstTCE_shift hγ hη hys]
  rw [hH.lt_iff_lt] at hab ⊢
  linarith

/-- `firstTTP` satisfies (T7d) for a strictly increasing `H` (`firstTTP_axiomT7a`).

* `P`: present aggregate power (implicit)
* `H`: the outer function (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `hH`: `H` is strictly increasing
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`

The result is `AxiomT7d P (firstTTP P H γ η) 𝒟`. -/
theorem firstTTP_axiomT7d (hH : StrictMono H) (hγ : 0 < γ) (hη : η ≠ 0) :
    AxiomT7d P (firstTTP P H γ η) 𝒟 := fun xs ys δ a b a' b' hδ _ ha hb ha' hb' hab =>
  firstTTP_axiomT7a hH hγ hη xs ys δ a b a' b' hδ ha hb ha' hb' hab

/-- `firstTTP` satisfies (T4a) for a continuous `H` and `η > 0` (`firstTCE_tail`).

* `P`: present aggregate power (implicit)
* `H`: the outer function (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `hHc`: `H` is continuous
* `hγ`: `0 < γ`
* `hη`: `0 < η`

The result is `AxiomT4a P (firstTTP P H γ η) 𝒟`. -/
theorem firstTTP_axiomT4a (hHc : Continuous H) (hγ : 0 < γ) (hη : 0 < η) :
    AxiomT4a P (firstTTP P H γ η) 𝒟 := by
  intro xs v hv ε hε
  obtain ⟨rfl, hxs⟩ := firstTTP_tpAt hv
  obtain ⟨B, hB⟩ := firstTCE_tail hγ hη hHc hxs ε hε
  exact ⟨B, fun y v' hv' hy => by rw [(firstTTP_tpAt hv').1]; exact hB y hy⟩

/-- **the sequence of `P` along a trajectory of a product with a static component** is that of
the first component shifted by `P(t₂)`, where `P` satisfies (P8-S) (one human, counted).

* `P`: present aggregate power (implicit)
* `𝒟`: the domain (implicit)
* `hP8`: (P8-S) for `P` on `𝒟`
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the parameters of the two models
  (implicit)
* `M₁`: the first model, with one human (implicit)
* `π₁`: the robot's policy in `M₁` (implicit)
* `M₂`: the static model, with one human (implicit)
* `π₂`: the robot's policy in `M₂` (implicit)
* `hA₁`: `(M₁, π₁)` is admissible in `𝒟`
* `hA₂`: `(M₂, π₂)` is admissible in `𝒟`
* `hst`: `M₂` is static
* `hD`: the product lies in `𝒟`
* `s₁`: the start state in `M₁`
* `t₂`: the state of `M₂`
* `rest₁`: the later states in `M₁`

The result is `ppSeq` of the product along `(s₁, t₂), [(s, t₂) | s ∈ rest₁]` equal to
`ppSeq P M₁ π₁ [0] s₁ rest₁` with `P(t₂)` added to every entry. -/
theorem firstT_ppSeq_prodStatic (hP8 : AxiomP8S P 𝒟) {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁}
    {M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ ℝ} {π₂ : St₂ → FinDist ℝ Ar₂} (hA₁ : Adm 𝒟 M₁ π₁)
    (hA₂ : Adm 𝒟 M₂ π₂) (hst : M₂.IsStatic) (hD : 𝒟 (M₁.prodStatic M₂)) (s₁ : St₁) (t₂ : St₂)
    (rest₁ : List St₁) :
    ppSeq P (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) [0] (s₁, t₂)
        (rest₁.map fun s => (s, t₂))
      = (ppSeq P M₁ π₁ [0] s₁ rest₁).map fun x => x + P.val M₂ π₂ [0] t₂ := by
  have e : ((s₁, t₂) :: rest₁.map fun s => (s, t₂)) = (s₁ :: rest₁).map fun s => (s, t₂) := rfl
  simp only [ppSeq]
  rw [e, List.map_map, List.map_map]
  exact List.map_congr_left fun s _ => hP8 M₁ π₁ M₂ π₂ s t₂ hA₁ hA₂ hst hD

/-- **`firstTTP` satisfies (T8-S)** where `P` satisfies (P8-S), the values of `P` with one human
counted lie in a set `S`, and `H` adds a value `p ∈ S` to the certainty equivalent of a sequence
of entries in `S`: `H(E(xs) + p) = H(E(xs)) + H(p)`.

* `P`: present aggregate power (implicit)
* `H`: the outer function (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `hP8`: (P8-S) for `P` on `𝒟`
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`
* `S`: the set of the values of `P` with one human counted
* `hS`: every admissible pair of `𝒟` with one human has its values of `P` in `S`
* `hH`: `H(E(xs) + p) = H(E(xs)) + H(p)` for every sequence `xs ≠ []` of entries in `S` and every
  `p ∈ S`

The result is `AxiomT8S (firstTTP P H γ η) 𝒟`. -/
theorem firstTTP_axiomT8S (hP8 : AxiomP8S P 𝒟) (hγ : 0 < γ) (hη : η ≠ 0) (S : Set ℝ)
    (hS : ∀ {St Ar Ah Γ : Type} (M : RoundModel 1 St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar) (s : St),
      Adm 𝒟 M π → P.val M π [0] s ∈ S)
    (hH : ∀ xs : List ℝ, xs ≠ [] → (∀ x ∈ xs, x ∈ S) → ∀ p ∈ S,
      H (firstTCE γ η xs + p) = H (firstTCE γ η xs) + H p) :
    AxiomT8S (firstTTP P H γ η) 𝒟 := by
  intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ t₂ rest₁ hA₁ hA₂ hst hD _
  show H (firstTCE γ η (ppSeq P _ _ [0] (s₁, t₂) _)) =
    H (firstTCE γ η (ppSeq P M₁ π₁ [0] s₁ rest₁)) + H (firstTCE γ η (ppSeq P M₂ π₂ [0] t₂ []))
  have hne : ppSeq P M₁ π₁ [0] s₁ rest₁ ≠ [] := by simp [ppSeq]
  have hmem : ∀ x ∈ ppSeq P M₁ π₁ [0] s₁ rest₁, x ∈ S := fun x hx => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    exact hS M₁ π₁ s hA₁
  rw [firstT_ppSeq_prodStatic hP8 hA₁ hA₂ hst hD, firstTCE_shift hγ hη hne,
    show ppSeq P M₂ π₂ [0] t₂ [] = [P.val M₂ π₂ [0] t₂] from rfl, firstTCE_singleton γ hη]
  exact hH _ hne hmem _ (hS M₂ π₂ t₂ hA₂)

/-- **`firstTTP` with a linear `H` satisfies (T8-S)** where `P` satisfies (P8-S).

* `P`: present aggregate power (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `hP8`: (P8-S) for `P` on `𝒟`
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`
* `μ`: the factor of `H = μ ·`

The result is `AxiomT8S (firstTTP P (μ ·) γ η) 𝒟`. -/
theorem firstTTP_axiomT8S_lin (hP8 : AxiomP8S P 𝒟) (hγ : 0 < γ) (hη : η ≠ 0) (μ : ℝ) :
    AxiomT8S (firstTTP P (fun v => μ * v) γ η) 𝒟 :=
  firstTTP_axiomT8S hP8 hγ hη univ (fun _ _ _ _ => mem_univ _) fun _ _ _ _ _ => by ring

/-- **with `H = λ η ·`, `η > 0`, `firstTTP` has the third form of Proposition 5**:
`λ η E = −λ ld ∑_u γ^u 2^(−η x_u)`.

* `P`: present aggregate power (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `lam`: the factor `λ` (implicit)
* `hl`: `0 < λ`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hη`: `0 < η`

The result is `TPThirdForm P (firstTTP P (λ η ·) γ η) 𝒟`. -/
theorem firstTTP_third {lam : ℝ} (hl : 0 < lam) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) :
    TPThirdForm P (firstTTP P (fun v => lam * η * v) γ η) 𝒟 :=
  ⟨lam, γ, η, hl, hγ, hγ1, hη, fun xs v hv => by
    rw [(firstTTP_tpAt hv).1, firstTCE, firstTW]
    field_simp⟩

/-- **with `H = −λ η ·`, `η < 0`, `firstTTP` has the second form of Proposition 5**:
`−λ η E = λ ld ∑_u γ^u 2^(−η x_u)`.

* `P`: present aggregate power (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `lam`: the factor `λ` (implicit)
* `hl`: `0 < λ`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hη`: `η < 0`

The result is `TPSecondForm P (firstTTP P (−λ η ·) γ η) 𝒟`. -/
theorem firstTTP_second {lam : ℝ} (hl : 0 < lam) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : η < 0) :
    TPSecondForm P (firstTTP P (fun v => -(lam * η) * v) γ η) 𝒟 :=
  ⟨lam, γ, η, hl, hγ, hγ1, hη, fun xs v hv => by
    have := hη.ne
    rw [(firstTTP_tpAt hv).1, firstTCE, firstTW]
    field_simp⟩

end Obj


/-! ### Realised sequences of the log-sum aggregate -/

section Realised

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- **the log-sum aggregate with one human counted is `κ ξ I`**.

* `I`: the individual power object (implicit)
* `κ`: the factor
* `ξ`: the rate
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model
* `π`: the robot's policy
* `h`: the counted human
* `s`: the state

The result is `(logSumPP I κ ξ).val M π [h] s = κ ξ I_h(s)`. -/
theorem firstT_pp_single (κ ξ : ℝ) {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
    (π : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (logSumPP I κ ξ).val M π [h] s = κ * ξ * I.val M π h s := by
  show -κ * Real.logb 2 (([h].map fun h => (2 : ℝ) ^ (-(ξ * I.val M π h s))).sum) = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact firstP_negLogb_exp κ ξ _

/-- **the log-sum aggregate at the state of R4 with all `N` humans counted**: every human has the
power `λ ld k` (`firstP_static_ip_n`), so the aggregate is `−κ ld (N 2^(−ξ λ ld k))`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hsum`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `κ`: the factor of the aggregate
* `ξ`: the rate of the aggregate
* `N`: the number of humans
* `k`: the number of goals (implicit)
* `hk`: `0 < k`

The result is that equation for `staticModel ℝ N k` at its state with `List.finRange N`. -/
theorem firstT_static_pp (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y) (κ ξ : ℝ) (N : ℕ)
    {k : ℕ} (hk : 0 < k) :
    (logSumPP I κ ξ).val (staticModel ℝ N k) unitPolicy (List.finRange N) () =
      -κ * Real.logb 2 (N * (2 : ℝ) ^ (-(ξ * (lam * Real.logb 2 k)))) := by
  show -κ * Real.logb 2 (((List.finRange N).map fun h =>
    (2 : ℝ) ^ (-(ξ * I.val (staticModel ℝ N k) unitPolicy h ()))).sum) = _
  have e : ((List.finRange N).map fun h =>
      (2 : ℝ) ^ (-(ξ * I.val (staticModel ℝ N k) unitPolicy h ()))) =
      (List.finRange N).map fun _ => (2 : ℝ) ^ (-(ξ * (lam * Real.logb 2 k))) :=
    List.map_congr_left fun h _ => by rw [firstP_static_ip_n h2 h3 hφ0 hφ1 hsum N hk h]
  rw [e, List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul]

/-- **the one-state trajectory at the state of R4 is realised**, with all `N` humans counted.

* `P`: present aggregate power
* `T`: trajectory-specific power
* `N`: the number of humans (implicit)
* `hN`: `0 < N`
* `k`: the number of goals (implicit)
* `hk`: `0 < k`

The result is `TPAt P T (roundDomain ℝ) [P(())] (T((), []))` in `staticModel ℝ N k`. -/
theorem firstT_static_tpAt (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) {N : ℕ} (hN : 0 < N)
    {k : ℕ} (hk : 0 < k) :
    TPAt P T (roundDomain ℝ) [P.val (staticModel ℝ N k) unitPolicy (List.finRange N) ()]
      (T.val (staticModel ℝ N k) unitPolicy (List.finRange N) () []) :=
  ⟨N, Unit, Unit, Unit, Fin k, staticModel ℝ N k, unitPolicy, List.finRange N, (), [],
    ⟨staticModel_wf N hk, unitPolicy_isPolicy _ fun _ => rfl⟩, List.nodup_finRange N,
    List.ne_nil_of_length_pos (by simpa using hN), rfl, rfl, rfl⟩

/-- **the log-sum aggregate satisfies (P8-S)** with (I7-S): `−κ ld 2^(−ξ x) = κ ξ x` is additive.

* `I`: the individual power object (implicit)
* `h7`: (I7-S) for `I` on the Round domain
* `κ`: the factor
* `ξ`: the rate

The result is `AxiomP8S (logSumPP I κ ξ) (roundDomain ℝ)`. -/
theorem firstT_logSumPP_axiomP8S (h7 : AxiomI7S I (roundDomain ℝ)) (κ ξ : ℝ) :
    AxiomP8S (logSumPP I κ ξ) (roundDomain ℝ) :=
  outerSumPP_axiomP8S (A := univ) (fun _ _ _ _ _ => mem_univ _) h7 fun x _ y _ => by
    simp only [firstP_negLogb_exp]
    ring

end Realised

/-! ### Necessity: the second and the third form meet the hypotheses on `T` -/

section Necessity

variable {P : RoundPPObject ℝ} {𝒟 : RoundDomain ℝ}

/-- **Necessity, third form** (`notes/phase-a-ptl-findings.md`, Section 6.3, "Where the axioms
do not select"): where `P` satisfies (P8-S), `T = −λ ld ∑_u γ^u 2^(−η P(s_u))` with `λ > 0`,
`γ ∈ (0, 1)` and `η > 0` (`firstTTP P (λ η ·) γ η`) satisfies (T1a), (T2a), (T3a), (T5b), (T6),
(T7d), (T8-S) and (T4a), and has the third form of Proposition 5.

* `P`: present aggregate power (implicit)
* `𝒟`: the domain (implicit)
* `hP8`: (P8-S) for `P` on `𝒟`
* `lam`: the factor `λ` (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `hl`: `0 < λ`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hη`: `0 < η`

The result is the conjunction of these axioms and `TPThirdForm`. -/
theorem firstTRound_necessity_third (hP8 : AxiomP8S P 𝒟) {lam γ η : ℝ} (hl : 0 < lam)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) :
    AxiomT1a P (firstTTP P (fun v => lam * η * v) γ η) 𝒟 ∧
      AxiomT2a P (firstTTP P (fun v => lam * η * v) γ η) 𝒟 ∧
      AxiomT3a P (firstTTP P (fun v => lam * η * v) γ η) 𝒟 ∧
      AxiomT5b P (firstTTP P (fun v => lam * η * v) γ η) 𝒟 ∧
      AxiomT6 P (firstTTP P (fun v => lam * η * v) γ η) 𝒟 ∧
      AxiomT7d P (firstTTP P (fun v => lam * η * v) γ η) 𝒟 ∧
      AxiomT8S (firstTTP P (fun v => lam * η * v) γ η) 𝒟 ∧
      AxiomT4a P (firstTTP P (fun v => lam * η * v) γ η) 𝒟 ∧
      TPThirdForm P (firstTTP P (fun v => lam * η * v) γ η) 𝒟 := by
  have hm : StrictMono fun v : ℝ => lam * η * v := strictMono_mul_left_of_pos (mul_pos hl hη)
  have hc : Continuous fun v : ℝ => lam * η * v := continuous_const.mul continuous_id
  exact ⟨firstTTP_axiomT1a, firstTTP_axiomT2a hm hc hγ hη.ne', firstTTP_axiomT3a hm hγ hη.ne',
    firstTTP_axiomT5b hm hγ hη.ne', firstTTP_axiomT6 hm hγ hγ1 hη.ne',
    firstTTP_axiomT7d hm hγ hη.ne', firstTTP_axiomT8S_lin hP8 hγ hη.ne' _,
    firstTTP_axiomT4a hc hγ hη, firstTTP_third hl hγ hγ1 hη⟩

/-- **Necessity, second form** (`notes/phase-a-ptl-findings.md`, Section 6.3, "Where the axioms
do not select"): where `P` satisfies (P8-S), `T = λ ld ∑_u γ^u 2^(−η P(s_u))` with `λ > 0`,
`γ ∈ (0, 1)` and `η < 0` (`firstTTP P (−λ η ·) γ η`) satisfies (T1a), (T2a), (T3a), (T5b), (T6),
(T7d) and (T8-S), and has the second form of Proposition 5; so without (T4a) these axioms do not
select between the second and the third form.

* `P`: present aggregate power (implicit)
* `𝒟`: the domain (implicit)
* `hP8`: (P8-S) for `P` on `𝒟`
* `lam`: the factor `λ` (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `hl`: `0 < λ`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hη`: `η < 0`

The result is the conjunction of these axioms and `TPSecondForm`. -/
theorem firstTRound_necessity_second (hP8 : AxiomP8S P 𝒟) {lam γ η : ℝ} (hl : 0 < lam)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : η < 0) :
    AxiomT1a P (firstTTP P (fun v => -(lam * η) * v) γ η) 𝒟 ∧
      AxiomT2a P (firstTTP P (fun v => -(lam * η) * v) γ η) 𝒟 ∧
      AxiomT3a P (firstTTP P (fun v => -(lam * η) * v) γ η) 𝒟 ∧
      AxiomT5b P (firstTTP P (fun v => -(lam * η) * v) γ η) 𝒟 ∧
      AxiomT6 P (firstTTP P (fun v => -(lam * η) * v) γ η) 𝒟 ∧
      AxiomT7d P (firstTTP P (fun v => -(lam * η) * v) γ η) 𝒟 ∧
      AxiomT8S (firstTTP P (fun v => -(lam * η) * v) γ η) 𝒟 ∧
      TPSecondForm P (firstTTP P (fun v => -(lam * η) * v) γ η) 𝒟 := by
  have hpos : 0 < -(lam * η) := by nlinarith
  have hm : StrictMono fun v : ℝ => -(lam * η) * v := strictMono_mul_left_of_pos hpos
  have hc : Continuous fun v : ℝ => -(lam * η) * v := continuous_const.mul continuous_id
  exact ⟨firstTTP_axiomT1a, firstTTP_axiomT2a hm hc hγ hη.ne, firstTTP_axiomT3a hm hγ hη.ne,
    firstTTP_axiomT5b hm hγ hη.ne, firstTTP_axiomT6 hm hγ hγ1 hη.ne, firstTTP_axiomT7d hm hγ hη.ne,
    firstTTP_axiomT8S_lin hP8 hγ hη.ne _, firstTTP_second hl hγ hγ1 hη⟩

end Necessity

/-! ### The counter-model: the hypotheses on `T` do not give the forms -/

section Counter

/-- **the outer function of the counter-model**: the identity on `[−1, ∞)` and `2 v + 1` below,
`Ψ(v + 1) − 1` with the kink `Ψ` of `firstPKink`.

* `v`: the argument

The result is `firstPKink (v + 1) − 1`. -/
noncomputable def firstTKink (v : ℝ) : ℝ := firstPKink (v + 1) - 1

/-- the outer function of the counter-model is strictly increasing.

The result is `StrictMono firstTKink`. -/
theorem firstTKink_strictMono : StrictMono firstTKink := fun a b hab => by
  unfold firstTKink
  have := firstPKink_strictMono (show a + 1 < b + 1 by linarith)
  linarith

/-- the outer function of the counter-model is continuous.

The result is `Continuous firstTKink`. -/
theorem firstTKink_continuous : Continuous firstTKink :=
  (firstPKink_continuous.comp (continuous_id.add continuous_const)).sub continuous_const

/-- the outer function of the counter-model is the identity on `[−1, ∞)`.

* `v`: the argument (implicit)
* `hv`: `−1 ≤ v`

The result is `firstTKink v = v`. -/
theorem firstTKink_of_ge {v : ℝ} (hv : -1 ≤ v) : firstTKink v = v := by
  rw [firstTKink, firstPKink_of_nonneg (by linarith)]
  ring

/-- the outer function of the counter-model is `2 v + 1` below `−1`.

* `v`: the argument (implicit)
* `hv`: `v < −1`

The result is `firstTKink v = 2 v + 1`. -/
theorem firstTKink_of_lt {v : ℝ} (hv : v < -1) : firstTKink v = 2 * v + 1 := by
  rw [firstTKink, firstPKink_of_neg (by linarith)]
  ring

/-- **the counter-model**: `T = Ψ'(E)` with `E` the certainty equivalent for `γ_r = 1/2`, `η = 1`
of the sequence of `P = logSumPP I 1 1`, and `Ψ' = firstTKink`.  On sequences with one counted
human (entries `≥ 0`) it is the third form `−ld ∑_u 2^(−u) 2^(−x_u)`, whose values there exceed
`−1`; below `−1`, reached with several counted humans, it is changed.

* `I`: the individual power object whose aggregate is read

The result is an object of trajectory-specific aggregate power on the Round domain over ℝ. -/
noncomputable def firstTCounterTP (I : RoundIPObject ℝ) : RoundTPObject ℝ :=
  firstTTP (logSumPP I 1 1) firstTKink (1 / 2) 1

/-- `W < 2` for `γ_r = 1/2`, `η = 1` and entries `≥ 0`: each `2^(−x) ≤ 1`.

* `xs`: the sequence (implicit)
* `hxs`: every entry is `≥ 0`

The result is `firstTW (1/2) 1 xs < 2`. -/
theorem firstTW_half_lt_two {xs : List ℝ} (hxs : ∀ x ∈ xs, 0 ≤ x) : firstTW (1 / 2) 1 xs < 2 := by
  induction xs with
  | nil => simp [firstTW, discSum_nil]
  | cons x xs ih =>
    rw [firstTW_cons]
    have h1 : (2 : ℝ) ^ (-(1 * x)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [hxs x List.mem_cons_self])
    have h2 := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    linarith

/-- the certainty equivalent for `γ_r = 1/2`, `η = 1` of a sequence of entries `≥ 0` exceeds `−1`.

* `xs`: the sequence (implicit)
* `hne`: `xs ≠ []`
* `hxs`: every entry is `≥ 0`

The result is `−1 < firstTCE (1/2) 1 xs`. -/
theorem firstTCE_half_gt {xs : List ℝ} (hne : xs ≠ []) (hxs : ∀ x ∈ xs, 0 ≤ x) :
    -1 < firstTCE (1 / 2) 1 xs := by
  have hW := firstTW_pos (by norm_num : (0 : ℝ) < 1 / 2) 1 hne
  have h2 := firstTW_half_lt_two hxs
  rw [firstTCE, div_one]
  have : Real.logb 2 (firstTW (1 / 2) 1 xs) < 1 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hW, Real.rpow_one]
    exact h2
  linarith

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- **`FirstTheoremTRound` fails: the counter-model** (`notes/phase-a-ptl-findings.md`, Section
6.3) [proved]: under `IPLogForm` with (C2a) to (C5a) and (I7-S), with `P = logSumPP I 1 1` (which
meets the hypotheses of `FirstTheoremPRoundSum` on `P`, `firstPRoundSum_necessity`), the
counter-model `firstTCounterTP I` satisfies (T1a), (T2a), (T3a), (T5b), (T6), (T7d), (T8-S) and
(T4a), and has neither the second nor the third form of Proposition 5.  All the hypotheses on `T`
but (T8-S) are kept by a continuous strictly increasing change of the scale of `T`, and (T8-S)
reads only sequences with one counted human, whose values exceed `−1`; with four and eight
humans in one goal each the one-state sequences `[−2]` and `[−3]` have the values `−3` and `−5`,
not on one line through 0 (`t8b_forms_single`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain

The result is the conjunction of these axioms for `logSumPP I 1 1` and `firstTCounterTP I` and
the negation of `TPSecondForm ∨ TPThirdForm`. -/
theorem firstTRound_counter (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hlog : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ)) :
    AxiomT1a (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT2a (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT3a (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT5b (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT6 (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT7d (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT8S (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT4a (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      ¬ (TPSecondForm (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∨
        TPThirdForm (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ)) := by
  obtain ⟨lam, φ, hlam, -, hφm, hφ0, hφ1, hsum⟩ := hlog
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hη : (1 : ℝ) ≠ 0 := one_ne_zero
  have hm := firstTKink_strictMono
  have hc := firstTKink_continuous
  refine ⟨firstTTP_axiomT1a, firstTTP_axiomT2a hm hc hγ hη, firstTTP_axiomT3a hm hγ hη,
    firstTTP_axiomT5b hm hγ hη, firstTTP_axiomT6 hm hγ hγ1 hη, firstTTP_axiomT7d hm hγ hη,
    firstTTP_axiomT8S (firstT_logSumPP_axiomP8S h7 1 1) hγ hη (Ici 0) (fun M π s hA => ?_)
      (fun xs hne hxs p hp => ?_), firstTTP_axiomT4a hc hγ one_pos, fun hF => ?_⟩
  · rw [firstT_pp_single, one_mul, one_mul]
    exact firstP_ip_nonneg h2 h3 h4 h5 hlam hφm hφ0 hφ1 hsum hA 0 s
  · have hE := firstTCE_half_gt hne hxs
    have hp' : (0 : ℝ) ≤ p := hp
    rw [firstTKink_of_ge (by linarith), firstTKink_of_ge hE.le, firstTKink_of_ge (by linarith)]
  · obtain ⟨c, hc⟩ := t8b_forms_single (Or.inr hF)
    have hv : ∀ N : ℕ, 0 < N →
        (logSumPP I 1 1).val (staticModel ℝ N 1) unitPolicy (List.finRange N) () =
          -Real.logb 2 N := by
      intro N _
      rw [firstT_static_pp h2 h3 hφ0 hφ1 hsum 1 1 N one_pos]
      simp
    have e4 : firstTKink (firstTCE (1 / 2) 1
        [(logSumPP I 1 1).val (staticModel ℝ 4 1) unitPolicy (List.finRange 4) ()]) =
        c * (logSumPP I 1 1).val (staticModel ℝ 4 1) unitPolicy (List.finRange 4) () :=
      hc _ _ (firstT_static_tpAt (logSumPP I 1 1) (firstTCounterTP I) (N := 4) (by norm_num)
        one_pos)
    have e8 : firstTKink (firstTCE (1 / 2) 1
        [(logSumPP I 1 1).val (staticModel ℝ 8 1) unitPolicy (List.finRange 8) ()]) =
        c * (logSumPP I 1 1).val (staticModel ℝ 8 1) unitPolicy (List.finRange 8) () :=
      hc _ _ (firstT_static_tpAt (logSumPP I 1 1) (firstTCounterTP I) (N := 8) (by norm_num)
        one_pos)
    have l4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    have l8 : Real.logb 2 ((8 : ℕ) : ℝ) = 3 := by
      rw [show ((8 : ℕ) : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    rw [hv 4 (by norm_num), l4, firstTCE_singleton _ hη, firstTKink_of_lt (by norm_num)] at e4
    rw [hv 8 (by norm_num), l8, firstTCE_singleton _ hη, firstTKink_of_lt (by norm_num)] at e8
    linarith

end Counter


/-! ### Necessity: the second form fails (T4a) -/

section SecondT4a

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- **the second form fails (T4a)** under the log-sum aggregate (`notes/phase-a-ptl-findings.md`,
Section 6.3, "Where the axioms do not select"): on the chain model (X7) with one human, the
sequence `(0)` is realised, and so is `(0, y)` with `y = κ ξ λ ld (1 + 2^m)` as large as asked;
`FindingT4aForms` then excludes the second form under (T4a).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `κ`: the factor of the aggregate (implicit)
* `ξ`: the rate of the aggregate (implicit)
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`
* `T`: trajectory-specific power (implicit)
* `hT`: `T` has the second form for `logSumPP I κ ξ` on the Round domain

The result is `¬ AxiomT4a (logSumPP I κ ξ) T (roundDomain ℝ)`. -/
theorem firstTRound_second_not_T4a (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hlog : IPLogForm C I (roundDomain ℝ)) {κ ξ : ℝ}
    (hκ : 0 < κ) (hξ : 0 < ξ) {T : RoundTPObject ℝ}
    (hT : TPSecondForm (logSumPP I κ ξ) T (roundDomain ℝ)) :
    ¬ AxiomT4a (logSumPP I κ ξ) T (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hsum⟩ := hlog
  intro hT4
  have hc : 0 < κ * ξ * lam := mul_pos (mul_pos hκ hξ) hlam
  have h0 : ∃ v, TPAt (logSumPP I κ ξ) T (roundDomain ℝ) [0] v := by
    obtain ⟨vss, -, -, -, -, -, hL⟩ := chain_realised h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum 0 0
      (fun _ _ => 0) (fun _ _ _ => le_rfl) fun _ => 0
    have := (chainModel_tpAt (logSumPP I κ ξ) T 0 0 vss (fun _ => 0) (gacInv C)
      (List.nodup_singleton (0 : Fin 1)) (List.cons_ne_nil _ _)).1
    have e : ppSeq (logSumPP I κ ξ) (chainModel 0 0 vss (fun _ => 0) (gacInv C)) unitPolicy [0]
        (.node 0) ((List.range 0).map fun u => .node (u + 1)) = [0] := by
      simp only [ppSeq, List.range_zero, List.map_nil, List.map_cons, firstT_pp_single, hL]
      simp
    rw [e] at this
    exact ⟨_, this⟩
  obtain ⟨v, hv⟩ := h0
  refine (FindingT4aForms _ T ⟨[0], v, hv, fun B => ?_⟩ hT4).2 hT
  obtain ⟨m, hm⟩ := exists_nat_gt (B / (κ * ξ * lam))
  obtain ⟨vss, -, -, -, -, hx, hL⟩ := chain_realised h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum 0 1
    (fun _ _ => 0) (fun _ _ _ => le_rfl) fun _ => 2 ^ m
  have := (chainModel_tpAt (logSumPP I κ ξ) T 0 1 vss (fun _ => 2 ^ m) (gacInv C)
    (List.nodup_singleton (0 : Fin 1)) (List.cons_ne_nil _ _)).1
  have e : ppSeq (logSumPP I κ ξ) (chainModel 0 1 vss (fun _ => 2 ^ m) (gacInv C)) unitPolicy
      [0] (.node 0) ((List.range 1).map fun u => .node (u + 1)) =
      [0] ++ [κ * ξ * (lam * Real.logb 2 (1 + ((2 ^ m : ℕ) : ℝ)))] := by
    simp only [ppSeq, List.range_one, List.map_nil, List.map_cons, firstT_pp_single,
      hx 0 one_pos, hL]
    simp
  rw [e] at this
  refine ⟨_, _, ?_, this⟩
  have hlog2 : (m : ℝ) ≤ Real.logb 2 (1 + ((2 ^ m : ℕ) : ℝ)) := by
    rw [← firstP_logb_two_pow m]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
  have hB : B < κ * ξ * lam * m := by rwa [div_lt_iff₀ hc, mul_comm] at hm
  nlinarith

end SecondT4a

/-! ### Independence of (T8-S) -/

section Indep

variable {P : RoundPPObject ℝ}

/-- **the model without (T8-S)**: `T = E + 1`, `E` the certainty equivalent
(`notes/phase-a-ptl-findings.md`, Section 6.3, "Where the axioms do not select").

* `P`: present aggregate power
* `γ`: the discount factor
* `η`: the rate

The result is the object `firstTTP P (· + 1) γ η`. -/
noncomputable def firstTShiftTP (P : RoundPPObject ℝ) (γ η : ℝ) : RoundTPObject ℝ :=
  firstTTP P (fun v => v + 1) γ η

/-- **(T8-S) is independent of the other hypotheses on `T`** (`notes/phase-a-ptl-findings.md`,
Section 6.3, "Where the axioms do not select") [proved]: where `P` satisfies (P8-S), `T = E + 1`
satisfies (T1a), (T2a), (T3a), (T5b), (T6), (T7d) and (T4a) but not (T8-S), and has neither the
second nor the third form.  At the state of R4 with one human in one goal (`staticModel ℝ 1 1`)
with value `p` of `P`, and at its product with itself (value `2 p` by (P8-S)), the one-state
sequences have the values `p + 1` and `2 p + 1`, which (T8-S) would make `2 p + 2` and which no
line through 0 (`t8b_forms_single`) gives.

* `P`: present aggregate power (implicit)
* `hP8`: (P8-S) for `P` on the Round domain
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hη`: `0 < η`

The result is the conjunction of the seven axioms, `¬ AxiomT8S` and the negation of
`TPSecondForm ∨ TPThirdForm`. -/
theorem firstTRound_indep_T8S (hP8 : AxiomP8S P (roundDomain ℝ)) {γ η : ℝ} (hγ : 0 < γ)
    (hγ1 : γ < 1) (hη : 0 < η) :
    AxiomT1a P (firstTShiftTP P γ η) (roundDomain ℝ) ∧
      AxiomT2a P (firstTShiftTP P γ η) (roundDomain ℝ) ∧
      AxiomT3a P (firstTShiftTP P γ η) (roundDomain ℝ) ∧
      AxiomT5b P (firstTShiftTP P γ η) (roundDomain ℝ) ∧
      AxiomT6 P (firstTShiftTP P γ η) (roundDomain ℝ) ∧
      AxiomT7d P (firstTShiftTP P γ η) (roundDomain ℝ) ∧
      AxiomT4a P (firstTShiftTP P γ η) (roundDomain ℝ) ∧
      ¬ AxiomT8S (firstTShiftTP P γ η) (roundDomain ℝ) ∧
      ¬ (TPSecondForm P (firstTShiftTP P γ η) (roundDomain ℝ) ∨
        TPThirdForm P (firstTShiftTP P γ η) (roundDomain ℝ)) := by
  have hm : StrictMono fun v : ℝ => v + 1 := fun a b h => by linarith
  have hc : Continuous fun v : ℝ => v + 1 := continuous_id.add continuous_const
  have hA : Adm (roundDomain ℝ) (staticModel ℝ 1 1) unitPolicy :=
    ⟨staticModel_wf 1 one_pos, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hst := staticModel_isStatic ℝ 1 1
  have hD := RoundModel.prodStatic_wf _ _ hA.1 hA.1
  have hAD : Adm (roundDomain ℝ) ((staticModel ℝ 1 1).prodStatic (staticModel ℝ 1 1))
      (RoundModel.staticPolicy unitPolicy) := ⟨hD, staticPolicy_isPolicy _ hA.2⟩
  have hp := hP8 (staticModel ℝ 1 1) unitPolicy (staticModel ℝ 1 1) unitPolicy () () hA hA hst hD
  set p := P.val (staticModel ℝ 1 1) unitPolicy [0] () with hpdef
  have v1 : (firstTShiftTP P γ η).val (staticModel ℝ 1 1) unitPolicy [0] () [] = p + 1 := by
    show firstTCE γ η [p] + 1 = p + 1
    rw [firstTCE_singleton γ hη.ne']
  have v2 : (firstTShiftTP P γ η).val ((staticModel ℝ 1 1).prodStatic (staticModel ℝ 1 1))
      (RoundModel.staticPolicy unitPolicy) [0] ((), ()) [] = p + p + 1 := by
    show firstTCE γ η [P.val _ _ [0] ((), ())] + 1 = _
    rw [firstTCE_singleton γ hη.ne', hp]
  refine ⟨firstTTP_axiomT1a, firstTTP_axiomT2a hm hc hγ hη.ne', firstTTP_axiomT3a hm hγ hη.ne',
    firstTTP_axiomT5b hm hγ hη.ne', firstTTP_axiomT6 hm hγ hγ1 hη.ne',
    firstTTP_axiomT7d hm hγ hη.ne', firstTTP_axiomT4a hc hγ hη, fun hT8 => ?_, fun hF => ?_⟩
  · have := hT8 (staticModel ℝ 1 1) unitPolicy (staticModel ℝ 1 1) unitPolicy () () [] hA hA hst
      hD rfl
    rw [List.map_nil, v2, v1] at this
    linarith
  · obtain ⟨c, hcF⟩ := t8b_forms_single (Or.inr hF)
    have e1 := hcF _ _ (show TPAt P (firstTShiftTP P γ η) (roundDomain ℝ) [p]
      ((firstTShiftTP P γ η).val (staticModel ℝ 1 1) unitPolicy [0] () []) from
      ⟨1, Unit, Unit, Unit, Fin 1, staticModel ℝ 1 1, unitPolicy, [0], (), [], hA,
        List.nodup_singleton _, List.cons_ne_nil _ _, rfl, rfl, rfl⟩)
    have e2 := hcF _ _ (show TPAt P (firstTShiftTP P γ η) (roundDomain ℝ)
      [P.val ((staticModel ℝ 1 1).prodStatic (staticModel ℝ 1 1))
        (RoundModel.staticPolicy unitPolicy) [0] ((), ())]
      ((firstTShiftTP P γ η).val ((staticModel ℝ 1 1).prodStatic (staticModel ℝ 1 1))
        (RoundModel.staticPolicy unitPolicy) [0] ((), ()) []) from
      ⟨1, _, _, _, _, (staticModel ℝ 1 1).prodStatic (staticModel ℝ 1 1),
        RoundModel.staticPolicy unitPolicy, [0], ((), ()), [], hAD, List.nodup_singleton _,
        List.cons_ne_nil _ _, rfl, rfl, rfl⟩)
    rw [v1] at e1
    rw [v2, hp, show c * (p + p) = 2 * (c * p) by ring] at e2
    linarith

end Indep

/-! ### A repair (ruling 112): composition with a static component for several humans -/

section Repair

/-- **(T8-SC), composition with a static component, cardinal, for several humans** (a
candidate axiom beside (T8-S), analogous to (P5-SC); `notes/phase-a-ptl-findings.md`, Section
6.3): for admissible `(M₁, π₁)` and a static `M₂` with the product (`RoundModel.prodStatic`) in `𝒟`,
counted humans `who` who all lie in `k` goals that contain `t₂`, and a possible trajectory
`(s, rest)` of `M₁`, the change `T((s, t₂), [(x, t₂) | x ∈ rest]) − T_{M₁}(s, rest)` is the same
in any two such situations with the same number of counted humans and the same `k`.

* `T`: trajectory-specific aggregate power on the Round domain over ℝ
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT8SC (T : RoundTPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (who : List (Fin n)) (s : St₁) (rest : List St₁)
    (t₂ : St₂)
    {n' : ℕ} {St₁' Ar₁' Ah₁' Γ₁' St₂' Ar₂' Ah₂' Γ₂' : Type}
    (M₁' : RoundModel n' St₁' Ar₁' Ah₁' Γ₁' ℝ) (π₁' : St₁' → FinDist ℝ Ar₁')
    (M₂' : RoundModel n' St₂' Ar₂' Ah₂' Γ₂' ℝ) (who' : List (Fin n')) (s' : St₁')
    (rest' : List St₁') (t₂' : St₂') (k : ℕ),
    Adm 𝒟 M₁ π₁ → 𝒟 M₂ → M₂.IsStatic → 𝒟 (M₁.prodStatic M₂) → who.Nodup → who ≠ [] →
    M₁.IsPlay s rest →
    Adm 𝒟 M₁' π₁' → 𝒟 M₂' → M₂'.IsStatic → 𝒟 (M₁'.prodStatic M₂') → who'.Nodup → who' ≠ [] →
    M₁'.IsPlay s' rest' →
    who.length = who'.length → M₂.GoalCountIs who t₂ k → M₂'.GoalCountIs who' t₂' k →
    T.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂)
        (rest.map fun x => (x, t₂)) - T.val M₁ π₁ who s rest
      = T.val (M₁'.prodStatic M₂') (RoundModel.staticPolicy π₁') who' (s', t₂')
        (rest'.map fun x => (x, t₂')) - T.val M₁' π₁' who' s' rest'

variable {P : RoundPPObject ℝ} {γ η : ℝ} {𝒟 : RoundDomain ℝ}

/-- **`firstTTP` with a linear `H` satisfies (T8-SC)** where `P` satisfies (P5-SC): along the
trajectory the static component adds one amount `d` to every entry of the sequence of `P`
((P5-SC) at the states of the trajectory), so it adds `d` to the certainty equivalent
(`firstTCE_shift`) and `μ d` to `T`; (P5-SC) makes `d` the same in the two situations.

* `P`: present aggregate power (implicit)
* `γ`: the discount factor (implicit)
* `η`: the rate (implicit)
* `𝒟`: the domain (implicit)
* `hP5`: (P5-SC) for `P` on `𝒟`
* `hγ`: `0 < γ`
* `hη`: `η ≠ 0`
* `μ`: the factor of `H = μ ·`

The result is `AxiomT8SC (firstTTP P (μ ·) γ η) 𝒟`. -/
theorem firstTTP_axiomT8SC_lin (hP5 : AxiomP5SC P 𝒟) (hγ : 0 < γ) (hη : η ≠ 0) (μ : ℝ) :
    AxiomT8SC (firstTTP P (fun v => μ * v) γ η) 𝒟 := by
  intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s rest t₂ n' St₁' Ar₁' Ah₁' Γ₁' St₂' Ar₂'
    Ah₂' Γ₂' M₁' π₁' M₂' who' s' rest' t₂' k hA hM₂ hst hD hnd hne _ hA' hM₂' hst' hD' hnd'
    hne' _ hlen hk hk'
  have shift : ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
      (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
      (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (who : List (Fin n)) (s : St₁) (rest : List St₁)
      (t₂ : St₂), Adm 𝒟 M₁ π₁ → 𝒟 M₂ → M₂.IsStatic → 𝒟 (M₁.prodStatic M₂) → who.Nodup →
      who ≠ [] → M₂.GoalCountIs who t₂ k →
      (firstTTP P (fun v => μ * v) γ η).val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who
          (s, t₂) (rest.map fun x => (x, t₂)) -
          (firstTTP P (fun v => μ * v) γ η).val M₁ π₁ who s rest
        = μ * (P.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂)
          - P.val M₁ π₁ who s) := by
    intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s rest t₂ hA hM₂ hst hD hnd hne hk
    set d := P.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂)
      - P.val M₁ π₁ who s
    have e : ppSeq P (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂)
        (rest.map fun x => (x, t₂)) = (ppSeq P M₁ π₁ who s rest).map fun x => x + d := by
      have e0 : ((s, t₂) :: rest.map fun x => (x, t₂)) = (s :: rest).map fun x => (x, t₂) := rfl
      simp only [ppSeq]
      rw [e0, List.map_map, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      have := hP5 M₁ π₁ M₂ who x t₂ M₁ π₁ M₂ who s t₂ k hA hM₂ hst hD hnd hne hA hM₂ hst hD hnd
        hne rfl hk hk
      simp only [Function.comp_apply]
      linarith
    have hne' : ppSeq P M₁ π₁ who s rest ≠ [] := by simp [ppSeq]
    show μ * firstTCE γ η _ - μ * firstTCE γ η _ = μ * d
    rw [e, firstTCE_shift hγ hη hne']
    ring
  rw [shift M₁ π₁ M₂ who s rest t₂ hA hM₂ hst hD hnd hne hk,
    shift M₁' π₁' M₂' who' s' rest' t₂' hA' hM₂' hst' hD' hnd' hne' hk',
    hP5 M₁ π₁ M₂ who s t₂ M₁' π₁' M₂' who' s' t₂' k hA hM₂ hst hD hnd hne hA' hM₂' hst' hD' hnd'
      hne' hlen hk hk']

end Repair

/-! ### The counter-model fails (T8-SC) -/

section CounterSC

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- **a static component adds `κ ξ λ ld k` to the log-sum aggregate**, where every counted human
lies in `k` goals that contain `t₂` (`firstP_prodStatic_expSum`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hsum`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `h7`: (I7-S) for `I` on the Round domain
* `κ`: the factor of the aggregate
* `ξ`: the rate of the aggregate
* `n`, `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the parameters of the two models
  (implicit)
* `M₁`: the first model (implicit)
* `π₁`: the robot's policy in `M₁` (implicit)
* `M₂`: the static model (implicit)
* `hA₁`: `(M₁, π₁)` is an admissible pair of the Round domain
* `hM₂`: `M₂` lies in the Round domain
* `hst`: `M₂` is static
* `hP`: the product lies in the Round domain
* `who`: the counted humans (implicit)
* `hne`: `who ≠ []`
* `k`: the number of goals (implicit)
* `s`: the state of `M₁`
* `t₂`: the state of `M₂`
* `hk`: every counted human lies in `k` goals that contain `t₂` (`GoalCountIs`)

The result is `P_{M₁⊗M₂}(s, t₂) = P_{M₁}(s) + κ ξ λ ld k` for `P = logSumPP I κ ξ`. -/
theorem firstT_prod_pp (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) (κ ξ : ℝ) {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} (hA₁ : Adm (roundDomain ℝ) M₁ π₁)
    (hM₂ : (roundDomain ℝ) M₂) (hst : M₂.IsStatic) (hP : (roundDomain ℝ) (M₁.prodStatic M₂))
    {who : List (Fin n)} (hne : who ≠ []) {k : ℕ} (s : St₁) (t₂ : St₂)
    (hk : M₂.GoalCountIs who t₂ k) :
    (logSumPP I κ ξ).val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂) =
      (logSumPP I κ ξ).val M₁ π₁ who s + κ * ξ * (lam * Real.logb 2 k) := by
  show -κ * Real.logb 2 ((who.map fun h =>
      (2 : ℝ) ^ (-(ξ * I.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h (s, t₂)))).sum) =
    -κ * Real.logb 2 ((who.map fun h => (2 : ℝ) ^ (-(ξ * I.val M₁ π₁ h s))).sum) + _
  have hS : 0 < (who.map fun h => (2 : ℝ) ^ (-(ξ * I.val M₁ π₁ h s))).sum :=
    List.sum_pos _ (fun x hx => by
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
      exact Real.rpow_pos_of_pos two_pos _) (by simpa using hne)
  rw [firstP_prodStatic_expSum h2 h3 hφ0 hφ1 hsum h7 hA₁ hM₂ hst hP s t₂ hk,
    Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hS.ne',
    Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **the counter-model fails (T8-SC)** (`notes/phase-a-ptl-findings.md`, Section 6.3)
[proved]: with `N = 2^m` humans, `m > λ + 1`, the static component with two goals per human
adds `λ` to `P`; at the state of R4 with one goal per human (`P = −m`) both values lie where
`Ψ' v = 2 v + 1`, so `T` changes by `2 λ`, and at the state of R4 with `2^j` goals per human,
`λ j > m` (`P ≥ 0`), where `Ψ'` is the identity, by `λ`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `h2`, `h3`: (C2a) and (C3) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain

The result is `¬ AxiomT8SC (firstTCounterTP I) (roundDomain ℝ)`. -/
theorem firstTCounter_not_T8SC (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (hlog : IPLogForm C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) : ¬ AxiomT8SC (firstTCounterTP I) (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, -, -, hφ0, hφ1, hsum⟩ := hlog
  intro hT
  obtain ⟨m, hm⟩ := exists_nat_gt (lam + 1)
  obtain ⟨j, hj⟩ := exists_nat_gt (m / lam)
  have hjm : (m : ℝ) < lam * j := by rwa [div_lt_iff₀ hlam, mul_comm] at hj
  have hne : List.finRange (2 ^ m) ≠ [] := List.ne_nil_of_length_pos (by simp)
  have hnd := List.nodup_finRange (2 ^ m)
  have hA : ∀ {k : ℕ}, 0 < k → Adm (roundDomain ℝ) (staticModel ℝ (2 ^ m) k) unitPolicy :=
    fun hk => ⟨staticModel_wf _ hk, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hM₂ := staticModel_wf (K := ℝ) (2 ^ m) two_pos
  have hst := staticModel_isStatic ℝ (2 ^ m) 2
  have hk2 : (staticModel ℝ (2 ^ m) 2).GoalCountIs (List.finRange (2 ^ m)) () 2 :=
    fun h _ => staticModel_goalCount ℝ _ 2 h
  have hval : ∀ {k : ℕ}, 0 < k →
      (logSumPP I 1 1).val (staticModel ℝ (2 ^ m) k) unitPolicy (List.finRange (2 ^ m)) () =
        lam * Real.logb 2 k - m := by
    intro k hk
    rw [firstT_static_pp h2 h3 hφ0 hφ1 hsum 1 1 (2 ^ m) hk,
      Real.logb_mul (by positivity) (Real.rpow_pos_of_pos two_pos _).ne',
      Real.logb_rpow two_pos (by norm_num), firstP_logb_two_pow]
    ring
  have hprod : ∀ {k : ℕ}, 0 < k →
      (logSumPP I 1 1).val ((staticModel ℝ (2 ^ m) k).prodStatic (staticModel ℝ (2 ^ m) 2))
        (RoundModel.staticPolicy unitPolicy) (List.finRange (2 ^ m)) ((), ()) =
        lam * Real.logb 2 k - m + lam := by
    intro k hk
    rw [firstT_prod_pp h2 h3 hφ0 hφ1 hsum h7 1 1 (hA hk) hM₂ hst
      (RoundModel.prodStatic_wf _ _ (hA hk).1 hM₂) hne () () hk2, hval hk,
      show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    ring
  have key := hT (staticModel ℝ (2 ^ m) 1) unitPolicy (staticModel ℝ (2 ^ m) 2)
    (List.finRange (2 ^ m)) () [] () (staticModel ℝ (2 ^ m) (2 ^ j)) unitPolicy
    (staticModel ℝ (2 ^ m) 2) (List.finRange (2 ^ m)) () [] () 2 (hA one_pos) hM₂ hst
    (RoundModel.prodStatic_wf _ _ (hA one_pos).1 hM₂) hnd hne rfl (hA (by positivity)) hM₂ hst
    (RoundModel.prodStatic_wf _ _ (hA (by positivity)).1 hM₂) hnd hne rfl rfl hk2 hk2
  have l1 := hval (k := 1) one_pos
  have p1 := hprod (k := 1) one_pos
  have lj := hval (k := 2 ^ j) (by positivity)
  have pj := hprod (k := 2 ^ j) (by positivity)
  rw [Nat.cast_one, Real.logb_one, mul_zero, zero_sub] at l1 p1
  rw [firstP_logb_two_pow] at lj pj
  change firstTKink (firstTCE (1 / 2) 1 [_]) - firstTKink (firstTCE (1 / 2) 1 [_]) =
    firstTKink (firstTCE (1 / 2) 1 [_]) - firstTKink (firstTCE (1 / 2) 1 [_]) at key
  simp only [firstTCE_singleton _ one_ne_zero] at key
  rw [p1, l1, pj, lj, firstTKink_of_lt (by linarith), firstTKink_of_lt (by linarith),
    firstTKink_of_ge (by nlinarith), firstTKink_of_ge (by nlinarith)] at key
  linarith

end CounterSC

end SafeAgents
