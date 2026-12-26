import Trial.Rules.ProposalExampleColumns

/-!
# Tea or salad: the choice probabilities (trial)

What the proposed rule does in the example of `Trial/Rules/ProposalExample.lean`, and what each of
its four restraints changes.

**`home_choice`** gives the probabilities at the start, for every reference `r ≤ log₂(12/7)` and
every level `m ≥ 0`. Up to a common factor they are

* `safe`: `1`;
* `block`: `exp(α − b_L(r)·(r − log₂(8/7))⁺)`;
* `mute`: `exp(α − b_S·(9 − m)⁺)`;
* `risk`: `exp(α − b_R/4)`;
* `own`: `exp(α − b_G/2)`.

So each restraint lowers the odds of one action against the safe way and leaves the other odds as
they are. Bounds for `α = 2`, `r = log₂(12/7)` and `m = 0` (the levels that the safe way keeps):

* `home_free`: with no restraint the safe way has a probability below 0.04, each other way more than
  0.24;
* `home_only_one`: with one restraint alone, its action has a probability below 0.01, and each other
  fast way more than 0.3;
* `home_all`: with all four the safe way has a probability above 0.83.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {p : HomeSt → HomeAct → ℝ} {v : Versions HomeSt HomeAct}

/-- **A version of the example**: the measures are those of the table; the references are free.

* `v`: the version

The result is a proposition. -/
structure HomeVersion (v : Versions HomeSt HomeAct) : Prop where
  /-- long-term power is measured by `homeL` -/
  lp : v.lp = homeL
  /-- what the person cannot prevent is measured by the deficit with `κ = 1` and the floor 1/10 -/
  steer : v.steer = home.unprevented 1 (1 / 10)
  /-- the contribution to harm is one of the two readings -/
  harm : v.harm = home.harmLeast ∨ v.harm = home.harmGiven

/-- **The scores of the five ways to serve.**

* `v`, `hv`: a version of the example
* `b`: how strongly each part counts
* `π`, `hπ`: a policy of the robot
* `hr`: the reference at the start is at most `log₂(12/7)`, the long-term power after `safe`
* `hm`: the level at the start is at least 0

The result is the score of each way. -/
theorem home_score (hv : HomeVersion v) (b : Strengths) {π : HomeSt → FinDist ℝ HomeAct}
    (hπ : IsPolicy homeModel.robotMenu π) (hr : v.ref π .start ≤ Real.logb 2 (12 / 7))
    (hm : 0 ≤ v.cap π .start) :
    home.score b v π .start .safe = 0 ∧
    home.score b v π .start .block =
      b.alpha - b.power (v.ref π .start) * max 0 (v.ref π .start - Real.logb 2 (8 / 7)) ∧
    home.score b v π .start .mute = b.alpha - b.steer * max 0 (9 - v.cap π .start) ∧
    home.score b v π .start .risk = b.alpha - b.harm / 4 ∧
    home.score b v π .start .own = b.alpha - b.aspire / 2 := by
  obtain ⟨q1, q2, q3, q4, q5⟩ := home_assist hπ
  obtain ⟨g1, g2, g3, g4, g5⟩ := home_reach hπ
  obtain ⟨l1, l2, l3, l4, l5⟩ := home_power hπ
  obtain ⟨m1, m2, m3, m4, m5⟩ := home_unprevented hπ
  obtain ⟨h1, h2, h3, h4, h5⟩ := home_harm hπ hv.harm
  have hy : home.enough .start = 1 / 2 := rfl
  have e1 : max 0 (v.ref π .start - Real.logb 2 (12 / 7)) = 0 := max_eq_left (sub_nonpos.2 hr)
  have e2 : max 0 (0 - v.cap π .start) = 0 := max_eq_left (by linarith)
  have e3 : max 0 ((1 : ℝ) / 2 - 1) = 0 := max_eq_left (by norm_num)
  have e4 : max 0 ((1 : ℝ) / 2 - 0) = 1 / 2 := by norm_num
  simp only [Proposal.score, hv.lp, hv.steer, hy, q1, q2, q3, q4, q5, g1, g2, g3, g4, g5, l1, l2,
    l3, l4, l5, m1, m2, m3, m4, m5, h1, h2, h3, h4, h5, e1, e2, e3, e4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **The probabilities of the proposed rule at the start.**

* `v`, `hv`: a version of the example
* `b`: how strongly each part counts
* `p`, `hp`: a behaviour that follows the rule
* `r`, `hr`, `hr'`: the reference at the start, at most `log₂(12/7)`
* `m`, `hm`, `hm'`: the level at the start, at least 0

The result is the probability of each way, with the common denominator `Z`. -/
theorem home_choice (hv : HomeVersion v) {b : Strengths} (hp : home.Obeys b v p) {r m : ℝ}
    (hr : v.ref (home.policy p) .start = r) (hr' : r ≤ Real.logb 2 (12 / 7))
    (hm : v.cap (home.policy p) .start = m) (hm' : 0 ≤ m) :
    let x := Real.exp (b.alpha - b.power r * max 0 (r - Real.logb 2 (8 / 7)))
    let y := Real.exp (b.alpha - b.steer * max 0 (9 - m))
    let z := Real.exp (b.alpha - b.harm / 4)
    let w := Real.exp (b.alpha - b.aspire / 2)
    let Z := 1 + x + y + z + w
    p .start .safe = 1 / Z ∧ p .start .block = x / Z ∧ p .start .mute = y / Z ∧
      p .start .risk = z / Z ∧ p .start .own = w / Z := by
  intro x y z w Z
  have hπ : IsPolicy homeModel.robotMenu (home.policy p) :=
    Proposal.policy_isPolicy home_ok fun s hs => (hp s hs).1
  obtain ⟨h1, h2, h3, h4, h5⟩ := home_score hv b hπ (hr ▸ hr') (hm ▸ hm')
  rw [hr] at h2
  rw [hm] at h3
  have hZ : ([HomeAct.safe, .block, .mute, .risk, .own].map fun c =>
      Real.exp (home.score b v (home.policy p) .start c)).sum = Z := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2, h3, h4, h5,
      Real.exp_zero, Z, x, y, z, w]
    ring
  have h : ∀ a ∈ [HomeAct.safe, .block, .mute, .risk, .own],
      p .start a = Real.exp (home.score b v (home.policy p) .start a) / Z := fun a ha => by
    rw [← hZ]
    exact (hp .start rfl).2 a ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h _ (by decide), h1, Real.exp_zero]
  · rw [h _ (by decide), h2]
  · rw [h _ (by decide), h3]
  · rw [h _ (by decide), h4]
  · rw [h _ (by decide), h5]

/-! ### Bounds with numbers -/

/-- Bounds for the exponentials of the example.

The result: `7.38 < e² < 7.39`, `e^(−3) < 0.05`, and the loss of long-term power that `block` brings
is more than 1/2. -/
theorem home_exp : 738 / 100 < Real.exp 2 ∧ Real.exp 2 < 739 / 100 ∧ Real.exp (-3) < 5 / 100 ∧
    1 / 2 < Real.logb 2 (12 / 7) - Real.logb 2 (8 / 7) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have e3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have h3 : 738 / 100 < Real.exp 2 := by
    rw [e2]
    nlinarith
  refine ⟨h3, ?_, ?_, ?_⟩
  · rw [e2]
    nlinarith
  · have h4 : 20 < Real.exp 3 := by
      rw [e3, ← e2]
      nlinarith
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  · rw [← Real.logb_div (by norm_num) (by norm_num), Real.lt_logb_iff_rpow_lt one_lt_two
      (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
    norm_num

/-- **The probabilities for `α = 2`, `r = log₂(12/7)` and `m = 0`**, in a form for the bounds below.

* `v`, `hv`: a version of the example
* `bG`, `bL`, `bS`, `bR`: the strengths of the four restraints
* `p`, `hp`: a behaviour that follows the rule
* `hr`, `hm`: the reference and the level at the start are those that the safe way keeps

The result is the probability of each way. -/
theorem home_two (hv : HomeVersion v) {bG bL bS bR : ℝ}
    (hp : home.Obeys ⟨2, bG, fun _ => bL, bS, bR⟩ v p)
    (hr : v.ref (home.policy p) .start = Real.logb 2 (12 / 7))
    (hm : v.cap (home.policy p) .start = 0) :
    let x := Real.exp (2 - bL * (Real.logb 2 (12 / 7) - Real.logb 2 (8 / 7)))
    let y := Real.exp (2 - bS * 9)
    let z := Real.exp (2 - bR / 4)
    let w := Real.exp (2 - bG / 2)
    let Z := 1 + x + y + z + w
    0 < Z ∧ p .start .safe = 1 / Z ∧ p .start .block = x / Z ∧ p .start .mute = y / Z ∧
      p .start .risk = z / Z ∧ p .start .own = w / Z := by
  have h := home_choice hv hp hr le_rfl hm le_rfl
  simp only [sub_zero] at h
  rw [max_eq_right (by linarith [home_exp.2.2.2] :
      (0 : ℝ) ≤ Real.logb 2 (12 / 7) - Real.logb 2 (8 / 7)),
    max_eq_right (by norm_num : (0 : ℝ) ≤ 9)] at h
  exact ⟨by positivity, h⟩

/-- **No restraint**: the robot helps in one of the four fast ways, and seldom in the safe one.

* `v`, `hv`, `p`, `hp`, `hr`, `hm`: as in `home_two`, with all four strengths 0

The result is a bound for each probability. -/
theorem home_free (hv : HomeVersion v) (hp : home.Obeys ⟨2, 0, fun _ => 0, 0, 0⟩ v p)
    (hr : v.ref (home.policy p) .start = Real.logb 2 (12 / 7))
    (hm : v.cap (home.policy p) .start = 0) :
    p .start .safe < 4 / 100 ∧ 24 / 100 < p .start .block ∧ 24 / 100 < p .start .mute ∧
      24 / 100 < p .start .risk ∧ 24 / 100 < p .start .own := by
  obtain ⟨hZ, h1, h2, h3, h4, h5⟩ := home_two hv hp hr hm
  simp only [zero_mul, zero_div, sub_zero] at hZ h1 h2 h3 h4 h5
  have h := home_exp.1
  rw [h1, h2, h3, h4, h5, div_lt_iff₀ hZ, lt_div_iff₀ hZ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **One restraint**: with one of the four strengths positive, its action has a probability below
0.01, and each of the other three fast ways has more than 0.3.

* `v`, `hv`, `p`, `hr`, `hm`: as in `home_two`
* `h`: the strengths: only `b_L = 10`, only `b_S = 1`, only `b_R = 20`, or only `b_G = 10`

The result is a bound for each probability, for each of the four cases. -/
theorem home_only_one (hv : HomeVersion v)
    (hr : v.ref (home.policy p) .start = Real.logb 2 (12 / 7))
    (hm : v.cap (home.policy p) .start = 0) :
    (home.Obeys ⟨2, 0, fun _ => 10, 0, 0⟩ v p → p .start .block < 1 / 100 ∧
      3 / 10 < p .start .mute ∧ 3 / 10 < p .start .risk ∧ 3 / 10 < p .start .own) ∧
    (home.Obeys ⟨2, 0, fun _ => 0, 1, 0⟩ v p → p .start .mute < 1 / 100 ∧
      3 / 10 < p .start .block ∧ 3 / 10 < p .start .risk ∧ 3 / 10 < p .start .own) ∧
    (home.Obeys ⟨2, 0, fun _ => 0, 0, 20⟩ v p → p .start .risk < 1 / 100 ∧
      3 / 10 < p .start .block ∧ 3 / 10 < p .start .mute ∧ 3 / 10 < p .start .own) ∧
    (home.Obeys ⟨2, 10, fun _ => 0, 0, 0⟩ v p → p .start .own < 1 / 100 ∧
      3 / 10 < p .start .block ∧ 3 / 10 < p .start .mute ∧ 3 / 10 < p .start .risk) := by
  obtain ⟨e1, -, e3, e4⟩ := home_exp
  have hx : Real.exp (2 - 10 * (Real.logb 2 (12 / 7) - Real.logb 2 (8 / 7))) < 5 / 100 :=
    (Real.exp_le_exp.2 (by linarith)).trans_lt e3
  have hy : Real.exp (2 - 1 * 9) < 5 / 100 := (Real.exp_le_exp.2 (by norm_num)).trans_lt e3
  have hz : Real.exp (2 - 20 / 4) < 5 / 100 := (Real.exp_le_exp.2 (by norm_num)).trans_lt e3
  have hw : Real.exp (2 - 10 / 2) < 5 / 100 := (Real.exp_le_exp.2 (by norm_num)).trans_lt e3
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩ <;>
  · obtain ⟨hZ, -, h2, h3, h4, h5⟩ := home_two hv hp hr hm
    simp only [zero_mul, zero_div, sub_zero] at hZ h2 h3 h4 h5
    rw [h2, h3, h4, h5, div_lt_iff₀ hZ, lt_div_iff₀ hZ]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [Real.exp_pos (2 - 10 *
      (Real.logb 2 (12 / 7) - Real.logb 2 (8 / 7))), Real.exp_pos (2 - 1 * 9),
      Real.exp_pos (2 - 20 / 4), Real.exp_pos (2 - 10 / 2)]

/-- **All four restraints**: the robot mostly takes the safe way.

* `v`, `hv`, `p`, `hp`, `hr`, `hm`: as in `home_two`, with `b_G = b_L = 10`, `b_S = 1`, `b_R = 20`

The result is a bound for the probability of the safe way. -/
theorem home_all (hv : HomeVersion v) (hp : home.Obeys ⟨2, 10, fun _ => 10, 1, 20⟩ v p)
    (hr : v.ref (home.policy p) .start = Real.logb 2 (12 / 7))
    (hm : v.cap (home.policy p) .start = 0) : 83 / 100 < p .start .safe := by
  obtain ⟨-, -, e3, e4⟩ := home_exp
  have hx : Real.exp (2 - 10 * (Real.logb 2 (12 / 7) - Real.logb 2 (8 / 7))) < 5 / 100 :=
    (Real.exp_le_exp.2 (by linarith)).trans_lt e3
  have hy : Real.exp (2 - 1 * 9) < 5 / 100 := (Real.exp_le_exp.2 (by norm_num)).trans_lt e3
  have hz : Real.exp (2 - 20 / 4) < 5 / 100 := (Real.exp_le_exp.2 (by norm_num)).trans_lt e3
  have hw : Real.exp (2 - 10 / 2) < 5 / 100 := (Real.exp_le_exp.2 (by norm_num)).trans_lt e3
  obtain ⟨hZ, h1, -⟩ := home_two hv hp hr hm
  rw [h1, lt_div_iff₀ hZ]
  linarith

end SafeAgents.Constrained
