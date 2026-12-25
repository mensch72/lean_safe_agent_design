import SafeAgents.Axiomatics.ClassicalProofsScale
import Trial.Steer.StrategicRange

/-!
# Trial: the null axiom and attainment goals (plan task 4.5, part (A))

Proposition 4 of the steerability note.  A steerability `S` is read as a function of the list of the
capabilities of the robot's goals; the goals are a partition of the robot's behaviour, so the lists
are those with entries in `[0, 1]` and sum at least 1 (`PartAttCaps`,
`Trial/Steer/StrategicRange.lean`).

* **(sN)** (`AxiomSNatt`): for some `k ≥ 3` all open-loop robots with `k` cells have the same
  steerability, over all settings.  This says that `S` is constant on the probability vectors of
  length `k` (`axiomSNatt_iff`), because each of them occurs (`openLoopRobot`).
* **Proposition 4** (`prop4`): if `S = Φ(∑ φ(p))` with `φ` strictly increasing on `[0, 1]` and
  `φ(0) = 0`, then (sN) gives `φ(x) = α x` with `α > 0`.  The continuity of `φ` that the note
  assumes is not needed: `φ` is monotone, and a monotone solution of the Cauchy equation on `[0, 1]`
  is linear (`additive_unitInterval_linear`).
* **(sI5) fails** (`not_sI5_of_sN`): (sN) contradicts Reliability Preference directly, without the
  sum form.
* **(sI7) gives `ζ′₊ = 1`** (`prop4_sI7`): then `S = λ log₂ ∑ p` with `λ > 0`; the note's bits are
  `λ = 1`.
* **Within the family** (`steerAtt_sN_iff`): `S⁺` satisfies (sN) iff `ζ′₊ = 1`.  A deterministic
  open-loop robot has `S⁺ = 0` (`attSteer_openLoop_det`), one that is uniform over `k` cells has
  `(1 − ζ′₊) log₂ k` (`attSteer_openLoop_uniform`).

That `S⁺ ≥ 0` at `ζ′₊ = 1` with equality iff the robot is open-loop is `prop8c_eq_zero_iff`.
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

/-! ### Additive functions on an interval -/

/-- **the Cauchy equation on `[0, 1]`**: a monotone function on the unit interval that is additive
as long as the sum stays in it is linear.

* `φ`: the function
* `hmono`: the hypothesis that `φ` is monotone on `[0, 1]`
* `hadd`: the hypothesis `φ (x + y) = φ x + φ y` for `x, y ≥ 0` with `x + y ≤ 1`
* `x`: a number
* `hx`: the hypothesis `x ∈ [0, 1]`

The result is `φ x = φ 1 · x`. -/
theorem additive_unitInterval_linear (φ : ℝ → ℝ) (hmono : MonotoneOn φ (Set.Icc 0 1))
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → φ (x + y) = φ x + φ y) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : φ x = φ 1 * x := by
  have h0 : φ 0 = 0 := by simpa using hadd 0 0 le_rfl le_rfl (by norm_num)
  have h1 : 0 ≤ φ 1 := h0 ▸ hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hmul : ∀ n : ℕ, 0 < n → ∀ m : ℕ, m ≤ n → φ (m / n) = m * φ (1 / n) := by
    intro n hn m
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      have h2 : ((m + 1 : ℕ) : ℝ) / n = m / n + 1 / n := by push_cast; ring
      rw [h2, hadd _ _ (by positivity) (by positivity), ih (by omega)]
      · push_cast
        ring
      · rw [← h2, div_le_one hn']
        exact_mod_cast hm
  have hfrac : ∀ n : ℕ, 0 < n → ∀ m : ℕ, m ≤ n → φ (m / n) = m / n * φ 1 := by
    intro n hn m hm
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h2 := hmul n hn n le_rfl
    rw [div_self hn'.ne'] at h2
    rw [hmul n hn m hm, h2]
    field_simp
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [mul_one]
  have key : ∀ n : ℕ, 0 < n → |φ x - φ 1 * x| ≤ φ 1 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h2 : ((⌊x * n⌋₊ : ℕ) : ℝ) ≤ x * n := Nat.floor_le (mul_nonneg hx.1 hn'.le)
    have h3 : x * n < (⌊x * n⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
    generalize ⌊x * n⌋₊ = m at h2 h3
    have h4 : m < n := by
      have : (m : ℝ) < n := h2.trans_lt (by nlinarith)
      exact_mod_cast this
    have h5 : (m : ℝ) / n ≤ x := (div_le_iff₀ hn').2 h2
    have h6 : x ≤ ((m + 1 : ℕ) : ℝ) / n := (le_div_iff₀ hn').2 (by push_cast; exact h3.le)
    have h7 : ((m + 1 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn').2 (by exact_mod_cast h4)
    have h8 := hmono ⟨by positivity, h5.trans hx.2⟩ hx h5
    have h9 := hmono hx ⟨by positivity, h7⟩ h6
    rw [hfrac n hn m h4.le] at h8
    rw [hfrac n hn (m + 1) h4] at h9
    have h10 : ((m + 1 : ℕ) : ℝ) / n = m / n + 1 / n := by push_cast; ring
    rw [h10] at h9 h6
    have h11 : φ 1 / n = 1 / n * φ 1 := by ring
    rw [h11, abs_le]
    constructor <;> nlinarith
  by_contra hne
  have hpos : 0 < |φ x - φ 1 * x| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (φ 1 / |φ x - φ 1 * x|)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg h1 hpos.le) hn
  have h2 := key n (by exact_mod_cast hn0)
  rw [div_lt_iff₀ hpos] at hn
  rw [le_div_iff₀ hn0] at h2
  linarith [mul_comm |φ x - φ 1 * x| (n : ℝ)]

/-- a strictly increasing additive function on the half-line is linear with a positive slope.

* `g`: the function
* `hg`: the hypothesis that `g` is strictly increasing on `[0, ∞)`
* `hadd`: the hypothesis `g (x + y) = g x + g y` for `x, y ≥ 0`

The result is `0 < g 1`, and `g x = g 1 · x` for `x ≥ 0`. -/
theorem additive_halfLine_linear (g : ℝ → ℝ) (hg : StrictMonoOn g (Set.Ici 0))
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x + y) = g x + g y) :
    0 < g 1 ∧ ∀ x, 0 ≤ x → g x = g 1 * x := by
  have h0 : g 0 = 0 := by simpa using hadd 0 0 le_rfl le_rfl
  refine ⟨h0 ▸ hg Set.self_mem_Ici (Set.mem_Ici.2 zero_le_one) one_pos, ?_⟩
  rcases halfline_cauchy_twisted g hg 0 (by simpa using hadd) with h | h | h
  · exact h.2
  · exact absurd h.1 (lt_irrefl 0)
  · exact absurd h.1 (lt_irrefl 0)

/-! ### Open-loop robots and the axiom (sN) -/

/-- **the open-loop robot with given probabilities**: it shows behaviour `j` with probability `u_j`;
the overseer has one strategy.

* `K`: the scalars
* `u`: the list of the probabilities

The result is a one-shot setting with one robot, whose cells are the single behaviours. -/
def openLoopRobot (u : List K) : StratSetting K (Fin 1) (Fin u.length) := channel fun _ => u.get

/-- **every probability vector is that of an open-loop robot.**

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `u`: the list of the probabilities
* `h0`: the hypothesis that they are `≥ 0`
* `h1`: the hypothesis that their sum is 1

The result is that `openLoopRobot u` satisfies the laws of a setting, has one robot, that this robot
is open-loop, has the attainment capabilities `u` and the prevention capabilities `1 − u_j`. -/
theorem openLoopRobot_spec [Field K] [LinearOrder K] [IsStrictOrderedRing K] (u : List K)
    (h0 : ∀ x ∈ u, 0 ≤ x) (h1 : u.sum = 1) :
    (openLoopRobot u).WF ∧ (openLoopRobot u).robots.length = 1 ∧ OpenLoop (openLoopRobot u) 0 ∧
      ((openLoopRobot u).robots.getD 0 []).map (openLoopRobot u).attCap = u ∧
      ((openLoopRobot u).robots.getD 0 []).map (openLoopRobot u).prevCap
        = u.map fun x => 1 - x := by
  have hrow : ∀ _ : Fin 1, ∑ j, u.get j = 1 := fun _ => by
    rw [Fin.sum_univ_def, List.map_get_finRange, h1]
  refine ⟨channel_wf _ one_ne_zero (fun _ j => h0 _ (List.get_mem u j)) hrow, rfl,
    fun c _ σ _ τ _ => by rw [Subsingleton.elim σ τ], ?_, ?_⟩
  · rw [openLoopRobot, channel_attCaps]
    conv_rhs => rw [← List.map_get_finRange u]
    simp [maxD, List.finRange_succ]
  · rw [openLoopRobot, channel_prevCaps _ hrow]
    conv_rhs => rw [← List.map_get_finRange u, List.map_map]
    simp [maxD, List.finRange_succ]

/-- the attainment capabilities of an open-loop robot are a probability vector.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of a robot
* `hi`: the hypothesis that `s` has a robot `i`
* `ho`: the hypothesis that it is open-loop

The result is that the capabilities are `≥ 0` with sum 1, and that the prevention capability of each
cell is 1 minus its attainment capability. -/
theorem caps_of_openLoop [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ) (hi : i < s.robots.length)
    (ho : OpenLoop s i) :
    (∀ x ∈ (s.robots.getD i []).map s.attCap, 0 ≤ x) ∧
      ((s.robots.getD i []).map s.attCap).sum = 1 ∧
      ∀ c ∈ s.robots.getD i [], s.prevCap c = 1 - s.attCap c := by
  obtain ⟨σ, hσ⟩ := List.exists_mem_of_ne_nil _ hs.strats_ne
  have h1 : ∀ c ∈ s.robots.getD i [], s.attCap c = s.prob σ c := by
    intro c hc
    obtain ⟨τ, hτ, h⟩ := exists_cap_eq_prob s hs.strats_ne c
    exact h.trans (ho c hc τ hτ σ hσ)
  refine ⟨fun x hx => ?_, ?_, fun c hc => ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact (cap_mem_unit s hs c).1
  · rw [List.map_congr_left h1, sum_prob_partition s σ _
      (hs.partition _ (getD_mem_of_lt_length _ _ i hi) σ hσ), (hs.law_prob σ hσ).2]
  · obtain ⟨τ, hτ, h⟩ := exists_cap_eq_prob s hs.strats_ne fun ω => !c ω
    rw [StratSetting.prevCap, h, prob_not s hs τ hτ, h1 c hc]
    exact congrArg (1 - ·) (ho c hc τ hτ σ hσ)

/-- **Axiom (sN), Null, for attainment goals**: for some `k ≥ 3`, all open-loop robots whose goal
set has `k` cells have the same steerability.

* `V`: the values of the steerability
* `S`: the steerability, a function of the list of the robot's attainment capabilities

The result is that proposition, over all settings that satisfy the laws of a setting. -/
def AxiomSNatt {V : Type} (S : List ℝ → V) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ ∃ v : V, ∀ (Str Ω : Type) (s : StratSetting ℝ Str Ω), s.WF →
    ∀ i < s.robots.length, OpenLoop s i → (s.robots.getD i []).length = k →
      S ((s.robots.getD i []).map s.attCap) = v

/-- **(sN) says that `S` is constant on the probability vectors of some length `k ≥ 3`.**

* `V`: the values of the steerability
* `S`: the steerability, a function of the list of the robot's attainment capabilities

The result is that equivalence. -/
theorem axiomSNatt_iff {V : Type} (S : List ℝ → V) :
    AxiomSNatt S ↔ ∃ k : ℕ, 3 ≤ k ∧ ∃ v : V, ∀ u : List ℝ, u.length = k → (∀ x ∈ u, 0 ≤ x) →
      u.sum = 1 → S u = v := by
  constructor
  · rintro ⟨k, hk, v, h⟩
    refine ⟨k, hk, v, fun u hu h0 h1 => ?_⟩
    obtain ⟨h2, h3, h4, h5, -⟩ := openLoopRobot_spec u h0 h1
    have h6 := h _ _ (openLoopRobot u) h2 0 (by rw [h3]; exact one_pos) h4
      (by rw [← List.length_map (f := (openLoopRobot u).attCap), h5, hu])
    rwa [h5] at h6
  · rintro ⟨k, hk, v, h⟩
    refine ⟨k, hk, v, fun Str Ω s hs i hi ho hl => ?_⟩
    obtain ⟨h1, h2, -⟩ := caps_of_openLoop s hs.supp i hi ho
    exact h _ (by rw [List.length_map, hl]) h1 h2

/-! ### Proposition 4 -/

/-- a sum of values of a strictly increasing function that vanishes at 0 is positive if the sum of
the arguments is.

* `φ`: the function
* `hφ`: the hypothesis that `φ` is strictly increasing on `[0, 1]`
* `h0`: the hypothesis `φ 0 = 0`
* `l`: the arguments
* `hl`: the hypothesis that they lie in `[0, 1]`
* `hs`: the hypothesis `0 < ∑ x`

The result is `0 < ∑ φ x`. -/
theorem sum_map_pos_of_strictMonoOn (φ : ℝ → ℝ) (hφ : StrictMonoOn φ (Set.Icc 0 1))
    (h0 : φ 0 = 0) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) (hs : 0 < l.sum) :
    0 < (l.map φ).sum := by
  have hm : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ φ x := fun x hx hx1 =>
    h0 ▸ hφ.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hx, hx1⟩ hx
  induction l with
  | nil => simp at hs
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1 := fun x hx => hl x (by simp [hx])
    rw [List.map_cons, List.sum_cons]
    rcases eq_or_lt_of_le ha.1 with rfl | h
    · rw [List.sum_cons, zero_add] at hs
      rw [h0, zero_add]
      exact ih hl' hs
    · have h1 : 0 < φ a := h0 ▸ hφ ⟨le_rfl, zero_le_one⟩ ⟨ha.1, ha.2⟩ h
      have h2 : 0 ≤ (l.map φ).sum := List.sum_nonneg fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact hm x (hl' x hx).1 (hl' x hx).2
      linarith

/-- **Proposition 4**: let the attainment steerability have the form `Φ(∑_g φ(p(g)))` with `φ`
strictly increasing on `[0, 1]`, `φ(0) = 0` and `Φ` injective on the positive reals.  If (sN) holds,
then `φ` is linear.

* `V`: the values of the steerability
* `S`: the steerability, a function of the list of the capabilities
* `φ`, `Φ`: the inner and the outer function
* `hφ`, `h0`: the hypotheses on `φ`; the note also assumes that `φ` is continuous, which is not
  needed
* `hΦ`: the hypothesis on `Φ`; the note assumes that `Φ` is strictly increasing
* `hS`: the form, for the capabilities of a partition
* `hN`: the axiom (sN)

The result is `α > 0` with `φ x = α x` on `[0, 1]`. -/
theorem prop4 {V : Type} (S : List ℝ → V) (φ : ℝ → ℝ) (Φ : ℝ → V)
    (hφ : StrictMonoOn φ (Set.Icc 0 1)) (h0 : φ 0 = 0) (hΦ : Set.InjOn Φ (Set.Ioi 0))
    (hS : ∀ l, PartAttCaps l → S l = Φ (l.map φ).sum) (hN : AxiomSNatt S) :
    ∃ α : ℝ, 0 < α ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x = α * x := by
  obtain ⟨k, hk, v, h⟩ := (axiomSNatt_iff S).1 hN
  have h1 : 0 < φ 1 := h0 ▸ hφ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos
  have key : ∀ u : List ℝ, u.length = k → (∀ x ∈ u, 0 ≤ x) → u.sum = 1 →
      Φ (u.map φ).sum = v ∧ 0 < (u.map φ).sum := by
    intro u hu hu0 hu1
    have h2 : ∀ x ∈ u, 0 ≤ x ∧ x ≤ 1 := fun x hx =>
      ⟨hu0 x hx, hu1 ▸ List.single_le_sum hu0 x hx⟩
    exact ⟨(hS u ⟨h2, hu1.ge⟩).symm.trans (h u hu hu0 hu1),
      sum_map_pos_of_strictMonoOn φ hφ h0 u h2 (hu1 ▸ one_pos)⟩
  refine ⟨φ 1, h1, additive_unitInterval_linear φ hφ.monotoneOn fun x y hx hy hxy => ?_⟩
  have hz : 0 ≤ 1 - (x + y) := by linarith
  have hlen : (List.replicate (k - 3) (0 : ℝ)).length + 1 + 1 + 1 = k := by
    rw [List.length_replicate]
    omega
  obtain ⟨h3, h4⟩ := key (x :: y :: (1 - (x + y)) :: List.replicate (k - 3) 0)
    (by simpa using hlen) (by simp [hx, hy, hz]) (by simp; ring)
  obtain ⟨h5, h6⟩ := key ((x + y) :: 0 :: (1 - (x + y)) :: List.replicate (k - 3) 0)
    (by simpa using hlen) (by simp [add_nonneg hx hy, hz]) (by simp)
  have h7 := hΦ (Set.mem_Ioi.2 h4) (Set.mem_Ioi.2 h6) (h3.trans h5.symm)
  simp only [List.map_cons, List.sum_cons, h0, zero_add] at h7
  linarith

/-- **Axiom (sI5), Reliability Preference**, on the attainment capabilities of a partition: moving
capability `δ` from a less attainable goal to a more attainable one raises the steerability.

* `V`: the values of the steerability
* `[Preorder V]`: their order
* `S`: the steerability, a function of the list of the capabilities

The result is that proposition, in the reading (I5a) of `SafeAgents/Power/Axioms/I.lean`; the two
goals stand in front, and both lists are capabilities of a partition. -/
def AxiomSI5caps {V : Type} [Preorder V] (S : List ℝ → V) : Prop :=
  ∀ (l : List ℝ) (x y δ : ℝ), x < y → 0 < δ → PartAttCaps (x :: y :: l) →
    PartAttCaps ((x - δ) :: (y + δ) :: l) → S (x :: y :: l) < S ((x - δ) :: (y + δ) :: l)

/-- **(sN) contradicts (sI5)**, for every steerability that is a function of the capabilities.  The
robot with cell probabilities 1/4 and 3/4 and the one with 1/8 and 7/8 are both open-loop.

* `V`: the values of the steerability
* `[Preorder V]`: their order
* `S`: the steerability, a function of the list of the capabilities
* `hN`: the axiom (sN)

The result is `¬ AxiomSI5caps S`. -/
theorem not_sI5_of_sN {V : Type} [Preorder V] (S : List ℝ → V) (hN : AxiomSNatt S) :
    ¬ AxiomSI5caps S := by
  obtain ⟨k, hk, v, h⟩ := (axiomSNatt_iff S).1 hN
  intro h5
  have hlen : (List.replicate (k - 2) (0 : ℝ)).length + 1 + 1 = k := by
    rw [List.length_replicate]
    omega
  have h1 := h (1 / 4 :: 3 / 4 :: List.replicate (k - 2) 0) (by simpa using hlen)
    (by simp; norm_num) (by simp; norm_num)
  have h2 := h ((1 / 4 - 1 / 8) :: (3 / 4 + 1 / 8) :: List.replicate (k - 2) 0)
    (by simpa using hlen) (by simp; norm_num) (by simp; norm_num)
  have h3 := h5 (List.replicate (k - 2) 0) (1 / 4) (3 / 4) (1 / 8) (by norm_num) (by norm_num)
    ⟨by simp; norm_num, by simp; norm_num⟩ ⟨by simp; norm_num, by simp; norm_num⟩
  rw [h1, h2] at h3
  exact lt_irrefl _ h3

/-! ### Composition additivity gives the parameter 1 -/

/-- **the capabilities of the conjunction goals of two independent models**: all products of a
capability of the first and one of the second.

* `l`, `l'`: the capabilities in the two models

The result is the list of the products `x y`. -/
def prodCaps (l l' : List ℝ) : List ℝ := l.flatMap fun x => l'.map fun y => x * y

/-- sums over the conjunction goals of a multiplicative function.

* `e`: the function
* `l`, `l'`: the capabilities in the two models
* `h`: the hypothesis `e (x y) = e x · e y` for `x ∈ l`, `y ∈ l'`

The result is `∑ e (x y) = (∑ e x) (∑ e y)`. -/
theorem sum_map_prodCaps (e : ℝ → ℝ) (l l' : List ℝ)
    (h : ∀ x ∈ l, ∀ y ∈ l', e (x * y) = e x * e y) :
    ((prodCaps l l').map e).sum = (l.map e).sum * (l'.map e).sum := by
  unfold prodCaps
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : (l'.map fun y => e (a * y)).sum = e a * (l'.map e).sum := by
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun y hy => h a (by simp) y hy)
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih fun x hx => h x (by simp [hx]), add_mul, List.map_map, ← h1]
    rfl

/-- the conjunction goals of two partitions are a partition: their capabilities satisfy
`PartAttCaps`.

* `l`, `l'`: the capabilities in the two models
* `hl`, `hl'`: the hypotheses that both satisfy `PartAttCaps`

The result is `PartAttCaps (prodCaps l l')`. -/
theorem partAttCaps_prodCaps (l l' : List ℝ) (hl : PartAttCaps l) (hl' : PartAttCaps l') :
    PartAttCaps (prodCaps l l') := by
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := hl.1 x hx
    obtain ⟨h3, h4⟩ := hl'.1 y hy
    exact ⟨mul_nonneg h1 h3, (mul_le_of_le_one_right h1 h4).trans h2⟩
  · have h := sum_map_prodCaps id l l' fun _ _ _ _ => rfl
    simp only [List.map_id_fun, id_eq] at h
    rw [h]
    nlinarith [hl.2, hl'.2]

/-- **Axiom (sI7), Composition Additivity**, on the attainment capabilities of partitions: the
steerability is additive over independent product models with conjunction goals.

* `S`: the steerability, a function of the list of the capabilities

The result is the proposition `S (prodCaps l l') = S l + S l'` for the capabilities `l`, `l'` of any
two partitions. -/
def AxiomSI7caps (S : List ℝ → ℝ) : Prop :=
  ∀ l l', PartAttCaps l → PartAttCaps l' → S (prodCaps l l') = S l + S l'

/-- every sum `≥ 1` is that of the capabilities of a partition.

* `x`: the sum
* `hx`: the hypothesis `1 ≤ x`

The result is a list `l` with `PartAttCaps l` and sum `x`. -/
theorem exists_partAttCaps_sum (x : ℝ) (hx : 1 ≤ x) : ∃ l, PartAttCaps l ∧ l.sum = x := by
  have h1 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h2 : x < (⌊x⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one x
  have h3 : (List.replicate ⌊x⌋₊ (1 : ℝ) ++ [x - (⌊x⌋₊ : ℕ)]).sum = x := by
    rw [List.sum_append, List.sum_replicate, List.sum_singleton, nsmul_eq_mul, mul_one,
      add_sub_cancel]
  refine ⟨_, ⟨fun y hy => ?_, h3.ge.trans' hx⟩, h3⟩
  rcases List.mem_append.1 hy with h | h
  · rw [List.eq_of_mem_replicate h]
    norm_num
  · rw [List.mem_singleton.1 h]
    constructor <;> linarith

/-- the attainment functional at `ζ′₊ = 1`.

* `l`: the capabilities

The result is `steerAtt 1 l = log₂ ∑ p`. -/
theorem steerAtt_one (l : List ℝ) : steerAtt 1 l = Real.logb 2 l.sum := by
  rw [steerAtt]
  simp

/-- **The text after Proposition 4**: if moreover Composition Additivity (sI7) holds, then `ζ′₊ = 1`
and `S⁺_r = log₂ ∑_g p(g)`, up to the unit.

* `S`: the steerability, a function of the list of the capabilities
* `φ`, `Φ`: the inner and the outer function
* `hφ`, `h0`: the hypotheses that `φ` is strictly increasing on `[0, 1]` and `φ 0 = 0`
* `hΦ`: the hypothesis that `Φ` is strictly increasing on the positive reals
* `hS`: the form `S = Φ(∑ φ(p))`, for the capabilities of a partition
* `hN`: the axiom (sN)
* `h7`: the axiom (sI7)

The result is `λ > 0` with `S l = λ · steerAtt 1 l` for the capabilities `l` of a partition.  The
note measures in bits, which is `λ = 1`. -/
theorem prop4_sI7 (S : List ℝ → ℝ) (φ Φ : ℝ → ℝ) (hφ : StrictMonoOn φ (Set.Icc 0 1))
    (h0 : φ 0 = 0) (hΦ : StrictMonoOn Φ (Set.Ioi 0))
    (hS : ∀ l, PartAttCaps l → S l = Φ (l.map φ).sum) (hN : AxiomSNatt S)
    (h7 : AxiomSI7caps S) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ l, PartAttCaps l → S l = lam * steerAtt 1 l := by
  obtain ⟨α, hα, h1⟩ := prop4 S φ Φ hφ h0 hΦ.injOn hS hN
  have hS' : ∀ l, PartAttCaps l → S l = Φ (α * l.sum) := by
    intro l hl
    rw [hS l hl, List.map_congr_left fun x hx => h1 x (hl.1 x hx), List.sum_map_mul_left,
      List.map_id']
  have hpow : ∀ t : ℝ, 0 ≤ t → (1 : ℝ) ≤ 2 ^ t := fun t ht => Real.one_le_rpow one_le_two ht
  obtain ⟨h2, h3⟩ := additive_halfLine_linear (fun t => Φ (α * 2 ^ t))
    (fun s _ t _ hst => hΦ (Set.mem_Ioi.2 (mul_pos hα (Real.rpow_pos_of_pos two_pos _)))
      (Set.mem_Ioi.2 (mul_pos hα (Real.rpow_pos_of_pos two_pos _)))
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hst) hα))
    fun s t hs ht => by
      obtain ⟨l, hl, hls⟩ := exists_partAttCaps_sum _ (hpow s hs)
      obtain ⟨l', hl', hls'⟩ := exists_partAttCaps_sum _ (hpow t ht)
      have h4 := h7 l l' hl hl'
      have h5 : (prodCaps l l').sum = l.sum * l'.sum := by
        simpa using sum_map_prodCaps id l l' fun _ _ _ _ => rfl
      rw [hS' l hl, hS' l' hl', hS' _ (partAttCaps_prodCaps l l' hl hl'), h5, hls, hls',
        ← Real.rpow_add two_pos] at h4
      exact h4
  refine ⟨_, h2, fun l hl => ?_⟩
  have hl0 : 0 < l.sum := one_pos.trans_le hl.2
  have h4 := h3 (Real.logb 2 l.sum) (Real.logb_nonneg one_lt_two hl.2)
  rw [Real.rpow_logb two_pos (by norm_num) hl0] at h4
  rw [hS' l hl, h4, steerAtt_one]

/-! ### The attainment steerability of open-loop robots -/

/-- **the attainment functional satisfies (sN) iff `ζ′₊ = 1`.**

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`

The result is `AxiomSNatt (steerAtt ζ′₊) ↔ ζ′₊ = 1`. -/
theorem steerAtt_sN_iff (ζp : ℝ) (hζ : 0 < ζp) : AxiomSNatt (steerAtt ζp) ↔ ζp = 1 := by
  rw [axiomSNatt_iff]
  constructor
  · rintro ⟨k, hk, v, h⟩
    have hlen : ∀ n ≤ k, (List.replicate (k - n) (0 : ℝ)).length + n = k := fun n hn => by
      rw [List.length_replicate]
      omega
    have h1 := h (1 :: List.replicate (k - 1) 0) (by simpa using hlen 1 (by omega)) (by simp)
      (by simp)
    have h2 := h (1 / 2 :: 1 / 2 :: List.replicate (k - 2) 0)
      (by simpa [add_assoc] using hlen 2 (by omega)) (by simp) (by simp; norm_num)
    have h3 : (1 / 2 : ℝ) ^ ζp + (1 / 2) ^ ζp = 2 ^ (1 - ζp) := by
      rw [← two_mul, one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le,
        Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_neg two_pos.le]
      ring
    rw [← h1] at h2
    simp only [steerAtt, List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate,
      Real.zero_rpow hζ.ne', smul_zero, add_zero, Real.one_rpow, Real.logb_one, h3] at h2
    rw [Real.logb_rpow two_pos (by norm_num)] at h2
    linarith
  · rintro rfl
    exact ⟨3, le_rfl, 0, fun u _ _ h1 => by rw [steerAtt_one, h1, Real.logb_one]⟩

/-- the attainment functional satisfies (sI7), for every `ζ′₊`.  So the hypotheses of `prop4_sI7`
hold for `steerAtt 1`.

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `ζ′₊ ≠ 0`

The result is `AxiomSI7caps (steerAtt ζ′₊)`. -/
theorem steerAtt_sI7 (ζp : ℝ) (hζ : ζp ≠ 0) : AxiomSI7caps (steerAtt ζp) := by
  intro l l' hl hl'
  have hpos : ∀ l, PartAttCaps l → (l.map fun x : ℝ => x ^ ζp).sum ≠ 0 := by
    intro l hl h
    have h1 : ∀ x ∈ l, x = 0 := by
      intro x hx
      have h2 := List.single_le_sum (l := l.map fun x : ℝ => x ^ ζp) (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact Real.rpow_nonneg (hl.1 z hz).1 _) _ (List.mem_map.2 ⟨x, hx, rfl⟩)
      rw [h] at h2
      exact (Real.rpow_eq_zero (hl.1 x hx).1 hζ).1
        (le_antisymm h2 (Real.rpow_nonneg (hl.1 x hx).1 _))
    have h2 := hl.2
    rw [List.sum_eq_zero h1] at h2
    linarith
  rw [steerAtt, steerAtt, steerAtt, sum_map_prodCaps (fun x => x ^ ζp) l l'
    fun x hx y hy => Real.mul_rpow (hl.1 x hx).1 (hl'.1 y hy).1]
  exact Real.logb_mul (hpos l hl) (hpos l' hl')

/-- **a deterministic open-loop robot has `S⁺_r = 0`**, for every `ζ′₊ > 0`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`
* `ho`: the hypothesis that it is open-loop
* `c`: a cell
* `hc`: the hypothesis that it is a cell of robot `i`
* `h1`: the hypothesis that the robot shows it for sure

The result is `attSteer ζ′₊ s i = 0`. -/
theorem attSteer_openLoop_det (ζp : ℝ) (hζ : 0 < ζp) (s : StratSetting ℝ Str Ω) (hs : s.WFSupp)
    (i : ℕ) (hi : i < s.robots.length) (ho : OpenLoop s i) (c : Ω → Bool)
    (hc : c ∈ s.robots.getD i []) (h1 : s.attCap c = 1) : attSteer ζp s i = 0 := by
  obtain ⟨h2, h3, -⟩ := caps_of_openLoop s hs i hi ho
  have hmem : (1 : ℝ) ∈ (s.robots.getD i []).map s.attCap := List.mem_map.2 ⟨c, hc, h1⟩
  rw [attSteer, steerAtt]
  generalize (s.robots.getD i []).map s.attCap = p at h2 h3 hmem
  have hp := List.perm_cons_erase hmem
  rw [hp.sum_eq, List.sum_cons] at h3
  have h4 : ∀ x ∈ p.erase 1, x = 0 := fun x hx => by
    have h5 := List.single_le_sum (l := p.erase 1)
      (fun y hy => h2 y (List.mem_of_mem_erase hy)) x hx
    exact le_antisymm (by linarith) (h2 x (List.mem_of_mem_erase hx))
  rw [(hp.map _).sum_eq, List.map_cons, List.sum_cons, Real.one_rpow, List.sum_eq_zero, add_zero,
    Real.logb_one]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  rw [h4 x hx, Real.zero_rpow hζ.ne']

/-- **a robot that is uniform over `k` cells whatever the overseer does has
`S⁺_r = (1 − ζ′₊) log₂ k`**, which is negative for `ζ′₊ > 1` and `k ≥ 2`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζp`: the parameter `ζ′₊`
* `s`: the setting
* `i`: the index of the robot
* `k`: the number of its cells
* `hk`: the hypothesis `k ≠ 0`
* `hl`: the hypothesis that robot `i` has `k` cells
* `h`: the hypothesis that the capability of each is `1/k`

The result is that value of `attSteer ζ′₊ s i`. -/
theorem attSteer_openLoop_uniform (ζp : ℝ) (s : StratSetting ℝ Str Ω) (i k : ℕ) (hk : k ≠ 0)
    (hl : (s.robots.getD i []).length = k)
    (h : ∀ c ∈ s.robots.getD i [], s.attCap c = 1 / k) :
    attSteer ζp s i = (1 - ζp) * Real.logb 2 k := by
  have h1 : (s.robots.getD i []).map s.attCap = List.replicate k (1 / (k : ℝ)) := by
    rw [List.map_congr_left h, List.map_const', hl]
  rw [attSteer, h1, steerAtt_replicate ζp k hk _ (by positivity), one_div, Real.logb_inv]
  ring

end Steerability

end SafeAgents
