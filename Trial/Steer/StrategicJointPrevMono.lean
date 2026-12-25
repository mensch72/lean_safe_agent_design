import Trial.Steer.StrategicJointPrev

/-!
# Trial: joint-cell prevention is never harder than a robot's own prevention (plan task 4.5)

Proposition 9(b) of the steerability note bounds `S_R` from below by
`−ζ′ log₂(1 + D_r ∏_{r' ≠ r} k_{r'})` and concludes `S_R ≥ max_r S_r` for `ζ′ → 0`
(`prop9b`, `prop9b_limit` in `Trial/Steer/StrategicJointPrev.lean`).  The factor `∏ k_{r'}` is not
needed: **in every setting and for every `ζ′ > 0`, `S_R ≥ S_r` for every robot `r`** (`prop9b_all`;
`prop9b_all_count` without logarithms).

* **The other robots' cells share out what cannot be prevented.**  With
  `m(c) = 1 − q(c) = min_σ P_σ(b ∈ c)`, the joint cells `c_r × c'` over a cell `c_r` satisfy
  `∑_{c'} m(c_r × c') ≤ m(c_r)` (`sum_one_sub_prevCap_le`).
* **The deficit is superadditive in `m`**: `∑_j ((1 − m_j)^(−1/ζ′) − 1) ≤ (1 − ∑_j m_j)^(−1/ζ′) − 1`
  (`sum_sub_one_le_of_sum_le`).
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the deficit is superadditive in `1 − x`**, for any function `e` that falls on the positive
scalars and is multiplicative on the non-negative ones.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `e`: the function; the note has `e(x) = 1 + d(x) = x^(−1/ζ′)`
* `h1`: the hypothesis `e 1 = 1`
* `hm`: the hypothesis `e (x y) = e x · e y` for `x, y ≥ 0`
* `ha`: the hypothesis `e y ≤ e x` for `0 < x ≤ y`
* `l`: the capabilities `x_j`
* `hl`: the hypothesis `x_j ≤ 1`
* `q`: a further capability
* `hq`: the hypothesis `0 < q`
* `h`: the hypothesis `∑_j (1 − x_j) ≤ 1 − q`

The result is `∑_j (e x_j − 1) ≤ e q − 1`. -/
theorem sum_sub_one_le_of_sum_le (e : K → K) (h1 : e 1 = 1)
    (hm : ∀ x y, 0 ≤ x → 0 ≤ y → e (x * y) = e x * e y)
    (ha : ∀ x y, 0 < x → x ≤ y → e y ≤ e x) (l : List K) (hl : ∀ x ∈ l, x ≤ 1) (q : K)
    (hq : 0 < q) (h : (l.map fun x => 1 - x).sum ≤ 1 - q) :
    (l.map fun x => e x - 1).sum ≤ e q - 1 := by
  induction l generalizing q with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at h ⊢
    exact sub_nonneg.2 (h1.ge.trans (ha q 1 hq (sub_nonneg.1 h)))
  | cons x l ih =>
    have hl' : ∀ y ∈ l, y ≤ 1 := fun y hy => hl y (by simp [hy])
    have hS : 0 ≤ (l.map fun x => 1 - x).sum := List.sum_nonneg fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact sub_nonneg.2 (hl' z hz)
    have hx1 : x ≤ 1 := hl x (by simp)
    rw [List.map_cons, List.sum_cons] at h ⊢
    have h2 := ih hl' (q + (1 - x)) (by linarith) (by linarith)
    have h3 : 0 < x := by linarith
    have h4 : 0 < q + (1 - x) := by linarith
    have h5 : q ≤ x * (q + (1 - x)) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hx1) (by linarith : (0 : K) ≤ 1 - (q + (1 - x)))]
    have h6 := ha _ _ hq h5
    rw [hm _ _ h3.le h4.le] at h6
    have h7 : 1 ≤ e x := h1.ge.trans (ha _ _ h3 hx1)
    have h8 : 1 ≤ e (q + (1 - x)) := h1.ge.trans (ha _ _ h4 (by linarith))
    nlinarith [mul_nonneg (sub_nonneg.2 h7) (sub_nonneg.2 h8)]

/-- **the other robots' cells share out what cannot be prevented**: with `m(c) = 1 − q(c)`, the
joint cells over a cell `c` satisfy `∑_{c'} m(c ∧ c') ≤ m(c)`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot that is left out
* `c`: an event, in the application a cell of robot `i`

The result is that inequality, with `c'` over the conjunctions of the other robots' cells. -/
theorem sum_one_sub_prevCap_le (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ)
    (c : Ω → Bool) :
    ((conjCells (s.robots.eraseIdx i)).map fun e => 1 - s.prevCap fun ω => c ω && e ω).sum
      ≤ 1 - s.prevCap c := by
  obtain ⟨σ, hσ, h⟩ := exists_cap_eq_prob s hs.strats_ne fun ω => !c ω
  have hm := (hs.law_prob σ hσ).2
  have key : ∀ g : Ω → Bool, 1 - (s.prob σ fun ω => !g ω) = s.prob σ g := fun g => by
    rw [StratSetting.prob, StratSetting.prob, mass_filter_not, hm, sub_sub_cancel]
  rw [StratSetting.prevCap, h, key, StratSetting.prob, ← sum_mass_filter_partition (s.law σ)
    (conjCells (s.robots.eraseIdx i)) (fun ω hω => countP_conjCells _ ω fun l hl =>
      hs.partition l (List.mem_of_mem_eraseIdx hl) σ hσ ω hω) c]
  refine List.sum_le_sum fun e _ => ?_
  refine le_trans (sub_le_sub_left (prob_le_cap s _ σ hσ) 1) (le_of_eq ?_)
  exact key fun ω => c ω && e ω

/-- **the deficit of the joint-cell goals is at most that of every robot**, for any function `e`
that falls on the positive scalars and is multiplicative on the non-negative ones.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `e`: the function; the note has `e(x) = 1 + d(x) = x^(−1/ζ′)`
* `h1`: the hypothesis `e 1 = 1`
* `hm`: the hypothesis `e (x y) = e x · e y` for `x, y ≥ 0`
* `ha`: the hypothesis `e y ≤ e x` for `0 < x ≤ y`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`
* `hq`: the hypothesis that the prevention capabilities of robot `i` are positive

The result is `∑_{c ∈ jointCells s} (e(q(c)) − 1) ≤ ∑_{c cell of i} (e(q(c)) − 1)`. -/
theorem sum_joint_deficit_le_robot (e : K → K) (h1 : e 1 = 1)
    (hm : ∀ x y, 0 ≤ x → 0 ≤ y → e (x * y) = e x * e y)
    (ha : ∀ x y, 0 < x → x ≤ y → e y ≤ e x) (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) (hq : ∀ c ∈ s.robots.getD i [], 0 < s.prevCap c) :
    ((jointCells s).map fun g => e (s.prevCap g) - 1).sum
      ≤ ((s.robots.getD i []).map fun c => e (s.prevCap c) - 1).sum := by
  rw [jointCells, sum_conjCells_robot _ i hi, sum_map_sum_comm]
  refine List.sum_le_sum fun c hc => ?_
  have h := sum_sub_one_le_of_sum_le e h1 hm ha
    ((conjCells (s.robots.eraseIdx i)).map fun e => s.prevCap fun ω => c ω && e ω)
    (fun x hx => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
      exact (cap_mem_unit s hs _).2) (s.prevCap c) (hq c hc)
    (by simpa only [List.map_map, Function.comp_def] using sum_one_sub_prevCap_le s hs i c)
  simpa only [List.map_map, Function.comp_def] using h

/-- **`S_R ≥ S_r` for every robot, without logarithms**, for `ζ′ = 1/κ`:
`2^(−κ S_R) ≤ 2^(−κ S_r)`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `κ`: the natural exponent `1/ζ′`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`
* `hq`: the hypothesis that the prevention capabilities of robot `i` are positive

The result is that inequality on `prevCount κ`. -/
theorem prop9b_all_count (κ : ℕ) (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) (hq : ∀ c ∈ s.robots.getD i [], 0 < s.prevCap c) :
    prevCount κ ((jointCells s).map s.prevCap)
      ≤ prevCount κ ((s.robots.getD i []).map s.prevCap) := by
  have h := sum_joint_deficit_le_robot (fun x : K => x⁻¹ ^ κ) (by simp)
    (fun x y _ _ => by rw [mul_inv, mul_pow])
    (fun x y hx hxy => pow_le_pow_left₀ (inv_nonneg.2 (hx.le.trans hxy)) (inv_anti₀ hx hxy) κ)
    s hs i hi hq
  simpa only [prevCount, deficit, List.map_map, Function.comp_def] using add_le_add_right h 1

end Field

/-- **`S_R ≥ S_r` for every robot `r` and every `ζ′ > 0`, in every setting**, hence
`S_R ≥ max_r S_r`.  The note claims this for `ζ′ → 0`, and for `ζ′ > 0` a weaker bound
(`prop9b`).

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot `r`
* `hi`: the hypothesis that `s` has a robot `i`
* `hq`: the hypothesis that the prevention capabilities of robot `i` are positive (otherwise
  `S_r = −∞` in the note)

The result is `steerR ζ′ s i ≤ jointSteer ζ′ s`. -/
theorem prop9b_all (ζ' : ℝ) (hζ : 0 < ζ') (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) (hq : ∀ c ∈ s.robots.getD i [], 0 < s.prevCap c) :
    steerR ζ' s i ≤ jointSteer ζ' s := by
  have ha : -1 / ζ' ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hζ.le
  have h := sum_joint_deficit_le_robot (fun x : ℝ => x ^ (-1 / ζ')) (Real.one_rpow _)
    (fun x y hx hy => Real.mul_rpow hx hy)
    (fun x y hx hxy => Real.rpow_le_rpow_of_nonpos hx hxy ha) s hs i hi hq
  have h0 : 0 ≤ ((jointCells s).map fun g => s.prevCap g ^ (-1 / ζ') - 1).sum := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hg
    obtain ⟨c, hc, hci⟩ := exists_mem_of_mem_sections _ cs hcs i hi
    exact (deficit_summand ζ' hζ).2 _ ((hq c hci).trans_le (prop9b_cap s hs cs c hc))
      (cap_mem_unit s hs _).2
  have h2 := mul_le_mul_of_nonpos_left
    (Real.logb_le_logb_of_le one_lt_two (by linarith) (add_le_add_right h 1)) (neg_nonpos.2 hζ.le)
  simpa only [jointSteer, steerR, steer, List.map_map, Function.comp_def] using h2

end Steerability

end SafeAgents
