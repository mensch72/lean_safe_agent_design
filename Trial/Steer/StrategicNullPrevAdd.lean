import Trial.Steer.StrategicNullPrev

/-!
# Trial: the null axiom with single-goal additivity, prevention goals (plan task 4.5, part (A))

The last claim of Proposition 5 of the steerability note: with Single-Goal Composition Additivity
(sI7′), the steerability is `log₂(1 − μ_r)`.  Its values lie in `[−∞, ∞)`, here `WithBot ℝ`.

* **The claim** (`prop5_sI7prime`, on settings `prop5_sI7prime_setting`): under the form
  `Φ(∑ φ(q))`, (sN) and (sI7′), `S = λ log₂(1 − μ_r)` with `λ > 0` if `μ_r < 1`, and `S = −∞` if
  `μ_r = 1`, that is for open-loop robots.  The note's bits are `λ = 1`.
* **The hypotheses can be satisfied** (`logOneSub_spec`): this function of `μ_r` has the form and
  satisfies both axioms.  It is the functional of the standard steerability at `ζ′ = −1`
  (`steer_neg_one`), the case `e = 1` of the note's Proposition 1(b).
* **The value −∞ is needed** (`prop5_no_real`): no real-valued steerability satisfies the
  hypotheses.
* **The restriction to partitions is needed** (`prop5_no_extension`): if the form is to hold for all
  finite sets of prevention goals, with `Φ` strictly increasing on all sums, then the hypotheses
  contradict each other.  For a goal set that is not a partition `∑ (1 − q)` can exceed 1.
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {Str Ω : Type}

/-- **Axiom (sI7′), Single-Goal Composition Additivity**, on prevention capabilities: for a single
goal the steerability is additive over independent product models with the conjunction goal, whose
capability is the product.

* `S`: the steerability, a function of the list of the capabilities, with values in `[−∞, ∞)`

The result is the proposition `S (x y) = S (x) + S (y)` for capabilities `x, y ∈ (0, 1]` of single
goals. -/
def AxiomSI7primeCaps (S : List ℝ → WithBot ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → x ≤ 1 → 0 < y → y ≤ 1 → S [x * y] = S [x] + S [y]

/-- **`λ log₂(1 − m)`, with the value −∞ for `m ≥ 1`**: the prevention steerability that (sN) and
(sI7′) leave, as a function of `m = μ_r`.

* `lam`: the unit `λ`; bits are `λ = 1`
* `m`: the probability mass that the overseer cannot move

The result is an element of `[−∞, ∞)`. -/
noncomputable def logOneSub (lam m : ℝ) : WithBot ℝ :=
  if m < 1 then ((lam * Real.logb 2 (1 - m) : ℝ) : WithBot ℝ) else ⊥

/-- if every cell can be prevented with certainty, `μ_r = 0` and the value is 0.

* `lam`: the unit `λ`

The result is `logOneSub λ 0 = 0`. -/
theorem logOneSub_zero (lam : ℝ) : logOneSub lam 0 = 0 := by
  simp [logOneSub]

/-- the list of a single capability satisfies `PartPrevCaps`: the goal and its complement are a
partition, up to goals of capability 1.

* `x`: the capability
* `h0`, `h1`: the hypotheses `0 ≤ x` and `x ≤ 1`

The result is `PartPrevCaps [x]`. -/
theorem partPrevCaps_singleton (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : PartPrevCaps [x] :=
  ⟨by simp [h0, h1], by simp [h0]⟩

/-- **Proposition 5, last claim**: under the form `Φ(∑_c φ(q(c)))`, (sN) and (sI7′), the prevention
steerability is `λ log₂(1 − μ_r)`, and −∞ if `μ_r = 1`.

* `S`: the steerability, a function of the list of the capabilities, with values in `[−∞, ∞)`
* `φ`, `Φ`: the inner and the outer function
* `hφ`, `h1`: the hypotheses that `φ` is strictly increasing on `[0, 1]` and `φ 1 = 0`
* `hΦ`: the hypothesis that `Φ` is strictly increasing on the sums that occur
* `hS`: the form, for the capabilities of a partition
* `hN`: the axiom (sN)
* `h7`: the axiom (sI7′)

The result is `λ > 0` with `S l = logOneSub λ (∑ (1 − q))` for the capabilities `l` of a
partition. -/
theorem prop5_sI7prime (S : List ℝ → WithBot ℝ) (φ : ℝ → ℝ) (Φ : ℝ → WithBot ℝ)
    (hφ : StrictMonoOn φ (Set.Icc 0 1)) (h1 : φ 1 = 0) (hΦ : StrictMonoOn Φ (prevSums φ))
    (hS : ∀ l, PartPrevCaps l → S l = Φ (l.map φ).sum) (hN : AxiomSNprev S)
    (h7 : AxiomSI7primeCaps S) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ l, PartPrevCaps l →
      S l = logOneSub lam (l.map fun x => 1 - x).sum := by
  obtain ⟨α, hα, hφ', hS'⟩ := prop5 S φ Φ hφ h1 hΦ.injOn hS hN
  have hmem : ∀ x, 0 ≤ x → x ≤ 1 → -α * (1 - x) ∈ prevSums φ := fun x hx hx1 =>
    ⟨[x], partPrevCaps_singleton x hx hx1, by simp [hφ' x ⟨hx, hx1⟩]⟩
  have hG : ∀ x, 0 ≤ x → x ≤ 1 → S [x] = Φ (-α * (1 - x)) := fun x hx hx1 => by
    rw [hS' _ (partPrevCaps_singleton x hx hx1)]
    simp
  have hlt : ∀ x y, 0 ≤ x → x < y → y ≤ 1 → S [x] < S [y] := fun x y hx hxy hy => by
    rw [hG x hx (by linarith), hG y (by linarith) hy]
    exact hΦ (hmem x hx (by linarith)) (hmem y (by linarith) hy) (by nlinarith)
  have hreal : ∀ x, 0 < x → x ≤ 1 → ∃ r : ℝ, S [x] = r := fun x hx hx1 => by
    obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.1 (bot_le.trans_lt (hlt 0 x le_rfl hx hx1)).ne'
    exact ⟨r, hr.symm⟩
  choose! g hg using hreal
  have hpow : ∀ t : ℝ, 0 ≤ t → 0 < (2 : ℝ) ^ (-t) ∧ (2 : ℝ) ^ (-t) ≤ 1 := fun t ht =>
    ⟨Real.rpow_pos_of_pos two_pos _,
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 ht)⟩
  obtain ⟨h2, h3⟩ := additive_halfLine_linear (fun t => -g (2 ^ (-t)))
    (fun s hs t ht hst => by
      have h4 := hlt _ _ (hpow t ht).1.le
        (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hst)) (hpow s hs).2
      rw [hg _ (hpow t ht).1 (hpow t ht).2, hg _ (hpow s hs).1 (hpow s hs).2] at h4
      exact neg_lt_neg (WithBot.coe_lt_coe.1 h4))
    fun s t hs ht => by
      have h4 := h7 _ _ (hpow s hs).1 (hpow s hs).2 (hpow t ht).1 (hpow t ht).2
      rw [← Real.rpow_add two_pos, ← neg_add, hg _ (hpow _ (add_nonneg hs ht)).1
        (hpow _ (add_nonneg hs ht)).2, hg _ (hpow s hs).1 (hpow s hs).2, hg _ (hpow t ht).1
        (hpow t ht).2, ← WithBot.coe_add] at h4
      show -g (2 ^ (-(s + t))) = -g (2 ^ (-s)) + -g (2 ^ (-t))
      rw [WithBot.coe_injective h4]
      ring
  generalize -g (2 ^ (-(1 : ℝ))) = lam at h2 h3
  have hgx : ∀ x, 0 < x → x ≤ 1 → g x = lam * Real.logb 2 x := fun x hx hx1 => by
    have h4 := h3 (-Real.logb 2 x)
      (neg_nonneg.2 (Real.logb_nonpos one_lt_two hx.le hx1))
    simp only [neg_neg, Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1) hx] at h4
    linarith
  refine ⟨lam, h2, fun l hl => ?_⟩
  have hm0 : 0 ≤ (l.map fun x => 1 - x).sum := List.sum_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact sub_nonneg.2 (hl.1 x hx).2
  have hm1 := hl.2
  rw [hS' l hl]
  generalize (l.map fun x => 1 - x).sum = m at hm0 hm1
  have h5 := hG (1 - m) (by linarith) (by linarith)
  rw [sub_sub_cancel] at h5
  rw [← h5, logOneSub]
  split_ifs with h
  · rw [hg _ (by linarith) (by linarith), hgx _ (by linarith) (by linarith)]
  · obtain rfl : m = 1 := le_antisymm hm1 (not_lt.1 h)
    rw [sub_self]
    by_contra hne
    obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.1 hne
    have hx0 : 0 < (2 : ℝ) ^ min (r / lam) 0 := Real.rpow_pos_of_pos two_pos _
    have hx1 : (2 : ℝ) ^ min (r / lam) 0 ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (min_le_right _ _)
    have h4 := hlt 0 _ le_rfl hx0 hx1
    rw [← hr, hg _ hx0 hx1, hgx _ hx0 hx1, Real.logb_rpow two_pos (by norm_num)] at h4
    have h6 := WithBot.coe_lt_coe.1 h4
    have h7 := mul_le_mul_of_nonneg_left (min_le_left (r / lam) 0) h2.le
    rw [mul_div_cancel₀ _ h2.ne'] at h7
    linarith

/-- **Proposition 5, last claim, on settings**: `S_r = λ log₂(1 − μ_r)`, and −∞ for open-loop
robots.

* `S`, `φ`, `Φ`, `hφ`, `h1`, `hΦ`, `hS`, `hN`, `h7`: as in `prop5_sI7prime`

The result is `λ > 0` such that for every robot `i` of every setting that satisfies its laws at the
outcomes that occur, `S [q(c) | c cell of i] = logOneSub λ μ_i`, which is −∞ iff the robot is
open-loop. -/
theorem prop5_sI7prime_setting (S : List ℝ → WithBot ℝ) (φ : ℝ → ℝ) (Φ : ℝ → WithBot ℝ)
    (hφ : StrictMonoOn φ (Set.Icc 0 1)) (h1 : φ 1 = 0) (hΦ : StrictMonoOn Φ (prevSums φ))
    (hS : ∀ l, PartPrevCaps l → S l = Φ (l.map φ).sum) (hN : AxiomSNprev S)
    (h7 : AxiomSI7primeCaps S) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ (Str Ω : Type) (s : StratSetting ℝ Str Ω), s.WFSupp →
      ∀ i < s.robots.length,
        S ((s.robots.getD i []).map s.prevCap) = logOneSub lam (immovable s i) ∧
          (S ((s.robots.getD i []).map s.prevCap) = ⊥ ↔ OpenLoop s i) := by
  obtain ⟨lam, hl, h⟩ := prop5_sI7prime S φ Φ hφ h1 hΦ hS hN h7
  refine ⟨lam, hl, fun Str Ω s hs i hi => ?_⟩
  have h2 : S ((s.robots.getD i []).map s.prevCap) = logOneSub lam (immovable s i) := by
    rw [h _ (partPrevCaps_of_wfSupp s hs i hi), List.map_map]
    rfl
  refine ⟨h2, ?_⟩
  rw [h2, ← immovable_eq_one_iff s hs i hi, logOneSub]
  have h3 := (immovable_mem_unit s hs i hi).2
  split_ifs with h4
  · exact ⟨fun h5 => absurd h5 WithBot.coe_ne_bot, fun h5 => absurd h5 h4.ne⟩
  · exact ⟨fun _ => le_antisymm h3 (not_lt.1 h4), fun _ => rfl⟩

/-- the sum of the `x − 1`.

* `l`: the list

The result is `∑ (x − 1) = −∑ (1 − x)`. -/
theorem sum_sub_one_eq_neg (l : List ℝ) :
    (l.map fun x => x - 1).sum = -(l.map fun x => 1 - x).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- **the null axiom leaves the case `e = 1` of the note's Proposition 1(b)**, that is the
functional of the standard steerability at `ζ′ = −1`: `log₂(1 − ∑ (1 − q))`.

* `l`: the capabilities `q`

The result is `steer (−1) l = log₂(1 − ∑ (1 − q))`. -/
theorem steer_neg_one (l : List ℝ) :
    steer (-1) l = Real.logb 2 (1 - (l.map fun x => 1 - x).sum) := by
  rw [steer, neg_neg, one_mul, sub_eq_add_neg, ← sum_sub_one_eq_neg]
  simp only [div_self (neg_ne_zero.2 (one_ne_zero (α := ℝ))), Real.rpow_one]

/-- **the hypotheses of `prop5_sI7prime` can be satisfied**: `λ log₂(1 − ∑ (1 − q))` has the form
with `φ(x) = x − 1`, and satisfies (sN) and (sI7′).

* `lam`: the unit `λ`
* `hl`: the hypothesis `0 < λ`

The result is a pair `φ`, `Φ` with all properties that `prop5_sI7prime` assumes, for
`S l = logOneSub λ (∑ (1 − q))`. -/
theorem logOneSub_spec (lam : ℝ) (hl : 0 < lam) :
    ∃ (φ : ℝ → ℝ) (Φ : ℝ → WithBot ℝ), StrictMonoOn φ (Set.Icc 0 1) ∧ φ 1 = 0 ∧
      StrictMonoOn Φ (prevSums φ) ∧
      (∀ l, PartPrevCaps l → logOneSub lam (l.map fun x => 1 - x).sum = Φ (l.map φ).sum) ∧
      AxiomSNprev (fun l => logOneSub lam (l.map fun x => 1 - x).sum) ∧
      AxiomSI7primeCaps fun l => logOneSub lam (l.map fun x => 1 - x).sum := by
  have hneg := sum_sub_one_eq_neg
  refine ⟨fun x => x - 1, fun t => logOneSub lam (-t), fun x _ y _ hxy => sub_lt_sub_right hxy 1,
    sub_self 1, ?_, fun l _ => ?_, ?_, fun x y hx hx1 hy hy1 => ?_⟩
  · rintro _ ⟨l, hl1, rfl⟩ _ ⟨l', hl2, rfl⟩ hlt
    simp only [hneg, neg_neg] at hlt ⊢
    have h1 := hl1.2
    generalize (l.map fun x => 1 - x).sum = m at hlt h1
    generalize (l'.map fun x => 1 - x).sum = m' at hlt
    have h2 : m' < 1 := by linarith
    rw [logOneSub, logOneSub, ite_eq_left h2]
    split_ifs with h
    · exact WithBot.coe_lt_coe.2 (mul_lt_mul_of_pos_left
        (Real.logb_lt_logb one_lt_two (by linarith) (by linarith)) hl)
    · exact WithBot.bot_lt_coe _
  · show _ = logOneSub lam (-(l.map fun x => x - 1).sum)
    rw [hneg, neg_neg]
  · refine (axiomSNprev_iff _).2 ⟨3, le_rfl, ⊥, fun u _ _ h1 => ?_⟩
    simp only [List.map_map, Function.comp_def, sub_sub_cancel, List.map_id', h1, logOneSub,
      lt_irrefl, ite_false]
  · have h1 : ∀ z : ℝ, 0 < z → logOneSub lam (([z].map fun x => 1 - x).sum)
        = ((lam * Real.logb 2 z : ℝ) : WithBot ℝ) := by
      intro z hz
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, logOneSub]
      rw [ite_eq_left (by linarith), sub_sub_cancel]
    simp only [h1 _ (mul_pos hx hy), h1 x hx, h1 y hy]
    rw [← WithBot.coe_add, ← mul_add, Real.logb_mul hx.ne' hy.ne']

/-- **the value −∞ is needed in Proposition 5**: no real-valued steerability of the form
`Φ(∑_c φ(q(c)))` satisfies (sN) and (sI7′).

The result is that non-existence; the theorem has no arguments. -/
theorem prop5_no_real : ¬ ∃ (S : List ℝ → ℝ) (φ Φ : ℝ → ℝ), StrictMonoOn φ (Set.Icc 0 1) ∧
    φ 1 = 0 ∧ StrictMonoOn Φ (prevSums φ) ∧ (∀ l, PartPrevCaps l → S l = Φ (l.map φ).sum) ∧
    AxiomSNprev S ∧ AxiomSI7primeCaps fun l => (S l : WithBot ℝ) := by
  rintro ⟨S, φ, Φ, hφ, h1, hΦ, hS, ⟨k, hk, v, hN⟩, h7⟩
  obtain ⟨lam, -, h⟩ := prop5_sI7prime (fun l => (S l : WithBot ℝ)) φ (fun t => (Φ t : WithBot ℝ))
    hφ h1 (fun x hx y hy hxy => WithBot.coe_lt_coe.2 (hΦ hx hy hxy))
    (fun l hl => congrArg _ (hS l hl))
    ⟨k, hk, v, fun Str Ω s hs i hi ho hl => congrArg _ (hN Str Ω s hs i hi ho hl)⟩ h7
  have h2 := h [0] (partPrevCaps_singleton 0 le_rfl zero_le_one)
  simp [logOneSub] at h2

/-- **the restriction to partitions is needed in Proposition 5**: if the form `Φ(∑ φ(q))` holds for
all finite lists of capabilities, with `Φ` strictly increasing on all sums `≤ 0`, then (sN) and
(sI7′) contradict each other.

The result is that no such steerability exists; the theorem has no arguments. -/
theorem prop5_no_extension : ¬ ∃ (S : List ℝ → WithBot ℝ) (φ : ℝ → ℝ) (Φ : ℝ → WithBot ℝ),
    StrictMonoOn φ (Set.Icc 0 1) ∧ φ 1 = 0 ∧ StrictMonoOn Φ (Set.Iic 0) ∧
    (∀ l, (∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) → S l = Φ (l.map φ).sum) ∧ AxiomSNprev S ∧
    AxiomSI7primeCaps S := by
  rintro ⟨S, φ, Φ, hφ, h1, hΦ, hS, hN, h7⟩
  have hneg : ∀ x, 0 ≤ x → x ≤ 1 → φ x ≤ 0 := fun x hx hx1 =>
    h1 ▸ hφ.monotoneOn ⟨hx, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1
  have hsub : prevSums φ ⊆ Set.Iic 0 := by
    rintro _ ⟨l, hl, rfl⟩
    refine Set.mem_Iic.2 ?_
    refine (List.sum_le_sum (g := fun _ => 0) fun x hx => hneg x (hl.1 x hx).1 (hl.1 x hx).2).trans
      (by simp)
  obtain ⟨lam, -, h⟩ := prop5_sI7prime S φ Φ hφ h1 (hΦ.mono hsub) (fun l hl => hS l hl.1) hN h7
  have h2 := h [0] (partPrevCaps_singleton 0 le_rfl zero_le_one)
  have h0 : φ 0 < 0 := h1 ▸ hφ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos
  have h3 : Φ (φ 0 + φ 0) < Φ (φ 0) :=
    hΦ (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 h0.le) (by linarith)
  have h4 := hS [0] (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero,
    logOneSub, lt_irrefl, ite_false] at h2 h4
  rw [← h4, h2] at h3
  exact not_lt_bot h3

end Steerability

end SafeAgents
