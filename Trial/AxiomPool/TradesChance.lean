import Trial.AxiomPool.TradesLives

/-!
# Trades where only chance makes a difference (trial, for review)

The case that `TradesLives.lean` leaves open: `timeChanceHumans` with `ξ = η ≠ θ`. Without chance it
then agrees with the metric of the published note, and no trade between equal later powers matters.
With chance it does: a loss that comes only in one of two courses of events counts more or less,
depending on what the human has at present (`eq_one_of_loss`). So, for `timeChanceHumans`,

* `AxiomTellsTrades` holds exactly if not `ξ = η = θ` (`tch_tellsTrades_iff`),
* `AxiomCrossNeverBetter` holds exactly for `ξ = η = θ` (`tch_crossNeverBetter_iff`).

`AxiomTellsLosers` holds for all three orders (`htc_tellsLosers`, `orders_tellsLosers`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Technical
definitions: `future`, `lottery`, `lotteryTrade`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

/-- **The mean of order `e` of `t + h` and `t`** can exceed `t` by an amount that does not depend on
`t` only for `e = 1`.

* `he`, `hf`: `0 < e`; `∀ (h : ℝ), 0 < h → 0 < f h ∧ f h < h`
* `e`: the exponent (implicit), `he`: positive
* `f`: the excess, for each `h`
* `h`: `((t + h)^e + t^e)/2 = (t + f h)^e` for all positive `t` and `h`

The result is `e = 1`. For, two halves of the way give the same mean again: with `c = f 1` the
points `t + c² h` and `t + (2c − c²) h` have the same sum of powers as their arithmetic mean `t + c
h`. -/
theorem eq_one_of_loss {e : ℝ} (he : 0 < e) {f : ℝ → ℝ} (hf : ∀ h, 0 < h → 0 < f h ∧ f h < h)
    (h : ∀ t h : ℝ, 0 < t → 0 < h → (t + h) ^ e + t ^ e = 2 * (t + f h) ^ e) : e = 1 := by
  have hinj : ∀ a b : ℝ, 0 < a → 0 < b → a ^ e = b ^ e → a = b := fun a b ha hb hab =>
    (Real.rpow_left_inj ha.le hb.le he.ne').1 hab
  -- the excess is proportional
  have hc : ∀ k, 0 < k → f k = k * f 1 := fun k hk => by
    have h1 := h k k hk hk
    have h2 := h 1 1 one_pos one_pos
    have e1 : k * (1 + f 1) = k + k * f 1 := by ring
    have h3 : (k + f k) ^ e = (k + k * f 1) ^ e := by
      rw [← e1, Real.mul_rpow hk.le (add_pos one_pos (hf 1 one_pos).1).le]
      rw [show k + k = k * (1 + 1) by ring, Real.mul_rpow hk.le (by norm_num)] at h1
      have h4 : (1 : ℝ) ^ e = 1 := Real.one_rpow e
      rw [h4] at h2
      linear_combination (-1 / 2) * h1 + (k ^ e / 2) * h2
    have := hinj _ _ (add_pos hk (hf k hk).1) (add_pos hk (mul_pos hk (hf 1 one_pos).1)) h3
    linarith
  obtain ⟨c0, c1⟩ := hf 1 one_pos
  set c := f 1
  have a1 := h 1 1 one_pos one_pos
  -- from `1` to `1 + c`, and from `1 + c` to `2`
  have a2 := h 1 c one_pos c0
  have a3 := h (1 + c) (1 - c) (by linarith) (by linarith)
  rw [hc c c0] at a2
  rw [hc (1 - c) (by linarith), show 1 + c + (1 - c) = 1 + 1 by ring] at a3
  refine eq_one_of_mean (a := (1 + c * c) / 2) (b := (1 + c + (1 - c) * c) / 2) he (by positivity)
    (by nlinarith) (fun h0 => ?_) ?_
  · have : c * (1 - c) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1 <;> linarith
  · rw [show (1 + c * c) / 2 + (1 + c + (1 - c) * c) / 2 = 1 + c by ring, add_halves, add_halves]
    linarith

/-! ### A world with a present and two possible futures -/

/-- the course that is in the present situation `none` until everything later counts half, and then
for ever in the situation `some b`.

* `r`: the discount rate
* `b`: which of the two futures it is

The result is a course. -/
noncomputable def future (r : ℝ) (b : Bool) : Course (Option Bool) :=
  .move (Real.log 2 / r) none (.stay (some b))

/-- **A fair coin decides which of the two futures comes after the present.** The argument is the
discount rate; the result is a prospect.

* `r`: a number -/
noncomputable def lottery (r : ℝ) : Prospect (Option Bool) :=
  (1 / 2 : ℝ) • Meas.pure (future r false) + (1 / 2 : ℝ) • Meas.pure (future r true)

/-- an expectation over the two futures.

* `r`: the discount rate
* `f`: a number for each course

The result: the mean of the two numbers. -/
theorem expect_lottery (r : ℝ) (f : Course (Option Bool) → ℝ) :
    Meas.expect (lottery r) f = (f (future r false) + f (future r true)) / 2 := by
  rw [lottery, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
    Meas.expect_pure, smul_eq_mul, smul_eq_mul]
  ring

/-- both futures are possible, and nothing else is.

* `r`: the discount rate (implicit)
* `c`: a course (implicit)

The result: `c` has positive chance exactly if it is one of the two. -/
theorem mem_lottery {r : ℝ} {c : Course (Option Bool)} :
    c ∈ (lottery r).support ↔ c = future r false ∨ c = future r true := by
  classical
  have hne : future r false ≠ future r true := fun h => by simp [future] at h
  rw [Finsupp.mem_support_iff, lottery, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    Meas.pure, Meas.pure, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : future r false = c
  · subst h1
    simp [hne.symm]
  · by_cases h2 : future r true = c
    · subst h2
      simp [hne]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- the lottery is a probability law without negative times.

* `hr`: `0 < r`
* `r`: the discount rate (implicit), `hr`: positive

The result is `Prospect.Ok`. -/
theorem lottery_ok {r : ℝ} (hr : 0 < r) : (lottery r).Ok := by
  classical
  refine ⟨⟨(Meas.nonNeg_iff _).2 fun a => ?_, ?_⟩, fun c hc => ?_⟩
  · simp only [lottery, Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_apply,
      smul_eq_mul]
    split_ifs <;> norm_num
  · rw [Meas.mass_eq_expect, expect_lottery]
    norm_num
  · rcases mem_lottery.1 hc with rfl | rfl <;> exact ⟨(clock_time hr).le, trivial⟩

/-- **A trade whose cost comes only in one of the two futures.**

* `hr`, `hδ`: `0 < r`; `0 < δ`
* `r`: the discount rate (implicit), `hr`: positive
* `X`, `Y`: the present powers of the traders and of the others
* `W`: the later power of both groups, in both futures
* `δ`: the loss in the first future (implicit), `hδ`: positive

The result is a trade; the traders gain one bit now. -/
noncomputable def lotteryTrade {r : ℝ} (hr : 0 < r) (X Y W : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Trade (lottery r) where
  now := none
  ω := 1
  x o := o.elim X fun _ => W
  y o := o.elim Y fun _ => W
  gain o := o.elim 1 fun _ => 0
  loss o := o.elim 0 fun b => cond b 0 δ
  rest := 0
  ω_pos := one_pos
  rest_pos := posNumbers_zero
  first c hc := by
    rcases mem_lottery.1 hc with h | h
    all_goals exact ⟨_, _, clock_time hr, h, fun h0 => by simp [Course.sits] at h0⟩
  gain_now := one_pos
  gain_later o ho := by cases o; exacts [absurd rfl ho, rfl]
  loss_now := rfl
  loss_nonneg o := by obtain _ | _ | _ := o; exacts [le_rfl, hδ.le, le_rfl]
  loss_met := ⟨some false, ⟨_, mem_lottery.2 (Or.inl rfl), Or.inr rfl⟩, hδ⟩

/-- the powerlessness that belongs to a human's own long-term power in the lottery.

* `hU`: `p.κ * ((WholeLow.lowOf p.η (z none) + WholeLow.lowOf p.η (z (some false))) / 2) = U`
* `hT`: `p.κ * ((WholeLow.lowOf p.η (z none) + WholeLow.lowOf p.η (z (some true))) / 2) = T`
* `p`: the numbers
* `z`: the life
* `U`, `T`: the discounted powerlessness in the two futures (implicit), `hU`, `hT`: their values

The result: the mean of order `θ/η` of `U` and `T`. -/
theorem lottery_own (p : Exps) (z : Option Bool → ℝ) {U T : ℝ}
    (hU : p.κ * ((lowOf p.η (z none) + lowOf p.η (z (some false))) / 2) = U)
    (hT : p.κ * ((lowOf p.η (z none) + lowOf p.η (z (some true))) / 2) = T) :
    lowOf p.η (ownPower p (lottery p.r) z) =
      ((U ^ (p.θ / p.η) + T ^ (p.θ / p.η)) / 2) ^ (p.η / p.θ) := by
  have hc : ∀ b, (future p.r b).Ok := fun b => ⟨(clock_time p.r_pos).le, trivial⟩
  have hD : expFactor p.r (Real.log 2 / p.r) = 1 / 2 := by
    rw [expFactor, mul_div_cancel₀ _ p.r_pos.ne', Real.exp_neg, Real.exp_log two_pos, one_div]
  have h1 : ∀ b, lowOf p.θ (overTime p.η p.r p.κ z (future p.r b)) =
      (p.κ * ((lowOf p.η (z none) + lowOf p.η (z (some b))) / 2)) ^ (p.θ / p.η) := fun b => by
    rw [overTime, lowOf_levelL_rpow p.θ p.η (time_pos p z (hc b)), future, Course.total,
      Course.total, hD]
    ring_nf
  have h2 := expect_pos (lottery_ok p.r_pos).prob
    fun c (_ : c ∈ (lottery p.r).support) => lowOf_pos p.θ (overTime p.η p.r p.κ z c)
  rw [ownPower, overChance, lowOf_levelL_rpow p.η p.θ h2, expect_lottery, h1, h1, hU, hT]

/-- **With `ξ = η`, no trade against others is better than the trade with oneself only for `ξ =
θ`**, first over time, then over chance. The trades of `lotteryTrade` are enough.

* `p`: the numbers
* `e`: `ξ = η`
* `h`: from equal later powers the version against others is not better

The result is `ξ = θ`. -/
theorem tch_eq_of_lottery (p : Exps) (e : p.ξ = p.η) (h : ∀ T : Trade (lottery p.r), T.Level →
    timeChanceHumans p _ (lottery p.r) T.cross ≤ timeChanceHumans p _ (lottery p.r) T.own) :
    p.ξ = p.θ := by
  have hη := p.η_pos.ne'
  have hκ := p.κ_pos
  set E := p.θ / p.η with hEdef
  have hE : 0 < E := div_pos p.θ_pos p.η_pos
  have hE' : p.η / p.θ = E⁻¹ := (inv_div _ _).symm
  let M : ℝ → ℝ → ℝ := fun T H => (((T + H) ^ E + T ^ E) / 2) ^ E⁻¹
  have same : ∀ T : ℝ, 0 < T → ((T ^ E + T ^ E) / 2) ^ E⁻¹ = T := fun T hT => by
    rw [add_self_div_two, Real.rpow_rpow_inv hT.le hE.ne']
  -- the loss costs the traders at most what it costs the others
  have key : ∀ T T' H : ℝ, 0 < T → 0 < T' → 0 < H → M T H + T' ≤ T + M T' H := by
    intro T T' H hT hT' hH
    set w := min T T' / p.κ with hw
    have w0 : 0 < w := div_pos (lt_min hT hT') hκ
    have a0 : ∀ R : ℝ, 0 < R → min T T' ≤ R → 0 < 2 * R / p.κ - w := fun R hR hle => by
      rw [hw, ← sub_div]
      exact div_pos (by linarith) hκ
    have a1 := a0 T hT (min_le_left _ _)
    have a2 := a0 T' hT' (min_le_right _ _)
    have h0 : 0 < 2 * H / p.κ := by positivity
    have hδ : 0 < levelL p.η w - levelL p.η (w + 2 * H / p.κ) :=
      sub_pos.2 ((levelL_lt_iff p.η_pos (by positivity) w0).2 (lt_add_of_pos_right _ h0))
    have sum1 : ∀ R : ℝ, p.κ * (2 * R / p.κ / 2) = R := fun R => by
      field_simp
    have sum2 : ∀ R : ℝ, p.κ * ((2 * R / p.κ - w + (w + 2 * H / p.κ)) / 2) = R + H := fun R => by
      field_simp
      ring
    have hw' : 0 < w + 2 * H / p.κ := by positivity
    have h1 := h (lotteryTrade p.r_pos (levelL p.η (2 * T / p.κ - w) - 1)
      (levelL p.η (2 * T' / p.κ - w)) (levelL p.η w) hδ) (fun o ho => by
        cases o; exacts [absurd rfl ho, rfl])
    have hP := fun u v : Option Bool → ℝ => (peopled_cons (one_pos : (0 : ℝ) < 1) u (peopled_cons
      (one_pos : (0 : ℝ) < 1) v posNumbers_zero).pos).map fun z => ownPower p (lottery p.r) z
    replace h1 := (overHumans_le p.ξ_pos (hP _ _) (hP _ _)).1 h1
    simp only [Multiset.map_cons, Multiset.map_zero, aggLow_cons, one_mul, e] at h1
    rw [lottery_own p (U := T + H) (T := T) _ ?_ ?_, lottery_own p (U := T') (T := T') _ ?_ ?_,
      lottery_own p (U := T) (T := T) _ ?_ ?_, lottery_own p (U := T' + H) (T := T') _ ?_ ?_,
      ← hEdef, hE', same T hT, same T' hT'] at h1
    · linarith
    all_goals simp only [lotteryTrade, Option.elim, Bool.cond_true, Bool.cond_false, sub_add_cancel,
      sub_zero, add_zero, sub_sub_cancel, lowOf_levelL hη a1, lowOf_levelL hη a2,
      lowOf_levelL hη w0, lowOf_levelL hη hw', sum1, sum2]
  have h1 : ∀ T H : ℝ, 0 < T → 0 < H → T + (M 1 H - 1) = M T H := fun T H hT hH => by
    linarith [key T 1 H hT one_pos hH, key 1 T H one_pos hT hH]
  have h2 : E = 1 := by
    refine eq_one_of_loss hE (f := fun H => M 1 H - 1) (fun H hH => ?_) fun T H hT hH => ?_
    · have h3 : (1 : ℝ) ^ E < (1 + H) ^ E := Real.rpow_lt_rpow zero_le_one (by linarith) hE
      have h4 := Real.rpow_nonneg zero_le_one E
      have h5 := Real.rpow_lt_rpow h4
        (by linarith : (1 : ℝ) ^ E < ((1 + H) ^ E + 1 ^ E) / 2) (inv_pos.2 hE)
      have h6 := Real.rpow_lt_rpow (by linarith)
        (by linarith : ((1 + H) ^ E + 1 ^ E) / 2 < (1 + H) ^ E) (inv_pos.2 hE)
      rw [Real.rpow_rpow_inv zero_le_one hE.ne'] at h5
      rw [Real.rpow_rpow_inv (by linarith) hE.ne'] at h6
      exact ⟨sub_pos.2 h5, sub_left_lt_of_lt_add h6⟩
    · show _ = 2 * (T + (M 1 H - 1)) ^ E
      rw [h1 T H hT hH, Real.rpow_inv_rpow (by positivity) hE.ne']
      ring
  rw [e]
  exact ((div_eq_one_iff_eq hη).1 h2).symm

/-- **First over time, then over chance: `AxiomCrossNeverBetter` holds exactly for `ξ = η = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem tch_crossNeverBetter_iff (p : Exps) :
    AxiomCrossNeverBetter (timeChanceHumans p) ↔ p.ξ = p.η ∧ p.ξ = p.θ :=
  ⟨fun hA => have e := (tch_livesSure p).eq_of_crossNeverBetter hA
    ⟨e, tch_eq_of_lottery p e fun T hT => hA _ _ T (lottery_ok p.r_pos) hT⟩,
    fun h => ((tch_moments_iff p).2 h).crossNeverBetter⟩

/-- **First over time, then over chance: `AxiomTellsTrades` holds exactly if not `ξ = η = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem tch_tellsTrades_iff (p : Exps) :
    AxiomTellsTrades (timeChanceHumans p) ↔ ¬ (p.ξ = p.η ∧ p.ξ = p.θ) := by
  refine ⟨fun hA h => ((tch_moments_iff p).2 h).not_tellsTrades hA, fun hne => ?_⟩
  by_cases e : p.ξ = p.η
  · by_contra hA
    refine hne ⟨e, tch_eq_of_lottery p e fun T hT => ?_⟩
    by_contra h
    exact hA ⟨_, _, T, lottery_ok p.r_pos, hT, fun h0 => h h0.ge⟩
  · exact (tch_livesSure p).tellsTrades e

/-- a metric that agrees with one that has `AxiomTellsLosers` has it.

* `L`, `L'`: the metrics (implicit)
* `h`: the axiom for `L`
* `hs`: `L'` agrees with `L`

The result is the axiom for `L'`. -/
theorem AxiomTellsLosers.same {L L' : LongMetric} (h : AxiomTellsLosers L) (hs : Same L' L) :
    AxiomTellsLosers L' := by
  obtain ⟨S, μ, T, hμ, hne⟩ := h
  exact ⟨S, μ, T, hμ, by rwa [hs S μ _ hμ T.own_peopled, hs S μ _ hμ T.cross_peopled]⟩

/-- a metric that tells the two versions of a trade apart also does so without the condition that
both groups have the same later power.

* `L`: the metric (implicit)
* `h`: `AxiomTellsTrades`

The result is `AxiomTellsLosers`. -/
theorem AxiomTellsTrades.tellsLosers {L : LongMetric} (h : AxiomTellsTrades L) :
    AxiomTellsLosers L :=
  have ⟨S, μ, T, hμ, _, hne⟩ := h
  ⟨S, μ, T, hμ, hne⟩

/-- **`AxiomTellsLosers` also holds for the two orders that begin with time**, for all numbers.

* `p`: the numbers

The result is the axiom for both. -/
theorem orders_tellsLosers (p : Exps) :
    AxiomTellsLosers (timeHumansChance p) ∧ AxiomTellsLosers (timeChanceHumans p) := by
  constructor
  · by_cases e : p.ξ = p.η
    · exact (htc_tellsLosers p).same (thc_same_htc e)
    · exact ((thc_tellsTrades_iff p).2 e).tellsLosers
  · by_cases e : p.ξ = p.η ∧ p.ξ = p.θ
    · exact (htc_tellsLosers p).same (tch_same_htc e.1 e.2)
    · exact ((tch_tellsTrades_iff p).2 e).tellsLosers

end Pool

end SafeAgents
