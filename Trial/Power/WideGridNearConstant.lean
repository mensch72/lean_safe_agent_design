import Trial.Power.WideGridActionIndependent

/-!
# Own-rule grid errors for a common near-constant action law

A global constant action law is not needed to eliminate rule-change feedback.  It suffices that
both own-rule behaviours agree off terminal states with one behaviour `ψ` which is constant across
near pairs.  The law may still vary between states that are not near one another.  Under this
condition the fixed-behaviour grid bounds apply for every softness `β`; in particular, their
per-move factor is one rather than `pace m`.

The soundness of `O.under ψ` is assumed explicitly: near-constancy and normalization alone do not
imply the measurability and continuity fields of `WideModel.Ok`.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid Rough

namespace WideOpen

namespace NearConstantGrid

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y}
  [Fintype Ar] [Fintype A] {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  {r : SimpleFunc Y Y} {near : S → S → Prop} {ω a s v b t e : ℝ} {x' x : S}
  {φ φ' ψ : S → Ar → ℝ}

omit [Fintype A] in
/-- Open-model variation restricts to a behaviour which is constant across near nonterminal
pairs.  Unlike a globally constant law, `ψ` may depend on the state outside those pairs. -/
theorem varies_under_nearConstant (hψ : IsBehaviour ψ)
    (hnear : ∀ {x' x}, near x' x → x ∉ O.terminal → ψ x' = ψ x)
    (hv : O.Varies r near ω a s v b t) :
    (O.under ψ).Varies r near ω a s v b t where
  land_nonneg := hv.land_nonneg
  start_nonneg := hv.start_nonneg
  vol_nonneg := hv.vol_nonneg
  act_nonneg := hv.act_nonneg
  dur_nonneg := hv.dur_nonneg
  refl := hv.refl
  step := hv.step
  rank_eq := hv.rank_eq
  end_iff := hv.end_iff
  land h o j x z z' hz := by
    change (∑ b, ψ x b * O.aimIf h o j b x z) ≤
      2 ^ a * ∑ b, ψ x b * O.aimIf h o j b x z'
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv.land h o j b x z z' hz) (hψ.nonneg x b)
  start {x' x} hn hx h o j y := by
    change Upto s (∑ b, ψ x' b * O.aimIf h o j b x' y)
      (∑ b, ψ x b * O.aimIf h o j b x y)
    rw [hnear hn hx]
    exact upto_sum Finset.univ fun b _ =>
      (hv.start hn hx h o j b y).const_mul (hψ.nonneg x b)
  vol := hv.vol
  act {x' x} hn hx c y := by
    change Upto b (ψ x' c * O.move c x' y) (ψ x c * O.move c x y)
    rw [hnear hn hx]
    exact (hv.act hn hx c y).const_mul (hψ.nonneg x c)
  dur_land := hv.dur_land
  dur_start := hv.dur_start

omit [Fintype Ar] [Fintype A] in
/-- If both own-rule behaviours agree across a near pair through a common near-constant law,
their action probabilities have exactly zero error. -/
theorem follows_error_of_nearConstant (hv : O.Varies r near ω a s v b t)
    (hφψ : ∀ y, y ∉ O.terminal → φ y = ψ y)
    (hφ'ψ : ∀ y, y ∉ O.terminal → φ' y = ψ y)
    (hnear : ∀ {x' x}, near x' x → x ∉ O.terminal → ψ x' = ψ x)
    (hn : near x' x) (hx : x ∉ O.terminal) (c : Ar) :
    Upto 0 (φ' x' c) (φ x c) := by
  have hx' : x' ∉ O.terminal := fun h' => hx ((hv.end_iff hn).1 h')
  rw [hφ'ψ x' hx', hφψ x hx, hnear hn hx]
  norm_num [Upto]

/-- The fixed-behaviour error is the feed recurrence with per-move factor one. -/
theorem fixed_eq_feed_one (D e : ℝ) (n : ℕ) : feed 1 D e n = e + n * D := by
  rw [feed_one]
  ring

/-- Positive softness makes the general own-rule per-move factor strictly larger than the factor
one of the fixed-behaviour bound. -/
theorem one_lt_pace_of_pos {m : MetricPar} (hβ : 0 < m.β) : 1 < pace m := by
  have hmax : 0 < max 1 (1 / m.η) := zero_lt_one.trans_le (le_max_left _ _)
  have hpos : 0 < 2 * m.β * max 1 (1 / m.η) :=
    mul_pos (mul_pos (by norm_num) hβ) hmax
  unfold pace
  linarith

/-- Increasing the per-move factor and the per-move increment cannot decrease the feed bound. -/
theorem feed_one_le_feed {θ F S e : ℝ} (hθ : 1 ≤ θ) (hF : 0 ≤ F) (hFS : F ≤ S)
    (he : 0 ≤ e) (n : ℕ) : feed 1 F e n ≤ feed θ S e n := by
  induction n with
  | zero => rw [feed_zero, feed_zero]
  | succ n ih =>
    rw [feed_succ, feed_succ, one_mul]
    have hS : 0 ≤ S := hF.trans hFS
    have hn : 0 ≤ feed θ S e n := feed_nonneg (zero_le_one.trans hθ) hS he n
    have hstep : feed θ S e n ≤ θ * feed θ S e n := le_mul_of_one_le_left hn hθ
    exact (add_le_add ih hFS).trans (add_le_add hstep le_rfl)

/-- With positive terminal error, a strictly larger per-move factor gives a strictly larger feed
bound at every positive horizon, even when the per-move increments agree. -/
theorem feed_one_lt_feed {θ F S e : ℝ} (hθ : 1 < θ) (hF : 0 ≤ F) (hFS : F ≤ S)
    (he : 0 < e) (n : ℕ) : feed 1 F e (n + 1) < feed θ S e (n + 1) := by
  have hzero := feed_one_le_feed hθ.le hF hFS (le_refl 0) (n + 1)
  have hpow : 1 < θ ^ (n + 1) := one_lt_pow₀ hθ (by omega)
  have hterminal : e < θ ^ (n + 1) * e := by
    have h := mul_pos (sub_pos.mpr hpow) he
    nlinarith
  simp only [feed, one_pow, mul_zero, add_zero] at hzero ⊢
  linarith

/-- A fixed-increment bound with factor one is at most the general own-rule gap whenever its
increment is at most the general per-move increment. -/
theorem fixed_le_gap {F : ℝ} (hβ : 0 ≤ m.β) (hF : 0 ≤ F)
    (hFS : F ≤ a + s + v / m.ζ + (pace m * (b + v) + 2 * t) / m.η)
    (he : 0 ≤ e) (n : ℕ) : e + n * F ≤ m.gap a s v b t e n := by
  rw [← fixed_eq_feed_one]
  unfold MetricPar.gap
  exact feed_one_le_feed (one_le_pace hβ) hF hFS he n

/-- At positive softness and positive terminal error, every positive-horizon fixed-increment bound
with factor one is strictly below the general own-rule gap under the same increment comparison. -/
theorem fixed_lt_gap_of_pos {F : ℝ} (hβ : 0 < m.β) (hF : 0 ≤ F)
    (hFS : F ≤ a + s + v / m.ζ + (pace m * (b + v) + 2 * t) / m.η)
    (he : 0 < e) (n : ℕ) : e + (n + 1) * F < m.gap a s v b t e (n + 1) := by
  unfold MetricPar.gap
  have h := feed_one_lt_feed (one_lt_pace_of_pos hβ) hF hFS he n
  rw [fixed_eq_feed_one] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- The fixed long-term per-move increment is nonnegative. -/
theorem fixedL_step_nonneg (hζ : 0 < m.ζ) (hη : 0 < m.η)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hv : 0 ≤ v) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    0 ≤ a + s + v / m.ζ + (b + v + 2 * t) / m.η :=
  add_nonneg
    (add_nonneg (add_nonneg ha hs) (div_nonneg hv hζ.le))
    (div_nonneg (add_nonneg (add_nonneg hb hv) (mul_nonneg zero_le_two ht)) hη.le)

/-- The fixed long-term increment is at most the general own-rule increment. -/
theorem fixedL_step_le_own (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (ht : 0 ≤ t) :
    a + s + v / m.ζ + (b + v + 2 * t) / m.η ≤
      a + s + v / m.ζ + (pace m * (b + v) + 2 * t) / m.η := by
  have hmul : b + v ≤ pace m * (b + v) := by
    simpa using mul_le_mul_of_nonneg_right (one_le_pace hβ) (add_nonneg hb hv)
  have hnum : b + v + 2 * t ≤ pace m * (b + v) + 2 * t := add_le_add hmul le_rfl
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hnum hη.le)

/-- The fixed long-term grid bound is at most the general own-rule gap. -/
theorem fixedL_le_gap (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hv : 0 ≤ v) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (he : 0 ≤ e) (n : ℕ) :
    e + n * (a + s + v / m.ζ + (b + v + 2 * t) / m.η) ≤ m.gap a s v b t e n :=
  fixed_le_gap hβ (fixedL_step_nonneg hζ hη ha hs hv hb ht)
    (fixedL_step_le_own hη hβ hv hb ht) he n

/-- For positive softness and terminal error, the fixed long-term grid bound is strictly below the
general own-rule gap at every positive horizon. -/
theorem fixedL_lt_gap_of_pos (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hv : 0 ≤ v) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (he : 0 < e) (n : ℕ) :
    e + (n + 1) * (a + s + v / m.ζ + (b + v + 2 * t) / m.η) <
      m.gap a s v b t e (n + 1) :=
  fixed_lt_gap_of_pos hβ (fixedL_step_nonneg hζ hη ha hs hv hb ht)
    (fixedL_step_le_own hη hβ.le hv hb ht) he n

section Metrics

variable [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [TopologicalSpace S] [CompactSpace S] [FirstCountableTopology S]
  [MeasurableSpace S] [OpensMeasurableSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [MeasurableSingletonClass Y]
  [Fintype H] [Nonempty H] [Nonempty Ar]

omit [Nonempty H] in
/-- If both own-rule behaviours agree off terminal states with a common near-constant law, the
individual-power error has the fixed-grid bound for every `β`. -/
theorem follows_I_error_of_nearConstant (hO : O.Ok) (hW : (O.under ψ).Ok)
    (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hnear : ∀ {x' x}, near x' x → x ∉ O.terminal → ψ x' = ψ x)
    (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ')
    (hφψ : ∀ y, y ∉ O.terminal → φ y = ψ y)
    (hφ'ψ : ∀ y, y ∉ O.terminal → φ' y = ψ y)
    (h : H) (hn : near x' x) :
    |((O.under φ').gridHier r).metricI m (WideModel.gridBar Vbar) h
      (WideModel.gridAt x') - (O.under φ).wideI m Vbar h x| ≤
        e + O.rank x * (a + s + v / m.ζ) := by
  have hψ : IsBehaviour ψ := ⟨hW.robot_nonneg, hW.robot_sum⟩
  have hvW : (O.under ψ).Varies r near m.ωr a s v b t :=
    varies_under_nearConstant hψ hnear hv
  have hgrid : ((O.under φ').gridHier r).metricI m (WideModel.gridBar Vbar) h
      (WideModel.gridAt x') = ((O.under ψ).gridHier r).metricI m
      (WideModel.gridBar Vbar) h (WideModel.gridAt x') :=
    ZeroBetaGrid.gridI_congr_of_nonterminal hO.fits hζ hp hv.keeps hφ'.1 hψ
      (fun y hy => hφ'ψ y hy) x' h
  have hwide : (O.under φ).wideI m Vbar h x = (O.under ψ).wideI m Vbar h x :=
    ZeroBetaGrid.wideI_congr_of_nonterminal hO.fits hζ hφ.1 hψ
      (fun y hy => hφψ y hy) x h
  rw [hgrid, hwide]
  exact WideModel.gridI_error hW hvW hζ hp hV h1 he hVb h hn

/-- Under the same common near-constant-law hypothesis, aggregate power has the fixed-grid bound
for every `β`. -/
theorem follows_P_error_of_nearConstant (hO : O.Ok) (hW : (O.under ψ).Ok)
    (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hnear : ∀ {x' x}, near x' x → x ∉ O.terminal → ψ x' = ψ x)
    (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ')
    (hφψ : ∀ y, y ∉ O.terminal → φ y = ψ y)
    (hφ'ψ : ∀ y, y ∉ O.terminal → φ' y = ψ y) (hn : near x' x) :
    |((O.under φ').gridHier r).metricP m (WideModel.gridBar Vbar)
      (WideModel.gridAt x') - (O.under φ).wideP m Vbar x| ≤
        e + O.rank x * (a + s + v / m.ζ) := by
  have hψ : IsBehaviour ψ := ⟨hW.robot_nonneg, hW.robot_sum⟩
  have hvW : (O.under ψ).Varies r near m.ωr a s v b t :=
    varies_under_nearConstant hψ hnear hv
  have hgrid : ((O.under φ').gridHier r).metricP m (WideModel.gridBar Vbar)
      (WideModel.gridAt x') = ((O.under ψ).gridHier r).metricP m
      (WideModel.gridBar Vbar) (WideModel.gridAt x') :=
    ZeroBetaGrid.gridP_congr_of_nonterminal hO.fits hζ hp hv.keeps hφ'.1 hψ
      (fun y hy => hφ'ψ y hy) x'
  have hwide : (O.under φ).wideP m Vbar x = (O.under ψ).wideP m Vbar x :=
    ZeroBetaGrid.wideP_congr_of_nonterminal hO.fits hζ hφ.1 hψ
      (fun y hy => hφψ y hy) x
  rw [hgrid, hwide]
  exact WideModel.gridP_error hW hvW hζ hξ hp hV h1 he hVb hn

/-- Under the same common near-constant-law hypothesis, long-term power has the fixed-grid bound
for every `β`.  Thus none of `a`, `s`, `v`, `b` or `t` is amplified by `pace m` in this regime. -/
theorem follows_L_error_of_nearConstant (hO : O.Ok) (hW : (O.under ψ).Ok)
    (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ O.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    (hnear : ∀ {x' x}, near x' x → x ∉ O.terminal → ψ x' = ψ x)
    (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ')
    (hφψ : ∀ y, y ∉ O.terminal → φ y = ψ y)
    (hφ'ψ : ∀ y, y ∉ O.terminal → φ' y = ψ y) (hn : near x' x) :
    |((O.under φ').gridHier r).metricL m (WideModel.gridBar Vbar)
      (WideModel.gridBarL VLbar) (WideModel.gridAt x') -
        (O.under φ).wideL m Vbar VLbar x| ≤
      e + O.rank x * (a + s + v / m.ζ + (b + v + 2 * t) / m.η) := by
  have hψ : IsBehaviour ψ := ⟨hW.robot_nonneg, hW.robot_sum⟩
  have hvW : (O.under ψ).Varies r near m.ωr a s v b t :=
    varies_under_nearConstant hψ hnear hv
  have hgrid : (O.under φ').gridVL m r Vbar VLbar x' =
      (O.under ψ).gridVL m r Vbar VLbar x' :=
    ActionIndependentGrid.gridVL_congr_of_nonterminal hO.fits hζ hp hv.keeps hφ'.1 hψ
      (fun y hy => hφ'ψ y hy) x'
  have hwide : (O.under φ).wideVL m Vbar VLbar x = (O.under ψ).wideVL m Vbar VLbar x :=
    wideVL_congr_later hO.fits hζ hφ.1 hψ x
      (fun y hy _ => hφψ y hy) (fun hy => hφψ x hy)
  change |levelL m.η ((O.under φ').gridVL m r Vbar VLbar x') -
    levelL m.η ((O.under φ).wideVL m Vbar VLbar x)| ≤ _
  rw [hgrid, hwide]
  exact WideModel.gridL_error hW hvW hζ hξ hη hp hωr hV h1 he hVb hVL h0 hVLb hn

end Metrics

end NearConstantGrid

end WideOpen

end SafeAgents
