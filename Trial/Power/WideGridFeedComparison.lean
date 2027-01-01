import Trial.Power.WideOwnError

namespace SafeAgents.Rough

/-- Increasing the per-move factor and the per-move additive error cannot decrease `feed`. -/
theorem feed_one_le_feed_of_one_le {θ D S e : ℝ} (hθ : 1 ≤ θ) (hD : 0 ≤ D)
    (hDS : D ≤ S) (he : 0 ≤ e) (n : ℕ) :
    feed 1 D e n ≤ feed θ S e n := by
  have hθ0 : 0 ≤ θ := zero_le_one.trans hθ
  have hS : 0 ≤ S := hD.trans hDS
  induction n with
  | zero => simp [feed_zero]
  | succ n ih =>
      rw [feed_succ, feed_succ]
      have hn : 0 ≤ feed θ S e n := feed_nonneg hθ0 hS he n
      have hθn : feed θ S e n ≤ θ * feed θ S e n := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hθ) hn]
      simp only [one_mul]
      linarith

/-- With positive feedback, the no-feedback bound is strictly smaller from horizon two onward,
provided the terminal plus one-step error is positive. -/
theorem feed_one_lt_feed_of_one_lt {θ D S e : ℝ} (hθ : 1 < θ) (hD : 0 ≤ D)
    (hDS : D ≤ S) (he : 0 ≤ e) (hpos : 0 < e + D) (n : ℕ) :
    feed 1 D e (n + 2) < feed θ S e (n + 2) := by
  have hθ1 : 1 ≤ θ := hθ.le
  have hθ0 : 0 ≤ θ := zero_le_one.trans hθ1
  have hS : 0 ≤ S := hD.trans hDS
  have hle : ∀ k, feed 1 D e k ≤ feed θ S e k :=
    fun k => feed_one_le_feed_of_one_le hθ1 hD hDS he k
  have hpos1 : 0 < feed 1 D e 1 := by
    rw [feed_succ, feed_zero]
    simpa [add_comm] using hpos
  have hbase : feed 1 D e 2 < feed θ S e 2 := by
    rw [show 2 = 1 + 1 by omega, feed_succ 1 D e 1, feed_succ θ S e 1]
    have hstrict : feed 1 D e 1 < θ * feed 1 D e 1 := by
      simpa using mul_lt_mul_of_pos_right hθ hpos1
    have hmul : θ * feed 1 D e 1 ≤ θ * feed θ S e 1 :=
      mul_le_mul_of_nonneg_left (hle 1) hθ0
    have hn1 : 0 ≤ feed θ S e 1 := feed_nonneg hθ0 hS he 1
    have hθn : feed θ S e 1 ≤ θ * feed θ S e 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) hn1]
    simp only [one_mul]
    linarith
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
      rw [show Nat.succ n + 2 = (n + 2) + 1 by omega,
        feed_succ 1 D e (n + 2), feed_succ θ S e (n + 2)]
      have hn : 0 ≤ feed θ S e (n + 2) := feed_nonneg hθ0 hS he (n + 2)
      have hθn : feed θ S e (n + 2) ≤ θ * feed θ S e (n + 2) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) hn]
      simp only [one_mul]
      linarith

/-- The strict comparison at every horizon at least two. -/
theorem feed_one_lt_feed_of_one_lt_of_two_le {θ D S e : ℝ} (hθ : 1 < θ) (hD : 0 ≤ D)
    (hDS : D ≤ S) (he : 0 ≤ e) (hpos : 0 < e + D) {n : ℕ} (hn : 2 ≤ n) :
    feed 1 D e n < feed θ S e n := by
  have hdecomp : n = (n - 2) + 2 := by omega
  rw [hdecomp]
  exact feed_one_lt_feed_of_one_lt hθ hD hDS he hpos (n - 2)

end SafeAgents.Rough
