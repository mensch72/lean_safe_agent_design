import Trial.Power.EndlessRec

/-!
# Trial: Endless plays: when long-term power is the only bounded solution of the note's recursion

* `Hierarchy.runsOn_iff`: **time runs on exactly if what stands at the cut does not matter in the
  end**: the difference between the values with 1 and with 0 at the cut goes to 0.
* `Hierarchy.Ends.runsOn`: time runs on where every play ends.
* `Hierarchy.Sound.runsOn_of_steps`: time runs on if for every rate there are a number `N` and a
  bound `q < 1` such that the mean of `e^(-ω D)` over the time `D` of the next `N` steps is at most
  `q` at every situation. So waits that take no time do no harm as long as they are few.
* `Hierarchy.LowSolves`, `Hierarchy.Sound.endLow_only`, `long_only`: **where time runs on, long-term
  power is read from the only bounded solution of the note's recursion**. For the count there is no
  such theorem: it is the least solution of its recursion (`EndlessRec.lean`), and it may be `∞`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Filter Topology WholeLow WholeMetric Endless
open scoped ENNReal

variable {H A Ar ι : Type} {St : ι → Type}

namespace Hierarchy

variable (Hy : Hierarchy ℝ RandTime H A Ar ι St)

/-! ### When time runs on -/

/-- Two values at the cut change the count of powerlessness by their difference times the discounted
weight of what is left.

* `H`, `A`, `Ar`, `ι`, `St`, `n`: the players, the players' actions, the robot's actions, the names
  of the models, the states of each model, the number of steps after which the play is cut
* `s`: the situation
* `Hy`: the hierarchy
* `low`: the lack of power now, for each number of steps left
* `tw`, `disc`: the weight of the present and the discount factor
* `VLbar`: the values at the edge
* `b`, `b'`: the two values at the cut

The result is the equation for every number of steps and every situation. -/
theorem cutLow_sub (low : ℕ → Sit ι St → ℝ) (tw disc : RandTime → ℝ) (VLbar : Sit ι St → ℝ)
    (b b' : ℝ) : ∀ (n : ℕ) (s : Sit ι St), Hy.cutLow low tw disc VLbar b n s -
      Hy.cutLow low tw disc VLbar b' n s = (b - b') * kPow (Hy.lowKern disc) n (fun _ => 1) s := by
  intro n
  induction n with
  | zero => exact fun s => (mul_one _).symm
  | succ n ih =>
    intro s
    show (_ + Meas.expect (Hy.lowKern disc s) _) - (_ + Meas.expect (Hy.lowKern disc s) _) =
      (b - b') * Meas.expect (Hy.lowKern disc s) (kPow (Hy.lowKern disc) n fun _ => 1)
    rw [add_sub_add_left_eq_sub, ← expect_mul_left]
    have h2 := Meas.expect_add_fun (Hy.lowKern disc s) (fun s =>
      (b - b') * kPow (Hy.lowKern disc) n (fun _ => 1) s) (Hy.cutLow low tw disc VLbar b' n)
    rw [← sub_eq_of_eq_add h2]
    refine congrArg (· - _) (Meas.expect_congr fun t _ => ?_)
    rw [← ih t, sub_add_cancel]

/-- **Time runs on exactly if the value at the cut does not matter in the end.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `low`: the lack of power now, for each number of steps left
* `tw`: the weight of the present
* `VLbar`: the values at the edge

The result is the equivalence: time runs on if and only if, for every positive rate, the values with
1 and with 0 at the cut come together as the number of steps grows. It holds for any data `low`,
`tw` and `VLbar`. -/
theorem runsOn_iff (low : ℕ → Sit ι St → ℝ) (tw : RandTime → ℝ) (VLbar : Sit ι St → ℝ) :
    Hy.RunsOn ↔ ∀ ω, 0 < ω → ∀ s, Tendsto (fun n =>
      Hy.cutLow low tw (RandTime.disc ω) VLbar 1 n s -
        Hy.cutLow low tw (RandTime.disc ω) VLbar 0 n s) atTop (𝓝 0) := by
  simp only [cutLow_sub, sub_zero, one_mul, RunsOn]

variable {Hy}

/-- Time runs on where every play ends.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `he`: `Hy.Ends`
* `Hy`: the hierarchy (implicit), with `he`: every play ends

The result is `Hierarchy.RunsOn`. -/
theorem Ends.runsOn (he : Hy.Ends) : Hy.RunsOn := by
  intro ω _ s
  have key : ∀ (n : ℕ) (s : Sit ι St), Hy.rank s < n →
      kPow (Hy.lowKern (RandTime.disc ω)) n (fun _ => (1 : ℝ)) s = 0 := by
    intro n
    induction n with
    | zero => exact fun s hs => absurd hs (Nat.not_lt_zero _)
    | succ n ih =>
      intro s hs
      show Meas.expect _ (kPow (Hy.lowKern (RandTime.disc ω)) n fun _ => (1 : ℝ)) = 0
      rw [Meas.expect_congr (g := fun _ => (0 : ℝ)) fun t ht => ih t ?_, expect_const, mul_zero]
      exact lt_of_lt_of_le (Hy.lowKern_rankDecreasing he.1.hand he.2 _ s t ht)
        (Nat.lt_succ_iff.1 hs)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Hy.rank s + 1)] with n hn
  exact (key n s (by omega)).symm

/-- Steps of a kernel add up.

* `X`: the states (implicit)
* `k`: the kernel
* `m`, `n`: the numbers of steps
* `v`: the function at the end

The result is the equation. -/
theorem kPow_add {X : Type} (k : Kern ℝ X X) (m n : ℕ) (v : X → ℝ) :
    kPow k (m + n) v = kPow k m (kPow k n v) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact funext fun x => congrArg (Meas.expect (k x)) ih

/-- **Time runs on if the next `N` steps take some time on average, by a common bound.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hs`: `Hy.Sound`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `h`: for every positive rate `ω` there are `N` and `q < 1` such that the mean of `e^(-ω D)` over
  the time of the next `N` steps, counted where the play has not ended, is at most `q` at every
  situation

The result is `Hierarchy.RunsOn`. -/
theorem Sound.runsOn_of_steps (hs : Hy.Sound) (h : ∀ ω, 0 < ω → ∃ (N : ℕ) (q : ℝ), q < 1 ∧
    ∀ s, kPow (Hy.lowKern (RandTime.disc ω)) N (fun _ => (1 : ℝ)) s ≤ q) : Hy.RunsOn := by
  intro ω hω s
  obtain ⟨N, q, hq, hN⟩ := h ω hω
  have hm := fun d => RandTime.disc_mem hω.le d
  have hk := hs.lowKern_subProb (fun d => (hm d).1.le) (fun d => (hm d).2)
  set k := Hy.lowKern (RandTime.disc ω)
  have h0 : ∀ n s, 0 ≤ kPow k n (fun _ => (1 : ℝ)) s := by
    intro n
    induction n with
    | zero => exact fun _ => zero_le_one
    | succ n ih => exact fun s => Meas.expect_nonneg (hk s).1 fun t _ => ih t
  have hmono : ∀ n {v w : Sit ι St → ℝ}, (∀ s, v s ≤ w s) → ∀ s, kPow k n v s ≤ kPow k n w s := by
    intro n
    induction n with
    | zero => exact fun h => h
    | succ n ih => exact fun h s => Meas.expect_mono (hk s).1 fun t _ => ih h t
  have h1 : ∀ s, kPow k 1 (fun _ => (1 : ℝ)) s ≤ 1 := fun s => by
    show Meas.expect (k s) (fun _ => (1 : ℝ)) ≤ 1
    rw [← Meas.mass_eq_expect]
    exact (hk s).2
  have hanti : ∀ s, Antitone fun n => kPow k n (fun _ => (1 : ℝ)) s := fun s =>
    antitone_nat_of_succ_le fun n => by
      show kPow k (n + 1) _ s ≤ _
      rw [kPow_add]
      exact hmono n h1 s
  have hq0 : 0 ≤ q := (h0 N s).trans (hN s)
  have hpow : ∀ j s, kPow k (N * j) (fun _ => (1 : ℝ)) s ≤ q ^ j := by
    intro j
    induction j with
    | zero => exact fun s => by rw [Nat.mul_zero, pow_zero]; exact le_rfl
    | succ j ih =>
      intro s
      have e : N * (j + 1) = N * j + N := by ring
      rw [e, kPow_add]
      refine (hmono (N * j) (w := fun _ => q * 1) (fun s => by rw [mul_one]; exact hN s) s).trans ?_
      have h2 : ∀ (m : ℕ) (s : Sit ι St), kPow k m (fun _ => q * 1) s =
          q * kPow k m (fun _ => (1 : ℝ)) s := by
        intro m
        induction m with
        | zero => exact fun _ => rfl
        | succ m im =>
          intro s
          exact (Meas.expect_congr fun t _ => im t).trans (expect_mul_left _ _ _)
      rw [h2, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (ih s) hq0
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exact absurd ((hN s).trans_lt hq) (lt_irrefl _)
    · exact h
  have h3 : Tendsto (fun n => q ^ (n / N)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).comp (Nat.tendsto_div_const_atTop hN0.ne')
  exact squeeze_zero (fun n => h0 n s) (fun n =>
    (hanti s (Nat.mul_div_le n N)).trans (hpow (n / N) s)) h3

/-! ### The recursion of long-term power -/

end Hierarchy

/-- **The note's recursion for long-term power**, written for the count of powerlessness `w = 2^(-η
L)`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `η`, `κ`, `ω`: the exponent, the unit and the discount rate
* `P`: the power of all now, possibly `∞`
* `Lbar`: long-term power at the edge
* `w`: the function

The result is a proposition, the conjunction of the fields. -/
structure Hierarchy.LowSolves (Hy : Hierarchy ℝ RandTime H A Ar ι St) (η κ ω : ℝ)
    (P : Sit ι St → EReal) (Lbar w : Sit ι St → ℝ) : Prop where
  /-- at a hand-over it is the mean -/
  hand : ∀ s μ, Hy.hand s = some μ → w s = Meas.expect μ w
  /-- at the edge it is given -/
  edge : ∀ s, Hy.hand s = none → Hy.atEdge s = true → w s = lowOf η (Lbar s)
  /-- elsewhere it is the lack of power now until the next move, and what comes then -/
  move : ∀ (ix : Σ i, St i) (up : Sit ι St), Hy.hand (ix :: up) = none →
    (Hy.model ix.1).terminal ix.2 = false →
      w (ix :: up) = Meas.expect ((Hy.model ix.1).moveLaw ix.2) fun m =>
        (lack η (P (ix :: up))).toReal * (κ * (1 - RandTime.disc ω m.1)) +
          RandTime.disc ω m.1 * w ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)

variable {Hy : Hierarchy ℝ RandTime H A Ar ι St}

/-- The recursion says that one step does not change the function.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy (implicit)
* `η`, `κ`, `ω`: the exponent, the unit and the discount rate (implicit)
* `P`, `Lbar`, `w`: the power of all now, long-term power at the edge and the function (implicit)

The result is the equivalence. -/
theorem Hierarchy.lowSolves_iff {η κ ω : ℝ} {P : Sit ι St → EReal} {Lbar w : Sit ι St → ℝ} :
    Hy.LowSolves η κ ω P Lbar w ↔ ∀ s, w s = Hy.lowStep (fun s => (lack η (P s)).toReal)
      (fun d => κ * (1 - RandTime.disc ω d)) (RandTime.disc ω) (fun s => lowOf η (Lbar s)) w s := by
  constructor
  · intro h s
    cases hμ : Hy.hand s with
    | some μ =>
      rw [Hy.lowStep_hand _ _ _ _ _ hμ]
      exact h.hand s μ hμ
    | none =>
      cases hE : Hy.atEdge s with
      | true =>
        rw [Hy.lowStep_edge _ _ _ _ _ hμ hE]
        exact h.edge s hμ hE
      | false =>
        rcases s with _ | ⟨ix, up⟩
        · exact absurd hE (by simp [Hierarchy.atEdge])
        · rw [Hy.lowStep_move _ _ _ _ _ hμ hE]
          exact h.move ix up hμ hE
  · intro h
    refine ⟨fun s μ hμ => ?_, fun s hh he => ?_, fun ix up hh ht => ?_⟩
    · have := h s
      rwa [Hy.lowStep_hand _ _ _ _ _ hμ] at this
    · have := h s
      rwa [Hy.lowStep_edge _ _ _ _ _ hh he] at this
    · have := h (ix :: up)
      rwa [Hy.lowStep_move _ _ _ _ _ hh ht] at this

/-- **Where time runs on, the count of powerlessness is the only bounded solution of its
recursion.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hs`, `hη`, `hκ`, `hω`: `Hy.Sound`; `0 ≤ η`; `0 ≤ κ`; `0 < ω`
* `hP`, `hB`: `∀ (s : Sit ι St), (Endless.lack η (P s)).toReal ≤ C`; `∀ (s : Sit ι St), B ≤ Lbar s`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `hr`: time runs on
* `η`, `κ`, `ω`: the exponent, the unit and the rate (implicit), with `hη`, `hκ`: they are not
  negative, and `hω`: the rate is positive
* `P`, `Lbar`: the power of all now and long-term power at the edge (implicit)
* `C`, `B`: bounds (implicit), with `hP`: the lack of power now is at most `C`, and `hB`: long-term
  power at the edge is at least `B`

The result is that the count of powerlessness is finite, that it solves the recursion, and that
every bounded function that solves it is equal to it. -/
theorem Hierarchy.Sound.endLow_only (hs : Hy.Sound) (hr : Hy.RunsOn) {η κ ω : ℝ} (hη : 0 ≤ η)
    (hκ : 0 ≤ κ) (hω : 0 < ω) {P : Sit ι St → EReal} {Lbar : Sit ι St → ℝ} {C B : ℝ}
    (hP : ∀ s, (lack η (P s)).toReal ≤ C) (hB : ∀ s, B ≤ Lbar s) :
    (∀ s, Hy.endLow η κ ω P Lbar s ≠ ⊤) ∧
      Hy.LowSolves η κ ω P Lbar (fun s => (Hy.endLow η κ ω P Lbar s).toReal) ∧
      ∀ w : Sit ι St → ℝ, Hy.LowSolves η κ ω P Lbar w → (∃ R, ∀ s, |w s| ≤ R) →
        ∀ s, w s = (Hy.endLow η κ ω P Lbar s).toReal := by
  have hm := fun d => RandTime.disc_mem hω.le d
  have hk := hs.lowKern_subProb (fun d => (hm d).1.le) (fun d => (hm d).2)
  set low₀ : Sit ι St → ℝ := fun s => (lack η (P s)).toReal with hlow
  set tw : RandTime → ℝ := fun d => κ * (1 - RandTime.disc ω d) with htw
  set u := Hy.cutLow (fun _ => low₀) tw (RandTime.disc ω) (fun s => lowOf η (Lbar s)) 0 with hu
  set C' := max (κ * C) (lowOf η B)
  have hC' : 0 ≤ C' := (lowOf_pos _ _).le.trans (le_max_right _ _)
  have hb := hs.cutLow_mem (low := fun _ => low₀) (VLbar := fun s => lowOf η (Lbar s))
    (fun d => (hm d).1.le) (fun d => (hm d).2) hκ (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ s => (mul_le_mul_of_nonneg_left (hP s) hκ).trans (le_max_left _ (lowOf η B)))
    (fun _ => (lowOf_pos _ _).le)
    (fun s => (Real.rpow_le_rpow_of_exponent_le one_le_two
      (neg_le_neg (mul_le_mul_of_nonneg_left (hB s) hη))).trans (le_max_right _ _)) le_rfl hC'
  have hmono : ∀ s, Monotone fun n => u n s := fun s =>
    iter_mono (fun s => (hk s).1) (fun _ _ => rfl) (fun s => (hb 1 s).1) s
  have hfin : ∀ s, Hy.endLow η κ ω P Lbar s ≠ ⊤ := fun s =>
    ((iSup_le fun n => ENNReal.ofReal_le_ofReal (hb n s).2).trans_lt ENNReal.ofReal_lt_top).ne
  have hlim : ∀ s, Tendsto (fun n => u n s) atTop (𝓝 (Hy.endLow η κ ω P Lbar s).toReal) :=
    fun s => ((ENNReal.tendsto_toReal (hfin s)).comp (tendsto_atTop_iSup fun i j hij =>
      ENNReal.ofReal_le_ofReal (hmono s hij))).congr fun n => ENNReal.toReal_ofReal (hb n s).1
  refine ⟨hfin, Hierarchy.lowSolves_iff.2 fun s => ?_, fun w hw ⟨R, hR⟩ s => ?_⟩
  · refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hlim s)) ?_
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun t _ => (hlim t).const_mul _)
  · have hw' := Hierarchy.lowSolves_iff.1 hw
    have he : Tendsto (fun n => u n s - w s) atTop (𝓝 0) := by
      refine tendsto_zero_of_bounded (k := Hy.lowKern (RandTime.disc ω)) (δ := fun _ _ => 0)
        (e := fun n s => u n s - w s) (fun s => (hk s).1) (fun s => (hk s).2) (hr ω hω)
        (fun _ => tendsto_const_nhds) (fun n s => ?_) (C := C' + R) (fun n s => ?_) s
      · rw [hw' s, zero_add]
        show (_ + Meas.expect _ (u n)) - (_ + Meas.expect _ w) = _
        rw [add_sub_add_left_eq_sub]
        have h2 := Meas.expect_add_fun (Hy.lowKern (RandTime.disc ω) s) (fun s => u n s - w s) w
        simp only [sub_add_cancel] at h2
        exact sub_eq_of_eq_add h2
      · have h1 := hb n s
        have h2 := abs_le.1 (hR s)
        exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have h1 := (hlim s).sub_const (w s)
    exact (sub_eq_zero.1 (tendsto_nhds_unique h1 he)).symm

/-- **Long-term power where time runs on**: `-(1/η) log₂` of the only bounded solution of the note's
recursion.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hs`, `hV`, `hn`, `hp`: `Hy.Sound`; `∀ (h : H) (s : Sit ι St), 1 ≤ Vbar h s`; `n.Ok`; `0 < p₀`
* `hB`, `hb`: `∀ (s : Sit ι St), B ≤ Lbar s`; `∃ R, ∀ (s : Sit ι St), |w s| ≤ R`
* `hw`: `Hy.LowSolves n.η n.κ n.ωr ((endlessMetric n p₀).P H ι St Hy Vbar) Lbar w`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `hr`: time runs on
* `Vbar`: the counts at the edge (implicit), with `hV`: they are at least 1
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `Lbar`, `B`: long-term power at the edge and a number (implicit), with `hB`: it is at least this
  number
* `w`: a function (implicit), with `hw`: it solves the recursion with the power of all of the note's
  metric, and `hb`: it is bounded
* `s`: the situation

The result is the equation. -/
theorem long_only [Fintype H] [Nonempty H] (hs : Hy.Sound) (hr : Hy.RunsOn)
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) {n : Numbers} (hn : n.Ok) {p₀ : ℝ}
    (hp : 0 < p₀) {Lbar : Sit ι St → ℝ} {B : ℝ} (hB : ∀ s, B ≤ Lbar s) {w : Sit ι St → ℝ}
    (hw : Hy.LowSolves n.η n.κ n.ωr ((endlessMetric n p₀).P H ι St Hy Vbar) Lbar w)
    (hb : ∃ R, ∀ s, |w s| ≤ R) (s : Sit ι St) :
    (endlessMetric n p₀).L H ι St Hy Vbar Lbar s = bits (-(1 / n.η)) (ENNReal.ofReal (w s)) := by
  obtain ⟨h1, -, h3⟩ := hs.endLow_only hr hn.η_pos.le hn.κ_pos.le hn.ωr_pos
    (fun s => ENNReal.toReal_le_of_le_ofReal (lowOf_pos _ _).le (lack_power_le hs hV hn hp s)) hB
  rw [h3 w hw hb s, ENNReal.ofReal_toReal (h1 s)]
  rfl

end SafeAgents
