import Trial.Power.EndlessKernels
import Trial.Power.RandMetricSure

/-!
# Trial: the power of all where counts may be infinite, and the limit of long-term power

* `powerAll`: `-(1/ξ) log₂ ∑_h ω_h 2^(-ξ I_h)` for powers `I_h` that may be `∞`; it is continuous in
  them (`tendsto_powerAll`) and agrees with `levelP` for real powers (`powerAll_coe`). A player
  with the power `∞` adds nothing to the sum, so the power of all is `∞` only if every player has
  the power `∞`.
* `lowOf_levelP_le`: nobody has less than no power, so the lack of power of all is bounded by a
  number that depends on the numbers of humans only.
* `Sound.tendsto_cutLow`: **where the discounted weight of what is left goes to 0, the count of
  powerlessness of the cut plays has a limit, and what stands at the cut does not matter**.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Filter Topology WholeLow Endless
open scoped ENNReal

namespace Endless

/-! ### The power of all, with the values `±∞` -/

/-- **The power of all players**, `-(1/ξ) log₂ ∑_h ω_h 2^(-ξ I_h)`, for powers that may be `∞`.

* `[Fintype H]`: `H` is finite
* `H`: the players (implicit)
* `ξ`: the exponent
* `ω`: the numbers of humans
* `x`: the powers of the players, `I_h`

The result is an extended real. -/
noncomputable def powerAll {H : Type} [Fintype H] (ξ : ℝ) (ω : H → ℝ) (x : H → EReal) : EReal :=
  bits (-(1 / ξ)) (∑ h, ENNReal.ofReal (ω h) * lack ξ (x h))

/-- The power of all is continuous in the powers of the players.

* `[Fintype H]`: `H` is finite
* `h`: `∀ (i : H), Filter.Tendsto (fun n ↦ x n i) Filter.atTop (nhds (y i))`
* `H`: the players (implicit)
* `ξ`, `ω`: the exponent and the numbers of humans
* `x`, `y`: a sequence of powers and its limit (implicit), with `h`: each player's power converges

The result is the limit of the power of all. -/
theorem tendsto_powerAll {H : Type} [Fintype H] (ξ : ℝ) (ω : H → ℝ) {x : ℕ → H → EReal}
    {y : H → EReal} (h : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i))) :
    Tendsto (fun n => powerAll ξ ω (x n)) atTop (𝓝 (powerAll ξ ω y)) := by
  refine ((continuous_bits _).tendsto _).comp (tendsto_finsetSum _ fun i _ => ?_)
  exact ENNReal.Tendsto.const_mul (((continuous_lack ξ).tendsto _).comp (h i))
    (Or.inr ENNReal.ofReal_ne_top)

/-- For real powers this is the power of all of the note.

* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hω`: `∀ (h : H), 0 < ω h`
* `H`: the players (implicit)
* `ξ`: the exponent
* `ω`: the numbers of humans (implicit), with `hω`: they are positive
* `I`: the powers

The result is the equation. -/
theorem powerAll_coe {H : Type} [Fintype H] [Nonempty H] (ξ : ℝ) {ω : H → ℝ} (hω : ∀ h, 0 < ω h)
    (I : H → ℝ) : powerAll ξ ω (fun h => (I h : EReal)) = (levelP ξ ω I : EReal) := by
  have h1 : ∑ h, ENNReal.ofReal (ω h) * lack ξ (I h : EReal) =
      ENNReal.ofReal (∑ h, ω h * lowOf ξ (I h)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun h _ => mul_nonneg (hω h).le (lowOf_pos ξ _).le]
    exact Finset.sum_congr rfl fun h _ => by rw [lack_coe, ENNReal.ofReal_mul (hω h).le]
  rw [powerAll, h1, bits_ofReal]
  · rfl
  · exact Finset.sum_pos (fun h _ => mul_pos (hω h) (lowOf_pos ξ _)) Finset.univ_nonempty

/-- For a positive real count, the power of a player is that of the note.

* `hv`: `0 < v`
* `ζ`: the exponent
* `v`: the count (implicit), with `hv`: it is positive

The result is the equation. -/
theorem bits_levelI (ζ : ℝ) {v : ℝ} (hv : 0 < v) :
    bits (1 / ζ) (ENNReal.ofReal v) = (levelI ζ v : EReal) := bits_ofReal _ hv

/-- For a positive real count of powerlessness, long-term power is that of the note.

* `hv`: `0 < v`
* `η`: the exponent
* `v`: the count of powerlessness (implicit), with `hv`: it is positive

The result is the equation. -/
theorem bits_levelL (η : ℝ) {v : ℝ} (hv : 0 < v) :
    bits (-(1 / η)) (ENNReal.ofReal v) = (levelL η v : EReal) := bits_ofReal _ hv

/-- **The lack of power of all is bounded**: it is largest if nobody has any power.

* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hξ`, `hη`, `hω`, `hI`: `0 < ξ`; `0 < η`; `∀ (h : H), 0 < ω h`; `∀ (h : H), 0 ≤ I h`
* `H`: the players (implicit)
* `ξ`, `η`: the exponents (implicit), with `hξ`, `hη`: they are positive
* `ω`: the numbers of humans (implicit), with `hω`: they are positive
* `I`: the powers (implicit), with `hI`: they are not negative

The result is the inequality. -/
theorem lowOf_levelP_le {H : Type} [Fintype H] [Nonempty H] {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    {ω : H → ℝ} (hω : ∀ h, 0 < ω h) {I : H → ℝ} (hI : ∀ h, 0 ≤ I h) :
    lowOf η (levelP ξ ω I) ≤ lowOf η (0 - 1 / ξ * Real.logb 2 (∑ h, ω h)) := by
  have h := le_levelP hξ (fun h => (hω h).le) (Finset.sum_pos (fun h _ => hω h)
    Finset.univ_nonempty) hI
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (mul_le_mul_of_nonneg_left h hη.le))

end Endless

variable {D H A Ar ι : Type} {St : ι → Type}

namespace Hierarchy

variable {Hy : Hierarchy ℝ D H A Ar ι St}

/-! ### Long-term power of cut plays -/

/-- A step of the recursion for the count of powerlessness stays between 0 and a common bound `C`.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hs`, `hd`, `hd1`, `hκ`: `Hy.Sound`; `∀ (d : D), 0 ≤ disc d`; `∀ (d : D), disc d ≤ 1`; `0 ≤ κ`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `disc`: the discount factor of a time (implicit), with `hd`, `hd1`: it lies between 0 and 1
* `κ`, `C`: the unit of long-term power and the bound (implicit), with `hκ`: the unit is not
  negative
* `low`, `VLbar`, `w`: the lack of power now, the values at the edge and the values after the step
  (implicit)
* `h0`, `hC`: the lack of power now is not negative, and `κ` times it is at most `C`
* `hb0`, `hb`, `hw`: the values at the edge and after the step lie between 0 and `C`
* `s`: the situation

The result is these two bounds. -/
theorem Sound.lowStep_mem (hs : Hy.Sound) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d)
    (hd1 : ∀ d, disc d ≤ 1) {κ C : ℝ} (hκ : 0 ≤ κ) {low VLbar w : Sit ι St → ℝ}
    (h0 : ∀ s, 0 ≤ low s) (hC : ∀ s, κ * low s ≤ C) (hb0 : ∀ s, 0 ≤ VLbar s)
    (hb : ∀ s, VLbar s ≤ C) (hw : ∀ s, 0 ≤ w s ∧ w s ≤ C) (s : Sit ι St) :
    0 ≤ Hy.lowStep low (fun d => κ * (1 - disc d)) disc VLbar w s ∧
      Hy.lowStep low (fun d => κ * (1 - disc d)) disc VLbar w s ≤ C := by
  cases hμ : Hy.hand s with
  | some μ =>
    have hp := hs.hand_prob hμ
    rw [lowStep_hand _ _ _ _ _ _ hμ]
    refine ⟨Meas.expect_nonneg hp.1 fun t _ => (hw t).1, ?_⟩
    refine (Meas.expect_mono hp.1 fun t _ => (hw t).2).trans_eq ?_
    rw [expect_const, hp.2, one_mul]
  | none =>
    cases he : Hy.atEdge s with
    | true =>
      rw [lowStep_edge _ _ _ _ _ _ hμ he]
      exact ⟨hb0 s, hb s⟩
    | false =>
      rcases s with _ | ⟨⟨i, x⟩, up⟩
      · exact absurd he (by simp [atEdge])
      · have ht : (Hy.model i).terminal x = false := he
        have hp := (hs.model i).move_prob x ht
        rw [lowStep_move _ _ _ _ _ _ hμ ht]
        refine ⟨Meas.expect_nonneg hp.1 fun m _ => ?_, ?_⟩
        · exact add_nonneg (mul_nonneg (h0 _) (mul_nonneg hκ (sub_nonneg.2 (hd1 _))))
            (mul_nonneg (hd _) (hw _).1)
        · refine (Meas.expect_mono (g := fun _ => C) hp.1 fun m _ => ?_).trans_eq ?_
          · have h1 := mul_le_mul_of_nonneg_right (hC (⟨i, x⟩ :: up)) (sub_nonneg.2 (hd1 m.1))
            have h2 := mul_le_mul_of_nonneg_left (hw (⟨i, m.2⟩ :: up)).2 (hd m.1)
            calc _ = κ * low (⟨i, x⟩ :: up) * (1 - disc m.1) +
                  disc m.1 * w (⟨i, m.2⟩ :: up) := by ring
              _ ≤ C * (1 - disc m.1) + disc m.1 * C := add_le_add h1 h2
              _ = C := by ring
          · rw [expect_const, hp.2, one_mul]

/-- The count of powerlessness of cut plays stays between 0 and a common bound `C`.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `n`: the durations of moves, the players, the players' actions,
  the robot's actions, the names of the models, the states of each model, the number of steps after
  which the play is cut
* `s`: the situation
* `hs`, `hd`, `hd1`, `hκ`: `Hy.Sound`; `∀ (d : D), 0 ≤ disc d`; `∀ (d : D), disc d ≤ 1`; `0 ≤ κ`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `disc`: the discount factor of a time (implicit), with `hd`, `hd1`: it lies between 0 and 1
* `κ`, `C`, `b`: the unit of long-term power, the bound and the value at the cut (implicit), with
  `hκ`: the unit is not negative
* `low`, `VLbar`: the lack of power now for each number of steps left, and the values at the edge
  (implicit)
* `h0`, `hC`: the lack of power now is not negative, and `κ` times it is at most `C`
* `hb0`, `hb`, `hb1`, `hb2`: the values at the edge and at the cut lie between 0 and `C`

The result is these two bounds for every number of steps and every situation. -/
theorem Sound.cutLow_mem (hs : Hy.Sound) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d)
    (hd1 : ∀ d, disc d ≤ 1) {κ C b : ℝ} (hκ : 0 ≤ κ) {low : ℕ → Sit ι St → ℝ}
    {VLbar : Sit ι St → ℝ} (h0 : ∀ n s, 0 ≤ low n s) (hC : ∀ n s, κ * low n s ≤ C)
    (hb0 : ∀ s, 0 ≤ VLbar s) (hb : ∀ s, VLbar s ≤ C) (hb1 : 0 ≤ b) (hb2 : b ≤ C) :
    ∀ n s, 0 ≤ Hy.cutLow low (fun d => κ * (1 - disc d)) disc VLbar b n s ∧
      Hy.cutLow low (fun d => κ * (1 - disc d)) disc VLbar b n s ≤ C := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨hb1, hb2⟩
  | succ n ih => exact hs.lowStep_mem hd hd1 hκ (h0 _) (hC _) hb0 hb ih

/-- **The count of powerlessness of the cut plays has a limit that does not depend on the value at
the cut**, if the discounted weight of what is left after `n` steps goes to 0.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hs`, `hd`, `hd1`, `hκ`: `Hy.Sound`; `∀ (d : D), 0 ≤ disc d`; `∀ (d : D), disc d ≤ 1`; `0 ≤ κ`
* `hl`: `∀ (s : Sit ι St), Filter.Tendsto (fun n ↦ low n s) Filter.atTop (nhds (low₀ s))`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `disc`: the discount factor of a time (implicit), with `hd`, `hd1`: it lies between 0 and 1
* `hr`: the total weight of `n` steps goes to 0 at every situation
* `κ`, `C`, `b`: the unit of long-term power, a bound and the value at the cut (implicit), with
  `hκ`: the unit is not negative
* `low`, `low₀`, `VLbar`: the lack of power now for each number of steps left, its limit, and the
  values at the edge (implicit), with `hl`: that limit
* `h0`, `hC`: the lack of power now is not negative, and `κ` times it is at most `C`
* `hb0`, `hb`, `hb1`, `hb2`: the values at the edge and at the cut lie between 0 and `C`
* `s`: the situation

The result is the limit; it is the supremum over all numbers of steps of the values with 0 at the
cut and with the limit of the lack of power now. -/
theorem Sound.tendsto_cutLow (hs : Hy.Sound) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d)
    (hd1 : ∀ d, disc d ≤ 1)
    (hr : ∀ s, Tendsto (fun n => kPow (Hy.lowKern disc) n (fun _ => (1 : ℝ)) s) atTop (𝓝 0))
    {κ C b : ℝ} (hκ : 0 ≤ κ) {low : ℕ → Sit ι St → ℝ} {low₀ VLbar : Sit ι St → ℝ}
    (hl : ∀ s, Tendsto (fun n => low n s) atTop (𝓝 (low₀ s)))
    (h0 : ∀ n s, 0 ≤ low n s) (hC : ∀ n s, κ * low n s ≤ C)
    (hb0 : ∀ s, 0 ≤ VLbar s) (hb : ∀ s, VLbar s ≤ C) (hb1 : 0 ≤ b) (hb2 : b ≤ C) (s : Sit ι St) :
    Tendsto (fun n => ENNReal.ofReal
      (Hy.cutLow low (fun d => κ * (1 - disc d)) disc VLbar b n s)) atTop
      (𝓝 (⨆ n, ENNReal.ofReal
        (Hy.cutLow (fun _ => low₀) (fun d => κ * (1 - disc d)) disc VLbar 0 n s))) := by
  have hC0 : 0 ≤ C := hb1.trans hb2
  have h0' : ∀ s, 0 ≤ low₀ s := fun s => ge_of_tendsto' (hl s) fun n => h0 n s
  have hC' : ∀ s, κ * low₀ s ≤ C := fun s => le_of_tendsto' ((hl s).const_mul κ) fun n => hC n s
  set tw : D → ℝ := fun d => κ * (1 - disc d) with htw
  have hw := hs.cutLow_mem hd hd1 hκ h0 hC hb0 hb hb1 hb2
  have hu := hs.cutLow_mem (low := fun _ => low₀) hd hd1 hκ (fun _ => h0') (fun _ => hC') hb0 hb
    le_rfl hC0
  have hk := hs.lowKern_subProb hd hd1
  have hm : ∀ s, Monotone fun n => Hy.cutLow (fun _ => low₀) tw disc VLbar 0 n s := fun s =>
    iter_mono (fun s => (hk s).1) (fun _ _ => rfl) (fun s => (hu 1 s).1) s
  have hsup : Tendsto (fun n => ENNReal.ofReal (Hy.cutLow (fun _ => low₀) tw disc VLbar 0 n s))
      atTop (𝓝 (⨆ n, ENNReal.ofReal (Hy.cutLow (fun _ => low₀) tw disc VLbar 0 n s))) :=
    tendsto_atTop_iSup fun i j hij => ENNReal.ofReal_le_ofReal (hm s hij)
  have hfin : (⨆ n, ENNReal.ofReal (Hy.cutLow (fun _ => low₀) tw disc VLbar 0 n s)) ≠ ⊤ :=
    ((iSup_le fun n => ENNReal.ofReal_le_ofReal (hu n s).2).trans_lt ENNReal.ofReal_lt_top).ne
  have hreal := (ENNReal.tendsto_toReal hfin).comp hsup
  have he : Tendsto (fun n => Hy.cutLow low tw disc VLbar b n s -
      Hy.cutLow (fun _ => low₀) tw disc VLbar 0 n s) atTop (𝓝 0) := by
    refine tendsto_zero_of_bounded (k := Hy.lowKern disc)
      (δ := fun n s => Hy.lowConst (low (n + 1)) tw VLbar s - Hy.lowConst low₀ tw VLbar s)
      (e := fun n s => Hy.cutLow low tw disc VLbar b n s -
        Hy.cutLow (fun _ => low₀) tw disc VLbar 0 n s)
      (fun s => (hk s).1) (fun s => (hk s).2) hr (fun s => ?_) (fun n s => ?_) (C := C)
      (fun n s => ?_) s
    · have h1 : Tendsto (fun n => Hy.lowConst (low (n + 1)) tw VLbar s) atTop
          (𝓝 (Hy.lowConst low₀ tw VLbar s)) := by
        unfold lowConst
        split_ifs
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
        · exact ((tendsto_add_atTop_iff_nat 1).2 (hl s)).mul_const _
      have := h1.sub_const (Hy.lowConst low₀ tw VLbar s)
      rwa [sub_self] at this
    · show (Hy.lowConst (low (n + 1)) tw VLbar s + Meas.expect (Hy.lowKern disc s) _) -
        (Hy.lowConst low₀ tw VLbar s + Meas.expect (Hy.lowKern disc s) _) = _
      have h1 : Meas.expect (Hy.lowKern disc s) (fun s => Hy.cutLow low tw disc VLbar b n s -
          Hy.cutLow (fun _ => low₀) tw disc VLbar 0 n s) =
          Meas.expect (Hy.lowKern disc s) (Hy.cutLow low tw disc VLbar b n) -
            Meas.expect (Hy.lowKern disc s) (Hy.cutLow (fun _ => low₀) tw disc VLbar 0 n) := by
        have h2 := Meas.expect_add_fun (Hy.lowKern disc s) (fun s =>
          Hy.cutLow low tw disc VLbar b n s - Hy.cutLow (fun _ => low₀) tw disc VLbar 0 n s)
          (Hy.cutLow (fun _ => low₀) tw disc VLbar 0 n)
        simp only [sub_add_cancel] at h2
        exact (sub_eq_of_eq_add h2).symm
      rw [h1]
      ring
    · have h1 := hw n s
      have h2 := hu n s
      exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hsum := he.add hreal
  rw [zero_add] at hsum
  have h3 := ENNReal.tendsto_ofReal hsum
  rw [ENNReal.ofReal_toReal hfin] at h3
  refine h3.congr fun n => ?_
  show ENNReal.ofReal (_ - _ + (ENNReal.ofReal _).toReal) = _
  rw [ENNReal.toReal_ofReal (hu n s).1, sub_add_cancel]

end Hierarchy

end SafeAgents
