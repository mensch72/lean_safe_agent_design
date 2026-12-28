import Trial.Rules.HierBirthsReal

/-!
# The promise for long-term power with a critical level

With a critical level `c` a person who lives adds his or her lack of power, less the lack of
somebody with the level `c`. So the birth of somebody with more power than `c` makes the whole
better, and the lack of all in one situation can be negative. Here any number that depends on the
situation is taken off the lack of power in this situation, as a credit.

* `OpenHier.Tally.credit`, `OpenHier.realNet`: the lack of power over time less the credit, under
  the default plan and for what the robot will really do. **`OpenHier.planned_level`**: for `η = ξ`
  a critical level is such a credit. (For `η ≠ ξ` one would need powers of negative numbers.)
* **`OpenHier.KeepsLot.net_le`**: if the robot pays for its lotteries as in
  `Trial/Rules/HierBirthsReal.lean`, the net lack over time for what it will really do is at most
  the one under the plan, plus the allowance, plus `((1 - δ) ^ (-(η / ζ)) - 1) * W / ω`. Here `δ` is
  the greatest allowance of a person, `W` the greatest lack of power in one situation, and `ω` the
  rate of the discount.

The last term is a number and not a share of the net lack, since the net lack can be 0 or negative.
It is small if the allowances of the persons are small.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

open WholeLow (lowOf lowOf_pos)

namespace OpenHier

variable {H A Ar ι M : Type} {St : ι → Type}

/-- **What is added up under the default plan, less a credit**: the lack of power in each situation,
less a number that depends on the situation, discounted.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy of models
* `w`: the weight of each person in each situation, not negative
* `off`: the credit in each situation
* `len`: how long the last situation counts
* `d`: the default plan; it is on the menu

The result says how costs are added up. -/
noncomputable def Tally.credit [Fintype H] (N : OpenHier H A Ar ι St) (w : Sit ι St → H → ℝ)
    (off len : Sit ι St → ℝ) (d : Sit ι St → Ar) : Tally ι St Ar where
  during s _ D := (N.lackBy (w s) (fun h => N.V (keepTo d) h s) - off s) * stayExp N.par.ωr D
  fade D := expFactor N.par.ωr D
  atEnd s := (N.lackBy (w s) (fun h => N.edgeV h s) - off s) * len s

/-- **The lack of power over time, less a credit, for what the robot will really do.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy of models
* `w`: the weight of each person in each situation, not negative
* `off`: the credit in each situation
* `len`: how long the last situation counts
* `up`: how the memory changes after a situation
* `q`: the lottery for each content of the memory and each situation

The result is a number. -/
noncomputable def realNet [Fintype H] (N : OpenHier H A Ar ι St) (w : Sit ι St → H → ℝ)
    (off len : Sit ι St → ℝ) (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ) :
    Sit ι St → M → ℝ :=
  N.along up (fun s => (N.lackBy (w s) (fun h => N.edgeV h s) - off s) * len s)
    fun m s v => N.lackStep (q m s) (N.lackBy (w s) (fun h => N.realV up q h s m) - off s) s v

variable {N : OpenHier H A Ar ι St} {up : M → Sit ι St → M} {q : M → Sit ι St → Ar → ℝ}

/-- **A bound for the lack over time**: if the lack in each situation is at most `W`, the lack over
time is at most `W / ω`.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the lottery for each content of the memory and each situation (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `w`: the weight of each person in each situation, not negative (implicit)
* `len`, `hl`: how long the last situation counts, at most `1 / ω`
* `d`: the default plan; it is on the menu (implicit)
* `I`: which contents of the memory are admissible (implicit)
* `hq`: the robot chooses by lotteries over its menu
* `hI`: the memory stays admissible
* `W`, `hW`, `h1`, `h2`: a number, not negative, that is at least the lack in each situation, and at
  each end
* `s`: the situation
* `m`: the content of the memory now, an admissible one

The result is an inequality. -/
theorem total_births_le [Fintype H] (hN : N.Ok) (hS : N.Sound) {w : Sit ι St → H → ℝ}
    {len : Sit ι St → ℝ} {d : Sit ι St → Ar} {I : M → Prop}
    (hq : ∀ m s, I m → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList)
    (hI : ∀ m s, I m → N.Moves s → I (up m s)) {W : ℝ} (hW : 0 ≤ W)
    (h1 : ∀ s, N.lackBy (w s) (fun h => N.V (keepTo d) h s) ≤ W)
    (h2 : ∀ s, N.lackBy (w s) (fun h => N.edgeV h s) ≤ W)
    (hl : ∀ s, 0 ≤ len s ∧ len s ≤ 1 / N.par.ωr) (s : Sit ι St) :
    ∀ m, I m → N.total (Tally.births N w len d) (fun m s _ => up m s) q s m ≤ W / N.par.ωr := by
  have hr := hS.rate
  refine hier_induction hN (T := fun s => ∀ m, I m →
      N.total (Tally.births N w len d) (fun m s _ => up m s) q s m ≤ W / N.par.ωr)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m _ => ?_) (fun s hs ih m hm => ?_) s
  · rw [total_hand hN hμ m]
    refine (Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m hm).trans ?_
    rw [compound_expect_const, (hS.handed s μ hμ).2, mul_one]
  · rw [total_edge hs he m]
    show N.lackBy (w s) (fun h => N.edgeV h s) * len s ≤ _
    calc _ ≤ W * len s := mul_le_mul_of_nonneg_right (h2 s) (hl s).1
      _ ≤ W * (1 / N.par.ωr) := mul_le_mul_of_nonneg_left (hl s).2 hW
      _ = _ := mul_one_div _ _
  · rw [total_move hN hs m]
    match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: up', hs, ih =>
      refine le_of_le_of_eq (meanAct_mono (hq m _ hm hs) fun b hb => ?_)
        (meanAct_const (hq m _ hm hs) _)
      show Meas.expect ((N.base.model ix.1).moveLawOf ix.2 b) _ ≤ _
      have hP := hS.move ix.1 ix.2 hs.2 b hb
      refine (Meas.expect_mono hP.1 (g := fun _ => W / N.par.ωr) fun x hx => ?_).trans ?_
      · have h3 := stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 hs.2 b hb x hx)
        have h4 := ih _ (hN.act ix.1 ix.2 up' hs.1 hs.2 b hb x hx) _ (hI m _ hm hs)
        have h5 : W * stayExp N.par.ωr x.1 + expFactor N.par.ωr x.1 * (W / N.par.ωr) =
            W / N.par.ωr := by
          unfold stayExp
          field_simp
          ring
        exact (add_le_add (mul_le_mul_of_nonneg_right (h1 _) h3)
          (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)).trans h5.le
      · rw [compound_expect_const, hP.2, mul_one]

/-- The algebra of one step of the promise with a credit.

* `a`, `h1`: the lack in the present situation for what the robot will really do; it is at most `c`
  times the one under the plan
* `a'`, `o`, `t`: the lack in the present situation under the plan, the credit, and how long it
  lasts (implicit)
* `e`, `c`: the discount until the next situation, and the factor (implicit)
* `r`, `p`, `b`, `h2`: the later net lack for what the robot will really do, the one under the plan,
  and the later lack without the credit

The result is an inequality. -/
theorem net_step {a a' o t e r p b c : ℝ} (h1 : a * t ≤ c * a' * t)
    (h2 : e * r ≤ e * (p + (c - 1) * b)) :
    (a - o) * t + e * r ≤ (a' - o) * t + e * p + (c - 1) * (a' * t + e * b) := by
  linear_combination h1 + h2

/-- **What the robot will really do, less the credit**, is at most what is added up if the power of
each person is read as under the default plan, plus a share of the same sum without the credit.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the lottery for each content of the memory and each situation (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hξ`, `hη`: the signs of the parameters of the metric
* `w`, `hw`: the weight of each person in each situation, not negative
* `off`: the credit in each situation
* `len`, `hl`: how long the last situation counts
* `d`, `hd`: the default plan; it is on the menu
* `I`: which contents of the memory are admissible (implicit)
* `hq`: the robot chooses by lotteries over its menu
* `hI`: the memory stays admissible
* `δ`, `hδ0`, `hδ`, `hV`: the share of `V` that each person who counts may lose, less than 1
* `s`: the situation
* `m`: the content of the memory now, an admissible one

The result is an inequality. -/
theorem realNet_le [Fintype H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ) (hη : 0 ≤ N.par.η)
    {w : Sit ι St → H → ℝ} (hw : ∀ s h, 0 ≤ w s h) (off : Sit ι St → ℝ) {len : Sit ι St → ℝ}
    (hl : ∀ s, 0 ≤ len s) {d : Sit ι St → Ar} (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    {I : M → Prop} (hq : ∀ m s, I m → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList)
    (hI : ∀ m s, I m → N.Moves s → I (up m s)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hV : ∀ s m h, I m → w s h ≠ 0 →
      (1 - δ) * N.V (keepTo d) h s ≤ N.realV up q h s m) (s : Sit ι St) :
    ∀ m, I m → N.realNet w off len up q s m ≤
      N.total (Tally.credit N w off len d) (fun m s _ => up m s) q s m +
        ((1 - δ) ^ (-(N.par.η / N.par.ζ)) - 1) *
          N.total (Tally.births N w len d) (fun m s _ => up m s) q s m := by
  have hV0 : ∀ s h, 0 < N.V (keepTo d) h s := fun s h =>
    zero_lt_one.trans_le (one_le_V hN hS (keepTo_laws hd) h s)
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - δ) ^ (-(N.par.η / N.par.ζ)) := ⟨_, rfl⟩
  have hc1 : 0 ≤ c - 1 := by
    rw [hc]
    exact sub_nonneg.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.2 hδ)
      (sub_le_self 1 hδ0) (neg_nonpos.2 (div_nonneg hη hS.zeta.le)))
  rw [← hc]
  have two : ∀ {X : Type} (μ : Meas ℝ X) (f g : X → ℝ),
      Meas.expect μ (fun x => f x + (c - 1) * g x) =
        Meas.expect μ f + (c - 1) * Meas.expect μ g := fun μ f g => by
    have h1 := Meas.expect_smul_fun μ (c - 1) g
    simp only [smul_eq_mul] at h1
    rw [Meas.expect_add_fun, h1]
  refine hier_induction hN (T := fun s => ∀ m, I m → N.realNet w off len up q s m ≤
      N.total (Tally.credit N w off len d) (fun m s _ => up m s) q s m +
        (c - 1) * N.total (Tally.births N w len d) (fun m s _ => up m s) q s m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m _ => ?_) (fun s hs ih m hm => ?_) s
  · rw [realNet, along_hand hN hμ m, total_hand hN hμ m, total_hand hN hμ m, ← two]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m hm
  · rw [realNet, along_edge hs he m, total_edge hs he m, total_edge hs he m]
    refine le_add_of_nonneg_right (mul_nonneg hc1 (mul_nonneg (Real.rpow_nonneg ?_ _) (hl s)))
    exact Finset.sum_nonneg fun g _ => mul_nonneg (hw s g) (lowOf_pos _ _).le
  · rw [realNet, along_move (lackStep_later hN fun s m =>
      N.lackBy (w s) (fun h => N.realV up q h s m) - off s) hs m, total_move hN hs m,
      total_move hN hs m]
    have h1 : N.lackBy (w s) (fun h => N.realV up q h s m) ≤
        c * N.lackBy (w s) fun h => N.V (keepTo d) h s := hc ▸
      lackBy_le hξ hη hS.zeta (hw s) hδ (hV0 s) fun h hg => hV s m h hm hg
    match s, hs, ih, h1 with
    | [], hs, _, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: up', hs, ih, h1 =>
      show ∑ b ∈ (N.base.model ix.1).robotMenu ix.2, _ ≤
        ∑ b ∈ (N.base.model ix.1).robotMenu ix.2, _ +
          _ * ∑ b ∈ (N.base.model ix.1).robotMenu ix.2, _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [mul_left_comm (c - 1), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ((hq m _ hm hs).1 b)
      refine le_of_le_of_eq ?_ (two _ _ _)
      refine Meas.expect_mono (hS.move ix.1 ix.2 hs.2 b hb).1 fun x hx => ?_
      have h2 := stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 hs.2 b hb x hx)
      have h3 := mul_le_mul_of_nonneg_left
        (ih _ (hN.act ix.1 ix.2 up' hs.1 hs.2 b hb x hx) _ (hI m _ hm hs))
        (Real.exp_pos (-(N.par.ωr * x.1))).le
      have h4 := mul_le_mul_of_nonneg_right h1 h2
      exact net_step h4 h3

/-- **The promise for long-term power with a credit**, for example with a critical level: for what
the robot will really do, the net lack over time is at most the one under the plan, plus the
allowance, plus `((1 - δ) ^ (-(η / ζ)) - 1) * W / ω`.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the lottery for each content of the memory and each situation (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hξ`, `hη`: the signs of the parameters of the metric
* `w`, `hw`: the weight of each person in each situation, not negative
* `off`: the credit in each situation (implicit)
* `len`, `hl`: how long the last situation counts, at most `1 / ω`
* `d`, `hd`: the default plan; it is on the menu
* `W`, `hW`, `hw1`, `hw2`: a number, not negative, that is at least the lack under the plan in each
  situation, and at each end
* `alive`, `h0`: who lives in which situation; whoever does not live has the weight 0
* `hG`: whoever does not live any more has no power left under the plan
* `I`: which contents of the memory are admissible (implicit)
* `left`, `hk`, `δ`, `hδ0`, `hδ`, `hle`: what is left in the account of each person, at most
  `δ < 1`; the robot pays from it only while the person lives
* `long`, `hL`: what is left in the account for the net lack over time
* `s`: the situation
* `m`, `hm`: the content of the memory now, an admissible one

The result is an inequality. -/
theorem KeepsLot.net_le [Fintype H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ)
    (hη : 0 ≤ N.par.η) {w : Sit ι St → H → ℝ} (hw : ∀ s h, 0 ≤ w s h) {off len : Sit ι St → ℝ}
    (hl : ∀ s, 0 ≤ len s ∧ len s ≤ 1 / N.par.ωr) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {W : ℝ} (hW : 0 ≤ W)
    (hw1 : ∀ s, N.lackBy (w s) (fun h => N.V (keepTo d) h s) ≤ W)
    (hw2 : ∀ s, N.lackBy (w s) (fun h => N.edgeV h s) ≤ W)
    {alive : H → Sit ι St → Bool} (hG : ∀ h s s', alive h s = true → N.NextFor h s s' →
      alive h s' = true ∨ N.V (keepTo d) h s' = 1)
    (h0 : ∀ s h, alive h s = false → w s h = 0) {I : M → Prop} {left : H → M → ℝ} {long : M → ℝ}
    (hk : ∀ h, N.KeepsLot up q I
      (fun s p => if alive h s = true then N.personLoss d h s p else 0) (left h)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hle : ∀ h m, I m → left h m ≤ δ)
    (hL : N.KeepsLot up q I (fun s p => meanAct (N.base.menuAt s) p
      (N.excess (Tally.credit N w off len d) d s)) long) (s : Sit ι St) {m : M} (hm : I m) :
    N.realNet w off len up q s m ≤ N.planned (Tally.credit N w off len d) d s + long m +
      ((1 - δ) ^ (-(N.par.η / N.par.ζ)) - 1) * (W / N.par.ωr) := by
  have hc1 : 0 ≤ (1 - δ) ^ (-(N.par.η / N.par.ζ)) - 1 :=
    sub_nonneg.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.2 hδ)
      (sub_le_self 1 hδ0) (neg_nonpos.2 (div_nonneg hη hS.zeta.le)))
  refine (realNet_le hN hS hξ hη hw off (fun s => (hl s).1) hd hL.laws hL.stays hδ0 hδ
    (fun s m h hm hg => ?_) s m hm).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left
      (total_births_le hN hS hL.laws hL.stays hW hw1 hw2 hl s m hm) hc1))
  · have ha : alive h s = true := by
      by_contra h'
      exact hg (h0 s h (Bool.eq_false_iff.2 h'))
    have hV : 0 ≤ N.V (keepTo d) h s :=
      zero_le_one.trans (one_le_V hN hS (keepTo_laws hd) h s)
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (hle h m hm) 1) hV).trans
      ((hk h).person_ge_living hN hS hd (hG h) (fun m hm => (hle h m hm).trans hδ.le) ha hm)
  · exact hL.keepsAccount.planned_le hN hS (fun D hD => ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hS.rate.le hD))⟩) s m hm

/-- **A critical level is such a credit**: for `η = ξ` take off, for each person who counts, the
lack of somebody with the level `c`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `h1`, `h0`: persons and times are put together with the same exponent, which is not 0
* `w`: the weight of each person in each situation, not negative
* `len`: how long the last situation counts
* `c`: the critical level
* `d`, `hd`: the default plan; it is on the menu
* `s₀`: the situation of the judgement; it does not matter here
* `s`: the situation

The result is an equation. -/
theorem planned_level [Fintype H] (hN : N.Ok) (h1 : N.par.η = N.par.ξ) (h0 : N.par.ξ ≠ 0)
    (w : Sit ι St → H → ℝ) (len : Sit ι St → ℝ) (c : ℝ) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (s₀ s : Sit ι St) :
    N.planned (Tally.credit N w (fun s => lowOf N.par.ξ c * ∑ h, w s h) len d) d s =
      (N.byTerm hN (fun _ h u x => w u h * (lowOf N.par.ξ x - lowOf N.par.ξ c)) len).long
        (keepTo d) s₀ s := by
  have e : ∀ (u : Sit ι St) (V : H → ℝ),
      N.lackBy (w u) V - lowOf N.par.ξ c * ∑ h, w u h =
        (∑ h, w u h * (lowOf N.par.ξ (levelI N.par.ζ (V h)) - lowOf N.par.ξ c)) ^
          (N.par.η / N.par.ξ) := fun u V => by
    rw [lackBy, h1, div_self h0, Real.rpow_one, Real.rpow_one, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ => by ring
  refine hier_induction hN (T := fun s =>
    N.planned (Tally.credit N w (fun s => lowOf N.par.ξ c * ∑ h, w s h) len d) d s =
      (N.byTerm hN (fun _ h u x => w u h * (lowOf N.par.ξ x - lowOf N.par.ξ c)) len).long
        (keepTo d) s₀ s) (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [planned_hand hN hμ, Lack.long_hand _ hN _ _ hμ]
    exact Meas.expect_congr ih
  · rw [planned_edge hs he, Lack.long_edge _ _ _ hs he]
    exact congrArg (· * len s) (e s _)
  · match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: past, hs, ih =>
      rw [planned_move hN hs (hd _ hs), Lack.long_move _ hN _ _ hs.1 hs.2]
      refine Eq.trans ?_ (meanAct_keepTo (N := N) (d := d) (s := ix :: past) (hd _ hs) _).symm
      refine Meas.expect_congr fun m hm => congrArg₂ (· + ·)
        (congrArg (· * stayExp N.par.ωr m.1) (e _ _)) (congrArg (expFactor N.par.ωr m.1 * ·)
          (ih _ (hN.act ix.1 ix.2 past hs.1 hs.2 _ (hd _ hs) m hm)))

end OpenHier

end SafeAgents
