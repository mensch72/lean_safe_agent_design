import Trial.Rules.HierOwed
import Trial.Rules.HierViews

/-!
# Long-term power for what the robot will really do, with births

Persons are born and die, and there are several ways to count them (`Trial/Rules/HierViews.lean`).
Here each person counts with a weight that is not negative and may depend on the situation, for
example 1 while the person lives and 0 otherwise. The robot has a memory and chooses by lotteries,
as in `Trial/Rules/HierReal.lean`.

* `OpenHier.realLack`: the lack of power over time for what the robot will really do.
  `OpenHier.Tally.births`, **`OpenHier.planned_births`**: the same number under the default plan is
  the one of `Trial/Rules/HierLack.lean`.
* **`OpenHier.KeepsLot.births_le`**: let the robot pay for what it takes from each person while the
  person lives, and for what its lottery adds to the lack of power over time if it returns to the
  plan afterwards. Then the lack of power over time for what it will really do is at most the one
  under the plan plus the allowance, times `(1 - δ) ^ (-(η / ζ))`, where `δ` is the greatest
  allowance of a person.

The weights must not depend on the moment of the judgement. In the views that count only who lives
now, or who will live in any case, the robot changes its measure while time goes on. The theorem
then holds for the weights as they are seen from one fixed moment, for example from the start (with
`alive` always true if somebody who does not live has a weight, too).
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

open WholeLow (lowOf lowOf_pos)

namespace OpenHier

variable {H A Ar ι M : Type} {St : ι → Type}

/-- **The lack of power in a situation**, if each person counts with a weight.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy of models
* `w`: the weight of each person
* `V`: the number behind the power of each person

The result is a number. -/
noncomputable def lackBy [Fintype H] (N : OpenHier H A Ar ι St) (w : H → ℝ) (V : H → ℝ) : ℝ :=
  (∑ h, w h * lowOf N.par.ξ (levelI N.par.ζ (V h))) ^ (N.par.η / N.par.ξ)

/-- **What is added up under the default plan**: the lack of power in each situation, discounted.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy of models
* `w`: the weight of each person in each situation, not negative
* `len`: how long the last situation counts
* `d`: the default plan; it is on the menu

The result says how costs are added up. -/
noncomputable def Tally.births [Fintype H] (N : OpenHier H A Ar ι St) (w : Sit ι St → H → ℝ)
    (len : Sit ι St → ℝ) (d : Sit ι St → Ar) : Tally ι St Ar where
  during s _ D := N.lackBy (w s) (fun h => N.V (keepTo d) h s) * stayExp N.par.ωr D
  fade D := expFactor N.par.ωr D
  atEnd s := N.lackBy (w s) (fun h => N.edgeV h s) * len s

/-- One step of the lack of power over time.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `p`: the chances of the robot's actions
* `low`: the lack of power in the present situation
* `s`: the situation
* `v`: the later values

The result is a number. -/
noncomputable def lackStep (N : OpenHier H A Ar ι St) (p : Ar → ℝ) (low : ℝ) (s : Sit ι St)
    (v : Sit ι St → ℝ) : ℝ :=
  match s with
  | [] => 0
  | ix :: past => ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p a *
      Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        low * stayExp N.par.ωr m.1 + expFactor N.par.ωr m.1 * v ((⟨ix.1, m.2⟩ : Σ i, St i) :: past)

/-- **The lack of power over time for what the robot will really do.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy of models
* `w`: the weight of each person in each situation, not negative
* `len`: how long the last situation counts
* `up`: how the memory changes after a situation
* `q`: the lottery for each content of the memory and each situation

The result is a number. -/
noncomputable def realLack [Fintype H] (N : OpenHier H A Ar ι St) (w : Sit ι St → H → ℝ)
    (len : Sit ι St → ℝ) (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ) :
    Sit ι St → M → ℝ :=
  N.along up (fun s => N.lackBy (w s) (fun h => N.edgeV h s) * len s)
    fun m s v => N.lackStep (q m s) (N.lackBy (w s) fun h => N.realV up q h s m) s v

variable {N : OpenHier H A Ar ι St} {up : M → Sit ι St → M} {q : M → Sit ι St → Ar → ℝ}

/-- One step of the lack of power over time reads later situations only.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `q`: the lottery for each content of the memory and each situation (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `P`: the lack of power in each situation, for each content of the memory

The result is that the step reads later situations only. -/
theorem lackStep_later (hN : N.Ok) (P : Sit ι St → M → ℝ) :
    N.ReadsLater fun (m : M) s v => N.lackStep (q m s) (P s m) s v := by
  intro m s hs v v' hv
  match s, hs, hv with
  | [], hs, _ => rfl
  | ix :: up, hs, hv =>
    exact Finset.sum_congr rfl fun a ha => congrArg (_ * ·) (Meas.expect_congr fun x hx =>
      congrArg (_ + _ * ·) (hv _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha x hx)))

/-- If each person who counts keeps the share `1 - δ` of `V`, the lack of power in a situation grows
at most by the factor `(1 - δ) ^ (-(η / ζ))`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `w`, `V`: as in `lackBy`
* `hξ`, `hη`, `hζ`: the signs of the exponents of the metric
* `hw`: the weight of each person, not negative
* `δ`, `hδ`: the share that may be lost, less than 1
* `V'`, `hV`, `h`: the number behind the power of each person, before and after; each person who
  counts keeps at least the share `1 - δ` of it

The result is an inequality. -/
theorem lackBy_le [Fintype H] (hξ : 0 < N.par.ξ) (hη : 0 ≤ N.par.η) (hζ : 0 < N.par.ζ)
    {w : H → ℝ} (hw : ∀ h, 0 ≤ w h) {δ : ℝ} (hδ : δ < 1) {V V' : H → ℝ} (hV : ∀ h, 0 < V h)
    (h : ∀ h, w h ≠ 0 → (1 - δ) * V h ≤ V' h) :
    N.lackBy w V' ≤ (1 - δ) ^ (-(N.par.η / N.par.ζ)) * N.lackBy w V := by
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ
  have low : ∀ x : ℝ, 0 < x → lowOf N.par.ξ (levelI N.par.ζ x) = x ^ (-(N.par.ξ / N.par.ζ)) :=
    fun x hx => by
      rw [lowOf, levelI, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos two_pos]
      congr 1
      rw [Real.logb]
      have := (Real.log_pos one_lt_two).ne'
      field_simp
  have h1 : ∑ h, w h * lowOf N.par.ξ (levelI N.par.ζ (V' h)) ≤
      (1 - δ) ^ (-(N.par.ξ / N.par.ζ)) * ∑ h, w h * lowOf N.par.ξ (levelI N.par.ζ (V h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    by_cases hg : w g = 0
    · rw [hg, zero_mul, zero_mul, mul_zero]
    · have h2 : 0 < (1 - δ) * V g := mul_pos hδ' (hV g)
      rw [mul_left_comm, low _ (h2.trans_le (h g hg)), low _ (hV g),
        ← Real.mul_rpow hδ'.le (hV g).le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h2 (h g hg)
        (neg_nonpos.2 (div_pos hξ hζ).le)) (hw g)
  have h0 : ∀ V : H → ℝ, 0 ≤ ∑ h, w h * lowOf N.par.ξ (levelI N.par.ζ (V h)) := fun V =>
    Finset.sum_nonneg fun g _ => mul_nonneg (hw g) (lowOf_pos _ _).le
  have h3 := Real.rpow_le_rpow (h0 V') h1 (div_nonneg hη hξ.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hδ'.le _) (h0 V), ← Real.rpow_mul hδ'.le] at h3
  refine h3.trans (le_of_eq ?_)
  have e : -(N.par.ξ / N.par.ζ) * (N.par.η / N.par.ξ) = -(N.par.η / N.par.ζ) := by
    field_simp
  rw [e]
  rfl

/-- **What the robot will really do** costs at most `(1 - δ) ^ (-(η / ζ))` times what is added up if
the power of each person is read as under the default plan.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the lottery for each content of the memory and each situation (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hξ`, `hη`: the signs of the exponents of the metric
* `w`, `hw`: the weight of each person in each situation, not negative
* `len`, `hl`: how long the last situation counts
* `d`, `hd`: the default plan; it is on the menu
* `I`: which contents of the memory are admissible (implicit)
* `hq`: the robot chooses by lotteries over its menu
* `hI`: the memory stays admissible
* `δ`, `hδ0`, `hδ`, `hV`: the share of `V` that each person who counts may lose, less than 1
* `s`: the situation
* `m`: the content of the memory now, an admissible one

The result is an inequality. -/
theorem realLack_le [Fintype H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ) (hη : 0 ≤ N.par.η)
    {w : Sit ι St → H → ℝ} (hw : ∀ s h, 0 ≤ w s h) {len : Sit ι St → ℝ} (hl : ∀ s, 0 ≤ len s)
    {d : Sit ι St → Ar} (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {I : M → Prop}
    (hq : ∀ m s, I m → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList)
    (hI : ∀ m s, I m → N.Moves s → I (up m s)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hV : ∀ s m h, I m → w s h ≠ 0 →
      (1 - δ) * N.V (keepTo d) h s ≤ N.realV up q h s m) (s : Sit ι St) :
    ∀ m, I m → N.realLack w len up q s m ≤
      (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
        N.total (Tally.births N w len d) (fun m s _ => up m s) q s m := by
  have hV0 : ∀ s h, 0 < N.V (keepTo d) h s := fun s h =>
    zero_lt_one.trans_le (one_le_V hN hS (keepTo_laws hd) h s)
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - δ) ^ (-(N.par.η / N.par.ζ)) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by
    rw [hc]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.2 hδ) (sub_le_self 1 hδ0)
      (neg_nonpos.2 (div_nonneg hη hS.zeta.le))
  rw [← hc]
  refine hier_induction hN (T := fun s => ∀ m, I m → N.realLack w len up q s m ≤
      c * N.total (Tally.births N w len d) (fun m s _ => up m s) q s m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m _ => ?_) (fun s hs ih m hm => ?_) s
  · rw [realLack, along_hand hN hμ m, total_hand hN hμ m]
    have h2 := Meas.expect_smul_fun μ c fun s' =>
      N.total (Tally.births N w len d) (fun m s _ => up m s) q s' m
    simp only [smul_eq_mul] at h2
    rw [← h2]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m hm
  · rw [realLack, along_edge hs he m, total_edge hs he m]
    refine le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg ?_ _) (hl s)) hc1
    exact Finset.sum_nonneg fun g _ => mul_nonneg (hw s g) (lowOf_pos _ _).le
  · rw [realLack, along_move (lackStep_later hN _) hs m, total_move hN hs m]
    have h1 : N.lackBy (w s) (fun h => N.realV up q h s m) ≤
        c * N.lackBy (w s) fun h => N.V (keepTo d) h s := hc ▸
      lackBy_le hξ hη hS.zeta (hw s) hδ (hV0 s) fun h hg => hV s m h hm hg
    match s, hs, ih, h1 with
    | [], hs, _, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: up', hs, ih, h1 =>
      show ∑ b ∈ (N.base.model ix.1).robotMenu ix.2, _ ≤
        _ * ∑ b ∈ (N.base.model ix.1).robotMenu ix.2, _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ((hq m _ hm hs).1 b)
      have h2 := Meas.expect_smul_fun ((N.base.model ix.1).moveLawOf ix.2 b) c
        fun x => (Tally.births N w len d).during (ix :: up') b x.1 +
          (Tally.births N w len d).fade x.1 * N.total (Tally.births N w len d)
            (fun m s _ => up m s) q ((⟨ix.1, x.2⟩ : Σ i, St i) :: up') (up m (ix :: up'))
      simp only [smul_eq_mul] at h2
      refine le_trans ?_ (le_of_eq h2)
      refine Meas.expect_mono (hS.move ix.1 ix.2 hs.2 b hb).1 fun x hx => ?_
      rw [mul_add, mul_left_comm _ ((Tally.births N w len d).fade x.1)]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left
        (ih _ (hN.act ix.1 ix.2 up' hs.1 hs.2 b hb x hx) _ (hI m _ hm hs)) (Real.exp_pos _).le)
      show _ ≤ c * (N.lackBy (w (ix :: up')) (fun h => N.V (keepTo d) h (ix :: up')) *
        stayExp N.par.ωr x.1)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1
        (stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 hs.2 b hb x hx))

/-- **Under the default plan** this is the lack of power of `Trial/Rules/HierLack.lean`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `w`: the weight of each person in each situation, not negative
* `len`: how long the last situation counts
* `d`, `hd`: the default plan; it is on the menu
* `s₀`: the situation of the judgement; it does not matter here
* `s`: the situation

The result is an equation. -/
theorem planned_births [Fintype H] (hN : N.Ok) (w : Sit ι St → H → ℝ) (len : Sit ι St → ℝ)
    {d : Sit ι St → Ar} (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (s₀ s : Sit ι St) :
    N.planned (Tally.births N w len d) d s =
      (N.byTerm hN (fun _ h u x => w u h * lowOf N.par.ξ x) len).long (keepTo d) s₀ s := by
  refine hier_induction hN (T := fun s => N.planned (Tally.births N w len d) d s =
    (N.byTerm hN (fun _ h u x => w u h * lowOf N.par.ξ x) len).long (keepTo d) s₀ s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [planned_hand hN hμ, Lack.long_hand _ hN _ _ hμ]
    exact Meas.expect_congr ih
  · rw [planned_edge hs he, Lack.long_edge _ _ _ hs he]
    rfl
  · match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: past, hs, ih =>
      rw [planned_move hN hs (hd _ hs), Lack.long_move _ hN _ _ hs.1 hs.2]
      refine Eq.trans ?_ (meanAct_keepTo (N := N) (d := d) (s := ix :: past) (hd _ hs) _).symm
      exact Meas.expect_congr fun m hm => congrArg (_ + _ * ·)
        (ih _ (hN.act ix.1 ix.2 past hs.1 hs.2 _ (hd _ hs) m hm))

/-- **The promise for long-term power, with births**: if the robot pays for what it takes from each
person who lives, and for what its lotteries add to the lack of power over time, then this lack is
at most the one under the default plan plus the allowance, times `(1 - δ) ^ (-(η / ζ))`.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the lottery for each content of the memory and each situation (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hξ`, `hη`: the signs of the exponents of the metric
* `w`, `hw`: the weight of each person in each situation, not negative
* `len`, `hl`: how long the last situation counts
* `d`, `hd`: the default plan; it is on the menu
* `alive`, `h0`: who lives in which situation; whoever does not live has the weight 0
* `hG`: whoever does not live any more has no power left under the plan
* `I`: which contents of the memory are admissible (implicit)
* `left`, `hk`, `δ`, `hδ0`, `hδ`, `hle`: what is left in the account of each person, at most
  `δ < 1`; the robot pays from it only while the person lives
* `long`, `hL`: what is left in the account for the lack of power over time
* `s`: the situation
* `m`, `hm`: the content of the memory now, an admissible one

The result is an inequality. -/
theorem KeepsLot.births_le [Fintype H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ)
    (hη : 0 ≤ N.par.η) {w : Sit ι St → H → ℝ} (hw : ∀ s h, 0 ≤ w s h) {len : Sit ι St → ℝ}
    (hl : ∀ s, 0 ≤ len s) {d : Sit ι St → Ar} (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    {alive : H → Sit ι St → Bool} (hG : ∀ h s s', alive h s = true → N.NextFor h s s' →
      alive h s' = true ∨ N.V (keepTo d) h s' = 1)
    (h0 : ∀ s h, alive h s = false → w s h = 0) {I : M → Prop} {left : H → M → ℝ} {long : M → ℝ}
    (hk : ∀ h, N.KeepsLot up q I
      (fun s p => if alive h s = true then N.personLoss d h s p else 0) (left h)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hle : ∀ h m, I m → left h m ≤ δ)
    (hL : N.KeepsLot up q I (fun s p => meanAct (N.base.menuAt s) p
      (N.excess (Tally.births N w len d) d s)) long) (s : Sit ι St) {m : M} (hm : I m) :
    N.realLack w len up q s m ≤ (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
      (N.planned (Tally.births N w len d) d s + long m) := by
  refine (realLack_le hN hS hξ hη hw hl hd hL.laws hL.stays hδ0 hδ (fun s m h hm hg => ?_)
    s m hm).trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (sub_pos.2 hδ).le _))
  · have ha : alive h s = true := by
      by_contra h'
      exact hg (h0 s h (Bool.eq_false_iff.2 h'))
    have hV : 0 ≤ N.V (keepTo d) h s :=
      zero_le_one.trans (one_le_V hN hS (keepTo_laws hd) h s)
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (hle h m hm) 1) hV).trans
      ((hk h).person_ge_living hN hS hd (hG h) (fun m hm => (hle h m hm).trans hδ.le) ha hm)
  · exact hL.keepsAccount.planned_le hN hS (fun D hD => ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hS.rate.le hD))⟩) s m hm

end OpenHier

end SafeAgents
