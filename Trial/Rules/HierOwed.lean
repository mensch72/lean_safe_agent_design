import Trial.Rules.HierRealRule

/-!
# What a robot with accounts owes to a person, from the birth on

A robot that assists within limits has an account for each person, and pays from it for what its
lotteries take from this person (`Trial/Rules/HierReal.lean`). What does this say about births and
deaths?

* **`OpenHier.personLoss_unborn`**: nothing can be taken from somebody who has no waypoint in the
  present situation, as nobody has before the birth. So an account for a person never speaks for or
  against his or her birth.
* **`OpenHier.KeepsLot.person_ge_living`**: from the birth on the person has the same promise as
  everybody else, also if the robot pays only while the person lives: he or she keeps at least the
  share `1 - A` of the number `V` that he or she has under the default plan. All that is needed is
  that the dead have no power left under the plan.
* **`OpenHier.personLoss_death`**: a lottery that makes each goal of a person less likely by the
  factor `1 - r`, for example because the person dies with the chance `r`, costs at least
  `(1 - (1 - r) ^ ζ) * (1 - 1 / V)`. So an allowance bounds the chance of all deaths that the robot
  adds to those of the plan.

What the robot does about births is then left to the limit for long-term power
(`Trial/Rules/HierBirthsReal.lean`) and to its principal.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

namespace OpenHier

variable {H A Ar ι M : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}
  {up : M → Sit ι St → M} {q : M → Sit ι St → Ar → ℝ}

/-- **Nothing can be taken from somebody who has nothing to aim at yet**, for example before the
birth: every lottery is free in the account of this person.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `d`: the default plan; it is on the menu (implicit)
* `h`, `h0`: a person who has no waypoint in this situation
* `ix`, `past`: the present state of the running model, and the states of the chain above (implicit)
* `hs`: the robot moves there
* `p`: a lottery over the robot's actions

The result is an equation. -/
theorem personLoss_unborn (hN : N.Ok) {d : Sit ι St → Ar} (h : H) {ix : Σ i, St i}
    {past : Sit ι St} (hs : N.Moves (ix :: past))
    (h0 : (N.base.model ix.1).ways h ix.2 = ∅) (p : Ar → ℝ) :
    N.personLoss d h (ix :: past) p = 0 := by
  have h1 : ∀ (p : Ar → ℝ) (v : Sit ι St → ℝ), N.personStep h p (ix :: past) v = 1 := by
    intro p v
    show 1 + ∑ y ∈ (N.base.model ix.1).ways h ix.2, _ = (1 : ℝ)
    rw [h0, Finset.sum_empty, add_zero]
  rw [personLoss, V_personStep hN _ h hs, h1, h1, div_one, sub_self, max_self]

variable (N) in
/-- **What comes next for a person**: a situation that a hand-over between models leads to, or one
of the waypoints of this person.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `h`: the person
* `s`, `s'`: the present situation, and a situation after it

The result is a condition on two situations. -/
def NextFor (h : H) (s s' : Sit ι St) : Prop :=
  (∃ μ, N.base.hand s = some μ ∧ s' ∈ μ.support) ∨
    (N.Moves s ∧ ∃ ix past, s = ix :: past ∧ ∃ y ∈ (N.base.model ix.1).ways h ix.2,
      s' = (⟨ix.1, y.2⟩ : Σ i, St i) :: past)

/-- The number `V` behind the power of a person is at least 1, also beside a robot with a memory.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the lottery for each content of the memory and each situation (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `I`: which contents of the memory are admissible (implicit)
* `hq`: the robot chooses by lotteries over its menu
* `hI`: the memory stays admissible
* `h`: the person
* `s`: the situation
* `m`: the content of the memory now, an admissible one

The result is an inequality. -/
theorem one_le_realV (hN : N.Ok) (hS : N.Sound) {I : M → Prop}
    (hq : ∀ m s, I m → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList)
    (hI : ∀ m s, I m → N.Moves s → I (up m s)) (h : H) (s : Sit ι St) :
    ∀ m, I m → 1 ≤ N.realV up q h s m := by
  refine hier_induction hN (T := fun s => ∀ m, I m → 1 ≤ N.realV up q h s m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m _ => ?_) (fun s hs ih m hm => ?_) s
  · rw [realV, along_hand hN hμ m]
    have h1 := Meas.expect_mono (d := μ) (f := fun _ => (1 : ℝ)) (hS.handed s μ hμ).1
      fun s' hs' => ih s' hs' m hm
    rwa [compound_expect_const, (hS.handed s μ hμ).2, mul_one] at h1
  · rw [realV, along_edge hs he m]
    exact hS.one_le_edge h s
  · rw [realV, along_move (personStep_later hN h) hs m]
    match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: past, hs, ih =>
      show (1 : ℝ) ≤ 1 + ∑ y ∈ (N.base.model ix.1).ways h ix.2, _
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun y hy => ?_)
      refine mul_nonneg (mul_nonneg (Real.rpow_nonneg (Rough.volume_nonneg hS _ _ _) _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg ((hq m _ hm hs).1 a)
          (Meas.expect_nonneg (hS.aim ix.1 h ix.2 y a) fun _ _ => (Real.exp_pos _).le)) _)) ?_
      exact zero_le_one.trans (ih _ (hN.way ix.1 ix.2 past hs.1 hs.2 h y hy) _ (hI m _ hm hs))

/-- A person who keeps a share of `V` in all situations that come next keeps this share now.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `hS`, `h`, `s`: as in `one_le_realV`
* `p`, `hp`: the chances of the robot's actions
* `hs`: the robot moves there
* `v`, `v'`, `hv`: two numbers for each later situation; the second one is at least the share `c` of
  the first one in all situations that come next
* `c`, `hc`: a share, at most 1

The result is an inequality. -/
theorem personStep_ge_next (hN : N.Ok) (hS : N.Sound) {p : Ar → ℝ} (hp : ∀ a, 0 ≤ p a) (h : H)
    {s : Sit ι St} (hs : N.Moves s) {v v' : Sit ι St → ℝ} {c : ℝ} (hc : c ≤ 1)
    (hv : ∀ s', N.NextFor h s s' → N.base.rank s' < N.base.rank s → c * v s' ≤ v' s') :
    c * N.personStep h p s v ≤ N.personStep h p s v' := by
  match s, hs, hv with
  | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
  | ix :: past, hs, hv =>
    have h1 : c * N.stepV p v h ix past ≤ N.stepV p (fun s' => c * v s') h ix past := by
      unfold OpenHier.stepV
      rw [mul_add, mul_one, Finset.mul_sum]
      exact add_le_add hc (le_of_eq (Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _))
    exact h1.trans (Rough.stepV_mono hS hp h ix past fun y hy =>
      hv _ (Or.inr ⟨hs, ix, past, rfl, y, hy, rfl⟩) (hN.way ix.1 ix.2 past hs.1 hs.2 h y hy))

/-- One choice of a robot with an account: if it pays for the loss, the promise passes from the next
situation to the present one.

* `l`, `l'`, `h0`, `h1`: what is left in the account before and after the choice
* `loss`, `h9`, `h4`: what is paid, at least 0
* `V`, `hV`: the number behind the power of the person under the plan, positive
* `step`, `h5`: the same number if the robot returns to the plan after this choice; what is paid
  covers the loss
* `real`, `h3`: the same number for what the robot will really do

The result is an inequality. -/
theorem owed_step {l l' loss V step real : ℝ} (hV : 0 < V) (h0 : 0 ≤ l') (h1 : l' ≤ 1)
    (h9 : 0 ≤ loss) (h4 : loss + l' ≤ l) (h5 : 1 - step / V ≤ loss)
    (h3 : (1 - l') * step ≤ real) : (1 - l) * V ≤ real := by
  have h6 : (1 - loss) * V ≤ step := by
    have := (le_div_iff₀ hV).1 (by linarith : 1 - loss ≤ step / V)
    exact this
  have h7 : (1 - l) * V ≤ (1 - l') * ((1 - loss) * V) := by
    have : 1 - l ≤ (1 - l') * (1 - loss) := by nlinarith
    calc (1 - l) * V ≤ (1 - l') * (1 - loss) * V := mul_le_mul_of_nonneg_right this hV.le
      _ = _ := mul_assoc _ _ _
  exact (h7.trans (mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 h1))).trans h3

/-- **A promise from the birth on**: if the robot pays for its lotteries while a person lives, then
in each situation in which the person lives he or she keeps at least the share `1 - left` of the
number `V` under the default plan, for what the robot will really do.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the lottery for each content of the memory and each situation (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `d`, `hd`: the default plan; it is on the menu
* `h`: the person (implicit)
* `alive`: in which situations the person lives (implicit)
* `hG`: if the person does not live any more in a situation that comes next, he or she has no power
  left there under the plan
* `I`: which contents of the memory are admissible (implicit)
* `left`, `h1`: what is left in the person's account, at most 1
* `hk`: the robot pays for its lotteries from this account, but only while the person lives
* `s`: the situation (implicit)
* `hs`: the person lives there
* `m`, `hm`: the content of the memory now, an admissible one

The result is an inequality. -/
theorem KeepsLot.person_ge_living (hN : N.Ok) (hS : N.Sound) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {h : H} {alive : Sit ι St → Bool}
    (hG : ∀ s s', alive s = true → N.NextFor h s s' →
      alive s' = true ∨ N.V (keepTo d) h s' = 1) {I : M → Prop} {left : M → ℝ}
    (hk : N.KeepsLot up q I (fun s p => if alive s = true then N.personLoss d h s p else 0) left)
    (h1 : ∀ m, I m → left m ≤ 1) {s : Sit ι St} (hs : alive s = true) {m : M} (hm : I m) :
    (1 - left m) * N.V (keepTo d) h s ≤ N.realV up q h s m := by
  have hV : ∀ s, 0 < N.V (keepTo d) h s := fun s =>
    zero_lt_one.trans_le (one_le_V hN hS (keepTo_laws hd) h s)
  -- who has no power under the plan any more can lose nothing
  have hgone : ∀ s m, I m → N.V (keepTo d) h s = 1 →
      (1 - left m) * N.V (keepTo d) h s ≤ N.realV up q h s m := fun s m hm h => by
    rw [h, mul_one]
    exact (sub_le_self 1 (hk.nonneg m hm)).trans (one_le_realV hN hS hk.laws hk.stays _ s m hm)
  refine hier_induction hN (T := fun s => alive s = true → ∀ m, I m →
      (1 - left m) * N.V (keepTo d) h s ≤ N.realV up q h s m)
    (fun s μ hμ ih ha m hm => ?_) (fun s hs he _ m hm => ?_) (fun s hs ih ha m hm => ?_) s hs m hm
  · rw [realV, along_hand hN hμ m, V_hand hN _ h hμ]
    have h2 := Meas.expect_smul_fun μ (1 - left m) (N.V (keepTo d) h)
    simp only [smul_eq_mul] at h2
    rw [← h2]
    refine Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ?_
    rcases hG s s' ha (Or.inl ⟨μ, hμ, hs'⟩) with h' | h'
    · exact ih s' hs' h' m hm
    · exact hgone s' m hm h'
  · rw [realV, along_edge hs he m, ← V_edge (keepTo d) h hs he]
    exact mul_le_of_le_one_left (hV s).le (sub_le_self _ (hk.nonneg m hm))
  · rw [realV, along_move (personStep_later hN h) hs m]
    have hm' := hk.stays m s hm hs
    have h4 := hk.pays m s hm hs
    rw [ite_eq_left ha] at h4
    refine owed_step (hV s) (hk.nonneg _ hm') (h1 _ hm') (le_max_left _ _) h4 (le_max_right _ _) ?_
    refine personStep_ge_next hN hS (hk.laws m s hm hs).1 h hs (sub_le_self 1 (hk.nonneg _ hm'))
      fun s' h2 h3 => ?_
    rcases hG s s' ha h2 with h' | h'
    · exact ih s' h3 h' _ hm'
    · exact hgone s' _ hm' h'

/-- The share of `V` that is lost if all goals together become less likely by a factor.

* `c`: the factor by which the goals of a person become less likely (implicit)
* `V`, `hV`: the number behind the power of the person, not 0

The result is an equation. -/
theorem death_share {c V : ℝ} (hV : V ≠ 0) :
    (1 - c) * (1 - 1 / V) = 1 - (1 + c * (V - 1)) / V := by
  field_simp
  ring

/-- **What a possible death costs**: a lottery that makes each waypoint of a person less likely by
the factor `1 - r` costs at least `(1 - (1 - r) ^ ζ) * (1 - 1 / V)` in the account of this person.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `d`, `hd`: the default plan; it is on the menu
* `h`: the person
* `ix`, `past`: the present state of the running model, and the states of the chain above (implicit)
* `hs`: the robot moves there
* `p`, `hp`: the chances of the robot's actions
* `r`, `hr`, `hy`: the chance of the death, at most 1: each waypoint of the person is reached less
  likely than under the plan, by the factor `1 - r`

The result is an inequality. -/
theorem personLoss_death (hN : N.Ok) (hS : N.Sound) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (h : H) {ix : Σ i, St i} {past : Sit ι St}
    (hs : N.Moves (ix :: past)) {p : Ar → ℝ} (hp : ∀ a, 0 ≤ p a) {r : ℝ} (hr : r ≤ 1)
    (hy : ∀ y ∈ (N.base.model ix.1).ways h ix.2,
      meanAct (N.base.menuAt (ix :: past)) p
          (fun a => Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH)) ≤
        (1 - r) * Meas.expect (N.aimOf ix.1 h ix.2 y (d (ix :: past))) (expFactor N.par.ωH)) :
    (1 - (1 - r) ^ N.par.ζ) * (1 - 1 / N.V (keepTo d) h (ix :: past)) ≤
      N.personLoss d h (ix :: past) p := by
  have hV : ∀ s, 0 < N.V (keepTo d) h s := fun s =>
    zero_lt_one.trans_le (one_le_V hN hS (keepTo_laws hd) h s)
  have hr0 : 0 ≤ 1 - r := sub_nonneg.2 hr
  have h1 : N.personStep h p (ix :: past) (N.V (keepTo d) h) ≤
      1 + (1 - r) ^ N.par.ζ * (N.V (keepTo d) h (ix :: past) - 1) := by
    rw [V_personStep hN (keepTo d) h hs]
    show 1 + ∑ y ∈ (N.base.model ix.1).ways h ix.2, _ ≤
      1 + _ * (1 + ∑ y ∈ (N.base.model ix.1).ways h ix.2, _ - 1)
    rw [add_sub_cancel_left, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun y hyw => ?_)
    have h2 := meanAct_keepTo (N := N) (d := d) (s := ix :: past) (hd _ hs)
      fun a => Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH)
    have h3 : ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, keepTo d (ix :: past) a *
        Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH) =
        Meas.expect (N.aimOf ix.1 h ix.2 y (d (ix :: past))) (expFactor N.par.ωH) := h2
    rw [h3]
    have h4 : 0 ≤ Meas.expect (N.aimOf ix.1 h ix.2 y (d (ix :: past))) (expFactor N.par.ωH) :=
      Meas.expect_nonneg (hS.aim ix.1 h ix.2 y _) fun _ _ => (Real.exp_pos _).le
    have h5 : 0 ≤ ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p a *
        Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hp a)
        (Meas.expect_nonneg (hS.aim ix.1 h ix.2 y a) fun _ _ => (Real.exp_pos _).le)
    have h6 := Real.rpow_le_rpow h5 (hy y hyw) hS.zeta.le
    rw [Real.mul_rpow hr0 h4] at h6
    have h7 : 0 ≤ ((N.base.model ix.1).wayW h y / N.par.p₀) ^ (1 - N.par.ζ) :=
      Real.rpow_nonneg (Rough.volume_nonneg hS _ _ _) _
    unfold termReal
    calc _ ≤ ((N.base.model ix.1).wayW h y / N.par.p₀) ^ (1 - N.par.ζ) *
          ((1 - r) ^ N.par.ζ * Meas.expect (N.aimOf ix.1 h ix.2 y (d (ix :: past)))
            (expFactor N.par.ωH) ^ N.par.ζ) * _ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 h7) (hV _).le
      _ = _ := by ring
  exact (death_share (hV (ix :: past)).ne').le.trans ((sub_le_sub_left
    ((div_le_div_iff_of_pos_right (hV (ix :: past))).2 h1) 1).trans (le_max_right _ _))

end OpenHier

end SafeAgents
