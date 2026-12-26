import Trial.Power.EndlessLow

/-!
# Trial: An endless play in closed form: one of `m` things, again and again

One player, one model, one state: in each round the player does one of `m` things, which takes the
random time `d`, with the same law in each round, and then everything is as before. Each thing has
the volume `v`, so a round contributes

  `θ = m (v/p₀)^(1-ζ) E(e^(-ω d))^ζ`

to the count (`Rounds.ratio`).

* `Rounds.endCount_eq`, `Rounds.endCount_ne_top_iff`: **the count is `1/(1 - θ)` if `θ < 1`, and `∞`
  otherwise**. So it is finite only if a round takes long enough, compared with the number of things
  one can do in it: for things of the volume `p₀` and a sure time `t`, exactly if `ζ ω t > ln m`
  (`Rounds.endCount_ne_top_iff_time`).
* `Rounds.long_eq`: if a round takes time, long-term power is the power of all now, since nothing
  ever changes; for the unit `κ = 1`, and also where both are `∞`.
* `Rounds.still`: if a round takes no time, long-term power of the play that is cut after `k ≥ 1`
  steps is the number that stands at the cut, for every `k`. So a limit that does not depend on this
  number exists only where time runs on.

For any hierarchy, `Hierarchy.Sound.endCount_le_of_sum` gives a sufficient condition for a finite
count: at each situation the terms of the waypoints add up to at most some `q < 1`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Filter Topology WholeLow WholeMetric Endless
open scoped ENNReal

variable {H A Ar ι : Type} {St : ι → Type}

/-! ### When the count is finite -/

/-- The mean of a constant is the constant.

* `hμ`: `μ.IsProb`
* `X`, `μ`: the states and the law (implicit), with `hμ`: its weights are not negative and add up to
  1
* `c`: the constant

The result is the equation. -/
theorem expectTop_const {X : Type} {μ : Meas ℝ X} (hμ : Meas.IsProb μ) (c : ℝ≥0∞) :
    expectTop μ (fun _ => c) = c := by
  unfold expectTop
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun y _ => hμ.1 y]
  have h : ∑ y ∈ μ.support, μ y = 1 := hμ.2
  rw [h, ENNReal.ofReal_one, one_mul]

/-- **The count is finite where the terms of the waypoints add up to at most some `q < 1`.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hs`, `hp`, `hω`, `hV`: `Hy.Sound`; `0 ≤ p₀`; `0 ≤ ω`; `∀ (s : Sit ι St), 1 ≤ Vbar s`
* `hq0`, `hq`: `0 ≤ q`; `q < 1`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `ζ`: the exponent (implicit)
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is not negative
* `ω`: the discount rate (implicit), with `hω`: it is not negative
* `Vbar`: the counts of the player at the edge (implicit), with `hV`: they are at least 1
* `h`: the player
* `q`: the bound (implicit), with `hq0`, `hq`: `0 ≤ q < 1`
* `hVq`: the counts at the edge are at most `1/(1 - q)`
* `hsum`: at each move the terms add up to at most `q`
* `s`: the situation

The result is that the count is at most `1/(1 - q)`. -/
theorem Hierarchy.Sound.endCount_le_of_sum {Hy : Hierarchy ℝ RandTime H A Ar ι St} (hs : Hy.Sound)
    {ζ p₀ ω : ℝ} (hp : 0 ≤ p₀) (hω : 0 ≤ ω) {Vbar : Sit ι St → ℝ} (hV : ∀ s, 1 ≤ Vbar s) (h : H)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (hVq : ∀ s, Vbar s ≤ (1 - q)⁻¹)
    (hsum : ∀ (ix : Σ i, St i) (up : Sit ι St), Hy.hand (ix :: up) = none →
      (Hy.model ix.1).terminal ix.2 = false → ∑ y ∈ (Hy.model ix.1).ways h ix.2,
        (Hy.model ix.1).wayTerm (termReal ζ) p₀ (RandTime.disc ω) h ix.2 y ≤ q) (s : Sit ι St) :
    Hy.endCount ζ p₀ ω Vbar h s ≤ ENNReal.ofReal (1 - q)⁻¹ := by
  have h1 : (1 : ℝ) ≤ (1 - q)⁻¹ := one_le_inv_iff₀.2 ⟨by linarith, by linarith⟩
  refine hs.endCount_le hp hω hV h (V := fun _ => ENNReal.ofReal (1 - q)⁻¹)
    (fun _ => ENNReal.one_le_ofReal.2 h1) (fun s μ hμ => (expectTop_const (hs.hand_prob hμ) _).le)
    (fun s _ _ => ENNReal.ofReal_le_ofReal (hVq s)) (fun ix up hh ht => ?_) s
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun y _ =>
    hs.wayTerm_nonneg (termReal_nonneg' ζ) hp (fun d => (RandTime.disc_mem hω d).1.le) h _ _ y,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun y _ =>
      hs.wayTerm_nonneg (termReal_nonneg' ζ) hp (fun d => (RandTime.disc_mem hω d).1.le) h _ _ y),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg (Finset.sum_nonneg fun y _ =>
      hs.wayTerm_nonneg (termReal_nonneg' ζ) hp (fun d => (RandTime.disc_mem hω d).1.le) h _ _ y)
      (zero_le_one.trans h1))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := mul_le_mul_of_nonneg_right (hsum ix up hh ht) (zero_le_one.trans h1)
  have h3 : 1 + q * (1 - q)⁻¹ = (1 - q)⁻¹ := by
    have : (1 - q) ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-! ### One of `m` things, again and again -/

namespace Rounds

/-- **One of `m` things, and everything is as before**: a model with one state, in which a waypoint
is one of the `m` acts.

* `Ar`: the robot's actions (implicit)
* `m`: the number of things
* `v`: the volume of each
* `ar`: the only action of the robot
* `d`: the time of a round, a random time

The result is a model with one player. -/
noncomputable def model (m : ℕ) (v : ℝ) (ar : Ar) (d : RandTime) :
    WayModel ℝ RandTime Unit (Fin m) Ar Unit where
  terminal _ := false
  stateW _ := v
  actW _ _ := 1
  ways _ _ := Finset.univ.map ⟨fun a => (some a, ()), fun a b h => by simpa using h⟩
  aimLaw _ _ _ := Meas.pure d
  moveLaw _ := Meas.pure (d, ())
  robotMenu _ := {ar}
  moveLawOf _ _ := Meas.pure (d, ())
  rank _ := 0

/-- The hierarchy that consists of this one model.

* `Ar`: the robot's actions (implicit)
* `m`, `v`, `ar`, `d`: as in `Rounds.model`

The result is a hierarchy with one player who stands for one human. -/
noncomputable def hier (m : ℕ) (v : ℝ) (ar : Ar) (d : RandTime) :
    Hierarchy ℝ RandTime Unit (Fin m) Ar Unit fun _ => Unit where
  model _ := model m v ar d
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank _ := 0

/-- The only situation in which something happens: the model is in use, in its only state.

The result is a situation. -/
def here : Sit Unit fun _ => Unit := [⟨(), ()⟩]

variable (m : ℕ) {v : ℝ} (hv : 0 < v) (ar : Ar) (d : RandTime)

include hv in
/-- The data of this hierarchy are sound.

* `hv`: `0 < v`
* `Ar`: the robot's actions (implicit)
* `m`: the number of things
* `v`: the volume (implicit), with `hv`: it is positive
* `ar`, `d`: the action of the robot and the time of a round

The result is `Hierarchy.Sound`. -/
theorem sound : (hier m v ar d).Sound where
  model _ :=
    { stateW_pos := fun _ => hv
      actW_pos := fun _ _ => one_pos
      aim_sub := fun _ _ _ => ⟨(Meas.isProb_pure _).1, (Meas.isProb_pure _).2.le⟩
      move_prob := fun _ _ => Meas.isProb_pure _
      menu_nonempty := fun _ _ => Finset.singleton_nonempty _
      moveOf_prob := fun _ _ _ _ => Meas.isProb_pure _ }
  humans_pos _ := one_pos
  enter_prob _ _ _ h := absurd h (Option.some_ne_none _).symm
  exit_prob _ _ _ := Meas.isProb_pure _

/-- **What one round contributes to the count**: `m (v/p₀)^(1-ζ) E(e^(-ω d))^ζ`.

* `m`, `d`: the number of things and the time of a round
* `ζ`, `p₀`, `ω`: the exponent, the yardstick and the discount rate
* `v`: the volume of each thing

The result is a real. -/
noncomputable def ratio (ζ p₀ ω v : ℝ) : ℝ := m * termReal ζ (v / p₀) (RandTime.disc ω d)

/-- The count of the play that is cut after `n` rounds is a sum of powers.

* `Ar`: the robot's actions (implicit)
* `m`, `v`, `ar`, `d`: the data of the model (`v` is implicit)
* `ζ`, `p₀`, `ω`: the exponent, the yardstick and the discount rate
* `Vbar`: the counts at the edge, which is never reached
* `n`: the number of rounds

The result is the equation. -/
theorem cutCount_eq (ζ p₀ ω : ℝ) (Vbar : (Sit Unit fun _ => Unit) → ℝ) (n : ℕ) :
    (hier m v ar d).cutCount (termReal ζ) p₀ (RandTime.disc ω) Vbar () n here =
      ∑ k ∈ Finset.range (n + 1), ratio m d ζ p₀ ω v ^ k := by
  induction n with
  | zero => simp [Hierarchy.cutCount]
  | succ n ih =>
    refine ((hier m v ar d).countStep_move (termReal ζ) p₀ (RandTime.disc ω) Vbar () _
      (ix := ⟨(), ()⟩) (up := []) rfl rfl).trans ?_
    have e : ∀ y : Option (Fin m) × Unit, y.1 ≠ none →
        (model m v ar d).wayTerm (termReal ζ) p₀ (RandTime.disc ω) () () y =
          termReal ζ (v / p₀) (RandTime.disc ω d) := by
      rintro ⟨_ | a, _⟩ h
      · exact absurd rfl h
      · simp [WayModel.wayTerm, WayModel.wayW, WayModel.aimQ, model, Meas.expect_pure]
    have e2 : ∑ y ∈ (model m v ar d).ways () (), (model m v ar d).wayTerm (termReal ζ) p₀
        (RandTime.disc ω) () () y * (hier m v ar d).cutCount (termReal ζ) p₀ (RandTime.disc ω)
          Vbar () n [⟨(), y.2⟩] = ratio m d ζ p₀ ω v *
            ∑ k ∈ Finset.range (n + 1), ratio m d ζ p₀ ω v ^ k := by
      refine (Finset.sum_map _ _ _).trans ?_
      refine (Finset.sum_congr rfl fun a _ => congrArg₂ (· * ·) (e (some a, ())
        (Option.some_ne_none a)) ih).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      rfl
    refine (congrArg (1 + ·) e2).trans ?_
    rw [Finset.sum_range_succ' _ (n + 1), pow_zero, add_comm, Finset.mul_sum]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun k _ => (pow_succ' _ _).symm)

include hv in
/-- What a round contributes is not negative.

* `hv`, `hp`, `hω`: `0 < v`; `0 ≤ p₀`; `0 ≤ ω`
* `m`, `d`: the number of things and the time of a round
* `v`: the volume (implicit), with `hv`: it is positive
* `ζ`: the exponent
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is not negative
* `ω`: the discount rate (implicit), with `hω`: it is not negative

The result is the inequality. -/
theorem ratio_nonneg (ζ : ℝ) {p₀ ω : ℝ} (hp : 0 ≤ p₀) (hω : 0 ≤ ω) : 0 ≤ ratio m d ζ p₀ ω v :=
  mul_nonneg (Nat.cast_nonneg m) (termReal_nonneg' ζ _ _ (div_nonneg hv.le hp)
    (RandTime.disc_mem hω d).1.le)

include hv in
/-- **The count of one of `m` things, again and again**: `1/(1 - θ)` with `θ` what a round
contributes, and `∞` from `θ = 1` on.

* `Ar`: the robot's actions (implicit)
* `hv`, `hp`, `hω`: `0 < v`; `0 ≤ p₀`; `0 ≤ ω`
* `m`, `ar`, `d`: the number of things, the action of the robot and the time of a round
* `v`: the volume (implicit), with `hv`: it is positive
* `ζ`: the exponent
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is not negative
* `ω`: the discount rate (implicit), with `hω`: it is not negative
* `Vbar`: the counts at the edge, which is never reached

The result is the equation in `[0, ∞]`, where the difference is 0 if `θ ≥ 1`, and `1/0 = ∞`. -/
theorem endCount_eq (ζ : ℝ) {p₀ ω : ℝ} (hp : 0 ≤ p₀) (hω : 0 ≤ ω)
    (Vbar : (Sit Unit fun _ => Unit) → ℝ) :
    (hier m v ar d).endCount ζ p₀ ω Vbar () here = (1 - ENNReal.ofReal (ratio m d ζ p₀ ω v))⁻¹ := by
  have h0 := ratio_nonneg m hv d ζ hp hω
  have e : ∀ n, ENNReal.ofReal ((hier m v ar d).cutCount (termReal ζ) p₀ (RandTime.disc ω) Vbar ()
      n here) = ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (ratio m d ζ p₀ ω v) ^ k := fun n => by
    rw [cutCount_eq, ENNReal.ofReal_sum_of_nonneg fun k _ => pow_nonneg h0 k]
    exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_pow h0 k
  unfold Hierarchy.endCount
  simp only [e]
  rw [← ENNReal.tsum_geometric]
  refine tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij => ?_)
    ((tendsto_add_atTop_iff_nat 1).2 (ENNReal.tendsto_nat_tsum _))
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hij))

include hv in
/-- **The count is finite exactly if one round contributes less than 1.**

* `Ar`: the robot's actions (implicit)
* `hv`, `hp`, `hω`: `0 < v`; `0 ≤ p₀`; `0 ≤ ω`
* `m`, `ar`, `d`: the number of things, the action of the robot and the time of a round
* `v`: the volume (implicit), with `hv`: it is positive
* `ζ`: the exponent
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is not negative
* `ω`: the discount rate (implicit), with `hω`: it is not negative
* `Vbar`: the counts at the edge, which is never reached

The result is the equivalence. -/
theorem endCount_ne_top_iff (ζ : ℝ) {p₀ ω : ℝ} (hp : 0 ≤ p₀) (hω : 0 ≤ ω)
    (Vbar : (Sit Unit fun _ => Unit) → ℝ) :
    (hier m v ar d).endCount ζ p₀ ω Vbar () here ≠ ⊤ ↔ ratio m d ζ p₀ ω v < 1 := by
  rw [endCount_eq m hv ar d ζ hp hω, ENNReal.inv_ne_top, ne_eq, tsub_eq_zero_iff_le, not_le,
    ENNReal.ofReal_lt_one]

/-- **How long a round must take.** If each thing has the volume `p₀` and a round surely takes the
time `t`, the count is finite exactly if `ζ ω t` is larger than the logarithm of the number of
things.

* `Ar`: the robot's actions (implicit)
* `hm`, `hp`, `hω`, `ht`: `0 < m`; `0 < p₀`; `0 ≤ ω`; `0 ≤ t`
* `m`, `ar`: the number of things and the action of the robot, with `hm`: there is a thing to do
* `ζ`: the exponent
* `p₀`: the yardstick, which is the volume of each thing (implicit), with `hp`: it is positive
* `ω`: the discount rate (implicit), with `hω`: it is not negative
* `t`: the time of a round (implicit), with `ht`: it is not negative
* `Vbar`: the counts at the edge, which is never reached

The result is the equivalence. -/
theorem endCount_ne_top_iff_time (hm : 0 < m) (ζ : ℝ) {p₀ ω t : ℝ} (hp : 0 < p₀) (hω : 0 ≤ ω)
    (ht : 0 ≤ t) (Vbar : (Sit Unit fun _ => Unit) → ℝ) :
    (hier m p₀ ar (RandTime.sure t)).endCount ζ p₀ ω Vbar () here ≠ ⊤ ↔
      Real.log m < ζ * (ω * t) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have e : ratio m (RandTime.sure t) ζ p₀ ω p₀ = Real.exp (Real.log m - ζ * (ω * t)) := by
    rw [ratio, termReal, RandTime.disc_sure ω ht, div_self hp.ne', Real.one_rpow, one_mul,
      expFactor, ← Real.exp_mul, Real.exp_sub, Real.exp_log hm', div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [endCount_ne_top_iff m hp ar _ ζ hp.le hω, e, Real.exp_lt_one_iff, sub_neg]

/-- Time runs on if a round takes time.

* `Ar`: the robot's actions (implicit)
* `hv`: `0 < v`
* `m`, `ar`, `d`: the number of things, the action of the robot and the time of a round
* `v`: the volume (implicit), with `hv`: it is positive
* `hd`: a round takes time, with a positive chance at least

The result is `Hierarchy.RunsOn`. -/
theorem runsOn (hv : 0 < v) (hd : 0 < d) : (hier m v ar d).RunsOn := by
  refine (sound m hv ar d).runsOn_of_steps fun ω hω =>
    ⟨1, RandTime.disc ω d, RandTime.disc_lt_one hω hd, fun s => ?_⟩
  show Meas.expect ((hier m v ar d).lowKern (RandTime.disc ω) s) (fun _ => (1 : ℝ)) ≤ _
  rcases s with _ | ⟨ix, up⟩
  · exact (RandTime.disc_mem hω.le d).1.le
  · have hk : (hier m v ar d).lowKern (RandTime.disc ω) (ix :: up) =
        Meas.bind (Meas.pure (d, ())) fun m : RandTime × Unit =>
          RandTime.disc ω m.1 • Meas.pure ((⟨ix.1, m.2⟩ : Σ _ : Unit, Unit) :: up) := rfl
    rw [hk, Meas.expect_bind, Meas.expect_pure, Meas.expect_smul, Meas.expect_pure, smul_eq_mul,
      mul_one]

/-- The power is `-(1/η) log₂` of its lack of power, also for `-∞` and `∞`.

* `hη`: `0 < η`
* `η`: the exponent (implicit), with `hη`: it is positive
* `x`: the power

The result is the equation. -/
theorem bits_lack {η : ℝ} (hη : 0 < η) (x : EReal) : bits (-(1 / η)) (lack η x) = x := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have e : -(η * Real.log 2) * (-(1 / η) / Real.log 2) = 1 := by
    field_simp
  rw [bits_eq, lack, ← ENNReal.rpow_mul, e, ENNReal.rpow_one, EReal.log_exp]

/-- **Where nothing changes, long-term power is the power now**, in the unit `κ = 1`; also where it
is `∞`.

* `Ar`: the robot's actions (implicit)
* `hv`, `hn`, `hκ`, `hp`: `0 < v`; `n.Ok`; `n.κ = 1`; `0 < p₀`
* `hV`, `hB`: `∀ (h : Unit) (s : Sit Unit fun x ↦ Unit), 1 ≤ Vbar h s`; `∀ (s : Sit Unit fun x ↦
  Unit), B ≤ Lbar s`
* `m`, `ar`, `d`: the number of things, the action of the robot and the time of a round
* `v`: the volume (implicit), with `hv`: it is positive
* `hd`: a round takes time
* `n`: the six numbers (implicit), with `hn`: their signs, and `hκ`: the unit is 1
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `Vbar`, `Lbar`, `B`: the values at the edge, which is never reached, and a number (implicit), with
  `hV`: the counts are at least 1, and `hB`: long-term power there is at least this number

The result is the equation. -/
theorem long_eq (hv : 0 < v) (hd : 0 < d) {n : Numbers} (hn : n.Ok) (hκ : n.κ = 1) {p₀ : ℝ}
    (hp : 0 < p₀) {Vbar : Unit → (Sit Unit fun _ => Unit) → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s)
    {Lbar : (Sit Unit fun _ => Unit) → ℝ} {B : ℝ} (hB : ∀ s, B ≤ Lbar s) :
    (endlessMetric n p₀).L Unit Unit (fun _ => Unit) (hier m v ar d) Vbar Lbar here =
      (endlessMetric n p₀).P Unit Unit (fun _ => Unit) (hier m v ar d) Vbar here := by
  have hs := sound m hv ar d
  set P := (endlessMetric n p₀).P Unit Unit (fun _ => Unit) (hier m v ar d) Vbar
  set C := lowOf n.η (0 - 1 / n.ξ * Real.logb 2 (∑ h, (hier m v ar d).humans h))
  have hC' : ∀ s, lack n.η (P s) ≤ ENNReal.ofReal C := lack_power_le hs hV hn hp
  have hC : ∀ s, (lack n.η (P s)).toReal ≤ C := fun s =>
    ENNReal.toReal_le_of_le_ofReal (lowOf_pos _ _).le (hC' s)
  have hsol : (hier m v ar d).LowSolves n.η n.κ n.ωr P Lbar fun s => match s with
      | [] => lowOf n.η (Lbar [])
      | ix :: up => (lack n.η (P (ix :: up))).toReal := by
    refine ⟨fun s μ hμ => ?_, fun s _ he => ?_, fun ix up _ _ => ?_⟩
    · rcases s with _ | ⟨ix, up⟩ <;> exact absurd hμ (Option.some_ne_none _).symm
    · rcases s with _ | ⟨ix, up⟩
      · rfl
      · exact absurd he Bool.false_ne_true
    · refine Eq.symm ((Meas.expect_pure _ _).trans ?_)
      show (lack n.η (P (ix :: up))).toReal * (n.κ * (1 - RandTime.disc n.ωr d)) +
        RandTime.disc n.ωr d * (lack n.η (P (ix :: up))).toReal = _
      rw [hκ]
      ring
  have h1 := long_only hs (runsOn m ar d hv hd) hV hn hp hB hsol
    ⟨max (lowOf n.η B) C, fun s => ?_⟩ here
  · have hne : lack n.η (P here) ≠ ⊤ := ((hC' here).trans_lt ENNReal.ofReal_lt_top).ne
    refine h1.trans ?_
    show bits (-(1 / n.η)) (ENNReal.ofReal (lack n.η (P here)).toReal) = _
    rw [ENNReal.ofReal_toReal hne, bits_lack hn.η_pos]
  · rcases s with _ | ⟨ix, up⟩
    · rw [abs_of_nonneg (lowOf_pos _ _).le]
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two
        (neg_le_neg (mul_le_mul_of_nonneg_left (hB []) hn.η_pos.le))).trans (le_max_left _ _)
    · rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact (hC _).trans (le_max_right _ _)

/-- **Where time stands still, long-term power is what stands at the cut**: if a round takes no
time, the play that is cut after `k` steps has the long-term power that is written at the cut, for
every `k`.

* `Ar`: the robot's actions (implicit)
* `hv`, `hn`, `hp`, `hV`: `0 < v`; `n.Ok`; `0 < p₀`; `∀ (h : Unit) (s : Sit Unit fun x ↦ Unit), 1 ≤
  Vbar h s`
* `hk`: `1 ≤ k`
* `m`, `ar`: the number of things and the action of the robot
* `v`: the volume (implicit), with `hv`: it is positive
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `Vbar`: the counts at the edge (implicit), with `hV`: they are at least 1
* `Lbar`: long-term power at the edge, which is never reached
* `b`: long-term power at the cut
* `k`: the number of steps (implicit), with `hk`: it is at least 1

The result is the equation. -/
theorem still (hv : 0 < v) {n : Numbers} (hn : n.Ok) {p₀ : ℝ} (hp : 0 < p₀)
    {Vbar : Unit → (Sit Unit fun _ => Unit) → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s)
    (Lbar : (Sit Unit fun _ => Unit) → ℝ) (b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (endlessMetric n p₀).L Unit Unit (fun _ => Unit × ℕ) (hier m v ar 0).cut
      (fun h => cutEdge 1 (Vbar h)) (cutEdge b Lbar) (cutStart k here) = (b : EReal) := by
  have h0 : RandTime.disc n.ωr 0 = 1 := by
    have h := RandTime.disc_add n.ωr 0 0
    rw [add_zero] at h
    have h1 := (RandTime.disc_mem hn.ωr_pos.le 0).1
    exact (mul_right_cancel₀ h1.ne' (h.symm.trans (one_mul _).symm))
  have key : ∀ k, (hier m v ar 0).cutLow ((hier m v ar 0).lackCut n p₀ Vbar)
      (fun d => n.κ * (1 - RandTime.disc n.ωr d)) (RandTime.disc n.ωr)
      (fun s => lowOf n.η (Lbar s)) (lowOf n.η b) k here = lowOf n.η b := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      refine ((hier m v ar 0).lowStep_move _ _ _ _ _ (ix := ⟨(), ()⟩) (up := []) rfl rfl).trans
        ((Meas.expect_pure _ _).trans ?_)
      show _ * (n.κ * (1 - RandTime.disc n.ωr 0)) + RandTime.disc n.ωr 0 *
        (hier m v ar 0).cutLow _ _ _ _ _ k here = _
      rw [ih, h0]
      ring
  refine (congrArg (bits (-(1 / n.η)))
    (endLow_cut (sound m hv ar 0) hV hn hp Lbar b hk here)).trans ?_
  rw [key, ← lack_coe, bits_lack hn.η_pos]

end Rounds

end SafeAgents
