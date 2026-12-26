import Trial.Power.VersionsCutTimeParts

/-!
# The value `V_L` of a play that is cut at a time

A play is cut at the time `T`, or after `n` steps if that comes first. `Hierarchy.timedLow` is its
value `V_L` for long-term power: a stay counts as far as it lies before `T`, the value at the edge
counts if the edge is reached by `T`, and at each of the two cuts a given number is written. The
power of all in each situation is that of the play without a cut.

* `timedLow_hand`, `timedLow_edge`, `timedLow_move`: the three cases of a step.
* **`timedLow_bounds`**: For every number of steps, the cut at `T` changes the value by at most `C`
  times the weight of what is still to come after `T`, where `C` bounds all that can count. The
  proof goes move by move (`move_bounds`).

The limits are in `Trial/Power/VersionsCutTimeLong.lean`.
-/

namespace SafeAgents

open MeasureTheory WholeMetric Endless

variable {H A Ar ι : Type} {St : ι → Type}

/-- **the value `V_L` of a play that is cut at `T` or after `n` steps**, whichever comes first. A
stay counts as far as it lies before `T`, and the value at the edge counts if the edge is reached by
`T`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `ω`: the discount rate
* `T`: the time of the cut
* `κ`: the weight of a stay without end
* `low`: what the power of all counts in each situation, `2^(−η P)`
* `VLbar`: the value at the edge
* `b`: the number that is written at the time `T`, if the play still goes on
* `b'`: the number that is written after `n` steps, if the play still goes on before `T`
* the last three arguments: the number `n` of steps, the law of the time that has passed so far, and
  the present situation

The result is a real. -/
noncomputable def Hierarchy.timedLow (Hy : Hierarchy ℝ RandTime H A Ar ι St) (ω T κ : ℝ)
    (low VLbar : Sit ι St → ℝ) (b b' : ℝ) : ℕ → Measure ℝ → Sit ι St → ℝ
  | 0, m, _ => duePart ω T m * b'
  | n + 1, m, s => match Hy.hand s, s with
    | some μ, _ => Meas.expect μ (timedLow Hy ω T κ low VLbar b b' n m)
    | none, [] => duePart ω T m * VLbar []
    | none, ix :: up => if (Hy.model ix.1).terminal ix.2 then duePart ω T m * VLbar (ix :: up) else
        Meas.expect ((Hy.model ix.1).moveLaw ix.2) fun x =>
          low (ix :: up) * (κ * (nearPart ω T m - nearPart ω T (m ∗ x.1.law))) +
            b * (expFactor ω T * (byChance T m - byChance T (m ∗ x.1.law))) +
            timedLow Hy ω T κ low VLbar b b' n (m ∗ x.1.law) ((⟨ix.1, x.2⟩ : Σ i, St i) :: up)

variable {Hy : Hierarchy ℝ RandTime H A Ar ι St} {ω T κ : ℝ} {low VLbar : Sit ι St → ℝ} {b b' : ℝ}

/-- where a hand-over is due the value is the mean over the situations that it may lead to.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ω`, `T`, `κ`, `low`, `VLbar`, `b`, `b'`: as in
  `Hierarchy.timedLow` (implicit)
* `s`, `μ`: the situation, and the law of the hand-over (implicit)
* `hμ`: it is due there
* `n`, `m`: the number of steps left after it, and the law of the time that has passed

The result is the equation. -/
theorem timedLow_hand {s : Sit ι St} {μ : Meas ℝ (Sit ι St)} (hμ : Hy.hand s = some μ) (n : ℕ)
    (m : Measure ℝ) : Hy.timedLow ω T κ low VLbar b b' (n + 1) m s
      = Meas.expect μ (Hy.timedLow ω T κ low VLbar b b' n m) := by
  unfold Hierarchy.timedLow
  rw [hμ]

/-- at the edge the value counts if the edge is reached by `T`.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ω`, `T`, `κ`, `low`, `VLbar`, `b`, `b'`: as in
  `Hierarchy.timedLow` (implicit)
* `s`: the situation (implicit)
* `hs`: it is at the edge
* `n`, `m`: a number of steps, and the law of the time that has passed

The result is the equation. -/
theorem timedLow_edge {s : Sit ι St} (hs : Hy.IsEdge s) (n : ℕ) (m : Measure ℝ) :
    Hy.timedLow ω T κ low VLbar b b' (n + 1) m s = duePart ω T m * VLbar s := by
  unfold Hierarchy.timedLow
  rw [hs.1]
  cases s with
  | nil => rfl
  | cons ix up => exact ite_eq_left hs.2

/-- in a move the value is the mean of three parts: the stay before `T`, the number that is written
at `T` if `T` passes in this move, and what comes after the move.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ω`, `T`, `κ`, `low`, `VLbar`, `b`, `b'`: as in
  `Hierarchy.timedLow` (implicit)
* `ix`, `up`: the finest model with its state, and the chain above it (implicit)
* `hh`, `ht`: no hand-over is due, and the state is not terminal
* `n`, `m`: the number of steps left after the move, and the law of the time that has passed

The result is the equation. -/
theorem timedLow_move {ix : Σ i, St i} {up : Sit ι St} (hh : Hy.hand (ix :: up) = none)
    (ht : (Hy.model ix.1).terminal ix.2 = false) (n : ℕ) (m : Measure ℝ) :
    Hy.timedLow ω T κ low VLbar b b' (n + 1) m (ix :: up)
      = Meas.expect ((Hy.model ix.1).moveLaw ix.2) fun x =>
          low (ix :: up) * (κ * (nearPart ω T m - nearPart ω T (m ∗ x.1.law))) +
            b * (expFactor ω T * (byChance T m - byChance T (m ∗ x.1.law))) +
            Hy.timedLow ω T κ low VLbar b b' n (m ∗ x.1.law)
              ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) := by
  have h1 : ¬ (Hy.model ix.1).terminal ix.2 = true := by rw [ht]; exact Bool.false_ne_true
  rw [Hierarchy.timedLow.eq_4 Hy ω T κ low VLbar b b' m n ix up hh]
  exact ite_eq_right h1

/-- one move: if after the move the two values are close, so are they before it.

* `ω`, `T`: the discount rate and the time of the cut (implicit)
* `hω`, `hT`: they are not negative
* `m`: the law of the time that has passed (implicit)
* `hm`: no time is negative, and the mass is at most 1
* `d`: the time that the move takes
* `C`, `l`, `κ`, `b`: the bound, what the power of all counts now, the weight of a stay without end,
  the number at the time `T` (implicit)
* `h3`, `h4`, `hb`: `l κ` and `b` lie between 0 and `C`
* `V`, `W`: the two values after the move, without and with the cut at `T` (implicit)
* `h`: how close `W` and `V` are

The result is the same pair of inequalities before the move. -/
theorem move_bounds (hω : 0 ≤ ω) (hT : 0 ≤ T) {m : Measure ℝ} (hm : IsTimeLaw m) (d : RandTime)
    {C l V W : ℝ} (h3 : 0 ≤ l * κ) (h4 : l * κ ≤ C) (hb : 0 ≤ b ∧ b ≤ C)
    (h : W ≤ laplace ω (m ∗ d.law) * V + C * (expFactor ω T * byChance T (m ∗ d.law)) ∧
      laplace ω (m ∗ d.law) * V ≤ W + C * farPart ω T (m ∗ d.law)) :
    l * (κ * (nearPart ω T m - nearPart ω T (m ∗ d.law))) +
        b * (expFactor ω T * (byChance T m - byChance T (m ∗ d.law))) + W
      ≤ laplace ω m * (l * (κ * (1 - RandTime.disc ω d)) + RandTime.disc ω d * V)
        + C * (expFactor ω T * byChance T m) ∧
    laplace ω m * (l * (κ * (1 - RandTime.disc ω d)) + RandTime.disc ω d * V)
      ≤ l * (κ * (nearPart ω T m - nearPart ω T (m ∗ d.law))) +
          b * (expFactor ω T * (byChance T m - byChance T (m ∗ d.law))) + W
        + C * farPart ω T m := by
  have e1 := near_add_far hω hT hm
  have e2 := near_add_far hω hT (hm.conv d.isTimeLaw)
  have h5 := sub_nonneg.2 (parts_later hω hT hm d).2
  have h7 := mul_nonneg (expFactor_pos ω T).le (sub_nonneg.2 (byChance_later (T := T) hm d))
  rw [laplace_zero_later hm] at e2
  have e4 : nearPart ω T m - nearPart ω T (m ∗ d.law) = laplace ω m * (1 - RandTime.disc ω d)
      - (farPart ω T m - farPart ω T (m ∗ d.law)) := by
    rw [mul_sub, mul_one, ← laplace_later hm]
    linarith
  rw [laplace_later hm] at h
  rw [e4]
  constructor
  · linarith [h.1, mul_nonneg h3 h5, mul_le_mul_of_nonneg_right hb.2 h7]
  · linarith [h.2, mul_le_mul_of_nonneg_right h4 h5, mul_nonneg hb.1 h7]

/-- **the cut at `T` changes the value by at most `C` times what is still to come after `T`**, for
every number of steps.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ω`, `T`, `κ`, `low`, `VLbar`, `b`, `b'`: as in
  `Hierarchy.timedLow` (implicit)
* `hs`: the data of the hierarchy are sound
* `hω`, `hT`: the discount rate and the time of the cut are not negative
* `C`: a bound (implicit)
* `hl`: what a stay without end counts lies between 0 and `C`
* `he`: the value at the edge lies between 0 and `C`
* `hb`, `hb'`: the two numbers at the cut lie between 0 and `C`
* `n`, `m`, `s`: the number of steps that are looked at, the law of the time so far, and the
  situation

The result is the pair of inequalities, for each number `n` of steps, each law of the time that has
passed and each situation. The value without a limit in time is that of the play that is cut after
`n` steps, with the number `b'` there. -/
theorem timedLow_bounds (hs : Hy.Sound) (hω : 0 ≤ ω) (hT : 0 ≤ T) {C : ℝ}
    (hl : ∀ s, 0 ≤ low s * κ ∧ low s * κ ≤ C) (he : ∀ s, 0 ≤ VLbar s ∧ VLbar s ≤ C)
    (hb : 0 ≤ b ∧ b ≤ C) (hb' : 0 ≤ b' ∧ b' ≤ C) :
    ∀ n m s, IsTimeLaw m →
      Hy.timedLow ω T κ low VLbar b b' n m s
        ≤ laplace ω m * Hy.cutLow (fun _ => low) (fun d => κ * (1 - RandTime.disc ω d))
            (RandTime.disc ω) VLbar b' n s + C * (expFactor ω T * byChance T m) ∧
      laplace ω m * Hy.cutLow (fun _ => low) (fun d => κ * (1 - RandTime.disc ω d))
            (RandTime.disc ω) VLbar b' n s
        ≤ Hy.timedLow ω T κ low VLbar b b' n m s + C * farPart ω T m := by
  have hF : ∀ m, 0 ≤ farPart ω T m := fun m => integral_nonneg fun t => (expFactor_pos ω _).le
  have hC : 0 ≤ C := hb.1.trans hb.2
  have hB : ∀ m, 0 ≤ C * (expFactor ω T * byChance T m) := fun m =>
    mul_nonneg hC (mul_nonneg (expFactor_pos ω T).le measureReal_nonneg)
  have edge : ∀ {m : Measure ℝ} {v : ℝ}, IsTimeLaw m → 0 ≤ v ∧ v ≤ C →
      duePart ω T m * v ≤ laplace ω m * v + C * (expFactor ω T * byChance T m) ∧
      laplace ω m * v ≤ duePart ω T m * v + C * farPart ω T m := fun {m v} hm hv => by
    obtain ⟨h1, h2⟩ := due_bounds hω hT hm
    constructor
    · linarith [mul_le_mul_of_nonneg_right h1 hv.1, hB m]
    · nlinarith [mul_le_mul_of_nonneg_right h2 hv.1, mul_le_mul_of_nonneg_left hv.2 (hF m)]
  intro n
  induction n with
  | zero => exact fun m s hm => edge hm hb'
  | succ n ih =>
    intro m s hm
    by_cases hc : Hy.IsEdge s
    · have e : Hy.cutLow (fun _ => low) (fun d => κ * (1 - RandTime.disc ω d)) (RandTime.disc ω)
          VLbar b' (n + 1) s = VLbar s := Hy.lowStep_edge _ _ _ _ _ hc.1 hc.2
      rw [timedLow_edge hc, e]
      exact edge hm (he s)
    · rcases Hierarchy.hand_or_move hc with ⟨μ, hμ⟩ | ⟨ix, up, rfl, hh, ht⟩
      · have hp := hs.hand_prob hμ
        have e : Hy.cutLow (fun _ => low) (fun d => κ * (1 - RandTime.disc ω d)) (RandTime.disc ω)
            VLbar b' (n + 1) s = Meas.expect μ (Hy.cutLow (fun _ => low)
              (fun d => κ * (1 - RandTime.disc ω d)) (RandTime.disc ω) VLbar b' n) :=
          Hy.lowStep_hand _ _ _ _ _ hμ
        rw [timedLow_hand hμ, e, ← expect_mul_left]
        constructor
        · refine (Meas.expect_mono hp.1 fun s' _ => (ih m s' hm).1).trans ?_
          rw [Meas.expect_add_fun, expect_const, hp.2, one_mul]
        · refine (Meas.expect_mono hp.1 fun s' _ => (ih m s' hm).2).trans ?_
          rw [Meas.expect_add_fun, expect_const, hp.2, one_mul]
      · have hp := (hs.model ix.1).move_prob ix.2 ht
        have e : Hy.cutLow (fun _ => low) (fun d => κ * (1 - RandTime.disc ω d)) (RandTime.disc ω)
            VLbar b' (n + 1) (ix :: up) = _ := Hy.lowStep_move _ _ _ _ _ hh ht
        have key := fun x : RandTime × St ix.1 =>
          move_bounds (κ := κ) hω hT hm x.1 (hl (ix :: up)).1 (hl (ix :: up)).2 hb
            (ih _ ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) (hm.conv x.1.isTimeLaw))
        rw [timedLow_move hh ht, e, ← expect_mul_left]
        constructor
        · refine (Meas.expect_mono hp.1 fun x _ => (key x).1).trans ?_
          rw [Meas.expect_add_fun, expect_const, hp.2, one_mul]
        · refine (Meas.expect_mono hp.1 fun x _ => (key x).2).trans ?_
          rw [Meas.expect_add_fun, expect_const, hp.2, one_mul]

end SafeAgents
