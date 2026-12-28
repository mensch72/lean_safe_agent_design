import Trial.Rules.RoughSharp

/-!
# Errors of single steps add up, whatever they come from

`RoughHier.lean` compares two hierarchies in which every chance and every duration is right up to a
factor. A model can also be wrong in other ways: volumes can be wrong, the model can lack waypoints
that people have, or it can put some chance in the wrong place. This file shows that one need not
look at each of these cases for a whole play.

Take the values of the metric in a first hierarchy, and put them into the *one-step formula* of a
second one: the formula that computes the count, or `V_L`, before a move from the values after the
move. The result is a little off from the value of the first hierarchy, say by `εV` bits for each
person's power and by `εL` bits for the long-term level (`StepNear`). Then with at most `n` moves
left

* each `I_h` and `P` of the two hierarchies differ by at most `ε₀ + n εV` bits, and `L` by at most
  `ε₀ + εV + εL + (n − 1) max(εV, εL)` bits, if the robot does the same in both (`steps_fixed`);
  here `ε₀` is the difference at the edge;
* all levels differ by at most `λ^n (ε₀ + n (εV + εL))` bits, and the robot's probabilities by at
  most this factor in bits, if the robot follows the soft rule in each of them, with the known
  number `λ = 1 + 2β max(1, 1/η)` (`steps_rule`).

Either hierarchy can be the model and the other one the truth. So one can put the true later values
into the formula of the model, or the later values of the model into the true formula. In the second
case one asks in each situation: *if everything after this move were as the model says, how wrong
would the model be about this move?*

`RoughMissing.lean` says how large the errors of single steps are for wrong volumes, for missing
waypoints and for misplaced chance.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

/-- **The one-step formula of the count**: `1 + ∑_y v_y^(1−ζ) q_y^ζ W(s_y)`, for given behaviour of
the robot in this move and given counts `W` after it.

* `H`, `A`, `Ar`, `ι`, `St`: as in `OpenHier` (implicit)
* `N`: the hierarchy with its numbers
* `q`: the probability of each action of the robot in this move
* `W`: a count for each situation after the move
* `h`: the human player
* `ix`, `up`: the situation before the move: the finest model with its state, and the rest

The result is a number. -/
noncomputable def stepV (N : OpenHier H A Ar ι St) (q : Ar → ℝ) (W : Sit ι St → ℝ) (h : H)
    (ix : Σ i, St i) (up : Sit ι St) : ℝ :=
  1 + ∑ y ∈ (N.base.model ix.1).ways h ix.2,
    termReal N.par.ζ ((N.base.model ix.1).wayW h y / N.par.p₀)
        (∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
          q a * Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH)) *
      W ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)

/-- **The one-step formula of `V_L`**: the lack of power during the move and what comes after it.

* `H`, `A`, `Ar`, `ι`, `St`: as in `OpenHier` (implicit)
* `N`: the hierarchy with its numbers
* `q`: the probability of each action of the robot in this move
* `P`: the power of all during the move
* `W`: a value of `V_L` for each situation after the move
* `ix`, `up`: the situation before the move: the finest model with its state, and the rest

The result is a number. -/
noncomputable def stepVL (N : OpenHier H A Ar ι St) (q : Ar → ℝ) (P : ℝ) (W : Sit ι St → ℝ)
    (ix : Σ i, St i) (up : Sit ι St) : ℝ :=
  ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
    q a * Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
      (2 : ℝ) ^ (-(N.par.η * P)) * stayExp N.par.ωr m.1 +
        expFactor N.par.ωr m.1 * W ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)

/-- the expected value after an action of the robot.

* `H`, `A`, `Ar`, `ι`, `St`: as in `OpenHier` (implicit)
* `N`: the hierarchy
* `W`: a value for each situation after the move
* `ix`, `up`: the situation before the move: the finest model with its state, and the rest
* `a`: the action

The result is a number. -/
noncomputable def stepAfter (N : OpenHier H A Ar ι St) (W : Sit ι St → ℝ) (ix : Σ i, St i)
    (up : Sit ι St) (a : Ar) : ℝ :=
  Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
    W ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)

end OpenHier

namespace Rough

/-- **The one-step formulas of a second hierarchy, with the values of a first one put in, are nearly
right.** The two hierarchies can differ in the waypoints and their volumes, in chances and durations
and in the numbers `p₀`, `ω_H` and `ω_r`.

* `H`: the human players (implicit)
* `[Fintype H]`: there are finitely many
* `A`, `Ar`, `ι`, `St`: the players' actions, the robot's actions, the models and their states
  (implicit)
* `N`: the first hierarchy, whose values are put in
* `N'`: the second hierarchy, whose one-step formulas are used
* `p`: the behaviour of the robot in the first hierarchy
* `εV`: the error of a step for the power of each person, in bits
* `εL`: the error of a step for the long-term level, in bits
* `ε₀`: the error at the edge of the hierarchy, in bits

The result is the statement that all of the following hold. -/
structure StepNear [Fintype H] (N N' : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (εV εL ε₀ : ℝ) : Prop where
  /-- the exponent `ζ` is the same -/
  zeta : N'.par.ζ = N.par.ζ
  /-- the exponent `ξ` is the same -/
  xi : N'.par.ξ = N.par.ξ
  /-- the exponent `η` is the same -/
  eta : N'.par.η = N.par.η
  /-- the number `β` of the robot's rule is the same -/
  beta : N'.par.β = N.par.β
  /-- the same humans count -/
  humans : N'.base.humans = N.base.humans
  /-- a finer model is entered or left in the same situations -/
  hand_none : ∀ s, N.base.hand s = none ↔ N'.base.hand s = none
  /-- the plays end in the same states -/
  terminal : ∀ i x, (N'.base.model i).terminal x = (N.base.model i).terminal x
  /-- the robot has the same actions in each state -/
  menu : ∀ i x, (N'.base.model i).robotMenu x = (N.base.model i).robotMenu x
  /-- at a hand-over: the mean of the first counts under the second law -/
  handV : ∀ s μ', N'.base.hand s = some μ' → ∀ h,
    Upto (N.par.ζ * εV) (N.V p h s) (Meas.expect μ' (N.V p h))
  /-- at a hand-over: the mean of the first values of `V_L` under the second law -/
  handVL : ∀ s μ', N'.base.hand s = some μ' →
    Upto (N.par.η * εL) (N.VL p s) (Meas.expect μ' (N.VL p))
  /-- at a move: the count -/
  moveV : ∀ ix up, N.Moves (ix :: up) → ∀ h,
    Upto (N.par.ζ * εV) (N.V p h (ix :: up)) (N'.stepV (p (ix :: up)) (N.V p h) h ix up)
  /-- at a move: `V_L` -/
  moveVL : ∀ ix up, N.Moves (ix :: up) →
    Upto (N.par.η * εL) (N.VL p (ix :: up))
      (N'.stepVL (p (ix :: up)) (N.P p (ix :: up)) (N.VL p) ix up)
  /-- at a move: the value after each action of the robot -/
  after : ∀ ix up, N.Moves (ix :: up) → ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
    Upto (N.par.η * εL) (N.stepAfter (N.VL p) ix up a) (N'.stepAfter (N.VL p) ix up a)
  /-- the counts at the edge of the hierarchy are right up to `ε₀` bits of power -/
  edgeV : ∀ h s, Upto (N.par.ζ * ε₀) (N.edgeV h s) (N'.edgeV h s)
  /-- so are the values of `V_L` there -/
  edgeVL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)

section Steps

variable [Fintype H] {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ} {εV εL ε₀ : ℝ}

/-- the edges of the two hierarchies are the same.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `StepNear` (implicit)
* `N`, `N'`, `p`, `εV`, `εL`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: `StepNear N N' p εV εL ε₀`
* `s`: the situation

The result is the equation. -/
theorem StepNear.atEdge (h : StepNear N N' p εV εL ε₀) (s : Sit ι St) :
    N'.base.atEdge s = N.base.atEdge s := by
  cases s with
  | nil => rfl
  | cons ix up => exact h.terminal ix.1 ix.2

/-- the robot has the same actions in both.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `StepNear` (implicit)
* `N`, `N'`, `p`, `εV`, `εL`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: `StepNear N N' p εV εL ε₀`
* `s`: the situation

The result is the equation. -/
theorem StepNear.menuAt (h : StepNear N N' p εV εL ε₀) (s : Sit ι St) :
    N'.base.menuAt s = N.base.menuAt s := by
  cases s with
  | nil => rfl
  | cons ix up => exact h.menu ix.1 ix.2

/-- the robot has a choice in the same situations.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `StepNear` (implicit)
* `N`, `N'`, `p`, `εV`, `εL`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: `StepNear N N' p εV εL ε₀`
* `s`: the situation

The result is the equivalence. -/
theorem StepNear.moves (h : StepNear N N' p εV εL ε₀) (s : Sit ι St) :
    N'.Moves s ↔ N.Moves s := by
  unfold OpenHier.Moves
  rw [h.atEdge s, h.hand_none s]

/-- the same behaviours are possible in both.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `StepNear` (implicit)
* `N`, `N'`, `p`, `εV`, `εL`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: `StepNear N N' p εV εL ε₀`
* `q`: a behaviour (implicit)

The result is the equivalence. -/
theorem StepNear.laws (h : StepNear N N' p εV εL ε₀) {q : Sit ι St → Ar → ℝ} :
    N'.Laws q ↔ N.Laws q := by
  unfold OpenHier.Laws
  simp only [h.moves, h.menuAt]

omit [Fintype H] in
/-- **One step of the count**: if the robot's probabilities are those of a second behaviour, all
shifted by about `τ` bits, and if the counts after the move are right up to `a` bits, then the count
before the move is shifted by `τ` bits, up to `a + x` bits.

* `H`, `A`, `Ar`, `ι`, `St`, `N'`: the hierarchy (implicit)
* `hS`: its numbers make sense
* `q`, `q'`: two behaviours of the robot in this move (implicit)
* `W`, `W'`: two counts for each situation after the move (implicit)
* `h`: the human player
* `ix`, `up`: the situation before the move
* `τ`, `x`, `a`: the shift and the two errors, in bits (implicit)
* `hx`: the shift is at most `x` bits
* `ha`: `a` is not negative
* `hq`, `hq'`: the probabilities are not negative
* `hr`: the second behaviour is the first one shifted by `τ` bits, up to `x` bits
* `hW`, `hW'`: the counts are not negative
* `hl`: after the move the counts are right up to `a` bits of power

The result: the two one-step values are right up to this factor. -/
theorem stepV_upto {N' : OpenHier H A Ar ι St} (hS : N'.Sound) {q q' : Ar → ℝ}
    {W W' : Sit ι St → ℝ} (h : H) (ix : Σ i, St i) (up : Sit ι St) {τ x a : ℝ} (hx : |τ| ≤ x)
    (ha : 0 ≤ a) (hq : ∀ b, 0 ≤ q b) (hq' : ∀ b, 0 ≤ q' b)
    (hr : ∀ b ∈ (N'.base.model ix.1).robotMenu ix.2, Upto x (q' b) ((2 : ℝ) ^ τ * q b))
    (hW : ∀ s, 0 ≤ W s) (hW' : ∀ s, 0 ≤ W' s)
    (hl : ∀ y ∈ (N'.base.model ix.1).ways h ix.2,
      Upto (N'.par.ζ * a) (W ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))
        (W' ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))) :
    Upto (N'.par.ζ * (a + x)) ((2 : ℝ) ^ (N'.par.ζ * τ) * N'.stepV q W h ix up)
      (N'.stepV q' W' h ix up) := by
  have hζ := hS.zeta
  have x0 : 0 ≤ x := (abs_nonneg τ).trans hx
  have t0 : (0 : ℝ) < 2 ^ τ := Real.rpow_pos_of_pos two_pos τ
  unfold OpenHier.stepV
  rw [mul_add ((2 : ℝ) ^ _) 1, mul_one, mul_sum]
  refine Upto.add ?_ (upto_sum _ fun y hy => ?_)
  · have h1 : Upto (N'.par.ζ * (a + x)) ((2 : ℝ) ^ (N'.par.ζ * τ)) (2 ^ (0 : ℝ)) := by
      refine upto_two_rpow ?_
      rw [sub_zero, abs_mul, abs_of_pos hζ]
      exact mul_le_mul_of_nonneg_left (by linarith) hζ.le
    rwa [Real.rpow_zero] at h1
  · have w0 : 0 ≤ (N'.base.model ix.1).wayW h y / N'.par.p₀ := by
      refine div_nonneg (mul_nonneg ?_ (hS.stateW _ _)) hS.unit
      cases y.1 with
      | none => exact zero_le_one
      | some a => exact hS.actW _ _ a
    have e0 : ∀ b, 0 ≤ Meas.expect (N'.aimOf ix.1 h ix.2 y b) (expFactor N'.par.ωH) := fun b =>
      expect_nonneg (hS.aim _ _ _ _ _) fun d _ => (Real.exp_pos _).le
    set S := ∑ b ∈ (N'.base.model ix.1).robotMenu ix.2,
      q b * Meas.expect (N'.aimOf ix.1 h ix.2 y b) (expFactor N'.par.ωH) with hSdef
    set S' := ∑ b ∈ (N'.base.model ix.1).robotMenu ix.2,
      q' b * Meas.expect (N'.aimOf ix.1 h ix.2 y b) (expFactor N'.par.ωH) with hSdef'
    have s0 : 0 ≤ S := sum_nonneg fun b _ => mul_nonneg (hq b) (e0 b)
    have s0' : 0 ≤ S' := sum_nonneg fun b _ => mul_nonneg (hq' b) (e0 b)
    have h1 : Upto x ((2 : ℝ) ^ τ * S) S' := by
      rw [hSdef, hSdef', mul_sum]
      refine upto_sum _ fun b hb => ?_
      have := ((hr b hb).symm).const_mul (e0 b)
      rwa [mul_comm _ (_ * q b), mul_assoc, mul_comm _ (q' b)] at this
    have h2 := ((h1.rpow (mul_nonneg t0.le s0) s0' hζ.le).const_mul
      (Real.rpow_nonneg w0 (1 - N'.par.ζ))).mul (hl y hy)
        (mul_nonneg (Real.rpow_nonneg w0 _) (Real.rpow_nonneg (mul_nonneg t0.le s0) _))
        (mul_nonneg (Real.rpow_nonneg w0 _) (Real.rpow_nonneg s0' _)) (hW _) (hW' _)
    have h3 : (2 : ℝ) ^ (N'.par.ζ * τ) * (termReal N'.par.ζ
        ((N'.base.model ix.1).wayW h y / N'.par.p₀) S * W ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) =
        ((N'.base.model ix.1).wayW h y / N'.par.p₀) ^ (1 - N'.par.ζ) *
          ((2 : ℝ) ^ τ * S) ^ N'.par.ζ * W ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
      rw [Real.mul_rpow t0.le s0, ← Real.rpow_mul two_pos.le, mul_comm τ, termReal]
      ring
    rw [h3, termReal]
    have h4 : N'.par.ζ * (a + x) = N'.par.ζ * x + N'.par.ζ * a := by ring
    rw [h4]
    exact h2

omit [Fintype H] in
/-- **One step of `V_L`**: if the robot's probabilities are those of a second behaviour, all shifted
by about `τ` bits, if the power during the move is shifted by `τ` bits, too, up to `d` bits, and if
`V_L` after the move is right up to `b` bits of the long-term level.

* `H`, `A`, `Ar`, `ι`, `St`, `N'`: the hierarchy (implicit)
* `hS`: its numbers make sense
* `hη`: the exponent `η` is positive
* `q`, `q'`: two behaviours of the robot in this move (implicit)
* `P`, `P'`: two powers of all during the move (implicit)
* `W`, `W'`: two values of `V_L` for each situation after the move (implicit)
* `ix`, `up`: the situation before the move (implicit)
* `ht`: its state is not terminal
* `τ`, `x`, `d`, `b`, `e`: the shift and the errors, in bits (implicit)
* `hx`: the shift is at most `x` bits
* `hq`, `hq'`: the probabilities are not negative
* `hr`: the second behaviour is the first one shifted by `τ` bits, up to `x` bits
* `hP`: the second power is the first one shifted by `τ` bits, up to `d` bits
* `hW`, `hW'`: the values of `V_L` are not negative
* `hl`: after the move the long-term level is right up to `b` bits
* `h1`, `h2`: the error `e` is large enough for the time of the move and for what comes after it

The result: the two one-step values are right up to `2^e`. -/
theorem stepVL_upto {N' : OpenHier H A Ar ι St} (hS : N'.Sound) (hη : 0 < N'.par.η)
    {q q' : Ar → ℝ} {P P' : ℝ} {W W' : Sit ι St → ℝ} {ix : Σ i, St i} {up : Sit ι St}
    (ht : (N'.base.model ix.1).terminal ix.2 = false) {τ x d b e : ℝ} (hx : |τ| ≤ x)
    (hq : ∀ a, 0 ≤ q a) (hq' : ∀ a, 0 ≤ q' a)
    (hr : ∀ a ∈ (N'.base.model ix.1).robotMenu ix.2, Upto x (q' a) ((2 : ℝ) ^ τ * q a))
    (hP : |P' - (τ + P)| ≤ d) (hW : ∀ s, 0 ≤ W s) (hW' : ∀ s, 0 ≤ W' s)
    (hl : ∀ a ∈ (N'.base.model ix.1).robotMenu ix.2,
      ∀ m ∈ ((N'.base.model ix.1).moveLawOf ix.2 a).support,
        Upto (N'.par.η * b) (W ((⟨ix.1, m.2⟩ : Σ i, St i) :: up))
          (W' ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)))
    (h1 : |1 - N'.par.η| * x + x + N'.par.η * d ≤ e) (h2 : 2 * x + N'.par.η * b ≤ e) :
    Upto e (N'.stepVL q P W ix up) (N'.stepVL q' P' W' ix up) := by
  have t0 : ∀ y : ℝ, (0 : ℝ) < 2 ^ y := fun y => Real.rpow_pos_of_pos two_pos y
  unfold OpenHier.stepVL
  refine upto_sum _ fun a ha => ?_
  rw [← expect_mul_left, ← expect_mul_left]
  refine expect_upto (hS.move _ _ ht a ha).1 fun m hm => ?_
  have s0 : 0 ≤ stayExp N'.par.ωr m.1 := OpenHier.stayExp_nonneg hS.rate (hS.dur _ _ ht a ha m hm)
  have f0 : 0 ≤ expFactor N'.par.ωr m.1 := (Real.exp_pos _).le
  rw [mul_add, mul_add]
  have hq1 : Upto x ((2 : ℝ) ^ τ * q a) (q' a) := (hr a ha).symm
  have q0 : 0 ≤ (2 : ℝ) ^ τ * q a := mul_nonneg (t0 τ).le (hq a)
  refine Upto.add ?_ ?_
  · have g1 : Upto (N'.par.η * d) ((2 : ℝ) ^ (-(N'.par.η * (τ + P))))
        (2 ^ (-(N'.par.η * P'))) := by
      refine upto_two_rpow ?_
      have : -(N'.par.η * (τ + P)) - -(N'.par.η * P') = N'.par.η * (P' - (τ + P)) := by ring
      rw [this, abs_mul, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left hP hη.le
    have g2 := hq1.mul g1 q0 (hq' a) (t0 _).le (t0 _).le
    have g3 : Upto (|1 - N'.par.η| * x) (2 ^ (0 : ℝ)) ((2 : ℝ) ^ (τ * (1 - N'.par.η))) := by
      refine upto_two_rpow ?_
      rw [zero_sub, abs_neg, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have k0 : 0 ≤ q a * (2 : ℝ) ^ (-(N'.par.η * P)) := mul_nonneg (hq a) (t0 _).le
    have g4 := g3.const_mul k0
    have g5 : q a * (2 : ℝ) ^ (-(N'.par.η * P)) * (2 : ℝ) ^ (τ * (1 - N'.par.η)) =
        2 ^ τ * q a * 2 ^ (-(N'.par.η * (τ + P))) := by
      rw [mul_right_comm, mul_assoc (q a), ← Real.rpow_add two_pos, mul_comm ((2 : ℝ) ^ τ) (q a),
        mul_assoc (q a), ← Real.rpow_add two_pos]
      congr 2
      ring
    rw [Real.rpow_zero, mul_one, g5] at g4
    have g6 := (g4.trans g2).const_mul s0
    have g7 : Upto (|1 - N'.par.η| * x + (x + N'.par.η * d))
        (q a * ((2 : ℝ) ^ (-(N'.par.η * P)) * stayExp N'.par.ωr m.1))
        (q' a * ((2 : ℝ) ^ (-(N'.par.η * P')) * stayExp N'.par.ωr m.1)) := by
      convert g6 using 1 <;> ring
    exact g7.mono (mul_nonneg (hq a) (mul_nonneg (t0 _).le s0))
      (mul_nonneg (hq' a) (mul_nonneg (t0 _).le s0)) (by linarith)
  · have g1 := hq1.mul (hl a ha m hm) q0 (hq' a) (hW _) (hW' _)
    have g3 : Upto x (2 ^ (0 : ℝ)) ((2 : ℝ) ^ τ) := by
      refine upto_two_rpow ?_
      rw [zero_sub, abs_neg]
      exact hx
    have k0 : 0 ≤ q a * W ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := mul_nonneg (hq a) (hW _)
    have g4 := g3.const_mul k0
    have g5 : q a * W ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) * (2 : ℝ) ^ τ =
        2 ^ τ * q a * W ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by ring
    rw [Real.rpow_zero, mul_one, g5] at g4
    have g6 := (g4.trans g1).const_mul f0
    have g7 : Upto (x + (x + N'.par.η * b))
        (q a * (expFactor N'.par.ωr m.1 * W ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)))
        (q' a * (expFactor N'.par.ωr m.1 * W' ((⟨ix.1, m.2⟩ : Σ i, St i) :: up))) := by
      convert g6 using 1 <;> ring
    exact g7.mono (mul_nonneg (hq a) (mul_nonneg f0 (hW _)))
      (mul_nonneg (hq' a) (mul_nonneg f0 (hW' _))) (by linarith)

/-- **How the errors of single steps grow**: bounds for each number of moves left, large enough for
one step more.

* `m`: the numbers of the metric
* `εV`, `εL`: the errors of a step, for the power of each person and for the long-term level
* `ε₀`: the error at the edge
* `E`, `F`: the bounds for the power of each person and for the long-term level, for each number of
  moves left, in bits
* `x`: how far the robot's probabilities can be off, for each number of moves left, in bits: twice
  this number

The result is the statement that all of the following hold. -/
structure StepGrowth (m : MetricPar) (εV εL ε₀ : ℝ) (E F x : ℕ → ℝ) : Prop where
  /-- the first error is not negative -/
  smallV : 0 ≤ εV
  /-- the second error is not negative -/
  smallL : 0 ≤ εL
  /-- at the edge the power of each person is off by at most `E 0` bits -/
  startV : ε₀ ≤ E 0
  /-- and the long-term level by at most `F 0` bits -/
  startL : ε₀ ≤ F 0
  /-- the error at the edge is not negative -/
  edge : 0 ≤ ε₀
  /-- nor are the errors of the robot's probabilities -/
  rob : ∀ n, 0 ≤ x n
  /-- one step more for the power of each person -/
  count : ∀ n, E n + (εV + 2 * x (n + 1)) ≤ E (n + 1)
  /-- one step more for the long-term level: the time of the move -/
  now : ∀ n, 2 * max 1 m.η * x (n + 1) + m.η * (E n + εV + εL) ≤ m.η * F (n + 1)
  /-- one step more for the long-term level: what comes after the move -/
  later : ∀ n, 2 * x (n + 1) + m.η * (F n + εL) ≤ m.η * F (n + 1)

omit [Fintype H] in
/-- the bound for the power of each person grows with the number of moves.

* `m`, `εV`, `εL`, `ε₀`, `E`, `F`, `x`: the numbers, the errors and the bounds (implicit)
* `hG`: `StepGrowth m εV εL ε₀ E F x`

The result: `E` is monotone. -/
theorem StepGrowth.monoV {m : MetricPar} {E F x : ℕ → ℝ} (hG : StepGrowth m εV εL ε₀ E F x) :
    Monotone E :=
  monotone_nat_of_le_succ fun n => by
    have h1 := hG.count n
    have h2 := hG.rob (n + 1)
    have h3 := hG.smallV
    linarith

omit [Fintype H] in
/-- so does the bound for the long-term level.

* `m`, `εV`, `εL`, `ε₀`, `E`, `F`, `x`: the numbers, the errors and the bounds (implicit)
* `hη`: the exponent `η` is positive
* `hG`: `StepGrowth m εV εL ε₀ E F x`

The result: `F` is monotone. -/
theorem StepGrowth.monoL {m : MetricPar} (hη : 0 < m.η) {E F x : ℕ → ℝ}
    (hG : StepGrowth m εV εL ε₀ E F x) : Monotone F :=
  monotone_nat_of_le_succ fun n => by
    have h1 := hG.later n
    have h2 := hG.rob (n + 1)
    have h3 := mul_nonneg hη.le hG.smallL
    exact le_of_mul_le_mul_left (by linarith) hη

/-- **The errors of single steps add up**: the core of the theorems below. The robot's behaviour may
differ, too, if in each situation its probabilities are shifted by a common number of bits, up to a
small error.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`: as in `StepNear`, with at least one
  human (implicit)
* `N`, `N'`, `p`, `εV`, `εL`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: the one-step formulas of the second hierarchy are nearly right
* `hN`, `hN'`: both hierarchies end, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hξ`, `hη`: the exponents `ξ` and `η` are positive
* `E`, `F`, `x`: the bounds for each number of moves left (implicit)
* `hG`: these bounds are large enough
* `p'`: the behaviour of the robot in the second hierarchy (implicit)
* `hp`, `hp'`: both behaviours are laws on the actions
* `n`: a number of moves (implicit)
* `hr`: with fewer than `n` moves left the second behaviour is the first one, up to a common shift
  and an error of `x` bits
* `s`: the situation
* `hs`: in it fewer than `n` moves are left

The result: the counts and the values of `V_L` are right up to the bounds. -/
theorem steps_core [Nonempty H] (h : StepNear N N' p εV εL ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) {E F x : ℕ → ℝ}
    (hG : StepGrowth N.par εV εL ε₀ E F x) {p' : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    (hp' : N.Laws p') {n : ℕ} (hr : ∀ s, N.Moves s → N'.base.rank s < n → ∃ τ : ℝ,
      |τ| ≤ x (N'.base.rank s) ∧ ∀ a ∈ N.base.menuAt s,
        Upto (x (N'.base.rank s)) (p' s a) ((2 : ℝ) ^ τ * p s a))
    (s : Sit ι St) (hs : N'.base.rank s < n) :
    (∀ j, Upto (N.par.ζ * E (N'.base.rank s)) (N.V p j s) (N'.V p' j s)) ∧
      Upto (N.par.η * F (N'.base.rank s)) (N.VL p s) (N'.VL p' s) := by
  have hζ := hS.zeta
  have hmV := hG.monoV
  have hmL := hG.monoL hη
  have v1 : ∀ j s, 0 < N.V p j s := fun j s =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s)
  have v1' : ∀ j s, 0 < N'.V p' j s := fun j s =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' (h.laws.2 hp') j s)
  have l1 : ∀ s, 0 < N.VL p s := fun s => OpenHier.VL_pos hN hS hp s
  have l1' : ∀ s, 0 < N'.VL p' s := fun s => OpenHier.VL_pos hN' hS' (h.laws.2 hp') s
  induction hk : N'.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ' : N'.base.hand s with
    | some μ' =>
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
        ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_hand hN' hS' hμ')).symm⟩
      have hl : ∀ s' ∈ μ'.support, N'.base.rank s' < m + 1 := fun s' hs' =>
        hk ▸ hN'.hand s μ' hμ' s' hs'
      have r0 := hG.rob (m + 1)
      refine ⟨fun j => ?_, ?_⟩
      · rw [OpenHier.V_hand hN' p' j hμ']
        have a1 : Upto (N.par.ζ * E m) (Meas.expect μ' (N.V p j)) (Meas.expect μ' (N'.V p' j)) :=
          expect_upto (hS'.handed s μ' hμ').1 fun s' hs' =>
            ((ih _ (hl s' hs') s' ((hl s' hs').trans (hk ▸ hs)) rfl).1 j).mono (v1 _ _).le
              (v1' _ _).le (mul_le_mul_of_nonneg_left (hmV (Nat.lt_succ_iff.1 (hl s' hs'))) hζ.le)
        refine ((h.handV s μ' hμ' j).trans a1).mono (v1 _ _).le
          (expect_nonneg (hS'.handed s μ' hμ').1 fun s' _ => (v1' _ _).le) ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith [hG.count m]) hζ.le
      · rw [OpenHier.VL_hand hN' p' hμ']
        have a1 : Upto (N.par.η * F m) (Meas.expect μ' (N.VL p)) (Meas.expect μ' (N'.VL p')) :=
          expect_upto (hS'.handed s μ' hμ').1 fun s' hs' =>
            ((ih _ (hl s' hs') s' ((hl s' hs').trans (hk ▸ hs)) rfl).2).mono (l1 _).le
              (l1' _).le (mul_le_mul_of_nonneg_left (hmL (Nat.lt_succ_iff.1 (hl s' hs'))) hη.le)
        refine ((h.handVL s μ' hμ').trans a1).mono (l1 _).le
          (expect_nonneg (hS'.handed s μ' hμ').1 fun s' _ => (l1' _).le) ?_
        have := hG.later m
        rw [mul_add] at this
        linarith
    | none =>
      have hμ := (h.hand_none s).2 hμ'
      cases he : N.base.atEdge s with
      | true =>
        have he' := (h.atEdge s).trans he
        refine ⟨fun j => ?_, ?_⟩
        · rw [OpenHier.V_edge p j hμ he, OpenHier.V_edge p' j hμ' he']
          exact (h.edgeV j s).mono (zero_le_one.trans (hS.one_le_edge j s))
            (zero_le_one.trans (hS'.one_le_edge j s))
            (mul_le_mul_of_nonneg_left (hG.startV.trans (hmV (Nat.zero_le k))) hζ.le)
        · rw [OpenHier.VL_edge p hμ he, OpenHier.VL_edge p' hμ' he']
          exact (h.edgeVL s).mono (hS.edge_pos s).le (hS'.edge_pos s).le
            (mul_le_mul_of_nonneg_left (hG.startL.trans (hmL (Nat.zero_le k))) hη.le)
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
          have hM : N.Moves (ix :: up) := ⟨hμ, he⟩
          have hM' := (h.moves _).2 hM
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
            ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_moves hN' hS' hM')).symm⟩
          obtain ⟨τ, hτ, hτ'⟩ := hr _ hM hs
          rw [hk] at hτ hτ'
          have r0 := hG.rob (m + 1)
          have q0 := (hp _ hM).1
          have q0' := (hp' _ hM).1
          have hrob : ∀ b ∈ (N'.base.model ix.1).robotMenu ix.2,
              Upto (x (m + 1)) (p' (ix :: up) b) ((2 : ℝ) ^ τ * p (ix :: up) b) := fun b hb =>
            hτ' b (by rw [h.menu] at hb; exact hb)
          have E0 : 0 ≤ E m := hG.edge.trans (hG.startV.trans (hmV (Nat.zero_le m)))
          have t0 : (0 : ℝ) < 2 ^ (N.par.ζ * τ) := Real.rpow_pos_of_pos two_pos _
          have c1 : ∀ j, Upto (N.par.ζ * (εV + (E m + x (m + 1))))
              ((2 : ℝ) ^ (N.par.ζ * τ) * N.V p j (ix :: up)) (N'.V p' j (ix :: up)) := fun j => by
            have b1 := stepV_upto hS' j ix up hτ E0 q0 q0' hrob (fun s => (v1 j s).le)
              (fun s => (v1' j s).le) fun y hy => by
                have hl : N'.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < m + 1 :=
                  hk ▸ hN'.way ix.1 ix.2 up hμ' ht' j y hy
                rw [h.zeta]
                exact ((ih _ hl _ (hl.trans (hk ▸ hs)) rfl).1 j).mono (v1 _ _).le (v1' _ _).le
                  (mul_le_mul_of_nonneg_left (hmV (Nat.lt_succ_iff.1 hl)) hζ.le)
            rw [h.zeta] at b1
            have b2 := ((h.moveV ix up hM j).const_mul t0.le).trans b1
            rw [← mul_add] at b2
            rw [OpenHier.V_move hN' p' j hμ' ht']
            exact b2
          have c2 : ∀ j, Upto (N.par.ζ * (εV + (E m + 2 * x (m + 1)))) (N.V p j (ix :: up))
              (N'.V p' j (ix :: up)) := fun j => by
            have b1 : Upto (N.par.ζ * x (m + 1)) (2 ^ (0 : ℝ)) ((2 : ℝ) ^ (N.par.ζ * τ)) := by
              refine upto_two_rpow ?_
              rw [zero_sub, abs_neg, abs_mul, abs_of_pos hζ]
              exact mul_le_mul_of_nonneg_left hτ hζ.le
            have b2 := (b1.const_mul (v1 j (ix :: up)).le)
            rw [Real.rpow_zero, mul_one, mul_comm _ ((2 : ℝ) ^ _)] at b2
            have b3 := b2.trans (c1 j)
            have b4 : N.par.ζ * x (m + 1) + N.par.ζ * (εV + (E m + x (m + 1))) =
                N.par.ζ * (εV + (E m + 2 * x (m + 1))) := by ring
            rwa [b4] at b3
          refine ⟨fun j => (c2 j).mono (v1 _ _).le (v1' _ _).le
            (mul_le_mul_of_nonneg_left (by linarith [hG.count m]) hζ.le), ?_⟩
          have hP : |N'.P p' (ix :: up) - (τ + N.P p (ix :: up))| ≤ εV + (E m + x (m + 1)) := by
            rw [OpenHier.P_eq, OpenHier.P_eq, h.xi, h.humans, h.zeta,
              ← levelP_add hξ.ne' hS.humans, abs_sub_comm]
            refine (levelP_upto hξ hS.humans hS.humans (d := 0) (fun j => ?_)
              fun j => ?_).trans_eq (zero_add _)
            · have b1 : τ + levelI N.par.ζ (N.V p j (ix :: up)) =
                  levelI N.par.ζ ((2 : ℝ) ^ (N.par.ζ * τ) * N.V p j (ix :: up)) := by
                unfold levelI
                rw [Real.logb_mul t0.ne' (v1 _ _).ne', Real.logb_rpow two_pos (by norm_num)]
                field_simp
              rw [b1]
              exact (levelI_upto hζ (mul_pos t0 (v1 _ _)) (v1' _ _)).2 (c1 j)
            · exact upto_self (mul_zero _).ge (hS.humans j).le
          have hη' : 0 < N'.par.η := h.eta.symm ▸ hη
          have d1 := stepVL_upto (e := N.par.η * F (m + 1) - N.par.η * εL) (b := F m) hS' hη' ht' hτ
            q0 q0' hrob hP (fun s => (l1 s).le) (fun s => (l1' s).le) (fun a ha y hy => by
              have hl : N'.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < m + 1 :=
                hk ▸ hN'.act ix.1 ix.2 up hμ' ht' a ha y hy
              rw [h.eta]
              exact ((ih _ hl _ (hl.trans (hk ▸ hs)) rfl).2).mono (l1 _).le (l1' _).le
                (mul_le_mul_of_nonneg_left (hmL (Nat.lt_succ_iff.1 hl)) hη.le)) (by
              rw [h.eta]
              have b1 := hG.now m
              have b2 : |1 - N.par.η| + 1 + N.par.η = 2 * max 1 N.par.η := by
                rcases le_total 1 N.par.η with h1 | h1
                · rw [max_eq_right h1, abs_of_nonpos (by linarith)]
                  ring
                · rw [max_eq_left h1, abs_of_nonneg (by linarith)]
                  ring
              rw [← b2] at b1
              linarith) (by
              rw [h.eta]
              have b1 := hG.later m
              linarith)
          have d2 := (h.moveVL ix up hM).trans d1
          rw [OpenHier.VL_move hN' p' hμ' ht']
          rwa [add_sub_cancel] at d2

/-! ### The robot does the same in both hierarchies -/

/-- **The bound for the long-term level** if the robot does the same in both hierarchies: `ε₀` at
the edge, and `ε₀ + εV + εL + (n − 1) max(εV, εL)` with `n ≥ 1` moves left.

* `εV`, `εL`: the errors of a step, for the power of each person and for the long-term level
* `ε₀`: the error at the edge

The result is a number of bits for each number of moves left. -/
def longBound (εV εL ε₀ : ℝ) : ℕ → ℝ
  | 0 => ε₀
  | n + 1 => ε₀ + (εV + εL) + n * max εV εL

omit [Fintype H] in
/-- these bounds are large enough for one step more, if the robot does the same in both.

* `m`: the numbers of the metric
* `εV`, `εL`, `ε₀`: the errors (implicit)
* `hη`: the exponent `η` is positive
* `h1`, `h2`, `h0`: the errors are not negative

The result: the bounds `ε₀ + n εV` and `longBound` grow fast enough. -/
theorem stepGrowth_fixed (m : MetricPar) (hη : 0 < m.η) (h1 : 0 ≤ εV) (h2 : 0 ≤ εL)
    (h0 : 0 ≤ ε₀) : StepGrowth m εV εL ε₀ (fun n => ε₀ + n * εV) (longBound εV εL ε₀)
      fun _ => 0 where
  smallV := h1
  smallL := h2
  startV := by simp
  startL := le_rfl
  edge := h0
  rob _ := le_rfl
  count n := by push_cast; linarith
  now n := by
    have h3 : (n : ℝ) * εV ≤ n * max εV εL :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg n)
    have h4 : ε₀ + n * εV + εV + εL ≤ longBound εV εL ε₀ (n + 1) := by
      simp only [longBound]
      linarith
    have := mul_le_mul_of_nonneg_left h4 hη.le
    linarith
  later n := by
    have h4 : longBound εV εL ε₀ n + εL ≤ longBound εV εL ε₀ (n + 1) := by
      cases n with
      | zero => simp only [longBound]; push_cast; linarith
      | succ n =>
        simp only [longBound]
        have := le_max_right εV εL
        push_cast
        linarith
    have := mul_le_mul_of_nonneg_left h4 hη.le
    linarith

/-- **Errors of single steps add up if the robot does the same.** In a situation with at most `n`
moves left every `I_h` and `P` are right up to `ε₀ + n εV` bits, and `L` up to `ε₀` bits at the edge
and `ε₀ + εV + εL + (n − 1) max(εV, εL)` bits before a move.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`: as in `StepNear`, with at least one
  human (implicit)
* `N`, `N'`, `p`, `εV`, `εL`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: the one-step formulas of the second hierarchy, with the values of the first one put in, are
  right up to `εV` and `εL` bits
* `hN`, `hN'`: both hierarchies end, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hξ`, `hη`: the exponents `ξ` and `η` are positive
* `h1`, `h2`, `h0`: the errors are not negative
* `hp`: the behaviour is a law on the actions
* `s`: the situation

The result: the bounds for each person's power, for the power of all and for the long-term level;
`N'.base.rank s` is the number `n`. -/
theorem steps_fixed [Nonempty H] (h : StepNear N N' p εV εL ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (h1 : 0 ≤ εV)
    (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) (hp : N.Laws p) (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p j s)| ≤
        ε₀ + N'.base.rank s * εV) ∧
      |N.P p s - N'.P p s| ≤ ε₀ + N'.base.rank s * εV ∧
        |N.L p s - N'.L p s| ≤ longBound εV εL ε₀ (N'.base.rank s) := by
  obtain ⟨c1, c2⟩ := steps_core h hN hN' hS hS' hξ hη (stepGrowth_fixed N.par hη h1 h2 h0) hp hp
    (n := N'.base.rank s + 1) (fun s _ _ => ⟨0, by simp, fun a _ => by
      rw [Real.rpow_zero, one_mul, Upto, Real.rpow_zero, one_mul]
      exact ⟨le_rfl, le_rfl⟩⟩) s (Nat.lt_succ_self _)
  have c3 : ∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p j s)| ≤
      ε₀ + N'.base.rank s * εV := fun j =>
    (levelI_upto hS.zeta (zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s))
      (zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' (h.laws.2 hp) j s))).2 (c1 j)
  refine ⟨c3, ?_, ?_⟩
  · rw [OpenHier.P_eq, OpenHier.P_eq, h.xi, h.humans, h.zeta]
    exact (levelP_upto hξ hS.humans hS.humans (d := 0) c3
      fun j => upto_self (mul_zero _).ge (hS.humans j).le).trans_eq (zero_add _)
  · rw [L_eq, L_eq, h.eta]
    exact (levelL_upto hη (OpenHier.VL_pos hN hS hp s)
      (OpenHier.VL_pos hN' hS' (h.laws.2 hp) s)).2 c2

/-! ### The robot follows the soft rule in each hierarchy -/

/-- **The bound if the robot follows the soft rule in each hierarchy**: `λ^n (ε₀ + n (εV + εL))`
with `λ = 1 + 2β max(1, 1/η)`.

* `m`: the numbers of the metric
* `εV`, `εL`: the errors of a step, for the power of each person and for the long-term level
* `ε₀`: the error at the edge
* `n`: the number of moves left

The result is a number of bits. -/
noncomputable def ruleBound (m : MetricPar) (εV εL ε₀ : ℝ) (n : ℕ) : ℝ :=
  pace m ^ n * (ε₀ + n * (εV + εL))

/-- half of the error of the robot's probabilities, in bits: `β` times the error of the values after
its actions.

* `m`: the numbers of the metric
* `εV`, `εL`: the errors of a step, for the power of each person and for the long-term level
* `ε₀`: the error at the edge

The result is a number of bits for each number of moves left. -/
noncomputable def ruleHalf (m : MetricPar) (εV εL ε₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => m.β * (ruleBound m εV εL ε₀ n + εL)

omit [Fintype H] in
/-- the bound is not negative.

* `m`: the numbers of the metric (implicit)
* `εV`, `εL`, `ε₀`: the errors (implicit)
* `hβ`: the number `β` of the rule is not negative
* `h1`, `h2`, `h0`: the errors are not negative
* `n`: the number of moves left

The result is the inequality. -/
theorem ruleBound_nonneg {m : MetricPar} (hβ : 0 ≤ m.β) (h1 : 0 ≤ εV) (h2 : 0 ≤ εL)
    (h0 : 0 ≤ ε₀) (n : ℕ) : 0 ≤ ruleBound m εV εL ε₀ n := by
  have := one_le_pace (m := m) hβ
  unfold ruleBound
  positivity

omit [Fintype H] in
/-- one step more multiplies the bound by `λ`, with the errors of the step added before.

* `m`: the numbers of the metric (implicit)
* `εV`, `εL`, `ε₀`: the errors (implicit)
* `hβ`: the number `β` of the rule is not negative
* `h1`, `h2`: the errors of a step are not negative
* `n`: the number of moves left

The result is the inequality. -/
theorem ruleBound_succ {m : MetricPar} (hβ : 0 ≤ m.β) (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (n : ℕ) :
    pace m * (ruleBound m εV εL ε₀ n + (εV + εL)) ≤ ruleBound m εV εL ε₀ (n + 1) := by
  have h3 := one_le_pace (m := m) hβ
  have h4 : pace m * (εV + εL) ≤ pace m ^ (n + 1) * (εV + εL) :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ h3 (Nat.succ_ne_zero n)) (add_nonneg h1 h2)
  have h5 : ruleBound m εV εL ε₀ (n + 1) =
      pace m * ruleBound m εV εL ε₀ n + pace m ^ (n + 1) * (εV + εL) := by
    unfold ruleBound
    push_cast
    ring
  rw [h5, mul_add]
  linarith

omit [Fintype H] in
/-- these bounds are large enough for one step more, if the robot follows the soft rule.

* `m`: the numbers of the metric
* `εV`, `εL`, `ε₀`: the errors (implicit)
* `hη`: the exponent `η` is positive
* `hβ`: the number `β` of the rule is not negative
* `h1`, `h2`, `h0`: the errors are not negative

The result: the bound grows fast enough. -/
theorem stepGrowth_rule (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h1 : 0 ≤ εV)
    (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) :
    StepGrowth m εV εL ε₀ (ruleBound m εV εL ε₀) (ruleBound m εV εL ε₀)
      (ruleHalf m εV εL ε₀) := by
  have b0 := fun n => ruleBound_nonneg (m := m) hβ h1 h2 h0 n
  have x0 : ∀ n, 0 ≤ ruleHalf m εV εL ε₀ n := fun n => by
    cases n with
    | zero => exact le_rfl
    | succ n => exact mul_nonneg hβ (add_nonneg (b0 n) h2)
  have key : ∀ n, 2 * max 1 (1 / m.η) * ruleHalf m εV εL ε₀ (n + 1) +
      (ruleBound m εV εL ε₀ n + εV + εL) ≤ ruleBound m εV εL ε₀ (n + 1) := fun n => by
    refine le_trans ?_ (ruleBound_succ (m := m) hβ h1 h2 n)
    have h3 : 0 ≤ 2 * m.β * max 1 (1 / m.η) :=
      mul_nonneg (by linarith) (zero_le_one.trans (le_max_left _ _))
    have h4 := mul_nonneg h3 h1
    simp only [ruleHalf, pace]
    linarith
  have m1 : (1 : ℝ) ≤ max 1 (1 / m.η) := le_max_left _ _
  have m2 : m.η * max 1 (1 / m.η) = max 1 m.η := by
    rw [mul_max_of_nonneg _ _ hη.le, mul_one, mul_one_div_cancel hη.ne', max_comm]
  exact
    { smallV := h1
      smallL := h2
      startV := by simp [ruleBound]
      startL := by simp [ruleBound]
      edge := h0
      rob := x0
      count := fun n => by
        have h3 := mul_le_mul_of_nonneg_right m1 (x0 (n + 1))
        have := key n
        linarith
      now := fun n => by
        have h3 := mul_le_mul_of_nonneg_left (key n) hη.le
        have h4 : m.η * (2 * max 1 (1 / m.η) * ruleHalf m εV εL ε₀ (n + 1) +
            (ruleBound m εV εL ε₀ n + εV + εL)) = 2 * (m.η * max 1 (1 / m.η)) *
              ruleHalf m εV εL ε₀ (n + 1) + m.η * (ruleBound m εV εL ε₀ n + εV + εL) := by ring
        rwa [h4, m2] at h3
      later := fun n => by
        have h3 := mul_le_mul_of_nonneg_left (key n) hη.le
        have h4 : m.η * (2 * max 1 (1 / m.η) * ruleHalf m εV εL ε₀ (n + 1) +
            (ruleBound m εV εL ε₀ n + εV + εL)) = 2 * (m.η * max 1 (1 / m.η)) *
              ruleHalf m εV εL ε₀ (n + 1) + m.η * (ruleBound m εV εL ε₀ n + εV + εL) := by ring
        rw [h4, m2] at h3
        have h5 := mul_le_mul_of_nonneg_right (le_max_left 1 m.η) (x0 (n + 1))
        have h6 := mul_nonneg hη.le h1
        linarith }

/-- **How far the robot's probabilities are off** if it follows the soft rule in each hierarchy: in
each situation they are shifted by a common number of bits, up to `ruleHalf`.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`: as in `StepNear`, with at least one
  human (implicit)
* `N`, `N'`, `p`, `εV`, `εL`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: the one-step formulas of the second hierarchy are nearly right
* `hN`, `hN'`: both hierarchies end, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hξ`, `hη`: the exponents `ξ` and `η` are positive
* `hβ`: the number `β` of the rule is not negative
* `h1`, `h2`, `h0`: the errors are not negative
* `p'`: the behaviour in the second hierarchy (implicit)
* `hc`, `hc'`: each behaviour follows the soft rule in its hierarchy
* `n`: a number of moves
* `s`: a situation

The result: this holds in every situation with fewer than `n` moves left. -/
theorem steps_policies [Nonempty H] (h : StepNear N N' p εV εL ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (n : ℕ) : ∀ s, N.Moves s → N'.base.rank s < n → ∃ τ : ℝ,
      |τ| ≤ ruleHalf N.par εV εL ε₀ (N'.base.rank s) ∧ ∀ a ∈ N.base.menuAt s,
        Upto (ruleHalf N.par εV εL ε₀ (N'.base.rank s)) (p' s a) ((2 : ℝ) ^ τ * p s a) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hG := stepGrowth_rule (ε₀ := ε₀) N.par hη hβ h1 h2 h0
  have l1 : ∀ s, 0 < N.VL p s := fun s => OpenHier.VL_pos hN hS hp s
  have l1' : ∀ s, 0 < N'.VL p' s := fun s => OpenHier.VL_pos hN' hS' (h.laws.2 hp') s
  induction n with
  | zero => exact fun s _ hs => absurd hs (Nat.not_lt_zero _)
  | succ n ih =>
    intro s hM hs
    have hM' := (h.moves s).2 hM
    obtain ⟨m, hm⟩ : ∃ m, N'.base.rank s = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (rank_moves hN' hS' hM')).symm⟩
    rw [hm]
    simp only [consistent_soft hc hM, consistent_soft hc' hM', h.menuAt s, h.beta]
    refine soft_shift (hN.menu s hM.1 hM.2) hβ fun b hb => ?_
    cases s with
    | nil => exact absurd hM.2 (by simp [Hierarchy.atEdge])
    | cons ix up =>
      have ht : (N.base.model ix.1).terminal ix.2 = false := hM.2
      have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
      have hb' : b ∈ (N'.base.model ix.1).robotMenu ix.2 := (h.menu _ _).symm ▸ hb
      rw [OpenHier.Q_eq hN, OpenHier.Q_eq hN', h.eta, levelL_upto hη
        (expect_pos (hS.move _ _ ht b hb) fun _ => l1 _)
        (expect_pos (hS'.move _ _ ht' b hb') fun _ => l1' _), mul_add, add_comm]
      refine (h.after ix up hM b hb).trans (expect_upto (hS'.move _ _ ht' b hb').1 fun y hy => ?_)
      have hl : N'.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < m + 1 :=
        hm ▸ hN'.act ix.1 ix.2 up hM'.1 ht' b hb' y hy
      have hl' : N'.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < n :=
        hl.trans_le (hm ▸ Nat.lt_succ_iff.1 hs)
      exact ((steps_core h hN hN' hS hS' hξ hη hG hp hp' ih _ hl').2).mono (l1 _).le (l1' _).le
        (mul_le_mul_of_nonneg_left (hG.monoL hη (Nat.lt_succ_iff.1 hl)) hη.le)

/-- **Errors of single steps if the robot follows the soft rule in each hierarchy.** In a situation
with at most `n` moves left every `I_h`, `P` and `L` are right up to `λ^n (ε₀ + n (εV + εL))` bits,
and each probability of the robot up to the factor 2 to the power of this bound. The number `λ = 1 +
2β max(1, 1/η)` is the one for errors by a small factor.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`: as in `StepNear`, with at least one
  human (implicit)
* `N`, `N'`, `p`, `εV`, `εL`, `ε₀`: the two hierarchies, the behaviour and the errors (implicit)
* `h`: the one-step formulas of the second hierarchy, with the values of the first one put in, are
  right up to `εV` and `εL` bits
* `hN`, `hN'`: both hierarchies end, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hξ`, `hη`: the exponents `ξ` and `η` are positive
* `hβ`: the number `β` of the rule is not negative
* `h1`, `h2`, `h0`: the errors are not negative
* `p'`: the behaviour in the second hierarchy (implicit)
* `hc`, `hc'`: each behaviour follows the soft rule in its hierarchy
* `s`: the situation

The result: the bounds for each person's power, for the power of all, for the long-term level and
for the robot's probabilities; `N'.base.rank s` is the number `n`. -/
theorem steps_rule [Nonempty H] (h : StepNear N N' p εV εL ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        ruleBound N.par εV εL ε₀ (N'.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤ ruleBound N.par εV εL ε₀ (N'.base.rank s) ∧
        |N.L p s - N'.L p' s| ≤ ruleBound N.par εV εL ε₀ (N'.base.rank s) ∧
          (N.Moves s → ∀ a ∈ N.base.menuAt s,
            Upto (ruleBound N.par εV εL ε₀ (N'.base.rank s)) (p s a) (p' s a)) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hG := stepGrowth_rule (ε₀ := ε₀) N.par hη hβ h1 h2 h0
  have hr := steps_policies h hN hN' hS hS' hξ hη hβ h1 h2 h0 hc hc' (N'.base.rank s + 1)
  obtain ⟨c1, c2⟩ := steps_core h hN hN' hS hS' hξ hη hG hp hp' hr s (Nat.lt_succ_self _)
  have c3 : ∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
      ruleBound N.par εV εL ε₀ (N'.base.rank s) := fun j =>
    (levelI_upto hS.zeta (zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s))
      (zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' (h.laws.2 hp') j s))).2 (c1 j)
  refine ⟨c3, ?_, ?_, fun hM a ha => ?_⟩
  · rw [OpenHier.P_eq, OpenHier.P_eq, h.xi, h.humans, h.zeta]
    exact (levelP_upto hξ hS.humans hS.humans (d := 0) c3
      fun j => upto_self (mul_zero _).ge (hS.humans j).le).trans_eq (zero_add _)
  · rw [L_eq, L_eq, h.eta]
    exact (levelL_upto hη (OpenHier.VL_pos hN hS hp s)
      (OpenHier.VL_pos hN' hS' (h.laws.2 hp') s)).2 c2
  · obtain ⟨m, hm⟩ : ∃ m, N'.base.rank s = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (rank_moves hN' hS' ((h.moves s).2 hM))).symm⟩
    obtain ⟨τ, hτ, hτ'⟩ := hr s hM (Nat.lt_succ_self _)
    have b1 : Upto (ruleHalf N.par εV εL ε₀ (N'.base.rank s)) (2 ^ (0 : ℝ)) ((2 : ℝ) ^ τ) := by
      refine upto_two_rpow ?_
      rw [zero_sub, abs_neg]
      exact hτ
    have b2 := (b1.const_mul ((hp s hM).1 a)).trans
      (by rw [mul_comm]; exact (hτ' a ha).symm : Upto _ (p s a * (2 : ℝ) ^ τ) (p' s a))
    rw [Real.rpow_zero, mul_one] at b2
    refine b2.mono ((hp s hM).1 a) ((hp' s hM).1 a) ?_
    rw [hm]
    have b3 := hG.count m
    have b4 := ruleBound_nonneg (m := N.par) hβ h1 h2 h0 m
    linarith

end Steps

end Rough
end SafeAgents
