import Trial.Rules.RoughRule

/-!
# A sharper bound for a robot that follows the soft rule

A model is only roughly right, and the robot follows the soft rule `2^{β Q}` with the values of this
model. How far off are the levels of the metric? `near_rule` in `RoughRule.lean` has a bound that
grows by the factor `1 + 2β(1 + 1/η)` with every move. This file replaces the factor by `1 + 2β
max(1, 1/η)` (`near_rule_sharp`). No smaller factor will do: `RoughGrowsFactor.lean`
shows it for `η ≥ 1`, where this is `1 + 2β`, and `RoughGrowsLevel.lean` for `η ≤ 1`, where it is
`1 + 2β/η`. The bound for the power can be lowered for `η < 1` (`RoughGrowsLeast.lean`).

## The idea

The first bound adds up two errors that both come from the wrong probabilities of the robot: the
error of the present power, and the error of the mean over the actions in the long-term level. But
these two cannot be large at the same time. The soft rule gives each action a weight and divides by
the sum of the weights. If the values of the actions are right up to `b` bits, each weight is right
up to `x = βb` bits. The sum of the weights has an error `τ` between `−x` and `x`, and this is the
same for all actions (`soft_shift`). So all probabilities move together by `τ` bits, and each of
them by at most `x` bits more or less.

* The present power moves by `τ` bits, up to the error `x` and the error of the later powers
  (`V_step`).
* In the long-term level the mean over the actions moves by `τ` bits in one direction, and the
  present power in it by `τ` bits in the other one. For `η = 1` the two cancel (`VL_step`).

## The condition at the edge

`Near` allows the long-term level at the edge of the hierarchy to be wrong by `(1 + 1/η) ε₀` bits.
The theorems here ask for `ε₀` bits, as for the powers (`hL`). If only `Near` is given, they hold
with `(1 + 1/η) ε₀` in place of `ε₀`.
-/

namespace SafeAgents
namespace Rough

open Hierarchy Constrained Finset

/-- if every individual power gets the same number of bits more, the power of all gets them, too.

* `H`: the human players (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is at least one player
* `ξ`: how much more the power of the weaker persons counts (implicit)
* `hξ`: `ξ ≠ 0`
* `ω`: the numbers of humans (implicit)
* `hω`: `∀ (h : H), 0 < ω h`
* `τ`: the number of bits that are added
* `I`: the individual powers

The result is the equation. -/
theorem levelP_add {H : Type} [Fintype H] [Nonempty H] {ξ : ℝ} (hξ : ξ ≠ 0) {ω : H → ℝ}
    (hω : ∀ h, 0 < ω h) (τ : ℝ) (I : H → ℝ) :
    levelP ξ ω (fun h => τ + I h) = τ + levelP ξ ω I := by
  have h0 : 0 < ∑ h, ω h * (2 : ℝ) ^ (-(ξ * I h)) :=
    sum_pos (fun h _ => mul_pos (hω h) (Real.rpow_pos_of_pos two_pos _)) univ_nonempty
  have e : ∑ h, ω h * (2 : ℝ) ^ (-(ξ * (τ + I h))) =
      2 ^ (-(ξ * τ)) * ∑ h, ω h * (2 : ℝ) ^ (-(ξ * I h)) := by
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_left_comm, ← Real.rpow_add two_pos]
    ring_nf
  rw [levelP, e, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' h0.ne',
    Real.logb_rpow two_pos (by norm_num), levelP]
  field_simp
  ring

/-- **if the values of the actions are a little wrong, the probabilities of the soft rule move
together.** There is one number `τ`, the same for all actions, so that each probability is the old
one times `2^τ`, up to the factor `2^(βb)`.

* `A`: the actions (implicit)
* `t`: the actions at hand (implicit)
* `ht`: `t.Nonempty`
* `β`: how decidedly the robot acts (implicit)
* `b`: the error of the values of the actions, in bits (implicit)
* `hβ`: `0 ≤ β`
* `Q`: the values of the actions (implicit)
* `Q'`: other values of the actions (implicit)
* `h`: `∀ a ∈ t, |Q a - Q' a| ≤ b`

The result is this number with its two properties. -/
theorem soft_shift {A : Type} {t : Finset A} (ht : t.Nonempty) {β b : ℝ} (hβ : 0 ≤ β)
    {Q Q' : A → ℝ} (h : ∀ a ∈ t, |Q a - Q' a| ≤ b) :
    ∃ τ : ℝ, |τ| ≤ β * b ∧
      ∀ a ∈ t, Upto (β * b) (softRule t β Q' a) (2 ^ τ * softRule t β Q a) := by
  have pos : ∀ R : A → ℝ, 0 < ∑ a ∈ t, (2 : ℝ) ^ (β * R a) := fun R =>
    sum_pos (fun a _ => Real.rpow_pos_of_pos two_pos _) ht
  have hu : ∀ a ∈ t, Upto (β * b) ((2 : ℝ) ^ (β * Q a)) (2 ^ (β * Q' a)) := fun a ha => by
    refine upto_two_rpow ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (h a ha) hβ
  refine ⟨Real.logb 2 (∑ a ∈ t, (2 : ℝ) ^ (β * Q a)) -
    Real.logb 2 (∑ a ∈ t, (2 : ℝ) ^ (β * Q' a)),
      (upto_iff (pos Q) (pos Q')).1 (upto_sum t hu), fun a ha => ?_⟩
  rw [Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) (pos Q),
    Real.rpow_logb two_pos (by norm_num) (pos Q')]
  have p1 := (pos Q).ne'
  have p2 := (pos Q').ne'
  simp only [softRule, ha, ite_true]
  have e : (∑ a ∈ t, (2 : ℝ) ^ (β * Q a)) / (∑ a ∈ t, (2 : ℝ) ^ (β * Q' a)) *
      (2 ^ (β * Q a) / ∑ a ∈ t, (2 : ℝ) ^ (β * Q a)) =
        (∑ a ∈ t, (2 : ℝ) ^ (β * Q' a))⁻¹ * 2 ^ (β * Q a) := by
    field_simp
  rw [e, div_eq_inv_mul]
  exact (hu a ha).symm.const_mul (inv_nonneg.2 (pos Q').le)

variable {H A Ar ι : Type} {St : ι → Type} {N N' : OpenHier H A Ar ι St} {ε ε₀ : ℝ}

/-- **one move, for the power of a person.** If the probabilities of the robot move together by `τ`
bits and are right up to `x` bits beside that, and if the later powers are right up to `a` bits, the
present power moves by `τ` bits, up to `a + ε + x` bits.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `h`: `Near N N' ε ε₀`
* `hN`: `N.Ok`
* `hN'`: `N'.Ok`
* `hS`: `N.Sound`
* `hS'`: `N'.Sound`
* `p`: the policy of the robot in the first hierarchy (implicit)
* `p'`: its policy in the second one (implicit)
* `hp`: `N.Laws p`
* `hp'`: `N.Laws p'`
* `ix`: the model that is at work, with its state (implicit)
* `up`: the models that wait, with their states (implicit)
* `hM`: `N.Moves (ix :: up)`
* `τ`: by how many bits the probabilities of the robot move together (implicit)
* `x`: a bound for this shift, and for the error of each probability beside it, in bits (implicit)
* `a`: the error of the later powers, in bits (implicit)
* `hx`: `|τ| ≤ x`
* `ha`: `0 ≤ a`
* `hε`: `0 ≤ ε`
* `hr`: `∀ b ∈ N.base.menuAt (ix :: up), Upto x (p' (ix :: up) b) (2 ^ τ * p (ix :: up) b)`
* `j`: the human player
* `hl`: `∀ y ∈ (N.base.model ix.fst).ways j ix.snd, Upto (N.par.ζ * a) (N.V p j (⟨ix.fst, y.2⟩ ::
  up)) (N'.V p' j (⟨ix.fst, y.2⟩ :: up))`

The result is this for the value `V`. -/
theorem V_step (h : Near N N' ε ε₀) (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound)
    {p p' : Sit ι St → Ar → ℝ} (hp : N.Laws p) (hp' : N.Laws p') {ix : Σ i, St i} {up : Sit ι St}
    (hM : N.Moves (ix :: up)) {τ x a : ℝ} (hx : |τ| ≤ x) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hr : ∀ b ∈ N.base.menuAt (ix :: up),
      Upto x (p' (ix :: up) b) ((2 : ℝ) ^ τ * p (ix :: up) b)) (j : H)
    (hl : ∀ y ∈ (N.base.model ix.1).ways j ix.2,
      Upto (N.par.ζ * a) (N.V p j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))
        (N'.V p' j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))) :
    Upto (N.par.ζ * (a + (ε + x))) (N'.V p' j (ix :: up))
      ((2 : ℝ) ^ (N.par.ζ * τ) * N.V p j (ix :: up)) := by
  have hζ := hS.zeta
  have x0 : 0 ≤ x := (abs_nonneg _).trans hx
  have one : ∀ s, 0 ≤ N.V p j s := fun s => zero_le_one.trans (OpenHier.one_le_V hN hS hp j s)
  have one' : ∀ s, 0 ≤ N'.V p' j s := fun s =>
    zero_le_one.trans (OpenHier.one_le_V hN' hS' (h.laws.2 hp') j s)
  have ht : (N.base.model ix.1).terminal ix.2 = false := hM.2
  have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
  rw [OpenHier.V_move hN p j hM.1 ht, OpenHier.V_move hN' p' j ((h.hand_none _).1 hM.1) ht', h.par,
    h.ways, h.menu, show ∀ X : ℝ, (2 : ℝ) ^ (N.par.ζ * τ) * (1 + X) = 2 ^ (N.par.ζ * τ) +
      2 ^ (N.par.ζ * τ) * X from fun X => by ring, mul_sum]
  refine Upto.add ?_ (upto_sum _ fun y hy => ?_)
  · have h1 := upto_two_rpow (a := 0) (b := N.par.ζ * τ) (e := N.par.ζ * (a + (ε + x))) (by
      rw [zero_sub, abs_neg, abs_mul, abs_of_pos hζ]
      exact mul_le_mul_of_nonneg_left (by linarith) hζ.le)
    rwa [Real.rpow_zero] at h1
  · have w0 : 0 ≤ (N.base.model ix.1).wayW j y / N.par.p₀ := by
      refine div_nonneg (mul_nonneg ?_ (hS.stateW _ _)) hS.unit
      cases y.1 with
      | none => exact zero_le_one
      | some a => exact hS.actW _ _ a
    have q0 : ∀ (K : OpenHier H A Ar ι St), K.Sound → ∀ {q : Sit ι St → Ar → ℝ},
        q (ix :: up) ∈ lawsOn (N.base.menuAt (ix :: up)).toList →
        0 ≤ ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, q (ix :: up) a *
          Meas.expect (K.aimOf ix.1 j ix.2 y a) (expFactor N.par.ωH) :=
      fun K hK q hq => sum_nonneg fun a _ => mul_nonneg (hq.1 a)
        (expect_nonneg (hK.aim _ _ _ _ _) fun d _ => (Real.exp_pos _).le)
    have t0 : (0 : ℝ) ≤ 2 ^ τ := (Real.rpow_pos_of_pos two_pos _).le
    have a2 : Upto (x + ε)
        (∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p' (ix :: up) a *
          Meas.expect (N'.aimOf ix.1 j ix.2 y a) (expFactor N.par.ωH))
        ((2 : ℝ) ^ τ * ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
          Meas.expect (N.aimOf ix.1 j ix.2 y a) (expFactor N.par.ωH)) := by
      rw [mul_sum]
      refine upto_sum _ fun a ha => ?_
      rw [← mul_assoc]
      exact (hr a ha).mul (h.aim _ _ _ _ _).symm ((hp' _ hM).1 a) (mul_nonneg t0 ((hp _ hM).1 a))
        (expect_nonneg (hS'.aim _ _ _ _ _) fun d _ => (Real.exp_pos _).le)
        (expect_nonneg (hS.aim _ _ _ _ _) fun d _ => (Real.exp_pos _).le)
    have a4 := ((a2.rpow (q0 N' hS' (hp' _ hM)) (mul_nonneg t0 (q0 N hS (hp _ hM)))
      hζ.le).const_mul (Real.rpow_nonneg w0 (1 - N.par.ζ))).mul (hl y hy).symm
        (mul_nonneg (Real.rpow_nonneg w0 _) (Real.rpow_nonneg (q0 N' hS' (hp' _ hM)) _))
        (mul_nonneg (Real.rpow_nonneg w0 _)
          (Real.rpow_nonneg (mul_nonneg t0 (q0 N hS (hp _ hM))) _)) (one' _) (one _)
    rw [Real.mul_rpow t0 (q0 N hS (hp _ hM)), ← Real.rpow_mul two_pos.le] at a4
    rw [h.volume, termReal, termReal]
    convert a4 using 1
    · ring
    · rw [mul_comm τ]
      ring

/-- **one move, for the long-term level.** The probabilities of the robot move together by `τ` bits,
and so does the present power. In the long-term level the two shifts work against each other.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `[Fintype H]`: finitely many players
* `h`: `Near N N' ε ε₀`
* `hN`: `N.Ok`
* `hN'`: `N'.Ok`
* `hS`: `N.Sound`
* `hS'`: `N'.Sound`
* `hη`: `0 < N.par.η`
* `p`: the policy of the robot in the first hierarchy (implicit)
* `p'`: its policy in the second one (implicit)
* `hp`: `N.Laws p`
* `hp'`: `N.Laws p'`
* `ix`: the model that is at work, with its state (implicit)
* `up`: the models that wait, with their states (implicit)
* `hM`: `N.Moves (ix :: up)`
* `τ`: by how many bits the probabilities of the robot move together (implicit)
* `x`: a bound for this shift, and for the error of each probability beside it, in bits (implicit)
* `d`: the error of the power of all beside the shift, in bits (implicit)
* `b`: the error of the later long-term levels, in bits (implicit)
* `e`: the claimed error, in bits (implicit)
* `hx`: `|τ| ≤ x`
* `hr`: `∀ a ∈ N.base.menuAt (ix :: up), Upto x (p' (ix :: up) a) (2 ^ τ * p (ix :: up) a)`
* `hP`: `|N'.P p' (ix :: up) - (τ + N.P p (ix :: up))| ≤ d`
* `hl`: `∀ a ∈ N.base.menuAt (ix :: up), ∀ m ∈ ((N.base.model ix.fst).moveLawOf ix.snd a).support,
  Upto (N.par.η * b) (N.VL p (⟨ix.fst, m.2⟩ :: up)) (N'.`
* `h1`: `x + (N.par.η * d + ε) + |1 - N.par.η| * x ≤ e`
* `h2`: `x + (N.par.η * b + ε) + x ≤ e`

The result: the values `V_L` are right up to the factor `2^e`. -/
theorem VL_step [Fintype H] (h : Near N N' ε ε₀) (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound)
    (hS' : N'.Sound) (hη : 0 < N.par.η) {p p' : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    (hp' : N.Laws p') {ix : Σ i, St i} {up : Sit ι St} (hM : N.Moves (ix :: up)) {τ x d b e : ℝ}
    (hx : |τ| ≤ x) (hr : ∀ a ∈ N.base.menuAt (ix :: up),
      Upto x (p' (ix :: up) a) ((2 : ℝ) ^ τ * p (ix :: up) a))
    (hP : |N'.P p' (ix :: up) - (τ + N.P p (ix :: up))| ≤ d)
    (hl : ∀ a ∈ N.base.menuAt (ix :: up), ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
      Upto (N.par.η * b) (N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up))
        (N'.VL p' ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)))
    (h1 : x + (N.par.η * d + ε) + |1 - N.par.η| * x ≤ e)
    (h2 : x + (N.par.η * b + ε) + x ≤ e) :
    Upto e (N'.VL p' (ix :: up)) (N.VL p (ix :: up)) := by
  have one : ∀ s, 0 ≤ N.VL p s := fun s => (OpenHier.VL_pos hN hS hp s).le
  have one' : ∀ s, 0 ≤ N'.VL p' s := fun s => (OpenHier.VL_pos hN' hS' (h.laws.2 hp') s).le
  have ht : (N.base.model ix.1).terminal ix.2 = false := hM.2
  have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
  have hω' : 0 < N.par.ωr := hS.rate
  have u0 : ∀ y : ℝ, (0 : ℝ) < 2 ^ y := fun y => Real.rpow_pos_of_pos two_pos _
  rw [OpenHier.VL_move hN' p' ((h.hand_none _).1 hM.1) ht', OpenHier.VL_move hN p hM.1 ht, h.par,
    h.menu]
  refine upto_sum _ fun a ha => ?_
  have ha' : a ∈ (N'.base.model ix.1).robotMenu ix.2 := (h.menu _ _).symm ▸ ha
  have split : ∀ (μ : Meas ℝ (ℝ × St ix.1)) (c : ℝ) (w : Sit ι St → ℝ),
      Meas.expect μ (fun m => c * stayExp N.par.ωr m.1 +
        expFactor N.par.ωr m.1 * w ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) =
      Meas.expect μ (fun m => c * stayExp N.par.ωr m.1 + expFactor N.par.ωr m.1 * 0) +
        Meas.expect μ (fun m => 0 * stayExp N.par.ωr m.1 +
          expFactor N.par.ωr m.1 * w ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) := fun μ c w => by
    rw [expect_eq_sum μ _ subset_rfl, expect_eq_sum μ _ subset_rfl, expect_eq_sum μ _ subset_rfl,
      ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  have g1 : ∀ (K : OpenHier H A Ar ι St), K.Sound → (K.base.model ix.1).terminal ix.2 = false →
      a ∈ (K.base.model ix.1).robotMenu ix.2 → ∀ c : ℝ, 0 ≤ c →
      0 ≤ Meas.expect ((K.base.model ix.1).moveLawOf ix.2 a) fun m =>
        c * stayExp N.par.ωr m.1 + expFactor N.par.ωr m.1 * 0 :=
    fun K hK hKt hKa c hc => expect_nonneg (hK.move _ _ hKt a hKa).1 fun m hm =>
      add_nonneg (mul_nonneg hc (OpenHier.stayExp_nonneg hω' (hK.dur _ _ hKt a hKa m hm)))
        (mul_nonneg (Real.exp_pos _).le le_rfl)
  have g2 : ∀ (K : OpenHier H A Ar ι St), K.Sound → (K.base.model ix.1).terminal ix.2 = false →
      a ∈ (K.base.model ix.1).robotMenu ix.2 → ∀ w : Sit ι St → ℝ, (∀ s, 0 ≤ w s) →
      0 ≤ Meas.expect ((K.base.model ix.1).moveLawOf ix.2 a) fun m =>
        0 * stayExp N.par.ωr m.1 +
          expFactor N.par.ωr m.1 * w ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) :=
    fun K hK hKt hKa w hw => expect_nonneg (hK.move _ _ hKt a hKa).1 fun m _ =>
      add_nonneg (by rw [zero_mul]) (mul_nonneg (Real.exp_pos _).le (hw _))
  have x0 : 0 ≤ x := (abs_nonneg _).trans hx
  have pa := (hp _ hM).1 a
  have pa' := (hp' _ hM).1 a
  rw [split _ _ (N'.VL p'), split _ _ (N.VL p), mul_add, mul_add]
  refine Upto.add ?_ ?_
  · -- the present power
    have a1 : Upto (N.par.η * d)
        (Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
          (2 : ℝ) ^ (-(N.par.η * N'.P p' (ix :: up))) * stayExp N.par.ωr m.1 +
            expFactor N.par.ωr m.1 * 0)
        (Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
          (2 : ℝ) ^ (-(N.par.η * (τ + N.P p (ix :: up)))) * stayExp N.par.ωr m.1 +
            expFactor N.par.ωr m.1 * 0) := by
      refine expect_upto (hS.move _ _ ht a ha).1 fun m hm => ?_
      have s0 : 0 ≤ stayExp N.par.ωr m.1 :=
        OpenHier.stayExp_nonneg hω' (hS.dur _ _ ht a ha m hm)
      rw [mul_zero, add_zero, add_zero, mul_comm _ (stayExp _ _), mul_comm _ (stayExp _ _)]
      refine Upto.const_mul (upto_two_rpow ?_) s0
      rw [show -(N.par.η * N'.P p' (ix :: up)) - -(N.par.η * (τ + N.P p (ix :: up))) =
        -(N.par.η * (N'.P p' (ix :: up) - (τ + N.P p (ix :: up)))) by ring, abs_neg, abs_mul,
        abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left hP hη.le
    have a2 := (h.move ix.1 ix.2 ht a ha ((2 : ℝ) ^ (-(N.par.η * N'.P p' (ix :: up))))
      (fun _ => 0) (u0 _).le fun _ => le_rfl).symm
    have e0 : (Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
          (2 : ℝ) ^ (-(N.par.η * (τ + N.P p (ix :: up)))) * stayExp N.par.ωr m.1 +
            expFactor N.par.ωr m.1 * 0) = (2 : ℝ) ^ (-(N.par.η * τ)) *
        Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
          (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr m.1 +
            expFactor N.par.ωr m.1 * 0 := by
      rw [expect_eq_sum _ _ subset_rfl, expect_eq_sum _ _ subset_rfl, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [show -(N.par.η * (τ + N.P p (ix :: up))) =
        -(N.par.η * τ) + -(N.par.η * N.P p (ix :: up)) by ring, Real.rpow_add two_pos]
      ring
    have g := g1 N hS ht ha _ (u0 (-(N.par.η * N.P p (ix :: up)))).le
    have g' := g1 N' hS' ht' ha' _ (u0 (-(N.par.η * N'.P p' (ix :: up)))).le
    have a3 := (hr a ha).mul (a2.trans a1) pa' (mul_nonneg (u0 _).le pa) g'
      (e0 ▸ mul_nonneg (u0 _).le g)
    rw [e0] at a3
    have a4 : Upto (|1 - N.par.η| * x) ((2 : ℝ) ^ ((1 - N.par.η) * τ)) 1 := by
      have := upto_two_rpow (a := (1 - N.par.η) * τ) (b := 0) (e := |1 - N.par.η| * x) (by
        rw [sub_zero, abs_mul]
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      rwa [Real.rpow_zero] at this
    have a5 := a4.mul (upto_self le_rfl (mul_nonneg pa g)) (u0 _).le zero_le_one
      (mul_nonneg pa g) (mul_nonneg pa g)
    rw [one_mul, add_zero] at a5
    have e1 : ∀ X : ℝ, (2 : ℝ) ^ τ * p (ix :: up) a * ((2 : ℝ) ^ (-(N.par.η * τ)) * X) =
        (2 : ℝ) ^ ((1 - N.par.η) * τ) * (p (ix :: up) a * X) := fun X => by
      rw [show (1 - N.par.η) * τ = τ + -(N.par.η * τ) by ring, Real.rpow_add two_pos]
      ring
    rw [e1] at a3
    refine (a3.trans a5).mono (mul_nonneg pa' g') (mul_nonneg pa g) ?_
    linarith
  · -- what comes later
    have a1 : Upto (N.par.η * b)
        (Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
          0 * stayExp N.par.ωr m.1 +
            expFactor N.par.ωr m.1 * N'.VL p' ((⟨ix.1, m.2⟩ : Σ i, St i) :: up))
        (Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
          0 * stayExp N.par.ωr m.1 +
            expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) := by
      refine expect_upto (hS.move _ _ ht a ha).1 fun m hm => ?_
      rw [zero_mul, zero_add, zero_add]
      exact ((hl a ha m hm).symm).const_mul (Real.exp_pos _).le
    have a2 := (h.move ix.1 ix.2 ht a ha 0
      (fun x' => N'.VL p' ((⟨ix.1, x'⟩ : Σ i, St i) :: up)) le_rfl fun x' => one' _).symm
    have g := g2 N hS ht ha _ one
    have g' := g2 N' hS' ht' ha' _ one'
    have a3 := (hr a ha).mul (a2.trans a1) pa' (mul_nonneg (u0 _).le pa) g' g
    have a4 : Upto x ((2 : ℝ) ^ τ) 1 := by
      have := upto_two_rpow (a := τ) (b := 0) (e := x) (by rwa [sub_zero])
      rwa [Real.rpow_zero] at this
    have a5 := a4.mul (upto_self le_rfl (mul_nonneg pa g)) (u0 _).le zero_le_one
      (mul_nonneg pa g) (mul_nonneg pa g)
    rw [one_mul, add_zero] at a5
    rw [mul_assoc] at a3
    refine (a3.trans a5).mono (mul_nonneg pa' g') (mul_nonneg pa g) ?_
    linarith

/-- **the factor by which the bound grows with every move**: `1 + 2β max(1, 1/η)`.

* `m`: the numbers of the metric

The result is a number. -/
noncomputable def pace (m : MetricPar) : ℝ := 1 + 2 * m.β * max 1 (1 / m.η)

/-- **the bound in bits, with `n` moves left**: `λ^n (ε₀ + n (1 + 1/η) ε)` with `λ = pace m`.

* `m`: the numbers of the metric
* `ε`: the error of a single step, in bits
* `ε₀`: the error at the edge of the hierarchy, in bits
* `n`: the number of moves left

The result is a number. -/
noncomputable def sharp (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) : ℝ :=
  pace m ^ n * (ε₀ + n * ((1 + 1 / m.η) * ε))

/-- the factor is at least 1.

* `m`: the numbers of the metric (implicit)
* `hβ`: `0 ≤ m.β`

The result is the inequality. -/
theorem one_le_pace {m : MetricPar} (hβ : 0 ≤ m.β) : 1 ≤ pace m := by
  have : 0 ≤ 2 * m.β * max 1 (1 / m.η) :=
    mul_nonneg (by linarith) (zero_le_one.trans (le_max_left _ _))
  unfold pace
  linarith

/-- the bound is not negative.

* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `m`: the numbers of the metric (implicit)
* `hβ`: `0 ≤ m.β`
* `hη`: `0 < m.η`
* `hε`: `0 ≤ ε`
* `h0`: `0 ≤ ε₀`
* `n`: the number of moves left

The result is the inequality. -/
theorem sharp_nonneg {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀)
    (n : ℕ) : 0 ≤ sharp m ε ε₀ n := by
  have h1 := zero_le_one.trans (one_le_pace hβ)
  unfold sharp
  positivity

/-- how the bound grows with one more move.

* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `m`: the numbers of the metric (implicit)
* `hβ`: `0 ≤ m.β`
* `hη`: `0 < m.η`
* `hε`: `0 ≤ ε`
* `n`: the number of moves left

The result is the inequality. -/
theorem sharp_succ {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε) (n : ℕ) :
    pace m * sharp m ε ε₀ n + pace m * ((1 + 1 / m.η) * ε) ≤ sharp m ε ε₀ (n + 1) := by
  have h1 := one_le_pace hβ
  have h2 : pace m ≤ pace m ^ (n + 1) := le_self_pow₀ h1 (Nat.succ_ne_zero n)
  have h3 : 0 ≤ (1 + 1 / m.η) * ε := by positivity
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have e : sharp m ε ε₀ (n + 1) =
      pace m * sharp m ε ε₀ n + pace m ^ (n + 1) * ((1 + 1 / m.η) * ε) := by
    unfold sharp
    push_cast
    ring
  rw [e]
  linarith

/-- the bound does not fall if more moves are left.

* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `m`: the numbers of the metric (implicit)
* `hβ`: `0 ≤ m.β`
* `hη`: `0 < m.η`
* `hε`: `0 ≤ ε`
* `h0`: `0 ≤ ε₀`

The result is the statement on the list. -/
theorem sharp_mono {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) :
    Monotone (sharp m ε ε₀) :=
  monotone_nat_of_le_succ fun n => by
    have h1 := one_le_pace hβ
    have h2 := sharp_succ (ε₀ := ε₀) hβ hη hε n
    have h3 := sharp_nonneg (m := m) hβ hη hε h0 n
    have h4 : 0 ≤ pace m * ((1 + 1 / m.η) * ε) := by positivity
    have h5 := mul_le_mul_of_nonneg_right h1 h3
    linarith

/-- the three inequalities for one move: for the individual powers, for the present power in the
long-term level, and for what comes later in it.

* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `m`: the numbers of the metric (implicit)
* `hβ`: `0 ≤ m.β`
* `hη`: `0 < m.η`
* `hε`: `0 ≤ ε`
* `h0`: `0 ≤ ε₀`
* `n`: the number of moves left
* `x`: the error of the weights of the actions, in bits (implicit)
* `hx`: `x = m.β * (sharp m ε ε₀ n + ε / m.η)`

The result is the three inequalities. -/
theorem sharp_steps {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀)
    (n : ℕ) {x : ℝ} (hx : x = m.β * (sharp m ε ε₀ n + ε / m.η)) :
    sharp m ε ε₀ n + (ε + x) + x ≤ sharp m ε ε₀ (n + 1) ∧
      x + (m.η * (sharp m ε ε₀ n + (ε + x)) + ε) + |1 - m.η| * x ≤ m.η * sharp m ε ε₀ (n + 1) ∧
        x + (m.η * sharp m ε ε₀ n + ε) + x ≤ m.η * sharp m ε ε₀ (n + 1) := by
  have hs := sharp_succ (ε₀ := ε₀) hβ hη hε n
  have hE := sharp_nonneg (m := m) hβ hη hε h0 n
  set E := sharp m ε ε₀ n
  set E' := sharp m ε ε₀ (n + 1)
  set μ := max 1 (1 / m.η) with eμ
  have m1 : 1 ≤ μ := le_max_left _ _
  have m2 : 1 / m.η ≤ μ := le_max_right _ _
  have m3 : 1 ≤ m.η * μ := by
    have := mul_le_mul_of_nonneg_left m2 hη.le
    rwa [mul_one_div_cancel hη.ne'] at this
  have m4 : 1 + m.η + |1 - m.η| = 2 * (m.η * μ) := by
    rcases le_total m.η 1 with h | h
    · have : μ = 1 / m.η := max_eq_right ((one_le_div hη).2 h)
      rw [this, mul_one_div_cancel hη.ne', abs_of_nonneg (sub_nonneg.2 h)]
      ring
    · have : μ = 1 := max_eq_left ((div_le_one hη).2 h)
      rw [this, abs_of_nonpos (sub_nonpos.2 h)]
      ring
  set y := ε / m.η with ey
  have y0 : 0 ≤ y := div_nonneg hε hη.le
  have y1 : m.η * y = ε := mul_div_cancel₀ _ hη.ne'
  have p1 : pace m = 1 + 2 * m.β * μ := rfl
  have p2 : (1 + 1 / m.η) * ε = ε + y := by rw [ey]; ring
  rw [p1, p2] at hs
  have q1 : 0 ≤ m.β * E := mul_nonneg hβ hE
  have q2 : 0 ≤ m.β * y := mul_nonneg hβ y0
  have q3 : 0 ≤ m.β * ε := mul_nonneg hβ hε
  have hs' := mul_le_mul_of_nonneg_left hs hη.le
  have r1 : m.β * E ≤ m.β * E * μ := le_mul_of_one_le_right q1 m1
  have r2 : m.β * y ≤ m.β * y * μ := le_mul_of_one_le_right q2 m1
  have r3 : 0 ≤ m.β * ε * μ := mul_nonneg q3 (zero_le_one.trans m1)
  have r4 : m.β * E ≤ m.β * E * (m.η * μ) := le_mul_of_one_le_right q1 m3
  have r5 : m.β * y ≤ m.β * y * (m.η * μ) := le_mul_of_one_le_right q2 m3
  have r6 : 0 ≤ m.β * ε * (m.η * μ) := mul_nonneg q3 (zero_le_one.trans m3)
  have exp : m.η * ((1 + 2 * m.β * μ) * E + (1 + 2 * m.β * μ) * (ε + y)) =
      m.η * E + 2 * (m.β * E * (m.η * μ)) + m.η * ε + ε + 2 * (m.β * ε * (m.η * μ)) +
        2 * (m.β * y * (m.η * μ)) := by
    linear_combination y1
  rw [exp] at hs'
  subst hx
  refine ⟨by nlinarith, ?_, by nlinarith [mul_nonneg hη.le hε]⟩
  have t1 : m.β * (E + y) + (m.η * (E + (ε + m.β * (E + y))) + ε) + |1 - m.η| * (m.β * (E + y)) =
      (1 + m.η + |1 - m.η|) * (m.β * (E + y)) + m.η * E + m.η * ε + ε := by ring
  rw [t1, m4]
  linarith

/-- the bound for the values `V` and `V_L` and for the probabilities of the robot, by induction on
the rank of the situation.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is at least one player
* `h`: `Near N N' ε ε₀`
* `hL`: `∀ (s : Sit ι St), Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)`
* `hN`: `N.Ok`
* `hN'`: `N'.Ok`
* `hS`: `N.Sound`
* `hS'`: `N'.Sound`
* `hξ`: `0 < N.par.ξ`
* `hη`: `0 < N.par.η`
* `hβ`: `0 ≤ N.par.β`
* `hε`: `0 ≤ ε`
* `h0`: `0 ≤ ε₀`
* `p`: the policy of the robot in the first hierarchy (implicit)
* `p'`: its policy in the second one (implicit)
* `hc`: `N.Consistent p`
* `hc'`: `N'.Consistent p'`
* `s`: the situation

The result is the three statements. -/
theorem sharp_core [Fintype H] [Nonempty H] (h : Near N N' ε ε₀)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, Upto (N.par.ζ * sharp N.par ε ε₀ (N.base.rank s)) (N.V p j s) (N'.V p' j s)) ∧
      Upto (N.par.η * sharp N.par ε ε₀ (N.base.rank s)) (N.VL p s) (N'.VL p' s) ∧
        (N.Moves s → ∀ a ∈ N.base.menuAt s,
          Upto (sharp N.par ε ε₀ (N.base.rank s)) (p s a) (p' s a)) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hζ := hS.zeta
  have hm := sharp_mono (m := N.par) hβ hη hε h0
  have E0 := fun n => sharp_nonneg (m := N.par) hβ hη hε h0 n
  have b0 : sharp N.par ε ε₀ 0 = ε₀ := by simp [sharp]
  have v1 : ∀ j s, 0 < N.V p j s := fun j s =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s)
  have v1' : ∀ j s, 0 < N'.V p' j s := fun j s =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' (h.laws.2 hp') j s)
  have l1 : ∀ s, 0 < N.VL p s := fun s => OpenHier.VL_pos hN hS hp s
  have l1' : ∀ s, 0 < N'.VL p' s := fun s => OpenHier.VL_pos hN' hS' (h.laws.2 hp') s
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      have hμ0 : N'.base.hand s ≠ none := fun e => by
        rw [(h.hand_none s).2 e] at hμ
        cases hμ
      obtain ⟨μ', hμ'⟩ := Option.ne_none_iff_exists'.1 hμ0
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
        ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_hand hN hS hμ)).symm⟩
      have hl : ∀ s' ∈ μ.support, N.base.rank s' < m + 1 := fun s' hs' =>
        hk ▸ hN.hand s μ hμ s' hs'
      have st : sharp N.par ε ε₀ m + (1 + 1 / N.par.η) * ε ≤ sharp N.par ε ε₀ (m + 1) := by
        have h1 := one_le_pace (m := N.par) hβ
        have h2 := sharp_succ (m := N.par) (ε₀ := ε₀) hβ hη hε m
        have h3 : 0 ≤ (1 + 1 / N.par.η) * ε := by positivity
        have h4 := mul_le_mul_of_nonneg_right h1 (E0 m)
        have h5 := mul_le_mul_of_nonneg_right h1 h3
        linarith
      have y0 : 0 ≤ 1 / N.par.η * ε := by positivity
      refine ⟨fun j => ?_, ?_, fun hM => absurd hM.1 (by simp [hμ])⟩
      · rw [OpenHier.V_hand hN p j hμ, OpenHier.V_hand hN' p' j hμ']
        have a1 : Upto (N.par.ζ * sharp N.par ε ε₀ m) (Meas.expect μ (N.V p j))
            (Meas.expect μ (N'.V p' j)) :=
          expect_upto (hS.handed s μ hμ).1 fun s' hs' =>
            ((ih _ (hl s' hs') s' rfl).1 j).mono (v1 _ _).le (v1' _ _).le
              (mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 (hl s' hs'))) hζ.le)
        have a2 := (h.hand_law s μ μ' hμ hμ').expect fun s => (v1' j s).le
        refine (a1.trans a2).mono (expect_nonneg (hS.handed s μ hμ).1 fun s' _ => (v1 _ _).le)
          (expect_nonneg (hS'.handed s μ' hμ').1 fun s' _ => (v1' _ _).le) ?_
        have b1 : min N.par.ζ 1 * ε ≤ N.par.ζ * ε :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hε
        have b2 := mul_le_mul_of_nonneg_left st hζ.le
        have b3 := mul_nonneg hζ.le y0
        linarith
      · rw [OpenHier.VL_hand hN p hμ, OpenHier.VL_hand hN' p' hμ']
        have a1 : Upto (N.par.η * sharp N.par ε ε₀ m) (Meas.expect μ (N.VL p))
            (Meas.expect μ (N'.VL p')) :=
          expect_upto (hS.handed s μ hμ).1 fun s' hs' =>
            ((ih _ (hl s' hs') s' rfl).2.1).mono (l1 _).le (l1' _).le
              (mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 (hl s' hs'))) hη.le)
        have a2 := (h.hand_law s μ μ' hμ hμ').expect fun s => (l1' s).le
        refine (a1.trans a2).mono (expect_nonneg (hS.handed s μ hμ).1 fun s' _ => (l1 _).le)
          (expect_nonneg (hS'.handed s μ' hμ').1 fun s' _ => (l1' _).le) ?_
        have b1 : min N.par.ζ 1 * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (min_le_right _ _) hε
        have b2 := mul_le_mul_of_nonneg_left st hη.le
        have b3 : N.par.η * ((1 + 1 / N.par.η) * ε) = N.par.η * ε + ε := by field_simp
        have b4 := mul_nonneg hη.le hε
        rw [mul_add, b3] at b2
        linarith
    | none =>
      have hμ' := (h.hand_none s).1 hμ
      cases he : N.base.atEdge s with
      | true =>
        have hb : ε₀ ≤ sharp N.par ε ε₀ k := b0.symm.le.trans (hm (Nat.zero_le k))
        refine ⟨fun j => ?_, ?_, fun hM => absurd hM.2 (by simp [he])⟩
        · rw [OpenHier.V_edge p j hμ he, OpenHier.V_edge p' j hμ' ((h.atEdge s).trans he)]
          exact (h.edgeV j s).mono (zero_le_one.trans (hS.one_le_edge j s))
            (zero_le_one.trans (hS'.one_le_edge j s)) (mul_le_mul_of_nonneg_left hb hζ.le)
        · rw [OpenHier.VL_edge p hμ he, OpenHier.VL_edge p' hμ' ((h.atEdge s).trans he)]
          exact (hL s).mono (hS.edge_pos s).le (hS'.edge_pos s).le
            (mul_le_mul_of_nonneg_left hb hη.le)
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
          have hM : N.Moves (ix :: up) := ⟨hμ, he⟩
          have hM' := (h.moves _).2 hM
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
            ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_moves hN hS hM)).symm⟩
          have later : ∀ a ∈ N.base.menuAt (ix :: up),
              ∀ x ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
                Upto (N.par.η * sharp N.par ε ε₀ m) (N.VL p ((⟨ix.1, x.2⟩ : Σ i, St i) :: up))
                  (N'.VL p' ((⟨ix.1, x.2⟩ : Σ i, St i) :: up)) := fun a ha x hx => by
            have hl : N.base.rank ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) < m + 1 :=
              hk ▸ hN.act ix.1 ix.2 up hμ ht a ha x hx
            exact ((ih _ hl _ rfl).2.1).mono (l1 _).le (l1' _).le
              (mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 hl)) hη.le)
          have way : ∀ j, ∀ y ∈ (N.base.model ix.1).ways j ix.2,
              Upto (N.par.ζ * sharp N.par ε ε₀ m) (N.V p j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))
                (N'.V p' j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) := fun j y hy => by
            have hl : N.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < m + 1 :=
              hk ▸ hN.way ix.1 ix.2 up hμ ht j y hy
            exact ((ih _ hl _ rfl).1 j).mono (v1 _ _).le (v1' _ _).le
              (mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 hl)) hζ.le)
          -- the values of the actions
          have hQ : ∀ a ∈ N.base.menuAt (ix :: up), |N.Q p (ix :: up) a - N'.Q p' (ix :: up) a| ≤
              sharp N.par ε ε₀ m + ε / N.par.η := fun a ha => by
            have ha' : a ∈ (N'.base.model ix.1).robotMenu ix.2 := (h.menu _ _).symm ▸ ha
            rw [OpenHier.Q_eq hN, OpenHier.Q_eq hN', h.par, levelL_upto hη
              (expect_pos (hS.move _ _ ht a ha) fun _ => l1 _)
              (expect_pos (hS'.move _ _ ht' a ha') fun _ => l1' _), mul_add,
              mul_div_cancel₀ _ hη.ne']
            exact Upto.trans (expect_upto (hS.move _ _ ht a ha).1 fun x hx => later a ha x hx)
              (h.land ix.1 ix.2 ht a ha (fun x' => N'.VL p' ((⟨ix.1, x'⟩ : Σ i, St i) :: up))
                fun x' => (l1' _).le)
          obtain ⟨τ, hτ, hr⟩ := soft_shift (hN.menu _ hμ he) hβ hQ
          set x := N.par.β * (sharp N.par ε ε₀ m + ε / N.par.η) with ex
          obtain ⟨n1, n2, n3⟩ := sharp_steps (m := N.par) (ε₀ := ε₀) hβ hη hε h0 m ex
          have hr' : ∀ a ∈ N.base.menuAt (ix :: up),
              Upto x (p' (ix :: up) a) ((2 : ℝ) ^ τ * p (ix :: up) a) := fun a ha => by
            rw [consistent_soft hc hM, consistent_soft hc' hM', h.menuAt, h.par]
            exact hr a ha
          have x0 : 0 ≤ x := (abs_nonneg _).trans hτ
          have hV := fun j => V_step h hN hN' hS hS' hp hp' hM hτ (E0 m) hε hr' j (way j)
          have u0 : ∀ y : ℝ, (0 : ℝ) < 2 ^ y := fun y => Real.rpow_pos_of_pos two_pos _
          have one : ∀ c : ℝ, 0 ≤ c → ∀ X : ℝ, 0 ≤ X →
              Upto (c * x) ((2 : ℝ) ^ (c * τ) * X) X := fun c hc X hX => by
            have q := (upto_two_rpow (a := c * τ) (b := 0) (e := c * x) (by
              rw [sub_zero, abs_mul, abs_of_nonneg hc]
              exact mul_le_mul_of_nonneg_left hτ hc)).mul (upto_self le_rfl hX) (u0 _).le
                (u0 _).le hX hX
            rwa [Real.rpow_zero, one_mul, add_zero] at q
          have hP : |N'.P p' (ix :: up) - (τ + N.P p (ix :: up))| ≤
              sharp N.par ε ε₀ m + (ε + x) := by
            rw [OpenHier.P_eq, OpenHier.P_eq, h.par, h.humans, ← levelP_add hξ.ne' hS.humans]
            refine (levelP_upto hξ hS.humans hS.humans (d := 0) (fun j => ?_) fun j => ?_).trans_eq
              (zero_add _)
            · have e1 : τ + levelI N.par.ζ (N.V p j (ix :: up)) =
                  levelI N.par.ζ ((2 : ℝ) ^ (N.par.ζ * τ) * N.V p j (ix :: up)) := by
                rw [levelI, levelI, Real.logb_mul (u0 _).ne' (v1 _ _).ne',
                  Real.logb_rpow two_pos (by norm_num)]
                field_simp
              rw [e1]
              exact (levelI_upto hζ (v1' _ _) (mul_pos (u0 _) (v1 _ _))).2 (hV j)
            · exact upto_self (mul_zero _).ge (hS.humans j).le
          refine ⟨fun j => ?_, ?_, fun _ a ha => ?_⟩
          · refine ((hV j).trans (one _ hζ.le _ (v1 _ _).le)).symm.mono (v1 _ _).le (v1' _ _).le ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left n1 hζ.le
          · exact (VL_step h hN hN' hS hS' hη hp hp' hM hτ hr' hP later n2 n3).symm
          · have p0 := (hp _ hM).1 a
            have p0' := (hp' _ hM).1 a
            have q := (hr' a ha).trans (by
              have := one 1 zero_le_one _ p0
              rwa [one_mul, one_mul] at this)
            refine q.symm.mono p0 p0' ?_
            have := E0 m
            linarith

/-- **a model that is only roughly right, and a robot that follows the soft rule: the sharper
bound.** In a situation of rank `n` every individual power, the power of all and the long-term level
are right up to `λ^n (ε₀ + n (1 + 1/η) ε)` bits, with `λ = 1 + 2β max(1, 1/η)`. Each probability of
the robot is right up to 2 to the power of this number.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is at least one player
* `h`: `Near N N' ε ε₀`
* `hL`: `∀ (s : Sit ι St), Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)`
* `hN`: `N.Ok`
* `hN'`: `N'.Ok`
* `hS`: `N.Sound`
* `hS'`: `N'.Sound`
* `hξ`: `0 < N.par.ξ`
* `hη`: `0 < N.par.η`
* `hβ`: `0 ≤ N.par.β`
* `hε`: `0 ≤ ε`
* `h0`: `0 ≤ ε₀`
* `p`: the policy of the robot in the first hierarchy (implicit)
* `p'`: its policy in the second one (implicit)
* `hc`: `N.Consistent p`
* `hc'`: `N'.Consistent p'`
* `s`: the situation

The result is the four statements. -/
theorem near_rule_sharp [Fintype H] [Nonempty H] (h : Near N N' ε ε₀)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        sharp N.par ε ε₀ (N.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤ sharp N.par ε ε₀ (N.base.rank s) ∧
        |N.L p s - N'.L p' s| ≤ sharp N.par ε ε₀ (N.base.rank s) ∧
          (N.Moves s → ∀ a ∈ N.base.menuAt s,
            Upto (sharp N.par ε ε₀ (N.base.rank s)) (p s a) (p' s a)) := by
  obtain ⟨h1, h2, h3⟩ := sharp_core h hL hN hN' hS hS' hξ hη hβ hε h0 hc hc' s
  have hp := consistent_laws hN hc
  have hp' := consistent_laws hN' hc'
  have hI : ∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
      sharp N.par ε ε₀ (N.base.rank s) := fun j =>
    (levelI_upto hS.zeta (zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s))
      (zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' hp' j s))).2 (h1 j)
  refine ⟨hI, ?_, ?_, h3⟩
  · rw [OpenHier.P_eq, OpenHier.P_eq, h.par, h.humans]
    exact (levelP_upto hξ hS.humans hS.humans (d := 0) hI fun j =>
      upto_self (mul_zero _).ge (hS.humans j).le).trans_eq (zero_add _)
  · rw [L_eq, L_eq, h.par]
    exact (levelL_upto hη (OpenHier.VL_pos hN hS hp s) (OpenHier.VL_pos hN' hS' hp' s)).2 h2

end Rough
end SafeAgents
