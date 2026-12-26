import Trial.GoalFree.RegCopies
import Trial.GoalFree.RegWords

/-!
# The regularised version: a lower bound of power (trial, for review)

Second half of the main theorem of `RegUnique.lean`. `X` is a metric on the list `RegAxioms`, with
its two numbers `b, ρ ≥ 0` (`RegForm X b ρ`); `W_i` is the law of the plan `i`, `v` the volumes, `d`
the delays. If the plan is drawn with the chances `p`, and plan and outcome then share the
information `info M p > 0`, then

`info M p + ∑_i p_i (b relEnt W_i v − ρ ∑_y W_i(y) d_y) ≤ X S` (`RegForm.le_of_info`).

1. **One round.** The logarithms of `W_i(y) / play M p y` and of `W_i(y) / v_y`, and the delay, have
   means that are the three parts of this sum. For small `θ > 0` this bounds the means of their
   `θ`-th powers (`exists_typical`).
2. **Many copies.** With `n` rounds and plans that ignore the earlier outcomes (`copies_typical`)
   all three numbers are, up to `2 n τ`, at least as good as `n` times their means, but for a chance
   that falls exponentially (Markov's inequality, `miss_le`).
3. **Code.** So there is a code with about `2^(n (info M p − 2 τ))` words that are read off good
   outcomes only, and `RegForm.le_of_typical` applies. Divide by `n`.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {b ρ : ℝ} {S : Situation} {Ω : Type} [Fintype Ω]

/-! ### Outcomes that miss a threshold -/

/-- a ratio below a threshold, in the form of Markov's inequality.

* `ha`, `hq`, `ht`, `hθ`: `0 < a`; `0 < q`; `0 < t`; `0 < θ`
* `h`: `a ≤ t * q`
* `a`, `q`: the two numbers of the ratio (implicit), with `ha`, `hq`: positive
* `t`: the threshold (implicit), with `ht`: positive, `h`: the ratio does not exceed it
* `θ`: the exponent (implicit), with `hθ`: positive

The result is the inequality. -/
theorem one_le_mul_ratio {a q t θ : ℝ} (ha : 0 < a) (hq : 0 < q) (ht : 0 < t) (hθ : 0 < θ)
    (h : a ≤ t * q) : 1 ≤ t ^ θ * (a / q) ^ (-θ) := by
  have l := Real.rpow_le_rpow_of_nonpos (div_pos ha hq) ((div_le_iff₀ hq).2 h)
    (neg_nonpos.2 hθ.le)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left l (Real.rpow_nonneg ht.le θ))
  rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]

open Classical in
/-- **the chance that the drawn plan and its outcome miss one of three thresholds** (Markov's
inequality).

* `[Fintype Ω]`: `Ω` is finite
* `hL`, `hp`, `hv`, `hθ`: `L.Ok`; `GoalFree.IsLaw p`; `∀ (y : Ω), 0 < v y`; `0 < θ`
* `h1`, `h2`: `0 < t₁`; `0 < t₂`
* `Ω`: the outcomes, finitely many (implicit)
* `L`: the menu (implicit), with `hL`: probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law
* `v`, `d`: the volumes and the delays (implicit), with `hv`: volumes are positive
* `θ`: the exponent (implicit), with `hθ`: positive
* `t₁`, `t₂`: the thresholds for the chance of the outcome under the plan, compared with that on
  average and with the volume (implicit), with `h1`, `h2`: positive
* `δ`: the threshold for the delay

The result is the inequality; its right side has the means of three powers. -/
theorem miss_le {L : Menu Ω} (hL : L.Ok) {p : L.Opt → ℝ} (hp : IsLaw p) {v d : Ω → ℝ}
    (hv : ∀ y, 0 < v y) {θ t₁ t₂ : ℝ} (hθ : 0 < θ) (h1 : 0 < t₁) (h2 : 0 < t₂) (δ : ℝ) :
    ∑ i, p i * ∑ y, (if t₁ * play L p y < L.law i y ∧ t₂ * v y < L.law i y ∧ d y ≤ δ then 0
      else L.law i y)
        ≤ t₁ ^ θ * meanOf L p (fun i y => (L.law i y / play L p y) ^ (-θ))
          + t₂ ^ θ * meanOf L p (fun i y => (L.law i y / v y) ^ (-θ))
            + 2 ^ (-(θ * δ)) * meanOf L p (fun _ y => (2 : ℝ) ^ (θ * d y)) := by
  have hq := (play_law hL hp).1
  have e : t₁ ^ θ * meanOf L p (fun i y => (L.law i y / play L p y) ^ (-θ))
      + t₂ ^ θ * meanOf L p (fun i y => (L.law i y / v y) ^ (-θ))
        + 2 ^ (-(θ * δ)) * meanOf L p (fun _ y => (2 : ℝ) ^ (θ * d y))
      = ∑ i, p i * ∑ y, L.law i y * (t₁ ^ θ * (L.law i y / play L p y) ^ (-θ)
        + t₂ ^ θ * (L.law i y / v y) ^ (-θ) + 2 ^ (-(θ * δ)) * (2 : ℝ) ^ (θ * d y)) := by
    simp only [meanOf, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : p i = 0
  · rw [hi, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (hp.1 i)
  have w0 := (hL i).1 y
  have n1 : 0 ≤ t₁ ^ θ * (L.law i y / play L p y) ^ (-θ) :=
    mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg (div_nonneg w0 (hq y)) _)
  have n2 : 0 ≤ t₂ ^ θ * (L.law i y / v y) ^ (-θ) :=
    mul_nonneg (Real.rpow_nonneg h2.le _) (Real.rpow_nonneg (div_nonneg w0 (hv y).le) _)
  have n3 : (0 : ℝ) ≤ 2 ^ (-(θ * δ)) * 2 ^ (θ * d y) :=
    mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg two_pos.le _)
  split_ifs with hy
  · exact mul_nonneg w0 (add_nonneg (add_nonneg n1 n2) n3)
  · rcases w0.eq_or_lt with e | e
    · rw [← e, zero_mul]
    · refine le_mul_of_one_le_right e.le ?_
      by_cases c1 : t₁ * play L p y < L.law i y
      · by_cases c2 : t₂ * v y < L.law i y
        · have c3 : δ < d y := not_le.1 fun h => hy ⟨c1, c2, h⟩
          have : (1 : ℝ) ≤ 2 ^ (-(θ * δ)) * 2 ^ (θ * d y) := by
            rw [← Real.rpow_add two_pos]
            exact Real.one_le_rpow one_le_two (by nlinarith)
          linarith
        · have := one_le_mul_ratio e (hv y) h2 hθ (not_lt.1 c2)
          linarith
      · have q1 : 0 < play L p y := (hq y).lt_of_ne fun h' =>
          e.ne' (play_covers hL hp.1 hi y h'.symm)
        have := one_le_mul_ratio e q1 h1 hθ (not_lt.1 c1)
        linarith

/-! ### One round -/

/-- **a bound on the mean of a number bounds the mean of its small powers**, for a plan that is
drawn.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`, `h`: `M.Ok`; `GoalFree.IsLaw p`; `GoalFree.meanOf M p x < m`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law
* `x`: the number for each plan and outcome (implicit)
* `m`: the bound (implicit), with `h`: the mean is below it

The result is a positive `θ₀` such that the inequality holds for all positive `θ ≤ θ₀`. -/
theorem exists_meanOf_moment {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (hp : IsLaw p)
    {x : M.Opt → Ω → ℝ} {m : ℝ} (h : meanOf M p x < m) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ →
      meanOf M p (fun i y => (2 : ℝ) ^ (θ * x i y)) ≤ 2 ^ (θ * m) := by
  have hw : IsLaw fun z : M.Opt × Ω => p z.1 * M.law z.1 z.2 :=
    ⟨fun z => mul_nonneg (hp.1 _) ((hM _).1 _), by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, (hM _).2, mul_one, hp.2]⟩
  have e : ∀ x : M.Opt → Ω → ℝ,
      ∑ z : M.Opt × Ω, p z.1 * M.law z.1 z.2 * x z.1 z.2 = meanOf M p x := fun x => by
    rw [Fintype.sum_prod_type, meanOf]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
  obtain ⟨θ₀, h0, h1⟩ := exists_moment hw (x := fun z => x z.1 z.2) (m := m) ((e x).trans_lt h)
  exact ⟨θ₀, h0, fun θ t0 t1 => (e _).symm.le.trans (h1 θ t0 t1)⟩

/-- **the same for the ratio of the chance under the plan to a number of the outcome.**

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`, `hq`, `hτ`: `M.Ok`; `GoalFree.IsLaw p`; `∀ (i : M.Opt) (y : Ω), p i ≠ 0 → 0 < M.law i
  y → 0 < q y`; `0 < τ`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law
* `q`: the number of each outcome (implicit), with `hq`: positive where the drawn plan can lead
* `τ`: how much less (implicit), with `hτ`: positive

The result is a positive `θ₀` such that the inequality holds for all positive `θ ≤ θ₀`. -/
theorem exists_ratio_moment {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (hp : IsLaw p) {q : Ω → ℝ}
    (hq : ∀ i y, p i ≠ 0 → 0 < M.law i y → 0 < q y) {τ : ℝ} (hτ : 0 < τ) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ →
      meanOf M p (fun i y => (M.law i y / q y) ^ (-θ))
        ≤ 2 ^ (θ * (τ - ∑ i, p i * relEnt (M.law i) q)) := by
  have mean : meanOf M p (fun i y => -Real.logb 2 (M.law i y / q y))
      = -∑ i, p i * relEnt (M.law i) q := by
    simp only [meanOf, relEnt, mul_neg, Finset.sum_neg_distrib]
  obtain ⟨θ₀, h0, h1⟩ := exists_meanOf_moment hM hp
    (x := fun i y => -Real.logb 2 (M.law i y / q y)) (m := τ - ∑ i, p i * relEnt (M.law i) q)
    (by rw [mean]; linarith)
  refine ⟨θ₀, h0, fun θ t0 t1 => le_trans (le_of_eq ?_) (h1 θ t0 t1)⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i = 0
  · rw [hi, zero_mul, zero_mul]
  refine congrArg (p i * ·) (Finset.sum_congr rfl fun y _ => ?_)
  rcases ((hM i).1 y).eq_or_lt with e | e
  · rw [← e, zero_mul, zero_mul]
  · show M.law i y * (M.law i y / q y) ^ (-θ)
      = M.law i y * 2 ^ (θ * -Real.logb 2 (M.law i y / q y))
    rw [← two_rpow_mul_logb (div_pos e (hq i y hi e)), neg_mul, mul_neg]

/-- **the three numbers of one round.**

* `hS`, `hp`, `hτ`: `S.Ok`; `GoalFree.IsLaw p`; `0 < τ`
* `S`: the situation (implicit), with `hS`: its laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law
* `τ`: how much less (implicit), with `hτ`: positive

The result is an exponent `θ > 0` with bounds for the means of the powers. -/
theorem exists_typical (hS : S.Ok) {p : S.menu.Opt → ℝ} (hp : IsLaw p) {τ : ℝ} (hτ : 0 < τ) :
    ∃ θ : ℝ, 0 < θ ∧
      meanOf S.menu p (fun i y => (S.menu.law i y / play S.menu p y) ^ (-θ))
        ≤ 2 ^ (θ * (τ - info S.menu p)) ∧
      meanOf S.menu p (fun i y => (S.menu.law i y / S.vol y) ^ (-θ))
        ≤ 2 ^ (θ * (τ - ∑ i, p i * relEnt (S.menu.law i) S.vol)) ∧
      meanOf S.menu p (fun _ y => (2 : ℝ) ^ (θ * S.delay y))
        ≤ 2 ^ (θ * (τ + ∑ i, p i * ∑ y, S.menu.law i y * S.delay y)) := by
  obtain ⟨θ₁, a1, h1⟩ := exists_ratio_moment hS.menu hp (q := play S.menu p) (fun i y hi e =>
    ((play_law hS.menu hp).1 y).lt_of_ne fun h' =>
      e.ne' (play_covers hS.menu hp.1 hi y h'.symm)) hτ
  obtain ⟨θ₂, a2, h2⟩ := exists_ratio_moment hS.menu hp (q := S.vol) (fun _ y _ _ => hS.vol y) hτ
  obtain ⟨θ₃, a3, h3⟩ := exists_meanOf_moment hS.menu hp (x := fun _ y => S.delay y)
    (m := τ + ∑ i, p i * ∑ y, S.menu.law i y * S.delay y) (lt_add_of_pos_left _ hτ)
  have t0 : 0 < min θ₁ (min θ₂ θ₃) := lt_min a1 (lt_min a2 a3)
  exact ⟨_, t0, h1 _ t0 (min_le_left _ _),
    h2 _ t0 ((min_le_right _ _).trans (min_le_left _ _)),
    h3 _ t0 ((min_le_right _ _).trans (min_le_right _ _))⟩

/-! ### Many copies -/

open Classical in
/-- **the lower bound for `n` rounds.**

* `h`, `hS`, `hp`, `T0`: `GoalFree.RegForm X b ρ`; `S.Ok`; `GoalFree.IsLaw p`; `0 ≤ T`
* `hτ`, `hθ`, `b0`, `b1`: `0 < τ`; `0 < θ`; `0 < β`; `β ≤ 1 / 2`
* `hn`, `hn'`: `3 * (2 ^ (-(θ * τ))) ^ n ≤ β / 2`; `Real.logb 2 (2 / β) ≤ (I - 2 * τ) * ↑n`
* `m1`: `(GoalFree.meanOf S.menu p fun i y ↦ (S.menu.law i y / GoalFree.play S.menu p y) ^ (-θ)) ≤ 2
  ^ (θ * (τ - I))`
* `m2`: `(GoalFree.meanOf S.menu p fun i y ↦ (S.menu.law i y / S.vol y) ^ (-θ)) ≤ 2 ^ (θ * (τ - U))`
* `m3`: `(GoalFree.meanOf S.menu p fun x y ↦ 2 ^ (θ * S.delay y)) ≤ 2 ^ (θ * (τ + T))`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `S`: the situation (implicit), with `hS`: its laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law
* `I`, `U`, `T`: three numbers (implicit), with `T0`: the last is not negative; in the application
  the information, the mean of the relative entropy to the volumes, and the mean delay
* `τ`: how much less (implicit), with `hτ`: positive
* `θ`: an exponent (implicit), with `hθ`: positive, `m1`, `m2`, `m3`: the bounds for one round
* `β`: a chance (implicit), with `b0`, `b1`: positive and at most 1/2
* `n`: how many rounds (implicit), with `hn`: enough for the chance to miss a threshold, `hn'`:
  enough for one word

The result is the inequality. -/
theorem RegForm.le_of_rounds (h : RegForm X b ρ) (hS : S.Ok) {p : S.menu.Opt → ℝ} (hp : IsLaw p)
    {I U T : ℝ} (T0 : 0 ≤ T) {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ)
    (m1 : meanOf S.menu p (fun i y => (S.menu.law i y / play S.menu p y) ^ (-θ))
      ≤ 2 ^ (θ * (τ - I)))
    (m2 : meanOf S.menu p (fun i y => (S.menu.law i y / S.vol y) ^ (-θ)) ≤ 2 ^ (θ * (τ - U)))
    (m3 : meanOf S.menu p (fun _ y => (2 : ℝ) ^ (θ * S.delay y)) ≤ 2 ^ (θ * (τ + T)))
    {β : ℝ} (b0 : 0 < β) (b1 : β ≤ 1 / 2) {n : ℕ}
    (hn : 3 * ((2 : ℝ) ^ (-(θ * τ))) ^ n ≤ β / 2)
    (hn' : Real.logb 2 (2 / β) ≤ (I - 2 * τ) * n) :
    (1 - β) * (n * (I - 2 * τ) + Real.logb 2 (β / 4) + b * (n * (U - 2 * τ))
      - ρ * (n * (T + 2 * τ))) - β * (b * (n * Real.logb 2 (∑ y, S.vol y) - Real.logb 2 β)
        + ρ * (n * ∑ y, S.delay y)) ≤ n * X S + (1 + b) := by
  have := nonempty_out hS.menu
  have v0 : 0 < ∑ y, S.vol y := Finset.sum_pos (fun y _ => hS.vol y) Finset.univ_nonempty
  have o := ok_copies hS n
  obtain ⟨L, r, hL, hs, hr, g1, g2, g3⟩ := copies_typical hS hp m1 m2 m3 n
  have p1 : (0 : ℝ) < 2 ^ (n * (I - 2 * τ)) := Real.rpow_pos_of_pos two_pos _
  have p2 : (0 : ℝ) < 2 ^ (n * (U - 2 * τ)) := Real.rpow_pos_of_pos two_pos _
  have miss := miss_le hL hr (d := (copies S n).delay) o.vol hθ p1 p2 (n * (T + 2 * τ))
  have q1 : ((2 : ℝ) ^ (n * (I - 2 * τ))) ^ θ * (2 ^ (θ * (τ - I))) ^ n
      = (2 ^ (-(θ * τ))) ^ n := by
    rw [two_rpow_pow, two_rpow_pow, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    congr 1
    ring
  have q2 : ((2 : ℝ) ^ (n * (U - 2 * τ))) ^ θ * (2 ^ (θ * (τ - U))) ^ n
      = (2 ^ (-(θ * τ))) ^ n := by
    rw [two_rpow_pow, two_rpow_pow, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    congr 1
    ring
  have q3 : (2 : ℝ) ^ (-(θ * (n * (T + 2 * τ)))) * (2 ^ (θ * (τ + T))) ^ n
      = (2 ^ (-(θ * τ))) ^ n := by
    rw [two_rpow_pow, two_rpow_pow, ← Real.rpow_add two_pos]
    congr 1
    ring
  have w1 := mul_le_mul_of_nonneg_left g1 (Real.rpow_nonneg p1.le θ)
  have w2 := mul_le_mul_of_nonneg_left g2 (Real.rpow_nonneg p2.le θ)
  have w3 := mul_le_mul_of_nonneg_left g3
    (Real.rpow_nonneg two_pos.le (-(θ * (n * (T + 2 * τ)))))
  rw [q1] at w1
  rw [q2] at w2
  rw [q3] at w3
  have enough : 2 ≤ (2 : ℝ) ^ (n * (I - 2 * τ)) * β := by
    rw [← div_le_iff₀ b0, ← Real.rpow_logb two_pos (by norm_num) (div_pos two_pos b0)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have le := h.le_of_typical o hL hr p1 p2 (by positivity : 0 ≤ n * (T + 2 * τ))
    (delay_copies_le (fun y => Finset.single_le_sum (fun y _ => hS.delay y) (Finset.mem_univ y)) n)
    b0 b1 enough (by linarith)
  have more : X ((copies S n).withMenu L) ≤ n * X S := by
    rw [← copies_power h.onList.shared hS n]
    exact h.onList.morePlans _ _ _ _ _ o.vol o.delay hL o.menu hs.within
  have vol : ∑ z, (copies S n).vol z = (∑ y, S.vol y) ^ n :=
    (Finset.sum_congr rfl fun z _ => vol_copies n z).trans (sum_copiesProd _ n)
  rw [vol, mul_div_assoc, Real.logb_mul p1.ne' (by positivity),
    Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num),
    Real.logb_div (pow_pos v0 n).ne' b0.ne', Real.logb_pow] at le
  linarith

open Filter Topology in
/-- **a lower bound of power**: if the plan is drawn at random, the information that plan and
outcome share, together with the means that belong to volumes and delays, is at most power.

* `h`, `hS`, `hp`, `h0`: `GoalFree.RegForm X b ρ`; `S.Ok`; `GoalFree.IsLaw p`; `0 < GoalFree.info
  S.menu p`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `S`: the situation (implicit), with `hS`: its laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law, `h0`: plan
  and outcome share some information

The result is the inequality. -/
theorem RegForm.le_of_info (h : RegForm X b ρ) (hS : S.Ok) {p : S.menu.Opt → ℝ} (hp : IsLaw p)
    (h0 : 0 < info S.menu p) :
    info S.menu p + ∑ i, p i * (b * relEnt (S.menu.law i) S.vol
      - ρ * ∑ y, S.menu.law i y * S.delay y) ≤ X S := by
  obtain ⟨I, hI⟩ : ∃ I, info S.menu p = I := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, ∑ i, p i * relEnt (S.menu.law i) S.vol = U := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, ∑ i, p i * ∑ y, S.menu.law i y * S.delay y = T := ⟨_, rfl⟩
  have T0 : 0 ≤ T := hT ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i)
    (Finset.sum_nonneg fun y _ => mul_nonneg ((hS.menu i).1 y) (hS.delay y))
  have parts : ∑ i, p i * (b * relEnt (S.menu.law i) S.vol
      - ρ * ∑ y, S.menu.law i y * S.delay y) = b * U - ρ * T := by
    rw [← hU, ← hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨E, hE⟩ : ∃ E, I + (b * U - ρ * T) = E := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, b * Real.logb 2 (∑ y, S.vol y) + ρ * ∑ y, S.delay y = V := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, 2 * (1 + b + ρ) = k := ⟨_, rfl⟩
  have k0 : 0 < k := by linarith [h.vol, h.rate]
  rw [hI] at h0
  rw [parts, hI, hE]
  refine le_of_forall_pos_le_add fun τ' hτ' => ?_
  have τ3 : 0 < τ' / 3 := by linarith
  obtain ⟨τ, hτ, hτI, hτk⟩ : ∃ τ, 0 < τ ∧ 0 < I - 2 * τ ∧ k * τ ≤ τ' / 3 := by
    refine ⟨min (I / 4) (τ' / 3 / k), lt_min (by linarith) (div_pos τ3 k0), ?_, ?_⟩
    · linarith [min_le_left (I / 4) (τ' / 3 / k)]
    · rw [mul_comm]
      exact (le_div_iff₀ k0).1 (min_le_right _ _)
  obtain ⟨β, b0, b1, hβ⟩ : ∃ β, 0 < β ∧ β ≤ 1 / 2 ∧ β * (|E| + |V|) ≤ τ' / 3 := by
    have a0 : 0 < |E| + |V| + 1 := by positivity
    refine ⟨min (1 / 2) (τ' / 3 / (|E| + |V| + 1)), lt_min one_half_pos (div_pos τ3 a0),
      min_le_left _ _, ?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ?_)
      ((le_div_iff₀ a0).1 (min_le_right _ _))
    exact (lt_min one_half_pos (div_pos τ3 a0)).le
  obtain ⟨θ, θ0, m1, m2, m3⟩ := exists_typical hS hp hτ
  rw [hI] at m1
  rw [hU] at m2
  rw [hT] at m3
  obtain ⟨J, hJ⟩ : ∃ J, (1 + b) - (1 - β) * Real.logb 2 (β / 4) - β * (b * Real.logb 2 β) = J :=
    ⟨_, rfl⟩
  have e1 : (2 : ℝ) ^ (-(θ * τ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_neg_of_pos (mul_pos θ0 hτ))
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg two_pos.le (-(θ * τ))) e1
  have large : ∀ (u : ℝ) {w : ℝ}, 0 < w → ∀ᶠ n : ℕ in atTop, u ≤ w * n := fun u w hw =>
    (eventually_ge_atTop ⌈u / w⌉₊).mono fun n hn => by
      rw [mul_comm]
      exact (div_le_iff₀ hw).1 (Nat.ceil_le.1 hn)
  obtain ⟨n, hn, n1, n2, n3⟩ := ((eventually_ge_atTop 1).and
    ((lim.eventually (Iic_mem_nhds (by linarith : 0 < β / 6))).and
      ((large (Real.logb 2 (2 / β)) hτI).and (large J τ3)))).exists
  have n1' : ((2 : ℝ) ^ (-(θ * τ))) ^ n ≤ β / 6 := n1
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have le := h.le_of_rounds hS hp T0 hτ θ0 m1 m2 m3 b0 b1 (n := n) (by linarith) n2
  have sum : (n : ℝ) * ((1 - β) * (E - k * τ) - β * V) - J ≤ n * X S := by
    refine le_trans (le_of_eq ?_) (sub_le_iff_le_add.2 le)
    rw [← hJ, ← hE, ← hk, ← hV]
    ring
  have low : E - τ' / 3 - τ' / 3 ≤ (1 - β) * (E - k * τ) - β * V := by
    have a1 := mul_le_mul_of_nonneg_left (le_abs_self E) b0.le
    have a2 := mul_le_mul_of_nonneg_left (le_abs_self V) b0.le
    have a3 := mul_nonneg b0.le (mul_pos k0 hτ).le
    linarith
  have low' := mul_le_mul_of_nonneg_left low n0.le
  refine le_of_mul_le_mul_left ?_ n0
  linarith

end GoalFree

end SafeAgents
