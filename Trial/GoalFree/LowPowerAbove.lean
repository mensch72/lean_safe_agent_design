import Trial.GoalFree.LowPowerCore
import Trial.GoalFree.LowPower
import SafeAgents.GoalFree.RegCopies
import SafeAgents.GoalFree.MeanCentre

/-!
# A mean of negative order after a seen lot: power is at most that of `lowPower`

`α` stands for `(1 − b ρ)/(1 + ρ)`, and `ω_y` for the number of options of `y` as a sure outcome.

* `SureForm.rpow_le_loss`: the bound of `SureForm.core_loss` without the lost factors,
  `z^(1 + ρ) ≤ 2^(−ρ X)`. For the situation `n` times in a row the numbers of doublings and of draws
  grow in proportion to `n`, so the factors grow like a power of `n` only and do not matter in the
  end.
* `exists_least`: at a way `p` to draw the plan with the least sum
  `∑_y ω_y^(−ρ) (∑_i p_i W_i(y)^α)^(1 + ρ)` no plan can lower it further. This first-order condition
  yields a function `R` for `SureForm.rpow_le_loss`.
* `SureForm.exists_sum_le_loss`: hence for some `p` this sum is at most the loss `2^(−ρ X)`.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {X : Situation → ℝ} {b s ρ : ℝ}

/-- the bound of the sums for several times in a row is the power of the bound.

* `hS`, `hQ`, `z0`: `S.Ok`; `∀ (y : S.Out), 0 < Q y`; `0 ≤ z`
* `S`: the situation (implicit), with `hS`: its laws
* `Q`: a number for each outcome (implicit), with `hQ`: positive
* `a`, `b`: the two exponents (implicit)
* `z`: the bound (implicit), with `z0`: not negative
* `hz`: `∀ (i : S.menu.Opt), z ≤ ∑ y, S.menu.law i y ^ a * Q y ^ b`
* `n`: the number of times
* `i`: the plan for them

The result is the bound for this plan. -/
theorem pow_le_sum_copies {S : Situation} (hS : S.Ok) {Q : S.Out → ℝ} (hQ : ∀ y, 0 < Q y)
    {a b z : ℝ} (z0 : 0 ≤ z) (hz : ∀ i, z ≤ ∑ y, S.menu.law i y ^ a * Q y ^ b) (n : ℕ) :
    ∀ i, z ^ n ≤ ∑ ω, (copies S n).menu.law i ω ^ a * copiesProd S Q n ω ^ b := by
  induction n with
  | zero =>
    intro i
    show z ^ 0 ≤ ∑ _ : Unit, (1 : ℝ) ^ a * (1 : ℝ) ^ b
    simp
  | succ n ih =>
    intro (i : (copies S n).menu.Opt × ((copies S n).Out → S.menu.Opt))
    have w0 : ∀ y, 0 ≤ (copies S n).menu.law i.1 y := ((ok_copies hS n).menu i.1).1
    have Q0 := copiesProd_pos hQ n
    show z ^ (n + 1) ≤ ∑ ω : (copies S n).Out × S.Out, ((copies S n).menu.law i.1 ω.1
      * S.menu.law (i.2 ω.1) ω.2) ^ a * (copiesProd S Q n ω.1 * Q ω.2) ^ b
    rw [Fintype.sum_prod_type]
    calc z ^ (n + 1) = z ^ n * z := pow_succ z n
      _ ≤ (∑ y, (copies S n).menu.law i.1 y ^ a * copiesProd S Q n y ^ b) * z :=
          mul_le_mul_of_nonneg_right (ih i.1) z0
      _ = ∑ y, (copies S n).menu.law i.1 y ^ a * copiesProd S Q n y ^ b * z := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun y _ => by
          have p0 : 0 ≤ (copies S n).menu.law i.1 y ^ a * copiesProd S Q n y ^ b :=
            mul_nonneg (Real.rpow_nonneg (w0 y) _) (Real.rpow_nonneg (Q0 y).le _)
          refine (mul_le_mul_of_nonneg_left (hz (i.2 y)) p0).trans (le_of_eq ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Real.mul_rpow (w0 y) ((hS.menu _).1 _), Real.mul_rpow (Q0 y).le (hQ y').le]
          ring

/-- the sum of the weights of the sizes is at most their number times the greatest one.

* `h0`: `0 < ρ`
* `ρ`: the number that fixes the order (implicit), with `h0`: positive
* `E`: the number that bounds the sizes

The result is the inequality. -/
theorem sum_sizes_le (h0 : 0 < ρ) (E : ℕ) :
    ∑ j : Fin (2 * E + 1), ((2 : ℝ) ^ (j : ℕ)) ^ ρ ≤ (2 * E + 1) * ((2 : ℝ) ^ (2 * E)) ^ ρ := by
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (2 * E + 1)))
    (fun j => ((2 : ℝ) ^ (j : ℕ)) ^ ρ) (((2 : ℝ) ^ (2 * E)) ^ ρ) fun j _ =>
      Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ one_le_two (by omega)) h0.le
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  exact h

/-- a function that is smallest at the left end of an interval has a derivative there that is not
negative.

* `hd`: `HasDerivAt G d 0`
* `G`: the function (implicit)
* `d`: its derivative at 0 (implicit), with `hd`: this property
* `h`: `∀ (t : ℝ), 0 < t → t ≤ 1 → G 0 ≤ G t`

The result is the inequality. -/
theorem deriv_nonneg_of_least {G : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt G d 0)
    (h : ∀ t, 0 < t → t ≤ 1 → G 0 ≤ G t) : 0 ≤ d := by
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_pos.2 ht.1).le (sub_nonneg.2 (h t ht.1 ht.2))

/-- a bound for the chances that are not 0 passes to the situation `n` times in a row.

* `c0`: `0 ≤ c`
* `hA`: `∀ i y, S.menu.law i y ≠ 0 → c ≤ A * S.menu.law i y`
* `S`: the situation (implicit)
* `A`, `c`: the factor and the bound (implicit), with `c0`: not negative, `hA`: the bound
* `n`: the number of times
* `i`, `ω`: a plan and an outcome of the situation `n` times in a row

The result: if the chance of the outcome is not 0, the bound holds with the `n`-th powers. -/
theorem pow_le_law_copies {S : Situation} {A c : ℝ} (c0 : 0 ≤ c)
    (hA : ∀ i y, S.menu.law i y ≠ 0 → c ≤ A * S.menu.law i y) (n : ℕ) :
    ∀ i ω, (copies S n).menu.law i ω ≠ 0 → c ^ n ≤ A ^ n * (copies S n).menu.law i ω := by
  induction n with
  | zero =>
    intro i ω _
    show c ^ 0 ≤ A ^ 0 * 1
    simp
  | succ n ih =>
    intro (i : (copies S n).menu.Opt × ((copies S n).Out → S.menu.Opt))
      (ω : (copies S n).Out × S.Out) hω
    change (copies S n).menu.law i.1 ω.1 * S.menu.law (i.2 ω.1) ω.2 ≠ 0 at hω
    have h1 := ih i.1 ω.1 (left_ne_zero_of_mul hω)
    have h2 := hA (i.2 ω.1) ω.2 (right_ne_zero_of_mul hω)
    show c ^ (n + 1) ≤ A ^ (n + 1) * ((copies S n).menu.law i.1 ω.1 * S.menu.law (i.2 ω.1) ω.2)
    calc c ^ (n + 1) = c ^ n * c := pow_succ c n
      _ ≤ (A ^ n * (copies S n).menu.law i.1 ω.1) * (A * S.menu.law (i.2 ω.1) ω.2) :=
          mul_le_mul h1 h2 c0 ((pow_nonneg c0 n).trans h1)
      _ = _ := by ring

/-- the lost factor grows at most like a power of the number `N`.

* `hb`, `h0`, `M0`, `E0`, `N1`: `0 ≤ b`; `0 < ρ`; `0 ≤ M`; `0 ≤ E`; `1 ≤ N`
* `hE`, `hF`: `E + 1 ≤ N`; `↑F ≤ M * N`
* `b`, `ρ`: the exponent of the volumes and the number that fixes the order (implicit), with `hb`:
  not negative, `h0`: positive
* `M`: the number of draws for one time (implicit), with `M0`: not negative
* `E`: the number of doublings (implicit), with `E0`: not negative, `hE`: less than `N`
* `N`: the number that grows (implicit), with `N1`: at least 1
* `F`: the number of draws (implicit), with `hF`: at most `M N`

The result is the inequality. -/
theorem count_poly (hb : 0 ≤ b) (h0 : 0 < ρ) {M E N : ℝ} {F : ℕ} (M0 : 0 ≤ M) (E0 : 0 ≤ E)
    (N1 : 1 ≤ N) (hE : E + 1 ≤ N) (hF : (F : ℝ) ≤ M * N) :
    (1 + 2 ^ b * ((3 * F) ^ (1 + b) * (2 * (E + 1) ^ b * (4 * E + 1)))) ^ ρ
      ≤ (1 + 2 ^ b * ((3 * M) ^ (1 + b) * 8)) ^ ρ * N ^ ⌈(2 + 2 * b) * ρ⌉₊ := by
  have N0 : 0 < N := one_pos.trans_le N1
  have t : 0 ≤ 1 + b := by linarith
  have k0 : 0 ≤ 2 ^ b * ((3 * M) ^ (1 + b) * 8) := by positivity
  have e : N ^ (2 + 2 * b) = N ^ (1 + b) * N ^ b * N := by
    rw [← Real.rpow_add N0, ← Real.rpow_add_one N0.ne']
    congr 1
    ring
  have one : (1 : ℝ) ≤ N ^ (2 + 2 * b) := Real.one_le_rpow N1 (by linarith)
  have h1 : (3 * (F : ℝ)) ^ (1 + b) ≤ (3 * M) ^ (1 + b) * N ^ (1 + b) := by
    rw [← Real.mul_rpow (by positivity) N0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) t
  have h2 : 2 * (E + 1) ^ b * (4 * E + 1) ≤ 2 * N ^ b * (4 * N) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hE hb) two_pos.le)
      (by linarith) (by linarith) (by positivity)
  have le : 1 + 2 ^ b * ((3 * (F : ℝ)) ^ (1 + b) * (2 * (E + 1) ^ b * (4 * E + 1)))
      ≤ (1 + 2 ^ b * ((3 * M) ^ (1 + b) * 8)) * N ^ (2 + 2 * b) := by
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg two_pos.le b)
    calc _ ≤ N ^ (2 + 2 * b) + 2 ^ b * ((3 * M) ^ (1 + b) * N ^ (1 + b) * (2 * N ^ b * (4 * N))) :=
          add_le_add one h4
      _ = _ := by rw [e]; ring
  calc _ ≤ ((1 + 2 ^ b * ((3 * M) ^ (1 + b) * 8)) * N ^ (2 + 2 * b)) ^ ρ :=
        Real.rpow_le_rpow (by positivity) le h0.le
    _ = (1 + 2 ^ b * ((3 * M) ^ (1 + b) * 8)) ^ ρ * N ^ ((2 + 2 * b) * ρ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul N0.le]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le N1 (Nat.le_ceil _)

/-- **no factor is lost in the end.** If every plan of `S` has a sum of at least `z` with the
function `R` on the outcomes, then `z^(1 + ρ)` is at most the loss `2^(−ρ X S)`.

* `h`, `h0`, `hr`, `hq`, `hS`, `hR`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean
  (-ρ) X`; `b * ρ < 1`; `S.Ok`; `∀ (y : S.Out), 0 < R y`
* `R1`: `∑ y, GoalFree.sureCount b s (S.vol y) (S.delay y) * R y = 1`
* `z0`: `0 < z`
* `hz`: `∀ i, z ≤ ∑ y, S.menu.law i y ^ ((1 - b * ρ) / (1 + ρ)) * R y ^ (ρ / (1 + ρ))`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hq`: `b ρ < 1`
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `R`: the function on the outcomes (implicit), with `hR`: positive, `R1`: its sum with the numbers
  of options is 1
* `z`: the bound of the sums (implicit), with `z0`: positive, `hz`: the bound for each plan

The result is the inequality. -/
theorem SureForm.rpow_le_loss (h : SureForm X b s) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    (hq : b * ρ < 1) {S : Situation} (hS : S.Ok) {R : S.Out → ℝ} (hR : ∀ y, 0 < R y)
    (R1 : ∑ y, sureCount b s (S.vol y) (S.delay y) * R y = 1) {z : ℝ} (z0 : 0 < z)
    (hz : ∀ i, z ≤ ∑ y, S.menu.law i y ^ ((1 - b * ρ) / (1 + ρ)) * R y ^ (ρ / (1 + ρ))) :
    z ^ (1 + ρ) ≤ 2 ^ (-ρ * X S) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = z ^ (1 + ρ) := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ Real.rpow_pos_of_pos z0 _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 ^ (-ρ * X S) := ⟨_, rfl⟩
  have x0 : 0 < x := hx ▸ Real.rpow_pos_of_pos two_pos _
  rw [← hc, ← hx]
  have t : Tendsto (fun J : ℕ => (2 : ℝ) ^ J) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have t' : Tendsto (fun J : ℕ => ((2 : ℝ) ^ J) ^ ρ) atTop atTop :=
    (tendsto_rpow_atTop h0).comp t
  obtain ⟨E, E1, E2⟩ : ∃ E : ℕ, (∀ y, 1 ≤ (2 : ℝ) ^ E * R y) ∧
      ∀ i y, S.menu.law i y ≠ 0 → c ≤ ((2 : ℝ) ^ E) ^ ρ * S.menu.law i y := by
    refine ((eventually_all.2 fun y => (t.atTop_mul_const (hR y)).eventually_ge_atTop 1).and
      (eventually_all.2 fun i => eventually_all.2 fun y => ?_)).exists
    by_cases hw : S.menu.law i y = 0
    · exact Eventually.of_forall fun _ hn => (hn hw).elim
    · filter_upwards [(t'.atTop_mul_const (((hS.menu i).1 y).lt_of_ne' hw)).eventually_ge_atTop c]
        with J hJ _ using hJ
  have q0 : 0 < 1 - b * ρ := by linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (1 / 2) ^ (1 - b * ρ) := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ Real.rpow_pos_of_pos (by norm_num) _
  have d1 : d < 1 := hd ▸ Real.rpow_lt_one (by norm_num) (by norm_num) q0
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((2 : ℝ) ^ (4 * E)) ^ ρ := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨M, M1, M0⟩ : ∃ M : ℕ, d ^ M * A < c / 2 ∧ 0 < M := by
    have l : Tendsto (fun M : ℕ => d ^ M * A) atTop (𝓝 (0 * A)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one d0.le d1).mul_const A
    rw [zero_mul] at l
    exact ((l.eventually_lt_const (half_pos c0)).and (eventually_gt_atTop 0)).exists
  obtain ⟨B, hB⟩ : ∃ B, B = max x (c / 2) := ⟨_, rfl⟩
  have B0 : 0 < B := hB ▸ lt_max_of_lt_left x0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 2 ^ b * ((3 * M) ^ (1 + b) * 8) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have cB : c ≤ B := by
    refine le_of_pow_le_poly (c := 16 * K ^ ρ) (J := E + 1) (L := ⌈(2 + 2 * b) * ρ⌉₊ + 1) c0 B0
      fun n => ?_
    have hω : ∀ ω, sureCount b s ((copies S n).vol ω) ((copies S n).delay ω) * copiesProd S R n ω
        = copiesProd S (fun y => sureCount b s (S.vol y) (S.delay y) * R y) n ω := fun ω => by
      rw [sureCount_copies hS, copiesProd_mul]
    have key := h.core_loss h0 hr hq (ok_copies hS n) (copiesProd_pos hR n)
      (by rw [Finset.sum_congr rfl fun ω _ => hω ω, sum_copiesProd, R1, one_pow]) (E := n * E)
      (fun ω => by
        rw [mul_comm n E, pow_mul]
        exact one_le_copiesProd E1 n ω) (pow_pos z0 n)
      (pow_le_sum_copies hS hR z0.le hz n) (fun i ω hi => by
        have e := pow_le_law_copies c0.le E2 n i ω hi
        rwa [Real.rpow_pow_comm (by positivity), ← pow_mul, mul_comm E n, hc,
          Real.rpow_pow_comm z0.le] at e) (F := M * (n + 1)) (Nat.mul_pos M0 n.succ_pos)
    rw [two_rpow_copies h.shared hS, ← hx, ← Real.rpow_pow_comm z0.le, ← hc] at key
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((n * (E + 1) : ℕ) : ℝ) + 1 := ⟨_, rfl⟩
    have nE : (0 : ℝ) ≤ n * E := by positivity
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have eN : N = n * E + n + 1 := by rw [hN]; push_cast; ring
    have N1 : 1 ≤ N := by linarith
    have N0 : 0 < N := one_pos.trans_le N1
    rw [← hN]
    have M0' : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have poly := count_poly (F := M * (n + 1)) h.vol h0 M0' (E := ((n * E : ℕ) : ℝ))
      (Nat.cast_nonneg _) N1 (by push_cast; linarith) (by
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith) M0')
    obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 1 + 2 ^ b * ((3 * ((M * (n + 1) : ℕ) : ℝ)) ^ (1 + b)
      * (2 * (((n * E : ℕ) : ℝ) + 1) ^ b * (4 * ((n * E : ℕ) : ℝ) + 1))) := ⟨_, rfl⟩
    have H0 : 0 < H := by rw [hH]; positivity
    rw [← hH] at key poly
    rw [← hK] at poly
    have Hρ : 0 < H ^ ρ := Real.rpow_pos_of_pos H0 _
    -- the draws that fail
    have s := sum_sizes_le h0 (2 * (n * E))
    have eA : ((2 : ℝ) ^ (2 * (2 * (n * E)))) ^ ρ = A ^ n := by
      rw [hA, Real.rpow_pow_comm (by positivity), ← pow_mul]
      congr 2
      ring
    rw [eA] at s
    have eF : (1 / 2 : ℝ) ^ (((M * (n + 1) : ℕ) : ℝ) * (1 - b * ρ)) = (d ^ M) ^ (n + 1) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), ← hd, Real.rpow_natCast, pow_mul]
    rw [eF] at key
    have dM : d ^ M ≤ 1 := pow_le_one₀ d0.le d1.le
    have two : (d ^ M) ^ (n + 1) * ∑ j : Fin (2 * (2 * (n * E)) + 1), ((2 : ℝ) ^ (j : ℕ)) ^ ρ
        ≤ B ^ n * (4 * N - 1) := by
      have f1 : (d ^ M) ^ (n + 1) ≤ (d ^ M) ^ n :=
        pow_le_pow_of_le_one (pow_pos d0 M).le dM n.le_succ
      have E1 : 2 * ((2 * (n * E) : ℕ) : ℝ) + 1 ≤ 4 * N - 1 := by push_cast; linarith
      calc _ ≤ (d ^ M) ^ n * ((2 * ((2 * (n * E) : ℕ) : ℝ) + 1) * A ^ n) :=
            mul_le_mul f1 s (Finset.sum_nonneg fun j _ => by positivity) (by positivity)
        _ = (d ^ M * A) ^ n * (2 * ((2 * (n * E) : ℕ) : ℝ) + 1) := by
            rw [mul_pow]
            ring
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) (M1.le.trans
              (hB ▸ le_max_right _ _)) n) E1 (by positivity) (by positivity)
    have xB : x ^ n ≤ B ^ n := pow_le_pow_left₀ x0.le (hB ▸ le_max_left _ _) n
    have sum : c ^ n * H ^ (-ρ) / 4 ≤ B ^ n * (4 * N) := by
      refine (key.trans (add_le_add xB two)).trans (le_of_eq ?_)
      ring
    calc c ^ n = c ^ n * H ^ (-ρ) / 4 * (4 * H ^ ρ) := by
          rw [Real.rpow_neg H0.le]
          field_simp
      _ ≤ B ^ n * (4 * N) * (4 * (K ^ ρ * N ^ ⌈(2 + 2 * b) * ρ⌉₊)) :=
          mul_le_mul sum (mul_le_mul_of_nonneg_left poly (by norm_num)) (by positivity)
            (by positivity)
      _ = _ := by rw [pow_succ]; ring
  rw [hB] at cB
  rcases le_max_iff.1 cB with h | h
  · exact h
  · linarith

/-- the sum of `lowPower (−ρ) (1 + b) r` with the numbers of options of the outcomes.

* `hb`: `0 ≤ b`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hb`: the first
  is not negative; `r` is `s log 2/(1 + b)`
* `ρ`: the number that fixes the order (implicit)
* `S`: the situation
* `p`: the chance with which each plan is drawn

The result is the equation. -/
theorem betweenSum_low (hb : 0 ≤ b) (S : Situation) (p : S.menu.Opt → ℝ) :
    betweenSum (-ρ) (1 + b) (s * Real.log 2 / (1 + b)) S p
      = ∑ y, sureCount b s (S.vol y) (S.delay y) ^ (-ρ)
        * (∑ i, p i * S.menu.law i y ^ ((1 - b * ρ) / (1 + ρ))) ^ (1 + ρ) := by
  unfold betweenSum
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [outWeight_eq_sureCount hb, sub_neg_eq_add, add_sub_cancel_left, mul_neg, ← sub_eq_add_neg]

/-- **the first-order condition at the least sum**: there is a way `p` to draw the plan with `∑_y
ω_y^(−ρ) B_y^(1 + ρ) ≤ ∑_y ω_y^(−ρ) B_y^ρ W_i(y)^α` for each plan `i`, where `B_y = ∑_k p_k
W_k(y)^α`.

* `h0`, `hS`: `0 < ρ`; `S.Ok`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit)
* `ρ`: the number that fixes the order (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws

The result: the law `p` on the plans, with the inequality for each plan. -/
theorem exists_least (h0 : 0 < ρ) {S : Situation} (hS : S.Ok) :
    ∃ p, IsLaw p ∧ ∀ i, ∑ y, sureCount b s (S.vol y) (S.delay y) ^ (-ρ)
        * (∑ k, p k * S.menu.law k y ^ ((1 - b * ρ) / (1 + ρ))) ^ (1 + ρ)
      ≤ ∑ y, sureCount b s (S.vol y) (S.delay y) ^ (-ρ)
        * ((∑ k, p k * S.menu.law k y ^ ((1 - b * ρ) / (1 + ρ))) ^ ρ
          * S.menu.law i y ^ ((1 - b * ρ) / (1 + ρ))) := by
  classical
  have t0 : 0 < 1 + ρ := by linarith
  obtain ⟨α, hα⟩ : ∃ α, α = (1 - b * ρ) / (1 + ρ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : S.Out → ℝ, w = fun y => sureCount b s (S.vol y) (S.delay y) ^ (-ρ) :=
    ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (S.menu.Opt → ℝ) → ℝ, Φ = fun p =>
    ∑ y, w y * (∑ k, p k * S.menu.law k y ^ α) ^ (1 + ρ) := ⟨_, rfl⟩
  have cont : Continuous Φ := by
    rw [hΦ]
    exact continuous_finsetSum _ fun y _ => continuous_const.mul
      ((continuous_finsetSum _ fun k _ => (continuous_apply k).mul continuous_const).rpow_const
        fun _ => Or.inr t0.le)
  obtain ⟨i₀⟩ := S.menu.ne
  obtain ⟨p, hp, least⟩ := (isCompact_planLaws S.menu.Opt).exists_isMinOn
    ⟨fun k => if k = i₀ then 1 else 0, fun k => ite_nonneg zero_le_one le_rfl, by simp⟩
    cont.continuousOn
  have w0 : ∀ i y, 0 ≤ S.menu.law i y ^ α := fun i y => Real.rpow_nonneg ((hS.menu i).1 y) _
  obtain ⟨B, hB⟩ : ∃ B : S.Out → ℝ, B = fun y => ∑ k, p k * S.menu.law k y ^ α := ⟨_, rfl⟩
  have B0 : ∀ y, 0 ≤ B y := fun y => by
    rw [hB]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp.1 k) (w0 k y)
  refine ⟨p, hp, fun i => ?_⟩
  show ∑ y, sureCount b s (S.vol y) (S.delay y) ^ (-ρ)
      * (∑ k, p k * S.menu.law k y ^ ((1 - b * ρ) / (1 + ρ))) ^ (1 + ρ)
    ≤ ∑ y, sureCount b s (S.vol y) (S.delay y) ^ (-ρ)
      * ((∑ k, p k * S.menu.law k y ^ ((1 - b * ρ) / (1 + ρ))) ^ ρ
        * S.menu.law i y ^ ((1 - b * ρ) / (1 + ρ)))
  rw [← hα]
  have eq : ∀ y, sureCount b s (S.vol y) (S.delay y) ^ (-ρ) = w y := fun y => by rw [hw]
  have eB : ∀ y, ∑ k, p k * S.menu.law k y ^ α = B y := fun y => by rw [hB]
  simp only [eq, eB]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t => ∑ y,
    w y * (B y + t * (S.menu.law i y ^ α - B y)) ^ (1 + ρ) := ⟨_, rfl⟩
  have hd : HasDerivAt G (∑ y, w y * ((1 * (S.menu.law i y ^ α - B y)) * (1 + ρ)
      * (B y + 0 * (S.menu.law i y ^ α - B y)) ^ (1 + ρ - 1))) 0 := by
    rw [hG]
    exact HasDerivAt.fun_sum fun y _ => ((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add
      (B y)).rpow_const (Or.inr (by linarith))).const_mul (w y)
  have small : ∀ t, 0 < t → t ≤ 1 → G 0 ≤ G t := fun t t0 t1 => by
    have hq : IsLaw fun k => (1 - t) * p k + t * if k = i then 1 else 0 := by
      refine ⟨fun k => add_nonneg (mul_nonneg (by linarith) (hp.1 k))
        (mul_nonneg t0.le (ite_nonneg zero_le_one le_rfl)), ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2]
      simp
    have h : Φ p ≤ Φ fun k => (1 - t) * p k + t * if k = i then 1 else 0 := least hq
    rw [hΦ] at h
    rw [hG]
    refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
    · simp [hB]
    · refine Finset.sum_congr rfl fun y _ => ?_
      congr 2
      have e1 : ∀ k, ((1 - t) * p k + t * if k = i then 1 else 0) * S.menu.law k y ^ α
          = (1 - t) * (p k * S.menu.law k y ^ α)
            + if k = i then t * S.menu.law i y ^ α else 0 := fun k => by
        by_cases hk : k = i
        · simp only [hk, ite_true]
          ring
        · simp only [hk, ite_false]
          ring
      simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.mul_sum]
      rw [hB]
      ring
  have h := deriv_nonneg_of_least hd small
  have e2 : ∀ y, w y * (1 * (S.menu.law i y ^ α - B y) * (1 + ρ)
      * (B y + 0 * (S.menu.law i y ^ α - B y)) ^ (1 + ρ - 1))
        = (1 + ρ) * (w y * (B y ^ ρ * S.menu.law i y ^ α) - w y * B y ^ (1 + ρ)) := fun y => by
    rw [zero_mul, add_zero, add_sub_cancel_left, Real.rpow_add_of_nonneg (B0 y) zero_le_one h0.le,
      Real.rpow_one]
    ring
  simp only [e2, ← Finset.mul_sum, Finset.sum_sub_distrib] at h
  linarith [nonneg_of_mul_nonneg_right h t0]

/-- **for some way to draw the plan the sum over the outcomes is at most the loss.**

* `h`, `h0`, `hr`, `hq`, `hS`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ)
  X`; `b * ρ < 1`; `S.Ok`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hq`: `b ρ < 1`
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws

The result: the law `p` on the plans, with the inequality between the sum of `lowPower (−ρ) (1 + b)
(s log 2/(1 + b))` and `2^(−ρ X S)`. -/
theorem SureForm.exists_sum_le_loss (h : SureForm X b s) (h0 : 0 < ρ)
    (hr : AxiomSeenLotMean (-ρ) X) (hq : b * ρ < 1) {S : Situation} (hS : S.Ok) :
    ∃ p, IsLaw p ∧ betweenSum (-ρ) (1 + b) (s * Real.log 2 / (1 + b)) S p ≤ 2 ^ (-ρ * X S) := by
  have t0 : 0 < 1 + ρ := by linarith
  have q0 : 0 < 1 - b * ρ := by linarith
  obtain ⟨p, hp, first⟩ := exists_least (b := b) (s := s) h0 hS
  refine ⟨p, hp, ?_⟩
  rw [betweenSum_low h.vol]
  obtain ⟨α, hα⟩ : ∃ α, α = (1 - b * ρ) / (1 + ρ) := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : S.Out → ℝ, ω = fun y => sureCount b s (S.vol y) (S.delay y) := ⟨_, rfl⟩
  have eω : ∀ y, sureCount b s (S.vol y) (S.delay y) = ω y := fun y => by rw [hω]
  have ω0 : ∀ y, 0 < ω y := fun y => by rw [hω]; exact sureCount_pos (hS.vol y) _
  obtain ⟨B, hB⟩ : ∃ B : S.Out → ℝ, B = fun y => ∑ k, p k * S.menu.law k y ^ α := ⟨_, rfl⟩
  have eB : ∀ y, ∑ k, p k * S.menu.law k y ^ α = B y := fun y => by rw [hB]
  have B0 : ∀ y, 0 ≤ B y := fun y => by
    rw [hB]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp.1 k)
      (Real.rpow_nonneg ((hS.menu k).1 y) _)
  simp only [← hα, eω, eB] at first ⊢
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ y, ω y ^ (-ρ) * B y ^ (1 + ρ) := ⟨_, rfl⟩
  rw [← hF] at first ⊢
  have F0 : 0 < F := by
    obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, 0 < p k := by
      by_contra hc
      push Not at hc
      have := Finset.sum_nonpos hc
      rw [hp.2] at this
      linarith
    obtain ⟨y, -, hy⟩ : ∃ y ∈ Finset.univ, 0 < S.menu.law k y := by
      by_contra hc
      push Not at hc
      have := Finset.sum_nonpos hc
      rw [(hS.menu k).2] at this
      linarith
    have By : 0 < B y := by
      rw [hB]
      exact Finset.sum_pos' (fun k _ => mul_nonneg (hp.1 k)
        (Real.rpow_nonneg ((hS.menu k).1 y) _)) ⟨k, Finset.mem_univ k,
          mul_pos hk (Real.rpow_pos_of_pos hy _)⟩
    rw [hF]
    exact Finset.sum_pos' (fun y _ => mul_nonneg (Real.rpow_nonneg (ω0 y).le _)
      (Real.rpow_nonneg (B0 y) _)) ⟨y, Finset.mem_univ y,
        mul_pos (Real.rpow_pos_of_pos (ω0 y) _) (Real.rpow_pos_of_pos By _)⟩
  obtain ⟨y₀⟩ := nonempty_out hS.menu
  have Ω0 : 0 < ∑ y, ω y := Finset.sum_pos (fun y _ => ω0 y) ⟨y₀, Finset.mem_univ _⟩
  have main : ∀ σ : ℝ, 0 < σ → σ < 1 → σ ^ ρ * F ≤ 2 ^ (-ρ * X S) := fun σ s0 s1 => by
    have r0 : ∀ y, 0 ≤ σ * ((B y / ω y) ^ (1 + ρ) / F) := fun y =>
      mul_nonneg s0.le (div_nonneg (Real.rpow_nonneg (div_nonneg (B0 y) (ω0 y).le) _) F0.le)
    have ε0 : 0 < (1 - σ) / ∑ y, ω y := div_pos (sub_pos.2 s1) Ω0
    have hR : ∀ y, 0 < σ * ((B y / ω y) ^ (1 + ρ) / F) + (1 - σ) / ∑ y, ω y := fun y =>
      add_pos_of_nonneg_of_pos (r0 y) ε0
    have R1 : ∑ y, sureCount b s (S.vol y) (S.delay y)
        * (σ * ((B y / ω y) ^ (1 + ρ) / F) + (1 - σ) / ∑ y, ω y) = 1 := by
      have e : ∀ y, sureCount b s (S.vol y) (S.delay y)
          * (σ * ((B y / ω y) ^ (1 + ρ) / F) + (1 - σ) / ∑ y, ω y)
          = σ / F * (ω y ^ (-ρ) * B y ^ (1 + ρ)) + (1 - σ) / (∑ y, ω y) * ω y := fun y => by
        rw [eω, Real.div_rpow (B0 y) (ω0 y).le, Real.rpow_neg (ω0 y).le, Real.rpow_add (ω0 y),
          Real.rpow_one]
        have := (ω0 y).ne'
        have := (Real.rpow_pos_of_pos (ω0 y) ρ).ne'
        field_simp
      rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← hF, div_mul_cancel₀ _ F0.ne', div_mul_cancel₀ _ Ω0.ne']
      ring
    have k0 : 0 < σ / F := div_pos s0 F0
    have hz : ∀ i, (σ / F) ^ (ρ / (1 + ρ)) * F ≤ ∑ y, S.menu.law i y ^ ((1 - b * ρ) / (1 + ρ))
        * (σ * ((B y / ω y) ^ (1 + ρ) / F) + (1 - σ) / ∑ y, ω y) ^ (ρ / (1 + ρ)) := fun i => by
      have e2 : ∀ y, (σ * ((B y / ω y) ^ (1 + ρ) / F)) ^ (ρ / (1 + ρ))
          = (σ / F) ^ (ρ / (1 + ρ)) * (ω y ^ (-ρ) * B y ^ ρ) := fun y => by
        have d0 : 0 ≤ B y / ω y := div_nonneg (B0 y) (ω0 y).le
        rw [show σ * ((B y / ω y) ^ (1 + ρ) / F) = σ / F * (B y / ω y) ^ (1 + ρ) by ring,
          Real.mul_rpow k0.le (Real.rpow_nonneg d0 _), ← Real.rpow_mul d0,
          mul_div_cancel₀ _ t0.ne', Real.div_rpow (B0 y) (ω0 y).le, Real.rpow_neg (ω0 y).le]
        ring
      calc (σ / F) ^ (ρ / (1 + ρ)) * F
          ≤ (σ / F) ^ (ρ / (1 + ρ)) * ∑ y, ω y ^ (-ρ) * (B y ^ ρ * S.menu.law i y ^ α) :=
            mul_le_mul_of_nonneg_left (first i) (Real.rpow_nonneg k0.le _)
        _ = ∑ y, S.menu.law i y ^ α * (σ * ((B y / ω y) ^ (1 + ρ) / F)) ^ (ρ / (1 + ρ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [e2]
            ring
        _ ≤ _ := by
            rw [← hα]
            exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (r0 y) (le_add_of_nonneg_right ε0.le) (div_pos h0 t0).le)
              (Real.rpow_nonneg ((hS.menu i).1 y) _)
    have l := h.rpow_le_loss h0 hr hq hS hR R1 (mul_pos (Real.rpow_pos_of_pos k0 _) F0) hz
    have e3 : ((σ / F) ^ (ρ / (1 + ρ)) * F) ^ (1 + ρ) = σ ^ ρ * F := by
      rw [Real.mul_rpow (Real.rpow_nonneg k0.le _) F0.le, ← Real.rpow_mul k0.le,
        div_mul_cancel₀ _ t0.ne', Real.div_rpow s0.le F0.le, Real.rpow_add F0, Real.rpow_one]
      have := (Real.rpow_pos_of_pos F0 ρ).ne'
      field_simp
    rwa [e3] at l
  have lim : Tendsto (fun σ : ℝ => σ ^ ρ * F) (𝓝[<] 1) (𝓝 (1 ^ ρ * F)) :=
    ((Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)).tendsto.mono_left
      nhdsWithin_le_nhds).mul_const F
  rw [Real.one_rpow, one_mul] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with σ hσ
  exact main σ hσ.1 hσ.2

end GoalFree

end SafeAgents
