import SafeAgents.Power.WholeCountCore
import Trial.Power.BirthsSigned

/-!
# A critical level and how losses count over time

At one moment a critical level `c` ranks groups by the loss `x = ∑ ω (2^(−ξ I) − 2^(−ξ c))`
(`critical_iff`, `Trial/Power/BirthsCritical.lean`). It is positive if the group falls short of the
level, and negative if it is above it. Over time the losses of different moments have to be put
together, and the ranking of one moment does not say how: any increasing function of `x` may be
added up. The note's metric has `x^(η/ξ)` there, which has a sense for `x ≥ 0` only.

* *Copies* (`AxiomLossCopies`): if every human is replaced by `t > 0` humans with the same life, the
  comparison of two courses of events stays the same.
* **`level_form`**: then the function is a power on each side of the level, with one exponent `r`
  and one more number `b > 0`: `x^r` for a shortfall and `−b |x|^r` for a surplus (`signedPow`). The
  exponent over time is `η = r ξ`; the number `b` says how much a surplus counts against a
  shortfall.

The proof reads the comparisons of a sure future with a lottery between two others (`gamble`).
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

/-! ### A power on each side of zero -/

/-- **A power on each side of zero**: `x^r` for `x ≥ 0`, and `−b |x|^r` for `x < 0`.

* `r`: the exponent
* `b`: how much the negative side counts
* `x`: the number

The result is a real with the sign of `x`, if `b > 0`. -/
noncomputable def signedPow (r b x : ℝ) : ℝ := if 0 ≤ x then x ^ r else -(b * (-x) ^ r)

/-- the two sides.

* `r`, `b`: as in `signedPow`
* `x`: the number (implicit)

The result is the value for `x ≥ 0`, and for `x < 0`. -/
theorem signedPow_sides (r b : ℝ) {x : ℝ} :
    (0 ≤ x → signedPow r b x = x ^ r) ∧ (x < 0 → signedPow r b x = -(b * (-x) ^ r)) :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right (not_le.2 h)⟩

/-- it increases strictly.

* `r`, `b`, `hr`, `hb`: the exponent and the number, both positive (`r`, `b` implicit)

The result is `StrictMono`. -/
theorem signedPow_strictMono {r b : ℝ} (hr : 0 < r) (hb : 0 < b) : StrictMono (signedPow r b) := by
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · rw [(signedPow_sides r b).1 hx, (signedPow_sides r b).1 (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy hr
  · rw [(signedPow_sides r b).2 hx]
    rcases le_or_gt 0 y with hy | hy
    · rw [(signedPow_sides r b).1 hy]
      exact (neg_lt_zero.2 (mul_pos hb (Real.rpow_pos_of_pos (neg_pos.2 hx) _))).trans_le
        (Real.rpow_nonneg hy _)
    · rw [(signedPow_sides r b).2 hy]
      exact neg_lt_neg (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (neg_pos.2 hy).le (neg_lt_neg hxy) hr) hb)

/-- a positive factor comes out with the exponent.

* `r`, `b`: as in `signedPow`
* `t`, `ht`: the factor, which is positive (`t` implicit)
* `x`: the number

The result is the equation. -/
theorem signedPow_mul (r b : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    signedPow r b (t * x) = t ^ r * signedPow r b x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [(signedPow_sides r b).1 hx, (signedPow_sides r b).1 (mul_nonneg ht.le hx),
      Real.mul_rpow ht.le hx]
  · rw [(signedPow_sides r b).2 hx, (signedPow_sides r b).2 (mul_neg_of_pos_of_neg ht hx),
      show -(t * x) = t * -x by ring, Real.mul_rpow ht.le (neg_pos.2 hx).le]
    ring

/-- at zero it is zero, and with `r = b = 1` it changes nothing.

* `r`, `b`, `hr`: as in `signedPow`, with a positive exponent (`r` implicit)
* `x`: a number

The result is the two equations. -/
theorem signedPow_zero_one {r : ℝ} (hr : 0 < r) (b x : ℝ) :
    signedPow r b 0 = 0 ∧ signedPow 1 1 x = x := by
  refine ⟨by rw [(signedPow_sides r b).1 le_rfl, Real.zero_rpow hr.ne'], ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · rw [(signedPow_sides 1 1).1 hx, Real.rpow_one]
  · rw [(signedPow_sides 1 1).2 hx, Real.rpow_one, one_mul, neg_neg]

/-- **Which functions keep their mixtures under a change of scale**: if a sure number and a lottery
between two others have the same mean of `f`, they still have after all numbers are multiplied by
the same factor.

* `f`: the function (implicit)
* `D`: the numbers in question (implicit)
* `h0`, `h1`, `hs`: they contain 0 and −1, and with a number all its positive multiples
* `hm`: `f` increases strictly there
* `hmix`: the property

The result is that `f` is, up to its value at zero and a factor, a power on each side of zero. -/
theorem signed_form {f : ℝ → ℝ} {D : Set ℝ} (h0 : (0 : ℝ) ∈ D) (h1 : (-1 : ℝ) ∈ D)
    (hs : ∀ t x, 0 < t → x ∈ D → t * x ∈ D) (hm : StrictMonoOn f D)
    (hmix : ∀ t θ x y z, 0 < t → 0 ≤ θ → θ ≤ 1 → x ∈ D → y ∈ D → z ∈ D →
      θ * f x + (1 - θ) * f y = f z →
        θ * f (t * x) + (1 - θ) * f (t * y) = f (t * z)) :
    ∃ r A b, 0 < r ∧ 0 < A ∧ 0 < b ∧ ∀ x ∈ D, f x = f 0 + A * signedPow r b x := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ x, F x = f x - f 0 := ⟨_, fun _ => rfl⟩
  have F0 : F 0 = 0 := by rw [hF, sub_self]
  have Fm : ∀ {x y}, x ∈ D → y ∈ D → x < y → F x < F y := fun hx hy h => by
    rw [hF, hF]; exact sub_lt_sub_right (hm hx hy h) _
  have Fn : F (-1) < 0 := (Fm h1 h0 (by norm_num)).trans_eq F0
  have Fx : ∀ t θ x y z, 0 < t → 0 ≤ θ → θ ≤ 1 → x ∈ D → y ∈ D → z ∈ D →
      θ * F x + (1 - θ) * F y = F z → θ * F (t * x) + (1 - θ) * F (t * y) = F (t * z) := by
    intro t θ x y z ht h2 h3 hx hy hz e
    simp only [hF] at e ⊢
    linarith [hmix t θ x y z ht h2 h3 hx hy hz (by linarith)]
  -- the values at `t x` are those at `x`, times a factor that depends on `t` only
  have key : ∀ t x, 0 < t → x ∈ D → F (t * x) * F (-1) = F (-t) * F x := by
    intro t x ht hx
    have e1 : t * -1 = -t := by ring
    rcases lt_trichotomy x 0 with h | rfl | h
    · have hn : F x < 0 := (Fm hx h0 h).trans_eq F0
      rcases le_or_gt (F x) (F (-1)) with hc | hc
      · have e := Fx t (F (-1) / F x) x 0 (-1) ht (div_nonneg_of_nonpos Fn.le hn.le)
          ((div_le_one_of_neg hn).2 hc) hx h0 h1 (by rw [F0, div_mul_cancel₀ _ hn.ne]; ring)
        rw [mul_zero, F0, mul_zero, add_zero, e1, div_mul_eq_mul_div, div_eq_iff hn.ne] at e
        linarith
      · have e := Fx t (F x / F (-1)) (-1) 0 x ht (div_nonneg_of_nonpos hn.le Fn.le)
          ((div_le_one_of_neg Fn).2 hc.le) h1 h0 hx (by rw [F0, div_mul_cancel₀ _ Fn.ne]; ring)
        rw [mul_zero, F0, mul_zero, add_zero, e1, div_mul_eq_mul_div, div_eq_iff Fn.ne] at e
        linarith
    · rw [mul_zero, F0, zero_mul, mul_zero]
    · have hp : 0 < F x := F0.symm.trans_lt (Fm h0 hx h)
      have hd : 0 < F x - F (-1) := by linarith
      have e := Fx t (-F (-1) / (F x - F (-1))) x (-1) 0 ht (div_nonneg (by linarith) hd.le)
        ((div_le_one hd).2 (by linarith)) hx h1 h0 (by
          rw [F0]; field_simp; ring)
      rw [mul_zero, F0, e1] at e
      field_simp at e
      linarith
  -- the factor is a power
  obtain ⟨r, hr, hpow⟩ := WholeCount.rpow_of_mul_strict (B := fun t => F (-t) / F (-1))
    (div_self Fn.ne) (fun a a' ha haa ha' => by
      have hneg : ∀ a, 0 ≤ a → -a ∈ D := fun a ha => by
        rcases ha.eq_or_lt with rfl | h
        · rwa [neg_zero]
        · have := hs a (-1) h h1
          rwa [mul_neg_one] at this
      exact (div_lt_div_right_of_neg Fn).2
        (Fm (hneg a' (ha.trans haa.le)) (hneg a ha) (neg_lt_neg haa)))
    (fun a a' ha _ ha' _ => by
      rcases ha.eq_or_lt with rfl | h
      · rw [zero_mul, neg_zero, F0, zero_div, zero_mul]
      · have hn : -a' ∈ D := by
          rcases ha'.eq_or_lt with rfl | h'
          · rwa [neg_zero]
          · have := hs a' (-1) h' h1
            rwa [mul_neg_one] at this
        have e := key a (-a') h hn
        rw [mul_neg] at e
        rw [div_mul_div_comm, div_eq_div_iff Fn.ne (mul_ne_zero Fn.ne Fn.ne), ← e]
        ring)
  have hneg : ∀ a, 0 < a → F (-a) = F (-1) * a ^ r := by
    intro a ha
    rcases le_or_gt a 1 with h | h
    · rw [← hpow a ha.le h, mul_div_cancel₀ _ Fn.ne]
    · have hi : 0 < a⁻¹ := inv_pos.2 ha
      have e := key a (-a⁻¹) ha (by have := hs a⁻¹ (-1) hi h1; rwa [mul_neg_one] at this)
      have e2 := hpow a⁻¹ hi.le (inv_le_one_of_one_le₀ h.le)
      rw [mul_neg, mul_inv_cancel₀ ha.ne'] at e
      have e3 : F (-a⁻¹) = F (-1) * (a ^ r)⁻¹ := by
        rw [← Real.inv_rpow ha.le, ← e2, mul_div_cancel₀ _ Fn.ne]
      have hp := (Real.rpow_pos_of_pos ha r).ne'
      rw [e3] at e
      field_simp at e
      have : F (-1) * (F (-a) - F (-1) * a ^ r) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h Fn.ne
      · linarith
  by_cases hone : (1 : ℝ) ∈ D
  · have Fp : 0 < F 1 := F0.symm.trans_lt (Fm h0 hone one_pos)
    refine ⟨r, F 1, -F (-1) / F 1, hr, Fp, div_pos (by linarith) Fp, fun x hx => ?_⟩
    suffices h : F x = F 1 * signedPow r (-F (-1) / F 1) x by
      rw [hF x] at h
      linarith
    rcases lt_trichotomy x 0 with h | rfl | h
    · have e := hneg (-x) (neg_pos.2 h)
      rw [neg_neg] at e
      rw [(signedPow_sides _ _).2 h, e]
      field_simp
    · rw [(signedPow_zero_one hr _ 0).1, F0, mul_zero]
    · have e := key x 1 h hone
      rw [mul_one, hneg x h] at e
      rw [(signedPow_sides _ _).1 h.le]
      have : F (-1) * (F x - F 1 * x ^ r) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h Fn.ne
      · linarith
  · refine ⟨r, -F (-1), 1, hr, by linarith, one_pos, fun x hx => ?_⟩
    suffices h : F x = -F (-1) * signedPow r 1 x by
      rw [hF x] at h
      linarith
    rcases lt_trichotomy x 0 with h | rfl | h
    · have e := hneg (-x) (neg_pos.2 h)
      rw [neg_neg] at e
      rw [(signedPow_sides _ _).2 h, e]
      ring
    · rw [(signedPow_zero_one hr _ 0).1, F0, mul_zero]
    · refine absurd ?_ hone
      have := hs x⁻¹ x (inv_pos.2 h) hx
      rwa [inv_mul_cancel₀ h.ne'] at this

/-! ### Copies of all humans -/

/-- every player stands for `t` times as many humans.

* `α`: what is known of a player (implicit)
* `t`: the factor
* `m`: the group or population

The result is a group or population. -/
def copies {α : Type} (t : ℝ) (m : Population α) : Population α := m.map fun q => (t * q.1, q.2)

/-- **Copies change no comparison**: if every human is replaced by `t > 0` humans with the same
life, two courses of events compare as before.

The result is a proposition on the parameters over time and the loss of a group. -/
def AxiomLossCopies : LossAxiom := fun p B => ∀ (S : Type) (F F' : Flow S)
  (m : Population (Life S)) (t : ℝ) (s : S), 0 < t → Populated m →
    (lossAt F p B (copies t m) s ≤ lossAt F' p B (copies t m) s ↔
      lossAt F p B m s ≤ lossAt F' p B m s)

/-- copies multiply the loss of a group at one moment.

* `ξ`, `k`: the exponent and the amount of the level
* `t`: the factor
* `m`: the group

The result is the equation. -/
theorem loss_copies (ξ k t : ℝ) (m : Population ℝ) : loss ξ k (copies t m) = t * loss ξ k m := by
  rw [loss, copies, Multiset.map_map, loss, ← Multiset.sum_map_mul_left]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => mul_assoc _ _ _)

/-- copies of a group are a group.

* `t`, `ht`: the factor, which is positive (`t` implicit)
* `m`, `hm`: the group (`m` implicit)

The result is `IsProfile`. -/
theorem isProfile_copies {t : ℝ} (ht : 0 < t) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) :
    IsProfile (copies t m) := by
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hm.ne_zero
  exact
    { ne_zero := fun h => by
        have := Multiset.mem_map_of_mem (fun q : ℝ × ℝ => (t * q.1, q.2)) hq
        rw [show m.map (fun q : ℝ × ℝ => (t * q.1, q.2)) = 0 from h] at this
        exact Multiset.notMem_zero _ this
      weight_pos := fun q hq => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
        exact mul_pos ht (hm.weight_pos a ha)
      power_nonneg := fun q hq => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hq
        exact hm.power_nonneg a ha }

/-! ### A lottery between two futures -/

open Classical in
/-- **One step with a lottery**: from `now` to `left` with the chance `θ`, else to `before`.

* `θ`: the chance
* `h`: it lies between 0 and 1

The result is a course of events. -/
noncomputable def gamble (θ : ℝ) (h : θ ∈ Set.Icc (0 : ℝ) 1) : Flow Four where
  next _ := θ • Meas.pure (1, .left) + (1 - θ) • Meas.pure (1, .before)
  edge x := x ≠ .now
  rank x := if x = .now then 1 else 0
  prob _ _ := isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) h
  wait_nonneg _ _ m hm := by
    rcases eq_or_eq_of_mem_support hm with rfl | rfl <;> exact zero_le_one
  lower x hx m hm := by
    rw [ite_eq_left (not_not.1 hx)]
    have h1 : (if (m : ℝ × Four).2 = .now then 1 else 0) = 0 := by
      rcases eq_or_eq_of_mem_support hm with rfl | rfl <;> exact ite_eq_right nofun
    rw [h1]
    exact Nat.zero_lt_one

/-- its value at `now`.

* `θ`, `h`: as in `gamble` (`θ` implicit)
* `p`: the parameters
* `y`: what is added up

The result is the equation. -/
theorem gamble_value {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (p : LongPar) (y : Four → ℝ) :
    longLow (gamble θ h) p y .now = p.κ * (1 - expFactor p.r 1) * y .now +
      expFactor p.r 1 * p.κ * (θ * y .left + (1 - θ) * y .before) := by
  have h1 : longLow (gamble θ h) p y .left = p.κ * y .left := longLow_edge (F := gamble θ h) nofun
  have h2 : longLow (gamble θ h) p y .before = p.κ * y .before :=
    longLow_edge (F := gamble θ h) nofun
  rw [longLow_step (F := gamble θ h) (u := .now) (not_not.2 rfl)]
  show Meas.expect (θ • Meas.pure (1, Four.left) + (1 - θ) • Meas.pure (1, Four.before)) _ = _
  rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, Meas.expect_pure, h1,
    h2, smul_eq_mul, smul_eq_mul]
  ring

/-- one player who always lives, with a power for each of three futures.

* `N`: the number of humans
* `x`, `y`, `z`: the powers at `left`, at `before`, and elsewhere

The result is a population. -/
def threeWays (N x y z : ℝ) : Population (Life Four) :=
  {(N, ⟨fun | .left => x | .before => y | _ => z, fun _ => True⟩)}

/-- what such a population is, and how it looks.

* `N`, `x`, `y`, `z`: as in `threeWays` (implicit)
* `hN`, `hx`, `hy`, `hz`: the number is positive, and no power is negative

The result is that it is a population for the axioms, and which groups are seen from `now`. -/
theorem threeWays_spec {N x y z : ℝ} (hN : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Populated (threeWays N x y z) ∧
      seenGroup (threeWays N x y z) .now .left = ofKind (true, true) {(N, x)} ∧
      seenGroup (threeWays N x y z) .now .before = ofKind (true, true) {(N, y)} ∧
      seenGroup (threeWays N x y z) .now .right = ofKind (true, true) {(N, z)} := by
  have hs : ∀ u : Four, seenGroup (threeWays N x y z) .now u =
      ofKind (true, true) {(N, (fun | .left => x | .before => y | _ => z : Four → ℝ) u)} :=
    fun u => by
      rw [seenGroup, threeWays, Multiset.map_singleton, ofKind, Multiset.map_singleton,
        seen_eq (iff_of_true trivial rfl) (iff_of_true trivial rfl)]
  refine ⟨⟨⟨fun q hq => ?_, _, Multiset.mem_singleton_self _, fun _ => trivial⟩, fun q hq u => ?_⟩,
    hs _, hs _, hs _⟩
  · rw [Multiset.mem_singleton.1 hq]
    exact hN
  · rw [Multiset.mem_singleton.1 hq]
    cases u <;> assumption

/-- **What copies say of one moment**: if a sure future and a lottery between two others are equally
good for `N` humans, they are for `t N` humans.

* `p`, `B`: the parameters and the loss (implicit)
* `h`: copies change no comparison
* `t`, `N`, `θ`, `x`, `y`, `z`: the factor, the number, the chance and the three powers (implicit)
* `ht`, `hN`, `hθ`, `hx`, `hy`, `hz`: the factor and the number are positive, the chance is one, and
  no power is negative
* `e`: the lottery is as good as the sure future

The result is the same for the copies. -/
theorem AxiomLossCopies.lottery {p : LongPar} {B : SeenLoss} (h : AxiomLossCopies p B)
    {t N θ x y z : ℝ} (ht : 0 < t) (hN : 0 < N) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (e : θ * atOnce (true, true) B {(N, x)} + (1 - θ) * atOnce (true, true) B {(N, y)} =
      atOnce (true, true) B {(N, z)}) :
    θ * atOnce (true, true) B {(t * N, x)} + (1 - θ) * atOnce (true, true) B {(t * N, y)} =
      atOnce (true, true) B {(t * N, z)} := by
  have hne : (Four.now : Four) ≠ Four.right := nofun
  obtain ⟨hP, s1, s2, s3⟩ := threeWays_spec hN hx hy hz
  obtain ⟨-, c1, c2, c3⟩ := threeWays_spec (mul_pos ht hN) hx hy hz
  have hc : copies t (threeWays N x y z) = threeWays (t * N) x y z := Multiset.map_singleton _ _
  have hE := (step_pos p).2
  have v : ∀ m : Population (Life Four), lossAt (gamble θ hθ) p B m .now =
      p.κ * (1 - expFactor p.r 1) * B (seenGroup m .now .now) + expFactor p.r 1 * p.κ *
        (θ * B (seenGroup m .now .left) + (1 - θ) * B (seenGroup m .now .before)) :=
    fun m => gamble_value hθ p fun u => B (seenGroup m .now u)
  have v' : ∀ m : Population (Life Four), lossAt (oneStep hne) p B m .now =
      p.κ * (1 - expFactor p.r 1) * B (seenGroup m .now .now) +
        expFactor p.r 1 * p.κ * B (seenGroup m .now .right) :=
    fun m => oneStep_value hne p fun u => B (seenGroup m .now u)
  have e0 : lossAt (gamble θ hθ) p B (threeWays N x y z) .now =
      lossAt (oneStep hne) p B (threeWays N x y z) .now := by
    rw [v, v', s1, s2, s3]
    exact congrArg (fun a => _ + expFactor p.r 1 * p.κ * a) e
  have e1 := le_antisymm ((h _ (gamble θ hθ) (oneStep hne) _ t .now ht hP).2 e0.le)
    ((h _ (oneStep hne) (gamble θ hθ) _ t .now ht hP).2 e0.ge)
  rw [hc, v, v', c1, c2, c3, add_right_inj] at e1
  exact mul_left_cancel₀ hE.ne' e1

/-! ### The form -/

/-- a loss that a group can have, with one power for all of many enough humans.

* `ξ`, `hξ`: the exponent (implicit, positive)
* `k`, `hk`, `hk1`: the amount of the level, between 0 and 1 (`k` implicit)
* `m`, `hm`: a group (`m` implicit)

The result is that for all numbers `N` from some number on, `N` humans can have the loss of the
group, all with the same power. -/
theorem exists_equals {ξ k : ℝ} (hξ : 0 < ξ) (hk : 0 < k) (hk1 : k ≤ 1) {m : Multiset (ℝ × ℝ)}
    (hm : IsProfile m) : ∃ N₀, 0 < N₀ ∧ ∀ N, N₀ ≤ N → ∃ y, 0 ≤ y ∧
      loss ξ k {(N, y)} = loss ξ k m := by
  have hle : loss ξ k m ≤ size m * (1 - k) := by
    rw [loss, size, ← Multiset.sum_map_mul_right]
    refine Multiset.sum_map_le_sum_map _ _ fun q hq => ?_
    refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (hm.weight_pos q hq).le
    rw [← lowOf_zero ξ]
    exact (lowOf_le_iff hξ).2 (hm.power_nonneg q hq)
  have hs : 0 < size m := by
    obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hm.ne_zero
    obtain ⟨a, rfl⟩ := Multiset.exists_cons_of_mem hq
    have := size_nonneg fun q hq => hm.weight_pos q (Multiset.mem_cons_of_mem hq)
    have h1 := hm.weight_pos _ (Multiset.mem_cons_self _ _)
    have h2 := size_cons q.1 q.2 a
    rw [Prod.mk.eta] at h2
    linarith
  refine ⟨size m + |loss ξ k m| / k + 1, by positivity, fun N hN => ?_⟩
  have h0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hd : |loss ξ k m| / k < N := by linarith
  rw [div_lt_iff₀ hk] at hd
  have h1 : 0 < k + loss ξ k m / N := by
    rw [← sub_neg_eq_add, sub_pos, ← neg_div, div_lt_iff₀ h0, mul_comm]
    exact (neg_le_abs _).trans_lt hd
  have h2 : k + loss ξ k m / N ≤ 1 := by
    have h3 : loss ξ k m / N ≤ 1 - k := by
      rw [div_le_iff₀ h0, mul_comm]
      refine hle.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hk1))
      have : 0 ≤ |loss ξ k m| / k := by positivity
      linarith
    linarith
  refine ⟨levelL ξ (k + loss ξ k m / N), ?_, ?_⟩
  · by_contra hc
    have := (lowOf_lt_iff hξ).2 (not_le.1 hc)
    rw [lowOf_zero, lowOf_levelL hξ.ne' h1] at this
    linarith
  · rw [loss, Multiset.map_singleton, Multiset.sum_singleton, lowOf_levelL hξ.ne' h1]
    field_simp
    ring

/-- **How losses count over time, with a critical level.** Let a loss of groups rank them at one
moment as `∑ ω (2^(−ξ x) − 2^(−ξ c))` does. If copies of all humans change no comparison of courses
of events, then it is, up to a factor and an amount, a power of this sum on each side of zero.

* `p`: the parameters over time (implicit)
* `B`: the loss of a group (implicit)
* `ξ`, `c`, `hξ`, `hc`: the exponent and the level, positive and not negative (`ξ`, `c` implicit)
* `hB`: the ranking at one moment
* `h`: copies change no comparison

The result is an exponent `r > 0`, a factor `A > 0` and a number `b > 0` with the formula on all
groups. -/
theorem level_form {p : LongPar} {B : SeenLoss} {ξ c : ℝ} (hξ : 0 < ξ) (hc : 0 ≤ c)
    (hB : ∀ m m', IsProfile m → IsProfile m' →
      (atOnce (true, true) B m ≤ atOnce (true, true) B m' ↔
        loss ξ (lowOf ξ c) m ≤ loss ξ (lowOf ξ c) m')) (h : AxiomLossCopies p B) :
    ∃ r A b, 0 < r ∧ 0 < A ∧ 0 < b ∧ ∀ m, IsProfile m → atOnce (true, true) B m =
      atOnce (true, true) B {(1, c)} + A * signedPow r b (loss ξ (lowOf ξ c) m) := by
  classical
  have hk : 0 < lowOf ξ c := lowOf_pos _ _
  have hk1 : lowOf ξ c ≤ 1 := by
    rw [← lowOf_zero ξ]
    exact (lowOf_le_iff hξ).2 hc
  generalize hkk : lowOf ξ c = k at hB hk hk1 ⊢
  -- the loss as a function of the sum
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ m, IsProfile m → atOnce (true, true) B m = f (loss ξ k m) := by
    refine ⟨fun x => if h : ∃ m, IsProfile m ∧ loss ξ k m = x then
      atOnce (true, true) B (Classical.choose h) else 0, fun m hm => ?_⟩
    have hex : ∃ m', IsProfile m' ∧ loss ξ k m' = loss ξ k m := ⟨m, hm, rfl⟩
    have hs := Classical.choose_spec hex
    simp only [dite_eq_left hex]
    exact le_antisymm ((hB _ _ hm hs.1).2 hs.2.ge) ((hB _ _ hs.1 hm).2 hs.2.le)
  have one : ∀ {N y : ℝ}, loss ξ k {(N, y)} = N * (lowOf ξ y - k) := fun {N y} => by
    rw [loss, Multiset.map_singleton, Multiset.sum_singleton]
  have hzero : loss ξ k {(1, c)} = 0 := by rw [one, hkk, sub_self, mul_zero]
  have hlt : lowOf ξ (c + 1) < k := by
    rw [← hkk]
    exact (lowOf_lt_iff hξ).2 (lt_add_one c)
  have hform := signed_form (f := f) (D := {x | ∃ m, IsProfile m ∧ loss ξ k m = x})
    ⟨_, isProfile_one one_pos hc, hzero⟩
    ⟨{(1 / (k - lowOf ξ (c + 1)), c + 1)}, isProfile_one (one_div_pos.2 (sub_pos.2 hlt))
      (by linarith), by
        rw [one]
        have := (sub_pos.2 hlt).ne'
        field_simp
        ring⟩
    (fun t x ht hx => by
      obtain ⟨m, hm, rfl⟩ := hx
      exact ⟨_, isProfile_copies ht hm, loss_copies _ _ _ _⟩)
    (fun x hx y hy hxy => by
      obtain ⟨m, hm, rfl⟩ := hx
      obtain ⟨m', hm', rfl⟩ := hy
      rw [← hf m hm, ← hf m' hm']
      exact not_le.1 fun hle => absurd ((hB _ _ hm' hm).1 hle) (not_le.2 hxy))
    (fun t θ x y z ht hθ hθ1 hx hy hz e => by
      obtain ⟨m, hm, rfl⟩ := hx
      obtain ⟨m', hm', rfl⟩ := hy
      obtain ⟨m'', hm'', rfl⟩ := hz
      obtain ⟨n1, p1, h1⟩ := exists_equals hξ hk hk1 hm
      obtain ⟨n2, p2, h2⟩ := exists_equals hξ hk hk1 hm'
      obtain ⟨n3, p3, h3⟩ := exists_equals hξ hk hk1 hm''
      have hN : 0 < n1 + n2 + n3 := by positivity
      obtain ⟨y1, q1, e1⟩ := h1 (n1 + n2 + n3) (by linarith)
      obtain ⟨y2, q2, e2⟩ := h2 (n1 + n2 + n3) (by linarith)
      obtain ⟨y3, q3, e3⟩ := h3 (n1 + n2 + n3) (by linarith)
      have hv : ∀ {y : ℝ} (s : ℝ), 0 ≤ y → 0 < s →
          atOnce (true, true) B {(s * (n1 + n2 + n3), y)} =
            f (s * loss ξ k {(n1 + n2 + n3, y)}) := fun {y} s hy hs => by
        rw [hf _ (isProfile_one (mul_pos hs hN) hy), one, one, mul_assoc]
      have hv1 : ∀ {y : ℝ}, 0 ≤ y → atOnce (true, true) B {(n1 + n2 + n3, y)} =
          f (loss ξ k {(n1 + n2 + n3, y)}) := fun {y} hy => hf _ (isProfile_one hN hy)
      have key := h.lottery ht hN ⟨hθ, hθ1⟩ q1 q2 q3 (by
        rw [hv1 q1, hv1 q2, hv1 q3, e1, e2, e3, e])
      rwa [hv t q1 ht, hv t q2 ht, hv t q3 ht, e1, e2, e3] at key)
  obtain ⟨r, A, b, hr, hA, hb, he⟩ := hform
  refine ⟨r, A, b, hr, hA, hb, fun m hm => ?_⟩
  rw [hf m hm, he _ ⟨m, hm, rfl⟩, hf _ (isProfile_one one_pos hc), hzero]

end Births

end SafeAgents
