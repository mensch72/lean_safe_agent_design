import SafeAgents.Power.Axioms.LemmaMD
import SafeAgents.Power.Axioms.Weight
import Trial.Power.CompoundSplit
import Trial.Power.CompoundGoals

/-!
# Trial: the count of the weighted metric from its axioms, the core on functions

The core of the characterisation of the count `V` of the candidate metric
(`Hierarchy.metricV`), with no model: a function `t v c x`, what a waypoint of volume `v`, reached
at once with probability `c`, adds if the count after it is `x`. Range: every volume `v > 0`, every
probability `0 ≤ c ≤ 1`, every later count `x ≥ 1`.

* `TermAxioms t`: **flat** (a goal is a path: the paths through a waypoint add what the later
  waypoints add, with the products of the volumes and of the probabilities), **strictly increasing**
  in the probability, **unit** (`t 1 1 1 = 1`), **split** (a waypoint of volume `v + v′` split in
  two, with probabilities in proportion to the volumes, adds the same).
* `termAxioms_iff`: exactly the functions `v^(1−ζ) c^ζ x` with `ζ > 0` meet them.

No continuity is asked. That `t` does not decrease in the later count `x` is not asked either: it
follows (`TermAxioms.linear`). Without the split, or a premise in its place, the exponent of the
volume is free (`v^α c^ζ x` meets the other axioms for every `α`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeCount

/-! ### Two lemmas on real functions -/

/-- **A strictly increasing multiplicative function on `[0, 1]` is a power**, with no continuity.

* `B`: the function (implicit)
* `h1`: `B 1 = 1`
* `hm`: `B` is strictly increasing on `[0, 1]`
* `hmul`: `B (c c′) = B c · B c′` on `[0, 1]`

The result is an exponent `ζ > 0` with `B c = c^ζ` for `0 ≤ c ≤ 1`. -/
theorem rpow_of_mul_strict {B : ℝ → ℝ} (h1 : B 1 = 1)
    (hm : ∀ c c', 0 ≤ c → c < c' → c' ≤ 1 → B c < B c')
    (hmul : ∀ c c', 0 ≤ c → c ≤ 1 → 0 ≤ c' → c' ≤ 1 → B (c * c') = B c * B c') :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ c, 0 ≤ c → c ≤ 1 → B c = c ^ ζ := by
  have h0 : B 0 = 0 := by
    have e := hmul 0 0 le_rfl zero_le_one le_rfl zero_le_one
    have l := (hm 0 1 le_rfl zero_lt_one le_rfl).trans_eq h1
    rw [mul_zero] at e
    have h : B 0 * (1 - B 0) = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · linarith
  have hpos : ∀ c, 0 < c → c ≤ 1 → 0 < B c := fun c hc hc' =>
    h0.symm.trans_lt (hm 0 c le_rfl hc hc')
  have hex : ∀ d : ℝ, 0 ≤ d → Real.exp (-d) ≤ 1 := fun d hd =>
    Real.exp_le_one_iff.2 (by linarith)
  have hδ := lemmaD_mul (δ := fun d => B (Real.exp (-d)))
    (fun d hd => hpos _ (Real.exp_pos _) (hex d hd))
    (Or.inr fun d hd e _ hde => by
      rcases eq_or_lt_of_le hde with h | h
      · rw [h]
      · exact (hm _ _ (Real.exp_pos _).le (Real.exp_lt_exp.2 (by linarith)) (hex d hd)).le)
    (fun d hd e he => by
      show B (Real.exp (-(d + e))) = _
      rw [neg_add, Real.exp_add]
      exact hmul _ _ (Real.exp_pos _).le (hex d hd) (Real.exp_pos _).le (hex e he))
  have hp1 := hpos _ (Real.exp_pos (-1)) (hex 1 zero_le_one)
  have hlt : B (Real.exp (-1)) < 1 :=
    (hm _ 1 (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num)) le_rfl).trans_eq h1
  have hζ : 0 < -Real.log (B (Real.exp (-1))) := neg_pos.2 (Real.log_neg hp1 hlt)
  refine ⟨_, hζ, fun c hc hc' => ?_⟩
  rcases eq_or_lt_of_le hc with h | h
  · rw [← h, h0, Real.zero_rpow hζ.ne']
  · have e := hδ (-Real.log c) (neg_nonneg.2 (Real.log_nonpos hc hc'))
    simp only [neg_neg, Real.exp_log h] at e
    rw [e, Real.rpow_def_of_pos hp1, Real.rpow_def_of_pos h]
    ring_nf

/-- **An additive function on `(0, ∞)` that is not negative is linear**
(`weightAdditive_linear`, on every interval).

* `G`: the function (implicit)
* `h0`: `G` is not negative on `(0, ∞)`
* `hadd`: `G (v + v′) = G v + G v′` for `v, v′ > 0`
* `v`: a point (implicit)
* `hv`: `0 < v`

The result is `G v = G 1 * v`. -/
theorem eq_mul_of_add {G : ℝ → ℝ} (h0 : ∀ v, 0 < v → 0 ≤ G v)
    (hadd : ∀ v v', 0 < v → 0 < v' → G (v + v') = G v + G v') {v : ℝ} (hv : 0 < v) :
    G v = G 1 * v := by
  have hb : 0 < v + 1 := by positivity
  have hH : WeightAdditive fun r : ℝ => G (r * (v + 1)) := fun r r' hr hr' _ => by
    show G ((r + r') * (v + 1)) = _
    rw [add_mul]
    exact hadd _ _ (mul_pos hr hb) (mul_pos hr' hb)
  have key : ∀ u, 0 < u → u ≤ v + 1 → G u = u / (v + 1) * G (v + 1) := fun u hu hu' => by
    have e := weightAdditive_linear hH (fun r hr _ => h0 _ (mul_pos hr hb)) (u / (v + 1))
      (div_pos hu hb) ((div_le_one hb).2 hu')
    simpa only [div_mul_cancel₀ u hb.ne', one_mul] using e
  rw [key v hv (by linarith), key 1 one_pos (by linarith)]
  ring

/-! ### The axioms on a term -/

/-- **The range** of a waypoint `(v, c, x)` that is reached at once.

* `e`: the triple of volume, probability and later count

The result is a proposition, the conjunction of the fields. -/
structure InRange (e : ℝ × ℝ × ℝ) : Prop where
  /-- the volume is positive -/
  vol : 0 < e.1
  /-- the probability is not negative -/
  cap : 0 ≤ e.2.1
  /-- the probability is at most 1 -/
  cap_le : e.2.1 ≤ 1
  /-- the later count is at least 1 -/
  later : 1 ≤ e.2.2

/-- the sum of the terms of a finite list of waypoints, `∑ t(v, c, x)`.

* `t`: the term
* `m`: the waypoints `(v, c, x)`

The result is a real. -/
def termSum (t : ℝ → ℝ → ℝ → ℝ) (m : Multiset (ℝ × ℝ × ℝ)) : ℝ :=
  (m.map fun e => t e.1 e.2.1 e.2.2).sum

/-- **The axioms on what a waypoint adds** (for review): `t v c x` for a waypoint of volume `v`,
reached at once with the probability `c`, after which the count is `x`. They are the axioms (V3),
(V5) and (V6) of the count, read on one term.

* `t`: the term

The result is a proposition, the conjunction of the fields. -/
structure TermAxioms (t : ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- **flat**: a goal is a path. If the later count is that of the waypoints `m`, then the waypoint
  adds what it adds if the play ends there, and what the paths through it to the waypoints of `m`
  add, each with the product of the volumes and of the probabilities. -/
  flat : ∀ v c, 0 < v → 0 ≤ c → c ≤ 1 → ∀ m : Multiset (ℝ × ℝ × ℝ), (∀ e ∈ m, InRange e) →
    0 ≤ termSum t m →
    t v c (1 + termSum t m) = t v c 1 + termSum t (m.map fun e => (v * e.1, c * e.2.1, e.2.2))
  /-- **increasing**: a larger probability adds more -/
  strict : ∀ v c c' x, 0 < v → 0 ≤ c → c < c' → c' ≤ 1 → 1 ≤ x → t v c x < t v c' x
  /-- **unit**: a sure waypoint of volume 1 at which the play ends adds 1 -/
  unit : t 1 1 1 = 1
  /-- **split**: a waypoint split in two, with the probabilities in proportion to the volumes, adds
  the same -/
  split : ∀ v v' c x, 0 < v → 0 < v' → 0 ≤ c → c ≤ 1 → 1 ≤ x →
    t (v + v') c x = t v (c * (v / (v + v'))) x + t v' (c * (v' / (v + v'))) x

/-- the sum of the terms of two lists together.

* `t`: the term
* `m`, `n`: the lists

The result is `termSum t (m + n) = termSum t m + termSum t n`. -/
theorem termSum_add (t : ℝ → ℝ → ℝ → ℝ) (m n : Multiset (ℝ × ℝ × ℝ)) :
    termSum t (m + n) = termSum t m + termSum t n := by
  simp [termSum]

/-- the sum of `n` equal terms.

* `t`: the term
* `n`: the number
* `e`: the waypoint

The result is `termSum t (replicate n e) = n * t(e)`. -/
theorem termSum_replicate (t : ℝ → ℝ → ℝ → ℝ) (n : ℕ) (e : ℝ × ℝ × ℝ) :
    termSum t (Multiset.replicate n e) = n * t e.1 e.2.1 e.2.2 := by
  simp [termSum]

namespace TermAxioms

variable {t : ℝ → ℝ → ℝ → ℝ}

/-- **A waypoint that is never reached adds nothing**, if the play ends there.

* `t`: the term (implicit)
* `h`: the axioms
* `v`: the volume (implicit)
* `hv`: `0 < v`

The result is `t v 0 1 = 0`. The proof: `d(r) = t(r, r, 1) − t(r, 0, 1)` is additive (split) and
positive (increasing), so `d(r) = r d(1)`; hence `N` waypoints `(r, r, 1)` add together what one
sure waypoint and `N` waypoints `(r, 0, 1)` add, for `N r d(1) = 1`, and *flat* at the probability
0 compares the two lists. -/
theorem never_one (h : TermAxioms t) {v : ℝ} (hv : 0 < v) : t v 0 1 = 0 := by
  have hz : ∀ r r', 0 < r → 0 < r' → t (r + r') 0 1 = t r 0 1 + t r' 0 1 := fun r r' hr hr' => by
    have e := h.split r r' 0 1 hr hr' le_rfl zero_le_one le_rfl
    simpa only [zero_mul] using e
  have ha : ∀ r r', 0 < r → 0 < r' → r + r' ≤ 1 →
      t (r + r') (r + r') 1 = t r r 1 + t r' r' 1 := fun r r' hr hr' hs => by
    have hs0 : 0 < r + r' := add_pos hr hr'
    have e := h.split r r' (r + r') 1 hr hr' hs0.le hs le_rfl
    rwa [mul_div_cancel₀ r hs0.ne', mul_div_cancel₀ r' hs0.ne'] at e
  have hd : WeightAdditive fun r => t r r 1 - t r 0 1 := fun r r' hr hr' hs => by
    show t (r + r') (r + r') 1 - t (r + r') 0 1 = _
    rw [ha r r' hr hr' hs, hz r r' hr hr']
    ring
  have hlin := fun r hr hr1 => weightAdditive_linear hd
    (fun p hp hp1 => (sub_pos.2 (h.strict p 0 p 1 hp le_rfl hp hp1 le_rfl)).le) r hr hr1
  have hδ : 0 < t 1 1 1 - t 1 0 1 :=
    sub_pos.2 (h.strict 1 0 1 1 one_pos le_rfl one_pos le_rfl le_rfl)
  set δ := t 1 1 1 - t 1 0 1 with hδd
  -- `N` parts of size `r` with `N r δ = 1`
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / δ)
  have hN0 : (0 : ℝ) < N := (one_div_pos.2 hδ).trans_le hN
  have hNδ : 1 ≤ N * δ := by rwa [div_le_iff₀ hδ] at hN
  have hr : 0 < 1 / (N * δ) := one_div_pos.2 (mul_pos hN0 hδ)
  have hr1 : 1 / (N * δ) ≤ 1 := (div_le_one (mul_pos hN0 hδ)).2 hNδ
  have hpart := hlin _ hr hr1
  set r := 1 / (N * δ) with hrd
  have hNr : (N : ℝ) * t r r 1 = 1 + N * t r 0 1 := by
    have e : (N : ℝ) * (r * δ) = 1 := by rw [hrd]; field_simp
    have e' : (N : ℝ) * (t r r 1 - t r 0 1) = N * (r * δ) := congrArg ((N : ℝ) * ·) hpart
    linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (-(N * t r r 1))
  -- two lists with the same sum
  have e1 := h.flat v 0 hv le_rfl zero_le_one
    (Multiset.replicate N (r, r, 1) + Multiset.replicate M (1, 1, 1)) (fun e he => by
      rcases Multiset.mem_add.1 he with he | he
      · rw [Multiset.eq_of_mem_replicate he]; exact ⟨hr, hr.le, hr1, le_rfl⟩
      · rw [Multiset.eq_of_mem_replicate he]; exact ⟨one_pos, zero_le_one, le_rfl, le_rfl⟩)
    (by rw [termSum_add, termSum_replicate, termSum_replicate, h.unit]; linarith)
  have e2 := h.flat v 0 hv le_rfl zero_le_one
    (Multiset.replicate N (r, 0, 1) + Multiset.replicate (M + 1) (1, 1, 1)) (fun e he => by
      rcases Multiset.mem_add.1 he with he | he
      · rw [Multiset.eq_of_mem_replicate he]; exact ⟨hr, le_rfl, zero_le_one, le_rfl⟩
      · rw [Multiset.eq_of_mem_replicate he]; exact ⟨one_pos, zero_le_one, le_rfl, le_rfl⟩)
    (by
      rw [termSum_add, termSum_replicate, termSum_replicate, h.unit]
      push_cast
      linarith)
  simp only [termSum_add, termSum_replicate, Multiset.map_add, Multiset.map_replicate, h.unit,
    mul_one, zero_mul] at e1 e2
  have hsum : 1 + ((N : ℝ) * t r r 1 + M) = 1 + (N * t r 0 1 + ((M + 1 : ℕ) : ℝ)) := by
    push_cast
    linarith
  rw [hsum, e2] at e1
  push_cast at e1
  linarith

/-- **A share of a sure waypoint**: volume `r` and probability `r`, the play ends there.

* `t`: the term (implicit)
* `h`: the axioms
* `r`: the share (implicit)
* `hr`, `hr1`: `0 < r ≤ 1`

The result is `t r r 1 = r`. -/
theorem share (h : TermAxioms t) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : t r r 1 = r := by
  have ha : WeightAdditive fun r => t r r 1 := fun r r' hr hr' hs => by
    have hs0 : 0 < r + r' := add_pos hr hr'
    have e := h.split r r' (r + r') 1 hr hr' hs0.le hs le_rfl
    rwa [mul_div_cancel₀ r hs0.ne', mul_div_cancel₀ r' hs0.ne'] at e
  have e := weightAdditive_linear ha (fun p hp hp1 =>
    (h.never_one hp).symm.le.trans (h.strict p 0 p 1 hp le_rfl hp hp1 le_rfl).le) r hr hr1
  simpa only [h.unit, mul_one] using e

/-- **Every sum is reached**: every `X ≥ 0` is the sum of the terms of waypoints at which the play
ends.

* `t`: the term (implicit)
* `h`: the axioms
* `X`: the sum (implicit)
* `hX`: `0 ≤ X`

The result is a finite list `m` in the range, with later counts 1 and `termSum t m = X`. -/
theorem exists_termSum (h : TermAxioms t) {X : ℝ} (hX : 0 ≤ X) :
    ∃ m : Multiset (ℝ × ℝ × ℝ), (∀ e ∈ m, InRange e ∧ e.2.2 = 1) ∧ termSum t m = X := by
  have hu : ∀ e ∈ Multiset.replicate ⌊X⌋₊ ((1 : ℝ), (1 : ℝ), (1 : ℝ)),
      InRange e ∧ e.2.2 = 1 := fun e he => by
    rw [Multiset.eq_of_mem_replicate he]
    exact ⟨⟨one_pos, zero_le_one, le_rfl, le_rfl⟩, rfl⟩
  have hs : termSum t (Multiset.replicate ⌊X⌋₊ ((1 : ℝ), (1 : ℝ), (1 : ℝ))) = ⌊X⌋₊ := by
    rw [termSum_replicate, h.unit, mul_one]
  rcases eq_or_lt_of_le (Nat.floor_le hX) with e | hlt
  · exact ⟨_, hu, hs.trans e⟩
  · have hr : 0 < X - ⌊X⌋₊ := sub_pos.2 hlt
    have hr1 : X - ⌊X⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one X]
    refine ⟨(X - ⌊X⌋₊, X - ⌊X⌋₊, 1) ::ₘ Multiset.replicate ⌊X⌋₊ (1, 1, 1), fun e he => ?_, ?_⟩
    · rcases Multiset.mem_cons.1 he with he | he
      · rw [he]; exact ⟨⟨hr, hr.le, hr1, le_rfl⟩, rfl⟩
      · exact hu e he
    · rw [← Multiset.singleton_add, termSum_add, hs, ← Multiset.replicate_one, termSum_replicate]
      simp only [h.share hr hr1, Nat.cast_one, one_mul]
      ring

/-- **A waypoint that is never reached adds nothing**, whatever the count after it.

* `t`: the term (implicit)
* `h`: the axioms
* `v`, `x`: the volume and the later count (implicit)
* `hv`, `hx`: `0 < v` and `1 ≤ x`

The result is `t v 0 x = 0`. -/
theorem never (h : TermAxioms t) {v x : ℝ} (hv : 0 < v) (hx : 1 ≤ x) : t v 0 x = 0 := by
  obtain ⟨m, hm, hs⟩ := h.exists_termSum (sub_nonneg.2 hx)
  have e := h.flat v 0 hv le_rfl zero_le_one m (fun e he => (hm e he).1)
    (hs ▸ sub_nonneg.2 hx)
  rw [hs, add_sub_cancel, h.never_one hv, zero_add] at e
  rw [e, termSum, Multiset.map_map]
  refine Multiset.sum_eq_zero fun y hy => ?_
  obtain ⟨e', he', rfl⟩ := Multiset.mem_map.1 hy
  simp only [Function.comp_apply, zero_mul, (hm e' he').2]
  exact h.never_one (mul_pos hv (hm e' he').1.vol)

/-- the term is not negative.

* `t`: the term (implicit)
* `h`: the axioms
* `v`, `c`, `x`: the waypoint (implicit)
* `hv`, `hc`, `hc1`, `hx`: `0 < v`, `0 ≤ c ≤ 1`, `1 ≤ x`

The result is `0 ≤ t v c x`. -/
theorem nonneg (h : TermAxioms t) {v c x : ℝ} (hv : 0 < v) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hx : 1 ≤ x) : 0 ≤ t v c x := by
  rcases eq_or_lt_of_le hc with e | hc'
  · rw [← e, h.never hv hx]
  · exact (h.never hv hx).symm.le.trans (h.strict v 0 c x hv le_rfl hc' hc1 hx).le

/-- **The term is proportional to the count after the waypoint.** So it does not decrease in that
count: this is not one of the axioms.

* `t`: the term (implicit)
* `h`: the axioms
* `v`, `c`, `x`: the waypoint (implicit)
* `hv`, `hc`, `hc1`, `hx`: `0 < v`, `0 ≤ c ≤ 1`, `1 ≤ x`

The result is `t v c x = t v c 1 * x`. -/
theorem linear (h : TermAxioms t) {v c x : ℝ} (hv : 0 < v) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hx : 1 ≤ x) : t v c x = t v c 1 * x := by
  have hadd : ∀ X Y, 0 < X → 0 < Y → t v c (1 + (X + Y)) - t v c 1 =
      (t v c (1 + X) - t v c 1) + (t v c (1 + Y) - t v c 1) := fun X Y hX hY => by
    obtain ⟨m, hm, hs⟩ := h.exists_termSum hX.le
    obtain ⟨n, hn, hs'⟩ := h.exists_termSum hY.le
    have e1 := h.flat v c hv hc hc1 m (fun e he => (hm e he).1) (hs ▸ hX.le)
    have e2 := h.flat v c hv hc hc1 n (fun e he => (hn e he).1) (hs' ▸ hY.le)
    have e3 := h.flat v c hv hc hc1 (m + n) (fun e he => by
      rcases Multiset.mem_add.1 he with he | he
      · exact (hm e he).1
      · exact (hn e he).1) (by rw [termSum_add, hs, hs']; positivity)
    rw [termSum_add, hs, hs', Multiset.map_add, termSum_add] at e3
    rw [hs] at e1
    rw [hs'] at e2
    rw [e1, e2, e3]
    ring
  have hmul : ∀ (n : ℕ) X, 0 < X →
      t v c (1 + (n + 1) * X) - t v c 1 = (n + 1) * (t v c (1 + X) - t v c 1) := fun n X hX => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (0 : ℝ) < (n + 1) * X := by positivity
      push_cast
      rw [show ((n : ℝ) + 1 + 1) * X = (n + 1) * X + X by ring, hadd _ _ hn hX, ih]
      ring
  have h0 : ∀ X, 0 < X → 0 ≤ t v c (1 + X) - t v c 1 := fun X hX => by
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (t v c 1 / -(t v c (1 + X) - t v c 1))
    rw [div_lt_iff₀ (neg_pos.2 hneg)] at hn
    have e := hmul n X hX
    have hnX : 0 < ((n : ℝ) + 1) * X := by positivity
    have p := h.nonneg (x := 1 + (n + 1) * X) hv hc hc1 (by linarith)
    nlinarith
  have hone : t v c (1 + 1) - t v c 1 = t v c 1 := by
    have e := h.flat v c hv hc hc1 (Multiset.replicate 1 (1, 1, 1)) (fun e he => by
      rw [Multiset.eq_of_mem_replicate he]; exact ⟨one_pos, zero_le_one, le_rfl, le_rfl⟩)
      (by rw [termSum_replicate, h.unit]; norm_num)
    rw [Multiset.map_replicate, termSum_replicate, termSum_replicate, h.unit] at e
    simp only [Nat.cast_one, mul_one, one_mul] at e
    rw [e]
    ring
  rcases eq_or_lt_of_le hx with e | hlt
  · rw [← e, mul_one]
  · have e := eq_mul_of_add h0 hadd (sub_pos.2 hlt)
    rw [add_sub_cancel, hone] at e
    linarith

/-- **The term is multiplicative**: a path of two waypoints.

* `t`: the term (implicit)
* `h`: the axioms
* `v`, `c`: the first waypoint (implicit)
* `v'`, `c'`, `x`: the second waypoint and the count after it (implicit)
* `hv`, `hc`, `hc1`: `0 < v`, `0 ≤ c ≤ 1`
* `hv'`, `hc'`, `hc1'`, `hx`: `0 < v'`, `0 ≤ c' ≤ 1`, `1 ≤ x`

The result is `t (v * v') (c * c') x = t v c 1 * t v' c' x`. -/
theorem mul (h : TermAxioms t) {v c v' c' x : ℝ} (hv : 0 < v) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hv' : 0 < v') (hc' : 0 ≤ c') (hc1' : c' ≤ 1) (hx : 1 ≤ x) :
    t (v * v') (c * c') x = t v c 1 * t v' c' x := by
  have hn := h.nonneg hv' hc' hc1' hx
  have e := h.flat v c hv hc hc1 (Multiset.replicate 1 (v', c', x)) (fun e he => by
    rw [Multiset.eq_of_mem_replicate he]; exact ⟨hv', hc', hc1', hx⟩)
    (by rw [termSum_replicate]; simpa using hn)
  rw [Multiset.map_replicate, termSum_replicate, termSum_replicate] at e
  simp only [Nat.cast_one, one_mul] at e
  rw [h.linear hv hc hc1 (by linarith)] at e
  linarith

/-- **The form of the term**: the axioms leave one number free, the exponent `ζ > 0`.

* `t`: the term (implicit)
* `h`: the axioms

The result is a `ζ > 0` with `t v c x = v^(1−ζ) c^ζ x` for every volume `v > 0`, probability
`0 ≤ c ≤ 1` and later count `x ≥ 1`. -/
theorem form (h : TermAxioms t) : ∃ ζ : ℝ, 0 < ζ ∧
    ∀ v c x, 0 < v → 0 ≤ c → c ≤ 1 → 1 ≤ x → t v c x = termReal ζ v c * x := by
  obtain ⟨ζ, hζ, hB⟩ := rpow_of_mul_strict (B := fun c => t 1 c 1) h.unit
    (fun c c' hc hcc hc' => h.strict 1 c c' 1 one_pos hc hcc hc' le_rfl)
    (fun c c' hc hc1 hc' hc1' => by
      have e := h.mul one_pos hc hc1 one_pos hc' hc1' (le_refl (1 : ℝ))
      rwa [mul_one] at e)
  have hG := fun (v : ℝ) (hv : 0 < v) => eq_mul_of_add (G := fun v => t v 1 1 * v ^ ζ)
    (fun v hv => mul_nonneg (h.nonneg hv zero_le_one le_rfl le_rfl) (Real.rpow_nonneg hv.le _))
    (fun v v' hv hv' => by
      have hs : 0 < v + v' := add_pos hv hv'
      have part : ∀ u, 0 < u → u ≤ v + v' →
          t u (1 * (u / (v + v'))) 1 * (v + v') ^ ζ = t u 1 1 * u ^ ζ := fun u hu hus => by
        have hq : 0 ≤ u / (v + v') := (div_pos hu hs).le
        have hq1 : u / (v + v') ≤ 1 := (div_le_one hs).2 hus
        have e := h.mul hu zero_le_one le_rfl one_pos hq hq1 (le_refl (1 : ℝ))
        rw [mul_one] at e
        rw [e, hB _ hq hq1, Real.div_rpow hu.le hs.le, mul_assoc,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs ζ).ne']
      show t (v + v') 1 1 * (v + v') ^ ζ = _
      rw [h.split v v' 1 1 hv hv' zero_le_one le_rfl le_rfl, add_mul,
        part v hv (by linarith), part v' hv' (by linarith)]) hv
  refine ⟨ζ, hζ, fun v c x hv hc hc1 hx => ?_⟩
  have hA : t v 1 1 = v ^ (1 - ζ) := by
    have e := hG v hv
    simp only [h.unit, Real.one_rpow, mul_one, one_mul] at e
    rw [Real.rpow_sub hv, Real.rpow_one, eq_div_iff (Real.rpow_pos_of_pos hv ζ).ne', e]
  have e := h.mul hv zero_le_one le_rfl one_pos hc hc1 (le_refl (1 : ℝ))
  rw [mul_one, one_mul] at e
  rw [h.linear hv hc hc1 hx, e, hA, hB c hc hc1, termReal]

end TermAxioms

/-- **The axioms on a term characterise `v^(1−ζ) c^ζ x`**, `ζ > 0`, on the range `v > 0`,
`0 ≤ c ≤ 1`, `x ≥ 1`.

* `t`: the term

The result is the equivalence. -/
theorem termAxioms_iff (t : ℝ → ℝ → ℝ → ℝ) : TermAxioms t ↔ ∃ ζ : ℝ, 0 < ζ ∧
    ∀ v c x, 0 < v → 0 ≤ c → c ≤ 1 → 1 ≤ x → t v c x = termReal ζ v c * x := by
  refine ⟨TermAxioms.form, fun ⟨ζ, hζ, hf⟩ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro v c hv hc hc1 m hm hS
    have hcong : termSum t (m.map fun e => (v * e.1, c * e.2.1, e.2.2)) =
        termReal ζ v c * termSum t m := by
      rw [termSum, termSum, Multiset.map_map, ← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun e he => ?_)
      have r := hm e he
      simp only [Function.comp_apply]
      rw [hf _ _ _ (mul_pos hv r.vol) (mul_nonneg hc r.cap)
        ((mul_le_of_le_one_right hc r.cap_le).trans hc1) r.later,
        hf _ _ _ r.vol r.cap r.cap_le r.later,
        (termReal_termMul ζ).2 v e.1 c e.2.1 hv.le r.vol.le hc r.cap]
      ring
    rw [hcong, hf v c _ hv hc hc1 (by linarith), hf v c 1 hv hc hc1 le_rfl]
    ring
  · intro v c c' x hv hc hcc hc' hx
    rw [hf v c x hv hc (hcc.le.trans hc') hx, hf v c' x hv (hc.trans hcc.le) hc' hx]
    refine mul_lt_mul_of_pos_right ?_ (by linarith)
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hc hcc hζ) (Real.rpow_pos_of_pos hv _)
  · rw [hf 1 1 1 one_pos zero_le_one le_rfl le_rfl]
    simp [termReal]
  · intro v v' c x hv hv' hc hc1 hx
    have hs : 0 < v + v' := add_pos hv hv'
    have part : ∀ u, 0 < u → u ≤ v + v' →
        t u (c * (u / (v + v'))) x = termReal ζ (v + v') c * (u / (v + v')) * x := by
      intro u hu hus
      have hq : 0 ≤ u / (v + v') := (div_pos hu hs).le
      have hq1 : u / (v + v') ≤ 1 := (div_le_one hs).2 hus
      rw [hf u _ x hu (mul_nonneg hc hq) ((mul_le_of_le_one_right hc hq1).trans hc1) hx]
      have e := termReal_split ζ hs.le hc hq
      rw [mul_div_cancel₀ u hs.ne'] at e
      rw [e]
    rw [part v hv (by linarith), part v' hv' (by linarith), hf _ c x hs hc hc1 hx]
    field_simp

end WholeCount

end SafeAgents
