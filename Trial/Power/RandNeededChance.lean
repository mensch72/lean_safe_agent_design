import Trial.Power.RandNeededRules

/-!
# Trial: Axioms on a move with random time: the clauses on chance around a wait are needed

The axiom (L2) on cuts is the conjunction of four clauses (`axiomCut_iff`). `RandNeeded.lean` leaves
out the clause that a wait may be cut in two. Here are the two clauses on chance before and after a
wait. Each rule meets all other clauses of the list on one move, and (L7):

| Left out | The rule, with `v = 2^(−P)` and `u = 2^(−L′)` | Theorem |
|---|---|---|
| chance before a wait | `−log₂(E[1 − e^(−D)] v + E[e^(−D)] E[u])` | `rand_chanceBefore_needed` |
| chance after a wait | `−log₂ E[(1 − a) v + a u]`, see below | `rand_chanceAfter_needed` |

The first rule takes the mean of the discount and the mean of `u` apart. The second one discounts a
later value above the present power (`L′ > P`) with `a = e^(−D)` and any other one with
`a = e^(−2 D)`.

The remaining clause, that two chance moves without a wait are one, follows from the others if waits
may have any law (`twoChances_of_rest` in `RandNeededCuts.lean`).

* `expect_eq_of_timeLaw`: the mean of a function of the time and of the later value depends on the
  joint law only.

**Status**: every theorem is proved in Lean, with the standard axioms only; no new definition.
-/

namespace SafeAgents

open MeasureTheory Set

namespace WholeLow

open RandTime

/-- **Two descriptions with the same joint law give the same mean.**

* `hK`, `hb`, `hf`, `h`: `Measurable K`; `∀ (x : ℝ), ∃ C, ∀ (t : ℝ), 0 ≤ t → |K (t, x)| ≤ C`; `∀ (m
  : RandTime × ℝ), f m = ∫ (t : ℝ), K (t, m.2) ∂m.1.law`; `WholeLow.IsMoveLaw lam`
* `h'`, `e`: `WholeLow.IsMoveLaw lam'`; `WholeLow.timeLaw lam = WholeLow.timeLaw lam'`
* `K`: a function of the time and of the later value (implicit), with `hK`: measurable, `hb`: for
  each later value it is bounded on the times from 0 on
* `f`: its mean over a random time (implicit), with `hf`
* `lam`, `lam'`: two laws of a move (implicit), with `h`, `h'`, `e`: they have the same joint law

The result is `E[f] = E′[f]`. -/
theorem expect_eq_of_timeLaw {K : ℝ × ℝ → ℝ} (hK : Measurable K)
    (hb : ∀ x, ∃ C, ∀ t, 0 ≤ t → |K (t, x)| ≤ C) {f : RandTime × ℝ → ℝ}
    (hf : ∀ m, f m = ∫ t, K (t, m.2) ∂m.1.law) {lam lam' : Meas ℝ (RandTime × ℝ)}
    (h : IsMoveLaw lam) (h' : IsMoveLaw lam') (e : timeLaw lam = timeLaw lam') :
    lam.expect f = lam'.expect f := by
  rw [show f = fun m => ∫ t, K (t, m.2) ∂m.1.law from funext hf,
    ← integral_timeLaw_kernel hK hb h.prob.1, ← integral_timeLaw_kernel hK hb h'.prob.1, e]

/-- the powerlessness 1/2 belongs to the power 1.

The result is the equation. -/
theorem lowOf_one_one : lowOf 1 1 = 1 / 2 := by
  rw [lowOf, mul_one, Real.rpow_neg_one]
  norm_num

/-- the mean of the discount and of its complement, as integrals against the law of the time.

* `hω`: `0 ≤ ω`
* `ω`: the rate (implicit), with `hω`: `0 ≤ ω`
* `v`, `u`: two numbers
* `d`: the random time

The result is `(1 − a) v + a u = ∫ ((1 − e^(−ω t)) v + e^(−ω t) u) dD(t)` with `a = E e^(−ω D)`. -/
theorem disc_mix {ω : ℝ} (hω : 0 ≤ ω) (v u : ℝ) (d : RandTime) :
    (1 - disc ω d) * v + disc ω d * u
      = ∫ t, ((1 - expFactor ω t) * v + expFactor ω t * u) ∂d.law := by
  obtain ⟨hk, hb⟩ := expFactor_kernel hω
  have i1 := integrable_kernel hk hb d
  have i2 : Integrable (fun t => 1 - expFactor ω t) d.law := (integrable_const 1).sub i1
  rw [integral_add (i2.mul_const _) (i1.mul_const _), integral_mul_const, integral_mul_const,
    integral_sub (integrable_const _) i1, integral_const, smul_eq_mul, mul_one, probReal_univ]
  rfl

/-- **The clause on chance before a wait does not follow from the others**, for random times. The
example multiplies the mean discount with the mean lack of power later.

The result is a rule that fails exactly that clause and meets (L7). -/
theorem rand_chanceBefore_needed :
    ∃ R : MoveRule RandTime, OnlyFails R .chanceBefore ∧ AxiomLawOnly R := by
  have ha := isDisc_disc one_pos
  have hle := fun d => ha.le_one_rand d
  obtain ⟨R, hR⟩ : ∃ R : MoveRule RandTime, ∀ p lam, IsMoveLaw lam → lowOf 1 (R p lam) =
      (Meas.expect lam fun m => 1 - disc 1 m.1) * lowOf 1 p +
        (Meas.expect lam fun m => disc 1 m.1) * Meas.expect lam fun m => lowOf 1 m.2 :=
    ⟨fun p lam => levelL 1 _, fun p lam h => lowOf_levelL one_ne_zero (add_pos_of_nonneg_of_pos
      (mul_nonneg (Finset.sum_nonneg fun m _ =>
        mul_nonneg (h.prob.1 m) (sub_nonneg.2 (hle m.1))) (lowOf_pos 1 p).le)
      (mul_pos (expect_pos_on h.prob fun m _ => ha.pos_rand m.1)
        (expect_pos_on h.prob fun m _ => lowOf_pos 1 m.2)))⟩
  have inj : ∀ {x y : ℝ}, lowOf 1 x = lowOf 1 y → x = y := lowOf_inj one_ne_zero
  obtain ⟨hg, -, -⟩ := lowRule_common (fun d => (ha.pos_rand d).le) hle
  -- with one wait it is the rule of the note
  have hw : ∀ p d μ, Meas.IsProb μ → lowOf 1 (R p (afterWait d μ)) =
      (1 - disc 1 d) * lowOf 1 p + disc 1 d * μ.expect (lowOf 1) := fun p d μ hμ => by
    have e1 : (Meas.expect (afterWait d μ) fun m => 1 - disc 1 m.1) = 1 - disc 1 d := by
      rw [afterWait, Meas.expect_map]
      exact expect_const_prob hμ (1 - disc 1 d)
    have e2 : (Meas.expect (afterWait d μ) fun m => disc 1 m.1) = disc 1 d := by
      rw [afterWait, Meas.expect_map]
      exact expect_const_prob hμ (disc 1 d)
    have e3 : (Meas.expect (afterWait d μ) fun m => lowOf 1 m.2) = μ.expect (lowOf 1) := by
      rw [afterWait, Meas.expect_map]
    rw [hR p _ (isMoveLaw_afterWait (RandTime.zero_le d) hμ), e1, e2, e3]
  have hone : ∀ p d μ, (0 : RandTime) ≤ d → Meas.IsProb μ →
      R p (afterWait d μ) = lowRule 1 (disc 1) p (afterWait d μ) := fun p d μ hd hμ => inj (by
    have e : -lowOf 1 (lowRule 1 (disc 1) p (afterWait d μ)) = _ :=
      hg.eq p _ (isMoveLaw_afterWait hd hμ)
    have e1 := expect_const_add hμ (disc 1 d * -1) ((1 - disc 1 d) * -lowOf 1 p) (lowOf 1)
    have e2 : (Meas.expect (afterWait d μ) fun m =>
        (1 - disc 1 m.1) * -lowOf 1 p + disc 1 m.1 * -lowOf 1 m.2) =
          Meas.expect μ fun x => (1 - disc 1 d) * -lowOf 1 p + disc 1 d * -1 * lowOf 1 x := by
      rw [afterWait, Meas.expect_map]
      exact Meas.expect_congr fun x _ => by ring
    rw [e2, e1] at e
    rw [hw p d μ hμ]
    linarith)
  refine ⟨R, onlyFails_of (fun hc => ?_) fun c hc => ?_, fun p lam lam' hl hl' e => inj ?_⟩
  · -- a coin between no wait to the value 0 and a wait of 1 to the value 1
    have hl : IsMoveLaw ((1 / 2 : ℝ) • Meas.pure ((0 : RandTime), (0 : ℝ)) +
        (1 - 1 / 2 : ℝ) • Meas.pure (sure 1, (1 : ℝ))) :=
      ⟨isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨by norm_num, by norm_num⟩,
        fun m _ => RandTime.zero_le _⟩
    have hs : ∀ d x, lowOf 1 (valueSure R 0 d x) = (1 - disc 1 d) * 1 + disc 1 d * lowOf 1 x :=
      fun d x => by
        rw [valueSure, hR 0 _ (isMoveLaw_pure (RandTime.zero_le d) x), Meas.expect_pure,
          Meas.expect_pure, Meas.expect_pure, lowOf_zero]
    have e := congrArg (lowOf 1) (hc 0 _ hl)
    have hp := hl.prob.map fun m : RandTime × ℝ => valueSure R 0 m.1 m.2
    rw [valueChance, hR 0 _ hl, hw 0 0 _ hp, Meas.expect_map, expect_coin, expect_coin,
      expect_coin, expect_coin] at e
    simp only [hs, ha.zero, lowOf_zero, lowOf_one_one] at e
    linarith [ha.lt_one (sure 1) (sure_pos one_pos)]
  · by_cases h2 : c = .shift
    · rw [h2]
      intro p c lam hlam
      refine inj ?_
      have e : (Meas.expect lam fun m : RandTime × ℝ => lowOf 1 (m.2 + c)) =
          lowOf 1 c * Meas.expect lam fun m => lowOf 1 m.2 := by
        rw [← smul_eq_mul, ← Meas.expect_smul_fun]
        exact Meas.expect_congr fun m _ => by rw [lowOf_add, smul_eq_mul, mul_comm]
      rw [hR _ _ (hlam.map_value fun m => m.2 + c), Meas.expect_map, Meas.expect_map,
        Meas.expect_map, e, lowOf_add, lowOf_add, hR p lam hlam]
      ring
    · by_cases h3 : c = .monoLater
      · rw [h3]
        intro p ν q d x y hq hxy hx hy
        refine (lowOf_lt_iff one_pos).1 ?_
        rw [hR p _ hx, hR p _ hy]
        have pos := expect_pos_on hx.prob fun (m : RandTime × ℝ) _ => ha.pos_rand m.1
        simp only [Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul] at pos ⊢
        have k := mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_left ((lowOf_lt_iff one_pos).2 hxy) hq) pos
        linarith
      · exact LowClause.holds_of_oneWait' hone hc h2 h3 ((lowAxioms_iff_clauses _).1
          (lowRule_axioms ⟨sure 1, sure_pos one_pos⟩ one_pos ha fun _ _ _ => rfl) c)
  · obtain ⟨hk, hb⟩ := expFactor_kernel (zero_le_one (α := ℝ))
    have m1 := fun v u => expect_eq_of_timeLaw
      (K := fun z => (1 - expFactor 1 z.1) * v + expFactor 1 z.1 * u) (by fun_prop)
      (fun x => ⟨|v| + |u|, fun t ht => by
        obtain ⟨b0, b1⟩ := hb t ht
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
        · rw [abs_mul, abs_of_nonneg b0]
          exact mul_le_of_le_one_left (abs_nonneg _) b1⟩)
      (fun m => disc_mix zero_le_one v u m.1) hl hl' e
    have a1 := m1 1 0
    have a2 := m1 0 1
    simp only [mul_one, mul_zero, add_zero, zero_add] at a1 a2
    have a3 := expect_eq_of_timeLaw (K := fun z => lowOf 1 z.2) (f := fun m => lowOf 1 m.2)
      (by unfold lowOf; fun_prop) (fun x => ⟨|lowOf 1 x|, fun t _ => le_rfl⟩)
      (fun m => by
        show lowOf 1 m.2 = ∫ _, lowOf 1 m.2 ∂m.1.law
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul]) hl hl' e
    rw [hR p lam hl, hR p lam' hl', a1, a2, a3]

/-- **The clause on chance after a wait does not follow from the others**, for random times. The
example discounts a later value above the present power at the rate 1, and one below it at the
rate 2.

The result is a rule that fails exactly that clause and meets (L7). -/
theorem rand_chanceAfter_needed :
    ∃ R : MoveRule RandTime, OnlyFails R .chanceAfter ∧ AxiomLawOnly R := by
  have inj : ∀ {x y : ℝ}, lowOf 1 x = lowOf 1 y → x = y := lowOf_inj one_ne_zero
  have lt : ∀ {x y : ℝ}, lowOf 1 y < lowOf 1 x ↔ x < y := lowOf_lt_iff one_pos
  -- the rate and the weight of the later value
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ → ℝ → ℝ, ∀ p x, ω p x = if p < x then 1 else 2 := ⟨_, fun _ _ => rfl⟩
  have ω0 : ∀ p x, 0 < ω p x := fun p x => by
    rw [hω]
    split_ifs
    exacts [one_pos, two_pos]
  have w0 : ∀ p d x, 0 < disc (ω p x) d := fun p d x => (disc_mem (ω0 p x).le d).1
  have w1 : ∀ p d x, disc (ω p x) d ≤ 1 := fun p d x => (disc_mem (ω0 p x).le d).2
  -- one branch: the lack of power after a random wait
  obtain ⟨W, hW⟩ : ∃ W : ℝ → RandTime → ℝ → ℝ, ∀ p d x, W p d x =
      (1 - disc (ω p x) d) * lowOf 1 p + disc (ω p x) d * lowOf 1 x := ⟨_, fun _ _ _ => rfl⟩
  have Wpos : ∀ p d x, 0 < W p d x := fun p d x => by
    rw [hW]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (w1 p d x)) (lowOf_pos 1 p).le)
      (mul_pos (w0 p d x) (lowOf_pos 1 x))
  have above : ∀ {p d x}, p < x → W p d x < lowOf 1 p ∧ lowOf 1 x ≤ W p d x := fun {p d x} h => by
    have k := sub_pos.2 (lt.2 h)
    rw [hW]
    constructor
    · linarith [mul_pos (w0 p d x) k]
    · linarith [mul_nonneg (sub_nonneg.2 (w1 p d x)) k.le]
  have below : ∀ {p d x}, x ≤ p → lowOf 1 p ≤ W p d x := fun {p d x} h => by
    have k : 0 ≤ lowOf 1 x - lowOf 1 p := sub_nonneg.2 (not_lt.1 (lt.not.2 (not_lt.2 h)))
    rw [hW]
    linarith [mul_nonneg (w0 p d x).le k]
  have Wlt : ∀ p d x y, x < y → W p d y < W p d x := fun p d x y h => by
    rcases lt_or_ge p x with h1 | h1
    · rw [hW, hW, hω, hω, ite_eq_left h1, ite_eq_left (h1.trans h)]
      linarith [mul_lt_mul_of_pos_left (lt.2 h) (disc_mem (zero_le_one (α := ℝ)) d).1]
    · rcases lt_or_ge p y with h2 | h2
      · exact (above h2).1.trans_le (below h1)
      · rw [hW, hW, hω, hω, ite_eq_right (not_lt.2 h1), ite_eq_right (not_lt.2 h2)]
        linarith [mul_lt_mul_of_pos_left (lt.2 h) (disc_mem (zero_le_two (α := ℝ)) d).1]
  obtain ⟨R, hR⟩ : ∃ R : MoveRule RandTime, ∀ p lam, IsMoveLaw lam → lowOf 1 (R p lam) =
      Meas.expect lam fun m => W p m.1 m.2 := ⟨fun p lam => levelL 1 _, fun p lam h =>
    lowOf_levelL one_ne_zero (expect_pos_on h.prob fun m _ => Wpos p m.1 m.2)⟩
  have hs : ∀ p d x, lowOf 1 (valueSure R p d x) = W p d x := fun p d x => by
    rw [valueSure, hR p _ (isMoveLaw_pure (RandTime.zero_le d) x), Meas.expect_pure]
  have hz : ∀ p x, W p 0 x = lowOf 1 x := fun p x => by
    rw [hW, (isDisc_disc (ω0 p x)).zero, sub_self, zero_mul, zero_add, one_mul]
  have hch : ∀ p μ, Meas.IsProb μ → lowOf 1 (valueChance R p μ) = μ.expect (lowOf 1) :=
    fun p μ hμ => by
      rw [valueChance, hR p _ (isMoveLaw_afterWait le_rfl hμ), afterWait, Meas.expect_map]
      exact Meas.expect_congr fun x _ => hz p x
  refine ⟨R, onlyFails_of (fun hc => ?_) fun c hc => ?_, fun p lam lam' hl hl' e => inj ?_⟩
  · -- a coin on the powerlessness 1/2 and 3/2, after a wait of 1 with the present power 0
    obtain ⟨y, hy⟩ : ∃ y, lowOf 1 y = 3 / 2 := ⟨_, lowOf_levelL one_ne_zero (by norm_num)⟩
    have hy0 : ¬ (0 : ℝ) < y := fun h => by
      have k := lt.2 h
      rw [hy, lowOf_zero] at k
      norm_num at k
    have hμ : Meas.IsProb ((1 / 2 : ℝ) • Meas.pure 1 + (1 - 1 / 2 : ℝ) • Meas.pure y : Meas ℝ ℝ) :=
      isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨by norm_num, by norm_num⟩
    have e := congrArg (lowOf 1) (hc 0 (sure 1) _ (RandTime.zero_le _) hμ)
    have v0 : valueChance R 0 _ = 0 := inj (by
      rw [hch 0 _ hμ, expect_coin, lowOf_one_one, hy, lowOf_zero]
      norm_num)
    rw [v0, hs, hR 0 _ (isMoveLaw_afterWait (RandTime.zero_le _) hμ), afterWait, Meas.expect_map,
      expect_coin, hW, hW, hW, hω, hω, hω, ite_eq_left one_pos, ite_eq_right hy0,
      ite_eq_right (lt_irrefl _), lowOf_zero, lowOf_one_one, hy] at e
    obtain ⟨q, hq⟩ : ∃ q, q = disc 1 (sure 1) := ⟨_, rfl⟩
    have q2 : disc 2 (sure 1) = q * q := by
      rw [hq, disc_sure _ zero_le_one, disc_sure _ zero_le_one, expFactor, expFactor,
        ← Real.exp_add]
      norm_num
    rw [q2, ← hq] at e
    have q0 : 0 < q := hq ▸ (disc_mem zero_le_one _).1
    have q1 : q < 1 := hq ▸ disc_lt_one one_pos (sure_pos one_pos)
    have : q * (1 - q) = 0 := by linear_combination (-4) * e
    exact (mul_pos q0 (sub_pos.2 q1)).ne' this
  · cases c with
    | chanceAfter => exact absurd rfl hc
    | noTime =>
      intro p p' μ hμ
      exact inj (by rw [hch p μ hμ, hch p' μ hμ])
    | twoChances =>
      intro p M hM hμ
      have hb : Meas.IsProb (Meas.bind M id) := hM.bind hμ
      refine inj ?_
      rw [hch p _ hb, hch p _ (hM.map _), Meas.expect_bind, Meas.expect_map]
      exact Meas.expect_congr fun μ hμ' => (hch p μ (hμ μ hμ')).symm
    | chanceBefore =>
      intro p lam hlam
      refine inj ?_
      rw [hR p _ hlam, hch p _ (hlam.prob.map _), Meas.expect_map]
      exact Meas.expect_congr fun m _ => (hs p m.1 m.2).symm
    | cutWait =>
      intro p d d' x _ _
      refine inj ?_
      -- the value after the second part of the wait lies on the same side of the present power
      have side : ω p (valueSure R p d' x) = ω p x := by
        rw [hω, hω]
        rcases lt_or_ge p x with h | h
        · rw [ite_eq_left h, ite_eq_left (lt.1 (by rw [hs]; exact (above h).1))]
        · rw [ite_eq_right (not_lt.2 h),
            ite_eq_right fun h' => absurd (lt.2 h') (not_lt.2 (by rw [hs]; exact below h))]
      rw [hs, hs, hW, hW p d, side, hs, hW, disc_add]
      ring
    | shift =>
      intro p c lam hlam
      refine inj ?_
      rw [hR _ _ (hlam.map_value fun m => m.2 + c), Meas.expect_map, lowOf_add, hR p lam hlam,
        mul_comm, ← smul_eq_mul, ← Meas.expect_smul_fun]
      refine Meas.expect_congr fun m _ => ?_
      have k : ω (p + c) (m.2 + c) = ω p m.2 := by
        rw [hω, hω]
        simp only [add_lt_add_iff_right]
      rw [hW, hW, k, lowOf_add, lowOf_add, smul_eq_mul]
      ring
    | monoLater =>
      intro p ν q d x y hq hxy hx hy
      refine lt.1 ?_
      rw [hR p _ hx, hR p _ hy]
      simp only [Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
      linarith [mul_lt_mul_of_pos_left (Wlt p d x y hxy) hq]
    | monoPower =>
      intro p p' d x hp hd
      refine lt.1 ?_
      rw [hs, hs]
      rcases lt_or_ge p x with h | h
      · rcases lt_or_ge p' x with h' | h'
        · rw [hW, hW, hω, hω, ite_eq_left h, ite_eq_left h']
          linarith [mul_lt_mul_of_pos_left (lt.2 hp) (sub_pos.2 (disc_lt_one one_pos hd))]
        · -- the present power passes the later value
          have k1 : W p' d x ≤ lowOf 1 x := by
            rw [hW]
            linarith [mul_nonneg (sub_nonneg.2 (w1 p' d x))
              (sub_nonneg.2 (not_lt.1 (lt.not.2 (not_lt.2 h'))) : 0 ≤ lowOf 1 x - lowOf 1 p')]
          refine k1.trans_lt ?_
          rw [hW, hω, ite_eq_left h]
          linarith [mul_pos (sub_pos.2 (disc_lt_one one_pos hd)) (sub_pos.2 (lt.2 h))]
      · rw [hW, hW, hω, hω, ite_eq_right (not_lt.2 h), ite_eq_right (not_lt.2 (h.trans hp.le))]
        linarith [mul_lt_mul_of_pos_left (lt.2 hp) (sub_pos.2 (disc_lt_one two_pos hd))]
    | steady =>
      intro p d _
      refine inj ?_
      rw [hs, hW]
      ring
    | noComp =>
      -- the weight of the later value 0 is at least `E e^(−2 D)`
      have k0 : 0 < disc 2 (sure 1) := (disc_mem zero_le_two _).1
      refine ⟨sure 1, sure_pos one_pos, 0, levelL 1 (disc 2 (sure 1)), fun p =>
        not_lt.1 fun h => ?_⟩
      have k := lt.2 h
      rw [hs, hW, lowOf_levelL one_ne_zero k0, lowOf_zero, mul_one] at k
      have k1 : disc 2 (sure 1) ≤ disc (ω p 0) (sure 1) := by
        rw [hω]
        split_ifs
        · rw [disc_sure _ zero_le_one, disc_sure _ zero_le_one]
          exact Real.exp_le_exp.2 (by norm_num)
        · exact le_rfl
      linarith [mul_nonneg (sub_nonneg.2 (w1 p (sure 1) 0)) (lowOf_pos 1 p).le]
  · have hm : Measurable fun z : ℝ × ℝ => ω p z.2 := by
      simp only [hω]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
        measurable_const
    have hd : Measurable fun z : ℝ × ℝ => expFactor (ω p z.2) z.1 :=
      Real.measurable_exp.comp (hm.mul measurable_fst).neg
    have hu : Measurable fun z : ℝ × ℝ => lowOf 1 z.2 := by
      unfold lowOf
      fun_prop
    rw [hR p lam hl, hR p lam' hl']
    refine expect_eq_of_timeLaw (K := fun z => (1 - expFactor (ω p z.2) z.1) * lowOf 1 p +
      expFactor (ω p z.2) z.1 * lowOf 1 z.2)
      (((measurable_const.sub hd).mul measurable_const).add (hd.mul hu))
      (fun x => ⟨|lowOf 1 p| + |lowOf 1 x|, fun t ht => ?_⟩)
      (fun m => (hW p m.1 m.2).trans (disc_mix (ω0 p m.2).le _ _ _)) hl hl' e
    obtain ⟨b0, b1⟩ := (expFactor_kernel (ω0 p x).le).2 t ht
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    · rw [abs_mul, abs_of_nonneg b0]
      exact mul_le_of_le_one_left (abs_nonneg _) b1

end WholeLow

end SafeAgents
