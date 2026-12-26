import Trial.Power.WholeLowWorst

/-!
# Trial: Two more clauses on long-term power that do not follow: rules that weigh the worst branch

Two more of the ten clauses of `WholeLowGen.lean` do not follow from the others. The rules here
take, in place of the expected powerlessness of the note, the share `θ` of the expectation and the
share `1 − θ` of the largest powerlessness over the branches (`worstRule`).

| Clause | A rule that meets only the others |
|---|---|
| two chance moves without a wait are one | `θ = 1/2` (`onlyFails_twoChances`) |
| (L4) in each later value | `θ = 0`: only the worst branch counts (`onlyFails_monoLater`) |

For every share `0 ≤ θ ≤ 1` the other eight clauses hold (`worstRule_common`).

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

/-- **The rule with a share of the worst branch**: `−log₂` of `θ E z + (1 − θ) max z` for the
powerlessness `z = (1 − e^(−d)) 2^(−p) + e^(−d) 2^(−x)` of a branch.

* `θ`: the share of the expectation
* `p`: the present power
* `lam`: the law of the wait and the later value

The result is a value of long-term power. -/
noncomputable def worstRule (θ : ℝ) : MoveRule ℝ := fun p lam =>
  levelL 1 (meanTop θ lam fun m => (1 - expDisc m.1) * lowOf 1 p + expDisc m.1 * lowOf 1 m.2)

/-- the powerlessness of the rule with a share of the worst branch.

* `θ`: the share of the expectation (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `p`: the present power
* `lam`: the law (implicit)
* `hlam`: it is the law of a move

The result is `2^(−R) = meanTop θ` of the powerlessness of the branches. -/
theorem lowOf_worstRule {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (p : ℝ) {lam : Meas ℝ (ℝ × ℝ)}
    (hlam : IsMoveLaw lam) : lowOf 1 (worstRule θ p lam) = meanTop θ lam fun m =>
      (1 - expDisc m.1) * lowOf 1 p + expDisc m.1 * lowOf 1 m.2 := by
  refine lowOf_levelL one_ne_zero (meanTop_pos h0 h1 hlam.prob fun m hm => ?_)
  have hd := hlam.wait_nonneg m hm
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.2 (isDisc_expDisc.le_one hd)) (lowOf_pos 1 p).le)
    (mul_pos (isDisc_expDisc.pos' hd) (lowOf_pos 1 m.2))

/-- the powerlessness of a sure move: that of the note.

* `θ`: the share of the expectation (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `p`: the present power
* `d`: the wait (implicit)
* `hd`: it is not negative
* `x`: the later value

The result is that equation. -/
theorem lowOf_worst_sure {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (p : ℝ) {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    lowOf 1 (valueSure (worstRule θ) p d x) =
      (1 - expDisc d) * lowOf 1 p + expDisc d * lowOf 1 x := by
  rw [valueSure, lowOf_worstRule h0 h1 p (isMoveLaw_pure hd x), meanTop_pure]

/-- the powerlessness of a chance move without a wait.

* `θ`: the share of the expectation (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `p`: the present power
* `μ`: the law of the later value (implicit)
* `hμ`: it is a probability

The result is that it is `meanTop θ` of the later powerlessness. -/
theorem lowOf_worst_chance {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (p : ℝ) {μ : Meas ℝ ℝ}
    (hμ : μ.IsProb) : lowOf 1 (valueChance (worstRule θ) p μ) = meanTop θ μ (lowOf 1) := by
  rw [valueChance, lowOf_worstRule h0 h1 p (isMoveLaw_afterWait le_rfl hμ), afterWait,
    meanTop_map θ _ hμ]
  exact meanTop_congr θ fun x _ => by
    simp only [isDisc_expDisc.zero, sub_self, zero_mul, zero_add, one_mul]

/-- **Eight clauses hold for every share**: all but the one on two chance moves and (L4) in the
later values.

* `θ`: the share of the expectation (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `c`: the clause
* `hc`, `hc'`: it is neither of the two

The result is that the rule meets the clause. -/
theorem worstRule_common {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (c : LowClause)
    (hc : c ≠ .twoChances) (hc' : c ≠ .monoLater) : c.Holds (worstRule θ) := by
  have ha := isDisc_expDisc
  have inj : ∀ {x y : ℝ}, lowOf 1 x = lowOf 1 y → x = y := lowOf_inj one_ne_zero
  have sure : ∀ (p : ℝ) {d : ℝ}, 0 ≤ d → ∀ x, lowOf 1 (valueSure (worstRule θ) p d x) =
      (1 - expDisc d) * lowOf 1 p + expDisc d * lowOf 1 x := fun p {_} hd x =>
    lowOf_worst_sure h0 h1 p hd x
  cases c with
  | twoChances => exact absurd rfl hc
  | monoLater => exact absurd rfl hc'
  | noTime =>
    intro p p' μ hμ
    exact inj (by rw [lowOf_worst_chance h0 h1 p hμ, lowOf_worst_chance h0 h1 p' hμ])
  | cutWait =>
    intro p d d' x hd hd'
    refine inj ?_
    rw [sure p (add_nonneg hd hd'), sure p hd, sure p hd', ha.add d d' hd hd']
    ring
  | chanceBefore =>
    intro p lam hlam
    refine inj ?_
    rw [lowOf_worstRule h0 h1 p hlam, lowOf_worst_chance h0 h1 p (hlam.prob.map _),
      meanTop_map θ _ hlam.prob]
    exact meanTop_congr θ fun m hm => (sure p (hlam.wait_nonneg m hm) m.2).symm
  | chanceAfter =>
    intro p d μ hd hμ
    refine inj ?_
    rw [lowOf_worstRule h0 h1 p (isMoveLaw_afterWait hd hμ), sure p hd,
      lowOf_worst_chance h0 h1 p hμ, afterWait, meanTop_map θ _ hμ,
      ← meanTop_affine θ hμ (ha.pos' hd) ((1 - expDisc d) * lowOf 1 p) (lowOf 1)]
  | shift =>
    intro p c lam hlam
    refine inj ?_
    rw [lowOf_add, lowOf_worstRule h0 h1 p hlam, lowOf_worstRule h0 h1 _
      (hlam.map_value fun m => m.2 + c), meanTop_map θ _ hlam.prob, mul_comm]
    have e := meanTop_affine θ hlam.prob (lowOf_pos 1 c) 0 fun m : ℝ × ℝ =>
      (1 - expDisc m.1) * lowOf 1 p + expDisc m.1 * lowOf 1 m.2
    rw [zero_add] at e
    rw [← e]
    refine meanTop_congr θ fun m _ => ?_
    simp only [lowOf_add]
    ring
  | monoPower =>
    intro p p' d x hp hd
    rw [← lowOf_lt_iff one_pos, sure p hd.le, sure p' hd.le]
    have := mul_lt_mul_of_pos_left ((lowOf_lt_iff one_pos).2 hp)
      (sub_pos.2 (ha.lt_one d hd))
    linarith
  | steady =>
    intro p d hd
    refine inj ?_
    rw [sure p hd]
    ring
  | noComp =>
    refine ⟨1, one_pos, 0, levelL 1 (expDisc 1), fun p => not_lt.1 fun hlt => ?_⟩
    have e := (lowOf_lt_iff one_pos).2 hlt
    rw [sure p zero_le_one, lowOf_levelL one_ne_zero (ha.pos 1 one_pos), lowOf_zero] at e
    linarith [mul_pos (sub_pos.2 (ha.lt_one 1 one_pos)) (lowOf_pos 1 p)]

/-! ### Two chance moves -/

/-- with a share of the expectation the rule increases strictly in each later value.

* `θ`: the share of the expectation (implicit)
* `h0`: it is positive
* `h1`: it is at most 1

The result is `AxiomMonoLater (worstRule θ)`. -/
theorem worstRule_monoLater {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) : AxiomMonoLater (worstRule θ) := by
  intro p ν q d x y hq hxy hx hy
  have hne : (d, y) ≠ (d, x) := fun e => hxy.ne' (Prod.ext_iff.1 e).2
  have hat : ∀ (z : ℝ) (b : ℝ × ℝ), b ≠ (d, z) →
      (ν + q • Meas.pure (d, z) : Meas ℝ (ℝ × ℝ)) b = ν b := fun z b hb => by
    rw [Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_eq_of_ne hb,
      smul_zero, add_zero]
  -- the raised branch occurs before it is raised
  have hin : (d, x) ∈ (ν + q • Meas.pure (d, x)).support := by
    have e := hy.prob.1 (d, x)
    rw [hat y _ hne.symm] at e
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, Meas.pure,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
    exact (add_pos_of_nonneg_of_pos e hq).ne'
  have hd : 0 ≤ d := hx.wait_nonneg _ hin
  obtain ⟨z, hz⟩ : ∃ z : ℝ × ℝ → ℝ, ∀ m, z m =
      (1 - expDisc m.1) * lowOf 1 p + expDisc m.1 * lowOf 1 m.2 := ⟨_, fun _ => rfl⟩
  have hlt : z (d, y) < z (d, x) := by
    rw [hz, hz]
    have := mul_lt_mul_of_pos_left ((lowOf_lt_iff one_pos).2 hxy) (isDisc_expDisc.pos' hd)
    linarith
  have hE : Meas.expect (ν + q • Meas.pure (d, y)) z <
      Meas.expect (ν + q • Meas.pure (d, x)) z := by
    simp only [Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left hlt hq]
  have hT : topOf (ν + q • Meas.pure (d, y)) z ≤ topOf (ν + q • Meas.pure (d, x)) z := by
    obtain ⟨b, hb, e⟩ := (topOf_isGreatest hy.prob z).1
    rw [← e]
    by_cases hby : b = (d, y)
    · rw [hby]
      exact hlt.le.trans (le_topOf hx.prob z hin)
    · by_cases hbx : b = (d, x)
      · rw [hbx]
        exact le_topOf hx.prob z hin
      · refine le_topOf hx.prob z (Finsupp.mem_support_iff.2 ?_)
        have hb' := Finsupp.mem_support_iff.1 hb
        rwa [hat y b hby, ← hat x b hbx] at hb'
  rw [← lowOf_lt_iff one_pos, lowOf_worstRule h0.le h1 p hx, lowOf_worstRule h0.le h1 p hy]
  simp only [← hz]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hE h0)
    (mul_le_mul_of_nonneg_left hT (sub_nonneg.2 h1))

/-- **The clause on two chance moves does not follow from the others**: half of the expectation and
half of the worst branch.

The result is that `worstRule (1/2)` fails exactly that clause. -/
theorem onlyFails_twoChances : OnlyFails (worstRule (1 / 2)) .twoChances := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have q0 : (0 : ℝ) < 1 / 2 := by norm_num
  have q1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine onlyFails_of (fun hc => ?_) fun c hc => ?_
  · -- a coin between a coin on 0 and 1, and the sure value 1
    have hc : AxiomTwoChances (worstRule (1 / 2)) := hc
    have l1 : lowOf 1 1 = 1 / 2 := by
      rw [lowOf, mul_one, Real.rpow_neg_one]
      norm_num
    obtain ⟨μ, hμdef⟩ : ∃ μ : Meas ℝ ℝ, μ = (1 / 2 : ℝ) • Meas.pure 0 +
        (1 - 1 / 2 : ℝ) • Meas.pure 1 := ⟨_, rfl⟩
    have hμ : μ.IsProb := by
      rw [hμdef]
      exact isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨h0, h1⟩
    obtain ⟨M, hMdef⟩ : ∃ M : Meas ℝ (Meas ℝ ℝ), M = (1 / 2 : ℝ) • Meas.pure μ +
        (1 - 1 / 2 : ℝ) • Meas.pure (Meas.pure 1) := ⟨_, rfl⟩
    have hM : M.IsProb := by
      rw [hMdef]
      exact isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨h0, h1⟩
    have hsup : ∀ ν ∈ M.support, Meas.IsProb ν := fun ν hν => by
      rw [hMdef] at hν
      rcases eq_or_eq_of_mem_support hν with rfl | rfl
      · exact hμ
      · exact Meas.isProb_pure _
    have hb : Meas.bind M id = (1 / 4 : ℝ) • Meas.pure 0 + (1 - 1 / 4 : ℝ) • Meas.pure 1 := by
      show Meas.expect M id = _
      rw [hMdef, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
        Meas.expect_pure, hμdef]
      simp only [id]
      module
    have e := congrArg (lowOf 1) (hc 0 M hM hsup)
    have hbp : Meas.IsProb (Meas.bind M id) := hM.bind hsup
    rw [lowOf_worst_chance h0 h1 0 hbp, lowOf_worst_chance h0 h1 0 (hM.map _),
      meanTop_map _ _ hM, meanTop_congr _ fun ν hν => lowOf_worst_chance h0 h1 0 (hsup ν hν), hb,
      meanTop_coin _ (by norm_num) (by norm_num), hMdef, meanTop_coin _ q0 q1, meanTop_pure, hμdef,
      meanTop_coin _ q0 q1, lowOf_zero, l1] at e
    norm_num at e
  · by_cases hc' : c = .monoLater
    · rw [hc']
      exact worstRule_monoLater q0 h1
    · exact worstRule_common h0 h1 c hc hc'

/-! ### The worst branch alone -/

/-- **(L4) in the later values does not follow from the others**: only the worst branch counts.

The result is that `worstRule 0` fails exactly that clause. -/
theorem onlyFails_monoLater : OnlyFails (worstRule 0) .monoLater := by
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  have ht : ∀ {α : Type} (d : Meas ℝ α) (f : α → ℝ), meanTop 0 d f = topOf d f := fun d f => by
    rw [meanTop, zero_mul, zero_add, sub_zero, one_mul]
  refine onlyFails_of (fun hc => ?_) fun c hc => ?_
  · -- a coin on 0 and 1; raising the 1 to 2 changes nothing
    have hc : AxiomMonoLater (worstRule 0) := hc
    have q0 : (0 : ℝ) < 1 / 2 := by norm_num
    have q1 : (1 / 2 : ℝ) < 1 := by norm_num
    have hcoin : ∀ z : ℝ, (1 / 2 : ℝ) • Meas.pure ((0 : ℝ), (0 : ℝ)) +
        (1 / 2 : ℝ) • Meas.pure ((0 : ℝ), z) = afterWait 0
          ((1 / 2 : ℝ) • Meas.pure 0 + (1 - 1 / 2 : ℝ) • Meas.pure z) := fun z => by
      rw [afterWait, map_mixture, map_pure, map_pure]
      norm_num
    have hp : ∀ z : ℝ, Meas.IsProb
        ((1 / 2 : ℝ) • Meas.pure 0 + (1 - 1 / 2 : ℝ) • Meas.pure z : Meas ℝ ℝ) :=
      fun z => isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨q0.le, q1.le⟩
    have hval : ∀ z : ℝ, 0 ≤ z → worstRule 0 0 ((1 / 2 : ℝ) • Meas.pure ((0 : ℝ), (0 : ℝ)) +
        (1 / 2 : ℝ) • Meas.pure ((0 : ℝ), z)) = 0 := fun z hz => by
      refine lowOf_inj one_ne_zero ?_
      have e := lowOf_worst_chance h0 h1 0 (hp z)
      rw [valueChance, ← hcoin] at e
      have hle : lowOf 1 z ≤ lowOf 1 0 := by
        rcases hz.eq_or_lt with rfl | hz
        · exact le_rfl
        · exact ((lowOf_lt_iff one_pos).2 hz).le
      rw [e, meanTop_coin _ q0 q1, max_eq_left hle]
      ring
    have hl : ∀ z : ℝ, IsMoveLaw ((1 / 2 : ℝ) • Meas.pure ((0 : ℝ), (0 : ℝ)) +
        (1 / 2 : ℝ) • Meas.pure ((0 : ℝ), z)) := fun z => by
      rw [hcoin]
      exact isMoveLaw_afterWait le_rfl (hp z)
    have e := hc 0 _ (1 / 2) 0 1 2 q0 one_lt_two (hl 1) (hl 2)
    rw [hval 1 zero_le_one, hval 2 zero_le_two] at e
    exact lt_irrefl _ e
  · by_cases hc' : c = .twoChances
    · rw [hc']
      intro p M hM hsup
      refine lowOf_inj one_ne_zero ?_
      have hbp : Meas.IsProb (Meas.bind M id) := hM.bind hsup
      rw [lowOf_worst_chance h0 h1 p hbp, lowOf_worst_chance h0 h1 p (hM.map _),
        meanTop_map _ _ hM, meanTop_congr _ fun ν hν => lowOf_worst_chance h0 h1 p (hsup ν hν),
        ht, ht]
      simp only [ht]
      exact topOf_bind hM hsup (lowOf 1)
    · exact worstRule_common h0 h1 c hc' hc

end WholeLow

end SafeAgents
