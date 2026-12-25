import Trial.Power.WholeLowTopForm

/-!
# Trial: long-term power that may be infinite, the characterisation for one move

For the definitions of `WholeLowTop.lean`.

* `topRule_axioms`: the rule `−(1/η) log₂ E[κ (1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]`, with
  `2^(−η ∞) = 0` and `−(1/η) log₂ 0 = ∞`, meets `TopAxioms`.
* **`topAxioms_iff`**: with `topRule_of_axioms`, the axioms hold exactly for these rules.
* `topRule_monoPower_top`: such a rule is strictly increasing in the present power also where the
  later value is `∞`, which (L4) does not ask.
* `topRule_eq_top_iff`: its value is `∞` only if the move takes no time and every landing has the
  value `∞`.
* `topRule_toTop`: on real later values it is the rule of `WholeLowUnit.lean`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

variable {D : Type} [AddCommMonoid D] [PartialOrder D]

/-- the powerlessness after a move is not negative.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `η`: the exponent
* `κ`: the factor on the present powerlessness (implicit)
* `hκ`: it is not negative
* `a`: the discount (implicit)
* `ha`: it is one
* `p`: the present power
* `lam`: the law (implicit)
* `hlam`: it is the law of a move

The result is `0 ≤ topMean η κ a p lam`. -/
theorem topMean_nonneg (η : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {a : D → ℝ} (ha : IsDisc a) (p : ℝ)
    {lam : Meas ℝ (D × WithTop ℝ)} (hlam : IsTopLaw lam) : 0 ≤ topMean η κ a p lam :=
  Finset.sum_nonneg fun m hm => mul_nonneg (hlam.prob.1 m) (add_nonneg
    (mul_nonneg (mul_nonneg hκ (by linarith [ha.le_one (hlam.wait_nonneg m hm)]))
      (lowOf_pos η p).le)
    (mul_nonneg (ha.pos' (hlam.wait_nonneg m hm)).le (lowTop_nonneg η m.2)))

omit [AddCommMonoid D] [PartialOrder D] in
/-- the powerlessness after a sure move.

* `D`: the durations (implicit)
* `η`, `κ`: the exponent and the factor
* `a`: the discount
* `p`: the present power
* `d`: the wait
* `x`: the later value

The result is `topMean η κ a p (Meas.pure (d, x)) = κ (1 − a d) 2^(−η p) + a d 2^(−η x)`. -/
theorem topMean_pure (η κ : ℝ) (a : D → ℝ) (p : ℝ) (d : D) (x : WithTop ℝ) :
    topMean η κ a p (Meas.pure (d, x)) = κ * (1 - a d) * lowOf η p + a d * lowTop η x := by
  rw [topMean, Meas.expect_pure]

/-- **the powerlessness after two moves in a row at one present power**: that of the first move,
where the second enters through its powerlessness only.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `η`, `κ`: the exponent and the factor
* `a`: the discount (implicit)
* `ha`: it is one
* `p`: the present power
* `M`: the law of the first wait and of the law of the second move (implicit)
* `h`: no first wait is negative, and every second law is the law of a move

The result: `topMean` of the two moves is `E_M[κ (1 − a d) 2^(−η p) + a d (topMean of the
second)]`. -/
theorem topMean_twoMoves (η κ : ℝ) {a : D → ℝ} (ha : IsDisc a) (p : ℝ)
    {M : Meas ℝ (D × Meas ℝ (D × WithTop ℝ))}
    (h : ∀ m ∈ M.support, 0 ≤ m.1 ∧ IsTopLaw m.2) :
    topMean η κ a p (twoMovesTop M) = Meas.expect M fun m =>
      κ * (1 - a m.1) * lowOf η p + a m.1 * topMean η κ a p m.2 := by
  rw [topMean, twoMovesTop, Meas.expect_bind]
  refine Meas.expect_congr fun m hm => ?_
  rw [Meas.expect_map, topMean, ← expect_const_add (h m hm).2.prob]
  refine Meas.expect_congr fun n hn => ?_
  show κ * (1 - a (m.1 + n.1)) * lowOf η p + a (m.1 + n.1) * lowTop η n.2 = _
  rw [ha.add m.1 n.1 (h m hm).1 ((h m hm).2.wait_nonneg n hn)]
  ring

/-- two moves in a row are the law of a move.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `[IsOrderedAddMonoid D]`: sums keep the order
* `M`: the law of the first wait and of the law of the second move (implicit)
* `hM`: it is a probability
* `h`: no first wait is negative, and every second law is the law of a move

The result is `IsTopLaw (twoMovesTop M)`. -/
theorem isTopLaw_twoMoves [IsOrderedAddMonoid D] {M : Meas ℝ (D × Meas ℝ (D × WithTop ℝ))}
    (hM : Meas.IsProb M) (h : ∀ m ∈ M.support, 0 ≤ m.1 ∧ IsTopLaw m.2) :
    IsTopLaw (twoMovesTop M) where
  prob := hM.bind fun m hm => (h m hm).2.prob.map _
  wait_nonneg n hn := by
    obtain ⟨m, hm, hn'⟩ := exists_of_mem_support_bind hn
    obtain ⟨k, hk, rfl⟩ := exists_of_mem_support_map hn'
    exact add_nonneg (h m hm).1 ((h m hm).2.wait_nonneg k hk)

/-- **The rules of the note meet the axioms, also with later values that may be `∞`.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `[IsOrderedAddMonoid D]`: sums keep the order
* `hD`: some duration is positive (for (L6))
* `R`: the rule (implicit)
* `η`, `κ`: the exponent and the factor (implicit)
* `hη`, `hκ`: they are positive
* `a`: the discount (implicit)
* `ha`: it is one
* `hR`: on every law of a move the rule is `topRule η κ a`

The result is `TopAxioms R`. -/
theorem topRule_axioms [IsOrderedAddMonoid D] (hD : ∃ d : D, 0 < d) {R : TopRule D} {η κ : ℝ}
    (hη : 0 < η) (hκ : 0 < κ) {a : D → ℝ} (ha : IsDisc a)
    (hR : ∀ p lam, IsTopLaw lam → R p lam = topRule η κ a p lam) : TopAxioms R := by
  have key : ∀ p lam, IsTopLaw lam → lowTop η (R p lam) = topMean η κ a p lam := fun p lam h => by
    rw [hR p lam h, topRule, lowTop_levelTop hη.ne' (topMean_nonneg η hκ.le ha p h)]
  have hs : ∀ (p : ℝ) (d : D) (x : WithTop ℝ), 0 ≤ d → lowTop η (R p (Meas.pure (d, x))) =
      κ * (1 - a d) * lowOf η p + a d * lowTop η x := fun p d x hd => by
    rw [key p _ (isTopLaw_pure hd x), topMean_pure]
  have h0 : ∀ (p : ℝ) (μ : Meas ℝ (WithTop ℝ)),
      topMean η κ a p (Meas.map (fun x => ((0 : D), x)) μ) = Meas.expect μ (lowTop η) :=
    fun p μ => by
      rw [topMean, Meas.expect_map]
      exact Meas.expect_congr fun x _ => by simp [ha.zero]
  refine ⟨fun p p' μ hμ => ?_, fun p M hM h => ?_, fun p c lam hlam => ?_,
    fun p ν q d x y hq hxy hx hy => ?_, fun p p' d x hp hd => ?_, ⟨levelL η κ, fun p d hd => ?_⟩, ?_⟩
  · refine lowTop_inj hη.ne' ?_
    rw [key p _ (isTopLaw_wait le_rfl hμ), key p' _ (isTopLaw_wait le_rfl hμ), h0, h0]
  · refine lowTop_inj hη.ne' ?_
    have hr : IsTopLaw (Meas.map (fun m : D × Meas ℝ (D × WithTop ℝ) => (m.1, R p m.2)) M) :=
      isTopLaw_map hM (fun m hm => (h m hm).1) fun m => R p m.2
    rw [key p _ (isTopLaw_twoMoves hM h), key p _ hr, topMean_twoMoves η κ ha p h, topMean,
      Meas.expect_map]
    exact Meas.expect_congr fun m hm => by rw [← key p m.2 (h m hm).2]
  · refine lowTop_inj hη.ne' ?_
    have h' : IsTopLaw (Meas.map (fun m : D × WithTop ℝ => (m.1, m.2 + (c : WithTop ℝ))) lam) :=
      isTopLaw_map hlam.prob hlam.wait_nonneg fun m => m.2 + (c : WithTop ℝ)
    rw [key _ _ h', lowTop_add, key p lam hlam, topMean, Meas.expect_map, topMean, mul_comm,
      ← smul_eq_mul, ← Meas.expect_smul_fun]
    refine Meas.expect_congr fun m _ => ?_
    simp only [lowTop_add, lowOf_add, smul_eq_mul]
    ring
  · -- the branch has a positive probability, so its wait is not negative
    have hne : (d, y) ≠ (d, x) := fun e => hxy.ne' (Prod.ext_iff.1 e).2
    have h0 : 0 ≤ ν (d, x) := by
      have e := hy.prob.1 (d, x)
      rw [Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_eq_of_ne hne.symm,
        smul_zero, add_zero] at e
      exact e
    have hd : 0 ≤ d := hx.wait_nonneg (d, x) (Finsupp.mem_support_iff.2 (by
      rw [Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_eq_same, smul_eq_mul,
        mul_one]
      exact (add_pos_of_nonneg_of_pos h0 hq).ne'))
    rw [← lowTop_lt_iff hη, key p _ hx, key p _ hy]
    simp only [topMean, Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
    have h1 := mul_lt_mul_of_pos_left ((lowTop_lt_iff hη).2 hxy) (mul_pos hq (ha.pos' hd))
    linarith
  · rw [← lowTop_lt_iff hη, hs p d x hd.le, hs p' d x hd.le]
    have h1 : 0 < κ * (1 - a d) := mul_pos hκ (by linarith [ha.lt_one d hd])
    linarith [mul_lt_mul_of_pos_left ((lowOf_lt_iff hη).2 hp) h1]
  · refine lowTop_inj hη.ne' ?_
    rw [hs p d _ hd, lowTop_coe, lowOf_add, lowOf_levelL hη.ne' hκ]
    ring
  · obtain ⟨d, hd⟩ := hD
    refine ⟨d, hd, 0, levelL η (a d), fun p => not_lt.1 fun hlt => ?_⟩
    have e := (lowTop_lt_iff hη).2 hlt
    rw [hs p d _ hd.le, lowTop_coe, lowTop_coe, lowOf_levelL hη.ne' (ha.pos d hd), lowOf_zero,
      mul_one] at e
    linarith [mul_pos (mul_pos hκ (by linarith [ha.lt_one d hd] : 0 < 1 - a d)) (lowOf_pos η p)]

/-- **The characterisation, for one move, with later values that may be `∞`**: a rule meets the axioms
if and only if, on every law of a move, it is
`L = −(1/η) log₂ E[κ (1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]` for some exponent `η > 0`, some factor
`κ > 0` and some discount `a`, with `2^(−η ∞) = 0` and `−(1/η) log₂ 0 = ∞`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `[IsOrderedAddMonoid D]`: sums keep the order
* `hD`: some duration is positive
* `R`: the rule

The result is the equivalence. -/
theorem topAxioms_iff [IsOrderedAddMonoid D] (hD : ∃ d : D, 0 < d) (R : TopRule D) :
    TopAxioms R ↔ ∃ (η κ : ℝ) (a : D → ℝ), 0 < η ∧ 0 < κ ∧ IsDisc a ∧
      ∀ (p : ℝ) (lam : Meas ℝ (D × WithTop ℝ)), IsTopLaw lam → R p lam = topRule η κ a p lam :=
  ⟨topRule_of_axioms, fun ⟨_, _, _, hη, hκ, ha, hR⟩ => topRule_axioms hD hη hκ ha hR⟩

/-! ### Consequences -/

/-- **More present power is worth more also before the value `∞`**, if the wait is positive.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `η`, `κ`: the exponent and the factor (implicit)
* `hη`, `hκ`: they are positive
* `a`: the discount (implicit)
* `ha`: it is one
* `p`, `p'`: the two present powers (implicit)
* `hp`: `p < p'`
* `d`: the wait (implicit)
* `hd`: it is positive

The result: the value of the sure wait before `∞` is smaller at `p` than at `p'`. -/
theorem topRule_monoPower_top {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) {a : D → ℝ} (ha : IsDisc a)
    {p p' : ℝ} (hp : p < p') {d : D} (hd : 0 < d) :
    topRule η κ a p (Meas.pure (d, ⊤)) < topRule η κ a p' (Meas.pure (d, ⊤)) := by
  have h1 : 0 < κ * (1 - a d) := mul_pos hκ (by linarith [ha.lt_one d hd])
  have hl : ∀ p, IsTopLaw (Meas.pure (d, (⊤ : WithTop ℝ))) →
      0 ≤ topMean η κ a p (Meas.pure (d, ⊤)) := fun p h => topMean_nonneg η hκ.le ha p h
  have ht := isTopLaw_pure hd.le (⊤ : WithTop ℝ)
  rw [← lowTop_lt_iff hη, topRule, topRule, lowTop_levelTop hη.ne' (hl p ht),
    lowTop_levelTop hη.ne' (hl p' ht), topMean_pure, topMean_pure, lowTop_top, mul_zero, add_zero,
    add_zero]
  exact mul_lt_mul_of_pos_left ((lowOf_lt_iff hη).2 hp) h1

/-- **When the long-term power is `∞`**: exactly if the move takes no time and every landing that can
occur has the long-term power `∞`. So a stay of positive duration, however short, makes it real.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `η`, `κ`: the exponent and the factor (implicit)
* `hκ`: the factor is positive
* `a`: the discount (implicit)
* `ha`: it is one
* `p`: the present power
* `lam`: the law (implicit)
* `hlam`: it is the law of a move

The result is the equivalence. -/
theorem topRule_eq_top_iff {η κ : ℝ} (hκ : 0 < κ) {a : D → ℝ} (ha : IsDisc a) (p : ℝ)
    {lam : Meas ℝ (D × WithTop ℝ)} (hlam : IsTopLaw lam) :
    topRule η κ a p lam = ⊤ ↔ ∀ m ∈ lam.support, m.1 = 0 ∧ m.2 = ⊤ := by
  have hterm : ∀ m ∈ lam.support, 0 ≤ κ * (1 - a m.1) * lowOf η p ∧ 0 ≤ a m.1 * lowTop η m.2 :=
    fun m hm => ⟨mul_nonneg (mul_nonneg hκ.le (by linarith [ha.le_one (hlam.wait_nonneg m hm)]))
      (lowOf_pos η p).le, mul_nonneg (ha.pos' (hlam.wait_nonneg m hm)).le (lowTop_nonneg η m.2)⟩
  have h1 : topRule η κ a p lam = ⊤ ↔ topMean η κ a p lam = 0 := by
    rw [topRule, levelTop]
    split_ifs with h
    · exact ⟨fun e => absurd e WithTop.coe_ne_top, fun e => absurd e h.ne'⟩
    · exact ⟨fun _ => le_antisymm (not_lt.1 h) (topMean_nonneg η hκ.le ha p hlam), fun _ => rfl⟩
  rw [h1]
  have h2 : topMean η κ a p lam = ∑ m ∈ lam.support,
      lam m * (κ * (1 - a m.1) * lowOf η p + a m.1 * lowTop η m.2) := rfl
  rw [h2, Finset.sum_eq_zero_iff_of_nonneg fun m hm =>
    mul_nonneg (hlam.prob.1 m) (add_nonneg (hterm m hm).1 (hterm m hm).2)]
  refine forall₂_congr fun m hm => ?_
  have hw := hlam.wait_nonneg m hm
  rw [mul_eq_zero, or_iff_right (Finsupp.mem_support_iff.1 hm)]
  constructor
  · intro e
    have e1 : κ * (1 - a m.1) * lowOf η p = 0 := by
      linarith [(hterm m hm).1, (hterm m hm).2]
    have e2 : a m.1 * lowTop η m.2 = 0 := by
      linarith [(hterm m hm).1, (hterm m hm).2]
    refine ⟨?_, ?_⟩
    · by_contra hne
      have := mul_pos (mul_pos hκ (by linarith [ha.lt_one m.1 (lt_of_le_of_ne hw (Ne.symm hne))] :
        0 < 1 - a m.1)) (lowOf_pos η p)
      linarith
    · by_contra hne
      have := mul_pos (ha.pos' hw) ((lowTop_pos_iff (η := η)).2 hne)
      linarith
  · rintro ⟨e1, e2⟩
    rw [e1, e2, ha.zero, lowTop_top]
    ring

/-- **On real later values the rule is that of `WholeLowUnit.lean`.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `η`, `κ`: the exponent and the factor (implicit)
* `hκ`: the factor is not negative
* `a`: the discount (implicit)
* `ha`: it is one
* `p`: the present power
* `lam`: the law (implicit)
* `hlam`: it is the law of a move

The result is `topRule η κ a p (toTop lam) = lowRuleUnit η κ a p lam`. -/
theorem topRule_toTop {η κ : ℝ} (hκ : 0 ≤ κ) {a : D → ℝ} (ha : IsDisc a) (p : ℝ)
    {lam : Meas ℝ (D × ℝ)} (hlam : IsMoveLaw lam) :
    topRule η κ a p (toTop lam) = ((lowRuleUnit η κ a p lam : ℝ) : WithTop ℝ) := by
  have e : topMean η κ a p (toTop lam) = Meas.expect lam fun m =>
      κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2 := by
    rw [topMean, toTop, Meas.expect_map]
    rfl
  have hpos : 0 < topMean η κ a p (toTop lam) := by
    rw [e]
    exact expect_pos_on hlam.prob fun m hm => add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hκ (by linarith [ha.le_one (hlam.wait_nonneg m hm)]))
        (lowOf_pos η p).le)
      (mul_pos (ha.pos' (hlam.wait_nonneg m hm)) (lowOf_pos η m.2))
  rw [topRule, levelTop, ite_eq_left hpos, e, lowRuleUnit]

end WholeLow

end SafeAgents
