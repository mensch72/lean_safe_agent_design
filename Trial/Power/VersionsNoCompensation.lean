import Trial.Power.VersionsWeakMonoRule

/-!
# Long-term power without the axiom against compensation

The axioms (L1) to (L6) of `WholeLowRule.lean` leave one formula for long-term power, with an
exponent `η > 0`. The last axiom says that no amount of power now makes up for everything that
comes later. This file drops it.

**Result** (`lowAxiomsFree_iff`). Exactly the same formula remains, with any real exponent
(`lowRuleAny`): `L = −(1/η) log₂ E[(1 − a(D)) 2^(−ηP) + a(D) 2^(−ηL′)]` for `η ≠ 0`, and for `η = 0`
the plain mean `L = E[(1 − a(D)) P + a(D) L′]`, that is, discounted sums of power. So (L6) does
nothing but choose the sign of `η`.

The second result (`weakMean_iff`) keeps the exponent and weakens (L4), "more is better", to "more
is never worse": the same formula, and now the discount `a` may also be 0 or 1.
-/

namespace SafeAgents

namespace WholeLow

open Set

variable {D : Type} [AddCommMonoid D] [PartialOrder D] {R : MoveRule D}

/-! ### The lists and the formula -/

/-- **The axioms (L1) to (L5)**, without (L6).

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule

The result is a proposition, the conjunction of the fields. -/
structure LowAxiomsFree (R : MoveRule D) : Prop where
  /-- (L1) without a wait the present power plays no role -/
  noTime : AxiomNoTime R
  /-- (L2) the value does not depend on how a process is cut into moves -/
  cut : AxiomCut R
  /-- (L3) a common shift of the present power and of all later values shifts the value -/
  shift : AxiomShift R
  /-- (L4) strictly increasing in each later value -/
  monoLater : AxiomMonoLater R
  /-- (L4) strictly increasing in the present power, for a positive wait -/
  monoPower : AxiomMonoPower R
  /-- (L5) a power that never changes is its own long-term power -/
  steady : AxiomSteady R

/-- the list of `WholeLowRule.lean` is this list with (L6).

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule

The result is the equivalence. -/
theorem lowAxioms_iff_free (R : MoveRule D) : LowAxioms R ↔ LowAxiomsFree R ∧ AxiomNoComp R :=
  ⟨fun h => ⟨⟨h.noTime, h.cut, h.shift, h.monoLater, h.monoPower, h.steady⟩, h.noComp⟩,
    fun ⟨h, h'⟩ => ⟨h.noTime, h.cut, h.shift, h.monoLater, h.monoPower, h.steady, h'⟩⟩

/-- the strict axioms give the weak ones.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule (implicit)
* `h`: (L1) to (L5)

The result is `LowAxiomsWeak R`. -/
theorem LowAxiomsFree.weak (h : LowAxiomsFree R) : LowAxiomsWeak R :=
  ⟨h.noTime, h.cut, h.shift, fun p ν q d x y hq hxy hx hy =>
    (h.monoLater p ν q d x y hq hxy hx hy).le, fun p p' d x hp hd =>
    (h.monoPower p p' d x hp hd).le, h.steady⟩

/-- **A discount that may also be 0 or 1.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `a`: the discount

The result is a proposition, the conjunction of the fields. -/
structure IsWeakDisc (a : D → ℝ) : Prop where
  /-- no wait, no discount -/
  zero : a 0 = 1
  /-- the discount of two waits in a row is the product -/
  add : ∀ d d' : D, 0 ≤ d → 0 ≤ d' → a (d + d') = a d * a d'
  /-- the discount lies between 0 and 1 -/
  mem : ∀ d : D, 0 ≤ d → a d ∈ Icc (0 : ℝ) 1

/-- a discount is one in the weak sense.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `a`: the discount (implicit)
* `ha`: it is one in the strict sense

The result is `IsWeakDisc a`. -/
theorem IsDisc.weak {a : D → ℝ} (ha : IsDisc a) : IsWeakDisc a :=
  ⟨ha.zero, ha.add, fun _ hd => ⟨(ha.pos' hd).le, ha.le_one hd⟩⟩

/-- **The formula with any real exponent**: `−(1/η) log₂ E[(1 − a(D)) 2^(−ηP) + a(D) 2^(−ηL′)]` for
`η ≠ 0`, and the plain mean `E[(1 − a(D)) P + a(D) L′]` for `η = 0`.

* `D`: the durations (implicit)
* `η`: the exponent
* `a`: the discount of a wait

The result is a rule for one move. -/
noncomputable def lowRuleAny (η : ℝ) (a : D → ℝ) : MoveRule D := fun p lam =>
  if η = 0 then Meas.expect lam fun m => (1 - a m.1) * p + a m.1 * m.2 else lowRule η a p lam

/-- the expectation of an affine function of numbers.

* `α`: the outcomes (implicit)
* `ℓ`: the law (implicit)
* `hℓ`: it is a probability
* `S`, `T`: the coefficients
* `f`: the numbers

The result is that equation. -/
theorem expect_affine_fun {α : Type} {ℓ : Meas ℝ α} (hℓ : ℓ.IsProb) (S T : ℝ) (f : α → ℝ) :
    (ℓ.expect fun a => S * f a + T) = S * ℓ.expect f + T := by
  have h1 := hℓ.2
  rw [Meas.mass_eq_expect] at h1
  have h2 : (ℓ.expect fun _ => T) = T := by
    rw [show (fun _ : α => T) = fun _ => T • (1 : ℝ) by funext; rw [smul_eq_mul, mul_one],
      Meas.expect_smul_fun, h1, smul_eq_mul, mul_one]
  rw [Meas.expect_add_fun, h2, ← smul_eq_mul S, ← Meas.expect_smul_fun]
  simp only [smul_eq_mul]

/-- **The formula in one form for all exponents**: the generator `φ` of the exponent (`certGen`)
takes the value to the expectation of `(1 − a(D)) φ(P) + a(D) φ(L′)`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `η`: the exponent
* `a`: the discount (implicit)
* `ha`: it lies between 0 and 1
* `p`: the present power
* `lam`: the law of the move (implicit)
* `hlam`: it is one

The result is that equation. -/
theorem certGen_lowRuleAny (η : ℝ) {a : D → ℝ} (ha : IsWeakDisc a) (p : ℝ) {lam : Meas ℝ (D × ℝ)}
    (hlam : IsMoveLaw lam) : certGen η (lowRuleAny η a p lam) =
      Meas.expect lam fun m => (1 - a m.1) * certGen η p + a m.1 * certGen η m.2 := by
  by_cases hη : η = 0
  · simp only [lowRuleAny, certGen, ite_eq_left hη]
  have hg : ∀ x, certGen η x = -(1 / η) * lowOf η x := fun x => by
    simp only [certGen, ite_eq_right hη]
    rfl
  have hpos : 0 < lowMean η a p lam := expect_pos_on hlam.prob fun m hm => by
    obtain ⟨h0, h1⟩ := ha.mem m.1 (hlam.wait_nonneg m hm)
    rcases h1.eq_or_lt with h1 | h1
    · rw [h1, sub_self, zero_mul, zero_add, one_mul]
      exact lowOf_pos _ _
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) (lowOf_pos _ _))
        (mul_nonneg h0 (lowOf_pos _ _).le)
  rw [hg, lowRuleAny, ite_eq_right hη, lowRule, lowOf_levelL hη hpos, lowMean, ← smul_eq_mul,
    ← Meas.expect_smul_fun]
  refine Meas.expect_congr fun m _ => ?_
  rw [hg, hg, smul_eq_mul]
  ring

/-! ### From the axioms to the formula -/

/-- **From the weak axioms to the formula, if chance is summed up by a mean**.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations (implicit)
* `R`: the rule (implicit)
* `h`: (L1) to (L5) with the weak form of (L4)
* `η`: the exponent (implicit)
* `hgen`: moves without duration are summed up by the mean with this exponent

The result is a discount, which may be 0 or 1, with the equation of the rule and the formula. -/
theorem form_of_mean [IsOrderedAddMonoid D] (h : LowAxiomsWeak R) {η : ℝ}
    (hgen : ∀ μ : Meas ℝ ℝ, μ.IsProb → valueChance R 0 μ = certEquiv η μ) :
    ∃ a : D → ℝ, IsWeakDisc a ∧
      (∀ p d x, 0 ≤ d → certGen η (valueSure R p d x) =
        (1 - a d) * certGen η p + a d * certGen η x) ∧
      ∀ p lam, IsMoveLaw lam → R p lam = lowRuleAny η a p lam := by
  have hφ := certGen_strictMono η
  -- the coefficient of a wait
  have coef : ∀ d : D, 0 ≤ d → ∃ A : ℝ, ∀ p x, certGen η (valueSure R p d x) =
      (1 - A) * certGen η p + A * certGen η x := fun d hd => by
    obtain ⟨A, B, hAB⟩ := exists_affine (h := fun x => certGen η (valueSure R 0 d x)) hφ
      fun μ z hμ hz => by
        have ez : z = valueChance R 0 μ :=
          hφ.injective (hz.trans (by rw [hgen μ hμ, certGen_certEquiv η hμ]))
        have e := (h.cut.chanceAfter 0 d μ hd hμ).symm.trans
          (h.cut.chanceBefore 0 _ (isMoveLaw_afterWait hd hμ))
        rw [afterWait, Meas.map_map] at e
        show certGen η (valueSure R 0 d z) = _
        rw [ez, e, hgen _ (hμ.map _), certGen_certEquiv η (hμ.map _), Meas.expect_map]
        rfl
    refine ⟨A, fun p x => ?_⟩
    obtain ⟨S, T, hST⟩ := certGen_shift η p
    have e0 := hAB 0
    simp only [h.steady 0 d hd] at e0
    have e1 := hAB (x - p)
    have e2 := hST (x - p)
    rw [sub_add_cancel] at e2
    have e3 := hST 0
    rw [zero_add] at e3
    rw [valueSure_shift h.shift p hd x, hST, e1, e2, e3]
    linear_combination -S * e0
  choose! a ha using coef
  have hlt : 0 < certGen η 1 - certGen η 0 := sub_pos.2 (hφ one_pos)
  have hdisc : IsWeakDisc a := by
    refine ⟨?_, fun d d' hd hd' => ?_, fun d hd => ⟨?_, ?_⟩⟩
    · have e := ha 0 le_rfl 0 1
      rw [h.sure_zero] at e
      have : (1 - a 0) * (certGen η 1 - certGen η 0) = 0 := by linarith
      rcases mul_eq_zero.1 this with e' | e'
      · linarith
      · linarith
    · have e := ha (d + d') (add_nonneg hd hd') 0 1
      rw [h.cut.cutWait 0 d d' 1 hd hd', ha d hd, ha d' hd'] at e
      have : (a (d + d') - a d * a d') * (certGen η 1 - certGen η 0) = 0 := by linarith
      rcases mul_eq_zero.1 this with e' | e'
      · linarith
      · linarith
    · have hl : ∀ z, IsMoveLaw (0 + (1 : ℝ) • Meas.pure (d, z)) := fun z => by
        rw [zero_add, one_smul]
        exact isMoveLaw_pure hd z
      have e := h.later 0 0 1 d 0 1 one_pos one_pos (hl 0) (hl 1)
      rw [zero_add, zero_add, one_smul, one_smul] at e
      have e' := hφ.monotone (show valueSure R 0 d 0 ≤ valueSure R 0 d 1 from e)
      rw [ha d hd, ha d hd] at e'
      by_contra hneg
      nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) hlt]
    · rcases hd.eq_or_lt with rfl | hd'
      · have e := ha 0 le_rfl 0 1
        rw [h.sure_zero] at e
        have : (1 - a 0) * (certGen η 1 - certGen η 0) = 0 := by linarith
        rcases mul_eq_zero.1 this with e' | e'
        · linarith
        · linarith
      · have e' := hφ.monotone (h.power 0 1 d 0 one_pos hd')
        rw [ha d hd, ha d hd] at e'
        by_contra hneg
        nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 (not_le.1 hneg)) hlt]
  refine ⟨a, hdisc, fun p d x hd => ha d hd p x, fun p lam hlam => hφ.injective ?_⟩
  have hν : Meas.IsProb (Meas.map (fun m : D × ℝ => valueSure R p m.1 m.2) lam) := hlam.prob.map _
  rw [certGen_lowRuleAny η hdisc p hlam, h.cut.chanceBefore p lam hlam, h.noTime p 0 _ hν,
    hgen _ hν, certGen_certEquiv η hν, Meas.expect_map]
  exact Meas.expect_congr fun m hm => ha m.1 (hlam.wait_nonneg m hm) p m.2

/-! ### From the formula to the axioms -/

/-- **The formula meets the axioms**, for each exponent: in the weak form for a discount that may be
0 or 1, in the strict form for a discount strictly between.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations (implicit)
* `R`: the rule (implicit)
* `η`: the exponent (implicit)
* `a`: the discount (implicit)
* `ha`: it is one in the weak sense
* `hR`: on laws of moves the rule is the formula

The result is the weak list, and the strict list if the discount is one in the strict sense. -/
theorem axioms_of_any [IsOrderedAddMonoid D] {η : ℝ} {a : D → ℝ} (ha : IsWeakDisc a)
    (hR : ∀ p lam, IsMoveLaw lam → R p lam = lowRuleAny η a p lam) :
    LowAxiomsWeak R ∧ (IsDisc a → LowAxiomsFree R) := by
  have hφ := certGen_strictMono η
  have key : ∀ p lam, IsMoveLaw lam → certGen η (R p lam) =
      Meas.expect lam fun m => (1 - a m.1) * certGen η p + a m.1 * certGen η m.2 :=
    fun p lam hlam => by rw [hR p lam hlam, certGen_lowRuleAny η ha p hlam]
  have sure : ∀ p d x, 0 ≤ d → certGen η (valueSure R p d x) =
      (1 - a d) * certGen η p + a d * certGen η x := fun p d x hd => by
    rw [valueSure, key p _ (isMoveLaw_pure hd x), Meas.expect_pure]
  have noTime : AxiomNoTime R := fun p p' μ hμ => hφ.injective (by
    have e : ∀ p, certGen η (valueChance R p μ) = Meas.expect μ (certGen η) := fun p => by
      rw [valueChance, key p _ (isMoveLaw_afterWait le_rfl hμ), afterWait, Meas.expect_map]
      simp only [ha.zero, sub_self, zero_mul, zero_add, one_mul]
    rw [e, e])
  have cut : AxiomCut R := fun p M hM h => hφ.injective (by
    have hl : IsMoveLaw (Meas.map (fun n : D × Meas ℝ (D × ℝ) => (n.1, R p n.2)) M) := by
      refine ⟨hM.map _, fun n hn => ?_⟩
      obtain ⟨n', hn', rfl⟩ := exists_of_mem_support_map hn
      exact (h n' hn').1
    rw [key p _ (isMoveLaw_twoMoves hM h), key p _ hl, twoMoves, Meas.expect_bind, Meas.expect_map]
    refine Meas.expect_congr fun n hn => ?_
    obtain ⟨h1, h2⟩ := h n hn
    rw [Meas.expect_map, key p _ h2, add_comm, ← expect_affine_fun h2.prob]
    refine Meas.expect_congr fun k hk => ?_
    simp only [ha.add _ _ h1 (h2.wait_nonneg k hk)]
    ring)
  have shift : AxiomShift R := fun p c lam hlam => hφ.injective (by
    obtain ⟨S, T, hST⟩ := certGen_shift η c
    rw [key _ _ (hlam.map_value fun m => m.2 + c), hST p, hST (R p lam), key p _ hlam,
      Meas.expect_map, ← expect_affine_fun hlam.prob]
    refine Meas.expect_congr fun m _ => ?_
    simp only [hST]
    ring)
  have steady : AxiomSteady R := fun p d hd => hφ.injective (by rw [sure p d p hd]; ring)
  have later : ∀ (p : ℝ) (ν : Meas ℝ (D × ℝ)) (q : ℝ) (d : D) (x y : ℝ),
      IsMoveLaw (ν + q • Meas.pure (d, x)) → IsMoveLaw (ν + q • Meas.pure (d, y)) →
      certGen η (R p (ν + q • Meas.pure (d, y))) - certGen η (R p (ν + q • Meas.pure (d, x))) =
        q * a d * (certGen η y - certGen η x) := fun p ν q d x y hx hy => by
    rw [key p _ hx, key p _ hy, Meas.expect_add, Meas.expect_add, Meas.expect_smul,
      Meas.expect_smul, Meas.expect_pure, Meas.expect_pure, smul_eq_mul, smul_eq_mul]
    ring
  have wait : ∀ (ν : Meas ℝ (D × ℝ)) (q : ℝ) (d : D) (x y : ℝ), 0 < q → x < y →
      IsMoveLaw (ν + q • Meas.pure (d, x)) → IsMoveLaw (ν + q • Meas.pure (d, y)) → 0 ≤ d :=
    fun ν q d x y hq hxy hx hy => hx.wait_nonneg (d, x) (by
      have e := hy.prob.1 (d, x)
      have hne : (d, x) ≠ (d, y) := fun e => hxy.ne (Prod.ext_iff.1 e).2
      rw [Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_eq_of_ne hne,
        smul_zero, add_zero] at e
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, Meas.pure,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
      exact (add_pos_of_nonneg_of_pos e hq).ne')
  refine ⟨⟨noTime, cut, shift, fun p ν q d x y hq hxy hx hy => hφ.le_iff_le.1 ?_,
    fun p p' d x hp hd => hφ.le_iff_le.1 ?_, steady⟩, fun hs => ⟨noTime, cut, shift,
      fun p ν q d x y hq hxy hx hy => hφ.lt_iff_lt.1 ?_,
      fun p p' d x hp hd => hφ.lt_iff_lt.1 ?_, steady⟩⟩
  · have h0 := (ha.mem d (wait ν q d x y hq hxy hx hy)).1
    refine sub_nonneg.1 ?_
    rw [later p ν q d x y hx hy]
    exact mul_nonneg (mul_nonneg hq.le h0) (sub_nonneg.2 (hφ hxy).le)
  · rw [sure p d x hd.le, sure p' d x hd.le]
    have := mul_le_mul_of_nonneg_left (hφ hp).le (sub_nonneg.2 (ha.mem d hd.le).2)
    linarith
  · refine sub_pos.1 ?_
    rw [later p ν q d x y hx hy]
    exact mul_pos (mul_pos hq (hs.pos' (wait ν q d x y hq hxy hx hy))) (sub_pos.2 (hφ hxy))
  · rw [sure p d x hd.le, sure p' d x hd.le]
    have := mul_lt_mul_of_pos_left (hφ hp) (sub_pos.2 (hs.lt_one d hd))
    linarith

/-! ### The results -/

/-- **Long-term power without the axiom against compensation**: a rule meets (L1) to (L5) if and
only if it is the formula with some real exponent, positive, negative or 0, and some discount.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `R`: the rule

The result is the equivalence. -/
theorem lowAxiomsFree_iff [IsOrderedAddMonoid D] (R : MoveRule D) : LowAxiomsFree R ↔
    ∃ (η : ℝ) (a : D → ℝ), IsDisc a ∧ ∀ p lam, IsMoveLaw lam → R p lam = lowRuleAny η a p lam := by
  constructor
  · intro h
    have hm : IsCertEquiv (valueChance R 0) := by
      have hw := h.weak.isWeakEquiv 0
      refine ⟨hw.sure, fun ρ hρ x y hxy α hα => ?_, hw.subst, hw.shift⟩
      have hI : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
      have e : ∀ z : ℝ, afterWait (0 : D) (α • Meas.pure z + (1 - α) • ρ) =
          (1 - α) • afterWait (0 : D) ρ + α • Meas.pure ((0 : D), z) := fun z => by
        rw [afterWait, map_mixture, map_pure, add_comm]
        rfl
      have hl : ∀ z : ℝ, IsMoveLaw
          ((1 - α) • afterWait (0 : D) ρ + α • Meas.pure ((0 : D), z)) := fun z => by
        rw [← e]
        exact isMoveLaw_afterWait le_rfl (isProb_mixture (Meas.isProb_pure z) hρ hI)
      have := h.monoLater 0 ((1 - α) • afterWait (0 : D) ρ) α 0 x y hα.1 hxy (hl x) (hl y)
      rwa [← e, ← e] at this
    obtain ⟨η, hgen⟩ := (certEquiv_iff _).1 hm
    obtain ⟨a, ha, hs, hR⟩ := form_of_mean h.weak hgen
    have hφ := certGen_strictMono η
    have hlt : 0 < certGen η 1 - certGen η 0 := sub_pos.2 (hφ one_pos)
    refine ⟨η, a, ⟨ha.zero, ha.add, fun d hd => ?_, fun d hd => ?_⟩, hR⟩
    · have e := hφ (valueSure_strictMono h.monoLater 0 hd.le one_pos)
      rw [hs _ _ _ hd.le, hs _ _ _ hd.le] at e
      by_contra hneg
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hlt.le]
    · have e := hφ (h.monoPower 0 1 d 0 one_pos hd)
      rw [hs _ _ _ hd.le, hs _ _ _ hd.le] at e
      by_contra hneg
      nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hneg)) hlt.le]
  · rintro ⟨η, a, ha, hR⟩
    exact (axioms_of_any ha.weak hR).2 ha

/-- **More is only never worse, and chance is summed up by a mean**: exactly the same formula, with
a discount that may also be 0 or 1.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `R`: the rule
* `η`: the exponent of the mean for moves without duration

The result is the equivalence. -/
theorem weakMean_iff [IsOrderedAddMonoid D] (R : MoveRule D) (η : ℝ) :
    (LowAxiomsWeak R ∧ ∀ μ : Meas ℝ ℝ, μ.IsProb → valueChance R 0 μ = certEquiv η μ) ↔
      ∃ a : D → ℝ, IsWeakDisc a ∧ ∀ p lam, IsMoveLaw lam → R p lam = lowRuleAny η a p lam := by
  constructor
  · rintro ⟨h, hgen⟩
    obtain ⟨a, ha, -, hR⟩ := form_of_mean h hgen
    exact ⟨a, ha, hR⟩
  · rintro ⟨a, ha, hR⟩
    refine ⟨(axioms_of_any ha hR).1, fun μ hμ => (certGen_strictMono η).injective ?_⟩
    rw [valueChance, hR 0 _ (isMoveLaw_afterWait le_rfl hμ), certGen_certEquiv η hμ,
      certGen_lowRuleAny η ha 0 (isMoveLaw_afterWait le_rfl hμ), afterWait, Meas.expect_map]
    simp only [ha.zero, sub_self, zero_mul, zero_add, one_mul]

end WholeLow

end SafeAgents
