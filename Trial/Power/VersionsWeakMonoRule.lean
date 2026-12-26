import SafeAgents.Power.WholeLowSat
import Trial.Power.VersionsWeakMono

/-!
# Long-term power if more is only never worse

The axioms (L1) to (L5) of `WholeLowRule.lean` say how long-term power goes back over one move of a
process. The fourth says there: more power now or later gives strictly more long-term power. Here
it says only that it does not give less (`LowAxiomsWeak`).

**Results.**
* Moves without duration (`LowAxiomsWeak.isWeakEquiv`): the possible ends are summed up by a weak
  certainty equivalent. By `isWeakEquiv_iff` this is an exponential mean of either sign, the plain
  mean, the worst end or the best end.
* Moves with duration (`lowAxiomsWeak_iff`): during the wait `d` the distance `u` between the later
  value and the present power becomes `g d u`, and the rest is the case without duration. The
  functions `g d` are increasing, their slope is at most 1, and waits in a row are functions in a
  row (`IsPull`). What is left of them for each of the five ways to sum up chance is in
  `VersionsWeakMonoKinds.lean`.
-/

namespace SafeAgents

namespace WholeLow

open Set

variable {D : Type} [AddCommMonoid D] [PartialOrder D] {R : MoveRule D}

/-! ### The axioms -/

/-- **(L4) for the later values, weak form**: a better later value on a branch that has a positive
probability never makes the long-term power smaller.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule

The result is a proposition. -/
def AxiomLaterNeverWorse (R : MoveRule D) : Prop :=
  ∀ (p : ℝ) (ν : Meas ℝ (D × ℝ)) (q : ℝ) (d : D) (x y : ℝ), 0 < q → x < y →
    IsMoveLaw (ν + q • Meas.pure (d, x)) → IsMoveLaw (ν + q • Meas.pure (d, y)) →
    R p (ν + q • Meas.pure (d, x)) ≤ R p (ν + q • Meas.pure (d, y))

/-- **(L4) for the present power, weak form**: more present power never makes the long-term power
smaller.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule

The result is a proposition. -/
def AxiomPowerNeverWorse (R : MoveRule D) : Prop :=
  ∀ (p p' : ℝ) (d : D) (x : ℝ), p < p' → 0 < d → valueSure R p d x ≤ valueSure R p' d x

/-- **The axioms (L1) to (L5) with (L4) in the weak form.** (L6) is stated apart.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule

The result is a proposition, the conjunction of the fields. -/
structure LowAxiomsWeak (R : MoveRule D) : Prop where
  /-- (L1) without a wait the present power plays no role -/
  noTime : AxiomNoTime R
  /-- (L2) the value does not depend on how a process is cut into moves -/
  cut : AxiomCut R
  /-- (L3) a common shift of the present power and of all later values shifts the value -/
  shift : AxiomShift R
  /-- (L4) a better later value is never worse -/
  later : AxiomLaterNeverWorse R
  /-- (L4) more present power is never worse -/
  power : AxiomPowerNeverWorse R
  /-- (L5) a power that never changes is its own long-term power -/
  steady : AxiomSteady R

namespace LowAxiomsWeak

/-- without a wait the value is the later value.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule (implicit)
* `h`: the weak axioms
* `p`: the present power
* `x`: the later value

The result is that equation. -/
theorem sure_zero (h : LowAxiomsWeak R) (p x : ℝ) : valueSure R p (0 : D) x = x := by
  have e := h.noTime p x _ (Meas.isProb_pure x)
  rw [valueChance, valueChance, afterWait, map_pure] at e
  exact e.trans (h.steady x 0 le_rfl)

/-- **Chance alone is a weak certainty equivalent.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule (implicit)
* `h`: the weak axioms
* `p`: the present power

The result is `IsWeakEquiv (valueChance R p)`. -/
theorem isWeakEquiv (h : LowAxiomsWeak R) (p : ℝ) : IsWeakEquiv (valueChance R p) where
  sure x := by
    rw [valueChance, afterWait, map_pure]
    exact h.sure_zero p x
  mono ρ hρ x y hxy α hα := by
    have hI : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
    have e : ∀ z : ℝ, afterWait (0 : D) (α • Meas.pure z + (1 - α) • ρ) =
        (1 - α) • afterWait (0 : D) ρ + α • Meas.pure ((0 : D), z) := fun z => by
      rw [afterWait, map_mixture, map_pure, add_comm]
      rfl
    have hl : ∀ z : ℝ, IsMoveLaw
        ((1 - α) • afterWait (0 : D) ρ + α • Meas.pure ((0 : D), z)) := fun z => by
      rw [← e]
      exact isMoveLaw_afterWait le_rfl (isProb_mixture (Meas.isProb_pure z) hρ hI)
    have := h.later p ((1 - α) • afterWait (0 : D) ρ) α 0 x y hα.1 hxy (hl x) (hl y)
    rwa [← e, ← e] at this
  subst ℓ₁ ℓ₂ ρ h₁ h₂ hρ α hα e := by
    have hI : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
    have key : ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → valueChance R p (α • ℓ + (1 - α) • ρ) =
        valueChance R p (α • Meas.pure (valueChance R p ℓ) +
          (1 - α) • Meas.pure (valueChance R p ρ)) := fun ℓ hℓ => by
      have e := h.cut.twoChances p (α • Meas.pure ℓ + (1 - α) • Meas.pure ρ)
        (isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) hI) fun μ hμ => by
          rcases eq_or_eq_of_mem_support hμ with rfl | rfl
          · exact hℓ
          · exact hρ
      rw [map_mixture, map_pure, map_pure] at e
      rw [← e]
      congr 1
      show _ = Meas.expect (α • Meas.pure ℓ + (1 - α) • Meas.pure ρ) id
      rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
        Meas.expect_pure]
      rfl
    rw [key ℓ₁ h₁, key ℓ₂ h₂, e]
  shift ℓ hℓ t := by
    have e := h.shift p t (afterWait 0 ℓ) (isMoveLaw_afterWait le_rfl hℓ)
    rw [afterWait, Meas.map_map] at e
    rw [h.noTime p (p + t) _ (hℓ.map _), valueChance, afterWait, Meas.map_map]
    exact e

end LowAxiomsWeak

/-! ### The effect of time -/

/-- **An effect of time**: during the wait `d` the distance `u` between the later value and the
present power becomes `g d u`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `g`: the effect

The result is a proposition, the conjunction of the fields. -/
structure IsPull (g : D → ℝ → ℝ) : Prop where
  /-- no wait, no effect -/
  zero : ∀ u, g 0 u = u
  /-- two waits in a row have their effects in a row -/
  add : ∀ d d', 0 ≤ d → 0 ≤ d' → ∀ u, g (d + d') u = g d (g d' u)
  /-- a greater distance does not become the smaller one -/
  mono : ∀ d, 0 ≤ d → Monotone (g d)
  /-- distances do not grow -/
  slow : ∀ d, 0 ≤ d → Monotone fun u => u - g d u
  /-- no distance stays no distance -/
  rest : ∀ d, 0 ≤ d → g d 0 = 0

/-- **The effect of time and chance may be exchanged.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `m`: the way to sum up chance
* `g`: the effect of time

The result is a proposition: `m` of the changed law is the changed `m`. -/
def KeepsPull (m : Meas ℝ ℝ → ℝ) (g : D → ℝ → ℝ) : Prop :=
  ∀ d, 0 ≤ d → ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → m (ℓ.map (g d)) = g d (m ℓ)

/-- **The rule of a way to sum up chance and an effect of time.**

* `D`: the durations (implicit)
* `m`: the way to sum up chance
* `g`: the effect of time

The result is a rule for one move: `m` of `P + g_D(L′ − P)`. -/
noncomputable def pullRule (m : Meas ℝ ℝ → ℝ) (g : D → ℝ → ℝ) : MoveRule D := fun p lam =>
  m (lam.map fun n => p + g n.1 (n.2 - p))

omit [AddCommMonoid D] [PartialOrder D] in
/-- a sure move under such a rule.

* `D`: the durations (implicit)
* `m`: the way to sum up chance (implicit)
* `hm`: it is a weak certainty equivalent
* `g`: the effect of time
* `p`, `d`, `x`: the present power, the wait and the later value

The result is `p + g d (x − p)`. -/
theorem valueSure_pullRule {m : Meas ℝ ℝ → ℝ} (hm : IsWeakEquiv m) (g : D → ℝ → ℝ) (p : ℝ) (d : D)
    (x : ℝ) : valueSure (pullRule m g) p d x = p + g d (x - p) := by
  rw [valueSure, pullRule, map_pure, hm.sure]

omit [AddCommMonoid D] [PartialOrder D] in
/-- the distances from the present power, in place of the values.

* `D`: the durations (implicit)
* `m`: the way to sum up chance (implicit)
* `hm`: it is a weak certainty equivalent
* `g`: the effect of time
* `p`: the present power
* `lam`: the law of the move (implicit)
* `hlam`: it is a probability

The result is `pullRule m g p lam = m (g_D(L′ − P)) + p`. -/
theorem pullRule_eq {m : Meas ℝ ℝ → ℝ} (hm : IsWeakEquiv m) (g : D → ℝ → ℝ) (p : ℝ)
    {lam : Meas ℝ (D × ℝ)} (hlam : lam.IsProb) :
    pullRule m g p lam = m (lam.map fun n => g n.1 (n.2 - p)) + p := by
  rw [← hm.shift _ (hlam.map _), Meas.map_map, pullRule]
  simp only [Function.comp_def, add_comm p]

/-- a better end on a part that need not be a mixture.

* `m`: the way to sum up chance (implicit)
* `hm`: it is a weak certainty equivalent
* `ν`: the rest of the law (implicit)
* `h0`: it is not negative
* `q`: the probability of the end (implicit)
* `hq`: it is positive
* `h1`: all adds up to 1
* `u`, `v`: the two ends (implicit)
* `huv`: the first is not better

The result is the inequality of the two laws. -/
theorem IsWeakEquiv.mono_part {m : Meas ℝ ℝ → ℝ} (hm : IsWeakEquiv m) {ν : Meas ℝ ℝ}
    (h0 : Meas.NonNeg ν) {q : ℝ} (hq : 0 < q) (h1 : Meas.mass ν = 1 - q) {u v : ℝ} (huv : u ≤ v) :
    m (ν + q • Meas.pure u) ≤ m (ν + q • Meas.pure v) := by
  rcases huv.eq_or_lt with rfl | huv
  · exact le_rfl
  have hs : ∑ a ∈ ν.support, ν a = 1 - q := h1
  have hq1 : q ≤ 1 := by
    have := Finset.sum_nonneg fun a (_ : a ∈ ν.support) => h0 a
    linarith
  rcases hq1.eq_or_lt with hq1 | hq1
  · have h2 : ν = 0 := by
      rw [hq1, sub_self, Finset.sum_eq_zero_iff_of_nonneg fun a _ => h0 a] at hs
      refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      exact Finsupp.mem_support_iff.1 ha (hs a ha)
    rw [h2, hq1, zero_add, zero_add, one_smul, one_smul, hm.sure, hm.sure]
    exact huv.le
  · have h2 : (1 - q) ≠ 0 := (sub_pos.2 hq1).ne'
    have h3 : ((1 - q)⁻¹ • ν).IsProb := by
      refine ⟨fun a => mul_nonneg (inv_nonneg.2 (sub_pos.2 hq1).le) (h0 a), ?_⟩
      rw [Meas.mass_eq_expect, Meas.expect_smul, ← Meas.mass_eq_expect, h1, smul_eq_mul,
        inv_mul_cancel₀ h2]
    have e := hm.mono _ h3 u v huv q ⟨hq, hq1⟩
    rwa [smul_smul, mul_inv_cancel₀ h2, one_smul, add_comm, add_comm _ ν] at e

/-- **Each effect of time that may be exchanged with chance gives a rule.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations (implicit)
* `m`: the way to sum up chance (implicit)
* `hm`: it is a weak certainty equivalent
* `g`: the effect of time (implicit)
* `hg`: it meets `IsPull`
* `hk`: it may be exchanged
* `R`: the rule (implicit)
* `hR`: on laws of moves it is that of `m` and `g`

The result is `LowAxiomsWeak R`. -/
theorem lowAxiomsWeak_of_pull [IsOrderedAddMonoid D] {m : Meas ℝ ℝ → ℝ} (hm : IsWeakEquiv m)
    {g : D → ℝ → ℝ} (hg : IsPull g) (hk : KeepsPull m g)
    (hR : ∀ p lam, IsMoveLaw lam → R p lam = pullRule m g p lam) : LowAxiomsWeak R := by
  have sure : ∀ (p : ℝ) (d : D) (x : ℝ), 0 ≤ d → valueSure R p d x = p + g d (x - p) :=
    fun p d x hd => (hR p _ (isMoveLaw_pure hd x)).trans (valueSure_pullRule hm g p d x)
  refine ⟨fun p p' μ hμ => ?_, fun p M hM h => ?_, fun p c lam hlam => ?_,
    fun p ν q d x y hq hxy hx hy => ?_, fun p p' d x hp hd => ?_, fun p d hd => ?_⟩
  · have e : ∀ p, valueChance R p μ = m μ := fun p => by
      rw [valueChance, hR p _ (isMoveLaw_afterWait le_rfl hμ), pullRule, afterWait, Meas.map_map]
      simp only [Function.comp_def, hg.zero, add_sub_cancel]
      exact congrArg m Finsupp.mapDomain_id
    rw [e, e]
  · have hp : (Meas.map (fun n : D × Meas ℝ (D × ℝ) => (n.1, R p n.2)) M).IsProb := hM.map _
    have hl : IsMoveLaw (Meas.map (fun n : D × Meas ℝ (D × ℝ) => (n.1, R p n.2)) M) := by
      refine ⟨hp, fun n hn => ?_⟩
      obtain ⟨n', hn', rfl⟩ := exists_of_mem_support_map hn
      exact (h n' hn').1
    have h2 := isMoveLaw_twoMoves hM h
    rw [hR p _ h2, hR p _ hl, pullRule_eq hm g p h2.prob, pullRule_eq hm g p hp, twoMoves,
      map_bind, Meas.map_map, hm.tower M hM fun n hn => ((h n hn).2.prob.map _).map _]
    refine congrArg (fun z => m z + p) (Finsupp.mapDomain_congr fun n hn => ?_)
    obtain ⟨h3, h4⟩ := h n hn
    show m (Meas.map _ (Meas.map _ n.2)) = g n.1 (R p n.2 - p)
    rw [hR p _ h4, pullRule_eq hm g p h4.prob, add_sub_cancel_right,
      ← hk n.1 h3 _ (h4.prob.map _), Meas.map_map, Meas.map_map]
    refine congrArg m (Finsupp.mapDomain_congr fun k hk' => ?_)
    exact hg.add n.1 k.1 h3 (h4.wait_nonneg k hk') _
  · have hl := hlam.map_value fun n => n.2 + c
    rw [hR _ _ hl, hR p _ hlam, pullRule_eq hm g _ hl.prob, pullRule_eq hm g p hlam.prob,
      Meas.map_map]
    simp only [Function.comp_def, add_sub_add_right_eq_sub]
    ring
  · have hne : (d, y) ≠ (d, x) := fun e => hxy.ne' (Prod.ext_iff.1 e).2
    have hat : ∀ (z : ℝ) (b : D × ℝ), b ≠ (d, z) →
        (ν + q • Meas.pure (d, z) : Meas ℝ (D × ℝ)) b = ν b := fun z b hb => by
      rw [Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_eq_of_ne hb,
        smul_zero, add_zero]
    have h0 : Meas.NonNeg ν := fun b => by
      by_cases hb : b = (d, x)
      · rw [hb, ← hat y _ hne.symm]
        exact hy.prob.1 _
      · rw [← hat x b hb]
        exact hx.prob.1 _
    have hin : (d, x) ∈ (ν + q • Meas.pure (d, x)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, Meas.pure,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
      exact (add_pos_of_nonneg_of_pos (h0 _) hq).ne'
    have hd : 0 ≤ d := hx.wait_nonneg _ hin
    have h1 : Meas.mass ν = 1 - q := by
      have e := hx.prob.2
      rw [Meas.mass_eq_expect, Meas.expect_add, Meas.expect_smul, ← Meas.mass_eq_expect,
        ← Meas.mass_eq_expect, Meas.mass_pure, smul_eq_mul, mul_one] at e
      linarith
    have hf : ∀ z, Meas.map (fun n : D × ℝ => p + g n.1 (n.2 - p)) (ν + q • Meas.pure (d, z)) =
        Meas.map (fun n : D × ℝ => p + g n.1 (n.2 - p)) ν + q • Meas.pure (p + g d (z - p)) :=
      fun z => by
        rw [Meas.map, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
        exact congrArg _ (congrArg _ (map_pure _ _))
    rw [hR p _ hx, hR p _ hy, pullRule, pullRule, hf, hf]
    refine hm.mono_part (fun b => ?_) hq ((Meas.mass_map _ ν).trans h1) ?_
    · rw [Meas.map_eq_bind]
      exact h0.bind (fun _ _ => (Meas.isProb_pure _).1) b
    · have := hg.mono d hd (sub_le_sub_right hxy.le p)
      linarith
  · rw [sure p d x hd.le, sure p' d x hd.le]
    have := hg.slow d hd.le (by linarith : x - p' ≤ x - p)
    simp only at this
    linarith
  · rw [sure p d p hd, sub_self, hg.rest d hd, add_zero]

/-- **Long-term power if more is only never worse, moves with duration**: a rule meets (L1) to (L5)
with the weak form of (L4) if and only if chance is summed up by a weak certainty equivalent `m`
and a wait changes the distance to the present power by an effect of time that may be exchanged
with `m`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `R`: the rule

The result is the equivalence. -/
theorem lowAxiomsWeak_iff [IsOrderedAddMonoid D] (R : MoveRule D) : LowAxiomsWeak R ↔
    ∃ (m : Meas ℝ ℝ → ℝ) (g : D → ℝ → ℝ), IsWeakEquiv m ∧ IsPull g ∧ KeepsPull m g ∧
      ∀ p lam, IsMoveLaw lam → R p lam = pullRule m g p lam := by
  constructor
  · intro h
    refine ⟨valueChance R 0, fun d u => valueSure R 0 d u, h.isWeakEquiv 0,
      ⟨h.sure_zero 0, fun d d' hd hd' u => h.cut.cutWait 0 d d' u hd hd', fun d hd x y hxy => ?_,
        fun d hd x y hxy => ?_, h.steady 0⟩, fun d hd ℓ hℓ => ?_, fun p lam hlam => ?_⟩
    · rcases hxy.eq_or_lt with rfl | hxy
      · exact le_rfl
      · have e : ∀ z, IsMoveLaw (0 + (1 : ℝ) • Meas.pure (d, z)) := fun z => by
          rw [zero_add, one_smul]
          exact isMoveLaw_pure hd z
        have := h.later 0 0 1 d x y one_pos hxy (e x) (e y)
        rwa [zero_add, zero_add, one_smul, one_smul] at this
    · rcases hxy.eq_or_lt with rfl | hxy
      · exact le_rfl
      rcases hd.eq_or_lt with rfl | hd'
      · simp only [h.sure_zero, sub_self, le_refl]
      · have e := h.power (-y) (-x) d 0 (neg_lt_neg hxy) hd'
        rw [valueSure_shift h.shift (-y) hd, valueSure_shift h.shift (-x) hd, zero_sub, zero_sub,
          neg_neg, neg_neg] at e
        simp only
        linarith
    · have e := (h.cut.chanceAfter 0 d ℓ hd hℓ).symm.trans
        (h.cut.chanceBefore 0 _ (isMoveLaw_afterWait hd hℓ))
      rw [afterWait, Meas.map_map] at e
      exact e.symm
    · rw [h.cut.chanceBefore p lam hlam, h.noTime p 0 _ (hlam.prob.map _), pullRule]
      refine congrArg _ (Finsupp.mapDomain_congr fun n hn => ?_)
      rw [valueSure_shift h.shift p (hlam.wait_nonneg n hn), add_comm]
  · rintro ⟨m, g, hm, hg, hk, hR⟩
    exact lowAxiomsWeak_of_pull hm hg hk hR

end WholeLow

end SafeAgents
