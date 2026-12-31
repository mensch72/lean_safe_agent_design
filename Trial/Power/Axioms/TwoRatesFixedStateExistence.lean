import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Trial.Power.Axioms.TwoRatesGeneralHorizonRecursion

/-!
# Existence of least-loss plans with a fixed initial count

The recursive Bellman files characterise a fixed-state optimum but do not
construct one.  Here the coordinates after the horizon are set to zero and the
remaining coordinates are confined to a compact product of intervals.  The
upper endpoints follow from the one-step constraints.  A positive lower
endpoint is obtained from any fixed loss bound, since a count tending to zero
makes its negative power tend to infinity.  The extreme value theorem then
gives a global fixed-state least-loss plan whenever one feasible plan exists.
-/

namespace SafeAgents.TwoRates

open Finset

/-- Discard all coordinates beyond the horizon.  The terminal coordinate is
already zero in a `RoundPlan`, so this changes neither feasibility nor loss. -/
def roundClip (K : ℕ) (V : ℕ → ℝ) : ℕ → ℝ :=
  fun t => if t < K then V t else 0

@[simp] theorem roundClip_of_lt {K t : ℕ} {V : ℕ → ℝ} (ht : t < K) :
    roundClip K V t = V t := by
  simp [roundClip, ht]

@[simp] theorem roundClip_of_not_lt {K t : ℕ} {V : ℕ → ℝ} (ht : ¬t < K) :
    roundClip K V t = 0 := by
  simp [roundClip, ht]

/-- Clipping agrees with the original profile through the terminal date. -/
theorem roundClip_eq_of_le {K : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) {t : ℕ} (ht : t ≤ K) :
    roundClip K V t = V t := by
  by_cases htk : t < K
  · exact roundClip_of_lt htk
  · have hEq : t = K := by omega
    subst t
    rw [roundClip_of_not_lt (by omega), hV.1]

theorem roundLoss_roundClip {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) :
    roundLoss g θ K (roundClip K V) = roundLoss g θ K V := by
  unfold roundLoss
  apply Finset.sum_congr rfl
  intro t ht
  rw [roundClip_of_lt (Finset.mem_range.mp ht)]

theorem roundTotalUse_roundClip {K : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) :
    roundTotalUse a K (roundClip K V) = roundTotalUse a K V := by
  unfold roundTotalUse
  apply Finset.sum_congr rfl
  intro t ht
  have htK := Finset.mem_range.mp ht
  rw [roundClip_eq_of_le hV htK.le,
    roundClip_eq_of_le hV (show t + 1 ≤ K by omega)]

theorem roundPlan_roundClip {K : ℕ} {a R : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V) : RoundPlan K a R (roundClip K V) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro t ht
    simpa only [roundClip_of_lt ht] using hV.2.1 t ht
  · intro t ht
    rw [roundClip_eq_of_le hV ht.le,
      roundClip_eq_of_le hV (show t + 1 ≤ K by omega)]
    exact hV.2.2.1 t ht
  · change roundTotalUse a K (roundClip K V) ≤ R
    rw [roundTotalUse_roundClip hV]
    exact hV.2.2.2

theorem roundPlanFrom_roundClip {K : ℕ} {a R x : ℝ} {V : ℕ → ℝ}
    (hK : 0 < K) (hV : RoundPlanFrom K a R x V) :
    RoundPlanFrom K a R x (roundClip K V) := by
  refine ⟨roundPlan_roundClip hV.1, ?_⟩
  rw [roundClip_of_lt hK, hV.2]

/-- A compact coordinate box for fixed-state plans.  Coordinate zero is pinned
to `x`; positive coordinates before the horizon lie between `δ` and the upper
bound forced by the step constraints; all later coordinates are zero. -/
noncomputable def roundFixedBox (K : ℕ) (a x δ : ℝ) : Set (ℕ → ℝ) :=
  Set.univ.pi fun t =>
    if t = 0 then Set.Icc x x
    else if t < K then Set.Icc δ (x / a ^ t)
    else Set.Icc 0 0

theorem mem_roundFixedBox_iff {K : ℕ} {a x δ : ℝ} {V : ℕ → ℝ} :
    V ∈ roundFixedBox K a x δ ↔ ∀ t, V t ∈
      (if t = 0 then Set.Icc x x
       else if t < K then Set.Icc δ (x / a ^ t)
       else Set.Icc (0 : ℝ) 0) := by
  simp [roundFixedBox, Set.mem_pi]

theorem roundFixedBox_apply_zero {K : ℕ} {a x δ : ℝ} {V : ℕ → ℝ}
    (hV : V ∈ roundFixedBox K a x δ) : V 0 = x := by
  have h := (mem_roundFixedBox_iff.mp hV) 0
  simp only [if_pos rfl, Set.mem_Icc] at h
  exact le_antisymm h.2 h.1

theorem roundFixedBox_lower {K : ℕ} {a x δ : ℝ} {V : ℕ → ℝ}
    (hV : V ∈ roundFixedBox K a x δ) {t : ℕ} (ht0 : t ≠ 0) (ht : t < K) :
    δ ≤ V t := by
  have h := (mem_roundFixedBox_iff.mp hV) t
  simp only [if_neg ht0, if_pos ht, Set.mem_Icc] at h
  exact h.1

theorem roundFixedBox_upper {K : ℕ} {a x δ : ℝ} {V : ℕ → ℝ}
    (hV : V ∈ roundFixedBox K a x δ) {t : ℕ} (ht0 : t ≠ 0) (ht : t < K) :
    V t ≤ x / a ^ t := by
  have h := (mem_roundFixedBox_iff.mp hV) t
  simp only [if_neg ht0, if_pos ht, Set.mem_Icc] at h
  exact h.2

theorem roundFixedBox_eq_zero_of_ge {K : ℕ} {a x δ : ℝ} {V : ℕ → ℝ}
    (hV : V ∈ roundFixedBox K a x δ) {t : ℕ} (ht0 : t ≠ 0) (ht : K ≤ t) :
    V t = 0 := by
  have h := (mem_roundFixedBox_iff.mp hV) t
  simp only [if_neg ht0, if_neg (not_lt.mpr ht), Set.mem_Icc] at h
  exact le_antisymm h.2 h.1

theorem isCompact_roundFixedBox (K : ℕ) (a x δ : ℝ) :
    IsCompact (roundFixedBox K a x δ) := by
  unfold roundFixedBox
  apply isCompact_univ_pi
  intro t
  by_cases ht0 : t = 0
  · subst t
    simp [isCompact_Icc]
  · by_cases ht : t < K
    · simp [ht0, ht, isCompact_Icc]
    · simp [ht0, ht, isCompact_Icc]

/-- The one-step inequalities, indexed by a finite type so that closedness is
immediate. -/
def roundStepConstraints (K : ℕ) (a : ℝ) : Set (ℕ → ℝ) :=
  ⋂ t : Fin K, {V : ℕ → ℝ | a * V (t.1 + 1) ≤ V t.1}

theorem mem_roundStepConstraints_iff {K : ℕ} {a : ℝ} {V : ℕ → ℝ} :
    V ∈ roundStepConstraints K a ↔ ∀ t < K, a * V (t + 1) ≤ V t := by
  constructor
  · intro h t ht
    exact Set.mem_iInter.mp h ⟨t, ht⟩
  · intro h
    apply Set.mem_iInter.mpr
    intro t
    exact h t.1 t.2

theorem isClosed_roundStepConstraints (K : ℕ) (a : ℝ) :
    IsClosed (roundStepConstraints K a) := by
  unfold roundStepConstraints
  apply isClosed_iInter
  intro t
  exact isClosed_le (continuous_const.mul (continuous_apply (t.1 + 1)))
    (continuous_apply t.1)

theorem continuous_roundTotalUse (a : ℝ) (K : ℕ) :
    Continuous (fun V : ℕ → ℝ => roundTotalUse a K V) := by
  unfold roundTotalUse
  apply continuous_finsetSum
  intro t _ht
  exact (continuous_apply t).sub (continuous_const.mul (continuous_apply (t + 1)))

/-- The compact constrained set used for the fixed-state extreme-value
argument. -/
noncomputable def roundFixedCompactSet (K : ℕ) (a R x δ : ℝ) : Set (ℕ → ℝ) :=
  roundFixedBox K a x δ ∩
    (roundStepConstraints K a ∩ {V : ℕ → ℝ | roundTotalUse a K V ≤ R})

theorem isCompact_roundFixedCompactSet (K : ℕ) (a R x δ : ℝ) :
    IsCompact (roundFixedCompactSet K a R x δ) := by
  apply (isCompact_roundFixedBox K a x δ).inter_right
  exact (isClosed_roundStepConstraints K a).inter
    (isClosed_le (continuous_roundTotalUse a K) continuous_const)

/-- On a set where all counts in the horizon are positive, the loss is
continuous. -/
theorem continuousOn_roundLoss_of_pos {K : ℕ} {g θ : ℝ} {S : Set (ℕ → ℝ)}
    (hS : ∀ V ∈ S, ∀ t < K, 0 < V t) :
    ContinuousOn (fun V : ℕ → ℝ => roundLoss g θ K V) S := by
  unfold roundLoss
  apply continuousOn_finsetSum
  intro t ht
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.rpow_const (continuous_apply t).continuousOn
  intro V hV
  exact Or.inl (ne_of_gt (hS V hV t (Finset.mem_range.mp ht)))

/-- The step constraints bound every count through the terminal date by the
initial count divided by the corresponding power of `a`. -/
theorem roundPlanFrom_le_div_pow {K : ℕ} {a R x : ℝ} {V : ℕ → ℝ}
    (ha : 0 < a) (hV : RoundPlanFrom K a R x V) :
    ∀ t ≤ K, V t ≤ x / a ^ t := by
  intro t
  induction t with
  | zero =>
      intro _ht
      simp [hV.2]
  | succ t ih =>
      intro ht
      have htK : t < K := by omega
      have hstep := hV.1.2.2.1 t htK
      have hprev := ih (by omega)
      apply (le_div_iff₀ (pow_pos ha (t + 1))).2
      calc
        V (t + 1) * a ^ (t + 1) = (a * V (t + 1)) * a ^ t := by
          rw [pow_succ]
          ring
        _ ≤ (x / a ^ t) * a ^ t :=
          mul_le_mul_of_nonneg_right (hstep.trans hprev) (pow_nonneg ha.le t)
        _ = x := by field_simp [ha.ne']

/-- A positive lower count floor associated with a loss bound `L`.  If one
loss term is at most `L`, then its count is strictly above this floor. -/
noncomputable def roundLossFloor (g θ L : ℝ) (K : ℕ) : ℝ :=
  ((L + 1) / g ^ K) ^ (-(1 / θ))

theorem roundLossFloor_pos {g θ L : ℝ} {K : ℕ}
    (hg : 0 < g) (hL : 0 ≤ L) : 0 < roundLossFloor g θ L K := by
  apply Real.rpow_pos_of_pos
  exact div_pos (by linarith) (pow_pos hg K)

theorem roundLossFloor_rpow_neg {g θ L : ℝ} {K : ℕ}
    (hg : 0 < g) (hθ : 0 < θ) (hL : 0 ≤ L) :
    roundLossFloor g θ L K ^ (-θ) = (L + 1) / g ^ K := by
  unfold roundLossFloor
  rw [← Real.rpow_mul (show 0 ≤ (L + 1) / g ^ K by positivity)]
  rw [show -(1 / θ) * (-θ) = 1 by field_simp [hθ.ne'], Real.rpow_one]

theorem roundLossFloor_lt_of_term_le {K t : ℕ} {g θ L y : ℝ}
    (hg : 0 < g) (hg1 : g ≤ 1) (hθ : 0 < θ) (hL : 0 ≤ L)
    (ht : t < K) (hy : 0 < y) (hterm : g ^ t * y ^ (-θ) ≤ L) :
    roundLossFloor g θ L K < y := by
  have hgpow : g ^ K ≤ g ^ t :=
    pow_le_pow_of_le_one hg.le hg1 (Nat.le_of_lt ht)
  have hyPow : 0 < y ^ (-θ) := Real.rpow_pos_of_pos hy _
  have hsmall : g ^ K * y ^ (-θ) < L + 1 := by
    calc
      g ^ K * y ^ (-θ) ≤ g ^ t * y ^ (-θ) :=
        mul_le_mul_of_nonneg_right hgpow hyPow.le
      _ ≤ L := hterm
      _ < L + 1 := by linarith
  have hyLt : y ^ (-θ) < (L + 1) / g ^ K := by
    apply (lt_div_iff₀ (pow_pos hg K)).2
    simpa [mul_comm] using hsmall
  by_contra hnot
  have hle : y ≤ roundLossFloor g θ L K := le_of_not_gt hnot
  have hreverse := Real.rpow_le_rpow_of_nonpos hy hle
    (show -θ ≤ 0 by linarith)
  rw [roundLossFloor_rpow_neg hg hθ hL] at hreverse
  linarith

/-- Every summand of a feasible loss is bounded by the whole loss. -/
theorem roundLoss_term_le_roundLoss {K t : ℕ} {g θ : ℝ} {V : ℕ → ℝ}
    (hg : 0 < g) (hV : ∀ j < K, 0 < V j) (ht : t < K) :
    g ^ t * V t ^ (-θ) ≤ roundLoss g θ K V := by
  unfold roundLoss
  refine Finset.single_le_sum (f := fun j => g ^ j * V j ^ (-θ))
    (s := Finset.range K) ?_ (Finset.mem_range.mpr ht)
  intro j hj
  exact mul_nonneg (pow_nonneg hg.le j)
    (Real.rpow_pos_of_pos (hV j (Finset.mem_range.mp hj)) _).le

/-- **Fixed-state existence on a positive horizon.**  One feasible plan is
enough: its loss supplies a compact sublevel box, and the extreme value theorem
constructs a plan least-loss among all plans with the same initial count. -/
theorem exists_roundLeastLossFrom_of_feasible_pos
    {K : ℕ} {a R x g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hx : 0 < x) (hK : 0 < K)
    {U : ℕ → ℝ} (hU : RoundPlanFrom K a R x U) :
    ∃ V : ℕ → ℝ, RoundLeastLossFrom K a R x g θ V := by
  let Z : ℕ → ℝ := roundClip K U
  have hZ : RoundPlanFrom K a R x Z := roundPlanFrom_roundClip hK hU
  let L : ℝ := roundLoss g θ K Z
  let δ : ℝ := roundLossFloor g θ L K
  let S : Set (ℕ → ℝ) := roundFixedCompactSet K a R x δ
  have hL : 0 ≤ L := (roundLoss_pos hg hK hZ.1.2.1).le
  have hδ : 0 < δ := by
    dsimp [δ]
    exact roundLossFloor_pos hg hL
  have hZupper : ∀ t ≤ K, Z t ≤ x / a ^ t :=
    roundPlanFrom_le_div_pow ha hZ
  have hZlower : ∀ t < K, δ ≤ Z t := by
    intro t ht
    have hterm := roundLoss_term_le_roundLoss (V := Z) (θ := θ) hg hZ.1.2.1 ht
    have hlt := roundLossFloor_lt_of_term_le (K := K) (t := t) (y := Z t)
      hg hg1.le hθ hL ht (hZ.1.2.1 t ht) hterm
    change roundLossFloor g θ L K ≤ Z t
    exact hlt.le
  have hZS : Z ∈ S := by
    dsimp [S]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_roundFixedBox_iff]
      intro t
      by_cases ht0 : t = 0
      · subst t
        simp [hZ.2]
      · by_cases ht : t < K
        · simp only [if_neg ht0, if_pos ht, Set.mem_Icc]
          exact ⟨hZlower t ht, hZupper t ht.le⟩
        · simp [ht0, ht, Z, roundClip]
    · exact mem_roundStepConstraints_iff.mpr hZ.1.2.2.1
    · exact hZ.1.2.2.2
  have hpos : ∀ V ∈ S, ∀ t < K, 0 < V t := by
    intro V hV t ht
    have hVbox : V ∈ roundFixedBox K a x δ := hV.1
    by_cases ht0 : t = 0
    · subst t
      rw [roundFixedBox_apply_zero hVbox]
      exact hx
    · exact hδ.trans_le (roundFixedBox_lower hVbox ht0 ht)
  have hcont : ContinuousOn (fun V : ℕ → ℝ => roundLoss g θ K V) S :=
    continuousOn_roundLoss_of_pos hpos
  have hcompact : IsCompact S := by
    dsimp [S]
    exact isCompact_roundFixedCompactSet K a R x δ
  obtain ⟨V, hVS, hVmin⟩ := hcompact.exists_isMinOn ⟨Z, hZS⟩ hcont
  have hVbox : V ∈ roundFixedBox K a x δ := hVS.1
  have hV0 : V 0 = x := roundFixedBox_apply_zero hVbox
  have hVend : V K = 0 :=
    roundFixedBox_eq_zero_of_ge hVbox (by omega) (le_refl K)
  have hVsteps : ∀ t < K, a * V (t + 1) ≤ V t :=
    mem_roundStepConstraints_iff.mp hVS.2.1
  have hVplan : RoundPlanFrom K a R x V := by
    refine ⟨⟨hVend, hpos V hVS, hVsteps, hVS.2.2⟩, hV0⟩
  have hVU : roundLoss g θ K V ≤ L := by
    exact (isMinOn_iff.mp hVmin) Z hZS
  refine ⟨V, hVplan, ?_⟩
  intro W hW
  let Q : ℕ → ℝ := roundClip K W
  have hQ : RoundPlanFrom K a R x Q := roundPlanFrom_roundClip hK hW
  have hQloss : roundLoss g θ K Q = roundLoss g θ K W := by
    dsimp [Q]
    exact roundLoss_roundClip hW.1
  by_cases hLW : L ≤ roundLoss g θ K W
  · exact hVU.trans hLW
  · have hWL : roundLoss g θ K W ≤ L := le_of_not_ge hLW
    have hQupper : ∀ t ≤ K, Q t ≤ x / a ^ t :=
      roundPlanFrom_le_div_pow ha hQ
    have hQlower : ∀ t < K, δ ≤ Q t := by
      intro t ht
      have hterm := roundLoss_term_le_roundLoss (V := Q) (θ := θ) hg hQ.1.2.1 ht
      rw [hQloss] at hterm
      have htermL : g ^ t * Q t ^ (-θ) ≤ L := hterm.trans hWL
      have hlt := roundLossFloor_lt_of_term_le (K := K) (t := t) (y := Q t)
        hg hg1.le hθ hL ht (hQ.1.2.1 t ht) htermL
      change roundLossFloor g θ L K ≤ Q t
      exact hlt.le
    have hQS : Q ∈ S := by
      dsimp [S]
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_roundFixedBox_iff]
        intro t
        by_cases ht0 : t = 0
        · subst t
          simp [hQ.2]
        · by_cases ht : t < K
          · simp only [if_neg ht0, if_pos ht, Set.mem_Icc]
            exact ⟨hQlower t ht, hQupper t ht.le⟩
          · simp [ht0, ht, Q, roundClip]
      · exact mem_roundStepConstraints_iff.mpr hQ.1.2.2.1
      · exact hQ.1.2.2.2
    have hmin := (isMinOn_iff.mp hVmin) Q hQS
    rwa [hQloss] at hmin

/-- Existence on an arbitrary finite horizon, including the trivial zero
horizon, from one feasible fixed-state plan. -/
theorem exists_roundLeastLossFrom_of_feasible
    {K : ℕ} {a R x g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) {U : ℕ → ℝ} (hU : RoundPlanFrom K a R x U) :
    ∃ V : ℕ → ℝ, RoundLeastLossFrom K a R x g θ V := by
  cases K with
  | zero =>
      refine ⟨U, hU, ?_⟩
      intro W _hW
      simp [roundLoss]
  | succ K =>
      have hx : 0 < x := by
        rw [← hU.2]
        exact hU.1.2.1 0 (Nat.succ_pos K)
      exact exists_roundLeastLossFrom_of_feasible_pos
        ha hg hg1 hθ hx (Nat.succ_pos K) hU

/-- The zero-horizon fixed-state problem is feasible exactly when its initial
count is zero and the stock is nonnegative; every feasible plan has loss zero. -/
theorem exists_roundLeastLossFrom_zero (a R g θ : ℝ) (hR : 0 ≤ R) :
    ∃ V : ℕ → ℝ, RoundLeastLossFrom 0 a R 0 g θ V := by
  let V : ℕ → ℝ := fun _ => 0
  have hV : RoundPlanFrom 0 a R 0 V := by
    refine ⟨⟨rfl, ?_, ?_, ?_⟩, rfl⟩
    · intro t ht
      omega
    · intro t ht
      omega
    · simpa [roundTotalUse] using hR
  refine ⟨V, hV, ?_⟩
  intro W _hW
  simp [roundLoss]

/-- The profile equal to `x` before the horizon and zero afterwards. -/
noncomputable def roundConstantPlan (K : ℕ) (x : ℝ) : ℕ → ℝ :=
  fun t => if t < K then x else 0

/-- A large enough stock makes the constant profile feasible.  The bound
`(K : ℝ) * x ≤ R` is deliberately simple; each date uses at most `x`. -/
theorem roundPlan_roundConstantPlan {K : ℕ} {a R x : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 < x) (hR : (K : ℝ) * x ≤ R) :
    RoundPlan K a R (roundConstantPlan K x) := by
  refine ⟨by simp [roundConstantPlan], ?_, ?_, ?_⟩
  · intro t ht
    simp [roundConstantPlan, ht, hx]
  · intro t ht
    by_cases hnext : t + 1 < K
    · simp only [roundConstantPlan, if_pos ht, if_pos hnext]
      simpa using mul_le_mul_of_nonneg_right ha1 hx.le
    · simp [roundConstantPlan, ht, hnext, hx.le]
  · change roundTotalUse a K (roundConstantPlan K x) ≤ R
    unfold roundTotalUse
    calc
      (∑ t ∈ Finset.range K,
          (roundConstantPlan K x t - a * roundConstantPlan K x (t + 1))) ≤
          ∑ _t ∈ Finset.range K, x := by
        apply Finset.sum_le_sum
        intro t ht
        have htK := Finset.mem_range.mp ht
        by_cases hnext : t + 1 < K
        · simp only [roundConstantPlan, if_pos htK, if_pos hnext]
          have hax : 0 ≤ a * x := mul_nonneg ha hx.le
          linarith
        · simp [roundConstantPlan, htK, hnext]
      _ = (K : ℝ) * x := by simp [nsmul_eq_mul]
      _ ≤ R := hR

/-- **Explicit feasible-state hypothesis and existence.**  For positive
`0 < a ≤ 1`, `0 < g < 1`, `θ > 0`, initial count `x > 0` and a positive
horizon, stock at least `(K : ℝ) * x` guarantees a fixed-state least-loss plan. -/
theorem exists_roundLeastLossFrom_of_large_stock
    {K : ℕ} {a R x g θ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hx : 0 < x) (hK : 0 < K)
    (hR : (K : ℝ) * x ≤ R) :
    ∃ V : ℕ → ℝ, RoundLeastLossFrom K a R x g θ V := by
  apply exists_roundLeastLossFrom_of_feasible_pos
    ha hg hg1 hθ hx hK (U := roundConstantPlan K x)
  refine ⟨roundPlan_roundConstantPlan ha.le ha1 hx hR, ?_⟩
  simp [roundConstantPlan, hK]

/-- **Existence of the recursive Bellman certificate.**  This supplies the
construction missing from the characterisation in
`TwoRatesGeneralHorizonRecursion`: every feasible fixed-state problem with
`0 < a`, `0 < g < 1` and `θ > 0` has a recursively certified optimum. -/
theorem exists_roundBellmanFrom_of_feasible
    {K : ℕ} {a R x g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) {U : ℕ → ℝ} (hU : RoundPlanFrom K a R x U) :
    ∃ V : ℕ → ℝ, RoundBellmanFrom K a R x g θ V := by
  obtain ⟨V, hV⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hU
  exact ⟨V, (roundBellmanFrom_iff_leastLossFrom hg K).2 hV⟩

end SafeAgents.TwoRates
