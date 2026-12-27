import Trial.Power.RefineRandom

/-!
# The mean count over the random refinements

The axiom (GR) of the public note speaks of the *expected* count of the refined model. Here the
expectation is taken over a model that is drawn (`Trial/Power/RefineRandom.lean`), with a fixed
number `n` of micro-landings.

* **One model** (`WayModel.integral_count_micro`): if the draws at different states are independent,
  the mean of the refined counts is the count with the expected terms (`microTerm` of
  `Trial/Power/CompoundGeneric.lean`). This replaces the argument by hand that was there.
* **A hierarchy**, in which a state of a fine model can be met in several situations: `splitCount`
  splits every landing anew in every situation. Its mean is the count with the expected terms
  (`integral_splitCount`), and so the count of the hierarchy with the unit of volume
  `p₀ · grFactor ζ ν ^ (1/(ζ−1))` (`integral_splitCount_unit`). If the shares depend on the state
  only, `splitCount` is the count of `Hierarchy.micro` (`count_micro_eq_splitCount`).
* **One draw for all landings** (`shared_draw`): then no unit of volume gives the mean count, unless
  the factor of the split is almost surely a constant: two moves in a row give the square of the
  factor, and the mean of a square is not the square of the mean. For the limit of many
  micro-landings this does not matter, because there the factor of almost every draw is the same.
-/

open MeasureTheory ProbabilityTheory

namespace SafeAgents

variable {D H A Ar : Type}

/-! ### The mean contribution of a waypoint -/

/-- The contribution of the micro-landings is a measurable function of the shares.

* `n`: the number of micro-landings (implicit)
* `ζ`, `w`, `q`: the exponent, the volume and the probability

The result is a proposition. -/
theorem measurable_shareTerm {n : ℕ} (ζ w q : ℝ) :
    Measurable fun P : Fin n → ℝ => shareTerm ζ P w q := by
  unfold shareTerm termReal
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  have h : Measurable fun P : Fin n → ℝ => P j := measurable_pi_apply j
  exact ((h.const_mul q).pow_const ζ).const_mul _

/-- The contribution of the micro-landings has a bound that does not depend on the shares.

* `n`: the number of micro-landings (implicit)
* `P`, `h0`, `h1`: the shares, which are probabilities (`P` implicit)
* `ζ`, `hζ`: the exponent, not negative (`ζ` implicit)
* `w`, `q`: the volume and the probability

The result is an inequality. -/
theorem norm_shareTerm_le {n : ℕ} {P : Fin n → ℝ} (h0 : ∀ j, 0 ≤ P j) (h1 : ∑ j, P j = 1) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (w q : ℝ) :
    ‖shareTerm ζ P w q‖ ≤ ∑ _j : Fin n, |(w * (1 / n)) ^ (1 - ζ)| * |q| ^ ζ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hj : P j ≤ 1 := h1 ▸ Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ j)
  show |(w * (1 / n)) ^ (1 - ζ) * (q * P j) ^ ζ| ≤ _
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((Real.abs_rpow_le_abs_rpow _ _).trans ?_) (abs_nonneg _)
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hζ
  rw [abs_mul, abs_of_nonneg (h0 j)]
  exact mul_le_of_le_one_right (abs_nonneg q) hj

/-- **The mean contribution of a waypoint** whose shares are drawn by the law `ν`.

* `n`: the number of micro-landings (implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the chances (implicit)
* `ν`, `hν`: the law of the shares, which are probabilities (`ν` implicit)
* `P`, `hP`, `hlaw`: the drawn shares, measurable, with the law `ν` (`P` implicit)
* `ζ`, `hζ`: the exponent, not negative (`ζ` implicit)
* `w`, `q`: the volume and the probability

The result has two parts: the contribution has a mean, and it is `microTerm ζ ν w q`. -/
theorem integral_shareTerm {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure (Fin n → ℝ)}
    (hν : ∀ᵐ P ∂ν, (∀ j, 0 ≤ P j) ∧ ∑ j, P j = 1) {P : Ω → Fin n → ℝ} (hP : AEMeasurable P μ)
    (hlaw : μ.map P = ν) {ζ : ℝ} (hζ : 0 ≤ ζ) (w q : ℝ) :
    Integrable (fun ω => shareTerm ζ (P ω) w q) μ ∧
      ∫ ω, shareTerm ζ (P ω) w q ∂μ = microTerm ζ ν w q := by
  have hprob : IsProbabilityMeasure ν :=
    hlaw ▸ (Measure.isProbabilityMeasure_map_iff hP).2 inferInstance
  have hI : Integrable (fun P : Fin n → ℝ => shareTerm ζ P w q) ν :=
    Integrable.of_bound (measurable_shareTerm ζ w q).aestronglyMeasurable _
      (hν.mono fun P hP => norm_shareTerm_le hP.1 hP.2 hζ w q)
  constructor
  · have h := hI
    rw [← hlaw] at h
    exact h.comp_aemeasurable hP
  · show _ = ∫ P, shareTerm ζ P w q ∂ν
    rw [← hlaw, integral_map hP (measurable_shareTerm ζ w q).aestronglyMeasurable]

/-! ### One model -/

namespace WayModel

variable {X : Type} {M : WayModel ℝ D H A Ar X}

/-- The recursion of the count of one human in one model, with a coefficient for each waypoint of
each state.

* `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `M`: the model
* `Vbar`, `h`: the values at the terminal states and the human

The result is a recursion on the states. -/
noncomputable def drawnRec (M : WayModel ℝ D H A Ar X) (Vbar : H → X → ℝ) (h : H) :
    DrawnRec X (X × (Option A × X)) where
  rank := M.rank
  const := M.countConst (Vbar h)
  base _ := 0
  moves x := if M.terminal x then ∅ else
    (M.ways h x).map ⟨fun y => (x, y), fun a b hab => by simpa using hab⟩
  dst j := j.2.2

/-- Every step of this recursion lowers the rank.

* `D`, `H`, `A`, `Ar`, `X`, `M`: the model (implicit)
* `hM`: its moves lower the rank
* `Vbar`, `h`: the values at the terminal states and the human

The result is `(M.drawnRec Vbar h).Ok`. -/
theorem drawnRec_ok (hM : M.RankLaw) (Vbar : H → X → ℝ) (h : H) : (M.drawnRec Vbar h).Ok where
  base_lt _ _ hy := absurd hy (by simp [drawnRec])
  dst_lt x j hj := by
    change j ∈ (if M.terminal x then ∅ else _) at hj
    split_ifs at hj with ht
    · simp at hj
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hj
      exact hM x (by simpa using ht) h y hy

/-- The rows of this recursion.

* `D`, `H`, `A`, `Ar`, `X`, `M`: the model (implicit)
* `Vbar`, `h`: the values at the terminal states and the human
* `t`: the coefficients
* `x`: a state

The result is the sum over the waypoints, and 0 at a terminal state. -/
theorem drawnRec_kern (Vbar : H → X → ℝ) (h : H) (t : X × (Option A × X) → ℝ) (x : X) :
    (M.drawnRec Vbar h).kern t x =
      if M.terminal x then 0 else ∑ y ∈ M.ways h x, t (x, y) • Meas.pure y.2 := by
  show 0 + ∑ j ∈ (if M.terminal x then ∅ else _), _ = _
  rw [zero_add]
  split_ifs
  · exact Finset.sum_empty
  · rw [Finset.sum_map]
    rfl

/-- The count is a value of this recursion.

* `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `M`: the model
* `T`, `p₀`, `disc`: the term, the unit of volume and the discount
* `Vbar`, `h`: the values at the terminal states and the human

The result is an equality of functions. -/
theorem count_eq_drawn (M : WayModel ℝ D H A Ar X) (T : ℝ → ℝ → ℝ) (p₀ : ℝ) (disc : D → ℝ)
    (Vbar : H → X → ℝ) (h : H) : M.count T p₀ disc Vbar h =
      (M.drawnRec Vbar h).value fun j => T (M.wayW h j.2 / p₀) (M.aimQ disc h j.1 j.2) := by
  have e : M.countKern T p₀ disc h = (M.drawnRec Vbar h).kern fun j =>
      T (M.wayW h j.2 / p₀) (M.aimQ disc h j.1 j.2) := by
    funext x
    rw [drawnRec_kern]
    rfl
  unfold count
  rw [e]
  rfl

/-- **The count of the refined model** is the value of the same recursion, with the contributions
of the micro-landings of each waypoint as coefficients.

* `D`, `H`, `A`, `Ar`, `X`, `M`: the model (implicit)
* `hM`: its moves lower the rank
* `n`: the number of micro-landings
* `P`: the shares
* `ζ`, `p₀`, `disc`: the exponent, the unit of volume and the discount
* `Vbar`, `h`: the values at the terminal states, which do not read the labels, and the human
* `z`: a state with a label

The result is an equality. -/
theorem count_micro (hM : M.RankLaw) (n : ℕ) (P : X → X → Fin n → ℝ) (ζ p₀ : ℝ) (disc : D → ℝ)
    (Vbar : H → X → ℝ) (h : H) (z : X × Fin n) :
    (M.micro n P).count (termReal ζ) p₀ disc (fun h z => Vbar h z.1) h z =
      (M.drawnRec Vbar h).value (fun j => shareTerm ζ (P j.1 j.2.2) (M.wayW h j.2 / p₀)
        (M.aimQ disc h j.1 j.2)) z.1 := by
  have hM' : (M.micro n P).RankLaw := fun z ht h y hy => by
    obtain ⟨⟨y₀, j⟩, hy₀, rfl⟩ := Finset.mem_map.1 hy
    exact hM z.1 ht h y₀ (Finset.mem_product.1 hy₀).1
  refine congrFun (linSolve_lump (c' := M.countConst (Vbar h)) Prod.fst
    (countKern_rankDecreasing hM' _ _ _ _)
    (DrawnRec.rankDecreasing (drawnRec_ok hM Vbar h) _) fun z => ?_) z
  obtain ⟨x, k⟩ := z
  rw [drawnRec_kern]
  show Meas.map Prod.fst (if M.terminal x then 0 else _) = if M.terminal x then 0 else _
  split_ifs
  · simp [Meas.map]
  · show Meas.map Prod.fst (∑ y ∈ (M.micro n P).ways h (x, k), _) = _
    rw [Meas.map, Finsupp.mapDomain_finsetSum]
    show ∑ y ∈ (M.ways h x ×ˢ Finset.univ).map _, _ = _
    rw [Finset.sum_map, Finset.sum_product]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [shareTerm, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.mapDomain_smul]
    have e1 : (M.micro n P).wayTerm (termReal ζ) p₀ disc h (x, k) (y.1, (y.2, j)) =
        termReal ζ (M.wayW h y / p₀ * (1 / n)) (M.aimQ disc h x y * P x y.2 j) := by
      show termReal ζ (y.1.elim 1 (M.actW h) * (M.stateW y.2 * (1 / n)) / p₀)
        (Meas.expect (P x y.2 j • M.aimLaw h x (y.1, y.2)) disc) = _
      rw [Meas.expect_smul, smul_eq_mul, mul_comm (P x y.2 j)]
      congr 1
      show _ = y.1.elim 1 (M.actW h) * M.stateW y.2 / p₀ * (1 / n)
      ring
    exact congrArg₂ (· • ·) e1 Finsupp.mapDomain_single

/-- **The mean count of a randomly refined model.** Nature splits every landing into `n`
micro-landings between which nobody can steer; the shares have the same law `ν` everywhere, and the
draws at different states are independent. Then the mean of the count of the refined model is the
count of the coarse model with the mean contributions as terms.

* `D`, `H`, `A`, `Ar`, `X`, `M`: the model (implicit)
* `hM`: its moves lower the rank
* `Ω`, `mΩ`, `μ`, `[IsProbabilityMeasure μ]`: the chances (the first three implicit)
* `m`, `hm`, `hind`: what is drawn at each state, independent between states (`m` implicit)
* `n`: the number of micro-landings (implicit)
* `ν`, `hν`: the law of the shares, which are probabilities (`ν` implicit)
* `P`, `hP`, `hlaw`: the drawn shares; those at `x` are drawn at `x`, and all have the law `ν` (`P`
  implicit)
* `ζ`, `hζ`: the exponent, not negative (`ζ` implicit)
* `p₀`, `disc`, `Vbar`, `h`: the unit of volume, the discount, the values at the terminal states and
  the human
* `z`: a state with a label

The result is an equality. -/
theorem integral_count_micro (hM : M.RankLaw) {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : X → MeasurableSpace Ω} (hm : ∀ x, m x ≤ mΩ) (hind : iIndep m μ)
    {n : ℕ} {ν : Measure (Fin n → ℝ)} (hν : ∀ᵐ P ∂ν, (∀ j, 0 ≤ P j) ∧ ∑ j, P j = 1)
    {P : X → X → Ω → Fin n → ℝ} (hP : ∀ x x', Measurable[m x] (P x x'))
    (hlaw : ∀ x x', μ.map (P x x') = ν) {ζ : ℝ} (hζ : 0 ≤ ζ) (p₀ : ℝ) (disc : D → ℝ)
    (Vbar : H → X → ℝ) (h : H) (z : X × Fin n) :
    ∫ ω, (M.micro n fun x x' => P x x' ω).count (termReal ζ) p₀ disc
        (fun h z => Vbar h z.1) h z ∂μ =
      M.count (microTerm ζ ν) p₀ disc Vbar h z.1 := by
  have hP' : ∀ x x', AEMeasurable (P x x') μ := fun x x' =>
    ((hP x x').mono (hm x) le_rfl).aemeasurable
  simp only [count_micro hM]
  rw [(DrawnRec.integral_value (drawnRec_ok hM Vbar h) hm hind (t := fun j ω =>
    shareTerm ζ (P j.1 j.2.2 ω) (M.wayW h j.2 / p₀) (M.aimQ disc h j.1 j.2)) ?_ ?_ z.1).2.2,
    count_eq_drawn]
  · simp only [(integral_shareTerm hν (hP' _ _) (hlaw _ _) hζ _ _).2]
  · intro x j hj
    have hjx : j.1 = x := by
      change j ∈ (if M.terminal x then ∅ else _) at hj
      split_ifs at hj
      · simp at hj
      · obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hj
        rfl
    rw [← hjx]
    exact (measurable_shareTerm ζ _ _).comp (hP j.1 j.2.2)
  · exact fun x j _ => (integral_shareTerm hν (hP' _ _) (hlaw _ _) hζ _ _).1

end WayModel

/-- **The factor of a random split is positive**, for an exponent that is not negative.

* `n`: the number of micro-landings (implicit)
* `ν`, `[IsProbabilityMeasure ν]`, `hν`: the law of the shares, which are probabilities (`ν`
  implicit)
* `ζ`, `hζ`: the exponent, not negative (`ζ` implicit)

The result is `0 < grFactor ζ ν`. -/
theorem grFactor_pos {n : ℕ} {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ P ∂ν, (∀ j, 0 ≤ P j) ∧ ∑ j, P j = 1) {ζ : ℝ} (hζ : 0 ≤ ζ) : 0 < grFactor ζ ν := by
  have hI := (integral_shareTerm hν aemeasurable_id Measure.map_id hζ 1 1).1
  have e : ∀ P : Fin n → ℝ, shareTerm ζ P 1 1 = ∑ j, (1 / n : ℝ) ^ (1 - ζ) * P j ^ ζ := fun P => by
    unfold shareTerm termReal
    simp only [one_mul]
  simp only [id, e] at hI
  refine integral_pos_of_pos (hν.mono fun P hP => ?_) hI
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hP.2.trans_ne one_ne_zero)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos j)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (hP.1 i) _)) ⟨j, Finset.mem_univ j, mul_pos
      (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (lt_of_le_of_ne (hP.1 j) (Ne.symm hj)) _)⟩

/-! ### A hierarchy -/

namespace Hierarchy

variable {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ D H A Ar ι St}

/-- **The count of a hierarchy in which every landing is split at every visit**: the landing `y` of
a move from the situation `s` consists of `n` micro-landings with the shares `P (s, y)`. If the
shares depend on the landing in its model only, this is the count of the refined hierarchy
`Hy.micro n P` (`count_micro`). Here a model that is entered twice may be split differently the
second time.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `n`: the number of micro-landings (implicit)
* `P`: the shares for each waypoint of each situation
* `ζ`, `p₀`, `disc`: the exponent, the unit of volume and the discount
* `Vbar`, `h`: the values at the edge and the human

The result is a function on the situations of `Hy`. -/
noncomputable def splitCount (Hy : Hierarchy ℝ D H A Ar ι St) {n : ℕ} (P : Way A St → Fin n → ℝ)
    (ζ p₀ : ℝ) (disc : D → ℝ) (Vbar : H → Sit ι St → ℝ) (h : H) : Sit ι St → ℝ :=
  (Hy.drawnRec Vbar h).value fun j => shareTerm ζ (P j)
    ((Hy.model j.1.1).wayW h j.2.2 / p₀) ((Hy.model j.1.1).aimQ disc h j.1.2 j.2.2)

/-- The count of the refined hierarchy, in these terms.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `n`, `[NeZero n]`: the hierarchy (implicit)
* `hl`: the hierarchy is lawful
* `P`: the shares for each landing of each model
* `ζ`, `p₀`, `disc`, `Vbar`, `h`, `s`: as in `count_micro`

The result is an equality. -/
theorem count_micro_eq_splitCount (hl : Hy.Lawful) {n : ℕ} [NeZero n]
    (P : (i : ι) → St i → St i → Fin n → ℝ) (ζ p₀ : ℝ) (disc : D → ℝ) (Vbar : H → Sit ι St → ℝ)
    (h : H) (s : Sit ι fun i => St i × Fin n) :
    (Hy.micro n P).count (termReal ζ) p₀ disc (fun h s => Vbar h (forget s)) h s =
      Hy.splitCount (fun j => P j.1.1 j.1.2 j.2.2.2) ζ p₀ disc Vbar h (forget s) :=
  count_micro hl P ζ p₀ disc Vbar h s

/-- **The mean count when nature splits every landing at every visit**, with shares of one law `ν`
and independent draws at different situations, is the count of the coarse hierarchy with the mean
contributions as terms.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `Ω`, `mΩ`, `μ`, `[IsProbabilityMeasure μ]`: the chances (the first three implicit)
* `m`, `hm`, `hind`: what is drawn at each situation, independent between situations (`m` implicit)
* `n`: the number of micro-landings (implicit)
* `ν`, `hν`: the law of the shares, which are probabilities (`ν` implicit)
* `P`, `hP`, `hlaw`: the drawn shares; those of a waypoint are drawn at its situation, and all have
  the law `ν` (`P` implicit)
* `ζ`, `hζ`: the exponent, not negative (`ζ` implicit)
* `p₀`, `disc`, `Vbar`, `h`, `s`: as in `Hierarchy.count`

The result is an equality. -/
theorem integral_splitCount (hl : Hy.Lawful) {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : Sit ι St → MeasurableSpace Ω} (hm : ∀ s, m s ≤ mΩ)
    (hind : iIndep m μ) {n : ℕ} {ν : Measure (Fin n → ℝ)}
    (hν : ∀ᵐ P ∂ν, (∀ j, 0 ≤ P j) ∧ ∑ j, P j = 1) {P : Way A St → Ω → Fin n → ℝ}
    (hP : ∀ j, Measurable[m (j.1 :: j.2.1)] (P j)) (hlaw : ∀ j, μ.map (P j) = ν) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (p₀ : ℝ) (disc : D → ℝ) (Vbar : H → Sit ι St → ℝ) (h : H) (s : Sit ι St) :
    ∫ ω, Hy.splitCount (fun j => P j ω) ζ p₀ disc Vbar h s ∂μ =
      Hy.count (microTerm ζ ν) p₀ disc Vbar h s := by
  have hP' : ∀ j, AEMeasurable (P j) μ := fun j => ((hP j).mono (hm _) le_rfl).aemeasurable
  unfold splitCount
  rw [(DrawnRec.integral_value (drawnRec_ok hl Vbar h) hm hind (t := fun j ω =>
    shareTerm ζ (P j ω) ((Hy.model j.1.1).wayW h j.2.2 / p₀)
      ((Hy.model j.1.1).aimQ disc h j.1.2 j.2.2)) ?_ ?_ s).2.2, count_eq_drawn]
  · simp only [(integral_shareTerm hν (hP' _) (hlaw _) hζ _ _).2]
  · intro s j hj
    have hjs : j.1 :: j.2.1 = s := by
      change j ∈ (if (Hy.hand s).isSome then ∅ else _) at hj
      cases s with
      | nil => split_ifs at hj <;> simp at hj
      | cons ix up =>
        change j ∈ (if (Hy.hand (ix :: up)).isSome then ∅ else
          (if (Hy.model ix.1).terminal ix.2 then ∅ else _)) at hj
        split_ifs at hj
        · simp at hj
        · simp at hj
        · obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hj
          rfl
    rw [← hjs]
    exact (measurable_shareTerm ζ _ _).comp (hP j)
  · exact fun s j _ => (integral_shareTerm hν (hP' _) (hlaw _) hζ _ _).1

/-- **The mean count is the coarse count with another unit of volume**: `p₀ C^(1/(ζ−1))` in place of
`p₀`, where `C = grFactor ζ ν` is the factor of the split. In the mean over such refinements a
coarse model with this unit of volume is exact, not a lower bound.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hs`: it is lawful and its data are sound
* `Ω`, `mΩ`, `μ`, `[IsProbabilityMeasure μ]`, `m`, `hm`, `hind`, `n`, `ν`,
  `[IsProbabilityMeasure ν]`, `hν`, `P`, `hP`, `hlaw`: the draws, as in `integral_splitCount`
* `ζ`, `hζ`, `hζ1`: the exponent, not negative and not 1 (`ζ` implicit)
* `p₀`, `hp`, `disc`, `hd`: the unit of volume, positive, and the discount, not negative (`p₀`,
  `disc` implicit)
* `Vbar`, `h`, `s`: as in `Hierarchy.count`

The result is an equality. -/
theorem integral_splitCount_unit (hl : Hy.Lawful) (hs : Hy.Sound) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : Sit ι St → MeasurableSpace Ω} (hm : ∀ s, m s ≤ mΩ) (hind : iIndep m μ) {n : ℕ}
    {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ P ∂ν, (∀ j, 0 ≤ P j) ∧ ∑ j, P j = 1) {P : Way A St → Ω → Fin n → ℝ}
    (hP : ∀ j, Measurable[m (j.1 :: j.2.1)] (P j)) (hlaw : ∀ j, μ.map (P j) = ν) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hζ1 : ζ ≠ 1) {p₀ : ℝ} (hp : 0 < p₀) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d)
    (Vbar : H → Sit ι St → ℝ) (h : H) (s : Sit ι St) :
    ∫ ω, Hy.splitCount (fun j => P j ω) ζ p₀ disc Vbar h s ∂μ =
      Hy.count (termReal ζ) (p₀ * grFactor ζ ν ^ (1 / (ζ - 1))) disc Vbar h s := by
  rw [integral_splitCount hl hm hind hν hP hlaw hζ]
  exact congrFun (count_yardstick hs (fun w q hw hq =>
    integral_micro ζ (hν.mono fun P hP => hP.1) hw hq) hζ1 (grFactor_pos hν hζ) hp hd Vbar h) s

end Hierarchy

/-! ### One draw for all landings -/

/-- **With one draw that all landings share, no unit of volume gives the mean count**, except if the
factor of the split is the same for almost all draws. The model of the proof is a chain of two moves
`0 → 1 → 2` in which every volume and every probability is 1; the mean counts at 1 and at 0 fix the
mean of the factor and the mean of its square.

* `D`: the durations (implicit)
* `d₀`, `disc`, `hd`: the duration of a move, with the discount 1 (the first two implicit)
* `n`: the number of micro-landings (implicit)
* `ν`, `[IsProbabilityMeasure ν]`, `hν`: the law of the shares, which are probabilities (`ν`
  implicit)
* `ζ`, `hζ`: the exponent, not negative (`ζ` implicit)
* `p₁`: a unit of volume for the coarse model
* `k`: a label
* `h1`, `h0`: with it the coarse count is the mean of the refined ones at the states 1 and 0

The result: the factor is almost surely its mean. -/
theorem shared_draw {D : Type} {d₀ : D} {disc : D → ℝ} (hd : disc d₀ = 1) {n : ℕ}
    {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ P ∂ν, (∀ j, 0 ≤ P j) ∧ ∑ j, P j = 1) {ζ : ℝ} (hζ : 0 ≤ ζ) (p₁ : ℝ) (k : Fin n)
    (h1 : ∫ P, ((h1Model 1 d₀ (h1End true)).micro n fun _ _ => P).count (termReal ζ) 1 disc
      (fun _ _ => 1) () (1, k) ∂ν =
      (h1Model 1 d₀ (h1End true)).count (termReal ζ) p₁ disc (fun _ _ => 1) () 1)
    (h0 : ∫ P, ((h1Model 1 d₀ (h1End true)).micro n fun _ _ => P).count (termReal ζ) 1 disc
      (fun _ _ => 1) () (0, k) ∂ν =
      (h1Model 1 d₀ (h1End true)).count (termReal ζ) p₁ disc (fun _ _ => 1) () 0) :
    ∀ᵐ P ∂ν, shareTerm ζ P 1 1 = ∫ P, shareTerm ζ P 1 1 ∂ν := by
  have hM := h1Model_rankLaw (1 : ℝ) d₀ true
  have hR := WayModel.drawnRec_ok hM (fun _ _ => (1 : ℝ)) ()
  obtain ⟨V, hV⟩ : ∃ V : ℝ → Fin 3 → ℝ, V = fun c =>
    ((h1Model 1 d₀ (h1End true)).drawnRec (fun _ _ => 1) ()).value fun _ => c := ⟨_, rfl⟩
  -- the values of the recursion on the chain
  have hc : ∀ x, (h1Model (1 : ℝ) d₀ (h1End true)).countConst (fun _ => 1) x = 1 := fun x => by
    unfold WayModel.countConst
    split_ifs <;> rfl
  have v2 : ∀ c : ℝ, V c 2 = 1 := fun c => by
    rw [hV]
    refine (linSolve_of_zero _ _ ?_).trans (hc 2)
    rw [WayModel.drawnRec_kern]
    rfl
  have step : ∀ (c : ℝ) (x : Fin 3), h1End true x = false → V c x = 1 + c * V c (x + 1) := by
    intro c x hx
    have hw : (h1Model (1 : ℝ) d₀ (h1End true)).ways () x = {(some (), x + 1)} := by
      change (if h1End true x then ∅ else {(some (), x + 1)} : Finset (Option Unit × Fin 3)) = _
      rw [hx]
      rfl
    have ht : (h1Model (1 : ℝ) d₀ (h1End true)).terminal x = false := hx
    rw [hV]
    refine (linSolve_eq (DrawnRec.rankDecreasing hR _) _ x).trans ?_
    rw [WayModel.drawnRec_kern, ht, hw]
    simp only [Bool.false_eq_true, ite_false, Finset.sum_singleton, Meas.expect_smul,
      Meas.expect_pure, smul_eq_mul]
    exact congrArg (· + _) (hc x)
  have v1 : ∀ c : ℝ, V c 1 = 1 + c := fun c => by
    rw [step c 1 rfl, show (1 + 1 : Fin 3) = 2 from rfl, v2, mul_one]
  have v0 : ∀ c : ℝ, V c 0 = 1 + c * (1 + c) := fun c => by
    rw [step c 0 rfl, show (0 + 1 : Fin 3) = 1 from rfl, v1]
  have ew : ∀ y : Option Unit × Fin 3, (h1Model (1 : ℝ) d₀ (h1End true)).wayW () y = 1 :=
    fun y => (div_one _).symm.trans (h1Model_wayW (1 : ℝ) d₀ one_ne_zero _ y)
  have e1 : ∀ (P : Fin n → ℝ) (x : Fin 3), ((h1Model 1 d₀ (h1End true)).micro n fun _ _ => P).count
      (termReal ζ) 1 disc (fun _ _ => 1) () (x, k) = V (shareTerm ζ P 1 1) x := fun P x => by
    refine (WayModel.count_micro hM n (fun _ _ => P) ζ 1 disc (fun _ _ => 1) () (x, k)).trans ?_
    simp only [ew, h1Model_aimQ, hd, div_one]
    rw [hV]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ x, (h1Model 1 d₀ (h1End true)).count (termReal ζ) p₁ disc
      (fun _ _ => 1) () x = V r x := ⟨termReal ζ (1 / p₁) 1, fun x => by
    rw [WayModel.count_eq_drawn]
    simp only [ew, h1Model_aimQ, hd]
    rw [hV]⟩
  simp only [e1, hr, v0, v1] at h0 h1
  -- the factor and its square have a mean
  have hm := (measurable_shareTerm (n := n) ζ 1 1).aestronglyMeasurable (μ := ν)
  have hb := hν.mono fun P hP => norm_shareTerm_le hP.1 hP.2 hζ 1 1
  have hI : Integrable (fun P : Fin n → ℝ => shareTerm ζ P 1 1) ν := Integrable.of_bound hm _ hb
  have hI2 : Integrable (fun P : Fin n → ℝ => shareTerm ζ P 1 1 * shareTerm ζ P 1 1) ν :=
    hI.bdd_mul hm hb
  have hc1 : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) ν := integrable_const 1
  have hE : ∫ P, shareTerm ζ P 1 1 ∂ν = r := by
    rw [integral_add hc1 hI] at h1
    simpa using h1
  have hE2 : ∫ P, shareTerm ζ P 1 1 * shareTerm ζ P 1 1 ∂ν = r * r := by
    have e : ∀ P : Fin n → ℝ, 1 + shareTerm ζ P 1 1 * (1 + shareTerm ζ P 1 1) =
        1 + shareTerm ζ P 1 1 + shareTerm ζ P 1 1 * shareTerm ζ P 1 1 := fun P => by ring
    simp only [e] at h0
    rw [integral_add (f := fun P => 1 + shareTerm ζ P 1 1) (hc1.add hI) hI2,
      integral_add hc1 hI, hE] at h0
    simp only [integral_const, probReal_univ, one_smul] at h0
    linarith
  -- so its variance is 0
  have h3 : ∫ P, (shareTerm ζ P 1 1 - r) ^ 2 ∂ν = 0 := by
    have e : ∀ P : Fin n → ℝ, (shareTerm ζ P 1 1 - r) ^ 2 =
        shareTerm ζ P 1 1 * shareTerm ζ P 1 1 + (-(2 * r) * shareTerm ζ P 1 1 + r * r) :=
      fun P => by ring
    simp only [e]
    rw [integral_add (g := fun P => -(2 * r) * shareTerm ζ P 1 1 + r * r) hI2
      ((hI.const_mul _).add (integrable_const _)), integral_add (hI.const_mul _)
      (integrable_const _), integral_const_mul, hE, hE2]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hI3 : Integrable (fun P : Fin n → ℝ => (shareTerm ζ P 1 1 - r) ^ 2) ν := by
    refine (hI2.add ((hI.const_mul (-(2 * r))).add (integrable_const (r * r)))).congr
      (Filter.Eventually.of_forall fun P => ?_)
    show shareTerm ζ P 1 1 * shareTerm ζ P 1 1 + (-(2 * r) * shareTerm ζ P 1 1 + r * r) = _
    ring
  rw [hE]
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun P => sq_nonneg _) hI3).1 h3] with P hP
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hP)

end SafeAgents
