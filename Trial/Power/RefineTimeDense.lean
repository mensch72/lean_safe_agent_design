import Trial.Power.RefineRandomMetric
import Trial.Power.RefineTimeMetric

/-!
# Ever denser records: power and long-term power tend to those in continuous time

A model that records more and more events during its stays (`Hierarchy.DenseRecords`) gives higher
and higher powers, as every recorded event is a goal. Less the term `(1/ζ) log₂ λ` for the rate `λ`
of the records, which is the same for all situations, the levels have limits:

* the power of all tends to `Hierarchy.timeP`, the power from the count of time
  (`tendsto_metricP_dense`);
* **the long-term power tends to `Hierarchy.timeL`, which follows the power through every stay**
  (`tendsto_metricL_dense`; for the count of powerlessness `tendsto_metricVL_dense`).

So the long-term power is not the limit of what one gets by holding the power at the beginning of a
stay for the whole stay. `RefineTimeHeld.lean` bounds the difference, `RefineTimeRule.lean` has the
limit of the robot's rule, and `EventSpreadRandom.lean` shows that independent events at random
times give such records.

* *Condition.* Something has to lie beyond every stay for every player: otherwise nothing is left of
  the count of time at its end, and the lack of power grows without bound. `timeCount_pos` gives
  this if everybody can reach some waypoint from every state and the counts at the edge are
  positive.
* *Proof.* The value of a stay is one integral (`tickStay_eq_integral`), whose integrand has a limit
  at every time and a common bound, since at every event at least what lies beyond the stay is left
  (`tendsto_tickStay`). The count of powerlessness depends on finitely many values of stays,
  linearly (`tendsto_stayLow`).
-/

open MeasureTheory Filter Topology

namespace SafeAgents

/-! ### The levels without a common factor of the counts -/

/-- A factor `c^(η/ζ)` of a count of powerlessness lowers its level by `(1/ζ) log₂ c`.

* `η`, `hη`: the exponent of the level, not 0 (the first one implicit)
* `ζ`: the exponent of the counts
* `c`, `hc`, `x`, `hx`: the factor and the count, positive (`c` and `x` implicit)

The result is an equality. -/
theorem levelL_scaled {η : ℝ} (hη : η ≠ 0) (ζ : ℝ) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    levelL η (c ^ (η / ζ) * x) = levelL η x - 1 / ζ * Real.logb 2 c := by
  unfold levelL
  rw [Real.logb_mul (Real.rpow_pos_of_pos hc _).ne' hx.ne', Real.logb_rpow_eq_mul_logb_of_pos hc]
  field_simp
  ring

/-- The level of counts of powerlessness that shrink like `λ^(−η/ζ)`, less `(1/ζ) log₂ λ`, has a
limit.

* `η`, `hη`: the exponent of the level, not 0 (the first one implicit)
* `ζ`: the exponent of the counts
* `J`, `l`, `lam`, `hlam`: the rates, positive in the end (the first three implicit)
* `x`, `x'`, `hx'`, `hx`: the counts; times `λ^(η/ζ)` they tend to the positive `x'` (the first two
  implicit)

The result is a limit. -/
theorem tendsto_levelL {η : ℝ} (hη : η ≠ 0) (ζ : ℝ) {J : Type*} {l : Filter J} {lam : J → ℝ}
    (hlam : ∀ᶠ j in l, 0 < lam j) {x : J → ℝ} {x' : ℝ} (hx' : 0 < x')
    (hx : Tendsto (fun j => lam j ^ (η / ζ) * x j) l (𝓝 x')) :
    Tendsto (fun j => levelL η (x j) - 1 / ζ * Real.logb 2 (lam j)) l (𝓝 (levelL η x')) := by
  refine ((hx.logb hx'.ne').const_mul (-(1 / η))).congr' ?_
  filter_upwards [hlam, hx.eventually (lt_mem_nhds hx')] with j h1 h2
  exact levelL_scaled hη ζ h1 (pos_of_mul_pos_right h2 (Real.rpow_pos_of_pos h1 _).le)

/-- The power of all as a level of the weight of powerlessness.

* `H`, `[Fintype H]`, `[Nonempty H]`: the players, finitely many, at least one (implicit)
* `ζ`, `ξ`: the exponents of the counts and of the power
* `η`, `hη`: the exponent of the weight, not 0 (the first one implicit)
* `ω`, `hω`: the weights of the players, positive (the first one implicit)
* `V`, `hV`: the counts, positive (the first one implicit)

The result is an equality. -/
theorem levelP_eq_levelL {H : Type} [Fintype H] [Nonempty H] (ζ ξ : ℝ) {η : ℝ} (hη : η ≠ 0)
    {ω V : H → ℝ} (hω : ∀ h, 0 < ω h) (hV : ∀ h, 0 < V h) :
    levelP ξ ω (fun h => levelI ζ (V h)) = levelL η (lowWeight ζ ξ η ω V) := by
  have hA : 0 < lowAgg ζ ξ ω V := Finset.sum_pos
    (fun h _ => mul_pos (hω h) (Real.rpow_pos_of_pos (hV h) _)) Finset.univ_nonempty
  rw [levelP_levelI ζ ξ ω V hV, levelL, lowWeight, Real.logb_rpow_eq_mul_logb_of_pos hA]
  field_simp

/-- **The soft rule does not see a common shift of the values**, and it depends continuously on
them.

* `Ar`: the actions (implicit)
* `t`: the menu
* `β`: how decided the rule is
* `J`, `l`, `Q`, `Q'`, `c`, `hQ`: values that less a shift `c` tend to `Q'` on the menu (the first
  five implicit)
* `a`: the action

The result is a limit. -/
theorem tendsto_softRule {Ar : Type} (t : Finset Ar) (β : ℝ) {J : Type*} {l : Filter J}
    {Q : J → Ar → ℝ} {Q' : Ar → ℝ} {c : J → ℝ}
    (hQ : ∀ a ∈ t, Tendsto (fun j => Q j a - c j) l (𝓝 (Q' a))) (a : Ar) :
    Tendsto (fun j => softRule t β (Q j) a) l (𝓝 (softRule t β Q' a)) := by
  by_cases ha : a ∈ t
  · have hp : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
    have h1 : ∀ b ∈ t, Tendsto (fun j => (2 : ℝ) ^ (β * (Q j b - c j))) l
        (𝓝 ((2 : ℝ) ^ (β * Q' b))) := fun b hb =>
      Tendsto.rpow tendsto_const_nhds ((hQ b hb).const_mul β) (Or.inl two_ne_zero)
    have h2 := (h1 a ha).div (tendsto_finsetSum t h1)
      (Finset.sum_pos (fun b _ => hp _) ⟨a, ha⟩).ne'
    unfold softRule
    simp only [ha, ite_true]
    refine h2.congr fun j => ?_
    have e : ∀ b, (2 : ℝ) ^ (β * (Q j b - c j)) = 2 ^ (-(β * c j)) * 2 ^ (β * Q j b) := fun b => by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    change (2 : ℝ) ^ (β * (Q j a - c j)) / ∑ b ∈ t, (2 : ℝ) ^ (β * (Q j b - c j)) = _
    simp only [e]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ (hp _).ne']
  · unfold softRule
    simp only [ha, ite_false]
    exact tendsto_const_nhds

variable {H A Ar ι : Type} {St : ι → Type}

namespace Hierarchy

section Stay

variable {Hy : Hierarchy ℝ ℝ H A Ar ι St}

/-- **A stay with recorded events as an integral**: if its length is sure, the parts of the stay
with their values are one integral over the stay.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the coarse hierarchy (implicit)
* `n`, `t`: the numbers and the times of the events (implicit)
* `ω`, `hω`: the rate, not 0 (the first one implicit)
* `g`: the value after each number of events
* `ix`, `up`: the situation (implicit)
* `ht`, `hm`, `hn`: the times begin at 0, are in order and end with the stay
* `ℓ`, `hℓ`, `h1`: the length of the stay, which every move from here has, and the moves are a
  probability (the first one implicit)

The result is an equality. -/
theorem tickStay_eq_integral {n : (i : ι) → St i → ℕ} {t : (i : ι) → St i → ℕ → ℝ} {ω : ℝ}
    (hω : ω ≠ 0) (g : Sit ι St → ℕ → ℝ) {ix : Σ i, St i} {up : Sit ι St}
    (ht : t ix.1 ix.2 0 = 0) (hm : ∀ k < n ix.1 ix.2, t ix.1 ix.2 k ≤ t ix.1 ix.2 (k + 1)) {ℓ : ℝ}
    (hn : t ix.1 ix.2 (n ix.1 ix.2) ≤ ℓ)
    (hℓ : ∀ y ∈ ((Hy.model ix.1).moveLaw ix.2).support, y.1 = ℓ)
    (h1 : Meas.mass ((Hy.model ix.1).moveLaw ix.2) = 1) :
    Hy.tickStay n t ω g (ix :: up) =
      ∫ τ in (0 : ℝ)..ℓ, expFactor ω τ * g (ix :: up) (upTo (n ix.1 ix.2) (t ix.1 ix.2) τ) := by
  have hc : Continuous (expFactor ω) := continuous_expFactor ω
  have e : ∀ a b, stayExp ω b - stayExp ω a = ∫ s in a..b, expFactor ω s := fun a b => by
    rw [stayExp_eq_integral hω, stayExp_eq_integral hω, intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e2 : Meas.expect ((Hy.model ix.1).moveLaw ix.2) (fun m => stayExp ω m.1) = stayExp ω ℓ := by
    rw [Meas.expect_congr (g := fun _ => stayExp ω ℓ) fun y hy => by rw [hℓ y hy], expect_const,
      h1, one_mul]
  rw [tickStay, e2, e]
  simp only [e]
  exact integral_steps ht hm hn hc (g (ix :: up))

/-- **The count of powerlessness depends continuously on the values of the stays.**

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hf`: it is lawful, and its moves lower the rank
* `discR`: the discount function of the robot
* `I`, `l`: the indices and the filter that says "in the limit" (implicit)
* `w`, `w'`, `hw`: values of the stays with their limits at every situation where one can stay (the
  first two implicit)
* `VL`, `VL'`, `hVL`: values at the edge with their limits (the first two implicit)
* `s`: the situation

The result is a limit. -/
theorem tendsto_stayLow {D : Type} {Hy : Hierarchy ℝ D H A Ar ι St} (hl : Hy.Lawful)
    (hf : Hy.FlowLaw) (discR : D → ℝ) {I : Type*} {l : Filter I} {w : I → Sit ι St → ℝ}
    {w' : Sit ι St → ℝ}
    (hw : ∀ s, Hy.hand s = none → Hy.atEdge s = false → Tendsto (fun j => w j s) l (𝓝 (w' s)))
    {VL : I → Sit ι St → ℝ} {VL' : Sit ι St → ℝ}
    (hVL : ∀ s, Tendsto (fun j => VL j s) l (𝓝 (VL' s))) (s : Sit ι St) :
    Tendsto (fun j => Hy.stayLow (w j) discR (VL j) s) l (𝓝 (Hy.stayLow w' discR VL' s)) := by
  obtain ⟨g, hg⟩ :=
    exists_linSolve_eq_expect (V := ℝ) (Hy.lowKern_rankDecreasing hl.hand hf discR) s
  unfold stayLow
  rw [hg]
  simp only [hg]
  refine tendsto_finsetSum _ fun s' _ => Tendsto.const_smul ?_ _
  dsimp only
  split_ifs with h1 h2
  · exact tendsto_const_nhds
  · exact hVL s'
  · exact hw s' (Option.not_isSome_iff_eq_none.1 h1) (Bool.eq_false_iff.2 h2)

/-- A factor of the values of the stays and at the edge is a factor of the count of powerlessness.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hf`: it is lawful, and its moves lower the rank
* `w`, `discR`, `VLbar`: as in `stayLow`
* `c`: the factor
* `s`: the situation

The result is an equality. -/
theorem stayLow_smul {D : Type} {Hy : Hierarchy ℝ D H A Ar ι St} (hl : Hy.Lawful)
    (hf : Hy.FlowLaw) (w : Sit ι St → ℝ) (discR : D → ℝ) (VLbar : Sit ι St → ℝ) (c : ℝ)
    (s : Sit ι St) : Hy.stayLow (fun s => c * w s) discR (fun s => c * VLbar s) s =
      c * Hy.stayLow w discR VLbar s := by
  obtain ⟨g, hg⟩ :=
    exists_linSolve_eq_expect (V := ℝ) (Hy.lowKern_rankDecreasing hl.hand hf discR) s
  unfold stayLow
  rw [hg, hg, ← smul_eq_mul c, ← Meas.expect_smul_fun]
  refine Meas.expect_congr fun s' _ => ?_
  rw [smul_eq_mul]
  split_ifs
  · exact (mul_zero c).symm
  · rfl
  · rfl

/-- The count of powerlessness is positive if the values at the edge and the discounts are, and no
value of a stay is negative.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hs`, `hf`: it is lawful and sound, and its moves lower the rank
* `w`, `hw`: the values of the stays, not negative where one can stay (the first one implicit)
* `discR`, `hd`: the discount function of the robot, positive (the first one implicit)
* `VLbar`, `hb`: the values at the edge, positive (the first one implicit)
* `s`: the situation

The result is an inequality. -/
theorem stayLow_pos {D : Type} {Hy : Hierarchy ℝ D H A Ar ι St} (hl : Hy.Lawful) (hs : Hy.Sound)
    (hf : Hy.FlowLaw) {w : Sit ι St → ℝ}
    (hw : ∀ s, Hy.hand s = none → Hy.atEdge s = false → 0 ≤ w s) {discR : D → ℝ}
    (hd : ∀ d, 0 < discR d) {VLbar : Sit ι St → ℝ} (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) :
    0 < Hy.stayLow w discR VLbar s := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | some μ' =>
      rw [stayLow_hand hl hf _ _ _ hμ]
      exact WholeLow.expect_pos_on (hs.hand_prob hμ) fun s' hs' =>
        ih _ (hn ▸ hl.hand s μ' hμ s' hs') s' rfl
    | none =>
      cases ha : Hy.atEdge s with
      | true =>
        rw [stayLow_edge hl hf _ _ _ hμ ha]
        exact hb s
      | false =>
        rcases s with _ | ⟨⟨i, x⟩, up⟩
        · exact absurd ha (by simp [atEdge])
        · rw [stayLow_move hl hf _ _ _ hμ ha]
          exact add_pos_of_nonneg_of_pos (hw _ hμ ha)
            (WholeLow.expect_pos_on ((hs.model i).move_prob x ha) fun y hy =>
              mul_pos (hd _) (ih _ (hn ▸ hf i x up hμ ha y hy) _ rfl))

end Stay

section Dense

variable {Hy : Hierarchy ℝ ℝ H A Ar ι St} [Fintype H] {m : MetricPar} {I : Type*} {l : Filter I}
  [l.IsCountablyGenerated] {lam : I → ℝ} {N : I → ℕ} {n : I → (i : ι) → St i → ℕ}
  {t : I → (i : ι) → St i → ℕ → ℝ} {ℓ : (i : ι) → St i → ℝ}

/-- **The value of one stay with ever denser records**: the lack of power after each event, added up
with the discount of the robot and multiplied by the power `η/ζ` of the rate of the records, tends
to the integral of the lack of power over the stay.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `I`, `l`, `[l.IsCountablyGenerated]`, `lam`, `N`, `n`, `t`, `ℓ`: the records (implicit)
* `hl`, `hs`: the hierarchy is lawful and sound
* `hu`: the parameters have the usual signs
* `hd`: the records are ever denser
* `V`, `W`, `hV`: counts at the edge that, divided by the rate, tend to `W` (the first two implicit)
* `ix`, `up`, `ht`: the situation, whose state is not terminal (the first two implicit)
* `hm`: every move from here takes the length of the stay
* `hrest`: something lies beyond the stay for every player

The result is a limit. -/
theorem tendsto_tickStay [Nonempty H] (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual)
    (hd : DenseRecords l lam N n t ℓ) {V : I → H → Sit ι St → ℝ} {W : H → Sit ι St → ℝ}
    (hV : ∀ h s, Tendsto (fun j => (lam j)⁻¹ * V j h s) l (𝓝 (W h s))) {ix : Σ i, St i}
    {up : Sit ι St} (ht : (Hy.model ix.1).terminal ix.2 = false)
    (hm : ∀ y ∈ ((Hy.model ix.1).moveLaw ix.2).support, y.1 = ℓ ix.1 ix.2)
    (hrest : ∀ h, stayLen (m.ζ * m.ωH) (ℓ ix.1 ix.2) < Hy.timeCount m ℓ W h (ix :: up)) :
    Tendsto (fun j => lam j ^ (m.η / m.ζ) *
      Hy.tickStay (n j) (t j) m.ωr (Hy.leftLow m (n j) (t j) (V j)) (ix :: up)) l
      (𝓝 (∫ τ in (0 : ℝ)..ℓ ix.1 ix.2, expFactor m.ωr τ * Hy.timeLow m ℓ W (ix :: up) τ)) := by
  have hE := hd.spread ix.1 ix.2
  have hℓ := hd.length ix.1 ix.2
  have hρ : 0 ≤ m.ζ * m.ωH := mul_nonneg hu.hζ.le hu.hH
  -- the counts at the beginning of the stay
  set S : I → H → ℝ := fun j h => Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
    (fun i x => 1 + ∑ k ∈ Finset.range (n j i x), expFactor (m.ζ * m.ωH) (t j i x (k + 1)))
    (V j) h (ix :: up) with hS
  have hSlim : ∀ h, Tendsto (fun j => (lam j)⁻¹ * S j h) l
      (𝓝 (Hy.timeCount m ℓ W h (ix :: up))) := fun h =>
    tendsto_stayCount_dense hl hd h (hV h) (ix :: up)
  -- what is left at every event
  set c : H → ℝ := fun h =>
    (Hy.timeCount m ℓ W h (ix :: up) - stayLen (m.ζ * m.ωH) (ℓ ix.1 ix.2)) / 2 with hc
  have hc0 : ∀ h, 0 < c h := fun h => half_pos (sub_pos.2 (hrest h))
  have hlow : ∀ᶠ j in l, 0 < lam j ∧ ∀ h, ∀ k ≤ n j ix.1 ix.2,
      c h ≤ (lam j)⁻¹ * leftAfter (m.ζ * m.ωH) (t j ix.1 ix.2) (S j h) k := by
    have h1 : ∀ᶠ j in l, ∀ h, c h < (lam j)⁻¹ * S j h - (lam j)⁻¹ *
        (1 + ∑ k ∈ Finset.range (n j ix.1 ix.2), expFactor (m.ζ * m.ωH) (t j ix.1 ix.2 (k + 1))) :=
      eventually_all.2 fun h => ((hSlim h).sub (hE.tendsto_all hd.grow _ hℓ)).eventually
        (lt_mem_nhds (half_lt_self (sub_pos.2 (hrest h))))
    filter_upwards [hd.grow.eventually_gt_atTop 0, h1] with j hj h2
    refine ⟨hj, fun h k hk => ?_⟩
    have h3 := h2 h
    rw [← mul_sub] at h3
    have h4 := pos_of_mul_pos_right ((hc0 h).trans h3) (inv_pos.2 hj).le
    exact h3.le.trans (mul_le_mul_of_nonneg_left
      (hE.le_leftAfter hρ j (sub_pos.1 h4).le hk) (inv_pos.2 hj).le)
  -- the value of the stay is one integral
  have key : ∀ᶠ j in l, lam j ^ (m.η / m.ζ) *
      Hy.tickStay (n j) (t j) m.ωr (Hy.leftLow m (n j) (t j) (V j)) (ix :: up) =
      ∫ τ in (0 : ℝ)..ℓ ix.1 ix.2, expFactor m.ωr τ * lowWeight m.ζ m.ξ m.η Hy.humans fun h =>
        (lam j)⁻¹ * leftAfter (m.ζ * m.ωH) (t j ix.1 ix.2) (S j h)
          (upTo (n j ix.1 ix.2) (t j ix.1 ix.2) τ) := by
    filter_upwards [hlow] with j hj
    obtain ⟨hj, hle⟩ := hj
    rw [tickStay_eq_integral hu.hr.ne' _ (hE.zero j) (hE.mono j) (hE.last j) hm
      ((hs.model ix.1).move_prob ix.2 ht).2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have hk := upTo_le (n j ix.1 ix.2) (t j ix.1 ix.2) τ
    have h0 : ∀ h, 0 ≤ leftAfter (m.ζ * m.ωH) (t j ix.1 ix.2) (S j h)
        (upTo (n j ix.1 ix.2) (t j ix.1 ix.2) τ) := fun h =>
      (pos_of_mul_pos_right ((hc0 h).trans_le (hle h _ hk)) (inv_pos.2 hj).le).le
    rw [lowWeight_mul hu.hξ.ne' (inv_pos.2 hj) (fun h => (hs.humans_pos h).le) h0,
      Real.inv_rpow hj.le, Real.rpow_neg hj.le, inv_inv, leftLow, min_eq_left hk]
    ring
  refine Tendsto.congr' (key.mono fun _ h => h.symm) ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun τ => expFactor m.ωr τ * lowWeight m.ζ m.ξ m.η Hy.humans c)
    (Eventually.of_forall fun j => ?_) ?_
    (((continuous_expFactor m.ωr).mul continuous_const).intervalIntegrable _ _)
    (Eventually.of_forall fun τ hτ => ?_)
  · exact ((continuous_expFactor m.ωr).measurable.mul ((measurable_from_top (f := fun k : ℕ =>
      lowWeight m.ζ m.ξ m.η Hy.humans fun h => (lam j)⁻¹ *
        leftAfter (m.ζ * m.ωH) (t j ix.1 ix.2) (S j h) k)).comp
          (measurable_upTo _ _))).aestronglyMeasurable
  · filter_upwards [hlow] with j hj
    refine Eventually.of_forall fun τ _ => ?_
    have hk := upTo_le (n j ix.1 ix.2) (t j ix.1 ix.2) τ
    have hpos : ∀ h, 0 < (lam j)⁻¹ * leftAfter (m.ζ * m.ωH) (t j ix.1 ix.2) (S j h)
        (upTo (n j ix.1 ix.2) (t j ix.1 ix.2) τ) := fun h => (hc0 h).trans_le (hj.2 h _ hk)
    rw [Real.norm_of_nonneg (mul_nonneg (expFactor_pos _ _).le
      (lowWeight_pos _ _ _ hs.humans_pos hpos).le)]
    exact mul_le_mul_of_nonneg_left (lowWeight_anti hu.hζ hu.hξ hu.hη
      (fun h => (hs.humans_pos h).le) hc0 fun h => hj.2 h _ hk) (expFactor_pos _ _).le
  · rw [Set.uIoc_of_le hℓ] at hτ
    refine Tendsto.const_mul _ (tendsto_lowWeight _ _ _ hs.humans_pos (fun h => ?_) fun h =>
      hE.tendsto_leftAfter hd.grow _ (hSlim h) hτ.1.le hτ.2)
    exact mul_pos (expFactor_pos _ _) (sub_pos.2 ((stayLen_mono _ hτ.2).trans_lt (hrest h)))

omit [Fintype H] in
/-- **Something lies beyond every stay**, if from every state a player has a waypoint they can reach
and the counts at the edge are positive: the count of time is more than the length of the stay.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`: the hierarchy, the parameters of the metric and the
  lengths of the stays (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `hℓ`: no length is negative
* `W`, `hW`: the counts at the edge, positive (the first one implicit)
* `h`, `hway`: a player, who at every state that is not terminal has a waypoint with a positive
  discounted chance (the first one implicit)

The result has two parts: the count of time is positive everywhere, and at every situation where one
can stay it is more than the discounted length of the stay. -/
theorem timeCount_pos (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual) (hℓ : ∀ i x, 0 ≤ ℓ i x)
    {W : H → Sit ι St → ℝ} (hW : ∀ h s, 0 < W h s) {h : H}
    (hway : ∀ i x, (Hy.model i).terminal x = false →
      ∃ y ∈ (Hy.model i).ways h x, 0 < (Hy.model i).aimQ (expFactor m.ωH) h x y) :
    (∀ s, 0 < Hy.timeCount m ℓ W h s) ∧ ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none →
      (Hy.model i).terminal x = false →
        stayLen (m.ζ * m.ωH) (ℓ i x) < Hy.timeCount m ℓ W h (⟨i, x⟩ :: up) := by
  have hq : ∀ i x y, 0 ≤ (Hy.model i).aimQ (expFactor m.ωH) h x y := fun i x y =>
    Meas.expect_nonneg ((hs.model i).aim_sub h x y).1 fun d _ => (expFactor_pos _ d).le
  have hv : ∀ i y, 0 < (Hy.model i).wayW h y / m.p₀ := fun i y =>
    div_pos (WayModel.wayW_pos (hs.model i) h y) hu.hp
  have hterm : ∀ i x y, 0 ≤ (Hy.model i).wayTerm (termReal m.ζ) m.p₀ (expFactor m.ωH) h x y :=
    fun i x y => mul_nonneg (Real.rpow_nonneg (hv i y).le _) (Real.rpow_nonneg (hq i x y) _)
  have hmove : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      (∀ y ∈ (Hy.model i).ways h x, 0 < Hy.timeCount m ℓ W h (⟨i, y.2⟩ :: up)) →
        stayLen (m.ζ * m.ωH) (ℓ i x) < Hy.timeCount m ℓ W h (⟨i, x⟩ :: up) := by
    intro i x up hh hx hpos
    unfold timeCount
    rw [stayCount_move hl _ _ _ _ _ _ hh hx]
    obtain ⟨y, hy, hqy⟩ := hway i x hx
    refine lt_add_of_pos_right _ (Finset.sum_pos' (fun y hy => mul_nonneg (hterm i x y)
      (hpos y hy).le) ⟨y, hy, mul_pos ?_ (hpos y hy)⟩)
    exact mul_pos (Real.rpow_pos_of_pos (hv i y) _) (Real.rpow_pos_of_pos hqy _)
  have hall : ∀ s, 0 < Hy.timeCount m ℓ W h s := fun s => by
    induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
    | _ n ih =>
      cases hμ : Hy.hand s with
      | some μ' =>
        unfold timeCount
        rw [stayCount_hand hl _ _ _ _ _ _ hμ]
        exact WholeLow.expect_pos_on (hs.hand_prob hμ) fun s' hs' =>
          ih _ (hn ▸ hl.hand s μ' hμ s' hs') s' rfl
      | none =>
        cases ha : Hy.atEdge s with
        | true =>
          unfold timeCount
          rw [stayCount_edge hl _ _ _ _ _ _ hμ ha]
          exact hW h s
        | false =>
          rcases s with _ | ⟨⟨i, x⟩, up⟩
          · exact absurd ha (by simp [atEdge])
          · exact (stayLen_nonneg _ (hℓ i x)).trans_lt (hmove i x up hμ ha fun y hy =>
              ih _ (hn ▸ hl.way i x up hμ ha h y hy) _ rfl)
  exact ⟨hall, fun i x up hh hx => hmove i x up hh hx fun y _ => hall _⟩

/-- **The count of powerlessness for ever denser records**, multiplied by the power `η/ζ` of their
rate, tends to the count in continuous time.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `I`, `l`, `[l.IsCountablyGenerated]`, `lam`, `N`, `n`, `t`, `ℓ`: the records (implicit)
* `hl`, `hs`, `hf`: the hierarchy is lawful and sound, and its moves lower the rank
* `hu`: the parameters have the usual signs
* `hd`: the records are ever denser
* `hm`: from every state every move takes the length of the stay
* `V`, `W`, `hV1`, `hV`: counts at the edge, at least 1, that divided by the rate tend to `W` (the
  first two implicit)
* `hrest`: something lies beyond every stay for every player (compare `timeCount_pos`)
* `VL`, `VL'`, `hVL`: the counts of powerlessness at the edge, whose multiples have the limit `VL'`
  (the first two implicit)
* `s`: the situation

The result is a limit. -/
theorem tendsto_metricVL_dense [Nonempty H] (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hu : m.Usual) (hd : DenseRecords l lam N n t ℓ)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x)
    {V : I → H → Sit ι St → ℝ} {W : H → Sit ι St → ℝ} (hV1 : ∀ j h s, 1 ≤ V j h s)
    (hV : ∀ h s, Tendsto (fun j => (lam j)⁻¹ * V j h s) l (𝓝 (W h s)))
    (hrest : ∀ h i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      stayLen (m.ζ * m.ωH) (ℓ i x) < Hy.timeCount m ℓ W h (⟨i, x⟩ :: up))
    {VL : I → Sit ι St → ℝ} {VL' : Sit ι St → ℝ}
    (hVL : ∀ s, Tendsto (fun j => lam j ^ (m.η / m.ζ) * VL j s) l (𝓝 (VL' s))) (s : Sit ι St) :
    Tendsto (fun j => lam j ^ (m.η / m.ζ) * (Hy.ticks (N j) m.p₀ (n j) (t j)).metricVL m
      (fun h s => V j h (forget s)) (fun s => VL j (forget s)) (label (N j + 1) s)) l
      (𝓝 (Hy.timeVL m ℓ W VL' s)) := by
  refine (tendsto_stayLow hl hf (expFactor m.ωr) (w := fun j s => lam j ^ (m.η / m.ζ) *
    Hy.tickStay (n j) (t j) m.ωr (Hy.leftLow m (n j) (t j) (V j)) s) (fun s hh he => ?_) hVL
      s).congr fun j => ?_
  · rcases s with _ | ⟨⟨i, x⟩, up⟩
    · exact absurd he (by simp [atEdge])
    · exact tendsto_tickStay hl hs hu hd hV he (hm i x he) fun h => hrest h i x up hh he
  · rw [metricVL_ticks hl hs hf hu.hp (hd.bound j) (fun i x => (hd.spread i x).zero j) (hV1 j)]
    exact stayLow_smul hl hf _ _ _ _ s

omit [Fintype H] in
/-- The count of powerlessness in continuous time is positive.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`: the hierarchy, with
  finitely many players, at least one, the parameters of the metric and the lengths (implicit)
* `hl`, `hs`, `hf`: the hierarchy is lawful and sound, and its moves lower the rank
* `hℓ`: no length is negative
* `W`, `hrest`: the counts of time at the edge; something lies beyond every stay for every player
  (the first one implicit)
* `VL'`, `hb`: the values of `V_L` at the edge, positive (the first one implicit)
* `s`: the situation

The result is an inequality. -/
theorem timeVL_pos [Fintype H] [Nonempty H] (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hℓ : ∀ i x, 0 ≤ ℓ i x) {W : H → Sit ι St → ℝ}
    (hrest : ∀ h i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      stayLen (m.ζ * m.ωH) (ℓ i x) < Hy.timeCount m ℓ W h (⟨i, x⟩ :: up))
    {VL' : Sit ι St → ℝ} (hb : ∀ s, 0 < VL' s) (s : Sit ι St) : 0 < Hy.timeVL m ℓ W VL' s := by
  refine stayLow_pos hl hs hf (fun s hh he => ?_) (expFactor_pos _) hb s
  rcases s with _ | ⟨⟨i, x⟩, up⟩
  · exact absurd he (by simp [atEdge])
  · refine intervalIntegral.integral_nonneg (hℓ i x) fun τ hτ =>
      mul_nonneg (expFactor_pos _ _).le ?_
    exact (lowWeight_pos _ _ _ hs.humans_pos fun h => mul_pos (expFactor_pos _ _)
      (sub_pos.2 ((stayLen_mono _ hτ.2).trans_lt (hrest h i x up hh he)))).le

/-- **The long-term power for ever denser records**, less `(1/ζ) log₂` of their rate, tends to the
long-term power in continuous time.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `I`, `l`,
  `[l.IsCountablyGenerated]`, `lam`, `N`, `n`, `t`, `ℓ`, `hl`, `hs`, `hf`, `hu`, `hd`, `hm`, `V`,
  `W`, `hV1`, `hV`, `hrest`, `VL`, `VL'`, `hVL`: as in `tendsto_metricVL_dense`
* `hb`: the limits at the edge are positive
* `s`: the situation

The result is a limit. -/
theorem tendsto_metricL_dense [Nonempty H] (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hu : m.Usual) (hd : DenseRecords l lam N n t ℓ)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x)
    {V : I → H → Sit ι St → ℝ} {W : H → Sit ι St → ℝ} (hV1 : ∀ j h s, 1 ≤ V j h s)
    (hV : ∀ h s, Tendsto (fun j => (lam j)⁻¹ * V j h s) l (𝓝 (W h s)))
    (hrest : ∀ h i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      stayLen (m.ζ * m.ωH) (ℓ i x) < Hy.timeCount m ℓ W h (⟨i, x⟩ :: up))
    {VL : I → Sit ι St → ℝ} {VL' : Sit ι St → ℝ}
    (hVL : ∀ s, Tendsto (fun j => lam j ^ (m.η / m.ζ) * VL j s) l (𝓝 (VL' s)))
    (hb : ∀ s, 0 < VL' s) (s : Sit ι St) :
    Tendsto (fun j => (Hy.ticks (N j) m.p₀ (n j) (t j)).metricL m (fun h s => V j h (forget s))
      (fun s => VL j (forget s)) (label (N j + 1) s) - 1 / m.ζ * Real.logb 2 (lam j)) l
      (𝓝 (Hy.timeL m ℓ W VL' s)) :=
  tendsto_levelL hu.hη.ne' m.ζ (hd.grow.eventually_gt_atTop 0)
    (timeVL_pos hl hs hf hd.length hrest hb s)
    (tendsto_metricVL_dense hl hs hf hu hd hm hV1 hV hrest hVL s)

/-- **The power of all for ever denser records**, less `(1/ζ) log₂` of their rate, tends to the
power in continuous time.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `I`, `l`, `[l.IsCountablyGenerated]`, `lam`, `N`, `n`, `t`, `ℓ`: the records (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `hd`: the records are ever denser
* `V`, `W`, `hV1`, `hV`: counts at the edge, at least 1, that divided by the rate tend to `W` (the
  first two implicit)
* `s`, `hpos`: the situation, where the counts of time are positive (the first one implicit)

The result is a limit. -/
theorem tendsto_metricP_dense [Nonempty H] (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual)
    (hd : DenseRecords l lam N n t ℓ) {V : I → H → Sit ι St → ℝ} {W : H → Sit ι St → ℝ}
    (hV1 : ∀ j h s, 1 ≤ V j h s) (hV : ∀ h s, Tendsto (fun j => (lam j)⁻¹ * V j h s) l (𝓝 (W h s)))
    {s : Sit ι St} (hpos : ∀ h, 0 < Hy.timeCount m ℓ W h s) :
    Tendsto (fun j => (Hy.ticks (N j) m.p₀ (n j) (t j)).metricP m (fun h s => V j h (forget s))
      (label (N j + 1) s) - 1 / m.ζ * Real.logb 2 (lam j)) l (𝓝 (Hy.timeP m ℓ W s)) := by
  have hone : ∀ j h, 1 ≤ (Hy.ticks (N j) m.p₀ (n j) (t j)).metricV m (fun h s => V j h (forget s)) h
      (label (N j + 1) s) := fun j h => one_le_metricV (ticks_lawful hl (hd.bound j) _ _)
    (ticks_sound hs _ hu.hp _ _) hu.hp.le (fun h s => hV1 j h _) h _
  have hP : ∀ j, (Hy.ticks (N j) m.p₀ (n j) (t j)).metricP m (fun h s => V j h (forget s))
      (label (N j + 1) s) = levelL m.η (lowWeight m.ζ m.ξ m.η Hy.humans fun h =>
        (Hy.ticks (N j) m.p₀ (n j) (t j)).metricV m (fun h s => V j h (forget s)) h
          (label (N j + 1) s)) := fun j =>
    levelP_eq_levelL m.ζ m.ξ hu.hη.ne' hs.humans_pos fun h => one_pos.trans_le (hone j h)
  simp only [hP]
  rw [timeP, levelP_eq_levelL m.ζ m.ξ hu.hη.ne' hs.humans_pos hpos]
  refine tendsto_levelL hu.hη.ne' m.ζ (hd.grow.eventually_gt_atTop 0)
    (lowWeight_pos _ _ _ hs.humans_pos hpos) ?_
  refine (tendsto_lowWeight m.ζ m.ξ m.η hs.humans_pos hpos fun h =>
    tendsto_count_dense hl hs hu.hp hd h (hV h) s).congr' ?_
  filter_upwards [hd.grow.eventually_gt_atTop 0] with j hj
  rw [lowWeight_mul hu.hξ.ne' (inv_pos.2 hj) (fun h => (hs.humans_pos h).le)
    fun h => one_pos.le.trans (hone j h), Real.inv_rpow hj.le, Real.rpow_neg hj.le, inv_inv]

end Dense

end Hierarchy

end SafeAgents
