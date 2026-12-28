import Trial.Power.RefineTimeDense

/-!
# Holding the power over a stay: how far the long-term power can be off

The published formula for the long-term power gives a whole stay the power at its beginning. One can
instead follow the power through the stay, as the limit of ever denser records does
(`RefineTimeDense.lean`). This file compares the two for a family of counts, in which a stay of the
length `d` adds `α + λ ∫₀^d e^(−ζ ω_H t) dt` (`rateCount`): `α` for the event with which the stay
begins, and `λ` for the events that a finer model would record. The published count is the case
`α = 1`, `λ = 0`, the count of time the case `α = 0`, `λ = 1`.

* At the time `τ` of a stay `α + e^(ζ ω_H τ) (V − α − λ ∫₀^τ e^(−ζ ω_H t) dt)` lies ahead, for the
  count `V` at the beginning. `rateVL` adds up the lack of power of these counts over the stay,
  `heldVL` takes the lack of power at the beginning for the whole stay. `heldVL_note`: with `α = 1`,
  `λ = 0` the latter is the published count of powerlessness; `rateVL_time`: with `α = 0`, `λ = 1`
  the former is the one in continuous time.
* **`rateVL_bounds`, `rateL_bounds`**: if at every stay the unrecorded events are at most the share
  `δ` of what lies ahead of every player, and no stay is longer than `ℓ'`, then
  `heldL + (1/ζ) log₂ (1 − δ) ≤ rateL ≤ heldL + ω_H ℓ' / ln 2`.
* **`metricL_bounds`**: so with the published count the long-term power that follows the power is at
  least the published one, and more by at most `ω_H ℓ' / ln 2` bits. For stays that are short beside
  the time scale of the discount of the persons it does not matter which is taken.
* **`heldVL_lt`**: with unrecorded events and without a discount of the persons the power falls
  during every stay that takes time, and holding it finds too little powerlessness.
-/

open MeasureTheory Filter Topology

namespace SafeAgents

variable {H A Ar ι : Type} {St : ι → Type}

namespace Hierarchy

/-- The count of powerlessness grows with the values of the stays and at the edge.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hs`, `hf`: it is lawful and sound, and its moves lower the rank
* `w`, `w'`, `hw`: the values of the stays, the first ones at most the second ones where one can
  stay (the first two implicit)
* `discR`, `hd`: the discount function of the robot, not negative (the first one implicit)
* `VL`, `VL'`, `hb`: the values at the edge, the first ones at most the second ones (the first two
  implicit)
* `s`: the situation

The result is an inequality. -/
theorem stayLow_mono {D : Type} {Hy : Hierarchy ℝ D H A Ar ι St} (hl : Hy.Lawful) (hs : Hy.Sound)
    (hf : Hy.FlowLaw) {w w' : Sit ι St → ℝ}
    (hw : ∀ s, Hy.hand s = none → Hy.atEdge s = false → w s ≤ w' s) {discR : D → ℝ}
    (hd : ∀ d, 0 ≤ discR d) {VL VL' : Sit ι St → ℝ} (hb : ∀ s, VL s ≤ VL' s) (s : Sit ι St) :
    Hy.stayLow w discR VL s ≤ Hy.stayLow w' discR VL' s := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | some μ' =>
      rw [stayLow_hand hl hf _ _ _ hμ, stayLow_hand hl hf _ _ _ hμ]
      exact Meas.expect_mono (hs.hand_prob hμ).1 fun s' hs' =>
        ih _ (hn ▸ hl.hand s μ' hμ s' hs') s' rfl
    | none =>
      cases ha : Hy.atEdge s with
      | true =>
        rw [stayLow_edge hl hf _ _ _ hμ ha, stayLow_edge hl hf _ _ _ hμ ha]
        exact hb s
      | false =>
        rcases s with _ | ⟨⟨i, x⟩, up⟩
        · exact absurd ha (by simp [atEdge])
        · rw [stayLow_move hl hf _ _ _ hμ ha, stayLow_move hl hf _ _ _ hμ ha]
          exact add_le_add (hw _ hμ ha) (Meas.expect_mono ((hs.model i).move_prob x ha).1
            fun y hy => mul_le_mul_of_nonneg_left (ih _ (hn ▸ hf i x up hμ ha y hy) _ rfl) (hd _))

/-! ### The counts of the family, and the two counts of powerlessness -/

/-- **The count with a value `α` for each stay and events at the rate `λ` during it.**

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `ℓ`: the length of each stay
* `α`, `lam`: the value of a stay, and the rate
* `W`: the counts at the edge
* `h`: the player

The result is a function on the situations. -/
noncomputable def rateCount (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (α lam : ℝ) (W : H → Sit ι St → ℝ) (h : H) : Sit ι St → ℝ :=
  Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
    (fun i x => α + lam * stayLen (m.ζ * m.ωH) (ℓ i x)) W h

/-- With `α = 1` and `λ = 0` this is the count of the metric.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `W`, `h`: as in `rateCount`

The result is an equality of functions. -/
theorem rateCount_note (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar) (ℓ : (i : ι) → St i → ℝ)
    (W : H → Sit ι St → ℝ) (h : H) : Hy.rateCount m ℓ 1 0 W h = Hy.metricV m W h := by
  unfold rateCount metricV
  simp only [zero_mul, add_zero]
  exact stayCount_one _ _ _ _ _ _

/-- With `α = 0` and `λ = 1` it is the count of time.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `W`, `h`: as in `rateCount`

The result is an equality of functions. -/
theorem rateCount_time (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar) (ℓ : (i : ι) → St i → ℝ)
    (W : H → Sit ι St → ℝ) (h : H) : Hy.rateCount m ℓ 0 1 W h = Hy.timeCount m ℓ W h := by
  unfold rateCount timeCount
  simp only [one_mul, zero_add]

/-- **The count is at least what the present stay adds**, for any values of the stays that are not
negative, if the counts at the edge are not negative either.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `u`, `h0`: the values of the stays, not negative (the first one implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `h`: the player

The result has two parts: no count is negative, and at a situation where one can stay it is at
least what the stay adds. -/
theorem le_stayCount {Hy : Hierarchy ℝ ℝ H A Ar ι St} {m : MetricPar} (hl : Hy.Lawful)
    (hs : Hy.Sound) (hu : m.Usual) {u : (i : ι) → St i → ℝ} (h0 : ∀ i x, 0 ≤ u i x)
    {W : H → Sit ι St → ℝ} (hW : ∀ h s, 0 ≤ W h s) (h : H) :
    (∀ s, 0 ≤ Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u W h s) ∧
      ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
        u i x ≤ Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u W h (⟨i, x⟩ :: up) := by
  have hterm : ∀ i x y, 0 ≤ (Hy.model i).wayTerm (termReal m.ζ) m.p₀ (expFactor m.ωH) h x y :=
    fun i x y => mul_nonneg
      (Real.rpow_nonneg (div_nonneg (WayModel.wayW_pos (hs.model i) h y).le hu.hp.le) _)
      (Real.rpow_nonneg (Meas.expect_nonneg ((hs.model i).aim_sub h x y).1
        fun d _ => (expFactor_pos _ d).le) _)
  have hmove : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      (∀ y ∈ (Hy.model i).ways h x,
        0 ≤ Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u W h (⟨i, y.2⟩ :: up)) →
        u i x ≤ Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u W h (⟨i, x⟩ :: up) := by
    intro i x up hh hx hpos
    rw [stayCount_move hl _ _ _ _ _ _ hh hx]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun y hy => mul_nonneg (hterm i x y) (hpos y hy))
  have hall : ∀ s, 0 ≤ Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u W h s := fun s => by
    induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
    | _ n ih =>
      cases hμ : Hy.hand s with
      | some μ' =>
        rw [stayCount_hand hl _ _ _ _ _ _ hμ]
        exact Meas.expect_nonneg (hs.hand_prob hμ).1 fun s' hs' =>
          ih _ (hn ▸ hl.hand s μ' hμ s' hs') s' rfl
      | none =>
        cases ha : Hy.atEdge s with
        | true =>
          rw [stayCount_edge hl _ _ _ _ _ _ hμ ha]
          exact hW h s
        | false =>
          rcases s with _ | ⟨⟨i, x⟩, up⟩
          · exact absurd ha (by simp [atEdge])
          · exact (h0 i x).trans
              (hmove i x up hμ ha fun y hy => ih _ (hn ▸ hl.way i x up hμ ha h y hy) _ rfl)
  exact ⟨hall, fun i x up hh hx => hmove i x up hh hx fun y _ => hall _⟩

/-- **More for each stay, more for the count**: if each stay counts `v` more, then the count at a
stay grows by at least the `v` of this stay.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `u`: the values of the stays
* `v`, `h0`: what is added to them, not negative (the first one implicit)
* `W`: the counts at the edge
* `h`: the player

The result has two parts: no count falls, and the bound at a situation where one can stay. -/
theorem add_le_stayCount {Hy : Hierarchy ℝ ℝ H A Ar ι St} {m : MetricPar} (hl : Hy.Lawful)
    (hs : Hy.Sound) (hu : m.Usual) (u : (i : ι) → St i → ℝ) {v : (i : ι) → St i → ℝ}
    (h0 : ∀ i x, 0 ≤ v i x) (W : H → Sit ι St → ℝ) (h : H) :
    (∀ s, Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u W h s ≤
      Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x => u i x + v i x) W h s) ∧
      ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
        Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) u W h (⟨i, x⟩ :: up) + v i x ≤
          Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x => u i x + v i x) W h
            (⟨i, x⟩ :: up) := by
  have e := fun s => congrFun (stayCount_add hl (termReal m.ζ) m.p₀ (expFactor m.ωH) u v W
    (fun _ _ => 0) h) s
  simp only [add_zero] at e
  obtain ⟨h1, h2⟩ := le_stayCount hl hs hu h0 (W := fun _ _ => 0) (fun _ _ => le_rfl) h
  exact ⟨fun s => by rw [e]; exact le_add_of_nonneg_right (h1 s),
    fun i x up hh hx => by rw [e]; exact add_le_add le_rfl (h2 i x up hh hx)⟩

/-- **The count is at least what the present stay adds**, if the counts at the edge are not
negative.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`, `α`, `lam`, `W`: as in `rateCount` (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `hℓ`, `hα`, `hlam`, `hW`: the lengths, `α`, the rate and the counts at the edge are not negative
* `h`: the player

The result has two parts: no count is negative, and at a situation where one can stay it is at
least what the stay adds. -/
theorem le_rateCount {Hy : Hierarchy ℝ ℝ H A Ar ι St} {m : MetricPar} {ℓ : (i : ι) → St i → ℝ}
    {α lam : ℝ} {W : H → Sit ι St → ℝ} (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual)
    (hℓ : ∀ i x, 0 ≤ ℓ i x) (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hW : ∀ h s, 0 ≤ W h s) (h : H) :
    (∀ s, 0 ≤ Hy.rateCount m ℓ α lam W h s) ∧ ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none →
      (Hy.model i).terminal x = false → α + lam * stayLen (m.ζ * m.ωH) (ℓ i x) ≤
        Hy.rateCount m ℓ α lam W h (⟨i, x⟩ :: up) :=
  le_stayCount hl hs hu
    (fun i x => add_nonneg hα (mul_nonneg hlam (stayLen_nonneg _ (hℓ i x)))) hW h

variable [Fintype H]

/-- **The lack of power at a time of a stay**, for the counts that lie ahead at this time.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `α`, `lam`, `W`: as in `rateCount`
* `s`: the situation
* `τ`: the time since the beginning of the stay

The result is a real number. -/
noncomputable def rateLow (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (α lam : ℝ) (W : H → Sit ι St → ℝ) (s : Sit ι St) (τ : ℝ) : ℝ :=
  lowWeight m.ζ m.ξ m.η Hy.humans fun h => α + expFactor (m.ζ * m.ωH) (-τ) *
    (Hy.rateCount m ℓ α lam W h s - α - lam * stayLen (m.ζ * m.ωH) τ)

/-- What a stay adds if the power is followed through it.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `α`, `lam`, `W`: as in `rateCount`
* the last argument: the situation

The result is a real number (0 for the empty list, which is no situation). -/
noncomputable def rateStay (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (α lam : ℝ) (W : H → Sit ι St → ℝ) : Sit ι St → ℝ
  | [] => 0
  | ix :: up => ∫ τ in (0 : ℝ)..ℓ ix.1 ix.2,
      expFactor m.ωr τ * Hy.rateLow m ℓ α lam W (ix :: up) τ

/-- **The count of powerlessness that follows the power through every stay.**

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `α`, `lam`, `W`: as in `rateCount`
* `VLbar`: the values at the edge

The result is a function on the situations. -/
noncomputable def rateVL (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (α lam : ℝ) (W : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) :
    Sit ι St → ℝ :=
  Hy.stayLow (Hy.rateStay m ℓ α lam W) (expFactor m.ωr) VLbar

/-- **The count of powerlessness that holds the power at the beginning of every stay.**

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `α`, `lam`, `W`: as in `rateCount`
* `VLbar`: the values at the edge

The result is a function on the situations. -/
noncomputable def heldVL (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (α lam : ℝ) (W : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) :
    Sit ι St → ℝ :=
  Hy.lowCount (fun s => (2 : ℝ) ^ (-(m.η * levelP m.ξ Hy.humans fun h =>
    levelI m.ζ (Hy.rateCount m ℓ α lam W h s)))) (stayExp m.ωr) (expFactor m.ωr) VLbar

/-- The long-term power that follows the power through every stay.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `α`, `lam`, `W`, `VLbar`: as in `rateVL`
* `s`: the situation

The result is a real number. -/
noncomputable def rateL (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (α lam : ℝ) (W : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ)
    (s : Sit ι St) : ℝ :=
  levelL m.η (Hy.rateVL m ℓ α lam W VLbar s)

/-- The long-term power that holds the power at the beginning of every stay.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `α`, `lam`, `W`, `VLbar`: as in `heldVL`
* `s`: the situation

The result is a real number. -/
noncomputable def heldL (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (α lam : ℝ) (W : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ)
    (s : Sit ι St) : ℝ :=
  levelL m.η (Hy.heldVL m ℓ α lam W VLbar s)

/-- **Holding the power with `α = 1` and `λ = 0` is the published count of powerlessness.**

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `W`, `VLbar`: as in `heldVL`

The result is an equality of functions. -/
theorem heldVL_note (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar) (ℓ : (i : ι) → St i → ℝ)
    (W : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) :
    Hy.heldVL m ℓ 1 0 W VLbar = Hy.metricVL m W VLbar := by
  unfold heldVL
  simp only [rateCount_note]
  rfl

/-- **Following the power with `α = 0` and `λ = 1` is the count of powerlessness in continuous
time.**

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `W`, `VLbar`: as in `rateVL`

The result is an equality of functions. -/
theorem rateVL_time (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar) (ℓ : (i : ι) → St i → ℝ)
    (W : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) :
    Hy.rateVL m ℓ 0 1 W VLbar = Hy.timeVL m ℓ W VLbar := by
  have e : Hy.rateStay m ℓ 0 1 W = Hy.timeStay m ℓ W := by
    funext s
    cases s with
    | nil => rfl
    | cons ix up =>
      unfold rateStay timeStay rateLow timeLow
      simp only [rateCount_time, zero_add, sub_zero, one_mul]
  unfold rateVL timeVL
  rw [e]

/-- The weight of powerlessness falls strictly with the counts.

* `H`, `[Fintype H]`, `[Nonempty H]`: the players, finitely many, at least one (implicit)
* `ζ`, `ξ`, `η`, `hζ`, `hξ`, `hη`: the exponents, positive (the first three implicit)
* `ω`, `hω`: the weights of the players, positive (the first one implicit)
* `V`, `V'`, `hV`, `h`: the counts, the first ones positive and below the second ones (the first two
  implicit)

The result is an inequality. -/
theorem lowWeight_lt [Nonempty H] {ζ ξ η : ℝ} (hζ : 0 < ζ) (hξ : 0 < ξ) (hη : 0 < η) {ω : H → ℝ}
    (hω : ∀ h, 0 < ω h) {V V' : H → ℝ} (hV : ∀ h, 0 < V h) (h : ∀ h, V h < V' h) :
    lowWeight ζ ξ η ω V' < lowWeight ζ ξ η ω V :=
  Real.rpow_lt_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (hω i).le
      (Real.rpow_nonneg ((hV i).trans (h i)).le _))
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg (hV i) (h i) (neg_lt_zero.2 (div_pos hξ hζ))) (hω i))
    (div_pos hη hξ)

/-! ### One stay -/

/-- **The data of one stay**: what lies ahead at its beginning is positive, at least what the stay
adds, and the unrecorded events are at most a share of it.

* `H`: the players (implicit)
* `ρ`: the rate `ζ ω_H` of the discount
* `α`, `lam`: the value of a stay, and the rate of the unrecorded events
* `d`: the length of the stay
* `δ`: the share
* `C`: the count of each player at the beginning

The result is a proposition. -/
structure StayData {H : Type} (ρ α lam d δ : ℝ) (C : H → ℝ) : Prop where
  /-- the counts are positive -/
  pos : ∀ h, 0 < C h
  /-- they are at least what the stay adds -/
  rest : ∀ h, α + lam * stayLen ρ d ≤ C h
  /-- the unrecorded events are at most the share `δ` of them -/
  share : ∀ h, lam * stayLen ρ d ≤ δ * C h

omit [Fintype H] in
/-- **How far a count can move during a stay.**

* `H`: the players (implicit)
* `ρ`, `α`, `lam`, `d`, `δ`, `C`, `hD`: the data of the stay (the first six implicit)
* `hρ`, `hα`, `hlam`: the rate of the discount, the value of a stay and the rate of the events are
  not negative
* `τ`, `hτ`: a time of the stay (the first one implicit)
* `h`: the player

The result has two parts, a bound from below and a bound from above. -/
theorem StayData.bounds {ρ α lam d δ : ℝ} {C : H → ℝ} (hD : StayData ρ α lam d δ C) (hρ : 0 ≤ ρ)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 d) (h : H) :
    (1 - δ) * C h ≤ α + expFactor ρ (-τ) * (C h - α - lam * stayLen ρ τ) ∧
      α + expFactor ρ (-τ) * (C h - α - lam * stayLen ρ τ) ≤ (expFactor ρ d)⁻¹ * C h := by
  have h1 : lam * stayLen ρ τ ≤ lam * stayLen ρ d :=
    mul_le_mul_of_nonneg_left (stayLen_mono _ hτ.2) hlam
  have h2 : 0 ≤ lam * stayLen ρ τ := mul_nonneg hlam (stayLen_nonneg _ hτ.1)
  have hE1 : 1 ≤ expFactor ρ (-τ) := by
    unfold expFactor
    rw [mul_neg, neg_neg]
    exact Real.one_le_exp (mul_nonneg hρ hτ.1)
  have hE2 : expFactor ρ (-τ) ≤ (expFactor ρ d)⁻¹ := by
    unfold expFactor
    rw [← Real.exp_neg, mul_neg, neg_neg, neg_neg]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτ.2 hρ)
  have h3 := hD.rest h
  have h4 := hD.share h
  have h5 := (hD.pos h).le
  constructor
  · nlinarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hE2 h5)
    nlinarith

section Bounds

variable [Nonempty H] {Hy : Hierarchy ℝ ℝ H A Ar ι St} {m : MetricPar} {ℓ : (i : ι) → St i → ℝ}
  {α lam : ℝ} {W : H → Sit ι St → ℝ}

/-- The lack of power during a stay is continuous in time.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`, `α`, `lam`, `W`: as in
  `rateLow`, with at least one player (implicit)
* `hs`, `hu`, `hα`, `hlam`: the hierarchy is sound, the parameters have the usual signs, and `α` and
  the rate are not negative
* `s`, `d`, `δ`, `hδ`, `hD`: a situation with the data of a stay, for a share below 1 (the first
  three implicit)

The result is continuity on the times from 0 to `d`. -/
theorem continuousOn_rateLow (hs : Hy.Sound) (hu : m.Usual) (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {s : Sit ι St} {d δ : ℝ} (hδ : δ < 1)
    (hD : StayData (m.ζ * m.ωH) α lam d δ fun h => Hy.rateCount m ℓ α lam W h s) :
    ContinuousOn (Hy.rateLow m ℓ α lam W s) (Set.Icc 0 d) := by
  have hc : Continuous (expFactor (m.ζ * m.ωH)) := continuous_expFactor _
  have hS : Continuous (stayLen (m.ζ * m.ωH)) :=
    intervalIntegral.continuous_primitive (fun _ _ => hc.intervalIntegrable _ _) 0
  have hV : ∀ h, ∀ τ ∈ Set.Icc 0 d, 0 < α + expFactor (m.ζ * m.ωH) (-τ) *
      (Hy.rateCount m ℓ α lam W h s - α - lam * stayLen (m.ζ * m.ωH) τ) := fun h τ hτ =>
    (mul_pos (sub_pos.2 hδ) (hD.pos h)).trans_le
      (hD.bounds (mul_nonneg hu.hζ.le hu.hH) hα hlam hτ h).1
  refine ContinuousOn.rpow_const (continuousOn_finsetSum _ fun h _ => continuousOn_const.mul
    ((continuous_const.add ((hc.comp continuous_neg).mul
      (continuous_const.sub (continuous_const.mul hS)))).continuousOn.rpow_const
        fun τ hτ => Or.inl (hV h τ hτ).ne')) fun τ hτ => Or.inl ?_
  exact (Finset.sum_pos (fun h _ => mul_pos (hs.humans_pos h)
    (Real.rpow_pos_of_pos (hV h τ hτ) _)) Finset.univ_nonempty).ne'

omit [Nonempty H] in
/-- **How far the lack of power can move during a stay.**

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`, `α`, `lam`, `W`: as in `rateLow`
  (implicit)
* `hs`, `hu`, `hα`, `hlam`: the hierarchy is sound, the parameters have the usual signs, and `α` and
  the rate are not negative
* `s`, `d`, `δ`, `hδ`, `hD`: a situation with the data of a stay, for a share below 1 (the first
  three implicit)
* `τ`, `hτ`: a time of the stay (the first one implicit)

The result has two parts, a bound from below and a bound from above, both by the lack of power at
the beginning. -/
theorem rateLow_bounds (hs : Hy.Sound) (hu : m.Usual) (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {s : Sit ι St} {d δ : ℝ} (hδ : δ < 1)
    (hD : StayData (m.ζ * m.ωH) α lam d δ fun h => Hy.rateCount m ℓ α lam W h s) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 d) :
    expFactor (m.ζ * m.ωH) d ^ (m.η / m.ζ) *
        lowWeight m.ζ m.ξ m.η Hy.humans (fun h => Hy.rateCount m ℓ α lam W h s) ≤
          Hy.rateLow m ℓ α lam W s τ ∧
      Hy.rateLow m ℓ α lam W s τ ≤ (1 - δ)⁻¹ ^ (m.η / m.ζ) *
        lowWeight m.ζ m.ξ m.η Hy.humans fun h => Hy.rateCount m ℓ α lam W h s := by
  have hω : ∀ h, 0 ≤ Hy.humans h := fun h => (hs.humans_pos h).le
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ
  have hb := hD.bounds (mul_nonneg hu.hζ.le hu.hH) hα hlam hτ
  constructor
  · refine le_of_eq_of_le ?_ (lowWeight_anti hu.hζ hu.hξ hu.hη hω
      (fun h => (mul_pos h1δ (hD.pos h)).trans_le (hb h).1) fun h => (hb h).2)
    rw [lowWeight_mul hu.hξ.ne' (inv_pos.2 (expFactor_pos _ _)) hω fun h => (hD.pos h).le,
      Real.inv_rpow (expFactor_pos _ _).le, Real.rpow_neg (expFactor_pos _ _).le, inv_inv]
  · refine (lowWeight_anti hu.hζ hu.hξ hu.hη hω (fun h => mul_pos h1δ (hD.pos h))
      fun h => (hb h).1).trans_eq ?_
    rw [lowWeight_mul hu.hξ.ne' h1δ hω fun h => (hD.pos h).le, Real.inv_rpow h1δ.le,
      Real.rpow_neg h1δ.le]

/-- **One stay with the power held**, as an integral.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`, `α`, `lam`, `W`: as in
  `heldVL`, with at least one player (implicit)
* `hs`, `hr`: the hierarchy is sound, and the discount rate of the robot is positive
* `ix`, `up`, `ht`: the situation, whose state is not terminal (the first two implicit)
* `d`, `hm`: the length that every move from here takes (the first one implicit)
* `hpos`: the counts are positive

The result is an equality. -/
theorem heldStay_eq (hs : Hy.Sound) (hr : 0 < m.ωr) {ix : Σ i, St i} {up : Sit ι St}
    (ht : (Hy.model ix.1).terminal ix.2 = false) {d : ℝ}
    (hm : ∀ y ∈ ((Hy.model ix.1).moveLaw ix.2).support, y.1 = d)
    (hpos : ∀ h, 0 < Hy.rateCount m ℓ α lam W h (ix :: up)) :
    (2 : ℝ) ^ (-(m.η * levelP m.ξ Hy.humans fun h =>
        levelI m.ζ (Hy.rateCount m ℓ α lam W h (ix :: up)))) * Hy.stayOf (stayExp m.ωr) (ix :: up) =
      ∫ τ in (0 : ℝ)..d, expFactor m.ωr τ *
        lowWeight m.ζ m.ξ m.η Hy.humans fun h => Hy.rateCount m ℓ α lam W h (ix :: up) := by
  have e : Hy.stayOf (stayExp m.ωr) (ix :: up) = ∫ τ in (0 : ℝ)..d, expFactor m.ωr τ := by
    rw [← stayExp_eq_integral hr.ne', stayOf, Meas.expect_congr (g := fun _ => stayExp m.ωr d)
      fun y hy => by rw [hm y hy], expect_const, ((hs.model ix.1).move_prob ix.2 ht).2, one_mul]
  rw [e, two_rpow_neg_levelP m.ζ m.ξ m.η Hy.humans _ hpos (Finset.sum_pos
    (fun h _ => mul_pos (hs.humans_pos h) (Real.rpow_pos_of_pos (hpos h) _)) Finset.univ_nonempty),
    mul_comm, ← intervalIntegral.integral_mul_const]

/-! ### Bounds -/

/-- **Following the power against holding it**, for the count of powerlessness. The factors are the
largest discount of the persons over a stay and the smallest share that is left without the
unrecorded events of a stay.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`, `α`, `lam`, `W`: as in
  `rateVL`, with at least one player (implicit)
* `hl`, `hs`, `hf`: the hierarchy is lawful and sound, and its moves lower the rank
* `hu`: the parameters have the usual signs
* `hα`, `hlam`: `α` and the rate are not negative
* `hℓ`: no length is negative
* `hm`: from every state every move takes the length of the stay
* `ℓ'`, `hℓ0`, `hℓ'`: a number that is not negative; no stay is longer (the first one implicit)
* `δ`, `hδ0`, `hδ`: a share from 0 to 1, not 1 (the first one implicit)
* `hD`: every situation where one can stay has the data of a stay with this share
* `VL'`, `hb`: the values at the edge, not negative (the first one implicit)
* `s`: the situation

The result has two parts, a bound from below and a bound from above. -/
theorem rateVL_bounds (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x)
    {ℓ' : ℝ} (hℓ0 : 0 ≤ ℓ') (hℓ' : ∀ i x, ℓ i x ≤ ℓ') {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hD : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      StayData (m.ζ * m.ωH) α lam (ℓ i x) δ fun h => Hy.rateCount m ℓ α lam W h (⟨i, x⟩ :: up))
    {VL' : Sit ι St → ℝ} (hb : ∀ s, 0 ≤ VL' s) (s : Sit ι St) :
    expFactor (m.ζ * m.ωH) ℓ' ^ (m.η / m.ζ) * Hy.heldVL m ℓ α lam W VL' s ≤
        Hy.rateVL m ℓ α lam W VL' s ∧
      Hy.rateVL m ℓ α lam W VL' s ≤ (1 - δ)⁻¹ ^ (m.η / m.ζ) * Hy.heldVL m ℓ α lam W VL' s := by
  have hρ : 0 ≤ m.ζ * m.ωH := mul_nonneg hu.hζ.le hu.hH
  have hq : 0 ≤ m.η / m.ζ := (div_pos hu.hη hu.hζ).le
  have hc := continuous_expFactor m.ωr
  -- one stay
  have key : ∀ s, Hy.hand s = none → Hy.atEdge s = false →
      expFactor (m.ζ * m.ωH) ℓ' ^ (m.η / m.ζ) * ((2 : ℝ) ^ (-(m.η * levelP m.ξ Hy.humans fun h =>
        levelI m.ζ (Hy.rateCount m ℓ α lam W h s))) * Hy.stayOf (stayExp m.ωr) s) ≤
          Hy.rateStay m ℓ α lam W s ∧
      Hy.rateStay m ℓ α lam W s ≤ (1 - δ)⁻¹ ^ (m.η / m.ζ) *
        ((2 : ℝ) ^ (-(m.η * levelP m.ξ Hy.humans fun h =>
          levelI m.ζ (Hy.rateCount m ℓ α lam W h s))) * Hy.stayOf (stayExp m.ωr) s) := by
    intro s hh he
    rcases s with _ | ⟨⟨i, x⟩, up⟩
    · exact absurd he (by simp [atEdge])
    have hd := hD i x up hh he
    have hcont : ContinuousOn (fun τ => expFactor m.ωr τ * Hy.rateLow m ℓ α lam W (⟨i, x⟩ :: up) τ)
        (Set.uIcc 0 (ℓ i x)) := by
      rw [Set.uIcc_of_le (hℓ i x)]
      exact hc.continuousOn.mul (continuousOn_rateLow hs hu hα hlam hδ hd)
    have hB := (lowWeight_pos m.ζ m.ξ m.η hs.humans_pos hd.pos).le
    have hc' : ∀ C, IntervalIntegrable (fun τ => C * (expFactor m.ωr τ * lowWeight m.ζ m.ξ m.η
        Hy.humans fun h => Hy.rateCount m ℓ α lam W h (⟨i, x⟩ :: up))) volume 0 (ℓ i x) := fun C =>
      (continuous_const.mul (hc.mul continuous_const)).intervalIntegrable _ _
    rw [heldStay_eq hs hu.hr he (hm i x he) hd.pos, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    constructor
    · refine intervalIntegral.integral_mono_on (hℓ i x) (hc' _) hcont.intervalIntegrable
        fun τ hτ => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (expFactor_pos _ _).le ?_ hq) hB)
          (rateLow_bounds hs hu hα hlam hδ hd hτ).1) (expFactor_pos _ _).le
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hℓ' i x) hρ))
    · refine intervalIntegral.integral_mono_on (hℓ i x) hcont.intervalIntegrable (hc' _)
        fun τ hτ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (rateLow_bounds hs hu hα hlam hδ hd hτ).2
        (expFactor_pos _ _).le
  have hlo : expFactor (m.ζ * m.ωH) ℓ' ^ (m.η / m.ζ) ≤ 1 :=
    Real.rpow_le_one (expFactor_pos _ _).le (expFactor_le_one hρ hℓ0) hq
  have hhi : 1 ≤ (1 - δ)⁻¹ ^ (m.η / m.ζ) :=
    Real.one_le_rpow ((one_le_inv₀ (sub_pos.2 hδ)).2 (sub_le_self _ hδ0)) hq
  rw [heldVL, lowCount_eq_stayLow]
  constructor
  · rw [← stayLow_smul hl hf]
    exact stayLow_mono hl hs hf (fun s hh he => (key s hh he).1) (fun d => (expFactor_pos _ d).le)
      (fun s => mul_le_of_le_one_left (hb s) hlo) s
  · rw [← stayLow_smul hl hf]
    exact stayLow_mono hl hs hf (fun s hh he => (key s hh he).2) (fun d => (expFactor_pos _ d).le)
      (fun s => le_mul_of_one_le_left (hb s) hhi) s

/-- **Without a discount of the persons, holding the power finds too little powerlessness** at every
stay that takes time and during which unrecorded events come: the power falls during the stay.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`, `α`, `lam`, `W`, `hl`,
  `hs`, `hf`, `hu`, `hα`, `hℓ`, `hm`, `ℓ'`, `hℓ0`, `hℓ'`, `δ`, `hδ0`, `hδ`, `hD`, `VL'`, `hb`: as in
  `rateVL_bounds`
* `hlam`: the rate is positive
* `h0`: the discount rate of the persons is 0
* `i`, `x`, `up`, `hh`, `hx`, `hpos`: a situation where one can stay, with a stay that takes time
  (the first three implicit)

The result is an inequality. -/
theorem heldVL_lt (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    (hα : 0 ≤ α) (hlam : 0 < lam) (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x)
    {ℓ' : ℝ} (hℓ0 : 0 ≤ ℓ') (hℓ' : ∀ i x, ℓ i x ≤ ℓ') {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hD : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      StayData (m.ζ * m.ωH) α lam (ℓ i x) δ fun h => Hy.rateCount m ℓ α lam W h (⟨i, x⟩ :: up))
    {VL' : Sit ι St → ℝ} (hb : ∀ s, 0 ≤ VL' s) (h0 : m.ωH = 0) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) (hpos : 0 < ℓ i x) :
    Hy.heldVL m ℓ α lam W VL' (⟨i, x⟩ :: up) < Hy.rateVL m ℓ α lam W VL' (⟨i, x⟩ :: up) := by
  have hc := continuous_expFactor m.ωr
  have h1 : ∀ d, expFactor (m.ζ * m.ωH) d = 1 := fun d => by
    rw [h0, mul_zero, expFactor, zero_mul, neg_zero, Real.exp_zero]
  have hall : ∀ s, Hy.heldVL m ℓ α lam W VL' s ≤ Hy.rateVL m ℓ α lam W VL' s := fun s => by
    have h2 := (rateVL_bounds hl hs hf hu hα hlam.le hℓ hm hℓ0 hℓ' hδ0 hδ hD hb s).1
    rwa [h1, Real.one_rpow, one_mul] at h2
  have hd := hD i x up hh hx
  have hle : ∀ τ ∈ Set.Icc 0 (ℓ i x), (lowWeight m.ζ m.ξ m.η Hy.humans fun h =>
      Hy.rateCount m ℓ α lam W h (⟨i, x⟩ :: up)) ≤ Hy.rateLow m ℓ α lam W (⟨i, x⟩ :: up) τ :=
    fun τ hτ => by
      have h2 := (rateLow_bounds hs hu hα hlam.le hδ hd hτ).1
      rwa [h1, Real.one_rpow, one_mul] at h2
  have h2 := hall
  rw [heldVL, lowCount_eq_stayLow] at h2 ⊢
  rw [rateVL, stayLow_move hl hf _ _ _ hh hx, stayLow_move hl hf _ _ _ hh hx,
    heldStay_eq hs hu.hr hx (hm i x hx) hd.pos]
  refine add_lt_add_of_lt_of_le ?_ (Meas.expect_mono ((hs.model i).move_prob x hx).1 fun y _ =>
    mul_le_mul_of_nonneg_left (h2 _) (expFactor_pos _ _).le)
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpos
    (hc.mul continuous_const).continuousOn
    (hc.continuousOn.mul (continuousOn_rateLow hs hu hα hlam.le hδ hd)) (fun τ hτ =>
      mul_le_mul_of_nonneg_left (hle τ ⟨hτ.1.le, hτ.2⟩) (expFactor_pos _ _).le)
    ⟨ℓ i x, ⟨hpos.le, le_rfl⟩, mul_lt_mul_of_pos_left ?_ (expFactor_pos _ _)⟩
  have hS : 0 < lam * stayLen (m.ζ * m.ωH) (ℓ i x) := mul_pos hlam (stayLen_pos _ hpos)
  refine lowWeight_lt hu.hζ hu.hξ hu.hη hs.humans_pos (fun h => ?_) fun h => ?_
  · exact (mul_pos (sub_pos.2 hδ) (hd.pos h)).trans_le (hd.bounds (mul_nonneg hu.hζ.le hu.hH) hα
      hlam.le ⟨hpos.le, le_rfl⟩ h).1
  · rw [h1]
    linarith

/-- **Following the power against holding it**, for the long-term power: the first is less by at
most `(1/ζ) log₂ (1/(1 − δ))` bits and more by at most `ω_H ℓ' / ln 2` bits.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`, `α`, `lam`, `W`, `hl`,
  `hs`, `hf`, `hu`, `hα`, `hlam`, `hℓ`, `hm`, `ℓ'`, `hℓ0`, `hℓ'`, `δ`, `hδ0`, `hδ`, `hD`: as in
  `rateVL_bounds`
* `VL'`, `hb`: the values at the edge, positive (the first one implicit)
* `s`: the situation

The result has two parts, a bound from below and a bound from above. -/
theorem rateL_bounds (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x)
    {ℓ' : ℝ} (hℓ0 : 0 ≤ ℓ') (hℓ' : ∀ i x, ℓ i x ≤ ℓ') {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hD : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      StayData (m.ζ * m.ωH) α lam (ℓ i x) δ fun h => Hy.rateCount m ℓ α lam W h (⟨i, x⟩ :: up))
    {VL' : Sit ι St → ℝ} (hb : ∀ s, 0 < VL' s) (s : Sit ι St) :
    Hy.heldL m ℓ α lam W VL' s + 1 / m.ζ * Real.logb 2 (1 - δ) ≤ Hy.rateL m ℓ α lam W VL' s ∧
      Hy.rateL m ℓ α lam W VL' s ≤ Hy.heldL m ℓ α lam W VL' s + m.ωH * ℓ' / Real.log 2 := by
  obtain ⟨h1, h2⟩ := rateVL_bounds hl hs hf hu hα hlam hℓ hm hℓ0 hℓ' hδ0 hδ hD
    (fun s => (hb s).le) s
  have ht : 0 < Hy.rateVL m ℓ α lam W VL' s := by
    refine stayLow_pos hl hs hf (fun s hh he => ?_) (expFactor_pos _) hb s
    rcases s with _ | ⟨⟨i, x⟩, up⟩
    · exact absurd he (by simp [atEdge])
    · refine intervalIntegral.integral_nonneg (hℓ i x) fun τ hτ =>
        mul_nonneg (expFactor_pos _ _).le (le_trans ?_
          (rateLow_bounds hs hu hα hlam hδ (hD i x up hh he) hτ).1)
      exact mul_nonneg (Real.rpow_nonneg (expFactor_pos _ _).le _)
        (lowWeight_pos _ _ _ hs.humans_pos (hD i x up hh he).pos).le
  have hd : 0 < (1 - δ)⁻¹ := inv_pos.2 (sub_pos.2 hδ)
  have hE := expFactor_pos (m.ζ * m.ωH) ℓ'
  have hh : 0 < Hy.heldVL m ℓ α lam W VL' s :=
    pos_of_mul_pos_right (ht.trans_le h2) (Real.rpow_pos_of_pos hd _).le
  have hanti : ∀ {x y : ℝ}, 0 < x → x ≤ y → levelL m.η y ≤ levelL m.η x := fun hx hxy =>
    mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_two hx hxy)
      (neg_nonpos.2 (one_div_pos.2 hu.hη).le)
  constructor
  · refine le_of_eq_of_le ?_ (hanti ht h2)
    rw [levelL_scaled hu.hη.ne' m.ζ hd hh, Real.logb_inv, heldL]
    ring
  · refine (hanti (mul_pos (Real.rpow_pos_of_pos hE _) hh) h1).trans_eq ?_
    rw [levelL_scaled hu.hη.ne' m.ζ hE hh, heldL, expFactor, Real.logb, Real.log_exp]
    have := hu.hζ.ne'
    field_simp
    ring

/-- **The published long-term power against the one that follows the power through every stay**, for
the published count: the second is at least the first, and more by at most `ω_H ℓ' / ln 2` bits.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `ℓ`, `W`, `hl`, `hs`, `hf`,
  `hu`, `hℓ`, `hm`, `ℓ'`, `hℓ0`, `hℓ'`: as in `rateVL_bounds`
* `hW`: the counts at the edge are at least 1
* `VL'`, `hb`: the values at the edge, positive (the first one implicit)
* `s`: the situation

The result has two parts, a bound from below and a bound from above. -/
theorem metricL_bounds (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x)
    {ℓ' : ℝ} (hℓ0 : 0 ≤ ℓ') (hℓ' : ∀ i x, ℓ i x ≤ ℓ') (hW : ∀ h s, 1 ≤ W h s)
    {VL' : Sit ι St → ℝ} (hb : ∀ s, 0 < VL' s) (s : Sit ι St) :
    Hy.metricL m W VL' s ≤ Hy.rateL m ℓ 1 0 W VL' s ∧
      Hy.rateL m ℓ 1 0 W VL' s ≤ Hy.metricL m W VL' s + m.ωH * ℓ' / Real.log 2 := by
  have h := rateL_bounds (α := 1) (lam := 0) (δ := 0) (W := W) hl hs hf hu zero_le_one le_rfl hℓ hm
    hℓ0 hℓ' le_rfl one_pos (fun i x up _ _ => by
      have h1 : ∀ h, 1 ≤ Hy.rateCount m ℓ 1 0 W h (⟨i, x⟩ :: up) := fun h => by
        rw [rateCount_note]
        exact one_le_metricV hl hs hu.hp.le hW h _
      exact ⟨fun h => one_pos.trans_le (h1 h), fun h => by rw [zero_mul, add_zero]; exact h1 h,
        fun h => by rw [zero_mul, zero_mul]⟩) hb s
  have e : Hy.heldL m ℓ 1 0 W VL' s = Hy.metricL m W VL' s := by
    rw [heldL, heldVL_note, metricL]
  rw [e, sub_zero, Real.logb_one, mul_zero, add_zero] at h
  exact h

end Bounds

end Hierarchy

end SafeAgents
