import SafeAgents.Core.Wait

/-!
# The metric's weights: laws of waiting times and their discount

The closure of the well-formed laws of waiting times; the mean duration and its condition; the laws
of the standard weight; the fit of a model's numbers to a metric's, exactly over the real numbers
and algebraically in an ordered field; `SameDiscount`; the terminal hazard, piece by piece. A
metric's weight takes, beside its rate `ω`, a factor function `χ`, where `χ d` stands for `e^(−ωd)`;
over the real numbers it is `expFactor ω`. Time is one real variable on a single scale, and no model
has a time unit (ruling 38).

Moved from `Trial/Models/Discount.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: `notes/model-design.md`,
Sections 2.3, 2.4, 2.7, 2.8 and 2.9.
-/

namespace SafeAgents

variable {K L : Type}

/-! ## Section 2.3: well-formed laws

`seq` and `mix` of well-formed laws are well-formed, `none` is well-formed, and `fixed d` is
well-formed for `0 ≤ d`, in an ordered semiring. -/

/-- The sequence of two well-formed laws is well-formed.  `l₁.seq l₂` is the law of `τ₁ + τ₂`, the
wait of `l₁` followed by that of `l₂`.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `l₁`, `l₂`: the two laws of waiting times
* `h₁`, `h₂`: the hypotheses that `l₁` and `l₂` are well-formed

The result is that `l₁.seq l₂` is well-formed. -/
theorem WaitLaw.WF.seq [Semiring K] [PartialOrder K] [IsOrderedRing K] {l₁ l₂ : WaitLaw K}
    (h₁ : l₁.WF) (h₂ : l₂.WF) : (l₁.seq l₂).WF := by
  refine ⟨FinDist.IsProb.bind h₁.1 fun _ _ _ => h₂.1.map _, fun ps hps p hp => ?_⟩
  obtain ⟨a, ha, hab⟩ := FinDist.Charges.of_bind hps
  obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 hab
  rcases List.mem_append.1 hp with h | h
  · exact h₁.2 a ha p h
  · exact h₂.2 b hb p h

/-- A mixture of well-formed laws, by a probability, is well-formed: the law that draws `i` from
`d` and then waits as `l i`.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `ι`: the indices of the components of the mixture
* `d`: the mixing law on the indices
* `l`: the component law of each index
* `hd`: the hypothesis that `d` is a probability
* `hl`: the hypothesis that every component charged by `d` is well-formed

The result is that `WaitLaw.mix d l` is well-formed. -/
theorem WaitLaw.WF.mix [Semiring K] [PartialOrder K] [IsOrderedRing K] {ι : Type}
    {d : FinDist K ι} {l : ι → WaitLaw K} (hd : d.IsProb) (hl : ∀ i, d.Charges i → (l i).WF) :
    (WaitLaw.mix d l).WF := by
  refine ⟨FinDist.IsProb.bind hd fun p hp hw => (hl p.1 ⟨p.2, hp, hw⟩).1, fun ps hps p hp => ?_⟩
  obtain ⟨i, hi, hb⟩ := FinDist.Charges.of_bind hps
  exact (hl i hi).2 ps hb p hp

/-- "No wait" (the law of `τ = 0`, the empty sequence of pieces) is well-formed.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring

The result is that `WaitLaw.none` is well-formed. -/
theorem WaitLaw.none_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] :
    (WaitLaw.none : WaitLaw K).WF :=
  ⟨FinDist.isProb_pure _, fun ps hps p hp => by
    rw [FinDist.Charges.of_pure hps] at hp; simp at hp⟩

/-- A fixed duration that is not negative is well-formed.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `d`: the duration
* `hd`: the hypothesis `0 ≤ d`

The result is that `WaitLaw.fixed d` is well-formed. -/
theorem WaitLaw.fixed_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : K} (hd : 0 ≤ d) :
    (WaitLaw.fixed d : WaitLaw K).WF :=
  ⟨FinDist.isProb_pure _, fun ps hps p hp => by
    rw [FinDist.Charges.of_pure hps] at hp
    obtain rfl := List.mem_singleton.1 hp
    exact hd⟩

/-- "No wait" is kept by a change of scalars.

* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: their semirings
* `φ`: the ring homomorphism from `K` to `L` applied to every number of the law

The result is `WaitLaw.none.mapK φ = WaitLaw.none`. -/
theorem WaitLaw.none_mapK [Semiring K] [Semiring L] (φ : K →+* L) :
    (WaitLaw.none : WaitLaw K).mapK φ = WaitLaw.none := by
  simp [WaitLaw.none, WaitLaw.mapK, FinDist.pure, FinDist.map, FinDist.mapK]

/-! ## Section 2.4: the mean duration

Rates and durations are measured on the one time scale (ruling 38). -/

/-- **The mean duration of a piece** `E[τ]`: `d` for the fixed duration `d`, `1/Λ` for a clock of
rate `Λ`, and `1/Λ − d s/(1 − s)` for a clock of rate `Λ` cut at `d` with survival probability
`s`.

* `K`: the scalars
* `[Field K]`: the division

The result is a function from pieces to their means in `K`. -/
def WaitPiece.mean [Field K] : WaitPiece K → K
  | .fixed d => d
  | .clock Λ => 1 / Λ
  | .cut Λ d s => 1 / Λ - d * s / (1 - s)

/-- **The mean duration of a law**: the pieces of a list follow each other, so
`E[τ] = ∑_{ps} l(ps) ∑_{p ∈ ps} E[τ_p]`.

* `K`: the scalars
* `[Field K]`: the division of the means of the pieces
* `l`: the law of the waiting time

The result is the mean, an element of `K`. -/
def WaitLaw.mean [Field K] (l : WaitLaw K) : K :=
  l.expect fun ps => (ps.map WaitPiece.mean).sum

/-- "No wait" has the mean duration 0.

* `K`: the scalars
* `[Field K]`: the division of the means

The result is `WaitLaw.none.mean = 0`. -/
theorem WaitLaw.mean_none [Field K] : (WaitLaw.none : WaitLaw K).mean = 0 := by
  simp [WaitLaw.mean, WaitLaw.none]

/-- A fixed duration is its own mean.

* `K`: the scalars
* `[Field K]`: the division of the means
* `d`: the duration

The result is `(WaitLaw.fixed d).mean = d`. -/
theorem WaitLaw.mean_fixed [Field K] (d : K) : (WaitLaw.fixed d : WaitLaw K).mean = d := by
  simp [WaitLaw.mean, WaitLaw.fixed, WaitPiece.mean]

/-- The mean of a cut clock is non-negative exactly under a link between its three numbers:
`0 ≤ 1/Λ − d s/(1 − s)` iff `Λ d s ≤ 1 − s`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `Λ`: the rate of the clock
* `d`: the time before which it rings
* `s`: the probability that it does not ring before `d`
* `hΛ`: the hypothesis `0 < Λ`
* `hs`: the hypothesis `s < 1`

The result is the equivalence. -/
theorem cut_mean_nonneg_iff [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Λ d s : K}
    (hΛ : 0 < Λ) (hs : s < 1) :
    0 ≤ (WaitPiece.cut Λ d s).mean ↔ Λ * d * s ≤ 1 - s := by
  have h1 : 0 < 1 - s := sub_pos.2 hs
  show 0 ≤ 1 / Λ - d * s / (1 - s) ↔ _
  rw [sub_nonneg, div_le_div_iff₀ h1 hΛ]
  constructor <;> intro h <;> nlinarith

/-! ## Section 2.7: the standard weight, and how a model's numbers fit a metric's

`WaitLaw.weightOf`, `WaitPiece.discount` and `WaitLaw.discount` are the core's.  `weightOf w` is
multiplicative: it gives a sequence the product and a mixture the average of the weights, and
`none` the weight 1.  `discount ω χ` is the weight function of a metric with the rate `ω` and the
factor function `χ`, where `χ d` stands for `e^(−ωd)`. -/

/-- **The discounted length of the wait** `E[(1 − e^(−ωτ))/ω] = (1 − weight)/ω`, with `χ`
standing for `d ↦ e^(−ωd)`.  Meant for `ω ≠ 0`: at `ω = 0` the term is 0, by the division by 0,
and not the mean duration.

* `K`: the scalars
* `[Field K]`: the division
* `ω`: the rate of the metric's discount
* `χ`: the factor function, `χ d` the factor of a fixed duration `d`
* `l`: the law of the waiting time

The result is `(1 − l.discount ω χ) / ω`, an element of `K`. -/
def WaitLaw.length [Field K] (ω : K) (χ : K → K) (l : WaitLaw K) : K :=
  (1 - l.discount ω χ) / ω

/-- A multiplicative weight function gives a sequence the product of the two weights.

* `K`: the scalars
* `[CommSemiring K]`: the sums and products of weights
* `w`: the weight of a piece, which generates the weight function `weightOf w`
* `l₁`, `l₂`: the two laws in sequence

The result is `(l₁.seq l₂).weightOf w = l₁.weightOf w * l₂.weightOf w`. -/
theorem WaitLaw.weightOf_seq [CommSemiring K] (w : WaitPiece K → K) (l₁ l₂ : WaitLaw K) :
    (l₁.seq l₂).weightOf w = l₁.weightOf w * l₂.weightOf w := by
  simp only [WaitLaw.weightOf, WaitLaw.seq, FinDist.expect_bind, FinDist.expect_map,
    List.map_append, List.prod_append, FinDist.expect_const_mul, FinDist.expect_mul_const]

/-- A multiplicative weight function gives a mixture the average of the weights.

* `K`: the scalars
* `[CommSemiring K]`: the sums and products of weights
* `ι`: the indices of the components
* `w`: the weight of a piece
* `d`: the mixing law on the indices
* `l`: the component law of each index

The result is `(WaitLaw.mix d l).weightOf w = E_d[i ↦ (l i).weightOf w]`. -/
theorem WaitLaw.weightOf_mix [CommSemiring K] {ι : Type} (w : WaitPiece K → K) (d : FinDist K ι)
    (l : ι → WaitLaw K) : (WaitLaw.mix d l).weightOf w = d.expect fun i => (l i).weightOf w := by
  simp only [WaitLaw.weightOf, WaitLaw.mix, FinDist.expect_bind]

/-- A multiplicative weight function gives "no wait" the weight 1.

* `K`: the scalars
* `[CommSemiring K]`: the sums and products of weights
* `w`: the weight of a piece

The result is `WaitLaw.none.weightOf w = 1`. -/
theorem WaitLaw.weightOf_none [CommSemiring K] (w : WaitPiece K → K) :
    (WaitLaw.none : WaitLaw K).weightOf w = 1 := by
  simp [WaitLaw.weightOf, WaitLaw.none]

/-- The weight of a fixed duration is the weight of the piece.

* `K`: the scalars
* `[CommSemiring K]`: the sums and products of weights
* `w`: the weight of a piece
* `d`: the duration

The result is `(WaitLaw.fixed d).weightOf w = w (.fixed d)`. -/
theorem WaitLaw.weightOf_fixed [CommSemiring K] (w : WaitPiece K → K) (d : K) :
    (WaitLaw.fixed d : WaitLaw K).weightOf w = w (.fixed d) := by
  simp [WaitLaw.weightOf, WaitLaw.fixed]

/-- "No wait" is not discounted.

* `K`: the scalars
* `[Field K]`: the division of the standard weight
* `ω`: the rate of the metric
* `χ`: the factor function

The result is `WaitLaw.none.discount ω χ = 1`. -/
theorem WaitLaw.discount_none [Field K] (ω : K) (χ : K → K) :
    (WaitLaw.none : WaitLaw K).discount ω χ = 1 :=
  WaitLaw.weightOf_none _

/-- A fixed duration `d` is discounted by the factor of `d`.

* `K`: the scalars
* `[Field K]`: the division of the standard weight
* `ω`: the rate of the metric
* `χ`: the factor function
* `d`: the duration

The result is `(WaitLaw.fixed d).discount ω χ = χ d`. -/
theorem WaitLaw.discount_fixed [Field K] (ω : K) (χ : K → K) (d : K) :
    (WaitLaw.fixed d : WaitLaw K).discount ω χ = χ d :=
  WaitLaw.weightOf_fixed _ d

/-- At `ω = 0` with the factor function constant 1 a well-formed piece has the weight 1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: the division and the order
* `p`: the piece
* `hp`: the hypothesis that `p` is well-formed

The result is `p.discount 0 (fun _ => 1) = 1`. -/
theorem WaitPiece.discount_zero_one [Field K] [LinearOrder K] {p : WaitPiece K} (hp : p.WF) :
    p.discount 0 (fun _ => 1) = 1 := by
  cases p with
  | fixed d => simp [WaitPiece.discount]
  | clock Λ =>
    have h : Λ ≠ 0 := ne_of_gt hp
    simp [WaitPiece.discount, h]
  | cut Λ d s =>
    obtain ⟨h1, -, -, h4⟩ := hp
    have h : Λ ≠ 0 := ne_of_gt h1
    have h' : (1 : K) - s ≠ 0 := sub_ne_zero.2 (ne_of_gt h4)
    simp [WaitPiece.discount, h, h']

/-- At `ω = 0` with the factor function constant 1 every well-formed law has the weight 1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: the division and the order
* `l`: the law
* `hl`: the hypothesis that `l` is well-formed

The result is `l.discount 0 (fun _ => 1) = 1`. -/
theorem WaitLaw.discount_zero_one [Field K] [LinearOrder K] {l : WaitLaw K} (hl : l.WF) :
    l.discount 0 (fun _ => 1) = 1 := by
  unfold WaitLaw.discount WaitLaw.weightOf
  rw [FinDist.expect_congr l _ (fun _ => (1 : K)) fun p hp hw =>
    List.prod_eq_one fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact WaitPiece.discount_zero_one (hl.2 p.1 ⟨p.2, hp, hw⟩ q hq)]
  rw [← FinDist.mass_eq_expect]; exact hl.1.2

/-- The weight of a well-formed piece is not negative, for `0 ≤ ω` and a factor function with
values between 0 and 1 on the durations `d ≥ 0`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `ω`: the rate of the metric
* `χ`: the factor function
* `hω`: the hypothesis `0 ≤ ω`
* `hχ`: the hypothesis `0 ≤ χ d` for every `d ≥ 0`
* `hχ1`: the hypothesis `χ d ≤ 1` for every `d ≥ 0`
* `p`: the piece
* `hp`: the hypothesis that `p` is well-formed

The result is `0 ≤ p.discount ω χ`. -/
theorem WaitPiece.discount_nonneg [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ω : K}
    {χ : K → K} (hω : 0 ≤ ω) (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d) (hχ1 : ∀ d, 0 ≤ d → χ d ≤ 1)
    {p : WaitPiece K} (hp : p.WF) : 0 ≤ p.discount ω χ := by
  cases p with
  | fixed d => exact hχ d hp
  | clock Λ => exact div_nonneg (le_of_lt hp) (add_nonneg (le_of_lt hp) hω)
  | cut Λ d s =>
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have hg : χ d ≤ 1 := hχ1 d h2.le
    have hg0 : 0 ≤ χ d := hχ d h2.le
    refine mul_nonneg (div_nonneg h1.le (add_nonneg h1.le hω)) (div_nonneg ?_ (sub_nonneg.2 h4.le))
    nlinarith [mul_nonneg h3.le (sub_nonneg.2 hg)]

/-- The weight of a well-formed law is not negative, under the same hypotheses.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `ω`: the rate of the metric
* `χ`: the factor function
* `hω`: the hypothesis `0 ≤ ω`
* `hχ`: the hypothesis `0 ≤ χ d` for every `d ≥ 0`
* `hχ1`: the hypothesis `χ d ≤ 1` for every `d ≥ 0`
* `l`: the law
* `hl`: the hypothesis that `l` is well-formed

The result is `0 ≤ l.discount ω χ`. -/
theorem WaitLaw.discount_nonneg [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ω : K}
    {χ : K → K} (hω : 0 ≤ ω) (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d) (hχ1 : ∀ d, 0 ≤ d → χ d ≤ 1)
    {l : WaitLaw K} (hl : l.WF) : 0 ≤ l.discount ω χ := by
  unfold WaitLaw.discount WaitLaw.weightOf FinDist.expect
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  by_cases hw : p.2 = 0
  · simp [hw]
  · refine mul_nonneg (hl.1.1 p hp) (List.prod_nonneg fun y hy => ?_)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    exact WaitPiece.discount_nonneg hω hχ hχ1 (hl.2 p.1 ⟨p.2, hp, hw⟩ q hq)

/-- A fixed duration has a weight of at most 1 where its factor is at most 1.

* `K`: the scalars
* `[Field K]`, `[LE K]`: the division and the order
* `ω`: the rate of the metric
* `d`: the duration
* `χ`: the factor function
* `hχ1`: the hypothesis `χ d ≤ 1`

The result is `(WaitPiece.fixed d).discount ω χ ≤ 1`. -/
theorem WaitPiece.discount_fixed_le_one [Field K] [LE K] {ω d : K} {χ : K → K} (hχ1 : χ d ≤ 1) :
    (WaitPiece.fixed d).discount ω χ ≤ 1 := hχ1

/-- A clock has a weight of at most 1: `Λ/(Λ + ω) ≤ 1`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `ω`: the rate of the metric
* `Λ`: the rate of the clock
* `χ`: the factor function (not read by a clock)
* `hω`: the hypothesis `0 ≤ ω`
* `hΛ`: the hypothesis `0 < Λ`

The result is `(WaitPiece.clock Λ).discount ω χ ≤ 1`. -/
theorem WaitPiece.discount_clock_le_one [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ω Λ : K} {χ : K → K} (hω : 0 ≤ ω) (hΛ : 0 < Λ) : (WaitPiece.clock Λ).discount ω χ ≤ 1 := by
  show Λ / (Λ + ω) ≤ 1
  rw [div_le_one (by linarith)]; linarith

/-- **The weight of a cut clock** is at most 1 exactly if `Λ s (1 − χ d) ≤ ω (1 − s)`, for
`ω ≥ 0`: a link between the numbers of the model and those of the metric.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `ω`: the rate of the metric
* `Λ`: the rate of the clock
* `d`: the time before which it rings
* `s`: the probability that it does not ring before `d`
* `χ`: the factor function
* `hω`: the hypothesis `0 ≤ ω`
* `hp`: the hypothesis that the cut clock is well-formed

The result is the equivalence. -/
theorem WaitPiece.discount_cut_le_one_iff [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ω Λ d s : K} {χ : K → K} (hω : 0 ≤ ω) (hp : (WaitPiece.cut Λ d s).WF) :
    (WaitPiece.cut Λ d s).discount ω χ ≤ 1 ↔ Λ * s * (1 - χ d) ≤ ω * (1 - s) := by
  obtain ⟨h1, -, -, h4⟩ := hp
  have hs : 0 < 1 - s := sub_pos.2 h4
  have hΛω : 0 < Λ + ω := by linarith
  show Λ / (Λ + ω) * ((1 - s * χ d) / (1 - s)) ≤ 1 ↔ _
  rw [div_mul_div_comm, div_le_one (mul_pos hΛω hs)]
  constructor <;> intro h <;> nlinarith

/-! ### Change of scalars -/

/-- The weight of a piece commutes with a homomorphism of fields, for factor functions that
correspond under it.

* `K`, `L`: the old and the new scalars
* `[Field K]`, `[Field L]`: their fields
* `φ`: the ring homomorphism from `K` to `L`
* `ω`: the rate of the metric, in `K`
* `χ`: the factor function over `K`
* `χ'`: the factor function over `L`
* `hχ`: the hypothesis `χ' (φ d) = φ (χ d)` for every `d`
* `p`: the piece

The result is `(p.mapK φ).discount (φ ω) χ' = φ (p.discount ω χ)`. -/
theorem WaitPiece.discount_mapK [Field K] [Field L] (φ : K →+* L) (ω : K) {χ : K → K}
    {χ' : L → L} (hχ : ∀ d, χ' (φ d) = φ (χ d)) (p : WaitPiece K) :
    (p.mapK φ).discount (φ ω) χ' = φ (p.discount ω χ) := by
  cases p <;> simp [WaitPiece.discount, WaitPiece.mapK, hχ]

/-- The weight of a law commutes with a homomorphism of fields, for factor functions that
correspond under it.

* `K`, `L`: the old and the new scalars
* `[Field K]`, `[Field L]`: their fields
* `φ`: the ring homomorphism from `K` to `L`
* `ω`: the rate of the metric, in `K`
* `χ`: the factor function over `K`
* `χ'`: the factor function over `L`
* `hχ`: the hypothesis `χ' (φ d) = φ (χ d)` for every `d`
* `l`: the law

The result is `(l.mapK φ).discount (φ ω) χ' = φ (l.discount ω χ)`. -/
theorem WaitLaw.discount_mapK [Field K] [Field L] (φ : K →+* L) (ω : K) {χ : K → K}
    {χ' : L → L} (hχ : ∀ d, χ' (φ d) = φ (χ d)) (l : WaitLaw K) :
    (l.mapK φ).discount (φ ω) χ' = φ (l.discount ω χ) := by
  unfold WaitLaw.discount WaitLaw.weightOf WaitLaw.mapK
  rw [← FinDist.expect_mapK_scalar, FinDist.mapK_map, FinDist.expect_map]
  congr 1
  funext ps
  rw [map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p _ => WaitPiece.discount_mapK φ ω hχ p)

/-! ### The discounted length -/

/-- Along a sequence the lengths add up with the earlier weights as factors (Section 2.7).

* `K`: the scalars
* `[Field K]`: the division
* `ω`: the rate of the metric
* `χ`: the factor function
* `l₁`, `l₂`: the two laws in sequence

The result is `length (l₁.seq l₂) = length l₁ + discount l₁ * length l₂`. -/
theorem WaitLaw.length_seq [Field K] (ω : K) (χ : K → K) (l₁ l₂ : WaitLaw K) :
    (l₁.seq l₂).length ω χ = l₁.length ω χ + l₁.discount ω χ * l₂.length ω χ := by
  simp only [WaitLaw.length, WaitLaw.discount, WaitLaw.weightOf_seq]
  ring

/-! ### The bound from the algebraic form of the fit, in every ordered field (item 3)

The weight of a cut clock is at most 1 exactly under a link between the numbers of the model
and those of the metric (`WaitPiece.discount_cut_le_one_iff`), so `UnitWeight` for a standard
weight is such a link; it is a hypothesis of statements, never a law of the world model.

With `s = t^p`, `χ d = t^q` for some `0 ≤ t ≤ 1` and the link `ω p = Λ q`.  The link is needed
(`t = 1/2`, `p = q = 1`, `Λ = 10`, `ω = 1` gives `5/2 > 1/2`; checked by the mathematics review
only). -/

/-- A lower bound for `1 − t^p`: `p t^p (1 − t) ≤ 1 − t^p` for `0 ≤ t ≤ 1` (a lemma for
`cut_bound_of_link`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `t`: the base
* `h0`, `h1`: the hypotheses `0 ≤ t` and `t ≤ 1`
* `p`: the exponent

The result is the inequality. -/
theorem pow_bound_low [Field K] [LinearOrder K] [IsStrictOrderedRing K] {t : K} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (p : ℕ) : (p : K) * t ^ p * (1 - t) ≤ 1 - t ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have ht : 0 ≤ t ^ p := pow_nonneg h0 p
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 h1
    have hp : (0 : K) ≤ (p : K) + 1 := by positivity
    have e : (1 : K) - t ^ (p + 1) = (1 - t ^ p) + t ^ p * (1 - t) := by ring
    have hstep : ((p : K) + 1) * t ^ (p + 1) * (1 - t) ≤ ((p : K) + 1) * t ^ p * (1 - t) := by
      have : t ^ (p + 1) ≤ t ^ p := by
        rw [pow_succ]; exact mul_le_of_le_one_right ht h1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hp) h1t
    push_cast
    rw [e]
    linarith

/-- An upper bound for `1 − t^q`: `1 − t^q ≤ q (1 − t)` for `0 ≤ t ≤ 1` (a lemma for
`cut_bound_of_link`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `t`: the base
* `h0`, `h1`: the hypotheses `0 ≤ t` and `t ≤ 1`
* `q`: the exponent

The result is the inequality. -/
theorem pow_bound_up [Field K] [LinearOrder K] [IsStrictOrderedRing K] {t : K} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (q : ℕ) : 1 - t ^ q ≤ (q : K) * (1 - t) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have ht1 : t ^ q ≤ 1 := pow_le_one₀ h0 h1
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 h1
    have e : (1 : K) - t ^ (q + 1) = (1 - t ^ q) + t ^ q * (1 - t) := by ring
    have : t ^ q * (1 - t) ≤ 1 * (1 - t) := mul_le_mul_of_nonneg_right ht1 h1t
    push_cast
    rw [e]
    linarith

/-- The bound behind `UnitWeight`, from the algebraic form of the fit and the link `ω p = Λ q`:
`Λ t^p (1 − t^q) ≤ ω (1 − t^p)`, the condition of `discount_cut_le_one_iff` at `s = t^p`,
`χ d = t^q`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `Λ`: the rate of the clock
* `ω`: the rate of the metric
* `t`: the common base of `s` and `χ d`
* `hΛ`, `hω`: the hypotheses `0 ≤ Λ` and `0 ≤ ω`
* `h0`, `h1`: the hypotheses `0 ≤ t` and `t ≤ 1`
* `p`, `q`: the exponents of `s = t^p` and `χ d = t^q`
* `hlink`: the link `ω p = Λ q`

The result is the inequality. -/
theorem cut_bound_of_link [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Λ ω t : K}
    (hΛ : 0 ≤ Λ) (hω : 0 ≤ ω) (h0 : 0 ≤ t) (h1 : t ≤ 1) (p q : ℕ) (hlink : ω * p = Λ * q) :
    Λ * t ^ p * (1 - t ^ q) ≤ ω * (1 - t ^ p) := by
  have ht : 0 ≤ t ^ p := pow_nonneg h0 p
  calc Λ * t ^ p * (1 - t ^ q) ≤ Λ * t ^ p * ((q : K) * (1 - t)) :=
        mul_le_mul_of_nonneg_left (pow_bound_up h0 h1 q) (mul_nonneg hΛ ht)
    _ = ω * ((p : K) * t ^ p * (1 - t)) := by
        have : Λ * t ^ p * ((q : K) * (1 - t)) = (Λ * q) * (t ^ p * (1 - t)) := by ring
        rw [this, ← hlink]; ring
    _ ≤ ω * (1 - t ^ p) := mul_le_mul_of_nonneg_left (pow_bound_low h0 h1 p) hω

/-- A cut clock whose numbers fit a metric's numbers algebraically has a weight of at most 1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `ω`: the rate of the metric
* `Λ`, `d`, `s`: the rate, the cut time and the survival probability of the cut clock
* `t`: the common base
* `χ`: the factor function
* `p`, `q`: the exponents
* `hω`: the hypothesis `0 ≤ ω`
* `hp`: the hypothesis that the cut clock is well-formed
* `h0`, `h1`: the hypotheses `0 ≤ t` and `t ≤ 1`
* `hs`: the fit `s = t^p`
* `hχ`: the fit `χ d = t^q`
* `hlink`: the link `ω p = Λ q`

The result is `(WaitPiece.cut Λ d s).discount ω χ ≤ 1`. -/
theorem cut_discount_le_one_of_fit [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ω Λ d s t : K} {χ : K → K} {p q : ℕ} (hω : 0 ≤ ω)
    (hp : (WaitPiece.cut Λ d s).WF) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hs : s = t ^ p) (hχ : χ d = t ^ q) (hlink : ω * p = Λ * q) :
    (WaitPiece.cut Λ d s).discount ω χ ≤ 1 := by
  rw [WaitPiece.discount_cut_le_one_iff hω hp, hs, hχ]
  exact cut_bound_of_link hp.1.le hω h0 h1 p q hlink

/-! ### The exact fit over the real numbers (items 1 and 2; Section 2.4)

Over the real numbers the factor function is defined by the rate; it does not mention a model.
In a generic field it is supplied with the rate, and that it stands for `d ↦ e^(−ωd)` is a
hypothesis (`Discount.Fits`, Section 8.1).  No measure of the quality of an approximate fit is
specified (Section 11.2, item 2). -/

/-- **The discount factor** `e^(−ωd)` of a wait of the duration `d` at the rate `ω`; also the
probability that a clock of the rate `ω` does not ring within `d`.

* `ω`: the rate
* `d`: the duration

The result is the real number `exp(−ω d)`. -/
noncomputable def expFactor (ω d : ℝ) : ℝ := Real.exp (-(ω * d))

/-- No time, no discount: `e^(−ω·0) = 1`.

* `ω`: the rate

The result is `expFactor ω 0 = 1`. -/
theorem expFactor_zero (ω : ℝ) : expFactor ω 0 = 1 := by simp [expFactor]

/-- The factor of a sum of durations is the product of the factors.

* `ω`: the rate
* `a`, `b`: the two durations

The result is `expFactor ω (a + b) = expFactor ω a * expFactor ω b`. -/
theorem expFactor_add (ω a b : ℝ) : expFactor ω (a + b) = expFactor ω a * expFactor ω b := by
  unfold expFactor
  rw [← Real.exp_add]
  congr 1
  ring

/-- The factor is positive.

* `ω`: the rate
* `d`: the duration

The result is `0 < expFactor ω d`. -/
theorem expFactor_pos (ω d : ℝ) : 0 < expFactor ω d := Real.exp_pos _

/-- `e^(−x) < 1` for `x > 0`.

* `x`: the exponent
* `hx`: the hypothesis `0 < x`

The result is `Real.exp (-x) < 1`. -/
theorem exp_neg_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)

/-- The factor is at most 1 for a rate and a duration that are not negative.

* `ω`: the rate
* `d`: the duration
* `hω`, `hd`: the hypotheses `0 ≤ ω` and `0 ≤ d`

The result is `expFactor ω d ≤ 1`. -/
theorem expFactor_le_one {ω d : ℝ} (hω : 0 ≤ ω) (hd : 0 ≤ d) : expFactor ω d ≤ 1 := by
  unfold expFactor
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hω hd])

/-- The factors of two rates multiply to the factor of their sum (Section 2.9).

* `ω`, `lam`: the two rates (`lam` that of a hazard)
* `d`: the duration

The result is `expFactor ω d * expFactor lam d = expFactor (ω + lam) d`. -/
theorem expFactor_mul (ω lam d : ℝ) : expFactor ω d * expFactor lam d = expFactor (ω + lam) d := by
  unfold expFactor
  rw [← Real.exp_add]
  congr 1
  ring

/-- The condition `Λ s (1 − χ d) ≤ ω (1 − s)` of a cut clock at the exact values
`χ d = e^(−ωd)`, `s = e^(−Λd)`, multiplied by `d`, with `a = Λ d` and `b = ω d`.

* `a`: the product `Λ d`
* `b`: the product `ω d`
* `ha`, `hb`: the hypotheses `0 ≤ a` and `0 ≤ b`

The result is `a e^(−a) (1 − e^(−b)) ≤ b (1 − e^(−a))`. -/
theorem cut_condition_exact (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.exp (-a) * (1 - Real.exp (-b)) ≤ b * (1 - Real.exp (-a)) := by
  have h1 : 1 - Real.exp (-b) ≤ b := by have := Real.add_one_le_exp (-b); linarith
  have hpos : 0 < Real.exp (-a) := Real.exp_pos _
  have h2 : a * Real.exp (-a) ≤ 1 - Real.exp (-a) := by
    have h := Real.add_one_le_exp a
    have h' : (a + 1) * Real.exp (-a) ≤ Real.exp a * Real.exp (-a) :=
      mul_le_mul_of_nonneg_right h hpos.le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
    linarith
  have h3 : 0 ≤ a * Real.exp (-a) := mul_nonneg ha hpos.le
  calc a * Real.exp (-a) * (1 - Real.exp (-b)) ≤ a * Real.exp (-a) * b :=
        mul_le_mul_of_nonneg_left h1 h3
    _ ≤ (1 - Real.exp (-a)) * b := mul_le_mul_of_nonneg_right h2 hb
    _ = b * (1 - Real.exp (-a)) := mul_comm _ _

/-- The algebraic form: if `ω b = Λ a` then `s^a = (χ d)^b` at the exact values.

* `Λ`: the rate of the clock
* `ω`: the rate of the metric
* `d`: the duration
* `a`, `b`: the exponents
* `h`: the link `ω b = Λ a`

The result is `expFactor Λ d ^ a = expFactor ω d ^ b`. -/
theorem exact_fit_pow {Λ ω d : ℝ} {a b : ℕ} (h : ω * b = Λ * a) :
    expFactor Λ d ^ a = expFactor ω d ^ b := by
  unfold expFactor
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  have : (a : ℝ) * -(Λ * d) = -(Λ * a) * d := by ring
  rw [this, ← h]; ring

/-- The exact values satisfy the condition of `UnitWeight` for every rate `ω ≥ 0`: a clock of rate
`Λ` cut at `d` with survival `e^(−Λd)` has a weight of at most 1 under the factors `e^(−ωd)`.

* `Λ`: the rate of the clock
* `ω`: the rate of the metric
* `d`: the cut time
* `hΛ`: the hypothesis `0 < Λ`
* `hω`: the hypothesis `0 ≤ ω`
* `hd`: the hypothesis `0 < d`

The result is the bound `≤ 1` on the weight of the cut clock. -/
theorem exact_fit_cut_le_one {Λ ω d : ℝ} (hΛ : 0 < Λ) (hω : 0 ≤ ω) (hd : 0 < d) :
    (WaitPiece.cut Λ d (expFactor Λ d)).discount ω (expFactor ω) ≤ 1 := by
  have ha : 0 < Λ * d := mul_pos hΛ hd
  have hwf : (WaitPiece.cut Λ d (expFactor Λ d)).WF :=
    ⟨hΛ, hd, Real.exp_pos _, exp_neg_lt_one ha⟩
  rw [WaitPiece.discount_cut_le_one_iff hω hwf]
  have key := cut_condition_exact (Λ * d) (ω * d) ha.le (mul_nonneg hω hd.le)
  unfold expFactor
  have h2 : d * (Λ * Real.exp (-(Λ * d)) * (1 - Real.exp (-(ω * d))))
      ≤ d * (ω * (1 - Real.exp (-(Λ * d)))) := by
    calc d * (Λ * Real.exp (-(Λ * d)) * (1 - Real.exp (-(ω * d))))
        = Λ * d * Real.exp (-(Λ * d)) * (1 - Real.exp (-(ω * d))) := by ring
      _ ≤ ω * d * (1 - Real.exp (-(Λ * d))) := key
      _ = d * (ω * (1 - Real.exp (-(Λ * d)))) := by ring
  exact le_of_mul_le_mul_left h2 hd

/-- The exact values satisfy the condition for the mean duration: a clock of rate `Λ` cut at `d`
with survival `e^(−Λd)` has a mean that is not negative.

* `Λ`: the rate of the clock
* `d`: the cut time
* `hΛ`: the hypothesis `0 < Λ`
* `hd`: the hypothesis `0 < d`

The result is `0 ≤` the mean of the cut clock. -/
theorem exact_fit_mean_nonneg {Λ d : ℝ} (hΛ : 0 < Λ) (hd : 0 < d) :
    0 ≤ (WaitPiece.cut Λ d (expFactor Λ d)).mean := by
  have ha : 0 < Λ * d := mul_pos hΛ hd
  have hs : expFactor Λ d < 1 := exp_neg_lt_one ha
  rw [cut_mean_nonneg_iff hΛ hs]
  unfold expFactor
  have h := Real.add_one_le_exp (Λ * d)
  have hpos : 0 < Real.exp (-(Λ * d)) := Real.exp_pos _
  have h' : (Λ * d + 1) * Real.exp (-(Λ * d))
      ≤ Real.exp (Λ * d) * Real.exp (-(Λ * d)) := mul_le_mul_of_nonneg_right h hpos.le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
  linarith

/-! ## Section 2.8: when two laws count as the same

Proposed (Section 2.8): `SameDiscount`, the same standard weight at every rate, over the real
numbers.  The clauses of `InstantSubmoves` and of the Round domain keep literal equality
(Section 11.1, item 11).  The identities behind the two examples hold in every field: the first
for a factor function that turns the sum of the two durations into the product, the second for
every factor function. -/

/-- **The same standard weight**: two laws over the real numbers have the same standard weight at
every rate `ω ≥ 0`, `E[e^(−ωτ₁)] = E[e^(−ωτ₂)]` (equal Laplace transforms on `ω ≥ 0`);
proposed (Section 2.8).

* `l₁`, `l₂`: the two laws of waiting times over ℝ

The result is a proposition. -/
def WaitLaw.SameDiscount (l₁ l₂ : WaitLaw ℝ) : Prop :=
  ∀ ω : ℝ, 0 ≤ ω → l₁.discount ω (expFactor ω) = l₂.discount ω (expFactor ω)

/-- `SameDiscount` is reflexive.

* `l`: the law

The result is `l.SameDiscount l`. -/
theorem WaitLaw.SameDiscount.refl (l : WaitLaw ℝ) : l.SameDiscount l := fun _ _ => rfl

/-- `SameDiscount` is symmetric.

* `l₁`, `l₂`: the two laws
* `h`: the hypothesis `l₁.SameDiscount l₂`

The result is `l₂.SameDiscount l₁`. -/
theorem WaitLaw.SameDiscount.symm {l₁ l₂ : WaitLaw ℝ} (h : l₁.SameDiscount l₂) :
    l₂.SameDiscount l₁ := fun ω hω => (h ω hω).symm

/-- `SameDiscount` is transitive.

* `l₁`, `l₂`, `l₃`: the three laws
* `h`: the hypothesis `l₁.SameDiscount l₂`
* `h'`: the hypothesis `l₂.SameDiscount l₃`

The result is `l₁.SameDiscount l₃`. -/
theorem WaitLaw.SameDiscount.trans {l₁ l₂ l₃ : WaitLaw ℝ} (h : l₁.SameDiscount l₂)
    (h' : l₂.SameDiscount l₃) : l₁.SameDiscount l₃ := fun ω hω => (h ω hω).trans (h' ω hω)

/-- Two fixed durations in a row weigh as their sum, where the factor function turns that sum
into the product.

* `K`: the scalars
* `[Field K]`: the division of the standard weight
* `ω`: the rate of the metric
* `χ`: the factor function
* `a`, `b`: the two durations
* `h`: the hypothesis `χ (a + b) = χ a * χ b`

The result is the equality of the weight of `fixed a` then `fixed b` with that of
`fixed (a + b)`. -/
theorem fixed_seq_discount [Field K] (ω : K) {χ : K → K} {a b : K}
    (h : χ (a + b) = χ a * χ b) :
    ((WaitLaw.fixed a).seq (WaitLaw.fixed b)).discount ω χ
      = (WaitLaw.fixed (a + b)).discount ω χ := by
  rw [WaitLaw.discount_fixed, h, WaitLaw.discount, WaitLaw.weightOf_seq,
    WaitLaw.weightOf_fixed, WaitLaw.weightOf_fixed]
  rfl

/-- Over the real numbers two fixed durations in a row are their sum.

* `a`, `b`: the two durations

The result is `SameDiscount` of `fixed a` then `fixed b` and `fixed (a + b)`. -/
theorem fixed_seq_sameDiscount (a b : ℝ) :
    ((WaitLaw.fixed a).seq (WaitLaw.fixed b)).SameDiscount (WaitLaw.fixed (a + b)) :=
  fun ω _ => fixed_seq_discount ω (expFactor_add ω a b)

/-- A clock is the mixture of "it survives the time `d`, and starts afresh" and "it rings before
`d`": the identity of the weights of the pieces.

* `K`: the scalars
* `[Field K]`: the division of the standard weight
* `Λ`: the rate of the clock
* `s`: the probability that the clock survives `d`
* `ω`: the rate of the metric
* `χ`: the factor function
* `d`: the time of the split
* `hs`: the hypothesis `1 − s ≠ 0`

The result is `s χ(d) w(clock) + (1 − s) w(cut) = w(clock)`, with `w` the weight of a piece. -/
theorem clock_split_pieces [Field K] {Λ s : K} (ω : K) (χ : K → K) (d : K) (hs : 1 - s ≠ 0) :
    s * ((WaitPiece.fixed d).discount ω χ * (WaitPiece.clock Λ).discount ω χ)
      + (1 - s) * (WaitPiece.cut Λ d s).discount ω χ = (WaitPiece.clock Λ).discount ω χ := by
  simp only [WaitPiece.discount]
  field_simp
  ring

/-- The same for the laws: the mixture of a cut clock, with the weight `1 − s`, and of the time
`d` followed by the clock, with the weight `s`, weighs as the clock, for every factor function.

* `K`: the scalars
* `[Field K]`: the division of the standard weight
* `ω`: the rate of the metric
* `χ`: the factor function
* `Λ`: the rate of the clock
* `d`: the time of the split
* `s`: the probability that the clock survives `d`
* `hs`: the hypothesis `s ≠ 1`

The result is the equality of the two weights. -/
theorem clock_split [Field K] (ω : K) (χ : K → K) {Λ d s : K} (hs : s ≠ 1) :
    WaitLaw.discount ω χ ⟨[([.cut Λ d s], 1 - s), ([.fixed d, .clock Λ], s)]⟩
      = WaitLaw.discount ω χ (FinDist.pure [WaitPiece.clock Λ]) := by
  have h1 : (1 : K) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  have h := clock_split_pieces (Λ := Λ) ω χ d h1
  simp only [WaitLaw.discount, WaitLaw.weightOf, FinDist.expect, FinDist.pure, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, smul_eq_mul,
    mul_one, one_mul, add_zero]
  linear_combination h

/-- Over the real numbers, for every survival probability `s ≠ 1`, the split clock and the clock
have the same standard weight.

* `Λ`: the rate of the clock
* `d`: the time of the split
* `s`: the probability that the clock survives `d`
* `hs`: the hypothesis `s ≠ 1`

The result is `SameDiscount` of the mixture and the clock. -/
theorem clock_split_sameDiscount {Λ d s : ℝ} (hs : s ≠ 1) :
    WaitLaw.SameDiscount ⟨[([.cut Λ d s], 1 - s), ([.fixed d, .clock Λ], s)]⟩
      (FinDist.pure [WaitPiece.clock Λ]) :=
  fun ω _ => clock_split ω (expFactor ω) hs

/-! ## Section 2.9: the terminal hazard, piece by piece

Decision 11 restated for weights: a hazard of the rate `lam` acts as the change from `(ω, χ)` to
`(ω + lam, χ θ)`, where `θ d` stands for `e^(−lam d)`, the probability that the hazard does not
strike within `d`.  Law by law and move by move the identity is checked by the mathematics
reviews, not in Lean; it does not extend to the discounted length of a step. -/

/-- **The tilted piece**: the conditional law of a piece given that a hazard with the rate `lam` and
the survival function `θ` has not struck.  A fixed duration is unchanged, a clock of rate `Λ`
becomes one of rate `Λ + lam`, and a cut clock `(Λ, d, s)` becomes `(Λ + lam, d, s θ(d))`.

* `K`: the scalars
* `[Field K]`: the field of the scalars
* `lam`: the rate of the hazard
* `θ`: its survival function, `θ d` standing for `e^(−lam d)`

The result is a function from pieces to pieces. -/
def WaitPiece.tilt [Field K] (lam : K) (θ : K → K) : WaitPiece K → WaitPiece K
  | .fixed d => .fixed d
  | .clock Λ => .clock (Λ + lam)
  | .cut Λ d s => .cut (Λ + lam) d (s * θ d)

/-- Survival of the hazard during a piece, times the discount of the conditional piece, is the
discount of the piece at the rate `ω + lam` and the factor function `χ θ`.  Stated for every
piece `p`, under the hypothesis on `p` that the denominators are not 0 (`Λ + lam ≠ 0`, and for a
cut clock also `1 − s θ(d) ≠ 0`).

* `K`: the scalars
* `[Field K]`: the division of the standard weight
* `ω`: the rate of the metric
* `lam`: the rate of the hazard
* `χ`: the factor function of the metric
* `θ`: the survival function of the hazard
* `p`: the piece, under the hypothesis (unnamed) that its denominators are not 0

The result is `w_{lam,θ}(p) · w_{ω,χ}(tilt p) = w_{ω+lam, χθ}(p)` for every such piece. -/
theorem hazard_piece [Field K] (ω lam : K) (χ θ : K → K) :
    ∀ p : WaitPiece K,
      (match p with
        | .fixed _ => True
        | .clock Λ => Λ + lam ≠ 0
        | .cut Λ d s => Λ + lam ≠ 0 ∧ 1 - s * θ d ≠ 0) →
      p.discount lam θ * (p.tilt lam θ).discount ω χ
        = p.discount (ω + lam) (fun d => χ d * θ d)
  | .fixed d, _ => by simp only [WaitPiece.discount, WaitPiece.tilt, mul_comm]
  | .clock Λ, h => by
      simp only [WaitPiece.discount, WaitPiece.tilt]
      have h' : Λ + lam ≠ 0 := h
      by_cases h2 : Λ + lam + ω = 0
      · have : Λ + (ω + lam) = 0 := by rw [← h2]; ring
        simp [h2, this]
      · have h3 : Λ + (ω + lam) ≠ 0 := by intro h4; apply h2; rw [← h4]; ring
        field_simp
        ring
  | .cut Λ d s, h => by
      simp only [WaitPiece.discount, WaitPiece.tilt]
      obtain ⟨h1, h2⟩ := h
      by_cases h3 : Λ + lam + ω = 0
      · have : Λ + (ω + lam) = 0 := by rw [← h3]; ring
        simp [h3, this]
      · have h4 : Λ + (ω + lam) ≠ 0 := by intro h5; apply h3; rw [← h5]; ring
        by_cases h5 : 1 - s = 0
        · simp [h5]
        · field_simp
          ring

end SafeAgents
