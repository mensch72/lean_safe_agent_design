import Trial.Power.VersionsTimeFlowScale

/-!
# Long-term power that reads the worst or the best end: which effects of time remain

If more power is only never worse, long-term power may read the worst end of a move, or the best
one. This file says which effects of the duration of a move the axioms then allow.

* **`lowAxiomsWeak_ends_iff`**: For each of the two ends, the axioms hold exactly for the rules
  `pullRule m g` with an effect of time `g` in the sense of `IsPull`: during the wait `d` the
  distance `u` between the later value and the present power becomes `g d u`.
* **`lowAxiomsWeak_scales_iff`**: Let waits be real numbers, let short waits have small effects, and
  let every wait bring the later value nearer to the present power. Then exactly the following
  effects remain: on each side of the present power there is a scale that falls strictly and is
  convex, and a wait `d` is a step of the length `d` on it, `g d u = φ⁻¹(φ u + d)`. The two sides
  have scales of their own.

Examples are in `Trial/Power/VersionsTimeFlowExamples.lean`.
-/

namespace SafeAgents

namespace WholeLow

open Set Filter Topology

/-! ### The rules that read one end -/

section Ends

variable {D : Type} [AddCommMonoid D] [PartialOrder D]

/-- a rule with an effect of time sums up chance as the given certainty equivalent does.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`, `m`, `g`: the rule, the certainty equivalent, the effect of time (implicit)
* `hg`: the demands on the effect of time
* `hR`: the rule is given by the two
* `p`: the present power
* `μ`: a law of the later value (implicit)
* `hμ`: it is a probability

The result is the equation for moves that take no time. -/
theorem valueChance_of_pull {R : MoveRule D} {m : Meas ℝ ℝ → ℝ} {g : D → ℝ → ℝ} (hg : IsPull g)
    (hR : ∀ p lam, IsMoveLaw lam → R p lam = pullRule m g p lam) (p : ℝ) {μ : Meas ℝ ℝ}
    (hμ : μ.IsProb) : valueChance R p μ = m μ := by
  rw [valueChance, hR p _ (isMoveLaw_afterWait le_rfl hμ), pullRule, afterWait, Meas.map_map]
  simp only [Function.comp_def, hg.zero, add_sub_cancel]
  exact congrArg m Finsupp.mapDomain_id

/-- **for the worst end, and for the best end, the axioms hold exactly for the rules with an effect
of time.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations (implicit)
* `m`: the certainty equivalent (implicit)
* `hm`: it is the worst end, or it is the best end
* `R`: the rule by which long-term power goes back over one move

The result is the equivalence. On the left: the axioms in which more is only never worse, and that
chance is summed up by `m`. On the right: there is an effect of time `g` such that the rule reads
that end after each distance has been changed by `g`. -/
theorem lowAxiomsWeak_ends_iff [IsOrderedAddMonoid D] {m : Meas ℝ ℝ → ℝ}
    (hm : (∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsLeast {x | x ∈ ℓ.support} (m ℓ)) ∨
      ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsGreatest {x | x ∈ ℓ.support} (m ℓ)) (R : MoveRule D) :
    (LowAxiomsWeak R ∧ ∀ p μ, Meas.IsProb μ → valueChance R p μ = m μ) ↔
      ∃ g : D → ℝ → ℝ, IsPull g ∧ ∀ p lam, IsMoveLaw lam → R p lam = pullRule m g p lam := by
  constructor
  · rintro ⟨h, hc⟩
    obtain ⟨m', g, _, hg, _, hR⟩ := (lowAxiomsWeak_iff R).1 h
    refine ⟨g, hg, fun p lam hlam => (hR p lam hlam).trans ?_⟩
    have hp := hlam.prob.map fun n : D × ℝ => p + g n.1 (n.2 - p)
    exact (valueChance_of_pull hg hR 0 hp).symm.trans (hc 0 _ hp)
  · rintro ⟨g, hg, hR⟩
    have hw := (isWeakEquiv_iff m).2 (Or.inr hm)
    have hk := keepsPull_of_rule hw hg.zero (lowAxiomsWeak_of_ends hm hg)
    exact ⟨lowAxiomsWeak_of_pull hw hg hk hR, fun p μ hμ => valueChance_of_pull hg hR p hμ⟩

end Ends

/-! ### Real waits: both sides -/

/-- **an effect of time with a scale on each side**: above the present power a wait is a step on the
one scale, below it a step on the other.

* `φ`, `ψ`: the scale for later values above, and the one for later values below the present power
* `d`, `u`: the wait and the distance

The result is the distance that is left. -/
noncomputable def scalePull (φ ψ : ℝ → ℝ) (d u : ℝ) : ℝ := shrinkBy φ d u - shrinkBy ψ d (-u)

/-- on the positive side the effect of time is that of the first scale.

* `φ`, `ψ`: the two scales
* `d`: the wait
* `u`: the distance (implicit)
* `hu`: it is positive

The result is the equation. -/
theorem scalePull_pos (φ ψ : ℝ → ℝ) (d : ℝ) {u : ℝ} (hu : 0 < u) :
    scalePull φ ψ d u = scaleInv φ (φ u + d) := by
  rw [scalePull, shrinkBy, shrinkBy, ite_eq_left hu, ite_eq_right (by linarith), sub_zero]

/-- on the negative side the effect of time is that of the second scale.

* `φ`, `ψ`: the two scales
* `d`: the wait
* `u`: the size of the distance (implicit)
* `hu`: it is positive

The result is the equation. -/
theorem scalePull_neg (φ ψ : ℝ → ℝ) (d : ℝ) {u : ℝ} (hu : 0 < u) :
    scalePull φ ψ d (-u) = -scaleInv ψ (ψ u + d) := by
  rw [scalePull, shrinkBy, shrinkBy, neg_neg, ite_eq_left hu, ite_eq_right (by linarith), zero_sub]

/-- an effect of time that follows a scale on each side is the one that the two scales give.

* `φ`, `ψ`: the two scales (implicit)
* `g`, `d`: the effect of time and the wait (implicit)
* `h0`: nothing is left of nothing
* `h1`, `h2`: on the positive and on the negative side a wait is a step on the scale
* `u`: the distance

The result is the equation. -/
theorem eq_scalePull {φ ψ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {d : ℝ} (h0 : g d 0 = 0)
    (h1 : ∀ u, 0 < u → g d u = scaleInv φ (φ u + d))
    (h2 : ∀ u, 0 < u → g d (-u) = -scaleInv ψ (ψ u + d)) (u : ℝ) : g d u = scalePull φ ψ d u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have h3 := h2 (-u) (neg_pos.2 hu)
    rw [← scalePull_neg φ ψ d (neg_pos.2 hu), neg_neg] at h3
    exact h3
  · rw [h0, scalePull, shrinkBy, shrinkBy, neg_zero, ite_eq_right (lt_irrefl _),
      ite_eq_right (lt_irrefl _), sub_zero]
  · rw [h1 u hu, scalePull_pos φ ψ d hu]

/-- **the two sides of an effect of time.**

* `g`: what a wait leaves of a distance

The result is the equivalence: `g` is an effect of time for which short waits have small effects and
every wait makes every distance smaller, if and only if it is one on the distances from 0 on, and
its mirror image is one as well. -/
theorem isPull_iff_sides (g : ℝ → ℝ → ℝ) :
    (IsPull g ∧ (∀ u, Tendsto (fun d => g d u) (𝓝[≥] 0) (𝓝 u)) ∧
      ∀ d, 0 < d → ∀ u, u ≠ 0 → |g d u| < |u|) ↔
      IsShrink g ∧ IsShrink fun d u => -g d (-u) := by
  constructor
  · rintro ⟨h, hs, hl⟩
    refine ⟨⟨fun u _ => h.zero u, fun d e hd he u _ => h.add d e hd he u,
      fun d hd u v _ huv => h.mono d hd huv, fun d hd u v _ huv => h.slow d hd huv, h.rest,
      fun u _ => hs u, fun d hd u hu => ?_⟩, ⟨fun u _ => ?_, fun d e hd he u _ => ?_,
      fun d hd u v _ huv => neg_le_neg (h.mono d hd (neg_le_neg huv)), fun d hd u v _ huv => ?_,
      fun d hd => ?_, fun u _ => ?_, fun d hd u hu => ?_⟩⟩
    · exact (le_abs_self _).trans_lt ((hl d hd u hu.ne').trans_eq (abs_of_pos hu))
    · rw [h.zero, neg_neg]
    · rw [neg_neg, h.add d e hd he]
    · have := h.slow d hd (neg_le_neg huv)
      simp only at this
      linarith
    · rw [neg_zero, h.rest d hd, neg_zero]
    · simpa only [neg_neg] using (hs (-u)).neg
    · refine (neg_le_abs _).trans_lt ((hl d hd (-u) (neg_ne_zero.2 hu.ne')).trans_eq ?_)
      rw [abs_neg, abs_of_pos hu]
  · rintro ⟨h, h'⟩
    have side : ∀ {P : ℝ → Prop}, (∀ u, 0 ≤ u → P u) → (∀ u, 0 ≤ u → P (-u)) → ∀ u, P u :=
      fun h1 h2 u => (le_total 0 u).elim (h1 u) fun hu => by
        simpa only [neg_neg] using h2 (-u) (neg_nonneg.2 hu)
    have neg : ∀ {d u : ℝ}, 0 ≤ d → u ≤ 0 → u ≤ g d u ∧ g d u ≤ 0 := fun hd hu => by
      have := h'.mem hd (neg_nonneg.2 hu)
      rw [neg_neg] at this
      constructor <;> linarith [this.1, this.2]
    refine ⟨⟨side h.zero fun u hu => ?_, fun d e hd he => side (h.add d e hd he) fun u hu => ?_,
      fun d hd x y hxy => ?_, fun d hd x y hxy => ?_, h.rest⟩, side h.soon fun u hu => ?_,
      fun d hd => side (fun u hu hu' => ?_) fun u hu hu' => ?_⟩
    · exact neg_eq_iff_eq_neg.1 (h'.zero u hu)
    · have := h'.add d e hd he u hu
      rwa [neg_neg, neg_inj] at this
    · rcases le_total 0 x with hx | hx
      · exact h.mono d hd x y hx hxy
      rcases le_total 0 y with hy | hy
      · exact (neg hd hx).2.trans (h.mem hd hy).1
      · have := h'.mono d hd (-y) (-x) (neg_nonneg.2 hy) (neg_le_neg hxy)
        rwa [neg_neg, neg_neg, neg_le_neg_iff] at this
    · show x - g d x ≤ y - g d y
      rcases le_total 0 x with hx | hx
      · exact h.slow d hd x y hx hxy
      rcases le_total 0 y with hy | hy
      · linarith [(neg hd hx).1, (h.mem hd hy).2]
      · have := h'.slow d hd (-y) (-x) (neg_nonneg.2 hy) (neg_le_neg hxy)
        rw [neg_neg, neg_neg] at this
        linarith
    · simpa only [neg_neg] using (h'.soon u hu).neg
    · have hu0 := hu.lt_of_ne' hu'
      rw [abs_of_nonneg (h.mem hd.le hu).1, abs_of_nonneg hu]
      exact h.strict d hd u hu0
    · have hu0 := hu.lt_of_ne' fun h0 => hu' (by rw [h0, neg_zero])
      have h1 := h'.strict d hd u hu0
      rw [abs_neg, abs_of_nonneg hu, abs_of_nonpos (neg hd.le (neg_nonpos.2 hu)).2]
      exact h1

/-- **which effects of real waits there are**: on each side a step on a convex scale.

* `g`: what a wait leaves of a distance

The result is the equivalence. On the left: `g` is an effect of time (`IsPull`), short waits have
small effects, and every wait makes every distance smaller. On the right: there are two scales that
fall strictly and are convex, such that every wait is a step of its own length on them. -/
theorem isPull_iff_scales (g : ℝ → ℝ → ℝ) :
    (IsPull g ∧ (∀ u, Tendsto (fun d => g d u) (𝓝[≥] 0) (𝓝 u)) ∧
      ∀ d, 0 < d → ∀ u, u ≠ 0 → |g d u| < |u|) ↔
      ∃ φ ψ, IsScale φ ∧ IsScale ψ ∧ ∀ d, 0 ≤ d → ∀ u, g d u = scalePull φ ψ d u := by
  rw [isPull_iff_sides, isShrink_iff, isShrink_iff]
  constructor
  · rintro ⟨⟨φ, hφ, h⟩, ψ, hψ, h'⟩
    exact ⟨φ, ψ, hφ, hψ, fun d hd => eq_scalePull (h d hd).1 (h d hd).2 fun u hu =>
      neg_eq_iff_eq_neg.1 ((h' d hd).2 u hu)⟩
  · rintro ⟨φ, ψ, hφ, hψ, h⟩
    have h0 : ∀ d, 0 ≤ d → g d 0 = 0 := fun d hd => by
      rw [h d hd, scalePull, shrinkBy, shrinkBy, neg_zero, ite_eq_right (lt_irrefl _),
        ite_eq_right (lt_irrefl _), sub_zero]
    refine ⟨⟨φ, hφ, fun d hd => ⟨h0 d hd, fun u hu => ?_⟩⟩, ψ, hψ, fun d hd => ⟨?_, fun u hu => ?_⟩⟩
    · rw [h d hd, scalePull_pos φ ψ d hu]
    · rw [neg_zero, h0 d hd, neg_zero]
    · rw [h d hd, scalePull_neg φ ψ d hu, neg_neg]

/-! ### Real waits: the rules for long-term power -/

/-- **short waits have small effects**: if the wait before a sure later value goes to 0, long-term
power goes to that value.

* `R`: the rule

The result is a proposition. -/
def AxiomShortWait (R : MoveRule ℝ) : Prop :=
  ∀ p x, Tendsto (fun d => valueSure R p d x) (𝓝[≥] 0) (𝓝 x)

/-- **every wait counts**: a wait before a sure later value brings long-term power strictly nearer
to the present power, if the two differ.

* `R`: the rule

The result is a proposition. -/
def AxiomWaitCounts (R : MoveRule ℝ) : Prop :=
  ∀ p d x, 0 < d → x ≠ p → |valueSure R p d x - p| < |x - p|

/-- for a sure wait and a sure later value the rule changes the distance to the present power.

* `m`: the certainty equivalent (implicit)
* `hm`: it meets the weak demands
* `R`, `g`: the rule and the effect of time (implicit)
* `hR`: the rule is given by the two
* `p`: the present power
* `d`: the wait (implicit)
* `hd`: it is not negative
* `x`: the later value

The result is the equation. -/
theorem valueSure_of_pull {R : MoveRule ℝ} {m : Meas ℝ ℝ → ℝ} (hm : IsWeakEquiv m) {g : ℝ → ℝ → ℝ}
    (hR : ∀ p lam, IsMoveLaw lam → R p lam = pullRule m g p lam) (p : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (x : ℝ) : valueSure R p d x = p + g d (x - p) :=
  (hR p _ (isMoveLaw_pure hd x)).trans (valueSure_pullRule hm g p d x)

/-- the rule reads the effect of time only for waits that are not negative.

* `m`: the certainty equivalent
* `g`, `g'`: two effects of time (implicit)
* `h`: they agree for waits from 0 on
* `p`: the present power
* `lam`: the law of a move (implicit)
* `hlam`: no wait is negative

The result is the equation of the two rules. -/
theorem pullRule_congr (m : Meas ℝ ℝ → ℝ) {g g' : ℝ → ℝ → ℝ}
    (h : ∀ d, 0 ≤ d → ∀ u, g d u = g' d u) (p : ℝ) {lam : Meas ℝ (ℝ × ℝ)} (hlam : IsMoveLaw lam) :
    pullRule m g p lam = pullRule m g' p lam :=
  congrArg m (Finsupp.mapDomain_congr fun n hn => by rw [h n.1 (hlam.wait_nonneg n hn)])

/-- **the worst end or the best end, with real waits: exactly the convex scales remain.**

* `m`: the certainty equivalent (implicit)
* `hm`: it is the worst end, or it is the best end
* `R`: the rule by which long-term power goes back over one move

The result is the equivalence. On the left: the axioms in which more is only never worse, chance is
summed up by `m`, short waits have small effects, and every wait counts. On the right: there are two
scales that fall strictly and are convex, one for later values above and one for later values below
the present power, and the rule reads that end after each distance `u` has become `φ⁻¹(φ u + d)`
during its wait `d`. -/
theorem lowAxiomsWeak_scales_iff {m : Meas ℝ ℝ → ℝ}
    (hm : (∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsLeast {x | x ∈ ℓ.support} (m ℓ)) ∨
      ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsGreatest {x | x ∈ ℓ.support} (m ℓ)) (R : MoveRule ℝ) :
    (LowAxiomsWeak R ∧ (∀ p μ, Meas.IsProb μ → valueChance R p μ = m μ) ∧ AxiomShortWait R ∧
      AxiomWaitCounts R) ↔
      ∃ φ ψ, IsScale φ ∧ IsScale ψ ∧
        ∀ p lam, IsMoveLaw lam → R p lam = pullRule m (scalePull φ ψ) p lam := by
  have hw := (isWeakEquiv_iff m).2 (Or.inr hm)
  constructor
  · rintro ⟨h, hc, h1, h2⟩
    obtain ⟨g, hg, hR⟩ := (lowAxiomsWeak_ends_iff hm R).1 ⟨h, hc⟩
    have e : ∀ d, 0 ≤ d → ∀ u, valueSure R 0 d u = g d u := fun d hd u => by
      rw [valueSure_of_pull hw hR 0 hd u, sub_zero, zero_add]
    obtain ⟨φ, ψ, hφ, hψ, hs⟩ := (isPull_iff_scales g).1 ⟨hg,
      fun u => (h1 0 u).congr' (eventually_mem_nhdsWithin.mono fun d hd => e d hd u),
      fun d hd u hu => by simpa only [e d hd.le u, sub_zero] using h2 0 d u hd hu⟩
    exact ⟨φ, ψ, hφ, hψ, fun p lam hlam => (hR p lam hlam).trans (pullRule_congr m hs p hlam)⟩
  · rintro ⟨φ, ψ, hφ, hψ, hR⟩
    obtain ⟨hg, h1, h2⟩ := (isPull_iff_scales (scalePull φ ψ)).2 ⟨φ, ψ, hφ, hψ, fun _ _ _ => rfl⟩
    obtain ⟨h, hc⟩ := (lowAxiomsWeak_ends_iff hm R).2 ⟨_, hg, hR⟩
    refine ⟨h, hc, fun p x => ?_, fun p d x hd hx => ?_⟩
    · have h3 := (h1 (x - p)).const_add p
      rw [add_sub_cancel] at h3
      exact h3.congr' (eventually_mem_nhdsWithin.mono fun d hd =>
        (valueSure_of_pull hw hR p hd x).symm)
    · rw [valueSure_of_pull hw hR p hd.le x, add_sub_cancel_left]
      exact h2 d hd (x - p) (sub_ne_zero.2 hx)

end WholeLow

end SafeAgents
