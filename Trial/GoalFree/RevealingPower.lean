import Trial.GoalFree.RevealingGame
import Trial.GoalFree.ProspectsUnique

/-!
# The individual power of the goal-revelation paper is the metric with random times (trial)

The goal-revelation paper (Ruiz-Serra, Gavenčiak and Heitzig 2026, arXiv:2611.07247; library
`RevealingGoals/`) takes a play of `T` rounds, goals that are disjoint sets of courses, and for
each goal a way to pursue it. The capability for a goal is the mean of `γ^τ` on the event that the
course is in the goal, where `τ` is the first time at which the course so far makes this certain.
Its individual power is `log₂ ∑_g C_g^ζ`.

* `goalOutlook`: which goal is attained, and when this is certain, read as a prospect: the outcomes
  are the goals, each with the volume 1, and the plans are all policies.
* `capability_eq_meanDisc`: a capability of the paper is the discounted chance of this outcome, with
  the rate `r = −log γ`.
* `indPower_le`, `exists_indPower_eq`: the individual power of the paper is at most `ζ` times the
  metric `prospectPower ζ r` of this prospect, whatever way each goal is pursued, and there are
  best ways, for which the two are equal.
* `indPower_of_axioms`: so a metric that meets the five axioms without goals is, on these prospects,
  `1/ζ` times the greatest individual power of the paper, for some `ζ ≥ 1` and `r ≥ 0`.
* `power_chain`: with the best ways to pursue the goals, the chain of the paper starts from a bound
  that reads only the metric of the prospect.

**Status**: proved with the standard axioms only; no `sorry`. The definitions `certAt`,
`courseUnder` and `goalOutlook` are for review.
-/

namespace SafeAgents

open MeasureTheory Set
open scoped ENNReal
open RevealingGoals (FinProb Policy roll rollW certified discCert)

namespace GoalFree

variable {S Ah 𝒢 : Type} [Fintype S] [Fintype Ah] [Fintype 𝒢] {T : ℕ}

/-! ### Goals as outcomes -/

open scoped Classical in
/-- **The time at which a course makes a goal certain**: the least time `t` such that every course
that is the same up to `t` is in the goal; 0 if there is none.

* `S`: the states (implicit)
* `T`: a natural number (implicit)
* `Ξ`: the goal, a set of courses
* `ξ`: the course

The result is a real number. -/
noncomputable def certAt (Ξ : Finset (Fin (T + 1) → S)) (ξ : Fin (T + 1) → S) : ℝ :=
  if h : ∃ t, certified Ξ ξ t then (Nat.find h : ℝ) else 0

/-- **The law of the course under a policy.**

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`: `S` is finite; `Ah` is finite
* `T`: a natural number (implicit)
* `κ`: the channel from state and act to the next state
* `s₀`: the state at the start
* `q`: the policy

The result is a law on the courses. -/
noncomputable def courseUnder (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) :
    FinProb (Fin (T + 1) → S) :=
  (roll κ s₀ q).map fun ax => RevealingGoals.Game.trajOf s₀ ax.2

/-- **Which goal is attained, and when this is certain, as a prospect.** The outcomes are the
goals, each with the volume 1; the plans are all policies, and each act may depend on all that was
seen and done before. A goal comes at the time at which the course makes it certain; a course that
is in no goal is a plan that has come to nothing.

* `S`, `Ah`, `𝒢`: the states, the human's actions, the goals (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Fintype 𝒢]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `𝒢`
  is finite; `Ah` is not empty
* `T`: a natural number (implicit)
* `κ`: the channel from state and act to the next state
* `s₀`: the state at the start
* `sat`: the set of courses that attain each goal

The result is a prospect. -/
noncomputable def goalOutlook [Nonempty Ah] (κ : S → Ah → FinProb S) (s₀ : S)
    (sat : 𝒢 → Finset (Fin (T + 1) → S)) : Prospect where
  Out := 𝒢
  Opt := Policy S Ah T
  ne := ⟨fun _ _ _ => RevealingGoals.uniform Ah⟩
  law := fun q g => ∑ ξ ∈ sat g,
    ENNReal.ofReal ((courseUnder κ s₀ q).p ξ) • Measure.dirac (certAt (sat g) ξ)
  vol := fun _ => 1

omit [Fintype S] in
/-- the time at which a goal is certain is not negative.

* `S`: the states (implicit)
* `T`: a natural number (implicit)
* `Ξ`: the goal, a set of courses
* `ξ`: the course

The result is an inequality. -/
theorem certAt_nonneg (Ξ : Finset (Fin (T + 1) → S)) (ξ : Fin (T + 1) → S) : 0 ≤ certAt Ξ ξ := by
  unfold certAt
  split_ifs
  · positivity
  · exact le_rfl

/-- for a course in the goal, the discounted certificate of the paper is `e^(−r t)`, with `t` the
time at which the goal is certain.

* `S`: the states (implicit)
* `[Fintype S]`: `S` is finite
* `T`: a natural number (implicit)
* `h`: `ξ ∈ Ξ`
* `r`: the rate
* `Ξ`: the goal (implicit)
* `ξ`: the course (implicit), with `h`: it is in the goal

The result is an equation. -/
theorem discCert_exp (r : ℝ) {Ξ : Finset (Fin (T + 1) → S)} {ξ : Fin (T + 1) → S} (h : ξ ∈ Ξ) :
    discCert (Real.exp (-r)) Ξ ξ = Real.exp (-(r * certAt Ξ ξ)) := by
  have he : ∃ t, certified Ξ ξ t := (RevealingGoals.mem_iff_certified Ξ ξ).2.1 h
  unfold discCert certAt
  rw [dite_eq_left he, dite_eq_left he, ite_eq_left h, mul_one, ← Real.exp_nat_mul]
  congr 1
  ring

omit [Fintype S] in
/-- a course outside the goal has the discounted certificate 0.

* `S`: the states (implicit)
* `T`: a natural number (implicit)
* `h`: `ξ ∉ Ξ`
* `γ`: the discount
* `Ξ`: the goal (implicit)
* `ξ`: the course (implicit), with `h`: it is not in the goal

The result is an equation. -/
theorem discCert_of_notMem (γ : ℝ) {Ξ : Finset (Fin (T + 1) → S)} {ξ : Fin (T + 1) → S}
    (h : ξ ∉ Ξ) : discCert γ Ξ ξ = 0 := by
  unfold discCert
  rw [ite_eq_right h, mul_zero]

variable [Nonempty Ah] (κ : S → Ah → FinProb S) (s₀ : S) (sat : 𝒢 → Finset (Fin (T + 1) → S))

/-- the discounted chance of a goal under a policy, as a sum over the courses.

* `S`, `Ah`, `𝒢`: the states, the human's actions, the goals (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Fintype 𝒢]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `𝒢`
  is finite; `Ah` is not empty
* `T`: a natural number (implicit)
* `κ`: the channel from state and act to the next state
* `s₀`: the state at the start
* `sat`: the set of courses that attain each goal
* `r`: the rate
* `q`: the policy
* `g`: the goal

The result is an equation of extended nonnegative reals. -/
theorem meanDisc_goalOutlook (r : ℝ) (q : Policy S Ah T) (g : 𝒢) :
    meanDisc r ((goalOutlook κ s₀ sat).law q g) = ENNReal.ofReal
      (∑ ξ, (courseUnder κ s₀ q).p ξ * discCert (Real.exp (-r)) (sat g) ξ) := by
  classical
  have e : ∑ ξ, (courseUnder κ s₀ q).p ξ * discCert (Real.exp (-r)) (sat g) ξ
      = ∑ ξ ∈ sat g, (courseUnder κ s₀ q).p ξ * Real.exp (-(r * certAt (sat g) ξ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (sat g)) fun ξ _ h => by
      rw [discCert_of_notMem _ h, mul_zero]]
    exact Finset.sum_congr rfl fun ξ h => by rw [discCert_exp r h]
  rw [e, ENNReal.ofReal_sum_of_nonneg fun ξ _ =>
    mul_nonneg ((courseUnder κ s₀ q).nonneg ξ) (Real.exp_nonneg _)]
  change ∫⁻ d, ENNReal.ofReal (Real.exp (-(r * d)))
    ∂(∑ ξ ∈ sat g, ENNReal.ofReal ((courseUnder κ s₀ q).p ξ)
      • Measure.dirac (certAt (sat g) ξ)) = _
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    ENNReal.ofReal_mul ((courseUnder κ s₀ q).nonneg ξ)]

/-- **A capability of the paper is a discounted chance of the prospect.**

* `S`, `Ah`, `𝒢`: the states, the human's actions, the goals (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Fintype 𝒢]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `𝒢`
  is finite; `Ah` is not empty
* `T`: a natural number (implicit)
* `G`: the game of the paper
* `sat`: the set of courses that attain each goal
* `r`: the rate; the discount of the paper is `γ = e^(−r)`
* `g`: the goal

The result is an equation of reals. -/
theorem capability_eq_meanDisc (G : RevealingGoals.Game S Ah 𝒢 T) (r : ℝ) (g : 𝒢) :
    G.capability sat (Real.exp (-r)) g
      = (meanDisc r ((goalOutlook G.κ G.s₀ sat).law (G.πh g) g)).toReal := by
  rw [meanDisc_goalOutlook, ENNReal.toReal_ofReal]
  · rfl
  · exact Finset.sum_nonneg fun ξ _ => mul_nonneg ((courseUnder G.κ G.s₀ (G.πh g)).nonneg ξ)
      (RevealingGoals.discCert_nonneg (Real.exp_nonneg _) _ _)

/-! ### The laws of the prospect -/

/-- the chance that a goal is attained under a policy.

* `S`, `Ah`, `𝒢`: the states, the human's actions, the goals (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Fintype 𝒢]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `𝒢`
  is finite; `Ah` is not empty
* `T`: a natural number (implicit)
* `κ`: the channel from state and act to the next state
* `s₀`: the state at the start
* `sat`: the set of courses that attain each goal
* `q`: the policy
* `g`: the goal

The result is an equation. -/
theorem law_goalOutlook_univ (q : Policy S Ah T) (g : 𝒢) :
    (goalOutlook κ s₀ sat).law q g univ
      = ENNReal.ofReal (∑ ξ ∈ sat g, (courseUnder κ s₀ q).p ξ) := by
  change (∑ ξ ∈ sat g, ENNReal.ofReal ((courseUnder κ s₀ q).p ξ)
    • Measure.dirac (certAt (sat g) ξ)) univ = _
  rw [_root_.sum_apply, ENNReal.ofReal_sum_of_nonneg fun ξ _ => (courseUnder κ s₀ q).nonneg ξ]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]

/-- goals that are disjoint, and of which some can be attained, give a prospect with the laws of
prospects.

* `S`, `Ah`, `𝒢`: the states, the human's actions, the goals (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Fintype 𝒢]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `𝒢`
  is finite; `Ah` is not empty
* `T`: a natural number (implicit)
* `κ`: the channel from state and act to the next state
* `s₀`: the state at the start
* `sat`: the set of courses that attain each goal
* `hdisj`: that the goals are disjoint
* `hsome`: that some policy attains some goal with a positive chance

The result is that the laws hold. -/
theorem ok_goalOutlook (hdisj : ∀ g g', g ≠ g' → Disjoint (sat g) (sat g'))
    (hsome : ∃ q g, ∃ ξ ∈ sat g, 0 < (courseUnder κ s₀ q).p ξ) :
    (goalOutlook κ s₀ sat).Ok where
  mass := fun q => by
    classical
    change ∑ g : 𝒢, (goalOutlook κ s₀ sat).law q g univ ≤ 1
    simp_rw [law_goalOutlook_univ κ s₀ sat q]
    rw [← ENNReal.ofReal_sum_of_nonneg fun g _ =>
      Finset.sum_nonneg fun ξ _ => (courseUnder κ s₀ q).nonneg ξ, ← ENNReal.ofReal_one,
      ← Finset.sum_biUnion fun g _ g' _ h => hdisj g g' h]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← (courseUnder κ s₀ q).sum_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun ξ _ _ => (courseUnder κ s₀ q).nonneg ξ
  later := fun q g => by
    change (∑ ξ ∈ sat g, ENNReal.ofReal ((courseUnder κ s₀ q).p ξ)
      • Measure.dirac (certAt (sat g) ξ)) (Iio 0) = 0
    rw [_root_.sum_apply]
    refine Finset.sum_eq_zero fun ξ _ => ?_
    rw [_root_.smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (by simpa using certAt_nonneg (sat g) ξ), smul_zero]
  vol := fun _ => one_pos
  some := by
    obtain ⟨q, g, ξ, hξ, h⟩ := hsome
    refine ⟨q, g, fun h0 => ?_⟩
    have h1 := law_goalOutlook_univ κ s₀ sat q g
    rw [h0, FunLike.coe_zero, Pi.zero_apply, eq_comm, ENNReal.ofReal_eq_zero] at h1
    exact absurd h1 (not_le_of_gt (Finset.sum_pos' (fun ξ _ => (courseUnder κ s₀ q).nonneg ξ)
      ⟨ξ, hξ, h⟩))

/-! ### Best ways to pursue a goal -/

/-- the laws on finitely many things form a compact set.

* `[Fintype α]`: `α` is finite
* `α`: the type of the things

The result is a proposition. -/
theorem isCompact_laws (α : Type) [Fintype α] :
    IsCompact {f : α → ℝ | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1} := by
  refine (isCompact_univ_pi fun _ : α => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ ?_
  · have h1 : IsClosed (⋂ x : α, {f : α → ℝ | 0 ≤ f x}) :=
      isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {f : α → ℝ | ∑ x, f x = 1} :=
      isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const
    convert h1.inter h2 using 1
    ext f
    simp
  · intro f hf x _
    refine ⟨hf.1 x, ?_⟩
    rw [← hf.2]
    exact Finset.single_le_sum (fun y _ => hf.1 y) (Finset.mem_univ x)

/-- **For each number that a course is worth, some policy has the greatest mean.**

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `T`: a natural number (implicit)
* `κ`: the channel from state and act to the next state
* `s₀`: the state at the start
* `f`: the worth of each course

The result is that a policy exists whose mean worth is at least that of every other policy. -/
theorem exists_bestPolicy (f : (Fin (T + 1) → S) → ℝ) : ∃ q : Policy S Ah T, ∀ q' : Policy S Ah T,
    ∑ ξ, (courseUnder κ s₀ q').p ξ * f ξ ≤ ∑ ξ, (courseUnder κ s₀ q).p ξ * f ξ := by
  let Raw := Fin T → (Fin T → Option Ah) → (Fin T → Option S) → Ah → ℝ
  let K : Set Raw := Set.pi univ fun _ => Set.pi univ fun _ => Set.pi univ fun _ =>
    {f : Ah → ℝ | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1}
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_laws Ah
  let raw : Policy S Ah T → Raw := fun q t a x => (q t a x).p
  have hraw : ∀ q, raw q ∈ K := fun q t _ a _ x _ => ⟨(q t a x).nonneg, (q t a x).sum_one⟩
  let pay : Raw → ℝ := fun w => ∑ ax : (Fin T → Ah) × (Fin T → S),
    (∏ t : Fin T, w t (RevealingGoals.mask t ax.1) (RevealingGoals.mask t ax.2) (ax.1 t) *
      (κ (RevealingGoals.prevState s₀ ax.2 t) (ax.1 t)).p (ax.2 t))
      * f (RevealingGoals.Game.trajOf s₀ ax.2)
  have hpay : ∀ q, ∑ ξ, (courseUnder κ s₀ q).p ξ * f ξ = pay (raw q) := fun q =>
    (roll κ s₀ q).sum_law_mul (fun ax => RevealingGoals.Game.trajOf s₀ ax.2) f
  have hc : Continuous pay := by
    refine continuous_finsetSum _ fun ax _ => ?_
    fun_prop
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn
    ⟨raw fun _ _ _ => RevealingGoals.uniform Ah, hraw _⟩ hc.continuousOn
  refine ⟨fun t a x => ⟨w t a x, (hw t trivial a trivial x trivial).1,
    (hw t trivial a trivial x trivial).2⟩, fun q' => ?_⟩
  rw [hpay, hpay]
  exact hmax (hraw q')

/-! ### The individual power of the paper -/

/-- the count of the prospect, without volumes, since all of them are 1.

* `S`, `Ah`, `𝒢`: the states, the human's actions, the goals (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Fintype 𝒢]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `𝒢`
  is finite; `Ah` is not empty
* `T`: a natural number (implicit)
* `κ`: the channel from state and act to the next state
* `s₀`: the state at the start
* `sat`: the set of courses that attain each goal
* `ζ`: the exponent
* `r`: the rate

The result is an equation. -/
theorem prospectValue_goalOutlook (ζ r : ℝ) : prospectValue ζ r (goalOutlook κ s₀ sat)
    = ∑ g : 𝒢, (goalOutlook κ s₀ sat).best r g ^ ζ := by
  change ∑ g : 𝒢, (1 : ℝ) ^ (1 - ζ) * (goalOutlook κ s₀ sat).best r g ^ ζ = _
  exact Finset.sum_congr rfl fun g _ => by rw [Real.one_rpow, one_mul]

/-- a capability of the paper is at most the best discounted chance of the prospect.

* `S`, `Ah`, `𝒢`: the states, the human's actions, the goals (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Fintype 𝒢]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `𝒢`
  is finite; `Ah` is not empty
* `T`: a natural number (implicit)
* `hr`: `0 ≤ r`
* `sat`: the set of courses that attain each goal
* `G`: the game of the paper (channel, first state, prior law of the goal, policy for each goal)
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `hO`: that the prospect has the laws of prospects
* `g`: the goal

The result is an inequality. -/
theorem capability_le_best (G : RevealingGoals.Game S Ah 𝒢 T) {r : ℝ} (hr : 0 ≤ r)
    (hO : (goalOutlook G.κ G.s₀ sat).Ok) (g : 𝒢) :
    G.capability sat (Real.exp (-r)) g ≤ (goalOutlook G.κ G.s₀ sat).best r g := by
  rw [capability_eq_meanDisc]
  exact ENNReal.toReal_mono ((hO.iSup_le_one hr g).trans_lt ENNReal.one_lt_top).ne
    (le_iSup (fun q => meanDisc r ((goalOutlook G.κ G.s₀ sat).law q g)) (G.πh g))

omit [Nonempty Ah] in
/-- if some capability is positive, some goal can be attained.

* `S`, `Ah`, `𝒢`: the states, the human's actions, the goals (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Fintype 𝒢]`: `S` is finite; `Ah` is finite; `𝒢` is finite
* `T`: a natural number (implicit)
* `sat`: the set of courses that attain each goal
* `G`: the game of the paper (channel, first state, prior law of the goal, policy for each goal)
* `r`: the rate; the discount of the paper is `γ = e^(−r)`
* `h`: that some capability is positive

The result is a policy, a goal and a course in it with a positive chance. -/
theorem some_of_capability (G : RevealingGoals.Game S Ah 𝒢 T) (r : ℝ)
    (h : ∃ g, 0 < G.capability sat (Real.exp (-r)) g) :
    ∃ q g, ∃ ξ ∈ sat g, 0 < (courseUnder G.κ G.s₀ q).p ξ := by
  obtain ⟨g, hg⟩ := h
  by_contra hno
  push Not at hno
  refine hg.ne' (Finset.sum_eq_zero fun ξ _ => ?_)
  change (courseUnder G.κ G.s₀ (G.πh g)).p ξ * discCert (Real.exp (-r)) (sat g) ξ = 0
  by_cases hξ : ξ ∈ sat g
  · rw [le_antisymm (hno (G.πh g) g ξ hξ) ((courseUnder G.κ G.s₀ (G.πh g)).nonneg ξ), zero_mul]
  · rw [discCert_of_notMem _ hξ, mul_zero]

/-- **The individual power of the paper is at most the metric of the prospect.** This holds for
every way to pursue the goals.

* `S`, `Ah`, `𝒢`: the states, the human's actions, the goals (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Fintype 𝒢]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `𝒢`
  is finite; `Ah` is not empty
* `T`: a natural number (implicit)
* `hdisj`: that the goals are disjoint
* `hζ`, `hr`: `0 < ζ`; `0 ≤ r`
* `sat`: the set of courses that attain each goal, with `hdisj`: they are disjoint
* `G`: the game of the paper (channel, first state, prior law of the goal, policy for each goal)
* `ζ`: the exponent (implicit), with `hζ`: `0 < ζ`
* `r`: the rate (implicit), with `hr`: `0 ≤ r`; the discount of the paper is `γ = e^(−r)`
* `h`: that some goal is attained with a positive chance

The result is an inequality in bits. -/
theorem indPower_le (hdisj : ∀ g g', g ≠ g' → Disjoint (sat g) (sat g'))
    (G : RevealingGoals.Game S Ah 𝒢 T) {ζ : ℝ} (hζ : 0 < ζ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∃ g, 0 < G.capability sat (Real.exp (-r)) g) :
    RevealingGoals.indPower ζ (G.capability sat (Real.exp (-r)))
      ≤ ζ * prospectPower ζ r (goalOutlook G.κ G.s₀ sat) := by
  have hO := ok_goalOutlook G.κ G.s₀ sat hdisj (some_of_capability sat G r h)
  have h0 : ∀ g, 0 ≤ G.capability sat (Real.exp (-r)) g := fun g =>
    (G.capability_bounds sat (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (by linarith)) g).1
  unfold prospectPower
  rw [← mul_assoc, mul_one_div_cancel hζ.ne', one_mul, prospectValue_goalOutlook]
  obtain ⟨g, hg⟩ := h
  exact Real.logb_le_logb_of_le one_lt_two (Finset.sum_pos' (fun g _ => Real.rpow_nonneg (h0 g) _)
    ⟨g, Finset.mem_univ g, Real.rpow_pos_of_pos hg _⟩)
    (Finset.sum_le_sum fun g _ => Real.rpow_le_rpow (h0 g) (capability_le_best sat G hr hO g)
      hζ.le)

/-- **There are best ways to pursue the goals, and for them the two are equal.** One policy for each
goal gives every capability its greatest value at once.

* `S`, `Ah`, `𝒢`: the states, the human's actions, the goals (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Fintype 𝒢]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `𝒢`
  is finite; `Ah` is not empty
* `T`: a natural number (implicit)
* `hdisj`: that the goals are disjoint
* `hsome`: that some policy attains some goal with a positive chance
* `hr`: `0 ≤ r`
* `κ`: the channel from state and act to the next state
* `s₀`: the state at the start
* `sat`: the set of courses that attain each goal, with `hdisj`: they are disjoint, and `hsome`:
  some goal can be attained
* `r`: the rate (implicit), with `hr`: `0 ≤ r`; the discount of the paper is `γ = e^(−r)`

The result is a policy for each goal, whose capability is the best discounted chance of the
prospect, and whose individual power in the paper is `ζ` times the metric of the prospect, for every
`ζ > 0` and every prior law of the goal. -/
theorem exists_indPower_eq (hdisj : ∀ g g', g ≠ g' → Disjoint (sat g) (sat g'))
    (hsome : ∃ q g, ∃ ξ ∈ sat g, 0 < (courseUnder κ s₀ q).p ξ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ πh : 𝒢 → Policy S Ah T, ∀ prior : FinProb 𝒢,
      (∀ g, (⟨κ, s₀, prior, πh⟩ : RevealingGoals.Game S Ah 𝒢 T).capability sat (Real.exp (-r)) g
        = (goalOutlook κ s₀ sat).best r g) ∧
      ∀ ζ : ℝ, 0 < ζ → RevealingGoals.indPower ζ
        ((⟨κ, s₀, prior, πh⟩ : RevealingGoals.Game S Ah 𝒢 T).capability sat (Real.exp (-r)))
          = ζ * prospectPower ζ r (goalOutlook κ s₀ sat) := by
  have hO := ok_goalOutlook κ s₀ sat hdisj hsome
  choose πh hπ using fun g : 𝒢 => exists_bestPolicy κ s₀ (discCert (Real.exp (-r)) (sat g))
  have hcap : ∀ (prior : FinProb 𝒢) (g : 𝒢),
      (⟨κ, s₀, prior, πh⟩ : RevealingGoals.Game S Ah 𝒢 T).capability sat (Real.exp (-r)) g
        = (goalOutlook κ s₀ sat).best r g := fun prior g => by
    refine le_antisymm (capability_le_best sat ⟨κ, s₀, prior, πh⟩ hr hO g) ?_
    rw [capability_eq_meanDisc]
    refine ENNReal.toReal_mono ?_ (iSup_le fun q => ?_)
    · rw [meanDisc_goalOutlook]
      exact ENNReal.ofReal_ne_top
    · exact (meanDisc_goalOutlook κ s₀ sat r q g).le.trans ((ENNReal.ofReal_le_ofReal
        (hπ g q)).trans (meanDisc_goalOutlook κ s₀ sat r (πh g) g).ge)
  refine ⟨πh, fun prior => ⟨hcap prior, fun ζ hζ => ?_⟩⟩
  unfold prospectPower
  rw [← mul_assoc, mul_one_div_cancel hζ.ne', one_mul, prospectValue_goalOutlook]
  exact congrArg (Real.logb 2) (Finset.sum_congr rfl fun g _ => by rw [hcap prior g])

/-- **A metric that meets the five axioms without goals is the greatest individual power of the
paper, on every play and every family of disjoint goals.**

* `hX`: `GoalFree.ProspectAxioms X`
* `X`: the metric on prospects (implicit), with `hX`: it meets the five axioms

The result consists of an exponent `ζ ≥ 1` and a rate `r ≥ 0`, and says: for every play and every
family of disjoint goals of which some can be attained, `ζ` times the metric of the prospect
`goalOutlook` is the greatest of the individual powers of the paper, with the discount `e^(−r)`,
over all ways to pursue the goals for which some capability is positive. -/
theorem indPower_of_axioms {X : Prospect → ℝ} (hX : ProspectAxioms X) :
    ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ (S Ah 𝒢 : Type) [Fintype S] [Fintype Ah] [Fintype 𝒢] [Nonempty Ah]
      (T : ℕ) (κ : S → Ah → FinProb S) (s₀ : S) (prior : FinProb 𝒢)
      (sat : 𝒢 → Finset (Fin (T + 1) → S)), (∀ g g', g ≠ g' → Disjoint (sat g) (sat g')) →
      (∃ q g, ∃ ξ ∈ sat g, 0 < (courseUnder κ s₀ q).p ξ) →
      IsGreatest {x | ∃ πh : 𝒢 → Policy S Ah T,
        (∃ g, 0 < (⟨κ, s₀, prior, πh⟩ : RevealingGoals.Game S Ah 𝒢 T).capability sat
          (Real.exp (-r)) g) ∧ x = RevealingGoals.indPower ζ
          ((⟨κ, s₀, prior, πh⟩ : RevealingGoals.Game S Ah 𝒢 T).capability sat (Real.exp (-r)))}
        (ζ * X (goalOutlook κ s₀ sat)) := by
  obtain ⟨ζ, r, hζ, hr, h⟩ := hX.unique
  refine ⟨ζ, r, hζ, hr, fun S Ah 𝒢 _ _ _ _ T κ s₀ prior sat hdisj hsome => ?_⟩
  have h0 : 0 < ζ := one_pos.trans_le hζ
  have hO := ok_goalOutlook κ s₀ sat hdisj hsome
  rw [h _ hO]
  constructor
  · obtain ⟨πh, hπ⟩ := exists_indPower_eq κ s₀ sat hdisj hsome hr
    obtain ⟨g, hg⟩ := hO.exists_best_pos hr
    exact ⟨πh, ⟨g, by rw [(hπ prior).1 g]; exact hg⟩, ((hπ prior).2 ζ h0).symm⟩
  · rintro x ⟨πh, hpos, rfl⟩
    exact indPower_le sat hdisj ⟨κ, s₀, prior, πh⟩ h0 hr hpos

/-! ### The chain of the paper, from the metric of the prospect -/

/-- the bound of the paper as a function of its individual power.

* `𝒢`: the goals (implicit)
* `[Fintype 𝒢]`, `[Nonempty 𝒢]`: `𝒢` is finite; `𝒢` is not empty
* `ζ`: the exponent (implicit)
* `c`: the capabilities (implicit)
* `h`: that the sum of their powers is positive

The result is an equation. -/
theorem floorB_eq [Nonempty 𝒢] {ζ : ℝ} {c : 𝒢 → ℝ} (h : 0 < ∑ g, c g ^ ζ) :
    RevealingGoals.floorB ζ c
      = RevealingGoals.floorOfPower (Fintype.card 𝒢) (RevealingGoals.indPower ζ c) := by
  have hN : (0 : ℝ) < Fintype.card 𝒢 := by exact_mod_cast Fintype.card_pos
  unfold RevealingGoals.floorB RevealingGoals.floorOfPower RevealingGoals.peMax
    RevealingGoals.indPower
  rw [Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) h,
    Real.rpow_logb two_pos (by norm_num) hN]

/-- **The chain of the paper, from the metric to Klyubin's empowerment.** The goals are disjoint
sets of courses with equal prior chances, and each is pursued in a best way. Then a bound that reads
only the metric of the prospect is at most the revelation of the goal by the course; this is at most
the directed information; and this is at most Klyubin's empowerment of the play.

* `S`, `Ah`, `𝒢`: the states, the human's actions, the goals (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Fintype 𝒢]`, `[Nonempty Ah]`, `[Nonempty 𝒢]`: `S` is finite; `Ah`
  is finite; `𝒢` is finite; `Ah` is not empty; `𝒢` is not empty
* `T`: a natural number (implicit)
* `hdisj`: that the goals are disjoint
* `hsome`: that some policy attains some goal with a positive chance
* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `κ`: the channel from state and act to the next state
* `s₀`: the state at the start
* `sat`: the set of courses that attain each goal, with `hdisj`: they are disjoint, and `hsome`:
  some goal can be attained
* `ζ`: the exponent (implicit), with `hζ`: `1 ≤ ζ`
* `r`: the rate (implicit), with `hr`: `0 ≤ r`

The result is a policy for each goal with the three inequalities. -/
theorem power_chain [Nonempty 𝒢] (hdisj : ∀ g g', g ≠ g' → Disjoint (sat g) (sat g'))
    (hsome : ∃ q g, ∃ ξ ∈ sat g, 0 < (courseUnder κ s₀ q).p ξ) {ζ : ℝ} (hζ : 1 ≤ ζ)
    {r : ℝ} (hr : 0 ≤ r) : ∃ πh : 𝒢 → Policy S Ah T,
      let G : RevealingGoals.Game S Ah 𝒢 T := ⟨κ, s₀, RevealingGoals.uniform 𝒢, πh⟩
      RevealingGoals.floorOfPower (Fintype.card 𝒢) (ζ * prospectPower ζ r (goalOutlook κ s₀ sat))
          ≤ G.rev ∧ G.rev ≤ G.dirInfo ∧ G.dirInfo ≤ klyubin (untilEnd (playTree κ T s₀)) := by
  have h0 : 0 < ζ := one_pos.trans_le hζ
  have hO := ok_goalOutlook κ s₀ sat hdisj hsome
  obtain ⟨πh, hπ⟩ := exists_indPower_eq κ s₀ sat hdisj hsome hr
  refine ⟨πh, ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := game_chain ⟨κ, s₀, RevealingGoals.uniform 𝒢, πh⟩ rfl sat hdisj
    (Real.exp_nonneg (-r)) (Real.exp_le_one_iff.2 (by linarith)) hζ
  refine ⟨?_, h2, h3⟩
  have hs : 0 < ∑ g : 𝒢, (goalOutlook κ s₀ sat).best r g ^ ζ := by
    rw [← prospectValue_goalOutlook]
    exact prospectValue_pos ζ hr hO
  rw [floorB_eq (by rw [funext (hπ (RevealingGoals.uniform 𝒢)).1]; exact hs),
    (hπ (RevealingGoals.uniform 𝒢)).2 ζ h0] at h1
  exact h1

end GoalFree

end SafeAgents
