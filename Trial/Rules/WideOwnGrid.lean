import Trial.Rules.WideOwnPlay

/-!
# Own levels on a grid

This module adds the own-level fixed-point selection to the grid API of
`Trial/Rules/WideRule.lean`. The grid is a `SimpleFunc` of landings; all means
and metric steps read the representative `r z` of the cell containing `z`.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Set Filter
open WideOpen (probs)

namespace WideRule

variable {H A Ar J S Y E D I : Type} [MeasurableSpace Y]

section Definitions

variable [Fintype Ar] [Fintype H] [Fintype A] (R : WideRule H A Ar J S Y E D I)
  (o : WideOwn H S E D) (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ)

/-- The numbers at a state on a grid, for a present choice `q` and later numbers `u`.
The metric part uses the grid density and the representative of each cell. -/
noncomputable def presentOn (r : SimpleFunc Y Y) (q : Ar → ℝ)
    (u : (Option H ⊕ E) × S → ℝ) : (Option H ⊕ E) × S → ℝ
  | (.inl k, x) =>
    R.model.metricStep m (R.model.densOn m r) r Vbar VLbar (fun _ => q) (k, x) (ofMetric u)
  | (.inr e, x) => R.moreAt m r q e x u

/-- The law at a state on a grid when the present levels are `w`. -/
noncomputable def ownLawOn (r : SimpleFunc Y Y) (w : Option H ⊕ E → ℝ)
    (u : (Option H ⊕ E) × S → ℝ) (x : S) : Ar → ℝ :=
  expLaw Finset.univ (R.score (o.own x w) (R.mean m r u x) (R.value m r u x))

/-- A present choice solves the own-level equation on a grid. -/
def SolvesAtOn (r : SimpleFunc Y Y) (u : (Option H ⊕ E) × S → ℝ) (x : S)
    (q : Ar → ℝ) : Prop :=
  q = R.ownLawOn o m r (levels m (R.presentOn m Vbar VLbar r q u) x) u x

/-- A solution on a grid which is best for the lexicographic picking criteria. -/
def PickedAtOn (r : SimpleFunc Y Y) (u : (Option H ⊕ E) × S → ℝ) (x : S)
    (q : Ar → ℝ) : Prop :=
  R.SolvesAtOn o m Vbar VLbar r u x q ∧ ∀ q',
    R.SolvesAtOn o m Vbar VLbar r u x q' →
      AtLeast (o.crit.map fun c q => c (levels m (R.presentOn m Vbar VLbar r q u) x)) q q'

/-- A behaviour follows the own-level rule on a grid. -/
def FollowsOwnOn (r : SimpleFunc Y Y) (φ : S → Ar → ℝ) : Prop :=
  WideOpen.IsBehaviour φ ∧ ∀ x ∉ R.model.terminal, φ x =
    R.ownLawOn o m r (levels m (R.numbersOn m r Vbar VLbar φ) x)
      (R.numbersOn m r Vbar VLbar φ) x

/-- A behaviour takes the picked own-level solution at every nonterminal state of a grid. -/
def PicksOwnOn (r : SimpleFunc Y Y) (φ : S → Ar → ℝ) : Prop :=
  WideOpen.IsBehaviour φ ∧ ∀ x ∉ R.model.terminal,
    R.PickedAtOn o m Vbar VLbar r (R.numbersOn m r Vbar VLbar φ) x (φ x)

end Definitions

variable [Fintype Ar] [Fintype H] [Fintype A] {R : WideRule H A Ar J S Y E D I}
  {o : WideOwn H S E D} {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  {u u' : (Option H ⊕ E) × S → ℝ} {x : S} {q q' : Ar → ℝ} {φ φ' : S → Ar → ℝ}
  {r : SimpleFunc Y Y}

omit [Fintype H] [Fintype A] in
/-- The grid own law is a probability law. -/
theorem ownLawOn_prob [Nonempty Ar] (w : Option H ⊕ E → ℝ)
    (u : (Option H ⊕ E) × S → ℝ) (x : S) :
    (∀ b, 0 ≤ R.ownLawOn o m r w u x b) ∧ ∑ b, R.ownLawOn o m r w u x b = 1 := by
  have h := isBehaviour_law (R := { R with held := fun d x => o.own x w d }) m r u
  exact ⟨h.nonneg x, h.sum_one x⟩

/-- A grid own-level solution consists of probabilities. -/
theorem SolvesAtOn.prob [Nonempty Ar] (h : R.SolvesAtOn o m Vbar VLbar r u x q) :
    (∀ b, 0 ≤ q b) ∧ ∑ b, q b = 1 := by
  rw [h]
  exact ownLawOn_prob _ u x

/-- At a terminal state the grid present numbers do not depend on the present choice
or on the later numbers. -/
theorem presentOn_end (hR : R.Lowers r) (hx : x ∈ R.model.terminal) (k : Option H ⊕ E) :
    R.presentOn m Vbar VLbar r q u (k, x) = R.presentOn m Vbar VLbar r q' u' (k, x) := by
  classical
  rcases k with (_ | h) | e
  · show R.model.lowAt m r VLbar q x _ _ = R.model.lowAt m r VLbar q' x _ _
    unfold WideOpen.lowAt
    rw [ite_eq_left hx, ite_eq_left hx]
  · show R.model.countAt (R.model.densOn m r) r Vbar q h x _ =
      R.model.countAt (R.model.densOn m r) r Vbar q' h x _
    unfold WideOpen.countAt
    rw [ite_eq_left hx, ite_eq_left hx]
  · show R.moreAt m r q e x u = R.moreAt m r q' e x u'
    unfold moreAt
    rw [ite_eq_left (hR.stop_sub e hx), ite_eq_left (hR.stop_sub e hx)]

section GridCongruence

variable [MeasurableSingletonClass Y]

/-- The grid present numbers read only later numbers of lower rank. -/
theorem presentOn_congr (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hr : R.model.Keeps r) (h0 : ∀ b, 0 ≤ q b) (h1 : ∑ b, q b = 1)
    (hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → u y = u' y)
    (k : Option H ⊕ E) :
    R.presentOn m Vbar VLbar r q u (k, x) = R.presentOn m Vbar VLbar r q u' (k, x) := by
  have hd := WideOpen.lowersOn hO hζ hr
  have hR' := hR.on hr
  have h' : ∀ y : Option H × S, R.model.rank y.2 < R.model.rank x →
      ofMetric u y = ofMetric u' y := fun y hy => hu (.inl y.1, y.2) hy
  have h2 : ∀ h, R.model.countAt (R.model.densOn m r) r Vbar q h x (ofMetric u) =
      R.model.countAt (R.model.densOn m r) r Vbar q h x (ofMetric u') := fun h =>
    WideOpen.countAt_congr hd h0 h1 h h'
  rcases k with (_ | h) | e
  · show R.model.lowAt m r VLbar q x (fun h => R.model.countAt (R.model.densOn m r) r Vbar q h x
      (ofMetric u)) (ofMetric u) = _
    rw [funext h2, WideOpen.lowAt_congr hd _ _ h']
    rfl
  · exact h2 h
  · exact moreAt_congr hd hR' q e hu

/-- The numbers of a behaviour on a grid are generated by its present choice and
its later numbers. -/
theorem numbersOn_present (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : R.model.Keeps r) (hφ : WideOpen.IsBehaviour φ)
    (k : Option H ⊕ E) (x : S) :
    R.numbersOn m r Vbar VLbar φ (k, x) =
      R.presentOn m Vbar VLbar r (φ x) (R.numbersOn m r Vbar VLbar φ) (k, x) := by
  obtain ⟨h1, h2⟩ := WideOpen.isMetric_numbersOn hO hζ hp hr Vbar VLbar hφ x
  rcases k with (_ | h) | e
  · show R.model.numbersOn m r Vbar VLbar φ (none, x) = R.model.lowAt m r VLbar (φ x) x
      (fun h => R.model.countAt (R.model.densOn m r) r Vbar (φ x) h x
        (R.model.numbersOn m r Vbar VLbar φ)) (R.model.numbersOn m r Vbar VLbar φ)
    rw [h2, funext h1]
  · exact h1 h
  · exact more_eq (WideOpen.lowersOn hO hζ hr) (hR.on hr) _ φ e x

/-- Only the grid numbers of the behaviour have the present-number equation. -/
theorem eq_numbersOn (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : R.model.Keeps r) (hφ : WideOpen.IsBehaviour φ)
    (hu : ∀ k x, u (k, x) = R.presentOn m Vbar VLbar r (φ x) u (k, x)) :
    u = R.numbersOn m r Vbar VLbar φ := by
  suffices key : ∀ (n : ℕ) (x : S), R.model.rank x = n → ∀ k,
      u (k, x) = R.numbersOn m r Vbar VLbar φ (k, x) from funext fun y => key _ y.2 rfl y.1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx k
    rw [hu, numbersOn_present hO hR hζ hp hr hφ]
    exact presentOn_congr hO hR hζ hr (hφ.nonneg x) (hφ.sum_one x)
      (fun y hy => ih _ (hx ▸ hy) y.2 rfl y.1) k

/-- If two behaviours agree at all lower-rank states, so do their grid numbers. -/
theorem numbersOn_lower (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : R.model.Keeps r) (hφ : WideOpen.IsBehaviour φ)
    (hφ' : WideOpen.IsBehaviour φ')
    (h : ∀ y, R.model.rank y < R.model.rank x → φ' y = φ y)
    (y : (Option H ⊕ E) × S) (hy : R.model.rank y.2 < R.model.rank x) :
    R.numbersOn m r Vbar VLbar φ' y = R.numbersOn m r Vbar VLbar φ y := by
  obtain ⟨k, y⟩ := y
  induction hn : R.model.rank y using Nat.strong_induction_on generalizing y k with
  | _ n ih =>
    subst hn
    rw [numbersOn_present hO hR hζ hp hr hφ', numbersOn_present hO hR hζ hp hr hφ, h y hy]
    exact presentOn_congr hO hR hζ hr (hφ.nonneg y) (hφ.sum_one y)
      (fun z hz => ih _ hz z.1 z.2 (hz.trans hy) rfl) k

/-- Changing the present choice on a grid changes the present numbers in the
same way as on the continuum, while later choices stay fixed. -/
theorem numbersOn_change (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : R.model.Keeps r) (hφ : WideOpen.IsBehaviour φ)
    (hφ' : WideOpen.IsBehaviour φ')
    (h : ∀ y, R.model.rank y < R.model.rank x → φ' y = φ y) (k : Option H ⊕ E) :
    R.numbersOn m r Vbar VLbar φ' (k, x) =
      R.presentOn m Vbar VLbar r (φ' x) (R.numbersOn m r Vbar VLbar φ) (k, x) := by
  rw [numbersOn_present hO hR hζ hp hr hφ']
  exact presentOn_congr hO hR hζ hr (hφ'.nonneg x) (hφ'.sum_one x)
    (numbersOn_lower hO hR hζ hp hr hφ hφ' h) k

omit [Fintype H] in
/-- The grid own law reads only lower-rank later numbers. -/
theorem ownLawOn_congr (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hr : R.model.Keeps r) (hx : x ∉ R.model.terminal)
    (hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → u y = u' y)
    (w : Option H ⊕ E → ℝ) : R.ownLawOn o m r w u x = R.ownLawOn o m r w u' x := by
  unfold ownLawOn
  rw [mean_congr (hR.on hr) hx hu, value_congr (WideOpen.lowersOn hO hζ hr) hu]

/-- A changed choice solves the grid own-level equation exactly when the changed
behaviour follows the grid rule at that state. -/
theorem solvesAtOn_change (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : R.model.Keeps r) (hφ : WideOpen.IsBehaviour φ)
    (hφ' : WideOpen.IsBehaviour φ') (hx : x ∉ R.model.terminal)
    (h : ∀ y, R.model.rank y < R.model.rank x → φ' y = φ y) :
    R.SolvesAtOn o m Vbar VLbar r (R.numbersOn m r Vbar VLbar φ) x (φ' x) ↔ φ' x =
      R.ownLawOn o m r (levels m (R.numbersOn m r Vbar VLbar φ') x)
        (R.numbersOn m r Vbar VLbar φ') x := by
  unfold SolvesAtOn
  rw [levels_congr fun k => (numbersOn_change hO hR hζ hp hr hφ hφ' h k).symm,
    ownLawOn_congr hO hR hζ hr hx (numbersOn_lower hO hR hζ hp hr hφ hφ' h)]

/-- Whether a choice solves the grid equation depends only on lower-rank numbers. -/
theorem solvesAtOn_congr [Nonempty Ar] (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hr : R.model.Keeps r) (hx : x ∉ R.model.terminal)
    (hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → u y = u' y)
    (h : R.SolvesAtOn o m Vbar VLbar r u x q) : R.SolvesAtOn o m Vbar VLbar r u' x q := by
  obtain ⟨h0, h1⟩ := h.prob
  have h2 : levels m (R.presentOn m Vbar VLbar r q u) x =
      levels m (R.presentOn m Vbar VLbar r q u') x :=
    levels_congr fun k => presentOn_congr hO hR hζ hr h0 h1 hu k
  unfold SolvesAtOn at h ⊢
  rwa [← h2, ← ownLawOn_congr hO hR hζ hr hx hu]

/-- Whether a choice is picked on a grid depends only on lower-rank numbers. -/
theorem pickedAtOn_congr [Nonempty Ar] (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hr : R.model.Keeps r) (hx : x ∉ R.model.terminal)
    (hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → u y = u' y)
    (h : R.PickedAtOn o m Vbar VLbar r u x q) : R.PickedAtOn o m Vbar VLbar r u' x q := by
  refine ⟨solvesAtOn_congr hO hR hζ hr hx hu h.1, fun q' hq' => ?_⟩
  have h1 := solvesAtOn_congr hO hR hζ hr hx (fun y hy => (hu y hy).symm) hq'
  have h2 : ∀ q, R.SolvesAtOn o m Vbar VLbar r u x q →
      levels m (R.presentOn m Vbar VLbar r q u) x =
        levels m (R.presentOn m Vbar VLbar r q u') x := fun q hq =>
    levels_congr fun k => presentOn_congr hO hR hζ hr hq.prob.1 hq.prob.2 hu k
  have h3 := h.2 q' h1
  have e : ∀ v : (Option H ⊕ E) × S → ℝ,
      (o.crit.map fun c q => c (levels m (R.presentOn m Vbar VLbar r q v) x)) =
        o.crit.map fun c (q : Ar → ℝ) => c ((fun q => levels m (R.presentOn m Vbar VLbar r q v) x) q) :=
    fun v => rfl
  rw [e, atLeast_map] at h3 ⊢
  rwa [← h2 q h.1, ← h2 q' h1]

/-- At one state at most one grid solution is picked when the criteria separate
the own references. -/
theorem pickedAtOn_unique (hs : o.Separates) (h : R.PickedAtOn o m Vbar VLbar r u x q)
    (h' : R.PickedAtOn o m Vbar VLbar r u x q') : q = q' := by
  have h1 := atLeast_antisymm (h.2 q' h'.1) (h'.2 q h.1)
  rw [h.1, h'.1]
  unfold ownLawOn
  rw [hs x _ _ fun c hc => h1 _ (List.mem_map.2 ⟨c, hc, rfl⟩)]

/-- At most one behaviour is picked on a grid, up to terminal states. -/
theorem picksOwnOn_unique [Nonempty Ar] (hO : R.model.Fits) (hR : R.Lowers id) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : R.model.Keeps r) (hs : o.Separates)
    (h : R.PicksOwnOn o m Vbar VLbar r φ) (h' : R.PicksOwnOn o m Vbar VLbar r φ')
    (hx : x ∉ R.model.terminal) : φ x = φ' x := by
  have key : ∀ (n : ℕ) (x : S), R.model.rank x = n → (x ∉ R.model.terminal → φ x = φ' x) ∧
      ∀ k, R.numbersOn m r Vbar VLbar φ (k, x) = R.numbersOn m r Vbar VLbar φ' (k, x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      have hu : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x →
          R.numbersOn m r Vbar VLbar φ y = R.numbersOn m r Vbar VLbar φ' y := fun y hy =>
        (ih _ (hx ▸ hy) y.2 rfl).2 y.1
      have h1 : x ∉ R.model.terminal → φ x = φ' x := fun ht =>
        pickedAtOn_unique hs (pickedAtOn_congr hO hR hζ hr ht hu (h.2 x ht)) (h'.2 x ht)
      refine ⟨h1, fun k => ?_⟩
      rw [numbersOn_present hO hR hζ hp hr h.1, numbersOn_present hO hR hζ hp hr h'.1]
      by_cases ht : x ∈ R.model.terminal
      · exact presentOn_end (hR.on hr) ht k
      · rw [h1 ht]
        exact presentOn_congr hO hR hζ hr (h'.1.nonneg x) (h'.1.sum_one x) hu k
  exact (key _ x rfl).1 hx

end GridCongruence

end WideRule

end SafeAgents
