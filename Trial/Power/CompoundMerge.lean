import Trial.Power.CompoundVerdicts

/-!
# Trial: the two readings of the waypoints of the compound model `M*`

In the public note "A candidate power metric for a hierarchy of models" a move of `M*` is followed
by the hand-overs, so a waypoint has to say where it ends. The written-out equation of the note sums
over the landing `x′` in the finest model and the settled situation `s′`; the text says `(a, s′)`.
Both readings are here, none is chosen.

* **Waypoints `(a, x′, s′)`**: `Hierarchy.count`. `count_split` is its equation in this form: the
  waypoint `(a, x′)` of the finest model is split by the law of the settled situation, volume and
  probability alike, and the count is the one-model count on these waypoints.
* **Waypoints `(a, s′)`**: `Hierarchy.mergedCount`. Landings with one action and one settled
  situation are one waypoint; their volumes add up, and so do their probabilities.
* **Comparison** (`mergedCount_le_count`): for `ζ ≥ 1` the second is at most the first. They agree
  when no two landings of a move with one action can lead to the same situation [by hand]. Example
  [by hand]: `z` leads under `a` to the exits `e₁` with 9/10 and `e₂` with 1/10, both lead to `T`,
  all weights and the count at `T` are 1, `ζ = 2`; the first reading gives
  `1 + 81/100 + 1/100 = 91/50`, the second `1 + 1/2 = 3/2`.
* A limit of the second reading: a model gives the probability of a landing when the human aims at
  that landing. If the human can steer between the landings that are merged, the probabilities added
  here belong to different behaviours, and their sum is an upper bound of the probability of
  `(a, s′)` under one behaviour, not its value.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace Hierarchy

variable {K D H A Ar ι : Type} {St : ι → Type}

/-- the settled situations that a situation leads to do not have a higher rank.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `hh`: hand-overs lower the rank
* `s`: the situation
* `s'`: a settled situation (implicit)
* `hs'`: the law from `s` charges `s'`

The result is `Hy.rank s' ≤ Hy.rank s`. -/
theorem settle_rank_le [Semiring K] (Hy : Hierarchy K D H A Ar ι St) (hh : Hy.HandLaw)
    (s : Sit ι St) {s' : Sit ι St} (hs' : s' ∈ (Hy.settle s).support) :
    Hy.rank s' ≤ Hy.rank s := by
  classical
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | none =>
      rw [Hy.settle_none hμ] at hs'
      have e : s' = s := by simpa using Finsupp.support_single_subset hs'
      rw [e, hn]
    | some μ =>
      rw [Hy.settle_some hh hμ] at hs'
      obtain ⟨s₁, hs₁, hs₂⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hs')
      have h1 : Hy.rank s₁ < n := hn ▸ hh s μ hμ s₁ hs₁
      exact (ih _ h1 s₁ (Finsupp.support_smul hs₂) rfl).trans h1.le

/-- the law of the settled situation is a probability, for sound data.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `Hy`: the hierarchy (implicit)
* `hh`: hand-overs lower the rank
* `hs`: the data of `Hy` are sound
* `s`: the situation

The result is `Meas.IsProb (Hy.settle s)`. -/
theorem settle_isProb [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Hy : Hierarchy K D H A Ar ι St} (hh : Hy.HandLaw) (hs : Hy.Sound) (s : Sit ι St) :
    Meas.IsProb (Hy.settle s) := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | none => rw [Hy.settle_none hμ]; exact Meas.isProb_pure s
    | some μ =>
      rw [Hy.settle_some hh hμ]
      exact (hs.hand_prob hμ).bind fun s₁ hs₁ => ih _ (hn ▸ hh s μ hμ s₁ hs₁) s₁ rfl

/-- **The count on the waypoints `(a, x′, s′)`**: at a settled situation off the edge, the hand-over
splits the waypoint `(a, x′)` of the finest model into one part for each settled situation `s′`,
with the volume and the probability multiplied by the probability of `s′`. This is the equation of
the count of one model, on the situations and with these waypoints.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `Hy`: the hierarchy (implicit)
* `hl`: the rank laws of `Hy`
* `hs`: the data of `Hy` are sound
* `term`: the term (implicit)
* `hsp`: `term` splits
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is not negative
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `Vbar`, `h`: as in `Hierarchy.count`
* `ix`, `up`: the finest state and the chain above it (implicit)
* `hh`: the situation is settled
* `ht`: the situation is not at the edge

The result is the equation. -/
theorem count_split [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Hy : Hierarchy K D H A Ar ι St} (hl : Hy.Lawful) (hs : Hy.Sound) {term : K → K → K}
    (hsp : TermSplits term) {p₀ : K} (hp : 0 ≤ p₀) {disc : D → K} (hd : ∀ d, 0 ≤ disc d)
    (Vbar : H → Sit ι St → K) (h : H) {ix : Σ i, St i} {up : Sit ι St}
    (hh : Hy.hand (ix :: up) = none) (ht : (Hy.model ix.1).terminal ix.2 = false) :
    Hy.count term p₀ disc Vbar h (ix :: up) = 1 + ∑ y ∈ (Hy.model ix.1).ways h ix.2,
      ∑ s' ∈ (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).support,
        term ((Hy.model ix.1).wayW h y / p₀ * Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s')
            ((Hy.model ix.1).aimQ disc h ix.2 y *
              Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s') *
          Hy.count term p₀ disc Vbar h s' := by
  rw [Hy.count_handover hl.hand hl.way term p₀ disc Vbar h hh ht]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
  change _ * ∑ s' ∈ (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).support,
    Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' * Hy.count term p₀ disc Vbar h s' = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have hR := (Meas.nonNeg_iff _).1
    (settle_isProb hl.hand hs ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).1 s'
  have e := hsp ((Hy.model ix.1).wayW h y / p₀) ((Hy.model ix.1).aimQ disc h ix.2 y) _
    (div_nonneg (WayModel.wayW_pos (hs.model ix.1) h y).le hp)
    (Meas.expect_nonneg ((hs.model ix.1).aim_sub h ix.2 y).1 fun d _ => hd d) hR
  rw [e]
  exact (mul_assoc _ _ _).symm

section Merged

variable [Field K] (Hy : Hierarchy K D H A Ar ι St)

open Classical in
/-- the waypoints `(a, s′)` of a move: the actions with the settled situations that it can lead to.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `h`: the human
* `ix`, `up`: the finest state and the chain above it

The result is a finite set. -/
noncomputable def mergedWays (h : H) (ix : Σ i, St i) (up : Sit ι St) :
    Finset (Option A × Sit ι St) :=
  ((Hy.model ix.1).ways h ix.2).biUnion fun y =>
    (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).support.image fun s' => (y.1, s')

/-- the total of a quantity over the landings that are merged in one waypoint `(a, s′)`: each
landing `(a, x′)` counts with the probability that the hand-over leads from it to `s′`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `h`: the human
* `ix`, `up`: the finest state and the chain above it
* `f`: the quantity, a function on the waypoints of the finest model
* `z`: the waypoint `(a, s′)`

The result is a scalar. -/
noncomputable def mergedSum (h : H) (ix : Σ i, St i) (up : Sit ι St)
    (f : Option A × St ix.1 → K) (z : Option A × Sit ι St) : K :=
  ∑ y ∈ (Hy.model ix.1).ways h ix.2, exitShare
    (fun _ : Unit => Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) (fun _ => y.1) z () * f y

/-- the kernel of the moves on the waypoints `(a, s′)`: each has the term of its total volume and
its total probability.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`: as in `Hierarchy.count`
* `h`: the human
* the last argument: the situation

The result is a finitely supported function on the situations. -/
noncomputable def mergedMove (term : K → K → K) (p₀ : K) (disc : D → K) (h : H) :
    Sit ι St → Meas K (Sit ι St)
  | [] => 0
  | ix :: up => if (Hy.model ix.1).terminal ix.2 then 0
      else ∑ z ∈ Hy.mergedWays h ix up,
        term (Hy.mergedSum h ix up (fun y => (Hy.model ix.1).wayW h y / p₀) z)
          (Hy.mergedSum h ix up ((Hy.model ix.1).aimQ disc h ix.2) z) • Meas.pure z.2

/-- **The count on the waypoints `(a, s′)`** of the compound model, the reading of the note's text:
landings with one action and one settled situation are one waypoint. `Hierarchy.count` is the
reading of the note's equation, `(a, x′, s′)`; none of the two is chosen.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`, `Vbar`: as in `Hierarchy.count`
* `h`: the human

The result is a function on the situations. -/
noncomputable def mergedCount (term : K → K → K) (p₀ : K) (disc : D → K)
    (Vbar : H → Sit ι St → K) (h : H) : Sit ι St → K :=
  linSolve Hy.rank (Hy.countConst (Vbar h)) fun s =>
    (Hy.hand s).getD (Hy.mergedMove term p₀ disc h s)

variable {Hy}

/-- the kernel of the count on the waypoints `(a, s′)` lowers the rank.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy (implicit)
* `hl`: the rank laws of `Hy`
* `term`, `p₀`, `disc`: as in `Hierarchy.count`
* `h`: the human

The result is that every situation to which the kernel leads has a lower rank. -/
theorem mergedKern_rankDecreasing (hl : Hy.Lawful) (term : K → K → K) (p₀ : K) (disc : D → K)
    (h : H) : RankDecreasing Hy.rank fun s =>
      (Hy.hand s).getD (Hy.mergedMove term p₀ disc h s) := by
  classical
  intro s s' hs'
  cases hμ : Hy.hand s with
  | some μ =>
    simp only [hμ, Option.getD_some] at hs'
    exact hl.hand s μ hμ s' hs'
  | none =>
    simp only [hμ, Option.getD_none] at hs'
    cases s with
    | nil => exact absurd hs' (by simp [mergedMove])
    | cons ix up =>
      cases ht : (Hy.model ix.1).terminal ix.2 with
      | true => exact absurd hs' (by simp [mergedMove, ht])
      | false =>
        simp only [mergedMove, ht, Bool.false_eq_true, ite_false] at hs'
        obtain ⟨z, hz, hz'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hs')
        have e : s' = z.2 := by
          simpa using Finsupp.support_single_subset (Finsupp.support_smul hz')
        subst e
        obtain ⟨y, hy, hy'⟩ := Finset.mem_biUnion.1 hz
        obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.1 hy'
        exact (Hy.settle_rank_le hl.hand _ hs₁).trans_lt (hl.way ix.1 ix.2 up hμ ht h y hy)

end Merged

/-- **The reading `(a, s′)` gives at most the count of the reading `(a, x′, s′)`**, for the note's
term with `ζ ≥ 1` and sound data, at every situation.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `hl`: the rank laws of `Hy`
* `hs`: the data of `Hy` are sound
* `ζ`: the exponent (implicit)
* `hζ`: `ζ` is at least 1
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is positive
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `Vbar`: the continuation counts (implicit)
* `hV`: the values of `Vbar` are at least 1
* `h`: the human
* `s`: the situation

The result is `Hy.mergedCount … h s ≤ Hy.count … h s`. -/
theorem mergedCount_le_count {Hy : Hierarchy ℝ D H A Ar ι St} (hl : Hy.Lawful) (hs : Hy.Sound)
    {ζ : ℝ} (hζ : 1 ≤ ζ) {p₀ : ℝ} (hp : 0 < p₀) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d)
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) (h : H) (s : Sit ι St) :
    Hy.mergedCount (termReal ζ) p₀ disc Vbar h s ≤ Hy.count (termReal ζ) p₀ disc Vbar h s := by
  have ht0 : ∀ w q : ℝ, 0 ≤ w → 0 ≤ q → 0 ≤ termReal ζ w q := fun w q hw hq =>
    mul_nonneg (Real.rpow_nonneg hw _) (Real.rpow_nonneg hq _)
  have hc : ∀ s, 0 ≤ Hy.count (termReal ζ) p₀ disc Vbar h s := fun s =>
    zero_le_one.trans (one_le_count hl hs ht0 hp.le hd hV h s)
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    have hrd := mergedKern_rankDecreasing hl (termReal ζ) p₀ disc h
    have e : Hy.mergedCount (termReal ζ) p₀ disc Vbar h s = Hy.countConst (Vbar h) s +
        Meas.expect ((Hy.hand s).getD (Hy.mergedMove (termReal ζ) p₀ disc h s))
          (Hy.mergedCount (termReal ζ) p₀ disc Vbar h) := linSolve_eq hrd _ s
    have hlow : ∀ s' ∈ ((Hy.hand s).getD (Hy.mergedMove (termReal ζ) p₀ disc h s)).support,
        Hy.mergedCount (termReal ζ) p₀ disc Vbar h s' ≤ Hy.count (termReal ζ) p₀ disc Vbar h s' :=
      fun s' hs' => ih _ (hn ▸ hrd s s' hs') s' rfl
    cases hμ : Hy.hand s with
    | some μ =>
      rw [hμ, Option.getD_some] at e hlow
      rw [e, Hy.count_hand hl.hand hl.way (termReal ζ) p₀ disc Vbar h hμ,
        show Hy.countConst (Vbar h) s = 0 by simp [countConst, hμ], zero_add]
      exact Meas.expect_mono (hs.hand_prob hμ).1 hlow
    | none =>
      rw [hμ, Option.getD_none] at e
      cases s with
      | nil =>
        rw [e, Hy.count_edge (termReal ζ) p₀ disc Vbar h hμ rfl]
        simp [countConst, hμ, atEdge, mergedMove]
      | cons ix up =>
        cases ht : (Hy.model ix.1).terminal ix.2 with
        | true =>
          rw [e, Hy.count_edge (termReal ζ) p₀ disc Vbar h hμ ht]
          simp [countConst, hμ, atEdge, mergedMove, ht]
        | false =>
          have hR : ∀ y : Option A × St ix.1, Meas.IsProb
              (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) := fun y => settle_isProb hl.hand hs _
          have hr : ∀ (y : Option A × St ix.1) (z : Option A × Sit ι St), 0 ≤ exitShare
              (fun _ : Unit => Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) (fun _ => y.1) z () :=
            fun y z => by
              unfold exitShare
              split_ifs
              · exact (Meas.nonNeg_iff _).1 (hR y).1 z.2
              · exact le_rfl
          have hw : ∀ y : Option A × St ix.1, 0 < (Hy.model ix.1).wayW h y / p₀ := fun y =>
            div_pos (WayModel.wayW_pos (hs.model ix.1) h y) hp
          have hq : ∀ y : Option A × St ix.1, 0 ≤ (Hy.model ix.1).aimQ disc h ix.2 y := fun y =>
            Meas.expect_nonneg ((hs.model ix.1).aim_sub h ix.2 y).1 fun d _ => hd d
          have hmove : Hy.mergedMove (termReal ζ) p₀ disc h (ix :: up) =
              ∑ z ∈ Hy.mergedWays h ix up, termReal ζ
                (Hy.mergedSum h ix up (fun y => (Hy.model ix.1).wayW h y / p₀) z)
                (Hy.mergedSum h ix up ((Hy.model ix.1).aimQ disc h ix.2) z) •
                  Meas.pure z.2 := by simp [mergedMove, ht]
          rw [e, show Hy.countConst (Vbar h) (ix :: up) = 1 by simp [countConst, hμ, atEdge, ht],
            hmove, compound_expect_sum,
            Hy.count_handover hl.hand hl.way (termReal ζ) p₀ disc Vbar h hμ ht]
          refine add_le_add le_rfl ?_
          have h1 : ∀ z ∈ Hy.mergedWays h ix up, Meas.expect (termReal ζ
              (Hy.mergedSum h ix up (fun y => (Hy.model ix.1).wayW h y / p₀) z)
              (Hy.mergedSum h ix up ((Hy.model ix.1).aimQ disc h ix.2) z) •
                (Meas.pure z.2 : Meas ℝ (Sit ι St))) (Hy.mergedCount (termReal ζ) p₀ disc Vbar h) ≤
              ∑ y ∈ (Hy.model ix.1).ways h ix.2, (Hy.model ix.1).wayTerm (termReal ζ) p₀ disc h
                ix.2 y * (exitShare (fun _ : Unit => Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))
                  (fun _ => y.1) z () * Hy.count (termReal ζ) p₀ disc Vbar h z.2) := by
            intro z hz
            have hzr : Hy.rank z.2 < n := by
              classical
              obtain ⟨y, hy, hy'⟩ := Finset.mem_biUnion.1 hz
              obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.1 hy'
              exact hn ▸ (Hy.settle_rank_le hl.hand _ hs₁).trans_lt
                (hl.way ix.1 ix.2 up hμ ht h y hy)
            have hT := termReal_le_sum ((Hy.model ix.1).ways h ix.2) hζ
              (fun y => exitShare (fun _ : Unit => Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))
                (fun _ => y.1) z ()) (fun y => (Hy.model ix.1).wayW h y / p₀)
              ((Hy.model ix.1).aimQ disc h ix.2) (fun y _ => hr y z) (fun y _ => hw y)
              (fun y _ => hq y) (le_refl _)
              (Finset.sum_nonneg fun y _ => mul_nonneg (hr y z) (hq y)) (le_refl _)
            rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
            have hWQ : 0 ≤ termReal ζ
                (Hy.mergedSum h ix up (fun y => (Hy.model ix.1).wayW h y / p₀) z)
                (Hy.mergedSum h ix up ((Hy.model ix.1).aimQ disc h ix.2) z) :=
              ht0 _ _ (Finset.sum_nonneg fun y _ => mul_nonneg (hr y z) (hw y).le)
                (Finset.sum_nonneg fun y _ => mul_nonneg (hr y z) (hq y))
            refine (mul_le_mul_of_nonneg_left (ih _ hzr z.2 rfl) hWQ).trans
              ((mul_le_mul_of_nonneg_right hT (hc z.2)).trans (le_of_eq ?_))
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            unfold WayModel.wayTerm
            ring
          refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [← Finset.mul_sum]
          refine congrArg (_ * ·) (sum_exitShare (fun _ : Unit =>
            Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) (fun _ => y.1) (Hy.mergedWays h ix up)
            (e := ()) (fun s' hs' => ?_) (Hy.count (termReal ζ) p₀ disc Vbar h))
          classical
          exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_image.2 ⟨s', hs', rfl⟩⟩

end Hierarchy

end SafeAgents
