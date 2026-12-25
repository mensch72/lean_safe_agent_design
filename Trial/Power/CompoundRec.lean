import Trial.Power.Compound

/-!
# Trial: the count of the compound model is well defined

For the definitions of `Trial/Power/Compound.lean`; specification: `notes/hierarchy-metric.md`,
Section 3.

* Under the rank laws (`Hierarchy.HandLaw`, `Hierarchy.WayLaw`) the kernel of the count lowers
  the rank (`countKern_rankDecreasing`), so the count is the unique solution of its linear system
  (`count_eq`, `count_unique`).
* The equations at the three kinds of situations: a hand-over averages (`count_hand`), the edge
  has its continuation count (`count_edge`), a settled situation off the edge has
  `1 + ∑_y term_y V(landing of y)` (`count_move`).
* The law of the settled situation is well defined (`settle_none`, `settle_some`), the count at
  any situation is its expectation under that law (`count_settle`), and so the count meets the
  equation of the note, with the law `R` of the hand-over (`count_handover`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the expectation under a finite sum of laws is the sum of the expectations.

* `ι`: the index type (implicit)
* `α`: the outcomes (implicit)
* `K`: the scalars (implicit)
* `V`: the values (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `t`: the finite set of indices
* `μ`: the laws
* `f`: the integrand

The result is `Meas.expect (∑ i ∈ t, μ i) f = ∑ i ∈ t, Meas.expect (μ i) f`. -/
theorem compound_expect_sum {ι α K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    (t : Finset ι) (μ : ι → Meas K α) (f : α → V) :
    Meas.expect (∑ i ∈ t, μ i) f = ∑ i ∈ t, Meas.expect (μ i) f := by
  simp only [Meas.expect_eq_linearCombination, map_sum]

namespace Hierarchy

variable {K D H A Ar ι : Type} {St : ι → Type}

section Settle

variable [Semiring K] (Hy : Hierarchy K D H A Ar ι St)

/-- the hand-over at a chain with a first state, unfolded.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `ix`: the first state, of the finest model
* `up`: the chain above

The result is the equation of `Hy.hand (ix :: up)` with its two cases. -/
theorem hand_cons (ix : Σ i, St i) (up : Sit ι St) :
    Hy.hand (ix :: up) = if (Hy.model ix.1).terminal ix.2 then Hy.exitStep ix.1 ix.2 up
      else Hy.enterStep ix.1 ix.2 up := rfl

/-- the step of `settle` at a settled situation.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `s`: the situation (implicit)
* `hs`: `s` is settled
* `v`: the laws from the next situations

The result is `Hy.settleStep s v = Meas.pure s`. -/
theorem settleStep_none {s : Sit ι St} (hs : Hy.hand s = none)
    (v : Sit ι St → Meas K (Sit ι St)) : Hy.settleStep s v = Meas.pure s := by
  simp only [settleStep, hs]

/-- the step of `settle` at a situation with a hand-over.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `s`: the situation (implicit)
* `μ`: the law of the hand-over (implicit)
* `hs`: the hand-over at `s` has the law `μ`
* `v`: the laws from the next situations

The result is `Hy.settleStep s v = Meas.bind μ v`. -/
theorem settleStep_some {s : Sit ι St} {μ : Meas K (Sit ι St)} (hs : Hy.hand s = some μ)
    (v : Sit ι St → Meas K (Sit ι St)) : Hy.settleStep s v = Meas.bind μ v := by
  simp only [settleStep, hs]

/-- under `HandLaw` the step of `settle` reads the laws at lower ranks only.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `hh`: hand-overs lower the rank

The result is `RankLocal Hy.rank Hy.settleStep`. -/
theorem settleStep_local (hh : Hy.HandLaw) : RankLocal Hy.rank Hy.settleStep := by
  intro s v v' hv
  cases hμ : Hy.hand s with
  | none => rw [Hy.settleStep_none hμ, Hy.settleStep_none hμ]
  | some μ =>
    rw [Hy.settleStep_some hμ, Hy.settleStep_some hμ]
    show (μ.sum fun a w => w • v a) = μ.sum fun a w => w • v' a
    exact Finsupp.sum_congr fun s' hs' => by rw [hv s' (hh s μ hμ s' hs')]

/-- **A settled situation stays**: the law `R` at a settled situation is the point mass. No rank
law is needed.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `s`: the situation (implicit)
* `hs`: `s` is settled

The result is `Hy.settle s = Meas.pure s`. -/
theorem settle_none {s : Sit ι St} (hs : Hy.hand s = none) : Hy.settle s = Meas.pure s :=
  Hy.settleStep_none hs (rankRec Hy.settleStep Meas.pure (Hy.rank s))

/-- **The recursion of the law of the settled situation**: one hand-over, then `R` again.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `hh`: hand-overs lower the rank
* `s`: the situation (implicit)
* `μ`: the law of the hand-over (implicit)
* `hs`: the hand-over at `s` has the law `μ`

The result is `Hy.settle s = Meas.bind μ Hy.settle`. -/
theorem settle_some (hh : Hy.HandLaw) {s : Sit ι St} {μ : Meas K (Sit ι St)}
    (hs : Hy.hand s = some μ) : Hy.settle s = Meas.bind μ Hy.settle := by
  have e : Hy.settle s = Hy.settleStep s Hy.settle :=
    rankFix_eq (Hy.settleStep_local hh) Meas.pure s
  rw [e]
  exact Hy.settleStep_some hs _

end Settle

section Count

variable [Field K] (Hy : Hierarchy K D H A Ar ι St)

/-- the kernel of the moves at a chain with a first state, unfolded.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `h`: the human
* `ix`: the first state
* `up`: the chain above

The result is the equation of `Hy.moveKern term p₀ disc h (ix :: up)` with its two cases. -/
theorem moveKern_cons (term : K → K → K) (p₀ : K) (disc : D → K) (h : H) (ix : Σ i, St i)
    (up : Sit ι St) :
    Hy.moveKern term p₀ disc h (ix :: up) = if (Hy.model ix.1).terminal ix.2 then 0
      else ∑ y ∈ (Hy.model ix.1).ways h ix.2,
        (Hy.model ix.1).wayTerm term p₀ disc h ix.2 y •
          Meas.pure ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := rfl

/-- under `WayLaw` the moves of the compound model lower the rank.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hw`: moves lower the rank
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `h`: the human
* `s`: the situation
* `hs`: `s` is settled
* `s'`: a situation charged by the kernel of the moves at `s`
* `hs'`: `s'` is charged

The result is `Hy.rank s' < Hy.rank s`. -/
theorem moveKern_rank_lt (hw : Hy.WayLaw) (term : K → K → K) (p₀ : K) (disc : D → K) (h : H)
    (s : Sit ι St) (hs : Hy.hand s = none) (s' : Sit ι St)
    (hs' : s' ∈ (Hy.moveKern term p₀ disc h s).support) :
    Hy.rank s' < Hy.rank s := by
  cases s with
  | nil => exact absurd hs' (by simp [moveKern])
  | cons ix up =>
    rw [moveKern_cons] at hs'
    split_ifs at hs' with ht
    · exact absurd hs' (by simp)
    · obtain ⟨y, hy, hys⟩ := Finsupp.mem_support_finsetSum s' hs'
      have h1 : s' ∈ ({(⟨ix.1, y.2⟩ : Σ i, St i) :: up} : Finset (Sit ι St)) :=
        Finsupp.support_single_subset (Finsupp.support_smul hys)
      rw [Finset.mem_singleton] at h1
      subst h1
      exact hw ix.1 ix.2 up hs (by simpa using ht) h y hy

/-- **The count is well defined**: under the rank laws the kernel of the count lowers the rank.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`: hand-overs lower the rank
* `hw`: moves lower the rank
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `h`: the human

The result is `RankDecreasing Hy.rank (Hy.countKern term p₀ disc h)`. -/
theorem countKern_rankDecreasing (hh : Hy.HandLaw) (hw : Hy.WayLaw) (term : K → K → K) (p₀ : K)
    (disc : D → K) (h : H) : RankDecreasing Hy.rank (Hy.countKern term p₀ disc h) := by
  intro s s' hs'
  unfold countKern at hs'
  cases hμ : Hy.hand s with
  | none =>
    rw [hμ] at hs'
    exact Hy.moveKern_rank_lt hw term p₀ disc h s hμ s' hs'
  | some μ =>
    rw [hμ] at hs'
    exact hh s μ hμ s' hs'

/-- **The linear system of the count**: `V = c + k V` with `countConst` and `countKern`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hw`: the rank laws
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `Vbar`: the continuation counts at the edge
* `h`: the human
* `s`: the situation

The result is the equation of the count at `s`. -/
theorem count_eq (hh : Hy.HandLaw) (hw : Hy.WayLaw) (term : K → K → K) (p₀ : K) (disc : D → K)
    (Vbar : H → Sit ι St → K) (h : H) (s : Sit ι St) :
    Hy.count term p₀ disc Vbar h s = Hy.countConst (Vbar h) s +
      Meas.expect (Hy.countKern term p₀ disc h s) (Hy.count term p₀ disc Vbar h) :=
  linSolve_eq (Hy.countKern_rankDecreasing hh hw term p₀ disc h) _ s

/-- **Uniqueness of the count**: every solution of the linear system is the count.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hw`: the rank laws
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `Vbar`: the continuation counts at the edge
* `h`: the human
* `v`: a candidate solution
* `hv`: `v` solves the system at every situation

The result is `v = Hy.count term p₀ disc Vbar h`. -/
theorem count_unique (hh : Hy.HandLaw) (hw : Hy.WayLaw) (term : K → K → K) (p₀ : K)
    (disc : D → K) (Vbar : H → Sit ι St → K) (h : H) (v : Sit ι St → K)
    (hv : ∀ s, v s = Hy.countConst (Vbar h) s + Meas.expect (Hy.countKern term p₀ disc h s) v) :
    v = Hy.count term p₀ disc Vbar h :=
  linSolve_unique (Hy.countKern_rankDecreasing hh hw term p₀ disc h) _ v hv

/-- **A hand-over averages the count**: at a situation that is not settled the count is its
expectation under the hand-over, with no term added and no factor.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hw`: the rank laws
* `term`, `p₀`, `disc`, `Vbar`, `h`: as in `count_eq`
* `s`: the situation (implicit)
* `μ`: the law of the hand-over (implicit)
* `hμ`: the hand-over at `s` has the law `μ`

The result is `Hy.count … s = Meas.expect μ (Hy.count …)`. -/
theorem count_hand (hh : Hy.HandLaw) (hw : Hy.WayLaw) (term : K → K → K) (p₀ : K)
    (disc : D → K) (Vbar : H → Sit ι St → K) (h : H) {s : Sit ι St} {μ : Meas K (Sit ι St)}
    (hμ : Hy.hand s = some μ) :
    Hy.count term p₀ disc Vbar h s = Meas.expect μ (Hy.count term p₀ disc Vbar h) := by
  have e := Hy.count_eq hh hw term p₀ disc Vbar h s
  have hc : Hy.countConst (Vbar h) s = 0 := by simp [countConst, hμ]
  have hk : Hy.countKern term p₀ disc h s = μ := by simp [countKern, hμ]
  rw [e, hc, hk, zero_add]

/-- **The count at the edge** is the continuation count.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`, `Vbar`, `h`: as in `count_eq`
* `s`: the situation (implicit)
* `hs`: `s` is settled
* `he`: `s` is at the edge

The result is `Hy.count … s = Vbar h s`. No rank law is needed. -/
theorem count_edge (term : K → K → K) (p₀ : K) (disc : D → K) (Vbar : H → Sit ι St → K) (h : H)
    {s : Sit ι St} (hs : Hy.hand s = none) (he : Hy.atEdge s = true) :
    Hy.count term p₀ disc Vbar h s = Vbar h s := by
  have hk : Hy.countKern term p₀ disc h s = 0 := by
    cases s with
    | nil => simp [countKern, hs, moveKern]
    | cons ix up =>
      have ht : (Hy.model ix.1).terminal ix.2 = true := he
      simp [countKern, hs, moveKern_cons, ht]
  have e : Hy.count term p₀ disc Vbar h s = Hy.countConst (Vbar h) s :=
    linSolve_of_zero (Hy.countConst (Vbar h)) s hk
  rw [e]
  simp [countConst, hs, he]

/-- **The count at a settled situation off the edge**: 1 for the empty goal, and for each
waypoint of the finest model its term times the count at the landing (settled or not).

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hw`: the rank laws
* `term`, `p₀`, `disc`, `Vbar`, `h`: as in `count_eq`
* `ix`: the state of the finest model (implicit)
* `up`: the chain above (implicit)
* `hs`: the situation `ix :: up` is settled
* `ht`: the state of the finest model is not terminal

The result is the equation of the count at `ix :: up`. -/
theorem count_move (hh : Hy.HandLaw) (hw : Hy.WayLaw) (term : K → K → K) (p₀ : K)
    (disc : D → K) (Vbar : H → Sit ι St → K) (h : H) {ix : Σ i, St i} {up : Sit ι St}
    (hs : Hy.hand (ix :: up) = none) (ht : (Hy.model ix.1).terminal ix.2 = false) :
    Hy.count term p₀ disc Vbar h (ix :: up) = 1 + ∑ y ∈ (Hy.model ix.1).ways h ix.2,
      (Hy.model ix.1).wayTerm term p₀ disc h ix.2 y *
        Hy.count term p₀ disc Vbar h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
  have e := Hy.count_eq hh hw term p₀ disc Vbar h (ix :: up)
  have hc : Hy.countConst (Vbar h) (ix :: up) = 1 := by simp [countConst, hs, atEdge, ht]
  have hk : Hy.countKern term p₀ disc h (ix :: up) = ∑ y ∈ (Hy.model ix.1).ways h ix.2,
      (Hy.model ix.1).wayTerm term p₀ disc h ix.2 y •
        Meas.pure ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
    simp [countKern, hs, moveKern_cons, ht]
  rw [e, hc, hk, compound_expect_sum]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
  rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

/-- **The count is its expectation under the law of the settled situation**, at every
situation: hand-overs neither add a goal nor change a term.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hw`: the rank laws
* `term`, `p₀`, `disc`, `Vbar`, `h`: as in `count_eq`
* `s`: the situation

The result is `Hy.count … s = Meas.expect (Hy.settle s) (Hy.count …)`. -/
theorem count_settle (hh : Hy.HandLaw) (hw : Hy.WayLaw) (term : K → K → K) (p₀ : K)
    (disc : D → K) (Vbar : H → Sit ι St → K) (h : H) (s : Sit ι St) :
    Hy.count term p₀ disc Vbar h s =
      Meas.expect (Hy.settle s) (Hy.count term p₀ disc Vbar h) := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | none => rw [Hy.settle_none hμ, Meas.expect_pure]
    | some μ =>
      rw [Hy.settle_some hh hμ, Meas.expect_bind,
        Hy.count_hand hh hw term p₀ disc Vbar h hμ]
      exact Meas.expect_congr fun s' hs' => ih (Hy.rank s') (hn ▸ hh s μ hμ s' hs') s' rfl

/-- **The equation of the note**: at a settled situation `s = ⟨i, x⟩ :: up` off the edge,
`V_h(s) = 1 + ∑_y term(Ψ_h(y)/p₀, q_h(y | x)) ∑_s′ R(s′ | s, x′) V_h(s′)` over the waypoints
`y = (a, x′)` of the finest model, with `R(· | s, x′) = Hy.settle (⟨i, x′⟩ :: up)`. For a term that
a split in proportion leaves alone (`TermSplits`) this is the equation of one model with the
waypoints `(a, x′, s′)`; for another term it is not the metric of the note.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hw`: the rank laws
* `term`, `p₀`, `disc`, `Vbar`, `h`: as in `count_eq`
* `ix`: the state of the finest model (implicit)
* `up`: the chain above (implicit)
* `hs`: the situation `ix :: up` is settled
* `ht`: the state of the finest model is not terminal

The result is that equation. -/
theorem count_handover (hh : Hy.HandLaw) (hw : Hy.WayLaw) (term : K → K → K) (p₀ : K)
    (disc : D → K) (Vbar : H → Sit ι St → K) (h : H) {ix : Σ i, St i} {up : Sit ι St}
    (hs : Hy.hand (ix :: up) = none) (ht : (Hy.model ix.1).terminal ix.2 = false) :
    Hy.count term p₀ disc Vbar h (ix :: up) = 1 + ∑ y ∈ (Hy.model ix.1).ways h ix.2,
      (Hy.model ix.1).wayTerm term p₀ disc h ix.2 y *
        Meas.expect (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))
          (Hy.count term p₀ disc Vbar h) := by
  rw [Hy.count_move hh hw term p₀ disc Vbar h hs ht]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
  rw [← Hy.count_settle hh hw term p₀ disc Vbar h]

end Count

end Hierarchy

end SafeAgents
