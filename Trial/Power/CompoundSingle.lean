import Trial.Power.CompoundRec
import SafeAgents.Power.Axioms.CountWeighted

/-!
# Trial: a hierarchy of one model, and the weighted count N2-w

For the definitions of `Trial/Power/Compound.lean`; specification: `notes/hierarchy-metric.md`,
Section 2.

* The count of one model has `V̄` at the terminal states (`WayModel.count_terminal`) and
  `1 + ∑_y term_y V(landing of y)` elsewhere (`WayModel.count_move`), and it is the only function
  that does (`WayModel.count_unique`).
* A hierarchy of one model has the count of that model (`Hierarchy.single_count`): its
  situations of one state are settled, and nothing is handed over.
* **The reading of a Round model** (`RoundModel.wayModel`, for review): the waypoints of a human
  are the successors of the state, with no action recorded; the weight of a state is its mass;
  every round has the duration 1; `π⁰_H` is the joint law of the model.
* **A hierarchy of one model gives N2-w** (`RoundModel.single_count_eq_n2Weight`): for a Round
  model with the laws of the form, the count of the hierarchy of its reading, with the term
  `termReal ζ`, a discount with `disc 1 = a` and the continuation count 1, is
  `n2WeightCount a ζ p₀` (`SafeAgents/Power/Axioms/CountWeighted.lean`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WayModel

variable {K D H A Ar X : Type}

/-- under the rank law the kernel of the count of one model lowers the rank.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `term`, `p₀`, `disc`: as in `wayTerm`
* `h`: the human

The result is `RankDecreasing M.rank (M.countKern term p₀ disc h)`. -/
theorem countKern_rankDecreasing [Field K] {M : WayModel K D H A Ar X} (hM : M.RankLaw)
    (term : K → K → K) (p₀ : K) (disc : D → K) (h : H) :
    RankDecreasing M.rank (M.countKern term p₀ disc h) := by
  intro x x' hx'
  simp only [countKern] at hx'
  split_ifs at hx' with ht
  · exact absurd hx' (by simp)
  · obtain ⟨y, hy, hys⟩ := Finsupp.mem_support_finsetSum x' hx'
    have h1 : x' ∈ ({y.2} : Finset X) :=
      Finsupp.support_single_subset (Finsupp.support_smul hys)
    rw [Finset.mem_singleton] at h1
    subst h1
    exact hM x (by simpa using ht) h y hy

/-- **Uniqueness of the count of one model**, in the form of the note: a function with the
continuation count at the terminal states and `1 + ∑_y term_y v(landing of y)` at the others is
the count.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `term`, `p₀`, `disc`: as in `wayTerm`
* `Vbar`: the continuation counts at the terminal states
* `h`: the human
* `v`: the candidate
* `ht`: `v` is the continuation count at the terminal states
* `hs`: `v` meets the equation of the count at the other states

The result is `v = M.count term p₀ disc Vbar h`. -/
theorem count_unique [Field K] {M : WayModel K D H A Ar X} (hM : M.RankLaw) (term : K → K → K)
    (p₀ : K) (disc : D → K) (Vbar : H → X → K) (h : H) (v : X → K)
    (ht : ∀ x, M.terminal x = true → v x = Vbar h x)
    (hs : ∀ x, M.terminal x = false →
      v x = 1 + ∑ y ∈ M.ways h x, M.wayTerm term p₀ disc h x y * v y.2) :
    v = M.count term p₀ disc Vbar h := by
  refine linSolve_unique (countKern_rankDecreasing hM term p₀ disc h) _ v fun x => ?_
  by_cases hx : M.terminal x = true
  · rw [ht x hx]; simp [countConst, countKern, hx]
  · have hx' : M.terminal x = false := by simpa using hx
    have hc : M.countConst (Vbar h) x = 1 := by simp [countConst, hx']
    have hk : M.countKern term p₀ disc h x =
        ∑ y ∈ M.ways h x, M.wayTerm term p₀ disc h x y • Meas.pure y.2 := by
      simp [countKern, hx']
    rw [hs x hx', hc, hk, compound_expect_sum]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
    rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

/-- the count of one model at a terminal state is the continuation count.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model
* `term`, `p₀`, `disc`, `Vbar`: as in `WayModel.count`
* `h`: the human
* `x`: the state (implicit)
* `hx`: `x` is terminal

The result is `M.count term p₀ disc Vbar h x = Vbar h x`. No rank law is needed. -/
theorem count_terminal [Field K] (M : WayModel K D H A Ar X) (term : K → K → K) (p₀ : K)
    (disc : D → K) (Vbar : H → X → K) (h : H) {x : X} (hx : M.terminal x = true) :
    M.count term p₀ disc Vbar h x = Vbar h x := by
  have hk : M.countKern term p₀ disc h x = 0 := by simp [countKern, hx]
  have e : M.count term p₀ disc Vbar h x = M.countConst (Vbar h) x :=
    linSolve_of_zero (M.countConst (Vbar h)) x hk
  rw [e]
  simp [countConst, hx]

/-- **The equation of the count of one model**, at a state that is not terminal.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model (implicit)
* `hM`: the rank law
* `term`, `p₀`, `disc`, `Vbar`: as in `WayModel.count`
* `h`: the human
* `x`: the state (implicit)
* `hx`: `x` is not terminal

The result is `V(x) = 1 + ∑ y ∈ M.ways h x, term_y * V(y.2)` for `V = M.count …`. -/
theorem count_move [Field K] {M : WayModel K D H A Ar X} (hM : M.RankLaw) (term : K → K → K)
    (p₀ : K) (disc : D → K) (Vbar : H → X → K) (h : H) {x : X} (hx : M.terminal x = false) :
    M.count term p₀ disc Vbar h x = 1 + ∑ y ∈ M.ways h x,
      M.wayTerm term p₀ disc h x y * M.count term p₀ disc Vbar h y.2 := by
  have e : M.count term p₀ disc Vbar h x = M.countConst (Vbar h) x +
      Meas.expect (M.countKern term p₀ disc h x) (M.count term p₀ disc Vbar h) :=
    linSolve_eq (countKern_rankDecreasing hM term p₀ disc h) _ x
  have hc : M.countConst (Vbar h) x = 1 := by simp [countConst, hx]
  have hk : M.countKern term p₀ disc h x = ∑ y ∈ M.ways h x,
      M.wayTerm term p₀ disc h x y • Meas.pure y.2 := by simp [countKern, hx]
  rw [e, hc, hk, compound_expect_sum]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
  rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

end WayModel

namespace Hierarchy

variable {K D H A Ar X : Type}

/-- in a hierarchy of one model every situation of one state is settled.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `ω`: the number of humans of each player
* `ix`: the state, with its node

The result is `(single M ω).hand [ix] = none`. -/
theorem single_hand_one [Semiring K] (M : WayModel K D H A Ar X) (ω : H → K)
    (ix : Σ _ : Unit, X) : (single M ω).hand [ix] = none := by
  rw [hand_cons]
  split_ifs <;> rfl

/-- a hierarchy of one model meets `HandLaw`: no hand-over charges a situation.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `ω`: the number of humans of each player

The result is `(single M ω).HandLaw`. -/
theorem single_handLaw [Semiring K] (M : WayModel K D H A Ar X) (ω : H → K) :
    (single M ω).HandLaw := by
  intro s μ hμ s' hs'
  cases s with
  | nil => exact absurd hμ (by simp [hand])
  | cons ix up =>
    rw [hand_cons] at hμ
    split_ifs at hμ with ht
    · cases up with
      | nil => exact absurd hμ (by simp [exitStep])
      | cons jy up' =>
        have e : (single M ω).exitStep ix.1 ix.2 (jy :: up') = some 0 :=
          congrArg some Finsupp.mapDomain_zero
        rw [e] at hμ
        rw [← Option.some.inj hμ] at hs'
        exact absurd hs' (by simp)
    · have e : (single M ω).enterStep ix.1 ix.2 up = none := rfl
      rw [e] at hμ
      exact absurd hμ (by simp)

/-- a hierarchy of one model meets `WayLaw` when the model meets its rank law.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `ω`: the number of humans of each player

The result is `(single M ω).WayLaw`. -/
theorem single_wayLaw [Semiring K] {M : WayModel K D H A Ar X} (hM : M.RankLaw) (ω : H → K) :
    (single M ω).WayLaw := fun _ x _ _ ht h y hy => hM x ht h y hy

/-- **A hierarchy of one model has the count of that model**, at the situation of each state.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `ω`: the number of humans of each player
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `Vbar`: the continuation counts of the model
* `h`: the human
* `x`: the state

The result is `(single M ω).count term p₀ disc (singleBar Vbar) h [⟨(), x⟩] =
M.count term p₀ disc Vbar h x`. -/
theorem single_count [Field K] {M : WayModel K D H A Ar X} (hM : M.RankLaw) (ω : H → K)
    (term : K → K → K) (p₀ : K) (disc : D → K) (Vbar : H → X → K) (h : H) (x : X) :
    (single M ω).count term p₀ disc (singleBar Vbar) h [⟨(), x⟩] =
      M.count term p₀ disc Vbar h x :=
  congrFun (WayModel.count_unique hM term p₀ disc Vbar h
    (fun x => (single M ω).count term p₀ disc (singleBar Vbar) h [⟨(), x⟩])
    (fun x ht => (single M ω).count_edge term p₀ disc (singleBar Vbar) h
      (single_hand_one M ω ⟨(), x⟩) ht)
    (fun x ht => (single M ω).count_move (single_handLaw M ω) (single_wayLaw hM ω) term p₀ disc
      (singleBar Vbar) h (single_hand_one M ω ⟨(), x⟩) ht)) x

end Hierarchy

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ : Type}

open Classical in
/-- **The reading of a model of the Round domain by the candidate metric** (for review). The
waypoints of every human from a state are its successors, with no action recorded (`none`, so
the weight of a waypoint is the mass of the landing); every round has the duration 1; while `h`
aims at the successor `c`, the move ends there with the aim probability `q_h(s, c)`; the
behaviour that aims at nothing is the joint law `M.joint`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels (implicit)
* `M`: the model
* `πr`: the robot's policy

The result is a `WayModel` over ℝ with durations in ℝ. -/
noncomputable def wayModel (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) :
    WayModel ℝ ℝ (Fin n) Ah Ar St where
  terminal := M.terminal
  stateW := M.mass
  actW _ _ := 1
  ways _ s := (M.children s).image fun c => (none, c)
  aimLaw h s y := M.aimProb πr h s y.2 • Meas.pure 1
  moveLaw s := Meas.map (fun c => ((1 : ℝ), c)) (M.stepLaw πr M.joint s).toFinsupp
  robotMenu s := (M.robotMenu s).toFinset
  moveLawOf s ar :=
    Meas.map (fun c => ((1 : ℝ), c)) ((M.joint s).bind fun as => M.trans s ar as).toFinsupp
  rank := M.rank

open Classical in
/-- the reading of a Round model with the laws of the form meets the rank law.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `wayModel` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy

The result is `(M.wayModel πr).RankLaw`. -/
theorem wayModel_rankLaw {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) : (M.wayModel πr).RankLaw := by
  intro s _ h y hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
  exact rank_lt_of_isChild hM (mem_children.1 hc)

open Classical in
/-- **The count of the reading of a Round model is N2-w.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `wayModel` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `a`: the discount per round of N2-w
* `ζ`: the exponent
* `p₀`: the yardstick
* `disc`: the discount of a duration
* `hd`: the discount of the duration 1 is `a`
* `h`: the human
* `s`: the state

The result is `(M.wayModel πr).count (termReal ζ) p₀ disc (fun _ _ => 1) h s =
(n2WeightCount a ζ p₀).val M πr h s`. -/
theorem wayModel_count_eq_n2Weight {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (a ζ p₀ : ℝ) (disc : ℝ → ℝ) (hd : disc 1 = a) (h : Fin n)
    (s : St) :
    (M.wayModel πr).count (termReal ζ) p₀ disc (fun _ _ => 1) h s =
      (n2WeightCount a ζ p₀).val M πr h s := by
  have hterm : ∀ s c, (M.wayModel πr).wayTerm (termReal ζ) p₀ disc h s (none, c) =
      (M.mass c / p₀) ^ (1 - ζ) * (a * M.aimProb πr h s c) ^ ζ := by
    intro s c
    have hq : (M.wayModel πr).aimQ disc h s (none, c) = a * M.aimProb πr h s c := by
      show Meas.expect (M.aimProb πr h s c • Meas.pure (1 : ℝ)) disc = _
      rw [Meas.expect_smul, Meas.expect_pure, hd, smul_eq_mul, mul_comm]
    have hw : (M.wayModel πr).wayW h (none, c) = M.mass c := by
      show (1 : ℝ) * M.mass c = M.mass c
      rw [one_mul]
    show termReal ζ ((M.wayModel πr).wayW h (none, c) / p₀)
      ((M.wayModel πr).aimQ disc h s (none, c)) = _
    rw [hq, hw]; rfl
  refine (congrFun (WayModel.count_unique (wayModel_rankLaw hM πr) (termReal ζ) p₀ disc
    (fun _ _ => 1) h (fun s => (n2WeightCount a ζ p₀).val M πr h s) ?_ ?_) s).symm
  · intro s ht
    have hch : M.children s = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
      have h1 : M.terminal s = false := (mem_children.1 hc).1
      have h2 : M.terminal s = true := ht
      rw [h2] at h1
      exact absurd h1 (by simp)
    show (n2WeightCount a ζ p₀).val M πr h s = 1
    rw [n2WeightCount_eq a ζ p₀ hM πr h s, hch, Finset.sum_empty, add_zero]
  · intro s _
    show (n2WeightCount a ζ p₀).val M πr h s =
      1 + ∑ y ∈ (M.children s).image (fun c => ((none : Option Ah), c)),
        (M.wayModel πr).wayTerm (termReal ζ) p₀ disc h s y *
          (n2WeightCount a ζ p₀).val M πr h y.2
    rw [n2WeightCount_eq a ζ p₀ hM πr h s,
      Finset.sum_image (fun c _ c' _ hcc => (Prod.mk.inj hcc).2)]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun c _ => ?_)
    rw [hterm]

/-- **A hierarchy of one model gives the weighted count N2-w**: for a Round model with the laws
of the form, the count of the hierarchy of its reading, at the situation of the state `s`, with
the continuation count 1 at the terminal states.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `wayModel` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `ω`: the number of humans of each player
* `a`: the discount per round of N2-w
* `ζ`: the exponent
* `p₀`: the yardstick
* `disc`: the discount of a duration
* `hd`: the discount of the duration 1 is `a`
* `h`: the human
* `s`: the state

The result is the equality of that count with `(n2WeightCount a ζ p₀).val M πr h s`. -/
theorem single_count_eq_n2Weight {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (ω : Fin n → ℝ) (a ζ p₀ : ℝ) (disc : ℝ → ℝ) (hd : disc 1 = a)
    (h : Fin n) (s : St) :
    (Hierarchy.single (M.wayModel πr) ω).count (termReal ζ) p₀ disc
      (Hierarchy.singleBar fun _ _ => 1) h [⟨(), s⟩] = (n2WeightCount a ζ p₀).val M πr h s := by
  rw [Hierarchy.single_count (wayModel_rankLaw hM πr),
    wayModel_count_eq_n2Weight hM πr a ζ p₀ disc hd]

end RoundModel

end SafeAgents
