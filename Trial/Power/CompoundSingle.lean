import Trial.Power.CompoundLow
import Trial.Power.CompoundSound
import SafeAgents.Power.Axioms.CountWeighted

/-!
# Trial: A hierarchy of one single model gives the weighted count of the round model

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
* **The reading is sound** (`RoundModel.wayModel_sound`): with positive masses and a policy on the
  robot's menus its laws are laws, and each move takes the time 1 and lowers the rank
  (`RoundModel.wayModel_move`). So a hierarchy of one Round model has all that the theorems on
  hierarchies ask (`Hierarchy.single_lawful`, `single_sound`, `single_flowLaw`).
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

/-- a hierarchy of one model meets `HandLaw`: a hand-over shortens the chain by one state.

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
        have e : (single M ω).exitStep ix.1 ix.2 (jy :: up') =
            some (Finsupp.single ((⟨(), ix.2⟩ : Σ _ : Unit, X) :: up') 1) :=
          congrArg some Finsupp.mapDomain_single
        rw [e] at hμ
        rw [← Option.some.inj hμ] at hs'
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hs')]
        simp only [single, List.map_cons, List.sum_cons]
        omega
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
    (single M ω).WayLaw := fun _ x up _ ht h y hy => by
  have e := hM x ht h y hy
  simp only [single, List.map_cons, List.sum_cons]
  omega

/-- a hierarchy of one model has lawful ranks when the model meets its rank law.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `ω`: the number of humans of each player

The result is `(single M ω).Lawful`. -/
theorem single_lawful [Field K] {M : WayModel K D H A Ar X} (hM : M.RankLaw) (ω : H → K) :
    (single M ω).Lawful :=
  ⟨single_handLaw M ω, single_wayLaw hM ω, fun _ => hM⟩

/-- the moves under `π⁰_H` lower the rank of a hierarchy of one model when they lower the rank of
the model.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model (implicit)
* `hM`: every landing of a move at which nobody aims has a lower rank
* `ω`: the number of humans of each player

The result is `(single M ω).FlowLaw`. -/
theorem single_flowLaw [Field K] {M : WayModel K D H A Ar X}
    (hM : ∀ x, M.terminal x = false → ∀ m ∈ (M.moveLaw x).support, M.rank m.2 < M.rank x)
    (ω : H → K) : (single M ω).FlowLaw := fun _ x up _ ht m hm => by
  have e := hM x ht m hm
  simp only [single, List.map_cons, List.sum_cons]
  omega

/-- a hierarchy of one model has sound data when the model has, and every player stands for a
positive number of humans.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `M`: the model (implicit)
* `hM`: its data are sound
* `ω`: the number of humans of each player (implicit)
* `hω`: these numbers are positive

The result is `(single M ω).Sound`. -/
theorem single_sound [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : WayModel K D H A Ar X} (hM : M.Sound) {ω : H → K} (hω : ∀ h, 0 < ω h) :
    (single M ω).Sound where
  model _ := hM
  humans_pos := hω
  enter_prob _ _ _ h := by cases h
  exit_prob _ e _ := Meas.isProb_pure e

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
aims at the successor `c`, the move ends there with the aim probability `q_h(s, c)` (at a terminal
state, where no move begins, the law of the aim is 0); the behaviour that aims at nothing is the
joint law `M.joint`.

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
  aimLaw h s y := if M.terminal s then 0 else M.aimProb πr h s y.2 • Meas.pure 1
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

/-- the weights `q_h(s, c)` of the reading lie between 0 and 1, at every state that is not terminal
and for every other state `c`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `wayModel` (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human
* `s`: the state (implicit)
* `hs`: it is not terminal
* `c`: the other state

The result is `0 ≤ q_h(s, c) ≤ 1`. -/
theorem aimProb_mem {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (h : Fin n) {s : St} (hs : M.terminal s = false) (c : St) :
    0 ≤ M.aimProb πr h s c ∧ M.aimProb πr h s c ≤ 1 := by
  refine ⟨?_, aimProb_le_one hM hπ hs⟩
  unfold aimProb
  split_ifs with hg
  · exact (stepLaw_isProb hM hπ (hM.cond_joint h _ hg.choose_spec.1) hs).1.toFinsupp c
  · exact le_rfl

/-- every move of the reading of a Round model takes the time 1 and lowers the rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `wayModel` (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `s`: the state
* `hs`: it is not terminal
* `m`: a duration and a landing of the move
* `hm`: they have a positive probability

The result is `m.1 = 1` and `M.rank m.2 < M.rank s`. -/
theorem wayModel_move {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (s : St) (hs : M.terminal s = false) (m : ℝ × St)
    (hm : m ∈ ((M.wayModel πr).moveLaw s).support) : m.1 = 1 ∧ M.rank m.2 < M.rank s := by
  classical
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
  exact ⟨rfl, stepLaw_rank_lt hM hπ hM.joint_joint hs (FinDist.charges_of_mem_support hc)⟩

/-- **The reading of a Round model has sound data**, for a model with positive masses and a policy
on the robot's menus.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `wayModel` (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `hmass`: the masses of the states are positive

The result is `(M.wayModel πr).Sound`. -/
theorem wayModel_sound {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (hmass : ∀ s, 0 < M.mass s) : (M.wayModel πr).Sound where
  stateW_pos := hmass
  actW_pos _ _ := one_pos
  aim_sub h s y := by
    show Meas.IsSubProb (if M.terminal s then (0 : Meas ℝ ℝ)
      else M.aimProb πr h s y.2 • Meas.pure (1 : ℝ))
    split_ifs with hs
    · exact ⟨fun _ => le_rfl, by simp [Meas.mass]⟩
    · obtain ⟨h0, h1⟩ := aimProb_mem hM hπ h (Bool.eq_false_iff.2 hs) y.2
      refine ⟨fun d => mul_nonneg h0 ((Meas.isProb_pure (1 : ℝ)).1 d), ?_⟩
      rwa [Meas.mass_eq_expect, Meas.expect_smul, Meas.expect_pure, smul_eq_mul, mul_one]
  move_prob s hs := (stepLaw_isProb hM hπ hM.joint_joint hs).toFinsupp.map _
  menu_nonempty s hs := by
    classical
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hM.form.robotMenu_ok s hs).1
    exact ⟨a, List.mem_toFinset.2 ha⟩
  moveOf_prob s hs a ha := by
    classical
    exact (FinDist.IsProb.bind (hM.joint_joint s hs).1 fun q hq hq0 =>
      hM.form.trans_prob s hs a (List.mem_toFinset.1 ha) q.1
        ((hM.joint_joint s hs).2 q.1 ⟨q.2, hq, hq0⟩)).toFinsupp.map _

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
  have hterm : ∀ s c, M.terminal s = false →
      (M.wayModel πr).wayTerm (termReal ζ) p₀ disc h s (none, c) =
        (M.mass c / p₀) ^ (1 - ζ) * (a * M.aimProb πr h s c) ^ ζ := by
    intro s c hs
    have hq : (M.wayModel πr).aimQ disc h s (none, c) = a * M.aimProb πr h s c := by
      show Meas.expect (if M.terminal s then (0 : Meas ℝ ℝ)
        else M.aimProb πr h s c • Meas.pure (1 : ℝ)) disc = _
      rw [ite_eq_right (by rw [hs]; exact Bool.false_ne_true), Meas.expect_smul, Meas.expect_pure,
        hd, smul_eq_mul, mul_comm]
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
  · intro s hs
    show (n2WeightCount a ζ p₀).val M πr h s =
      1 + ∑ y ∈ (M.children s).image (fun c => ((none : Option Ah), c)),
        (M.wayModel πr).wayTerm (termReal ζ) p₀ disc h s y *
          (n2WeightCount a ζ p₀).val M πr h y.2
    rw [n2WeightCount_eq a ζ p₀ hM πr h s,
      Finset.sum_image (fun c _ c' _ hcc => (Prod.mk.inj hcc).2)]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun c _ => ?_)
    rw [hterm s c hs]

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
