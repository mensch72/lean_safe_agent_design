import Trial.Rules.EndlessChain

/-!
# Uniqueness under a constant long-term baseline

If the power during every move is zero and every edge value is `1 / ωr`, the constant
function with that value solves the long-term recursion for every policy.  The linear
uniqueness theorem `LowsOn.unique` then identifies the values of every steady policy.
No comparison of action durations and no acyclicity assumption are needed.
-/

namespace SafeAgents.OpenHier.ConstantBaseline

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- At zero power, the constant value `1 / ωr` is unchanged by every move. -/
theorem lowAfter_const [Fintype H] (hS : N.Sound) {V : H → Sit ι St → ℝ}
    {ix : Σ i, St i} {up : Sit ι St} {a : Ar} (hm : N.Moves (ix :: up))
    (ha : a ∈ N.base.menuAt (ix :: up)) (hP : N.powerOf V (ix :: up) = 0) :
    N.lowAfter V (fun _ => 1 / N.par.ωr) ix up a = 1 / N.par.ωr := by
  unfold lowAfter
  rw [hP]
  simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul]
  have hpoint : ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
      stayExp N.par.ωr m.1 + expFactor N.par.ωr m.1 * (1 / N.par.ωr) =
        1 / N.par.ωr := by
    intro m _
    unfold stayExp
    ring
  rw [Meas.expect_congr hpoint, expect_const, (hS.move ix.1 ix.2 hm.2 a ha).2, one_mul]

/-- The constant baseline solves `LowsOn` for every policy when all powers are zero and
all edge values agree with it. -/
theorem lowsOn_const [Fintype H] (hS : N.Sound) {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} (hp : N.LawsIn F p)
    (hP : ∀ s ∈ F, N.powerOf V s = 0)
    (hEdge : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
      N.edgeVL s = 1 / N.par.ωr) :
    N.LowsOn F p V (fun _ => 1 / N.par.ωr) where
  pos _ _ := div_pos zero_lt_one hS.rate
  hand s _ μ hμ := by
    rw [expect_const, (hS.handed s μ hμ).2, one_mul]
  edge s hs hn he := (hEdge s hs hn he).symm
  move ix up hs hm := by
    have hsum : ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a = 1 := by
      have e := (hp (ix :: up) hs hm).2.2
      rwa [Finset.sum_map_toList] at e
    have hlow : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
        N.lowAfter V (fun _ => 1 / N.par.ωr) ix up a = 1 / N.par.ωr := by
      intro a ha
      exact lowAfter_const hS hm ha (hP _ hs)
    rw [Finset.sum_congr rfl fun a ha => congrArg (fun z => p (ix :: up) a * z) (hlow a ha)]
    rw [← Finset.sum_mul, hsum, one_mul]

/-- Every solution of the long-term recursion is the constant baseline. -/
theorem lowsOn_eq_const [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F) {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ} (hp : N.LawsIn F p)
    (hP : ∀ s ∈ F, N.powerOf V s = 0)
    (hEdge : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
      N.edgeVL s = 1 / N.par.ωr) (h : N.LowsOn F p V W) :
    ∀ s ∈ F, W s = 1 / N.par.ωr := by
  have hconst : N.LowsOn F p V (fun _ => 1 / N.par.ωr) :=
    lowsOn_const hS hp hP hEdge
  have e := LowsOn.unique hH hS hF hT hp hconst h
  exact fun s hs => (e s hs).symm

/-- Two steady solutions with zero power and a common constant edge baseline have the
same long-term values, even when their policies and goal counts differ. -/
theorem steady_values_unique [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {W W' : Sit ι St → ℝ}
    (hP : ∀ s ∈ F, N.powerOf V s = 0) (hP' : ∀ s ∈ F, N.powerOf V' s = 0)
    (hEdge : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
      N.edgeVL s = 1 / N.par.ωr)
    (h : N.Steady F p V W) (h' : N.Steady F p' V' W') :
    ∀ s ∈ F, W s = W' s := by
  have hW := lowsOn_eq_const hH hS hF hT (h.laws hm) hP hEdge h.lows
  have hW' := lowsOn_eq_const hH hS hF hT (h'.laws hm) hP' hEdge h'.lows
  exact fun s hs => (hW s hs).trans (hW' s hs).symm

/-- Two steady solutions with zero power and a common constant edge baseline give the
same policy.  In particular, this applies to feedback cycles and does not assume
`SameTime`, `NoHand`, or `β ≤ η`. -/
theorem steady_policy_unique [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {W W' : Sit ι St → ℝ}
    (hP : ∀ s ∈ F, N.powerOf V s = 0) (hP' : ∀ s ∈ F, N.powerOf V' s = 0)
    (hEdge : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
      N.edgeVL s = 1 / N.par.ωr)
    (h : N.Steady F p V W) (h' : N.Steady F p' V' W') :
    ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a := by
  have hW := steady_values_unique hH hS hF hT hm hP hP' hEdge h h'
  intro s hs hs' a
  rw [h.rule s hs hs' a, h'.rule s hs hs' a]
  exact ruleOf_congr hF hW hs hs' a

/-- Exactly one consistent policy under `TimeRuns` when every count solution has zero
power and the edge has the constant baseline `1 / ωr`. -/
theorem steady_exactly_one [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hV : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U)
    (hPower : ∀ q U, N.CountsOn F q U → ∀ s ∈ F, N.powerOf U s = 0)
    (hEdge : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
      N.edgeVL s = 1 / N.par.ωr) :
    ∃ p V W, N.LawsIn F p ∧ N.Steady F p V W ∧
      ∀ p' V' W', N.Steady F p' V' W' → ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, W, hp, h⟩ := steady_exists hH hS hF hT hm hV
  refine ⟨p, V, W, hp, h, fun p' V' W' h' => ?_⟩
  exact steady_policy_unique hH hS hF hT hm (hPower p' V' h'.counts)
    (hPower p V h.counts) hEdge h' h

end SafeAgents.OpenHier.ConstantBaseline

/-! ### A two-room feedback cycle

The upper room can stay or move down.  The lower room can stay or move back up.
The edge state is retained only to give the hierarchy its usual terminal state; it is
not a landing of either recurrent room. -/

namespace SafeAgents.OpenHier.FeedbackCycle

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessChain

/-- The landing map with feedback from the lower room to the upper room. -/
def landing : Place → Bool → Place
  | Place.upper, true => Place.upper
  | Place.upper, false => Place.lower
  | Place.lower, true => Place.lower
  | Place.lower, false => Place.upper
  | Place.edge, _ => Place.edge

/-- The chain model with only its action-dependent landing map changed. -/
noncomputable def cycleModel (d : Place → Bool → ℝ) :
    WayModel ℝ ℝ Unit Unit Bool Place where
  terminal x := match x with
    | Place.edge => true
    | _ => false
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf x a := Meas.pure (d x a, landing x a)
  rank x := match x with
    | Place.edge => 0
    | _ => 1

/-- The one-model hierarchy for the feedback cycle. -/
noncomputable def cycleHier (d : Place → Bool → ℝ) :
    Hierarchy ℝ ℝ Unit Unit Bool Unit Room where
  model _ := cycleModel d
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- Metric and rule data, with unit goal count and value `v` at the edge. -/
noncomputable def cycleData (m : MetricPar) (d : Place → Bool → ℝ) (v : ℝ) :
    OpenHier Unit Unit Bool Unit Room where
  base := cycleHier d
  aimOf _ _ _ _ _ := 0
  par := m
  edgeV _ _ := 1
  edgeVL _ := v

/-- The three situations, including the unused terminal state. -/
abbrev places : Finset (Sit Unit Room) := EndlessChain.places

theorem up_mem : upHome ∈ places := EndlessChain.upHome_mem

theorem down_mem : downHome ∈ places := EndlessChain.downHome_mem

theorem away_mem : away ∈ places := EndlessChain.away_mem

/-- A situation in `places` is one of the three named situations. -/
theorem eq_or {s : Sit Unit Room} (hs : s ∈ places) :
    s = upHome ∨ s = downHome ∨ s = away := EndlessChain.eq_or hs

variable {m : MetricPar} {d : Place → Bool → ℝ} {v : ℝ}

/-- No hand-over is due in a singleton situation. -/
theorem hand_none (x : Place) : (cycleHier d).hand [(⟨(), x⟩ : Σ i, Room i)] = none := by
  cases x <;> simp [hand, enterStep, exitStep, cycleHier, cycleModel]

/-- In a longer chain the edge is handed over to the model above. -/
theorem hand_end (j : Σ i, Room i) (up : Sit Unit Room) :
    (cycleHier d).hand ((⟨(), Place.edge⟩ : Σ i, Room i) :: j :: up) =
      some (Meas.pure ((⟨(), Place.edge⟩ : Σ i, Room i) :: up)) := by
  simp [hand, exitStep, cycleHier, cycleModel, Meas.map, Meas.pure]

/-- A hand-over is due only at the edge in a longer chain. -/
theorem of_hand {s : Sit Unit Room} {μ : Meas ℝ (Sit Unit Room)}
    (h : (cycleHier d).hand s = some μ) :
    ∃ j up, s = (⟨(), Place.edge⟩ : Σ i, Room i) :: j :: up ∧
      μ = Meas.pure ((⟨(), Place.edge⟩ : Σ i, Room i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] => exact absurd ((hand_none x).symm.trans h) (by simp)
  | ⟨_, Place.upper⟩ :: j :: up =>
      exact absurd h (by simp [hand, enterStep, cycleHier, cycleModel])
  | ⟨_, Place.lower⟩ :: j :: up =>
      exact absurd h (by simp [hand, enterStep, cycleHier, cycleModel])
  | ⟨_, Place.edge⟩ :: j :: up =>
      exact ⟨j, up, rfl, (Option.some.inj ((hand_end j up).symm.trans h)).symm⟩

/-- Hand-overs lower the rank. -/
theorem handLaw : (cycleHier d).HandLaw := by
  intro s μ hμ s' hs'
  obtain ⟨j, up, rfl, rfl⟩ := of_hand hμ
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
  exact Nat.lt_succ_self _

/-- The robot chooses upstream. -/
theorem moves_up : (cycleData m d v).Moves upHome :=
  ⟨hand_none Place.upper, by simp [cycleData, upHome, atEdge, cycleHier, cycleModel]⟩

/-- The robot chooses downstream. -/
theorem moves_down : (cycleData m d v).Moves downHome :=
  ⟨hand_none Place.lower, by simp [cycleData, downHome, atEdge, cycleHier, cycleModel]⟩

/-- The outside situation is the edge. -/
theorem edge_away : (cycleData m d v).base.atEdge away = true := by
  simp [cycleData, away, atEdge, cycleHier, cycleModel]

/-- No hand-over is due in any of the three situations. -/
theorem no_hand {s : Sit Unit Room} (hs : s ∈ places) :
    (cycleData m d v).base.hand s = none := by
  rcases eq_or hs with rfl | rfl | rfl
  · exact hand_none Place.upper
  · exact hand_none Place.lower
  · exact hand_none Place.edge

/-- Only the two room situations are move situations in `places`. -/
theorem eq_moves {s : Sit Unit Room} (hs : s ∈ places) (hm : (cycleData m d v).Moves s) :
    s = upHome ∨ s = downHome := by
  rcases eq_or hs with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (edge_away.symm.trans hm.2) (by simp)

/-- Only the outside situation is at the edge in `places`. -/
theorem eq_away {s : Sit Unit Room} (hs : s ∈ places)
    (he : (cycleData m d v).base.atEdge s = true) : s = away := by
  rcases eq_or hs with rfl | rfl | rfl
  · exact absurd (moves_up.2.symm.trans he) (by simp)
  · exact absurd (moves_down.2.symm.trans he) (by simp)
  · rfl

/-- The signs of the data. -/
theorem sound (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hr : 0 < m.ωr)
    (hd : ∀ x a, 0 ≤ d x a) (hv : 0 < v) : (cycleData m d v).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := hp
  zeta := hz
  humans _ := zero_lt_one
  aim _ _ _ _ _ := le_rfl
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ x _ a _ m' hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact hd x a
  handed s μ hμ := by
    obtain ⟨j, up, rfl, rfl⟩ := of_hand hμ
    exact Meas.isProb_pure _
  rate := hr
  one_le_edge _ _ := le_rfl
  edge_pos _ := hv

/-- The play stays in the three situations; in particular, leaving lower returns upper. -/
theorem staysIn : (cycleData m d v).StaysIn places where
  hand s hs μ hμ := absurd ((no_hand hs).symm.trans hμ) (by simp)
  move ix up hs hm a _ m' hm' := by
    rcases eq_moves hs hm with h | h
    · cases h
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
      cases a
      · exact EndlessChain.downHome_mem
      · exact EndlessChain.upHome_mem
    · cases h
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
      cases a
      · exact EndlessChain.upHome_mem
      · exact EndlessChain.downHome_mem
  way ix up hs hm _ y' hy' := absurd hy' (Finset.notMem_empty _)

/-- Every move takes positive time. -/
theorem timeRuns (hd : ∀ x a, 0 < d x a) : (cycleData m d v).TimeRuns places := by
  intro ix up hs hm a _
  rcases eq_moves hs hm with h | h
  · cases h
    exact Or.inl ⟨(d Place.upper a, landing Place.upper a), by
      simp [cycleData, cycleHier, cycleModel, Meas.pure], hd Place.upper a⟩
  · cases h
    exact Or.inl ⟨(d Place.lower a, landing Place.lower a), by
      simp [cycleData, cycleHier, cycleModel, Meas.pure], hd Place.lower a⟩

/-- The robot has an action wherever it chooses. -/
theorem menu {s : Sit Unit Room} (hs : s ∈ places) (hm : (cycleData m d v).Moves s) :
    ((cycleData m d v).base.menuAt s).Nonempty := by
  rcases eq_moves hs hm with h | h <;> cases h <;> exact Finset.univ_nonempty

/-- With no waypoints, the robot has no hand in what a human can reach. -/
theorem noHand_empty : (cycleData m d v).NoHand places := by
  intro ix up hs hm g z hz
  exact absurd hz (Finset.notMem_empty _)

/-- Unit counts solve the count recursion for every policy. -/
theorem countsOn_exists (p : Sit Unit Room → Bool → ℝ)
    (_hp : (cycleData m d v).LawsIn places p) :
    ∃ V, (cycleData m d v).CountsOn places p V := by
  refine ⟨fun _ _ => 1, fun _ _ _ => le_rfl, ?_, ?_, ?_⟩
  · intro _ s hs μ hμ
    exact absurd ((no_hand hs).symm.trans hμ) (by simp)
  · intro _ s hs _ he
    obtain rfl := eq_away hs he
    rfl
  · intro _ ix up hs hm
    simp [cycleData, cycleHier, cycleModel]

/-- Every solution of the count recursion is one on the three situations. -/
theorem counts_eq_one {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    (h : (cycleData m d v).CountsOn places p V) {s : Sit Unit Room} (hs : s ∈ places) :
    V () s = 1 := by
  rcases eq_or hs with rfl | rfl | rfl
  · have e := h.move () (⟨(), Place.upper⟩ : Σ i, Room i) [] up_mem moves_up
    simpa [cycleData, cycleHier, cycleModel, upHome] using e
  · have e := h.move () (⟨(), Place.lower⟩ : Σ i, Room i) [] down_mem moves_down
    simpa [cycleData, cycleHier, cycleModel, downHome] using e
  · have e := h.edge () away away_mem (no_hand away_mem) edge_away
    simpa [cycleData] using e

/-- The power of the one human is the level of the weighted goal count. -/
theorem powerOf_eq (hx : m.ξ ≠ 0) (V : Unit → Sit Unit Room → ℝ) (s : Sit Unit Room) :
    (cycleData m d v).powerOf V s = 1 / m.ζ * Real.logb 2 (V () s) := by
  show -(1 / m.ξ) * Real.logb 2 (∑ h : Unit, (1 : ℝ) *
    (2 : ℝ) ^ (-(m.ξ * levelI m.ζ (V h s)))) = _
  rw [Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  show -(1 / m.ξ) * -(m.ξ * (1 / m.ζ * Real.logb 2 (V () s))) = _
  field_simp

/-- The lower room's leave action returns to the upper room. -/
theorem leave_lower_returns_upper :
    landing Place.lower false = Place.upper := rfl

/-- Different upper-action durations are incompatible with `SameTime`. -/
theorem not_sameTime (hd : d Place.upper true ≠ d Place.upper false) :
    ¬(cycleData m d v).SameTime places := by
  intro h
  obtain ⟨t, _, ht⟩ := h (⟨(), Place.upper⟩ : Σ i, Room i) [] up_mem moves_up
  have htrue := ht true (by simp [cycleData, cycleHier, cycleModel])
    (d Place.upper true, landing Place.upper true)
    (by simp [cycleData, cycleHier, cycleModel, Meas.pure])
  have hfalse := ht false (by simp [cycleData, cycleHier, cycleModel])
    (d Place.upper false, landing Place.upper false)
    (by simp [cycleData, cycleHier, cycleModel, Meas.pure])
  apply hd
  exact htrue.trans hfalse.symm

end SafeAgents.OpenHier.FeedbackCycle

namespace SafeAgents.OpenHier.FeedbackCycle

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessChain

variable {m : MetricPar} {d : Place → Bool → ℝ} {v : ℝ}

/-- Every count solution has zero power in the no-waypoint cycle. -/
theorem power_eq_zero_of_counts (hx : m.ξ ≠ 0) {p : Sit Unit Room → Bool → ℝ}
    {V : Unit → Sit Unit Room → ℝ} (h : (cycleData m d v).CountsOn places p V) :
    ∀ s ∈ places, (cycleData m d v).powerOf V s = 0 := by
  intro s hs
  rw [powerOf_eq hx, counts_eq_one h hs]
  simp

/-- The edge has the constant baseline when `v = 1 / ωr`. -/
theorem edge_eq_baseline (hv : v = 1 / m.ωr) :
    ∀ s ∈ places, (cycleData m d v).base.hand s = none →
      (cycleData m d v).base.atEdge s = true →
      (cycleData m d v).edgeVL s = 1 / m.ωr := by
  intro s hs _ he
  obtain rfl := eq_away hs he
  exact hv

/-- Every steady value function in the feedback cycle is the constant baseline. -/
theorem steady_values_eq_const (hx : m.ξ ≠ 0) (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) (hv : v = 1 / m.ωr)
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (h : (cycleData m d v).Steady places p V W) :
    ∀ s ∈ places, W s = 1 / m.ωr := by
  have hvpos : 0 < v := by
    rw [hv]
    exact div_pos zero_lt_one hr
  have hS : (cycleData m d v).Sound :=
    sound hp hz hr (fun x a => (hd x a).le) hvpos
  exact ConstantBaseline.lowsOn_eq_const handLaw hS staysIn (timeRuns hd)
    (h.laws (fun s hs hm => menu hs hm))
    (power_eq_zero_of_counts hx h.counts) (edge_eq_baseline hv) h.lows

/-- Exactly one consistent policy in the two-room feedback cycle with positive,
action-dependent durations and the constant edge baseline.  No `SameTime` or `β ≤ η`
assumption is used. -/
theorem steady_exactly_one_of_constant_edge (hx : m.ξ ≠ 0) (hp : 0 ≤ m.p₀)
    (hz : 0 < m.ζ) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) (hv : v = 1 / m.ωr) :
    ∃ p V W, (cycleData m d v).LawsIn places p ∧
      (cycleData m d v).Steady places p V W ∧
      ∀ p' V' W', (cycleData m d v).Steady places p' V' W' →
        ∀ s ∈ places, (cycleData m d v).Moves s → ∀ a, p' s a = p s a := by
  have hvpos : 0 < v := by
    rw [hv]
    exact div_pos zero_lt_one hr
  have hS : (cycleData m d v).Sound :=
    sound hp hz hr (fun x a => (hd x a).le) hvpos
  exact ConstantBaseline.steady_exactly_one handLaw hS staysIn (timeRuns hd)
    (fun s hs hm => menu hs hm) countsOn_exists
    (fun _ _ hU => power_eq_zero_of_counts hx hU) (edge_eq_baseline hv)

/-- Metric parameters at the critical boundary `β = η = 1`. -/
noncomputable abbrev numericMetric : MetricPar := ⟨1, 1, 1, 1, 1, 1, 1⟩

/-- Four positive durations, with different durations for the two actions in each room. -/
noncomputable def numericDuration : Place → Bool → ℝ
  | Place.upper, true => 1
  | Place.upper, false => 2
  | Place.lower, true => 3
  | Place.lower, false => 4
  | Place.edge, _ => 1

/-- The explicit feedback cycle, with edge baseline one. -/
noncomputable abbrev numericData : OpenHier Unit Unit Bool Unit Room :=
  cycleData numericMetric numericDuration 1

theorem numericDuration_pos : ∀ x a, 0 < numericDuration x a := by
  intro x a
  cases x <;> cases a <;> norm_num [numericDuration]

theorem numericSound : numericData.Sound :=
  sound (by norm_num [numericMetric]) (by norm_num [numericMetric])
    (by norm_num [numericMetric]) (fun x a => (numericDuration_pos x a).le) zero_lt_one

theorem numericTimeRuns : numericData.TimeRuns places :=
  timeRuns numericDuration_pos

theorem numericNoHand : numericData.NoHand places := noHand_empty

theorem numericNotSameTime : ¬numericData.SameTime places :=
  not_sameTime (by norm_num [numericDuration])

theorem numericCountsOn_exists (p : Sit Unit Room → Bool → ℝ)
    (hp : numericData.LawsIn places p) : ∃ V, numericData.CountsOn places p V :=
  countsOn_exists p hp

/-- Exactly one consistent policy in the explicit unequal-duration feedback cycle. -/
theorem numeric_steady_exactly_one :
    ∃ p V W, numericData.LawsIn places p ∧ numericData.Steady places p V W ∧
      ∀ p' V' W', numericData.Steady places p' V' W' →
        ∀ s ∈ places, numericData.Moves s → ∀ a, p' s a = p s a := by
  refine steady_exactly_one_of_constant_edge (m := numericMetric) (d := numericDuration) (v := 1)
    ?_ ?_ ?_ ?_ numericDuration_pos ?_
  · norm_num [numericMetric]
  · norm_num [numericMetric]
  · norm_num [numericMetric]
  · norm_num [numericMetric]
  · norm_num [numericMetric]

/-- Every steady value in the explicit cycle is one, on both recurrent situations and
at the unused edge. -/
theorem numeric_values_eq_one {p : Sit Unit Room → Bool → ℝ}
    {V : Unit → Sit Unit Room → ℝ} {W : Sit Unit Room → ℝ}
    (h : numericData.Steady places p V W) : ∀ s ∈ places, W s = 1 := by
  have e := steady_values_eq_const (m := numericMetric) (d := numericDuration) (v := 1)
    (by norm_num [numericMetric]) (by norm_num [numericMetric])
    (by norm_num [numericMetric]) (by norm_num [numericMetric]) numericDuration_pos
    (by norm_num [numericMetric]) h
  intro s hs
  simpa [numericMetric] using e s hs

/-- The explicit open-case package: all the usual hypotheses except `SameTime` hold,
`SameTime` is false, the lower leave action feeds back to upper, and the steady policy
is unique. -/
theorem numericCycle_open_case :
    0 < numericMetric.β ∧ numericMetric.β ≤ numericMetric.η ∧
    numericData.base.HandLaw ∧ numericData.Sound ∧ numericData.StaysIn places ∧
    numericData.TimeRuns places ∧ numericData.NoHand places ∧ ¬numericData.SameTime places ∧
    landing Place.lower false = Place.upper ∧
    (∀ s ∈ places, numericData.Moves s → (numericData.base.menuAt s).Nonempty) ∧
    (∀ q, numericData.LawsIn places q → ∃ V, numericData.CountsOn places q V) ∧
    ∃ p V W, numericData.LawsIn places p ∧ numericData.Steady places p V W ∧
      ∀ p' V' W', numericData.Steady places p' V' W' →
        ∀ s ∈ places, numericData.Moves s → ∀ a, p' s a = p s a := by
  refine ⟨by norm_num [numericMetric], by norm_num [numericMetric], handLaw,
    numericSound, staysIn, numericTimeRuns, numericNoHand, numericNotSameTime,
    leave_lower_returns_upper, (fun s hs hm => menu hs hm),
    numericCountsOn_exists, numeric_steady_exactly_one⟩

end SafeAgents.OpenHier.FeedbackCycle
