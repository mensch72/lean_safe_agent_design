import Trial.Rules.EndlessRoomRoots

/-!
# Two one-way coupled rooms with action-dependent durations

The upstream room can stay or move to the downstream room. The downstream room can stay or move
to the edge. There are no waypoints, so all goal counts are one. This file defines the model and
proves its basic `OpenHier` laws and the two move recursions.
-/

namespace SafeAgents.OpenHier.EndlessChain

open Hierarchy Constrained

/-- The three states of the one-model hierarchy. -/
inductive Place where
  | upper
  | lower
  | edge
  deriving DecidableEq

/-- The state type at the only model. -/
abbrev Room (_ : Unit) : Type := Place

/-- The landing after a robot action. The boolean `true` means stay and `false` means leave. -/
def landing : Place → Bool → Place
  | Place.upper, true => Place.upper
  | Place.upper, false => Place.lower
  | Place.lower, true => Place.lower
  | Place.lower, false => Place.edge
  | Place.edge, _ => Place.edge

/-- The one-way two-room model. Durations may depend on both the state and the action. -/
noncomputable def chainModel (d : Place → Bool → ℝ) :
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

/-- The hierarchy with this one model. -/
noncomputable def oneModel (d : Place → Bool → ℝ) :
    Hierarchy ℝ ℝ Unit Unit Bool Unit Room where
  model _ := chainModel d
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- Metric and rule data, with unit goal count and value `v` at the edge. -/
noncomputable def chainData (m : MetricPar) (d : Place → Bool → ℝ) (v : ℝ) :
    OpenHier Unit Unit Bool Unit Room where
  base := oneModel d
  aimOf _ _ _ _ _ := 0
  par := m
  edgeV _ _ := 1
  edgeVL _ := v

/-- The upstream situation. -/
def upHome : Sit Unit Room := [⟨(), Place.upper⟩]

/-- The downstream situation. -/
def downHome : Sit Unit Room := [⟨(), Place.lower⟩]

/-- The edge situation. -/
def away : Sit Unit Room := [⟨(), Place.edge⟩]

/-- The three situations of a play. -/
def places : Finset (Sit Unit Room) := {upHome, downHome, away}

theorem upHome_mem : upHome ∈ places := by simp [places]

theorem downHome_mem : downHome ∈ places := by simp [places]

theorem away_mem : away ∈ places := by simp [places]

variable {m : MetricPar} {d : Place → Bool → ℝ} {v : ℝ}

/-- A situation in `places` is one of the three named situations. -/
theorem eq_or {s : Sit Unit Room} (hs : s ∈ places) :
    s = upHome ∨ s = downHome ∨ s = away := by
  simpa only [places, Finset.mem_insert, Finset.mem_singleton] using hs

/-- No hand-over is due in a singleton situation. -/
theorem hand_none (x : Place) : (oneModel d).hand [(⟨(), x⟩ : Σ i, Room i)] = none := by
  cases x <;> simp [hand, enterStep, exitStep, oneModel, chainModel]

/-- In a longer chain the edge is handed over to the model above. -/
theorem hand_end (j : Σ i, Room i) (up : Sit Unit Room) :
    (oneModel d).hand ((⟨(), Place.edge⟩ : Σ i, Room i) :: j :: up) =
      some (Meas.pure ((⟨(), Place.edge⟩ : Σ i, Room i) :: up)) := by
  simp [hand, exitStep, oneModel, chainModel, Meas.map, Meas.pure]

/-- A hand-over is due only at the edge in a longer chain. -/
theorem of_hand {s : Sit Unit Room} {μ : Meas ℝ (Sit Unit Room)}
    (h : (oneModel d).hand s = some μ) :
    ∃ j up, s = (⟨(), Place.edge⟩ : Σ i, Room i) :: j :: up ∧
      μ = Meas.pure ((⟨(), Place.edge⟩ : Σ i, Room i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] => exact absurd ((hand_none x).symm.trans h) (by simp)
  | ⟨_, Place.upper⟩ :: j :: up =>
      exact absurd h (by simp [hand, enterStep, oneModel, chainModel])
  | ⟨_, Place.lower⟩ :: j :: up =>
      exact absurd h (by simp [hand, enterStep, oneModel, chainModel])
  | ⟨_, Place.edge⟩ :: j :: up =>
      exact ⟨j, up, rfl, (Option.some.inj ((hand_end j up).symm.trans h)).symm⟩

/-- Hand-overs lower the rank. -/
theorem handLaw : (oneModel d).HandLaw := by
  intro s μ hμ s' hs'
  obtain ⟨j, up, rfl, rfl⟩ := of_hand hμ
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
  exact Nat.lt_succ_self _

/-- The robot chooses upstream. -/
theorem moves_up : (chainData m d v).Moves upHome :=
  ⟨hand_none Place.upper, by simp [chainData, upHome, atEdge, oneModel, chainModel]⟩

/-- The robot chooses downstream. -/
theorem moves_down : (chainData m d v).Moves downHome :=
  ⟨hand_none Place.lower, by simp [chainData, downHome, atEdge, oneModel, chainModel]⟩

/-- The outside situation is the edge. -/
theorem edge_away : (chainData m d v).base.atEdge away = true := by
  simp [chainData, away, atEdge, oneModel, chainModel]

/-- No hand-over is due in any of the three situations. -/
theorem no_hand {s : Sit Unit Room} (hs : s ∈ places) :
    (chainData m d v).base.hand s = none := by
  rcases eq_or hs with rfl | rfl | rfl
  · exact hand_none Place.upper
  · exact hand_none Place.lower
  · exact hand_none Place.edge

/-- Only the two room situations are move situations in `places`. -/
theorem eq_moves {s : Sit Unit Room} (hs : s ∈ places) (hm : (chainData m d v).Moves s) :
    s = upHome ∨ s = downHome := by
  rcases eq_or hs with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (edge_away.symm.trans hm.2) (by simp)

/-- Only the outside situation is at the edge in `places`. -/
theorem eq_away {s : Sit Unit Room} (hs : s ∈ places)
    (he : (chainData m d v).base.atEdge s = true) : s = away := by
  rcases eq_or hs with rfl | rfl | rfl
  · exact absurd (moves_up.2.symm.trans he) (by simp)
  · exact absurd (moves_down.2.symm.trans he) (by simp)
  · rfl

/-- The signs of the data. -/
theorem sound (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hr : 0 < m.ωr)
    (hd : ∀ x a, 0 ≤ d x a) (hv : 0 < v) : (chainData m d v).Sound where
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

/-- The play stays in the three situations. -/
theorem staysIn : (chainData m d v).StaysIn places where
  hand s hs μ hμ := absurd ((no_hand hs).symm.trans hμ) (by simp)
  move ix up hs hm a _ m' hm' := by
    rcases eq_moves hs hm with h | h
    · cases h
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
      cases a
      · exact downHome_mem
      · exact upHome_mem
    · cases h
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
      cases a
      · exact away_mem
      · exact downHome_mem
  way ix up hs hm _ y' hy' := absurd hy' (Finset.notMem_empty _)

/-- Every move takes positive time. -/
theorem timeRuns (hd : ∀ x a, 0 < d x a) : (chainData m d v).TimeRuns places := by
  intro ix up hs hm a _
  rcases eq_moves hs hm with h | h
  · cases h
    exact Or.inl ⟨(d Place.upper a, landing Place.upper a), by
      simp [chainData, oneModel, chainModel, Meas.pure], hd Place.upper a⟩
  · cases h
    exact Or.inl ⟨(d Place.lower a, landing Place.lower a), by
      simp [chainData, oneModel, chainModel, Meas.pure], hd Place.lower a⟩

/-- The robot has an action wherever it chooses. -/
theorem menu {s : Sit Unit Room} (hs : s ∈ places) (hm : (chainData m d v).Moves s) :
    ((chainData m d v).base.menuAt s).Nonempty := by
  rcases eq_moves hs hm with h | h <;> cases h <;> exact Finset.univ_nonempty

/-- With no waypoints, the robot has no hand in what a human can reach. -/
theorem noHand_empty : (chainData m d v).NoHand places := by
  intro ix up hs hm g z hz
  exact absurd hz (Finset.notMem_empty _)

/-- Unit counts solve the count recursion for every policy. -/
theorem countsOn_exists (p : Sit Unit Room → Bool → ℝ)
    (_hp : (chainData m d v).LawsIn places p) :
    ∃ V, (chainData m d v).CountsOn places p V := by
  refine ⟨fun _ _ => 1, fun _ _ _ => le_rfl, ?_, ?_, ?_⟩
  · intro _ s hs μ hμ
    exact absurd ((no_hand hs).symm.trans hμ) (by simp)
  · intro _ s hs _ he
    obtain rfl := eq_away hs he
    rfl
  · intro _ ix up hs hm
    simp [chainData, oneModel, chainModel]

/-- Every solution of the count recursion is one on the three situations. -/
theorem counts_eq_one {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    (h : (chainData m d v).CountsOn places p V) {s : Sit Unit Room} (hs : s ∈ places) :
    V () s = 1 := by
  rcases eq_or hs with rfl | rfl | rfl
  · have e := h.move () (⟨(), Place.upper⟩ : Σ i, Room i) [] upHome_mem moves_up
    simpa [chainData, oneModel, chainModel, upHome] using e
  · have e := h.move () (⟨(), Place.lower⟩ : Σ i, Room i) [] downHome_mem moves_down
    simpa [chainData, oneModel, chainModel, downHome] using e
  · have e := h.edge () away away_mem (no_hand away_mem) edge_away
    simpa [chainData] using e

/-- The power of the one human is the level of the weighted goal count. -/
theorem powerOf_eq (hx : m.ξ ≠ 0) (V : Unit → Sit Unit Room → ℝ) (s : Sit Unit Room) :
    (chainData m d v).powerOf V s = 1 / m.ζ * Real.logb 2 (V () s) := by
  show -(1 / m.ξ) * Real.logb 2 (∑ h : Unit, (1 : ℝ) *
    (2 : ℝ) ^ (-(m.ξ * levelI m.ζ (V h s)))) = _
  rw [Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  show -(1 / m.ξ) * -(m.ξ * (1 / m.ζ * Real.logb 2 (V () s))) = _
  field_simp

/-- The value after an upstream action is the value at its landing. -/
theorem after_up (W : Sit Unit Room → ℝ) (a : Bool) :
    (chainData m d v).after W upHome a = W [⟨(), landing Place.upper a⟩] :=
  Meas.expect_pure _ _

/-- The value after a downstream action is the value at its landing. -/
theorem after_down (W : Sit Unit Room → ℝ) (a : Bool) :
    (chainData m d v).after W downHome a = W [⟨(), landing Place.lower a⟩] :=
  Meas.expect_pure _ _

/-- What an upstream move adds, with the discounted value of its landing. -/
theorem lowAfter_up (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ) (a : Bool) :
    (chainData m d v).lowAfter V W (⟨(), Place.upper⟩ : Σ i, Room i) [] a =
      (2 : ℝ) ^ (-(m.η * (chainData m d v).powerOf V upHome)) * stayExp m.ωr (d Place.upper a) +
        expFactor m.ωr (d Place.upper a) * W [⟨(), landing Place.upper a⟩] :=
  Meas.expect_pure _ _

/-- What a downstream move adds, with the discounted value of its landing. -/
theorem lowAfter_down (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ) (a : Bool) :
    (chainData m d v).lowAfter V W (⟨(), Place.lower⟩ : Σ i, Room i) [] a =
      (2 : ℝ) ^ (-(m.η * (chainData m d v).powerOf V downHome)) * stayExp m.ωr (d Place.lower a) +
        expFactor m.ωr (d Place.lower a) * W [⟨(), landing Place.lower a⟩] :=
  Meas.expect_pure _ _

/-- The upstream rule is inverse-value weighting of the two landing values. -/
theorem rule_up {W : Sit Unit Room → ℝ} (h1 : 0 < W upHome) (h2 : 0 < W downHome) (a : Bool) :
    (chainData m d v).ruleOf W upHome a =
      W [⟨(), landing Place.upper a⟩] ^ (-(m.β / m.η)) /
        (W upHome ^ (-(m.β / m.η)) + W downHome ^ (-(m.β / m.η))) := by
  have hpos : ∀ a ∈ (Finset.univ : Finset Bool), 0 < (chainData m d v).after W upHome a := by
    intro a _
    rw [after_up]
    cases a
    · exact h2
    · exact h1
  refine (softRule_levelL m.β m.η hpos (Finset.mem_univ a)).trans ?_
  rw [Fintype.sum_bool, after_up, after_up, after_up]
  rfl

/-- The downstream rule is inverse-value weighting of the two landing values. -/
theorem rule_down {W : Sit Unit Room → ℝ} (h1 : 0 < W downHome) (h2 : 0 < W away) (a : Bool) :
    (chainData m d v).ruleOf W downHome a =
      W [⟨(), landing Place.lower a⟩] ^ (-(m.β / m.η)) /
        (W downHome ^ (-(m.β / m.η)) + W away ^ (-(m.β / m.η))) := by
  have hpos : ∀ a ∈ (Finset.univ : Finset Bool), 0 < (chainData m d v).after W downHome a := by
    intro a _
    rw [after_down]
    cases a
    · exact h2
    · exact h1
  refine (softRule_levelL m.β m.η hpos (Finset.mem_univ a)).trans ?_
  rw [Fintype.sum_bool, after_down, after_down, after_down]
  rfl

open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.OpenHier.EndlessRoomDifferent.RoomRoots

/-- An upstream move with unit goal count has no separate power term. -/
theorem lowAfter_up_of_count (hx : m.ξ ≠ 0) {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} {a : Bool} (hV : V () upHome = 1) :
    (chainData m d v).lowAfter V W (⟨(), Place.upper⟩ : Σ i, Room i) [] a =
      stayExp m.ωr (d Place.upper a) +
        expFactor m.ωr (d Place.upper a) * W [⟨(), landing Place.upper a⟩] := by
  rw [lowAfter_up, powerOf_eq hx, hV]
  simp

/-- A downstream move with unit goal count has no separate power term. -/
theorem lowAfter_down_of_count (hx : m.ξ ≠ 0) {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} {a : Bool} (hV : V () downHome = 1) :
    (chainData m d v).lowAfter V W (⟨(), Place.lower⟩ : Σ i, Room i) [] a =
      stayExp m.ωr (d Place.lower a) +
        expFactor m.ωr (d Place.lower a) * W [⟨(), landing Place.lower a⟩] := by
  rw [lowAfter_down, powerOf_eq hx, hV]
  simp

/-- The upstream value recursion of a steady policy. -/
theorem steady_up {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (hx : m.ξ ≠ 0)
    (h : (chainData m d v).Steady places p V W) :
    W upHome = p upHome true *
        (stayExp m.ωr (d Place.upper true) +
          expFactor m.ωr (d Place.upper true) * W upHome) +
      p upHome false *
        (stayExp m.ωr (d Place.upper false) +
          expFactor m.ωr (d Place.upper false) * W downHome) := by
  have hV := counts_eq_one h.counts upHome_mem
  have e := h.lows.move (⟨(), Place.upper⟩ : Σ i, Room i) [] upHome_mem moves_up
  refine e.trans ((Fintype.sum_bool _).trans ?_)
  rw [lowAfter_up_of_count hx hV, lowAfter_up_of_count hx hV]
  rfl

/-- The downstream value recursion of a steady policy. -/
theorem steady_down {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (hx : m.ξ ≠ 0)
    (h : (chainData m d v).Steady places p V W) :
    W downHome = p downHome true *
        (stayExp m.ωr (d Place.lower true) +
          expFactor m.ωr (d Place.lower true) * W downHome) +
      p downHome false *
        (stayExp m.ωr (d Place.lower false) +
          expFactor m.ωr (d Place.lower false) * W away) := by
  have hV := counts_eq_one h.counts downHome_mem
  have e := h.lows.move (⟨(), Place.lower⟩ : Σ i, Room i) [] downHome_mem moves_down
  refine e.trans ((Fintype.sum_bool _).trans ?_)
  rw [lowAfter_down_of_count hx hV, lowAfter_down_of_count hx hV]
  rfl

/-- The value at the edge of a steady policy. -/
theorem edge_value {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (h : (chainData m d v).Steady places p V W) : W away = v :=
  h.lows.edge away away_mem (no_hand away_mem) edge_away

/-- The two-action rule written using the ratio of current to outside value. -/
theorem rule_ratio {b x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ (-b) / (x ^ (-b) + y ^ (-b)) = 1 / (1 + (x / y) ^ b) ∧
      y ^ (-b) / (x ^ (-b) + y ^ (-b)) = (x / y) ^ b / (1 + (x / y) ^ b) := by
  have h := EndlessRoomDifferent.RoomRoots.rule_ratio_algebra
    (u := x / y) (v := y) (b := b) (div_pos hx hy) hy
  have hxy : x / y * y = x := div_mul_cancel₀ x hy.ne'
  rwa [hxy] at h

/-- The upstream policy probabilities in terms of `W upHome / W downHome`. -/
theorem rule_up_ratio {W : Sit Unit Room → ℝ} (h1 : 0 < W upHome) (h2 : 0 < W downHome) :
    (chainData m d v).ruleOf W upHome true =
        1 / (1 + (W upHome / W downHome) ^ (m.β / m.η)) ∧
      (chainData m d v).ruleOf W upHome false =
        (W upHome / W downHome) ^ (m.β / m.η) /
          (1 + (W upHome / W downHome) ^ (m.β / m.η)) := by
  constructor
  · rw [rule_up h1 h2 true]
    simpa [upHome, downHome, landing] using
      (rule_ratio (b := m.β / m.η) h1 h2).1
  · rw [rule_up h1 h2 false]
    simpa [upHome, downHome, landing] using
      (rule_ratio (b := m.β / m.η) h1 h2).2

/-- The downstream policy probabilities in terms of `W downHome / W away`. -/
theorem rule_down_ratio {W : Sit Unit Room → ℝ} (h1 : 0 < W downHome) (h2 : 0 < W away) :
    (chainData m d v).ruleOf W downHome true =
        1 / (1 + (W downHome / W away) ^ (m.β / m.η)) ∧
      (chainData m d v).ruleOf W downHome false =
        (W downHome / W away) ^ (m.β / m.η) /
          (1 + (W downHome / W away) ^ (m.β / m.η)) := by
  constructor
  · rw [rule_down h1 h2 true]
    simpa [downHome, away, landing] using
      (rule_ratio (b := m.β / m.η) h1 h2).1
  · rw [rule_down h1 h2 false]
    simpa [downHome, away, landing] using
      (rule_ratio (b := m.β / m.η) h1 h2).2

/-- A two-action value recursion with ratio rule probabilities gives the one-room equation. -/
theorem roomEquation_of_step {d : Bool → ℝ} {u v pt pf : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hpt : pt = 1 / (1 + u ^ (m.β / m.η)))
    (hpf : pf = u ^ (m.β / m.η) / (1 + u ^ (m.β / m.η)))
    (hstep : u * v = pt * (stayExp m.ωr (d true) + expFactor m.ωr (d true) * (u * v)) +
      pf * (stayExp m.ωr (d false) + expFactor m.ωr (d false) * v)) :
    roomEquation (m.β / m.η) (roomA m d) (roomC m d v) (roomD m d v) u = 0 := by
  rw [hpt, hpf] at hstep
  have hpow : u ^ (m.β / m.η + 1) = u ^ (m.β / m.η) * u := by
    rw [Real.rpow_add hu, Real.rpow_one]
  unfold roomEquation roomA roomC roomD
  rw [hpow]
  field_simp [hv.ne'] at hstep ⊢
  linear_combination hstep

/-- A positive root of the unnormalised equation is a root of the normalized equation. -/
theorem normalized_of_roomEquation {b A C D u : ℝ} (hu : 0 < u)
    (h : roomEquation b A C D u = 0) : normalizedRoomEquation b A C D u = 0 := by
  have e := roomEquation_eq_mul_normalized (b := b) (A := A) (C := C) (D := D) (u := u) hu
  rw [h] at e
  exact (mul_eq_zero.1 e.symm).resolve_left (Real.rpow_pos_of_pos hu _).ne'

/-- The linear coefficient of the room equation is nonnegative. -/
theorem roomA_nonneg {d : Bool → ℝ} (hr : 0 < m.ωr) (hd : ∀ a, 0 ≤ d a) :
    0 ≤ roomA m d := by
  unfold roomA
  exact sub_nonneg.2 (expFactor_le_one hr.le (hd true))

/-- The constant coefficient is positive for a positive staying duration and outside value. -/
theorem roomC_pos {d : Bool → ℝ} (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) (hv : 0 < v) :
    0 < roomC m d v := by
  have hdisc : expFactor m.ωr (d true) < 1 := (disc_le hr (hd true).le).2 (hd true)
  have hstay : 0 < stayExp m.ωr (d true) := div_pos (sub_pos.2 hdisc) hr
  unfold roomC
  exact div_pos hstay hv

/-- Two positive ratios satisfying the same room equation coincide when `0 ≤ β ≤ η`. -/
theorem room_ratio_unique {d : Bool → ℝ} {u u' v : ℝ}
    (hβ0 : 0 ≤ m.β) (hβ1 : m.β ≤ m.η) (hη : 0 < m.η) (hr : 0 < m.ωr)
    (hd : ∀ a, 0 < d a) (hu : 0 < u) (hu' : 0 < u') (hv : 0 < v)
    (hroot : roomEquation (m.β / m.η) (roomA m d) (roomC m d v) (roomD m d v) u = 0)
    (hroot' : roomEquation (m.β / m.η) (roomA m d) (roomC m d v) (roomD m d v) u' = 0) :
    u = u' := by
  refine normalizedRoomEquation_root_unique (b := m.β / m.η) (A := roomA m d)
    (C := roomC m d v) (D := roomD m d v) (u := u) (v := u')
    (div_nonneg hβ0 hη.le) ((div_le_one hη).2 hβ1)
    (roomA_nonneg hr fun a => (hd a).le) (roomC_pos hr hd hv) hu hu' ?_ ?_
  · exact normalized_of_roomEquation hu hroot
  · exact normalized_of_roomEquation hu' hroot'

/-- The downstream ratio of any steady policy is a root of its room equation. -/
theorem steady_down_root {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (hx : m.ξ ≠ 0)
    (h : (chainData m d v).Steady places p V W) :
    roomEquation (m.β / m.η) (roomA m (d Place.lower)) (roomC m (d Place.lower) (W away))
      (roomD m (d Place.lower) (W away)) (W downHome / W away) = 0 := by
  have h1 : 0 < W downHome := h.lows.pos downHome downHome_mem
  have h2 : 0 < W away := h.lows.pos away away_mem
  have hrule := rule_down_ratio (m := m) (d := d) (v := v) h1 h2
  have hpt := (h.rule downHome downHome_mem moves_down true).trans hrule.1
  have hpf := (h.rule downHome downHome_mem moves_down false).trans hrule.2
  apply roomEquation_of_step (m := m) (d := d Place.lower) (div_pos h1 h2) h2 hpt hpf
  rw [div_mul_cancel₀ _ h2.ne']
  exact steady_down hx h

/-- The upstream ratio of any steady policy is a root with the downstream value outside. -/
theorem steady_up_root {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (hx : m.ξ ≠ 0)
    (h : (chainData m d v).Steady places p V W) :
    roomEquation (m.β / m.η) (roomA m (d Place.upper)) (roomC m (d Place.upper) (W downHome))
      (roomD m (d Place.upper) (W downHome)) (W upHome / W downHome) = 0 := by
  have h1 : 0 < W upHome := h.lows.pos upHome upHome_mem
  have h2 : 0 < W downHome := h.lows.pos downHome downHome_mem
  have hrule := rule_up_ratio (m := m) (d := d) (v := v) h1 h2
  have hpt := (h.rule upHome upHome_mem moves_up true).trans hrule.1
  have hpf := (h.rule upHome upHome_mem moves_up false).trans hrule.2
  apply roomEquation_of_step (m := m) (d := d Place.upper) (div_pos h1 h2) h2 hpt hpf
  rw [div_mul_cancel₀ _ h2.ne']
  exact steady_up hx h

/-- Two steady policies have the same downstream value. -/
theorem steady_down_value_unique {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {W W' : Sit Unit Room → ℝ}
    (hx : m.ξ ≠ 0) (hβ0 : 0 ≤ m.β) (hβ1 : m.β ≤ m.η) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) (hv : 0 < v)
    (h : (chainData m d v).Steady places p V W)
    (h' : (chainData m d v).Steady places p' V' W') :
    W downHome = W' downHome := by
  have h1 : 0 < W downHome := h.lows.pos downHome downHome_mem
  have h1' : 0 < W' downHome := h'.lows.pos downHome downHome_mem
  have hroot := steady_down_root hx h
  have hroot' := steady_down_root hx h'
  rw [edge_value h] at hroot
  rw [edge_value h'] at hroot'
  have hratio : W downHome / v = W' downHome / v :=
    room_ratio_unique (m := m) (d := d Place.lower) (u := W downHome / v)
      (u' := W' downHome / v) (v := v) hβ0 hβ1 hη hr (fun a => hd Place.lower a)
      (div_pos h1 hv) (div_pos h1' hv) hv hroot hroot'
  calc
    W downHome = (W downHome / v) * v := (div_mul_cancel₀ _ hv.ne').symm
    _ = (W' downHome / v) * v := congrArg (fun x : ℝ => x * v) hratio
    _ = W' downHome := div_mul_cancel₀ _ hv.ne'

/-- Once downstream values agree, two steady policies have the same upstream value. -/
theorem steady_up_value_unique {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {W W' : Sit Unit Room → ℝ}
    (hx : m.ξ ≠ 0) (hβ0 : 0 ≤ m.β) (hβ1 : m.β ≤ m.η) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (h : (chainData m d v).Steady places p V W)
    (h' : (chainData m d v).Steady places p' V' W')
    (hdown : W downHome = W' downHome) :
    W upHome = W' upHome := by
  have h1 : 0 < W upHome := h.lows.pos upHome upHome_mem
  have h1' : 0 < W' upHome := h'.lows.pos upHome upHome_mem
  have h2 : 0 < W downHome := h.lows.pos downHome downHome_mem
  have hroot := steady_up_root hx h
  have hroot' := steady_up_root hx h'
  rw [← hdown] at hroot'
  have hratio : W upHome / W downHome = W' upHome / W downHome :=
    room_ratio_unique (m := m) (d := d Place.upper) (u := W upHome / W downHome)
      (u' := W' upHome / W downHome) (v := W downHome) hβ0 hβ1 hη hr
      (fun a => hd Place.upper a) (div_pos h1 h2) (div_pos h1' h2) h2 hroot hroot'
  calc
    W upHome = (W upHome / W downHome) * W downHome := (div_mul_cancel₀ _ h2.ne').symm
    _ = (W' upHome / W downHome) * W downHome := congrArg (fun x : ℝ => x * W downHome) hratio
    _ = W' upHome := div_mul_cancel₀ _ h2.ne'

/-- Goal counts and long-term values of two steady policies agree on all three situations. -/
theorem steady_values_unique {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {W W' : Sit Unit Room → ℝ}
    (hx : m.ξ ≠ 0) (hβ0 : 0 ≤ m.β) (hβ1 : m.β ≤ m.η) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) (hv : 0 < v)
    (h : (chainData m d v).Steady places p V W)
    (h' : (chainData m d v).Steady places p' V' W') :
    (∀ s ∈ places, V () s = V' () s) ∧ (∀ s ∈ places, W s = W' s) := by
  have hdown := steady_down_value_unique hx hβ0 hβ1 hη hr hd hv h h'
  have hup := steady_up_value_unique hx hβ0 hβ1 hη hr hd h h' hdown
  have he : W away = W' away := (edge_value h).trans (edge_value h').symm
  constructor
  · intro s hs
    rw [counts_eq_one h.counts hs, counts_eq_one h'.counts hs]
  · intro s hs
    rcases eq_or hs with rfl | rfl | rfl
    · exact hup
    · exact hdown
    · exact he

/-- Two steady policies give the same robot law wherever the robot chooses. -/
theorem steady_policy_unique {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {W W' : Sit Unit Room → ℝ}
    (hx : m.ξ ≠ 0) (hβ0 : 0 ≤ m.β) (hβ1 : m.β ≤ m.η) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) (hv : 0 < v)
    (h : (chainData m d v).Steady places p V W)
    (h' : (chainData m d v).Steady places p' V' W') :
    ∀ s ∈ places, (chainData m d v).Moves s → ∀ a, p s a = p' s a := by
  have hW := (steady_values_unique hx hβ0 hβ1 hη hr hd hv h h').2
  intro s hs hm a
  rw [h.rule s hs hm a, h'.rule s hs hm a]
  exact ruleOf_congr staysIn hW hs hm a

end SafeAgents.OpenHier.EndlessChain
