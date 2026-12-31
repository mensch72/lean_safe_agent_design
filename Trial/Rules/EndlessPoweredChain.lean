import Trial.Rules.EndlessChain

/-!
# One-way chains with situation-dependent power

The present-power contribution in a room is multiplied by `k = 2 ^ (-η * P)`.
This changes the constant and leave coefficients of the scalar room equation, but not
the sign hypotheses needed for uniqueness of its positive root.  Consequently a one-way
chain can still be solved backwards from its edge when each room has its own fixed power.
-/

namespace SafeAgents.OpenHier.PoweredChain

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.OpenHier.EndlessRoomDifferent.RoomRoots
open SafeAgents.OpenHier.EndlessChain

/-- Local names for the chain state and situations, avoiding the one-room names also opened above. -/
abbrev Room (_ : Unit) : Type := EndlessChain.Place
abbrev upHome : Sit Unit Room := EndlessChain.upHome
abbrev downHome : Sit Unit Room := EndlessChain.downHome
abbrev away : Sit Unit Room := EndlessChain.away

/-- The constant coefficient of a room equation with present-power factor `k`. -/
noncomputable def poweredC (m : MetricPar) (d : Bool → ℝ) (v k : ℝ) : ℝ :=
  k * stayExp m.ωr (d true) / v

/-- The leave coefficient of a room equation with present-power factor `k`. -/
noncomputable def poweredD (m : MetricPar) (d : Bool → ℝ) (v k : ℝ) : ℝ :=
  k * stayExp m.ωr (d false) / v + expFactor m.ωr (d false)

/-- A two-action value recursion with ratio-rule probabilities and present-power factor `k`
gives the powered room equation. -/
theorem roomEquation_of_powered_step {m : MetricPar} {d : Bool → ℝ} {u v k pt pf : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hpt : pt = 1 / (1 + u ^ (m.β / m.η)))
    (hpf : pf = u ^ (m.β / m.η) / (1 + u ^ (m.β / m.η)))
    (hstep : u * v = pt * (k * stayExp m.ωr (d true) +
        expFactor m.ωr (d true) * (u * v)) +
      pf * (k * stayExp m.ωr (d false) + expFactor m.ωr (d false) * v)) :
    roomEquation (m.β / m.η) (roomA m d) (poweredC m d v k) (poweredD m d v k) u = 0 := by
  rw [hpt, hpf] at hstep
  have hpow : u ^ (m.β / m.η + 1) = u ^ (m.β / m.η) * u := by
    rw [Real.rpow_add hu, Real.rpow_one]
  unfold roomEquation roomA poweredC poweredD
  rw [hpow]
  field_simp [hv.ne'] at hstep ⊢
  linear_combination hstep

/-- The constant coefficient of the powered room equation is positive. -/
theorem poweredC_pos {m : MetricPar} {d : Bool → ℝ} {v k : ℝ}
    (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) (hv : 0 < v) (hk : 0 < k) :
    0 < poweredC m d v k := by
  have hdisc : expFactor m.ωr (d true) < 1 := (disc_le hr (hd true).le).2 (hd true)
  have hstay : 0 < stayExp m.ωr (d true) := div_pos (sub_pos.2 hdisc) hr
  exact div_pos (mul_pos hk hstay) hv

/-- Two positive ratios satisfying the same powered room equation coincide when
`0 ≤ β ≤ η`.  The power factor may be arbitrary positive and need not be zero-power. -/
theorem poweredRoom_ratio_unique {m : MetricPar} {d : Bool → ℝ} {u u' v k : ℝ}
    (hβ0 : 0 ≤ m.β) (hβ1 : m.β ≤ m.η) (hη : 0 < m.η) (hr : 0 < m.ωr)
    (hd : ∀ a, 0 < d a) (hk : 0 < k) (hu : 0 < u) (hu' : 0 < u') (hv : 0 < v)
    (hroot : roomEquation (m.β / m.η) (roomA m d) (poweredC m d v k)
      (poweredD m d v k) u = 0)
    (hroot' : roomEquation (m.β / m.η) (roomA m d) (poweredC m d v k)
      (poweredD m d v k) u' = 0) :
    u = u' := by
  refine normalizedRoomEquation_root_unique (b := m.β / m.η) (A := roomA m d)
    (C := poweredC m d v k) (D := poweredD m d v k) (u := u) (v := u')
    (div_nonneg hβ0 hη.le) ((div_le_one hη).2 hβ1)
    (EndlessChain.roomA_nonneg hr fun a => (hd a).le)
    (poweredC_pos hr hd hv hk) hu hu' ?_ ?_
  · exact EndlessChain.normalized_of_roomEquation hu hroot
  · exact EndlessChain.normalized_of_roomEquation hu' hroot'

/-! ### A two-room chain with policy-independent, unequal goal counts -/

/-- Two edge waypoints upstream, one downstream, and none at the edge. -/
def waypoints : Place → Finset (Option Unit × Place)
  | Place.upper => {((none : Option Unit), Place.edge), ((some () : Option Unit), Place.edge)}
  | Place.lower => {((none : Option Unit), Place.edge)}
  | Place.edge => ∅

/-- The one-way chain model.  Waypoint volumes are normalized by `p₀`; the landing map is
exactly `EndlessChain.landing`. -/
noncomputable abbrev poweredModel (m : MetricPar) (d : Place → Bool → ℝ) :
    WayModel ℝ ℝ Unit Unit Bool Place where
  terminal x := match x with
    | Place.edge => true
    | _ => false
  stateW _ := m.p₀
  actW _ _ := 1
  ways _ x := waypoints x
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf x a := Meas.pure (d x a, EndlessChain.landing x a)
  rank x := match x with
    | Place.edge => 0
    | _ => 1

/-- The one-model hierarchy for the powered chain. -/
noncomputable abbrev poweredHier (m : MetricPar) (d : Place → Bool → ℝ) :
    Hierarchy ℝ ℝ Unit Unit Bool Unit Room :=
  { EndlessChain.oneModel d with model := fun _ => poweredModel m d }

/-- Metric and rule data, with unit edge goal count and value `v` at the edge. -/
noncomputable abbrev poweredData (m : MetricPar) (d : Place → Bool → ℝ) (v : ℝ) :
    OpenHier Unit Unit Bool Unit Room :=
  { EndlessChain.chainData m d v with
    base := poweredHier m d
    aimOf := fun _ _ _ _ _ => Meas.pure 0
    edgeV := fun _ _ => 1 }

/-- The three situations of a play. -/
abbrev places : Finset (Sit Unit Room) := EndlessChain.places

theorem up_mem : upHome ∈ places := EndlessChain.upHome_mem
theorem down_mem : downHome ∈ places := EndlessChain.downHome_mem
theorem away_mem : away ∈ places := EndlessChain.away_mem

/-- A situation in `places` is one of the three named situations. -/
theorem eq_or {s : Sit Unit Room} (hs : s ∈ places) :
    s = upHome ∨ s = downHome ∨ s = away := EndlessChain.eq_or hs

variable {m : MetricPar} {d : Place → Bool → ℝ} {v : ℝ}

/-- No hand-over is due in a singleton situation. -/
theorem hand_none (x : Place) : (poweredHier m d).hand [(⟨(), x⟩ : Σ i, Room i)] = none := by
  cases x <;> simp [Hierarchy.hand, Hierarchy.enterStep, Hierarchy.exitStep,
    poweredHier, poweredModel, EndlessChain.oneModel, EndlessChain.chainModel]

/-- In a longer chain the edge is handed over to the model above. -/
theorem hand_end (j : Σ i, Room i) (up : Sit Unit Room) :
    (poweredHier m d).hand ((⟨(), Place.edge⟩ : Σ i, Room i) :: j :: up) =
      some (Meas.pure ((⟨(), Place.edge⟩ : Σ i, Room i) :: up)) := by
  simp [Hierarchy.hand, Hierarchy.exitStep, poweredHier, poweredModel, Meas.map, Meas.pure,
    EndlessChain.oneModel, EndlessChain.chainModel]

/-- A hand-over is due only at the edge in a longer chain. -/
theorem of_hand {s : Sit Unit Room} {μ : Meas ℝ (Sit Unit Room)}
    (h : (poweredHier m d).hand s = some μ) :
    ∃ j up, s = (⟨(), Place.edge⟩ : Σ i, Room i) :: j :: up ∧
      μ = Meas.pure ((⟨(), Place.edge⟩ : Σ i, Room i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [Hierarchy.hand])
  | ⟨_, x⟩ :: [] => exact absurd ((hand_none x).symm.trans h) (by simp)
  | ⟨_, Place.upper⟩ :: j :: up =>
      exact absurd h (by simp [Hierarchy.hand, Hierarchy.enterStep, poweredHier, poweredModel,
        EndlessChain.oneModel, EndlessChain.chainModel])
  | ⟨_, Place.lower⟩ :: j :: up =>
      exact absurd h (by simp [Hierarchy.hand, Hierarchy.enterStep, poweredHier, poweredModel,
        EndlessChain.oneModel, EndlessChain.chainModel])
  | ⟨_, Place.edge⟩ :: j :: up =>
      exact ⟨j, up, rfl, (Option.some.inj ((hand_end j up).symm.trans h)).symm⟩

/-- Hand-overs lower the rank. -/
theorem handLaw : (poweredHier m d).HandLaw := by
  intro s μ hμ s' hs'
  obtain ⟨j, up, rfl, rfl⟩ := of_hand hμ
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
  exact Nat.lt_succ_self _

/-- No hand-over is due in any of the three situations. -/
theorem no_hand {s : Sit Unit Room} (hs : s ∈ places) :
    (poweredData m d v).base.hand s = none := by
  rcases eq_or hs with rfl | rfl | rfl
  · exact hand_none Place.upper
  · exact hand_none Place.lower
  · exact hand_none Place.edge

/-- The robot chooses upstream. -/
theorem moves_up : (poweredData m d v).Moves upHome := by
  refine ⟨hand_none Place.upper, ?_⟩
  simp [poweredData, upHome, EndlessChain.upHome, Hierarchy.atEdge, poweredHier, poweredModel,
    EndlessChain.oneModel, EndlessChain.chainModel]

/-- The robot chooses downstream. -/
theorem moves_down : (poweredData m d v).Moves downHome := by
  refine ⟨hand_none Place.lower, ?_⟩
  simp [poweredData, downHome, EndlessChain.downHome, Hierarchy.atEdge, poweredHier, poweredModel,
    EndlessChain.oneModel, EndlessChain.chainModel]

/-- The outside situation is the edge. -/
theorem edge_away : (poweredData m d v).base.atEdge away = true := by
  simp [poweredData, away, EndlessChain.away, Hierarchy.atEdge, poweredHier, poweredModel,
    EndlessChain.oneModel, EndlessChain.chainModel]

/-- Only the two room situations are move situations in `places`. -/
theorem eq_moves {s : Sit Unit Room} (hs : s ∈ places) (hm : (poweredData m d v).Moves s) :
    s = upHome ∨ s = downHome := by
  rcases eq_or hs with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (edge_away.symm.trans hm.2) (by simp)

/-- Only the outside situation is at the edge in `places`. -/
theorem eq_away {s : Sit Unit Room} (hs : s ∈ places)
    (he : (poweredData m d v).base.atEdge s = true) : s = away := by
  rcases eq_or hs with rfl | rfl | rfl
  · exact absurd (moves_up.2.symm.trans he) (by simp)
  · exact absurd (moves_down.2.symm.trans he) (by simp)
  · rfl

/-- The signs of the data. -/
theorem sound (hp : 0 < m.p₀) (hz : 0 < m.ζ) (hr : 0 < m.ωr)
    (hd : ∀ x a, 0 ≤ d x a) (hv : 0 < v) : (poweredData m d v).Sound where
  stateW _ _ := hp.le
  actW _ _ _ := zero_le_one
  unit := hp.le
  zeta := hz
  humans _ := zero_lt_one
  aim _ _ _ _ _ := by
    simpa [poweredData] using (Meas.isProb_pure (0 : ℝ)).1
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

/-- The play stays in the three situations; every waypoint lands at the edge. -/
theorem staysIn : (poweredData m d v).StaysIn places where
  hand s hs μ hμ := absurd ((no_hand hs).symm.trans hμ) (by simp)
  move ix up hs hm a _ m' hm' := by
    rcases eq_moves hs hm with h | h
    · cases h
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
      cases a
      · exact down_mem
      · exact up_mem
    · cases h
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
      cases a
      · exact away_mem
      · exact down_mem
  way ix up hs hm _ y' hy' := by
    rcases eq_moves hs hm with h | h
    · cases h
      simp only [poweredData, poweredHier, poweredModel, waypoints,
        Finset.mem_insert, Finset.mem_singleton] at hy'
      rcases hy' with hy' | hy'
      · have hy2 : y'.2 = Place.edge := congrArg Prod.snd hy'
        rw [hy2]
        exact away_mem
      · have hy2 : y'.2 = Place.edge := congrArg Prod.snd hy'
        rw [hy2]
        exact away_mem
    · cases h
      simp only [poweredData, poweredHier, poweredModel, waypoints,
        Finset.mem_singleton] at hy'
      have hy2 : y'.2 = Place.edge := congrArg Prod.snd hy'
      rw [hy2]
      exact away_mem

/-- Every move takes positive time. -/
theorem timeRuns (hd : ∀ x a, 0 < d x a) : (poweredData m d v).TimeRuns places := by
  intro ix up hs hm a _
  rcases eq_moves hs hm with h | h
  · cases h
    exact Or.inl ⟨(d Place.upper a, EndlessChain.landing Place.upper a), by
      simp [poweredData, poweredHier, poweredModel, Meas.pure], hd Place.upper a⟩
  · cases h
    exact Or.inl ⟨(d Place.lower a, EndlessChain.landing Place.lower a), by
      simp [poweredData, poweredHier, poweredModel, Meas.pure], hd Place.lower a⟩

/-- The robot has an action wherever it chooses. -/
theorem menu {s : Sit Unit Room} (hs : s ∈ places) (hm : (poweredData m d v).Moves s) :
    ((poweredData m d v).base.menuAt s).Nonempty := by
  rcases eq_moves hs hm with h | h <;> cases h <;> exact Finset.univ_nonempty

/-- The aim law is the same point mass for every robot action. -/
theorem noHand : (poweredData m d v).NoHand places := by
  intro ix up hs hm g y hy a ha a' ha'
  simp [poweredData, expFactor]

/-- Different upper-action durations witness that `SameTime` fails. -/
theorem not_sameTime (hd : d Place.upper true ≠ d Place.upper false) :
    ¬(poweredData m d v).SameTime places := by
  intro h
  obtain ⟨t, _, ht⟩ := h (⟨(), Place.upper⟩ : Σ i, Room i) [] up_mem moves_up
  have htrue := ht true (by simp [poweredData, poweredHier, poweredModel])
    (d Place.upper true, EndlessChain.landing Place.upper true)
    (by simp [poweredData, poweredHier, poweredModel, Meas.pure])
  have hfalse := ht false (by simp [poweredData, poweredHier, poweredModel])
    (d Place.upper false, EndlessChain.landing Place.upper false)
    (by simp [poweredData, poweredHier, poweredModel, Meas.pure])
  exact hd (htrue.trans hfalse.symm)

/-! ### Policy-independent goal counts and power -/

/-- The forced goal counts: three upstream, two downstream, and one at the edge. -/
def goalCount (s : Sit Unit Room) : ℝ :=
  match s with
  | [⟨_, Place.upper⟩] => 3
  | [⟨_, Place.lower⟩] => 2
  | _ => 1

/-- Every waypoint has unit weight under every lawful policy. -/
theorem wayTerm_eq_one (hp₀ : 0 < m.p₀) {p : Sit Unit Room → Bool → ℝ}
    (hp : (poweredData m d v).LawsIn places p) {ix : Σ i, Room i} {up : Sit Unit Room}
    (hs : ix :: up ∈ places) (hm : (poweredData m d v).Moves (ix :: up))
    {g : Unit} (y : Option Unit × Room ix.1)
    (hy : y ∈ ((poweredData m d v).base.model ix.1).ways g ix.2) :
    (poweredData m d v).wayTerm p g ix up y = 1 := by
  have hsum : ∑ a ∈ ((poweredData m d v).base.model ix.1).robotMenu ix.2,
      p (ix :: up) a = 1 := by
    have he := (hp (ix :: up) hs hm).2.2
    rwa [Finset.sum_map_toList] at he
  have hweight : ((poweredData m d v).base.model ix.1).wayW g y / m.p₀ = 1 := by
    rcases y with ⟨oa, x⟩
    cases oa <;>
      simp [poweredData, poweredHier, poweredModel, EndlessChain.chainData,
        WayModel.wayW, hp₀.ne']
  have hq : ∑ a ∈ ((poweredData m d v).base.model ix.1).robotMenu ix.2,
      p (ix :: up) a * Meas.expect ((poweredData m d v).aimOf ix.1 g ix.2 y a)
        (expFactor m.ωH) = 1 := by
    calc
      _ = ∑ a ∈ ((poweredData m d v).base.model ix.1).robotMenu ix.2,
          p (ix :: up) a := by
        apply Finset.sum_congr rfl
        intro a ha
        simp [poweredData, expFactor]
      _ = 1 := hsum
  unfold wayTerm
  change termReal m.ζ (((poweredData m d v).base.model ix.1).wayW g y / m.p₀)
    (∑ a ∈ ((poweredData m d v).base.model ix.1).robotMenu ix.2,
      p (ix :: up) a * Meas.expect ((poweredData m d v).aimOf ix.1 g ix.2 y a)
        (expFactor m.ωH)) = 1
  rw [hweight, hq]
  simp [termReal]

/-- The canonical goal counts solve the count recursion for every lawful policy. -/
theorem countsOn_exists (hp₀ : 0 < m.p₀) (p : Sit Unit Room → Bool → ℝ)
    (hp : (poweredData m d v).LawsIn places p) :
    ∃ V, (poweredData m d v).CountsOn places p V := by
  refine ⟨fun _ s => goalCount s, ?_, ?_, ?_, ?_⟩
  · intro g s hs
    rcases eq_or hs with rfl | rfl | rfl <;>
      norm_num [goalCount, upHome, downHome, away,
        EndlessChain.upHome, EndlessChain.downHome, EndlessChain.away]
  · intro g s hs μ hμ
    exact absurd ((no_hand hs).symm.trans hμ) (by simp)
  · intro g s hs hn he
    obtain rfl := eq_away hs he
    rfl
  · intro g ix up hs hm
    have hway := wayTerm_eq_one (m := m) (d := d) (v := v) (g := g) hp₀ hp hs hm
    rcases eq_moves hs hm with h | h
    · cases h
      simp_all [poweredData, poweredHier, poweredModel, waypoints, goalCount,
        upHome, away, EndlessChain.upHome, EndlessChain.away]
      norm_num
    · cases h
      simp_all [poweredData, poweredHier, poweredModel, waypoints, goalCount,
        downHome, away, EndlessChain.downHome, EndlessChain.away]
      norm_num

/-- Every solution of the count recursion has the canonical counts on all three situations. -/
theorem counts_eq_goalCount (hp₀ : 0 < m.p₀) {p : Sit Unit Room → Bool → ℝ}
    (hp : (poweredData m d v).LawsIn places p) {V : Unit → Sit Unit Room → ℝ}
    (h : (poweredData m d v).CountsOn places p V) {s : Sit Unit Room} (hs : s ∈ places) :
    V () s = goalCount s := by
  have haway : V () away = 1 := by
    have he := h.edge () away away_mem (no_hand away_mem) edge_away
    simpa [poweredData] using he
  have hwayUp := wayTerm_eq_one (m := m) (d := d) (v := v) (g := ()) hp₀ hp up_mem moves_up
  have hwayDown := wayTerm_eq_one (m := m) (d := d) (v := v) (g := ()) hp₀ hp down_mem moves_down
  rcases eq_or hs with rfl | rfl | rfl
  · have he := h.move () (⟨(), Place.upper⟩ : Σ i, Room i) [] up_mem moves_up
    simp_all [poweredData, poweredHier, poweredModel, waypoints, upHome, away,
      EndlessChain.upHome, EndlessChain.away, haway]
    norm_num [goalCount]
  · have he := h.move () (⟨(), Place.lower⟩ : Σ i, Room i) [] down_mem moves_down
    simp_all [poweredData, poweredHier, poweredModel, waypoints, downHome, away,
      EndlessChain.downHome, EndlessChain.away, haway]
    norm_num [goalCount]
  · simpa [goalCount, away, EndlessChain.away] using haway

/-- The power of the one human is the level of the weighted goal count. -/
theorem powerOf_eq (hx : m.ξ ≠ 0) (V : Unit → Sit Unit Room → ℝ) (s : Sit Unit Room) :
    (poweredData m d v).powerOf V s = 1 / m.ζ * Real.logb 2 (V () s) := by
  show -(1 / m.ξ) * Real.logb 2 (∑ h : Unit, (1 : ℝ) *
    (2 : ℝ) ^ (-(m.ξ * levelI m.ζ (V h s)))) = _
  rw [Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  show -(1 / m.ξ) * -(m.ξ * (1 / m.ζ * Real.logb 2 (V () s))) = _
  field_simp

end SafeAgents.OpenHier.PoweredChain

/-! ### Backward uniqueness for the powered chain -/

namespace SafeAgents.OpenHier.PoweredChain

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.OpenHier.EndlessRoomDifferent.RoomRoots

variable {m : MetricPar} {d : Place → Bool → ℝ} {v : ℝ}

/-- The present-power multiplier in a move. -/
noncomputable def powerFactor (m : MetricPar) (P : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(m.η * P))

/-- The forced present power upstream and downstream. -/
noncomputable def upperPower (m : MetricPar) : ℝ :=
  1 / m.ζ * Real.logb 2 3

noncomputable def lowerPower (m : MetricPar) : ℝ :=
  1 / m.ζ * Real.logb 2 2

/-- The two fixed present-power multipliers. -/
noncomputable def upperFactor (m : MetricPar) : ℝ := powerFactor m (upperPower m)
noncomputable def lowerFactor (m : MetricPar) : ℝ := powerFactor m (lowerPower m)

theorem powerFactor_pos (m : MetricPar) (P : ℝ) : 0 < powerFactor m P := by
  exact Real.rpow_pos_of_pos two_pos _

theorem upperFactor_pos (m : MetricPar) : 0 < upperFactor m :=
  powerFactor_pos m _

theorem lowerFactor_pos (m : MetricPar) : 0 < lowerFactor m :=
  powerFactor_pos m _

/-- The upstream count forces the upstream power. -/
theorem powerOf_upper (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) {p : Sit Unit Room → Bool → ℝ}
    (hp : (poweredData m d v).LawsIn places p) {V : Unit → Sit Unit Room → ℝ}
    (hV : (poweredData m d v).CountsOn places p V) :
    (poweredData m d v).powerOf V upHome = upperPower m := by
  rw [powerOf_eq hx, counts_eq_goalCount hp₀ hp hV up_mem]
  simp [upperPower, goalCount, upHome, EndlessChain.upHome]

/-- The downstream count forces the downstream power. -/
theorem powerOf_lower (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) {p : Sit Unit Room → Bool → ℝ}
    (hp : (poweredData m d v).LawsIn places p) {V : Unit → Sit Unit Room → ℝ}
    (hV : (poweredData m d v).CountsOn places p V) :
    (poweredData m d v).powerOf V downHome = lowerPower m := by
  rw [powerOf_eq hx, counts_eq_goalCount hp₀ hp hV down_mem]
  simp [lowerPower, goalCount, downHome, EndlessChain.downHome]

/-- The upstream move contribution, before using the forced count. -/
theorem lowAfter_upper (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ) (a : Bool) :
    (poweredData m d v).lowAfter V W (⟨(), Place.upper⟩ : Σ i, Room i) [] a =
      (2 : ℝ) ^ (-(m.η * (poweredData m d v).powerOf V upHome)) *
        stayExp m.ωr (d Place.upper a) +
      expFactor m.ωr (d Place.upper a) *
        W [⟨(), EndlessChain.landing Place.upper a⟩] := by
  exact Meas.expect_pure _ _

/-- The downstream move contribution, before using the forced count. -/
theorem lowAfter_lower (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ) (a : Bool) :
    (poweredData m d v).lowAfter V W (⟨(), Place.lower⟩ : Σ i, Room i) [] a =
      (2 : ℝ) ^ (-(m.η * (poweredData m d v).powerOf V downHome)) *
        stayExp m.ωr (d Place.lower a) +
      expFactor m.ωr (d Place.lower a) *
        W [⟨(), EndlessChain.landing Place.lower a⟩] := by
  exact Meas.expect_pure _ _

/-- The upstream contribution with its forced power factor. -/
theorem lowAfter_upper_of_counts (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    {p : Sit Unit Room → Bool → ℝ} (hp : (poweredData m d v).LawsIn places p)
    {V : Unit → Sit Unit Room → ℝ} (hV : (poweredData m d v).CountsOn places p V)
    (W : Sit Unit Room → ℝ) (a : Bool) :
    (poweredData m d v).lowAfter V W (⟨(), Place.upper⟩ : Σ i, Room i) [] a =
      upperFactor m * stayExp m.ωr (d Place.upper a) +
        expFactor m.ωr (d Place.upper a) *
          W [⟨(), EndlessChain.landing Place.upper a⟩] := by
  rw [lowAfter_upper, powerOf_upper hx hp₀ hp hV]
  rfl

/-- The downstream contribution with its forced power factor. -/
theorem lowAfter_lower_of_counts (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    {p : Sit Unit Room → Bool → ℝ} (hp : (poweredData m d v).LawsIn places p)
    {V : Unit → Sit Unit Room → ℝ} (hV : (poweredData m d v).CountsOn places p V)
    (W : Sit Unit Room → ℝ) (a : Bool) :
    (poweredData m d v).lowAfter V W (⟨(), Place.lower⟩ : Σ i, Room i) [] a =
      lowerFactor m * stayExp m.ωr (d Place.lower a) +
        expFactor m.ωr (d Place.lower a) *
          W [⟨(), EndlessChain.landing Place.lower a⟩] := by
  rw [lowAfter_lower, powerOf_lower hx hp₀ hp hV]
  rfl

/-- The value after an upstream action. -/
theorem after_upper (W : Sit Unit Room → ℝ) (a : Bool) :
    (poweredData m d v).after W upHome a =
      W [⟨(), EndlessChain.landing Place.upper a⟩] := by
  exact Meas.expect_pure _ _

/-- The value after a downstream action. -/
theorem after_lower (W : Sit Unit Room → ℝ) (a : Bool) :
    (poweredData m d v).after W downHome a =
      W [⟨(), EndlessChain.landing Place.lower a⟩] := by
  exact Meas.expect_pure _ _

/-- The upstream rule is inverse-value weighting of its two landing values. -/
theorem rule_upper {W : Sit Unit Room → ℝ} (h1 : 0 < W upHome) (h2 : 0 < W downHome)
    (a : Bool) :
    (poweredData m d v).ruleOf W upHome a =
      W [⟨(), EndlessChain.landing Place.upper a⟩] ^ (-(m.β / m.η)) /
        (W upHome ^ (-(m.β / m.η)) + W downHome ^ (-(m.β / m.η))) := by
  have hpos : ∀ a ∈ (Finset.univ : Finset Bool), 0 < (poweredData m d v).after W upHome a := by
    intro a _
    rw [after_upper]
    cases a
    · exact h2
    · exact h1
  refine (softRule_levelL m.β m.η hpos (Finset.mem_univ a)).trans ?_
  rw [Fintype.sum_bool, after_upper, after_upper, after_upper]
  rfl

/-- The downstream rule is inverse-value weighting of its two landing values. -/
theorem rule_lower {W : Sit Unit Room → ℝ} (h1 : 0 < W downHome) (h2 : 0 < W away)
    (a : Bool) :
    (poweredData m d v).ruleOf W downHome a =
      W [⟨(), EndlessChain.landing Place.lower a⟩] ^ (-(m.β / m.η)) /
        (W downHome ^ (-(m.β / m.η)) + W away ^ (-(m.β / m.η))) := by
  have hpos : ∀ a ∈ (Finset.univ : Finset Bool), 0 < (poweredData m d v).after W downHome a := by
    intro a _
    rw [after_lower]
    cases a
    · exact h2
    · exact h1
  refine (softRule_levelL m.β m.η hpos (Finset.mem_univ a)).trans ?_
  rw [Fintype.sum_bool, after_lower, after_lower, after_lower]
  rfl

/-- The upstream probabilities in terms of the ratio of current to downstream value. -/
theorem rule_upper_ratio {W : Sit Unit Room → ℝ} (h1 : 0 < W upHome) (h2 : 0 < W downHome) :
    (poweredData m d v).ruleOf W upHome true =
        1 / (1 + (W upHome / W downHome) ^ (m.β / m.η)) ∧
      (poweredData m d v).ruleOf W upHome false =
        (W upHome / W downHome) ^ (m.β / m.η) /
          (1 + (W upHome / W downHome) ^ (m.β / m.η)) := by
  constructor
  · rw [rule_upper h1 h2 true]
    exact (EndlessChain.rule_ratio (b := m.β / m.η) h1 h2).1
  · rw [rule_upper h1 h2 false]
    exact (EndlessChain.rule_ratio (b := m.β / m.η) h1 h2).2

/-- The downstream probabilities in terms of the ratio of current to edge value. -/
theorem rule_lower_ratio {W : Sit Unit Room → ℝ} (h1 : 0 < W downHome) (h2 : 0 < W away) :
    (poweredData m d v).ruleOf W downHome true =
        1 / (1 + (W downHome / W away) ^ (m.β / m.η)) ∧
      (poweredData m d v).ruleOf W downHome false =
        (W downHome / W away) ^ (m.β / m.η) /
          (1 + (W downHome / W away) ^ (m.β / m.η)) := by
  constructor
  · rw [rule_lower h1 h2 true]
    exact (EndlessChain.rule_ratio (b := m.β / m.η) h1 h2).1
  · rw [rule_lower h1 h2 false]
    exact (EndlessChain.rule_ratio (b := m.β / m.η) h1 h2).2

end SafeAgents.OpenHier.PoweredChain
