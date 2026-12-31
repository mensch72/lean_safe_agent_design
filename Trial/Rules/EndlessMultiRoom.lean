import Trial.Rules.EndlessRoomUnique

/-!
# A no-waypoint room with finitely many leave actions

`none` is the stay action and `some i`, for `i : Fin n`, is the `i`th leave action.  Every leave
action lands at the same edge, but its duration may be different.  The steady equation is the
original room equation with its three coefficients divided by `n`; the leave coefficient is the
sum of the individual leave contributions.
-/

namespace SafeAgents.OpenHier.EndlessMultiRoom

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.OpenHier.EndlessRoomDifferent.RoomRoots

/-- The two states are the room and its edge. -/
abbrev Room (_ : Unit) : Type := Bool

/-- One stay action and `n` leave actions. -/
abbrev Action (n : ℕ) := Option (Fin n)

/-- The landing state of an action. -/
def landing {n : ℕ} : Action n → Bool
  | none => true
  | some _ => false

/-- A room with action-dependent durations and finitely many leave actions. -/
noncomputable def multiRoom (n : ℕ) (d : Action n → ℝ) :
    WayModel ℝ ℝ Unit Unit (Action n) Bool where
  terminal x := !x
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf _ a := Meas.pure (d a, landing a)
  rank x := if x then 1 else 0

/-- The hierarchy with this one model. -/
noncomputable def oneModel (n : ℕ) (d : Action n → ℝ) :
    Hierarchy ℝ ℝ Unit Unit (Action n) Unit Room where
  model _ := multiRoom n d
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- Metric and rule data, with unit goal count and value `v` at the edge. -/
noncomputable def multiData (m : MetricPar) {n : ℕ} (d : Action n → ℝ) (v : ℝ) :
    OpenHier Unit Unit (Action n) Unit Room where
  base := oneModel n d
  aimOf _ _ _ _ _ := 0
  par := m
  edgeV _ _ := 1
  edgeVL _ := v

/-- The situation in the room. -/
def home : Sit Unit Room := [⟨(), true⟩]

/-- The situation outside. -/
def away : Sit Unit Room := [⟨(), false⟩]

/-- The two recurrent situations. -/
def places : Finset (Sit Unit Room) := {home, away}

/-- A function with value `w` in the room and `o` elsewhere. -/
def vals (o w : ℝ) : Sit Unit Room → ℝ
  | [⟨_, true⟩] => w
  | _ => o

/-- The room situation belongs to `places`. -/
theorem home_mem : home ∈ places := Finset.mem_insert_self _ _

/-- The outside situation belongs to `places`. -/
theorem away_mem : away ∈ places := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- A member of `places` is one of the two named situations. -/
theorem eq_or {s : Sit Unit Room} (hs : s ∈ places) : s = home ∨ s = away :=
  (Finset.mem_insert.1 hs).imp id Finset.mem_singleton.1

/-- Both canonical values are positive when their two arguments are positive. -/
theorem vals_pos {o w : ℝ} (h1 : 0 < o) (h2 : 0 < w) (s : Sit Unit Room) : 0 < vals o w s := by
  unfold vals
  split
  · exact h2
  · exact h1

variable {n : ℕ} {m : MetricPar} {d : Action n → ℝ} {v : ℝ}

/-- No hand-over is due in a singleton situation. -/
theorem hand_none (x : Bool) : (oneModel n d).hand [(⟨(), x⟩ : Σ i, Room i)] = none := by
  cases x <;> simp [hand, enterStep, exitStep, oneModel, multiRoom]

/-- In a longer chain the edge is handed over to the model above. -/
theorem hand_end (j : Σ i, Room i) (up : Sit Unit Room) :
    (oneModel n d).hand ((⟨(), false⟩ : Σ i, Room i) :: j :: up) =
      some (Meas.pure ((⟨(), false⟩ : Σ i, Room i) :: up)) := by
  simp [hand, exitStep, oneModel, multiRoom, Meas.map, Meas.pure]

/-- A hand-over is due only at the edge in a longer chain. -/
theorem of_hand {s : Sit Unit Room} {μ : Meas ℝ (Sit Unit Room)}
    (h : (oneModel n d).hand s = some μ) :
    ∃ j up, s = (⟨(), false⟩ : Σ i, Room i) :: j :: up ∧
      μ = Meas.pure ((⟨(), false⟩ : Σ i, Room i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] => exact absurd ((hand_none x).symm.trans h) (by simp)
  | ⟨_, true⟩ :: j :: up => exact absurd h (by simp [hand, enterStep, oneModel, multiRoom])
  | ⟨_, false⟩ :: j :: up =>
    exact ⟨j, up, rfl, (Option.some.inj ((hand_end j up).symm.trans h)).symm⟩

/-- Hand-overs lower the rank. -/
theorem handLaw : (oneModel n d).HandLaw := by
  intro s μ hμ s' hs'
  obtain ⟨j, up, rfl, rfl⟩ := of_hand hμ
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
  exact Nat.lt_succ_self _

/-- The robot chooses in the room. -/
theorem moves_home : (multiData m d v).Moves home :=
  ⟨hand_none true, by simp [multiData, home, atEdge, oneModel, multiRoom]⟩

/-- Outside is the edge. -/
theorem edge_away : (multiData m d v).base.atEdge away = true := by
  simp [multiData, away, atEdge, oneModel, multiRoom]

/-- No hand-over is due in either recurrent situation. -/
theorem no_hand {s : Sit Unit Room} (hs : s ∈ places) :
    (multiData m d v).base.hand s = none := by
  rcases eq_or hs with rfl | rfl
  · exact hand_none true
  · exact hand_none false

/-- A situation of `places` where the robot chooses is the room. -/
theorem eq_home {s : Sit Unit Room} (hs : s ∈ places) (hm : (multiData m d v).Moves s) :
    s = home := by
  rcases eq_or hs with rfl | rfl
  · rfl
  · exact absurd (edge_away.symm.trans hm.2) (by simp)

/-- A situation of `places` at the edge is outside. -/
theorem eq_away {s : Sit Unit Room} (hs : s ∈ places)
    (he : (multiData m d v).base.atEdge s = true) : s = away := by
  rcases eq_or hs with rfl | rfl
  · exact absurd (moves_home.2.symm.trans he) (by simp)
  · rfl

/-- The signs of the data. -/
theorem sound (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hr : 0 < m.ωr)
    (hd : ∀ a, 0 ≤ d a) (hv : 0 < v) : (multiData m d v).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := hp
  zeta := hz
  humans _ := zero_lt_one
  aim _ _ _ _ _ := le_rfl
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ _ _ a _ m' hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact hd a
  handed s μ hμ := by
    obtain ⟨j, up, rfl, rfl⟩ := of_hand hμ
    exact Meas.isProb_pure _
  rate := hr
  one_le_edge _ _ := le_rfl
  edge_pos _ := hv

/-- The play does not leave the two situations. -/
theorem staysIn : (multiData m d v).StaysIn places where
  hand s hs μ hμ := absurd ((no_hand hs).symm.trans hμ) (by simp)
  move ix up hs hm a _ m' hm' := by
    cases eq_home hs hm
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
    cases a with
    | none => simp [places, home, landing]
    | some i => simp [places, away, landing]
  way ix up hs hm _ y' hy' := absurd hy' (Finset.notMem_empty _)

/-- Every move takes positive time. -/
theorem timeRuns (hd : ∀ a, 0 < d a) : (multiData m d v).TimeRuns places := by
  intro ix up hs hm a _
  cases eq_home hs hm
  exact Or.inl ⟨(d a, landing a), by
    simp [multiData, oneModel, multiRoom, Meas.pure], hd a⟩

/-- The robot has an action wherever it chooses. -/
theorem menu {s : Sit Unit Room} (hs : s ∈ places) (hm : (multiData m d v).Moves s) :
    ((multiData m d v).base.menuAt s).Nonempty := by
  cases eq_home hs hm
  exact Finset.univ_nonempty

/-- With no waypoints, the robot has no hand in what a human can reach. -/
theorem noHand_empty : (multiData m d v).NoHand places := by
  intro ix up hs hm g z hz
  exact absurd hz (Finset.notMem_empty _)

/-- Unit counts solve the count recursion for every policy. -/
theorem countsOne (p : Sit Unit Room → Action n → ℝ) :
    (multiData m d v).CountsOn places p (fun _ _ => 1) := by
  refine ⟨fun _ _ _ => le_rfl, ?_, ?_, ?_⟩
  · intro _ s hs μ hμ
    exact absurd ((no_hand hs).symm.trans hμ) (by simp)
  · intro _ s hs _ he
    obtain rfl := eq_away hs he
    rfl
  · intro _ ix up hs hm
    cases eq_home hs hm
    simp [multiData, oneModel, multiRoom, home]

/-- Goal counts exist for every law. -/
theorem countsOn_exists (p : Sit Unit Room → Action n → ℝ)
    (_hp : (multiData m d v).LawsIn places p) :
    ∃ V, (multiData m d v).CountsOn places p V :=
  ⟨fun _ _ => 1, countsOne p⟩

/-- Every solution of the count recursion is one on the recurrent situations. -/
theorem counts_eq_one {p : Sit Unit Room → Action n → ℝ} {V : Unit → Sit Unit Room → ℝ}
    (h : (multiData m d v).CountsOn places p V) {s : Sit Unit Room} (hs : s ∈ places) :
    V () s = 1 := by
  rcases eq_or hs with rfl | rfl
  · have e := h.move () (⟨(), true⟩ : Σ i, Room i) [] home_mem moves_home
    simpa [multiData, oneModel, multiRoom, home] using e
  · have e := h.edge () away away_mem (no_hand away_mem) edge_away
    simpa [multiData] using e

/-- The power of the one human is the level of the weighted goal count. -/
theorem powerOf_eq (hx : m.ξ ≠ 0) (V : Unit → Sit Unit Room → ℝ) (s : Sit Unit Room) :
    (multiData m d v).powerOf V s = 1 / m.ζ * Real.logb 2 (V () s) := by
  show -(1 / m.ξ) * Real.logb 2 (∑ h : Unit, (1 : ℝ) *
    (2 : ℝ) ^ (-(m.ξ * levelI m.ζ (V h s)))) = _
  rw [Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  show -(1 / m.ξ) * -(m.ξ * (1 / m.ζ * Real.logb 2 (V () s))) = _
  field_simp

/-- After an action the value is that of its landing. -/
theorem after_home (W : Sit Unit Room → ℝ) (a : Action n) :
    (multiData m d v).after W home a = W [⟨(), landing a⟩] :=
  Meas.expect_pure _ _

/-- What a move adds, with the discounted value of its landing. -/
theorem lowAfter_home (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ) (a : Action n) :
    (multiData m d v).lowAfter V W (⟨(), true⟩ : Σ i, Room i) [] a =
      (2 : ℝ) ^ (-(m.η * (multiData m d v).powerOf V home)) * stayExp m.ωr (d a) +
        expFactor m.ωr (d a) * W [⟨(), landing a⟩] :=
  Meas.expect_pure _ _

/-- A move with unit goal count has no separate power term. -/
theorem lowAfter_home_of_count (hx : m.ξ ≠ 0) {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} {a : Action n} (hV : V () home = 1) :
    (multiData m d v).lowAfter V W (⟨(), true⟩ : Σ i, Room i) [] a =
      stayExp m.ωr (d a) + expFactor m.ωr (d a) * W [⟨(), landing a⟩] := by
  rw [lowAfter_home, powerOf_eq hx, hV]
  simp

/-- The sum of the value recursions over all actions. -/
noncomputable def lowStepMulti (n : ℕ) (m : MetricPar) (d : Action n → ℝ) (v : ℝ)
    (p : Sit Unit Room → Action n → ℝ) (V : Unit → Sit Unit Room → ℝ)
    (W : Sit Unit Room → ℝ) : ℝ :=
  ∑ a : Action n, p home a *
    (multiData m d v).lowAfter V W (⟨(), true⟩ : Σ i, Room i) [] a

/-- The value recursion of a steady policy. -/
theorem steady_home {p : Sit Unit Room → Action n → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (h : (multiData m d v).Steady places p V W) :
    W home = lowStepMulti n m d v p V W := by
  have e := h.lows.move (⟨(), true⟩ : Σ i, Room i) [] home_mem moves_home
  simpa [lowStepMulti, multiData, oneModel, multiRoom, home] using e

/-- The explicit stay-plus-leaves form of the value recursion when the count is one. -/
theorem lowStepMulti_eq_of_count (hx : m.ξ ≠ 0) (p : Sit Unit Room → Action n → ℝ)
    (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ) (hV : V () home = 1) :
    lowStepMulti n m d v p V W =
      p home none * (stayExp m.ωr (d none) + expFactor m.ωr (d none) * W home) +
        ∑ i : Fin n, p home (some i) *
          (stayExp m.ωr (d (some i)) + expFactor m.ωr (d (some i)) * W away) := by
  unfold lowStepMulti
  simp_rw [lowAfter_home_of_count hx hV]
  rw [Fintype.sum_option]
  simp [landing, home, away]

/-- The canonical no-waypoint value recursion. -/
theorem lowStepMulti_noWays (hx : m.ξ ≠ 0) (p : Sit Unit Room → Action n → ℝ) (w : ℝ) :
    lowStepMulti n m d v p (fun _ => vals 1 1) (vals v w) =
      p home none * (stayExp m.ωr (d none) + expFactor m.ωr (d none) * w) +
        ∑ i : Fin n, p home (some i) *
          (stayExp m.ωr (d (some i)) + expFactor m.ωr (d (some i)) * v) := by
  rw [lowStepMulti_eq_of_count hx p (fun _ => vals 1 1) (vals v w) (by simp [home, vals])]
  simp [home, away, vals]

/-- The canonical unit count function is definitionally one after simplification. -/
theorem vals_one (s : Sit Unit Room) : vals 1 1 s = 1 := by
  unfold vals
  split <;> rfl

/-- A consistent policy from its canonical value recursion and rule equation. -/
theorem steady_mk_noWays (hv : 0 < v) {p : Sit Unit Room → Action n → ℝ} {w : ℝ}
    (hw : 0 < w) (e2 : w = lowStepMulti n m d v p (fun _ => vals 1 1) (vals v w))
    (e3 : ∀ a, p home a = (multiData m d v).ruleOf (vals v w) home a) :
    (multiData m d v).Steady places p (fun _ => vals 1 1) (vals v w) where
  counts := by
    have hV : (fun _ : Unit => vals 1 1) = (fun _ _ => (1 : ℝ)) := by
      funext h s
      exact vals_one s
    rw [hV]
    exact countsOne p
  lows := ⟨fun s _ => vals_pos hv hw s,
    fun s hs μ hμ => absurd ((no_hand hs).symm.trans hμ) (by simp),
    fun s hs _ he' => by
      obtain rfl := eq_away hs he'
      rfl,
    fun ix up hs hm => by
      cases eq_home hs hm
      simpa [lowStepMulti, multiData, oneModel, multiRoom, home, vals] using e2⟩
  rule s hs hm a := by
    cases eq_home hs hm
    exact e3 a

/-! ### The rule and its scalar equation -/

/-- The sum of a power of the landing values over all actions. -/
theorem sum_landing_pow (W : Sit Unit Room → ℝ) (b : ℝ) :
    (∑ a : Action n, W [⟨(), landing a⟩] ^ b) =
      W home ^ b + (n : ℝ) * W away ^ b := by
  rw [Fintype.sum_option]
  simp [landing, home, away, nsmul_eq_mul]

/-- The multi-action rule is inverse-value weighting of the landing values. -/
theorem rule_home {W : Sit Unit Room → ℝ} (h1 : 0 < W home) (h2 : 0 < W away)
    (a : Action n) :
    (multiData m d v).ruleOf W home a = W [⟨(), landing a⟩] ^ (-(m.β / m.η)) /
      (W home ^ (-(m.β / m.η)) + (n : ℝ) * W away ^ (-(m.β / m.η))) := by
  have hpos : ∀ a ∈ (Finset.univ : Finset (Action n)),
      0 < (multiData m d v).after W home a := by
    intro a _
    rw [after_home]
    cases a with
    | none => simpa [landing, home] using h1
    | some i => simpa [landing, away] using h2
  refine (softRule_levelL m.β m.η hpos (Finset.mem_univ a)).trans ?_
  simp_rw [after_home]
  rw [sum_landing_pow]

/-- The two rule probabilities in terms of the ratio `u = w / v` and the number of leaves. -/
theorem multi_rule_ratio_algebra {n : ℕ} (hn : 0 < n) {b u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u * v) ^ (-b) / ((u * v) ^ (-b) + (n : ℝ) * v ^ (-b)) =
        1 / (1 + (n : ℝ) * u ^ b) ∧
      v ^ (-b) / ((u * v) ^ (-b) + (n : ℝ) * v ^ (-b)) =
        u ^ b / (1 + (n : ℝ) * u ^ b) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hub : 0 < u ^ b := Real.rpow_pos_of_pos hu _
  have hvb : 0 < v ^ (-b) := Real.rpow_pos_of_pos hv _
  have hneg : u ^ (-b) = (u ^ b)⁻¹ := by rw [Real.rpow_neg hu.le]
  have hden : 0 < 1 + (n : ℝ) * u ^ b := by positivity
  have hleft : 0 < (u ^ b)⁻¹ * v ^ (-b) + (n : ℝ) * v ^ (-b) := by positivity
  rw [Real.mul_rpow hu.le hv.le, hneg]
  constructor <;>
    field_simp [hub.ne', hvb.ne', hden.ne', hleft.ne'] <;> ring

/-- The canonical multi-action rule probabilities. -/
theorem rule_home_ratio {u v : ℝ} (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) :
    (multiData m d v).ruleOf (vals v (u * v)) home none =
        1 / (1 + (n : ℝ) * u ^ (m.β / m.η)) ∧
      ∀ i : Fin n, (multiData m d v).ruleOf (vals v (u * v)) home (some i) =
        u ^ (m.β / m.η) / (1 + (n : ℝ) * u ^ (m.β / m.η)) := by
  have h1 : 0 < vals v (u * v) home := by
    simpa [home, vals] using mul_pos hu hv
  have h2 : 0 < vals v (u * v) away := by
    simpa [away, vals] using hv
  obtain ⟨hstay, hleave⟩ := multi_rule_ratio_algebra (n := n) hn
    (b := m.β / m.η) hu hv
  constructor
  · rw [rule_home h1 h2 none]
    simpa [home, away, vals, landing] using hstay
  · intro i
    rw [rule_home h1 h2 (some i)]
    simpa [home, away, vals, landing] using hleave

/-- The linear coefficient, after dividing the unnormalised equation by `n`. -/
noncomputable def multiA (n : ℕ) (m : MetricPar) (d : Action n → ℝ) : ℝ :=
  (1 - expFactor m.ωr (d none)) / (n : ℝ)

/-- The constant coefficient, after dividing the unnormalised equation by `n`. -/
noncomputable def multiC (n : ℕ) (m : MetricPar) (d : Action n → ℝ) (v : ℝ) : ℝ :=
  stayExp m.ωr (d none) / ((n : ℝ) * v)

/-- The summed leave coefficient, after dividing the unnormalised equation by `n`. -/
noncomputable def multiD (n : ℕ) (m : MetricPar) (d : Action n → ℝ) (v : ℝ) : ℝ :=
  (∑ i : Fin n, (stayExp m.ωr (d (some i)) + v * expFactor m.ωr (d (some i)))) /
    ((n : ℝ) * v)

/-- The canonical value step with the rule probabilities written in terms of `u`. -/
noncomputable def multiStep (n : ℕ) (m : MetricPar) (d : Action n → ℝ) (v u : ℝ) : ℝ :=
  (1 / (1 + (n : ℝ) * u ^ (m.β / m.η))) *
      (stayExp m.ωr (d none) + expFactor m.ωr (d none) * (u * v)) +
    (u ^ (m.β / m.η) / (1 + (n : ℝ) * u ^ (m.β / m.η))) *
      ∑ i : Fin n, (stayExp m.ωr (d (some i)) + expFactor m.ωr (d (some i)) * v)

/-- The multi-action steady step is exactly the original room equation with scaled coefficients. -/
theorem multi_roomEquation_iff_step {u v : ℝ} (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) :
    roomEquation (m.β / m.η) (multiA n m d) (multiC n m d v) (multiD n m d v) u = 0 ↔
      u * v = multiStep n m d v u := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hub : 0 < u ^ (m.β / m.η) := Real.rpow_pos_of_pos hu _
  have hden : 1 + (n : ℝ) * u ^ (m.β / m.η) ≠ 0 := by positivity
  have hpow : u ^ (m.β / m.η + 1) = u ^ (m.β / m.η) * u := by
    rw [Real.rpow_add hu, Real.rpow_one]
  constructor
  · intro hroot
    unfold roomEquation multiA multiC multiD at hroot
    rw [hpow] at hroot
    unfold multiStep
    field_simp [hv.ne', hnR.ne', hden] at hroot ⊢
    linear_combination hroot
  · intro hstep
    unfold multiStep at hstep
    unfold roomEquation multiA multiC multiD
    rw [hpow]
    field_simp [hv.ne', hnR.ne', hden] at hstep ⊢
    linear_combination hstep

/-- A positive root gives a canonical consistent multi-action policy. -/
theorem steady_of_roomEquation (hx : m.ξ ≠ 0) (hn : 0 < n) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (hroot : roomEquation (m.β / m.η) (multiA n m d) (multiC n m d v)
      (multiD n m d v) u = 0) :
    (multiData m d v).Steady places
      ((multiData m d v).ruleOf (vals v (u * v)))
      (fun _ => vals 1 1) (vals v (u * v)) := by
  refine steady_mk_noWays (m := m) (d := d) (v := v) hv (mul_pos hu hv) ?_
    (fun _ => rfl)
  rw [lowStepMulti_noWays hx]
  obtain ⟨ht, hf⟩ := rule_home_ratio (m := m) (d := d) (v := v) hn hu hv
  rw [ht]
  simp_rw [hf]
  rw [← Finset.mul_sum]
  exact (multi_roomEquation_iff_step (m := m) (d := d) hn hu hv).mp hroot

/-- Every canonical steady policy gives a root of the scaled room equation. -/
theorem roomEquation_of_steady (hx : m.ξ ≠ 0) (hn : 0 < n) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) {p : Sit Unit Room → Action n → ℝ}
    (h : (multiData m d v).Steady places p (fun _ => vals 1 1) (vals v (u * v))) :
    roomEquation (m.β / m.η) (multiA n m d) (multiC n m d v) (multiD n m d v) u = 0 := by
  apply (multi_roomEquation_iff_step (m := m) (d := d) hn hu hv).mpr
  have e : u * v = lowStepMulti n m d v p (fun _ => vals 1 1) (vals v (u * v)) := by
    simpa [home, vals] using (steady_home h)
  rw [lowStepMulti_noWays hx] at e
  obtain ⟨hrT, hrF⟩ := rule_home_ratio (m := m) (d := d) (v := v) hn hu hv
  have ht := (h.rule home home_mem moves_home none).trans hrT
  have hf (i : Fin n) := (h.rule home home_mem moves_home (some i)).trans (hrF i)
  rw [ht] at e
  simp_rw [hf] at e
  rw [← Finset.mul_sum] at e
  exact e

/-! ### Arbitrary steady solutions and uniqueness of the root -/

/-- The count at home is one for every steady solution. -/
theorem counts_home_of_steady {p : Sit Unit Room → Action n → ℝ}
    {V : Unit → Sit Unit Room → ℝ} {W : Sit Unit Room → ℝ}
    (h : (multiData m d v).Steady places p V W) : V () home = 1 :=
  counts_eq_one h.counts home_mem

/-- The edge value at `away` is `v` for every steady solution. -/
theorem value_away_of_steady {p : Sit Unit Room → Action n → ℝ}
    {V : Unit → Sit Unit Room → ℝ} {W : Sit Unit Room → ℝ}
    (h : (multiData m d v).Steady places p V W) : W away = v :=
  h.lows.edge away away_mem (no_hand away_mem) edge_away

/-- On the recurrent situations, an arbitrary steady value function is canonical. -/
theorem values_eq_vals_of_steady {p : Sit Unit Room → Action n → ℝ}
    {V : Unit → Sit Unit Room → ℝ} {W : Sit Unit Room → ℝ}
    (h : (multiData m d v).Steady places p V W) :
    ∀ s ∈ places, W s = vals v (W home) s := by
  intro s hs
  rcases eq_or hs with rfl | rfl
  · rfl
  · exact value_away_of_steady h

/-- The outside value is positive for every steady solution. -/
theorem edge_pos_of_steady {p : Sit Unit Room → Action n → ℝ}
    {V : Unit → Sit Unit Room → ℝ} {W : Sit Unit Room → ℝ}
    (h : (multiData m d v).Steady places p V W) : 0 < v := by
  rw [← value_away_of_steady h]
  exact h.lows.pos away away_mem

/-- An arbitrary steady solution has the same policy and recurrent values as a canonical one. -/
theorem steady_canonical_of_steady (hx : m.ξ ≠ 0) {p : Sit Unit Room → Action n → ℝ}
    {V : Unit → Sit Unit Room → ℝ} {W : Sit Unit Room → ℝ}
    (h : (multiData m d v).Steady places p V W) :
    (multiData m d v).Steady places p (fun _ => vals 1 1) (vals v (W home)) := by
  have hv : 0 < v := edge_pos_of_steady h
  have hV : V () home = 1 := counts_home_of_steady h
  refine steady_mk_noWays (m := m) (d := d) (v := v) hv
    (h.lows.pos home home_mem) ?_ ?_
  · have e := steady_home h
    rw [lowStepMulti_eq_of_count hx p V W hV] at e
    rw [lowStepMulti_eq_of_count hx p (fun _ => vals 1 1) (vals v (W home))
      (by simp [home, vals])]
    rw [value_away_of_steady h] at e
    simpa [home, away, vals] using e
  · intro a
    refine (h.rule home home_mem moves_home a).trans ?_
    exact ruleOf_congr staysIn (values_eq_vals_of_steady h) home_mem moves_home a

/-- Every steady solution gives a root for its home/outside ratio. -/
theorem roomEquation_of_steady_on (hx : m.ξ ≠ 0) (hn : 0 < n)
    {p : Sit Unit Room → Action n → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (h : (multiData m d v).Steady places p V W) :
    roomEquation (m.β / m.η) (multiA n m d) (multiC n m d v) (multiD n m d v)
      (W home / v) = 0 := by
  have hv : 0 < v := edge_pos_of_steady h
  have hu : 0 < W home / v := div_pos (h.lows.pos home home_mem) hv
  have hmul : W home / v * v = W home := by field_simp [hv.ne']
  have hc : (multiData m d v).Steady places p (fun _ => vals 1 1)
      (vals v ((W home / v) * v)) := by
    rw [hmul]
    exact steady_canonical_of_steady hx h
  exact roomEquation_of_steady (m := m) (d := d) (v := v) hx hn hu hv hc

/-- Every steady solution gives a root of the normalized scaled equation. -/
theorem normalizedRoomEquation_of_steady_on (hx : m.ξ ≠ 0) (hn : 0 < n)
    {p : Sit Unit Room → Action n → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (h : (multiData m d v).Steady places p V W) :
    normalizedRoomEquation (m.β / m.η) (multiA n m d) (multiC n m d v)
      (multiD n m d v) (W home / v) = 0 := by
  have hv : 0 < v := edge_pos_of_steady h
  have hu : 0 < W home / v := div_pos (h.lows.pos home home_mem) hv
  have e := roomEquation_of_steady_on (m := m) (d := d) (v := v) hx hn h
  rw [roomEquation_eq_mul_normalized hu] at e
  exact (mul_eq_zero.mp e).resolve_left (Real.rpow_pos_of_pos hu _).ne'

/-! ### Positive roots and exactly one steady policy -/

/-- The scaled linear coefficient is nonnegative for positive discounting and durations. -/
theorem multiA_nonneg (hn : 0 < n) (hr : 0 < m.ωr) (hd : ∀ a, 0 ≤ d a) :
    0 ≤ multiA n m d := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold multiA
  exact div_nonneg (sub_nonneg.2 (expFactor_le_one hr.le (hd none))) hnR.le

/-- The scaled constant coefficient is positive. -/
theorem multiC_pos (hn : 0 < n) (hr : 0 < m.ωr) (hd : 0 < d none) (hv : 0 < v) :
    0 < multiC n m d v := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold multiC
  apply div_pos _ (mul_pos hnR hv)
  unfold stayExp
  apply div_pos _ hr
  apply sub_pos.2
  rw [expFactor, Real.exp_lt_one_iff]
  have e : 0 < m.ωr * d none := mul_pos hr hd
  linarith

/-- A positive root of the scaled unnormalised equation is a normalized root. -/
theorem normalized_of_multiRoomEquation {u : ℝ} (hu : 0 < u)
    (h : roomEquation (m.β / m.η) (multiA n m d) (multiC n m d v)
      (multiD n m d v) u = 0) :
    normalizedRoomEquation (m.β / m.η) (multiA n m d) (multiC n m d v)
      (multiD n m d v) u = 0 := by
  have e := roomEquation_eq_mul_normalized
    (b := m.β / m.η) (A := multiA n m d) (C := multiC n m d v)
    (D := multiD n m d v) hu
  rw [h] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (Real.rpow_pos_of_pos hu _).ne'

/-- Two positive ratios satisfying the scaled room equation coincide. -/
theorem multiRoom_ratio_unique (hβ0 : 0 ≤ m.β) (hβη : m.β ≤ m.η) (hη : 0 < m.η)
    (hn : 0 < n) (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) {u u' v : ℝ}
    (hu : 0 < u) (hu' : 0 < u') (hv : 0 < v)
    (hroot : roomEquation (m.β / m.η) (multiA n m d) (multiC n m d v)
      (multiD n m d v) u = 0)
    (hroot' : roomEquation (m.β / m.η) (multiA n m d) (multiC n m d v)
      (multiD n m d v) u' = 0) : u = u' := by
  have hb0 : 0 ≤ m.β / m.η := div_nonneg hβ0 hη.le
  have hb1 : m.β / m.η ≤ 1 := (div_le_one hη).2 hβη
  have hA : 0 ≤ multiA n m d := multiA_nonneg hn hr (fun a => (hd a).le)
  have hC : 0 < multiC n m d v := multiC_pos hn hr (hd none) hv
  exact normalizedRoomEquation_root_unique hb0 hb1 hA hC hu hu'
    (normalized_of_multiRoomEquation hu hroot) (normalized_of_multiRoomEquation hu' hroot')

/-- For `0 < β ≤ η`, the scaled room equation has a positive root. -/
theorem multiRoomEquation_exists_root (hβ : 0 < m.β) (hβη : m.β ≤ m.η) (hη : 0 < m.η)
    (hn : 0 < n) (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) (hv : 0 < v) :
    ∃ u : ℝ, 0 < u ∧ roomEquation (m.β / m.η) (multiA n m d) (multiC n m d v)
      (multiD n m d v) u = 0 := by
  have hb : 0 < m.β / m.η := div_pos hβ hη
  have hb1 : m.β / m.η ≤ 1 := (div_le_one hη).2 hβη
  have hA : 0 ≤ multiA n m d := multiA_nonneg hn hr (fun a => (hd a).le)
  have hC : 0 < multiC n m d v := multiC_pos hn hr (hd none) hv
  obtain ⟨u, hu, hroot⟩ := normalizedRoomEquation_exists_root
    (D := multiD n m d v) hb hb1 hA hC
  refine ⟨u, hu, ?_⟩
  rw [roomEquation_eq_mul_normalized hu, hroot, mul_zero]

/-- Any two steady policies agree wherever the robot chooses, without `SameTime`. -/
theorem steady_policy_unique_on (hx : m.ξ ≠ 0) (hβ0 : 0 ≤ m.β) (hβη : m.β ≤ m.η)
    (hη : 0 < m.η) (hn : 0 < n) (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a)
    {p p' : Sit Unit Room → Action n → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {W W' : Sit Unit Room → ℝ}
    (h : (multiData m d v).Steady places p V W)
    (h' : (multiData m d v).Steady places p' V' W') :
    ∀ s ∈ places, (multiData m d v).Moves s → ∀ a, p s a = p' s a := by
  have hv : 0 < v := edge_pos_of_steady h
  have hu : 0 < W home / v := div_pos (h.lows.pos home home_mem) hv
  have hu' : 0 < W' home / v := div_pos (h'.lows.pos home home_mem) hv
  have hu_eq : W home / v = W' home / v :=
    multiRoom_ratio_unique hβ0 hβη hη hn hr hd hu hu' hv
      (roomEquation_of_steady_on hx hn h) (roomEquation_of_steady_on hx hn h')
  have hWhome : W home = W' home := by
    field_simp [hv.ne'] at hu_eq
    exact hu_eq
  have hW : ∀ s ∈ places, W s = W' s := by
    intro s hs
    calc
      W s = vals v (W home) s := values_eq_vals_of_steady h s hs
      _ = vals v (W' home) s := by rw [hWhome]
      _ = W' s := (values_eq_vals_of_steady h' s hs).symm
  intro s hs hm a
  calc
    p s a = (multiData m d v).ruleOf W s a := h.rule s hs hm a
    _ = (multiData m d v).ruleOf W' s a := ruleOf_congr staysIn hW hs hm a
    _ = p' s a := (h'.rule s hs hm a).symm

/-- Exactly one consistent policy in the finite-leave-action room under `TimeRuns`. -/
theorem steady_exactly_one_of_positiveDurations (hx : m.ξ ≠ 0) (hp₀ : 0 ≤ m.p₀)
    (hζ : 0 < m.ζ) (hr : 0 < m.ωr) (hβ0 : 0 ≤ m.β) (hβη : m.β ≤ m.η) (hη : 0 < m.η)
    (hn : 0 < n) (hd : ∀ a, 0 < d a) (hv : 0 < v) :
    ∃ p V W, (multiData m d v).LawsIn places p ∧
      (multiData m d v).Steady places p V W ∧
      ∀ p' V' W', (multiData m d v).Steady places p' V' W' →
        ∀ s ∈ places, (multiData m d v).Moves s → ∀ a, p' s a = p s a := by
  have hS : (multiData m d v).Sound := sound hp₀ hζ hr (fun a => (hd a).le) hv
  have hF : (multiData m d v).StaysIn places := staysIn
  have hT : (multiData m d v).TimeRuns places := timeRuns hd
  have hm : ∀ s ∈ places, (multiData m d v).Moves s →
      ((multiData m d v).base.menuAt s).Nonempty :=
    fun _ hs hs' => menu hs hs'
  have hV : ∀ q, (multiData m d v).LawsIn places q →
      ∃ U, (multiData m d v).CountsOn places q U :=
    fun q hq => countsOn_exists q hq
  obtain ⟨q, U, Z, hq, h⟩ := steady_exists handLaw hS hF hT hm hV
  refine ⟨q, U, Z, hq, h, fun p' V' W' h' => ?_⟩
  exact steady_policy_unique_on hx hβ0 hβη hη hn hr hd h' h

/-- Two actions with different durations witness that `SameTime` fails. -/
theorem not_sameTime {i : Fin n} (hne : d none ≠ d (some i)) :
    ¬ (multiData m d v).SameTime places := by
  intro hT
  obtain ⟨t, ht, h⟩ := hT (⟨(), true⟩ : Σ i, Room i) [] home_mem moves_home
  have e1 := h none (by simp [multiData, oneModel, multiRoom]) (d none, landing (n := n) none)
    (by simp [multiData, oneModel, multiRoom, Meas.pure, landing])
  have e2 := h (some i) (by simp [multiData, oneModel, multiRoom]) (d (some i), landing (n := n) (some i))
    (by simp [multiData, oneModel, multiRoom, Meas.pure, landing])
  apply hne
  exact e1.trans e2.symm

/-- Metric parameters at the critical boundary `β = η = 1`. -/
noncomputable abbrev numericMetric : MetricPar := ⟨1, 1, 1, 1, 1, 1, 1⟩

/-- One stay of duration one and two leaves of durations two and three. -/
noncomputable def numericDuration : Action 2 → ℝ
  | none => 1
  | some i => 2 + (i.val : ℝ)

/-- A concrete room with three actions of pairwise different durations. -/
noncomputable abbrev numericRoom : OpenHier Unit Unit (Action 2) Unit Room :=
  multiData numericMetric numericDuration 1

/-- The three-action unequal-duration case satisfies all the laws and has exactly one policy. -/
theorem numericRoom_open_case :
    0 < numericMetric.β ∧ numericMetric.β ≤ numericMetric.η ∧
    numericRoom.base.HandLaw ∧ numericRoom.Sound ∧ numericRoom.StaysIn places ∧
    numericRoom.TimeRuns places ∧ numericRoom.NoHand places ∧ ¬numericRoom.SameTime places ∧
    (∀ s ∈ places, numericRoom.Moves s → (numericRoom.base.menuAt s).Nonempty) ∧
    (∀ q, numericRoom.LawsIn places q → ∃ V, numericRoom.CountsOn places q V) ∧
    ∃ p V W, numericRoom.LawsIn places p ∧ numericRoom.Steady places p V W ∧
      ∀ p' V' W', numericRoom.Steady places p' V' W' →
        ∀ s ∈ places, numericRoom.Moves s → ∀ a, p' s a = p s a := by
  have hx : numericMetric.ξ ≠ 0 := by norm_num [numericMetric]
  have hp₀ : 0 ≤ numericMetric.p₀ := by norm_num [numericMetric]
  have hζ : 0 < numericMetric.ζ := by norm_num [numericMetric]
  have hr : 0 < numericMetric.ωr := by norm_num [numericMetric]
  have hβpos : 0 < numericMetric.β := by norm_num [numericMetric]
  have hβ0 : 0 ≤ numericMetric.β := hβpos.le
  have hβη : numericMetric.β ≤ numericMetric.η := by norm_num [numericMetric]
  have hη : 0 < numericMetric.η := by norm_num [numericMetric]
  have hd : ∀ a, 0 < numericDuration a := by
    intro a
    cases a with
    | none => norm_num [numericDuration]
    | some i =>
      have hi : (0 : ℝ) ≤ i.val := by positivity
      simp only [numericDuration]
      linarith
  have hS : numericRoom.Sound := sound hp₀ hζ hr (fun a => (hd a).le) zero_lt_one
  have hm : ∀ s ∈ places, numericRoom.Moves s → (numericRoom.base.menuAt s).Nonempty :=
    fun _ hs hs' => menu hs hs'
  have hV : ∀ q, numericRoom.LawsIn places q → ∃ V, numericRoom.CountsOn places q V :=
    fun q hq => countsOn_exists q hq
  have hne : numericDuration none ≠ numericDuration (some ⟨0, by norm_num⟩) := by
    norm_num [numericDuration]
  refine ⟨hβpos, hβη, handLaw, hS, staysIn, timeRuns hd, noHand_empty, ?_, hm, hV, ?_⟩
  · exact not_sameTime hne
  · exact steady_exactly_one_of_positiveDurations (n := 2) hx hp₀ hζ hr hβ0 hβη hη
      (by norm_num) hd zero_lt_one

end SafeAgents.OpenHier.EndlessMultiRoom
