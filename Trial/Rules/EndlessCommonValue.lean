import Trial.Rules.EndlessChain

/-!
# Uniqueness with situation-dependent power and a common long-term value

The first section isolates a zero-gain small-gain criterion: one value function solves the
long-term recursion for every policy and every count solution.  The second section instantiates
it on a three-situation acyclic model whose two move situations have different powers and whose
lower actions have different positive durations.
-/

namespace SafeAgents.OpenHier.CommonValueUnique

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- Two steady solutions have the same values when one function `W₀` solves `LowsOn` for every
lawful policy and every solution of its count recursion. -/
theorem steady_values_unique [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {W₀ : Sit ι St → ℝ}
    (hCommon : ∀ q U, N.LawsIn F q → N.CountsOn F q U → N.LowsOn F q U W₀)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {W W' : Sit ι St → ℝ}
    (h : N.Steady F p V W) (h' : N.Steady F p' V' W') :
    ∀ s ∈ F, W s = W' s := by
  have hW := LowsOn.unique hH hS hF hT (h.laws hm)
    (hCommon p V (h.laws hm) h.counts) h.lows
  have hW' := LowsOn.unique hH hS hF hT (h'.laws hm)
    (hCommon p' V' (h'.laws hm) h'.counts) h'.lows
  exact fun s hs => (hW s hs).symm.trans (hW' s hs)

/-- The common-value hypothesis identifies all steady policies, without `SameTime`, `NoHand`, or
an assumption on `β / η`. -/
theorem steady_policy_unique [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {W₀ : Sit ι St → ℝ}
    (hCommon : ∀ q U, N.LawsIn F q → N.CountsOn F q U → N.LowsOn F q U W₀)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {W W' : Sit ι St → ℝ}
    (h : N.Steady F p V W) (h' : N.Steady F p' V' W') :
    ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a := by
  have hW := steady_values_unique hH hS hF hT hm hCommon h h'
  intro s hs hs' a
  rw [h.rule s hs hs' a, h'.rule s hs hs' a]
  exact ruleOf_congr hF hW hs hs' a

/-- Exactly one steady policy under the common-value (zero-gain) hypothesis. -/
theorem steady_exactly_one [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hV : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U)
    {W₀ : Sit ι St → ℝ}
    (hCommon : ∀ q U, N.LawsIn F q → N.CountsOn F q U → N.LowsOn F q U W₀) :
    ∃ p V W, N.LawsIn F p ∧ N.Steady F p V W ∧
      ∀ p' V' W', N.Steady F p' V' W' → ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, W, hp, h⟩ := steady_exists hH hS hF hT hm hV
  refine ⟨p, V, W, hp, h, fun p' V' W' h' => ?_⟩
  exact steady_policy_unique hH hS hF hT hm hCommon h' h

end SafeAgents.OpenHier.CommonValueUnique

namespace SafeAgents.OpenHier.VaryingPowerChain

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessChain

/-- The state type of the one-model hierarchy. -/
abbrev Room (_ : Unit) : Type := Place

/-- Both upper actions go down, and both lower actions go to the edge. -/
def landing : Place → Bool → Place
  | Place.upper, _ => Place.lower
  | Place.lower, _ => Place.edge
  | Place.edge, _ => Place.edge

/-- The mass of the direct-to-edge aim law.  It depends on the source, not on the robot action. -/
def aimMass : Place → ℝ
  | Place.upper => 1
  | _ => 0

/-- A scaled point mass at duration zero. -/
noncomputable def aim (x : Place) : Meas ℝ ℝ := aimMass x • Meas.pure 0

/-- The three-state model with one direct-to-edge human waypoint at every state. -/
noncomputable def varyingModel (d : Place → Bool → ℝ) :
    WayModel ℝ ℝ Unit Unit Bool Place where
  terminal x := match x with
    | Place.edge => true
    | _ => false
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := {(none, Place.edge)}
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf x a := Meas.pure (d x a, landing x a)
  rank x := match x with
    | Place.edge => 0
    | _ => 1

/-- The one-model hierarchy. -/
noncomputable def oneModel (d : Place → Bool → ℝ) :
    Hierarchy ℝ ℝ Unit Unit Bool Unit Room where
  model _ := varyingModel d
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- Metric and rule data.  The edge count is one and the edge value is `v`. -/
noncomputable def chainData (m : MetricPar) (d : Place → Bool → ℝ) (v : ℝ) :
    OpenHier Unit Unit Bool Unit Room where
  base := oneModel d
  aimOf _ _ x _ _ := aim x
  par := m
  edgeV _ _ := 1
  edgeVL _ := v

/-- The upper, lower, and edge situations. -/
def upHome : Sit Unit Room := [⟨(), Place.upper⟩]
def downHome : Sit Unit Room := [⟨(), Place.lower⟩]
def away : Sit Unit Room := [⟨(), Place.edge⟩]

/-- The three situations. -/
def places : Finset (Sit Unit Room) := {upHome, downHome, away}

theorem upHome_mem : upHome ∈ places := by simp [places]
theorem downHome_mem : downHome ∈ places := by simp [places]
theorem away_mem : away ∈ places := by simp [places]

/-- Every situation in `places` is one of the three named situations. -/
theorem eq_or {s : Sit Unit Room} (hs : s ∈ places) :
    s = upHome ∨ s = downHome ∨ s = away := by
  simpa only [places, Finset.mem_insert, Finset.mem_singleton] using hs

variable {m : MetricPar} {d : Place → Bool → ℝ} {v : ℝ}

/-- No hand-over is due in a singleton situation. -/
theorem hand_none (x : Place) : (oneModel d).hand [(⟨(), x⟩ : Σ i, Room i)] = none := by
  cases x <;> simp [hand, enterStep, exitStep, oneModel, varyingModel]

/-- In a longer chain the edge is handed over to the model above. -/
theorem hand_end (j : Σ i, Room i) (up : Sit Unit Room) :
    (oneModel d).hand ((⟨(), Place.edge⟩ : Σ i, Room i) :: j :: up) =
      some (Meas.pure ((⟨(), Place.edge⟩ : Σ i, Room i) :: up)) := by
  simp [hand, exitStep, oneModel, varyingModel, Meas.map, Meas.pure]

/-- A hand-over is due only at the edge in a longer chain. -/
theorem of_hand {s : Sit Unit Room} {μ : Meas ℝ (Sit Unit Room)}
    (h : (oneModel d).hand s = some μ) :
    ∃ j up, s = (⟨(), Place.edge⟩ : Σ i, Room i) :: j :: up ∧
      μ = Meas.pure ((⟨(), Place.edge⟩ : Σ i, Room i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] => exact absurd ((hand_none x).symm.trans h) (by simp)
  | ⟨_, Place.upper⟩ :: j :: up =>
      exact absurd h (by simp [hand, enterStep, oneModel, varyingModel])
  | ⟨_, Place.lower⟩ :: j :: up =>
      exact absurd h (by simp [hand, enterStep, oneModel, varyingModel])
  | ⟨_, Place.edge⟩ :: j :: up =>
      exact ⟨j, up, rfl, (Option.some.inj ((hand_end j up).symm.trans h)).symm⟩

/-- Hand-overs lower the rank. -/
theorem handLaw : (oneModel d).HandLaw := by
  intro s μ hμ s' hs'
  obtain ⟨j, up, rfl, rfl⟩ := of_hand hμ
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
  exact Nat.lt_succ_self _

/-- The robot chooses in the upper room. -/
theorem moves_up : (chainData m d v).Moves upHome :=
  ⟨hand_none Place.upper, by simp [chainData, upHome, atEdge, oneModel, varyingModel]⟩

/-- The robot chooses in the lower room. -/
theorem moves_down : (chainData m d v).Moves downHome :=
  ⟨hand_none Place.lower, by simp [chainData, downHome, atEdge, oneModel, varyingModel]⟩

/-- The outside situation is the edge. -/
theorem edge_away : (chainData m d v).base.atEdge away = true := by
  simp [chainData, away, atEdge, oneModel, varyingModel]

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
  aim _ _ x _ _ := by
    rw [Meas.nonNeg_iff]
    intro z
    cases x <;> simp [chainData, aim, aimMass, Meas.pure, Finsupp.smul_apply,
      Finsupp.single_apply] <;> split_ifs <;> norm_num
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
      exact downHome_mem
    · cases h
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
      exact away_mem
  way ix up hs hm _ y' hy' := by
    simp only [chainData, oneModel, varyingModel, Finset.mem_singleton] at hy'
    cases hy'
    rcases eq_or hs with h | h | h <;> simp_all [places, upHome, downHome, away]

/-- Every move takes positive time. -/
theorem timeRuns (hd : ∀ x a, 0 < d x a) : (chainData m d v).TimeRuns places := by
  intro ix up hs hm a _
  rcases eq_moves hs hm with h | h
  · cases h
    exact Or.inl ⟨(d Place.upper a, landing Place.upper a), by
      simp [chainData, oneModel, varyingModel, Meas.pure], hd Place.upper a⟩
  · cases h
    exact Or.inl ⟨(d Place.lower a, landing Place.lower a), by
      simp [chainData, oneModel, varyingModel, Meas.pure], hd Place.lower a⟩

/-- The robot has an action wherever it chooses. -/
theorem menu {s : Sit Unit Room} (hs : s ∈ places) (hm : (chainData m d v).Moves s) :
    ((chainData m d v).base.menuAt s).Nonempty := by
  rcases eq_moves hs hm with h | h <;> cases h <;> exact Finset.univ_nonempty

/-- The aim laws do not depend on the robot's action, so `NoHand` holds. -/
theorem noHand : (chainData m d v).NoHand places := by
  intro ix up hs hm g y hy a ha a' ha'
  rfl

/-- Different lower-action durations are incompatible with `SameTime`. -/
theorem not_sameTime (hd : d Place.lower true ≠ d Place.lower false) :
    ¬(chainData m d v).SameTime places := by
  intro h
  obtain ⟨t, _, ht⟩ := h (⟨(), Place.lower⟩ : Σ i, Room i) [] downHome_mem moves_down
  have htrue := ht true (by simp [chainData, oneModel, varyingModel])
    (d Place.lower true, landing Place.lower true)
    (by simp [chainData, oneModel, varyingModel, Meas.pure])
  have hfalse := ht false (by simp [chainData, oneModel, varyingModel])
    (d Place.lower false, landing Place.lower false)
    (by simp [chainData, oneModel, varyingModel, Meas.pure])
  apply hd
  exact htrue.trans hfalse.symm

/-- The power of the one human is the level of the weighted goal count. -/
theorem powerOf_eq (hx : m.ξ ≠ 0) (V : Unit → Sit Unit Room → ℝ) (s : Sit Unit Room) :
    (chainData m d v).powerOf V s = 1 / m.ζ * Real.logb 2 (V () s) := by
  show -(1 / m.ξ) * Real.logb 2 (∑ h : Unit, (1 : ℝ) *
    (2 : ℝ) ^ (-(m.ξ * levelI m.ζ (V h s)))) = _
  rw [Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  show -(1 / m.ξ) * -(m.ξ * (1 / m.ζ * Real.logb 2 (V () s))) = _
  field_simp

/-- The discounted aim expectation is exactly the source-dependent mass. -/
theorem expect_aim (x : Place) (y : Option Unit × Place) (a : Bool) :
    Meas.expect ((chainData m d v).aimOf () () x y a) (expFactor m.ωH) = aimMass x := by
  simp [chainData, aim, Meas.expect_smul, Meas.expect_pure, expFactor]

/-- What an upper move adds, with the discounted value of its landing. -/
theorem lowAfter_up (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ) (a : Bool) :
    (chainData m d v).lowAfter V W (⟨(), Place.upper⟩ : Σ i, Room i) [] a =
      (2 : ℝ) ^ (-(m.η * (chainData m d v).powerOf V upHome)) * stayExp m.ωr (d Place.upper a) +
        expFactor m.ωr (d Place.upper a) * W [⟨(), landing Place.upper a⟩] :=
  Meas.expect_pure _ _

/-- What a lower move adds, with the discounted value of its landing. -/
theorem lowAfter_down (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ) (a : Bool) :
    (chainData m d v).lowAfter V W (⟨(), Place.lower⟩ : Σ i, Room i) [] a =
      (2 : ℝ) ^ (-(m.η * (chainData m d v).powerOf V downHome)) * stayExp m.ωr (d Place.lower a) +
        expFactor m.ωr (d Place.lower a) * W [⟨(), landing Place.lower a⟩] :=
  Meas.expect_pure _ _

end SafeAgents.OpenHier.VaryingPowerChain
