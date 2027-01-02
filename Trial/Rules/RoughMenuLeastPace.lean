import Trial.Rules.RoughMenuGeneralLeast

/-!
# The least uniform factor per move for a bounded menu, and its realization

A one-step hierarchy on the canonical place state type realizes an arbitrary
positive scalar menu vector.  Since all moves have duration zero, its root
long-term count is exactly `tiltedMean`.  This repairs and completes the
zero-step realization used for the opposite-regime menu lower bound.

The main result answers the open question of `notes/weighted-metric.md` for the
equal-length model with at most `K` actions: a pace `g` bounds the long-term level
by `g^n ε₀` for *all* edge errors `ε₀ ≥ 0` together if and only if
`max (1 + 2β) (sharpMenuConstant K (β/η)) ≤ g`.  The sharp-menu pace itself
attains the bound and even gives the same exponential for the power error
(`uniformLevelPace_iff_sharpMenuPace_le`, `sharpMenuPace_evenBoundsAtMost_self`).
The one-step realization is based on the repaired partial `RoughMenuZeroStep`
of member m6 (`smyegrbt9/m6`), checked here before use.
-/

namespace SafeAgents.Rough.MenuLeastPaceM1

open Classical
open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-- The root state of the one-step menu hierarchy, encoded as a `Place`. -/
def menuRoot : Place := ⟨1, false, 0⟩

/-- The terminal state associated with action `a`, encoded as a `Place`. -/
def menuEdge {K : ℕ} (a : Fin K) : Place := ⟨0, false, a.val⟩

theorem menuEdge_injective {K : ℕ} : Function.Injective (@menuEdge K) := by
  intro a b h
  apply Fin.ext
  have := congrArg Place.away h
  exact this

theorem menuRoot_ne_menuEdge {K : ℕ} (a : Fin K) : menuRoot ≠ menuEdge a := by
  intro h
  have := congrArg Place.left h
  simp [menuRoot, menuEdge] at this

/-- The (abstract) terminal predicate on `Place` used by the menu hierarchy. -/
def stateTerminal (x : Place) : Bool := if x.left = 1 then false else true

/-- The (abstract) rank on `Place` used by the menu hierarchy. -/
def stateRank (x : Place) : ℕ := if x.left = 1 then 1 else 0

/-- The prescribed scalar at a terminal place, extended by `1` elsewhere. -/
noncomputable def edgeVal {K : ℕ} (t : Finset (Fin K)) (q : Fin K → ℝ) (x : Place) : ℝ :=
  if h : ∃ a ∈ t, menuEdge a = x then q h.choose else 1

theorem edgeVal_menuEdge {K : ℕ} {t : Finset (Fin K)} {q : Fin K → ℝ}
    {a : Fin K} (ha : a ∈ t) :
    edgeVal t q (menuEdge a) = q a := by
  unfold edgeVal
  have hex : ∃ b ∈ t, menuEdge b = menuEdge a := ⟨a, ha, rfl⟩
  rw [dif_pos hex]
  have hspec := hex.choose_spec
  have heq : hex.choose = a := menuEdge_injective hspec.2
  rw [heq]

theorem edgeVal_pos {K : ℕ} {t : Finset (Fin K)} {q : Fin K → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (x : Place) : 0 < edgeVal t q x := by
  unfold edgeVal
  split_ifs with h
  · exact hq h.choose h.choose_spec.1
  · exact zero_lt_one

theorem edgeVal_upto {K : ℕ} {t : Finset (Fin K)} {q q' : Fin K → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hup : ∀ a ∈ t, Upto B (q a) (q' a)) (x : Place) :
    Upto B (edgeVal t q x) (edgeVal t q' x) := by
  unfold edgeVal
  by_cases h : ∃ a ∈ t, menuEdge a = x
  · have h' : ∃ a ∈ t, menuEdge a = x := h
    rw [dif_pos h, dif_pos h']
    exact hup h.choose h.choose_spec.1
  · rw [dif_neg h, dif_neg h]
    exact upto_self hB zero_le_one

theorem edgeVal_upto_mono {K : ℕ} {t : Finset (Fin K)} {q q' : Fin K → ℝ} {B C : ℝ}
    (hBC : B ≤ C) (hB : 0 ≤ B) (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    (hup : ∀ a ∈ t, Upto B (q a) (q' a)) (x : Place) :
    Upto C (edgeVal t q x) (edgeVal t q' x) :=
  (edgeVal_upto hB hup x).mono (edgeVal_pos hq x).le (edgeVal_pos hq' x).le hBC

/-- A zero-duration, one-step hierarchy realizing `q` at its terminal states. -/
noncomputable def hier (m : MetricPar) {K : ℕ} (t : Finset (Fin K)) (q : Fin K → ℝ) :
    OpenHier Unit Unit (Fin K) Unit PlaceSt where
  base :=
    { model := fun _ =>
        { terminal := fun x => stateTerminal x
          stateW := fun _ => 1
          actW := fun _ _ => 1
          ways := fun _ _ => ∅
          aimLaw := fun _ _ _ => 0
          moveLaw := fun _ => 0
          robotMenu := fun x => if x.left = 1 then t else ∅
          moveLawOf := fun x a => if x.left = 1 then
            (if ha : a ∈ t then Meas.pure (0, menuEdge a) else 0) else 0
          rank := fun x => stateRank x }
      humans := fun _ => 1
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ x => Meas.pure x
      rank := fun s => match s with
        | [] => 0
        | ix :: up => stateRank ix.2 + (up.map fun ix => stateRank ix.2 + 1).sum }
  aimOf := fun _ _ _ _ _ => 0
  par := m
  edgeV := fun _ _ => 1
  edgeVL := fun s => match s with
    | [] => 1
    | ix :: _ => edgeVal t q ix.2

/-- The singleton situation at a state. -/
def spot (x : Place) : Sit Unit PlaceSt :=
  [⟨(), x⟩]

/-- The root situation. -/
def rootSpot : Sit Unit PlaceSt := spot menuRoot

@[simp] theorem rank_root {K : ℕ} {t : Finset (Fin K)} (m : MetricPar) (q : Fin K → ℝ) :
    (hier m t q).base.rank (rootSpot) = 1 := by
  rfl

@[simp] theorem menu_root {K : ℕ} {t : Finset (Fin K)} (m : MetricPar) (q : Fin K → ℝ) :
    ((hier m t q).base.model ()).robotMenu menuRoot = t := by
  simp [hier, menuRoot]

@[simp] theorem terminal_root : stateTerminal menuRoot = false := by
  simp [stateTerminal, menuRoot]

@[simp] theorem terminal_edge {K : ℕ} (a : Fin K) :
    stateTerminal (menuEdge a) = true := by
  simp [stateTerminal, menuEdge]

/-- A hand-over can only remove a terminal head from a longer situation. -/
theorem hand_eq {m : MetricPar} {K : ℕ} {t : Finset (Fin K)} {q : Fin K → ℝ}
    {s : Sit Unit PlaceSt} {μ : Meas ℝ (Sit Unit PlaceSt)}
    (h : (hier m t q).base.hand s = some μ) :
    ∃ (x : Place) (j : Σ i, PlaceSt i) (up : Sit Unit PlaceSt),
      stateTerminal x = true ∧
        s = (⟨(), x⟩ : Σ i, PlaceSt i) :: j :: up ∧
        μ = Meas.pure ((⟨(), x⟩ : Σ i, PlaceSt i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] =>
      exact absurd h (by simp [hand, enterStep, exitStep, hier])
  | ⟨_, x⟩ :: j :: up =>
      by_cases hx : stateTerminal x = true
      · refine ⟨x, j, up, hx, rfl, ?_⟩
        have h1 : (hier m t q).base.hand
            ((⟨(), x⟩ : Σ i, PlaceSt i) :: j :: up) =
              some (Meas.pure ((⟨(), x⟩ : Σ i, PlaceSt i) :: up)) := by
          simp [hand, exitStep, hier, hx, Meas.map, Meas.pure]
        exact (Option.some.inj (h1.symm.trans h)).symm
      · have hxf : stateTerminal x = false := by
          cases hst : stateTerminal x
          · rfl
          · exact absurd hst hx
        have hnone : (hier m t q).base.hand
            ((⟨(), x⟩ : Σ i, PlaceSt i) :: j :: up) = none := by
          simp [hand, enterStep, hier, hxf]
        rw [hnone] at h
        exact absurd h (by simp)

/-- The hierarchy is lawful and has an action at its root. -/
theorem hier_ok {m : MetricPar} {K : ℕ} {t : Finset (Fin K)} {q : Fin K → ℝ}
    (ht : t.Nonempty) : (hier m t q).Ok where
  hand s μ hμ s' hs' := by
    obtain ⟨x, j, up, hx, rfl, rfl⟩ := hand_eq hμ
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
    have hx0 : stateRank x = 0 := by
      have hne : x.left ≠ 1 := by
        by_contra h1
        simp [stateTerminal, h1] at hx
      simp [stateRank, hne]
    simp only [hier, List.map_cons, List.sum_cons, hx0]
    omega
  way i x up hh ht _ y hy := by
    simp [hier] at hy
  act i x up hh ht a ha m hm := by
    cases i
    have hxroot : x.left = 1 := by
      by_contra hne
      simp [hier, stateTerminal, hne] at ht
    have ha' : a ∈ t := by simpa [hier, hxroot] using ha
    have hm' : m ∈ (if h : a ∈ t then
        Meas.pure ((0 : ℝ), menuEdge a) else (0 : Meas ℝ (ℝ × Place))).support := by
      simpa [hier, hxroot] using hm
    rw [dif_pos ha'] at hm'
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
    have hrx : stateRank x = 1 := by simp [stateRank, hxroot]
    have hredge : stateRank (menuEdge a) = 0 := by simp [stateRank, menuEdge]
    simp only [hier, List.map_cons, List.sum_cons, hrx, hredge]
    omega
  menu s hs he := by
    match s with
    | [] => exact absurd he (by simp [atEdge])
    | ⟨_, x⟩ :: up =>
        have hxroot : x.left = 1 := by
          by_contra hne
          simp [hier, stateTerminal, atEdge, hne] at he
        simpa [hier, hxroot, menuAt] using ht

/-- The singleton situation never hands over. -/
theorem hand_spot {m : MetricPar} {K : ℕ} {t : Finset (Fin K)} {q : Fin K → ℝ}
    (x : Place) : (hier m t q).base.hand (spot x) = none := by
  simp [spot, hand, enterStep, exitStep, hier, stateTerminal]

/-- The long-term count at an action's terminal state is the prescribed scalar. -/
theorem vl_spot_edge {m : MetricPar} {K : ℕ} {t : Finset (Fin K)} {q : Fin K → ℝ}
    (p : Sit Unit PlaceSt → Fin K → ℝ) (a : Fin K) (ha : a ∈ t) :
    (hier m t q).VL p (spot (menuEdge a)) = q a := by
  rw [OpenHier.VL_edge p (hand_spot (menuEdge a))
    (by simp [spot, atEdge, hier, stateTerminal, menuEdge])]
  exact edgeVal_menuEdge ha

/-- Soundness of the realization when the prescribed menu values are positive. -/
theorem hier_sound {m : MetricPar} (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    {K : ℕ} {t : Finset (Fin K)} {q : Fin K → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (hier m t q).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := hp₀.le
  zeta := hζ
  humans _ := zero_lt_one
  aim _ _ _ _ _ := le_rfl
  move i x hx a ha := by
    cases i
    have hxroot : x.left = 1 := by
      by_contra hne
      simp [hier, stateTerminal, hne] at hx
    have ha' : a ∈ t := by simpa [hier, hxroot] using ha
    have hprob : Meas.IsProb ((if h : a ∈ t then Meas.pure (0, menuEdge a) else 0) :
        Meas ℝ (ℝ × Place)) := by
      rw [dif_pos ha']
      exact Meas.isProb_pure _
    simpa [hier, hxroot] using hprob
  dur i x hx a ha m hm := by
    cases i
    have hxroot : x.left = 1 := by
      by_contra hne
      simp [hier, stateTerminal, hne] at hx
    have ha' : a ∈ t := by simpa [hier, hxroot] using ha
    have hm' : m ∈ (if h : a ∈ t then
        Meas.pure ((0 : ℝ), menuEdge a) else (0 : Meas ℝ (ℝ × Place))).support := by
      simpa [hier, hxroot] using hm
    rw [dif_pos ha'] at hm'
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
    exact le_rfl
  handed s μ hμ := by
    obtain ⟨x, j, up, hx, rfl, rfl⟩ := hand_eq hμ
    exact Meas.isProb_pure _
  rate := hω
  one_le_edge _ _ := le_rfl
  edge_pos s := by
    match s with
    | [] => exact zero_lt_one
    | ⟨i, x⟩ :: up =>
        cases i
        change 0 < edgeVal t q x
        exact edgeVal_pos hq x

/-- Every robot move has duration zero. -/
theorem hier_even {m : MetricPar} {K : ℕ} {t : Finset (Fin K)} (q : Fin K → ℝ) :
    EvenMoves (hier m t q) := by
  intro i x hx
  refine ⟨0, ?_⟩
  intro a ha m hm
  cases i
  have hxroot : x.left = 1 := by
    by_contra hne
    simp [hier, stateTerminal, hne] at hx
  have ha' : a ∈ t := by simpa [hier, hxroot] using ha
  have hm' : m ∈ (if h : a ∈ t then Meas.pure (0, menuEdge a) else 0 :
      Meas ℝ (ℝ × Place)).support := by
    simpa [hier, hxroot] using hm
  rw [dif_pos ha'] at hm'
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
  rfl

/-- The root menu has exactly the prescribed cardinality budget. -/
theorem hier_budget {m : MetricPar} {K : ℕ} {t : Finset (Fin K)} {q : Fin K → ℝ}
    (hcard : t.card ≤ K) : MenuCardLe K (hier m t q) := by
  intro i x
  cases i
  change (((if x.left = 1 then t else ∅) : Finset (Fin K))).card ≤ K
  by_cases hx : x.left = 1
  · simp [hx, hcard]
  · simp [hx]

/-- The root is a move situation. -/
theorem moves_root {m : MetricPar} {K : ℕ} {t : Finset (Fin K)} {q : Fin K → ℝ} :
    (hier m t q).Moves (rootSpot) := by
  refine ⟨?_, ?_⟩
  · exact hand_spot menuRoot
  · simp [rootSpot, spot, atEdge, hier, stateTerminal, menuRoot]

/-- The root transition for an action of the menu. -/
theorem move_root {m : MetricPar} {K : ℕ} {t : Finset (Fin K)} {q : Fin K → ℝ}
    (a : Fin K) (ha : a ∈ t) :
    ((hier m t q).base.model ()).moveLawOf menuRoot a =
      Meas.pure (0, menuEdge a) := by
  change (if (menuRoot.left = 1) then
      (if h : a ∈ t then Meas.pure (0, menuEdge a) else 0) else 0) = _
  simp only [menuRoot]
  exact dif_pos ha

/-- At the root, the long-term count is exactly the scalar tilted mean. -/
theorem vl_root {m : MetricPar} {K : ℕ} {t : Finset (Fin K)} {q : Fin K → ℝ}
    (ht : t.Nonempty) (hq : ∀ a ∈ t, 0 < q a)
    (p : Sit Unit PlaceSt → Fin K → ℝ) (hc : (hier m t q).Consistent p) :
    (hier m t q).VL p (rootSpot) = tiltedMean t (m.β / m.η) q := by
  have h2 : ∀ a ∈ ((hier m t q).base.model ()).robotMenu menuRoot,
      (Meas.expect (((hier m t q).base.model ()).moveLawOf menuRoot a)
        (fun z => (hier m t q).VL p ((⟨(), z.2⟩ : Σ i, PlaceSt i) :: []))) = q a := by
    intro a ha
    have ha' : a ∈ t := by simpa [hier, menuRoot] using ha
    rw [move_root (m := m) (q := q) a ha']
    simp only [Meas.expect_pure]
    simpa [spot] using vl_spot_edge (m := m) (t := t) (q := q) p a ha'
  have h1 : ∀ a ∈ ((hier m t q).base.model ()).robotMenu menuRoot,
      (Meas.expect (((hier m t q).base.model ()).moveLawOf menuRoot a) (fun z =>
        (2 : ℝ) ^ (-(m.η * (hier m t q).P p ((⟨(), menuRoot⟩ : Σ i, PlaceSt i) :: []))) *
            stayExp m.ωr z.1 +
          expFactor m.ωr z.1 *
            (hier m t q).VL p ((⟨(), z.2⟩ : Σ i, PlaceSt i) :: []))) =
        (2 : ℝ) ^ (-(m.η * (hier m t q).P p ((⟨(), menuRoot⟩ : Σ i, PlaceSt i) :: []))) *
            stayExp m.ωr 0 + expFactor m.ωr 0 * q a := by
    intro a ha
    have ha' : a ∈ t := by simpa [hier, menuRoot] using ha
    have hprob : Meas.IsProb (((hier m t q).base.model ()).moveLawOf menuRoot a) := by
      rw [move_root (m := m) (q := q) a ha']
      exact Meas.isProb_pure _
    have htime : ∀ z ∈ (((hier m t q).base.model ()).moveLawOf menuRoot a).support,
        z.1 = (0 : ℝ) := by
      intro z hz
      rw [move_root (m := m) (q := q) a ha'] at hz
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hz)
      rfl
    rw [expect_sameTime hprob htime m.ωr _
      (fun z => (hier m t q).VL p ((⟨(), z⟩ : Σ i, PlaceSt i) :: []))]
    rw [h2 a ha]
  have h := VL_even (N := hier m t q) (hier_ok ht) hc moves_root
    (D := 0) (r := q) (by intro a ha; apply hq a; simpa [hier, menuRoot] using ha) h1 h2
  simpa [rootSpot, spot, stayExp, expFactor, hier, menuRoot] using h

/-- Two realizations with the same transitions are near when their terminal values are. -/
theorem hier_near {m : MetricPar} (hζ : 0 ≤ m.ζ) (hη : 0 ≤ m.η)
    {ε₀ : ℝ} (h0 : 0 ≤ ε₀) {K : ℕ} {t : Finset (Fin K)} {q q' : Fin K → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    (hup : ∀ a ∈ t, Upto (m.η * ε₀) (q a) (q' a)) :
    Near (hier m t q) (hier m t q') 0 ε₀ ∧
      ∀ s, Upto (m.η * ε₀) ((hier m t q).edgeVL s) ((hier m t q').edgeVL s) := by
  have key : ∀ x : ℝ, Upto 0 x x := fun x => ⟨by simp, by simp⟩
  have hnear : Near (hier m t q) (hier m t q') 0 ε₀ := by
    refine ⟨rfl, rfl, fun s => Iff.rfl, ?_, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => key _, ?_, ?_, ?_, ?_⟩
    · intro s μ μ' h1 h2 a
      obtain rfl : μ = μ' := Option.some.inj (h1.symm.trans h2)
      rw [mul_zero]
      exact key _
    · intro i x hx a ha u v hu hv
      exact key _
    · intro i x hx a ha v hv
      exact key _
    · intro j s
      exact (key 1).mono zero_le_one zero_le_one (mul_nonneg hζ h0)
    · intro s
      match s with
      | [] =>
          change Upto ((1 + m.η) * ε₀) (1 : ℝ) 1
          exact (key 1).mono zero_le_one zero_le_one (mul_nonneg (by linarith) h0)
      | ⟨i, x⟩ :: up =>
          cases i
          change Upto ((1 + m.η) * ε₀) (edgeVal t q x) (edgeVal t q' x)
          exact edgeVal_upto_mono (by nlinarith) (mul_nonneg hη h0) hq hq' hup x
  refine ⟨hnear, ?_⟩
  intro s
  match s with
  | [] =>
      change Upto (m.η * ε₀) (1 : ℝ) 1
      exact (key 1).mono zero_le_one zero_le_one (mul_nonneg hη h0)
  | ⟨i, x⟩ :: up =>
      cases i
      change Upto (m.η * ε₀) (edgeVal t q x) (edgeVal t q' x)
      exact edgeVal_upto (mul_nonneg hη h0) hup x

/-- The root long-term level is the level of the scalar tilted mean. -/
theorem l_root {m : MetricPar} {K : ℕ} {t : Finset (Fin K)} {q : Fin K → ℝ}
    (ht : t.Nonempty) (hq : ∀ a ∈ t, 0 < q a)
    (p : Sit Unit PlaceSt → Fin K → ℝ) (hc : (hier m t q).Consistent p) :
    (hier m t q).L p (rootSpot) = levelL m.η (tiltedMean t (m.β / m.η) q) := by
  rw [L_eq, vl_root ht hq p hc]
  simp [hier]

open SafeAgents.Rough.MenuGeneralM7

/-- A pace `g` is uniform over all error sizes if `g^n ε₀` bounds the long-term level for every
edge error `ε₀ ≥ 0` and every hierarchy with at most `K` actions, with some accompanying power
bound. -/
def UniformLevelPace (m : MetricPar) (K : ℕ) (g : ℝ) : Prop :=
  ∀ ε₀ : ℝ, 0 ≤ ε₀ → ∃ F : ℕ → ℝ,
    EvenBoundsAtMost m K ε₀ (fun n => g ^ n * ε₀) F

/-- A one-step zero-duration hierarchy realizes any scalar menu shape, so a uniform level pace
must dominate the sharp scalar menu constant. -/
theorem sharpMenuConstant_le_of_uniformLevelPace {m : MetricPar}
    (hζ : 0 < m.ζ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    {K : ℕ} (hK : 0 < K) (hs : 1 ≤ m.β / m.η) {g : ℝ}
    (hbound : UniformLevelPace m K g) :
    sharpMenuConstant K (m.β / m.η) ≤ g := by
  refine (menuMeanBound_fin_iff_sharpMenuConstant_le hK hs).1 ?_
  intro t ht hcard b q q' hq hq' hup
  have hb : 0 ≤ b := by
    obtain ⟨a, ha⟩ := ht
    exact (abs_nonneg _).trans ((upto_iff (hq a ha) (hq' a ha)).1 (hup a ha))
  let ε₀ := b / m.η
  have hε : 0 ≤ ε₀ := div_nonneg hb hη.le
  have hbEq : m.η * ε₀ = b := by
    dsimp [ε₀]
    field_simp [hη.ne']
  have hup' : ∀ a ∈ t, Upto (m.η * ε₀) (q a) (q' a) := by
    simpa only [hbEq] using hup
  obtain ⟨F, hF⟩ := hbound ε₀ hε
  obtain ⟨hnear, hL⟩ := hier_near (m := m) (t := t) (q := q) (q' := q')
    hζ.le hη.le hε hq hq' hup'
  obtain ⟨p, hp, hpu⟩ := consistent_exactly_one (N := hier m t q) (hier_ok ht)
  obtain ⟨p', hp', hpu'⟩ := consistent_exactly_one (N := hier m t q') (hier_ok ht)
  have happ := hF (Fin K) (hier m t q) (hier m t q') rfl
    (hier_even (m := m) (t := t) q) (hier_budget (m := m) (q := q) hcard) hnear
    (hier_ok (m := m) (q := q) ht) (hier_ok (m := m) (q := q') ht)
    (hier_sound (m := m) (t := t) (q := q) hζ hp₀ hω hq)
    (hier_sound (m := m) (t := t) (q := q') hζ hp₀ hω hq') hL p p' hp hp'
    rootSpot
  have hlevel := happ.1
  simp only [rank_root, pow_one] at hlevel
  rw [l_root ht hq p hp,
    l_root (m := m) (t := t) (q := q') ht hq' p' hp'] at hlevel
  have hpos : 0 < tiltedMean t (m.β / m.η) q := FiniteMenuCap.tiltedMean_pos_of_positive ht hq
  have hpos' : 0 < tiltedMean t (m.β / m.η) q' := FiniteMenuCap.tiltedMean_pos_of_positive ht hq'
  have hout := (levelL_upto hη hpos hpos').1 hlevel
  have hscale : m.η * (g * ε₀) = g * b := by
    dsimp [ε₀]
    field_simp [hη.ne']
  rwa [hscale] at hout

/-- The universal two-action lower bound forces every uniform level pace to be at least
`1 + 2β`. -/
theorem one_add_two_mul_le_of_uniformLevelPace {m : MetricPar}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {K : ℕ} (hK : 2 ≤ K) {g : ℝ}
    (hbound : UniformLevelPace m K g) :
    1 + 2 * m.β ≤ g := by
  obtain ⟨F, hF⟩ := hbound 1 (by norm_num)
  have h := (BudgetGap.evenBoundsAtMost_lower_of_two_le hζ hξ hη hβ hp₀ hω
    (by norm_num : (0 : ℝ) ≤ 1) hK hF 1).1
  simpa using h

/-- The sharp-menu pace itself, and every larger pace, gives the same exponential bound
`g^n ε₀` for both the long-term level and the power, uniformly over all edge errors. -/
theorem evenBoundsAtMost_self_of_sharpMenuPace_le {m : MetricPar} {K : ℕ} {g : ℝ}
    (hK : 0 < K) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hs : 1 ≤ m.β / m.η) (hg : sharpMenuPace m K ≤ g) {ε₀ : ℝ} (hε : 0 ≤ ε₀) :
    EvenBoundsAtMost m K ε₀ (fun n => g ^ n * ε₀) (fun n => g ^ n * ε₀) := by
  have hbase := MenuGeneralM7.sharpMenu_evenBoundsAtMost (m := m) (K := K) (ε₀ := ε₀)
    hK hξ hη hβ hε hs
  have hspec := meanPace_spec hβ (one_le_sharpMenuConstant hK hs)
  have hg1 : 1 ≤ sharpMenuPace m K := by
    simpa [sharpMenuPace] using hspec.1
  have hbasele : 1 + 2 * m.β ≤ sharpMenuPace m K := by
    simpa [sharpMenuPace] using hspec.2.1
  intro Ar
  refine evenBoundsMenu_mono_bounds ?_ ?_ (hbase Ar)
  · intro n
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hg1) hg n) hε
  · intro n
    have hpow := pacedPower_le hβ hg1 hbasele hε n
    have hmono := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hg1) hg n) hε
    exact hpow.trans hmono

/-- The sharp-menu pace itself, and every larger pace, works uniformly over all edge errors. -/
theorem uniformLevelPace_of_sharpMenuPace_le {m : MetricPar} {K : ℕ} {g : ℝ}
    (hK : 0 < K) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hs : 1 ≤ m.β / m.η) (hg : sharpMenuPace m K ≤ g) :
    UniformLevelPace m K g :=
  fun ε₀ hε => ⟨fun n => g ^ n * ε₀,
    evenBoundsAtMost_self_of_sharpMenuPace_le hK hξ hη hβ hs hg hε⟩

/-- **The exact uniform pace over all error sizes**: the sharp-menu value
`max (1 + 2β) (C_K(β/η))` is the least factor per move that works for all edge errors
`ε₀ ≥ 0` together. -/
theorem uniformLevelPace_iff_sharpMenuPace_le {m : MetricPar} {K : ℕ} {g : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η) :
    UniformLevelPace m K g ↔ sharpMenuPace m K ≤ g := by
  constructor
  · intro h
    have hC := sharpMenuConstant_le_of_uniformLevelPace hζ hη hp₀ hω (by omega) hs h
    have hbase := one_add_two_mul_le_of_uniformLevelPace hζ hξ hη hβ hp₀ hω hK h
    simpa [sharpMenuPace_eq_max] using max_le hbase hC
  · intro hg
    exact uniformLevelPace_of_sharpMenuPace_le (by omega) hξ hη hβ.le hs hg

/-- The sharp-menu pace attains the uniform bound over all error sizes. -/
theorem sharpMenuPace_uniformLevelPace {m : MetricPar} {K : ℕ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η) :
    UniformLevelPace m K (sharpMenuPace m K) :=
  (uniformLevelPace_iff_sharpMenuPace_le hζ hξ hη hβ hp₀ hω hK hs).2 le_rfl

/-- The sharp-menu pace gives the same exponential bound for both the long-term level and the
power at every edge error. -/
theorem sharpMenuPace_evenBoundsAtMost_self {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hK : 0 < K) (hs : 1 ≤ m.β / m.η) (hε : 0 ≤ ε₀) :
    EvenBoundsAtMost m K ε₀
      (fun n => sharpMenuPace m K ^ n * ε₀) (fun n => sharpMenuPace m K ^ n * ε₀) :=
  evenBoundsAtMost_self_of_sharpMenuPace_le hK hξ hη hβ hs le_rfl hε

/-- No pace strictly below the sharp-menu pace works uniformly over all edge errors. -/
theorem not_uniformLevelPace_of_lt_sharpMenuPace {m : MetricPar} {K : ℕ} {g : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η) (hg : g < sharpMenuPace m K) :
    ¬ UniformLevelPace m K g :=
  fun h => (lt_irrefl _ (hg.trans_le
    ((uniformLevelPace_iff_sharpMenuPace_le hζ hξ hη hβ hp₀ hω hK hs).1 h)))

/-- In the opposite regime `C_K(β/η) > 1 + 2β`, the sharp scalar menu constant itself is the
least uniform factor per move over errors of all sizes. -/
theorem uniformLevelPace_iff_sharpMenuConstant_le_of_gt {m : MetricPar} {K : ℕ} {g : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η)
    (hgt : 1 + 2 * m.β < sharpMenuConstant K (m.β / m.η)) :
    UniformLevelPace m K g ↔ sharpMenuConstant K (m.β / m.η) ≤ g := by
  rw [uniformLevelPace_iff_sharpMenuPace_le hζ hξ hη hβ hp₀ hω hK hs]
  rw [sharpMenuPace_eq_max, max_eq_right hgt.le]

/-- A uniform level pace is exactly a uniform majorant of the pointwise least level bounds for
all error sizes and horizons. -/
theorem uniformLevelPace_iff_leastLevelBound {m : MetricPar} {K : ℕ} {g : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hK : 2 ≤ K) :
    UniformLevelPace m K g ↔
      ∀ ε₀ : ℝ, 0 ≤ ε₀ → ∀ n : ℕ,
        LeastInfimum.leastLevelBound m K ε₀ n ≤ g ^ n * ε₀ := by
  constructor
  · intro h ε₀ hε n
    obtain ⟨F, hF⟩ := h ε₀ hε
    unfold LeastInfimum.leastLevelBound
    exact csInf_le
      (LeastInfimum.levelValues_bddBelow hζ hξ hη hβ hp₀ hω hε hK n)
      ⟨fun k => g ^ k * ε₀, F, hF, rfl⟩
  · intro h ε₀ hε
    refine ⟨LeastInfimum.leastPowerBound m K ε₀, ?_⟩
    intro Ar
    refine evenBoundsMenu_mono_bounds (E' := fun n => g ^ n * ε₀)
      (F' := LeastInfimum.leastPowerBound m K ε₀) ?_ (fun _ => le_rfl)
      ((LeastInfimum.evenBoundsAtMost_leastInf hξ hη hβ.le hε) Ar)
    intro n
    exact h ε₀ hε n

/-- The least uniform pace of the pointwise least level bounds over all error sizes is exactly
`sharpMenuPace m K = max (1 + 2β) (C_K(β/η))`. -/
theorem leastLevelBound_uniform_iff_sharpMenuPace_le {m : MetricPar} {K : ℕ} {g : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η) :
    (∀ ε₀ : ℝ, 0 ≤ ε₀ → ∀ n : ℕ,
        LeastInfimum.leastLevelBound m K ε₀ n ≤ g ^ n * ε₀) ↔
      sharpMenuPace m K ≤ g :=
  (uniformLevelPace_iff_leastLevelBound hζ hξ hη hβ hp₀ hω hK).symm.trans
    (uniformLevelPace_iff_sharpMenuPace_le hζ hξ hη hβ hp₀ hω hK hs)

/-- For every pace below the sharp pace there is an edge error size and a horizon whose
pointwise least level bound is strictly larger than `g^n ε₀`. -/
theorem exists_leastLevelBound_gt_of_lt_sharpMenuPace {m : MetricPar} {K : ℕ} {g : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η) (hg : g < sharpMenuPace m K) :
    ∃ ε₀ : ℝ, 0 ≤ ε₀ ∧ ∃ n : ℕ,
      g ^ n * ε₀ < LeastInfimum.leastLevelBound m K ε₀ n := by
  by_contra h
  push_neg at h
  have hU : UniformLevelPace m K g :=
    (uniformLevelPace_iff_leastLevelBound hζ hξ hη hβ hp₀ hω hK).2 h
  exact not_lt_of_ge ((uniformLevelPace_iff_sharpMenuPace_le hζ hξ hη hβ hp₀ hω hK hs).1 hU) hg

end SafeAgents.Rough.MenuLeastPaceM1
