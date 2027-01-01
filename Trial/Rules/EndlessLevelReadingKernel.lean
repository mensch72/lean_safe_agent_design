import Trial.Rules.EndlessSelfReferentialMoveLaws

/-!
# The level-reading transition kernel reduced to its scalar fixed point
-/

namespace SafeAgents.OpenHier.LevelReadingKernel

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.WholeLow

/-- At unit discount rate, the discounted length is one minus the discount factor. -/
theorem stayExp_one (d : ℝ) : stayExp 1 d = 1 - expFactor 1 d := by
  simp [stayExp]

/-- Every exponential discount factor is positive. -/
theorem expFactor_pos (ω d : ℝ) : 0 < expFactor ω d := by
  exact Real.exp_pos _

/-- At unit rate, a nonnegative duration has discount factor at most one. -/
theorem expFactor_one_le_one {d : ℝ} (hd : 0 ≤ d) : expFactor 1 d ≤ 1 := by
  unfold expFactor
  rw [Real.exp_le_one_iff]
  simp only [one_mul, neg_nonpos]
  exact hd

/-- The zero-soft-exponent rule in the mixed room is uniform on its two actions. -/
theorem mixed_ruleOfLevels_eq_half {q d₁ d₂ d₀ v : ℝ} (L : Sit Unit Room → ℝ) (a : Bool) :
    ruleOfLevels (mixedData q d₁ d₂ d₀ v) L home a = 1 / 2 := by
  simp [ruleOfLevels, Hierarchy.menuAt, mixedData, mixedHierarchy, mixedRoom, unitMetric,
    softRule, home]

/-- The old form of the zero-soft-exponent rule is also uniform. -/
theorem mixed_ruleOf_eq_half {q d₁ d₂ d₀ v : ℝ} (W : Sit Unit Room → ℝ) (a : Bool) :
    (mixedData q d₁ d₂ d₀ v).ruleOf W home a = 1 / 2 := by
  simp [OpenHier.ruleOf, Hierarchy.menuAt, mixedData, mixedHierarchy, mixedRoom, unitMetric,
    softRule, home]

/-- The canonical level family associated with positive home and edge counts. -/
noncomputable def canonicalLevel (v w : ℝ) : Sit Unit Room → ℝ :=
  levelValues 1 (vals v w)

/-- The canonical level at home is the logarithm of the home count. -/
theorem canonicalLevel_home (v w : ℝ) : canonicalLevel v w home = levelL 1 w := by
  rfl

/-- The low values of the canonical levels are the original two counts. -/
theorem lowValues_canonicalLevel {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    lowValues 1 (canonicalLevel v w) = vals v w := by
  funext s
  exact lowOf_levelL one_ne_zero (vals_pos hv hw s)

/-- Unit goal counts have zero present power at home for any family agreeing with them there. -/
theorem mixed_powerOf_eq_zero_of_home_eq_one {q d₁ d₂ d₀ v : ℝ}
    {V : Unit → Sit Unit Room → ℝ} (hV : V () home = 1) :
    (mixedData q d₁ d₂ d₀ v).powerOf V home = 0 := by
  rw [show (mixedData q d₁ d₂ d₀ v).powerOf V home =
    (roomData unitMetric (fun _ : Bool => (0 : ℝ)) ∅
      (fun _ => (0 : Meas ℝ ℝ)) 1 v).powerOf V home from rfl]
  rw [powerOf_eq one_ne_zero]
  norm_num [unitMetric, hV]

/-- The staying contribution also works for any goal family with unit count at home. -/
theorem mixed_lowAfter_home_true_of {q d₁ d₂ d₀ v w : ℝ}
    (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ)
    (hV : V () home = 1) (hW : W home = w) :
    (mixedData q d₁ d₂ d₀ v).lowAfter V W (⟨(), true⟩ : Σ i, Room i) [] true =
      q * (stayExp 1 d₁ + expFactor 1 d₁ * w) +
        (1 - q) * (stayExp 1 d₂ + expFactor 1 d₂ * w) := by
  unfold OpenHier.lowAfter
  rw [show (mixedData q d₁ d₂ d₀ v).powerOf V (⟨(), true⟩ :: []) = 0 from
    mixed_powerOf_eq_zero_of_home_eq_one hV]
  have hW' : W [⟨(), true⟩] = w := hW
  simp [mixedData, mixedHierarchy, mixedRoom, unitMetric, Meas.expect_add, Meas.expect_smul,
    smul_eq_mul, hW']

/-- The leaving contribution also works for any goal family with unit count at home. -/
theorem mixed_lowAfter_home_false_of {q d₁ d₂ d₀ v w : ℝ}
    (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ)
    (hV : V () home = 1) (hW : W away = w) :
    (mixedData q d₁ d₂ d₀ v).lowAfter V W (⟨(), true⟩ : Σ i, Room i) [] false =
      stayExp 1 d₀ + expFactor 1 d₀ * w := by
  unfold OpenHier.lowAfter
  rw [show (mixedData q d₁ d₂ d₀ v).powerOf V (⟨(), true⟩ :: []) = 0 from
    mixed_powerOf_eq_zero_of_home_eq_one hV]
  have hW' : W [⟨(), false⟩] = w := hW
  simp [mixedData, mixedHierarchy, mixedRoom, unitMetric, smul_eq_mul, home, away, hW']

/-- At a root, the affine low-value step and the fractional scalar map give the same equation. -/
theorem selfRoomMap_expFactor_eq_iff_mixedLowStep {φ : ℝ → ℝ} {d₁ d₂ d₀ v w : ℝ}
    (hden : 2 - levelDiscount φ (expFactor 1 d₁) (expFactor 1 d₂) w ≠ 0) :
    selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v w = w ↔
      w = mixedLowStep (φ (levelL 1 w)) d₁ d₂ d₀ v w := by
  have hstep : mixedLowStep (φ (levelL 1 w)) d₁ d₂ d₀ v w =
      1 + (φ (levelL 1 w) * expFactor 1 d₁ +
        (1 - φ (levelL 1 w)) * expFactor 1 d₂) * (w - 1) / 2 +
        expFactor 1 d₀ * (v - 1) / 2 := by
    unfold mixedLowStep
    rw [stayExp_one, stayExp_one, stayExp_one]
    ring
  rw [hstep]
  unfold selfRoomMap roomValueMap levelDiscount mixedDiscount
  unfold levelDiscount mixedDiscount at hden
  field_simp [hden]
  constructor <;> intro h <;> linear_combination -h

/-- Every coupled solution gives a positive fixed point of the scalar level-reading map. -/
theorem moveCoupled_fixedPoint {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L) :
    0 < lowValues 1 L home ∧
      selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v
        (lowValues 1 L home) = lowValues 1 L home := by
  unfold MoveCoupled levelData at hc
  let w := lowValues 1 L home
  change 0 < w ∧ selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v w = w
  have hw : 0 < w := lowOf_pos 1 (L home)
  have hlevel : levelL 1 w = L home := by
    dsimp [w, lowValues]
    exact levelL_lowOf one_ne_zero _
  have hc' : Coupled (mixedData (φ (levelL 1 w)) d₁ d₂ d₀ v) places p V L := by
    simpa only [hlevel] using hc
  have hmoves : (mixedData (φ (levelL 1 w)) d₁ d₂ d₀ v).Moves home := mixed_moves_home
  have hVhome : V () home = 1 := by
    have h := hc'.counts.move () (⟨(), true⟩ : Σ i, Room i) [] home_mem hmoves
    simpa [mixedData, mixedHierarchy, mixedRoom, home] using h
  have hWaway : lowValues 1 L away = v := by
    have h := hc'.levels.edge away away_mem (mixed_no_hand away_mem) mixed_edge_away
    simpa [lowValues, mixedData] using h
  have hp (a : Bool) : p home a = 1 / 2 :=
    (hc'.rule home home_mem hmoves a).trans (mixed_ruleOfLevels_eq_half L a)
  have hmove := hc'.levels.move (⟨(), true⟩ : Σ i, Room i) [] home_mem hmoves
  change w = ∑ a ∈ (Finset.univ : Finset Bool), p home a *
    (mixedData (φ (levelL 1 w)) d₁ d₂ d₀ v).lowAfter V (lowValues 1 L)
      (⟨(), true⟩ : Σ i, Room i) [] a at hmove
  rw [Fintype.sum_bool, hp false, hp true,
    mixed_lowAfter_home_false_of V (lowValues 1 L) hVhome hWaway,
    mixed_lowAfter_home_true_of V (lowValues 1 L) hVhome rfl] at hmove
  have hstep : w = mixedLowStep (φ (levelL 1 w)) d₁ d₂ d₀ v w := by
    unfold mixedLowStep
    linear_combination hmove
  have hdisc : levelDiscount φ (expFactor 1 d₁) (expFactor 1 d₂) w ≤ 1 :=
    levelDiscount_le_one hφ (expFactor_one_le_one hd₁) (expFactor_one_le_one hd₂)
  have hden : 2 - levelDiscount φ (expFactor 1 d₁) (expFactor 1 d₂) w ≠ 0 :=
    (two_sub_pos hdisc).ne'
  exact ⟨hw, (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).2 hstep⟩

/-- A positive scalar fixed point gives a steady solution in the two-situation room. -/
theorem mixed_steady_of_fixedPoint {φ : ℝ → ℝ} {d₁ d₂ d₀ v w : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hv : 0 < v) (hw : 0 < w)
    (hfixed : selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v w = w) :
    (mixedData (φ (levelL 1 w)) d₁ d₂ d₀ v).Steady places uniformPolicy unitCounts (vals v w) := by
  have hdisc : levelDiscount φ (expFactor 1 d₁) (expFactor 1 d₂) w ≤ 1 :=
    levelDiscount_le_one hφ (expFactor_one_le_one hd₁) (expFactor_one_le_one hd₂)
  have hden : 2 - levelDiscount φ (expFactor 1 d₁) (expFactor 1 d₂) w ≠ 0 :=
    (two_sub_pos hdisc).ne'
  have hstep : w = mixedLowStep (φ (levelL 1 w)) d₁ d₂ d₀ v w :=
    (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).1 hfixed
  refine { counts := ?_, lows := ?_, rule := ?_ }
  · refine { one_le := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro g s hs
      change 1 ≤ vals 1 1 s
      exact le_vals le_rfl le_rfl s
    · intro g s hs μ hμ
      rw [mixed_no_hand hs] at hμ
      simp at hμ
    · intro g s hs hn he
      cases mixed_eq_away hs he
      rfl
    · intro g ix up hs hm
      cases mixed_eq_home hs hm
      simp [unitCounts, mixedData, mixedHierarchy, mixedRoom, home, vals]
  · refine { pos := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro s hs
      exact vals_pos hv hw s
    · intro s hs μ hμ
      rw [mixed_no_hand hs] at hμ
      simp at hμ
    · intro s hs hn he
      cases mixed_eq_away hs he
      rfl
    · intro ix up hs hm
      cases mixed_eq_home hs hm
      change w = ∑ a ∈ (Finset.univ : Finset Bool), uniformPolicy home a *
        (mixedData (φ (levelL 1 w)) d₁ d₂ d₀ v).lowAfter unitCounts (vals v w)
          (⟨(), true⟩ : Σ i, Room i) [] a
      rw [mixed_move_eq_lowStep]
      exact hstep
  · intro s hs hm a
    cases mixed_eq_home hs hm
    change 1 / 2 = (mixedData (φ (levelL 1 w)) d₁ d₂ d₀ v).ruleOf (vals v w) home a
    exact (mixed_ruleOf_eq_half (vals v w) a).symm

/-- The explicit canonical coupled solution associated with a positive scalar fixed point. -/
theorem moveCoupled_of_fixedPoint {φ : ℝ → ℝ} {d₁ d₂ d₀ v w : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hv : 0 < v) (hw : 0 < w)
    (hfixed : selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v w = w) :
    MoveCoupled φ d₁ d₂ d₀ v uniformPolicy unitCounts (canonicalLevel v w) := by
  have hs := mixed_steady_of_fixedPoint hφ hd₁ hd₂ hv hw hfixed
  have hc := coupled_of_steady_of_global_pos
    (N := mixedData (φ (levelL 1 w)) d₁ d₂ d₀ v)
    (by norm_num [mixedData, unitMetric]) (vals_pos hv hw) hs
  unfold MoveCoupled levelData
  rw [canonicalLevel_home]
  exact hc

/-- **Existence for the level-reading move law**, with the root and canonical levels explicit. -/
theorem moveCoupled_exists_canonical {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {d₁ d₂ d₀ v : ℝ}
    (hv : 0 < v) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ∃ w ∈ Icc (min 1 v) (max 1 v),
      MoveCoupled φ d₁ d₂ d₀ v uniformPolicy unitCounts (canonicalLevel v w) ∧
        canonicalLevel v w home = levelL 1 w := by
  obtain ⟨w, hwmem, hfix⟩ := selfRoomMap_exists_fixedPoint
    (e₀ := expFactor 1 d₀) (e₁ := expFactor 1 d₁) (e₂ := expFactor 1 d₂)
    hφc hφ hv (expFactor_pos _ _) (expFactor_one_le_one hd₀.le)
    (expFactor_pos _ _) (expFactor_one_le_one hd₁.le)
    (expFactor_pos _ _) (expFactor_one_le_one hd₂.le)
  have hw : 0 < w := (lt_min zero_lt_one hv).trans_le hwmem.1
  exact ⟨w, hwmem, moveCoupled_of_fixedPoint hφ hd₁.le hd₂.le hv hw hfix,
    canonicalLevel_home v w⟩

/-- Existence of some coupled policy, goal counts, and levels for the level-reading move law. -/
theorem moveCoupled_exists {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {d₁ d₂ d₀ v : ℝ}
    (hv : 0 < v) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    ∃ p V L, MoveCoupled φ d₁ d₂ d₀ v p V L := by
  obtain ⟨w, hwmem, hc, hlevel⟩ := moveCoupled_exists_canonical hφc hφ hv hd₀ hd₁ hd₂
  exact ⟨uniformPolicy, unitCounts, canonicalLevel v w, hc⟩

/-- The edge equation for every coupled solution. -/
theorem moveCoupled_lowValues_away {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L) : lowValues 1 L away = v := by
  unfold MoveCoupled levelData at hc
  have h := hc.levels.edge away away_mem (mixed_no_hand away_mem) mixed_edge_away
  simpa [lowValues, mixedData] using h

/-- Any scalar uniqueness principle lifts to the home low value and home level. -/
theorem moveCoupled_unique_of_scalar_unique {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hunique : ∀ x y : ℝ, 0 < x → 0 < y →
      selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v x = x →
      selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v y = y → x = y)
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ v p' V' L') :
    lowValues 1 L home = lowValues 1 L' home ∧ L home = L' home := by
  obtain ⟨hw, hfix⟩ := moveCoupled_fixedPoint hφ hd₁ hd₂ hc
  obtain ⟨hw', hfix'⟩ := moveCoupled_fixedPoint hφ hd₁ hd₂ hc'
  have hlow : lowValues 1 L home = lowValues 1 L' home :=
    hunique _ _ hw hw' hfix hfix'
  exact ⟨hlow, lowOf_inj one_ne_zero hlow⟩

/-- Contraction on the positive half-line gives uniqueness of the coupled home value and level. -/
theorem moveCoupled_unique_of_contractionOn {φ : ℝ → ℝ} {d₁ d₂ d₀ v K : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v x)
        (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v y) ≤
        K * dist x y)
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ v p' V' L') :
    lowValues 1 L home = lowValues 1 L' home ∧ L home = L' home := by
  apply moveCoupled_unique_of_scalar_unique hφ hd₁ hd₂ ?_ hc hc'
  intro x y hx hy hfix hfix'
  exact fixedPoint_unique_of_contractionOn hK0 hK1 hcontract hx hy hfix hfix'

/-- Strict monotonicity of `w - selfRoomMap … w` on the positive half-line gives uniqueness. -/
theorem moveCoupled_unique_of_strictMono_sub {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hmono : StrictMonoOn (fun w => w -
      selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v w) (Ioi 0))
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ v p' V' L') :
    lowValues 1 L home = lowValues 1 L' home ∧ L home = L' home := by
  apply moveCoupled_unique_of_scalar_unique hφ hd₁ hd₂ ?_ hc hc'
  intro x y hx hy hfix hfix'
  exact fixedPoint_unique_of_strictMono_sub hmono hx hy hfix hfix'

/-- Every coupled policy is uniform at the only move situation. -/
theorem moveCoupled_policy_home_eq_half {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L) (a : Bool) : p home a = 1 / 2 := by
  unfold MoveCoupled levelData at hc
  exact (hc.rule home home_mem mixed_moves_home a).trans (mixed_ruleOfLevels_eq_half L a)

/-- Two coupled policies agree at home; values away from move situations are not constrained. -/
theorem moveCoupled_policy_home_eq {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ v p' V' L') (a : Bool) : p home a = p' home a :=
  (moveCoupled_policy_home_eq_half hc a).trans (moveCoupled_policy_home_eq_half hc' a).symm

/-- Equal home levels imply equal levels on both places, by the common edge equation. -/
theorem moveCoupled_levels_on_places_eq_of_home_eq {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ v p' V' L')
    (hhome : L home = L' home) : ∀ s ∈ places, L s = L' s := by
  intro s hs
  rcases eq_or hs with rfl | rfl
  · exact hhome
  · apply lowOf_inj one_ne_zero
    exact (moveCoupled_lowValues_away hc).trans (moveCoupled_lowValues_away hc').symm

/-- Any scalar uniqueness principle gives level uniqueness on `places` and policy uniqueness at home. -/
theorem moveCoupled_unique_on_places_of_scalar_unique {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hunique : ∀ x y : ℝ, 0 < x → 0 < y →
      selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v x = x →
      selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v y = y → x = y)
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ v p' V' L') :
    (∀ s ∈ places, L s = L' s) ∧ ∀ a, p home a = p' home a := by
  have h := moveCoupled_unique_of_scalar_unique hφ hd₁ hd₂ hunique hc hc'
  exact ⟨moveCoupled_levels_on_places_eq_of_home_eq hc hc' h.2,
    moveCoupled_policy_home_eq hc hc'⟩

/-- Contraction gives level uniqueness on `places` and policy uniqueness at home. -/
theorem moveCoupled_unique_on_places_of_contractionOn {φ : ℝ → ℝ} {d₁ d₂ d₀ v K : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v x)
        (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v y) ≤
        K * dist x y)
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ v p' V' L') :
    (∀ s ∈ places, L s = L' s) ∧ ∀ a, p home a = p' home a := by
  apply moveCoupled_unique_on_places_of_scalar_unique hφ hd₁ hd₂ ?_ hc hc'
  intro x y hx hy hfix hfix'
  exact fixedPoint_unique_of_contractionOn hK0 hK1 hcontract hx hy hfix hfix'

/-- Strict monotonicity gives level uniqueness on `places` and policy uniqueness at home. -/
theorem moveCoupled_unique_on_places_of_strictMono_sub {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hmono : StrictMonoOn (fun w => w -
      selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v w) (Ioi 0))
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupled φ d₁ d₂ d₀ v p' V' L') :
    (∀ s ∈ places, L s = L' s) ∧ ∀ a, p home a = p' home a := by
  apply moveCoupled_unique_on_places_of_scalar_unique hφ hd₁ hd₂ ?_ hc hc'
  intro x y hx hy hfix hfix'
  exact fixedPoint_unique_of_strictMono_sub hmono hx hy hfix hfix'

/-- For the canonical representative, coupling is exactly the positive scalar fixed-point equation. -/
theorem moveCoupled_canonical_iff_fixedPoint {φ : ℝ → ℝ} {d₁ d₂ d₀ v w : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hv : 0 < v) (hw : 0 < w) :
    MoveCoupled φ d₁ d₂ d₀ v uniformPolicy unitCounts (canonicalLevel v w) ↔
      selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v w = w := by
  constructor
  · intro hc
    have h := (moveCoupled_fixedPoint hφ hd₁ hd₂ hc).2
    rw [lowValues_canonicalLevel hv hw] at h
    simpa [home, vals] using h
  · exact moveCoupled_of_fixedPoint hφ hd₁ hd₂ hv hw

/-- Coupled existence is equivalent to existence of a positive scalar fixed point. -/
theorem moveCoupled_exists_iff_positive_fixedPoint {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hv : 0 < v) :
    (∃ p V L, MoveCoupled φ d₁ d₂ d₀ v p V L) ↔
      ∃ w : ℝ, 0 < w ∧
        selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v w = w := by
  constructor
  · rintro ⟨p, V, L, hc⟩
    obtain ⟨hw, hfix⟩ := moveCoupled_fixedPoint hφ hd₁ hd₂ hc
    exact ⟨lowValues 1 L home, hw, hfix⟩
  · rintro ⟨w, hw, hfix⟩
    exact ⟨uniformPolicy, unitCounts, canonicalLevel v w,
      moveCoupled_of_fixedPoint hφ hd₁ hd₂ hv hw hfix⟩

/-- The constant one-half level reading. -/
noncomputable def constantHalf : ℝ → ℝ := fun _ => 1 / 2

/-- For constant one-half reading, the scalar map does not depend on its argument. -/
theorem selfRoomMap_constantHalf {e₀ e₁ e₂ v w : ℝ} :
    selfRoomMap constantHalf e₀ e₁ e₂ v w =
      roomValueMap e₀ v (mixedDiscount (1 / 2) e₁ e₂) := by
  rfl

/-- The constant-half scalar map is a zero-contraction on the positive half-line. -/
theorem selfRoomMap_constantHalf_contraction {e₀ e₁ e₂ v : ℝ} :
    ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (selfRoomMap constantHalf e₀ e₁ e₂ v x)
        (selfRoomMap constantHalf e₀ e₁ e₂ v y) ≤ 0 * dist x y := by
  intro x hx y hy
  simp [selfRoomMap_constantHalf]

/-- **Fully explicit existence and uniqueness:** constant half reading, all durations one,
and edge value two.  Levels are unique on `places` and policies at the move situation `home`. -/
theorem moveCoupled_constantHalf_exactly_one :
    ∃ p V L, MoveCoupled constantHalf 1 1 1 2 p V L ∧
      ∀ p' V' L', MoveCoupled constantHalf 1 1 1 2 p' V' L' →
        lowValues 1 L' home = lowValues 1 L home ∧
          (∀ s ∈ places, L' s = L s) ∧ ∀ a, p' home a = p home a := by
  obtain ⟨w, hwmem, hc, hlevel⟩ := moveCoupled_exists_canonical
    (φ := constantHalf) continuous_const (by intro x; norm_num [constantHalf])
    (v := 2) (d₀ := 1) (d₁ := 1) (d₂ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨uniformPolicy, unitCounts, canonicalLevel 2 w, hc, ?_⟩
  intro p' V' L' hc'
  have hcontract : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (selfRoomMap constantHalf (expFactor 1 (1 : ℝ)) (expFactor 1 (1 : ℝ))
        (expFactor 1 (1 : ℝ)) 2 x)
        (selfRoomMap constantHalf (expFactor 1 (1 : ℝ)) (expFactor 1 (1 : ℝ))
        (expFactor 1 (1 : ℝ)) 2 y) ≤ 0 * dist x y := by
    exact selfRoomMap_constantHalf_contraction
  have hφ : ∀ x, constantHalf x ∈ Icc (0 : ℝ) 1 := by
    intro x
    norm_num [constantHalf]
  have hu := moveCoupled_unique_of_contractionOn hφ (by norm_num) (by norm_num)
    (K := 0) (by norm_num) (by norm_num) hcontract hc' hc
  have hplaces := moveCoupled_unique_on_places_of_contractionOn hφ (by norm_num) (by norm_num)
    (K := 0) (by norm_num) (by norm_num) hcontract hc' hc
  exact ⟨hu.1, hplaces.1, hplaces.2⟩

end SafeAgents.OpenHier.LevelReadingKernel
