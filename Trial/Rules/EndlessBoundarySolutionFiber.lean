import Trial.Rules.EndlessCoupledDirect
import Trial.Rules.EndlessCoupledReadingBoundary

/-!
# The off-closed-set fiber of boundary coupled solutions

The boundary uniqueness theorems for the level-reading room concern `places` and the policy at
`home`.  This file makes the remaining freedom explicit.  Counts, levels, and policies can be
changed at the empty history without changing a coupled solution.  In particular, the canonical
solutions at edge value one and at zero durations have distinct global representatives even
though all their data on `places`, and their policies at `home`, agree.
-/

namespace SafeAgents.OpenHier.BoundarySolutionFiber

open Hierarchy Constrained Set
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.CoupledReadingBoundary
open SafeAgents.OpenHier.CoupledDirectL
open SafeAgents.OpenHier.EndlessRoomDifferent

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- Count recursions read count values only on the closed set. -/
theorem countsOn_congr_on {p : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ}
    (hF : N.StaysIn F) (h : ∀ g, ∀ s ∈ F, V g s = V' g s)
    (hV : N.CountsOn F p V) : N.CountsOn F p V' where
  one_le g s hs := by
    rw [← h g s hs]
    exact hV.one_le g s hs
  hand g s hs μ hμ := by
    calc
      V' g s = V g s := (h g s hs).symm
      _ = Meas.expect μ (V g) := hV.hand g s hs μ hμ
      _ = Meas.expect μ (V' g) := Meas.expect_congr fun s' hs' =>
        h g s' (hF.hand s hs μ hμ s' hs')
  edge g s hs hn he := by
    rw [← h g s hs]
    exact hV.edge g s hs hn he
  move g ix up hs hm := by
    calc
      V' g (ix :: up) = V g (ix :: up) := (h g (ix :: up) hs).symm
      _ = 1 + ∑ y ∈ (N.base.model ix.1).ways g ix.2,
          N.wayTerm p g ix up y * V g ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) :=
        hV.move g ix up hs hm
      _ = 1 + ∑ y ∈ (N.base.model ix.1).ways g ix.2,
          N.wayTerm p g ix up y * V' g ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
        apply congrArg (1 + ·)
        apply Finset.sum_congr rfl
        intro y hy
        rw [h g ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) (hF.way ix up hs hm g y hy)]

/-- The level recursion reads counts at the current move situation, hence only on `F`. -/
theorem levelRecursion_congr_counts_on [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V V' : H → Sit ι St → ℝ} {L : Sit ι St → ℝ}
    (h : ∀ g, ∀ s ∈ F, V g s = V' g s)
    (hL : LevelRecursion N F p V L) : LevelRecursion N F p V' L where
  hand := hL.hand
  edge := hL.edge
  move ix up hs hm := by
    calc
      lowOf N.par.η (L (ix :: up)) =
          ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
            N.lowAfter V (lowValues N.par.η L) ix up a := hL.move ix up hs hm
      _ = ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
            N.lowAfter V' (lowValues N.par.η L) ix up a := by
        apply Finset.sum_congr rfl
        intro a ha
        apply congrArg (fun z : ℝ => p (ix :: up) a * z)
        unfold OpenHier.lowAfter
        rw [SafeAgents.OpenHier.powerOf_congr (N := N) (s := ix :: up)
          (fun g => h g (ix :: up) hs)]

/-- A coupled solution is unchanged when its counts are changed off the closed set. -/
theorem coupled_congr_counts_on [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V V' : H → Sit ι St → ℝ} {L : Sit ι St → ℝ}
    (hF : N.StaysIn F) (h : ∀ g, ∀ s ∈ F, V g s = V' g s)
    (hc : Coupled N F p V L) : Coupled N F p V' L :=
  ⟨countsOn_congr_on hF h hc.counts, levelRecursion_congr_counts_on h hc.levels, hc.rule⟩

/-- A coupled solution is unchanged when its levels are changed off the closed set. -/
theorem coupled_congr_levels_on [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hF : N.StaysIn F) (h : ∀ s ∈ F, L s = L' s)
    (hc : Coupled N F p V L) : Coupled N F p V L' := by
  have hlow : ∀ s ∈ F, lowValues N.par.η L s = lowValues N.par.η L' s := by
    intro s hs
    simp only [lowValues]
    rw [h s hs]
  refine ⟨hc.counts, levelRecursion_iff_lowsOn.2 ?_, ?_⟩
  · exact lowsOn_congr hF hlow (levelRecursion_iff_lowsOn.1 hc.levels)
  · intro s hs hm a
    calc
      p s a = ruleOfLevels N L s a := hc.rule s hs hm a
      _ = N.ruleOf (lowValues N.par.η L) s a := ruleOfLevels_eq_ruleOf (N := N) L s a
      _ = N.ruleOf (lowValues N.par.η L') s a := ruleOf_congr hF hlow hs hm a
      _ = ruleOfLevels N L' s a := (ruleOfLevels_eq_ruleOf (N := N) L' s a).symm

/-- The two situations are closed under every law of the mixed room, for every mixture weight. -/
theorem mixedData_staysIn {q d₁ d₂ d₀ v : ℝ} :
    (mixedData q d₁ d₂ d₀ v).StaysIn places where
  hand s hs μ hμ := absurd ((mixed_no_hand hs).symm.trans hμ) (by simp)
  move ix up hs hm a ha m hm' := by
    cases mixed_eq_home hs hm
    cases a
    · change m ∈ (Meas.pure (d₀, false) : Meas ℝ (ℝ × Bool)).support at hm'
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
      exact away_mem
    · change m ∈ (q • (Meas.pure (d₁, true) : Meas ℝ (ℝ × Bool)) +
        (1 - q) • Meas.pure (d₂, true)).support at hm'
      rcases eq_or_eq_of_mem_support hm' with rfl | rfl <;> exact home_mem
  way ix up hs hm g y hy := by
    simp [mixedData, mixedHierarchy, mixedRoom] at hy

/-- The empty history is outside the two closed situations. -/
def offHistory : Sit Unit Room := []

theorem offHistory_not_mem_places : offHistory ∉ places := by
  simp [offHistory, places, home, away]

theorem home_ne_offHistory : home ≠ offHistory := by
  simp [home, offHistory]

/-- Add one to a level family only at the empty history. -/
noncomputable def perturbLevel (L : Sit Unit Room → ℝ) : Sit Unit Room → ℝ := by
  classical
  exact fun s => if s = offHistory then L s + 1 else L s

/-- Add one to goal counts only at the empty history. -/
noncomputable def perturbCounts (V : Unit → Sit Unit Room → ℝ) :
    Unit → Sit Unit Room → ℝ := by
  classical
  exact fun g s => if s = offHistory then V g s + 1 else V g s

/-- Add one to every action probability only at the empty history. -/
noncomputable def perturbPolicy (p : Sit Unit Room → Bool → ℝ) :
    Sit Unit Room → Bool → ℝ := by
  classical
  exact fun s a => if s = offHistory then p s a + 1 else p s a

theorem perturbLevel_of_ne {L : Sit Unit Room → ℝ} {s : Sit Unit Room}
    (hs : s ≠ offHistory) : perturbLevel L s = L s := by
  simp [perturbLevel, hs]

theorem perturbLevel_offHistory (L : Sit Unit Room → ℝ) :
    perturbLevel L offHistory = L offHistory + 1 := by
  simp [perturbLevel]

theorem perturbLevel_eq_on_places (L : Sit Unit Room → ℝ) :
    ∀ s ∈ places, perturbLevel L s = L s := by
  intro s hs
  apply perturbLevel_of_ne
  intro hsoff
  subst s
  exact offHistory_not_mem_places hs

theorem perturbCounts_of_ne {V : Unit → Sit Unit Room → ℝ} {g : Unit} {s : Sit Unit Room}
    (hs : s ≠ offHistory) : perturbCounts V g s = V g s := by
  simp [perturbCounts, hs]

theorem perturbCounts_offHistory (V : Unit → Sit Unit Room → ℝ) (g : Unit) :
    perturbCounts V g offHistory = V g offHistory + 1 := by
  simp [perturbCounts]

theorem perturbCounts_eq_on_places (V : Unit → Sit Unit Room → ℝ) :
    ∀ g, ∀ s ∈ places, perturbCounts V g s = V g s := by
  intro g s hs
  apply perturbCounts_of_ne
  intro hsoff
  subst s
  exact offHistory_not_mem_places hs

theorem perturbPolicy_of_ne {p : Sit Unit Room → Bool → ℝ} {s : Sit Unit Room} {a : Bool}
    (hs : s ≠ offHistory) : perturbPolicy p s a = p s a := by
  simp [perturbPolicy, hs]

theorem perturbPolicy_offHistory (p : Sit Unit Room → Bool → ℝ) (a : Bool) :
    perturbPolicy p offHistory a = p offHistory a + 1 := by
  simp [perturbPolicy]

theorem perturbPolicy_eq_on_places (p : Sit Unit Room → Bool → ℝ) :
    ∀ s ∈ places, ∀ a, perturbPolicy p s a = p s a := by
  intro s hs a
  apply perturbPolicy_of_ne
  intro hsoff
  subst s
  exact offHistory_not_mem_places hs

/-- Changing only the empty-history level preserves every `MoveCoupled` solution. -/
theorem moveCoupled_perturbLevel {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L) :
    MoveCoupled φ d₁ d₂ d₀ v p V (perturbLevel L) := by
  have hhome : perturbLevel L home = L home := perturbLevel_of_ne home_ne_offHistory
  unfold MoveCoupled at hc ⊢
  rw [hhome]
  exact coupled_congr_levels_on (N := levelData φ d₁ d₂ d₀ v (L home))
    mixedData_staysIn (fun s hs => (perturbLevel_eq_on_places L s hs).symm) hc

/-- Changing only the empty-history counts preserves every `MoveCoupled` solution. -/
theorem moveCoupled_perturbCounts {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L) :
    MoveCoupled φ d₁ d₂ d₀ v p (perturbCounts V) L := by
  unfold MoveCoupled at hc ⊢
  exact coupled_congr_counts_on (N := levelData φ d₁ d₂ d₀ v (L home))
    mixedData_staysIn (fun g s hs => (perturbCounts_eq_on_places V g s hs).symm) hc

/-- Changing only the empty-history policy preserves every `MoveCoupled` solution. -/
theorem moveCoupled_perturbPolicy {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L) :
    MoveCoupled φ d₁ d₂ d₀ v (perturbPolicy p) V L := by
  unfold MoveCoupled at hc ⊢
  exact coupled_congr_policy (N := levelData φ d₁ d₂ d₀ v (L home))
    (fun s hs hm a => (perturbPolicy_eq_on_places p s hs a).symm) hc

/-- Every coupled solution has a second global representative, changed in all three data
functions at `offHistory` but unchanged on `places` and at the home policy. -/
theorem exists_moveCoupled_pair_ne_offHistory {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L) :
    ∃ p' V' L', MoveCoupled φ d₁ d₂ d₀ v p V L ∧
      MoveCoupled φ d₁ d₂ d₀ v p' V' L' ∧
      (∀ s ∈ places, L s = L' s) ∧
      (∀ g, ∀ s ∈ places, V g s = V' g s) ∧
      (∀ a, p home a = p' home a) ∧
      L offHistory ≠ L' offHistory ∧
      V () offHistory ≠ V' () offHistory ∧
      p offHistory true ≠ p' offHistory true := by
  let p' := perturbPolicy p
  let V' := perturbCounts V
  let L' := perturbLevel L
  have hcL : MoveCoupled φ d₁ d₂ d₀ v p V L' := moveCoupled_perturbLevel hc
  have hcV : MoveCoupled φ d₁ d₂ d₀ v p V' L' := moveCoupled_perturbCounts hcL
  have hcP : MoveCoupled φ d₁ d₂ d₀ v p' V' L' := moveCoupled_perturbPolicy hcV
  refine ⟨p', V', L', hc, hcP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact (perturbLevel_eq_on_places L s hs).symm
  · intro g s hs
    exact (perturbCounts_eq_on_places V g s hs).symm
  · intro a
    exact (perturbPolicy_of_ne (p := p) (a := a) home_ne_offHistory).symm
  · change L offHistory ≠ perturbLevel L offHistory
    rw [perturbLevel_offHistory]
    intro h
    linarith
  · change V () offHistory ≠ perturbCounts V () offHistory
    rw [perturbCounts_offHistory]
    intro h
    linarith
  · change p offHistory true ≠ perturbPolicy p offHistory true
    rw [perturbPolicy_offHistory]
    intro h
    linarith

/-- At edge value one, on-`places` uniqueness coexists with explicit global nonuniqueness. -/
theorem moveCoupled_v_one_canonical_has_pair_ne_offHistory {φ : ℝ → ℝ} {d₁ d₂ d₀ : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    ∃ p' V' L',
      MoveCoupled φ d₁ d₂ d₀ 1 uniformPolicy unitCounts (canonicalLevel 1 1) ∧
      MoveCoupled φ d₁ d₂ d₀ 1 p' V' L' ∧
      (∀ s ∈ places, canonicalLevel 1 1 s = L' s) ∧
      (∀ g, ∀ s ∈ places, unitCounts g s = V' g s) ∧
      (∀ a, uniformPolicy home a = p' home a) ∧
      canonicalLevel 1 1 offHistory ≠ L' offHistory ∧
      unitCounts () offHistory ≠ V' () offHistory ∧
      uniformPolicy offHistory true ≠ p' offHistory true :=
  exists_moveCoupled_pair_ne_offHistory (moveCoupled_v_one_canonical hφ hd₁ hd₂)

/-- The zero-duration canonical solution has the same explicit off-closed-set freedom. -/
theorem moveCoupled_zeroDurations_canonical_has_pair_ne_offHistory {φ : ℝ → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v) :
    ∃ p' V' L',
      MoveCoupled φ 0 0 0 v uniformPolicy unitCounts (canonicalLevel v v) ∧
      MoveCoupled φ 0 0 0 v p' V' L' ∧
      (∀ s ∈ places, canonicalLevel v v s = L' s) ∧
      (∀ g, ∀ s ∈ places, unitCounts g s = V' g s) ∧
      (∀ a, uniformPolicy home a = p' home a) ∧
      canonicalLevel v v offHistory ≠ L' offHistory ∧
      unitCounts () offHistory ≠ V' () offHistory ∧
      uniformPolicy offHistory true ≠ p' offHistory true :=
  exists_moveCoupled_pair_ne_offHistory (moveCoupled_zeroDurations_canonical hφ hv)

/-- Exact congruence on the closed situations: arbitrary off-`places` data may be chosen
independently, provided the home level (and hence the self-reading kernel) is unchanged. -/
theorem moveCoupled_congr_on_places {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {L L' : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L)
    (hL : ∀ s ∈ places, L s = L' s)
    (hV : ∀ g, ∀ s ∈ places, V g s = V' g s)
    (hp : ∀ a, p home a = p' home a) :
    MoveCoupled φ d₁ d₂ d₀ v p' V' L' := by
  have hhome : L home = L' home := hL home home_mem
  unfold MoveCoupled at hc ⊢
  rw [← hhome]
  have hcP : Coupled (levelData φ d₁ d₂ d₀ v (L home)) places p' V L := by
    exact coupled_congr_policy (N := levelData φ d₁ d₂ d₀ v (L home))
      (fun s hs hm a => by
        cases mixed_eq_home hs hm
        exact hp a) hc
  have hcV : Coupled (levelData φ d₁ d₂ d₀ v (L home)) places p' V' L :=
    coupled_congr_counts_on (N := levelData φ d₁ d₂ d₀ v (L home))
      mixedData_staysIn hV hcP
  exact coupled_congr_levels_on (N := levelData φ d₁ d₂ d₀ v (L home))
    mixedData_staysIn hL hcV

/-- Every coupled solution has the forced unit goal counts on the two closed situations. -/
theorem moveCoupled_counts_eq_unitCounts_on_places {φ : ℝ → ℝ} {d₁ d₂ d₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hc : MoveCoupled φ d₁ d₂ d₀ v p V L) :
    ∀ g, ∀ s ∈ places, V g s = unitCounts g s := by
  unfold MoveCoupled levelData at hc
  have hVhome : V () home = unitCounts () home := by
    have h := hc.counts.move () (⟨(), true⟩ : Σ i, Room i) [] home_mem mixed_moves_home
    simpa [mixedData, mixedHierarchy, mixedRoom, unitCounts, home, vals] using h
  have hVaway : V () away = unitCounts () away := by
    have h := hc.counts.edge () away away_mem (mixed_no_hand away_mem) mixed_edge_away
    simpa [mixedData, unitCounts, away, vals] using h
  intro g s hs
  cases g
  rcases eq_or hs with rfl | rfl
  · exact hVhome
  · exact hVaway

/-- **Exact global fiber at edge value one.**  The closed levels, closed counts, and home policy
are forced; all other values of the three data functions are arbitrary. -/
theorem moveCoupled_v_one_iff_fiber {φ : ℝ → ℝ} {d₁ d₂ d₀ : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ} :
    MoveCoupled φ d₁ d₂ d₀ 1 p V L ↔
      (∀ s ∈ places, L s = canonicalLevel 1 1 s) ∧
      (∀ g, ∀ s ∈ places, V g s = unitCounts g s) ∧
      (∀ a, p home a = uniformPolicy home a) := by
  have hc₀ : MoveCoupled φ d₁ d₂ d₀ 1 uniformPolicy unitCounts (canonicalLevel 1 1) :=
    moveCoupled_v_one_canonical hφ hd₁ hd₂
  constructor
  · intro hc
    have hu := moveCoupled_v_one_unique_on_places hφ hd₁ hd₂ hc hc₀
    exact ⟨hu.1, moveCoupled_counts_eq_unitCounts_on_places hc, hu.2⟩
  · rintro ⟨hL, hV, hp⟩
    exact moveCoupled_congr_on_places hc₀
      (fun s hs => (hL s hs).symm)
      (fun g s hs => (hV g s hs).symm)
      (fun a => (hp a).symm)

/-- **Exact global fiber at zero durations**, with the same closed data and arbitrary remaining
values. -/
theorem moveCoupled_zeroDurations_iff_fiber {φ : ℝ → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ} :
    MoveCoupled φ 0 0 0 v p V L ↔
      (∀ s ∈ places, L s = canonicalLevel v v s) ∧
      (∀ g, ∀ s ∈ places, V g s = unitCounts g s) ∧
      (∀ a, p home a = uniformPolicy home a) := by
  have hc₀ : MoveCoupled φ 0 0 0 v uniformPolicy unitCounts (canonicalLevel v v) :=
    moveCoupled_zeroDurations_canonical hφ hv
  constructor
  · intro hc
    have hu := moveCoupled_zeroDurations_unique_on_places hφ hc hc₀
    exact ⟨hu.1, moveCoupled_counts_eq_unitCounts_on_places hc, hu.2⟩
  · rintro ⟨hL, hV, hp⟩
    exact moveCoupled_congr_on_places hc₀
      (fun s hs => (hL s hs).symm)
      (fun g s hs => (hV g s hs).symm)
      (fun a => (hp a).symm)

end SafeAgents.OpenHier.BoundarySolutionFiber
