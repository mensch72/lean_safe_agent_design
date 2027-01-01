import Trial.Rules.EndlessSelfReferentialLevel
import Trial.Rules.EndlessCommonValueAction
import Trial.Rules.EndlessRuleContinuation
import Trial.Rules.EndlessRoomUnique
import Trial.Rules.EndlessPoweredUnique

/-!
# Direct long-term-power formulations of coupled uniqueness

The change of variables `W = lowValues η L` is used only at the boundary between the old and new
statements.  In particular, policy comparison needs no injectivity of `lowOf`; injectivity is
needed only when level families themselves are compared or constructed from arbitrary `W`.
-/

namespace SafeAgents.OpenHier.CoupledDirectL

open Hierarchy Constrained
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.CommonValueAction

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-! ### Congruence and the policy-to-solution uniqueness reduction -/

/-- Count recursions read a policy only at move situations in the closed set. -/
theorem countsOn_congr_policy {p p' : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ}
    (h : ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a)
    (hV : N.CountsOn F p V) : N.CountsOn F p' V := by
  refine ⟨hV.one_le, hV.hand, hV.edge, ?_⟩
  intro g ix up hs hm
  calc
    V g (ix :: up) = 1 + ∑ y ∈ (N.base.model ix.1).ways g ix.2,
        N.wayTerm p g ix up y * V g ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) :=
      hV.move g ix up hs hm
    _ = 1 + ∑ y ∈ (N.base.model ix.1).ways g ix.2,
        N.wayTerm p' g ix up y * V g ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
      apply congrArg (1 + ·)
      apply Finset.sum_congr rfl
      intro y hy
      rw [show N.wayTerm p g ix up y = N.wayTerm p' g ix up y by
        unfold wayTerm
        apply congrArg (fun z : ℝ => termReal N.par.ζ
          ((N.base.model ix.1).wayW g y / N.par.p₀) z)
        apply Finset.sum_congr rfl
        intro a ha
        rw [h (ix :: up) hs hm a]]

/-- Level recursions read a policy only at move situations in the closed set. -/
theorem levelRecursion_congr_policy [Fintype H] {p p' : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ}
    (h : ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a)
    (hL : LevelRecursion N F p V L) : LevelRecursion N F p' V L := by
  refine ⟨hL.hand, hL.edge, ?_⟩
  intro ix up hs hm
  calc
    lowOf N.par.η (L (ix :: up)) = ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
        p (ix :: up) a * N.lowAfter V (lowValues N.par.η L) ix up a := hL.move ix up hs hm
    _ = ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
        p' (ix :: up) a * N.lowAfter V (lowValues N.par.η L) ix up a := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [h (ix :: up) hs hm a]

/-- A coupled solution is unchanged when the policy is changed away from move situations in `F`. -/
theorem coupled_congr_policy [Fintype H] {p p' : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ}
    (h : ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a)
    (hc : Coupled N F p V L) : Coupled N F p' V L := by
  refine ⟨countsOn_congr_policy h hc.counts, levelRecursion_congr_policy h hc.levels, ?_⟩
  intro s hs hm a
  exact (h s hs hm a).symm.trans (hc.rule s hs hm a)

/-- Solutions with the same `lowValues` are the same coupled solution, even if their `L` differ. -/
theorem coupled_of_lowValues_eq [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hlow : lowValues N.par.η L = lowValues N.par.η L')
    (hc : Coupled N F p V L) : Coupled N F p V L' := by
  refine ⟨hc.counts, levelRecursion_iff_lowsOn.2 ?_, ?_⟩
  · rw [← hlow]
    exact levelRecursion_iff_lowsOn.1 hc.levels
  · intro s hs hm a
    calc
      p s a = ruleOfLevels N L s a := hc.rule s hs hm a
      _ = N.ruleOf (lowValues N.par.η L) s a := ruleOfLevels_eq_ruleOf (N := N) L s a
      _ = N.ruleOf (lowValues N.par.η L') s a := by rw [hlow]
      _ = ruleOfLevels N L' s a := (ruleOfLevels_eq_ruleOf (N := N) L' s a).symm

/-- Equal levels on `F` give equal coupled policies at move situations in `F`. -/
theorem coupled_policy_eq_of_levels_eq [Fintype H] (hF : N.StaysIn F)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L')
    (hL : ∀ s ∈ F, L s = L' s) :
    ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a := by
  intro s hs hm a
  rw [hc.rule s hs hm a, hc'.rule s hs hm a,
    ruleOfLevels_eq_ruleOf (N := N), ruleOfLevels_eq_ruleOf (N := N)]
  apply ruleOf_congr hF (fun t ht => by
    change lowOf N.par.η (L t) = lowOf N.par.η (L' t)
    rw [hL t ht]) hs hm a

/-- **Policy uniqueness implies uniqueness of the whole coupled solution on `F`.**  Both policies
are first replaced by one common policy without changing either solution.  Count uniqueness then
identifies the counts, and level uniqueness identifies the levels. -/
theorem coupled_unique_of_policy_eq [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F) (hη : N.par.η ≠ 0)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L')
    (hp : ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a) :
    (∀ g, ∀ s ∈ F, V g s = V' g s) ∧ (∀ s ∈ F, L s = L' s) ∧
      ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a := by
  classical
  let q : Sit ι St → Ar → ℝ := fun s a => if s ∈ F ∧ N.Moves s then p s a else 0
  have hq : ∀ s ∈ F, N.Moves s → ∀ a, q s a = p s a := by
    intro s hs hmoves a
    simp [q, hs, hmoves]
  have hq' : ∀ s ∈ F, N.Moves s → ∀ a, p' s a = q s a := by
    intro s hs hmoves a
    exact (hp s hs hmoves a).symm.trans (hq s hs hmoves a).symm
  have hcq : Coupled N F q V L := coupled_congr_policy (fun s hs hmoves a => (hq s hs hmoves a).symm) hc
  have hcq' : Coupled N F q V' L' := coupled_congr_policy hq' hc'
  have hqlaws : N.LawsIn F q := (steady_of_coupled hcq).laws hm
  have hV : ∀ g, ∀ s ∈ F, V g s = V' g s :=
    CountsOn.unique hH hS hF hqlaws hcq.counts hcq'.counts
  have hlow' : N.LowsOn F q V (lowValues N.par.η L') := by
    apply LowsOn.of_counts (V := V') (V' := V) (fun g s hs => (hV g s hs).symm)
    exact (steady_of_coupled hcq').lows
  have hlevels' : LevelRecursion N F q V L' := levelRecursion_iff_lowsOn.2 hlow'
  exact ⟨hV, LevelRecursion.unique hH hS hF hT hη hqlaws hcq.levels hlevels', hp⟩

/-! ### The degenerate exponent and empty menus -/

/-- At zero exponent all level families have the same low values. -/
theorem lowValues_of_eta_eq_zero (hη : N.par.η = 0) (L : Sit ι St → ℝ) :
    lowValues N.par.η L = fun _ => 1 := by
  funext s
  simp [lowValues, lowOf, hη]

/-- At `η = 0`, an arbitrary relabelling of the level family preserves a coupled solution. -/
theorem coupled_relabel_of_eta_eq_zero [Fintype H] (hη : N.par.η = 0)
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) : Coupled N F p V L' := by
  apply coupled_of_lowValues_eq (L := L) (L' := L') ?_ hc
  rw [lowValues_of_eta_eq_zero hη L, lowValues_of_eta_eq_zero hη L']

/-- **Exact loss of level identifiability at `η = 0`.**  At every situation of `F`, another coupled
level family can differ there while all policies, counts, low values, and rules stay unchanged. -/
theorem exists_coupled_level_ne_of_eta_eq_zero [Fintype H] (hη : N.par.η = 0)
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ}
    (hc : Coupled N F p V L) {s : Sit ι St} (_hs : s ∈ F) :
    ∃ L' : Sit ι St → ℝ, Coupled N F p V L' ∧ L' s ≠ L s := by
  classical
  let L' : Sit ι St → ℝ := fun t => L t + if t = s then 1 else 0
  refine ⟨L', coupled_relabel_of_eta_eq_zero hη hc, ?_⟩
  simp [L']

/-- An empty robot menu at a move situation makes the level recursion inconsistent. -/
theorem not_levelRecursion_of_empty_menu [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} (ix : Σ i, St i) (up : Sit ι St)
    (hs : ix :: up ∈ F) (hm : N.Moves (ix :: up))
    (hmenu : (N.base.model ix.1).robotMenu ix.2 = ∅) :
    ¬ LevelRecursion N F p V L := by
  intro hL
  have e := hL.move ix up hs hm
  rw [hmenu] at e
  simp only [Finset.sum_empty] at e
  exact (lowOf_pos N.par.η (L (ix :: up))).ne' e

/-- Consequently an empty move menu rules out coupled existence; uniqueness is only vacuous. -/
theorem not_coupled_of_empty_menu [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} (ix : Σ i, St i) (up : Sit ι St)
    (hs : ix :: up ∈ F) (hm : N.Moves (ix :: up))
    (hmenu : (N.base.model ix.1).robotMenu ix.2 = ∅) :
    ¬ Coupled N F p V L := by
  intro hc
  exact not_levelRecursion_of_empty_menu ix up hs hm hmenu hc.levels

/-! ### Zero softmax exponent -/

/-- At `β = 0`, the explicit level rule is independent of the whole level family. -/
theorem ruleOfLevels_eq_of_beta_eq_zero (hβ : N.par.β = 0) (L L' : Sit ι St → ℝ)
    (s : Sit ι St) (a : Ar) : ruleOfLevels N L s a = ruleOfLevels N L' s a := by
  rw [ruleOfLevels_eq_ruleOf (N := N), ruleOfLevels_eq_ruleOf (N := N)]
  exact ruleOf_eq_of_beta_eq_zero hβ _ _ s a

/-- **Direct-`L` uniqueness at `β = 0`.**  No soundness, time, menu, or nonzero-`η` hypothesis is
needed to compare two coupled solutions that are already given. -/
theorem coupled_policy_unique_of_beta_eq_zero [Fintype H] (hβ : N.par.β = 0)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L') :
    ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a := by
  intro s hs hm a
  rw [hc.rule s hs hm a, hc'.rule s hs hm a]
  exact ruleOfLevels_eq_of_beta_eq_zero hβ L L' s a

/-- At `β = 0`, policy equality also gives count and level equality under the standard hypotheses. -/
theorem coupled_unique_of_beta_eq_zero [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F) (hη : N.par.η ≠ 0)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty) (hβ : N.par.β = 0)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L') :
    (∀ g, ∀ s ∈ F, V g s = V' g s) ∧ (∀ s ∈ F, L s = L' s) ∧
      ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a :=
  coupled_unique_of_policy_eq hH hS hF hT hη hm hc hc'
    (coupled_policy_unique_of_beta_eq_zero hβ hc hc')

/-- Existence and direct-`L` uniqueness at zero exponent.  Nonzero `η` is used for existence of an
`L` representative, not for the policy comparison itself. -/
theorem coupled_exactly_one_of_beta_eq_zero [Fintype H] (hH : N.base.HandLaw)
    (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F) (hη : N.par.η ≠ 0)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty) (hβ : N.par.β = 0)
    (hV : ∀ p, N.LawsIn F p → ∃ V, N.CountsOn F p V) :
    ∃ p V L, N.LawsIn F p ∧ Coupled N F p V L ∧
      ∀ p' V' L', Coupled N F p' V' L' →
        (∀ g, ∀ s ∈ F, V' g s = V g s) ∧ (∀ s ∈ F, L' s = L s) ∧
          ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, L, hp, hc⟩ := coupled_exists hH hS hF hT hη hm hV
  refine ⟨p, V, L, hp, hc, fun p' V' L' hc' => ?_⟩
  exact coupled_unique_of_beta_eq_zero hH hS hF hT hη hm hβ hc' hc

/-! ### Same-time moves and no human hand -/

/-- Direct-`L` form of `Steady.eq_of_same`: equal present power gives equal coupled policies. -/
theorem coupled_policy_unique_of_same [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (h0 : 0 ≤ N.par.β) (h1 : N.par.β ≤ N.par.η) (h2 : 0 < N.par.η)
    (hT : N.SameTime F) (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L')
    (hP : ∀ s ∈ F, N.Moves s → N.powerOf V s = N.powerOf V' s) :
    ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a :=
  (Steady.eq_of_same hH hS hF h0 h1 h2 hT hm
    (steady_of_coupled hc) (steady_of_coupled hc') hP).2

/-- Same-time uniqueness, including counts and levels, when present power is fixed. -/
theorem coupled_unique_of_same [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (h0 : 0 ≤ N.par.β) (h1 : N.par.β ≤ N.par.η) (h2 : 0 < N.par.η)
    (hT : N.SameTime F) (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L')
    (hP : ∀ s ∈ F, N.Moves s → N.powerOf V s = N.powerOf V' s) :
    (∀ g, ∀ s ∈ F, V g s = V' g s) ∧ (∀ s ∈ F, L s = L' s) ∧
      ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a :=
  coupled_unique_of_policy_eq hH hS hF (hT.timeRuns hS) h2.ne' hm hc hc'
    (coupled_policy_unique_of_same hH hS hF h0 h1 h2 hT hm hc hc' hP)

/-- `NoHand` supplies the equal-power hypothesis for two arbitrary coupled solutions. -/
theorem coupled_unique_of_same_noHand [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (h0 : 0 ≤ N.par.β) (h1 : N.par.β ≤ N.par.η) (h2 : 0 < N.par.η)
    (hT : N.SameTime F) (hN : N.NoHand F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L') :
    (∀ g, ∀ s ∈ F, V g s = V' g s) ∧ (∀ s ∈ F, L s = L' s) ∧
      ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a := by
  have hp : N.LawsIn F p := (steady_of_coupled hc).laws hm
  have hp' : N.LawsIn F p' := (steady_of_coupled hc').laws hm
  have e : ∀ g, ∀ s ∈ F, V' g s = V g s := fun g =>
    hc'.counts.unique hH hS hF hp' (hc.counts.of_noHand hN hm hp hp') g
  have hP : ∀ s ∈ F, N.Moves s → N.powerOf V s = N.powerOf V' s := by
    intro s hs hmoves
    unfold powerOf
    exact congrArg _ (funext fun g => congrArg _ (e g s hs).symm)
  exact coupled_unique_of_same hH hS hF h0 h1 h2 hT hm hc hc' hP

/-- Existence and full direct-`L` uniqueness for same-time moves with no human hand. -/
theorem coupled_exactly_one_of_same_noHand [Fintype H] (hH : N.base.HandLaw)
    (hS : N.Sound) (hF : N.StaysIn F) (h0 : 0 ≤ N.par.β) (h1 : N.par.β ≤ N.par.η)
    (h2 : 0 < N.par.η) (hT : N.SameTime F) (hN : N.NoHand F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hV : ∀ p, N.LawsIn F p → ∃ V, N.CountsOn F p V) :
    ∃ p V L, N.LawsIn F p ∧ Coupled N F p V L ∧
      ∀ p' V' L', Coupled N F p' V' L' →
        (∀ g, ∀ s ∈ F, V' g s = V g s) ∧ (∀ s ∈ F, L' s = L s) ∧
          ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, L, hp, hc⟩ := coupled_exists hH hS hF (hT.timeRuns hS) h2.ne' hm hV
  refine ⟨p, V, L, hp, hc, fun p' V' L' hc' => ?_⟩
  exact coupled_unique_of_same_noHand hH hS hF h0 h1 h2 hT hN hm hc' hc

/-! ### A common level family -/

/-- A common `LevelRecursion` is exactly the old common-`LowsOn` hypothesis at `lowValues η L₀`. -/
theorem lowsOn_common_of_levelCommon [Fintype H] {L₀ : Sit ι St → ℝ}
    (hCommon : ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → LevelRecursion N F q U L₀) :
    ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → N.LowsOn F q U (lowValues N.par.η L₀) :=
  fun q U hq hU => levelRecursion_iff_lowsOn.1 (hCommon q U hq hU)

/-- **Common-level policy uniqueness needs no injectivity of `lowOf`, hence no `η ≠ 0`.** -/
theorem coupled_policy_unique_of_common_levels [Fintype H] (hH : N.base.HandLaw)
    (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty) {L₀ : Sit ι St → ℝ}
    (hCommon : ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → LevelRecursion N F q U L₀)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L') :
    ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a :=
  SafeAgents.OpenHier.CommonValueUnique.steady_policy_unique hH hS hF hT hm
    (lowsOn_common_of_levelCommon hCommon) (steady_of_coupled hc) (steady_of_coupled hc')

/-- With `η ≠ 0`, common levels identify the whole coupled solution on `F`. -/
theorem coupled_unique_of_common_levels [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F) (hη : N.par.η ≠ 0)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty) {L₀ : Sit ι St → ℝ}
    (hCommon : ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → LevelRecursion N F q U L₀)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L') :
    (∀ g, ∀ s ∈ F, V g s = V' g s) ∧ (∀ s ∈ F, L s = L' s) ∧
      ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a :=
  coupled_unique_of_policy_eq hH hS hF hT hη hm hc hc'
    (coupled_policy_unique_of_common_levels hH hS hF hT hm hCommon hc hc')

/-- Existence and full uniqueness from a common direct-`L` recursion. -/
theorem coupled_exactly_one_of_common_levels [Fintype H] (hH : N.base.HandLaw)
    (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F) (hη : N.par.η ≠ 0)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hV : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U) {L₀ : Sit ι St → ℝ}
    (hCommon : ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → LevelRecursion N F q U L₀) :
    ∃ p V L, N.LawsIn F p ∧ Coupled N F p V L ∧
      ∀ p' V' L', Coupled N F p' V' L' →
        (∀ g, ∀ s ∈ F, V' g s = V g s) ∧ (∀ s ∈ F, L' s = L s) ∧
          ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, L, hp, hc⟩ := coupled_exists hH hS hF hT hη hm hV
  refine ⟨p, V, L, hp, hc, fun p' V' L' hc' => ?_⟩
  exact coupled_unique_of_common_levels hH hS hF hT hη hm hCommon hc' hc

/-! ### Action equations written with levels -/

/-- Action-wise common-value equations directly in `L`.  Positivity is automatic for `lowValues`,
so unlike `ActionEquations` this predicate has no separate positivity field. -/
def LevelActionEquations [Fintype H] (P : Sit ι St → ℝ) (L : Sit ι St → ℝ) : Prop :=
  (∀ s ∈ F, ∀ μ, N.base.hand s = some μ →
    lowOf N.par.η (L s) = Meas.expect μ (lowValues N.par.η L)) ∧
  (∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
    lowOf N.par.η (L s) = N.edgeVL s) ∧
  (∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
      lowOf N.par.η (L (ix :: up)) =
        lowAfterPower (N := N) P (lowValues N.par.η L) ix up a)

/-- The direct-level action equations are exactly the old action equations at `lowValues η L`. -/
theorem levelActionEquations_iff_actionEquations [Fintype H] {P L : Sit ι St → ℝ} :
    LevelActionEquations (N := N) (F := F) P L ↔
      ActionEquations (N := N) (F := F) P (lowValues N.par.η L) := by
  constructor
  · rintro ⟨hh, he, hm⟩
    refine ⟨?_, hh, he, hm⟩
    intro s hs
    exact lowOf_pos N.par.η (L s)
  · rintro ⟨hp, hh, he, hm⟩
    exact ⟨hh, he, hm⟩

/-- Action-wise level equations give a common `LevelRecursion` for every lawful policy and counts. -/
theorem levelCommon_of_levelActionEquations [Fintype H] {P L₀ : Sit ι St → ℝ}
    (hPower : ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → ∀ s ∈ F, N.powerOf U s = P s)
    (hL₀ : LevelActionEquations (N := N) (F := F) P L₀) :
    ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → LevelRecursion N F q U L₀ := by
  intro q U hq hU
  apply levelRecursion_iff_lowsOn.2
  apply common_of_actionEquations hPower ?_ hq hU
  exact levelActionEquations_iff_actionEquations.1 hL₀

/-- Action-equation policy uniqueness in direct-`L` form, again without `η ≠ 0`. -/
theorem coupled_policy_unique_of_levelActionEquations [Fintype H]
    (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty) {P L₀ : Sit ι St → ℝ}
    (hPower : ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → ∀ s ∈ F, N.powerOf U s = P s)
    (hL₀ : LevelActionEquations (N := N) (F := F) P L₀)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L') :
    ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a :=
  coupled_policy_unique_of_common_levels hH hS hF hT hm
    (levelCommon_of_levelActionEquations hPower hL₀) hc hc'

/-- Full direct-`L` uniqueness from policy-independent power and action-wise level equations. -/
theorem coupled_unique_of_levelActionEquations [Fintype H]
    (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hη : N.par.η ≠ 0) (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {P L₀ : Sit ι St → ℝ}
    (hPower : ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → ∀ s ∈ F, N.powerOf U s = P s)
    (hL₀ : LevelActionEquations (N := N) (F := F) P L₀)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L') :
    (∀ g, ∀ s ∈ F, V g s = V' g s) ∧ (∀ s ∈ F, L s = L' s) ∧
      ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a :=
  coupled_unique_of_policy_eq hH hS hF hT hη hm hc hc'
    (coupled_policy_unique_of_levelActionEquations hH hS hF hT hm hPower hL₀ hc hc')

/-- Existence and uniqueness from the direct-level action equations. -/
theorem coupled_exactly_one_of_levelActionEquations [Fintype H]
    (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hη : N.par.η ≠ 0) (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hV : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U) {P L₀ : Sit ι St → ℝ}
    (hPower : ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → ∀ s ∈ F, N.powerOf U s = P s)
    (hL₀ : LevelActionEquations (N := N) (F := F) P L₀) :
    ∃ p V L, N.LawsIn F p ∧ Coupled N F p V L ∧
      ∀ p' V' L', Coupled N F p' V' L' →
        (∀ g, ∀ s ∈ F, V' g s = V g s) ∧ (∀ s ∈ F, L' s = L s) ∧
          ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, L, hp, hc⟩ := coupled_exists hH hS hF hT hη hm hV
  refine ⟨p, V, L, hp, hc, fun p' V' L' hc' => ?_⟩
  exact coupled_unique_of_levelActionEquations hH hS hF hT hη hm hPower hL₀ hc' hc

/-! ### Action-independent move laws -/

/-- A reference coupled solution is a common level recursion when all menu actions have the same
move law and present power is policy-independent. -/
theorem levelCommon_of_moveLawsIndependent [Fintype H]
    [DecidableEq (Sit ι St)] [DecidableEq Ar]
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hCounts : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U) {P : Sit ι St → ℝ}
    (hPower : ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → ∀ s ∈ F, N.powerOf U s = P s)
    (hMove : MoveLawsIndependent (N := N) (F := F))
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ}
    (hc : Coupled N F p V L) :
    ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → LevelRecursion N F q U L := by
  have hs := steady_of_coupled hc
  have hp : N.LawsIn F p := hs.laws hm
  have hW := common_of_moveLawsIndependent hp hCounts hPower hs.counts hs.lows hm hMove
  intro q U hq hU
  exact levelRecursion_iff_lowsOn.2 (hW q U hq hU)

/-- Direct-`L` policy uniqueness for action-independent move laws; no `η ≠ 0` is needed. -/
theorem coupled_policy_unique_of_moveLawsIndependent [Fintype H]
    [DecidableEq (Sit ι St)] [DecidableEq Ar]
    (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hCounts : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U) {P : Sit ι St → ℝ}
    (hPower : ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → ∀ s ∈ F, N.powerOf U s = P s)
    (hMove : MoveLawsIndependent (N := N) (F := F))
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L') :
    ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a :=
  coupled_policy_unique_of_common_levels hH hS hF hT hm
    (levelCommon_of_moveLawsIndependent hm hCounts hPower hMove hc) hc hc'

/-- Full direct-`L` uniqueness for action-independent move laws. -/
theorem coupled_unique_of_moveLawsIndependent [Fintype H]
    [DecidableEq (Sit ι St)] [DecidableEq Ar]
    (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hη : N.par.η ≠ 0) (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hCounts : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U) {P : Sit ι St → ℝ}
    (hPower : ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → ∀ s ∈ F, N.powerOf U s = P s)
    (hMove : MoveLawsIndependent (N := N) (F := F))
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hc : Coupled N F p V L) (hc' : Coupled N F p' V' L') :
    (∀ g, ∀ s ∈ F, V g s = V' g s) ∧ (∀ s ∈ F, L s = L' s) ∧
      ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a :=
  coupled_unique_of_policy_eq hH hS hF hT hη hm hc hc'
    (coupled_policy_unique_of_moveLawsIndependent hH hS hF hT hm hCounts hPower hMove hc hc')

/-- Existence and full uniqueness when move laws are independent of the selected action. -/
theorem coupled_exactly_one_of_moveLawsIndependent [Fintype H]
    [DecidableEq (Sit ι St)] [DecidableEq Ar]
    (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hη : N.par.η ≠ 0) (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hCounts : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U) {P : Sit ι St → ℝ}
    (hPower : ∀ (q : Sit ι St → Ar → ℝ) (U : H → Sit ι St → ℝ),
      N.LawsIn F q → N.CountsOn F q U → ∀ s ∈ F, N.powerOf U s = P s)
    (hMove : MoveLawsIndependent (N := N) (F := F)) :
    ∃ p V L, N.LawsIn F p ∧ Coupled N F p V L ∧
      ∀ p' V' L', Coupled N F p' V' L' →
        (∀ g, ∀ s ∈ F, V' g s = V g s) ∧ (∀ s ∈ F, L' s = L s) ∧
          ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, L, hp, hc⟩ := coupled_exists hH hS hF hT hη hm hCounts
  refine ⟨p, V, L, hp, hc, fun p' V' L' hc' => ?_⟩
  exact coupled_unique_of_moveLawsIndependent hH hS hF hT hη hm hCounts hPower hMove hc' hc

/-- **Transfer any steady policy-uniqueness theorem to the coupled `L` system.**  The reference
steady solution supplies the coupled witness; every competing coupled solution is sent back to a
steady solution for the policy comparison, after which count and level uniqueness follow. -/
theorem coupled_exactly_one_of_steady_policy_unique [Fintype H]
    (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hη : N.par.η ≠ 0) (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ}
    (hc : N.Steady F p V W)
    (hunique : ∀ p' V' W', N.Steady F p' V' W' →
      ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a) :
    ∃ L, Coupled N F p V L ∧
      ∀ p' V' L', Coupled N F p' V' L' →
        (∀ g, ∀ s ∈ F, V' g s = V g s) ∧ (∀ s ∈ F, L' s = L s) ∧
          ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨L, hL⟩ := exists_coupled_of_steady hF hη hc
  refine ⟨L, hL, fun p' V' L' hc' => ?_⟩
  have hp' : ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a :=
    hunique p' V' (lowValues N.par.η L') (steady_of_coupled hc')
  exact coupled_unique_of_policy_eq hH hS hF hT hη hm hc' hL hp'

end SafeAgents.OpenHier.CoupledDirectL

/-! ### Concrete one-room and chain instances -/

namespace SafeAgents.OpenHier.CoupledRoomL

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.CoupledDirectL

variable {m : MetricPar} {d : Bool → ℝ} {aim : Bool → Meas ℝ ℝ} {v : ℝ}

/-- **The action-dependent-duration one-room criterion, stated entirely with coupled levels `L`.**
Positive durations replace `SameTime`; the conclusion includes counts, levels, and policy on `F`. -/
theorem coupled_exactly_one_of_positiveDurations (hx : m.ξ ≠ 0) (hp₀ : 0 ≤ m.p₀)
    (hζ : 0 < m.ζ) (hr : 0 < m.ωr) (hβ0 : 0 ≤ m.β) (hβη : m.β ≤ m.η) (hη : 0 < m.η)
    (hd : ∀ a, 0 < d a) (ha : ∀ a, Meas.NonNeg (aim a)) (hv : 0 < v) :
    ∃ p V L, (roomData m d ∅ aim 1 v).LawsIn places p ∧
      Coupled (roomData m d ∅ aim 1 v) places p V L ∧
      ∀ p' V' L', Coupled (roomData m d ∅ aim 1 v) places p' V' L' →
        (∀ g, ∀ s ∈ places, V' g s = V g s) ∧ (∀ s ∈ places, L' s = L s) ∧
          ∀ s ∈ places, (roomData m d ∅ aim 1 v).Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, W, hp, hc, hunique⟩ :=
    SafeAgents.OpenHier.EndlessRoomDifferent.RoomUnique.steady_exactly_one_of_positiveDurations
      hx hp₀ hζ hr hβ0 hβη hη hd ha hv
  have hS : (roomData m d ∅ aim 1 v).Sound :=
    SafeAgents.OpenHier.EndlessRoomDifferent.sound hp₀ hζ hr (fun a => (hd a).le) ha le_rfl hv
  have hm : ∀ s ∈ places, (roomData m d ∅ aim 1 v).Moves s →
      ((roomData m d ∅ aim 1 v).base.menuAt s).Nonempty :=
    fun _ hs hs' => SafeAgents.OpenHier.EndlessRoomDifferent.menu hs hs'
  obtain ⟨L, hL, huniqueL⟩ := coupled_exactly_one_of_steady_policy_unique
    SafeAgents.OpenHier.EndlessRoomDifferent.handLaw hS
    SafeAgents.OpenHier.EndlessRoomDifferent.staysIn
    (SafeAgents.OpenHier.EndlessRoomDifferent.timeRuns hd) hη.ne' hm hc hunique
  exact ⟨p, V, L, hp, hL, huniqueL⟩

end SafeAgents.OpenHier.CoupledRoomL

namespace SafeAgents.OpenHier.CoupledPoweredChainL

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.CoupledDirectL

variable {m : MetricPar} {d : Place → Bool → ℝ} {v : ℝ}

/-- **The powered-chain criterion in direct-`L` form**, with full uniqueness on the three places. -/
theorem coupled_exactly_one_of_positiveDurations (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hζ : 0 < m.ζ) (hr : 0 < m.ωr) (hβ0 : 0 ≤ m.β) (hβη : m.β ≤ m.η) (hη : 0 < m.η)
    (hd : ∀ x a, 0 < d x a) (hv : 0 < v) :
    ∃ p V L, (SafeAgents.OpenHier.PoweredChain.poweredData m d v).LawsIn places p ∧
      Coupled (SafeAgents.OpenHier.PoweredChain.poweredData m d v) places p V L ∧
      ∀ p' V' L', Coupled (SafeAgents.OpenHier.PoweredChain.poweredData m d v) places p' V' L' →
        (∀ g, ∀ s ∈ places, V' g s = V g s) ∧ (∀ s ∈ places, L' s = L s) ∧
          ∀ s ∈ places, (SafeAgents.OpenHier.PoweredChain.poweredData m d v).Moves s →
            ∀ a, p' s a = p s a := by
  obtain ⟨p, V, W, hp, hc, hunique⟩ :=
    SafeAgents.OpenHier.PoweredChain.steady_exactly_one_of_positiveDurations
      hx hp₀ hζ hr hβ0 hβη hη hd hv
  have hS : (SafeAgents.OpenHier.PoweredChain.poweredData m d v).Sound :=
    SafeAgents.OpenHier.PoweredChain.sound hp₀ hζ hr (fun x a => (hd x a).le) hv
  have hm : ∀ s ∈ places, (SafeAgents.OpenHier.PoweredChain.poweredData m d v).Moves s →
      ((SafeAgents.OpenHier.PoweredChain.poweredData m d v).base.menuAt s).Nonempty :=
    fun _ hs hs' => SafeAgents.OpenHier.PoweredChain.menu hs hs'
  obtain ⟨L, hL, huniqueL⟩ := coupled_exactly_one_of_steady_policy_unique
    SafeAgents.OpenHier.PoweredChain.handLaw hS
    SafeAgents.OpenHier.PoweredChain.staysIn
    (SafeAgents.OpenHier.PoweredChain.timeRuns hd) hη.ne' hm hc hunique
  exact ⟨p, V, L, hp, hL, huniqueL⟩

end SafeAgents.OpenHier.CoupledPoweredChainL

namespace SafeAgents.OpenHier.CoupledAcyclicChainL

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.OpenHier.VaryingPowerChain
open SafeAgents.OpenHier.VaryingPowerCommon
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.CoupledDirectL

variable {m : MetricPar} {d : Place → Bool → ℝ}

/-- **The acyclic three-situation common-value model in direct-`L` form.**  Equal upper durations
suffice; lower durations may differ.  The extra `hη` constructs the level representative and also
upgrades the old policy-only conclusion to count and level uniqueness. -/
theorem coupled_exactly_one_of_zeta_one_arbitrary_p0 (hζ : m.ζ = 1) (hp₀ : 0 < m.p₀)
    (hξ : m.ξ ≠ 0) (hη : m.η ≠ 0) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (hupper : d Place.upper false = d Place.upper true) :
    ∃ p V L, (commonData m d).LawsIn SafeAgents.OpenHier.VaryingPowerChain.places p ∧ Coupled (commonData m d) SafeAgents.OpenHier.VaryingPowerChain.places p V L ∧
      ∀ p' V' L', Coupled (commonData m d) SafeAgents.OpenHier.VaryingPowerChain.places p' V' L' →
        (∀ g, ∀ s ∈ SafeAgents.OpenHier.VaryingPowerChain.places, V' g s = V g s) ∧ (∀ s ∈ SafeAgents.OpenHier.VaryingPowerChain.places, L' s = L s) ∧
          ∀ s ∈ SafeAgents.OpenHier.VaryingPowerChain.places, (commonData m d).Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, W, hp, hc, hunique⟩ :=
    SafeAgents.OpenHier.VaryingPowerP0.steady_exactly_one_of_zeta_one_arbitrary_p0
      hζ hp₀ hξ hr hd hupper
  have hS : (commonData m d).Sound :=
    SafeAgents.OpenHier.VaryingPowerP0.sound_common_of_zeta_one hζ hp₀ hr hd
  have hm : ∀ s ∈ SafeAgents.OpenHier.VaryingPowerChain.places, (commonData m d).Moves s → ((commonData m d).base.menuAt s).Nonempty :=
    fun _ hs hs' => SafeAgents.OpenHier.VaryingPowerChain.menu hs hs'
  obtain ⟨L, hL, huniqueL⟩ := coupled_exactly_one_of_steady_policy_unique
    SafeAgents.OpenHier.VaryingPowerChain.handLaw hS
    SafeAgents.OpenHier.VaryingPowerChain.staysIn
    (SafeAgents.OpenHier.VaryingPowerChain.timeRuns hd) hη hm hc hunique
  exact ⟨p, V, L, hp, hL, huniqueL⟩

end SafeAgents.OpenHier.CoupledAcyclicChainL
