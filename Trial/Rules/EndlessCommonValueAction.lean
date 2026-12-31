import Trial.Rules.EndlessCommonValue
import Trial.Rules.EndlessCountPowerInvariance
import Trial.Rules.EndlessVaryingPowerCommon

/-!
# A common long-term value is an action-wise fixed-point condition

When the present power is independent of the lawful policy and of the chosen count solution,
the universal quantification over policies in the definition of a common value can be removed.
A value is common exactly when it is positive, satisfies the hand-over and edge equations, and
satisfies the *same* long-term equation for every individual menu action.  Point-mass policies
prove necessity; normalization of a lawful policy proves sufficiency.
-/

namespace SafeAgents.OpenHier.CommonValueAction

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- The move contribution with a prescribed present-power function `P`, rather than a count
solution.  This is the scalar equation in which a common-value criterion can be stated without
quantifying over policies or counts. -/
noncomputable def lowAfterPower [Fintype H] (P : Sit ι St → ℝ) (W : Sit ι St → ℝ)
    (ix : Σ i, St i) (up : Sit ι St) (a : Ar) : ℝ :=
  Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
    (2 : ℝ) ^ (-(N.par.η * P (ix :: up))) * stayExp N.par.ωr m.1 +
      expFactor N.par.ωr m.1 * W ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)

/-- The action-wise equations for a candidate common long-term value. -/
def ActionEquations [Fintype H] (P : Sit ι St → ℝ) (W : Sit ι St → ℝ) : Prop :=
  (∀ s ∈ F, 0 < W s) ∧
  (∀ s ∈ F, ∀ μ, N.base.hand s = some μ → W s = Meas.expect μ W) ∧
  (∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true → W s = N.edgeVL s) ∧
  (∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
      W (ix :: up) = lowAfterPower (N := N) P W ix up a)

/-- Replacing the count solution by its prescribed power does not change a move contribution. -/
theorem lowAfter_eq_lowAfterPower [Fintype H] {V : H → Sit ι St → ℝ}
    {P : Sit ι St → ℝ} {W : Sit ι St → ℝ} {ix : Σ i, St i} {up : Sit ι St} {a : Ar}
    (hP : N.powerOf V (ix :: up) = P (ix :: up)) :
    N.lowAfter V W ix up a = lowAfterPower (N := N) P W ix up a := by
  unfold lowAfter lowAfterPower
  rw [hP]

/-- A policy updated at one situation to the point mass at `a`. -/
noncomputable def pointPolicy [DecidableEq (Sit ι St)] [DecidableEq Ar]
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : Sit ι St → Ar → ℝ :=
  Function.update p s (fun b => if b = a then 1 else 0)

/-- A point-mass update of a lawful policy is lawful when the selected action is on the menu. -/
theorem lawsIn_pointPolicy [DecidableEq (Sit ι St)] [DecidableEq Ar]
    {p : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) {s : Sit ι St} (hs : s ∈ F)
    (hm : N.Moves s) {a : Ar} (ha : a ∈ N.base.menuAt s) :
    N.LawsIn F (pointPolicy p s a) := by
  intro t ht htm
  by_cases hts : t = s
  · subst t
    rw [pointPolicy, Function.update_self]
    refine ⟨?_, ?_, ?_⟩
    · intro b
      by_cases hba : b = a <;> simp [hba]
    · intro b hb
      have hba : b ≠ a := by
        intro h
        subst b
        exact hb (Finset.mem_toList.2 ha)
      simp [hba]
    · rw [Finset.sum_map_toList]
      simp [ha]
  · rw [pointPolicy, Function.update_of_ne hts]
    exact hp t ht htm

/-- At the updated situation, the point policy is the indicated point mass. -/
theorem pointPolicy_apply [DecidableEq (Sit ι St)] [DecidableEq Ar]
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a b : Ar) :
    pointPolicy p s a s b = if b = a then 1 else 0 := by
  simp [pointPolicy]

/-- The action-wise equations are necessary for a common value.  The reference lawful policy is
used only to obtain the positivity, hand-over, and edge fields; point-mass updates give every
individual action equation. -/
theorem actionEquations_of_common [Fintype H] [DecidableEq (Sit ι St)] [DecidableEq Ar]
    {P : Sit ι St → ℝ} {W : Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : N.LawsIn F p)
    (hV : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U)
    (hPower : ∀ q U, N.LawsIn F q → N.CountsOn F q U →
      ∀ s ∈ F, N.powerOf U s = P s)
    (hCommon : ∀ q U, N.LawsIn F q → N.CountsOn F q U → N.LowsOn F q U W) :
    ActionEquations (N := N) (F := F) P W := by
  obtain ⟨U, hU⟩ := hV p hp
  have href := hCommon p U hp hU
  refine ⟨href.pos, href.hand, href.edge, ?_⟩
  intro ix up hs hm a ha
  let q := pointPolicy p (ix :: up) a
  have hq : N.LawsIn F q := lawsIn_pointPolicy hp hs hm ha
  obtain ⟨V, hV'⟩ := hV q hq
  have hlow := (hCommon q V hq hV').move ix up hs hm
  have hsum : W (ix :: up) = N.lowAfter V W ix up a := by
    rw [hlow]
    simp [q, pointPolicy, ha]
  rw [lowAfter_eq_lowAfterPower (N := N)
    (hPower q V hq hV' (ix :: up) hs)] at hsum
  exact hsum

/-- The action-wise equations are sufficient for a common value.  No soundness, hand-law, or
time-runs hypothesis is needed for this algebraic direction. -/
theorem common_of_actionEquations [Fintype H] {P : Sit ι St → ℝ} {W : Sit ι St → ℝ}
    (hPower : ∀ q U, N.LawsIn F q → N.CountsOn F q U →
      ∀ s ∈ F, N.powerOf U s = P s)
    (h : ActionEquations (N := N) (F := F) P W)
    {q : Sit ι St → Ar → ℝ} {U : H → Sit ι St → ℝ}
    (hq : N.LawsIn F q) (hU : N.CountsOn F q U) :
    N.LowsOn F q U W := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro ix up hs hm
  have hsum : ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, q (ix :: up) a = 1 := by
    have he := (hq (ix :: up) hs hm).2.2
    rwa [Finset.sum_map_toList] at he
  have hlow (a : Ar) (ha : a ∈ (N.base.model ix.1).robotMenu ix.2) :
      N.lowAfter U W ix up a = W (ix :: up) := by
    rw [lowAfter_eq_lowAfterPower (N := N) (hPower q U hq hU (ix :: up) hs)]
    exact (h.2.2.2 ix up hs hm a ha).symm
  rw [Finset.sum_congr rfl fun a ha => congrArg (fun z => q (ix :: up) a * z) (hlow a ha)]
  rw [← Finset.sum_mul, hsum, one_mul]

/-- **Policy-free characterization of a common long-term value.**  Under policy-independent
power and existence of count solutions, a common `W₀` exists precisely when the action-wise
fixed-point system has a solution.  In particular, mixed policies and different count solutions
add no further equations. -/
theorem common_iff_actionEquations [Fintype H] [DecidableEq (Sit ι St)] [DecidableEq Ar]
    {P : Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : N.LawsIn F p)
    (hV : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U)
    (hPower : ∀ q U, N.LawsIn F q → N.CountsOn F q U →
      ∀ s ∈ F, N.powerOf U s = P s) :
    (∃ W : Sit ι St → ℝ, ∀ q U, N.LawsIn F q → N.CountsOn F q U →
      N.LowsOn F q U W) ↔
    ∃ W : Sit ι St → ℝ, ActionEquations (N := N) (F := F) P W := by
  constructor
  · rintro ⟨W, hW⟩
    exact ⟨W, actionEquations_of_common hp hV hPower hW⟩
  · rintro ⟨W, hW⟩
    exact ⟨W, fun q U hq hU => common_of_actionEquations hPower hW hq hU⟩

/-- A solution of the action-wise system gives the common-value hypothesis of
`CommonValueUnique`, and hence exactly one steady policy under its standard hypotheses. -/
theorem steady_exactly_one_of_actionEquations [Fintype H]
    (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hV : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U)
    {P : Sit ι St → ℝ}
    (hPower : ∀ q U, N.LawsIn F q → N.CountsOn F q U →
      ∀ s ∈ F, N.powerOf U s = P s)
    {W₀ : Sit ι St → ℝ} (hW₀ : ActionEquations (N := N) (F := F) P W₀) :
    ∃ p V W, N.LawsIn F p ∧ N.Steady F p V W ∧
      ∀ p' V' W', N.Steady F p' V' W' →
        ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  apply CommonValueUnique.steady_exactly_one hH hS hF hT hm hV
  intro q U hq hU
  exact common_of_actionEquations hPower hW₀ hq hU

/-- For a known reference solution, being common is equivalent to every individual action
returning the reference source value.  Thus one reference count solution suffices for the test;
no other count solution has to be computed. -/
theorem common_iff_reference_actionEquations [Fintype H]
    [DecidableEq (Sit ι St)] [DecidableEq Ar]
    {P : Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : N.LawsIn F p)
    (hCounts : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U)
    (hPower : ∀ q U, N.LawsIn F q → N.CountsOn F q U →
      ∀ s ∈ F, N.powerOf U s = P s)
    {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ}
    (hVp : N.CountsOn F p V) (hW : N.LowsOn F p V W) :
    (∀ q U, N.LawsIn F q → N.CountsOn F q U → N.LowsOn F q U W) ↔
      ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
        ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
          W (ix :: up) = N.lowAfter V W ix up a := by
  constructor
  · intro hCommon ix up hs hm a ha
    have hActions := actionEquations_of_common hp hCounts hPower hCommon
    calc
      W (ix :: up) = lowAfterPower (N := N) P W ix up a :=
        hActions.2.2.2 ix up hs hm a ha
      _ = N.lowAfter V W ix up a :=
        (lowAfter_eq_lowAfterPower (N := N)
          (hPower p V hp hVp (ix :: up) hs)).symm
  · intro href q U hq hU
    have hActions : ActionEquations (N := N) (F := F) P W := by
      refine ⟨hW.pos, hW.hand, hW.edge, ?_⟩
      intro ix up hs hm a ha
      calc
        W (ix :: up) = N.lowAfter V W ix up a := href ix up hs hm a ha
        _ = lowAfterPower (N := N) P W ix up a :=
          lowAfter_eq_lowAfterPower (N := N) (hPower p V hp hVp (ix :: up) hs)
    exact common_of_actionEquations hPower hActions hq hU

/-- **Existence of a common value, tested on one reference solution.**  A common value exists
exactly when some lawful reference policy/count pair has a long-term solution whose every
individual action equation holds. -/
theorem common_exists_iff_reference [Fintype H]
    [DecidableEq (Sit ι St)] [DecidableEq Ar]
    {P : Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : N.LawsIn F p)
    (hCounts : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U)
    (hPower : ∀ q U, N.LawsIn F q → N.CountsOn F q U →
      ∀ s ∈ F, N.powerOf U s = P s) :
    (∃ W : Sit ι St → ℝ, ∀ q U, N.LawsIn F q → N.CountsOn F q U →
      N.LowsOn F q U W) ↔
    ∃ (p' : Sit ι St → Ar → ℝ) (V : H → Sit ι St → ℝ) (W : Sit ι St → ℝ),
      N.LawsIn F p' ∧ N.CountsOn F p' V ∧ N.LowsOn F p' V W ∧
      ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
        ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
          W (ix :: up) = N.lowAfter V W ix up a := by
  constructor
  · rintro ⟨W, hCommon⟩
    obtain ⟨V, hV⟩ := hCounts p hp
    have hW := hCommon p V hp hV
    exact ⟨p, V, W, hp, hV, hW,
      (common_iff_reference_actionEquations hp hCounts hPower hV hW).mp hCommon⟩
  · rintro ⟨p', V, W, hp', hV, hW, href⟩
    exact ⟨W, (common_iff_reference_actionEquations hp' hCounts hPower hV hW).mpr href⟩

/-- All menu actions at a move situation have the same duration/landing law. -/
def MoveLawsIndependent : Prop :=
  ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
      ∀ b ∈ (N.base.model ix.1).robotMenu ix.2,
        (N.base.model ix.1).moveLawOf ix.2 a = (N.base.model ix.1).moveLawOf ix.2 b

/-- If all actions have the same move law, a reference long-term solution automatically satisfies
all of its individual action equations. -/
theorem reference_actionEquations_of_moveLawsIndependent [Fintype H]
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ}
    (hp : N.LawsIn F p) (hW : N.LowsOn F p V W)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hMove : MoveLawsIndependent (N := N) (F := F)) :
    ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
      ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
        W (ix :: up) = N.lowAfter V W ix up a := by
  intro ix up hs hmoves a ha
  obtain ⟨b, hb⟩ := hm (ix :: up) hs hmoves
  have hb' : b ∈ (N.base.model ix.1).robotMenu ix.2 := hb
  have hsum : ∑ c ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) c = 1 := by
    have he := (hp (ix :: up) hs hmoves).2.2
    rwa [Finset.sum_map_toList] at he
  have hlow (c : Ar) (hc : c ∈ (N.base.model ix.1).robotMenu ix.2) :
      N.lowAfter V W ix up c = N.lowAfter V W ix up b := by
    unfold lowAfter
    rw [hMove ix up hs hmoves c hc b hb']
  have havg : W (ix :: up) = N.lowAfter V W ix up b := by
    have e := hW.move ix up hs hmoves
    rw [Finset.sum_congr rfl fun c hc =>
      congrArg (fun z => p (ix :: up) c * z) (hlow c hc)] at e
    rw [← Finset.sum_mul, hsum, one_mul] at e
    exact e
  calc
    W (ix :: up) = N.lowAfter V W ix up b := havg
    _ = N.lowAfter V W ix up a := (hlow a ha).symm

/-- Action-independent move laws turn any reference solution into a common value, even when the
prescribed power varies from situation to situation. -/
theorem common_of_moveLawsIndependent [Fintype H]
    [DecidableEq (Sit ι St)] [DecidableEq Ar]
    {P : Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : N.LawsIn F p)
    (hCounts : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U)
    (hPower : ∀ q U, N.LawsIn F q → N.CountsOn F q U →
      ∀ s ∈ F, N.powerOf U s = P s)
    {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ}
    (hVp : N.CountsOn F p V) (hW : N.LowsOn F p V W)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hMove : MoveLawsIndependent (N := N) (F := F)) :
    ∀ q U, N.LawsIn F q → N.CountsOn F q U → N.LowsOn F q U W :=
  (common_iff_reference_actionEquations hp hCounts hPower hVp hW).mpr
    (reference_actionEquations_of_moveLawsIndependent hp hW hm hMove)

/-- **A varying-power sufficient condition.**  If power is policy-independent and all actions at
each move situation have the same move law, then exactly one steady policy exists under the
standard `TimeRuns` hypotheses.  The power function `P` need not be constant on `F`. -/
theorem steady_exactly_one_of_moveLawsIndependent [Fintype H]
    [DecidableEq (Sit ι St)] [DecidableEq Ar]
    (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hCounts : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U)
    {P : Sit ι St → ℝ}
    (hPower : ∀ q U, N.LawsIn F q → N.CountsOn F q U →
      ∀ s ∈ F, N.powerOf U s = P s)
    (hMove : MoveLawsIndependent (N := N) (F := F)) :
    ∃ p V W, N.LawsIn F p ∧ N.Steady F p V W ∧
      ∀ p' V' W', N.Steady F p' V' W' →
        ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, W, hp, h⟩ := steady_exists hH hS hF hT hm hCounts
  have hCommon : ∀ q U, N.LawsIn F q → N.CountsOn F q U → N.LowsOn F q U W :=
    common_of_moveLawsIndependent hp hCounts hPower h.counts h.lows hm hMove
  exact CommonValueUnique.steady_exactly_one hH hS hF hT hm hCounts hCommon

end SafeAgents.OpenHier.CommonValueAction

namespace SafeAgents.OpenHier.VaryingPowerP0

open Hierarchy Constrained
open SafeAgents.OpenHier.VaryingPowerChain
open SafeAgents.OpenHier.VaryingPowerCommon

variable {m : MetricPar} {d : EndlessChain.Place → Bool → ℝ}

/-- When `ζ = 1`, the waypoint volume (and hence `p₀`) cancels from every waypoint term. -/
theorem wayTerm_eq_aimMass_of_zeta_one (hζ : m.ζ = 1)
    {p : Sit Unit Room → Bool → ℝ} (hp : (commonData m d).LawsIn places p)
    {x : EndlessChain.Place} {up : Sit Unit Room}
    (hs : (⟨(), x⟩ : Σ i, Room i) :: up ∈ places)
    (hm : (commonData m d).Moves ((⟨(), x⟩ : Σ i, Room i) :: up))
    (y : Option Unit × EndlessChain.Place) :
    (commonData m d).wayTerm p () (⟨(), x⟩ : Σ i, Room i) up y = aimMass x := by
  have hsum : ∑ a ∈ ((commonData m d).base.model (⟨(), x⟩ : Σ i, Room i).1).robotMenu x,
      p ((⟨(), x⟩ : Σ i, Room i) :: up) a = 1 :=
    law_sum hp hs hm
  have hq : ∑ a ∈ ((commonData m d).base.model (⟨(), x⟩ : Σ i, Room i).1).robotMenu x,
      p ((⟨(), x⟩ : Σ i, Room i) :: up) a *
        Meas.expect ((commonData m d).aimOf () () x y a) (expFactor m.ωH) = aimMass x := by
    calc
      _ = ∑ a ∈ ((commonData m d).base.model (⟨(), x⟩ : Σ i, Room i).1).robotMenu x,
          p ((⟨(), x⟩ : Σ i, Room i) :: up) a * aimMass x := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [show Meas.expect ((commonData m d).aimOf () () x y a) (expFactor m.ωH) =
          aimMass x from expect_aim x y a]
      _ = aimMass x := by rw [← Finset.sum_mul, hsum, one_mul]
  unfold wayTerm
  change termReal m.ζ (((commonData m d).base.model ()).wayW () y / m.p₀)
    (∑ a ∈ ((commonData m d).base.model (⟨(), x⟩ : Σ i, Room i).1).robotMenu x,
      p ((⟨(), x⟩ : Σ i, Room i) :: up) a *
        Meas.expect ((commonData m d).aimOf () () x y a) (expFactor m.ωH)) = aimMass x
  rw [hq, hζ]
  simp [termReal]

/-- The canonical `2, 1, 1` counts solve the count recursion for every lawful policy when
`ζ = 1`, without any restriction on `p₀`. -/
theorem countsOn_canonical_of_zeta_one (hζ : m.ζ = 1)
    (p : Sit Unit Room → Bool → ℝ) (hp : (commonData m d).LawsIn places p) :
    (commonData m d).CountsOn places p (fun _ s => goalCount s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g s hs
    rcases eq_or hs with rfl | rfl | rfl <;>
      norm_num [goalCount, upHome, downHome, away]
  · intro g s hs μ hμ
    exact absurd ((no_hand hs).symm.trans hμ) (by simp)
  · intro g s hs hn he
    obtain rfl := eq_away hs he
    rfl
  · intro g ix up hs hm
    cases g
    rcases eq_moves hs hm with h | h
    · cases h
      have hway := wayTerm_eq_aimMass_of_zeta_one (m := m) (d := d) hζ hp
        (x := EndlessChain.Place.upper) (up := []) upHome_mem moves_up
        (none, EndlessChain.Place.edge)
      simp_all [commonData, chainData, oneModel, varyingModel, goalCount, aimMass]
      norm_num
    · cases h
      have hway := wayTerm_eq_aimMass_of_zeta_one (m := m) (d := d) hζ hp
        (x := EndlessChain.Place.lower) (up := []) downHome_mem moves_down
        (none, EndlessChain.Place.edge)
      simp_all [commonData, chainData, oneModel, varyingModel, goalCount, aimMass]

/-- Every count solution agrees with the canonical counts when `ζ = 1`. -/
theorem counts_eq_goalCount_of_zeta_one (hζ : m.ζ = 1)
    (hS : (commonData m d).Sound) {p : Sit Unit Room → Bool → ℝ}
    (hp : (commonData m d).LawsIn places p) {V : Unit → Sit Unit Room → ℝ}
    (hV : (commonData m d).CountsOn places p V) {s : Sit Unit Room} (hs : s ∈ places) :
    V () s = goalCount s :=
  CountsOn.unique handLaw hS staysIn hp hV
    (countsOn_canonical_of_zeta_one hζ p hp) () s hs

/-- The common-data soundness proof with arbitrary positive `p₀` when `ζ = 1`. -/
theorem sound_common_of_zeta_one (hζ : m.ζ = 1) (hp₀ : 0 < m.p₀)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) : (commonData m d).Sound := by
  apply sound hp₀.le (by rw [hζ]; norm_num) hr
    (fun x a => (hd x a).le) (div_pos zero_lt_one hr)

/-- The explicit value is common for every lawful policy and count solution when `ζ = 1`;
`p₀` may be any positive real number. -/
theorem common_lowsOn_of_zeta_one_arbitrary_p0 (hζ : m.ζ = 1) (hξ : m.ξ ≠ 0)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (hupper : d EndlessChain.Place.upper false = d EndlessChain.Place.upper true)
    (hS : (commonData m d).Sound) {q : Sit Unit Room → Bool → ℝ}
    {U : Unit → Sit Unit Room → ℝ} (hq : (commonData m d).LawsIn places q)
    (hU : (commonData m d).CountsOn places q U) :
    (commonData m d).LowsOn places q U (commonValue m d) := by
  refine LowsOn.of_counts (V := fun _ s => goalCount s) (V' := U) ?_
    (lowsOn_canonical hξ hr hd hupper q hq)
  intro k s hs
  cases k
  exact (counts_eq_goalCount_of_zeta_one hζ hS hq hU hs).symm

/-- **Exactly one steady policy with arbitrary positive `p₀`.**  For `ζ = 1`, the previous
common-value theorem required `p₀ = 1`; the waypoint cancellation removes that restriction.
The upper durations agree, while all lower durations may be arbitrary positive numbers. -/
theorem steady_exactly_one_of_zeta_one_arbitrary_p0 (hζ : m.ζ = 1) (hp₀ : 0 < m.p₀)
    (hξ : m.ξ ≠ 0) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (hupper : d EndlessChain.Place.upper false = d EndlessChain.Place.upper true) :
    ∃ p V W, (commonData m d).LawsIn places p ∧
      (commonData m d).Steady places p V W ∧
      ∀ p' V' W', (commonData m d).Steady places p' V' W' →
        ∀ s ∈ places, (commonData m d).Moves s → ∀ a, p' s a = p s a := by
  have hS : (commonData m d).Sound := sound_common_of_zeta_one hζ hp₀ hr hd
  have hF : (commonData m d).StaysIn places := staysIn
  have hT : (commonData m d).TimeRuns places := timeRuns hd
  have hm : ∀ s ∈ places, (commonData m d).Moves s →
      ((commonData m d).base.menuAt s).Nonempty := fun _ hs hs' => menu hs hs'
  have hV : ∀ q, (commonData m d).LawsIn places q →
      ∃ U, (commonData m d).CountsOn places q U :=
    fun q hq => ⟨fun _ s => goalCount s, countsOn_canonical_of_zeta_one hζ q hq⟩
  have hCommon : ∀ (q : Sit Unit Room → Bool → ℝ) (U : Unit → Sit Unit Room → ℝ),
      (commonData m d).LawsIn places q → (commonData m d).CountsOn places q U →
      (commonData m d).LowsOn places q U (commonValue m d) := by
    intro q U hq hU
    exact common_lowsOn_of_zeta_one_arbitrary_p0 hζ hξ hr hd hupper hS hq hU
  exact CommonValueUnique.steady_exactly_one handLaw hS hF hT hm hV hCommon

/-- A metric with `ζ = 1` but `p₀ = 2`, unlike the earlier common-value examples. -/
def numericParP0 : MetricPar where
  ζ := 1
  ξ := 1
  η := 1
  β := 0
  p₀ := 2
  ωH := 1
  ωr := 1

/-- Equal upper durations and distinct positive lower durations. -/
def numericDurationP0 : EndlessChain.Place → Bool → ℝ
  | EndlessChain.Place.upper, _ => 1
  | EndlessChain.Place.lower, true => 1
  | EndlessChain.Place.lower, false => 2
  | EndlessChain.Place.edge, _ => 1

theorem numeric_steady_exactly_one_of_zeta_one_arbitrary_p0 :
    (commonData numericParP0 numericDurationP0).powerOf
        (fun _ s => goalCount s) upHome = 1 ∧
      (commonData numericParP0 numericDurationP0).powerOf
        (fun _ s => goalCount s) downHome = 0 ∧
      ∃ p V W, (commonData numericParP0 numericDurationP0).LawsIn places p ∧
        (commonData numericParP0 numericDurationP0).Steady places p V W ∧
        ∀ p' V' W', (commonData numericParP0 numericDurationP0).Steady places p' V' W' →
          ∀ s ∈ places, (commonData numericParP0 numericDurationP0).Moves s →
            ∀ a, p' s a = p s a := by
  have hp := canonical_power_varying (m := numericParP0) (d := numericDurationP0)
    (by norm_num [numericParP0]) (by norm_num [numericParP0])
  have h := steady_exactly_one_of_zeta_one_arbitrary_p0
    (m := numericParP0) (d := numericDurationP0)
    (by norm_num [numericParP0]) (by norm_num [numericParP0])
    (by norm_num [numericParP0]) (by norm_num [numericParP0])
    (by intro x a; cases x <;> cases a <;> norm_num [numericDurationP0])
    (by norm_num [numericDurationP0])
  exact ⟨hp.1, hp.2, h⟩

/-- The numeric witness also fails `SameTime`, since its two lower durations are `1` and `2`. -/
theorem numeric_not_sameTime_arbitrary_p0 :
    ¬(commonData numericParP0 numericDurationP0).SameTime places := by
  apply not_sameTime_common (m := numericParP0) (d := numericDurationP0)
  norm_num [numericDurationP0]

end SafeAgents.OpenHier.VaryingPowerP0
