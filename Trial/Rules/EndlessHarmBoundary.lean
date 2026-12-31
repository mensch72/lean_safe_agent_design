import Trial.Rules.EndlessHarm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Boundaries of least-value selection

The general sentence "pick a least-value behaviour among the behaviours that fit"
needs a nonemptiness and an attainment hypothesis.  This module isolates that
issue.  It proves a compact/lower-semicontinuous selection theorem and gives
explicit examples showing that infinite families, noncompact families, and
compact families with a discontinuous value function can have no pick.  It also
records that equal least values need not determine a unique behaviour.
-/

namespace SafeAgents.OpenHier.EndlessHarm.SelectionBoundary

open Filter Set Topology
open Hierarchy Constrained EndlessRoom
open SafeAgents.OpenHier.EndlessHarm

/-- A behaviour is a least-value pick when it fits and its value is below the
value of every other fitting behaviour.  Unlike `EndlessHarm.PicksLeastValue`,
this predicate is defined for an arbitrary behaviour type and fitting predicate. -/
def PicksLeastValueAmong {B : Type*} (Fits : B → Prop) (harm : B → ℝ) (b : B) : Prop :=
  Fits b ∧ ∀ b', Fits b' → harm b ≤ harm b'

/-- Any two least-value picks have the same value, even when the behaviours
 themselves are different. -/
theorem harm_eq_of_picks {B : Type*} {Fits : B → Prop} {harm : B → ℝ}
    {b b' : B} (hb : PicksLeastValueAmong Fits harm b)
    (hb' : PicksLeastValueAmong Fits harm b') : harm b = harm b' :=
  le_antisymm (hb.2 b' hb'.1) (hb'.2 b hb.1)

/-- **Corrected general selection sentence.**  A nonempty compact family of
fitting behaviours has a least-value pick when the value functional is lower
semicontinuous on that family.  Full continuity is not needed. -/
theorem exists_pick_of_compact_lowerSemicontinuousOn
    {B : Type*} [TopologicalSpace B] {Fits : B → Prop} {harm : B → ℝ}
    (hcompact : IsCompact {b | Fits b}) (hne : ∃ b, Fits b)
    (hlsc : LowerSemicontinuousOn harm {b | Fits b}) :
    ∃ b, PicksLeastValueAmong Fits harm b := by
  obtain ⟨b, hb, hmin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hne hcompact hlsc
  refine ⟨b, hb, ?_⟩
  intro b' hb'
  exact hmin hb'

/-- The more familiar continuous version is a corollary of the
lower-semicontinuous selection theorem. -/
theorem exists_pick_of_compact_continuousOn
    {B : Type*} [TopologicalSpace B] {Fits : B → Prop} {harm : B → ℝ}
    (hcompact : IsCompact {b | Fits b}) (hne : ∃ b, Fits b)
    (hcont : ContinuousOn harm {b | Fits b}) :
    ∃ b, PicksLeastValueAmong Fits harm b :=
  exists_pick_of_compact_lowerSemicontinuousOn hcompact hne hcont.lowerSemicontinuousOn

/-! ### An infinite family need not have a least value -/

/-- A strictly decreasing, unbounded-below value family indexed by `ℕ`. -/
def natHarm (n : ℕ) : ℝ := -(n : ℝ)

/-- Every natural index fits, but no index is a least-value pick. -/
theorem no_pick_natHarm :
    ¬ ∃ n : ℕ, PicksLeastValueAmong (fun _ : ℕ => True) natHarm n := by
  rintro ⟨n, -, hmin⟩
  have h := hmin (n + 1) trivial
  have hn : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_self n
  simp only [natHarm, Nat.cast_add, Nat.cast_one] at h
  linarith

/-- A bounded, strictly decreasing value family indexed by `ℕ`, with infimum
zero but no attained minimum. -/
noncomputable def natReciprocalHarm (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The bounded infinite family also has no least-value pick. -/
theorem no_pick_natReciprocalHarm :
    ¬ ∃ n : ℕ, PicksLeastValueAmong (fun _ : ℕ => True) natReciprocalHarm n := by
  rintro ⟨n, -, hmin⟩
  have h := hmin (n + 1) trivial
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdenom : (n : ℝ) + 1 < (((n + 1 : ℕ) : ℝ) + 1) := by
    push_cast
    linarith
  have hlt := one_div_lt_one_div_of_lt hpos hdenom
  simp only [natReciprocalHarm, Nat.cast_add, Nat.cast_one] at h
  push_cast at hlt
  linarith

/-! ### A continuous value on a noncompact family need not attain a minimum -/

/-- The bounded open interval as a family of fitting behaviours. -/
def openIntervalFits (x : ℝ) : Prop := x ∈ Set.Ioo 0 1

/-- The identity value on the open interval. -/
def openIntervalHarm (x : ℝ) : ℝ := x

/-- The open interval is not compact. -/
theorem openInterval_not_compact : ¬ IsCompact {x : ℝ | openIntervalFits x} := by
  change ¬ IsCompact (Set.Ioo (0 : ℝ) 1)
  simp

/-- The identity is continuous on the open interval. -/
theorem openInterval_continuousOn :
    ContinuousOn openIntervalHarm {x : ℝ | openIntervalFits x} := by
  change ContinuousOn (fun x : ℝ => x) (Set.Ioo 0 1)
  exact continuousOn_id

/-- Despite continuity and boundedness below, the open interval has no pick:
for every candidate, half the candidate is a better fitting behaviour. -/
theorem no_pick_openInterval :
    ¬ ∃ x : ℝ, PicksLeastValueAmong openIntervalFits openIntervalHarm x := by
  rintro ⟨x, hx, hmin⟩
  change x ∈ Set.Ioo (0 : ℝ) 1 at hx
  change ∀ y, y ∈ Set.Ioo (0 : ℝ) 1 → x ≤ y at hmin
  have hhalf : x / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor <;> linarith [hx.1, hx.2]
  have h := hmin (x / 2) hhalf
  linarith [hx.1]

/-! ### Compactness without continuity is not enough -/

/-- The closed unit interval as a compact family of fitting behaviours. -/
def compactFits (x : ℝ) : Prop := x ∈ Set.Icc 0 1

/-- A value with a jump at zero: its value at zero is one, and elsewhere it is
the identity.  On the closed unit interval its infimum is zero, but zero is not
attained. -/
noncomputable def compactHarm (x : ℝ) : ℝ := by
  classical
  exact if x = 0 then 1 else x

/-- The closed unit interval is compact. -/
theorem compactFits_compact : IsCompact {x : ℝ | compactFits x} := by
  change IsCompact (Set.Icc (0 : ℝ) 1)
  exact isCompact_Icc

/-- The compact family is nonempty. -/
theorem compactFits_nonempty : ∃ x : ℝ, compactFits x := by
  refine ⟨0, ?_⟩
  change (0 : ℝ) ∈ Set.Icc 0 1
  exact ⟨le_rfl, by norm_num⟩

/-- The jumping value has no least-value pick on the compact unit interval. -/
theorem no_pick_compactHarm :
    ¬ ∃ x : ℝ, PicksLeastValueAmong compactFits compactHarm x := by
  rintro ⟨x, hx, hmin⟩
  change x ∈ Set.Icc (0 : ℝ) 1 at hx
  by_cases hx0 : x = 0
  · subst x
    have h := hmin (1 / 2 : ℝ) (by
      change (1 / 2 : ℝ) ∈ Set.Icc 0 1
      constructor <;> norm_num)
    norm_num [compactHarm] at h
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hhalf : x / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hx.1, hx.2]
    have h := hmin (x / 2) hhalf
    have hhalfne : x / 2 ≠ 0 := by linarith
    simp [compactHarm, hx0, hhalfne] at h
    linarith

/-- The jumping value is not continuous on the compact unit interval.  The
sequence `1 / (n + 1)` tends to zero inside the interval, while its values tend
to zero rather than to `compactHarm 0 = 1`. -/
theorem compactHarm_not_continuousOn :
    ¬ ContinuousOn compactHarm {x : ℝ | compactFits x} := by
  intro hcont
  change ContinuousOn compactHarm (Set.Icc (0 : ℝ) 1) at hcont
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hu0 : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hupos (n : ℕ) : 0 < u n := by
    dsimp [u]
    positivity
  have humem (n : ℕ) : u n ∈ Set.Icc (0 : ℝ) 1 := by
    have hle : u n ≤ 1 := by
      dsimp [u]
      apply (div_le_one (by positivity)).2
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact ⟨(hupos n).le, hle⟩
  have hu : Tendsto u atTop (𝓝[Set.Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu0
      (Eventually.of_forall humem)
  have hwithin : ContinuousWithinAt compactHarm (Set.Icc (0 : ℝ) 1) 0 :=
    hcont 0 ⟨le_rfl, by norm_num⟩
  have hc := hwithin.tendsto.comp hu
  have hcomp : (compactHarm ∘ u) = u := by
    funext n
    have hne : u n ≠ 0 := (hupos n).ne'
    simp [compactHarm, hne]
  rw [hcomp] at hc
  have hzero : compactHarm 0 = 1 := by simp [compactHarm]
  rw [hzero] at hc
  have : (0 : ℝ) = 1 := tendsto_nhds_unique hu0 hc
  norm_num at this

/-- In particular, the jumping value also fails the lower-semicontinuity
hypothesis of the positive selection theorem. -/
theorem compactHarm_not_lowerSemicontinuousOn :
    ¬ LowerSemicontinuousOn compactHarm {x : ℝ | compactFits x} := by
  intro hlsc
  exact no_pick_compactHarm
    (exists_pick_of_compact_lowerSemicontinuousOn compactFits_compact
      compactFits_nonempty hlsc)

/-! ### Indifference does not give uniqueness of the behaviour -/

/-- Two behaviours can fit and have exactly the same least value. -/
def tiedFits (_ : Bool) : Prop := True

/-- The constant value on the two-behaviour family. -/
def tiedHarm (_ : Bool) : ℝ := 0

/-- Both Boolean behaviours are least-value picks. -/
theorem tied_picks (b : Bool) : PicksLeastValueAmong tiedFits tiedHarm b := by
  exact ⟨trivial, fun _ _ => le_rfl⟩

/-- The least-value sentence does not select a unique behaviour under
indifference. -/
theorem tied_not_unique :
    ¬ ∃! b : Bool, PicksLeastValueAmong tiedFits tiedHarm b := by
  rintro ⟨b, -, hunique⟩
  have hf := hunique false (tied_picks false)
  have ht := hunique true (tied_picks true)
  have : false = true := hf.trans ht.symm
  cases this

/-! ### Relation to the recurring-harm sentence -/

/-- The existing `Fin 3` recurring-harm predicate is exactly the general
behaviour predicate with all three indices fitting and value `W i home`. -/
theorem endlessHarm_picksLeastValue_iff
    {W : Fin 3 → Sit Unit Room → ℝ} {i : Fin 3} :
    SafeAgents.OpenHier.EndlessHarm.PicksLeastValue W i ↔
      PicksLeastValueAmong (fun _ : Fin 3 => True) (fun j => W j home) i := by
  constructor
  · intro h
    refine ⟨trivial, ?_⟩
    intro j _
    exact h j
  · intro h j
    exact h.2 j trivial

end SafeAgents.OpenHier.EndlessHarm.SelectionBoundary
