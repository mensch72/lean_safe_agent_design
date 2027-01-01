import Trial.AxiomPool.OthersTwoStateGeneral

/-!
# The finite saddle structure of two-state cycle means

Actions are partitioned by their successors.  If each of the four successor
classes has an extremal reward action, the resulting block game has a pure
saddle.  The proof uses only linear-order lattice distributivity and the
explicit `cycleMeanOf` formula.
-/

namespace SafeAgents.Others.BlockSaddle

open Finset
open SafeAgents.Others.TwoStateGeneral

/-- The successor/reward data of a two-state memoryless action game. -/
structure BlockGame (A B : Type*) where
  maxStep : A → Bool
  maxReward : A → ℝ
  minStep : B → Bool
  minReward : B → ℝ

namespace BlockGame

variable {A B : Type*}

/-- The cycle mean associated with a pair of actions. -/
noncomputable def value (g : BlockGame A B) (s : Bool) (a : A) (b : B) : ℝ :=
  cycleMeanOf (g.maxStep a) (g.maxReward a) (g.minStep b) (g.minReward b) s

/-- Extremal actions in the four successor classes: Max maximizes reward and
Min minimizes reward in each class. -/
def Extremal (g : BlockGame A B) (a₀ a₁ : A) (b₀ b₁ : B) : Prop :=
  g.maxStep a₀ = false ∧ g.maxStep a₁ = true ∧
    g.minStep b₀ = false ∧ g.minStep b₁ = true ∧
    (∀ a, g.maxStep a = false → g.maxReward a ≤ g.maxReward a₀) ∧
    (∀ a, g.maxStep a = true → g.maxReward a ≤ g.maxReward a₁) ∧
    (∀ b, g.minStep b = false → g.minReward b₀ ≤ g.minReward b) ∧
    (∀ b, g.minStep b = true → g.minReward b₁ ≤ g.minReward b)

/-- Candidate value from Max's initial state `false`. -/
noncomputable def falseValue (g : BlockGame A B) (a₀ a₁ : A) (b₀ b₁ : B) : ℝ :=
  max (g.maxReward a₀)
    (min ((g.maxReward a₁ + g.minReward b₀) / 2) (g.minReward b₁))

/-- Candidate value from Min's initial state `true`. -/
noncomputable def trueValue (g : BlockGame A B) (a₀ a₁ : A) (b₀ b₁ : B) : ℝ :=
  min (max (g.maxReward a₀) ((g.maxReward a₁ + g.minReward b₀) / 2))
    (g.minReward b₁)

/-- The candidate value from either initial state. -/
noncomputable def formula (g : BlockGame A B) (a₀ a₁ : A) (b₀ b₁ : B)
    (s : Bool) : ℝ :=
  if s then g.trueValue a₀ a₁ b₀ b₁ else g.falseValue a₀ a₁ b₀ b₁

/-- One action guarantees the lower bound and one action guarantees the upper
bound.  This is the action-level predecessor of `MemorylessDeterminedAt`. -/
def Determined (g : BlockGame A B) (s : Bool) (v : ℝ) : Prop :=
  (∃ a, ∀ b, v ≤ g.value s a b) ∧ (∃ b, ∀ a, g.value s a b ≤ v)

/-- Determination from `false` at the explicit block formula. -/
theorem determined_false_of_extremal (g : BlockGame A B)
    (a₀ a₁ : A) (b₀ b₁ : B) (h : g.Extremal a₀ a₁ b₀ b₁) :
    g.Determined false (g.falseValue a₀ a₁ b₀ b₁) := by
  rcases h with ⟨ha₀, ha₁, hb₀, hb₁, hR₀, hR₁, hQ₀, hQ₁⟩
  let X := (g.maxReward a₁ + g.minReward b₀) / 2
  change (∃ a, ∀ b, max (g.maxReward a₀) (min X (g.minReward b₁)) ≤
      g.value false a b) ∧
    (∃ b, ∀ a, g.value false a b ≤ max (g.maxReward a₀) (min X (g.minReward b₁)))
  constructor
  · by_cases hle : min X (g.minReward b₁) ≤ g.maxReward a₀
    · refine ⟨a₀, ?_⟩
      rw [max_eq_left hle]
      intro b
      cases hb : g.minStep b <;>
        simp [value, cycleMeanOf, ha₀, hb]
    · have hge : g.maxReward a₀ ≤ min X (g.minReward b₁) := le_of_not_ge hle
      refine ⟨a₁, ?_⟩
      rw [max_eq_right hge]
      intro b
      cases hb : g.minStep b
      · simp only [value, cycleMeanOf, ha₁, hb]
        apply le_trans (min_le_left _ _)
        dsimp [X]
        have hq := hQ₀ b hb
        linarith
      · simp only [value, cycleMeanOf, ha₁, hb]
        exact (min_le_right _ _).trans (hQ₁ b hb)
  · have hV : max (g.maxReward a₀) (min X (g.minReward b₁)) =
        min (max (g.maxReward a₀) X) (max (g.maxReward a₀) (g.minReward b₁)) :=
      max_min_distrib_left _ _ _
    by_cases hle : max (g.maxReward a₀) X ≤
        max (g.maxReward a₀) (g.minReward b₁)
    · rw [hV, min_eq_left hle]
      refine ⟨b₀, ?_⟩
      intro a
      cases ha : g.maxStep a
      · simp only [value, cycleMeanOf, ha, hb₀]
        exact (hR₀ a ha).trans (le_max_left _ _)
      · simp only [value, cycleMeanOf, ha, hb₀]
        apply le_trans ?_ (le_max_right _ _)
        dsimp [X]
        have hr := hR₁ a ha
        linarith
    · have hge : max (g.maxReward a₀) (g.minReward b₁) ≤
          max (g.maxReward a₀) X := le_of_not_ge hle
      rw [hV, min_eq_right hge]
      refine ⟨b₁, ?_⟩
      intro a
      cases ha : g.maxStep a
      · simp only [value, cycleMeanOf, ha, hb₁]
        exact (hR₀ a ha).trans (le_max_left _ _)
      · simp only [value, cycleMeanOf, ha, hb₁]
        exact le_max_right _ _

/-- Determination from `true` at the explicit block formula. -/
theorem determined_true_of_extremal (g : BlockGame A B)
    (a₀ a₁ : A) (b₀ b₁ : B) (h : g.Extremal a₀ a₁ b₀ b₁) :
    g.Determined true (g.trueValue a₀ a₁ b₀ b₁) := by
  rcases h with ⟨ha₀, ha₁, hb₀, hb₁, hR₀, hR₁, hQ₀, hQ₁⟩
  let X := (g.maxReward a₁ + g.minReward b₀) / 2
  change (∃ a, ∀ b, min (max (g.maxReward a₀) X) (g.minReward b₁) ≤
      g.value true a b) ∧
    (∃ b, ∀ a, g.value true a b ≤ min (max (g.maxReward a₀) X) (g.minReward b₁))
  constructor
  · have hV : min (max (g.maxReward a₀) X) (g.minReward b₁) =
        max (min (g.maxReward a₀) (g.minReward b₁))
          (min X (g.minReward b₁)) :=
      min_max_distrib_right _ _ _
    by_cases hle : min X (g.minReward b₁) ≤
        min (g.maxReward a₀) (g.minReward b₁)
    · rw [hV, max_eq_left hle]
      refine ⟨a₀, ?_⟩
      intro b
      cases hb : g.minStep b
      · simp only [value, cycleMeanOf, ha₀, hb]
        exact min_le_left _ _
      · simp only [value, cycleMeanOf, ha₀, hb]
        exact (min_le_right _ _).trans (hQ₁ b hb)
    · have hge : min (g.maxReward a₀) (g.minReward b₁) ≤
          min X (g.minReward b₁) := le_of_not_ge hle
      rw [hV, max_eq_right hge]
      refine ⟨a₁, ?_⟩
      intro b
      cases hb : g.minStep b
      · simp only [value, cycleMeanOf, ha₁, hb]
        apply le_trans (min_le_left _ _)
        dsimp [X]
        have hq := hQ₀ b hb
        linarith
      · simp only [value, cycleMeanOf, ha₁, hb]
        exact (min_le_right _ _).trans (hQ₁ b hb)
  · by_cases hle : max (g.maxReward a₀) X ≤ g.minReward b₁
    · rw [min_eq_left hle]
      refine ⟨b₀, ?_⟩
      intro a
      cases ha : g.maxStep a
      · simp only [value, cycleMeanOf, ha, hb₀]
        exact (hR₀ a ha).trans (le_max_left _ _)
      · simp only [value, cycleMeanOf, ha, hb₀]
        apply le_trans ?_ (le_max_right _ _)
        dsimp [X]
        have hr := hR₁ a ha
        linarith
    · have hge : g.minReward b₁ ≤ max (g.maxReward a₀) X := le_of_not_ge hle
      rw [min_eq_right hge]
      refine ⟨b₁, ?_⟩
      intro a
      cases ha : g.maxStep a <;>
        simp [value, cycleMeanOf, ha, hb₁]

/-- The explicit formula gives an action-level saddle from either state. -/
theorem determined_of_extremal (g : BlockGame A B)
    (a₀ a₁ : A) (b₀ b₁ : B) (h : g.Extremal a₀ a₁ b₀ b₁) (s : Bool) :
    g.Determined s (g.formula a₀ a₁ b₀ b₁ s) := by
  cases s
  · exact g.determined_false_of_extremal a₀ a₁ b₀ b₁ h
  · exact g.determined_true_of_extremal a₀ a₁ b₀ b₁ h

/-- Finite nonempty successor classes have extremal reward actions. -/
theorem exists_extremal_of_finite [Fintype A] [Fintype B] (g : BlockGame A B)
    (hA₀ : ∃ a, g.maxStep a = false) (hA₁ : ∃ a, g.maxStep a = true)
    (hB₀ : ∃ b, g.minStep b = false) (hB₁ : ∃ b, g.minStep b = true) :
    ∃ a₀ a₁ b₀ b₁, g.Extremal a₀ a₁ b₀ b₁ := by
  classical
  let A₀ := univ.filter fun a => g.maxStep a = false
  let A₁ := univ.filter fun a => g.maxStep a = true
  let B₀ := univ.filter fun b => g.minStep b = false
  let B₁ := univ.filter fun b => g.minStep b = true
  have hA₀' : A₀.Nonempty := by
    obtain ⟨a, ha⟩ := hA₀
    exact ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩
  have hA₁' : A₁.Nonempty := by
    obtain ⟨a, ha⟩ := hA₁
    exact ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩
  have hB₀' : B₀.Nonempty := by
    obtain ⟨b, hb⟩ := hB₀
    exact ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩⟩
  have hB₁' : B₁.Nonempty := by
    obtain ⟨b, hb⟩ := hB₁
    exact ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩⟩
  obtain ⟨a₀, ha₀, hmax₀⟩ := Finset.exists_max_image A₀ g.maxReward hA₀'
  obtain ⟨a₁, ha₁, hmax₁⟩ := Finset.exists_max_image A₁ g.maxReward hA₁'
  obtain ⟨b₀, hb₀, hmin₀⟩ := Finset.exists_min_image B₀ g.minReward hB₀'
  obtain ⟨b₁, hb₁, hmin₁⟩ := Finset.exists_min_image B₁ g.minReward hB₁'
  refine ⟨a₀, a₁, b₀, b₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mem_filter.mp ha₀).2
  · exact (mem_filter.mp ha₁).2
  · exact (mem_filter.mp hb₀).2
  · exact (mem_filter.mp hb₁).2
  · intro a ha
    exact hmax₀ a (mem_filter.mpr ⟨mem_univ a, ha⟩)
  · intro a ha
    exact hmax₁ a (mem_filter.mpr ⟨mem_univ a, ha⟩)
  · intro b hb
    exact hmin₀ b (mem_filter.mpr ⟨mem_univ b, hb⟩)
  · intro b hb
    exact hmin₁ b (mem_filter.mpr ⟨mem_univ b, hb⟩)

/-- If all four successor classes are nonempty, finite action sets therefore
have a pure saddle at the explicit formula. -/
theorem exists_determined_of_finite [Fintype A] [Fintype B] (g : BlockGame A B)
    (hA₀ : ∃ a, g.maxStep a = false) (hA₁ : ∃ a, g.maxStep a = true)
    (hB₀ : ∃ b, g.minStep b = false) (hB₁ : ∃ b, g.minStep b = true)
    (s : Bool) :
    ∃ a₀ a₁ b₀ b₁, g.Determined s (g.formula a₀ a₁ b₀ b₁ s) := by
  obtain ⟨a₀, a₁, b₀, b₁, h⟩ :=
    g.exists_extremal_of_finite hA₀ hA₁ hB₀ hB₁
  exact ⟨a₀, a₁, b₀, b₁, g.determined_of_extremal a₀ a₁ b₀ b₁ h s⟩

/-- A maximal Max reward on a specified successor class. -/
theorem exists_maxReward_on [Fintype A] (g : BlockGame A B) (p : A → Prop)
    (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ a', p a' → g.maxReward a' ≤ g.maxReward a := by
  classical
  let s := univ.filter p
  have hs : s.Nonempty := by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, mem_filter.mpr ⟨mem_univ a, ha⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s g.maxReward hs
  exact ⟨a, (mem_filter.mp ha).2, fun a' ha' =>
    hmax a' (mem_filter.mpr ⟨mem_univ a', ha'⟩)⟩

/-- A minimal Min reward on a specified successor class. -/
theorem exists_minReward_on [Fintype B] (g : BlockGame A B) (p : B → Prop)
    (h : ∃ b, p b) :
    ∃ b, p b ∧ ∀ b', p b' → g.minReward b ≤ g.minReward b' := by
  classical
  let s := univ.filter p
  have hs : s.Nonempty := by
    obtain ⟨b, hb⟩ := h
    exact ⟨b, mem_filter.mpr ⟨mem_univ b, hb⟩⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image s g.minReward hs
  exact ⟨b, (mem_filter.mp hb).2, fun b' hb' =>
    hmin b' (mem_filter.mpr ⟨mem_univ b', hb'⟩)⟩

/-- If Max has only switching actions and Min has both successor classes,
the value is `min X Q₁` from either initial state. -/
theorem determined_of_allMaxSwitch (g : BlockGame A B)
    (a₁ : A) (b₀ b₁ : B) (ha₁ : g.maxStep a₁ = true)
    (hb₀ : g.minStep b₀ = false) (hb₁ : g.minStep b₁ = true)
    (hA : ∀ a, g.maxStep a = true)
    (hR₁ : ∀ a, g.maxStep a = true → g.maxReward a ≤ g.maxReward a₁)
    (hQ₀ : ∀ b, g.minStep b = false → g.minReward b₀ ≤ g.minReward b)
    (hQ₁ : ∀ b, g.minStep b = true → g.minReward b₁ ≤ g.minReward b)
    (s : Bool) :
    g.Determined s (min ((g.maxReward a₁ + g.minReward b₀) / 2)
      (g.minReward b₁)) := by
  let X := (g.maxReward a₁ + g.minReward b₀) / 2
  change (∃ a, ∀ b, min X (g.minReward b₁) ≤ g.value s a b) ∧
    (∃ b, ∀ a, g.value s a b ≤ min X (g.minReward b₁))
  constructor
  · refine ⟨a₁, ?_⟩
    intro b
    cases hb : g.minStep b
    · simp only [value, cycleMeanOf, ha₁, hb]
      apply le_trans (min_le_left _ _)
      dsimp [X]
      have hq := hQ₀ b hb
      linarith
    · simp only [value, cycleMeanOf, ha₁, hb]
      exact (min_le_right _ _).trans (hQ₁ b hb)
  · by_cases hle : X ≤ g.minReward b₁
    · rw [min_eq_left hle]
      refine ⟨b₀, ?_⟩
      intro a
      have ha := hA a
      simp only [value, cycleMeanOf, ha, hb₀]
      dsimp [X]
      have hr := hR₁ a ha
      linarith
    · have hge : g.minReward b₁ ≤ X := le_of_not_ge hle
      rw [min_eq_right hge]
      refine ⟨b₁, ?_⟩
      intro a
      have ha := hA a
      simp [value, cycleMeanOf, ha, hb₁]

/-- If Max has only self-loop actions and Min has both successor classes,
the values are `R₀` from `false` and `min R₀ Q₁` from `true`. -/
theorem determined_of_allMaxSelf (g : BlockGame A B)
    (a₀ : A) (b₀ b₁ : B) (ha₀ : g.maxStep a₀ = false)
    (hb₀ : g.minStep b₀ = false) (hb₁ : g.minStep b₁ = true)
    (hA : ∀ a, g.maxStep a = false)
    (hR₀ : ∀ a, g.maxStep a = false → g.maxReward a ≤ g.maxReward a₀)
    (hQ₁ : ∀ b, g.minStep b = true → g.minReward b₁ ≤ g.minReward b)
    (s : Bool) :
    g.Determined s (if s then min (g.maxReward a₀) (g.minReward b₁)
      else g.maxReward a₀) := by
  cases s
  · change g.Determined false (g.maxReward a₀)
    constructor
    · refine ⟨a₀, ?_⟩
      intro b
      cases hb : g.minStep b <;>
        simp [value, cycleMeanOf, ha₀, hb]
    · refine ⟨b₀, ?_⟩
      intro a
      have ha := hA a
      simp only [value, cycleMeanOf, ha, hb₀]
      exact hR₀ a ha
  · change g.Determined true (min (g.maxReward a₀) (g.minReward b₁))
    constructor
    · refine ⟨a₀, ?_⟩
      intro b
      cases hb : g.minStep b
      · simp only [value, cycleMeanOf, ha₀, hb]
        exact min_le_left _ _
      · simp only [value, cycleMeanOf, ha₀, hb]
        exact (min_le_right _ _).trans (hQ₁ b hb)
    · by_cases hle : g.maxReward a₀ ≤ g.minReward b₁
      · rw [min_eq_left hle]
        refine ⟨b₀, ?_⟩
        intro a
        have ha := hA a
        simp only [value, cycleMeanOf, ha, hb₀]
        exact hR₀ a ha
      · rw [min_eq_right (le_of_not_ge hle)]
        refine ⟨b₁, ?_⟩
        intro a
        have ha := hA a
        simp [value, cycleMeanOf, ha, hb₁]

/-- If Min has only self-loop actions and Max has both successor classes,
the values are `max R₀ Q₁` from `false` and `Q₁` from `true`. -/
theorem determined_of_allMinSelf (g : BlockGame A B)
    (a₀ a₁ : A) (b₁ : B) (ha₀ : g.maxStep a₀ = false)
    (ha₁ : g.maxStep a₁ = true) (hb₁ : g.minStep b₁ = true)
    (hB : ∀ b, g.minStep b = true)
    (hR₀ : ∀ a, g.maxStep a = false → g.maxReward a ≤ g.maxReward a₀)
    (hQ₁ : ∀ b, g.minStep b = true → g.minReward b₁ ≤ g.minReward b)
    (s : Bool) :
    g.Determined s (if s then g.minReward b₁
      else max (g.maxReward a₀) (g.minReward b₁)) := by
  cases s
  · change g.Determined false (max (g.maxReward a₀) (g.minReward b₁))
    constructor
    · by_cases hle : g.minReward b₁ ≤ g.maxReward a₀
      · rw [max_eq_left hle]
        refine ⟨a₀, ?_⟩
        intro b
        have hb := hB b
        simp [value, cycleMeanOf, ha₀, hb]
      · rw [max_eq_right (le_of_not_ge hle)]
        refine ⟨a₁, ?_⟩
        intro b
        have hb := hB b
        simp only [value, cycleMeanOf, ha₁, hb]
        exact hQ₁ b hb
    · refine ⟨b₁, ?_⟩
      intro a
      cases ha : g.maxStep a
      · simp only [value, cycleMeanOf, ha, hb₁]
        exact (hR₀ a ha).trans (le_max_left _ _)
      · simp only [value, cycleMeanOf, ha, hb₁]
        exact le_max_right _ _
  · change g.Determined true (g.minReward b₁)
    constructor
    · refine ⟨a₀, ?_⟩
      intro b
      have hb := hB b
      simp only [value, cycleMeanOf, ha₀, hb]
      exact hQ₁ b hb
    · refine ⟨b₁, ?_⟩
      intro a
      cases ha : g.maxStep a <;>
        simp [value, cycleMeanOf, ha, hb₁]

/-- If Min has only returning actions and Max has both successor classes,
the value is `max R₀ X` from either initial state. -/
theorem determined_of_allMinReturn (g : BlockGame A B)
    (a₀ a₁ : A) (b₀ : B) (ha₀ : g.maxStep a₀ = false)
    (ha₁ : g.maxStep a₁ = true) (hb₀ : g.minStep b₀ = false)
    (hB : ∀ b, g.minStep b = false)
    (hR₀ : ∀ a, g.maxStep a = false → g.maxReward a ≤ g.maxReward a₀)
    (hR₁ : ∀ a, g.maxStep a = true → g.maxReward a ≤ g.maxReward a₁)
    (hQ₀ : ∀ b, g.minStep b = false → g.minReward b₀ ≤ g.minReward b)
    (s : Bool) :
    g.Determined s (max (g.maxReward a₀)
      ((g.maxReward a₁ + g.minReward b₀) / 2)) := by
  let X := (g.maxReward a₁ + g.minReward b₀) / 2
  change (∃ a, ∀ b, max (g.maxReward a₀) X ≤ g.value s a b) ∧
    (∃ b, ∀ a, g.value s a b ≤ max (g.maxReward a₀) X)
  constructor
  · by_cases hle : X ≤ g.maxReward a₀
    · rw [max_eq_left hle]
      refine ⟨a₀, ?_⟩
      intro b
      have hb := hB b
      simp [value, cycleMeanOf, ha₀, hb]
    · rw [max_eq_right (le_of_not_ge hle)]
      refine ⟨a₁, ?_⟩
      intro b
      have hb := hB b
      simp only [value, cycleMeanOf, ha₁, hb]
      dsimp [X]
      have hq := hQ₀ b hb
      linarith
  · refine ⟨b₀, ?_⟩
    intro a
    cases ha : g.maxStep a
    · simp only [value, cycleMeanOf, ha, hb₀]
      exact (hR₀ a ha).trans (le_max_left _ _)
    · simp only [value, cycleMeanOf, ha, hb₀]
      apply le_trans ?_ (le_max_right _ _)
      dsimp [X]
      have hr := hR₁ a ha
      linarith

/-- Only the Max self-loop/Min return block is present; its value is `R₀`. -/
theorem determined_of_only_self_return (g : BlockGame A B)
    (a₀ : A) (b₀ : B) (ha₀ : g.maxStep a₀ = false)
    (hb₀ : g.minStep b₀ = false)
    (hA : ∀ a, g.maxStep a = false) (hB : ∀ b, g.minStep b = false)
    (hR₀ : ∀ a, g.maxStep a = false → g.maxReward a ≤ g.maxReward a₀)
    (s : Bool) : g.Determined s (g.maxReward a₀) := by
  constructor
  · refine ⟨a₀, ?_⟩
    intro b
    have hb := hB b
    simp [value, cycleMeanOf, ha₀, hb]
  · refine ⟨b₀, ?_⟩
    intro a
    have ha := hA a
    simp only [value, cycleMeanOf, ha, hb₀]
    exact hR₀ a ha

/-- Only the Max self-loop/Min self-loop block is present.  The value is `R₀`
from `false` and `Q₁` from `true`. -/
theorem determined_of_only_self_self (g : BlockGame A B)
    (a₀ : A) (b₁ : B) (ha₀ : g.maxStep a₀ = false)
    (hb₁ : g.minStep b₁ = true)
    (hA : ∀ a, g.maxStep a = false) (hB : ∀ b, g.minStep b = true)
    (hR₀ : ∀ a, g.maxStep a = false → g.maxReward a ≤ g.maxReward a₀)
    (hQ₁ : ∀ b, g.minStep b = true → g.minReward b₁ ≤ g.minReward b)
    (s : Bool) : g.Determined s
      (if s then g.minReward b₁ else g.maxReward a₀) := by
  cases s
  · change g.Determined false (g.maxReward a₀)
    constructor
    · refine ⟨a₀, ?_⟩
      intro b
      have hb := hB b
      simp [value, cycleMeanOf, ha₀, hb]
    · refine ⟨b₁, ?_⟩
      intro a
      have ha := hA a
      simp only [value, cycleMeanOf, ha, hb₁]
      exact hR₀ a ha
  · change g.Determined true (g.minReward b₁)
    constructor
    · refine ⟨a₀, ?_⟩
      intro b
      have hb := hB b
      simp only [value, cycleMeanOf, ha₀, hb]
      exact hQ₁ b hb
    · refine ⟨b₁, ?_⟩
      intro a
      have ha := hA a
      simp [value, cycleMeanOf, ha, hb₁]

/-- Only the Max switch/Min return block is present; its value is `X`. -/
theorem determined_of_only_switch_return (g : BlockGame A B)
    (a₁ : A) (b₀ : B) (ha₁ : g.maxStep a₁ = true)
    (hb₀ : g.minStep b₀ = false)
    (hA : ∀ a, g.maxStep a = true) (hB : ∀ b, g.minStep b = false)
    (hR₁ : ∀ a, g.maxStep a = true → g.maxReward a ≤ g.maxReward a₁)
    (hQ₀ : ∀ b, g.minStep b = false → g.minReward b₀ ≤ g.minReward b)
    (s : Bool) : g.Determined s ((g.maxReward a₁ + g.minReward b₀) / 2) := by
  constructor
  · refine ⟨a₁, ?_⟩
    intro b
    have hb := hB b
    simp only [value, cycleMeanOf, ha₁, hb]
    have hq := hQ₀ b hb
    linarith
  · refine ⟨b₀, ?_⟩
    intro a
    have ha := hA a
    simp only [value, cycleMeanOf, ha, hb₀]
    have hr := hR₁ a ha
    linarith

/-- Only the Max switch/Min self-loop block is present; its value is `Q₁`. -/
theorem determined_of_only_switch_self (g : BlockGame A B)
    (a₁ : A) (b₁ : B) (ha₁ : g.maxStep a₁ = true)
    (hb₁ : g.minStep b₁ = true)
    (hA : ∀ a, g.maxStep a = true) (hB : ∀ b, g.minStep b = true)
    (hQ₁ : ∀ b, g.minStep b = true → g.minReward b₁ ≤ g.minReward b)
    (s : Bool) : g.Determined s (g.minReward b₁) := by
  constructor
  · refine ⟨a₁, ?_⟩
    intro b
    have hb := hB b
    simp only [value, cycleMeanOf, ha₁, hb]
    exact hQ₁ b hb
  · refine ⟨b₁, ?_⟩
    intro a
    have ha := hA a
    simp [value, cycleMeanOf, ha, hb₁]

/-- Every finite nonempty two-state block game has an action-level saddle.
This includes all empty-successor-class cases. -/
theorem exists_determined_of_finite_of_nonempty [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (g : BlockGame A B) (s : Bool) :
    ∃ v, g.Determined s v := by
  classical
  by_cases hA₀ : ∃ a, g.maxStep a = false
  · by_cases hA₁ : ∃ a, g.maxStep a = true
    · by_cases hB₀ : ∃ b, g.minStep b = false
      · by_cases hB₁ : ∃ b, g.minStep b = true
        · obtain ⟨a₀, a₁, b₀, b₁, h⟩ :=
            g.exists_extremal_of_finite hA₀ hA₁ hB₀ hB₁
          exact ⟨g.formula a₀ a₁ b₀ b₁ s,
            g.determined_of_extremal a₀ a₁ b₀ b₁ h s⟩
        · have hB : ∀ b, g.minStep b = false := by
            intro b
            cases hb : g.minStep b
            · exact rfl
            · exact False.elim (hB₁ ⟨b, hb⟩)
          obtain ⟨a₀, ha₀, hR₀⟩ :=
            g.exists_maxReward_on (fun a => g.maxStep a = false) hA₀
          obtain ⟨a₁, ha₁, hR₁⟩ :=
            g.exists_maxReward_on (fun a => g.maxStep a = true) hA₁
          obtain ⟨b₀, hb₀, hQ₀⟩ :=
            g.exists_minReward_on (fun b => g.minStep b = false) hB₀
          exact ⟨max (g.maxReward a₀) ((g.maxReward a₁ + g.minReward b₀) / 2),
            g.determined_of_allMinReturn a₀ a₁ b₀ ha₀ ha₁ hb₀ hB hR₀ hR₁ hQ₀ s⟩
      · have hB₁ : ∃ b, g.minStep b = true := by
          obtain ⟨b⟩ := (inferInstance : Nonempty B)
          refine ⟨b, ?_⟩
          cases hb : g.minStep b
          · exact False.elim (hB₀ ⟨b, hb⟩)
          · exact rfl
        have hB : ∀ b, g.minStep b = true := by
          intro b
          cases hb : g.minStep b
          · exact False.elim (hB₀ ⟨b, hb⟩)
          · exact rfl
        obtain ⟨a₀, ha₀, hR₀⟩ :=
          g.exists_maxReward_on (fun a => g.maxStep a = false) hA₀
        obtain ⟨a₁, ha₁, _hR₁⟩ :=
          g.exists_maxReward_on (fun a => g.maxStep a = true) hA₁
        obtain ⟨b₁, hb₁, hQ₁⟩ :=
          g.exists_minReward_on (fun b => g.minStep b = true) hB₁
        exact ⟨if s then g.minReward b₁
            else max (g.maxReward a₀) (g.minReward b₁),
          g.determined_of_allMinSelf a₀ a₁ b₁ ha₀ ha₁ hb₁ hB hR₀ hQ₁ s⟩
    · have hA : ∀ a, g.maxStep a = false := by
        intro a
        cases ha : g.maxStep a
        · exact rfl
        · exact False.elim (hA₁ ⟨a, ha⟩)
      by_cases hB₀ : ∃ b, g.minStep b = false
      · by_cases hB₁ : ∃ b, g.minStep b = true
        · obtain ⟨a₀, ha₀, hR₀⟩ :=
            g.exists_maxReward_on (fun a => g.maxStep a = false) hA₀
          obtain ⟨b₀, hb₀⟩ := hB₀
          obtain ⟨b₁, hb₁, hQ₁⟩ :=
            g.exists_minReward_on (fun b => g.minStep b = true) hB₁
          exact ⟨if s then min (g.maxReward a₀) (g.minReward b₁)
              else g.maxReward a₀,
            g.determined_of_allMaxSelf a₀ b₀ b₁ ha₀ hb₀ hb₁ hA hR₀ hQ₁ s⟩
        · obtain ⟨a₀, ha₀, hR₀⟩ :=
            g.exists_maxReward_on (fun a => g.maxStep a = false) hA₀
          obtain ⟨b₀, hb₀⟩ := hB₀
          have hB : ∀ b, g.minStep b = false := by
            intro b
            cases hb : g.minStep b
            · exact rfl
            · exact False.elim (hB₁ ⟨b, hb⟩)
          exact ⟨g.maxReward a₀,
            g.determined_of_only_self_return a₀ b₀ ha₀ hb₀ hA hB hR₀ s⟩
      · have hB₁ : ∃ b, g.minStep b = true := by
          obtain ⟨b⟩ := (inferInstance : Nonempty B)
          refine ⟨b, ?_⟩
          cases hb : g.minStep b
          · exact False.elim (hB₀ ⟨b, hb⟩)
          · exact rfl
        have hB : ∀ b, g.minStep b = true := by
          intro b
          cases hb : g.minStep b
          · exact False.elim (hB₀ ⟨b, hb⟩)
          · exact rfl
        obtain ⟨a₀, ha₀, hR₀⟩ :=
          g.exists_maxReward_on (fun a => g.maxStep a = false) hA₀
        obtain ⟨b₁, hb₁, hQ₁⟩ :=
          g.exists_minReward_on (fun b => g.minStep b = true) hB₁
        exact ⟨if s then g.minReward b₁ else g.maxReward a₀,
          g.determined_of_only_self_self a₀ b₁ ha₀ hb₁ hA hB hR₀ hQ₁ s⟩
  · have hA₁ : ∃ a, g.maxStep a = true := by
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      refine ⟨a, ?_⟩
      cases ha : g.maxStep a
      · exact False.elim (hA₀ ⟨a, ha⟩)
      · exact rfl
    have hA : ∀ a, g.maxStep a = true := by
      intro a
      cases ha : g.maxStep a
      · exact False.elim (hA₀ ⟨a, ha⟩)
      · exact rfl
    by_cases hB₀ : ∃ b, g.minStep b = false
    · by_cases hB₁ : ∃ b, g.minStep b = true
      · obtain ⟨a₁, ha₁, hR₁⟩ :=
          g.exists_maxReward_on (fun a => g.maxStep a = true) hA₁
        obtain ⟨b₀, hb₀, hQ₀⟩ :=
          g.exists_minReward_on (fun b => g.minStep b = false) hB₀
        obtain ⟨b₁, hb₁, hQ₁⟩ :=
          g.exists_minReward_on (fun b => g.minStep b = true) hB₁
        exact ⟨min ((g.maxReward a₁ + g.minReward b₀) / 2) (g.minReward b₁),
          g.determined_of_allMaxSwitch a₁ b₀ b₁ ha₁ hb₀ hb₁ hA hR₁ hQ₀ hQ₁ s⟩
      · have hB : ∀ b, g.minStep b = false := by
          intro b
          cases hb : g.minStep b
          · exact rfl
          · exact False.elim (hB₁ ⟨b, hb⟩)
        obtain ⟨a₁, ha₁, hR₁⟩ :=
          g.exists_maxReward_on (fun a => g.maxStep a = true) hA₁
        obtain ⟨b₀, hb₀, hQ₀⟩ :=
          g.exists_minReward_on (fun b => g.minStep b = false) hB₀
        exact ⟨(g.maxReward a₁ + g.minReward b₀) / 2,
          g.determined_of_only_switch_return a₁ b₀ ha₁ hb₀ hA hB hR₁ hQ₀ s⟩
    · have hB₁ : ∃ b, g.minStep b = true := by
        obtain ⟨b⟩ := (inferInstance : Nonempty B)
        refine ⟨b, ?_⟩
        cases hb : g.minStep b
        · exact False.elim (hB₀ ⟨b, hb⟩)
        · exact rfl
      have hB : ∀ b, g.minStep b = true := by
        intro b
        cases hb : g.minStep b
        · exact False.elim (hB₀ ⟨b, hb⟩)
        · exact rfl
      obtain ⟨a₁, ha₁⟩ := hA₁
      obtain ⟨b₁, hb₁, hQ₁⟩ :=
        g.exists_minReward_on (fun b => g.minStep b = true) hB₁
      exact ⟨g.minReward b₁,
        g.determined_of_only_switch_self a₁ b₁ ha₁ hb₁ hA hB hQ₁ s⟩

end BlockGame

end SafeAgents.Others.BlockSaddle
