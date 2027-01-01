import Trial.AxiomPool.OthersTwoStateGeneral

namespace SafeAgents.Others.TwoStateDeterminacy

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.TwoStateGeneral

/-- A pure saddle of a finite real matrix, with the row player maximizing and
the column player minimizing. -/
def IsSaddle {A B : Type*} (M : A → B → ℝ) (a : A) (b : B) (v : ℝ) : Prop :=
  (∀ b', v ≤ M a b') ∧ (∀ a', M a' b ≤ v)

/-- The largest value of `r` on a nonempty finite predicate class is attained. -/
lemma exists_max_on {A : Type*} [Fintype A] (p : A → Prop) (r : A → ℝ)
    (h : ∃ a, p a) : ∃ a, p a ∧ ∀ a', p a' → r a' ≤ r a := by
  classical
  obtain ⟨a, ha⟩ := h
  obtain ⟨a, haMem, haMax⟩ := Finset.exists_max_image
    (Finset.univ.filter p) r ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  exact ⟨a, (Finset.mem_filter.mp haMem).2, fun a' ha' =>
    haMax a' (Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha'⟩)⟩

/-- The least value of `r` on a nonempty finite predicate class is attained. -/
lemma exists_min_on {A : Type*} [Fintype A] (p : A → Prop) (r : A → ℝ)
    (h : ∃ a, p a) : ∃ a, p a ∧ ∀ a', p a' → r a ≤ r a' := by
  classical
  obtain ⟨a, ha⟩ := h
  obtain ⟨a, haMem, haMin⟩ := Finset.exists_min_image
    (Finset.univ.filter p) r ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  exact ⟨a, (Finset.mem_filter.mp haMem).2, fun a' ha' =>
    haMin a' (Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha'⟩)⟩

/-- The payoff from the Max-owned state `false`.  A Max self-loop gives its
reward immediately; otherwise a Min self-loop absorbs at `true`, and two
switching edges give the mean of their rewards. -/
noncomputable def falsePayoff {A B : Type*} (x : A → Bool) (r : A → ℝ)
    (y : B → Bool) (q : B → ℝ) (a : A) (b : B) : ℝ :=
  if x a = false then r a else if y b = false then (r a + q b) / 2 else q b

lemma falsePayoff_eq_cycleMeanOf {A B : Type*} (x : A → Bool) (r : A → ℝ)
    (y : B → Bool) (q : B → ℝ) (a : A) (b : B) :
    falsePayoff x r y q a b =
      cycleMeanOf (x a) (r a) (y b) (q b) false := by
  cases hx : x a <;> cases hy : y b <;> simp [falsePayoff, cycleMeanOf, hx, hy]

/-- If every Max action is a self-loop, the largest reward is a saddle value. -/
lemma exists_saddle_of_all_left_false {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (x : A → Bool) (r : A → ℝ) (y : B → Bool) (q : B → ℝ)
    (hx : ∀ a, x a = false) :
    ∃ a b v, IsSaddle (falsePayoff x r y q) a b v := by
  obtain ⟨a, -, ha⟩ := exists_max_on (fun _ : A => True) r ⟨Classical.arbitrary A, trivial⟩
  let b : B := Classical.arbitrary B
  refine ⟨a, b, r a, ?_, ?_⟩
  · intro b'
    simp [falsePayoff, hx]
  · intro a'
    simp only [falsePayoff, hx, if_true]
    exact ha a' trivial

/-- Two Max successor classes and only returning Min actions. -/
lemma exists_saddle_of_all_right_false {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (x : A → Bool) (r : A → ℝ) (y : B → Bool) (q : B → ℝ)
    (a₀ : A) (ha₀ : x a₀ = false) (a₁ : A) (ha₁ : x a₁ = true)
    (b₀ : B) (hb₀ : y b₀ = false)
    (ha₀max : ∀ a, x a = false → r a ≤ r a₀)
    (ha₁max : ∀ a, x a = true → r a ≤ r a₁)
    (hb₀min : ∀ b, y b = false → q b₀ ≤ q b)
    (hy : ∀ b, y b = false) :
    ∃ a b v, IsSaddle (falsePayoff x r y q) a b v := by
  by_cases h : (r a₁ + q b₀) / 2 ≤ r a₀
  · refine ⟨a₀, b₀, r a₀, ?_, ?_⟩
    · intro b
      simp [falsePayoff, ha₀]
    · intro a
      simp only [falsePayoff, hy, ite_true]
      split_ifs with hxa
      · exact ha₀max a hxa
      · have hxt : x a = true := by cases hval : x a <;> simp_all
        have hle := ha₁max a hxt
        linarith
  · refine ⟨a₁, b₀, (r a₁ + q b₀) / 2, ?_, ?_⟩
    · intro b
      simp only [falsePayoff, ha₁, hb₀, hy, Bool.true_eq_false, ite_false, ite_true]
      have hle := hb₀min b (hy b)
      linarith
    · intro a
      simp only [falsePayoff, hy, ite_true]
      split_ifs with hxa
      · have hle := ha₀max a hxa
        linarith
      · have hxt : x a = true := by cases hval : x a <;> simp_all
        have hle := ha₁max a hxt
        linarith

/-- Two Max successor classes and only self-looping Min actions. -/
lemma exists_saddle_of_all_right_true {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (x : A → Bool) (r : A → ℝ) (y : B → Bool) (q : B → ℝ)
    (a₀ : A) (ha₀ : x a₀ = false) (a₁ : A) (ha₁ : x a₁ = true)
    (b₁ : B) (hb₁ : y b₁ = true)
    (ha₀max : ∀ a, x a = false → r a ≤ r a₀)
    (ha₁max : ∀ a, x a = true → r a ≤ r a₁)
    (hb₁min : ∀ b, y b = true → q b₁ ≤ q b)
    (hy : ∀ b, y b = true) :
    ∃ a b v, IsSaddle (falsePayoff x r y q) a b v := by
  by_cases h : q b₁ ≤ r a₀
  · refine ⟨a₀, b₁, r a₀, ?_, ?_⟩
    · intro b
      simp [falsePayoff, ha₀]
    · intro a
      simp only [falsePayoff, hy, Bool.true_eq_false, ite_false, ite_true]
      split_ifs with hxa
      · exact ha₀max a hxa
      · simpa using h
  · refine ⟨a₁, b₁, q b₁, ?_, ?_⟩
    · intro b
      simp only [falsePayoff, ha₁, hy, Bool.true_eq_false, ite_false, ite_true]
      exact hb₁min b (hy b)
    · intro a
      simp only [falsePayoff, hy, Bool.true_eq_false, ite_false, ite_true]
      split_ifs with hxa
      · have hle := ha₀max a hxa
        linarith
      · exact le_rfl

/-- The fully mixed finite game: both successor classes occur on both sides. -/
lemma exists_saddle_of_all_classes {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (x : A → Bool) (r : A → ℝ) (y : B → Bool) (q : B → ℝ)
    (a₀ : A) (ha₀ : x a₀ = false) (a₁ : A) (ha₁ : x a₁ = true)
    (b₀ : B) (hb₀ : y b₀ = false) (b₁ : B) (hb₁ : y b₁ = true)
    (ha₀max : ∀ a, x a = false → r a ≤ r a₀)
    (ha₁max : ∀ a, x a = true → r a ≤ r a₁)
    (hb₀min : ∀ b, y b = false → q b₀ ≤ q b)
    (hb₁min : ∀ b, y b = true → q b₁ ≤ q b) :
    ∃ a b v, IsSaddle (falsePayoff x r y q) a b v := by
  rcases le_total ((r a₁ + q b₀) / 2) (q b₁) with hcd | hdc
  · by_cases h₀ : (r a₁ + q b₀) / 2 ≤ r a₀
    · refine ⟨a₀, b₀, r a₀, ?_, ?_⟩
      · intro b
        simp [falsePayoff, ha₀]
      · intro a
        simp only [falsePayoff, hb₀, ite_true]
        split_ifs with hxa
        · exact ha₀max a hxa
        · have hxt : x a = true := by cases hval : x a <;> simp_all
          have hle := ha₁max a hxt
          linarith
    · have hR : r a₀ ≤ (r a₁ + q b₀) / 2 := by linarith
      refine ⟨a₁, b₀, (r a₁ + q b₀) / 2, ?_, ?_⟩
      · intro b
        simp only [falsePayoff, ha₁, Bool.true_eq_false, ite_false]
        split_ifs with hyb
        · have hle := hb₀min b hyb
          linarith
        · have hyt : y b = true := by cases hval : y b <;> simp_all
          have hle := hb₁min b hyt
          linarith
      · intro a
        simp only [falsePayoff, hb₀, ite_true]
        split_ifs with hxa
        · have hle := ha₀max a hxa
          linarith
        · have hxt : x a = true := by cases hval : x a <;> simp_all
          have hle := ha₁max a hxt
          linarith
  · by_cases h₀ : q b₁ ≤ r a₀
    · refine ⟨a₀, b₁, r a₀, ?_, ?_⟩
      · intro b
        simp [falsePayoff, ha₀]
      · intro a
        simp only [falsePayoff, hb₁, Bool.true_eq_false, ite_false]
        split_ifs with hxa
        · exact ha₀max a hxa
        · exact h₀
    · have hR : r a₀ ≤ q b₁ := by linarith
      refine ⟨a₁, b₁, q b₁, ?_, ?_⟩
      · intro b
        simp only [falsePayoff, ha₁, Bool.true_eq_false, ite_false]
        split_ifs with hyb
        · have hle := hb₀min b hyb
          linarith
        · have hyt : y b = true := by cases hval : y b <;> simp_all
          exact hb₁min b hyt
      · intro a
        simp only [falsePayoff, hb₁, Bool.true_eq_false, ite_false]
        split_ifs with hxa
        · have hle := ha₀max a hxa
          linarith
        · exact le_rfl

/-- Only switching Max actions and only returning Min actions. -/
lemma exists_saddle_of_all_left_true_all_right_false {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (x : A → Bool) (r : A → ℝ) (y : B → Bool) (q : B → ℝ)
    (a₁ : A) (b₀ : B) (ha₁max : ∀ a, r a ≤ r a₁) (hb₀min : ∀ b, q b₀ ≤ q b)
    (hx : ∀ a, x a = true) (hy : ∀ b, y b = false) :
    ∃ a b v, IsSaddle (falsePayoff x r y q) a b v := by
  refine ⟨a₁, b₀, (r a₁ + q b₀) / 2, ?_, ?_⟩
  · intro b
    simp only [falsePayoff, hx, hy, Bool.true_eq_false, ite_false, ite_true]
    have hle := hb₀min b
    linarith
  · intro a
    simp only [falsePayoff, hx, hy, Bool.true_eq_false, ite_false, ite_true]
    have hle := ha₁max a
    linarith

/-- Only switching Max actions and only self-looping Min actions. -/
lemma exists_saddle_of_all_left_true_all_right_true {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (x : A → Bool) (r : A → ℝ) (y : B → Bool) (q : B → ℝ)
    (b₁ : B) (hb₁min : ∀ b, q b₁ ≤ q b)
    (hx : ∀ a, x a = true) (hy : ∀ b, y b = true) :
    ∃ a b v, IsSaddle (falsePayoff x r y q) a b v := by
  let a : A := Classical.arbitrary A
  refine ⟨a, b₁, q b₁, ?_, ?_⟩
  · intro b
    simp only [falsePayoff, hx, hy, Bool.true_eq_false, ite_false, ite_true]
    exact hb₁min b
  · intro a'
    simp [falsePayoff, hx, hy]

/-- Only switching Max actions, with both Min successor classes. -/
lemma exists_saddle_of_all_left_true {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (x : A → Bool) (r : A → ℝ) (y : B → Bool) (q : B → ℝ)
    (a₁ : A) (b₀ : B) (hb₀ : y b₀ = false) (b₁ : B) (hb₁ : y b₁ = true)
    (ha₁max : ∀ a, r a ≤ r a₁)
    (hb₀min : ∀ b, y b = false → q b₀ ≤ q b)
    (hb₁min : ∀ b, y b = true → q b₁ ≤ q b)
    (hx : ∀ a, x a = true) :
    ∃ a b v, IsSaddle (falsePayoff x r y q) a b v := by
  rcases le_total ((r a₁ + q b₀) / 2) (q b₁) with hcd | hdc
  · refine ⟨a₁, b₀, (r a₁ + q b₀) / 2, ?_, ?_⟩
    · intro b
      simp only [falsePayoff, hx, Bool.true_eq_false, ite_false]
      split_ifs with hyb
      · have hle := hb₀min b hyb
        linarith
      · have hyt : y b = true := by cases hval : y b <;> simp_all
        have hle := hb₁min b hyt
        linarith
    · intro a
      simp only [falsePayoff, hx, hb₀, Bool.true_eq_false, ite_false, ite_true]
      have hle := ha₁max a
      linarith
  · refine ⟨a₁, b₁, q b₁, ?_, ?_⟩
    · intro b
      simp only [falsePayoff, hx, Bool.true_eq_false, ite_false]
      split_ifs with hyb
      · have hle := hb₀min b hyb
        linarith
      · have hyt : y b = true := by cases hval : y b <;> simp_all
        exact hb₁min b hyt
    · intro a
      simp [falsePayoff, hx, hb₁]

/-- Every finite two-successor-class payoff matrix of the `false`-start form
has a pure saddle. -/
lemma exists_falsePayoff_saddle {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (x : A → Bool) (r : A → ℝ) (y : B → Bool) (q : B → ℝ) :
    ∃ a b v, IsSaddle (falsePayoff x r y q) a b v := by
  by_cases hA₀ : ∃ a, x a = false
  · by_cases hA₁ : ∃ a, x a = true
    · obtain ⟨a₀, ha₀, ha₀max⟩ := exists_max_on (fun a => x a = false) r hA₀
      obtain ⟨a₁, ha₁, ha₁max⟩ := exists_max_on (fun a => x a = true) r hA₁
      by_cases hB₀ : ∃ b, y b = false
      · obtain ⟨b₀, hb₀, hb₀min⟩ := exists_min_on (fun b => y b = false) q hB₀
        by_cases hB₁ : ∃ b, y b = true
        · obtain ⟨b₁, hb₁, hb₁min⟩ := exists_min_on (fun b => y b = true) q hB₁
          exact exists_saddle_of_all_classes x r y q a₀ ha₀ a₁ ha₁ b₀ hb₀ b₁ hb₁
            ha₀max ha₁max hb₀min hb₁min
        · have hy : ∀ b, y b = false := by
            intro b
            cases h : y b with
            | false => rfl
            | true => exact False.elim (hB₁ ⟨b, h⟩)
          exact exists_saddle_of_all_right_false x r y q a₀ ha₀ a₁ ha₁ b₀ hb₀
            ha₀max ha₁max hb₀min hy
      · have hy : ∀ b, y b = true := by
          intro b
          cases h : y b with
          | false => exact False.elim (hB₀ ⟨b, h⟩)
          | true => rfl
        obtain ⟨b₁, hb₁, hb₁min⟩ := exists_min_on (fun b => y b = true) q
          ⟨Classical.arbitrary B, hy _⟩
        exact exists_saddle_of_all_right_true x r y q a₀ ha₀ a₁ ha₁ b₁ hb₁
          ha₀max ha₁max hb₁min hy
    · have hx : ∀ a, x a = false := by
        intro a
        cases h : x a with
        | false => rfl
        | true => exact False.elim (hA₁ ⟨a, h⟩)
      exact exists_saddle_of_all_left_false x r y q hx
  · have hx : ∀ a, x a = true := by
      intro a
      cases h : x a with
      | false => exact False.elim (hA₀ ⟨a, h⟩)
      | true => rfl
    obtain ⟨a₁, ha₁, ha₁max'⟩ := exists_max_on (fun a => x a = true) r
      ⟨Classical.arbitrary A, hx _⟩
    have ha₁max : ∀ a, r a ≤ r a₁ := fun a => ha₁max' a (hx a)
    by_cases hB₀ : ∃ b, y b = false
    · obtain ⟨b₀, hb₀, hb₀min⟩ := exists_min_on (fun b => y b = false) q hB₀
      by_cases hB₁ : ∃ b, y b = true
      · obtain ⟨b₁, hb₁, hb₁min⟩ := exists_min_on (fun b => y b = true) q hB₁
        exact exists_saddle_of_all_left_true x r y q a₁ b₀ hb₀ b₁ hb₁
          ha₁max hb₀min hb₁min hx
      · have hy : ∀ b, y b = false := by
          intro b
          cases h : y b with
          | false => rfl
          | true => exact False.elim (hB₁ ⟨b, h⟩)
        exact exists_saddle_of_all_left_true_all_right_false x r y q a₁ b₀ ha₁max
          (fun b => hb₀min b (hy b)) hx hy
    · have hy : ∀ b, y b = true := by
        intro b
        cases h : y b with
        | false => exact False.elim (hB₀ ⟨b, h⟩)
        | true => rfl
      obtain ⟨b₁, hb₁, hb₁min⟩ := exists_min_on (fun b => y b = true) q
        ⟨Classical.arbitrary B, hy _⟩
      exact exists_saddle_of_all_left_true_all_right_true x r y q b₁
        (fun b => hb₁min b (hy b)) hx hy

/-- The payoff from the Min-owned state `true`. -/
noncomputable def truePayoff {A B : Type*} (x : A → Bool) (r : A → ℝ)
    (y : B → Bool) (q : B → ℝ) (a : A) (b : B) : ℝ :=
  if y b = true then q b else if x a = false then r a else (r a + q b) / 2

lemma truePayoff_eq_cycleMeanOf {A B : Type*} (x : A → Bool) (r : A → ℝ)
    (y : B → Bool) (q : B → ℝ) (a : A) (b : B) :
    truePayoff x r y q a b =
      cycleMeanOf (x a) (r a) (y b) (q b) true := by
  cases hx : x a <;> cases hy : y b <;> simp [truePayoff, cycleMeanOf, hx, hy]

/-- The `true`-start matrix is the negated transpose of a `false`-start
matrix, after complementing successors and negating rewards. -/
lemma truePayoff_eq_neg_falsePayoff {A B : Type*} (x : A → Bool) (r : A → ℝ)
    (y : B → Bool) (q : B → ℝ) (a : A) (b : B) :
    truePayoff x r y q a b =
      -falsePayoff (fun b => !(y b)) (fun b => -q b)
        (fun a => !(x a)) (fun a => -r a) b a := by
  cases hx : x a <;> cases hy : y b <;>
    simp [truePayoff, falsePayoff, hx, hy] <;> ring

/-- Every finite `true`-start payoff matrix has a pure saddle.  This is the
negated-transpose dual of `exists_falsePayoff_saddle`. -/
lemma exists_truePayoff_saddle {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (x : A → Bool) (r : A → ℝ) (y : B → Bool) (q : B → ℝ) :
    ∃ a b v, IsSaddle (truePayoff x r y q) a b v := by
  obtain ⟨b, a, w, hs⟩ := exists_falsePayoff_saddle
    (fun b => !(y b)) (fun b => -q b) (fun a => !(x a)) (fun a => -r a)
  refine ⟨a, b, -w, ?_, ?_⟩
  · intro b'
    have h := neg_le_neg (hs.2 b')
    simpa only [truePayoff_eq_neg_falsePayoff, neg_neg] using h
  · intro a'
    have h := neg_le_neg (hs.1 a')
    simpa only [truePayoff_eq_neg_falsePayoff, neg_neg] using h

/-- Valid actions at the Max-owned state, as a finite type. -/
def MaxAction {A : Type*} (G : Arena Bool A) : Type _ :=
  {a : A // G.valid false a}

/-- Valid actions at the Min-owned state, as a finite type. -/
def MinAction {A : Type*} (G : Arena Bool A) : Type _ :=
  {a : A // G.valid true a}

/-- Extend a valid Max action to a memoryless function on both states. -/
noncomputable def maxStrategyOf {A : Type*} (G : Arena Bool A) (a : MaxAction G) : Bool → A :=
  fun s => if s = false then a.1 else Classical.choose (G.exists_valid true)

/-- Extend a valid Min action to a memoryless function on both states. -/
noncomputable def minStrategyOf {A : Type*} (G : Arena Bool A) (b : MinAction G) : Bool → A :=
  fun s => if s = true then b.1 else Classical.choose (G.exists_valid false)

@[simp] lemma maxStrategyOf_false {A : Type*} (G : Arena Bool A) (a : MaxAction G) :
    maxStrategyOf G a false = a.1 := by
  simp [maxStrategyOf]

@[simp] lemma minStrategyOf_true {A : Type*} (G : Arena Bool A) (b : MinAction G) :
    minStrategyOf G b true = b.1 := by
  simp [minStrategyOf]

lemma maxStrategyOf_valid {A : Type*} (G : Arena Bool A) (hT : G.owner true = .min)
    (a : MaxAction G) : MemorylessProfileEnergy.MaxValid G (maxStrategyOf G a) := by
  intro s hs
  cases s with
  | false => exact a.2
  | true => rw [hT] at hs; cases hs

lemma minStrategyOf_valid {A : Type*} (G : Arena Bool A) (hF : G.owner false = .max)
    (b : MinAction G) : MemorylessProfileEnergy.MinValid G (minStrategyOf G b) := by
  intro s hs
  cases s with
  | false => rw [hF] at hs; cases hs
  | true => exact b.2

/-- A pure action saddle gives memoryless optimal strategies at either initial
state, with the value certified against every memoryless opponent strategy. -/
lemma exists_memorylessDeterminedAt {A : Type*} [Fintype A] (G : Arena Bool A)
    (hF : G.owner false = .max) (hT : G.owner true = .min) (s : Bool) :
    ∃ v : ℝ, MemorylessDeterminedAt G s v := by
  classical
  letI : Fintype (MaxAction G) := Subtype.fintype _
  letI : Fintype (MinAction G) := Subtype.fintype _
  letI : Nonempty (MaxAction G) :=
    ⟨⟨Classical.choose (G.exists_valid false), Classical.choose_spec (G.exists_valid false)⟩⟩
  letI : Nonempty (MinAction G) :=
    ⟨⟨Classical.choose (G.exists_valid true), Classical.choose_spec (G.exists_valid true)⟩⟩
  let x : MaxAction G → Bool := fun a => G.step false a.1
  let r : MaxAction G → ℝ := fun a => G.reward false a.1
  let y : MinAction G → Bool := fun b => G.step true b.1
  let q : MinAction G → ℝ := fun b => G.reward true b.1
  cases s with
  | false =>
      obtain ⟨a, b, v, hs⟩ := exists_falsePayoff_saddle x r y q
      refine ⟨v, ?_⟩
      constructor
      · refine ⟨maxStrategyOf G a, mem_maxStrategies.mpr (maxStrategyOf_valid G hT a), ?_⟩
        intro τ hτ
        let b' : MinAction G := ⟨τ true, (mem_minStrategies.mp hτ) true hT⟩
        calc
          v ≤ falsePayoff x r y q a b' := hs.1 b'
          _ = profileValue G (maxStrategyOf G a) τ false := by
            rw [profileValue_eq_cycleMeanOf hF hT]
            simpa [x, r, y, q, b'] using (falsePayoff_eq_cycleMeanOf x r y q a b')
      · refine ⟨minStrategyOf G b, mem_minStrategies.mpr (minStrategyOf_valid G hF b), ?_⟩
        intro σ hσ
        let a' : MaxAction G := ⟨σ false, (mem_maxStrategies.mp hσ) false hF⟩
        calc
          profileValue G σ (minStrategyOf G b) false = falsePayoff x r y q a' b := by
            rw [profileValue_eq_cycleMeanOf hF hT]
            simpa [x, r, y, q, a'] using (falsePayoff_eq_cycleMeanOf x r y q a' b).symm
          _ ≤ v := hs.2 a'
  | true =>
      obtain ⟨a, b, v, hs⟩ := exists_truePayoff_saddle x r y q
      refine ⟨v, ?_⟩
      constructor
      · refine ⟨maxStrategyOf G a, mem_maxStrategies.mpr (maxStrategyOf_valid G hT a), ?_⟩
        intro τ hτ
        let b' : MinAction G := ⟨τ true, (mem_minStrategies.mp hτ) true hT⟩
        calc
          v ≤ truePayoff x r y q a b' := hs.1 b'
          _ = profileValue G (maxStrategyOf G a) τ true := by
            rw [profileValue_eq_cycleMeanOf hF hT]
            simpa [x, r, y, q, b'] using (truePayoff_eq_cycleMeanOf x r y q a b')
      · refine ⟨minStrategyOf G b, mem_minStrategies.mpr (minStrategyOf_valid G hF b), ?_⟩
        intro σ hσ
        let a' : MaxAction G := ⟨σ false, (mem_maxStrategies.mp hσ) false hF⟩
        calc
          profileValue G σ (minStrategyOf G b) true = truePayoff x r y q a' b := by
            rw [profileValue_eq_cycleMeanOf hF hT]
            simpa [x, r, y, q, a'] using (truePayoff_eq_cycleMeanOf x r y q a' b).symm
          _ ≤ v := hs.2 a'

/-- **Finite memoryless determinacy for an arbitrary two-state arena.** -/
theorem maxMinValue_eq_minMaxValue {A : Type*} [Fintype A] (G : Arena Bool A)
    (hF : G.owner false = .max) (hT : G.owner true = .min) (s : Bool) :
    maxMinValue G s = minMaxValue G s := by
  obtain ⟨v, hv⟩ := exists_memorylessDeterminedAt G hF hT s
  exact (maxMinValue_eq_minMaxValue_of_determined G s hv).1.trans
    (maxMinValue_eq_minMaxValue_of_determined G s hv).2.symm

/-- Both players have memoryless optimal strategies at the common value. -/
theorem memorylessDetermined {A : Type*} [Fintype A] (G : Arena Bool A)
    (hF : G.owner false = .max) (hT : G.owner true = .min) (s : Bool) :
    MemorylessDeterminedAt G s (maxMinValue G s) :=
  determined_of_maxMinValue_eq_minMaxValue G s (maxMinValue_eq_minMaxValue G hF hT s)

/-- The requested finite minimax theorem and its optimal-strategy package. -/
theorem finite_memoryless_minimax {A : Type*} [Fintype A] (G : Arena Bool A)
    (hF : G.owner false = .max) (hT : G.owner true = .min) (s : Bool) :
    maxMinValue G s = minMaxValue G s ∧
      MemorylessDeterminedAt G s (maxMinValue G s) :=
  ⟨maxMinValue_eq_minMaxValue G hF hT s, memorylessDetermined G hF hT s⟩

end SafeAgents.Others.TwoStateDeterminacy
