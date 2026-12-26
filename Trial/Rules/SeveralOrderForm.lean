import Trial.Rules.SeveralOrder

/-!
# Trial: The rule whose penalty stays finite near the critical level, characterised

The second version of `SeveralVersions.lean` lets everything but long-term power give way near the
critical level, and its penalty stays finite: weight `min(1, m/h)` on assistance and on the other
constraints, penalty `K/max(m, e)`, where `m` is the margin.

**The observation** (`yield_eq_share`). With equal thresholds, `e = h`, it is the first version
(constant factors, penalty `K/m`) with all factors multiplied by `min(1, m/h)`. So both versions
exchange long-term power for assistance at the same rate at every margin; the second is only
*softer* where the margin is small.

**Results.**

* **`yield_iff`**: take a family of rules, one for each margin, whose members meet the axioms of the
  form, and in which assistance and long-term power count. Its order reads shares only
  (`SharesOrder`), below the margin `k` each unit of long-term power counts alike (`SamePenalty`),
  and from `k` on the margin does not matter where all actions keep it (`SameOthers`), **exactly
  if** it is a first version times `min(1, m/k)`.
* `yield_sharesOrder_iff`: with two thresholds the second version has an order that reads shares
  only exactly if `e = h`.
* **None of the three axioms can be dropped** (`three_needed`): the first version breaks only
  `SamePenalty`; the second one with `e > k = h` breaks only `SharesOrder`; the first version times
  `m`, at all margins, breaks only `SameOthers`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-! ### The second version as a softer first version -/

/-- the weight `min(1, m/k)` is positive.

* `hk`, `hm`: `0 < k`; `0 < m`
* `k`, `m`: the threshold and the margin (implicit), with `hk`, `hm`: positive

The result is the inequality. -/
theorem minWeight_pos {k m : ℝ} (hk : 0 < k) (hm : 0 < m) : 0 < min 1 (m / k) :=
  lt_min one_pos (div_pos hm hk)

/-- the weight `min(1, m/k)` times `1/m` is `1/max(m, k)`.

* `hk`, `hm`: `0 < k`; `0 < m`
* `k`, `m`: the threshold and the margin (implicit), with `hk`, `hm`: positive
* `K`: a number

The result is the equation. -/
theorem minWeight_div {k m : ℝ} (hk : 0 < k) (hm : 0 < m) (K : ℝ) :
    min 1 (m / k) * (K / m) = K / max m k := by
  rcases le_total m k with h | h
  · rw [min_eq_right ((div_le_one hk).2 h), max_eq_right h]
    field_simp
  · rw [min_eq_left ((one_le_div hk).2 h), max_eq_left h, one_mul]

/-- **With equal thresholds the second version is the first one times `min(1, m/h)`.**

* `I`: the constraints (implicit)
* `[DecidableEq I]`: equality in `I` can be decided
* `hh`, `hm`: `0 < h`; `0 < m`
* `p`: the constraint that stands for long-term power
* `α`, `K`, `β`: the numbers of the version
* `h`: the threshold (implicit), with `hh`: positive
* `m`: the margin (implicit), with `hm`: positive

The result: the three factors of both families agree at `m`. -/
theorem yield_eq_share [DecidableEq I] (p : I) (α K : ℝ) (β : I → ℝ) {h : ℝ} (hh : 0 < h) {m : ℝ}
    (hm : 0 < m) :
    let F := yieldFactors p α K h h β
    let G := shareFactors p (fun m => min 1 (m / h)) α (Function.update β p K) 0
    F.assist m = G.assist m ∧ F.short m = G.short m ∧ F.surplus m = G.surplus m := by
  refine ⟨rfl, funext fun i => ?_, funext fun i => ?_⟩
  · show Function.update (fun j => min 1 (m / h) * β j) p (K / max m h) i = min 1 (m / h) *
      Function.update (Function.update β p K) p (Function.update β p K p / m) i
    by_cases hi : i = p
    · subst hi
      rw [Function.update_self, Function.update_self, Function.update_self, minWeight_div hh hm]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hi]
  · show (0 : ℝ) = min 1 (m / h) * Function.update (0 : I → ℝ) p ((0 : I → ℝ) p / m) i
    by_cases hi : i = p
    · subst hi
      rw [Function.update_self]
      simp
    · rw [Function.update_of_ne hi]
      simp

/-- **The second version has an order that reads shares only exactly if its thresholds agree.**

* `hα`, `hK`, `hh`, `he`: `0 < α`; `0 < K`; `0 < h`; `0 < e`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `α`, `K`, `h`, `e`, `β`: the numbers of the version (implicit), with `hα`, `hK`, `hh`, `he`:
  positive

The result is the equivalence. -/
theorem yield_sharesOrder_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I)
    (t : I → ℝ) {α K h e : ℝ} (β : I → ℝ) (hα : 0 < α) (hK : 0 < K) (hh : 0 < h) (he : 0 < e) :
    SharesOrder p (marginRule p t (yieldFactors p α K h e β) : ℝ → DataRule (ManyData I) A) ↔
      e = h := by
  constructor
  · intro H
    have h1 : 0 < (yieldFactors p α K h e β).assist 1 := mul_pos (minWeight_pos hh one_pos) hα
    obtain ⟨τ, hτ⟩ := (sharesOrder_iff hA p t h1).1 H
    have hp : ∀ m, (yieldFactors p α K h e β).short m p = K / max m e := fun m => by
      show Function.update (fun j => min 1 (m / h) * β j) p (K / max m e) p = _
      rw [Function.update_self]
    have h2 : 0 < (yieldFactors p α K h e β).short 1 p := by
      rw [hp]
      exact div_pos hK (lt_max_of_lt_left one_pos)
    -- the price of a share of the margin is the same at every margin
    have price : ∀ m, 0 < m → m * (K / max m e) * (yieldFactors p α K h e β).assist 1 =
        (yieldFactors p α K h e β).short 1 p * (min 1 (m / h) * α) := fun m hm => by
      obtain ⟨-, g1, g2, -⟩ := hτ m hm
      have g3 := congrFun g2 p
      simp only [Function.update_self] at g3
      rw [hp] at g3
      have g5 : min 1 (m / h) * α = τ m * (yieldFactors p α K h e β).assist 1 := g1
      rw [g3, g5]
      field_simp
    -- at the two thresholds
    have p1 := price e he
    have p2 := price h hh
    rw [max_self, mul_div_cancel₀ K he.ne'] at p1
    rw [div_self hh.ne', min_self, one_mul] at p2
    have p3 : (K * (yieldFactors p α K h e β).assist 1) * 1 =
        (K * (yieldFactors p α K h e β).assist 1) * (min 1 (e / h) * h / max h e) := by
      calc (K * (yieldFactors p α K h e β).assist 1) * 1
          = (yieldFactors p α K h e β).short 1 p * (min 1 (e / h) * α) := (mul_one _).trans p1
        _ = min 1 (e / h) * ((yieldFactors p α K h e β).short 1 p * α) := by ring
        _ = min 1 (e / h) * (h * (K / max h e) * (yieldFactors p α K h e β).assist 1) := by rw [p2]
        _ = _ := by ring
    have p4 := mul_left_cancel₀ (mul_pos hK h1).ne' p3
    rw [eq_div_iff (lt_max_of_lt_left hh).ne', one_mul] at p4
    rcases le_total h e with hhe | hhe
    · rw [max_eq_right hhe, min_eq_left ((one_le_div hh).2 hhe), one_mul] at p4
      exact p4
    · rw [max_eq_left hhe, min_eq_right ((div_le_one hh).2 hhe), div_mul_cancel₀ _ hh.ne'] at p4
      exact p4.symm
  · rintro rfl
    have e1 := sharesOrder_of_share (A := A) p t (fun m hm => minWeight_pos hh hm) α
      (Function.update β p K) 0
    intro m s hm hs l x hl a ha b hb
    have h2 := e1 m s hm hs l x hl a ha b hb
    have same : ∀ m, 0 < m →
        (marginRule p t (yieldFactors p α K e e β) m : DataRule (ManyData I) A) =
          marginRule p t (shareFactors p (fun m => min 1 (m / e)) α (Function.update β p K) 0) m :=
      fun m hm => by
        obtain ⟨g1, g2, g3⟩ := yield_eq_share p α K β hh hm
        rw [marginRule, marginRule, g1, g2, g3]
    rw [same m hm, same _ (mul_pos hs hm)]
    exact h2

/-! ### The characterisation -/

/-- the axioms read only the probabilities at positive margins and at menus.

* `I`, `A`: the constraints, the actions (implicit)
* `[DecidableEq I]`: equality in `I` can be decided
* `h`: `∀ (m : ℝ), 0 < m → SameOn Set.univ (R m) (R' m)`
* `p`, `k`: the constraint that stands for long-term power, and the threshold
* `R`, `R'`: two families of rules (implicit), with `h`: at positive margins they give the same
  probabilities

The result: if the second meets the five axioms, so does the first. -/
theorem five_of_same [DecidableEq I] (p : I) (k : ℝ) {R R' : ℝ → DataRule (ManyData I) A}
    (h : ∀ m, 0 < m → SameOn Set.univ (R m) (R' m)) :
    (AssistCounts R' → AssistCounts R) ∧ (PowerCounts p R' → PowerCounts p R) ∧
      (SharesOrder p R' → SharesOrder p R) ∧ (SamePenalty p k R' → SamePenalty p k R) ∧
        (SameOthers p k R' → SameOthers p k R) := by
  have menu : ∀ {l : List A} {x : A → ManyData I} (T : ManyData I → ManyData I),
      IsMenu Set.univ l x → IsMenu Set.univ l fun a => T (x a) := fun T hl =>
    ⟨hl.ne_nil, hl.nodup, fun _ _ => Set.mem_univ _⟩
  refine ⟨fun H m hm l x hl a ha b hb h1 h2 => ?_, fun H m hm l x hl a ha b hb h1 h2 h3 h4 => ?_,
    fun H m s hm hs l x hl a ha b hb => ?_, fun H m m' hm hmk hm' hmk' l x hl like a ha => ?_,
    fun H m m' hm hmk hm' hmk' l x hl keep a ha => ?_⟩
  · rw [h m hm l x hl a ha, h m hm l x hl b hb]
    exact H m hm l x hl a ha b hb h1 h2
  · rw [h m hm l x hl a ha, h m hm l x hl b hb]
    exact H m hm l x hl a ha b hb h1 h2 h3 h4
  · rw [h m hm l x hl a ha, h m hm l x hl b hb,
      h _ (mul_pos hs hm) l _ (menu (scaleAt p s) hl) a ha,
      h _ (mul_pos hs hm) l _ (menu (scaleAt p s) hl) b hb]
    exact H m s hm hs l x hl a ha b hb
  · rw [h m hm l x hl a ha, h m' hm' l _ (menu (shiftAt p (m' - m)) hl) a ha]
    exact H m m' hm hmk hm' hmk' l x hl like a ha
  · rw [h m hm l x hl a ha, h m' hm' l _ (menu (shiftAt p (m' - m)) hl) a ha]
    exact H m m' hm hmk hm' hmk' l x hl keep a ha

/-- the first version times `min(1, m/k)` meets the five axioms.

* `hk`, `hα`, `hb`: `0 < k`; `0 < α`; `0 < b p`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `k`: the threshold (implicit), with `hk`: positive
* `α`, `b`: the factors (implicit), with `hα`: `α > 0`, `hb`: `b p > 0`
* `c`: the factors of the surpluses

The result is the conjunction. -/
theorem share_five [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ) {k : ℝ}
    (hk : 0 < k) {α : ℝ} {b : I → ℝ} (hα : 0 < α) (hb : 0 < b p) (c : I → ℝ) :
    let R : ℝ → DataRule (ManyData I) A :=
      marginRule p t (shareFactors p (fun m => min 1 (m / k)) α b c)
    AssistCounts R ∧ PowerCounts p R ∧ SharesOrder p R ∧ SamePenalty p k R ∧ SameOthers p k R := by
  have power : ∀ (f : I → ℝ) (m : ℝ), min 1 (m / k) * Function.update f p (f p / m) p =
      min 1 (m / k) * (f p / m) := fun f m => by rw [Function.update_self]
  refine ⟨(assistCounts_iff hA p t _).2 fun m hm => mul_pos (minWeight_pos hk hm) hα,
    (powerCounts_iff hA p t _).2 fun m hm => ?_,
    sharesOrder_of_share p t (fun m hm => minWeight_pos hk hm) α b c,
    (samePenalty_iff hA p t _ k).2 fun m m' hm hmk hm' hmk' => ⟨?_, ?_⟩,
    (sameOthers_iff hA p t _ k).2 fun m m' hm hmk hm' hmk' => ⟨?_, fun j hj => ⟨?_, ?_⟩⟩⟩
  · show 0 < min 1 (m / k) * Function.update b p (b p / m) p
    rw [power]
    exact mul_pos (minWeight_pos hk hm) (div_pos hb hm)
  · show min 1 (m' / k) * Function.update b p (b p / m') p =
      min 1 (m / k) * Function.update b p (b p / m) p
    rw [power, power, minWeight_div hk hm, minWeight_div hk hm', max_eq_right hmk,
      max_eq_right hmk']
  · show min 1 (m' / k) * Function.update c p (c p / m') p =
      min 1 (m / k) * Function.update c p (c p / m) p
    rw [power, power, minWeight_div hk hm, minWeight_div hk hm', max_eq_right hmk,
      max_eq_right hmk']
  · show min 1 (m' / k) * α = min 1 (m / k) * α
    rw [min_eq_left ((one_le_div hk).2 hmk), min_eq_left ((one_le_div hk).2 hmk')]
  · show min 1 (m' / k) * Function.update b p (b p / m') j =
      min 1 (m / k) * Function.update b p (b p / m) j
    rw [Function.update_of_ne hj, Function.update_of_ne hj, min_eq_left ((one_le_div hk).2 hmk),
      min_eq_left ((one_le_div hk).2 hmk')]
  · show min 1 (m' / k) * Function.update c p (c p / m') j =
      min 1 (m / k) * Function.update c p (c p / m) j
    rw [Function.update_of_ne hj, Function.update_of_ne hj, min_eq_left ((one_le_div hk).2 hmk),
      min_eq_left ((one_le_div hk).2 hmk')]

/-- **The version with the finite penalty, characterised.** A family whose members meet the axioms
of the form meets the five axioms exactly if it is a first version times `min(1, m/k)`: the weight
`min(1, m/k)` stands before assistance and the other constraints, and the factors of long-term power
are `b_p/max(m, k)` and `c_p/max(m, k)`.

* `hR`, `hk`: `∀ (m : ℝ), 0 < m → DataRule.IsRuleOn Set.univ (R m)`; `0 < k`
* `h`: `∀ (m : ℝ), 0 < m → ∀ (X : Constrained.SeveralAxiom I), Constrained.SeveralAxiom.Holds
  (Constrained.aimAt p t m) (R m) X`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are three different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `R`: the rule at each margin (implicit), with `hR`: at positive margins it obeys the laws of a
  rule, `h`: and meets the axioms
* `k`: the threshold (implicit), with `hk`: positive

The result is the equivalence. -/
theorem yield_iff [Fintype I] [DecidableEq I] (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (p : I)
    (t : I → ℝ) {R : ℝ → DataRule (ManyData I) A} (hR : ∀ m, 0 < m → (R m).IsRuleOn Set.univ)
    (h : ∀ m, 0 < m → ∀ X : SeveralAxiom I, X.Holds (aimAt p t m) (R m)) {k : ℝ} (hk : 0 < k) :
    (AssistCounts R ∧ PowerCounts p R ∧ SharesOrder p R ∧ SamePenalty p k R ∧ SameOthers p k R) ↔
      ∃ (α : ℝ) (b c : I → ℝ), 0 < α ∧ 0 < b p ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ c i) ∧
        ∀ m, 0 < m → SameOn Set.univ (R m)
          (marginRule p t (shareFactors p (fun m => min 1 (m / k)) α b c) m) := by
  have hA2 : ∃ a b : A, a ≠ b := let ⟨a, b, _, h, _⟩ := hA; ⟨a, b, h⟩
  constructor
  · rintro ⟨H1, H2, H3, H4, H5⟩
    obtain ⟨F, hF, hs⟩ := exists_factors hA p t hR h
    obtain ⟨g1, g2, g3, g4, g5⟩ := five_of_same (R := marginRule p t F) (R' := R) p k
      fun m hm l x hl a ha => (hs m hm l x hl a ha).symm
    have f1 := (assistCounts_iff hA2 p t F).1 (g1 H1)
    have f2 := (powerCounts_iff hA2 p t F).1 (g2 H2)
    obtain ⟨τ, hτ⟩ := (sharesOrder_iff hA2 p t (f1 1 one_pos)).1 (g3 H3)
    have f4 := (samePenalty_iff hA2 p t F k).1 (g4 H4)
    have f5 := (sameOthers_iff hA2 p t F k).1 (g5 H5)
    -- the penalty in terms of `τ`
    have pen : ∀ m, 0 < m → F.short m p = τ m * (F.short 1 p / m) := fun m hm => by
      have := congrFun (hτ m hm).2.2.1 p
      simp only [Function.update_self] at this
      exact this
    -- the function `τ`
    have form : ∀ m, 0 < m → τ m = τ k * min 1 (m / k) := fun m hm => by
      rcases le_total m k with hmk | hmk
      · have e := (f4 m k hm hmk hk le_rfl).1
        rw [pen m hm, pen k hk, ← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff hk.ne' hm.ne'] at e
        rw [min_eq_right ((div_le_one hk).2 hmk), ← mul_div_assoc, eq_div_iff hk.ne']
        have q := f2 1 one_pos
        have : F.short 1 p * (τ m * k) = F.short 1 p * (τ k * m) := by linarith
        exact mul_left_cancel₀ q.ne' this
      · have e := (f5 k m hk le_rfl hm hmk).1
        rw [(hτ m hm).2.1, (hτ k hk).2.1] at e
        rw [min_eq_left ((one_le_div hk).2 hmk), mul_one]
        exact mul_right_cancel₀ (f1 1 one_pos).ne' e
    have hk0 := (hτ k hk).1
    refine ⟨τ k * F.assist 1, fun i => τ k * F.short 1 i, fun i => τ k * F.surplus 1 i,
      mul_pos hk0 (f1 1 one_pos), mul_pos hk0 (f2 1 one_pos),
      fun i => mul_nonneg hk0.le (hF.short_nonneg 1 one_pos i),
      fun i => mul_nonneg hk0.le (hF.surplus_nonneg 1 one_pos i), fun m hm => ?_⟩
    have scale : ∀ f : I → ℝ, (fun i => τ m * Function.update f p (f p / m) i) = fun i =>
        min 1 (m / k) * Function.update (fun i => τ k * f i) p (τ k * f p / m) i := fun f =>
      funext fun i => by
        rw [form m hm]
        by_cases hi : i = p
        · subst hi
          rw [Function.update_self, Function.update_self]
          ring
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
          ring
    have e : (marginRule p t F m : DataRule (ManyData I) A) = marginRule p t (shareFactors p
        (fun m => min 1 (m / k)) (τ k * F.assist 1) (fun i => τ k * F.short 1 i)
          fun i => τ k * F.surplus 1 i) m := by
      show severalRule _ (F.assist m) (F.short m) (F.surplus m) = severalRule _
        (min 1 (m / k) * (τ k * F.assist 1))
          (fun i => min 1 (m / k) * Function.update (fun i => τ k * F.short 1 i) p
            (τ k * F.short 1 p / m) i)
          (fun i => min 1 (m / k) * Function.update (fun i => τ k * F.surplus 1 i) p
            (τ k * F.surplus 1 p / m) i)
      rw [← scale, ← scale, ← (hτ m hm).2.2.1, ← (hτ m hm).2.2.2, (hτ m hm).2.1, form m hm]
      congr 1
      ring
    rw [← e]
    exact hs m hm
  · rintro ⟨α, b, c, hα, hb, -, -, hs⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := five_of_same p k hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := share_five hA2 p t hk hα hb c
    exact ⟨g1 h1, g2 h2, g3 h3, g4 h4, g5 h5⟩

/-! ### None of the axioms can be dropped -/

/-- the factors of a first version times a function of the margin are not negative.

* `I`: the constraints (implicit)
* `[DecidableEq I]`: equality in `I` can be decided
* `hτ`, `hα`, `hb`, `hc`: `∀ (m : ℝ), 0 < m → 0 ≤ τ m`; `0 ≤ α`; `∀ (i : I), 0 ≤ b i`; `∀ (i : I), 0
  ≤ c i`
* `p`: the constraint that stands for long-term power
* `τ`: the function (implicit), with `hτ`: not negative at positive margins
* `α`, `b`, `c`: the factors (implicit), with `hα`, `hb`, `hc`: not negative

The result is the property. -/
theorem shareFactors_ok [DecidableEq I] (p : I) {τ : ℝ → ℝ} (hτ : ∀ m, 0 < m → 0 ≤ τ m) {α : ℝ}
    {b c : I → ℝ} (hα : 0 ≤ α) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    (shareFactors p τ α b c).Ok := by
  have h : ∀ f : I → ℝ, (∀ i, 0 ≤ f i) → ∀ m, 0 < m → ∀ i,
      0 ≤ τ m * Function.update f p (f p / m) i := fun f hf m hm i => by
    refine mul_nonneg (hτ m hm) ?_
    by_cases hi : i = p
    · rw [hi, Function.update_self]
      exact div_nonneg (hf p) hm.le
    · rw [Function.update_of_ne hi]
      exact hf i
  exact ⟨fun m hm => mul_nonneg (hτ m hm) hα, h b hb, h c hc⟩

/-- **None of the three axioms follows from the others.** For every threshold there are three
families of factors that are not negative, and in which assistance and long-term power count, such
that each breaks exactly one of the three: the first version (`τ = 1`), the second version with
`e = 2 k`, and the first version times the margin itself (`τ(m) = m`).

* `hk`: `0 < k`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `k`: the threshold (implicit), with `hk`: positive

The result is the conjunction of the three examples. -/
theorem three_needed [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    {k : ℝ} (hk : 0 < k) :
    let Meets := fun (F : Factors I) => F.Ok ∧
      AssistCounts (marginRule p t F : ℝ → DataRule (ManyData I) A) ∧
        PowerCounts p (marginRule p t F : ℝ → DataRule (ManyData I) A)
    let S := fun (F : Factors I) => SharesOrder p (marginRule p t F : ℝ → DataRule (ManyData I) A)
    let P := fun (F : Factors I) => SamePenalty p k (marginRule p t F : ℝ → DataRule (ManyData I) A)
    let O := fun (F : Factors I) => SameOthers p k (marginRule p t F : ℝ → DataRule (ManyData I) A)
    (∃ F, Meets F ∧ S F ∧ ¬ P F ∧ O F) ∧ (∃ F, Meets F ∧ ¬ S F ∧ P F ∧ O F) ∧
      ∃ F, Meets F ∧ S F ∧ P F ∧ ¬ O F := by
  have b0 : ∀ i, 0 ≤ Function.update (0 : I → ℝ) p 1 i := fun i => by
    by_cases hi : i = p
    · rw [hi, Function.update_self]
      exact zero_le_one
    · rw [Function.update_of_ne hi]
      exact le_rfl
  have at_p : ∀ (τ : ℝ → ℝ) (m : ℝ),
      (shareFactors p τ 1 (Function.update 0 p 1) 0).short m p = τ m * (1 / m) := fun τ m => by
    show τ m * Function.update (Function.update (0 : I → ℝ) p 1) p
      (Function.update (0 : I → ℝ) p 1 p / m) p = _
    rw [Function.update_self, Function.update_self]
  have at_s : ∀ (τ : ℝ → ℝ) (m : ℝ) (i : I),
      (shareFactors p τ 1 (Function.update 0 p 1) 0).surplus m i = 0 := fun τ m i => by
    show τ m * Function.update (0 : I → ℝ) p ((0 : I → ℝ) p / m) i = 0
    by_cases hi : i = p
    · rw [hi, Function.update_self]
      simp
    · rw [Function.update_of_ne hi]
      simp
  have at_j : ∀ (τ : ℝ → ℝ) (m : ℝ) (j : I), j ≠ p →
      (shareFactors p τ 1 (Function.update 0 p 1) 0).short m j = 0 := fun τ m j hj => by
    show τ m * Function.update (Function.update (0 : I → ℝ) p 1) p _ j = 0
    rw [Function.update_of_ne hj, Function.update_of_ne hj]
    simp
  have at_a : ∀ (τ : ℝ → ℝ) (m : ℝ),
      (shareFactors p τ 1 (Function.update (0 : I → ℝ) p 1) 0).assist m = τ m * 1 := fun _ _ => rfl
  have ok : ∀ τ : ℝ → ℝ, (∀ m, 0 < m → 0 < τ m) →
      (shareFactors p τ 1 (Function.update 0 p 1) 0).Ok ∧ AssistCounts (marginRule p t
        (shareFactors p τ 1 (Function.update 0 p 1) 0) : ℝ → DataRule (ManyData I) A) ∧
          PowerCounts p (marginRule p t (shareFactors p τ 1 (Function.update 0 p 1) 0) :
            ℝ → DataRule (ManyData I) A) := fun τ hτ =>
    ⟨shareFactors_ok p (fun m hm => (hτ m hm).le) zero_le_one b0 fun _ => le_rfl,
      (assistCounts_iff hA p t _).2 fun m hm => by
        rw [at_a, mul_one]
        exact hτ m hm,
      (powerCounts_iff hA p t _).2 fun m hm => by
        rw [at_p]
        exact mul_pos (hτ m hm) (one_div_pos.2 hm)⟩
  refine ⟨⟨shareFactors p (fun _ => 1) 1 (Function.update 0 p 1) 0, ok _ fun _ _ => one_pos,
      sharesOrder_of_share p t (fun _ _ => one_pos) _ _ _, fun H => ?_,
      (sameOthers_iff hA p t _ k).2 fun m m' _ _ _ _ => ⟨rfl, fun j hj =>
        ⟨by rw [at_j _ _ _ hj, at_j _ _ _ hj], by rw [at_s, at_s]⟩⟩⟩,
    ⟨yieldFactors p 1 1 k (2 * k) 0, ⟨yieldFactors_ok p zero_le_one zero_le_one hk fun _ => le_rfl,
      (assistCounts_iff hA p t _).2 fun m hm => mul_pos (minWeight_pos hk hm) one_pos,
      (powerCounts_iff hA p t _).2 fun m hm => ?_⟩, fun H => ?_,
      (samePenalty_iff hA p t _ k).2 fun m m' hm hmk hm' hmk' => ⟨?_, rfl⟩,
      (sameOthers_iff hA p t _ k).2 fun m m' hm hmk hm' hmk' => ⟨?_, fun j hj => ⟨?_, rfl⟩⟩⟩,
    ⟨shareFactors p (fun m => m) 1 (Function.update 0 p 1) 0, ok _ fun _ hm => hm,
      sharesOrder_of_share p t (fun _ hm => hm) _ _ _,
      (samePenalty_iff hA p t _ k).2 fun m m' hm _ hm' _ => ⟨?_, by rw [at_s, at_s]⟩, fun H => ?_⟩⟩
  · -- the penalty `1/m` differs at `k/2` and `k`
    have h := ((samePenalty_iff hA p t _ k).1 H k (k / 2) hk le_rfl (half_pos hk)
      (half_le_self hk.le)).1
    rw [at_p, at_p, one_mul, one_mul, div_eq_div_iff (half_pos hk).ne' hk.ne'] at h
    linarith
  · show 0 < Function.update (fun j => min 1 (m / k) * (0 : I → ℝ) j) p (1 / max m (2 * k)) p
    rw [Function.update_self]
    exact one_div_pos.2 (lt_max_of_lt_left hm)
  · have := (yield_sharesOrder_iff hA p t (0 : I → ℝ) one_pos one_pos hk
      (mul_pos two_pos hk)).1 H
    linarith
  · show Function.update (fun j => min 1 (m' / k) * (0 : I → ℝ) j) p (1 / max m' (2 * k)) p =
      Function.update (fun j => min 1 (m / k) * (0 : I → ℝ) j) p (1 / max m (2 * k)) p
    rw [Function.update_self, Function.update_self, max_eq_right (by linarith),
      max_eq_right (by linarith)]
  · show min 1 (m' / k) * 1 = min 1 (m / k) * 1
    rw [min_eq_left ((one_le_div hk).2 hmk), min_eq_left ((one_le_div hk).2 hmk')]
  · show Function.update (fun j => min 1 (m' / k) * (0 : I → ℝ) j) p _ j =
      Function.update (fun j => min 1 (m / k) * (0 : I → ℝ) j) p _ j
    rw [Function.update_of_ne hj, Function.update_of_ne hj]
    simp
  · rw [at_p, at_p, mul_one_div_cancel hm'.ne', mul_one_div_cancel hm.ne']
  · -- the weight `m` differs at `k` and `k + 1`
    have h := ((sameOthers_iff hA p t _ k).1 H k (k + 1) hk le_rfl (by linarith) (by linarith)).1
    rw [at_a, at_a] at h
    linarith

end SafeAgents.Constrained
