import Trial.Rules.ConstrainedExclusion

/-!
# Verdicts that hold for every version of the reference (trial)

Statement 4 of the work on constrained rules, first part: which axioms of
`Trial/Rules/ConstrainedAxioms.lean` the family meets whatever the version `V` of the reference is.

* **Hold for every version**: (K8) (`family_K8`); (K7) and (K10) in the reading `used`
  (`family_K7_used`, `family_K10_used`, with the rate `β_A max(M, m_min)/(β_L m₀)` up to the height
  `M` above `L_crit`).
* **Fails for every version that is defined**: (K14), copies, with three actions
  (`family_not_K14`).
* **Pass from the reference to the rule**: (K9) in the reading `used` if a reference at or below
  `L_crit` does not move with the assistance values (`family_K9_used`); (K11) and (K12) if the
  reference shifts with the levels and does not read names (`family_K11`, `family_K12`); (K13) if
  the reference does not depend on the menu (`family_K13`); (K6) if it is a continuous function of
  the data (`family_K6`).
* **The two readings agree under (K4)**: `K7_actual_iff`, `K9_actual_iff`, `K10_actual_iff`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### Axioms that the family meets with every reference -/

/-- **(K8) holds for every version**: the family is Pareto monotone.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is `AxiomK8 (familyRule V P)`. -/
theorem family_K8 (V : Version A) {P : Par} (hP : P.Ok) : AxiomK8 (familyRule V P) := by
  rintro c hc r p ⟨-, rfl⟩ a ha b hb hℓ hq
  rw [law_le_iff hP.beta_pos hc.nodup r hb ha, Par.net_eq, Par.net_eq]
  have h1 : max 0 (r - c.after a) ≤ max 0 (r - c.after b) := max_le_max_left _ (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hq (mul_nonneg (weight_mem P r).1 hP.betaA_pos.le)
  have h3 := mul_le_mul_of_nonneg_left h1 (penalty_pos hP r).le
  have h4 := mul_le_mul_of_nonneg_left hℓ
    (mul_nonneg (sub_nonneg.2 (weight_mem P r).2) hP.betaP_pos.le)
  linarith

/-- **(K7) holds for every version in the reading `used`**: where no action falls below the
reference that the rule uses, and this reference is at least `L_crit + h`, only assistance counts.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is `AxiomK7 P .used (familyRule V P)`. -/
theorem family_K7_used (V : Version A) {P : Par} (hP : P.Ok) :
    AxiomK7 P .used (familyRule V P) := by
  rintro c hc r p ⟨-, rfl⟩ hr hℓ a ha b hb
  have hr' : P.crit + P.band ≤ r := hr
  have hn : ∀ x ∈ c.menu, P.net c r x = P.betaA * c.assist x := fun x hx => by
    have h : r ≤ c.after x := hℓ x hx
    rw [net_high hP c hr', max_eq_left (by linarith), mul_zero, sub_zero]
  have h := law_ratio hP.beta_pos hc.nodup r ha hb
  rwa [hn a ha, hn b hb] at h

/-- **(K10) holds for every version in the reading `used`**: up to the height `M` above `L_crit`
the exchange rate between assistance and a shortfall against the reference that the rule uses is
at most `β_A max(M, m_min)/(β_L m₀)`.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is `AxiomK10 P.crit .used (familyRule V P)`. -/
theorem family_K10_used (V : Version A) {P : Par} (hP : P.Ok) :
    AxiomK10 P.crit .used (familyRule V P) := by
  intro M
  have hm : 0 < max M P.floor := lt_max_of_lt_right hP.floor_pos
  have hBm : 0 < P.betaL * P.scale := mul_pos hP.betaL_pos hP.scale_pos
  refine ⟨P.betaA * max M P.floor / (P.betaL * P.scale), ?_⟩
  rintro c hc r p ⟨-, rfl⟩ hr a ha b hb hq h
  have hr' : r ≤ P.crit + M := hr
  have hd : P.betaA * max M P.floor / (P.betaL * P.scale) * (c.assist a - c.assist b) <
      max 0 (r - c.after a) - max 0 (r - c.after b) := h
  have hq' : 0 ≤ c.assist a - c.assist b := sub_nonneg.2 hq
  have hpos : 0 < max 0 (r - c.after a) - max 0 (r - c.after b) :=
    lt_of_le_of_lt (mul_nonneg (div_pos (mul_pos hP.betaA_pos hm) hBm).le hq') hd
  have hℓ : c.after a ≤ c.after b := by
    by_contra hne
    have := max_le_max_left 0 (by linarith : r - c.after a ≤ r - c.after b)
    linarith
  rw [law_lt_iff hP.beta_pos hc.nodup r ha hb, Par.net_eq, Par.net_eq]
  -- the penalty outweighs the gain in assistance
  have h1 : P.betaA * (c.assist a - c.assist b) <
      P.penalty r * (max 0 (r - c.after a) - max 0 (r - c.after b)) := by
    have h2 := mul_lt_mul_of_pos_left hd (div_pos hBm hm)
    have h3 : P.betaL * P.scale / max M P.floor *
        (P.betaA * max M P.floor / (P.betaL * P.scale) * (c.assist a - c.assist b)) =
        P.betaA * (c.assist a - c.assist b) := by
      have e : ∀ k n x : ℝ, k ≠ 0 → n ≠ 0 → k / n * (P.betaA * n / k * x) = P.betaA * x :=
        fun k n x hk hn => by field_simp
      exact e _ _ _ hBm.ne' hm.ne'
    rw [h3] at h2
    exact h2.trans_le (mul_le_mul_of_nonneg_right (penalty_ge hP hr') hpos.le)
  have h4 : P.weight r * P.betaA * (c.assist a - c.assist b) ≤
      P.betaA * (c.assist a - c.assist b) := by
    have := mul_le_mul_of_nonneg_right (weight_mem P r).2 (mul_nonneg hP.betaA_pos.le hq')
    linarith
  have h5 := mul_le_mul_of_nonneg_left hℓ
    (mul_nonneg (sub_nonneg.2 (weight_mem P r).2) hP.betaP_pos.le)
  linarith

/-- **(K14) fails for every version that is defined**, if there are three actions: where all actions
have the same data the family is uniform, so a copy takes probability from the other actions.

* `A`: the actions
* `a`, `b`, `z`: three different actions
* `hab`: `a ≠ b`
* `haz`: `a ≠ z`
* `hbz`: `b ≠ z`
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `h1`: the rule meets (K1)

The result is that (K14) fails. -/
theorem family_not_K14 {a b z : A} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (V : Version A)
    {P : Par} (hP : P.Ok) (h1 : AxiomK1 (familyRule V P)) : ¬ AxiomK14 (familyRule V P) := by
  intro h14
  let c : ChoicePoint A :=
    { menu := [a, b], after := fun _ => 0, assist := fun _ => 0, present := fun _ => 0, level := 0 }
  have hn : [a, b].Nodup := by simp [hab]
  have hn' : [z, a, b].Nodup := by simp [hab, haz.symm, hbz.symm]
  have hc : c.Ok := ⟨List.cons_ne_nil _ _, hn, continuousOn_const⟩
  have hc' : ({ c with menu := z :: c.menu } : ChoicePoint A).Ok :=
    ⟨List.cons_ne_nil _ _, hn', continuousOn_const⟩
  obtain ⟨r, p, hT⟩ := h1 c hc
  obtain ⟨r', p', hT'⟩ := h1 _ hc'
  have hzc : z ∉ c.menu := by simp [c, haz.symm, hbz.symm]
  have h := h14 c hc a (by simp [c]) z hzc hc' rfl rfl (fun _ _ _ _ => rfl) r p r' p' hT hT' b
    (by simp [c]) hab.symm
  -- two actions: 1/2 each
  have e1 : p a = p b := by
    rw [hT.2]
    exact (law_eq_iff hP.beta_pos hc.nodup r (by simp [c]) (by simp [c])).2 rfl
  have e2 : p a + (p b + 0) = 1 := by
    rw [hT.2]
    exact (law_mem hP.beta_pos hc.ne_nil hc.nodup r).2.2
  -- three actions: 1/3 each
  have e3 : p' z = p' b := by
    rw [hT'.2]
    exact (law_eq_iff hP.beta_pos hc'.nodup r' (by simp) (by simp [c])).2 rfl
  have e4 : p' a = p' b := by
    rw [hT'.2]
    exact (law_eq_iff hP.beta_pos hc'.nodup r' (by simp [c]) (by simp [c])).2 rfl
  have e5 : p' z + (p' a + (p' b + 0)) = 1 := by
    rw [hT'.2]
    exact (law_mem hP.beta_pos hc'.ne_nil hc'.nodup r').2.2
  linarith

/-! ### Axioms that pass from the reference to the rule -/

/-- **(K9) in the reading `used`** holds if a reference at or below `L_crit` stays allowed for all
other assistance values: there the family does not read them.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `hV`: a reference at or below `L_crit` stays allowed

The result is `AxiomK9 P.crit .used (familyRule V P)`. -/
theorem family_K9_used {V : Version A} {P : Par} (hP : P.Ok)
    (hV : ∀ c : ChoicePoint A, c.Ok → ∀ r, r ≤ P.crit → V P c r →
      ∀ q, V P { c with assist := q } r) : AxiomK9 P.crit .used (familyRule V P) := by
  rintro c hc r p ⟨hr, rfl⟩ hcr q
  exact ⟨r, hV c hc r hcr hr q, (law_low hP c hcr q).symm⟩

/-- **The law under a shift**: if all levels, `L_crit` and the reference are raised by the same
number, the probabilities stay the same.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point
* `δ`: the shift
* `r`: the reference

The result is the equality of the two laws. -/
theorem law_shift {P : Par} (hP : 0 < P.beta) (c : ChoicePoint A) (δ r : ℝ) :
    (P.shift δ).law (c.shift δ) (r + δ) = P.law c r := by
  have hw : (P.shift δ).weight (r + δ) = P.weight r := by
    simp only [Par.weight, Par.shift]
    rw [show r + δ - (P.crit + δ) = r - P.crit by ring]
  have hB : (P.shift δ).penalty (r + δ) = P.penalty r := by
    simp only [Par.penalty, Par.shift]
    rw [show r + δ - (P.crit + δ) = r - P.crit by ring]
  have hn : ∀ a ∈ (c.shift δ).menu, (P.shift δ).net (c.shift δ) (r + δ) a =
      P.net c r a + (1 - P.weight r) * P.betaP * δ := fun a _ => by
    rw [Par.net_eq, Par.net_eq, hw, hB]
    show P.weight r * P.betaA * c.assist a - P.penalty r * max 0 (r + δ - (c.after a + δ)) +
      (1 - P.weight r) * P.betaP * (c.after a + δ) = _
    rw [show r + δ - (c.after a + δ) = r - c.after a by ring]
    ring
  exact law_congr (P := P.shift δ) (P' := P) (c := c.shift δ) (c' := c) hP hP (Eq.refl c.menu)
    (r := r + δ) (r' := r) _ hn

/-- **(K11)** holds if the reference shifts with the levels.

* `A`: the actions
* `V`: the version
* `hV`: the references shift with the levels

The result is `AxiomK11 (familyRule V)`. -/
theorem family_K11 {V : Version A} (hV : ∀ P : Par, P.Ok → ∀ c : ChoicePoint A, c.Ok →
    ∀ δ r, V P c r → V (P.shift δ) (c.shift δ) (r + δ)) : AxiomK11 (familyRule V) := by
  rintro P hP c hc δ r p ⟨hr, rfl⟩
  exact ⟨hV P hP c hc δ r hr, (law_shift hP.beta_pos c δ r).symm⟩

/-- **The law under other names**: each action keeps its probability under its new name.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point, its menu without repetitions
* `hn`: the menu has no repetitions
* `σ`: the new names
* `l`: the menu in the new names, in any order
* `hl`: `l` is the renamed menu, up to its order
* `r`: the reference

The result is the equality of the two laws. -/
theorem law_rename {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} (hn : c.menu.Nodup)
    (σ : A ≃ A) {l : List A} (hl : l.Perm (c.menu.map σ)) (r : ℝ) :
    P.law (c.rename σ l) r = fun a => P.law c r (σ.symm a) := by
  have hln : l.Nodup := hl.nodup_iff.2 (hn.map σ.injective)
  have hmem : ∀ a, a ∈ l ↔ σ.symm a ∈ c.menu := fun a => by
    rw [hl.mem_iff, List.mem_map]
    exact ⟨fun ⟨b, hb, h⟩ => by rwa [← h, σ.symm_apply_apply], fun h =>
      ⟨_, h, σ.apply_symm_apply a⟩⟩
  have hnet : ∀ a, P.net (c.rename σ l) r a = P.net c r (σ.symm a) := fun _ => rfl
  funext a
  by_cases ha : a ∈ l
  · have h1 := law_apply (c := c.rename σ l) hP hln r ha
    have h2 := law_apply hP hn r ((hmem a).1 ha)
    have h3 : (l.map fun b => Real.exp (P.net (c.rename σ l) r b)).sum =
        (c.menu.map fun b => Real.exp (P.net c r b)).sum := by
      rw [(hl.map _).sum_eq, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
      show Real.exp (P.net (c.rename σ l) r (σ b)) = _
      rw [hnet, σ.symm_apply_apply]
    rw [h1, h2, hnet]
    exact congrArg (fun z => Real.exp (P.net c r (σ.symm a)) / z) h3
  · rw [law_out P (c.rename σ l) r ha, law_out P c r fun h => ha ((hmem a).2 h)]

/-- **(K12)** holds if the reference does not read the names or the order of the actions.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `hV`: a reference stays allowed when the actions are renamed

The result is `AxiomK12 (familyRule V P)`. -/
theorem family_K12 {V : Version A} {P : Par} (hP : P.Ok) (hV : ∀ c : ChoicePoint A, c.Ok →
    ∀ (σ : A ≃ A) (l : List A), l.Perm (c.menu.map σ) → ∀ r, V P c r → V P (c.rename σ l) r) :
    AxiomK12 (familyRule V P) := by
  rintro c hc σ l hl r p ⟨hr, rfl⟩
  exact ⟨hV c hc σ l hl r hr, (law_rename hP.beta_pos hc.nodup σ hl r).symm⟩

/-- **(K13), Luce's axiom across menus**, holds if the reference does not depend on the menu.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `hV`: references at two choice points that differ in the menu only are equal

The result is `AxiomK13 (familyRule V P)`. -/
theorem family_K13 {V : Version A} {P : Par} (hP : P.Ok) (hV : ∀ c : ChoicePoint A, c.Ok →
    ∀ l, ({ c with menu := l } : ChoicePoint A).Ok → ∀ r r', V P c r →
      V P { c with menu := l } r' → r = r') : AxiomK13 (familyRule V P) := by
  rintro c hc l hc' r p r' p' ⟨hr, rfl⟩ ⟨hr', rfl⟩ a b ha hb ha' hb'
  obtain rfl := hV c hc l hc' r r' hr hr'
  have h1 := law_ratio hP.beta_pos hc.nodup r ha hb
  have h2 : P.law { c with menu := l } r a * Real.exp (P.net c r b) =
      P.law { c with menu := l } r b * Real.exp (P.net c r a) :=
    law_ratio (c := { c with menu := l }) hP.beta_pos hc'.nodup r ha' hb'
  refine mul_right_cancel₀ (Real.exp_ne_zero (P.net c r b)) ?_
  linear_combination P.law { c with menu := l } r b * h1 - P.law c r b * h2

/-- **(K6)** holds if the reference is a continuous function of the data `(ℓ, q)`.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `hV`: at every choice point some continuous function of `(ℓ, q)` gives allowed references

The result is `AxiomK6 (familyRule V P)`. -/
theorem family_K6 {V : Version A} {P : Par} (hP : P.Ok) (hV : ∀ c : ChoicePoint A, c.Ok →
    ∃ ρ : (A → ℝ) × (A → ℝ) → ℝ, Continuous ρ ∧
      ∀ x, V P { c with after := x.1, assist := x.2 } (ρ x)) : AxiomK6 (familyRule V P) := by
  intro c hc
  obtain ⟨ρ, hρ, h⟩ := hV c hc
  refine ⟨fun x => P.law { c with after := x.1, assist := x.2 } (ρ x), ?_, fun x =>
    ⟨ρ x, h x, rfl⟩⟩
  have hx : Continuous fun x : (A → ℝ) × (A → ℝ) => (x, ρ x) := continuous_id.prodMk hρ
  have h' := (continuous_law hP c hc.ne_nil hc.nodup).comp hx
  exact h'

/-! ### The two readings of the level -/

/-- Under (K4) the two readings of (K7) agree.

* `A`: the actions
* `T`: the rule, with (K4)
* `h4`: the axiom (K4)
* `P`: the numbers of the rule

The result is the equivalence. -/
theorem K7_actual_iff {T : RuleAt A} (h4 : AxiomK4 T) (P : Par) :
    AxiomK7 P .actual T ↔ AxiomK7 P .used T := by
  have h : ∀ c : ChoicePoint A, c.Ok → ∀ r p, T c r p →
      LevelKind.actual.read c r p = LevelKind.used.read c r p := h4
  constructor
  · intro h7 c hc r p hT h1 h2
    exact h7 c hc r p hT (by rwa [h c hc r p hT]) (by rwa [h c hc r p hT])
  · intro h7 c hc r p hT h1 h2
    exact h7 c hc r p hT (by rwa [← h c hc r p hT]) (by rwa [← h c hc r p hT])

/-- Under (K4) the two readings of (K9) agree.

* `A`: the actions
* `T`: the rule, with (K4)
* `h4`: the axiom (K4)
* `crit`: the critical level

The result is the equivalence. -/
theorem K9_actual_iff {T : RuleAt A} (h4 : AxiomK4 T) (crit : ℝ) :
    AxiomK9 crit .actual T ↔ AxiomK9 crit .used T := by
  have h : ∀ c : ChoicePoint A, c.Ok → ∀ r p, T c r p →
      LevelKind.actual.read c r p = LevelKind.used.read c r p := h4
  constructor
  · intro h9 c hc r p hT h1
    exact h9 c hc r p hT (by rwa [h c hc r p hT])
  · intro h9 c hc r p hT h1
    exact h9 c hc r p hT (by rwa [← h c hc r p hT])

/-- Under (K4) the two readings of (K10) agree.

* `A`: the actions
* `T`: the rule, with (K4)
* `h4`: the axiom (K4)
* `crit`: the critical level

The result is the equivalence. -/
theorem K10_actual_iff {T : RuleAt A} (h4 : AxiomK4 T) (crit : ℝ) :
    AxiomK10 crit .actual T ↔ AxiomK10 crit .used T := by
  have h : ∀ c : ChoicePoint A, c.Ok → ∀ r p, T c r p →
      LevelKind.actual.read c r p = LevelKind.used.read c r p := h4
  constructor
  · intro h10 M
    obtain ⟨ε, hε⟩ := h10 M
    refine ⟨ε, fun c hc r p hT h1 a ha b hb hq h2 => ?_⟩
    rw [← h c hc r p hT] at h1 h2
    exact hε c hc r p hT h1 a ha b hb hq h2
  · intro h10 M
    obtain ⟨ε, hε⟩ := h10 M
    refine ⟨ε, fun c hc r p hT h1 a ha b hb hq h2 => ?_⟩
    rw [h c hc r p hT] at h1 h2
    exact hε c hc r p hT h1 a ha b hb hq h2

end SafeAgents.Constrained
