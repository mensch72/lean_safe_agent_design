import SafeAgents.Rules.ConstrainedForm
import SafeAgents.Rules.ConstrainedVerdictsYes

/-!
# Fourteen axioms on rules constrained by long-term power do not force the exponential form

The version `stateLevel` of the family, whose reference is a component of the state, meets twelve of
the axioms (K1) to (K14), three of them in the reading `used` (`stateLevel_meets`). `LevelAxioms`
lists them. Do they force that the rule at a given reference is of the exponential form `kinkRule`
of `SafeAgents/Rules/ConstrainedForm.lean`? The answer is no.

* **`bentRule`**: the family with the shortfall `d` replaced by `d + d²`. It is `stateLevel` read at
  bent levels: a level `ℓ` below the reference `r` counts as `ℓ − (r − ℓ)²`, in the penalty and in
  the pull towards long-term power.
* **`bentRule_levelAxioms`**: it meets the twelve axioms, for all numbers of the rule with the signs
  of `Par.Ok`.
* **`bentRule_no_form`**: with two different actions it has the exponential form at no reference,
  with no target and no factors.
* **`not_axiomsForceForm`**: so the closed claim `AxiomsForceForm` is false.

For comparison, every version of the family has the form at every reference (`family_hasForm`).

* **`bentData_axioms`**: of the axioms (K15) to (K17) of `SafeAgents/Rules/ConstrainedForm.lean`, at
  a given reference, the changed rule breaks only (K16), that below the target only differences of
  levels count. `bentData` is the changed rule at a given reference (`bentRule_iff`).
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-- **The axioms that `stateLevel` meets**, for a family of rules in the numbers `P`: (K1), (K2),
(K3), (K5), (K6), (K7) `used`, (K8), (K9) `used`, (K10) `used`, (K11), (K12) and (K13).

* `A`: the actions
* `T`: a rule at a state for each choice of the numbers

The result is a proposition. -/
def LevelAxioms (T : Par → RuleAt A) : Prop :=
  AxiomK11 T ∧ ∀ P : Par, P.Ok → AxiomK1 (T P) ∧ AxiomK2 (T P) ∧ AxiomK3 (T P) ∧ AxiomK5 (T P) ∧
    AxiomK6 (T P) ∧ AxiomK7 P .used (T P) ∧ AxiomK8 (T P) ∧ AxiomK9 P.crit .used (T P) ∧
    AxiomK10 P.crit .used (T P) ∧ AxiomK12 (T P) ∧ AxiomK13 (T P)

/-- **The rule has the exponential form at a reference.**

* `A`: the actions
* `T`: the rule at a state
* `r`: the reference

The result is a proposition: for some target and factors, which may depend on `r`, every law that
`T` allows with the reference `r` is that of `kinkRule`. -/
def HasFormAt (T : RuleAt A) (r : ℝ) : Prop :=
  ∃ t α b c : ℝ, ∀ (d : ChoicePoint A) (p : A → ℝ), d.Ok → T d r p →
    ∀ a ∈ d.menu, p a = actProb (kinkRule t α b c) d.menu d.data a

/-- **Claim**: with three different actions the axioms that `stateLevel` meets force the exponential
form at every reference. It has no parameters; the result is a closed proposition, which is false.
-/
def AxiomsForceForm : Prop :=
  ∀ (A : Type) (T : Par → RuleAt A), (∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) → LevelAxioms T →
    ∀ P : Par, P.Ok → ∀ r, HasFormAt (T P) r

/-- **The family with the reference `stateLevel` meets the listed axioms.**

* `A`: the actions

The result is `LevelAxioms`. -/
theorem stateLevel_levelAxioms : LevelAxioms (familyRule (stateLevel : Version A)) := by
  refine ⟨?_, fun P hP => ?_⟩
  · intro P hP
    exact (stateLevel_meets (A := A) hP).2.2.2.2.2.2.2.2.2.1 P hP
  · obtain ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, -, h12, h13⟩ := stateLevel_meets (A := A) hP
    exact ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, h12, h13⟩

/-- **Every version of the family has the exponential form at every reference.**

* `A`: the actions
* `V`: the version of the reference
* `P`: the numbers of the rule
* `hP`: `0 < β`
* `r`: the reference

The result is `HasFormAt`, with the target `r`. -/
theorem family_hasForm (V : Version A) {P : Par} (hP : 0 < P.beta) (r : ℝ) :
    HasFormAt (familyRule V P) r :=
  ⟨r, _, _, _, fun d _ hd h a ha => (congrFun h.2 a).trans
    (rule_sameOn_kinkRule P hP r d.menu d.data
      ⟨hd.ne_nil, hd.nodup, fun _ _ => Set.mem_univ _⟩ a ha)⟩

/-! ### Bent levels -/

/-- **The bent level**: `ℓ − d²` with the shortfall `d = max(0, r − ℓ)`. Its own shortfall is
`d + d²`.

* `r`: the reference
* `ℓ`: the level

The result is a level, equal to `ℓ` where `r ≤ ℓ`. -/
noncomputable def bentLevel (r ℓ : ℝ) : ℝ := ℓ - max 0 (r - ℓ) ^ 2

/-- **The choice point with bent levels**, at the reference that is its component `level`.

* `A`: the actions
* `c`: the choice point

The result is a choice point with the same menu, assistance values, present function and `level`. -/
noncomputable def ChoicePoint.bent (c : ChoicePoint A) : ChoicePoint A :=
  { c with after := fun a => bentLevel c.level (c.after a) }

/-- **The rule with the shortfall `d + d²`**: the family with the reference `stateLevel`, read at
the bent levels.

* `A`: the actions
* `P`: the numbers of the rule

The result is a rule at a state. -/
noncomputable def bentRule (P : Par) : RuleAt A := fun c r p => familyRule stateLevel P c.bent r p

/-- The shortfall of a bent level is `d + d²`.

* `r`, `ℓ`: the reference and the level

The result is that equation, with `d = max 0 (r − ℓ)`. -/
theorem shortfall_bent (r ℓ : ℝ) :
    max 0 (r - bentLevel r ℓ) = max 0 (r - ℓ) + max 0 (r - ℓ) ^ 2 := by
  rcases le_total r ℓ with h | h
  · rw [bentLevel, max_eq_left (sub_nonpos.2 h)]
    simpa using h
  · rw [bentLevel, max_eq_right (sub_nonneg.2 h), max_eq_right (by nlinarith [sq_nonneg (r - ℓ)])]
    ring

/-- A level that is not below the reference is not changed.

* `r`, `ℓ`: the reference and the level
* `h`: `r ≤ ℓ`

The result is `bentLevel r ℓ = ℓ`. -/
theorem bentLevel_of_le {r ℓ : ℝ} (h : r ≤ ℓ) : bentLevel r ℓ = ℓ := by
  rw [bentLevel, max_eq_left (sub_nonpos.2 h)]
  ring

/-- Bending keeps the order of levels.

* `r`: the reference
* `x`, `y`: two levels
* `h`: `x ≤ y`

The result is `bentLevel r x ≤ bentLevel r y`. -/
theorem bentLevel_mono (r : ℝ) {x y : ℝ} (h : x ≤ y) : bentLevel r x ≤ bentLevel r y :=
  sub_le_sub h (pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 (sub_le_sub_left h r)) 2)

/-- Bending commutes with a common shift.

* `A`: the actions
* `c`: the choice point
* `δ`: the shift

The result is the equation between the two choice points. -/
theorem bent_shift (c : ChoicePoint A) (δ : ℝ) : (c.shift δ).bent = c.bent.shift δ := by
  have h : (fun a => bentLevel (c.level + δ) (c.after a + δ)) =
      fun a => bentLevel c.level (c.after a) + δ := funext fun a => by
    rw [bentLevel, bentLevel, add_sub_add_right_eq_sub]
    ring
  show ({ c.shift δ with after := fun a => bentLevel (c.level + δ) (c.after a + δ) } :
    ChoicePoint A) = _
  rw [h]
  rfl

/-- Bending commutes with a change of names.

* `A`: the actions
* `c`: the choice point
* `σ`: the new names
* `l`: the menu under the new names

The result is the equation between the two choice points. -/
theorem bent_rename (c : ChoicePoint A) (σ : A ≃ A) (l : List A) :
    (c.rename σ l).bent = c.bent.rename σ l := rfl

/-- Bending keeps the laws of a choice point.

* `A`: the actions
* `c`: the choice point
* `h`: it meets `ChoicePoint.Ok`

The result is `c.bent.Ok`. -/
theorem bent_ok {c : ChoicePoint A} (h : c.Ok) : c.bent.Ok := ⟨h.ne_nil, h.nodup, h.cont⟩

/-! ### The rule meets the axioms -/

/-- **The rule with the shortfall `d + d²` meets all axioms that `stateLevel` meets.**

* `A`: the actions

The result is `LevelAxioms`. -/
theorem bentRule_levelAxioms : LevelAxioms (bentRule : Par → RuleAt A) := by
  refine ⟨fun P hP c hc δ r p h => ?_, fun P hP => ?_⟩
  · have h1 := stateLevel_levelAxioms.1 P hP c.bent (bent_ok hc) δ r p h
    rw [← bent_shift] at h1
    exact h1
  obtain ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, h12, h13⟩ :=
    (stateLevel_levelAxioms (A := A)).2 P hP
  refine ⟨fun c hc => h1 _ (bent_ok hc), fun c hc => h2 _ (bent_ok hc),
    fun c hc => h3 _ (bent_ok hc), fun c hc Λ hΛ => h5 _ (bent_ok hc) Λ (bent_ok hΛ), ?_, ?_, ?_,
    fun c hc => h9 _ (bent_ok hc), ?_, ?_, fun c hc l hl => h13 _ (bent_ok hc) l (bent_ok hl)⟩
  · intro c hc
    obtain ⟨F, hF, h⟩ := h6 c hc
    refine ⟨fun x => F (fun a => bentLevel c.level (x.1 a), x.2), hF.comp ?_, fun x => h _⟩
    unfold bentLevel
    fun_prop
  · intro c hc r p h hr hℓ
    refine h7 _ (bent_ok hc) r p h hr fun a ha => ?_
    have e : r = c.level := h.1
    have ha' : r ≤ c.after a := hℓ a ha
    show r ≤ bentLevel c.level (c.after a)
    rw [← e, bentLevel_of_le ha']
    exact ha'
  · exact fun c hc r p h a ha b hb hℓ hq =>
      h8 _ (bent_ok hc) r p h a ha b hb (bentLevel_mono _ hℓ) hq
  · intro M
    obtain ⟨ε, hε⟩ := h10 M
    refine ⟨max ε 0, fun c hc r p h hr a ha b hb hq hs => ?_⟩
    refine hε _ (bent_ok hc) r p h hr a ha b hb hq ?_
    have e : r = c.level := h.1
    have h0 : 0 ≤ c.assist a - c.assist b := sub_nonneg.2 hq
    have hs' : max ε 0 * (c.assist a - c.assist b) <
      max 0 (r - c.after a) - max 0 (r - c.after b) := hs
    have h2 : ε * (c.assist a - c.assist b) ≤ max ε 0 * (c.assist a - c.assist b) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    have h3 : 0 ≤ max ε 0 * (c.assist a - c.assist b) := mul_nonneg (le_max_right _ _) h0
    have h4 : max 0 (r - c.after b) ^ 2 ≤ max 0 (r - c.after a) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) (by linarith) 2
    show ε * (c.assist a - c.assist b) < max 0 (r - bentLevel c.level (c.after a)) -
      max 0 (r - bentLevel c.level (c.after b))
    rw [← e, shortfall_bent, shortfall_bent]
    linarith
  · intro c hc σ l hl r p h
    have h' := h12 c.bent (bent_ok hc) σ l hl r p h
    rw [← bent_rename] at h'
    exact h'

/-! ### The rule does not have the form -/

/-- **The rule with the shortfall `d + d²` has the exponential form at no reference.**

* `A`: the actions
* `hA`: there are two different actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `r`: the reference

The result is that `HasFormAt` fails. -/
theorem bentRule_no_form (hA : ∃ a b : A, a ≠ b) {P : Par} (hP : P.Ok) (r : ℝ) :
    ¬ HasFormAt (bentRule P : RuleAt A) r := by
  rintro ⟨t, α, b, c, h⟩
  obtain ⟨a, a', hab⟩ := hA
  -- the step between two levels below the target and the reference
  have key : ∀ m, m ≤ t → m ≤ r →
      b = (P.penalty r + (1 - P.weight r) * P.betaP) * (2 * (r - m) + 2) := by
    intro m hmt hmr
    obtain ⟨ℓ, hℓa, hℓb⟩ : ∃ ℓ : A → ℝ, ℓ a = m ∧ ℓ a' = m - 1 := by
      classical
      exact ⟨fun w => if w = a then m else m - 1, ite_eq_left rfl, ite_eq_right hab.symm⟩
    let d : ChoicePoint A := ⟨[a, a'], ℓ, fun _ => 0, fun _ => 0, r⟩
    have hn : [a, a'].Nodup := by simp [hab]
    have hd : d.Ok := ⟨List.cons_ne_nil _ _, hn, continuousOn_const⟩
    have ha : a ∈ d.menu := List.mem_cons_self
    have ha' : a' ∈ d.menu := List.mem_cons_of_mem _ (List.mem_singleton_self _)
    have hT : (bentRule P : RuleAt A) d r (P.law d.bent r) := ⟨rfl, rfl⟩
    have h1 := h d _ hd hT a ha
    have h2 := h d _ hd hT a' ha'
    have h3 := law_ratio hP.beta_pos (c := d.bent) hn r ha ha'
    have hpos : 0 < P.law d.bent r a' := law_pos hP.beta_pos (c := d.bent) hn r ha'
    have h4 := (actProb_luceRule_pair (kinkWeight t α b c) hab d.data)
    have hS : 0 < kinkWeight t α b c (d.data a) + kinkWeight t α b c (d.data a') :=
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    rw [h1, h2] at h3
    rw [show actProb (kinkRule t α b c) d.menu d.data a = _ from h4.1,
      show actProb (kinkRule t α b c) d.menu d.data a' = _ from h4.2, div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_left_inj₀ hS.ne', kinkWeight, kinkWeight, ← Real.exp_add,
      ← Real.exp_add] at h3
    have h5 := Real.exp_injective h3
    have e1 : (d.data a) = (m, 0) := Prod.ext hℓa rfl
    have e2 : (d.data a') = (m - 1, 0) := Prod.ext hℓb rfl
    have e3 : ∀ w, P.net d.bent r w = - P.penalty r * (max 0 (r - ℓ w) + max 0 (r - ℓ w) ^ 2) +
        (1 - P.weight r) * P.betaP * (ℓ w - max 0 (r - ℓ w) ^ 2) := fun w => by
      rw [Par.net_eq]
      show P.weight r * P.betaA * 0 - P.penalty r * max 0 (r - bentLevel r (ℓ w)) +
        (1 - P.weight r) * P.betaP * bentLevel r (ℓ w) = _
      rw [shortfall_bent, bentLevel]
      ring
    rw [e1, e2, e3, e3, hℓa, hℓb] at h5
    simp only at h5
    rw [max_eq_right (sub_nonneg.2 hmt), max_eq_left (sub_nonpos.2 hmt),
      max_eq_right (sub_nonneg.2 hmr), max_eq_right (by linarith : 0 ≤ t - (m - 1)),
      max_eq_left (by linarith : m - 1 - t ≤ 0), max_eq_right (by linarith : 0 ≤ r - (m - 1))] at h5
    linear_combination h5
  have h1 := key (min t r) (min_le_left _ _) (min_le_right _ _)
  have h2 := key (min t r - 1) (by linarith [min_le_left t r]) (by linarith [min_le_right t r])
  have hB : 0 < P.penalty r + (1 - P.weight r) * P.betaP := add_pos_of_pos_of_nonneg
    (penalty_pos hP r) (mul_nonneg (sub_nonneg.2 (weight_mem P r).2) hP.betaP_pos.le)
  nlinarith

/-- **The fourteen axioms do not force the exponential form.** The result is that `AxiomsForceForm`
does not hold. -/
theorem not_axiomsForceForm : ¬ AxiomsForceForm := fun h => by
  have hP : (⟨1, 1, 1, 1, 0, 1, 1, 1⟩ : Par).Ok := by constructor <;> norm_num
  exact bentRule_no_form (A := Fin 3) ⟨0, 1, by decide⟩ hP 0
    (h (Fin 3) bentRule ⟨0, 1, 2, by decide, by decide, by decide⟩ bentRule_levelAxioms _ hP 0)

/-! ### Which axiom on the shortfall the bent levels break -/

/-- **The rule with bent levels at a given reference**, as a rule that reads the pairs of level and
assistance value.

* `A`: the actions (implicit)
* `P`: the numbers of the rule
* `r`: the reference

The result is a rule on pairs. -/
noncomputable def bentData (P : Par) (r : ℝ) : DataRule (ℝ × ℝ) A := fun l x =>
  P.rule r l fun a => (bentLevel r (x a).1, (x a).2)

/-- The probabilities of this rule are those of the family at bent levels.

* `A`: the actions (implicit)
* `P`: the numbers of the rule
* `r`: the reference
* `l`, `x`, `a`: a menu, the pairs of level and assistance value, and an action

The result is that equality. -/
theorem actProb_bentData (P : Par) (r : ℝ) (l : List A) (x : A → ℝ × ℝ) (a : A) :
    actProb (bentData P r) l x a =
      actProb (P.rule r) l (fun b => (bentLevel r (x b).1, (x b).2)) a := by
  unfold actProb bentData
  rfl

/-- `bentRule` is this rule, at the reference that is a component of the state.

* `A`: the actions (implicit)
* `P`: the numbers of the rule
* `c`, `r`, `p`: a choice point, a reference and a law

The result is that equivalence. -/
theorem bentRule_iff (P : Par) (c : ChoicePoint A) (r : ℝ) (p : A → ℝ) :
    bentRule P c r p ↔ r = c.level ∧ p = actProb (bentData P r) c.menu c.data := by
  have e : ∀ r, r = c.level → P.law c.bent r = actProb (bentData P r) c.menu c.data := by
    intro r hr
    funext a
    rw [actProb_bentData, hr]
    rfl
  exact ⟨fun h => ⟨h.1, h.2.trans (e r h.1)⟩, fun h => ⟨h.1, h.2.trans (e r h.1).symm⟩⟩

/-- **Which of the axioms (K15) to (K17) the rule with bent levels meets** at a given reference:
(K15), a common summand of all assistance values changes nothing, and (K17), above the target only
differences of levels count; with two different actions not (K16), the same below the target.

* `A`: the actions (implicit)
* `P`, `hP`: the numbers of the rule (implicit), with the signs of `Par.Ok`
* `r`: the reference, which is the target

The result is these three facts. -/
theorem bentData_axioms {P : Par} (hP : P.Ok) (r : ℝ) :
    AxiomK15 (bentData P r : DataRule (ℝ × ℝ) A) ∧ AxiomK17 r (bentData P r : DataRule (ℝ × ℝ) A) ∧
      ((∃ a b : A, a ≠ b) → ¬ AxiomK16 r (bentData P r : DataRule (ℝ × ℝ) A)) := by
  have hs := rule_sameOn_kinkRule (A := A) P hP.beta_pos r
  have hu : ∀ {D : Set (ℝ × ℝ)} {l : List A} {x : A → ℝ × ℝ}, IsMenu D l x →
      ∀ y : A → ℝ × ℝ, IsMenu Set.univ l y := fun hm y =>
    ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩
  have hbent : ∀ ℓ, r ≤ ℓ → bentLevel r ℓ = ℓ := fun ℓ h => by
    rw [bentLevel, max_eq_left (sub_nonpos.2 h)]
    ring
  have hB : 0 < P.penalty r + (1 - P.weight r) * P.betaP := add_pos_of_pos_of_nonneg
    (penalty_pos hP r) (mul_nonneg (sub_nonneg.2 (weight_mem P r).2) hP.betaP_pos.le)
  obtain ⟨-, -, -, h15, -, h17⟩ := kinkRule_axioms (A := A) r
    (mul_nonneg (weight_mem P r).1 hP.betaA_pos.le) hB.le
    (mul_nonneg (sub_nonneg.2 (weight_mem P r).2) hP.betaP_pos.le)
  -- where no level lies below the reference nothing is bent
  have hab : ∀ {l : List A} {x : A → ℝ × ℝ}, IsMenu {y : ℝ × ℝ | r ≤ y.1} l x → ∀ a ∈ l,
      actProb (bentData P r) l x a = actProb (kinkRule r (P.weight r * P.betaA)
        (P.penalty r + (1 - P.weight r) * P.betaP) ((1 - P.weight r) * P.betaP)) l x a :=
    fun {l x} hm a ha => by
      rw [actProb_bentData, hs l _ (hu hm _) a ha]
      exact congrArg (fun q => FinDist.toFinsupp q a) (luceRule_reads _ fun b hb => by
        rw [hbent _ (hm.mem b hb)])
  refine ⟨fun k l x hm _ a ha => ?_, fun k l x hm hm' a ha => ?_, ?_⟩
  · rw [actProb_bentData, actProb_bentData]
    exact hs.symm.invariantUnder (h15 k) l (fun b => (bentLevel r (x b).1, (x b).2)) (hu hm _)
      (hu hm _) a ha
  · rw [hab hm a ha, hab hm' a ha]
    exact h17 k l x hm hm' a ha
  · rintro ⟨a, b, hne⟩ h
    obtain ⟨x, hxa, hxb⟩ : ∃ x : A → ℝ × ℝ, x a = (r, 0) ∧ x b = (r - 1, 0) := by
      classical
      exact ⟨fun w => if w = a then (r, 0) else (r - 1, 0), ite_eq_left rfl, ite_eq_right hne.symm⟩
    have hm : IsMenu {y : ℝ × ℝ | y.1 ≤ r} [a, b] x := isMenu_pair hne
      (by rw [hxa]; exact le_refl r) (by rw [hxb]; exact sub_le_self r one_pos.le)
    have hm' : IsMenu {y : ℝ × ℝ | y.1 ≤ r} [a, b] fun w => ((x w).1 + -1, (x w).2) :=
      isMenu_pair hne (by rw [hxa]; show r + -1 ≤ r; linarith)
        (by rw [hxb]; show r - 1 + -1 ≤ r; linarith)
    have e' := h (-1) [a, b] x hm hm' a (by simp)
    rw [actProb_bentData, actProb_bentData, hs [a, b] _ (hu hm _) a (by simp),
      hs [a, b] _ (hu hm _) a (by simp), kinkRule, (actProb_luceRule_pair _ hne _).1,
      (actProb_luceRule_pair _ hne _).1] at e'
    -- the weights are 1, `u`, `u` and `u³`, with `u = exp(−2b)`
    set b₀ := P.penalty r + (1 - P.weight r) * P.betaP with hb₀
    have w : ∀ ℓ : ℝ, ℓ ≤ r → kinkWeight r (P.weight r * P.betaA) b₀
        ((1 - P.weight r) * P.betaP) (bentLevel r ℓ, 0) =
          Real.exp (-b₀ * ((r - ℓ) + (r - ℓ) ^ 2)) := fun ℓ hℓ => by
      have h1 : 0 ≤ (r - ℓ) + (r - ℓ) ^ 2 := add_nonneg (sub_nonneg.2 hℓ) (sq_nonneg _)
      have h2 : bentLevel r ℓ = r - ((r - ℓ) + (r - ℓ) ^ 2) := by
        rw [bentLevel, max_eq_right (sub_nonneg.2 hℓ)]
        ring
      rw [kinkWeight, h2]
      show Real.exp (_ * 0 - b₀ * max 0 (r - (r - _)) + _ * max 0 (r - _ - r)) = _
      rw [sub_sub_cancel, max_eq_right h1, max_eq_left (by linarith)]
      congr 1
      ring
    simp only [hxa, hxb] at e'
    rw [w r le_rfl, w (r - 1) (by linarith), w (r + -1) (by linarith),
      w (r - 1 + -1) (by linarith)] at e'
    have x0 : Real.exp (-b₀ * ((r - r) + (r - r) ^ 2)) = 1 := by simp
    have x1 : Real.exp (-b₀ * ((r - (r - 1)) + (r - (r - 1)) ^ 2)) = Real.exp (-2 * b₀) := by
      congr 1
      ring
    have x2 : Real.exp (-b₀ * ((r - (r + -1)) + (r - (r + -1)) ^ 2)) = Real.exp (-2 * b₀) := by
      congr 1
      ring
    have x3 : Real.exp (-b₀ * ((r - (r - 1 + -1)) + (r - (r - 1 + -1)) ^ 2)) =
        Real.exp (-2 * b₀) ^ 3 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [x0, x1, x2, x3] at e'
    have u0 : 0 < Real.exp (-2 * b₀) := Real.exp_pos _
    have u1 : Real.exp (-2 * b₀) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    rw [div_eq_div_iff (by positivity) (by positivity)] at e'
    nlinarith [mul_pos u0 u0, mul_pos (mul_pos u0 u0) (sub_pos.2 u1)]

end SafeAgents.Constrained
