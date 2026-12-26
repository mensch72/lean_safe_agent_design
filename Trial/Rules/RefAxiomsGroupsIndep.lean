import Trial.Rules.RefAxiomsWild
import Trial.Rules.RefAxiomsGroups

/-!
# The axioms of the soft mean are independent of each other (trial)

The characterisation `refGroups_iff` (`Trial/Rules/RefAxiomsGroups.lean`) uses six axioms. For each
of them there is a reference that meets the other five and not this one, for every type with two
different actions (**`refGroups_independent`**):

| fails | the reference |
|---|---|
| (R1), one number | none at all |
| (R4), levels only | the plain mean where `Λ` is constant, else the soft mean, `switchRef` |
| (R2), names | the mean in which one action counts double, `genMean` |
| (R3), a common shift | `r` with `sinh r` the mean of the numbers `sinh (ℓ a)`, `genMean` |
| (R5′), strictly monotone | the level after the best action |
| (R7), a group keeps its size | the soft maximum |

`refAbove_independent`: the plain mean meets all six and not (R21), so that (R21) cannot be dropped
in `softMean_iff`; and `refMoreStrict_independent`: the level after the best action meets all six
axioms of `refTwoSteps_iff` and not (R8′), so that (R8′) cannot be dropped in `softMax_iff`.

**Status**: proved with the standard axioms only; no `sorry`. New definitions: `genMean`,
`switchRef`, examples.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### Means with weights and with another scale -/

/-- **A mean with weights and with another scale**: `g r` is the mean of the numbers `g (ℓ a)` with
the weights `w a`: an example.

* `A`: the actions
* `w`: the weights
* `g`: the scale

The result is the reference. -/
def genMean (w : A → ℝ) (g : ℝ → ℝ) : Ref A := fun c r =>
  (c.menu.map fun a => w a * g (c.after a)).sum = (c.menu.map w).sum * g r

/-- **Such a mean meets (R1), (R4), (R5′) and (R7)**, for positive weights and a strictly increasing
scale that reaches every number.

* `A`: the actions
* `w`: the weights (implicit)
* `hw`: they are positive
* `g`: the scale (implicit)
* `hg`: it is strictly increasing
* `hs`: it reaches every number

The result is the conjunction. -/
theorem genMean_axioms {w : A → ℝ} (hw : ∀ a, 0 < w a) {g : ℝ → ℝ} (hg : StrictMono g)
    (hs : Function.Surjective g) :
    RefOne (genMean w g) ∧ RefLevels (genMean w g) ∧ RefStrict (genMean w g) ∧
      RefGroups (genMean w g) := by
  have hW : ∀ l : List A, l ≠ [] → 0 < (l.map w).sum := fun l hl =>
    List.sum_pos _ (fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact hw a) (by simpa using hl)
  refine ⟨fun c hc => ?_, ?_, ?_, ?_⟩
  · have h0 := hW _ hc.ne_nil
    obtain ⟨r, hr⟩ := hs ((c.menu.map fun a => w a * g (c.after a)).sum / (c.menu.map w).sum)
    refine ⟨r, ?_, fun r' hr' => ?_⟩
    · show _ = _ * g r
      rw [hr, mul_div_cancel₀ _ h0.ne']
    · refine hg.injective ?_
      have e : (c.menu.map fun a => w a * g (c.after a)).sum = (c.menu.map w).sum * g r' := hr'
      rw [hr, e, mul_div_cancel_left₀ _ h0.ne']
  · intro c c' _ _ hm ha r hr
    have e : (c.menu.map fun a => w a * g (c.after a)).sum = (c.menu.map w).sum * g r := hr
    show (c'.menu.map fun a => w a * g (c'.after a)).sum = (c'.menu.map w).sum * g r
    rw [hm, ← e]
    exact congrArg List.sum (List.map_congr_left fun a h => by rw [ha a h])
  · intro c hc ℓ hle ⟨a, ha, hlt⟩ r r' hr hr'
    have e : (c.menu.map fun a => w a * g (c.after a)).sum = (c.menu.map w).sum * g r := hr
    have e' : (c.menu.map fun a => w a * g (ℓ a)).sum = (c.menu.map w).sum * g r' := hr'
    have h : (c.menu.map fun a => w a * g (c.after a)).sum <
        (c.menu.map fun a => w a * g (ℓ a)).sum :=
      List.sum_lt_sum _ _
        (fun b hb => mul_le_mul_of_nonneg_left (hg.monotone (hle b hb)) (hw b).le)
        ⟨a, ha, mul_lt_mul_of_pos_left (hg hlt) (hw a)⟩
    rw [e, e'] at h
    exact hg.lt_iff_lt.1 (lt_of_mul_lt_mul_left h (hW _ hc.ne_nil).le)
  · intro c l m ℓ hl hlm h0 hm r r' hr hr'
    have e : ((l ++ m).map fun a => w a * g (c.after a)).sum = ((l ++ m).map w).sum * g r := hr
    have e' : ((l ++ m).map fun a => w a * g (ℓ a)).sum = ((l ++ m).map w).sum * g r' := hr'
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl.ne_nil
    have e0 : (l.map fun a => w a * g (c.after a)).sum = (l.map w).sum * g (ℓ a) := h0 a ha
    have e1 : ∀ b ∈ l, g (ℓ b) = g (ℓ a) := fun b hb => by
      have e2 : (l.map fun a => w a * g (c.after a)).sum = (l.map w).sum * g (ℓ b) := h0 b hb
      exact mul_left_cancel₀ (hW l hl.ne_nil).ne' (e2.symm.trans e0)
    have e3 : (l.map fun a => w a * g (ℓ a)).sum = (l.map w).sum * g (ℓ a) := by
      rw [← List.sum_map_mul_right]
      exact congrArg List.sum (List.map_congr_left fun b hb => by rw [e1 b hb])
    refine hg.injective (mul_left_cancel₀ (hW _ hlm.ne_nil).ne' ?_)
    show ((l ++ m).map w).sum * g r' = ((l ++ m).map w).sum * g r
    rw [← e, ← e', List.map_append, List.sum_append, e3, ← e0, List.map_append, List.sum_append]
    exact congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun b hb => by rw [hm b hb]))

/-- **The mean in which one action counts double** meets all of the six axioms but (R2).

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ

The result is a reference with that property. -/
theorem exists_not_names {a b : A} (hab : a ≠ b) :
    ∃ R : Ref A, RefOne R ∧ RefLevels R ∧ ¬ RefNames R ∧ RefShift R ∧ RefStrict R ∧
      RefGroups R := by
  classical
  obtain ⟨w, hw, hwa, hwb⟩ : ∃ w : A → ℝ, (∀ x, 0 < w x) ∧ w a = 2 ∧ w b = 1 :=
    ⟨fun t => if t = a then 2 else 1, fun x => by
      show (0 : ℝ) < if x = a then 2 else 1
      split_ifs <;> norm_num, ite_eq_left rfl, ite_eq_right hab.symm⟩
  obtain ⟨h1, h4, h5, h7⟩ := genMean_axioms hw strictMono_id Function.surjective_id
  refine ⟨genMean w id, h1, h4, fun h2 => ?_, ?_, h5, h7⟩
  · obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 3 ∧ ℓ b = 0 :=
      ⟨fun t => if t = a then 3 else 0, ite_eq_left rfl, ite_eq_right hab.symm⟩
    have e := h2 _ (plainPair_ok hab ℓ) (Equiv.swap a b) [a, b]
      (by simpa [plainPoint] using List.Perm.swap b a []) 2 (by
        show ([a, b].map fun x => w x * id (ℓ x)).sum = ([a, b].map w).sum * id 2
        simp [ha, hb, hwa, hwb]
        norm_num)
    have e' : ([a, b].map fun x => w x * id (ℓ ((Equiv.swap a b).symm x))).sum =
        ([a, b].map w).sum * id 2 := e
    simp [ha, hb, hwa, hwb] at e'
    norm_num at e'
  · intro c _ δ r hr
    have e : (c.menu.map fun a => w a * id (c.after a)).sum = (c.menu.map w).sum * id r := hr
    show (c.menu.map fun a => w a * id (c.after a + δ)).sum = (c.menu.map w).sum * id (r + δ)
    simp only [id_eq, mul_add] at e ⊢
    rw [List.sum_map_add, e, List.sum_map_mul_right]

/-- **The mean on the scale `sinh`** meets all of the six axioms but (R3).

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ

The result is a reference with that property. -/
theorem exists_not_shift {a b : A} (hab : a ≠ b) :
    ∃ R : Ref A, RefOne R ∧ RefLevels R ∧ RefNames R ∧ ¬ RefShift R ∧ RefStrict R ∧
      RefGroups R := by
  classical
  obtain ⟨h1, h4, h5, h7⟩ := genMean_axioms (w := fun _ : A => (1 : ℝ)) (fun _ => one_pos)
    Real.sinh_strictMono Real.sinh_surjective
  refine ⟨genMean (fun _ => 1) Real.sinh, h1, h4, ?_, fun h3 => ?_, h5, h7⟩
  · intro c _ σ l hl r hr
    have e : (c.menu.map fun a => 1 * Real.sinh (c.after a)).sum =
        (c.menu.map fun _ => (1 : ℝ)).sum * Real.sinh r := hr
    show (l.map fun a => 1 * Real.sinh (c.after (σ.symm a))).sum =
      (l.map fun _ => (1 : ℝ)).sum * Real.sinh r
    rw [(hl.map _).sum_eq, (hl.map _).sum_eq, List.map_map, List.map_map,
      show ((fun _ => (1 : ℝ)) ∘ σ : A → ℝ) = fun _ => 1 from rfl, ← e]
    exact congrArg List.sum (List.map_congr_left fun a _ => by simp)
  · obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 1 ∧ ℓ b = -1 :=
      ⟨fun t => if t = a then 1 else -1, ite_eq_left rfl, ite_eq_right hab.symm⟩
    have e := h3 _ (plainPair_ok hab ℓ) 1 0 (by
      show ([a, b].map fun x => 1 * Real.sinh (ℓ x)).sum =
        ([a, b].map fun _ => (1 : ℝ)).sum * Real.sinh 0
      simp [ha, hb])
    have e' : ([a, b].map fun x => 1 * Real.sinh (ℓ x + 1)).sum =
        ([a, b].map fun _ => (1 : ℝ)).sum * Real.sinh (0 + 1) := e
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ha, hb, one_mul, add_zero,
      zero_add, neg_add_cancel, Real.sinh_zero] at e'
    rw [Real.sinh_add] at e'
    have h2 : 0 < Real.sinh 1 * (Real.cosh 1 - 1) :=
      mul_pos (Real.sinh_pos_iff.2 one_pos) (sub_pos.2 (Real.one_lt_cosh.2 one_ne_zero))
    linarith

/-! ### The other examples -/

/-- **The plain mean where `Λ` is constant, else the soft mean with the sharpness 1**: an example.

* `A`: the actions

The result is the reference. -/
def switchRef : Ref A := fun c r =>
  ((∀ p p', c.present p = c.present p') → expMeanAt 0 c r) ∧
    ((¬ ∀ p p', c.present p = c.present p') → expMeanAt 1 c r)

/-- `switchRef` is one of two means, according to `Λ` alone.

* `A`: the actions
* `c`: the choice point

The result is the sharpness, the same for all choice points with this `Λ`. -/
theorem switchRef_eq (c : ChoicePoint A) : ∃ β : ℝ, ∀ c' : ChoicePoint A,
    ((∀ p p', c'.present p = c'.present p') ↔ ∀ p p', c.present p = c.present p') →
      ∀ r, switchRef c' r ↔ expMeanAt β c' r := by
  by_cases h : ∀ p p', c.present p = c.present p'
  · exact ⟨0, fun c' h' r => ⟨fun hr => hr.1 (h'.2 h), fun hr =>
      ⟨fun _ => hr, fun hn => absurd (h'.2 h) hn⟩⟩⟩
  · exact ⟨1, fun c' h' r => ⟨fun hr => hr.2 fun hn => h (h'.1 hn), fun hr =>
      ⟨fun hn => absurd (h'.1 hn) h, fun _ => hr⟩⟩⟩

/-- **`switchRef`** meets all of the six axioms but (R4).

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ

The result is the conjunction. -/
theorem switchRef_axioms {a b : A} (hab : a ≠ b) :
    RefOne (switchRef (A := A)) ∧ ¬ RefLevels (switchRef (A := A)) ∧
      RefNames (switchRef (A := A)) ∧ RefShift (switchRef (A := A)) ∧
      RefStrict (switchRef (A := A)) ∧ RefGroups (switchRef (A := A)) := by
  classical
  refine ⟨fun c hc => ?_, fun h4 => ?_, fun c hc σ l hl r hr => ?_, fun c hc δ r hr => ?_,
    fun c hc ℓ hle hlt r r' hr hr' => ?_, fun c l m ℓ hl hlm h0 hm r r' hr hr' => ?_⟩
  · obtain ⟨β, hβ⟩ := switchRef_eq c
    exact ⟨_, (hβ c Iff.rfl _).2 rfl, fun r hr => (hβ c Iff.rfl r).1 hr⟩
  · obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 0 ∧ ℓ b = 1 :=
      ⟨fun t => if t = a then 0 else 1, ite_eq_left rfl, ite_eq_right hab.symm⟩
    have hc := plainPair_ok hab ℓ
    have hc' : (⟨[a, b], ℓ, fun _ => 0, fun p => p a, 0⟩ : ChoicePoint A).Ok :=
      ⟨hc.ne_nil, hc.nodup, (continuous_apply a).continuousOn⟩
    have h1 : switchRef (plainPoint [a, b] ℓ) (expMean 0 [a, b] ℓ) :=
      ⟨fun _ => rfl, fun hn => absurd (fun _ _ => rfl) hn⟩
    have h2 := (h4 _ _ hc hc' rfl (fun _ _ => rfl) _ h1).2 fun hn => by
      have : (fun _ => (0 : ℝ)) a = (fun _ => (1 : ℝ)) a := hn (fun _ => 0) fun _ => 1
      exact zero_ne_one this
    have h2 : expMean 0 [a, b] ℓ = expMean 1 [a, b] ℓ := h2
    have h3 := mean_lt_expMean one_ne_zero (l := [a, b]) (ℓ := ℓ) (a := a) (b := b) (by simp)
      (by simp) (by rw [ha, hb]; exact zero_ne_one)
    rw [one_mul, one_mul, ← expMean_zero, h2] at h3
    exact lt_irrefl _ h3
  · obtain ⟨β, hβ⟩ := switchRef_eq c
    refine (hβ _ ?_ _).2 ((expMeanAt_axioms β).2.2.1 c hc σ l hl r ((hβ c Iff.rfl r).1 hr))
    refine ⟨fun h p p' => ?_, fun h p p' => h _ _⟩
    have e : c.present (fun a => p (σ.symm (σ a))) = c.present fun a => p' (σ.symm (σ a)) :=
      h (fun a => p (σ.symm a)) fun a => p' (σ.symm a)
    simpa using e
  · obtain ⟨β, hβ⟩ := switchRef_eq c
    refine (hβ _ ?_ _).2 ((expMeanAt_axioms β).2.2.2.1 c hc δ r ((hβ c Iff.rfl r).1 hr))
    exact ⟨fun h p p' => add_right_cancel (h p p'), fun h p p' => congrArg (· + δ) (h p p')⟩
  · obtain ⟨β, hβ⟩ := switchRef_eq c
    exact (expMeanAt_axioms β).2.2.2.2.1 c hc ℓ hle hlt r r' ((hβ c Iff.rfl r).1 hr)
      ((hβ { c with after := ℓ } Iff.rfl r').1 hr')
  · obtain ⟨β, hβ⟩ := switchRef_eq c
    exact (expMeanAt_axioms β).2.2.2.2.2 c l m ℓ hl hlm
      (fun a ha => (hβ { c with menu := l } Iff.rfl _).1 (h0 a ha)) hm r r'
      ((hβ { c with menu := l ++ m } Iff.rfl r).1 hr)
      ((hβ { c with menu := l ++ m, after := ℓ } Iff.rfl r').1 hr')

/-- **The level after the best action** meets (R7) and not (R5′).

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ

The result is the conjunction. -/
theorem bestRef_groups {a b : A} (hab : a ≠ b) :
    ¬ RefStrict (bestRef (A := A)) ∧ RefGroups (bestRef (A := A)) := by
  classical
  constructor
  · intro h5
    obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 0 ∧ ℓ b = 1 :=
      ⟨fun t => if t = a then 0 else 1, ite_eq_left rfl, ite_eq_right hab.symm⟩
    refine lt_irrefl (1 : ℝ) (h5 _ (plainPair_ok hab ℓ) (fun _ => 1) (fun x hx => ?_)
      ⟨a, by simp [plainPoint], ha.trans_lt one_pos⟩ 1 1
      ⟨⟨b, by simp [plainPoint], hb⟩, fun x hx => ?_⟩
      ⟨⟨a, by simp [plainPoint], rfl⟩, fun _ _ => le_rfl⟩)
    all_goals
      rcases List.mem_pair.1 hx with rfl | rfl
      · exact ha.le.trans zero_le_one
      · exact hb.le
  · rintro c l m ℓ hl hlm h0 hm r r' ⟨⟨b, hb, h3⟩, h4⟩ ⟨⟨d, hd, h5⟩, h6⟩
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil l hl.ne_nil
    refine le_antisymm ?_ ?_
    · rw [← h5]
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨⟨e, he, h1⟩, -⟩ := h0 d hd
        show ℓ d ≤ r
        rw [← h1]
        exact h4 e (List.mem_append_left _ he)
      · show ℓ d ≤ r
        rw [hm d hd]
        exact h4 d (List.mem_append_right _ hd)
    · rw [← h3]
      rcases List.mem_append.1 hb with hb | hb
      · exact ((h0 u hu).2 b hb).trans (h6 u (List.mem_append_left _ hu))
      · show c.after b ≤ r'
        rw [← hm b hb]
        exact h6 b (List.mem_append_right _ hb)

/-- **The soft maximum with the sharpness 1** meets (R5′) and not (R7).

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ

The result is the conjunction. -/
theorem softMaxAt_not_groups {a b : A} (hab : a ≠ b) :
    RefStrict (softMaxAt (A := A) 1) ∧ ¬ RefGroups (softMaxAt (A := A) 1) := by
  constructor
  · intro c hc ℓ hle ⟨a, ha, hlt⟩ r r' hr hr'
    have h : r = softMax 1 c.menu c.after := hr
    have h' : r' = softMax 1 c.menu ℓ := hr'
    rw [h, h', softMax, softMax]
    refine mul_lt_mul_of_pos_left (Real.log_lt_log (sum_exp_pos hc.ne_nil _) ?_) (by norm_num)
    exact List.sum_lt_sum _ _ (fun b hb => Real.exp_le_exp.2 (by linarith [hle b hb]))
      ⟨a, ha, Real.exp_lt_exp.2 (by linarith)⟩
  · intro h7
    have hc := plainPair_ok hab fun _ => (0 : ℝ)
    have hs := fun x : ℝ => softMax_two (β := 1) one_ne_zero a b x
    have e := h7 (plainPoint [a, b] fun _ => 0) [a, b] [] (fun _ => 0 + Real.log 2 / 1) hc hc
      (fun _ _ => (hs 0).symm) (fun x hx => absurd hx List.not_mem_nil)
      (0 + Real.log 2 / 1) (0 + Real.log 2 / 1 + Real.log 2 / 1) (hs 0).symm (hs _).symm
    have := Real.log_pos one_lt_two
    linarith

/-! ### The theorems -/

/-- **The six axioms of `refGroups_iff` are independent**: for each of them there is a reference
that meets the other five and not this one, if there are two different actions.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ

The result is the conjunction, in the order (R1), (R4), (R2), (R3), (R5′), (R7). -/
theorem refGroups_independent {a b : A} (hab : a ≠ b) :
    (∃ R : Ref A, ¬ RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefStrict R ∧
      RefGroups R) ∧
    (∃ R : Ref A, RefOne R ∧ ¬ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefStrict R ∧
      RefGroups R) ∧
    (∃ R : Ref A, RefOne R ∧ RefLevels R ∧ ¬ RefNames R ∧ RefShift R ∧ RefStrict R ∧
      RefGroups R) ∧
    (∃ R : Ref A, RefOne R ∧ RefLevels R ∧ RefNames R ∧ ¬ RefShift R ∧ RefStrict R ∧
      RefGroups R) ∧
    (∃ R : Ref A, RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ ¬ RefStrict R ∧
      RefGroups R) ∧
    ∃ R : Ref A, RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefStrict R ∧
      ¬ RefGroups R := by
  obtain ⟨b1, b4, b2, b3, -, -⟩ := bestRef_axioms (A := A)
  obtain ⟨m1, m4, m2, m3, -, -⟩ := softMaxAt_axioms (A := A) one_ne_zero
  exact ⟨⟨fun _ _ => False, fun h => (h _ (plainPair_ok hab fun _ => 0)).exists.elim fun _ h => h,
      fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ h => h, fun _ _ _ _ h => h,
      fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ _ _ h => h.elim⟩,
    ⟨_, switchRef_axioms hab⟩, exists_not_names hab, exists_not_shift hab,
    ⟨bestRef, b1, b4, b2, b3, bestRef_groups hab⟩, ⟨softMaxAt 1, m1, m4, m2, m3,
      softMaxAt_not_groups hab⟩⟩

/-- **(R21) cannot be dropped in `softMean_iff`**: the plain mean meets the other axioms.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ

The result is the conjunction. -/
theorem refAbove_independent {a b : A} (hab : a ≠ b) :
    ∃ R : Ref A, RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefStrict R ∧ RefGroups R ∧
      ¬ RefAboveMean R := by
  classical
  obtain ⟨h1, h4, h2, h3, h5, h7⟩ := expMeanAt_axioms (A := A) 0
  refine ⟨expMeanAt 0, h1, h4, h2, h3, h5, h7, fun h => ?_⟩
  obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 0 ∧ ℓ b = 1 :=
    ⟨fun t => if t = a then 0 else 1, ite_eq_left rfl, ite_eq_right hab.symm⟩
  have e : ([a, b].map ℓ).sum / ([a, b].length : ℝ) < expMean 0 [a, b] ℓ :=
    h _ (plainPair_ok hab ℓ) ⟨a, by simp [plainPoint], b, by simp [plainPoint], fun h => by
      have h : ℓ a = ℓ b := h
      rw [ha, hb] at h
      exact zero_ne_one h⟩ _ rfl
  rw [expMean_zero] at e
  exact lt_irrefl _ e

/-- **(R8′) cannot be dropped in `softMax_iff`**: the level after the best action meets the other
axioms.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ

The result is the conjunction. -/
theorem refMoreStrict_independent {a b : A} (hab : a ≠ b) :
    ∃ R : Ref A, RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefMono R ∧ RefTwoSteps R ∧
      ¬ RefMoreStrict R := by
  obtain ⟨h1, h4, h2, h3, h5, h6⟩ := bestRef_axioms (A := A)
  refine ⟨bestRef, h1, h4, h2, h3, h5, h6, fun h => ?_⟩
  exact lt_irrefl (0 : ℝ) (h _ (plainPoint_ok (List.cons_ne_nil b []) (by simp) fun _ => 0) a
    (by simp [plainPoint, hab]) (plainPair_ok hab _) 0 0
    ⟨⟨b, by simp [plainPoint], rfl⟩, fun _ _ => le_rfl⟩
    ⟨⟨a, by simp [plainPoint], rfl⟩, fun _ _ => le_rfl⟩)

end SafeAgents.Constrained
