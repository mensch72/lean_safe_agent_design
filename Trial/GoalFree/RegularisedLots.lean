import Trial.GoalFree.RegularisedAxioms

/-!
# The entropy-regularised version of Klyubin's empowerment: lots and choices (trial, for review)

* `regKlyubin_lot`: after a lot that is seen, `regKlyubin ζ r` is the mean of its values, in bits
  (`AxiomSeenLotBits`).
* `regKlyubin_choice`: over a choice the numbers of options `2^X` add up (`AxiomOptionsAdd`).
* `regKlyubin_sure`: its value for a sure outcome.
* `regAxioms_regKlyubin`, `optionAxioms_regKlyubin`: so for `ζ ≥ 1` and `r ≥ 0` it meets both lists
  of `Options.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. No new definitions.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### A lot that is seen -/

open Classical in
/-- the worth of a plan after a lot that is seen: the mean worth of what it does in each case.

* `[Fintype C]`: `C` is finite
* `h0`, `hS`: `∀ (c : C), 0 < γ c`; `∀ (c : C), (S c).Ok`
* `ζ`, `r`: the two numbers of the metric
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: positive
* `S`: the situation after each result (implicit), with `hS`: their laws
* `f`: the plan, one for each result

The result is the equation. -/
theorem planWorth_lot (ζ r : ℝ) {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Situation}
    (h0 : ∀ c, 0 < γ c) (hS : ∀ c, (S c).Ok) (f : ∀ c, (S c).menu.Opt) :
    planWorth ζ r (lot γ S) f = ∑ c, γ c * planWorth ζ r (S c) (f c) := by
  have h1 : relEnt ((lot γ S).menu.law f) (lot γ S).vol
      = ∑ c, γ c * relEnt ((S c).menu.law (f c)) (S c).vol := by
    have e : relEnt ((lot γ S).menu.law f) (lot γ S).vol = ∑ c,
        relEnt (fun y => γ c * (S c).menu.law (f c) y) fun y => γ c * (S c).vol y :=
      Fintype.sum_sigma _
    rw [e]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [relEnt_scale ((hS c).menu (f c)).2 (fun _ y hy => absurd hy ((hS c).vol y).ne')
      fun h => h, div_self (h0 c).ne', Real.logb_one, zero_add]
  have h2 : ∑ z, (lot γ S).menu.law f z * (-(ζ * r / Real.log 2) * (lot γ S).delay z)
      = ∑ c, γ c * ∑ y, (S c).menu.law (f c) y
        * (-(ζ * r / Real.log 2) * (S c).delay y) := by
    have e : ∑ z, (lot γ S).menu.law f z * (-(ζ * r / Real.log 2) * (lot γ S).delay z)
        = ∑ c, ∑ y, γ c * (S c).menu.law (f c) y
          * (-(ζ * r / Real.log 2) * (S c).delay y) := Fintype.sum_sigma _
    rw [e]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  refine (congrArg₂ (· + ·) (congrArg ((ζ - 1) * ·) h1) h2).trans ?_
  show (ζ - 1) * ∑ c, γ c * relEnt ((S c).menu.law (f c)) (S c).vol + _ = _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by unfold planWorth; ring

/-- **after a lot that is seen the regularised version is the mean of its values, in bits.** The
entropy of the lot itself does not count, because the volumes go with its chances.

* `ζ`, `r`: the two numbers of the metric, any reals

The result is the axiom for this metric. -/
theorem regKlyubin_lot (ζ r : ℝ) : AxiomSeenLotBits (regKlyubin ζ r) := by
  classical
  intro C _ γ S h0 h1 hS
  have hL := (ok_lot h0 h1 hS).menu
  have split : ∀ (f : ∀ c, (S c).menu.Opt) (Q : (Σ c, (S c).Out) → ℝ),
      relEnt ((lot γ S).menu.law f) Q
        = ∑ c, relEnt (fun y => γ c * (S c).menu.law (f c) y) fun y => Q ⟨c, y⟩ :=
    fun f Q => Fintype.sum_sigma _
  apply le_antisymm
  · choose q hq hc hb using fun c => exists_planCenter (hS c).menu (planWorth ζ r (S c))
    refine planCapacity_le hL (q := fun z => γ z.1 * q z.1 z.2)
      ⟨fun z => mul_nonneg (h0 z.1).le ((hq z.1).1 z.2), ?_⟩ ?_
      fun (f : ∀ c, (S c).menu.Opt) => ?_
    · refine (Fintype.sum_sigma _).trans ?_
      simp only [← Finset.mul_sum, (hq _).2, mul_one, h1]
    · rintro f ⟨c, y⟩ h
      show γ c * (S c).menu.law (f c) y = 0
      rw [hc c (f c) y ((mul_eq_zero.1 h).resolve_left (h0 c).ne'), mul_zero]
    · refine (add_le_add (split f _).le (planWorth_lot ζ r h0 hS f).le).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      show relEnt (fun y => γ c * (S c).menu.law (f c) y) (fun y => γ c * q c y)
        + γ c * planWorth ζ r (S c) (f c) ≤ γ c * regKlyubin ζ r (S c)
      rw [relEnt_scale ((hS c).menu (f c)).2 (fun _ => hc c (f c)) fun h => h,
        div_self (h0 c).ne', Real.logb_one, zero_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hb c (f c)) (h0 c).le
  · obtain ⟨Q, hQ, hc, hb⟩ := exists_planCenter hL (planWorth ζ r (lot γ S))
    have cS : ∀ c i, Covers (fun y => Q ⟨c, y⟩) ((S c).menu.law i) := fun c i y hy => by
      obtain ⟨f, hf⟩ : ∃ f : ∀ c, (S c).menu.Opt, f c = i :=
        ⟨Function.update (fun c => Classical.choice (S c).menu.ne) c i,
          Function.update_self (β := fun c => (S c).menu.Opt) c i _⟩
      have h : γ c * (S c).menu.law (f c) y = 0 := hc f ⟨c, y⟩ hy
      rw [hf] at h
      exact (mul_eq_zero.1 h).resolve_left (h0 c).ne'
    choose f hf using fun c =>
      exists_part_worth (hS c).menu (planWorth ζ r (S c)) (q := fun y => Q ⟨c, y⟩) fun y => hQ.1 _
    have h2 : ∑ c, relEnt (fun y => γ c * (S c).menu.law (f c) y) (fun y => Q ⟨c, y⟩)
        + ∑ c, γ c * planWorth ζ r (S c) (f c) ≤ regKlyubin ζ r (lot γ S) :=
      (add_le_add (split f Q).ge (planWorth_lot ζ r h0 hS f).ge).trans (hb f)
    have h3 : ∑ c, γ c * (Real.logb 2 (γ c / ∑ y, Q ⟨c, y⟩) + regKlyubin ζ r (S c))
        ≤ ∑ c, (relEnt (fun y => γ c * (S c).menu.law (f c) y) (fun y => Q ⟨c, y⟩)
          + γ c * planWorth ζ r (S c) (f c)) :=
      Finset.sum_le_sum fun c _ => hf c (γ c) (h0 c).le fun _ => cS c
    have h4 : 0 ≤ ∑ c, γ c * Real.logb 2 (γ c / ∑ y, Q ⟨c, y⟩) :=
      relEnt_nonneg (p := γ) (q := fun c => ∑ y, Q ⟨c, y⟩) ⟨fun c => (h0 c).le, h1⟩
        ⟨fun c => Finset.sum_nonneg fun y _ => hQ.1 _, (Fintype.sum_sigma Q).symm.trans hQ.2⟩
        fun c h => absurd h (mass_pos (hS c).menu (fun y => hQ.1 _) (cS c)).ne'
    simp only [mul_add, Finset.sum_add_distrib] at h3
    linarith

/-! ### A choice between two situations -/

/-- relative entropy of a plan in the first situation of a choice.

* `S`, `T`: the situations
* `i`: the plan in the first
* `Q`: the reference on the outcomes of both

The result is the equation: only the outcomes of the first count. -/
theorem relEnt_choice_inl (S T : Situation) (i : S.menu.Opt) (Q : S.Out ⊕ T.Out → ℝ) :
    relEnt ((S.choice T).menu.law (Sum.inl i)) Q
      = relEnt (S.menu.law i) fun y => Q (Sum.inl y) := by
  have e : relEnt ((S.choice T).menu.law (Sum.inl i)) Q
      = relEnt (S.menu.law i) (fun y => Q (Sum.inl y))
        + ∑ z : T.Out, 0 * Real.logb 2 (0 / Q (Sum.inr z)) := Fintype.sum_sum_type _
  rw [e]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]

/-- relative entropy of a plan in the second situation of a choice.

* `S`, `T`: the situations
* `j`: the plan in the second
* `Q`: the reference on the outcomes of both

The result is the equation: only the outcomes of the second count. -/
theorem relEnt_choice_inr (S T : Situation) (j : T.menu.Opt) (Q : S.Out ⊕ T.Out → ℝ) :
    relEnt ((S.choice T).menu.law (Sum.inr j)) Q
      = relEnt (T.menu.law j) fun z => Q (Sum.inr z) := by
  have e : relEnt ((S.choice T).menu.law (Sum.inr j)) Q
      = ∑ y : S.Out, 0 * Real.logb 2 (0 / Q (Sum.inl y))
        + relEnt (T.menu.law j) (fun z => Q (Sum.inr z)) := Fintype.sum_sum_type _
  rw [e]
  simp only [zero_mul, Finset.sum_const_zero, zero_add]

/-- the worth of a plan in the first situation of a choice is its worth there.

* `ζ`, `r`: the two numbers of the metric
* `S`, `T`: the situations
* `i`: the plan in the first

The result is the equation. -/
theorem planWorth_choice_inl (ζ r : ℝ) (S T : Situation) (i : S.menu.Opt) :
    planWorth ζ r (S.choice T) (Sum.inl i) = planWorth ζ r S i := by
  have e : ∑ y, (S.choice T).menu.law (Sum.inl i) y
      * (-(ζ * r / Real.log 2) * (S.choice T).delay y)
      = ∑ y, S.menu.law i y * (-(ζ * r / Real.log 2) * S.delay y)
        + ∑ z : T.Out, 0 * (-(ζ * r / Real.log 2) * T.delay z) := Fintype.sum_sum_type _
  refine congrArg₂ (· + ·) (congrArg ((ζ - 1) * ·) (relEnt_choice_inl S T i _)) (e.trans ?_)
  simp only [zero_mul, Finset.sum_const_zero, add_zero]

/-- the worth of a plan in the second situation of a choice is its worth there.

* `ζ`, `r`: the two numbers of the metric
* `S`, `T`: the situations
* `j`: the plan in the second

The result is the equation. -/
theorem planWorth_choice_inr (ζ r : ℝ) (S T : Situation) (j : T.menu.Opt) :
    planWorth ζ r (S.choice T) (Sum.inr j) = planWorth ζ r T j := by
  have e : ∑ y, (S.choice T).menu.law (Sum.inr j) y
      * (-(ζ * r / Real.log 2) * (S.choice T).delay y)
      = ∑ y : S.Out, 0 * (-(ζ * r / Real.log 2) * S.delay y)
        + ∑ z, T.menu.law j z * (-(ζ * r / Real.log 2) * T.delay z) := Fintype.sum_sum_type _
  refine congrArg₂ (· + ·) (congrArg ((ζ - 1) * ·) (relEnt_choice_inr S T j _)) (e.trans ?_)
  simp only [zero_mul, Finset.sum_const_zero, zero_add]

/-- one half of `regKlyubin_choice`: the choice gives at most the logarithm of the sum.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `ha`: `∃ q, GoalFree.IsLaw q ∧ (∀ (i : S.menu.Opt), GoalFree.Covers q (S.menu.law i)) ∧ ∀ (i :
  S.menu.Opt), GoalFree.relEnt (S.menu.law i) q + GoalFree.planWorth ζ r S i ≤ a`
* `hb`: `∃ q, GoalFree.IsLaw q ∧ (∀ (i : T.menu.Opt), GoalFree.Covers q (T.menu.law i)) ∧ ∀ (i :
  T.menu.Opt), GoalFree.relEnt (T.menu.law i) q + GoalFree.planWorth ζ r T i ≤ b`
* `ζ`, `r`: the two numbers of the metric
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws
* `a`, `b`: bounds for the two (implicit), with `ha`, `hb`: some law on the outcomes of each covers
  its plans and gives the bound for relative entropy and worth

The result is the inequality. -/
theorem regKlyubin_choice_le (ζ r : ℝ) {S T : Situation} (hS : S.Ok) (hT : T.Ok) {a b : ℝ}
    (ha : ∃ q, IsLaw q ∧ (∀ i, Covers q (S.menu.law i)) ∧
      ∀ i, relEnt (S.menu.law i) q + planWorth ζ r S i ≤ a)
    (hb : ∃ q, IsLaw q ∧ (∀ i, Covers q (T.menu.law i)) ∧
      ∀ i, relEnt (T.menu.law i) q + planWorth ζ r T i ≤ b) :
    regKlyubin ζ r (S.choice T) ≤ Real.logb 2 (2 ^ a + 2 ^ b) := by
  obtain ⟨q, hq, hc, hq1⟩ := ha
  obtain ⟨q', hq', hc', hq1'⟩ := hb
  have pS : (0 : ℝ) < 2 ^ a := Real.rpow_pos_of_pos two_pos _
  have pT : (0 : ℝ) < 2 ^ b := Real.rpow_pos_of_pos two_pos _
  have pN := add_pos pS pT
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 ^ a / (2 ^ a + 2 ^ b) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 ^ b / (2 ^ a + 2 ^ b) := ⟨_, rfl⟩
  have wS : 0 < s := hs ▸ div_pos pS pN
  have wT : 0 < t := ht ▸ div_pos pT pN
  have ls : Real.logb 2 s = a - Real.logb 2 (2 ^ a + 2 ^ b) := by
    rw [hs, Real.logb_div pS.ne' pN.ne', Real.logb_rpow two_pos (by norm_num)]
  have lt : Real.logb 2 t = b - Real.logb 2 (2 ^ a + 2 ^ b) := by
    rw [ht, Real.logb_div pT.ne' pN.ne', Real.logb_rpow two_pos (by norm_num)]
  have st : s + t = 1 := by rw [hs, ht, ← add_div, div_self pN.ne']
  refine planCapacity_le (hS.choice hT).menu
    (q := Sum.elim (fun y => s * q y) fun z => t * q' z) ⟨?_, ?_⟩ ?_ ?_
  · rintro (y | z)
    exacts [mul_nonneg wS.le (hq.1 y), mul_nonneg wT.le (hq'.1 z)]
  · refine (Fintype.sum_sum_type _).trans ?_
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hq.2, hq'.2, mul_one]
    exact st
  · rintro (i | j) (y | z) h
    · exact hc i y ((mul_eq_zero.1 h).resolve_left wS.ne')
    · rfl
    · rfl
    · exact hc' j z ((mul_eq_zero.1 h).resolve_left wT.ne')
  · rintro (i | j)
    · have e1 : relEnt ((S.choice T).menu.law (Sum.inl i))
          (Sum.elim (fun y => s * q y) fun z => t * q' z) = relEnt (S.menu.law i) q
            - Real.logb 2 s :=
        (relEnt_choice_inl S T i _).trans (relEnt_share (hS.menu i).2 (hc i) wS.ne')
      refine (add_le_add e1.le (planWorth_choice_inl ζ r S T i).le).trans ?_
      rw [ls]
      linarith [hq1 i]
    · have e1 : relEnt ((S.choice T).menu.law (Sum.inr j))
          (Sum.elim (fun y => s * q y) fun z => t * q' z) = relEnt (T.menu.law j) q'
            - Real.logb 2 t :=
        (relEnt_choice_inr S T j _).trans (relEnt_share (hT.menu j).2 (hc' j) wT.ne')
      refine (add_le_add e1.le (planWorth_choice_inr ζ r S T j).le).trans ?_
      rw [lt]
      linarith [hq1' j]

/-- **over a choice between two situations the numbers of options add up** for the regularised
version.

* `ζ`, `r`: the two numbers of the metric, any reals

The result is the axiom for this metric. -/
theorem regKlyubin_choice (ζ r : ℝ) : AxiomOptionsAdd (regKlyubin ζ r) := by
  intro S T hS hT
  have hL := (hS.choice hT).menu
  apply le_antisymm
  · rw [← Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    exact regKlyubin_choice_le ζ r hS hT (exists_planCenter hS.menu _)
      (exists_planCenter hT.menu _)
  · obtain ⟨Q, hQ, hc, hb⟩ := exists_planCenter hL (planWorth ζ r (S.choice T))
    have h1 : (2 : ℝ) ^ regKlyubin ζ r S
        ≤ 2 ^ regKlyubin ζ r (S.choice T) * ∑ y, Q (Sum.inl y) :=
      two_rpow_planCapacity_le hS.menu (fun y => hQ.1 _)
        (fun i y h => hc (Sum.inl i) (Sum.inl y) h)
        fun i => (add_le_add (relEnt_choice_inl S T i Q).ge
          (planWorth_choice_inl ζ r S T i).ge).trans (hb (Sum.inl i))
    have h2 : (2 : ℝ) ^ regKlyubin ζ r T
        ≤ 2 ^ regKlyubin ζ r (S.choice T) * ∑ z, Q (Sum.inr z) :=
      two_rpow_planCapacity_le hT.menu (fun z => hQ.1 _)
        (fun j z h => hc (Sum.inr j) (Sum.inr z) h)
        fun j => (add_le_add (relEnt_choice_inr S T j Q).ge
          (planWorth_choice_inr ζ r S T j).ge).trans (hb (Sum.inr j))
    have h3 : ∑ y, Q (Sum.inl y) + ∑ z, Q (Sum.inr z) = 1 :=
      (Fintype.sum_sum_type Q).symm.trans hQ.2
    calc _ ≤ 2 ^ regKlyubin ζ r (S.choice T) * ∑ y, Q (Sum.inl y)
          + 2 ^ regKlyubin ζ r (S.choice T) * ∑ z, Q (Sum.inr z) := add_le_add h1 h2
      _ = _ := by rw [← mul_add, h3, mul_one]

/-! ### Both lists -/

/-- **the entropy-regularised version of Klyubin's empowerment meets its list of axioms.**

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time (implicit), with `hr`: not negative

The result is the list `RegAxioms` for this metric. -/
theorem regAxioms_regKlyubin {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    RegAxioms (regKlyubin ζ r) where
  unsteered := regKlyubin_unsteered hζ hr
  morePlans := regKlyubin_morePlans (zero_le_one.trans hζ) r
  oneAfterOther := regKlyubin_andThen ζ r
  seenLotBits := regKlyubin_lot ζ r
  optionsAdd := regKlyubin_choice ζ r

/-- **it also meets the axioms that it shares with `ζ · power ζ r`.**

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time (implicit), with `hr`: not negative

The result is the list `OptionAxioms` for this metric. -/
theorem optionAxioms_regKlyubin {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    OptionAxioms (regKlyubin ζ r) where
  unsteered := regKlyubin_unsteered hζ hr
  morePlans := regKlyubin_morePlans (zero_le_one.trans hζ) r
  outOfReach := regKlyubin_idle ζ r
  oneAfterOther := regKlyubin_andThen ζ r
  optionsAdd := regKlyubin_choice ζ r

/-- a sure outcome of volume `a` after the delay `δ`: the regularised version is
`−(ζ − 1) log₂ a − ζ r δ log₂ e`.

* `ζ`, `r`: the two numbers of the metric
* `a`: the volume
* `δ`: the delay

The result is the equation. -/
theorem regKlyubin_sure (ζ r a δ : ℝ) : regKlyubin ζ r (sure a δ)
    = -((ζ - 1) * Real.logb 2 a) - ζ * r / Real.log 2 * δ := by
  have hM : (sure a δ).menu.Ok := (ok_sure one_pos le_rfl : (sure 1 0).Ok).menu
  have h1 : ∀ q : Unit → ℝ, relEnt ((sure a δ).menu.law ()) q = -Real.logb 2 (q ()) := fun q => by
    refine (Fintype.sum_unique (ι := Unit)
      fun _ => (1 : ℝ) * Real.logb 2 (1 / q ())).trans ?_
    rw [one_mul, one_div, Real.logb_inv]
  have hw : ∀ i, planWorth ζ r (sure a δ) i
      = -((ζ - 1) * Real.logb 2 a) - ζ * r / Real.log 2 * δ := fun i => by
    have h2 : ∑ y, (sure a δ).menu.law i y * (-(ζ * r / Real.log 2) * (sure a δ).delay y)
        = 1 * (-(ζ * r / Real.log 2) * δ) :=
      Fintype.sum_unique (ι := Unit) fun _ => (1 : ℝ) * (-(ζ * r / Real.log 2) * δ)
    refine (congrArg₂ (· + ·) (congrArg ((ζ - 1) * ·) (h1 _)) h2).trans ?_
    show (ζ - 1) * -Real.logb 2 a + 1 * (-(ζ * r / Real.log 2) * δ) = _
    ring
  have hq : IsLaw fun _ : Unit => (1 : ℝ) := ⟨fun _ => zero_le_one, Fintype.sum_unique _⟩
  apply le_antisymm
  · refine planCapacity_le hM hq (fun i y h => absurd h one_ne_zero) fun i => ?_
    refine (add_le_add (h1 _).le (hw i).le).trans ?_
    simp
  · obtain ⟨p, hp⟩ := exists_law (sure a δ).menu
    refine le_trans ?_ (le_planCapacity hM (planWorth ζ r (sure a δ)) hp)
    have h2 := info_nonneg hM hp
    have h3 : ∑ i, p i * planWorth ζ r (sure a δ) i
        = -((ζ - 1) * Real.logb 2 a) - ζ * r / Real.log 2 * δ := by
      rw [Finset.sum_congr rfl fun i _ => by rw [hw i], ← Finset.sum_mul, hp.2, one_mul]
    rw [h3]
    linarith

/-- a sure outcome of volume 1 that comes at once has the power 0.

* `ζ`, `r`: the two numbers of the metric

The result is the axiom for this metric. -/
theorem regKlyubin_sureWorld (ζ r : ℝ) : AxiomSureWorld (regKlyubin ζ r) := by
  rw [AxiomSureWorld, regKlyubin_sure]
  simp

end GoalFree

end SafeAgents
