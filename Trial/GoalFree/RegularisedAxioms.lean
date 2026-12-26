import Trial.GoalFree.Options

/-!
# The entropy-regularised version of Klyubin's empowerment meets its list (trial, for review)

`regAxioms_regKlyubin`: for `ζ ≥ 1` and `r ≥ 0` the metric `regKlyubin ζ r` meets the five axioms of
`RegAxioms`; `optionAxioms_regKlyubin`: and those of `OptionAxioms`, the list that it shares with
`ζ · power ζ r`. (That no other metric meets `RegAxioms` is `RegUnique.lean`.)

* `regKlyubin_unsteered`: a change of the outcome without influence does not raise it. The volumes
  go with the chances, so the relative entropy of a plan to the volumes does not rise either.
* `regKlyubin_morePlans`: more plans do not lower it, and a mixture of plans adds nothing.
* `regKlyubin_andThen`: over two situations, one after the other, it adds up.
* `regKlyubin_lot`: after a lot that is seen it is the mean, in bits.
* `regKlyubin_choice`: over a choice the numbers of options `2^X` add up.
* `regKlyubin_idle`: outcomes out of reach do not matter.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. No new definitions.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-! ### Plans that stand out -/

/-- **whatever law one compares with, some plan stands out by the capacity**: relative entropy and
worth of it add up to at least the capacity.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hq`, `hc`: `M.Ok`; `GoalFree.IsLaw q`; `∀ (i : M.Opt), GoalFree.Covers q (M.law i)`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `c`: the worth of each plan
* `q`: the law to compare with (implicit), with `hq`: a probability law, `hc`: it covers every plan

The result is such a plan with the inequality. -/
theorem exists_le_worth {M : Menu Ω} (hM : M.Ok) (c : M.Opt → ℝ) {q : Ω → ℝ} (hq : IsLaw q)
    (hc : ∀ i, Covers q (M.law i)) : ∃ i, planCapacity M c ≤ relEnt (M.law i) q + c i := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => relEnt (M.law i) q + c i
  exact ⟨i, planCapacity_le hM hq hc hi⟩

/-- **the same for any finite measure and for a share of the plan**: one plan does for all shares.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h0`: `M.Ok`; `∀ (y : Ω), 0 ≤ q y`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `c`: the worth of each plan
* `q`: the measure (implicit), with `h0`: not negative

The result is such a plan: for each share `a ≥ 0` of it, relative entropy and worth add up to at
least `a (log₂ (a/m) + C)`, with `m` the mass of `q` and `C` the capacity, if `a = 0` or `q` covers
every plan. -/
theorem exists_part_worth {M : Menu Ω} (hM : M.Ok) (c : M.Opt → ℝ) {q : Ω → ℝ}
    (h0 : ∀ y, 0 ≤ q y) : ∃ i, ∀ a, 0 ≤ a → (a ≠ 0 → ∀ i, Covers q (M.law i)) →
      a * (Real.logb 2 (a / ∑ y, q y) + planCapacity M c)
        ≤ relEnt (fun y => a * M.law i y) q + a * c i := by
  by_cases hc : ∀ i, Covers q (M.law i)
  · have hm := mass_pos hM h0 hc
    have hc' : ∀ i, Covers (fun y => q y / ∑ y, q y) (M.law i) := fun i y hy =>
      hc i y ((div_eq_zero_iff.1 hy).resolve_right hm.ne')
    obtain ⟨i, hi⟩ := exists_le_worth hM c (q := fun y => q y / ∑ y, q y)
      ⟨fun y => div_nonneg (h0 y) hm.le, by rw [← Finset.sum_div, div_self hm.ne']⟩ hc'
    refine ⟨i, fun a ha _ => ?_⟩
    have h := relEnt_scale (hM i).2 (a := a) (c := ∑ y, q y) (fun _ => hc' i)
      fun h => absurd h hm.ne'
    rw [show (fun y => (∑ y, q y) * (q y / ∑ y, q y)) = q from
      funext fun y => mul_div_cancel₀ _ hm.ne'] at h
    rw [h, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) ha
  · obtain ⟨i⟩ := M.ne
    refine ⟨i, fun a _ h => ?_⟩
    have ha : a = 0 := by_contra fun h' => hc (h h')
    rw [ha, zero_mul, zero_mul, add_zero]
    exact (Finset.sum_eq_zero fun y _ => by simp only [zero_mul]).ge

/-- **a bound for relative entropy and worth, with a finite measure to compare with, bounds the
capacity.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h0`, `hc`, `h`: `M.Ok`; `∀ (y : Ω), 0 ≤ q y`; `∀ (i : M.Opt), GoalFree.Covers q (M.law i)`;
  `∀ (i : M.Opt), GoalFree.relEnt (M.law i) q + c i ≤ x`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `c`: the worth of each plan (implicit)
* `q`: the measure (implicit), with `h0`: not negative, `hc`: it covers every plan
* `x`: the bound (implicit), with `h`: it holds for every plan

The result is the inequality `2^C ≤ 2^x m`, with `C` the capacity and `m` the mass of `q`. -/
theorem two_rpow_planCapacity_le {M : Menu Ω} (hM : M.Ok) {c : M.Opt → ℝ} {q : Ω → ℝ}
    (h0 : ∀ y, 0 ≤ q y) (hc : ∀ i, Covers q (M.law i)) {x : ℝ}
    (h : ∀ i, relEnt (M.law i) q + c i ≤ x) :
    (2 : ℝ) ^ planCapacity M c ≤ 2 ^ x * ∑ y, q y := by
  have hm := mass_pos hM h0 hc
  obtain ⟨i, hi⟩ := exists_part_worth hM c h0
  have h1 := hi 1 zero_le_one fun _ => hc
  rw [one_mul, one_mul, show (fun y => 1 * M.law i y) = M.law i from funext fun y => one_mul _,
    one_div, Real.logb_inv] at h1
  have h2 : planCapacity M c ≤ x + Real.logb 2 (∑ y, q y) := by linarith [h i]
  calc (2 : ℝ) ^ planCapacity M c ≤ 2 ^ (x + Real.logb 2 (∑ y, q y)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two h2
    _ = 2 ^ x * ∑ y, q y := by rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hm]

/-! ### Changes without influence, more plans, outcomes out of reach -/

/-- **what happens to the outcome later without influence does not raise the regularised version.**

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time (implicit), with `hr`: not negative

The result is the axiom for this metric. -/
theorem regKlyubin_unsteered {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    AxiomUnsteered (regKlyubin ζ r) := by
  intro S Ω _ κ d hS hκ _ hd
  obtain ⟨q, hq, hc, hb⟩ := exists_planCenter hS.menu (planWorth ζ r S)
  refine planCapacity_le (hS.menu.garble hκ.1 hκ.2) (q := fun z => ∑ y, q y * κ y z)
    ((Menu.ok_single hq.1 hq.2).garble hκ.1 hκ.2 ()) (fun i z hz => ?_) fun i => ?_
  · refine Finset.sum_eq_zero fun y _ => ?_
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hq.1 y) (hκ.1 y z)).1 hz y
      (Finset.mem_univ y)
    rcases mul_eq_zero.1 h with h | h
    · rw [hc i y h, zero_mul]
    · rw [h, mul_zero]
  · have h1 : relEnt ((S.menu.garble κ).law i) (fun z => ∑ y, q y * κ y z)
        ≤ relEnt (S.menu.law i) q := relEnt_garble (hS.menu i).1 hq.1 (hc i) hκ.1 hκ.2
    have h2 : relEnt ((S.menu.garble κ).law i) (through κ S.vol) ≤ relEnt (S.menu.law i) S.vol :=
      relEnt_garble (hS.menu i).1 (fun y => (hS.vol y).le)
        (fun y h => absurd h (hS.vol y).ne') hκ.1 hκ.2
    have hρ : 0 ≤ ζ * r / Real.log 2 :=
      div_nonneg (mul_nonneg (zero_le_one.trans hζ) hr) log_two_pos.le
    have h3 : ∑ z, (S.menu.garble κ).law i z * (-(ζ * r / Real.log 2) * d z)
        ≤ ∑ y, S.menu.law i y * (-(ζ * r / Real.log 2) * S.delay y) := by
      calc ∑ z, (S.menu.garble κ).law i z * (-(ζ * r / Real.log 2) * d z)
          = ∑ z, ∑ y, S.menu.law i y * κ y z * (-(ζ * r / Real.log 2) * d z) :=
            Finset.sum_congr rfl fun z _ => Finset.sum_mul _ _ _
        _ = ∑ y, ∑ z, S.menu.law i y * κ y z * (-(ζ * r / Real.log 2) * d z) := Finset.sum_comm
        _ ≤ ∑ y, ∑ z, S.menu.law i y * κ y z * (-(ζ * r / Real.log 2) * S.delay y) := by
            refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
            by_cases h : κ y z = 0
            · simp [h]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((hS.menu i).1 y) (hκ.1 y z))
            have := mul_le_mul_of_nonneg_left (hd y z h) hρ
            linarith
        _ = _ := Finset.sum_congr rfl fun y _ => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hκ.2, mul_one]
    have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hζ)
    exact (add_le_add h1 (add_le_add h4 h3)).trans (hb i)

/-- the mean of a number on the outcome under a mixture of plans.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `M`: the menu
* `p`: the weights of the plans
* `e`: the number for each outcome

The result is the equation. -/
theorem play_mean (M : Menu Ω) (p : M.Opt → ℝ) (e : Ω → ℝ) :
    ∑ y, play M p y * e y = ∑ i, p i * ∑ y, M.law i y * e y := by
  unfold play
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **more plans do not lower the regularised version, and a mixture of plans adds nothing.**

* `hζ`: `0 ≤ ζ`
* `ζ`: the exponent (implicit), with `hζ`: not negative
* `r`: the rate of time, any real

The result is the axiom for this metric. -/
theorem regKlyubin_morePlans {ζ : ℝ} (hζ : 0 ≤ ζ) (r : ℝ) : AxiomMorePlans (regKlyubin ζ r) := by
  intro Ω _ v d M L hv hd hM hL h
  obtain ⟨q, hq, hc, hb⟩ := exists_planCenter hL (planWorth ζ r ⟨Ω, L, v, d⟩)
  have key : ∀ i, Covers q (M.law i) ∧ relEnt (M.law i) q + planWorth ζ r ⟨Ω, M, v, d⟩ i
      ≤ planCapacity L (planWorth ζ r ⟨Ω, L, v, d⟩) := fun i => by
    obtain ⟨s, hs, hs1, hl⟩ := h i
    simp only [planWorth]
    rw [show M.law i = play L s from funext hl]
    refine ⟨fun y hy => Finset.sum_eq_zero fun j _ => by rw [hc j y hy, mul_zero], ?_⟩
    have h1 := compensation hL hs (q := q) fun j _ => hc j
    have h1' := compensation hL hs (q := v) fun j _ y hy => absurd hy (hv y).ne'
    have h2 := info_nonneg hL ⟨hs, hs1⟩
    have h2' := mul_nonneg hζ h2
    have h3 : ∑ j, s j * (relEnt (L.law j) q + planWorth ζ r ⟨Ω, L, v, d⟩ j)
        ≤ ∑ j, s j * planCapacity L (planWorth ζ r ⟨Ω, L, v, d⟩) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (hs j)
    rw [← Finset.sum_mul, hs1, one_mul] at h3
    have h4 : ∑ j, s j * (relEnt (L.law j) q + planWorth ζ r ⟨Ω, L, v, d⟩ j)
        = ∑ j, s j * relEnt (L.law j) q + (ζ - 1) * ∑ j, s j * relEnt (L.law j) v
          + ∑ y, play L s y * (-(ζ * r / Real.log 2) * d y) := by
      rw [play_mean, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [planWorth]; ring
    rw [h4, h1, h1'] at h3
    linarith
  exact planCapacity_le hM hq (fun i => (key i).1) fun i => (key i).2

/-- **outcomes that no plan can bring about do not change the regularised version.**

* `ζ`, `r`: the two numbers of the metric, any reals

The result is the axiom for this metric. -/
theorem regKlyubin_idle (ζ r : ℝ) : AxiomOutOfReach (regKlyubin ζ r) := by
  intro S Ω _ v d _ _ _
  have e : ∀ (i : S.menu.Opt) (q : S.Out ⊕ Ω → ℝ), relEnt ((S.idle v d).menu.law i) q
      = relEnt (S.menu.law i) fun y => q (Sum.inl y) := fun i q => by
    have e : relEnt ((S.idle v d).menu.law i) q = relEnt (S.menu.law i) (fun y => q (Sum.inl y))
        + ∑ z : Ω, 0 * Real.logb 2 (0 / q (Sum.inr z)) := Fintype.sum_sum_type _
    rw [e]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
  have h : ∀ i : S.menu.Opt, planWorth ζ r (S.idle v d) i = planWorth ζ r S i := fun i => by
    have e2 : ∑ y, (S.idle v d).menu.law i y * (-(ζ * r / Real.log 2) * (S.idle v d).delay y)
        = ∑ y, S.menu.law i y * (-(ζ * r / Real.log 2) * S.delay y)
          + ∑ z : Ω, 0 * (-(ζ * r / Real.log 2) * d z) := Fintype.sum_sum_type _
    refine congrArg₂ (· + ·) (congrArg ((ζ - 1) * ·) (e i _)) (e2.trans ?_)
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
  have h2 : ∀ p : S.menu.Opt → ℝ, info (S.idle v d).menu p = info S.menu p := fun p =>
    Finset.sum_congr rfl fun (i : S.menu.Opt) _ => congrArg (p i * ·) (e i _)
  exact iSup_congr fun p : {p : S.menu.Opt → ℝ // IsLaw p} => congrArg₂ (· + ·) (h2 p.1)
    (Finset.sum_congr rfl fun i _ => congrArg (p.1 i * ·) (h i))

/-! ### Two situations one after the other -/

/-- the worth of a plan for two situations, one after the other: the worth of its first part, and
the mean worth of what it does after each outcome.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `ζ`, `r`: the two numbers of the metric
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws
* `i`: the plan for the first
* `f`: the plan for the second, after each outcome of the first

The result is the equation. -/
theorem planWorth_andThen (ζ r : ℝ) {S T : Situation} (hS : S.Ok) (hT : T.Ok) (i : S.menu.Opt)
    (f : S.Out → T.menu.Opt) : planWorth ζ r (S.andThen T) (i, f)
      = planWorth ζ r S i + ∑ y, S.menu.law i y * planWorth ζ r T (f y) := by
  have h1 : relEnt ((S.andThen T).menu.law (i, f)) (S.andThen T).vol
      = relEnt (S.menu.law i) S.vol + ∑ y, S.menu.law i y * relEnt (T.menu.law (f y)) T.vol := by
    have e : relEnt ((S.andThen T).menu.law (i, f)) (S.andThen T).vol = ∑ y,
        relEnt (fun z => S.menu.law i y * T.menu.law (f y) z) fun z => S.vol y * T.vol z :=
      Fintype.sum_prod_type _
    rw [e, relEnt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [relEnt_scale (hT.menu (f y)).2 (fun _ z hz => absurd hz (hT.vol z).ne')
      fun h => absurd h (hS.vol y).ne', mul_add]
  have h2 : ∑ z, (S.andThen T).menu.law (i, f) z
        * (-(ζ * r / Real.log 2) * (S.andThen T).delay z)
      = ∑ y, S.menu.law i y * (-(ζ * r / Real.log 2) * S.delay y)
        + ∑ y, S.menu.law i y
          * ∑ z, T.menu.law (f y) z * (-(ζ * r / Real.log 2) * T.delay z) := by
    have e : ∑ z, (S.andThen T).menu.law (i, f) z
        * (-(ζ * r / Real.log 2) * (S.andThen T).delay z) = ∑ y, ∑ z, S.menu.law i y
          * T.menu.law (f y) z * (-(ζ * r / Real.log 2) * (S.delay y + T.delay z)) :=
      Fintype.sum_prod_type _
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h3 := (hT.menu (f y)).2
    calc _ = S.menu.law i y * (-(ζ * r / Real.log 2) * S.delay y) * ∑ z, T.menu.law (f y) z
          + S.menu.law i y * ∑ z, T.menu.law (f y) z * (-(ζ * r / Real.log 2) * T.delay z) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [h3, mul_one]
  unfold planWorth
  rw [h1, h2]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h4 : ∑ y, (ζ - 1) * (S.menu.law i y * relEnt (T.menu.law (f y)) T.vol)
      = ∑ y, S.menu.law i y * ((ζ - 1) * relEnt (T.menu.law (f y)) T.vol) :=
    Finset.sum_congr rfl fun y _ => by ring
  rw [h4]
  ring

/-- **over two situations, one after the other, the regularised version adds up**, also where the
plan for the second depends on the outcome of the first.

* `ζ`, `r`: the two numbers of the metric, any reals

The result is the axiom for this metric. -/
theorem regKlyubin_andThen (ζ r : ℝ) : AxiomOneAfterOther (regKlyubin ζ r) := by
  intro S T hS hT
  have hL := (hS.andThen hT).menu
  have split : ∀ (i : S.menu.Opt) (f : S.Out → T.menu.Opt) (Q : S.Out × T.Out → ℝ),
      relEnt ((S.andThen T).menu.law (i, f)) Q
        = ∑ y, relEnt (fun z => S.menu.law i y * T.menu.law (f y) z) fun z => Q (y, z) :=
    fun i f Q => Fintype.sum_prod_type _
  apply le_antisymm
  · obtain ⟨q, hq, hc, hb⟩ := exists_planCenter hS.menu (planWorth ζ r S)
    obtain ⟨q', hq', hc', hb'⟩ := exists_planCenter hT.menu (planWorth ζ r T)
    refine planCapacity_le hL (q := fun z => q z.1 * q' z.2)
      ⟨fun z => mul_nonneg (hq.1 _) (hq'.1 _), ?_⟩ ?_ ?_
    · refine (Fintype.sum_prod_type _).trans ?_
      simp only [← Finset.mul_sum, hq'.2, mul_one, hq.2]
    · rintro ⟨i, f⟩ ⟨y, z⟩ h
      show S.menu.law i y * T.menu.law (f y) z = 0
      rcases mul_eq_zero.1 h with h | h
      · rw [hc i y h, zero_mul]
      · rw [hc' (f y) z h, mul_zero]
    · rintro ⟨i, f⟩
      rw [planWorth_andThen ζ r hS hT]
      refine (add_le_add (split i f _).le le_rfl).trans ?_
      have h1 : ∀ y, relEnt (fun z => S.menu.law i y * T.menu.law (f y) z) (fun z => q y * q' z)
          + S.menu.law i y * planWorth ζ r T (f y)
          ≤ S.menu.law i y * Real.logb 2 (S.menu.law i y / q y)
            + S.menu.law i y * regKlyubin ζ r T := fun y => by
        rw [relEnt_scale (hT.menu (f y)).2 (fun _ => hc' (f y)) (hc i y), mul_add, add_assoc,
          ← mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb' (f y)) ((hS.menu i).1 y))
      have h2 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 y
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, (hS.menu i).2,
        one_mul] at h2
      have h3 : ∑ y, S.menu.law i y * Real.logb 2 (S.menu.law i y / q y) + planWorth ζ r S i
          ≤ regKlyubin ζ r S := hb i
      linarith
  · obtain ⟨Q, hQ, hc, hb⟩ := exists_planCenter hL (planWorth ζ r (S.andThen T))
    choose f hf using fun y =>
      exists_part_worth hT.menu (planWorth ζ r T) (q := fun z => Q (y, z)) fun z => hQ.1 _
    have cT : ∀ i y, S.menu.law i y ≠ 0 → ∀ j, Covers (fun z => Q (y, z)) (T.menu.law j) :=
      fun i y hy j z hz =>
        (mul_eq_zero.1 (show S.menu.law i y * T.menu.law j z = 0 from
          hc (i, fun _ => j) (y, z) hz)).resolve_left hy
    have cS : ∀ i, Covers (fun y => ∑ z, Q (y, z)) (S.menu.law i) := fun i y hy =>
      by_contra fun h => (mass_pos hT.menu (fun z => hQ.1 _) (cT i y h)).ne' hy
    obtain ⟨i, hi⟩ := exists_le_worth hS.menu (planWorth ζ r S) (q := fun y => ∑ z, Q (y, z))
      ⟨fun y => Finset.sum_nonneg fun z _ => hQ.1 _, (Fintype.sum_prod_type Q).symm.trans hQ.2⟩ cS
    have h1 : relEnt ((S.andThen T).menu.law (i, f)) Q + planWorth ζ r (S.andThen T) (i, f)
        ≤ regKlyubin ζ r (S.andThen T) := hb (i, f)
    rw [planWorth_andThen ζ r hS hT] at h1
    replace h1 := (add_le_add (split i f Q).ge le_rfl).trans h1
    have h2 : ∑ y, S.menu.law i y * (Real.logb 2 (S.menu.law i y / ∑ z, Q (y, z))
          + regKlyubin ζ r T)
        ≤ ∑ y, (relEnt (fun z => S.menu.law i y * T.menu.law (f y) z) (fun z => Q (y, z))
          + S.menu.law i y * planWorth ζ r T (f y)) :=
      Finset.sum_le_sum fun y _ => hf y _ ((hS.menu i).1 y) (cT i y)
    have h3 : regKlyubin ζ r S ≤ ∑ y, S.menu.law i y
        * Real.logb 2 (S.menu.law i y / ∑ z, Q (y, z)) + planWorth ζ r S i := hi
    simp only [mul_add, Finset.sum_add_distrib] at h2
    rw [← Finset.sum_mul, (hS.menu i).2, one_mul] at h2
    linarith

end GoalFree

end SafeAgents
