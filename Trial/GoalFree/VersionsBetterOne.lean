import SafeAgents.GoalFree.RegUnique

/-!
# The better of two situations

If a person may choose between two separate situations, the numbers of options `2^X` of the two add
up: so says one axiom behind the version of empowerment with a price on uncertainty (`regKlyubin`).
Here is another reading: two separate situations are worth as much as the better one of them
(`AxiomBetterOne`). The other axioms of that list stay as they are (`BetterOneAxioms`).

* `bestWorth`: the worth of the best plan. The worth of a plan is `planWorth`: how far its law
  stands out against the volumes, less the price of its mean delay. No information between plans and
  outcomes is counted.
* `betterOne_bestWorth`: for `ζ ≥ 1` and `r ≥ 0` it meets the list.
* `bestWorth_le`, `le_bestWorth`: it is at most `regKlyubin`, and it falls short of `regKlyubin` by
  at most `log₂` of the number of plans.

* `bestWorth_freeChoice`, `bestWorth_one`: a free choice among sure outcomes is worth 0, however
  many there are; and for `ζ = 1`, `r = 0` every situation is worth 0.

That no other metric meets the list is shown in `Trial/GoalFree/VersionsBetterOneAbove.lean`.
-/

namespace SafeAgents.GoalFree

open Pool

/-! ### The list -/

/-- **two separate situations are worth as much as the better one of them.**

* `X`: the metric

The result is a proposition. -/
def AxiomBetterOne (X : Situation → ℝ) : Prop := ∀ S T : Situation, S.Ok → T.Ok →
  X (S.choice T) = max (X S) (X T)

/-- **the list with the better of two situations** in the place of options that add up.

* `X`: the metric

The result is a proposition, the conjunction of the fields. -/
structure BetterOneAxioms (X : Situation → ℝ) : Prop where
  /-- what happens to the outcome later without influence gives no power -/
  unsteered : AxiomUnsteered X
  /-- a further plan does not lower power, and mixtures of plans add nothing -/
  morePlans : AxiomMorePlans X
  /-- power over two separate matters, one after the other, adds up -/
  oneAfterOther : AxiomOneAfterOther X
  /-- after a lot that is seen power is the mean, in bits -/
  seenLotBits : AxiomSeenLotBits X
  /-- a choice between two situations is worth as much as the better one -/
  betterOne : AxiomBetterOne X

/-! ### The worth of the best plan -/

/-- **the worth of the best plan.**

* `ζ`, `r`: the exponent and the rate, as in `planWorth`
* `S`: the situation

The result is a real, in bits. -/
noncomputable def bestWorth (ζ r : ℝ) (S : Situation) : ℝ := ⨆ i, planWorth ζ r S i

variable {ζ r : ℝ} {S T : Situation}

/-- no plan is worth more.

* `ζ`, `r`: the exponent and the rate
* `S`: the situation
* `i`: a plan

The result is the inequality. -/
theorem planWorth_le (ζ r : ℝ) (S : Situation) (i : S.menu.Opt) :
    planWorth ζ r S i ≤ bestWorth ζ r S := le_ciSup (Set.finite_range _).bddAbove i

/-- some plan is worth as much.

* `ζ`, `r`: the exponent and the rate
* `S`: the situation

The result is that such a plan exists. -/
theorem exists_planWorth (ζ r : ℝ) (S : Situation) : ∃ i, planWorth ζ r S i = bestWorth ζ r S :=
  exists_eq_ciSup_of_finite

/-- **a change of the outcome that nobody steers does not make a plan worth more.**

* `ζ`, `r`: the exponent and the rate (implicit)
* `hζ`, `hr`: the first is at least 1, the second is not negative
* `S`: the situation (implicit)
* `hS`: its laws hold
* `Ω`, `[Fintype Ω]`: the new outcomes, finitely many (implicit)
* `κ`, `d`: the change and the new delays (implicit)
* `hκ`, `hd`: it is a channel, and through it nothing comes earlier
* `i`: the plan

The result is the inequality. -/
theorem planWorth_noise_le (hζ : 1 ≤ ζ) (hr : 0 ≤ r) (hS : S.Ok) {Ω : Type} [Fintype Ω]
    {κ : S.Out → Ω → ℝ} {d : Ω → ℝ} (hκ : IsChannel κ)
    (hd : ∀ y z, κ y z ≠ 0 → S.delay y ≤ d z) (i : S.menu.Opt) :
    planWorth ζ r (S.noise κ d) i ≤ planWorth ζ r S i := by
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
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hζ)) h3

/-- **a mixture of plans is worth at most the best of them.**

* `ζ`, `r`: the exponent and the rate (implicit)
* `hζ`: it is at least 1
* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (implicit)
* `v`, `d`: their volumes and delays (implicit)
* `hv`: they are positive
* `M`, `L`: two menus (implicit)
* `hM`, `hL`: their laws hold
* `h`: each plan of `M` is a mixture of plans of `L`

The result is the inequality of the two best worths. -/
theorem bestWorth_within (hζ : 1 ≤ ζ) (r : ℝ) {Ω : Type} [Fintype Ω] {v d : Ω → ℝ} {M L : Menu Ω}
    (hv : ∀ y, 0 < v y) (hL : L.Ok) (h : M.Within L) :
    bestWorth ζ r ⟨Ω, M, v, d⟩ ≤ bestWorth ζ r ⟨Ω, L, v, d⟩ := by
  refine ciSup_le fun i => ?_
  obtain ⟨p, p0, p1, e⟩ := h i
  have hp : IsLaw p := ⟨p0, p1⟩
  have e' : M.law i = play L p := funext e
  have c := compensation hL p0 (q := v) fun j _ y hy => absurd hy (hv y).ne'
  have n := info_nonneg hL hp
  have m := play_mean L p fun y => -(ζ * r / Real.log 2) * d y
  have s : ∑ j, p j * planWorth ζ r ⟨Ω, L, v, d⟩ j ≤ bestWorth ζ r ⟨Ω, L, v, d⟩ := by
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (planWorth_le ζ r ⟨Ω, L, v, d⟩ j) (p0 j)).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, p1, one_mul]
  refine le_trans ?_ s
  have e2 : ∑ j, p j * planWorth ζ r ⟨Ω, L, v, d⟩ j = (ζ - 1) * ∑ j, p j * relEnt (L.law j) v
      + ∑ j, p j * ∑ y, L.law j y * (-(ζ * r / Real.log 2) * d y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    show p j * ((ζ - 1) * relEnt (L.law j) v + _) = _
    ring
  rw [e2, c, ← m]
  show (ζ - 1) * relEnt (M.law i) v + ∑ y, M.law i y * (-(ζ * r / Real.log 2) * d y) ≤ _
  rw [e']
  have := mul_nonneg (sub_nonneg.2 hζ) n
  linarith

/-- **the worth of the best plan meets the list.**

* `ζ`, `r`: the exponent and the rate (implicit)
* `hζ`, `hr`: the first is at least 1, the second is not negative

The result is `BetterOneAxioms`. -/
theorem betterOne_bestWorth (hζ : 1 ≤ ζ) (hr : 0 ≤ r) : BetterOneAxioms (bestWorth ζ r) where
  unsteered S Ω _ κ d hS hκ _ hd := ciSup_le fun i =>
    (planWorth_noise_le hζ hr hS hκ hd i).trans (planWorth_le ζ r S i)
  morePlans Ω _ v d M L hv _ _ hL h := bestWorth_within hζ r hv hL h
  oneAfterOther S T hS hT := by
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · refine (planWorth_andThen ζ r hS hT i.1 i.2).le.trans
        (add_le_add (planWorth_le ζ r S i.1) ?_)
      refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (planWorth_le ζ r T (i.2 y)) ((hS.menu i.1).1 y)).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, (hS.menu i.1).2, one_mul]
    · obtain ⟨i, hi⟩ := exists_planWorth ζ r S
      obtain ⟨j, hj⟩ := exists_planWorth ζ r T
      refine le_trans (le_of_eq ?_) (planWorth_le ζ r (S.andThen T) (i, fun _ => j))
      rw [planWorth_andThen ζ r hS hT, hi, hj, ← Finset.sum_mul, (hS.menu i).2, one_mul]
  seenLotBits C _ γ S h0 _ hS := by
    refine le_antisymm (ciSup_le fun f => ?_) ?_
    · refine (planWorth_lot ζ r h0 hS f).le.trans (Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (planWorth_le ζ r (S c) (f c)) (h0 c).le)
    · choose f hf using fun c => exists_planWorth ζ r (S c)
      refine le_trans (le_of_eq ?_) (planWorth_le ζ r (lot γ S) f)
      rw [planWorth_lot ζ r h0 hS f]
      exact Finset.sum_congr rfl fun c _ => by rw [hf]
  betterOne S T _ _ := by
    refine le_antisymm (ciSup_le fun i => ?_) (max_le ?_ ?_)
    · rcases i with i | j
      · exact (planWorth_choice_inl ζ r S T i).le.trans
          ((planWorth_le ζ r S i).trans (le_max_left _ _))
      · exact (planWorth_choice_inr ζ r S T j).le.trans
          ((planWorth_le ζ r T j).trans (le_max_right _ _))
    · obtain ⟨i, hi⟩ := exists_planWorth ζ r S
      rw [← hi, ← planWorth_choice_inl ζ r S T i]
      exact planWorth_le ζ r (S.choice T) (Sum.inl i)
    · obtain ⟨j, hj⟩ := exists_planWorth ζ r T
      rw [← hj, ← planWorth_choice_inr ζ r S T j]
      exact planWorth_le ζ r (S.choice T) (Sum.inr j)

/-! ### Next to the present version -/

/-- **the worth of the best plan is at most the version with a price on uncertainty.**

* `ζ`, `r`: the exponent and the rate
* `S`, `hS`: a situation and its laws (the first implicit)

The result is the inequality. -/
theorem bestWorth_le (ζ r : ℝ) (hS : S.Ok) : bestWorth ζ r S ≤ regKlyubin ζ r S := by
  obtain ⟨q, hq, hc, hm⟩ := exists_planCenter hS.menu (planWorth ζ r S)
  exact ciSup_le fun i =>
    (le_add_of_nonneg_left (relEnt_nonneg (hS.menu i) hq (hc i))).trans (hm i)

/-- **the two differ by at most `log₂` of the number of plans.**

* `ζ`, `r`: the exponent and the rate
* `S`, `hS`: a situation and its laws (the first implicit)

The result is the inequality. -/
theorem le_bestWorth (ζ r : ℝ) (hS : S.Ok) :
    regKlyubin ζ r S ≤ bestWorth ζ r S + Real.logb 2 (Fintype.card S.menu.Opt) := by
  have n0 : (0 : ℝ) < Fintype.card S.menu.Opt := Nat.cast_pos.2 Fintype.card_pos
  have u0 : (0 : ℝ) < 1 / Fintype.card S.menu.Opt := one_div_pos.2 n0
  have hu : IsLaw fun _ : S.menu.Opt => (1 : ℝ) / Fintype.card S.menu.Opt := ⟨fun _ => u0.le, by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel n0.ne']⟩
  have hq := play_law hS.menu hu
  have below : ∀ i y, 1 / (Fintype.card S.menu.Opt : ℝ) * S.menu.law i y
      ≤ play S.menu (fun _ => 1 / (Fintype.card S.menu.Opt : ℝ)) y := fun i y =>
    Finset.single_le_sum (f := fun i => 1 / (Fintype.card S.menu.Opt : ℝ) * S.menu.law i y)
      (fun j _ => mul_nonneg u0.le ((hS.menu j).1 y)) (Finset.mem_univ i)
  refine planCapacity_le hS.menu hq (fun i y hy => ?_) fun i => ?_
  · refine le_antisymm ?_ ((hS.menu i).1 y)
    exact nonpos_of_mul_nonpos_right ((below i y).trans hy.le) u0
  · have h1 := relEnt_anti (hS.menu i).1 (fun y => mul_nonneg u0.le ((hS.menu i).1 y))
      (fun y h => (mul_eq_zero.1 h).resolve_left u0.ne') (below i)
    rw [relEnt_share (hS.menu i).2 (fun _ h => h) u0.ne', relEnt_self, zero_sub, one_div,
      Real.logb_inv, neg_neg] at h1
    have := planWorth_le ζ r S i
    rw [← one_div] at h1
    linarith

/-- **a free choice among sure outcomes is worth nothing**, however many there are.

* `ζ`, `r`: the exponent and the rate
* `B`, `[Fintype B]`, `[Nonempty B]`: the outcomes, finitely many and at least one

The result is that the best plan is worth 0; `regKlyubin` gives `log₂` of their number. -/
theorem bestWorth_freeChoice (ζ r : ℝ) (B : Type) [Fintype B] [Nonempty B] :
    bestWorth ζ r (freeChoice B) = 0 := by
  obtain ⟨i, hi⟩ := exists_planWorth ζ r (freeChoice B)
  rw [← hi, planWorth_freeChoice]

/-- **without a price on volumes and on time, nothing is left**: with `ζ = 1` and `r = 0`, where
`regKlyubin` is Klyubin's empowerment, every situation is worth 0.

* `S`: the situation

The result is the equation. -/
theorem bestWorth_one (S : Situation) : bestWorth 1 0 S = 0 := by
  obtain ⟨i, hi⟩ := exists_planWorth 1 0 S
  rw [← hi, planWorth_eq]
  simp

end SafeAgents.GoalFree
