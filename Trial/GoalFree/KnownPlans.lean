import Trial.GoalFree.KnownMeasures

/-!
# Power without goals: measures that read how the plans are written down

Three known measures, and which of the five axioms of `GoalFreeAxioms` they meet (the whole table is
in `KnownMeasures.lean`). None of them meets `AxiomMorePlans`, since they change if a plan is
written down twice.

* `evenEntropy`: the entropy of the outcome if every plan is equally likely, that is, how uncertain
  the future is when the person acts at random. It meets only `AxiomOneAfterOther`
  (`evenEntropy_verdicts`).
* `evenInfo`: the information that the outcome gives about a plan that is drawn evenly. It meets
  `AxiomUnsteered`, `AxiomOneAfterOther` and `AxiomSeenLot` (`evenInfo_verdicts`).
* `planBits`: `log₂` of the number of plans. It meets only `AxiomUnsteered` (`planBits_verdicts`).

The axioms that fail do so on every scale: for each strictly increasing function of the measure.

Definitions: `evenEntropy`, `sureTwice`, `planBits`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### The entropy of the outcome if the plan is drawn evenly -/

/-- **The entropy of the outcome if every plan is equally likely**: how uncertain the future is when
the person acts at random.

* `S`: the situation

The result is a real, in bits. -/
noncomputable def evenEntropy (S : Situation) : ℝ :=
  bitsEntropy (play S.menu fun _ => 1 / (Fintype.card S.menu.Opt : ℝ))

/-- equal chances that sum to 1 are those of an evenly drawn plan.

* `[Fintype I]`: `I` is finite
* `I`: the plans, finitely many (implicit)
* `p`: the chances (implicit)
* `hp`: they are a law
* `he`: they are all equal

The result is the equation. -/
theorem even_of_equal {I : Type} [Fintype I] {p : I → ℝ} (hp : IsLaw p) (he : ∀ i j, p i = p j) :
    p = fun _ => 1 / (Fintype.card I : ℝ) := funext fun i => by
  have h : (Fintype.card I : ℝ) * p i = 1 := by
    rw [← hp.2, Finset.sum_congr rfl fun j _ => he j i, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  exact eq_one_div_of_mul_eq_one_right h

/-- the entropy for an evenly drawn plan takes chance for choice.

The result is the property. -/
theorem takesSpread_evenEntropy : TakesSpread evenEntropy := fun S p hS hp he hy => by
  have ne : Nonempty S.Out := nonempty_out hS.menu
  rw [evenEntropy, ← even_of_equal hp he, funext hy, bitsEntropy_even]

/-- the entropy of two independent results is the sum of the two entropies.

* `[Fintype Y]`, `[Fintype Z]`: `Y` is finite; `Z` is finite
* `Y`, `Z`: the results, finitely many (implicit)
* `p`, `q`: their laws (implicit)
* `hp`, `hq`: they are laws

The result is the equation. -/
theorem bitsEntropy_pair {Y Z : Type} [Fintype Y] [Fintype Z] {p : Y → ℝ} {q : Z → ℝ}
    (hp : IsLaw p) (hq : IsLaw q) :
    bitsEntropy (fun x : Y × Z => p x.1 * q x.2) = bitsEntropy p + bitsEntropy q := by
  have h : ∀ y z, p y * q z * Real.logb 2 (p y * q z)
      = p y * Real.logb 2 (p y) * q z + p y * (q z * Real.logb 2 (q z)) := fun y z => by
    rcases eq_or_ne (p y) 0 with h0 | h0
    · simp only [h0, zero_mul, add_zero]
    · rcases eq_or_ne (q z) 0 with h1 | h1
      · simp only [h1, mul_zero, zero_mul, add_zero]
      · rw [Real.logb_mul h0 h1]
        ring
  simp only [bitsEntropy, Fintype.sum_prod_type, h, Finset.sum_add_distrib, ← Finset.mul_sum, hq.2,
    mul_one, ← Finset.sum_mul, hp.2, one_mul]
  ring

/-- where every plan has a sure outcome, the entropy for an evenly drawn plan is the information
about this plan.

* `S`: the situation (implicit)
* `hS`: its laws hold
* `h`: no plan leaves anything to chance

The result is the equation. -/
theorem evenEntropy_sure {S : Situation} (hS : S.Ok) (h : ∀ i, bitsEntropy (S.menu.law i) = 0) :
    evenEntropy S = evenInfo S := by
  rw [evenEntropy, ← info_add_entropy hS.menu (evenLaw S.menu.Opt)]
  simp only [h, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

/-- **The entropy of the outcome for an evenly drawn plan and the five axioms**: it meets the axiom
on two situations, one after the other, and fails the other four on every scale.

The result is the conjunction of the verdicts. -/
theorem evenEntropy_verdicts : AxiomOneAfterOther evenEntropy ∧ ∀ g : ℝ → ℝ, StrictMono g →
    ¬ AxiomUnsteered (fun S => g (evenEntropy S)) ∧ ¬ AxiomMorePlans (fun S => g (evenEntropy S)) ∧
      ¬ AxiomSeenLot (fun S => g (evenEntropy S)) ∧ ¬ AxiomLotLoss fun S => g (evenEntropy S) := by
  classical
  refine ⟨fun S T hS hT => ?_, fun g hg => ?_⟩
  · have e : play (S.andThen T).menu (fun _ => 1 / (Fintype.card (S.andThen T).menu.Opt : ℝ))
        = fun x : S.Out × T.Out => play S.menu (fun _ => 1 / (Fintype.card S.menu.Opt : ℝ)) x.1
          * play T.menu (fun _ => 1 / (Fintype.card T.menu.Opt : ℝ)) x.2 := funext fun x =>
      even_pair x.1 (fun i => S.menu.law i x.1) fun j => T.menu.law j x.2
    rw [evenEntropy, e]
    exact bitsEntropy_pair (play_law hS.menu (evenLaw S.menu.Opt))
      (play_law hT.menu (evenLaw T.menu.Opt))
  · obtain ⟨h1, h4, h5⟩ := takesSpread_evenEntropy.fails hg
    refine ⟨h1, fun H => ?_, h4, h5⟩
    have zero : ∀ b : Bool, bitsEntropy ((pickOne Bool).law b) = 0 := fun b => by
      rw [bitsEntropy, Fintype.sum_eq_single b fun y hy => by rw [pickOne_law_ne hy, zero_mul],
        pickOne_law_self, Real.logb_one, mul_zero, neg_zero]
    have hL : twoAndOne.Ok := by
      rintro (i | i)
      exacts [(pickOne_ok Bool).1 true, (pickOne_ok Bool).1 i]
    have h := H Bool (fun _ => 1) (fun _ => 0) (pickOne Bool) twoAndOne (fun _ => one_pos)
      (fun _ => le_rfl) (pickOne_ok Bool).1 hL (Menu.Sub.within fun i => ⟨Sum.inr i, rfl⟩)
    refine absurd h (not_le.2 (hg ?_))
    have e1 : evenEntropy (freeChoice Bool) = evenInfo (freeChoice Bool) :=
      evenEntropy_sure (ok_freeChoice Bool) zero
    have e2 : evenEntropy (bare twoAndOne) = evenInfo (bare twoAndOne) :=
      evenEntropy_sure (ok_bare hL) (by rintro (i | i); exacts [zero true, zero i])
    exact (e2.trans_lt evenInfo_twoAndOne.2).trans_eq (evenInfo_freeChoice.symm.trans e1.symm)

/-! ### The information about a plan that is drawn evenly -/

/-- **one sure outcome, and two plans that both lead to it.**

The result is a situation with two equal plans. -/
noncomputable def sureTwice : Situation where
  Out := Unit
  menu := ⟨Bool, fun _ _ => 1⟩
  vol := fun _ => 1
  delay := fun _ => 0

/-- two equal plans for one sure outcome form a situation.

The result is the property. -/
theorem ok_sureTwice : sureTwice.Ok where
  menu := fun _ => ⟨fun _ => zero_le_one, Fintype.sum_unique (ι := Unit) _⟩
  vol := fun _ => one_pos
  delay := fun _ => le_rfl

/-- where all plans have the same law, the outcome tells nothing about the plan.

* `S`: the situation (implicit)
* `hS`: its laws hold
* `h`: they are all equal

The result is that the information is 0. -/
theorem evenInfo_const {S : Situation} (hS : S.Ok) (h : ∀ i j, S.menu.law i = S.menu.law j) :
    evenInfo S = 0 :=
  le_antisymm ((evenInfo_le_klyubin hS).trans (klyubin_const hS.menu h).le)
    (info_nonneg hS.menu (evenLaw S.menu.Opt))

/-- the choice between two sure outcomes: with one plan for each the evenly drawn plan tells one
bit, and with two equal plans for one of them it tells `(1/3) log₂ (27/4)`.

The result is the pair of the two values. -/
theorem evenInfo_choices : evenInfo ((sure 1 0).choice (sure 1 0)) = 1 ∧
    evenInfo (sureTwice.choice (sure 1 0)) = 1 / 3 * Real.logb 2 (27 / 4) := by
  have ent : ∀ (a b : ℝ) (q : Unit ⊕ Unit → ℝ),
      relEnt (Sum.elim (fun _ : Unit => a) fun _ : Unit => b) q
        = a * Real.logb 2 (a / q (Sum.inl ())) + b * Real.logb 2 (b / q (Sum.inr ())) :=
    fun a b q => by
      rw [relEnt, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
      rfl
  -- the first and the second outcome, each for sure
  obtain ⟨u, hu⟩ : ∃ u : Unit ⊕ Unit → ℝ, u = Sum.elim (fun _ => 1) fun _ => 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Unit ⊕ Unit → ℝ, w = Sum.elim (fun _ => 0) fun _ => 1 := ⟨_, rfl⟩
  have eu : ∀ q, relEnt u q = Real.logb 2 (1 / q (Sum.inl ())) := fun q => by
    rw [hu, ent, one_mul, zero_mul, add_zero]
  have ew : ∀ q, relEnt w q = Real.logb 2 (1 / q (Sum.inr ())) := fun q => by
    rw [hw, ent, one_mul, zero_mul, zero_add]
  constructor
  · have key : ∑ i : Unit ⊕ Unit, (1 : ℝ) / 2 * relEnt (Sum.elim (fun _ => u) (fun _ => w) i)
        (fun y => ∑ j : Unit ⊕ Unit, (1 : ℝ) / 2 * Sum.elim (fun _ => u) (fun _ => w) j y) = 1 := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, eu, ew]
      rw [hu, hw]
      simp only [Sum.elim_inl, Sum.elim_inr]
      norm_num
    have c2 : (Fintype.card (Unit ⊕ Unit) : ℝ) = 2 := by norm_num [Fintype.card_sum]
    rw [← c2, hu, hw] at key
    exact key
  · have key : ∑ i : Bool ⊕ Unit, (1 : ℝ) / 3 * relEnt (Sum.elim (fun _ => u) (fun _ => w) i)
        (fun y => ∑ j : Bool ⊕ Unit, (1 : ℝ) / 3 * Sum.elim (fun _ => u) (fun _ => w) j y)
          = 1 / 3 * Real.logb 2 (27 / 4) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool, Sum.elim_inl,
        Sum.elim_inr, eu, ew]
      rw [hu, hw]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← mul_add, ← mul_add, ← Real.logb_mul (by norm_num) (by norm_num),
        ← Real.logb_mul (by norm_num) (by norm_num)]
      norm_num
    have c3 : (Fintype.card (Bool ⊕ Unit) : ℝ) = 3 := by norm_num [Fintype.card_sum]
    rw [hu, hw] at key
    refine Eq.trans ?_ key
    rw [← c3]
    rfl

/-- **The information about a plan that is drawn evenly and the five axioms**: it meets the axioms
on changes that nobody steers, on two situations, one after the other, and on a lot that is seen; it
fails the other two on every scale, since it changes if a plan is written down twice.

The result is the conjunction of the verdicts. -/
theorem evenInfo_verdicts : AxiomUnsteered evenInfo ∧ AxiomOneAfterOther evenInfo ∧
    AxiomSeenLot evenInfo ∧ ∀ g : ℝ → ℝ, StrictMono g →
      ¬ AxiomMorePlans (fun S => g (evenInfo S)) ∧ ¬ AxiomLotLoss fun S => g (evenInfo S) := by
  obtain ⟨-, h1, h3, h4, -, -⟩ := bits_morePlans_needed
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  refine ⟨h1, h3, ⟨id, strictMono_id, h4⟩, fun g hg => ⟨fun H => ?_, ?_⟩⟩
  · have hL : twoAndOne.Ok := by
      rintro (i | i)
      exacts [(pickOne_ok Bool).1 true, (pickOne_ok Bool).1 i]
    have h := H Bool (fun _ => 1) (fun _ => 0) (pickOne Bool) twoAndOne (fun _ => one_pos)
      (fun _ => le_rfl) (pickOne_ok Bool).1 hL (Menu.Sub.within fun i => ⟨Sum.inr i, rfl⟩)
    refine absurd h (not_le.2 (hg ?_))
    exact evenInfo_twoAndOne.2.trans_eq evenInfo_freeChoice.symm
  · rintro ⟨c, -, H⟩
    have e1 : g (evenInfo ((sure 1 0).coin (sure 1 0)))
        = g (evenInfo ((sure 1 0).choice (sure 1 0))) - c := H _ _ o1 o1
    have e2 : g (evenInfo (sureTwice.coin (sure 1 0)))
        = g (evenInfo (sureTwice.choice (sure 1 0))) - c := H _ _ ok_sureTwice o1
    rw [evenInfo_const (o1.coin o1) fun _ _ => rfl, evenInfo_choices.1] at e1
    rw [evenInfo_const (ok_sureTwice.coin o1) fun _ _ => rfl, evenInfo_choices.2,
      ← evenInfo_twoAndOne.1] at e2
    have h := hg evenInfo_twoAndOne.2
    linarith

/-! ### The number of plans -/

/-- **The number of plans, in bits.**

* `S`: the situation

The result is a real, in bits. -/
noncomputable def planBits (S : Situation) : ℝ := Real.logb 2 (Nat.card S.menu.Opt)

/-- **The number of plans and the five axioms**: it meets the axiom on changes that nobody steers,
since these leave the plans as they are, and it fails the other four on every scale.

The result is the conjunction of the verdicts. -/
theorem planBits_verdicts : AxiomUnsteered planBits ∧ ∀ g : ℝ → ℝ, StrictMono g →
    ¬ AxiomMorePlans (fun S => g (planBits S)) ∧ ¬ AxiomOneAfterOther (fun S => g (planBits S)) ∧
      ¬ AxiomSeenLot (fun S => g (planBits S)) ∧ ¬ AxiomLotLoss fun S => g (planBits S) := by
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  have oF := ok_freeChoice Bool
  have l2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
  have l4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)]
  have b0 : planBits (sure 1 0) = 0 := by
    show Real.logb 2 (Nat.card Unit) = 0
    rw [Nat.card_unique, Nat.cast_one, Real.logb_one]
  have b1 : planBits (freeChoice Bool) = 1 := by
    show Real.logb 2 (Nat.card Bool) = 1
    rw [Nat.card_eq_fintype_card, Fintype.card_bool, l2]
  refine ⟨fun _ _ _ _ _ _ _ _ _ => le_rfl, fun g hg => ⟨fun H => ?_, fun H => ?_, ?_, ?_⟩⟩
  · -- the same plan, written down twice
    have h := H Unit (fun _ => 1) (fun _ => 0) sureTwice.menu (sure 1 0).menu (fun _ => one_pos)
      (fun _ => le_rfl) ok_sureTwice.menu o1.menu (Menu.Sub.within fun _ => ⟨(), rfl⟩)
    refine absurd h (not_le.2 (hg ?_))
    show Real.logb 2 (Nat.card Unit) < Real.logb 2 (Nat.card Bool)
    rw [Nat.card_unique, Nat.cast_one, Real.logb_one, Nat.card_eq_fintype_card, Fintype.card_bool,
      l2]
    exact one_pos
  · -- a free choice after a sure outcome, and after a coin
    have hC : (Menu.single fun _ : Bool => (1 : ℝ) / 2).Ok :=
      Menu.ok_single (fun _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num)
    have h1 : g (planBits ((sure 1 0).andThen (freeChoice Bool)))
        = g (planBits (sure 1 0)) + g (planBits (freeChoice Bool)) := H _ _ o1 oF
    have h2 : g (planBits ((bare (Menu.single fun _ : Bool => (1 : ℝ) / 2)).andThen
        (freeChoice Bool))) = g (planBits (bare (Menu.single fun _ : Bool => (1 : ℝ) / 2)))
          + g (planBits (freeChoice Bool)) := H _ _ (ok_bare hC) oF
    have e0 : planBits (bare (Menu.single fun _ : Bool => (1 : ℝ) / 2)) = planBits (sure 1 0) := rfl
    have e1 : planBits ((sure 1 0).andThen (freeChoice Bool)) = 1 := by
      show Real.logb 2 (Nat.card (Unit × (Unit → Bool))) = 1
      rw [Nat.card_eq_fintype_card, show Fintype.card (Unit × (Unit → Bool)) = 2 by simp, l2]
    have e2 : planBits ((bare (Menu.single fun _ : Bool => (1 : ℝ) / 2)).andThen
        (freeChoice Bool)) = 2 := by
      show Real.logb 2 (Nat.card (Unit × (Bool → Bool))) = 2
      rw [Nat.card_eq_fintype_card, show Fintype.card (Unit × (Bool → Bool)) = 4 by simp, l4]
    rw [e1] at h1
    rw [e2, e0, ← h1] at h2
    exact absurd (hg.injective h2) (by norm_num)
  · refine not_seenLot_of_ne oF ?_ hg.injective
    have e : planBits (lot (fun _ : Bool => (1 : ℝ) / 2) fun _ => freeChoice Bool) = 2 := by
      show Real.logb 2 (Nat.card (Bool → Bool)) = 2
      rw [Nat.card_eq_fintype_card, show Fintype.card (Bool → Bool) = 4 by simp, l4]
    rw [e, b1]
    norm_num
  · refine not_lotLoss_of_eq oF oF ?_ g
    show Real.logb 2 (Nat.card (Bool × Bool)) = Real.logb 2 (Nat.card (Bool ⊕ Bool))
    simp

end GoalFree

end SafeAgents
