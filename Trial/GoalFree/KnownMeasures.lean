import Trial.GoalFree.BitsNeededPlans
import Trial.GoalFree.CapacityOrders
import Trial.GoalFree.Needed

/-!
# Power without goals: known measures and the five axioms

Many measures of "how much a person can do" are in use that name no goal. This file, `KnownPlans`
and `KnownGoals` say for each of them which of the five axioms of `GoalFreeAxioms` it meets.

| Measure | Unsteered | More plans | One after other | Seen lot | Lot for choice |
|---|---|---|---|---|---|
| `power ζ r`, `ζ ≥ 1`, `r ≥ 0` | yes | yes | yes | yes | yes |
| `power ζ 0`, `0 < ζ < 1` | **no** | yes | yes | yes | yes |
| `greatestRate r` (the limit `ζ → ∞`) | yes | yes | yes | **no** | yes |
| `orderCapacity α`, `0 < α < ∞`; `α = 1` is `klyubin` | yes | yes | yes | yes | **no** |
| `outcomeEntropy`: the greatest entropy of the outcome | **no** | yes | yes | **no** | **no** |
| `reachBits`: `log₂` of the number of outcomes in reach | **no** | yes | yes | **no** | **no** |
| `evenEntropy`: entropy, if the plan is drawn evenly | **no** | **no** | yes | **no** | **no** |
| `evenInfo`: information about such a plan | yes | **no** | yes | yes | **no** |
| `planBits`: `log₂` of the number of plans | yes | **no** | **no** | **no** | **no** |
| `meanBest`: best chance, averaged over all goals | **no** | yes | **no** | yes | **no** |

A "no" is meant on every scale: the axiom fails for each strictly increasing function of the
measure, and in the last column also with the unit left open (`AxiomLotLoss`). Two of the axioms
only speak of the order, and the one on a lot that is seen brings a scale of its own
(`unsteered_scale_iff`, `morePlans_scale_iff`, `AxiomSeenLot.of_scale`). A "yes" is meant on the
scale of the definition. (The first row with `ζ = 1` and `r = 0`, volumes 1, is the maximal leakage
of information theory.)

**Why.** The two entropies of the outcome and the number of outcomes in reach give `log₂ n` to every
situation whose `n` outcomes are equally likely if the plan is drawn evenly (`TakesSpread`). So they
do not tell chance from choice: a fair coin counts as much as a free choice between two sure
outcomes, and three of the axioms fail (`TakesSpread.fails`).

**Main results.** `TakesSpread.fails`, `outcomeEntropy_verdicts`, `reachBits_verdicts`,
`not_lotLoss_scale_orderCapacity`. The first four rows are `goalFree_iff`, `unsteered_needed`,
`seenLot_needed` and `orderCapacity_shared` with the last of these theorems; the last four are in
`KnownPlans.lean` and `KnownGoals.lean`.

Definitions: `TakesSpread`, `outcomeEntropy`, `reachBits`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### The axioms and the scale -/

/-- the axiom on changes that nobody steers speaks of the order only.

* `X`: the measure (implicit)
* `g`: the change of the scale (implicit)
* `hg`: it is strictly increasing

The result is the equivalence. -/
theorem unsteered_scale_iff {X : Situation → ℝ} {g : ℝ → ℝ} (hg : StrictMono g) :
    AxiomUnsteered (fun S => g (X S)) ↔ AxiomUnsteered X :=
  ⟨fun H S Ω _ κ d h1 h2 h3 h4 => hg.le_iff_le.1 (H S Ω κ d h1 h2 h3 h4),
    fun H S Ω _ κ d h1 h2 h3 h4 => hg.le_iff_le.2 (H S Ω κ d h1 h2 h3 h4)⟩

/-- the axiom on further plans speaks of the order only.

* `X`: the measure (implicit)
* `g`: the change of the scale (implicit)
* `hg`: it is strictly increasing

The result is the equivalence. -/
theorem morePlans_scale_iff {X : Situation → ℝ} {g : ℝ → ℝ} (hg : StrictMono g) :
    AxiomMorePlans (fun S => g (X S)) ↔ AxiomMorePlans X :=
  ⟨fun H Ω _ v d M L h1 h2 h3 h4 h5 => hg.le_iff_le.1 (H Ω v d M L h1 h2 h3 h4 h5),
    fun H Ω _ v d M L h1 h2 h3 h4 h5 => hg.le_iff_le.2 (H Ω v d M L h1 h2 h3 h4 h5)⟩

/-- the axiom on a lot that is seen brings a scale of its own: if it holds for an increasing
function of a measure, it holds for the measure.

* `X`: the measure (implicit)
* `g`: the change of the scale (implicit)
* `hg`: it is strictly increasing
* `h`: the axiom on the new scale

The result is the axiom for the measure. -/
theorem AxiomSeenLot.of_scale {X : Situation → ℝ} {g : ℝ → ℝ} (hg : StrictMono g)
    (h : AxiomSeenLot fun S => g (X S)) : AxiomSeenLot X := by
  obtain ⟨φ, hφ, H⟩ := h
  exact ⟨fun x => φ (g x), hφ.comp hg, H⟩

/-- **where the other four axioms hold and options add up, a change of the scale does not help with
the fifth one**: if on some scale a lot in the place of a choice always costs the same, then so it
does on the scale of the measure. (The cost there is `1 − X (sure 2 0)`, since the lot leaves the
volumes as they are.)

* `X`: the measure (implicit)
* `g`: the change of the scale (implicit)
* `hg`: it is strictly increasing
* `hX`, `ha`: the axioms on the scale of the measure
* `h`: the axiom on the lot in the place of a choice, on the new scale

The result is the axiom, with the unit left open, for the measure. -/
theorem AxiomLotLoss.of_scale {X : Situation → ℝ} {g : ℝ → ℝ} (hg : StrictMono g)
    (hX : AxiomsShared X) (ha : AxiomOptionsAdd X) (h : AxiomLotLoss fun S => g (X S)) :
    AxiomLotLoss X := by
  obtain ⟨φ, hφ, H⟩ := hX.seenLot
  obtain ⟨c, hc, K⟩ := h
  have o1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
  have o2 : (sure 2 0).Ok := ok_sure two_pos le_rfl
  have oh : (sure (1 / 2) 0).Ok := ok_sure (by norm_num) le_rfl
  have two : ∀ S : Situation, S.Ok → X (S.coin S) = X S + X (sure 2 0) := fun S hS => by
    rw [coin_eq_lot hX hS hS, ← hX.oneAfterOther S _ hS o2]
    refine hφ.injective ?_
    have e := H Bool (fun _ => 1 / 2) (fun b => (cond b S S).andThen (sure 2 0))
      (fun _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num)
      (by rintro (_ | _) <;> exact hS.andThen o2)
    rw [Fintype.sum_bool] at e
    refine Eq.trans e ?_
    show 1 / 2 * φ (X (S.andThen (sure 2 0))) + 1 / 2 * φ (X (S.andThen (sure 2 0)))
      = φ (X (S.andThen (sure 2 0)))
    ring
  have up : ∀ S : Situation, S.Ok → X (S.choice S) = X S + 1 := fun S hS => by
    have e := ha S S hS hS
    rw [← two_mul, mul_comm, ← Real.rpow_add_one two_ne_zero] at e
    exact (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective e
  have half : X (sure (1 / 2) 0) = -X (sure 2 0) := by
    have e := sure_pow hX (a := 1 / 2) (by norm_num) 1
    norm_num at e
    rw [show X (sure 1 0) = 0 from sureWorld_of hX] at e
    norm_num
    linarith
  have key : ∀ U : Situation, U.Ok → g (X U + X (sure 2 0)) = g (X U + 1) - c := fun U hU => by
    have e := K U U hU hU
    simpa only [two U hU, up U hU] using e
  have lt : X (sure 2 0) < 1 := by
    have e := key _ o1
    rw [show X (sure 1 0) = 0 from sureWorld_of hX, zero_add, zero_add] at e
    exact hg.lt_iff_lt.1 (by linarith)
  refine ⟨1 - X (sure 2 0), sub_pos.2 lt, fun S T hS hT => ?_⟩
  have e := key _ ((hS.coin hT).andThen oh)
  rw [hX.oneAfterOther _ _ (hS.coin hT) oh, half, neg_add_cancel_right] at e
  have e1 : g (X (S.coin T)) = g (X (S.choice T)) - c := K S T hS hT
  have e2 := hg.injective (show g (X (S.choice T)) = g (X (S.coin T) + -X (sure 2 0) + 1) by
    linarith)
  linarith

/-- **the capacity of no order `0 < α < ∞` gives a fair lot in the place of a choice always the same
cost, on whatever scale it is written.** For `α = 1` this is Klyubin's empowerment.

* `α`: the order (implicit)
* `h0`: it is positive
* `g`: the change of the scale (implicit)
* `hg`: it is strictly increasing

The result is the negation of the axiom. -/
theorem not_lotLoss_scale_orderCapacity {α : ℝ} (h0 : 0 < α) {g : ℝ → ℝ} (hg : StrictMono g) :
    ¬ AxiomLotLoss fun S => g (orderCapacity α S.menu) := fun h =>
  not_lotLoss_orderCapacity h0 (AxiomLotLoss.of_scale (X := fun S => orderCapacity α S.menu) hg
    (orderCapacity_shared h0) (orderCapacity_options h0).optionsAdd h)

/-- **after a seen lot between a situation and itself a mean stays what it was**; a measure that
does not is a mean on no scale.

* `X`: the measure (implicit)
* `S`: the situation (implicit)
* `hS`: its laws hold
* `h`: the lot changes the value
* `g`: the change of the scale (implicit)
* `hg`: it is one-to-one

The result is the negation of the axiom for the measure on the new scale. -/
theorem not_seenLot_of_ne {X : Situation → ℝ} {S : Situation} (hS : S.Ok)
    (h : X (lot (fun _ : Bool => (1 : ℝ) / 2) fun _ => S) ≠ X S) {g : ℝ → ℝ}
    (hg : Function.Injective g) : ¬ AxiomSeenLot fun T => g (X T) := by
  rintro ⟨φ, hφ, H⟩
  refine h (hg (hφ.injective ?_))
  rw [H Bool (fun _ => 1 / 2) (fun _ => S) (fun _ => one_half_pos)
    (by rw [Fintype.sum_bool]; norm_num) fun _ => hS, Fintype.sum_bool]
  ring

/-- **a measure that gives a choice and the fair lot in its place the same value** does not meet the
axiom on the loss, on no scale and in no unit.

* `X`: the measure (implicit)
* `S`, `T`: the situations (implicit)
* `hS`, `hT`: their laws hold
* `h`: the two values are equal
* `g`: the change of the scale, any function

The result is the negation of the axiom for the measure on the new scale. -/
theorem not_lotLoss_of_eq {X : Situation → ℝ} {S T : Situation} (hS : S.Ok) (hT : T.Ok)
    (h : X (S.coin T) = X (S.choice T)) (g : ℝ → ℝ) : ¬ AxiomLotLoss fun U => g (X U) := by
  rintro ⟨c, hc, H⟩
  have h1 : g (X (S.coin T)) = g (X (S.choice T)) - c := H S T hS hT
  rw [h] at h1
  linarith

/-- an outcome that some plan can bring about has a positive greatest chance.

* `Ω`: the outcomes (implicit)
* `M`: the menu (implicit)
* `i`: the plan (implicit)
* `y`: the outcome (implicit)
* `h`: the plan can bring it about

The result is that the greatest chance is not 0. -/
theorem reach_ne_zero {Ω : Type} {M : Menu Ω} {i : M.Opt} {y : Ω} (h : 0 < M.law i y) :
    M.reach y ≠ 0 := (h.trans_le (M.le_reach y i)).ne'

/-! ### Measures that take chance for choice -/

/-- **The measure gives `log₂ n` whenever the `n` outcomes are equally likely** for a plan that is
drawn with equal chances. (So it takes chance for choice: whether the outcomes are equally likely
because the person chooses so, or by the luck of one plan, makes no difference.)

* `X`: the measure

The property quantifies over the situation `S` and over the chances `p` with which its plans are
drawn, all of them equal. The result is a proposition. -/
def TakesSpread (X : Situation → ℝ) : Prop := ∀ (S : Situation) (p : S.menu.Opt → ℝ), S.Ok →
  IsLaw p → (∀ i j, p i = p j) → (∀ y, play S.menu p y = 1 / (Nat.card S.Out : ℝ)) →
    X S = Real.logb 2 (Nat.card S.Out)

/-- with a single plan the law of the outcome is that of the plan.

* `Ω`: the outcomes (implicit)
* `q`: the law of the plan
* `y`: the outcome

The result is the equation. -/
theorem play_single {Ω : Type} (q : Ω → ℝ) (y : Ω) :
    play (Menu.single q) (fun _ => 1) y = q y :=
  (Fintype.sum_unique (ι := Unit) _).trans (one_mul _)

/-- a single plan is drawn for sure.

* `Ω`: the outcomes (implicit)
* `q`: the law of the plan

The result is that the chance 1 of the only plan is a law. -/
theorem isLaw_single {Ω : Type} (q : Ω → ℝ) : IsLaw fun _ : (Menu.single q).Opt => (1 : ℝ) :=
  ⟨fun _ => zero_le_one, Fintype.sum_unique (ι := Unit) _⟩

/-- the value where two outcomes are equally likely for a plan that is drawn evenly.

* `X`: the measure (implicit)
* `h`: it takes chance for choice
* `S`: the situation (implicit)
* `hS`: its laws hold
* `c`: it has two outcomes
* `p`: the chances of the plans (implicit)
* `hp`: they are a law
* `he`: they are all equal
* `hy`: both outcomes are equally likely

The result is that the value is one bit. -/
theorem TakesSpread.two {X : Situation → ℝ} (h : TakesSpread X) {S : Situation} (hS : S.Ok)
    (c : Nat.card S.Out = 2) {p : S.menu.Opt → ℝ} (hp : IsLaw p) (he : ∀ i j, p i = p j)
    (hy : ∀ y, play S.menu p y = 1 / 2) : X S = 1 := by
  rw [h S p hS hp he (by rw [c, Nat.cast_ofNat]; exact hy), c, Nat.cast_ofNat,
    Real.logb_self_eq_one one_lt_two]

/-- **A measure that takes chance for choice fails three of the five axioms, on every scale**: a
change of the outcome that nobody steers raises it, a lot that is seen raises it even if both
results are alike, and a fair lot in the place of a choice costs nothing.

* `X`: the measure (implicit)
* `h`: it has the property
* `g`: the change of the scale (implicit)
* `hg`: it is strictly increasing

The result is the conjunction of the three negations, for the measure on the new scale. -/
theorem TakesSpread.fails {X : Situation → ℝ} (h : TakesSpread X) {g : ℝ → ℝ} (hg : StrictMono g) :
    ¬ AxiomUnsteered (fun S => g (X S)) ∧ ¬ AxiomSeenLot (fun S => g (X S)) ∧
      ¬ AxiomLotLoss fun S => g (X S) := by
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  have sum2 : ∑ _b : Bool, (1 : ℝ) / 2 = 1 := by rw [Fintype.sum_bool]; norm_num
  -- one sure outcome
  have hs : X (sure 1 0) = 0 := by
    have c : Nat.card (sure 1 0).Out = 1 := Nat.card_unique (α := Unit)
    rw [h (sure 1 0) (fun _ => 1) o1 (isLaw_single _) (fun _ _ => rfl) fun y => by
      rw [c, Nat.cast_one, div_one]; exact play_single _ y, c, Nat.cast_one, Real.logb_one]
  refine ⟨fun H => ?_, not_seenLot_of_ne o1 ?_ hg.injective, not_lotLoss_of_eq o1 o1 ?_ g⟩
  · -- one sure outcome is spread over two
    have ch : IsChannel fun (_ : (sure 1 0).Out) (_ : Bool) => (1 : ℝ) / 2 :=
      ⟨fun _ _ => one_half_pos.le, fun _ => sum2⟩
    have h1 := H (sure 1 0) Bool (fun _ _ => 1 / 2) (fun _ => 0) o1 ch
      (fun _ => ⟨(), one_half_pos.ne'⟩) fun _ _ _ => le_rfl
    have h2 : X ((sure 1 0).noise (fun _ (_ : Bool) => (1 : ℝ) / 2) fun _ => 0) = 1 :=
      h.two (o1.noise ch (fun _ => ⟨(), one_half_pos.ne'⟩) fun _ _ _ => le_rfl)
        (show Nat.card Bool = 2 by simp) (p := fun _ => 1) (isLaw_single fun _ : Unit => (1 : ℝ))
        (fun _ _ => rfl) fun y => by
          show ∑ _i : Unit, (1 : ℝ) * ∑ _y : Unit, (1 : ℝ) * (1 / 2) = 1 / 2
          simp
    refine absurd h1 (not_le.2 (hg ?_))
    rw [hs, h2]
    exact one_pos
  · -- a lot between two sure outcomes that is seen
    have h2 : X (lot (fun _ : Bool => (1 : ℝ) / 2) fun _ => sure 1 0) = 1 :=
      h.two (ok_lot (fun _ => one_half_pos) sum2 fun _ => o1)
        (show Nat.card (Σ _ : Bool, Unit) = 2 by simp) (p := fun _ => 1)
        ⟨fun _ => zero_le_one, Fintype.sum_unique (ι := Bool → Unit) _⟩ (fun _ _ => rfl) fun y =>
          (Fintype.sum_unique (ι := Bool → Unit) _).trans (by
            show (1 : ℝ) * (1 / 2 * 1) = 1 / 2
            norm_num)
    rw [hs, h2]
    exact one_ne_zero
  · -- two sure outcomes: a fair coin, and a free choice
    have h2 : X ((sure 1 0).coin (sure 1 0)) = 1 :=
      h.two (o1.coin o1) (show Nat.card (Unit ⊕ Unit) = 2 by simp) (p := fun _ => 1)
        ⟨fun _ => zero_le_one, by
          show ∑ _i : Unit × Unit, (1 : ℝ) = 1
          simp⟩ (fun _ _ => rfl) fun y => by
          rcases y with _ | _
          · show ∑ _i : Unit × Unit, (1 : ℝ) * (1 / 2) = 1 / 2
            simp
          · show ∑ _i : Unit × Unit, (1 : ℝ) * (1 / 2) = 1 / 2
            simp
    have h3 : X ((sure 1 0).choice (sure 1 0)) = 1 :=
      h.two (o1.choice o1) (show Nat.card (Unit ⊕ Unit) = 2 by simp) (p := fun _ => 1 / 2)
        ⟨fun _ => one_half_pos.le, by
          show ∑ _i : Unit ⊕ Unit, (1 : ℝ) / 2 = 1
          rw [Fintype.sum_sum_type]
          norm_num⟩ (fun _ _ => rfl) fun y => by
          refine (Fintype.sum_sum_type (α₁ := Unit) (α₂ := Unit) _).trans ?_
          rw [Fintype.sum_unique, Fintype.sum_unique]
          rcases y with _ | _
          · show (1 : ℝ) / 2 * 1 + 1 / 2 * 0 = 1 / 2
            norm_num
          · show (1 : ℝ) / 2 * 0 + 1 / 2 * 1 = 1 / 2
            norm_num
    rw [h2, h3]

/-! ### The greatest entropy of the outcome -/

/-- **The greatest entropy of the outcome**, over all ways to draw the plan at random.

* `S`: the situation

The result is a real, in bits. -/
noncomputable def outcomeEntropy (S : Situation) : ℝ :=
  ⨆ p : {p : S.menu.Opt → ℝ // IsLaw p}, bitsEntropy (play S.menu p.1)

/-- **the entropy of the outcome has two parts**: what the outcome tells of the plan, and what the
plan leaves to chance.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit)
* `hM`: its laws are probability laws
* `p`: the chances of the plans (implicit)
* `hp`: they are a law

The result is the equation. -/
theorem info_add_entropy {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ}
    (hp : IsLaw p) :
    info M p + ∑ i, p i * bitsEntropy (M.law i) = bitsEntropy (play M p) := by
  have h : ∀ i, p i * relEnt (M.law i) (play M p) + p i * bitsEntropy (M.law i)
      = -∑ y, p i * M.law i y * Real.logb 2 (play M p y) := fun i => by
    rcases eq_or_ne (p i) 0 with h0 | h0
    · simp only [h0, zero_mul, add_zero, Finset.sum_const_zero, neg_zero]
    · have e : ∀ y, M.law i y * Real.logb 2 (M.law i y / play M p y)
          + -(M.law i y * Real.logb 2 (M.law i y)) = -(M.law i y * Real.logb 2 (play M p y)) :=
        fun y => by
          rcases eq_or_ne (M.law i y) 0 with h1 | h1
          · simp only [h1, zero_mul, neg_zero, add_zero]
          · rw [Real.logb_div h1 fun h2 => h1 (play_covers hM hp.1 h0 y h2)]
            ring
      rw [← mul_add, relEnt, bitsEntropy, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun y _ => e y, Finset.sum_neg_distrib, mul_neg, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm)
  rw [info, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_neg_distrib, Finset.sum_comm, bitsEntropy]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm)

/-- **the greatest entropy of the outcome is the version `E^0`** of the entropy-regularised form of
Klyubin's empowerment: what a plan leaves to chance is not charged but paid.

* `S`: the situation (implicit)
* `hS`: its laws hold

The result is the equation. -/
theorem outcomeEntropy_eq {S : Situation} (hS : S.Ok) :
    outcomeEntropy S = regKlyubinEmpowerment 0 S.menu :=
  iSup_congr fun p => by
    rw [← info_add_entropy hS.menu p.2]
    ring

/-- the entropy of a law whose `n` chances are equal is `log₂ n`.

* `[Fintype Ω]`: `Ω` is finite
* `[Nonempty Ω]`: there is an outcome
* `Ω`: the outcomes, finitely many

The result is the equation. -/
theorem bitsEntropy_even (Ω : Type) [Fintype Ω] [Nonempty Ω] :
    bitsEntropy (fun _ : Ω => 1 / (Nat.card Ω : ℝ)) = Real.logb 2 (Nat.card Ω) := by
  have n0 : (Nat.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [bitsEntropy, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel n0, one_mul, one_div, Real.logb_inv, neg_neg]

/-- the greatest entropy of the outcome takes chance for choice.

The result is the property. -/
theorem takesSpread_outcomeEntropy : TakesSpread outcomeEntropy := fun S p hS hp _ hy => by
  obtain ⟨p0⟩ := exists_law S.menu
  have ne : Nonempty S.Out := nonempty_out hS.menu
  have le : ∀ q : {q : S.menu.Opt → ℝ // IsLaw q},
      bitsEntropy (play S.menu q.1) ≤ Real.logb 2 (Nat.card S.Out) := fun q => by
    rw [Nat.card_eq_fintype_card]
    exact bitsEntropy_le (play_law hS.menu q.2)
  have : Nonempty {q : S.menu.Opt → ℝ // IsLaw q} := ⟨p0⟩
  refine le_antisymm (ciSup_le le) ?_
  refine le_trans (le_of_eq ?_) (le_ciSup ⟨_, Set.forall_mem_range.2 le⟩ ⟨p, hp⟩)
  show Real.logb 2 (Nat.card S.Out) = bitsEntropy (play S.menu p)
  rw [funext hy, bitsEntropy_even]

/-- **The greatest entropy of the outcome and the five axioms**: it meets the axioms on further
plans and on two situations, one after the other; it fails the other three on every scale.

The result is the conjunction of the verdicts. -/
theorem outcomeEntropy_verdicts : AxiomMorePlans outcomeEntropy ∧
    AxiomOneAfterOther outcomeEntropy ∧ ∀ g : ℝ → ℝ, StrictMono g →
      ¬ AxiomUnsteered (fun S => g (outcomeEntropy S)) ∧
        ¬ AxiomSeenLot (fun S => g (outcomeEntropy S)) ∧
          ¬ AxiomLotLoss fun S => g (outcomeEntropy S) := by
  refine ⟨fun Ω _ v d M L hv hd hM hL h => ?_, fun S T hS hT => ?_,
    fun g hg => takesSpread_outcomeEntropy.fails hg⟩
  · have hS : (⟨Ω, M, v, d⟩ : Situation).Ok := ⟨hM, hv, hd⟩
    have hT : (⟨Ω, L, v, d⟩ : Situation).Ok := ⟨hL, hv, hd⟩
    rw [outcomeEntropy_eq hS, outcomeEntropy_eq hT, regKlyubinEmpowerment_eq,
      regKlyubinEmpowerment_eq]
    exact regKlyubin_morePlans le_rfl 0 Ω (fun _ => 1) (fun _ => 0) M L (fun _ => one_pos)
      (fun _ => le_rfl) hM hL h
  · rw [outcomeEntropy_eq (hS.andThen hT), outcomeEntropy_eq hS, outcomeEntropy_eq hT]
    exact menuVersion_andThen 0 hS hT

/-! ### The number of outcomes in reach -/

/-- **The number of outcomes in reach, in bits**: `log₂` of the number of outcomes that some plan
brings about with a positive chance.

* `S`: the situation

The result is a real, in bits. -/
noncomputable def reachBits (S : Situation) : ℝ :=
  Real.logb 2 (Nat.card {y : S.Out // S.menu.reach y ≠ 0})

/-- some outcome is in reach.

* `S`: the situation (implicit)
* `hS`: its laws hold

The result is that the number of outcomes in reach is positive. -/
theorem card_reached_pos {S : Situation} (hS : S.Ok) :
    0 < Nat.card {y : S.Out // S.menu.reach y ≠ 0} := by
  let i : S.menu.Opt := Classical.arbitrary _
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((hS.menu i).2.trans_ne one_ne_zero)
  have : Nonempty {y : S.Out // S.menu.reach y ≠ 0} :=
    ⟨⟨y, reach_ne_zero (lt_of_le_of_ne ((hS.menu i).1 y) hy.symm)⟩⟩
  exact Nat.card_pos

/-- the number of outcomes in reach takes chance for choice.

The result is the property. -/
theorem takesSpread_reachBits : TakesSpread reachBits := fun S p hS hp _ hy => by
  have ne : Nonempty S.Out := nonempty_out hS.menu
  have h : ∀ y, S.menu.reach y ≠ 0 := fun y h0 => by
    have h1 : play S.menu p y = 0 := Finset.sum_eq_zero fun i _ => by
      rw [le_antisymm ((S.menu.le_reach y i).trans h0.le) ((hS.menu i).1 y), mul_zero]
    rw [hy y] at h1
    exact (one_div_pos.2 (Nat.cast_pos.2 Nat.card_pos)).ne' h1
  rw [reachBits, Nat.card_congr (Equiv.subtypeUnivEquiv h)]

/-- **The number of outcomes in reach and the five axioms**: it meets the axioms on further plans
and on two situations, one after the other; it fails the other three on every scale.

The result is the conjunction of the verdicts. -/
theorem reachBits_verdicts : AxiomMorePlans reachBits ∧ AxiomOneAfterOther reachBits ∧
    ∀ g : ℝ → ℝ, StrictMono g → ¬ AxiomUnsteered (fun S => g (reachBits S)) ∧
      ¬ AxiomSeenLot (fun S => g (reachBits S)) ∧ ¬ AxiomLotLoss fun S => g (reachBits S) := by
  refine ⟨fun Ω _ v d M L hv hd hM hL h => ?_, fun S T hS hT => ?_,
    fun g hg => takesSpread_reachBits.fails hg⟩
  · have hS : (⟨Ω, M, v, d⟩ : Situation).Ok := ⟨hM, hv, hd⟩
    refine Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 (card_reached_pos hS))
      (Nat.cast_le.2 (Nat.card_le_card_of_injective
        (fun y : {y : Ω // M.reach y ≠ 0} => (⟨y.1, fun h0 => y.2 (le_antisymm
          ((reach_within_le h y.1).trans h0.le) (Menu.reach_nonneg hM y.1))⟩ :
            {y : Ω // L.reach y ≠ 0})) fun a b hab => Subtype.ext (congrArg (·.1) hab)))
  · have e : Nat.card {z : (S.andThen T).Out // (S.andThen T).menu.reach z ≠ 0}
        = Nat.card {y : S.Out // S.menu.reach y ≠ 0}
          * Nat.card {y : T.Out // T.menu.reach y ≠ 0} := by
      rw [← Nat.card_prod]
      refine Nat.card_congr ((Equiv.subtypeEquivRight fun z => ?_).trans
        (Equiv.subtypeProdEquivProd (p := fun y => S.menu.reach y ≠ 0)
          (q := fun z => T.menu.reach z ≠ 0)))
      rw [show (S.andThen T).menu.reach z = _ from reach_andThen hS hT z.1 z.2]
      exact mul_ne_zero_iff
    rw [reachBits, e, Nat.cast_mul, Real.logb_mul (Nat.cast_pos.2 (card_reached_pos hS)).ne'
      (Nat.cast_pos.2 (card_reached_pos hT)).ne']
    rfl

end GoalFree

end SafeAgents
