import Trial.GoalFree.CommonLot
import Trial.Power.WholeMetricNumbers

/-!
# Trial: the complete metric without goals

Definitions for review (plan rule 37), and theorems: from the outlooks of all persons to long-term
power.

* `Future`: what may come: in each state a group, how long the state lasts, and with which chance
  which state follows; at an end, a given long-term power.
* `CompleteAxioms`: the axioms on several persons and "no compensation", the list `GoalFreeAxioms`
  for one human alone, and the axioms on the rule for one move with a free unit
  (`WholeLow.LowAxiomsUnit`). None of them names a goal.
* **`complete_iff`**: they hold exactly for the metric of the published note: `I = power ζ r`,
  `P = −(1/ξ) log₂ ∑ w 2^(−ξ I)`, and
  `2^(−η L) = E[κ (1 − e^(−ω D)) 2^(−η P) + e^(−ω D) 2^(−η L')]`. `complete_numbers`: the six
  numbers `ξ`, `ζ`, `r`, `η`, `ω`, `κ` are determined.
* `Future.long_eq`: on a whole future the metric is `−(1/η) log₂` of the solution of that recursion.
* `lot_long_lt`: of two players for equally many humans one will have the better of two situations.
  If this is decided only after some time, by a fair lot, long-term power is larger than if it is
  decided now, although nothing differs from the draw on.

**Status**: definitions, for review; theorems proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

namespace GoalFree

open WholeAgg WholeLow

variable {X : Situation → ℝ} {Φ : Multiset (ℝ × Situation) → ℝ} {R : MoveRule ℝ}

/-! ### Futures -/

/-- **What may come, for a group of persons.** -/
inductive Future : Type 1
  /-- an end, with the long-term power `x` -/
  | stop (x : ℝ) : Future
  /-- one state.

  * `m`: the group: how many humans each player stands for, and the situation of these humans
  * `K`: what can come next, with `[Fintype K]`: finitely many cases
  * `q`: their chances
  * `d`: how long the state lasts in each case
  * `next`: how it goes on in each case -/
  | move (m : Multiset (ℝ × Situation)) (K : Type) [Fintype K] (q d : K → ℝ)
      (next : K → Future) : Future

/-- the law of the wait and of a later value.

* `K`: the cases, a finite type (implicit)
* `q`: their chances
* `d`: the waits
* `x`: the later values

The result is a law on pairs (wait, later value). -/
noncomputable def moveLaw {K : Type} [Fintype K] (q d x : K → ℝ) : Meas ℝ (ℝ × ℝ) :=
  ∑ k, q k • Meas.pure (d k, x k)

namespace Future

/-- **A sound future**: in each state there is a group, the chances form a law, and no wait is
negative.

* the argument: the future

The result is a proposition. -/
def Ok : Future → Prop
  | stop _ => True
  | @move m _ _ q d next => IsPeople m ∧ ((∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1) ∧ (∀ k, 0 ≤ d k) ∧
      ∀ k, (next k).Ok

/-- **Long-term power**, for a value of groups and a rule for one move.

* `Φ`: the value of a group
* `R`: the rule: the long-term power of a state, from its present power and the law of the wait and
  of the later long-term power
* the last argument: the future

The result is a real number. -/
noncomputable def long (Φ : Multiset (ℝ × Situation) → ℝ) (R : MoveRule ℝ) : Future → ℝ
  | stop x => x
  | @move m _ _ q d next => R (Φ m) (moveLaw q d fun k => (next k).long Φ R)

/-- **The lack of long-term power** of the published note, as a recursion:
`W = E[κ (1 − e^(−ω D)) 2^(−η P) + e^(−ω D) W']`, and `W = 2^(−η x)` at an end.

* `η`: the exponent
* `ω`: the rate
* `κ`: the unit
* `P`: the power of a group
* the last argument: the future

The result is a real number. -/
noncomputable def lack (η ω κ : ℝ) (P : Multiset (ℝ × Situation) → ℝ) : Future → ℝ
  | stop x => lowOf η x
  | @move m _ _ q d next => ∑ k, q k *
      (κ * (1 - discExp ω (d k)) * lowOf η (P m) + discExp ω (d k) * (next k).lack η ω κ P)

end Future

/-! ### Laws with finitely many cases -/

/-- the expectation under the law of a move.

* `K`, `q`, `d`, `x`: the cases, their chances, waits and later values (`K` implicit)
* `f`: the function

The result is the equation. -/
theorem expect_moveLaw {K : Type} [Fintype K] (q d x : K → ℝ) (f : ℝ × ℝ → ℝ) :
    Meas.expect (moveLaw q d x) f = ∑ k, q k * f (d k, x k) := by
  classical
  rw [moveLaw]
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Meas.expect_zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Meas.expect_add, Meas.expect_smul,
      Meas.expect_pure, ih, smul_eq_mul]

/-- the law of a move is one, for chances that form a law and waits that are not negative.

* `K`, `q`, `d`, `x`: the cases, their chances, waits and later values (implicit)
* `h0`, `h1`: the chances are not negative and sum to 1
* `hd`: no wait is negative

The result is `IsMoveLaw (moveLaw q d x)`. -/
theorem isMoveLaw_moveLaw {K : Type} [Fintype K] {q d : K → ℝ} (x : K → ℝ) (h0 : ∀ k, 0 ≤ q k)
    (h1 : ∑ k, q k = 1) (hd : ∀ k, 0 ≤ d k) : IsMoveLaw (moveLaw q d x) := by
  classical
  refine ⟨⟨fun b => ?_, ?_⟩, fun b hb => ?_⟩
  · rw [moveLaw, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun k _ => by
      rw [Finsupp.smul_apply]
      exact smul_nonneg (h0 k) ((Meas.isProb_pure _).1 b)
  · rw [Meas.mass_eq_expect, expect_moveLaw]
    simp only [mul_one]
    exact h1
  · obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [← Finsupp.finsetSum_apply]; exact Finsupp.mem_support_iff.1 hb :
        ∑ k, (q k • (Meas.pure (d k, x k) : Meas ℝ (ℝ × ℝ))) b ≠ 0)
    have e : (d k, x k) = b := by
      by_contra hne
      refine hk ?_
      rw [Finsupp.smul_apply, Meas.pure, Finsupp.single_eq_of_ne' hne, smul_zero]
    rw [← e]
    exact hd k

/-! ### The characterisation -/

/-- **The axioms on the complete metric**, none of which names a goal.

* `Φ`: the value of a group
* `R`: the rule for one move, which gives long-term power

The result is a proposition, the conjunction of the fields. -/
structure CompleteAxioms (Φ : Multiset (ℝ × Situation) → ℝ) (R : MoveRule ℝ) : Prop where
  /-- for one human alone: the list for the individual metric -/
  one : GoalFreeAxioms (alone Φ)
  /-- several persons -/
  people : PeopleAxioms Φ
  /-- no compensation between persons -/
  noComp : AxiomPeopleNoComp Φ
  /-- power over time -/
  time : LowAxiomsUnit R

/-- **The complete metric of the published note, characterised without goals.**

* `Φ`: the value of a group
* `R`: the rule for one move

The result is the equivalence: the axioms hold exactly if there are numbers `ξ > 0`, `ζ ≥ 1`,
`r ≥ 0`, `η > 0`, `ω > 0` and `κ > 0` such that `Φ` is the power of all of the note and `R` its rule
for long-term power. -/
theorem complete_iff (Φ : Multiset (ℝ × Situation) → ℝ) (R : MoveRule ℝ) :
    CompleteAxioms Φ R ↔ ∃ ξ ζ r η ω κ : ℝ, (0 < ξ ∧ 1 ≤ ζ ∧ 0 ≤ r) ∧ (0 < η ∧ 0 < ω ∧ 0 < κ) ∧
      (∀ m, IsPeople m → Φ m = peoplePower ξ (power ζ r) m) ∧
      ∀ (p : ℝ) (lam : Meas ℝ (ℝ × ℝ)), IsMoveLaw lam →
        R p lam = lowRuleUnit η κ (discExp ω) p lam := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨ξ, ζ, r, hξ, hζ, hr, e⟩ := (people_iff Φ).1 ⟨h2, h3, h1⟩
    obtain ⟨η, κ, a, hη, hκ, ha, e'⟩ := (lowAxiomsUnit_iff ⟨1, one_pos⟩ R).1 h4
    obtain ⟨γ, g0, g1, eγ⟩ := isDisc_real ha
    have hω : 0 < -Real.log γ := neg_pos.2 (Real.log_neg g0 g1)
    refine ⟨ξ, ζ, r, η, -Real.log γ, κ, ⟨hξ, hζ, hr⟩, ⟨hη, hω, hκ⟩, e, fun p lam hlam => ?_⟩
    rw [e' p lam hlam, lowRuleUnit, lowRuleUnit]
    refine congrArg (levelL η) (Meas.expect_congr fun b hb => ?_)
    have : a b.1 = discExp (-Real.log γ) b.1 := by
      rw [eγ _ (hlam.wait_nonneg b hb), discExp, neg_mul, neg_neg, Real.rpow_def_of_pos g0]
    rw [this]
  · rintro ⟨ξ, ζ, r, η, ω, κ, ⟨hξ, hζ, hr⟩, ⟨hη, hω, hκ⟩, e, e'⟩
    obtain ⟨h2, h3, h1⟩ := (people_iff Φ).2 ⟨ξ, ζ, r, hξ, hζ, hr, e⟩
    exact ⟨h1, h2, h3, (lowAxiomsUnit_iff ⟨1, one_pos⟩ R).2
      ⟨η, κ, discExp ω, hη, hκ, isDisc_exp hω, e'⟩⟩

/-- **The values determine the six numbers.**

* `ξ`, `ζ`, `r`, `η`, `ω`, `κ` and `ξ'`, `ζ'`, `r'`, `η'`, `ω'`, `κ'`: the numbers (implicit), each
  with its condition
* `h`: the two powers of all agree on all groups
* `h'`: the two rules agree on all laws of a move

The result is the equality of the numbers. -/
theorem complete_numbers {ξ ζ r η ω κ ξ' ζ' r' η' ω' κ' : ℝ} (hξ : 0 < ξ) (hζ : 1 ≤ ζ)
    (hr : 0 ≤ r) (hη : 0 < η) (hω : 0 < ω) (hκ : 0 < κ) (hξ' : 0 < ξ') (hζ' : 1 ≤ ζ')
    (hr' : 0 ≤ r') (hη' : 0 < η') (hω' : 0 < ω') (hκ' : 0 < κ')
    (h : ∀ m, IsPeople m → peoplePower ξ (power ζ r) m = peoplePower ξ' (power ζ' r') m)
    (h' : ∀ (p : ℝ) (lam : Meas ℝ (ℝ × ℝ)), IsMoveLaw lam →
      lowRuleUnit η κ (discExp ω) p lam = lowRuleUnit η' κ' (discExp ω') p lam) :
    (ξ = ξ' ∧ ζ = ζ' ∧ r = r') ∧ η = η' ∧ ω = ω' ∧ κ = κ' := by
  refine ⟨people_numbers hξ hζ hr hξ' hζ' hr' h, ?_⟩
  obtain ⟨e1, e2, e3⟩ := WholeMetric.lowRule_numbers (c := 0 + levelL η κ) (c' := 0 + levelL η' κ')
    hη hη' hω hω' fun lam hlam => by
      rw [← lowRuleUnit_eq hη.ne' hκ, ← lowRuleUnit_eq hη'.ne' hκ']
      exact h' 0 lam hlam
  subst e1
  rw [zero_add, zero_add] at e3
  refine ⟨rfl, e2, ?_⟩
  rw [← lowOf_levelL hη.ne' hκ, e3, lowOf_levelL hη.ne' hκ']

/-- **On a whole future** the metric is `−(1/η) log₂` of the solution of the note's recursion.

* `Φ`, `R`: the value of a group and the rule for one move (implicit)
* `P`: the power of a group (implicit), with `hΦ`: on groups `Φ` is `P`
* `η`, `ω`, `κ`: the exponent, the rate and the unit (implicit), with `hη`, `hω`, `hκ`: positive
* `hR`: on the laws of a move the rule is the note's

The result: for each sound future the lack of long-term power is positive, and long-term power is
its level. -/
theorem Future.long_eq {P : Multiset (ℝ × Situation) → ℝ} (hΦ : ∀ m, IsPeople m → Φ m = P m)
    {η ω κ : ℝ} (hη : 0 < η) (hω : 0 < ω) (hκ : 0 < κ)
    (hR : ∀ (p : ℝ) (lam : Meas ℝ (ℝ × ℝ)), IsMoveLaw lam →
      R p lam = lowRuleUnit η κ (discExp ω) p lam) :
    ∀ F : Future, F.Ok → 0 < F.lack η ω κ P ∧ F.long Φ R = levelL η (F.lack η ω κ P)
  | stop x, _ => ⟨lowOf_pos η x, (levelL_lowOf hη.ne' x).symm⟩
  | @move m K _ q d next, h => by
    obtain ⟨hm, ⟨h0, h1⟩, hd, hn⟩ := h
    have ih := fun k => long_eq hΦ hη hω hκ hR (next k) (hn k)
    have disc : ∀ k, 0 < discExp ω (d k) ∧ discExp ω (d k) ≤ 1 := fun k =>
      ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hω.le (hd k)))⟩
    constructor
    · rw [lack]
      obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, 0 < q k := by
        refine Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ)) ?_
        rw [Finset.sum_const_zero, h1]
        exact one_pos
      have pos : ∀ j, 0 < κ * (1 - discExp ω (d j)) * lowOf η (P m) +
          discExp ω (d j) * (next j).lack η ω κ P := fun j =>
        add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hκ.le (sub_nonneg.2 (disc j).2))
          (lowOf_pos η _).le) (mul_pos (disc j).1 (ih j).1)
      exact Finset.sum_pos' (fun j _ => mul_nonneg (h0 j) (pos j).le)
        ⟨k, Finset.mem_univ k, mul_pos hk (pos k)⟩
    · rw [long, hR _ _ (isMoveLaw_moveLaw _ h0 h1 hd), lowRuleUnit, expect_moveLaw, lack, hΦ m hm]
      refine congrArg (levelL η) (Finset.sum_congr rfl fun k _ => ?_)
      show q k * (κ * (1 - discExp ω (d k)) * lowOf η (P m) +
        discExp ω (d k) * lowOf η ((next k).long Φ R)) = _
      rw [(ih k).2, lowOf_levelL hη.ne' (ih k).1]

/-! ### Who gets the better situation, over time -/

/-- **To leave open for some time who gets the better situation is worth more in the long run.** The
state lasts for the time `d`, and after it the long-term power is `x`, whoever has got the better
situation. If the state is the one before a fair lot, its long-term power is larger than if it is
decided already.

* `R`: the rule for one move (implicit), with `hR`: the axioms on power over time
* `ξ`: the exponent (implicit), with `hξ`: positive
* `X`: the metric for one human (implicit), with `hg`: no gain on average by drawing a lot
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: sound, `hne`: their powers differ
* `w`: the number of humans of each of the two players (implicit), with `hw`: positive
* `d`: the time (implicit), with `hd`: positive
* `x`: the long-term power after it

The result is the strict inequality. -/
theorem lot_long_lt (hR : LowAxiomsUnit R) {ξ : ℝ} (hξ : 0 < ξ) (hg : AxiomLotNoGain X)
    {S T : Situation} (hS : S.Ok) (hT : T.Ok) (hne : X S ≠ X T) {w : ℝ} (hw : 0 < w) {d : ℝ}
    (hd : 0 < d) (x : ℝ) :
    valueSure R (peoplePower ξ X {(w, S), (w, T)}) d x <
      valueSure R (peoplePower ξ X {(w, lot (fun _ : Bool => 1 / 2) fun b => cond b S T),
        (w, lot (fun _ : Bool => 1 / 2) fun b => cond b T S)}) d x :=
  hR.monoPower _ _ d x (lot_for_the_better hξ hg hS hT hne hw) hd

end GoalFree

end SafeAgents
