import Trial.Power.WholeLowRivalsB

/-!
# Trial: the axioms on long-term power are independent of each other

The axioms (L1) to (L6) of `WholeLowRule.lean` have ten clauses (`LowClause`, `WholeLowGen.lean`).
For each of them there is a rule for one move, with real waits, that meets exactly the other nine
(`exists_onlyFails`), and a long-term power on hierarchies with that rule
(`exists_long_onlyFails`). So no clause follows from the others, and in particular none of the six
axioms.

Nine of the ten rules are in `WholeLowRivals.lean`, `WholeLowWorstRule.lean` and
`WholeLowRivalsB.lean`. The tenth is here (`twoExpRule`): the exponent 1 over time and the exponent
2 over chance. It fails the clause that chance may be resolved after the wait
(`onlyFails_chanceAfter`), the one that ties the two exponents together.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

/-- **Exponent 1 over time and exponent 2 over chance**: each branch has the value `W` that the
note's rule with `η = 1` gives it, and the branches are averaged through `2^(−2 W)`.

* `p`: the present power
* `lam`: the law of the wait and the later value

The result is `−½ log₂ E 2^(−2 W(p, D, x))`. -/
noncomputable def twoExpRule : MoveRule ℝ := fun p lam =>
  levelL 2 (Meas.expect lam fun m => lowOf 2 (valueSure (lowRule 1 expDisc) p m.1 m.2))

/-- the defining equation of the rule.

* `p`: the present power
* `lam`: the law (implicit)
* `hlam`: it is the law of a move

The result is `2^(−2 R) = E 2^(−2 W)`. -/
theorem lowOf_twoExpRule (p : ℝ) {lam : Meas ℝ (ℝ × ℝ)} (hlam : IsMoveLaw lam) :
    lowOf 2 (twoExpRule p lam) =
      Meas.expect lam fun m => lowOf 2 (valueSure (lowRule 1 expDisc) p m.1 m.2) :=
  lowOf_levelL two_ne_zero (expect_pos_on hlam.prob fun _ _ => lowOf_pos 2 _)

/-- a sure move has the value of the note's rule.

* `p`: the present power
* `d`: the wait
* `x`: the later value

The result is that the two values agree. -/
theorem twoExpRule_sure (p d x : ℝ) :
    valueSure twoExpRule p d x = valueSure (lowRule 1 expDisc) p d x := by
  rw [valueSure, twoExpRule, Meas.expect_pure, levelL_lowOf two_ne_zero]

/-- a chance move without a wait is averaged with the exponent 2.

* `p`: the present power
* `μ`: the law of the later value (implicit)
* `hμ`: it is a probability

The result is `2^(−2 R) = E 2^(−2 x)`. -/
theorem lowOf_twoExp_chance (p : ℝ) {μ : Meas ℝ ℝ} (hμ : μ.IsProb) :
    lowOf 2 (valueChance twoExpRule p μ) = μ.expect (lowOf 2) := by
  have h := noteRule_holds
  rw [valueChance, lowOf_twoExpRule p (isMoveLaw_afterWait le_rfl hμ), afterWait, Meas.expect_map]
  exact Meas.expect_congr fun x _ => congrArg (lowOf 2)
    (valueSure_zero (h .cutWait) (h .monoLater) p x)

/-- the exponent 2 squares the powerlessness.

* `x`: a value

The result is `2^(−2 x) = (2^(−x))²`. -/
theorem lowOf_two (x : ℝ) : lowOf 2 x = lowOf 1 x * lowOf 1 x := by
  rw [← lowOf_add, lowOf, lowOf]
  congr 1
  ring

/-- **The clause on chance after the wait does not follow from the others**: exponent 1 over time
and exponent 2 over chance.

The result is that `twoExpRule` fails exactly that clause. -/
theorem onlyFails_chanceAfter : OnlyFails twoExpRule .chanceAfter := by
  have h := noteRule_holds
  have ha := isDisc_expDisc
  refine onlyFails_of (fun hc => ?_) fun c hc => ?_
  · -- a coin on 0 and 1 after a wait of 1
    have hc : AxiomChanceAfter twoExpRule := hc
    have hμ : Meas.IsProb ((1 / 2 : ℝ) • Meas.pure 0 + (1 - 1 / 2 : ℝ) • Meas.pure 1 : Meas ℝ ℝ) :=
      isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨by norm_num, by norm_num⟩
    have l1 : lowOf 1 1 = 1 / 2 := by
      rw [lowOf, mul_one, Real.rpow_neg_one]
      norm_num
    have e := congrArg (lowOf 2) (hc 0 1 _ zero_le_one hμ)
    have e1 := lowOf_twoExp_chance 0 hμ
    rw [expect_coin, lowOf_two, lowOf_two, lowOf_two, lowOf_zero, l1] at e1
    rw [lowOf_twoExpRule 0 (isMoveLaw_afterWait zero_le_one hμ), afterWait, Meas.expect_map,
      expect_coin, twoExpRule_sure, lowOf_two, lowOf_two, lowOf_two, lowOf_note_sure 0 zero_le_one,
      lowOf_note_sure 0 zero_le_one, lowOf_note_sure 0 zero_le_one, lowOf_zero, l1] at e
    obtain ⟨s, hs⟩ : ∃ s, s = lowOf 1 (valueChance twoExpRule 0
        ((1 / 2 : ℝ) • Meas.pure 0 + (1 - 1 / 2 : ℝ) • Meas.pure 1)) := ⟨_, rfl⟩
    rw [← hs] at e e1
    have a0 := ha.pos 1 one_pos
    have a1 := ha.lt_one 1 one_pos
    -- the two sides differ by `(3/2 − 2 s) a (1 − a)`
    have k : (3 / 2 - 2 * s) * (expDisc 1 * (1 - expDisc 1)) = 0 := by
      linear_combination e + expDisc 1 ^ 2 * e1
    rcases mul_eq_zero.1 k with k | k
    · have : s = 3 / 4 := by linarith
      rw [this] at e1
      norm_num at e1
    · exact (mul_pos a0 (sub_pos.2 a1)).ne' k
  · have hsure : ∀ p d x, 0 ≤ d →
        valueSure twoExpRule p d x = valueSure (lowRule 1 expDisc) p d x := fun p d x _ =>
      twoExpRule_sure p d x
    have inj : ∀ {x y : ℝ}, lowOf 2 x = lowOf 2 y → x = y := lowOf_inj two_ne_zero
    cases c with
    | chanceAfter => exact absurd rfl hc
    | noTime =>
      intro p p' μ hμ
      exact inj (by rw [lowOf_twoExp_chance p hμ, lowOf_twoExp_chance p' hμ])
    | twoChances =>
      intro p M hM hμ
      have hb : Meas.IsProb (Meas.bind M id) := hM.bind hμ
      refine inj ?_
      rw [lowOf_twoExp_chance p hb, lowOf_twoExp_chance p (hM.map _), Meas.expect_bind,
        Meas.expect_map]
      exact Meas.expect_congr fun μ hμ' => (lowOf_twoExp_chance p (hμ μ hμ')).symm
    | chanceBefore =>
      intro p lam hlam
      refine inj ?_
      rw [lowOf_twoExpRule p hlam, lowOf_twoExp_chance p (hlam.prob.map _), Meas.expect_map]
      exact Meas.expect_congr fun m _ => congrArg (lowOf 2) (twoExpRule_sure p m.1 m.2).symm
    | shift =>
      intro p c lam hlam
      refine inj ?_
      have e := expect_const_add hlam.prob (lowOf 2 c) 0 fun m : ℝ × ℝ =>
        lowOf 2 (valueSure (lowRule 1 expDisc) p m.1 m.2)
      rw [zero_add, mul_comm] at e
      rw [lowOf_add, lowOf_twoExpRule p hlam, lowOf_twoExpRule _ (hlam.map_value fun m => m.2 + c),
        Meas.expect_map, ← e]
      refine Meas.expect_congr fun m hm => ?_
      have e1 := h .shift p c _ (isMoveLaw_pure (hlam.wait_nonneg m hm) m.2)
      rw [map_pure] at e1
      have e2 : valueSure (lowRule 1 expDisc) (p + c) m.1 (m.2 + c) =
          valueSure (lowRule 1 expDisc) p m.1 m.2 + c := e1
      show lowOf 2 (valueSure (lowRule 1 expDisc) (p + c) m.1 (m.2 + c)) = _
      rw [e2, lowOf_add]
      ring
    | monoLater =>
      intro p ν q d x y hq hxy hx hy
      have hne : (d, y) ≠ (d, x) := fun e => hxy.ne' (Prod.ext_iff.1 e).2
      have h0 : 0 ≤ ν (d, x) := by
        have e := hy.prob.1 (d, x)
        rw [Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_eq_of_ne hne.symm,
          smul_zero, add_zero] at e
        exact e
      have hd : 0 ≤ d := hx.wait_nonneg (d, x) (Finsupp.mem_support_iff.2 (by
        rw [Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_eq_same, smul_eq_mul,
          mul_one]
        exact (add_pos_of_nonneg_of_pos h0 hq).ne'))
      rw [← lowOf_lt_iff two_pos, lowOf_twoExpRule p hx, lowOf_twoExpRule p hy]
      simp only [Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
      have := mul_lt_mul_of_pos_left ((lowOf_lt_iff two_pos).2
        (valueSure_strictMono (h .monoLater) p hd hxy)) hq
      linarith
    | cutWait => exact LowClause.holds_of_sure hsure (Or.inl rfl) (h _)
    | monoPower => exact LowClause.holds_of_sure hsure (Or.inr (Or.inl rfl)) (h _)
    | steady => exact LowClause.holds_of_sure hsure (Or.inr (Or.inr (Or.inl rfl))) (h _)
    | noComp => exact LowClause.holds_of_sure hsure (Or.inr (Or.inr (Or.inr rfl))) (h _)

/-! ### All ten -/

/-- **The ten clauses are independent**: for each of them some rule for one move, with real waits,
meets exactly the other nine.

* `c`: the clause

The result is the existence of such a rule. -/
theorem exists_onlyFails (c : LowClause) : ∃ R : MoveRule ℝ, OnlyFails R c := by
  cases c
  exacts [⟨_, onlyFails_noTime⟩, ⟨_, onlyFails_twoChances⟩, ⟨_, onlyFails_cutWait⟩,
    ⟨_, onlyFails_chanceBefore⟩, ⟨_, onlyFails_chanceAfter⟩, onlyFails_shift,
    ⟨_, onlyFails_monoLater⟩, ⟨_, onlyFails_monoPower⟩, ⟨_, onlyFails_steady⟩,
    ⟨_, onlyFails_noComp⟩]

/-- **The independence on hierarchies**: for each clause some long-term power has a rule for one
move that meets exactly the other nine. A long-term power has only one rule on the laws of moves
(`HasRule.rule_unique`), so this is a statement about the long-term power.

* `H`, `A`, `Ar`: the players, their actions and the names of the ways to put sub-hierarchies
  together (implicit)
* `c`: the clause

The result is the existence of such a long-term power with its rule. -/
theorem exists_long_onlyFails {H A Ar : Type} (c : LowClause) :
    ∃ (L : HierLong ℝ H A Ar) (R : MoveRule ℝ), HasRule L R ∧ OnlyFails R c := by
  obtain ⟨R, hR⟩ := exists_onlyFails c
  exact ⟨ruleLong R, R, hasRule_ruleLong le_rfl R, hR⟩

end WholeLow

end SafeAgents
