import SafeAgents.Power.Axioms.FirstIP
import SafeAgents.Power.Axioms.FirstT
import SafeAgents.Power.Axioms.I6aMonoWitness
import SafeAgents.Power.Axioms.FirstPRoundMean
import Trial.Power.Axioms.Findings

/-!
# Small facts about pairs of games, discounted sums and capabilities

* **`copies_add`**: beside a game that stands still, in which `k` goals of a person hold, every goal
  of the first game appears `k` times in the pair. So the axiom on such pairs (`AxiomI7S`) says that
  `k` copies of every goal add an amount of power that depends only on `k`.
* `still_capProfile`: in a game that stands still, the capability is 1 for the goals that hold, and
  0 for the others.
* Three entries of a table of aggregates of the powers of several persons (`aggregate_P2_P3`,
  `counter_P7`, `counter_not_axiomP5S`): which of the axioms (P2), (P3), (P5) and (P7) an aggregate
  has.
* **`not_axiomT8S_sum`**: a plain discounted sum of the powers along a play violates the axiom on a
  game that stands still (`AxiomT8S`): such a game would add more, the longer the other game takes
  (`discSum_shift`).
* `half_costs`: if the individual power is `log₂ ∑ v C^ζ`, goals that are reached half as reliably
  cost `ζ` bits.
* **`power_hypotheses`**: with waits, and for the capability `(E e^(−τ))^s` with any `s > 0`, every
  profile with one goal occurs, and with a profile each discounted one. These are the two further
  hypotheses of `findingI6aPowerSMMono`; for `s = 1` see `exists_sm_hypotheses`.
-/

namespace SafeAgents.Remarks

open Finset

/-! ### Copies of every goal -/

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- **A game that stands still, in which `k` of `k + j` goals hold.**

* `n`: the number of persons
* `k`: the number of goals that hold, for each person
* `j`: the number of goals that do not hold

The result is a model with one state. -/
noncomputable def someHold (n k j : ℕ) : RoundModel n Unit Unit Unit ℕ ℝ where
  terminal := fun _ => true
  robotMenu := fun _ => [()]
  humanMenu := fun _ _ => [()]
  trans := fun _ _ _ => FinDist.zero
  rank := fun _ => 0
  goals := fun _ => List.range (k + j)
  target := fun g _ => decide (g < k)
  cond := fun _ _ _ => FinDist.pure (List.replicate n ())
  joint := fun _ => FinDist.pure (List.replicate n ())
  weight := ⟨[((), 1)]⟩

/-- This game is admissible, if some goal holds.

* `n`: the number of persons
* `k`, `hk`: the number of goals that hold, positive (`k` implicit)
* `j`: the number of goals that do not hold

The result is `Adm` for the only policy of the robot. -/
theorem someHold_adm (n : ℕ) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    Adm (roundDomain ℝ) (someHold n k j) unitPolicy :=
  ⟨{ form := ⟨fun _ hs => by simp [someHold] at hs, fun _ hs => by simp [someHold] at hs,
        fun _ hs => by simp [someHold] at hs, fun _ hs => by simp [someHold] at hs⟩
     goals_nodup := fun _ => List.nodup_range
     cond_joint := fun _ _ _ _ hs => by simp [someHold] at hs
     joint_joint := fun _ hs => by simp [someHold] at hs
     coverage := fun _ _ => ⟨0, List.mem_range.2 (hk.trans_le (Nat.le_add_right k j)),
        decide_eq_true hk⟩ }, unitPolicy_isPolicy _ fun _ => rfl⟩

/-- The number of goals that hold in this game.

* `n`: the number of persons
* `k`: the number of goals that hold
* `j`: the number of goals that do not hold
* `h`: the person

The result is `k`. -/
theorem someHold_count (n k j : ℕ) (h : Fin n) : (someHold n k j).goalCount h () = k := by
  show ((List.range (k + j)).filter fun g => decide (g < k)).length = k
  rw [List.range_add, List.filter_append, List.filter_eq_self.2 fun g hg =>
    decide_eq_true (List.mem_range.1 hg), List.filter_eq_nil_iff.2 fun g hg => by
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hg
      simp, List.append_nil, List.length_range]

/-- **The profile of a game that stands still**: a 1 for each goal that holds, and zeros.

* `C`: the capability (implicit)
* `h2`, `h3`: two of its axioms: only goals that can be reached have a capability above 0, and a
  goal that holds has the capability 1
* `n`: the number of persons (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the actions of the robot and of the humans, and the goals
  (implicit)
* `M`, `π`, `hM`, `hst`: a game that stands still and a policy of the robot, both admissible (`M`,
  `π` implicit)
* `h`: the person
* `t`: the state

The result is the equation. -/
theorem still_capProfile (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (hst : M.IsStatic) (h : Fin n) (t : St) :
    capProfile C M π h t = M.goalCount h t • {1} +
      Multiset.replicate ((M.goals h).length - M.goalCount h t) 0 := by
  have e : (M.goals h).map (fun g => C.val M π h g t) =
      (M.goals h).map fun g => if M.target g t then (1 : ℝ) else 0 := by
    refine List.map_congr_left fun g hg => ?_
    cases ht : M.target g t
    · rw [gac_terminal h2 hM hg (hst t) ht]
      rfl
    · rw [gac_target h3 hM hg ht]
      rfl
  rw [capProfile, e, coe_map_ite]
  rfl

/-- **`k` copies of every goal add an amount of power that depends only on `k`**, by the axiom on a
game that stands still.

* `C`, `I`: the capability and the individual power (implicit)
* `h2`, `h3`, `h4`: three axioms of the capability: only goals that can be reached have one above 0,
  a goal that holds has the capability 1, and it depends only on the capability after the next step
* `h1`: equal profiles give equal power
* `h0`: a further goal with the capability 0 does not change the power
* `h7`: the power in a pair of games, one of which stands still, is the sum of the two powers

The result: there is a number `c k` for each `k` with the following property. Put any game beside a
game that stands still. If `k` goals of a person hold in the latter, then every goal of the first
game appears `k` times in the profile of the pair, beside zeros, and the person has `c k` more power
than in the first game alone. -/
theorem copies_add (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h1 : AxiomI1a C I (roundDomain ℝ))
    (h0 : AxiomI4b C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ)) :
    ∃ c : ℕ → ℝ, ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
      (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
      (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (π₂ : St₂ → FinDist ℝ Ar₂),
        Adm (roundDomain ℝ) M₁ π₁ → Adm (roundDomain ℝ) M₂ π₂ → M₂.IsStatic →
          ∀ (h : Fin n) (s : St₁) (t : St₂),
            (∃ z : ℕ, capProfile C (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h (s, t) =
              M₂.goalCount h t • capProfile C M₁ π₁ h s + Multiset.replicate z 0) ∧
            I.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h (s, t) =
              I.val M₁ π₁ h s + c (M₂.goalCount h t) := by
  -- goals that do not hold play no part
  have drop : ∀ {k : ℕ}, 0 < k → ∀ j, I.val (someHold 1 k j) unitPolicy 0 () =
      I.val (someHold 1 k 0) unitPolicy 0 () := by
    intro k hk j
    have prof : ∀ j, capProfile C (someHold 1 k j) unitPolicy 0 () =
        k • {1} + Multiset.replicate j 0 := fun j => by
      have hl : ((someHold 1 k j).goals 0).length = k + j := List.length_range
      rw [still_capProfile h2 h3 (someHold_adm 1 hk j) (fun _ => rfl), someHold_count, hl,
        Nat.add_sub_cancel_left]
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      refine (h0 _ _ _ ⟨1, _, _, _, _, _, _, 0, (), someHold_adm 1 hk j, prof j, rfl⟩
        ⟨1, _, _, _, _, _, _, 0, (), someHold_adm 1 hk (j + 1), ?_, rfl⟩).symm
      rw [prof, Multiset.replicate_succ, Multiset.add_cons]
  refine ⟨fun k => I.val (someHold 1 k 0) unitPolicy 0 (),
    fun M₁ π₁ M₂ π₂ hA₁ hA₂ hst h s t => ⟨⟨_, LemmaV5 h2 h3 h4 hA₁ hA₂.1 h s t⟩, ?_⟩⟩
  have hk : 0 < M₂.goalCount h t := by
    obtain ⟨g, hg, hgt⟩ := hA₂.1.coverage h t
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨hg, hgt⟩)
  show _ = I.val M₁ π₁ h s + I.val (someHold 1 (M₂.goalCount h t) 0) unitPolicy 0 ()
  rw [h7 M₁ π₁ M₂ π₂ h s t hA₁ hA₂ hst (M₁.prodStatic_wf _ hA₁.1 hA₂.1),
    ← drop hk ((M₂.goals h).length - M₂.goalCount h t)]
  congr 1
  refine h1 _ _ _ ⟨_, _, _, _, _, M₂, π₂, h, t, hA₂, still_capProfile h2 h3 hA₂ hst h t, rfl⟩
    ⟨1, _, _, _, _, _, _, 0, (), someHold_adm 1 hk _, ?_, rfl⟩
  have hl : ((someHold 1 (M₂.goalCount h t)
      ((M₂.goals h).length - M₂.goalCount h t)).goals 0).length =
        M₂.goalCount h t + ((M₂.goals h).length - M₂.goalCount h t) := List.length_range
  rw [still_capProfile h2 h3 (someHold_adm 1 hk _) (fun _ => rfl), someHold_count, hl,
    Nat.add_sub_cancel_left]

/-! ### Three entries of a table of aggregates -/

/-- **`−log₂ ∑ 2^(−ξ I)` is continuous and strictly increasing in each power, and a power that two
profiles share plays no part in the order.**

* `γh`, `ζ`: the parameters of the individual power (implicit)
* `ξ`, `hξ`: the exponent of the aggregate, positive (`ξ` implicit)

The result: the axioms (P2) and (P3) in the readings `AxiomP2a` and `AxiomP3a`. -/
theorem aggregate_P2_P3 {γh ζ ξ : ℝ} (hξ : 0 < ξ) :
    AxiomP2a (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      AxiomP3a (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) := by
  have pos : ∀ x : ℝ, 0 < (2 : ℝ) ^ (-(ξ * x)) := fun x => Real.rpow_pos_of_pos two_pos _
  refine ⟨ldSumPP_axiomP2a pos (fun x y h => ?_) ?_, ldSumPP_axiomP3a pos⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg (mul_lt_mul_of_pos_left h hξ))
  · exact continuous_const.rpow (continuous_const.mul continuous_id).neg
      fun _ => .inl two_ne_zero

/-- **An aggregate built from `∑ (2^(−I) + 4^(−I))` limits the trade-off between two persons**, at
powers that are not negative.

* `γh`, `ζ`: the parameters of the individual power

The result: axiom (P7) in the reading `AxiomP7aNonneg`, with the powers 0 and 1. -/
theorem counter_P7 (γh ζ : ℝ) :
    AxiomP7aNonneg (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) := by
  refine ⟨0, 1, le_rfl, one_pos, fun x₃ r v v' _ h₁ h₂ hlt => ?_⟩
  obtain ⟨pos, -⟩ := paperP_counterF
  rw [(ldSumPP_ppAt h₁).2, (ldSumPP_ppAt h₂).2] at hlt
  simp only [Multiset.map_cons, Multiset.sum_cons, neg_lt_neg_iff] at hlt
  have hr : 0 ≤ (r.map fun x : ℝ => (2 : ℝ) ^ (-x) + (4 : ℝ) ^ (-x)).sum :=
    Multiset.sum_nonneg fun y hy => by
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hy
      exact (pos x).le
  have h3 := pos x₃
  have e1 : (2 : ℝ) ^ (-(1 : ℝ)) + (4 : ℝ) ^ (-(1 : ℝ)) = 3 / 4 := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    norm_num
  have e0 : (2 : ℝ) ^ (-(0 : ℝ)) + (4 : ℝ) ^ (-(0 : ℝ)) = 2 := by norm_num
  rw [e1, e0] at hlt
  exact absurd hlt (Real.logb_lt_logb one_lt_two (by linarith) (by linarith)).not_gt

/-- **Two states in which nothing moves**, with two persons. In the state `false` each of them has 3
goals that hold, in the state `true` one has 2 and the other one 8.

The result is a model. -/
noncomputable def twoStills : RoundModel 2 Bool Unit Unit (Fin 2 × ℕ) ℝ where
  terminal := fun _ => true
  robotMenu := fun _ => [()]
  humanMenu := fun _ _ => [()]
  trans := fun _ _ _ => FinDist.zero
  rank := fun _ => 0
  goals := fun h => (List.range 8).map (Prod.mk h)
  target := fun g s => decide (g.2 < if s then ![2, 8] g.1 else 3)
  cond := fun _ _ _ => FinDist.pure (List.replicate 2 ())
  joint := fun _ => FinDist.pure (List.replicate 2 ())
  weight := ⟨[(true, 1), (false, 1)]⟩

/-- This model is admissible.

The result is `Adm` for the only policy of the robot. -/
theorem twoStills_adm : Adm (roundDomain ℝ) twoStills unitPolicy :=
  ⟨{ form := ⟨fun _ hs => by simp [twoStills] at hs, fun _ hs => by simp [twoStills] at hs,
        fun _ hs => by simp [twoStills] at hs, fun _ hs => by simp [twoStills] at hs⟩
     goals_nodup := fun h => List.nodup_range.map (Prod.mk_right_injective h)
     cond_joint := fun _ _ _ _ hs => by simp [twoStills] at hs
     joint_joint := fun _ hs => by simp [twoStills] at hs
     coverage := fun h s => ⟨(h, 0), List.mem_map.2 ⟨0, by simp, rfl⟩, by
        fin_cases h <;> cases s <;> simp [twoStills]⟩ }, unitPolicy_isPolicy _ fun _ => rfl⟩

/-- **A game that stands still can turn round the order of this aggregate.** If two persons have 3
goals each that hold, it is higher than if one has 2 and the other one 8. Beside a game that stands
still in which each has 4 goals that hold, it is the other way round.

* `γh`, `ζ`, `hγ0`, `hγ1`, `hζ`: the parameters of the individual power, with `0 < γh < 1 < ζ` (the
  first two implicit)

The result: `counterP` violates `AxiomP5S`. -/
theorem counter_not_axiomP5S {γh ζ : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1) (hζ : 1 < ζ) :
    ¬ AxiomP5S (counterP γh ζ) (roundDomain ℝ) := by
  intro h
  obtain ⟨-, h2, h3, -⟩ := PaperCSatisfies γh hγ0 hγ1
  have hB : (staticModel ℝ 2 4).WF := staticModel_wf 2 four_pos
  have c : ∀ i : Fin 2, twoStills.goalCount i true = ![2, 8] i ∧
      twoStills.goalCount i false = 3 := by
    intro i
    fin_cases i <;> constructor <;> rfl
  have I1 : ∀ (i : Fin 2) (s : Bool), (paperIP γh ζ).val twoStills unitPolicy i s =
      Real.logb 2 (twoStills.goalCount i s) := fun i s => by
    have hI := sumForm_sum_static (φ := fun x : ℝ => x ^ ζ) h2 h3
      (Real.zero_rpow (by linarith)) twoStills_adm (fun _ => rfl) i s
    show Real.logb 2 ((twoStills.goals i).map fun g =>
      (paperC γh).val twoStills unitPolicy i g s ^ ζ).sum = _
    rw [hI, Real.one_rpow, mul_one]
  have I2 : ∀ (i : Fin 2) (s : Bool) {k : ℝ}, 0 < k → (twoStills.goalCount i s : ℝ) = k →
      (paperIP γh ζ).val (twoStills.prodStatic (staticModel ℝ 2 4))
        (RoundModel.staticPolicy unitPolicy) i (s, ()) = Real.logb 2 (4 * k) := by
    intro i s k hk e
    rw [paperIP_prodStatic hγ0 hγ1 hζ twoStills_adm hB i s (), I1, staticModel_goalCount, e,
      Real.logb_mul (by norm_num) hk.ne', add_comm]
    norm_num
  have key := h twoStills unitPolicy (staticModel ℝ 2 4) [0, 1] true false () 4 twoStills_adm hB
    (staticModel_isStatic ℝ 2 4) (twoStills.prodStatic_wf _ twoStills_adm.1 hB) (by decide)
    (by simp) fun i _ => staticModel_goalCount ℝ 2 4 i
  have v1 : ∀ (s : Bool) {a b : ℝ}, 0 < a → 0 < b → (twoStills.goalCount 0 s : ℝ) = a →
      (twoStills.goalCount 1 s : ℝ) = b → (counterP γh ζ).val twoStills unitPolicy [0, 1] s =
        -Real.logb 2 (a⁻¹ + a⁻¹ * a⁻¹ + (b⁻¹ + b⁻¹ * b⁻¹)) := fun s a b ha hb e0 e1 => by
    show -Real.logb 2 ([0, 1].map fun i : Fin 2 =>
      (2 : ℝ) ^ (-(paperIP γh ζ).val twoStills unitPolicy i s) +
        (4 : ℝ) ^ (-(paperIP γh ζ).val twoStills unitPolicy i s)).sum = _
    rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil,
      add_zero, I1, I1, e0, e1, paperP_counterF_logb ha, paperP_counterF_logb hb]
  have v2 : ∀ (s : Bool) {a b : ℝ}, 0 < a → 0 < b → (twoStills.goalCount 0 s : ℝ) = a →
      (twoStills.goalCount 1 s : ℝ) = b → (counterP γh ζ).val
        (twoStills.prodStatic (staticModel ℝ 2 4)) (RoundModel.staticPolicy unitPolicy) [0, 1]
          (s, ()) = -Real.logb 2 ((4 * a)⁻¹ + (4 * a)⁻¹ * (4 * a)⁻¹ +
            ((4 * b)⁻¹ + (4 * b)⁻¹ * (4 * b)⁻¹)) := fun s a b ha hb e0 e1 => by
    show -Real.logb 2 ([0, 1].map fun i : Fin 2 =>
      (2 : ℝ) ^ (-(paperIP γh ζ).val (twoStills.prodStatic (staticModel ℝ 2 4))
          (RoundModel.staticPolicy unitPolicy) i (s, ())) +
        (4 : ℝ) ^ (-(paperIP γh ζ).val (twoStills.prodStatic (staticModel ℝ 2 4))
          (RoundModel.staticPolicy unitPolicy) i (s, ()))).sum = _
    rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil,
      add_zero, I2 0 s ha e0, I2 1 s hb e1, paperP_counterF_logb (mul_pos four_pos ha),
      paperP_counterF_logb (mul_pos four_pos hb)]
  have c0 := c 0
  have c1 := c 1
  have t0 : (twoStills.goalCount 0 true : ℝ) = 2 := by exact_mod_cast c0.1
  have t1 : (twoStills.goalCount 1 true : ℝ) = 8 := by exact_mod_cast c1.1
  have f0 : (twoStills.goalCount 0 false : ℝ) = 3 := by exact_mod_cast c0.2
  have f1 : (twoStills.goalCount 1 false : ℝ) = 3 := by exact_mod_cast c1.2
  rw [v1 true two_pos (by norm_num) t0 t1, v1 false three_pos three_pos f0 f1,
    v2 true two_pos (by norm_num) t0 t1, v2 false three_pos three_pos f0 f1, neg_lt_neg_iff,
    neg_lt_neg_iff] at key
  have lo := key (Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num))
  exact lo.not_gt (Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num))

/-! ### A plain discounted sum of powers -/

/-- **An amount that is added to every term raises a discounted sum by this amount times the sum of
the discounts**, so by more, the more terms there are.

* `γ`: the discount factor
* `c`: the amount
* `xs`: the terms

The result is the equation. -/
theorem discSum_shift (γ c : ℝ) (xs : List ℝ) : discSum γ (xs.map fun x => x + c) =
    discSum γ xs + c * discSum γ (List.replicate xs.length 1) := by
  induction xs with
  | nil => simp [discSum_nil]
  | cons x xs ih =>
    rw [List.map_cons, discSum_cons, discSum_cons, ih, List.length_cons, List.replicate_succ,
      discSum_cons]
    ring

/-- With two or more terms the discounts add up to more than 1.

* `γ`, `hγ`: the discount factor, positive (`γ` implicit)
* `n`: a number (implicit)

The result is the inequality for `n + 2` terms. -/
theorem one_lt_discounts {γ : ℝ} (hγ : 0 < γ) {n : ℕ} :
    1 < discSum γ (List.replicate (n + 2) 1) := by
  have h0 : ∀ m : ℕ, 0 ≤ discSum γ (List.replicate m 1) := fun m => by
    induction m with
    | zero => simp [discSum_nil]
    | succ m ih =>
      rw [List.replicate_succ, discSum_cons]
      exact add_nonneg zero_le_one (mul_nonneg hγ.le ih)
  rw [List.replicate_succ, discSum_cons, List.replicate_succ, discSum_cons]
  have h1 := mul_pos hγ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hγ.le (h0 n)))
  linarith

/-- **The plain discounted sum of the powers along a play**, `∑ γ^u P(s_u)`.

* `P`: the power of all
* `γ`: the discount factor

The result is a candidate for the power over a play. -/
def sumTP (P : RoundPPObject ℝ) (γ : ℝ) : RoundTPObject ℝ :=
  ⟨fun M π who s rest => discSum γ (ppSeq P M π who s rest)⟩

/-- **The plain discounted sum violates the axiom on a game that stands still.**

* `P`: the power of all (implicit)
* `𝒟`: the class of models (implicit)
* `hP8`: a game that stands still adds its power to the power of all
* `γ`, `hγ`: the discount factor, positive (`γ` implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the parameters of the two games (implicit)
* `M₁`, `π₁`, `hA₁`: a game and a policy of the robot, both admissible (the first two implicit)
* `M₂`, `π₂`, `hA₂`, `hst`: a game that stands still, and a policy, both admissible (the first two
  implicit)
* `hD`: the pair of the two games is in the class
* `s₁`, `rest₁`, `hplay`, `hne`: a play of the first game with at least one move (the first two
  implicit)
* `t₂`, `hp`: a state of the second game where the power is not 0 (`t₂` implicit)

The result: the axiom fails for the sum. -/
theorem not_axiomT8S_sum {P : RoundPPObject ℝ} {𝒟 : RoundDomain ℝ} (hP8 : AxiomP8S P 𝒟) {γ : ℝ}
    (hγ : 0 < γ) {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type} {M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {π₁ : St₁ → FinDist ℝ Ar₁} {M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ ℝ} {π₂ : St₂ → FinDist ℝ Ar₂}
    (hA₁ : Adm 𝒟 M₁ π₁) (hA₂ : Adm 𝒟 M₂ π₂) (hst : M₂.IsStatic) (hD : 𝒟 (M₁.prodStatic M₂))
    {s₁ : St₁} {rest₁ : List St₁} (hplay : M₁.IsPlay s₁ rest₁) (hne : rest₁ ≠ []) {t₂ : St₂}
    (hp : P.val M₂ π₂ [0] t₂ ≠ 0) : ¬ AxiomT8S (sumTP P γ) 𝒟 := fun h => by
  have h1 := h M₁ π₁ M₂ π₂ s₁ t₂ rest₁ hA₁ hA₂ hst hD hplay
  have h2 : discSum γ (ppSeq P (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) [0] (s₁, t₂)
      (rest₁.map fun s => (s, t₂))) = discSum γ (ppSeq P M₁ π₁ [0] s₁ rest₁) +
        P.val M₂ π₂ [0] t₂ := by
    refine h1.trans (congrArg _ ?_)
    exact discSum_singleton γ _
  rw [firstT_ppSeq_prodStatic hP8 hA₁ hA₂ hst hD, discSum_shift, add_right_inj] at h2
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h3 : (ppSeq P M₁ π₁ [0] s₁ (x :: xs)).length = xs.length + 2 := by simp [ppSeq]
  rw [h3] at h2
  exact (one_lt_discounts hγ).ne' (mul_left_cancel₀ hp (h2.trans (mul_one _).symm))

/-! ### The unit of the logarithm -/

/-- **Goals that are reached half as reliably cost `ζ` bits**, if the individual power is
`log₂ ∑ v C^ζ`.

* `G`: the goals (implicit)
* `[Fintype G]`: there are finitely many goals
* `ζ`: the exponent
* `v`: the volume of each goal
* `C'`, `hC`: the capability of each goal, not negative (`C'` implicit)
* `h0`: the sum is positive

The result is the equation. -/
theorem half_costs {G : Type} [Fintype G] (ζ : ℝ) (v : G → ℝ) {C' : G → ℝ} (hC : ∀ g, 0 ≤ C' g)
    (h0 : 0 < ∑ g, v g * C' g ^ ζ) : Real.logb 2 (∑ g, v g * (C' g / 2) ^ ζ) =
      Real.logb 2 (∑ g, v g * C' g ^ ζ) - ζ := by
  have h2 : (0 : ℝ) < 2 ^ ζ := Real.rpow_pos_of_pos two_pos ζ
  have e : ∑ g, v g * (C' g / 2) ^ ζ = (∑ g, v g * C' g ^ ζ) / 2 ^ ζ := by
    rw [sum_div]
    refine sum_congr rfl fun g _ => ?_
    rw [Real.div_rpow (hC g) two_pos.le]
    ring
  rw [e, Real.logb_div h0.ne' h2.ne', Real.logb_rpow two_pos (by norm_num)]

/-! ### Capabilities of the power form, with waits -/

/-- **A power of a capability.**

* `C`: the capability
* `s`: the exponent

The result is the capability with this power of the values. -/
noncomputable def powCap (C : GACObject ℝ) (s : ℝ) : GACObject ℝ where
  rule := C.rule
  val := fun W H π h g x => C.val W H π h g x ^ s

/-- **The two further hypotheses on capabilities of the power form hold**: with waits, and for the
capability `(E e^(−τ))^s`, every profile with one goal occurs, and with a profile each discounted
one.

* `s`, `hs`: the exponent, positive (`s` implicit)
* `I`: the individual power

The result: both properties. -/
theorem power_hypotheses {s : ℝ} (hs : 0 < s) (I : IPObject ℝ) :
    ScaledRealisedSM (powCap (levelCEndGAC 1) s) I ∧
      ∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt (powCap (levelCEndGAC 1) s) I {y} v := by
  -- a profile of the first power gives one of the power `s`
  have lift : ∀ {m : Multiset ℝ} {v : ℝ}, SMIPAt (levelCEndGAC 1) I m v →
      SMIPAt (powCap (levelCEndGAC 1) s) I (m.map fun a => a ^ s) v := by
    rintro m v ⟨σ, h, x, goals, tg, vol, hA, hh, hgoals, hnd, hx, rfl, hv⟩
    refine ⟨σ, h, x, goals, tg, vol, hA, hh, hgoals, hnd, hx, ?_, hv⟩
    rw [Multiset.map_coe, List.map_map]
    rfl
  constructor
  · rintro m v γ ⟨σ, h, x, goals, tg, vol, hA, hh, hgoals, hnd, hx, rfl, hv⟩ hγ0 hγ1
    have hnn : ∀ g ∈ goals, 0 ≤ σ.capv (levelCEndGAC 1) h g x := fun g hg =>
      levelCEnd_capv_nonneg zero_le_one hA ⟨hh, by rw [hgoals]; exact hg⟩ hx
    obtain ⟨w, hw⟩ := SMScaled.scaledRealisedSM_levelCEndGAC I _ v (γ ^ s⁻¹)
      ⟨σ, h, x, goals, tg, vol, hA, hh, hgoals, hnd, hx, rfl, hv⟩
      (Real.rpow_pos_of_pos hγ0 _) (Real.rpow_lt_one hγ0.le hγ1 (inv_pos.2 hs))
    refine ⟨w, ?_⟩
    have h1 := lift hw
    rw [Multiset.map_map, Multiset.map_coe, List.map_map] at h1
    have e : goals.map ((fun a => γ * a) ∘ fun g => σ.capv (powCap (levelCEndGAC 1) s) h g x) =
        goals.map (((fun a => a ^ s) ∘ fun a => γ ^ s⁻¹ * a) ∘
          fun g => σ.capv (levelCEndGAC 1) h g x) := by
      refine List.map_congr_left fun g hg => ?_
      show γ * (σ.capv (levelCEndGAC 1) h g x) ^ s =
        (γ ^ s⁻¹ * σ.capv (levelCEndGAC 1) h g x) ^ s
      rw [Real.mul_rpow (Real.rpow_nonneg hγ0.le _) (hnn g hg), ← Real.rpow_mul hγ0.le,
        inv_mul_cancel₀ hs.ne', Real.rpow_one]
    rwa [Multiset.map_coe, List.map_map, e]
  · intro y h0 h1
    obtain ⟨v, hv⟩ := SMLeak.realise_single I (Real.rpow_pos_of_pos h0 s⁻¹)
      (Real.rpow_le_one h0.le h1 (inv_pos.2 hs).le)
    refine ⟨v, ?_⟩
    have h2 := lift hv
    rwa [Multiset.map_singleton, ← Real.rpow_mul h0.le, inv_mul_cancel₀ hs.ne', Real.rpow_one]
      at h2

end SafeAgents.Remarks
