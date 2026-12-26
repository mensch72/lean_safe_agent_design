import Trial.Rules.SeveralGuarantee
import Trial.Steer.StrategicNull

/-!
# Several principals at one choice: one sum, or a lottery between their own rules

One robot, several people whom it is to assist. An action `a` is worth `Q_i(a)` for person `i`. The
data of an action are these numbers, one for each person. If the robot served person `i` alone, it
would act by `π_i(a) ∝ exp(α_i Q_i(a))` (`ownRule`). Two rules for all of them together:

* **one sum** (`sumRule`): `π(a) ∝ exp(∑_i α_i Q_i(a))`;
* **a lottery** (`lotteryRule`): `π(a) = ∑_i w_i π_i(a)`, as if a lot with chances `w_i` decided
  whom the robot serves.

A third one, the worst off first, is in `Trial/Rules/PrincipalsWorst.lean`.

**Characterisations**, if there are at least three actions.

* `sum_iff`: a rule is a sum rule with factors `α_i ≥ 0` if and only if it is positive, what other
  actions are worth does not matter for the ratio of two probabilities (`AxiomD4`), what is at least
  as good for everybody is at least as probable (`AllAgree`), and a number that is added to all
  values of one person changes nothing (`NoZero`).
* `lottery_iff`: a rule is a lottery if and only if the probability of an action reads only the
  probabilities that the rules of the single persons give this action (`ReadsOwn`).
* `one_decides_iff`: a rule meets both `AxiomD4` and `ReadsOwn` if and only if it is the own rule of
  one person. So the two ideas exclude each other, unless one person decides alone.

A lottery meets `AllAgree` and `NoZero`, too (`lottery_agree`, `lottery_noZero`).

The second theorem is of the kind known for the pooling of opinions; here the opinions are the soft
rules of the persons, and the proof is given in full (`linear_of_cube`).

The rules stand side by side; nothing is adopted (rulings 91, 109 and 119).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-! ### The rules -/

/-- **The rule that serves one person alone**: `π_i(a) ∝ exp(α_i Q_i(a))`.

* `I`, `A`: the persons and the actions
* `α`: how firmly the robot assists each person
* `i`: the person

The result is a rule that reads one number for each person. -/
noncomputable def ownRule (α : I → ℝ) (i : I) : DataRule (I → ℝ) A :=
  luceRule fun x => Real.exp (α i * x i)

/-- **One sum**: `π(a) ∝ exp(∑_i α_i Q_i(a))`.

* `[Fintype I]`: `I` is finite
* `I`, `A`: the persons and the actions
* `α`: the factor of each person

The result is a rule that reads one number for each person. -/
noncomputable def sumRule [Fintype I] (α : I → ℝ) : DataRule (I → ℝ) A :=
  luceRule fun x => Real.exp (∑ i, α i * x i)

/-- **A lottery between the persons**: `π(a) = ∑_i w_i π_i(a)`.

* `[Fintype I]`: `I` is finite
* `I`, `A`: the persons and the actions
* `α`: how firmly the robot assists each person
* `w`: the chance of each person

The result is a rule that reads one number for each person. -/
noncomputable def lotteryRule [Fintype I] (α w : I → ℝ) : DataRule (I → ℝ) A := fun l x =>
  FinDist.ofFn l fun a => ∑ i, w i * actProb (ownRule α i) l x a

/-! ### The axioms -/

/-- **What is at least as good for everybody is at least as probable.**

* `I`, `A`: the principals, the actions (implicit)
* `R`: the rule

The result is a proposition. -/
def AllAgree (R : DataRule (I → ℝ) A) : Prop :=
  ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, x b ≤ x a → actProb R l x b ≤ actProb R l x a

/-- **A number that is added to all values of one person changes nothing.**

* `I`, `A`: the principals, the actions (implicit)
* `[DecidableEq I]`: equality in `I` can be decided
* `R`: the rule

The result is a proposition. -/
def NoZero [DecidableEq I] (R : DataRule (I → ℝ) A) : Prop :=
  ∀ (i : I) (c : ℝ), InvariantUnder Set.univ (fun x => x + Pi.single i c) R

/-- **The probability of an action reads only the probabilities that the rules of the single persons
give this action.**

* `I`, `A`: the principals, the actions (implicit)
* `α`: how firmly the robot assists each person
* `R`: the rule

The result is a proposition. -/
def ReadsOwn (α : I → ℝ) (R : DataRule (I → ℝ) A) : Prop :=
  ∃ F : (I → ℝ) → ℝ, ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l,
    actProb R l x a = F fun i => actProb (ownRule α i) l x a

/-! ### Additive functions on an open cube -/

/-- **An additive function on the open unit cube that is never negative is linear.**

* `I`: the principals (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `F`: the function
* `h0`: it is not negative on the cube
* `hadd`: it is additive as long as the sum stays in the cube

The result: factors that are not negative, with which the function is a weighted sum. -/
theorem linear_of_cube [Fintype I] [DecidableEq I] {F : (I → ℝ) → ℝ}
    (h0 : ∀ x, (∀ i, 0 < x i ∧ x i < 1) → 0 ≤ F x)
    (hadd : ∀ x y : I → ℝ, (∀ i, 0 < x i) → (∀ i, 0 < y i) → (∀ i, x i + y i < 1) →
      F (x + y) = F x + F y) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ x, (∀ i, 0 < x i ∧ x i < 1) → F x = ∑ i, w i * x i := by
  -- halves
  have half : ∀ x : I → ℝ, (∀ i, 0 < x i ∧ x i < 1) → F x = 2 * F (fun i => x i / 2) := by
    intro x hx
    have h := hadd (fun i => x i / 2) (fun i => x i / 2) (fun i => half_pos (hx i).1)
      (fun i => half_pos (hx i).1) fun i => by linarith [(hx i).2]
    rw [two_mul, ← h]
    exact congrArg F (funext fun i => (add_halves (x i)).symm)
  -- the function around a point in the cube
  set c : I → ℝ := fun _ => 1 / 4 with hc
  set G : (I → ℝ) → ℝ := fun x => F (x + c) - F c with hG
  have small : ∀ k : ℕ, F (fun _ => 1 / 4 * (1 / 2) ^ k) = F c * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp [hc]
    | succ k ih =>
      have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
      have hp1 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h := half (fun _ => 1 / 4 * (1 / 2) ^ k) fun i => ⟨by positivity, by linarith⟩
      have e : (fun _ : I => 1 / 4 * ((1 : ℝ) / 2) ^ k / 2) = fun _ => 1 / 4 * (1 / 2) ^ (k + 1) :=
        funext fun _ => by ring
      rw [ih, e] at h
      have e' : F c * (1 / 2) ^ (k + 1) = F c * (1 / 2) ^ k / 2 := by ring
      linarith
  have near : ∀ y : I → ℝ, (∀ i, 0 < y i) → (∀ i, y i < 3 / 4) → G y = F y := by
    intro y hy hy'
    show F (y + c) - F c = F y
    rw [hadd y c hy (fun _ => by norm_num [hc]) fun i => by
      show y i + 1 / 4 < 1
      linarith [hy' i]]
    ring
  have Gadd : ∀ x y : I → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → (∀ i, x i + y i < 1 / 2) →
      G (x + y) = G x + G y := by
    intro x y hx hy hxy
    have e1 := hadd (x + c) (y + c) (fun i => by
      show 0 < x i + 1 / 4
      linarith [hx i]) (fun i => by
      show 0 < y i + 1 / 4
      linarith [hy i]) fun i => by
      show x i + 1 / 4 + (y i + 1 / 4) < 1
      linarith [hxy i]
    have e2 := hadd (x + y + c) c (fun i => by
      show 0 < x i + y i + 1 / 4
      linarith [hx i, hy i]) (fun _ => by norm_num [hc]) fun i => by
      show x i + y i + 1 / 4 + 1 / 4 < 1
      linarith [hxy i]
    have e3 : x + c + (y + c) = x + y + c + c := by abel
    rw [e3, e2] at e1
    show F (x + y + c) - F c = F (x + c) - F c + (F (y + c) - F c)
    linarith
  have Gnonneg : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i < 1 / 2) → 0 ≤ G x := by
    intro x hx hx'
    have hFc : 0 ≤ F c := h0 c fun _ => by norm_num [hc]
    have key : ∀ k : ℕ, -(F c * (1 / 2) ^ (k + 1)) ≤ G x := by
      intro k
      have hp : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
      have hp1 : ((1 : ℝ) / 2) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have e1 := hadd (fun _ => 1 / 4 - 1 / 4 * (1 / 2) ^ (k + 1))
        (fun i => x i + 1 / 4 * (1 / 2) ^ (k + 1)) (fun i => by linarith)
        (fun i => by linarith [hx i, mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hp]) fun i => by
          linarith [hx' i]
      have e2 := hadd (fun _ => 1 / 4 - 1 / 4 * (1 / 2) ^ (k + 1))
        (fun _ => 1 / 4 * (1 / 2) ^ (k + 1)) (fun i => by linarith) (fun i => by positivity)
        fun i => by linarith
      have h3 : 0 ≤ F fun i => x i + 1 / 4 * (1 / 2) ^ (k + 1) := h0 _ fun i =>
        ⟨by linarith [hx i, mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hp], by linarith [hx' i]⟩
      have e3 : ((fun _ : I => 1 / 4 - 1 / 4 * ((1 : ℝ) / 2) ^ (k + 1)) +
          fun i => x i + 1 / 4 * (1 / 2) ^ (k + 1)) = x + c := funext fun i => by
        show 1 / 4 - 1 / 4 * ((1 : ℝ) / 2) ^ (k + 1) + (x i + 1 / 4 * (1 / 2) ^ (k + 1)) =
          x i + 1 / 4
        ring
      have e4 : ((fun _ : I => 1 / 4 - 1 / 4 * ((1 : ℝ) / 2) ^ (k + 1)) +
          fun _ => 1 / 4 * (1 / 2) ^ (k + 1)) = c := funext fun i => by
        show 1 / 4 - 1 / 4 * ((1 : ℝ) / 2) ^ (k + 1) + 1 / 4 * (1 / 2) ^ (k + 1) = 1 / 4
        ring
      rw [e3] at e1
      rw [e4, small (k + 1)] at e2
      show _ ≤ F (x + c) - F c
      linarith
    have lim := ((Filter.tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 : ℝ) / 2) (by norm_num) (by norm_num))).const_mul (F c)
    rw [mul_zero] at lim
    have lim' := lim.neg
    rw [neg_zero] at lim'
    exact le_of_tendsto' lim' key
  -- one coordinate at a time
  have line : ∀ (i : I) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      G (Pi.single i (t / 4)) = G (Pi.single i (1 / 4)) * t := by
    intro i t ht
    have hs : ∀ u : ℝ, 0 ≤ u → ∀ j, 0 ≤ (Pi.single i u : I → ℝ) j := fun u hu j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same]
        exact hu
      · rw [Pi.single_eq_of_ne hj]
    have hs' : ∀ u v : ℝ, u ≤ v → 0 < v → ∀ j, (Pi.single i u : I → ℝ) j ≤ v :=
        fun u v hu hv j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same]
        exact hu
      · rw [Pi.single_eq_of_ne hj]
        exact hv.le
    have add : ∀ u v, 0 ≤ u → 0 ≤ v → u + v ≤ 1 → G (Pi.single i ((u + v) / 4)) =
        G (Pi.single i (u / 4)) + G (Pi.single i (v / 4)) := fun u v hu hv huv => by
      rw [add_div, Pi.single_add]
      refine Gadd _ _ (hs _ (by linarith)) (hs _ (by linarith)) fun j => ?_
      rw [← Pi.add_apply, ← Pi.single_add]
      exact (hs' _ (1 / 4) (by linarith) (by norm_num) j).trans_lt (by norm_num)
    have h := Steerability.additive_unitInterval_linear (fun u => G (Pi.single i (u / 4)))
      (fun u hu v hv huv => by
        have e := add u (v - u) hu.1 (sub_nonneg.2 huv) (by linarith [hv.2])
        rw [add_sub_cancel] at e
        show G _ ≤ G _
        rw [e]
        exact le_add_of_nonneg_right (Gnonneg _ (hs _ (by linarith)) fun j =>
          (hs' _ (1 / 4) (by linarith [hu.1, hv.2]) (by norm_num) j).trans_lt (by norm_num)))
      add t ht
    exact h
  have parts : ∀ x : I → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1 / 4) → ∀ s : Finset I,
      G (∑ i ∈ s, Pi.single i (x i)) = ∑ i ∈ s, G (Pi.single i (x i)) := by
    intro x hx s
    have val : ∀ (s : Finset I) (j : I), (∑ i ∈ s, (Pi.single i (x i) : I → ℝ)) j =
        if j ∈ s then x j else 0 := fun s j => by
      rw [Finset.sum_apply, Finset.sum_pi_single]
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      show F (0 + c) - F c = 0
      rw [zero_add, sub_self]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      refine Gadd _ _ (fun j => ?_) (fun j => ?_) fun j => ?_
      · rcases eq_or_ne j i with rfl | hj
        · rw [Pi.single_eq_same]
          exact (hx j).1
        · rw [Pi.single_eq_of_ne hj]
      · rw [val]
        split_ifs
        exacts [(hx j).1, le_rfl]
      · rw [val]
        rcases eq_or_ne j i with rfl | hj
        · rw [Pi.single_eq_same, ite_eq_right hi]
          linarith [(hx j).2]
        · rw [Pi.single_eq_of_ne hj]
          split_ifs
          · linarith [(hx j).2]
          · norm_num
  refine ⟨fun i => 4 * G (Pi.single i (1 / 4)), fun i => mul_nonneg (by norm_num)
    (Gnonneg _ (fun j => ?_) fun j => ?_), fun x hx => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same]
      norm_num
    · rw [Pi.single_eq_of_ne hj]
  · rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same]
      norm_num
    · rw [Pi.single_eq_of_ne hj]
      norm_num
  · have h1 := half x hx
    have h2 := half (fun i => x i / 2) fun i => ⟨half_pos (hx i).1, by linarith [(hx i).2]⟩
    have h3 := near (fun i => x i / 2 / 2) (fun i => half_pos (half_pos (hx i).1))
      fun i => by linarith [(hx i).2]
    have h4 := parts (fun i => x i / 2 / 2) (fun i => ⟨(half_pos (half_pos (hx i).1)).le, by
      linarith [(hx i).2]⟩) Finset.univ
    rw [Finset.univ_sum_single] at h4
    rw [h1, h2, ← h3, h4, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 := line i (x i) ⟨(hx i).1.le, (hx i).2.le⟩
    have e : x i / 2 / 2 = x i / 4 := by ring
    rw [e, h5]
    ring

/-! ### The rules of the single persons -/

/-- the probability of an action under the rule that serves one person alone.

* `I`, `A`: the principals, the actions (implicit)
* `α`, `i`: how firmly the robot assists each person, and the person
* `l`, `hl`, `x`: the menu, in which no action is listed twice, and the values
* `a`, `ha`: an action of the menu

The result is the formula. -/
theorem own_prob (α : I → ℝ) (i : I) {l : List A} (hl : l.Nodup) (x : A → I → ℝ) {a : A}
    (ha : a ∈ l) : actProb (ownRule α i) l x a =
      Real.exp (α i * x a i) / (l.map fun b => Real.exp (α i * x b i)).sum :=
  actProb_luceRule _ hl x ha

/-- the rule that serves one person alone is a rule.

* `I`, `A`: the principals, the actions (implicit)
* `α`, `i`: as in `ownRule`

The result is the laws of a rule. -/
theorem own_isRuleOn (α : I → ℝ) (i : I) :
    DataRule.IsRuleOn Set.univ (ownRule α i : DataRule (I → ℝ) A) :=
  luceRule_isRuleOn fun _ _ => Real.exp_pos _

/-- **The rules of the single persons can give any positive probabilities.**

* `I`, `A`: the principals, the actions (implicit)
* `α`, `hα`: how firmly the robot assists each person; no number is 0
* `l`, `hl`: a menu in which no action is listed twice
* `u`, `hu`, `h1`: the wanted probabilities, one for each action and each person; they are positive,
  and those of one person add up to 1
* `a`, `ha`, `i`: an action of the menu, and a person

The result: with the values `log u / α` the rule of person `i` gives the action its probability. -/
theorem own_reached {α : I → ℝ} (hα : ∀ i, α i ≠ 0) {l : List A} (hl : l.Nodup) {u : A → I → ℝ}
    (hu : ∀ b ∈ l, ∀ i, 0 < u b i) (h1 : ∀ i, (l.map fun b => u b i).sum = 1) {a : A} (ha : a ∈ l)
    (i : I) : actProb (ownRule α i) l (fun b i => Real.log (u b i) / α i) a = u a i := by
  have e : ∀ b ∈ l, Real.exp (α i * (Real.log (u b i) / α i)) = u b i := fun b hb => by
    rw [mul_div_cancel₀ _ (hα i), Real.exp_log (hu b hb i)]
  rw [own_prob α i hl _ ha, e a ha, List.map_congr_left e, h1, div_one]

/-- a sure action has no alternative.

* `I`, `A`: the principals, the actions (implicit)
* `α`, `i`, `l`, `hl`, `x`: as in `own_prob`
* `a`, `ha`, `b`, `hb`, `hab`: two different actions of the menu

The result: the rule of person `i` gives the first one a probability below 1. -/
theorem own_lt_one (α : I → ℝ) (i : I) {l : List A} (hl : l.Nodup) (x : A → I → ℝ) {a b : A}
    (ha : a ∈ l) (hb : b ∈ l) (hab : b ≠ a) : actProb (ownRule α i) l x a < 1 := by
  classical
  have h := (List.perm_cons_erase ha).map fun c => Real.exp (α i * x c i)
  have hp : 0 < ((l.erase a).map fun c => Real.exp (α i * x c i)).sum :=
    sum_map_pos_of_pos (List.ne_nil_of_mem ((List.mem_erase_of_ne hab).2 hb))
      fun _ _ => Real.exp_pos _
  have he := Real.exp_pos (α i * x a i)
  rw [own_prob α i hl x ha, h.sum_eq, List.map_cons, List.sum_cons,
    div_lt_one (add_pos he hp)]
  exact lt_add_of_pos_right _ hp

/-! ### The lottery -/

/-- a sum over a menu of sums over persons can be taken in the other order.

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`: `I` is finite
* `l`: the menu
* `f`: a number for each person and action

The result is the equation. -/
theorem listSum_persons [Fintype I] (l : List A) (f : I → A → ℝ) :
    (l.map fun a => ∑ i, f i a).sum = ∑ i, (l.map (f i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- the probability of an action under the lottery.

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`: `I` is finite
* `α`, `w`: as in `lotteryRule`
* `l`, `hl`, `x`, `a`, `ha`: as in `own_prob`

The result is the formula. -/
theorem lottery_prob [Fintype I] (α w : I → ℝ) {l : List A} (hl : l.Nodup) (x : A → I → ℝ) {a : A}
    (ha : a ∈ l) :
    actProb (lotteryRule α w) l x a = ∑ i, w i * actProb (ownRule α i) l x a :=
  FinDist.toFinsupp_ofFn hl _ ha

/-- **The lottery is a rule.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`: `I` is finite
* `α`: how firmly the robot assists each person
* `w`, `hw`, `h1`: the chances, not negative and with sum 1

The result is the laws of a rule. -/
theorem lottery_isRuleOn [Fintype I] (α : I → ℝ) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) : DataRule.IsRuleOn Set.univ (lotteryRule α w : DataRule (I → ℝ) A) where
  onList l x a _ h := by
    obtain ⟨u, hu, -⟩ := h
    obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hu
    exact (Prod.mk.inj hbe).1 ▸ hb
  reads l x x' _ h := by
    have e : ∀ i, ownRule α i l x = ownRule α i l x' := fun i => luceRule_reads _ h
    have e' : ∀ i a, actProb (ownRule α i) l x a = actProb (ownRule α i) l x' a := fun i a => by
      rw [actProb, actProb, e i]
    show FinDist.ofFn l _ = FinDist.ofFn l _
    exact congrArg _ (funext fun a => Finset.sum_congr rfl fun i _ => by rw [e' i a])
  prob l x hm := by
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (hw i) ((own_isRuleOn α i).actProb_nonneg hm a)
    · show ((l.map fun a => (a, ∑ i, w i * actProb (ownRule α i) l x a)).map Prod.snd).sum = 1
      rw [List.map_map]
      show (l.map fun a => ∑ i, w i * actProb (ownRule α i) l x a).sum = 1
      rw [listSum_persons, ← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.sum_map_mul_left, (own_isRuleOn α i).sum_actProb hm, mul_one]

/-- **A rule that reads the probabilities of the single persons' rules only, is a lottery.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`: there are at least three actions
* `α`, `hα`: how firmly the robot assists each person; no number is 0
* `R`, `hR`: the rule and its laws

The result: `R` meets `ReadsOwn` if and only if it is a lottery with some chances. -/
theorem lottery_iff [Fintype I] [DecidableEq I] (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {α : I → ℝ} (hα : ∀ i, α i ≠ 0) {R : DataRule (I → ℝ) A} (hR : R.IsRuleOn Set.univ) :
    ReadsOwn α R ↔ ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      SameOn Set.univ R (lotteryRule α w) := by
  classical
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨a, b, z, hab, haz, hbz⟩ := hA
    -- two actions
    have two : ∀ q : I → ℝ, (∀ i, 0 < q i ∧ q i < 1) → F q + F (fun i => 1 - q i) = 1 ∧
        0 ≤ F q := by
      intro q hq
      have hn : [a, b].Nodup := by simp [hab]
      set u : A → I → ℝ := fun c i => if c = a then q i else 1 - q i with hu
      have ua : u a = q := funext fun i => by simp [hu]
      have ub : u b = fun i => 1 - q i := funext fun i => by simp [hu, hab.symm]
      have hm : IsMenu Set.univ [a, b] fun c i => Real.log (u c i) / α i :=
        ⟨List.cons_ne_nil _ _, hn, fun _ _ => Set.mem_univ _⟩
      have hp : ∀ c ∈ [a, b], ∀ i, 0 < u c i := fun c _ i => by
        by_cases hc : c = a
        · simp only [hu, hc, ite_true]
          exact (hq i).1
        · simp only [hu, hc, ite_false]
          exact sub_pos.2 (hq i).2
      have h1 : ∀ i, ([a, b].map fun c => u c i).sum = 1 := fun i => by
        simp [ua, ub]
      have e : ∀ c ∈ [a, b], actProb R [a, b] (fun c i => Real.log (u c i) / α i) c = F (u c) :=
        fun c hc => (hF _ _ hm c hc).trans (congrArg F (funext fun i =>
          own_reached hα hn hp h1 hc i))
      have hs := hR.sum_actProb hm
      rw [List.map_congr_left e] at hs
      have h0 := hR.actProb_nonneg hm a
      rw [e a List.mem_cons_self, ua] at h0
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ua, ub] at hs
      exact ⟨hs, h0⟩
    -- three actions
    have three : ∀ q r : I → ℝ, (∀ i, 0 < q i) → (∀ i, 0 < r i) → (∀ i, q i + r i < 1) →
        F q + F r + F (fun i => 1 - (q i + r i)) = 1 := by
      intro q r hq hr hqr
      have hn : [a, b, z].Nodup := by simp [hab, haz, hbz]
      set u : A → I → ℝ := fun c i => if c = a then q i else if c = b then r i else
        1 - (q i + r i) with hu
      have ua : u a = q := funext fun i => by simp [hu]
      have ub : u b = r := funext fun i => by simp [hu, hab.symm]
      have uz : u z = fun i => 1 - (q i + r i) := funext fun i => by
        simp [hu, haz.symm, hbz.symm]
      have hm : IsMenu Set.univ [a, b, z] fun c i => Real.log (u c i) / α i :=
        ⟨List.cons_ne_nil _ _, hn, fun _ _ => Set.mem_univ _⟩
      have hp : ∀ c ∈ [a, b, z], ∀ i, 0 < u c i := fun c _ i => by
        simp only [hu]
        split_ifs
        exacts [hq i, hr i, sub_pos.2 (hqr i)]
      have h1 : ∀ i, ([a, b, z].map fun c => u c i).sum = 1 := fun i => by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ua, ub, uz]
        ring
      have e : ∀ c ∈ [a, b, z],
          actProb R [a, b, z] (fun c i => Real.log (u c i) / α i) c = F (u c) :=
        fun c hc => (hF _ _ hm c hc).trans (congrArg F (funext fun i =>
          own_reached hα hn hp h1 hc i))
      have hs := hR.sum_actProb hm
      rw [List.map_congr_left e] at hs
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ua, ub,
        uz] at hs
      linarith
    obtain ⟨w, hw, h⟩ := linear_of_cube (fun q hq => (two q hq).2) fun q r hq hr hqr => by
      have h1 := three q r hq hr hqr
      have h2 := (two (q + r) fun i => ⟨add_pos (hq i) (hr i), hqr i⟩).1
      simp only [Pi.add_apply] at h2
      linarith
    have hs : ∑ i, w i = 1 := by
      have h1 := (two (fun _ => 1 / 2) fun _ => by norm_num).1
      rw [h _ fun _ => by norm_num, h _ fun _ => by norm_num, ← Finset.sum_mul,
        ← Finset.sum_mul] at h1
      linarith
    refine ⟨w, hw, hs, fun l x hm c hc => ?_⟩
    by_cases hd : ∃ d ∈ l, d ≠ c
    · obtain ⟨d, hd, hdc⟩ := hd
      rw [hF l x hm c hc, h _ fun i => ⟨?_, own_lt_one α i hm.nodup x hc hd hdc⟩,
        lottery_prob α w hm.nodup x hc]
      rw [own_prob α i hm.nodup x hc]
      exact div_pos (Real.exp_pos _) (sum_map_pos_of_pos hm.ne_nil fun _ _ => Real.exp_pos _)
    · push Not at hd
      obtain rfl : l = [c] := by
        match l, hc, hm.nodup, hd with
        | [d], _, _, hd => rw [hd d List.mem_cons_self]
        | d :: e :: l, _, hn, hd =>
          have h1 := hd d List.mem_cons_self
          have h2 := hd e (List.mem_cons_of_mem _ List.mem_cons_self)
          simp [h1, h2] at hn
      have h1 := hR.sum_actProb hm
      have h2 := (lottery_isRuleOn α hw hs).sum_actProb hm
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1 h2
      rw [h1, h2]
  · rintro ⟨w, -, -, h⟩
    exact ⟨fun q => ∑ i, w i * q i, fun l x hm a ha =>
      (h l x hm a ha).trans (lottery_prob α w hm.nodup x ha)⟩

/-! ### Both ideas together -/

/-- a weighted sum in which one person has another number than all others.

* `I`: the principals (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `w`, `h1`: weights with sum 1
* `i`, `p`, `q`: the person, their number, and the number of all others

The result is the formula. -/
theorem sum_one_other [Fintype I] [DecidableEq I] {w : I → ℝ} (h1 : ∑ i, w i = 1) (i : I)
    (p q : ℝ) : ∑ j, w j * (if j = i then p else q) = w i * p + (1 - w i) * q := by
  have e : ∀ j, w j * (if j = i then p else q) =
      w j * q + if j = i then w j * (p - q) else 0 := fun j => by
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, h1, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- **If other actions do not matter for the ratio of two probabilities, a lottery is decided by one
person.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`: there are at least three actions
* `α`, `hα`: how firmly the robot assists each person; no number is 0
* `w`, `hw`, `h1`: the chances, not negative and with sum 1
* `h4`: the lottery meets `AxiomD4`

The result: some person has the chance 1. -/
theorem lottery_one [Fintype I] [DecidableEq I] (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {α : I → ℝ} (hα : ∀ i, α i ≠ 0) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (h4 : AxiomD4 Set.univ (lotteryRule α w : DataRule (I → ℝ) A)) :
    ∃ i, w i = 1 ∧ ∀ j, j ≠ i → w j = 0 := by
  classical
  obtain ⟨a, b, z, hab, haz, hbz⟩ := hA
  have hn2 : [a, b].Nodup := by simp [hab]
  have hn3 : [a, b, z].Nodup := by simp [hab, haz, hbz]
  have key : ∀ i, w i = 0 ∨ w i = 1 := by
    intro i
    set x : A → I → ℝ := fun c j => if j = i ∧ c = a then Real.log 2 / α j else 0 with hx
    have ea : ∀ j, Real.exp (α j * x a j) = if j = i then 2 else 1 := fun j => by
      by_cases hj : j = i
      · simp only [hx, hj, and_self, ite_true]
        rw [mul_div_cancel₀ _ (hα i), Real.exp_log two_pos]
      · simp [hx, hj]
    have eb : ∀ j, Real.exp (α j * x b j) = 1 := fun j => by simp [hx, hab.symm]
    have ez : ∀ j, Real.exp (α j * x z j) = 1 := fun j => by simp [hx, haz.symm]
    have hm2 : IsMenu Set.univ [a, b] x := ⟨List.cons_ne_nil _ _, hn2, fun _ _ => Set.mem_univ _⟩
    have hm3 : IsMenu Set.univ [a, b, z] x :=
      ⟨List.cons_ne_nil _ _, hn3, fun _ _ => Set.mem_univ _⟩
    have ha2 : a ∈ [a, b] := List.mem_cons_self
    have hb2 : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
    have ha3 : a ∈ [a, b, z] := List.mem_cons_self
    have hb3 : b ∈ [a, b, z] := List.mem_cons_of_mem _ List.mem_cons_self
    have p2a : actProb (lotteryRule α w) [a, b] x a = w i * (2 / 3) + (1 - w i) * (1 / 2) := by
      rw [lottery_prob α w hn2 x ha2, ← sum_one_other h1 i]
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      rw [own_prob α j hn2 x ha2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ea, eb]
      split_ifs <;> norm_num
    have p2b : actProb (lotteryRule α w) [a, b] x b = w i * (1 / 3) + (1 - w i) * (1 / 2) := by
      rw [lottery_prob α w hn2 x hb2, ← sum_one_other h1 i]
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      rw [own_prob α j hn2 x hb2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ea, eb]
      split_ifs <;> norm_num
    have p3a : actProb (lotteryRule α w) [a, b, z] x a =
        w i * (1 / 2) + (1 - w i) * (1 / 3) := by
      rw [lottery_prob α w hn3 x ha3, ← sum_one_other h1 i]
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      rw [own_prob α j hn3 x ha3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ea, eb, ez]
      split_ifs <;> norm_num
    have p3b : actProb (lotteryRule α w) [a, b, z] x b =
        w i * (1 / 4) + (1 - w i) * (1 / 3) := by
      rw [lottery_prob α w hn3 x hb3, ← sum_one_other h1 i]
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      rw [own_prob α j hn3 x hb3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ea, eb, ez]
      split_ifs <;> norm_num
    have h := h4 [a, b] [a, b, z] x hm2 hm3 a b ha2 hb2 ha3 hb3
    rw [p2a, p2b, p3a, p3b] at h
    have h0 : w i * (1 - w i) = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h0).symm
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra hn
    push Not at hn
    simp [hn] at h1
  have hi1 := (key i).resolve_left hi
  refine ⟨i, hi1, fun j hj => ?_⟩
  have h2 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
  rw [h1, hi1] at h2
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hw k).1 (by linarith) j
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- **A rule meets both ideas only if one person decides alone.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`: there are at least three actions
* `α`, `hα`: how firmly the robot assists each person; no number is 0
* `R`, `hR`: the rule and its laws

The result: the ratio of two probabilities does not depend on other actions, and the probability of
an action reads the probabilities of the single persons' rules only, if and only if the rule is the
own rule of one person. -/
theorem one_decides_iff [Fintype I] [DecidableEq I] (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {α : I → ℝ} (hα : ∀ i, α i ≠ 0) {R : DataRule (I → ℝ) A} (hR : R.IsRuleOn Set.univ) :
    (AxiomD4 Set.univ R ∧ ReadsOwn α R) ↔ ∃ i, SameOn Set.univ R (ownRule α i) := by
  constructor
  · rintro ⟨h4, h⟩
    obtain ⟨w, hw, h1, hs⟩ := (lottery_iff hA hα hR).1 h
    obtain ⟨i, hi, hj⟩ := lottery_one hA hα hw h1 fun l l' x hm hm' a b ha hb ha' hb' => by
      rw [← hs l x hm a ha, ← hs l x hm b hb, ← hs l' x hm' a ha', ← hs l' x hm' b hb']
      exact h4 l l' x hm hm' a b ha hb ha' hb'
    refine ⟨i, fun l x hm a ha => ?_⟩
    rw [hs l x hm a ha, lottery_prob α w hm.nodup x ha, Finset.sum_eq_single i
      (fun j _ hji => by rw [hj j hji, zero_mul]) fun h => absurd (Finset.mem_univ i) h, hi,
      one_mul]
  · rintro ⟨i, h⟩
    refine ⟨fun l l' x hm hm' a b ha hb ha' hb' => ?_, fun q => q i, h⟩
    rw [h l x hm a ha, h l x hm b hb, h l' x hm' a ha', h l' x hm' b hb']
    exact luceRule_axiomD4 _ _ l l' x hm hm' a b ha hb ha' hb'

/-! ### One sum -/

/-- a constant factor of the weights does not matter.

* `A`, `V`: the actions, the data (implicit)
* `D`: the admissible data
* `v`, `v'`, `c`, `hc`, `h`: two weights, the first one `c > 0` times the second one

The result: the two rules are the same on these data. -/
theorem luce_factor {V : Type} {D : Set V} {v v' : V → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ y ∈ D, v y = c * v' y) : SameOn D (luceRule v : DataRule V A) (luceRule v') := by
  intro l x hm a ha
  rw [actProb_luceRule v hm.nodup x ha, actProb_luceRule v' hm.nodup x ha, h _ (hm.mem a ha),
    List.map_congr_left fun b hb => h (x b) (hm.mem b hb), List.sum_map_mul_left,
    mul_div_mul_left _ _ hc.ne']

/-- **The sum rules, by axioms.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`: there are at least three actions
* `R`, `hR`: the rule and its laws

The result: a rule is positive, does not look at other actions for the ratio of two probabilities,
gives more to what is better for everybody, and does not read the zero of anybody's scale, if and
only if it is `∝ exp(∑_i α_i Q_i)` with some factors `α_i ≥ 0`. -/
theorem sum_iff [Fintype I] [DecidableEq I] (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {R : DataRule (I → ℝ) A} (hR : R.IsRuleOn Set.univ) :
    (AxiomD3 Set.univ R ∧ AxiomD4 Set.univ R ∧ AllAgree R ∧ NoZero R) ↔
      ∃ α : I → ℝ, (∀ i, 0 ≤ α i) ∧ SameOn Set.univ R (sumRule α) := by
  constructor
  · rintro ⟨h3, h4, hP, h0⟩
    have h2 : AxiomD2 Set.univ R := names_of_same hA hR h3 h4
      fun l x hm a ha b hb e => le_antisymm (hP l x hm b hb a ha (by rw [e]))
        (hP l x hm a ha b hb (by rw [e]))
    obtain ⟨v, hv, hs⟩ := luceForm_of_axioms hA hR h2 h3 h4
    obtain ⟨a₀, b₀, -, hab, -, -⟩ := hA
    have hv' : ∀ y, 0 < v y := fun y => hv y (Set.mem_univ y)
    have hmono : ∀ y z : I → ℝ, z ≤ y → v z ≤ v y := by
      intro y z h1
      obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab y z
      have hm : IsMenu Set.univ [a₀, b₀] x := isMenu_pair hab (Set.mem_univ _) (Set.mem_univ _)
      have ha : a₀ ∈ [a₀, b₀] := List.mem_cons_self
      have hb : b₀ ∈ [a₀, b₀] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
      have h := hP _ x hm a₀ ha b₀ hb (by rw [hxa, hxb]; exact h1)
      rw [hs _ x hm a₀ ha, hs _ x hm b₀ hb, (actProb_luceRule_pair v hab x).1,
        (actProb_luceRule_pair v hab x).2, hxa, hxb,
        div_le_div_iff_of_pos_right (add_pos (hv' y) (hv' z))] at h
      exact h
    have hq : ∀ (i : I) (c : ℝ) (y : I → ℝ),
        v (y + Pi.single i c) * v 0 = v (Pi.single i c) * v y := fun i c y => by
      have h := luceRule_ratio_of_invariant ⟨a₀, b₀, hab⟩ hv (hs.invariantUnder (h0 i c))
        (Set.mem_univ y) (Set.mem_univ 0) (Set.mem_univ _) (Set.mem_univ _)
      rwa [zero_add] at h
    -- one person
    have hv0 := hv' 0
    have one : ∀ i, ∃ k : ℝ, 0 ≤ k ∧ ∀ t : ℝ, v (Pi.single i t) = v 0 * Real.exp (k * t) := by
      intro i
      obtain ⟨h1, h2⟩ := additive_monotone_linear
        (fun t => Real.log (v (Pi.single i t)) - Real.log (v 0))
        (fun t u htu => sub_le_sub_right (Real.log_le_log (hv' _)
          (hmono _ _ (Pi.single_mono i htu))) _)
        fun t u => by
          have h := congrArg Real.log (hq i u (Pi.single i t))
          rw [← Pi.single_add, Real.log_mul (hv' _).ne' hv0.ne',
            Real.log_mul (hv' _).ne' (hv' _).ne'] at h
          linarith
      refine ⟨_, h1, fun t => ?_⟩
      rw [← h2 t, Real.exp_sub, Real.exp_log (hv' _), Real.exp_log hv0,
        mul_div_cancel₀ _ hv0.ne']
    choose α hα hαv using one
    have all : ∀ (y : I → ℝ) (s : Finset I), v (∑ i ∈ s, Pi.single i (y i)) =
        v 0 * Real.exp (∑ i ∈ s, α i * y i) := by
      intro y s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        have h := hq i (y i) (∑ j ∈ s, Pi.single j (y j))
        rw [ih, hαv, add_comm (∑ j ∈ s, Pi.single j (y j)) (Pi.single i (y i)),
          ← Finset.sum_insert (f := fun j => (Pi.single j (y j) : I → ℝ)) hi] at h
        rw [Finset.sum_insert (f := fun j => α j * y j) hi, Real.exp_add]
        refine mul_right_cancel₀ hv0.ne' (h.trans ?_)
        ring
    refine ⟨α, hα, fun l x hm a ha => (hs l x hm a ha).trans ?_⟩
    exact luce_factor hv0 (fun y _ => by
      have h := all y Finset.univ
      rwa [Finset.univ_sum_single] at h) l x hm a ha
  · rintro ⟨α, hα, h⟩
    have hp : ∀ y ∈ (Set.univ : Set (I → ℝ)), 0 < Real.exp (∑ i, α i * y i) :=
      fun _ _ => Real.exp_pos _
    refine ⟨fun l x hm a ha => ?_, fun l l' x hm hm' a b ha hb ha' hb' => ?_,
      fun l x hm a ha b hb hab => ?_, fun i c l x hm hm' a ha => ?_⟩
    · rw [h l x hm a ha]
      exact luceRule_axiomD3 hp l x hm a ha
    · rw [h l x hm a ha, h l x hm b hb, h l' x hm' a ha', h l' x hm' b hb']
      exact luceRule_axiomD4 _ _ l l' x hm hm' a b ha hb ha' hb'
    · rw [h l x hm a ha, h l x hm b hb, sumRule, actProb_luceRule _ hm.nodup x ha,
        actProb_luceRule _ hm.nodup x hb]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hab i) (hα i)))
        (sum_map_pos_of_pos hm.ne_nil fun _ _ => Real.exp_pos _).le
    · rw [h l x hm a ha, h l _ hm' a ha]
      have e : ∀ y : I → ℝ, Real.exp (∑ j, α j * (y + (Pi.single i c : I → ℝ)) j) =
          Real.exp (α i * c) * Real.exp (∑ j, α j * y j) := fun y => by
        rw [← Real.exp_add]
        congr 1
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [add_comm, Finset.sum_eq_single i (fun j _ hj => by
          rw [Pi.single_eq_of_ne hj, mul_zero]) fun h => absurd (Finset.mem_univ i) h,
          Pi.single_eq_same]
      rw [sumRule, actProb_luceRule _ hm.nodup _ ha, actProb_luceRule _ hm.nodup x ha, e,
        List.map_congr_left fun b _ => e (x b), List.sum_map_mul_left,
        mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-! ### What a lottery shares with the sum -/

/-- **With a lottery, what is at least as good for everybody is at least as probable.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`: `I` is finite
* `α`, `hα`: how firmly the robot assists each person, not negative
* `w`, `hw`: the chances, not negative

The result is `AllAgree`. -/
theorem lottery_agree [Fintype I] {α w : I → ℝ} (hα : ∀ i, 0 ≤ α i) (hw : ∀ i, 0 ≤ w i) :
    AllAgree (lotteryRule α w : DataRule (I → ℝ) A) := fun l x hm a ha b hb hab => by
  rw [lottery_prob α w hm.nodup x ha, lottery_prob α w hm.nodup x hb]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  rw [own_prob α i hm.nodup x ha, own_prob α i hm.nodup x hb]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hab i) (hα i)))
    (sum_map_pos_of_pos hm.ne_nil fun _ _ => Real.exp_pos _).le

/-- **With a lottery, a number that is added to all values of one person changes nothing.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `α`, `w`: how firmly the robot assists each person, and the chances

The result is `NoZero`. -/
theorem lottery_noZero [Fintype I] [DecidableEq I] (α w : I → ℝ) :
    NoZero (lotteryRule α w : DataRule (I → ℝ) A) := fun i c l x hm hm' a ha => by
  rw [lottery_prob α w hm.nodup _ ha, lottery_prob α w hm.nodup x ha]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ b, Real.exp (α j * (x b + (Pi.single i c : I → ℝ)) j) =
      Real.exp (α j * (Pi.single i c : I → ℝ) j) * Real.exp (α j * x b j) := fun b => by
    rw [← Real.exp_add, Pi.add_apply]
    congr 1
    ring
  rw [own_prob α j hm.nodup _ ha, own_prob α j hm.nodup x ha, e,
    List.map_congr_left fun b _ => e b, List.sum_map_mul_left,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

end SafeAgents.Constrained
