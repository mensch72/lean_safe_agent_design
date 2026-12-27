import Trial.Rules.WishesAsk
import Trial.Rules.PrincipalsWorst
import Trial.Rules.VersionsHiddenHierCoin
import Trial.Rules.HierGroups

/-!
# Small examples and remarks on the rules of the robot

* **The best action alone has no bound for small errors** (`best_no_bound`): if two actions are
  worth nearly the same, an error of any size above 0 decides which of them a robot takes that
  always takes the best one, and the two may differ by any amount in something else.
* **A gate** (`HiddenCoin.gate_values`): the robot leaves a gate open or shuts it. If it is open and
  a child goes there, the child gets hurt. Leaving it open is charged 1 if one asks what people may
  do at worst, 0 if one asks what nobody can undo, since the child may stay away, and the predicted
  chance if one trusts the prediction (`HiddenCoin.gate_guess`).
* **Two overseers** (`TwoTurns.two_overseers`): one can stop the robot only now, and the other one
  only later, each with the chance 1/2. The best of them prevents the harm with the chance 1/2, and
  one at a time they do so with 3/4.
* **One sum over the persons** (`sum_seven`): among the seven properties that single out the rule
  for the worst off first, the rule with one sum of the values, weighted by the numbers of humans,
  has six for all groups, and the seventh one as well if all actions have the same number of humans.
  If the numbers differ, an amount that is added to all values changes the probabilities
  (`sum_not_allRaised`).
* **Products of probabilities** (`pool_learn_iff`): if the probabilities of several persons are
  multiplied, each with an exponent, new evidence can be learnt before or after the pooling if and
  only if the exponents add up to 1. One sum of the values is the product with all exponents 1
  (`sum_is_product`), so with two or more persons it does not have this property (`sum_not_learn`).
* **The costly hint in numbers** (`Quest.hint_numbers`): what the principal gets on average is
  `64/17` without the hint and `244/65` with it, in units of `log 2 / α`.
-/

namespace SafeAgents.Constrained

open Finset WholeAgg

open WholeLow (lowOf lowOf_pos)

/-! ### Always the best action -/

/-- **A robot that always takes the best action has no bound for small errors.**

* `ε`, `hε`: the size of the error, positive
* `K`: any number

The result: there are two families of values for two actions that differ nowhere by more than `ε`,
such that each has exactly one best action, not the same one, and a third number for each action
that differs by `K` between the two best actions. -/
theorem best_no_bound {ε : ℝ} (hε : 0 < ε) (K : ℝ) : ∃ q q' u : Bool → ℝ,
    (∀ a, |q a - q' a| ≤ ε) ∧ ∃ a a', (∀ b, b ≠ a → q b < q a) ∧ (∀ b, b ≠ a' → q' b < q' a') ∧
      u a - u a' = K := by
  refine ⟨fun a => if a then ε else 0, fun a => if a then 0 else ε, fun a => if a then K else 0,
    fun a => ?_, true, false, fun b hb => ?_, fun b hb => ?_, by simp⟩
  · cases a <;> simp [abs_of_pos hε]
  · cases b
    · simpa using hε
    · exact absurd rfl hb
  · cases b
    · exact absurd rfl hb
    · simpa using hε

/-! ### One sum over the persons -/

variable {A : Type}

/-- **One sum**: the value of an action is the sum over the players of the number of humans times
the value.

* `m`: the pairs of a number of humans and a value

The result is a number. -/
noncomputable def groupSum (m : Multiset (ℝ × ℝ)) : ℝ := (m.map fun q => q.1 * q.2).sum

/-- The number of humans in a group.

* `m`: the pairs of a number of humans and a value

The result is a number. -/
noncomputable def headcount (m : Multiset (ℝ × ℝ)) : ℝ := (m.map fun q => q.1).sum

/-- **The rule with one sum**, for groups that may differ from action to action:
`π(a) ∝ exp(α ∑ ω Q(a))`.

* `A`: the actions
* `α`: how firmly the robot assists

The result is a rule that reads a group with values for each action. -/
noncomputable def oneSumRule (α : ℝ) : DataRule (Multiset (ℝ × ℝ)) A :=
  luceRule fun m => Real.exp (α * groupSum m)

/-- One more player adds a term to the sum.

* `q`: the pair of the player
* `m`: the others

The result is the equation. -/
theorem groupSum_cons (q : ℝ × ℝ) (m : Multiset (ℝ × ℝ)) :
    groupSum (q ::ₘ m) = q.1 * q.2 + groupSum m := by
  rw [groupSum, Multiset.map_cons, Multiset.sum_cons, groupSum]

/-- An amount that is added to all values raises the sum by this amount for each human.

* `t`: the amount
* `m`: the group

The result is the equation. -/
theorem groupSum_raise (t : ℝ) (m : Multiset (ℝ × ℝ)) :
    groupSum (raise t m) = groupSum m + t * headcount m := by
  induction m using Multiset.induction with
  | empty => simp [groupSum, headcount, raise]
  | cons q m ih =>
    have h1 : raise t (q ::ₘ m) = (q.1, q.2 + t) ::ₘ raise t m := by simp [raise]
    have h2 : headcount (q ::ₘ m) = q.1 + headcount m := by simp [headcount]
    rw [h1, groupSum_cons, groupSum_cons, ih, h2]
    ring

/-- A group has a positive number of humans.

* `m`: the group (implicit)
* `hm`: there is a player, and all numbers of humans are positive

The result is the inequality. -/
theorem headcount_pos {m : Multiset (ℝ × ℝ)} (hm : m ∈ groups) : 0 < headcount m := by
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hm.1
  obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hq
  have h1 : 0 ≤ headcount m' := Multiset.sum_nonneg fun x hx => by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    exact (hm.2 r (Multiset.mem_cons_of_mem hr)).le
  have h2 : headcount (q ::ₘ m') = q.1 + headcount m' := by simp [headcount]
  rw [h2]
  linarith [hm.2 q hq]

/-- Which of two actions is at least as probable under one sum.

* `A`: the actions (implicit)
* `α`, `hα`: how firmly the robot assists, positive
* `D`: what groups are allowed (implicit)
* `l`, `x`: the available actions and their groups (implicit)
* `hm`: they are a menu
* `a`, `ha`, `b`, `hb`: two available actions (`a` and `b` implicit)

The result: the action with the greater sum. -/
theorem oneSum_le {α : ℝ} (hα : 0 < α) {D : Set (Multiset (ℝ × ℝ))} {l : List A}
    {x : A → Multiset (ℝ × ℝ)} (hm : IsMenu D l x) {a b : A} (ha : a ∈ l) (hb : b ∈ l) :
    actProb (oneSumRule α) l x a ≤ actProb (oneSumRule α) l x b ↔
      groupSum (x a) ≤ groupSum (x b) := by
  rw [oneSumRule, actProb_luceRule _ hm.nodup x ha, actProb_luceRule _ hm.nodup x hb,
    div_le_div_iff_of_pos_right
      (sum_map_pos_of_pos hm.ne_nil fun _ _ => Real.exp_pos _), Real.exp_le_exp,
    mul_le_mul_iff_right₀ hα]

/-- **One sum has the seven properties of `worst_iff` if all actions have the same number of
humans**, and six of them in any case.

* `A`: the actions (implicit)
* `α`, `hα`: how firmly the robot assists, positive

The result: the names of the actions do not matter; every action has a positive probability; other
actions do not matter for the ratio of two probabilities; a player may be split into two; a further
player to whom all actions are worth the same does not change which of two actions is more probable;
of two actions with the same players the one with which everybody has the same amount more is more
probable; and among groups with the same number of humans an amount that is added to all values
changes nothing. -/
theorem sum_seven {α : ℝ} (hα : 0 < α) :
    AxiomD2 groups (oneSumRule α : DataRule (Multiset (ℝ × ℝ)) A) ∧
      AxiomD3 groups (oneSumRule α : DataRule (Multiset (ℝ × ℝ)) A) ∧
      AxiomD4 groups (oneSumRule α : DataRule (Multiset (ℝ × ℝ)) A) ∧
      SplitFree (oneSumRule α : DataRule (Multiset (ℝ × ℝ)) A) ∧
      OthersFree (oneSumRule α : DataRule (Multiset (ℝ × ℝ)) A) ∧
      RaiseCounts (oneSumRule α : DataRule (Multiset (ℝ × ℝ)) A) ∧
      ∀ n t : ℝ, InvariantUnder {m ∈ groups | headcount m = n} (raise t)
        (oneSumRule α : DataRule (Multiset (ℝ × ℝ)) A) := by
  refine ⟨luceRule_axiomD2 _ _, luceRule_axiomD3 fun _ _ => Real.exp_pos _, luceRule_axiomD4 _ _,
    fun ω ω' q m _ l x x' hm hm' b _ hxb hxb' hc a ha => ?_, fun q hq l x hm a ha b hb => ?_,
    fun l x hm a ha b hb t ht hab => ?_, fun n t l x hm hm' a ha => ?_⟩
  · have e : ∀ c ∈ l, groupSum (x' c) = groupSum (x c) := fun c hcl => by
      by_cases hcb : c = b
      · rw [hcb, hxb, hxb', groupSum_cons, groupSum_cons, groupSum_cons]
        ring
      · rw [hc c hcl hcb]
    rw [oneSumRule, actProb_luceRule _ hm'.nodup x' ha, actProb_luceRule _ hm.nodup x ha, e a ha,
      List.map_congr_left fun c hcl => by rw [e c hcl]]
  · have hm' : IsMenu groups l fun c => q ::ₘ x c := ⟨hm.ne_nil, hm.nodup, fun c hc =>
      ⟨Multiset.cons_ne_zero, fun r hr => by
        rcases Multiset.mem_cons.1 hr with rfl | hr
        · exact hq
        · exact (hm.mem c hc).2 r hr⟩⟩
    rw [oneSum_le hα hm' ha hb, oneSum_le hα hm ha hb, groupSum_cons, groupSum_cons,
      add_le_add_iff_left]
  · refine not_le.1 fun hba => ?_
    rw [oneSum_le hα hm ha hb, hab, groupSum_raise] at hba
    linarith [mul_pos ht (headcount_pos (hm.mem b hb))]
  · have e : ∀ c ∈ l, Real.exp (α * groupSum (raise t (x c))) =
        Real.exp (α * (t * n)) * Real.exp (α * groupSum (x c)) := fun c hc => by
      rw [← Real.exp_add, groupSum_raise, (hm.mem c hc).2]
      congr 1
      ring
    rw [oneSumRule, actProb_luceRule _ hm'.nodup _ ha, actProb_luceRule _ hm.nodup x ha, e a ha,
      List.map_congr_left e, List.sum_map_mul_left, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **If the numbers of humans differ, an amount that is added to all values changes the
probabilities under one sum.** The example: two actions, one with one human and the other one with
two, and all values 0. Both are equally probable, and no longer so if every value is 1.

* `A`: the actions (implicit)
* `a`, `b`, `hab`: two actions (`a` and `b` implicit)
* `α`, `hα`: how firmly the robot assists, positive

The result: the property fails. -/
theorem sum_not_allRaised {a b : A} (hab : a ≠ b) {α : ℝ} (hα : 0 < α) :
    ¬ AllRaised (oneSumRule α : DataRule (Multiset (ℝ × ℝ)) A) := fun h => by
  obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab ({(1, 0)} : Multiset (ℝ × ℝ)) {(2, 0)}
  have g : ∀ w v : ℝ, 0 < w → ({(w, v)} : Multiset (ℝ × ℝ)) ∈ groups := fun w v hw =>
    ⟨Multiset.singleton_ne_zero _, fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hw⟩
  have r : ∀ w v t : ℝ, raise t ({(w, v)} : Multiset (ℝ × ℝ)) = {(w, v + t)} := fun w v t => by
    simp [raise]
  have s : ∀ w v : ℝ, groupSum ({(w, v)} : Multiset (ℝ × ℝ)) = w * v := fun w v => by
    simp [groupSum]
  have hm : IsMenu groups [a, b] x := isMenu_pair hab (hxa ▸ g 1 0 one_pos) (hxb ▸ g 2 0 two_pos)
  have hm' : IsMenu groups [a, b] fun c => raise 1 (x c) :=
    isMenu_pair hab (by rw [hxa, r]; exact g _ _ one_pos) (by rw [hxb, r]; exact g _ _ two_pos)
  have h1 := h 1 [a, b] x hm hm' a List.mem_cons_self
  have hb : b ∈ [a, b] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have h2 := h 1 [a, b] x hm hm' b hb
  have h3 : actProb (oneSumRule α) [a, b] x b ≤ actProb (oneSumRule α) [a, b] x a := by
    rw [oneSum_le hα hm hb List.mem_cons_self, hxa, hxb, s, s]
    norm_num
  rw [← h1, ← h2, oneSum_le hα hm' hb List.mem_cons_self, hxa, hxb, r, r, s, s] at h3
  norm_num at h3

/-! ### Products of the probabilities of several persons -/

variable {I : Type} [Fintype I]

/-- **A product of the probabilities of several persons**, each with an exponent, up to a factor.

* `I`: the persons (implicit)
* `[Fintype I]`: there are finitely many persons
* `A`: the actions (implicit)
* `l`: the available actions
* `v`: the exponent of each person
* `p`: the probability that each person gives to each action
* `a`: the action

The result is the pooled probability of the action. -/
noncomputable def pool (l : List A) (v : I → ℝ) (p : I → A → ℝ) (a : A) : ℝ :=
  (∏ i, p i a ^ v i) / (l.map fun b => ∏ i, p i b ^ v i).sum

/-- **The probabilities after new evidence**: each one is multiplied by the chance of the evidence,
up to a factor.

* `A`: the actions (implicit)
* `l`: the available actions
* `e`: the chance of the evidence, for each action
* `p`: the probabilities before
* `a`: the action

The result is the new probability of the action. -/
noncomputable def learn (l : List A) (e p : A → ℝ) (a : A) : ℝ :=
  p a * e a / (l.map fun b => p b * e b).sum

/-- **Evidence can be learnt before or after the pooling if and only if the exponents add up to 1.**

* `I`: the persons (implicit)
* `[Fintype I]`: there are finitely many persons
* `A`: the actions (implicit)
* `l`: the available actions (implicit)
* `a`, `b`, `ha`, `hb`, `hab`: there are two of them (`a` and `b` implicit)
* `v`: the exponent of each person

The result: for all positive probabilities of the persons and all positive chances of the evidence
the pool of the new probabilities is the new probability of the pool, if and only if the exponents
add up to 1. -/
theorem pool_learn_iff {l : List A} {a b : A} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (v : I → ℝ) :
    (∀ (p : I → A → ℝ) (e : A → ℝ), (∀ i, ∀ c ∈ l, 0 < p i c) →
        (∀ i, (l.map fun c => p i c).sum = 1) → (∀ c ∈ l, 0 < e c) →
          ∀ c ∈ l, pool l v (fun i => learn l e (p i)) c = learn l e (pool l v p) c) ↔
      ∑ i, v i = 1 := by
  classical
  -- what pooling makes of the new probabilities
  have key : ∀ (p : I → A → ℝ) (e : A → ℝ), (∀ i, ∀ c ∈ l, 0 < p i c) → (∀ c ∈ l, 0 < e c) →
      ∃ k : ℝ, 0 < k ∧ ∀ c ∈ l, ∏ i, learn l e (p i) c ^ v i =
        k * ((∏ i, p i c ^ v i) * e c ^ ∑ i, v i) := by
    intro p e hp he
    have hs : ∀ i, 0 < (l.map fun c => p i c * e c).sum := fun i =>
      sum_map_pos_of_pos (List.ne_nil_of_mem ha) fun c hc => mul_pos (hp i c hc) (he c hc)
    refine ⟨∏ i, ((l.map fun c => p i c * e c).sum ^ v i)⁻¹,
      prod_pos fun i _ => inv_pos.2 (Real.rpow_pos_of_pos (hs i) _), fun c hc => ?_⟩
    have h1 : ∀ i, learn l e (p i) c ^ v i =
        ((l.map fun c => p i c * e c).sum ^ v i)⁻¹ * (p i c ^ v i * e c ^ v i) := fun i => by
      rw [learn, Real.div_rpow (mul_pos (hp i c hc) (he c hc)).le (hs i).le,
        Real.mul_rpow (hp i c hc).le (he c hc).le]
      ring
    rw [prod_congr rfl fun i _ => h1 i, prod_mul_distrib, prod_mul_distrib,
      Real.rpow_sum_of_pos (he c hc)]
  have pos : ∀ p : I → A → ℝ, (∀ i, ∀ c ∈ l, 0 < p i c) → ∀ c ∈ l, 0 < ∏ i, p i c ^ v i :=
    fun p hp c hc => prod_pos fun i _ => Real.rpow_pos_of_pos (hp i c hc) _
  constructor
  · intro h
    have hn : (0 : ℝ) < l.length := Nat.cast_pos.2 (List.length_pos_of_mem ha)
    have hp : ∀ i : I, ∀ c ∈ l, 0 < (fun _ : I => fun _ : A => (1 : ℝ) / l.length) i c :=
      fun _ _ _ => div_pos one_pos hn
    have he : ∀ c ∈ l, (0 : ℝ) < if c = a then 2 else 1 := fun c _ => by split_ifs <;> norm_num
    have h1 := h (fun _ _ => 1 / l.length) (fun c => if c = a then 2 else 1) hp
      (fun _ => by simp [hn.ne']) he
    obtain ⟨k, hk, hkc⟩ := key _ _ hp he
    have q0 : 0 < (∏ _i : I, (1 / (l.length : ℝ)) ^ v _i) := pos _ hp a ha
    have ea := h1 a ha
    have eb := h1 b hb
    have d1 : 0 < (l.map fun c => ∏ i, learn l (fun c => if c = a then 2 else 1)
        (fun _ : A => 1 / (l.length : ℝ)) c ^ v i).sum :=
      sum_map_pos_of_pos (List.ne_nil_of_mem ha) fun c hc => by
        rw [hkc c hc]
        exact mul_pos hk (mul_pos (pos _ hp c hc) (Real.rpow_pos_of_pos (he c hc) _))
    have hq : ∀ c ∈ l, 0 < pool l v (fun _ _ => 1 / (l.length : ℝ)) c := fun c hc =>
      div_pos (pos _ hp c hc) (sum_map_pos_of_pos (List.ne_nil_of_mem ha) (pos _ hp))
    have d2 : 0 < (l.map fun c => pool l v (fun _ _ => 1 / (l.length : ℝ)) c *
        if c = a then 2 else 1).sum :=
      sum_map_pos_of_pos (List.ne_nil_of_mem ha) fun c hc => mul_pos (hq c hc) (he c hc)
    have eq : pool l v (fun _ _ => 1 / (l.length : ℝ)) a =
        pool l v (fun _ _ => 1 / (l.length : ℝ)) b := rfl
    obtain ⟨D₁, hD₁, e₁⟩ : ∃ D : ℝ, 0 < D ∧ ∀ c, pool l v (fun _ => learn l
        (fun c => if c = a then 2 else 1) fun _ => 1 / (l.length : ℝ)) c =
          (∏ i, learn l (fun c => if c = a then 2 else 1) (fun _ => 1 / (l.length : ℝ)) c ^ v i) /
            D := ⟨_, d1, fun _ => rfl⟩
    obtain ⟨D₂, hD₂, e₂⟩ : ∃ D : ℝ, 0 < D ∧ ∀ c, learn l (fun c => if c = a then 2 else 1)
        (pool l v fun _ _ => 1 / (l.length : ℝ)) c =
          pool l v (fun _ _ => 1 / (l.length : ℝ)) c * (if c = a then 2 else 1) / D :=
      ⟨_, d2, fun _ => rfl⟩
    rw [e₁, e₂, hkc a ha, div_eq_div_iff hD₁.ne' hD₂.ne'] at ea
    rw [e₁, e₂, hkc b hb, div_eq_div_iff hD₁.ne' hD₂.ne'] at eb
    simp only [ite_true, hab.symm, ite_false, Real.one_rpow, mul_one] at ea eb
    rw [eq] at ea
    have e2 : (2 : ℝ) ^ ∑ i, v i = 2 ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have h3 := pos _ hp a ha
      have h4 : k * ((∏ i, (1 / (l.length : ℝ)) ^ v i) * (2 : ℝ) ^ ∑ i, v i) =
          k * (∏ i, (1 / (l.length : ℝ)) ^ v i) * 2 := by
        refine mul_right_cancel₀ hD₂.ne' (ea.trans ?_)
        rw [mul_assoc, mul_comm (2 : ℝ), ← mul_assoc, ← eb]
        ring
      have h5 : k * (∏ i, (1 / (l.length : ℝ)) ^ v i) ≠ 0 := (mul_pos hk q0).ne'
      exact mul_left_cancel₀ h5 ((mul_assoc _ _ _).trans h4)
    exact (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective e2
  · intro h p e hp _ he c hc
    obtain ⟨k, hk, hkc⟩ := key p e hp he
    have S0 : 0 < (l.map fun b => ∏ i, p i b ^ v i).sum :=
      sum_map_pos_of_pos (List.ne_nil_of_mem ha) (pos p hp)
    have hS : (l.map fun b => ∏ i, learn l e (p i) b ^ v i) =
        l.map fun b => k * ((∏ i, p i b ^ v i) * e b) := List.map_congr_left fun b hb => by
      rw [hkc b hb, h, Real.rpow_one]
    have hT : (l.map fun b => pool l v p b * e b) =
        l.map fun b => (l.map fun b => ∏ i, p i b ^ v i).sum⁻¹ * ((∏ i, p i b ^ v i) * e b) :=
      List.map_congr_left fun b _ => by
        rw [pool]
        ring
    rw [pool, learn, hS, hT, hkc c hc, h, Real.rpow_one, List.sum_map_mul_left,
      List.sum_map_mul_left, mul_div_mul_left _ _ hk.ne', pool,
      show (∏ i, p i c ^ v i) / (l.map fun b => ∏ i, p i b ^ v i).sum * e c =
        (l.map fun b => ∏ i, p i b ^ v i).sum⁻¹ * ((∏ i, p i c ^ v i) * e c) by ring,
      mul_div_mul_left _ _ (inv_pos.2 S0).ne']

/-- **One sum of the values is the product of the probabilities of the persons**, with all exponents
1.

* `I`: the persons (implicit)
* `[Fintype I]`: there are finitely many persons
* `A`: the actions (implicit)
* `α`: how firmly the robot assists each person
* `l`, `hl`: the available actions, none of them listed twice (`l` implicit)
* `x`: the value of each action for each person
* `a`, `ha`: an available action (`a` implicit)

The result is the equation of the two probabilities. -/
theorem sum_is_product (α : I → ℝ) {l : List A} (hl : l.Nodup) (x : A → I → ℝ) {a : A}
    (ha : a ∈ l) : actProb (sumRule α) l x a =
      pool l (fun _ => 1) (fun i b => actProb (ownRule α i) l x b) a := by
  have h1 : ∀ b ∈ l, ∏ i, actProb (ownRule α i) l x b ^ (1 : ℝ) =
      (∏ i, (l.map fun b => Real.exp (α i * x b i)).sum)⁻¹ * Real.exp (∑ i, α i * x b i) :=
    fun b hb => by
      rw [Real.exp_sum, ← prod_inv_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [Real.rpow_one, own_prob α i hl x hb]
      ring
  have h2 : (∏ i, (l.map fun b => Real.exp (α i * x b i)).sum)⁻¹ ≠ 0 :=
    inv_ne_zero (prod_pos fun i _ =>
      sum_map_pos_of_pos (List.ne_nil_of_mem ha) fun _ _ => Real.exp_pos _).ne'
  rw [pool, h1 a ha, List.map_congr_left h1, List.sum_map_mul_left, mul_div_mul_left _ _ h2]
  exact actProb_luceRule _ hl x ha

/-- **With two or more persons, one sum does not let evidence be learnt before or after the
pooling.**

* `I`: the persons (implicit)
* `[Fintype I]`: there are finitely many persons
* `hI`: there are at least two
* `A`: the actions (implicit)
* `l`: the available actions (implicit)
* `a`, `b`, `ha`, `hb`, `hab`: there are two of them (`a` and `b` implicit)

The result: the property fails for the product with all exponents 1. -/
theorem sum_not_learn (hI : 2 ≤ Fintype.card I) {l : List A} {a b : A} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) :
    ¬ ∀ (p : I → A → ℝ) (e : A → ℝ), (∀ i, ∀ c ∈ l, 0 < p i c) →
        (∀ i, (l.map fun c => p i c).sum = 1) → (∀ c ∈ l, 0 < e c) →
          ∀ c ∈ l, pool l (fun _ => 1) (fun i => learn l e (p i)) c =
            learn l e (pool l (fun _ => 1) p) c := fun h => by
  have h1 := (pool_learn_iff ha hb hab (fun _ : I => (1 : ℝ))).1 h
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  have h2 : Fintype.card I = 1 := by exact_mod_cast h1
  omega

/-! ### The costly hint in numbers -/

namespace Quest

/-- **What the hint costs**: the example of `hint_can_hurt` in numbers.

* `α`, `hα`: the strength of the help, positive (`α` implicit)

The result: without the hint the principal gets `64/17` on average, and after a hint that tells the
type `244/65`, both in units of `log 2 / α`. -/
theorem hint_numbers {α : ℝ} (hα : 0 < α) :
    meanWay α (agree α) (two true false) (fun _ => 1 / 2) (agree α) =
        64 / 17 * (Real.log 2 / α) ∧
      ∑ σ : Fin 2, 1 / 2 * meanWay α (agree α) (two true false) (Pi.single σ 1) (agree α) =
        244 / 65 * (Real.log 2 / α) := by
  have h0 : ∀ θ, agree α θ false = 0 := fun θ => by simp [agree]
  have ex : ∀ k : ℕ, Real.exp (α * (Real.log 2 / α * k)) = 2 ^ k := fun k => by
    have h1 : Real.exp (Real.log 2 * k) = 2 ^ k := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [← h1]
    congr 1
    field_simp
  have s0 : ∑ θ : Fin 2, (Pi.single 0 1 : Fin 2 → ℝ) θ * agree α θ true =
      Real.log 2 / α * 2 := by simp [Fin.sum_univ_two, agree]
  have s1 : ∑ θ : Fin 2, (Pi.single 1 1 : Fin 2 → ℝ) θ * agree α θ true =
      Real.log 2 / α * 6 := by simp [Fin.sum_univ_two, agree]
  have s2 : ∑ θ : Fin 2, (fun _ => 1 / 2 : Fin 2 → ℝ) θ * agree α θ true =
      Real.log 2 / α * 4 := by
    simp [Fin.sum_univ_two, agree]
    ring
  have e2 := ex 2
  have e4 := ex 4
  have e6 := ex 6
  push_cast at e2 e4 e6
  constructor
  · rw [meanWay_two α _ h0 (by norm_num [Fin.sum_univ_two]), s2, e4]
    ring
  · rw [Fin.sum_univ_two, meanWay_two α _ h0 (by simp), meanWay_two α _ h0 (by simp), s0, s1, e2,
      e6]
    ring

end Quest

end SafeAgents.Constrained

/-! ### What the robot can promise: a gate -/

namespace SafeAgents.OpenHier.HiddenCoin

open Hierarchy Constrained Responsibility

/-- **A gate and a child.** The robot leaves the gate open (`true`) or shuts it, and the child goes
there (`true`) or stays away. In the end the state `some true` means that the child is hurt: the
gate was open and the child went there.

The result: what the child may do, and what follows from it. -/
noncomputable def gateWays : Reactions Unit CoinSt Bool Bool where
  may _ := [false, true]
  law _ _ a c := Meas.pure (1, some (a && c))

/-- What the child may do obeys its laws.

The result is `Reactions.Ok`. -/
theorem gateWays_ok : gateWays.Ok coinData where
  ne_nil _ _ := List.cons_ne_nil _ _
  prob _ _ _ _ _ _ _ := Meas.isProb_pure _
  leads s hs a _ c _ := by
    obtain ⟨up, rfl⟩ := moves_coin hs
    intro m hm
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact Nat.add_lt_add_right one_lt_two _

/-- **The robot's forecast of the child**: it goes to the gate with a certain chance.

* `p`: the chance

The result: one thing that may happen, with the law that follows from the forecast. -/
noncomputable def gateForecast (p : ℝ) : Reactions Unit CoinSt Bool Unit where
  may _ := [()]
  law _ _ a _ := p • Meas.pure (1, some a) + (1 - p) • Meas.pure (1, some false)

/-- The forecast obeys the laws.

* `p`, `h0`, `h1`: the chance, between 0 and 1 (`p` implicit)

The result is `Reactions.Ok`. -/
theorem gateForecast_ok {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (gateForecast p).Ok coinData where
  ne_nil _ _ := List.cons_ne_nil _ _
  prob _ _ _ _ _ _ _ :=
    WholeLow.isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨h0, h1⟩
  leads s hs a _ c _ := by
    obtain ⟨up, rfl⟩ := moves_coin hs
    intro m hm
    have h2 : m = (1, some a) ∨ m = (1, some false) := by
      classical
      rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
      · exact .inl (Finset.mem_singleton.1
          (Finsupp.support_single_subset (Finsupp.support_smul h)))
      · exact .inr (Finset.mem_singleton.1
          (Finsupp.support_single_subset (Finsupp.support_smul h)))
    rcases h2 with rfl | rfl <;> exact Nat.add_lt_add_right one_lt_two _

/-- What follows from the choices at the gate.

* `f`, `hf`: a function that is the harm at the end (`f` implicit)
* `a`: what the robot does
* `c`: what the child does

The result is an equation. -/
theorem after_gate {f : Sit Unit CoinSt → ℝ}
    (hf : ∀ s, coinData.base.hand s = none → coinData.base.atEdge s = true → f s = sameSide s)
    (a c : Bool) : gateWays.after f begin a c = if a && c then 1 else 0 := by
  show Meas.expect (Meas.pure ((1 : ℝ), some (a && c))) (fun m => f [⟨(), m.2⟩]) = _
  rw [Meas.expect_pure, hf _ (by simp [hand, exitStep, coinData, showSide]) rfl]
  cases a <;> cases c <;> rfl

/-- What follows from the choice of the robot under the forecast.

* `p`: the chance that the child goes there
* `f`, `hf`: a function that is the harm at the end (`f` implicit)
* `a`: what the robot does

The result is an equation. -/
theorem after_forecast (p : ℝ) {f : Sit Unit CoinSt → ℝ}
    (hf : ∀ s, coinData.base.hand s = none → coinData.base.atEdge s = true → f s = sameSide s)
    (a : Bool) : (gateForecast p).after f begin a () = if a then p else 0 := by
  show Meas.expect (p • Meas.pure ((1 : ℝ), some a) + (1 - p) • Meas.pure ((1 : ℝ), some false))
    (fun m : ℝ × Option Bool => f [⟨(), m.2⟩]) = _
  have h1 : ∀ b : Bool, f [⟨(), some b⟩] = if b then 1 else 0 := fun b => by
    rw [hf _ (by simp [hand, exitStep, coinData, showSide]) rfl]
    cases b <;> rfl
  rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, Meas.expect_pure, h1,
    h1]
  cases a <;> simp

/-- **What it counts to leave the gate open**, if the child may do anything.

The result: the robot can surely keep the child from harm (`W = 0`), and to leave the gate open
raises this number by 1. The least chance of harm if the child helps does not rise, since the child
may stay away. -/
theorem gate_values : coinData.worst gateWays sameSide begin = 0 ∧
    coinData.worstRise gateWays sameSide begin true = 1 ∧
    coinData.helpRise gateWays sameSide begin true = 0 := by
  have w1 : ∀ a, gateWays.afterWorst (coinData.worst gateWays sameSide) begin a =
      if a then 1 else 0 := fun a => by
    have h : ∀ c, gateWays.after (coinData.worst gateWays sameSide) begin a c =
        if a && c then 1 else 0 := after_gate (fun s hs he => worst_edge hs he) a
    refine le_antisymm (lmax_le _ (List.cons_ne_nil _ _) fun c _ => ?_) ?_
    · show gateWays.after _ begin a c ≤ _
      rw [h]
      cases a <;> cases c <;> norm_num
    · refine le_trans ?_ (le_lmax _ (show true ∈ [false, true] by simp))
      show _ ≤ gateWays.after _ begin a true
      rw [h]
      cases a <;> norm_num
  have w2 : ∀ a, gateWays.afterHelp (coinData.helped gateWays sameSide) begin a = 0 := fun a => by
    have h : ∀ c, gateWays.after (coinData.helped gateWays sameSide) begin a c =
        if a && c then 1 else 0 := after_gate (fun s hs he => helped_edge hs he) a
    refine le_antisymm ((lmin_le _ (show false ∈ [false, true] by simp)).trans ?_)
      (le_lmin _ (List.cons_ne_nil _ _) fun c _ => ?_)
    · show gateWays.after _ begin a false ≤ 0
      rw [h]
      cases a <;> norm_num
    · show 0 ≤ gateWays.after _ begin a c
      rw [h]
      split_ifs <;> norm_num
  have h0 : coinData.worst gateWays sameSide begin = 0 := by
    rw [worst_move gateWays_ok begin_moves]
    refine le_antisymm ((lmin_le _ (Finset.mem_toList.2 (Finset.mem_univ false))).trans
      ((w1 false).le.trans (by norm_num))) (le_lmin _ menu_begin fun a _ => ?_)
    rw [w1]
    split_ifs <;> norm_num
  have h1 : coinData.helped gateWays sameSide begin = 0 := by
    rw [helped_move gateWays_ok begin_moves]
    refine le_antisymm ((lmin_le _ (Finset.mem_toList.2 (Finset.mem_univ false))).trans ?_)
      (le_lmin _ menu_begin fun a _ => ?_) <;> rw [w2]
  refine ⟨h0, ?_, ?_⟩
  · rw [worstRise, w1, h0]
    norm_num
  · rw [helpRise, w2, h1, sub_zero]

/-- **What it counts to leave the gate open, by the robot's forecast.**

The result: if the robot thinks that a child goes there with the chance `1/1000`, to leave the gate
open counts `1/1000`. -/
theorem gate_guess :
    coinData.worstRise (gateForecast (1 / 1000)) sameSide begin true = 1 / 1000 := by
  have ok := gateForecast_ok (p := 1 / 1000) (by norm_num) (by norm_num)
  have w1 : ∀ a, (gateForecast (1 / 1000)).afterWorst
      (coinData.worst (gateForecast (1 / 1000)) sameSide) begin a =
      if a then 1 / 1000 else 0 := fun a => by
    have h := after_forecast (1 / 1000) (f := coinData.worst (gateForecast (1 / 1000)) sameSide)
      (fun s hs he => worst_edge hs he) a
    refine le_antisymm (lmax_le _ (List.cons_ne_nil _ _) fun c _ => h.le) ?_
    exact h.ge.trans (le_lmax _ (List.mem_singleton_self ()))
  have h0 : coinData.worst (gateForecast (1 / 1000)) sameSide begin = 0 := by
    rw [worst_move ok begin_moves]
    refine le_antisymm ((lmin_le _ (Finset.mem_toList.2 (Finset.mem_univ false))).trans
      ((w1 false).le.trans (by norm_num))) (le_lmin _ menu_begin fun a _ => ?_)
    rw [w1]
    split_ifs <;> norm_num
  rw [worstRise, w1, h0]
  norm_num

end SafeAgents.OpenHier.HiddenCoin

/-! ### Two overseers, one now and one later -/

namespace SafeAgents.OpenHier.TwoTurns

open Hierarchy Constrained Responsibility

/-- **The states**: the robot can be stopped now, or later, or it is over, with or without harm. -/
inductive Turn
  /-- the first move -/
  | now
  /-- the second move -/
  | later
  /-- it is over

  * `harm`: whether harm has happened -/
  | ended (harm : Bool)
  deriving DecidableEq

/-- What comes next if nobody stops the robot.

The result: the second move after the first one, and harm after the second one. -/
def onward : Turn → Turn
  | .now => .later
  | .later => .ended true
  | .ended b => .ended b

/-- The states of the only model.

The result is a type. -/
abbrev TurnSt (_ : Unit) : Type := Turn

/-- **Two moves**, in which the robot has one action. If nobody stops it, there is harm at the end.

The result is a model with the states of `Turn`. -/
noncomputable def twoMoves : WayModel ℝ ℝ Unit Unit Unit Turn where
  terminal x := match x with
    | .ended _ => true
    | _ => false
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf x _ := Meas.pure (1, onward x)
  rank x := match x with
    | .now => 2
    | .later => 1
    | .ended _ => 0

/-- The data of the hierarchy with this one model; all numbers are 1.

The result is the data. -/
noncomputable def turnData : OpenHier Unit Unit Unit Unit TurnSt where
  base :=
    { model := fun _ => twoMoves
      humans := fun _ => 1
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ x => Meas.pure x
      rank := fun s => (s.map fun ix => twoMoves.rank ix.2 + 1).sum }
  aimOf _ _ _ _ _ := 0
  par := ⟨1, 1, 1, 1, 1, 1, 1⟩
  edgeV _ _ := 1
  edgeVL _ := 1

/-- **An overseer who can stop the robot in one move only, with the chance 1/2.**

* `x`: the state in which they can do so

The result: they can try (`true`) or not, and what follows from it. -/
noncomputable def stopsAt (x : Turn) : HierOverseer Unit Bool Unit TurnSt where
  orders _ _ := [false, true]
  ordered _ y _ b := if b = true ∧ y = x then
      (1 / 2 : ℝ) • Meas.pure (1, .ended false) + (1 / 2 : ℝ) • Meas.pure (1, onward y)
    else Meas.pure (1, onward y)

/-- The situations with harm.

The result: whether there is harm. -/
def harmDone : Sit Unit TurnSt → Bool
  | ⟨_, .ended true⟩ :: _ => true
  | _ => false

/-- What an overseer can prevent when it is over.

* `B`, `W`: their orders, and the overseer (`B` implicit)
* `b`: whether there is harm

The result: 0 if there is harm, else 1. -/
theorem prevents_ended {B : Type} (W : HierOverseer Unit B Unit TurnSt) (b : Bool) :
    W.prevents turnData harmDone (fun _ _ => 1) [⟨(), .ended b⟩] = if b then 0 else 1 := by
  rw [HierOverseer.prevents, back_edge _ _ _ (by simp [hand, exitStep, turnData, twoMoves]) rfl]
  cases b <;> rfl

/-- What an overseer can prevent before a move: the best mean over their orders.

* `B`, `W`: their orders, and the overseer (`B` implicit)
* `x`, `hx`: a state that is not the end (`x` implicit)
* `g`, `hg`: what they can prevent in the later states (`g` implicit)
* `hW`: the move leads to a later state

The result is the equation. -/
theorem prevents_before {B : Type} (W : HierOverseer Unit B Unit TurnSt) {x : Turn}
    (hx : twoMoves.terminal x = false) {g : Turn → ℝ}
    (hg : ∀ y, twoMoves.rank y < twoMoves.rank x →
      W.prevents turnData harmDone (fun _ _ => 1) [⟨(), y⟩] = g y)
    (hW : ∀ b ∈ W.orders () x, ∀ m ∈ (W.ordered () x () b).support,
      twoMoves.rank m.2 < twoMoves.rank x) :
    W.prevents turnData harmDone (fun _ _ => 1) [⟨(), x⟩] =
      lmax (fun b => Meas.expect (W.ordered () x () b) fun m => g m.2) (W.orders () x) := by
  have hs : turnData.Moves [⟨(), x⟩] := by
    refine ⟨?_, ?_⟩
    · cases x <;> simp_all [hand, enterStep, turnData, twoMoves]
    · cases x <;> simp_all [atEdge, turnData, twoMoves]
  rw [HierOverseer.prevents, back_move _ _ _ hs]
  refine lmax_congr _ fun b hb => ?_
  show HierProposal.meanAct (Finset.univ : Finset Unit) _ _ = _
  rw [HierProposal.meanAct, Fintype.sum_unique, one_mul]
  show Meas.expect (W.ordered () x () b) _ = _
  refine Meas.expect_congr fun m hm => ?_
  have h := hW b hb m hm
  have h1 : turnData.base.rank [⟨(), m.2⟩] < turnData.base.rank [⟨(), x⟩] := by
    simpa [turnData] using h
  beta_reduce
  rw [ite_eq_left h1]
  exact hg m.2 h

/-- The mean after an order to one who can stop the robot in one move only.

* `x`: the state in which they can do so
* `y`: the present state
* `b`: whether they try
* `g`: a number for each state

The result is the equation. -/
theorem expect_stopsAt (x y : Turn) (b : Bool) (g : Turn → ℝ) :
    Meas.expect ((stopsAt x).ordered () y () b) (fun m => g m.2) =
      if b = true ∧ y = x then 1 / 2 * g (.ended false) + 1 / 2 * g (onward y)
      else g (onward y) := by
  by_cases h : b = true ∧ y = x
  · have e : (stopsAt x).ordered () y () b =
        (1 / 2 : ℝ) • Meas.pure (1, .ended false) + (1 / 2 : ℝ) • Meas.pure (1, onward y) :=
      ite_eq_left h
    rw [e, ite_eq_left h, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
      Meas.expect_pure, smul_eq_mul, smul_eq_mul]
  · have e : (stopsAt x).ordered () y () b = Meas.pure (1, onward y) := ite_eq_right h
    rw [e, ite_eq_right h, Meas.expect_pure]

/-- Each move leads to a later state.

* `x`: the state in which the overseer can stop the robot
* `y`, `hy`: the present state, not the end (`y` implicit)
* `b`: whether they try
* `m`, `hm`: a duration and a next state with a positive chance (`m` implicit)

The result is an inequality. -/
theorem stopsAt_later (x : Turn) {y : Turn} (hy : twoMoves.terminal y = false) (b : Bool)
    {m : ℝ × Turn} (hm : m ∈ ((stopsAt x).ordered () y () b).support) :
    twoMoves.rank m.2 < twoMoves.rank y := by
  have h1 : m = (1, .ended false) ∨ m = (1, onward y) := by
    classical
    by_cases h : b = true ∧ y = x
    · have e : (stopsAt x).ordered () y () b = (1 / 2 : ℝ) • Meas.pure (1, .ended false) +
          (1 / 2 : ℝ) • Meas.pure (1, onward y) := ite_eq_left h
      rw [e] at hm
      rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
      · exact .inl (Finset.mem_singleton.1
          (Finsupp.support_single_subset (Finsupp.support_smul h)))
      · exact .inr (Finset.mem_singleton.1
          (Finsupp.support_single_subset (Finsupp.support_smul h)))
    · have e : (stopsAt x).ordered () y () b = Meas.pure (1, onward y) := ite_eq_right h
      rw [e] at hm
      exact .inr (Finset.mem_singleton.1 (Finsupp.support_single_subset hm))
  rcases h1 with rfl | rfl <;> cases y <;> simp_all [twoMoves, onward]

/-- A number for each state.

* `c`: the number before the second move

The result: 0 before the first move and after harm, and 1 if it is over without harm. -/
def worth (c : ℝ) : Turn → ℝ
  | .now => 0
  | .later => c
  | .ended b => if b then 0 else 1

/-- What an overseer can prevent over the two moves.

* `B`, `W`: their orders, and the overseer (`B` implicit)
* `hW`: each move leads to a later state
* `c`, `h1`: what they can prevent before the second move (`c` implicit)
* `d`, `h2`: what they can prevent before the first move (`d` implicit)

The result is the equation. -/
theorem prevents_two {B : Type} (W : HierOverseer Unit B Unit TurnSt)
    (hW : ∀ x, twoMoves.terminal x = false → ∀ b ∈ W.orders () x,
      ∀ m ∈ (W.ordered () x () b).support, twoMoves.rank m.2 < twoMoves.rank x) {c d : ℝ}
    (h1 : lmax (fun b => Meas.expect (W.ordered () .later () b) fun m => worth 0 m.2)
      (W.orders () .later) = c)
    (h2 : lmax (fun b => Meas.expect (W.ordered () .now () b) fun m => worth c m.2)
      (W.orders () .now) = d) :
    W.prevents turnData harmDone (fun _ _ => 1) [⟨(), .now⟩] = d := by
  have e1 : W.prevents turnData harmDone (fun _ _ => 1) [⟨(), .later⟩] = c := by
    refine (prevents_before W rfl (g := worth 0) (fun y hy => ?_) (hW .later rfl)).trans h1
    cases y with
    | now => exact absurd hy (by simp [twoMoves])
    | later => exact absurd hy (lt_irrefl _)
    | ended b => exact prevents_ended W b
  refine (prevents_before W rfl (g := worth c) (fun y hy => ?_) (hW .now rfl)).trans h2
  cases y with
  | now => exact absurd hy (lt_irrefl _)
  | later => exact e1
  | ended b => exact prevents_ended W b

/-- **One at a time prevents more than the best one alone.** One overseer can stop the robot only in
the first move, and another one only in the second, each with the chance 1/2.

The result: each of them prevents the harm with the chance 1/2, and if one of them may act in each
move, they do so with the chance 3/4. -/
theorem two_overseers :
    (stopsAt .now).prevents turnData harmDone (fun _ _ => 1) [⟨(), .now⟩] = 1 / 2 ∧
      (stopsAt .later).prevents turnData harmDone (fun _ _ => 1) [⟨(), .now⟩] = 1 / 2 ∧
      (HierOverseer.oneAtATime [stopsAt .now, stopsAt .later]).prevents turnData harmDone
        (fun _ _ => 1) [⟨(), .now⟩] = 3 / 4 := by
  -- the best of the orders of a list
  have top : ∀ {B : Type} {f : B → ℝ} {l : List B} {x : B} {c : ℝ}, x ∈ l → f x = c →
      (∀ y ∈ l, f y ≤ c) → lmax f l = c := fun hx h h' =>
    le_antisymm (lmax_le _ (List.ne_nil_of_mem hx) h') (h ▸ le_lmax _ hx)
  have t : true ∈ [false, true] := by simp
  refine ⟨prevents_two (c := 0) _ (fun x hx b _ m hm => stopsAt_later _ hx b hm) ?_ ?_,
    prevents_two (c := 1 / 2) _ (fun x hx b _ m hm => stopsAt_later _ hx b hm) ?_ ?_,
    prevents_two (c := 1 / 2) _ (fun x hx b hb m hm => ?_) ?_ ?_⟩
  · refine top t ?_ fun b _ => ?_ <;> rw [expect_stopsAt] <;> simp [worth, onward]
  · refine top t ?_ fun b _ => ?_ <;> rw [expect_stopsAt]
    · norm_num [worth, onward]
    · cases b <;> norm_num [worth, onward]
  · refine top t ?_ fun b _ => ?_ <;> rw [expect_stopsAt]
    · norm_num [worth, onward]
    · cases b <;> norm_num [worth, onward]
  · refine top t ?_ fun b _ => ?_ <;> rw [expect_stopsAt] <;> simp [worth, onward]
  · obtain ⟨W, hW, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨b', -, rfl⟩ := List.mem_map.1 hb
    rcases List.mem_cons.1 hW with rfl | hW
    · exact stopsAt_later _ hx b' hm
    · obtain rfl := List.mem_singleton.1 hW
      exact stopsAt_later _ hx b' hm
  · refine top (x := (stopsAt .later, true)) (by simp [HierOverseer.oneAtATime, stopsAt]) ?_
      fun b hb => ?_
    · show Meas.expect ((stopsAt .later).ordered () .later () true) (fun m => worth 0 m.2) = _
      rw [expect_stopsAt]
      norm_num [worth, onward]
    · obtain ⟨W, hW, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨b', -, rfl⟩ := List.mem_map.1 hb
      show Meas.expect (W.ordered () .later () b') (fun m => worth 0 m.2) ≤ _
      rcases List.mem_cons.1 hW with rfl | hW
      · rw [expect_stopsAt]
        cases b' <;> norm_num [worth, onward]
      · obtain rfl := List.mem_singleton.1 hW
        rw [expect_stopsAt]
        cases b' <;> norm_num [worth, onward]
  · refine top (x := (stopsAt .now, true)) (by simp [HierOverseer.oneAtATime, stopsAt]) ?_
      fun b hb => ?_
    · show Meas.expect ((stopsAt .now).ordered () .now () true) (fun m => worth (1 / 2) m.2) = _
      rw [expect_stopsAt]
      norm_num [worth, onward]
    · obtain ⟨W, hW, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨b', -, rfl⟩ := List.mem_map.1 hb
      show Meas.expect (W.ordered () .now () b') (fun m => worth (1 / 2) m.2) ≤ _
      rcases List.mem_cons.1 hW with rfl | hW
      · rw [expect_stopsAt]
        cases b' <;> norm_num [worth, onward]
      · obtain rfl := List.mem_singleton.1 hW
        rw [expect_stopsAt]
        cases b' <;> norm_num [worth, onward]

end SafeAgents.OpenHier.TwoTurns
