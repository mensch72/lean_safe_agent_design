import Trial.Rules.Principals

/-!
# Several principals at one choice: what exaggerating gains, and what everybody is assured of

The rules are those of `Trial/Rules/Principals.lean`: one sum, `π(a) ∝ exp(∑_i α_i Q_i(a))`, and a
lottery between the rules of the single persons, `π(a) = ∑_i w_i π_i(a)`. The robot learns the
values `Q_i` from what the persons say or do. So it matters what a person can reach by saying
something else.

* **A bounded say** (`SmallSay`): whatever person `i` says, the probability of no action changes by
  more than `w_i`. The lottery meets it (`lottery_smallSay`).
* **Taking over** (`CanTakeOver`): by what they say, person `i` can bring the probability of every
  action as close to 1 as they like. With one sum everybody can who counts at all
  (`sum_takeOver`). The two exclude each other for a person with a weight below 1
  (`smallSay_takeOver`). So with at least three actions a rule that meets `ReadsOwn` lets at most
  one person take over (`readsOwn_takeOver`).
* **An assured share** (`Assured`): of what person `i` would get above their worst action if the
  robot served them alone, they get at least the share `w_i`. The lottery meets it
  (`lottery_assured`). No rule does under which somebody else can take over
  (`takeOver_not_assured`).
* **A compromise** (`compromise`): two persons, three actions with the values `(1, 0)`, `(0, 1)` and
  `(m, m)`, where `1/2 < m < 1`. If the robot assists more and more firmly, the probability of the
  third action goes to 1 with one sum, and to 0 with the lottery.

The rules stand side by side; nothing is adopted (rulings 91, 109 and 119).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-! ### The axioms -/

/-- **A bounded say**: whatever person `i` says, the probability of no action changes by more than
`w_i`.

* `I`, `A`: the principals, the actions (implicit)
* `w`: a weight for each person
* `R`: the rule

The result is a proposition. -/
def SmallSay (w : I → ℝ) (R : DataRule (I → ℝ) A) : Prop :=
  ∀ (i : I) (l : List A) (x x' : A → I → ℝ), IsMenu Set.univ l x →
    (∀ a ∈ l, ∀ j, j ≠ i → x' a j = x a j) → ∀ a ∈ l, actProb R l x' a ≤ actProb R l x a + w i

/-- **Person `i` can take over**: by what they say, they can bring the probability of every action
as close to 1 as they like, whatever the others say.

* `I`, `A`: the principals, the actions (implicit)
* `i`: the person
* `R`: the rule

The result is a proposition. -/
def CanTakeOver (i : I) (R : DataRule (I → ℝ) A) : Prop :=
  ∀ (l : List A) (x : A → I → ℝ), IsMenu Set.univ l x → ∀ a ∈ l, ∀ ε : ℝ, 0 < ε →
    ∃ x' : A → I → ℝ, (∀ c ∈ l, ∀ j, j ≠ i → x' c j = x c j) ∧ 1 - ε ≤ actProb R l x' a

/-- **An assured share**: of what person `i` would get above any lower bound of their values if the
robot served them alone, they get at least the share `w_i`.

* `I`, `A`: the principals, the actions (implicit)
* `α`: how firmly the robot assists each person
* `w`: a weight for each person
* `R`: the rule

The result is a proposition. -/
def Assured (α w : I → ℝ) (R : DataRule (I → ℝ) A) : Prop :=
  ∀ (i : I) (l : List A) (x : A → I → ℝ), IsMenu Set.univ l x → ∀ m : ℝ, (∀ a ∈ l, m ≤ x a i) →
    w i * (meanOn l (actProb (ownRule α i) l x) (fun a => x a i) - m) ≤
      meanOn l (actProb R l x) (fun a => x a i) - m

/-! ### The lottery -/

/-- the rule of one person reads their values only.

* `I`, `A`: the principals, the actions (implicit)
* `hl`, `ha`: `l.Nodup`; `a ∈ l`
* `α`, `j`: as in `ownRule`
* `l`, `x`, `x'`, `h`: a menu and two lists of values that agree for this person
* `a`: an action

The result: the two probabilities agree. -/
theorem own_reads (α : I → ℝ) (j : I) {l : List A} {x x' : A → I → ℝ}
    (hl : l.Nodup) (h : ∀ a ∈ l, x' a j = x a j) {a : A} (ha : a ∈ l) :
    actProb (ownRule α j) l x' a = actProb (ownRule α j) l x a := by
  rw [own_prob α j hl x' ha, own_prob α j hl x ha, h a ha,
    List.map_congr_left fun b hb => by rw [h b hb]]

/-- the probability of an action under the rule of one person is between 0 and 1.

* `I`, `A`: the principals, the actions (implicit)
* `α`, `j`: as in `ownRule`
* `l`, `x`, `hm`, `a`, `ha`: a menu and one of its actions

The result is both bounds. -/
theorem own_range (α : I → ℝ) (j : I) {l : List A} {x : A → I → ℝ} (hm : IsMenu Set.univ l x)
    {a : A} (ha : a ∈ l) :
    0 ≤ actProb (ownRule α j) l x a ∧ actProb (ownRule α j) l x a ≤ 1 := by
  have hR := own_isRuleOn (A := A) α j
  refine ⟨hR.actProb_nonneg hm a, ?_⟩
  rw [← hR.sum_actProb hm]
  exact List.single_le_sum (fun y hy => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
    exact hR.actProb_nonneg hm b) _ (List.mem_map_of_mem ha)

/-- **In a lottery nobody's say is greater than their chance.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `α`: how firmly the robot assists each person
* `w`, `hw`: the chances, not negative

The result is `SmallSay`. -/
theorem lottery_smallSay [Fintype I] [DecidableEq I] (α : I → ℝ) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) : SmallSay w (lotteryRule α w : DataRule (I → ℝ) A) := by
  intro i l x x' hm h a ha
  have hm' : IsMenu Set.univ l x' := ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩
  have e : ∑ j ∈ Finset.univ.erase i, w j * actProb (ownRule α j) l x' a =
      ∑ j ∈ Finset.univ.erase i, w j * actProb (ownRule α j) l x a :=
    Finset.sum_congr rfl fun j hj => by
      rw [own_reads α j hm.nodup (fun b hb => h b hb j (Finset.ne_of_mem_erase hj)) ha]
  rw [lottery_prob α w hm.nodup x' ha, lottery_prob α w hm.nodup x ha,
    ← Finset.add_sum_erase Finset.univ (fun j => w j * actProb (ownRule α j) l x' a)
      (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => w j * actProb (ownRule α j) l x a)
      (Finset.mem_univ i), e]
  have h1 := mul_le_mul_of_nonneg_left (own_range α i hm' ha).2 (hw i)
  have h2 := mul_nonneg (hw i) (own_range α i hm ha).1
  linarith

/-- the mean of a number under the lottery is the mean of the means under the single rules.

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`: `I` is finite
* `α`, `w`: as in `lotteryRule`
* `l`, `x`, `hl`: a menu in which no action is listed twice
* `f`: a number for each action

The result is the equation. -/
theorem lottery_mean [Fintype I] (α w : I → ℝ) {l : List A} (hl : l.Nodup) (x : A → I → ℝ)
    (f : A → ℝ) : meanOn l (actProb (lotteryRule α w) l x) f =
      ∑ i, w i * meanOn l (actProb (ownRule α i) l x) f := by
  have e : ∀ a ∈ l, actProb (lotteryRule α w) l x a * f a =
      ∑ i, w i * (actProb (ownRule α i) l x a * f a) := fun a ha => by
    rw [lottery_prob α w hl x ha, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [meanOn, List.map_congr_left e, listSum_persons]
  exact Finset.sum_congr rfl fun i _ => List.sum_map_mul_left ..

/-- a mean is at least every lower bound.

* `A`, `V`: the actions, the data (implicit)
* `R`, `hR`, `l`, `x`, `hm`: a rule, its laws, and a menu
* `f`, `m`, `h`: a number for each action, and a lower bound

The result is the inequality. -/
theorem le_meanOn {V : Type} {R : DataRule V A} (hR : R.IsRuleOn Set.univ) {l : List A} {x : A → V}
    (hm : IsMenu Set.univ l x) {f : A → ℝ} {m : ℝ} (h : ∀ a ∈ l, m ≤ f a) :
    m ≤ meanOn l (actProb R l x) f := by
  have h1 : (l.map fun a => actProb R l x a * m).sum ≤ meanOn l (actProb R l x) f :=
    List.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (hR.actProb_nonneg hm a)
  rwa [List.sum_map_mul_right, hR.sum_actProb hm, one_mul] at h1

/-- **In a lottery everybody is assured of their share.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `α`: how firmly the robot assists each person
* `w`, `hw`, `h1`: the chances, not negative and with sum 1

The result is `Assured`. -/
theorem lottery_assured [Fintype I] [DecidableEq I] (α : I → ℝ) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) : Assured α w (lotteryRule α w : DataRule (I → ℝ) A) := by
  intro i l x hm m h
  rw [lottery_mean α w hm.nodup, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h2 : ∑ j ∈ Finset.univ.erase i, w j * m ≤ ∑ j ∈ Finset.univ.erase i,
      w j * meanOn l (actProb (ownRule α j) l x) fun a => x a i :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (le_meanOn (own_isRuleOn α j) hm h) (hw j)
  have h3 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
  rw [h1] at h3
  rw [← Finset.sum_mul] at h2
  have h4 : ∑ j ∈ Finset.univ.erase i, w j = 1 - w i := by linarith
  rw [h4] at h2
  linarith

/-! ### One sum -/

/-- **With one sum, everybody can take over who counts at all.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `α`: the factors
* `i`, `hi`: a person with a positive factor

The result is `CanTakeOver`. -/
theorem sum_takeOver [Fintype I] [DecidableEq I] {α : I → ℝ} {i : I} (hi : 0 < α i) :
    CanTakeOver i (sumRule α : DataRule (I → ℝ) A) := by
  classical
  intro l x hm a ha ε hε
  -- the weight of the other actions
  set T : ℝ := ((l.erase a).map fun c => Real.exp (∑ j, α j * x c j)).sum with hT
  have hT0 : 0 ≤ T := List.sum_nonneg fun y hy => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
    exact (Real.exp_pos _).le
  -- the person says that `a` is worth so much
  set t : ℝ := (Real.log ((T + 1) / ε) - ∑ j ∈ Finset.univ.erase i, α j * x a j) / α i with ht
  refine ⟨fun c => if c = a then Function.update (x a) i t else x c, fun c _ j hj => ?_, ?_⟩
  · by_cases hc : c = a
    · simp only [hc, ite_true]
      exact Function.update_of_ne hj _ _
    · simp only [hc, ite_false]
  have hW : Real.exp (∑ j, α j * Function.update (x a) i t j) = (T + 1) / ε := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)], ht, mul_div_cancel₀ _ hi.ne',
      sub_add_cancel, Real.exp_log (div_pos (by linarith) hε)]
  have hsum := ((List.perm_cons_erase ha).map fun c => Real.exp (∑ j, α j *
    (if c = a then Function.update (x a) i t else x c) j)).sum_eq
  rw [List.map_cons, List.sum_cons, List.map_congr_left (l := l.erase a)
    (g := fun c => Real.exp (∑ j, α j * x c j)) fun c hc => by
      rw [ite_eq_right ((hm.nodup.mem_erase_iff.1 hc).1)]] at hsum
  simp only [ite_true] at hsum
  rw [sumRule, actProb_luceRule _ hm.nodup _ ha, hsum]
  simp only [ite_true]
  rw [hW, ← hT]
  have h1 : 0 < (T + 1) / ε := div_pos (by linarith) hε
  rw [le_div_iff₀ (add_pos_of_pos_of_nonneg h1 hT0)]
  have h2 : (T + 1) / ε * ε = T + 1 := div_mul_cancel₀ _ hε.ne'
  nlinarith [mul_nonneg hT0 hε.le]

/-! ### What excludes what -/

/-- **Whoever can take over has a say of 1.**

* `I`, `A`: the principals, the actions (implicit)
* `a`, `b`, `hab`: two different actions
* `R`, `hR`: a rule and its laws
* `w`, `h`: weights that bound everybody's say
* `i`, `hi`: a person who can take over

The result: the weight of this person is at least 1. -/
theorem smallSay_takeOver {a b : A} (hab : a ≠ b) {R : DataRule (I → ℝ) A}
    (hR : R.IsRuleOn Set.univ) {w : I → ℝ} (h : SmallSay w R) {i : I} (hi : CanTakeOver i R) :
    1 ≤ w i := by
  have hn : [a, b].Nodup := by simp [hab]
  have hm : ∀ x : A → I → ℝ, IsMenu Set.univ [a, b] x := fun _ =>
    ⟨List.cons_ne_nil _ _, hn, fun _ _ => Set.mem_univ _⟩
  have ha : a ∈ [a, b] := List.mem_cons_self
  have hb : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x, hx, h1⟩ := hi [a, b] 0 (hm 0) a ha (ε / 2) (half_pos hε)
  obtain ⟨y, hy, h2⟩ := hi [a, b] 0 (hm 0) b hb (ε / 2) (half_pos hε)
  have h3 := h i [a, b] y x (hm y)
    (fun c hc j hj => (hx c hc j hj).trans (hy c hc j hj).symm) a ha
  have h4 := hR.sum_actProb (hm y)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h4
  linarith

/-- **Where one person can take over, no other one is assured of anything.**

* `I`, `A`: the principals, the actions (implicit)
* `a`, `b`, `hab`: two different actions
* `R`, `hR`: a rule and its laws
* `i`, `j`, `hij`, `hj`: two persons, of whom the second one can take over
* `α`, `w`, `hi`: how firmly the robot assists each person, and weights, positive for the first one

The result: the first person is not assured of the share `w_i`, so `Assured` fails. -/
theorem takeOver_not_assured {a b : A} (hab : a ≠ b) {R : DataRule (I → ℝ) A}
    (hR : R.IsRuleOn Set.univ) {i j : I} (hij : i ≠ j) (hj : CanTakeOver j R) {α w : I → ℝ}
    (hi : 0 < w i) : ¬ Assured α w R := by
  classical
  intro h
  have hn : [a, b].Nodup := by simp [hab]
  have hm : ∀ x : A → I → ℝ, IsMenu Set.univ [a, b] x := fun _ =>
    ⟨List.cons_ne_nil _ _, hn, fun _ _ => Set.mem_univ _⟩
  have ha : a ∈ [a, b] := List.mem_cons_self
  have hb : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
  -- the first person cares for `b` only
  set x : A → I → ℝ := fun c _ => if c = b then 1 else 0 with hx
  have hp : 0 < actProb (ownRule α i) [a, b] x b := by
    rw [own_prob α i hn x hb]
    exact div_pos (Real.exp_pos _)
      (sum_map_pos_of_pos (List.cons_ne_nil _ _) fun _ _ => Real.exp_pos _)
  obtain ⟨y, hy, h1⟩ := hj [a, b] x (hm x) a ha (w i * actProb (ownRule α i) [a, b] x b / 2)
    (half_pos (mul_pos hi hp))
  have hya : y a i = 0 := (hy a ha i hij).trans (by simp [hx, hab])
  have hyb : y b i = 1 := (hy b hb i hij).trans (by simp [hx])
  have h2 := h i [a, b] y (hm y) 0 fun c hc => by
    rcases List.mem_pair.1 hc with rfl | rfl
    · rw [hya]
    · rw [hyb]
      exact zero_le_one
  have h3 := hR.sum_actProb (hm y)
  have h4 : actProb (ownRule α i) [a, b] y b = actProb (ownRule α i) [a, b] x b :=
    own_reads α i hn (fun c hc => hy c hc i hij) hb
  simp only [meanOn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hya, hyb,
    mul_zero, mul_one, zero_add, sub_zero, h4] at h2 h3
  linarith [mul_pos hi hp]

/-! ### A compromise -/

/-- **A compromise that is nearly the best for both.** Two persons; the actions `a`, `b` and `z`
have the values `(1, 0)`, `(0, 1)` and `(m, m)`.

* `A`: the actions (implicit)
* `x`: an element of `A → Fin 2 → ℝ`
* `hxa`, `hxb`, `hxz`: `x a = ![1, 0]`; `x b = ![0, 1]`; `x z = ![m, m]`
* `a`, `b`, `z`, `hab`, `haz`, `hbz`: three different actions
* `m`: what the compromise is worth to each of the two
* `w`, `hw`, `h1`: chances, not negative and with sum 1
* `β`: how firmly the robot assists; the sum rule divides it equally between the two persons

The result: the probability of the compromise is at least `1 − 2 exp(−β(m − 1/2))` with one sum, and
at most `exp(−β(1 − m))` with the lottery. -/
theorem compromise {a b z : A} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (m : ℝ) {w : Fin 2 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (β : ℝ) {x : A → Fin 2 → ℝ} (hxa : x a = ![1, 0])
    (hxb : x b = ![0, 1]) (hxz : x z = ![m, m]) :
    1 - 2 * Real.exp (-(β * (m - 1 / 2))) ≤ actProb (sumRule fun _ => β / 2) [a, b, z] x z ∧
      actProb (lotteryRule (fun _ => β) w) [a, b, z] x z ≤ Real.exp (-(β * (1 - m))) := by
  have hn : [a, b, z].Nodup := by simp [hab, haz, hbz]
  have hz : z ∈ [a, b, z] := by simp
  constructor
  · rw [sumRule, actProb_luceRule _ hn x hz]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hxa, hxb, hxz,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add]
    have e : β / 2 * m + β / 2 * m = β * m := by ring
    have e1 : Real.exp (β / 2) = Real.exp (-(β * (m - 1 / 2))) * Real.exp (β * m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e, e1]
    have h2 := Real.exp_pos (β * m)
    have h3 := Real.exp_pos (-(β * (m - 1 / 2)))
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_pos (mul_pos h3 h3) h2]
  · have own : ∀ i, actProb (ownRule (fun _ => β) i) [a, b, z] x z ≤
        Real.exp (-(β * (1 - m))) := fun i => by
      rw [own_prob _ i hn x hz]
      have h2 := Real.exp_pos (β * m)
      have h3 := Real.exp_pos (-(β * (1 - m)))
      have e1 : Real.exp (β * m) = Real.exp (-(β * (1 - m))) * Real.exp β := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h4 := Real.exp_pos β
      fin_cases i
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hxa, hxb,
          hxz, Fin.zero_eta, Matrix.cons_val_zero, mul_one, mul_zero, Real.exp_zero]
        rw [div_le_iff₀ (by positivity), e1]
        nlinarith [mul_pos h3 h4, mul_pos h3 (mul_pos h3 h4)]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hxa, hxb,
          hxz, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, mul_zero,
          Real.exp_zero]
        rw [div_le_iff₀ (by positivity), e1]
        nlinarith [mul_pos h3 h4, mul_pos h3 (mul_pos h3 h4)]
    rw [lottery_prob _ w hn x hz]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (own i) (hw i)).trans
      (le_of_eq ?_)
    rw [← Finset.sum_mul, h1, one_mul]

/-- **If the probability of an action reads only what the rules of the single persons give this
action, at most one person can take over.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`: there are at least three actions
* `α`, `hα`: how firmly the robot assists each person, never 0
* `R`, `hR`, `h`: a rule, its laws, and the axiom `ReadsOwn`
* `i`, `j`, `hij`, `hi`: two different persons; `i` can take over

The result: `j` cannot. -/
theorem readsOwn_takeOver [Fintype I] [DecidableEq I]
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {α : I → ℝ} (hα : ∀ i, α i ≠ 0)
    {R : DataRule (I → ℝ) A} (hR : R.IsRuleOn Set.univ) (h : ReadsOwn α R) {i j : I}
    (hij : i ≠ j) (hi : CanTakeOver i R) : ¬ CanTakeOver j R := by
  intro hj
  obtain ⟨w, hw, h1, hs⟩ := (lottery_iff hA hα hR).1 h
  obtain ⟨a, b, -, hab, -, -⟩ := hA
  have say : SmallSay w R := fun k l x x' hm hx c hc => by
    have hm' : IsMenu Set.univ l x' := ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩
    rw [hs l x hm c hc, hs l x' hm' c hc]
    exact lottery_smallSay α hw k l x x' hm hx c hc
  have h2 := smallSay_takeOver hab hR say hi
  have h3 := smallSay_takeOver hab hR say hj
  have h4 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
  have h5 : w j ≤ ∑ k ∈ Finset.univ.erase i, w k :=
    Finset.single_le_sum (fun k _ => hw k) (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)
  linarith

end SafeAgents.Constrained
