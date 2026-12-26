import Trial.Rules.EndlessRuleExists

/-!
# Where situations recur: exactly one consistent policy if `β ≤ η` and the robot has no hand in
power (trial)

The note's rule is `π(a) ∝ x_a^(−β/η)`, where `x_a` is the mean of `V_L` after the action `a`. If
all moves from a situation take the same time `d`, the recursion for `V_L` reads

  `V_L(s) = 2^(−η P(s)) κ(d) + e^(−ω d) ∑_a π(a) x_a`,

and `∑_a π(a) x_a = (∑_a x_a^(1−b)) / (∑_a x_a^(−b))` with `b = β/η`. For `0 ≤ b ≤ 1` this mean
grows with each `x_a`: the numerator does not fall, the denominator does not grow, and one of the
two changes (`tilted_le` has the bound that the proof uses). So two
solutions cannot differ by a factor: the time of the move adds the same number to both
(`Steady.eq_of_same`).

* **`Steady.eq_of_same`**: if `β ≤ η`, if all moves from a situation take the same time, and if two
  consistent policies give the humans the same power, then they are the same policy.
* **`steady_exactly_one`**: exactly one policy is consistent if `β ≤ η`, if all moves from a
  situation take the same time, not 0 (`SameTime`), if the robot's action makes no difference to
  what a human can reach with the move (`NoHand`), and if the weighted numbers of goals are finite
  under every policy.

`Trial/Rules/EndlessRuleThree.lean` shows that `β ≤ η` cannot be left out: for all greater `β` there
are data of this kind with three consistent policies.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.OpenHier

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-! ### The mean under the rule -/

/-- **The mean under the rule as a quotient of two sums.**

* `X`: the actions (implicit)
* `l`: the menu
* `b`: the exponent
* `x`, `hx`: positive numbers

The result is an equation. -/
theorem tilted_eq {X : Type} {l : Finset X} (b : ℝ) {x : X → ℝ} (hx : ∀ a ∈ l, 0 < x a) :
    ∑ a ∈ l, x a ^ (-b) / (∑ a' ∈ l, x a' ^ (-b)) * x a =
      (∑ a ∈ l, x a ^ (1 - b)) / ∑ a' ∈ l, x a' ^ (-b) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [show (1 : ℝ) - b = -b + 1 by ring, Real.rpow_add (hx a ha), Real.rpow_one]
  ring

/-- **The mean under the rule grows with each value** if `0 ≤ b ≤ 1`; and a common factor may be
taken out.

* `X`: the actions (implicit)
* `l`, `hl`: the menu, which is not empty
* `b`, `h0`, `h1`: the exponent
* `c`, `hc`: the factor
* `x`, `y`, `hx`, `hy`, `h`: positive numbers; those of `y` are at most `c` times those of `x`

The result is an inequality. -/
theorem tilted_le {X : Type} {l : Finset X} (hl : l.Nonempty) {b c : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1)
    (hc : 0 < c) {x y : X → ℝ} (hx : ∀ a ∈ l, 0 < x a) (hy : ∀ a ∈ l, 0 < y a)
    (h : ∀ a ∈ l, y a ≤ c * x a) :
    ∑ a ∈ l, y a ^ (-b) / (∑ a' ∈ l, y a' ^ (-b)) * y a ≤
      c * ∑ a ∈ l, x a ^ (-b) / (∑ a' ∈ l, x a' ^ (-b)) * x a := by
  rw [tilted_eq b hx, tilted_eq b hy]
  have p1 : 0 < ∑ a ∈ l, x a ^ (-b) :=
    Finset.sum_pos (fun a ha => Real.rpow_pos_of_pos (hx a ha) _) hl
  have p2 : 0 < ∑ a ∈ l, y a ^ (-b) :=
    Finset.sum_pos (fun a ha => Real.rpow_pos_of_pos (hy a ha) _) hl
  have p3 : 0 ≤ ∑ a ∈ l, x a ^ (1 - b) :=
    Finset.sum_nonneg fun a ha => Real.rpow_nonneg (hx a ha).le _
  have k1 : ∑ a ∈ l, y a ^ (1 - b) ≤ c ^ (1 - b) * ∑ a ∈ l, x a ^ (1 - b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Real.mul_rpow hc.le (hx a ha).le]
    exact Real.rpow_le_rpow (hy a ha).le (h a ha) (by linarith)
  have k2 : c ^ (-b) * ∑ a ∈ l, x a ^ (-b) ≤ ∑ a ∈ l, y a ^ (-b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Real.mul_rpow hc.le (hx a ha).le]
    exact Real.rpow_le_rpow_of_nonpos (hy a ha) (h a ha) (by linarith)
  have k3 : c ^ (1 - b) = c * c ^ (-b) := by
    rw [show (1 : ℝ) - b = 1 + -b by ring, Real.rpow_add hc, Real.rpow_one]
  have hcb : 0 < c ^ (-b) := Real.rpow_pos_of_pos hc _
  rw [div_le_iff₀ p2, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ p1]
  calc (∑ a ∈ l, y a ^ (1 - b)) * ∑ a ∈ l, x a ^ (-b)
      ≤ c ^ (1 - b) * (∑ a ∈ l, x a ^ (1 - b)) * ∑ a ∈ l, x a ^ (-b) :=
        mul_le_mul_of_nonneg_right k1 p1.le
    _ = c * (∑ a ∈ l, x a ^ (1 - b)) * (c ^ (-b) * ∑ a ∈ l, x a ^ (-b)) := by rw [k3]; ring
    _ ≤ c * (∑ a ∈ l, x a ^ (1 - b)) * ∑ a ∈ l, y a ^ (-b) :=
        mul_le_mul_of_nonneg_left k2 (mul_nonneg hc.le p3)

/-! ### Moves that take the same time -/

/-- **All moves from a situation take the same time**, and this time is positive.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `F`: the data, and the set of situations

The result is a proposition. -/
def SameTime (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St)) : Prop :=
  ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
      ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support, m.1 = d

/-- Then time runs on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `F`: a finite set of situations (implicit)
* `hS`: the signs of the data
* `h`: all moves from a situation take the same time

The result is a proposition. -/
theorem SameTime.timeRuns (hS : N.Sound) (h : N.SameTime F) : N.TimeRuns F :=
    fun ix up hs hm a ha => by
  obtain ⟨d, hd, h1⟩ := h ix up hs hm
  obtain ⟨m, hm'⟩ := support_nonempty (hS.move ix.1 ix.2 hm.2 a ha)
  exact Or.inl ⟨m, hm', by rw [h1 a ha m hm']; exact hd⟩

/-- **The value before a move** if all moves take the same time: what the time adds, and the
discounted mean under the rule.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `N`: the open hierarchy of models (implicit)
* `hS`: the signs of the data
* `hm`: `N.Moves (ix :: up)`
* `V`, `W`: the numbers of the metric
* `p`: the policy
* `ix`, `up`: the situation
* `d`, `h`: the time of all moves
* `h1`: the policy is a law on the menu

The result is an equation. -/
theorem low_same [Fintype H] {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ} {p : Ar → ℝ} (hS : N.Sound)
    {ix : Σ i, St i} {up : Sit ι St} (hm : N.Moves (ix :: up)) {d : ℝ}
    (h : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
      ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support, m.1 = d)
    (h1 : ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p a = 1) :
    ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p a * N.lowAfter V W ix up a =
      (2 : ℝ) ^ (-(N.par.η * N.powerOf V (ix :: up))) * stayExp N.par.ωr d +
        expFactor N.par.ωr d *
          ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p a * N.after W (ix :: up) a := by
  have key : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2, N.lowAfter V W ix up a =
      (2 : ℝ) ^ (-(N.par.η * N.powerOf V (ix :: up))) * stayExp N.par.ωr d +
        expFactor N.par.ωr d * N.after W (ix :: up) a := fun a ha => by
    have e : N.lowAfter V W ix up a = Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        (2 : ℝ) ^ (-(N.par.η * N.powerOf V (ix :: up))) * stayExp N.par.ωr d +
          expFactor N.par.ωr d * W ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) :=
      Meas.expect_congr fun m hm' => by rw [h a ha m hm']
    rw [e, expect_add', compound_expect_const, (hS.move ix.1 ix.2 hm.2 a ha).2, mul_one,
      expect_mul']
    rfl
  rw [Finset.sum_congr rfl fun a ha => congrArg (p a * ·) (key a ha)]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, h1, one_mul, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)

/-! ### At most one consistent policy -/

/-- **The value before a move under the rule grows with the later values**, and a common factor
above 1 is not reached: if the later values are at most `c` times as great, the value before the
move is less than `c` times as great.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `N`: the open hierarchy of models (implicit)
* `F`: a finite set of situations (implicit)
* `hS`, `hF`: the signs of the data; no play leaves the set
* `h0`, `h1`, `h2`: `0 ≤ β ≤ η` and `0 < η`
* `hT`: all moves from a situation take the same time
* `V`, `V'`, `W`, `W'`: two families of numbers
* `ix`, `up`, `hs`, `hm`: a situation of the set where the robot chooses
* `hl`: the menu is not empty
* `hW`, `hW'`: the values are positive
* `hP`: the power of all is the same there
* `c`, `hc`, `h`: a factor above 1; the values of `W'` are at most `c` times those of `W`

The result is an inequality. -/
theorem rule_step_lt [Fintype H] (hS : N.Sound) (hF : N.StaysIn F) (h0 : 0 ≤ N.par.β)
    (h1 : N.par.β ≤ N.par.η) (h2 : 0 < N.par.η) (hT : N.SameTime F) {V V' : H → Sit ι St → ℝ}
    {W W' : Sit ι St → ℝ} {ix : Σ i, St i} {up : Sit ι St} (hs : ix :: up ∈ F)
    (hm : N.Moves (ix :: up)) (hl : ((N.base.model ix.1).robotMenu ix.2).Nonempty)
    (hW : ∀ s ∈ F, 0 < W s) (hW' : ∀ s ∈ F, 0 < W' s)
    (hP : N.powerOf V' (ix :: up) = N.powerOf V (ix :: up)) {c : ℝ} (hc : 1 < c)
    (h : ∀ s ∈ F, W' s ≤ c * W s) :
    ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, N.ruleOf W' (ix :: up) a * N.lowAfter V' W' ix up a <
      c * ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
        N.ruleOf W (ix :: up) a * N.lowAfter V W ix up a := by
  obtain ⟨d, hd, hd'⟩ := hT ix up hs hm
  have p : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2, 0 < N.after W (ix :: up) a := fun a ha =>
    after_pos hS hF hW hs hm ha
  have p' : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2, 0 < N.after W' (ix :: up) a := fun a ha =>
    after_pos hS hF hW' hs hm ha
  have hle : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
      N.after W' (ix :: up) a ≤ c * N.after W (ix :: up) a := fun a ha => by
    refine le_trans ?_ (expect_mul' ((N.base.model ix.1).moveLawOf ix.2 a) c
      fun m => W ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)).le
    exact Meas.expect_mono (hS.move ix.1 ix.2 hm.2 a ha).1 fun m hm' =>
      h _ (hF.move ix up hs hm a ha m hm')
  have r : ∀ {U : Sit ι St → ℝ}, (∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
      0 < N.after U (ix :: up) a) → ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
      N.ruleOf U (ix :: up) a = N.after U (ix :: up) a ^ (-(N.par.β / N.par.η)) /
        ∑ a' ∈ (N.base.model ix.1).robotMenu ix.2,
          N.after U (ix :: up) a' ^ (-(N.par.β / N.par.η)) :=
    fun hU a ha => softRule_levelL N.par.β N.par.η hU ha
  have s1 : ∀ U : Sit ι St → ℝ,
      ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, N.ruleOf U (ix :: up) a = 1 :=
    fun U => by
      have e := (ruleOf_mem N U (s := ix :: up) hl).2.2
      rwa [Finset.sum_map_toList] at e
  rw [low_same hS hm hd' (s1 W'), low_same hS hm hd' (s1 W), hP,
    Finset.sum_congr rfl fun a ha => congrArg (· * N.after W' (ix :: up) a) (r p' a ha),
    Finset.sum_congr rfl fun a ha => congrArg (· * N.after W (ix :: up) a) (r p a ha)]
  have k1 := tilted_le hl (div_nonneg h0 h2.le) ((div_le_one h2).2 h1) (zero_lt_one.trans hc) p p'
    hle
  have k2 : 0 < (2 : ℝ) ^ (-(N.par.η * N.powerOf V (ix :: up))) * stayExp N.par.ωr d := by
    refine mul_pos (Real.rpow_pos_of_pos two_pos _) (div_pos (sub_pos.2 ?_) hS.rate)
    exact (Real.exp_lt_exp.2 (neg_lt_zero.2 (mul_pos hS.rate hd))).trans_eq Real.exp_zero
  have k3 : 0 ≤ expFactor N.par.ωr d := (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left k1 k3, mul_pos (sub_pos.2 hc) k2]

/-- **Two consistent policies that give the humans the same power are the same**, if `β ≤ η` and all
moves from a situation take the same time.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `N`: the open hierarchy of models (implicit)
* `F`: a finite set of situations (implicit)
* `hH`, `hS`, `hF`: hand-overs lower the rank; the signs of the data; no play leaves the set
* `h0`, `h1`, `h2`: `0 ≤ β ≤ η` and `0 < η`
* `hT`: all moves from a situation take the same time
* `hm`: the robot has some action wherever it chooses
* `p`, `p'`, `V`, `V'`, `W`, `W'`, `h`, `h'`: two consistent policies with their numbers
* `hP`: the power of all is the same wherever the robot chooses

The result is that the values of `V_L` agree on the set, and the policies wherever the robot
chooses. -/
theorem Steady.eq_of_same [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F)
    (h0 : 0 ≤ N.par.β) (h1 : N.par.β ≤ N.par.η) (h2 : 0 < N.par.η) (hT : N.SameTime F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty) {p p' : Sit ι St → Ar → ℝ}
    {V V' : H → Sit ι St → ℝ} {W W' : Sit ι St → ℝ} (h : N.Steady F p V W)
    (h' : N.Steady F p' V' W') (hP : ∀ s ∈ F, N.Moves s → N.powerOf V s = N.powerOf V' s) :
    (∀ s ∈ F, W s = W' s) ∧ ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a := by
  -- one direction, for any two consistent policies with the same power
  have key : ∀ {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {W W' : Sit ι St → ℝ},
      N.Steady F p V W → N.Steady F p' V' W' →
      (∀ s ∈ F, N.Moves s → N.powerOf V s = N.powerOf V' s) → ∀ s ∈ F, W' s - W s ≤ 0 := by
    intro p p' V V' W W' h h' hP
    refine max_principle hH hS hF (V := W) h.lows.pos h.lows.hand (fun s hs μ hμ => ?_)
      (fun s hs hh he => ?_) fun s hs hs' c hc hle _ => ?_
    · rw [h.lows.hand s hs μ hμ, h'.lows.hand s hs μ hμ]
      refine le_of_eq ?_
      simp only [Meas.expect, Finsupp.sum, smul_sub, Finset.sum_sub_distrib]
    · rw [h.lows.edge s hs hh he, h'.lows.edge s hs hh he, sub_self]
    · match s, hs, hs' with
      | [], _, hs' => exact absurd hs'.2 (by simp [atEdge])
      | ix :: up, hs, hs' =>
        have k := rule_step_lt (V := V) (V' := V') hS hF h0 h1 h2 hT hs hs' (hm _ hs hs')
          h.lows.pos h'.lows.pos (hP _ hs hs').symm (c := 1 + c) (by linarith)
          fun s' hs' => by linarith [hle s' hs']
        have e := h.lows.move ix up hs hs'
        have e' := h'.lows.move ix up hs hs'
        rw [Finset.sum_congr rfl fun a _ => congrArg (· * N.lowAfter V W ix up a)
          (h.rule _ hs hs' a)] at e
        rw [Finset.sum_congr rfl fun a _ => congrArg (· * N.lowAfter V' W' ix up a)
          (h'.rule _ hs hs' a)] at e'
        rw [← e, ← e'] at k
        linarith
  have hW : ∀ s ∈ F, W s = W' s := fun s hs =>
    le_antisymm (sub_nonpos.1 (key h' h (fun s hs hs' => (hP s hs hs').symm) s hs))
      (sub_nonpos.1 (key h h' hP s hs))
  refine ⟨hW, fun s hs hs' a => ?_⟩
  rw [h.rule s hs hs' a, h'.rule s hs hs' a]
  exact ruleOf_congr hF hW hs hs' a

/-! ### Exactly one consistent policy -/

/-- **The robot has no hand in what a human can reach**: the discounted chance of a waypoint, for a
human who aims at it, is the same for all actions of the robot.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `F`: the data, and the set of situations

The result is a proposition. -/
def NoHand (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St)) : Prop :=
  ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    ∀ h, ∀ y ∈ (N.base.model ix.1).ways h ix.2, ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
      ∀ a' ∈ (N.base.model ix.1).robotMenu ix.2,
        Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH) =
          Meas.expect (N.aimOf ix.1 h ix.2 y a') (expFactor N.par.ωH)

/-- Then the weighted numbers of goals do not depend on the policy.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `F`: a finite set of situations (implicit)
* `h`: the robot has no hand in what a human can reach
* `hm`: the robot has some action wherever it chooses
* `p`, `p'`, `hp`, `hp'`: two policies that give laws on the menus
* `V`, `hV`: the numbers of the first policy

The result is that they belong to the second policy, too. -/
theorem CountsOn.of_noHand (h : N.NoHand F) (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {p p' : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) (hp' : N.LawsIn F p') {V : H → Sit ι St → ℝ}
    (hV : N.CountsOn F p V) : N.CountsOn F p' V where
  one_le := hV.one_le
  hand := hV.hand
  edge := hV.edge
  move g ix up hs hs' := by
    refine (hV.move g ix up hs hs').trans (congrArg (1 + ·) (Finset.sum_congr rfl fun y hy => ?_))
    obtain ⟨a₀, h₀⟩ := hm _ hs hs'
    have key : ∀ {q : Sit ι St → Ar → ℝ}, N.LawsIn F q →
        ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, q (ix :: up) a *
          Meas.expect (N.aimOf ix.1 g ix.2 y a) (expFactor N.par.ωH) =
        Meas.expect (N.aimOf ix.1 g ix.2 y a₀) (expFactor N.par.ωH) := fun {q} hq => by
      have e := (hq _ hs hs').2.2
      rw [Finset.sum_map_toList] at e
      rw [Finset.sum_congr rfl fun a ha => congrArg (q (ix :: up) a * ·)
        (h ix up hs hs' g y hy a ha a₀ h₀), ← Finset.sum_mul]
      exact (congrArg (· * _) e).trans (one_mul _)
    unfold wayTerm
    rw [key hp, key hp']

/-- **Exactly one policy is consistent with the note's rule** where situations recur, if

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Finite Ar]`: `H` is finite; `Ar` is finite
* `N`: the open hierarchy of models (implicit)
* `F`: a finite set of situations (implicit)
* `h0`, `h1`, `h2`: `0 ≤ β ≤ η` and `0 < η`;
* `hT`: all moves from a situation take the same time;
* `hN`: the robot has no hand in what a human can reach with the move;

and if, as for `steady_exists`,

* `hH`, `hS`, `hF`: hand-overs lower the rank; the signs of the data; no play leaves the set;
* `hm`: the robot has some action wherever it chooses;
* `hV`: the weighted numbers of goals are finite for each policy.

The result is that there is a consistent policy with its numbers, and that every other one gives the
same laws on the set. -/
theorem steady_exactly_one [Fintype H] [Finite Ar] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (h0 : 0 ≤ N.par.β) (h1 : N.par.β ≤ N.par.η) (h2 : 0 < N.par.η)
    (hT : N.SameTime F) (hN : N.NoHand F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hV : ∀ p, N.LawsIn F p → ∃ V, N.CountsOn F p V) :
    ∃ p V W, N.LawsIn F p ∧ N.Steady F p V W ∧
      ∀ p' V' W', N.Steady F p' V' W' → ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, W, hp, h⟩ := steady_exists hH hS hF (hT.timeRuns hS) hm hV
  refine ⟨p, V, W, hp, h, fun p' V' W' h' => ?_⟩
  have hp' := h'.laws hm
  have e : ∀ g, ∀ s ∈ F, V' g s = V g s := fun g =>
    h'.counts.unique hH hS hF hp' (h.counts.of_noHand hN hm hp hp') g
  exact (h'.eq_of_same hH hS hF h0 h1 h2 hT hm h fun s hs _ => by
    unfold powerOf
    exact congrArg _ (funext fun g => congrArg _ (e g s hs))).2

end SafeAgents.OpenHier
