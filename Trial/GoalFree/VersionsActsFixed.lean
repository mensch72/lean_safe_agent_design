import SafeAgents.GoalFree.RoundsCapacity
import Trial.AxiomPool.RoundsSeeing
import Trial.GoalFree.BitsNeededNoise

/-!
# Acts that are fixed in advance

In a play of several rounds a plan is a strategy: it says what the person does after each course so
far. Klyubin and co-authors let the person fix the sequence of acts in advance. This file compares
the two for plays that offer the same acts in every round (`Pool.SameActs`); outcomes are whole
courses in both cases.

* `actsFixed S` is the situation of a person who fixes all acts before the play `S` begins. Its
  plans are some of the strategies, namely those that do not react (`fixedPlan`). So every metric
  that does not fall when plans are added is at most as large as with strategies (`actsFixed_le`):
  for example Klyubin's empowerment (`klyubin_actsFixed_le`).
* The individual power `power ζ r` stays the same (`power_actsFixed`): a course names the acts that
  make it most likely, and one may fix these.
* Klyubin's empowerment tells the two apart (`klyubin_actsFixed_lt`). In the example a fair coin is
  tossed and seen, and then the person takes one of three acts; after heads they lead to three
  different states, after tails the first act leads to one state and the others to a second one.
  With strategies it is `(log₂ 3 + 1)/2 ≈ 1.292`, with acts that are fixed in advance
  `log₂ (1 + √2) ≈ 1.272` (`klyubin_coinActs`, `klyubin_actsFixed_coinActs`).
-/

namespace SafeAgents

open Pool

namespace GoalFree

section
variable {A : Type} [Fintype A] [Nonempty A]

/-! ### Fixed acts are some of the strategies -/

/-- **the strategy that does not react**: it takes the acts of a fixed sequence, whatever happens.

* `[Fintype A]`, `[Nonempty A]`: there are finitely many acts, and at least one
* `A`: the acts (implicit)
* `S`: the play with the same acts in each round

The other two arguments are the play and the sequence of acts. The result is a plan of the
situation that the whole play makes up. -/
noncomputable def fixedPlan : (S : SameActs A) → (ℕ → A) → (untilEnd S.tree).menu.Opt
  | .stop, _ => (() : Unit)
  | @SameActs.round _ _ _ _ _ _ next, f => (f 0, fun y => fixedPlan (next y) fun n => f (n + 1))

/-- **The situation of a person who fixes all acts before the play begins.** Outcomes, volumes and
delays are those of the whole courses of the play.

* `[Fintype A]`, `[Nonempty A]`: there are finitely many acts, and at least one
* `A`: the acts (implicit)
* `S`: the play

The result is a situation. -/
noncomputable def actsFixed (S : SameActs A) : Situation where
  Out := (untilEnd S.tree).Out
  menu :=
    { Opt := Set.range (fixedPlan S)
      fin := Fintype.ofFinite _
      ne := ⟨⟨_, fun _ => Classical.arbitrary A, rfl⟩⟩
      law := fun p => (untilEnd S.tree).menu.law p.1 }
  vol := (untilEnd S.tree).vol
  delay := (untilEnd S.tree).delay

/-- a play with fixed acts is a situation with its laws.

* `[Fintype A]`, `[Nonempty A]`: there are finitely many acts, and at least one
* `A`: the acts (implicit)
* `S`: the play (implicit)
* `hS`: its laws hold

The result is the statement. -/
theorem ok_actsFixed {S : SameActs A} (hS : S.tree.Ok) : (actsFixed S).Ok where
  menu := fun p => (ok_untilEnd hS).menu p.1
  vol := (ok_untilEnd hS).vol
  delay := (ok_untilEnd hS).delay

/-- **a metric that does not fall when plans are added is at most as large as with strategies.**

* `[Fintype A]`, `[Nonempty A]`: there are finitely many acts, and at least one
* `A`: the acts (implicit)
* `X`: the metric (implicit)
* `hX`: more plans give no less power
* `S`: the play (implicit)
* `hS`: its laws hold

The result is the inequality. -/
theorem actsFixed_le {X : Situation → ℝ} (hX : AxiomMorePlans X) {S : SameActs A}
    (hS : S.tree.Ok) : X (actsFixed S) ≤ X (untilEnd S.tree) := by
  have ok := ok_untilEnd hS
  exact hX _ _ _ (actsFixed S).menu (untilEnd S.tree).menu ok.vol ok.delay (ok_actsFixed hS).menu
    ok.menu (Menu.Sub.within fun p => ⟨p.1, rfl⟩)

/-- **so Klyubin's empowerment is at most as large if the acts are fixed in advance.**

* `[Fintype A]`, `[Nonempty A]`: there are finitely many acts, and at least one
* `A`: the acts (implicit)
* `S`: the play (implicit)
* `hS`: its laws hold

The result is the inequality. -/
theorem klyubin_actsFixed_le {S : SameActs A} (hS : S.tree.Ok) :
    klyubin (actsFixed S) ≤ klyubin (untilEnd S.tree) :=
  actsFixed_le klyubin_shared.morePlans hS

/-! ### The individual power stays the same -/

/-- for each course some fixed sequence of acts makes it as likely as the best strategy does.

* `[Fintype A]`, `[Nonempty A]`: there are finitely many acts, and at least one
* `A`: the acts (implicit)
* `S`: the play (implicit)
* `hS`: its laws hold
* `z`: the course

The result is the existence of the sequence. -/
theorem exists_fixedPlan {S : SameActs A} (hS : S.tree.Ok) (z : (untilEnd S.tree).Out) :
    ∃ f, (untilEnd S.tree).menu.reach z = (untilEnd S.tree).menu.law (fixedPlan S f) z := by
  induction S with
  | stop =>
    obtain ⟨i, hi⟩ := (untilEnd (SameActs.stop : SameActs A).tree).menu.exists_reach z
    exact ⟨fun _ => Classical.arbitrary A, hi⟩
  | round Y law w d next ih =>
    obtain ⟨y, z⟩ := z
    obtain ⟨f, hf⟩ := ih y (hS.2.2.2 y) z
    obtain ⟨i, hi⟩ := (⟨A, law⟩ : Menu Y).exists_reach y
    refine ⟨fun n => Nat.casesOn n i f, ?_⟩
    have h := reach_goOn (S := ⟨Y, ⟨A, law⟩, w, d⟩) (T := fun y => untilEnd (next y).tree)
      ⟨hS.1, hS.2.1, hS.2.2.1⟩ (fun y => ok_untilEnd (hS.2.2.2 y)) y z
    refine h.trans ?_
    show Menu.reach ⟨A, law⟩ y * _ = law i y * (untilEnd (next y).tree).menu.law _ z
    rw [hi, hf]
    rfl

/-- **the greatest chance of each course stays the same.**

* `[Fintype A]`, `[Nonempty A]`: there are finitely many acts, and at least one
* `A`: the acts (implicit)
* `S`: the play (implicit)
* `hS`: its laws hold
* `z`: the course

The result is the equation. -/
theorem reach_actsFixed {S : SameActs A} (hS : S.tree.Ok) (z : (untilEnd S.tree).Out) :
    (actsFixed S).menu.reach z = (untilEnd S.tree).menu.reach z := by
  refine le_antisymm (Menu.reach_le fun p => (untilEnd S.tree).menu.le_reach z p.1) ?_
  obtain ⟨f, hf⟩ := exists_fixedPlan hS z
  exact hf.le.trans ((actsFixed S).menu.le_reach z ⟨_, f, rfl⟩)

/-- **the individual power stays the same if the acts are fixed in advance.**

* `[Fintype A]`, `[Nonempty A]`: there are finitely many acts, and at least one
* `A`: the acts (implicit)
* `ζ`, `r`: the exponent and the rate of time
* `S`: the play (implicit)
* `hS`: its laws hold

The result is the equation. -/
theorem power_actsFixed (ζ r : ℝ) {S : SameActs A} (hS : S.tree.Ok) :
    power ζ r (actsFixed S) = power ζ r (untilEnd S.tree) := by
  refine congrArg (fun x => 1 / ζ * Real.logb 2 x) (Finset.sum_congr rfl fun z _ => ?_)
  exact congrArg (fun x => (untilEnd S.tree).vol z ^ (1 - ζ)
    * (Real.exp (-(r * (untilEnd S.tree).delay z)) * x) ^ ζ) (reach_actsFixed hS z)

end

/-! ### The example: a coin that is seen, and then an act -/

/-- **where the acts of the second round lead**: after heads each of the three acts leads to a state
of its own; after tails the first act leads to state 0 and the others to state 1.

* `c`: the side of the coin, `true` for heads
* `a`: the act

The result is the state. -/
def coinNext (c : Bool) (a : Fin 3) : Fin 3 := cond c a (if a = 0 then 0 else 1)

/-- **the play of the example**: a fair coin is tossed and seen, whatever the person does; then they
take one of three acts. All volumes are 1, and nothing takes time.

The result is a play with the same three acts in both rounds. -/
noncomputable def coinActs : SameActs (Fin 3) :=
  .round Bool (fun _ _ => 1 / 2) (fun _ => 1) (fun _ => 0) fun c =>
    .round (Fin 3) (fun a y => if y = coinNext c a then 1 else 0) (fun _ => 1) (fun _ => 0)
      fun _ => .stop

/-- the play of the example has its laws.

The result is the statement. -/
theorem ok_coinActs : coinActs.tree.Ok := by
  refine ⟨fun _ => ⟨fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩, fun _ => one_pos,
    fun _ => le_rfl, fun c => ⟨fun a => ⟨fun y => ?_, ?_⟩, fun _ => one_pos, fun _ => le_rfl,
      fun _ => trivial⟩⟩
  · show (0 : ℝ) ≤ if y = coinNext c a then 1 else 0
    split_ifs <;> norm_num
  · show ∑ y, (if y = coinNext c a then (1 : ℝ) else 0) = 1
    rw [Finset.sum_ite_eq' Finset.univ (coinNext c a), ite_eq_left (Finset.mem_univ _)]

/-- the relative entropy of a sure outcome.

* `[Fintype Ω]`, `[DecidableEq Ω]`: the outcomes are finitely many, and can be told apart
* `Ω`: the outcomes (implicit)
* `b`: the sure outcome
* `q`: the reference

The result is the equation. -/
theorem relEnt_point {Ω : Type} [Fintype Ω] [DecidableEq Ω] (b : Ω) (q : Ω → ℝ) :
    relEnt (fun y => if y = b then 1 else 0) q = Real.logb 2 (1 / q b) := by
  rw [relEnt, Finset.sum_eq_single b (fun y _ hy => by rw [ite_eq_right hy, zero_mul])
    fun h => absurd (Finset.mem_univ b) h, ite_eq_left rfl, one_mul]

/-- **Klyubin's empowerment of the second round**: `log₂ 3` after heads, 1 after tails.

* `c`: the side of the coin

The result is the equation. -/
theorem klyubin_secondRound (c : Bool) :
    klyubinEmpowerment (⟨Fin 3, fun a y => if y = coinNext c a then 1 else 0⟩ : Menu (Fin 3))
      = cond c (Real.logb 2 3) 1 := by
  have ok : (⟨Fin 3, fun a y => if y = coinNext c a then 1 else 0⟩ : Menu (Fin 3)).Ok :=
    (ok_coinActs.2.2.2 c).1
  cases c
  · refine klyubin_eq_of_equal ok (p := ![1 / 2, 1 / 4, 1 / 4]) (q := ![1 / 2, 1 / 2, 0])
      ⟨fun i => ?_, ?_⟩ ?_ (fun (i : Fin 3) y hy => ?_) fun (i : Fin 3) => ?_
    · fin_cases i <;> norm_num
    · show ∑ i : Fin 3, _ = _
      norm_num [Fin.sum_univ_three]
    · funext y
      show ∑ i : Fin 3, _ = _
      fin_cases y <;> norm_num [Fin.sum_univ_three, coinNext]
    · fin_cases y
      · norm_num at hy
      · norm_num at hy
      · fin_cases i <;> norm_num [coinNext]
    · show relEnt (fun y => if y = coinNext false i then 1 else 0) _ = 1
      rw [relEnt_point]
      have h : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) (coinNext false i) = 1 / 2 := by
        fin_cases i <;> norm_num [coinNext]
      rw [h, one_div_one_div, Real.logb_self_eq_one one_lt_two]
  · refine klyubin_eq_of_equal ok (p := fun _ => 1 / 3) (q := fun _ => 1 / 3)
      ⟨fun i => by norm_num, ?_⟩ ?_ (fun i y hy => by norm_num at hy) fun (i : Fin 3) => ?_
    · show ∑ i : Fin 3, _ = _
      norm_num [Fin.sum_univ_three]
    · funext y
      show ∑ i : Fin 3, _ = _
      fin_cases y <;> norm_num [Fin.sum_univ_three, coinNext]
    · show relEnt (fun y => if y = coinNext true i then 1 else 0) _ = Real.logb 2 3
      rw [relEnt_point, one_div_one_div]

/-- **with strategies Klyubin's empowerment of the example is `(log₂ 3 + 1)/2`.**

The result is the equation. -/
theorem klyubin_coinActs : klyubin (untilEnd coinActs.tree) = (Real.logb 2 3 + 1) / 2 := by
  have ok2 := fun c => ok_untilEnd (ok_coinActs.2.2.2 c)
  have e := klyubin_goOn (S := ⟨Bool, ⟨Fin 3, fun _ _ => 1 / 2⟩, fun _ => 1, fun _ => 0⟩)
    (T := fun c => untilEnd (.round (Fin 3) ⟨Fin 3, fun a y => if y = coinNext c a then 1 else 0⟩
      (fun _ => 1) (fun _ => 0) fun _ => .stop))
    ⟨ok_coinActs.1, ok_coinActs.2.1, ok_coinActs.2.2.1⟩ ok2
  have e2 : ∀ c, klyubin (untilEnd (.round (Fin 3)
      ⟨Fin 3, fun a y => if y = coinNext c a then 1 else 0⟩ (fun _ => 1) (fun _ => 0)
        fun _ => .stop)) = cond c (Real.logb 2 3) 1 := fun c => by
    rw [← klyubin_secondRound c]
    refine (klyubin_goOn (S := ⟨Fin 3, _, fun _ => 1, fun _ => 0⟩) (T := fun _ => sure 1 0)
      ⟨(ok_coinActs.2.2.2 c).1, fun _ => one_pos, fun _ => le_rfl⟩
      fun _ => ok_sure one_pos le_rfl).trans ?_
    simp only [klyubin_sure, mul_zero, Finset.sum_const_zero]
    exact planCapacity_zero _
  refine e.trans ?_
  have h : ∀ i : Fin 3, ∑ c : Bool, (1 / 2 : ℝ) * cond c (Real.logb 2 3) 1
      = 0 + (Real.logb 2 3 + 1) / 2 := fun _ => by
    rw [Fintype.sum_bool]
    show 1 / 2 * Real.logb 2 3 + 1 / 2 * 1 = _
    ring
  have h2 : (fun i : Fin 3 => ∑ c : Bool, (1 / 2 : ℝ) * klyubin (untilEnd (.round (Fin 3)
      ⟨Fin 3, fun a y => if y = coinNext c a then 1 else 0⟩ (fun _ => 1) (fun _ => 0)
        fun _ => .stop))) = fun i => 0 + (Real.logb 2 3 + 1) / 2 := funext fun i => by
    simp only [e2]
    exact h i
  refine (congrArg (planCapacity (⟨Fin 3, fun _ _ => 1 / 2⟩ : Menu Bool)) h2).trans ?_
  rw [planCapacity_add ok_coinActs.1, planCapacity_zero, klyubin_const ok_coinActs.1
    fun _ _ => rfl, zero_add]

/-- **the plans of a person who fixes both acts, named by the second act**; the first act changes
nothing.

The result is a menu on the whole courses of the example. -/
noncomputable def coinMenu : Menu (untilEnd coinActs.tree).Out :=
  ⟨Fin 3, fun a => (untilEnd coinActs.tree).menu.law (fixedPlan coinActs fun _ => a)⟩

/-- the plans named by the second act bring about the same as all fixed sequences of acts.

The result is the equation of the two values of Klyubin's empowerment. -/
theorem klyubin_actsFixed_eq : klyubin (actsFixed coinActs) = klyubinEmpowerment coinMenu := by
  have ok := (ok_actsFixed ok_coinActs).menu
  have ok' : coinMenu.Ok := fun a => (ok_untilEnd ok_coinActs).menu _
  refine le_antisymm (klyubin_within_le ok ok' (Menu.Sub.within ?_))
    (klyubin_within_le ok' ok (Menu.Sub.within fun a => ⟨⟨_, _, rfl⟩, rfl⟩))
  rintro ⟨_, f, rfl⟩
  exact ⟨f 1, rfl⟩

/-- the relative entropy of a plan with fixed acts: half a term for each side of the coin.

* `a`: the second act
* `q`: the reference, a function on the whole courses

The result is the equation. -/
theorem relEnt_coinMenu (a : Fin 3) (q : (untilEnd coinActs.tree).Out → ℝ) :
    relEnt (coinMenu.law a) q
      = 1 / 2 * Real.logb 2 (1 / 2 / q ⟨true, coinNext true a, ()⟩)
        + 1 / 2 * Real.logb 2 (1 / 2 / q ⟨false, coinNext false a, ()⟩) := by
  have key : ∀ c : Bool, ∑ z : (Σ _ : Fin 3, Unit),
      1 / 2 * ((if z.1 = coinNext c a then (1 : ℝ) else 0) * 1)
        * Real.logb 2 (1 / 2 * ((if z.1 = coinNext c a then (1 : ℝ) else 0) * 1) / q ⟨c, z⟩)
      = 1 / 2 * Real.logb 2 (1 / 2 / q ⟨c, coinNext c a, ()⟩) := fun c => by
    rw [Finset.sum_eq_single (⟨coinNext c a, ()⟩ : Σ _ : Fin 3, Unit)]
    · rw [ite_eq_left rfl, mul_one, mul_one]
      rfl
    · rintro ⟨y, u⟩ _ hy
      have : y ≠ coinNext c a := fun h => hy (by subst h; rfl)
      show 1 / 2 * ((if y = coinNext c a then (1 : ℝ) else 0) * 1) * _ = 0
      rw [ite_eq_right this, zero_mul, mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  show ∑ z : (Σ _ : Bool, Σ _ : Fin 3, Unit), _ = _
  rw [Fintype.sum_sigma, Fintype.sum_bool]
  exact congrArg₂ (· + ·) (key true) (key false)

/-- two halves of logarithms make up one logarithm.

* `hu`, `hv`: the first two numbers are positive
* `h`: their product is the square of the third
* `u`, `v`, `w`: the numbers (implicit)

The result is the equation. -/
theorem half_logb_add {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u * v = w ^ 2) :
    1 / 2 * Real.logb 2 u + 1 / 2 * Real.logb 2 v = Real.logb 2 w := by
  rw [← mul_add, ← Real.logb_mul hu.ne' hv.ne', h, Real.logb_pow]
  push_cast
  ring

/-- **with acts that are fixed in advance Klyubin's empowerment of the example is `log₂ (1 + √2)`.**
It is reached if the first act has the probability `√2 − 1` and the others share the rest.

The result is the equation. -/
theorem klyubin_actsFixed_coinActs : klyubin (actsFixed coinActs) = Real.logb 2 (1 + √2) := by
  rw [klyubin_actsFixed_eq]
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  have s0 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have s1 : 1 < √2 := by nlinarith
  have s3 : √2 < 2 := by nlinarith
  have ok' : coinMenu.Ok := fun a => (ok_untilEnd ok_coinActs).menu _
  set p : Fin 3 → ℝ := ![√2 - 1, (2 - √2) / 2, (2 - √2) / 2] with hp
  have p0 : ∀ a, 0 < p a := fun a => by
    fin_cases a
    · exact sub_pos.2 s1
    · exact half_pos (sub_pos.2 s3)
    · exact half_pos (sub_pos.2 s3)
  have hl : IsLaw (ι := coinMenu.Opt) p := ⟨fun a => (p0 a).le, by
    show ∑ a : Fin 3, p a = 1
    rw [Fin.sum_univ_three]
    show √2 - 1 + (2 - √2) / 2 + (2 - √2) / 2 = 1
    ring⟩
  -- the chance of each course
  have q : ∀ (c : Bool) (y : Fin 3), play coinMenu p ⟨c, y, ()⟩
      = ∑ a : Fin 3, p a * (1 / 2 * ((if y = coinNext c a then 1 else 0) * 1)) := fun c y => rfl
  have qT : ∀ a, play coinMenu p ⟨true, coinNext true a, ()⟩ = p a / 2 := fun a => by
    rw [q, Fin.sum_univ_three]
    fin_cases a <;> simp [coinNext] <;> ring
  have qF : ∀ a, play coinMenu p ⟨false, coinNext false a, ()⟩
      = if a = 0 then (√2 - 1) / 2 else (2 - √2) / 2 := fun a => by
    rw [q, Fin.sum_univ_three]
    fin_cases a <;> simp [coinNext, hp] <;> ring
  refine klyubin_eq_of_equal ok' hl rfl
    (fun a => play_covers ok' (fun a => (p0 a).le) (p0 a).ne') fun (a : Fin 3) => ?_
  rw [relEnt_coinMenu, qT, qF]
  have hF : 0 < if a = 0 then (√2 - 1) / 2 else (2 - √2) / 2 := by
    split_ifs
    · linarith
    · linarith
  refine half_logb_add (div_pos one_half_pos (half_pos (p0 a))) (div_pos one_half_pos hF) ?_
  have n1 : √2 - 1 ≠ 0 := (sub_pos.2 s1).ne'
  have n2 : 2 - √2 ≠ 0 := (sub_pos.2 s3).ne'
  fin_cases a
  · show 1 / 2 / ((√2 - 1) / 2) * (1 / 2 / ((√2 - 1) / 2)) = _
    field_simp
    nlinarith
  · show 1 / 2 / ((2 - √2) / 2 / 2) * (1 / 2 / ((2 - √2) / 2)) = _
    field_simp
    nlinarith
  · show 1 / 2 / ((2 - √2) / 2 / 2) * (1 / 2 / ((2 - √2) / 2)) = _
    field_simp
    nlinarith

/-- **Klyubin's empowerment falls if the acts are fixed in advance**: in the example it is
`log₂ (1 + √2)` in the place of `(log₂ 3 + 1)/2`.

The result is the strict inequality. -/
theorem klyubin_actsFixed_lt : klyubin (actsFixed coinActs) < klyubin (untilEnd coinActs.tree) := by
  have s0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  have s3 : √2 < 3 / 2 := by nlinarith
  have h := Real.logb_lt_logb one_lt_two (by positivity : (0 : ℝ) < (1 + √2) ^ 2)
    (by nlinarith : (1 + √2) ^ 2 < 3 * 2)
  rw [Real.logb_pow, Real.logb_mul (by norm_num) two_ne_zero, Real.logb_self_eq_one one_lt_two] at h
  rw [klyubin_actsFixed_coinActs, klyubin_coinActs]
  push_cast at h
  linarith

end GoalFree

end SafeAgents
