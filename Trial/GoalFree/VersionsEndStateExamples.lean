import Trial.GoalFree.VersionsEndState

/-!
# Only the state at the end counts: two examples

Klyubin's empowerment over several steps has four versions: whole courses or only the state at the
end, strategies or acts that are fixed in advance (`Trial/GoalFree/VersionsEndState.lean`). Two
small worlds tell them apart.

* **What shows on the way only does not count at the end.** In the first world the state is the last
  act (`echo`). Whole courses give `n` bits after `n` steps (`klyubin_echo`), the end gives 1 bit,
  with strategies and with fixed acts (`klyubin_echo_end`).
* **What one must react to is lost with fixed acts.** In the second world a coin is tossed at each
  step, and the lamp is on just if the act differs from the coin before it (`lamp`). After two steps
  the original definition gives 0 bits, since the person does not know the coin when they fix the
  second act (`klyubin_lamp_openLoop`). With strategies the end gives 1 bit (`klyubin_lamp_end`).
* The individual power of whole courses is the same for fixed acts and for strategies
  (`power_actsFixed`). If only the end counts, this is no longer so: in the second world it falls by
  one bit (`power_lamp`).
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### What shows on the way only -/

/-- a law on two outcomes for sure is one of the plans of a free choice.

* `b`: the outcome

The result is the equation of the two laws. -/
theorem pickOne_law (b : Bool) : (pickOne Bool).law b = fun e => if e = b then 1 else 0 := by
  funext e
  unfold pickOne acts
  dsimp only
  split_ifs <;> rfl

/-- **The world in which the state is the last act.**

* `_w`: the present state, which does not matter
* `a`: the act
* `w'`: the next state

The result is the chance of the next state. -/
def echo (_w a w' : Bool) : ℝ := if w' = a then 1 else 0

/-- the chances of this world are probability laws.

* `w`: the present state
* `a`: the act

The result is the statement. -/
theorem echo_law (w a : Bool) : IsLaw (echo w a) := by
  refine ⟨fun w' => ?_, ?_⟩
  · unfold echo
    split_ifs <;> norm_num
  · cases a <;> simp [echo]

/-- **whole courses give one bit for each step.**

* `n`: the number of steps
* `w`: the first state

The result is the equation. -/
theorem klyubin_echo (n : ℕ) : ∀ w, klyubin (untilEnd (worldPlay echo n w).tree) = n := by
  induction n with
  | zero => exact fun w => (klyubin_sure 1 0).trans Nat.cast_zero.symm
  | succ n ih =>
    intro w
    have ok := ok_worldPlay echo_law (n + 1) w
    have e1 : klyubinEmpowerment (⟨Bool, echo w⟩ : Menu Bool) = 1 := by
      have h := klyubin_pickOne Bool
      rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] at h
      have s1 : (⟨Bool, echo w⟩ : Menu Bool).Sub (pickOne Bool) := fun b => ⟨b, pickOne_law b⟩
      have s2 : (pickOne Bool).Sub (⟨Bool, echo w⟩ : Menu Bool) :=
        fun b => ⟨b, (pickOne_law b).symm⟩
      rw [← h]
      exact le_antisymm (klyubin_within_le ok.1 (pickOne_ok Bool).1 s1.within)
        (klyubin_within_le (pickOne_ok Bool).1 ok.1 s2.within)
    refine (klyubin_goOn (S := ⟨Bool, ⟨Bool, echo w⟩, fun _ => 1, fun _ => 0⟩)
      (T := fun w' => untilEnd (worldPlay echo n w').tree) ⟨ok.1, ok.2.1, ok.2.2.1⟩
      fun w' => ok_untilEnd (ok.2.2.2 w')).trans ?_
    have h : (fun a : Bool => ∑ w', echo w a w' * klyubin (untilEnd (worldPlay echo n w').tree))
        = fun _ => 0 + (n : ℝ) := funext fun a => by
      simp only [ih]
      rw [← Finset.sum_mul, (echo_law w a).2, one_mul, zero_add]
    refine (congrArg (planCapacity (⟨Bool, echo w⟩ : Menu Bool)) h).trans ?_
    rw [planCapacity_add ok.1, planCapacity_zero, e1]
    push_cast
    ring

/-- the act `b`, taken at every step, leads to the state `b`.

* `b`: the act
* `n`: the number of steps before the last one
* `w`: the first state

The result is the equation of the laws. -/
theorem runLaw_echo (b : Bool) (n : ℕ) :
    ∀ w, runLaw echo (n + 1) w (fun _ => b) = fun e => if e = b then 1 else 0 := by
  have step : ∀ n w, runLaw echo (n + 1) w (fun _ => b) = runLaw echo n b fun _ => b :=
    fun n w => funext fun e => by
      show ∑ w', echo w b w' * runLaw echo n w' (fun _ => b) e = _
      rw [Finset.sum_eq_single b (fun w' _ h => by rw [echo, ite_eq_right h, zero_mul])
        fun h => absurd (Finset.mem_univ _) h, echo, ite_eq_left rfl, one_mul]
  induction n with
  | zero =>
    intro w
    rw [step]
    funext e
    unfold runLaw mergeBy id
    by_cases h : e = b
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  | succ n ih => exact fun w => (step (n + 1) w).trans (ih b)

/-- **the state at the end gives one bit, however many steps there are**, with strategies and with
acts that are fixed in advance.

* `n`: the number of steps before the last one
* `w`: the first state

The result is the conjunction of the two equations. -/
theorem klyubin_echo_end (n : ℕ) (w : Bool) :
    klyubinEmpowerment (endMenu (untilEnd (worldPlay echo (n + 1) w).tree)
      (lastState echo (n + 1) w)) = 1 ∧
    klyubinEmpowerment (openLoop echo (n + 1) w) = 1 := by
  have h := klyubin_pickOne Bool
  rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] at h
  obtain ⟨⟨h1, -⟩, -⟩ := openLoop_le echo_law (n + 1) w
  have ok := ok_endMenu (ok_untilEnd (ok_worldPlay echo_law (n + 1) w)) (lastState echo (n + 1) w)
  have low : 1 ≤ klyubinEmpowerment (openLoop echo (n + 1) w) := by
    rw [← h]
    exact klyubin_within_le (pickOne_ok Bool).1 (klyubin_openLoop echo_law (n + 1) w).1
      (Menu.Sub.within fun b => ⟨fun _ => b, (runLaw_echo b n w).trans (pickOne_law b).symm⟩)
  have up : klyubinEmpowerment (endMenu (untilEnd (worldPlay echo (n + 1) w).tree)
      (lastState echo (n + 1) w)) ≤ 1 := by
    have h2 := regKlyubinEmpowerment_le zero_le_one ok
    have h3 := logb_sum_reach_le zero_le_one ok
    rw [regKlyubinEmpowerment_one] at h2
    rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] at h3
    exact h2.trans h3
  exact ⟨le_antisymm up (low.trans h1), le_antisymm (h1.trans up) low⟩

/-! ### What one must react to -/

/-- **The world of the lamp and the coin.** A state is the pair of the coin and the lamp. The coin
is tossed again at each step; the lamp is on just if the act differs from the coin of the state
before.

* `w`: the present state: coin and lamp
* `a`: the act
* `w'`: the next state

The result is the chance of the next state. -/
noncomputable def lamp (w : Bool × Bool) (a : Bool) (w' : Bool × Bool) : ℝ :=
  if w'.2 = xor a w.1 then 1 / 2 else 0

/-- the chances of this world are probability laws.

* `w`: the present state
* `a`: the act

The result is the statement. -/
theorem lamp_law (w : Bool × Bool) (a : Bool) : IsLaw (lamp w a) := by
  refine ⟨fun w' => ?_, ?_⟩
  · unfold lamp
    split_ifs <;> norm_num
  · obtain ⟨c, l⟩ := w
    rw [Fintype.sum_prod_type]
    cases a <;> cases c <;> simp [lamp]

/-- **with acts that are fixed in advance all four states are equally likely after two steps.**

* `w`: the first state
* `f`: the two acts
* `e`: the state at the end

The result is the equation. -/
theorem runLaw_lamp (w : Bool × Bool) (f : Fin 2 → Bool) (e : Bool × Bool) :
    runLaw lamp 2 w f e = 1 / 4 := by
  have h : ∀ w', runLaw lamp 1 w' (fun k => f k.succ) e = lamp w' (f 1) e := fun w' => by
    show ∑ w'', lamp w' (f 1) w'' * mergeBy id w'' e = _
    rw [Finset.sum_eq_single e (fun y _ hy => by
      rw [mergeBy, ite_eq_right (show ¬ id y = e from hy), mul_zero])
      fun h => absurd (Finset.mem_univ _) h, mergeBy, ite_eq_left (show id e = e from rfl), mul_one]
  show ∑ w', lamp w (f 0) w' * runLaw lamp 1 w' (fun k => f k.succ) e = _
  simp only [h]
  obtain ⟨c, l⟩ := w
  obtain ⟨c', l'⟩ := e
  rw [Fintype.sum_prod_type]
  generalize f 0 = a
  generalize f 1 = b
  cases a <;> cases b <;> cases c <;> cases l' <;> simp [lamp] <;> norm_num

/-- **the original definition gives 0 bits after two steps.**

* `w`: the first state

The result is the equation. -/
theorem klyubin_lamp_openLoop (w : Bool × Bool) : klyubinEmpowerment (openLoop lamp 2 w) = 0 :=
  klyubin_const (klyubin_openLoop lamp_law 2 w).1 fun f g => funext fun e =>
    (runLaw_lamp w f e).trans (runLaw_lamp w g e).symm

/-- the law of the state after two steps, for a strategy.

* `[Fintype W]`, `[Fintype A]`, `[Nonempty A]`: finitely many states and acts, at least one act
* `W`, `A`: the states and the acts (implicit)
* `K`: the chance of each next state after each state and act
* `w`: the first state
* `a`: the first act
* `g`: the second act, after each state
* `e`: the state at the end

The result is the equation. -/
theorem end_two {W A : Type} [Fintype W] [Fintype A] [Nonempty A] (K : W → A → W → ℝ) (w : W)
    (a : A) (g : W → A) (e : W) :
    (endMenu (untilEnd (worldPlay K 2 w).tree) (lastState K 2 w)).law
      ((a, fun w' => (g w', fun _ => (() : Unit))) : A × (W → A × (W → Unit))) e
        = ∑ w', K w a w' * K w' (g w') e := by
  show ∑ z : (Σ _ : W, Σ _ : W, Unit), K w a z.1 * (K z.1 (g z.1) z.2.1 * 1)
    * mergeBy (fun z : (Σ _ : W, Σ _ : W, Unit) => z.2.1) z e = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.sum_eq_single (⟨e, ()⟩ : Σ _ : W, Unit)]
  · rw [mergeBy, ite_eq_left rfl, mul_one, mul_one]
  · rintro ⟨y, u⟩ _ hy
    have : y ≠ e := fun h => hy (by subst h; rfl)
    rw [mergeBy, ite_eq_right this, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- no strategy makes a state of the end more likely than 1/2.

* `w`: the first state
* `i`: the strategy
* `e`: the state at the end

The result is the inequality. -/
theorem end_lamp_le (w : Bool × Bool)
    (i : (endMenu (untilEnd (worldPlay lamp 2 w).tree) (lastState lamp 2 w)).Opt)
    (e : Bool × Bool) :
    (endMenu (untilEnd (worldPlay lamp 2 w).tree) (lastState lamp 2 w)).law i e ≤ 1 / 2 := by
  have h := end_two lamp w (i : Bool × (Bool × Bool → Bool × (Bool × Bool → Unit))).1
    (fun w' => ((i : Bool × (Bool × Bool → Bool × (Bool × Bool → Unit))).2 w').1) e
  refine (Eq.trans rfl h).trans_le ?_
  have l := lamp_law w (i : Bool × (Bool × Bool → Bool × (Bool × Bool → Unit))).1
  calc _ ≤ ∑ w', lamp w (i : Bool × (Bool × Bool → Bool × (Bool × Bool → Unit))).1 w' * (1 / 2) :=
        Finset.sum_le_sum fun w' _ => mul_le_mul_of_nonneg_left (by
          unfold lamp
          split_ifs <;> norm_num) (l.1 w')
    _ = 1 / 2 := by rw [← Finset.sum_mul, l.2, one_mul]

/-- **the strategy that switches the lamp to `b`**: the second act is chosen after the coin is seen.

* `b`: the state of the lamp that is aimed at

The result is a strategy, given by the first act and by the second act after each state. -/
def lampTo (b : Bool) : Bool × (Bool × Bool → Bool × (Bool × Bool → Unit)) :=
  (true, fun w' => (xor b w'.1, fun _ => ()))

/-- with this strategy the lamp is in the state `b` at the end, and the coin is fair.

* `w`: the first state
* `b`: the state of the lamp that is aimed at
* `e`: the state at the end

The result is the equation. -/
theorem end_lampTo (w : Bool × Bool) (b : Bool) (e : Bool × Bool) :
    (endMenu (untilEnd (worldPlay lamp 2 w).tree) (lastState lamp 2 w)).law (lampTo b) e
      = if e.2 = b then 1 / 2 else 0 := by
  refine (end_two lamp w true (fun w' => xor b w'.1) e).trans ?_
  have h : ∀ w' : Bool × Bool, lamp w' (xor b w'.1) e = if e.2 = b then 1 / 2 else 0 := fun w' => by
    rw [lamp, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  simp only [h]
  rw [← Finset.sum_mul, (lamp_law w true).2, one_mul]

/-- **with strategies the end gives one bit.**

* `w`: the first state

The result is the equation. -/
theorem klyubin_lamp_end (w : Bool × Bool) :
    klyubinEmpowerment (endMenu (untilEnd (worldPlay lamp 2 w).tree) (lastState lamp 2 w)) = 1 := by
  have ok := ok_endMenu (ok_untilEnd (ok_worldPlay lamp_law 2 w)) (lastState lamp 2 w)
  refine le_antisymm (klyubin_le ok (q := fun _ => 1 / 4) ⟨fun _ => by norm_num, ?_⟩
    (fun i y hy => by norm_num at hy) fun i => ?_) ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    norm_num
  · refine (Finset.sum_le_sum fun e _ => ?_).trans (ok i).2.le
    rcases ((ok i).1 e).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · refine mul_le_of_le_one_right h.le ?_
      rw [Real.logb_le_iff_le_rpow one_lt_two (div_pos h (by norm_num)), Real.rpow_one]
      have := end_lamp_le w i e
      rw [div_le_iff₀ (by norm_num)]
      linarith
  · have h := klyubin_pickOne Bool
    rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] at h
    rw [← h]
    refine (klyubin_within_le (pickOne_ok Bool).1 (ok.garble (mergeBy_channel Prod.snd).1
      (mergeBy_channel Prod.snd).2) (Menu.Sub.within fun (b : Bool) => ⟨lampTo b, ?_⟩)).trans
        (klyubin_garble_le ok (mergeBy_channel Prod.snd))
    refine Eq.trans ?_ (pickOne_law b).symm
    funext l
    have e1 : ∑ e, (endMenu (untilEnd (worldPlay lamp 2 w).tree) (lastState lamp 2 w)).law
        (lampTo b) e * mergeBy Prod.snd e l = if l = b then 1 else 0 := by
      have e2 : ∀ e, (endMenu (untilEnd (worldPlay lamp 2 w).tree) (lastState lamp 2 w)).law
          (lampTo b) e * mergeBy Prod.snd e l
            = (if e.2 = b then 1 / 2 else 0) * mergeBy Prod.snd e l :=
        fun e => congrArg (· * mergeBy Prod.snd e l) (end_lampTo w b e)
      rw [Finset.sum_congr rfl fun e _ => e2 e, Fintype.sum_prod_type]
      cases b <;> cases l <;> simp [mergeBy]
    exact e1

/-- **if only the end counts, the individual power falls by one bit when the acts are fixed in
advance** (all volumes 1, no delays): from `2/ζ − 1` to `2/ζ − 2`.

* `ζ`: the exponent (implicit)
* `hζ`: it is positive
* `r`: the rate of time
* `w`: the first state

The result is the conjunction of the two equations: with strategies, and with fixed acts. -/
theorem power_lamp {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) (w : Bool × Bool) :
    power ζ r ⟨Bool × Bool, endMenu (untilEnd (worldPlay lamp 2 w).tree) (lastState lamp 2 w),
      fun _ => 1, fun _ => 0⟩ = 2 / ζ - 1 ∧
    power ζ r ⟨Bool × Bool, openLoop lamp 2 w, fun _ => 1, fun _ => 0⟩ = 2 / ζ - 2 := by
  have key : ∀ (M : Menu (Bool × Bool)) (k : ℕ), (∀ e, M.reach e = (1 / 2) ^ k) →
      power ζ r ⟨Bool × Bool, M, fun _ => 1, fun _ => 0⟩ = 2 / ζ - k := fun M k hM => by
    have e : value ζ r ⟨Bool × Bool, M, fun _ => 1, fun _ => 0⟩ = 2 ^ (2 - ζ * k) := by
      show ∑ e, (1 : ℝ) ^ (1 - ζ) * (Real.exp (-(r * 0)) * M.reach e) ^ ζ = _
      simp only [hM, Real.one_rpow, mul_zero, neg_zero, Real.exp_zero, one_mul]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul,
        Real.rpow_sub two_pos, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
        Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg two_pos.le, mul_comm ζ]
      norm_num
    rw [power, e, Real.logb_rpow two_pos (by norm_num)]
    field_simp
  constructor
  · refine (key _ 1 fun e => ?_).trans (by norm_num)
    refine le_antisymm (Menu.reach_le fun i => (end_lamp_le w i e).trans (by norm_num)) ?_
    have h := Menu.le_reach (endMenu (untilEnd (worldPlay lamp 2 w).tree) (lastState lamp 2 w)) e
      (lampTo e.2)
    rw [end_lampTo, ite_eq_left rfl] at h
    simpa using h
  · refine (key _ 2 fun e => ?_).trans (by norm_num)
    obtain ⟨f, hf⟩ := (openLoop lamp 2 w).exists_reach e
    rw [hf]
    refine (runLaw_lamp w f e).trans (by norm_num)

end GoalFree

end SafeAgents
