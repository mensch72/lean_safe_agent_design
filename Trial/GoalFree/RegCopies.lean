import Trial.GoalFree.RegBasics
import Trial.GoalFree.BitsSpread

/-!
# The regularised version: the same situation many times (trial, for review)

What the two halves of the main proof need about `n` copies of a situation `S`, one after the other
(`copies S n`). Volumes multiply along the copies, delays add up, and so do the logarithms.

* `copiesProd S g n`: the product of a number `g` of the outcome over the rounds; its sum over all
  courses is `(∑_y g_y)^n` (`sum_copiesProd`). Volumes and `sureCount` have this form.
* `RegForm.abs_copies_le`: for every menu on the courses, whatever it is, power is at most
  `n · const` in absolute value. So events with a chance that falls exponentially do not matter.
* `ratioMean_copies`: a bound on the mean of a power of the ratio to `g`, for the copies, with plans
  that may look at the earlier outcomes.
* `meanOf`, `copies_typical`: three bounds at once for a way to draw the plan.

**Status**: proved with the standard axioms only; no `sorry`. New definitions: `copiesProd`,
`meanOf`, devices of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {b ρ : ℝ} {S : Situation}

/-! ### Products over the rounds -/

/-- **the product of a number of the outcome over the rounds.**

* `n`: how many rounds
* `S`: the situation
* `g`: the number of each outcome of one round
* the third argument: the number `n` of rounds

The result is a real for each course of the `n` rounds. -/
noncomputable def copiesProd (S : Situation) (g : S.Out → ℝ) : ∀ n, (copies S n).Out → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun z : (copies S n).Out × S.Out => copiesProd S g n z.1 * g z.2

/-- it is positive.

* `h`: `∀ (y : S.Out), 0 < g y`
* `S`: the situation (implicit)
* `g`: the number of each outcome (implicit), with `h`: positive
* `n`: how many rounds
* `z`: the course

The result is the inequality. -/
theorem copiesProd_pos {g : S.Out → ℝ} (h : ∀ y, 0 < g y) (n : ℕ) :
    ∀ z, 0 < copiesProd S g n z := by
  induction n with
  | zero => exact fun _ => one_pos
  | succ n ih => exact fun z : (copies S n).Out × S.Out => mul_pos (ih z.1) (h z.2)

/-- its sum over all courses.

* `S`: the situation (implicit)
* `g`: the number of each outcome
* `n`: how many rounds

The result is the equation. -/
theorem sum_copiesProd (g : S.Out → ℝ) (n : ℕ) :
    ∑ z, copiesProd S g n z = (∑ y, g y) ^ n := by
  induction n with
  | zero =>
    show ∑ _ : Unit, (1 : ℝ) = _
    simp
  | succ n ih =>
    refine (Fintype.sum_prod_type fun z : (copies S n).Out × S.Out =>
      copiesProd S g n z.1 * g z.2).trans ?_
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul, ih, pow_succ]

/-- products multiply.

* `S`: the situation (implicit)
* `g`, `g'`: the two numbers of each outcome
* `n`: how many rounds
* `z`: the course

The result is the equation. -/
theorem copiesProd_mul (g g' : S.Out → ℝ) (n : ℕ) : ∀ z,
    copiesProd S g n z * copiesProd S g' n z = copiesProd S (fun y => g y * g' y) n z := by
  induction n with
  | zero => exact fun _ => one_mul 1
  | succ n ih =>
    intro (z : (copies S n).Out × S.Out)
    show copiesProd S g n z.1 * g z.2 * (copiesProd S g' n z.1 * g' z.2)
      = copiesProd S (fun y => g y * g' y) n z.1 * (g z.2 * g' z.2)
    rw [← ih, mul_mul_mul_comm]

/-- powers of the product.

* `h`: `∀ (y : S.Out), 0 < g y`
* `S`: the situation (implicit)
* `g`: the number of each outcome (implicit), with `h`: positive
* `e`: the exponent
* `n`: how many rounds
* `z`: the course

The result is the equation. -/
theorem copiesProd_rpow {g : S.Out → ℝ} (h : ∀ y, 0 < g y) (e : ℝ) (n : ℕ) : ∀ z,
    copiesProd S g n z ^ e = copiesProd S (fun y => g y ^ e) n z := by
  induction n with
  | zero => exact fun _ => Real.one_rpow e
  | succ n ih =>
    intro (z : (copies S n).Out × S.Out)
    show (copiesProd S g n z.1 * g z.2) ^ e = copiesProd S (fun y => g y ^ e) n z.1 * g z.2 ^ e
    rw [← ih, Real.mul_rpow (copiesProd_pos h n z.1).le (h z.2).le]

/-- the volumes are such a product.

* `S`: the situation (implicit)
* `n`: how many rounds
* `z`: the course

The result is the equation. -/
theorem vol_copies (n : ℕ) : ∀ z, (copies S n).vol z = copiesProd S S.vol n z := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun z : (copies S n).Out × S.Out => congrArg (· * S.vol z.2) (ih z.1)

/-- **the number of options of each course as a sure outcome is such a product.**

* `hS`: `S.Ok`
* `b`, `ρ`: the two numbers of the metric (implicit)
* `S`: the situation (implicit), with `hS`: its laws
* `n`: how many rounds
* `z`: the course

The result is the equation. -/
theorem sureCount_copies (hS : S.Ok) (n : ℕ) : ∀ z,
    sureCount b ρ ((copies S n).vol z) ((copies S n).delay z)
      = copiesProd S (fun y => sureCount b ρ (S.vol y) (S.delay y)) n z := by
  induction n with
  | zero =>
    intro z
    show sureCount b ρ 1 0 = 1
    rw [sureCount, Real.one_rpow, mul_zero, neg_zero, Real.rpow_zero, one_mul]
  | succ n ih =>
    exact fun z : (copies S n).Out × S.Out =>
      (sureCount_mul ((ok_copies hS n).vol z.1) (hS.vol z.2) _ _).trans
        (congrArg (· * sureCount b ρ (S.vol z.2) (S.delay z.2)) (ih z.1))

/-- delays add up.

* `h`: `∀ (y : S.Out), S.delay y ≤ D`
* `S`: the situation (implicit)
* `D`: a time (implicit), with `h`: no outcome of one round comes later
* `n`: how many rounds
* `z`: the course

The result is the inequality. -/
theorem delay_copies_le {D : ℝ} (h : ∀ y, S.delay y ≤ D) (n : ℕ) :
    ∀ z, (copies S n).delay z ≤ n * D := by
  induction n with
  | zero =>
    intro z
    show (0 : ℝ) ≤ _
    rw [Nat.cast_zero, zero_mul]
  | succ n ih =>
    intro (z : (copies S n).Out × S.Out)
    refine (add_le_add (ih z.1) (h z.2)).trans (le_of_eq ?_)
    push_cast
    ring

/-! ### A bound for all menus on the courses -/

/-- **whatever the menu on the courses is, power is at most `n · c` in absolute value.**

* `h`, `hS`: `GoalFree.RegForm X b ρ`; `S.Ok`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `S`: the situation (implicit), with `hS`: its laws

The result is a number `c` that serves for every number `n` of rounds and every menu. -/
theorem RegForm.abs_copies_le (h : RegForm X b ρ) (hS : S.Ok) :
    ∃ c, 0 ≤ c ∧ ∀ n (M : Menu (copies S n).Out), M.Ok →
      |X ((copies S n).withMenu M)| ≤ n * c := by
  obtain ⟨C, hC⟩ : ∃ C, Real.logb 2 (∑ y, sureCount b ρ (S.vol y) (S.delay y)) = C := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, b * Real.logb 2 (∑ y, S.vol y) + ρ * ∑ y, S.delay y = V := ⟨_, rfl⟩
  refine ⟨|C| + |V|, by positivity, fun n M hM => abs_le.2 ⟨?_, ?_⟩⟩
  · have d : ∀ z, (copies S n).delay z ≤ n * ∑ y, S.delay y := delay_copies_le
      (fun y => Finset.single_le_sum (fun y _ => hS.delay y) (Finset.mem_univ y)) n
    have l := h.le_of_delay ((ok_copies hS n).withMenu hM) d
    have e : ∑ z, (copies S n).vol z = (∑ y, S.vol y) ^ n :=
      (Finset.sum_congr rfl fun z _ => vol_copies n z).trans (sum_copiesProd _ n)
    refine le_trans ?_ l
    show _ ≤ -(b * Real.logb 2 (∑ z, (copies S n).vol z)) - ρ * (n * ∑ y, S.delay y)
    rw [e, Real.logb_pow, show -(b * (n * Real.logb 2 (∑ y, S.vol y))) - ρ * (n * ∑ y, S.delay y)
      = -(n * V) by rw [← hV]; ring]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      ((le_abs_self V).trans (le_add_of_nonneg_left (abs_nonneg C))) n.cast_nonneg)
  · have u := h.le_logb ((ok_copies hS n).withMenu hM)
    refine u.trans ?_
    show Real.logb 2 (∑ z, sureCount b ρ ((copies S n).vol z) ((copies S n).delay z)) ≤ _
    rw [Finset.sum_congr rfl fun z _ => sureCount_copies hS n z, sum_copiesProd, Real.logb_pow, hC]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg V))) n.cast_nonneg

/-! ### Plans that may look at the earlier outcomes -/

/-- **a bound on the mean of a power of the ratio, for the copies.**

* `hS`, `g0`, `B0`: `S.Ok`; `∀ (y : S.Out), 0 < g y`; `0 ≤ B`
* `h`: `∀ (i : S.menu.Opt), GoalFree.ratioMean θ (S.menu.law i) g ≤ B`
* `S`: the situation (implicit), with `hS`: its laws
* `g`: the reference, a positive number of each outcome (implicit), with `g0`: positive
* `θ`: the exponent (implicit)
* `B`: the bound (implicit), with `B0`: not negative, `h`: it holds for every plan
* `n`: how many rounds
* `i`: the plan for all rounds

The result is the bound `B^n` for every plan of the copies; its reference is the product. -/
theorem ratioMean_copies (hS : S.Ok) {g : S.Out → ℝ} (g0 : ∀ y, 0 < g y) {θ B : ℝ} (B0 : 0 ≤ B)
    (h : ∀ i, ratioMean θ (S.menu.law i) g ≤ B) (n : ℕ) :
    ∀ i, ratioMean θ ((copies S n).menu.law i) (copiesProd S g n) ≤ B ^ n := by
  induction n with
  | zero =>
    intro i
    show ∑ _ : Unit, (1 : ℝ) * (1 / 1) ^ θ ≤ B ^ 0
    simp
  | succ n ih =>
    intro (i : (copies S n).menu.Opt × ((copies S n).Out → S.menu.Opt))
    have o := (ok_copies hS n).menu
    have Q0 := copiesProd_pos g0 n
    refine (ratioMean_prod θ (p := (copies S n).menu.law i.1) (q := copiesProd S g n)
      (p' := fun z => S.menu.law (i.2 z)) (q' := g) (o i.1).1 (fun z => (Q0 z).le)
      (fun z => (hS.menu (i.2 z)).1) fun y => (g0 y).le).le.trans ?_
    rw [pow_succ]
    refine le_trans (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h (i.2 z))
      (mul_nonneg ((o i.1).1 z) (Real.rpow_nonneg (div_nonneg ((o i.1).1 z) (Q0 z).le) θ))) ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (ih i.1) B0

/-! ### A way to draw the plan -/

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-- **The mean of a number that depends on the plan and on the outcome**, for a plan that is drawn.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu
* `p`: the chance with which each plan is drawn
* `x`: the number for each plan and outcome

The result is a real. -/
noncomputable def meanOf (M : Menu Ω) (p : M.Opt → ℝ) (x : M.Opt → Ω → ℝ) : ℝ :=
  ∑ i, p i * ∑ y, M.law i y * x i y

/-- it is not negative.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`, `hx`: `M.Ok`; `GoalFree.IsLaw p`; `∀ (i : M.Opt) (y : Ω), 0 ≤ x i y`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws
* `p`: the chances of the plans (implicit), with `hp`: a probability law
* `x`: the number (implicit), with `hx`: not negative

The result is the inequality. -/
theorem meanOf_nonneg {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (hp : IsLaw p)
    {x : M.Opt → Ω → ℝ} (hx : ∀ i y, 0 ≤ x i y) : 0 ≤ meanOf M p x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i)
    (Finset.sum_nonneg fun y _ => mul_nonneg ((hM i).1 y) (hx i y))

/-- the mean of a product, for two rounds without a look at the first outcome.

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `Ω`, `Ω'`: the outcomes of the two rounds, finitely many (implicit)
* `M`, `L`: the menus
* `p`, `r`: the chances of their plans
* `x`, `x'`: the numbers

The result is the equation. -/
theorem meanOf_prod (M : Menu Ω) (L : Menu Ω') (p : M.Opt → ℝ) (r : L.Opt → ℝ)
    (x : M.Opt → Ω → ℝ) (x' : L.Opt → Ω' → ℝ) :
    meanOf (M.prod L) (fun i : M.Opt × L.Opt => p i.1 * r i.2)
      (fun (i : M.Opt × L.Opt) (z : Ω × Ω') => x i.1 z.1 * x' i.2 z.2)
      = meanOf M p x * meanOf L r x' := by
  unfold meanOf
  rw [Finset.sum_mul_sum]
  refine (Fintype.sum_prod_type _).trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  refine congrArg (p i * r j * ·) ((Fintype.sum_prod_type _).trans ?_)
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => mul_mul_mul_comm _ _ _ _

/-- **three bounds at once for the copies**, with plans that ignore the earlier outcomes: how much
the drawn plan stands out, how likely the outcome is compared with its volume, and the delay.

* `hS`, `hp`: `S.Ok`; `GoalFree.IsLaw p`
* `h1`: `(GoalFree.meanOf S.menu p fun i y ↦ (S.menu.law i y / GoalFree.play S.menu p y) ^ (-θ)) ≤
  B₁`
* `h2`: `(GoalFree.meanOf S.menu p fun i y ↦ (S.menu.law i y / S.vol y) ^ (-θ)) ≤ B₂`
* `h3`: `(GoalFree.meanOf S.menu p fun x y ↦ 2 ^ (θ * S.delay y)) ≤ B₃`
* `S`: the situation (implicit), with `hS`: its laws
* `p`: the chances with which the plans are drawn (implicit), with `hp`: a probability law
* `θ`: the exponent (implicit)
* `B₁`, `B₂`, `B₃`: the bounds (implicit), with `h1`, `h2`, `h3`: they hold for one round
* `n`: how many rounds

The result is a menu `L` of some of the plans for the copies, with a way to draw them, and with the
`n`-th powers of the bounds. -/
theorem copies_typical (hS : S.Ok) {p : S.menu.Opt → ℝ} (hp : IsLaw p) {θ B₁ B₂ B₃ : ℝ}
    (h1 : meanOf S.menu p (fun i y => (S.menu.law i y / play S.menu p y) ^ (-θ)) ≤ B₁)
    (h2 : meanOf S.menu p (fun i y => (S.menu.law i y / S.vol y) ^ (-θ)) ≤ B₂)
    (h3 : meanOf S.menu p (fun _ y => (2 : ℝ) ^ (θ * S.delay y)) ≤ B₃) (n : ℕ) :
    ∃ (L : Menu (copies S n).Out) (r : L.Opt → ℝ), L.Ok ∧ L.Sub (copies S n).menu ∧ IsLaw r ∧
      meanOf L r (fun i z => (L.law i z / play L r z) ^ (-θ)) ≤ B₁ ^ n ∧
      meanOf L r (fun i z => (L.law i z / (copies S n).vol z) ^ (-θ)) ≤ B₂ ^ n ∧
      meanOf L r (fun _ z => (2 : ℝ) ^ (θ * (copies S n).delay z)) ≤ B₃ ^ n := by
  have hq' := play_law hS.menu hp
  have n1 : ∀ i y, 0 ≤ (S.menu.law i y / play S.menu p y) ^ (-θ) := fun i y =>
    Real.rpow_nonneg (div_nonneg ((hS.menu i).1 y) (hq'.1 y)) _
  have n2 : ∀ i y, 0 ≤ (S.menu.law i y / S.vol y) ^ (-θ) := fun i y =>
    Real.rpow_nonneg (div_nonneg ((hS.menu i).1 y) (hS.vol y).le) _
  have n3 : ∀ (_ : S.menu.Opt) y, 0 ≤ (2 : ℝ) ^ (θ * S.delay y) := fun _ y =>
    Real.rpow_nonneg two_pos.le _
  induction n with
  | zero =>
    have pl : ∀ z : Unit, play (copies S 0).menu (fun _ => (1 : ℝ)) z = 1 := fun z => by
      show ∑ _ : Unit, (1 : ℝ) * 1 = 1
      simp
    refine ⟨(copies S 0).menu, fun _ => 1, (ok_copies hS 0).menu, fun i => ⟨i, rfl⟩,
      ⟨fun _ => zero_le_one, ?_⟩, ?_, ?_, ?_⟩
    · show ∑ _ : Unit, (1 : ℝ) = 1
      simp
    · show ∑ _ : Unit, (1 : ℝ) * ∑ _ : Unit, (1 : ℝ) * (1 / ∑ _ : Unit, (1 : ℝ) * 1) ^ (-θ) ≤ _
      simp
    · show ∑ _ : Unit, (1 : ℝ) * ∑ _ : Unit, (1 : ℝ) * (1 / 1) ^ (-θ) ≤ _
      simp
    · show ∑ _ : Unit, (1 : ℝ) * ∑ _ : Unit, (1 : ℝ) * (2 : ℝ) ^ (θ * 0) ≤ _
      simp
  | succ n ih =>
    obtain ⟨L, r, hL, hs, hr, g1, g2, g3⟩ := ih
    have hq := play_law hL hr
    have e : ∀ z : (copies S n).Out × S.Out,
        play (L.prod S.menu) (fun i : L.Opt × S.menu.Opt => r i.1 * p i.2) z
          = play L r z.1 * play S.menu p z.2 := fun z => by
      refine (Fintype.sum_prod_type _).trans ?_
      rw [play, play, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
    have step : ∀ {x : L.Opt → (copies S n).Out → ℝ} {x' : S.menu.Opt → S.Out → ℝ}
        {x'' : L.Opt × S.menu.Opt → (copies S n).Out × S.Out → ℝ} {B : ℝ},
        (∀ i y, 0 ≤ x i y) → (∀ i y, 0 ≤ x' i y) → meanOf L r x ≤ B ^ n → meanOf S.menu p x' ≤ B →
        (∀ i z, x'' i z = x i.1 z.1 * x' i.2 z.2) →
        meanOf (L.prod S.menu) (fun i : L.Opt × S.menu.Opt => r i.1 * p i.2) x'' ≤ B ^ (n + 1) := by
      intro x x' x'' B a0 a0' a1 a1' a2
      have B0 : 0 ≤ B := (meanOf_nonneg hS.menu hp a0').trans a1'
      rw [show x'' = fun (i : L.Opt × S.menu.Opt) (z : (copies S n).Out × S.Out) =>
        x i.1 z.1 * x' i.2 z.2 from funext fun i => funext fun z => a2 i z,
        meanOf_prod L S.menu r p x x', pow_succ]
      exact mul_le_mul a1 a1' (meanOf_nonneg hS.menu hp a0') (pow_nonneg B0 n)
    refine ⟨L.prod S.menu, fun i : L.Opt × S.menu.Opt => r i.1 * p i.2, hL.prod hS.menu,
      fun (i : L.Opt × S.menu.Opt) => ?_, ⟨fun i => mul_nonneg (hr.1 _) (hp.1 _), ?_⟩, ?_, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hs i.1
      exact ⟨(j, fun _ => i.2), funext fun z =>
        congrArg (fun g : (copies S n).Out → ℝ => g z.1 * S.menu.law i.2 z.2) hj⟩
    · refine (Fintype.sum_prod_type _).trans ?_
      simp only [← Finset.mul_sum, hp.2, mul_one, hr.2]
    · refine step (fun i y => Real.rpow_nonneg (div_nonneg ((hL i).1 y) (hq.1 y)) _) n1 g1 h1
        fun i z => (congrArg (fun t => ((L.prod S.menu).law i z / t) ^ (-θ)) (e z)).trans ?_
      rw [← Real.mul_rpow (div_nonneg ((hL i.1).1 z.1) (hq.1 z.1))
        (div_nonneg ((hS.menu i.2).1 z.2) (hq'.1 z.2)), div_mul_div_comm]
      rfl
    · refine step (fun i y => Real.rpow_nonneg (div_nonneg ((hL i).1 y)
        ((ok_copies hS n).vol y).le) _) n2 g2 h2 fun i z => ?_
      rw [← Real.mul_rpow (div_nonneg ((hL i.1).1 z.1) ((ok_copies hS n).vol z.1).le)
        (div_nonneg ((hS.menu i.2).1 z.2) (hS.vol z.2).le), div_mul_div_comm]
      rfl
    · refine step (fun _ y => Real.rpow_nonneg two_pos.le _) n3 g3 h3 fun i z => ?_
      rw [← Real.rpow_add two_pos, ← mul_add]
      rfl

end GoalFree

end SafeAgents
