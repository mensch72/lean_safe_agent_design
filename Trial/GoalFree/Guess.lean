import Trial.GoalFree.Capacity

/-!
# What an observer can guess, in bits (trial, for review)

Tools for `Floor.lean` and `Revelation.lean`: lower bounds of the mutual information between plan
and outcome from the chance to guess right.

* `le_info`: Every way to guess the plan from the outcome gives a lower bound of their mutual
  information (Barber and Agakov).
* `le_relEnt_of_guess`: Every guess of the outcome gives a lower bound of the relative entropy
  (Gibbs).
* `fano_le_info`: Of `N` equally likely things one is drawn, and a report about it is wrong with a
  mean chance of at most `x`: the report tells at least `log₂ N − f(x)` bits (Fano).

`fanoBits N x` is Fano's function `f(x) = −(1 − x) log₂ (1 − x) − x log₂ (x / (N − 1))`, the entropy
of a law on `N` things that hits one of them with the chance `1 − x` and misses it evenly
(`aim`, `sum_aim_logb`). It grows from 0 at `x = 0` to `log₂ N` at the even draw, `x = 1 − 1/N`
(`crossBits_le`, `fanoBits_even`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `aim`, `fanoBits`, `crossBits`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω G : Type} [Fintype Ω] [Fintype G]

/-! ### Lower bounds from a guess -/

/-- **every way to guess the plan from the outcome gives a lower bound of the mutual information**
(Barber and Agakov 2003).

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`, `h0`, `h1`: `M.Ok`; `GoalFree.IsLaw p`; `∀ (y : Ω) (i : M.Opt), 0 ≤ q y i`; `∀ (y :
  Ω), ∑ i, q y i ≤ 1`
* `hc`: `∀ (i : M.Opt) (y : Ω), p i ≠ 0 → M.law i y ≠ 0 → q y i ≠ 0`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `p`: the chance of each plan (implicit), with `hp`: a probability law
* `q`: the chance with which each plan is guessed after each outcome (implicit), with `h0`: not
  negative, `h1`: the sum is at most 1, `hc`: positive where plan and outcome occur together

The result is the inequality. -/
theorem le_info {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (hp : IsLaw p) {q : Ω → M.Opt → ℝ}
    (h0 : ∀ y i, 0 ≤ q y i) (h1 : ∀ y, ∑ i, q y i ≤ 1)
    (hc : ∀ i y, p i ≠ 0 → M.law i y ≠ 0 → q y i ≠ 0) :
    ∑ i, p i * ∑ y, M.law i y * Real.logb 2 (q y i / p i) ≤ info M p := by
  have hY := play_law hM hp
  have key : ∀ i y, p i * (M.law i y * Real.logb 2 (q y i / p i))
      + (p i * M.law i y - play M p y * q y i) / Real.log 2
        ≤ p i * (M.law i y * Real.logb 2 (M.law i y / play M p y)) := fun i y => by
    by_cases h : p i * M.law i y = 0
    · have h2 : ∀ x : ℝ, p i * (M.law i y * x) = 0 := fun x => by rw [← mul_assoc, h, zero_mul]
      rw [h2, h2, h, zero_sub, zero_add, neg_div]
      exact neg_nonpos.2 (div_nonneg (mul_nonneg (hY.1 y) (h0 y i)) log_two_pos.le)
    · have hpi : p i ≠ 0 := left_ne_zero_of_mul h
      have hw : M.law i y ≠ 0 := right_ne_zero_of_mul h
      have hq : q y i ≠ 0 := hc i y hpi hw
      have hP : play M p y ≠ 0 := fun h' => hw (play_covers hM hp.1 hpi y h')
      have ht := tangent (mul_nonneg (hp.1 i) ((hM i).1 y)) (mul_nonneg (hY.1 y) (h0 y i))
        (fun h' => absurd h' (mul_ne_zero hP hq)) one_pos
      have e : Real.logb 2 (p i * M.law i y / (play M p y * q y i))
          = Real.logb 2 (M.law i y / play M p y) - Real.logb 2 (q y i / p i) := by
        rw [← Real.logb_div (div_ne_zero hw hP) (div_ne_zero hq hpi)]
        congr 1
        field_simp
      rw [Real.logb_one, mul_zero, zero_add, mul_one, e, mul_sub, mul_assoc, mul_assoc] at ht
      linarith
  have c : 0 ≤ ∑ i, ∑ y, (p i * M.law i y - play M p y * q y i) / Real.log 2 := by
    simp only [← Finset.sum_div]
    refine div_nonneg ?_ log_two_pos.le
    simp only [Finset.sum_sub_distrib]
    have a1 : ∑ i, ∑ y, p i * M.law i y = 1 := by
      simp only [← Finset.mul_sum, (hM _).2, mul_one]
      exact hp.2
    have a2 : ∑ i, ∑ y, play M p y * q y i ≤ 1 := by
      rw [Finset.sum_comm]
      calc ∑ y, ∑ i, play M p y * q y i = ∑ y, play M p y * ∑ i, q y i :=
            Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ y, play M p y * 1 :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (hY.1 y)
        _ = 1 := by simp only [mul_one]; exact hY.2
    linarith
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => key i y
  simp only [Finset.sum_add_distrib] at hs
  simp only [info, relEnt, Finset.mul_sum] at hs ⊢
  linarith

/-- **every guess of the outcome gives a lower bound of the relative entropy** (Gibbs' inequality).

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hw`, `hv`, `h0`, `h1`: `GoalFree.IsLaw w`; `∀ (y : Ω), 0 < v y`; `∀ (y : Ω), 0 ≤ q y`; `∑ y, q y
  ≤ 1`
* `hc`: `∀ (y : Ω), w y ≠ 0 → q y ≠ 0`
* `w`: the law of the outcome (implicit), with `hw`: a probability law
* `v`: the volumes (implicit), with `hv`: positive
* `q`: the chance with which each outcome is guessed (implicit), with `h0`: not negative, `h1`: the
  sum is at most 1, `hc`: positive where the outcome occurs

The result is the inequality. -/
theorem le_relEnt_of_guess {w v q : Ω → ℝ} (hw : IsLaw w) (hv : ∀ y, 0 < v y) (h0 : ∀ y, 0 ≤ q y)
    (h1 : ∑ y, q y ≤ 1) (hc : ∀ y, w y ≠ 0 → q y ≠ 0) :
    ∑ y, w y * Real.logb 2 (q y / v y) ≤ relEnt w v := by
  have key : ∀ y, w y * Real.logb 2 (q y / v y) + (w y - q y) / Real.log 2
      ≤ w y * Real.logb 2 (w y / v y) := fun y => by
    by_cases h : w y = 0
    · rw [h, zero_mul, zero_mul, zero_add, zero_sub, neg_div]
      exact neg_nonpos.2 (div_nonneg (h0 y) log_two_pos.le)
    · have ht := tangent (hw.1 y) (hv y).le (fun h' => absurd h' (hv y).ne')
        (div_pos (lt_of_le_of_ne (h0 y) (hc y h).symm) (hv y))
      rwa [mul_div_cancel₀ _ (hv y).ne'] at ht
  have hs := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => key y
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, hw.2] at hs
  have := div_nonneg (sub_nonneg.2 h1) log_two_pos.le
  unfold relEnt
  linarith

/-- a change of the outcome that nobody steers does not make it tell more about the plan.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hM`, `hp`, `hκ`: `M.Ok`; `GoalFree.IsLaw p`; `Pool.IsChannel κ`
* `Ω'`: the new outcomes (implicit)
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `p`: the chance of each plan (implicit), with `hp`: a probability law
* `κ`: the chance of each new outcome after each old one (implicit), with `hκ`: probability laws

The result is the inequality. -/
theorem info_garble_le {Ω' : Type} [Fintype Ω'] {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ}
    (hp : IsLaw p) {κ : Ω → Ω' → ℝ} (hκ : IsChannel κ) : info (M.garble κ) p ≤ info M p := by
  have e : play (M.garble κ) p = fun z => ∑ y, play M p y * κ y z := by
    funext z
    show ∑ i, p i * ∑ y, M.law i y * κ y z = ∑ y, (∑ i, p i * M.law i y) * κ y z
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  unfold info
  rw [e]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : p i = 0
  · rw [hi, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (relEnt_garble (hM i).1 (play_law hM hp).1
      (play_covers hM hp.1 hi) hκ.1 hκ.2) (hp.1 i)

/-! ### Hit one thing, or miss it evenly -/

/-- **The law that hits one thing with the chance `1 − x` and misses it evenly.**

* `[Fintype G]`, `[DecidableEq G]`: `G` is finite; equality in `G` can be decided
* `G`: the things, finitely many
* `x`: the chance to miss
* `g`: the thing aimed at
* `y`: the thing that comes out

The result is a real, the chance of `y`. -/
noncomputable def aim (G : Type) [Fintype G] [DecidableEq G] (x : ℝ) (g y : G) : ℝ :=
  if y = g then 1 - x else x / (Fintype.card G - 1)

/-- **Fano's function**: the entropy of a law on `N` things that hits one of them with the chance `1
− x` and misses it evenly, `−(1 − x) log₂ (1 − x) − x log₂ (x / (N − 1))`.

* `N`: the number of things
* `x`: the chance to miss

The result is a real, in bits. -/
noncomputable def fanoBits (N x : ℝ) : ℝ :=
  -((1 - x) * Real.logb 2 (1 - x) + x * Real.logb 2 (x / (N - 1)))

/-- **Fano's function with a wrong idea of the chance to miss**: that chance is `e` and is taken to
be `x`. With `e = x` this is `fanoBits N x`.

* `N`: the number of things
* `e`: the chance to miss
* `x`: what it is taken to be

The result is a real, in bits. -/
noncomputable def crossBits (N e x : ℝ) : ℝ :=
  -((1 - e) * Real.logb 2 (1 - x) + e * Real.logb 2 (x / (N - 1)))

/-- the mean of a number that depends only on whether the thing aimed at comes out.

* `G`: the things (implicit)
* `[Fintype G]`, `[DecidableEq G]`: `G` is finite; equality in `G` can be decided
* `hw`: `∑ y, w y = 1`
* `w`: the law (implicit), with `hw`: its sum is 1
* `g`: the thing aimed at
* `a`, `b`: the number if it comes out, and if not

The result is the equation. -/
theorem sum_hit [DecidableEq G] {w : G → ℝ} (hw : ∑ y, w y = 1) (g : G) (a b : ℝ) :
    ∑ y, w y * (if y = g then a else b) = w g * a + (1 - w g) * b := by
  have h : ∀ y, w y * (if y = g then a else b) = w y * b + (if y = g then w y * (a - b) else 0) :=
    fun y => by split_ifs <;> ring
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_add_distrib, ← Finset.sum_mul, hw,
    Finset.sum_ite_eq' Finset.univ g, ite_eq_left (Finset.mem_univ g)]
  ring

/-- with at least two things the law that hits one of them is a probability law.

* `G`: the things (implicit)
* `[Fintype G]`, `[DecidableEq G]`: `G` is finite; equality in `G` can be decided
* `h0`, `h1`: `0 ≤ x`; `x ≤ 1`
* `hN`: there are at least two things
* `x`: the chance to miss (implicit), with `h0`, `h1`: between 0 and 1
* `g`: the thing aimed at

The result is the property. -/
theorem aim_law [DecidableEq G] (hN : 2 ≤ Fintype.card G) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (g : G) : IsLaw (aim G x g) := by
  have hN' : (0 : ℝ) < Fintype.card G - 1 := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hN
    linarith
  refine ⟨fun y => ?_, ?_⟩
  · unfold aim
    split_ifs
    · linarith
    · exact div_nonneg h0 hN'.le
  · unfold aim
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq' Finset.univ g,
      ite_eq_left (Finset.mem_univ g), Finset.card_singleton, Finset.filter_ne' Finset.univ g,
      Finset.card_erase_of_mem (Finset.mem_univ g), Finset.card_univ, one_smul, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one, mul_div_cancel₀ _ hN'.ne']
    ring

/-- the chance that `y` comes out if `g` is aimed at is the chance that `g` comes out if `y` is
aimed at.

* `G`: the things (implicit)
* `[Fintype G]`, `[DecidableEq G]`: `G` is finite; equality in `G` can be decided
* `x`: the chance to miss
* `g`, `y`: the two things

The result is the equation. -/
theorem aim_comm [DecidableEq G] (x : ℝ) (g y : G) : aim G x g y = aim G x y g := by
  unfold aim
  simp only [eq_comm]

/-- Fano's function grows with the chance to miss, up to an even draw among all things.

* `hN`, `h0`, `h`, `hx`: `2 ≤ N`; `0 ≤ e`; `e ≤ x`; `x ≤ 1 - 1 / N`
* `N`: the number of things (implicit), with `hN`: at least 2
* `e`: the chance to miss (implicit), with `h0`: not negative
* `x`: a bound for it (implicit), with `h`: it is one, `hx`: at most the chance to miss of an even
  draw

The result is the inequality. -/
theorem crossBits_le {N e x : ℝ} (hN : 2 ≤ N) (h0 : 0 ≤ e) (h : e ≤ x) (hx : x ≤ 1 - 1 / N) :
    crossBits N e x ≤ fanoBits N x := by
  have hN' : 0 < N - 1 := by linarith
  have hNp : 0 < N := by linarith
  rcases (h0.trans h).eq_or_lt with h2 | h2
  · have : e = 0 := le_antisymm (h.trans h2.ge) h0
    subst h2
    rw [this]
    rfl
  have h3 : x / (N - 1) ≤ 1 - x := by
    rw [div_le_iff₀ hN']
    have h4 : x * N ≤ N - 1 := by
      have := mul_le_mul_of_nonneg_right hx hNp.le
      rwa [sub_mul, one_mul, one_div_mul_cancel hNp.ne'] at this
    nlinarith
  have h4 := Real.logb_le_logb_of_le one_lt_two (div_pos h2 hN') h3
  unfold crossBits fanoBits
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h4)]

/-- at an even draw among all things Fano's function is `log₂ N`.

* `hN`: `2 ≤ N`
* `N`: the number of things (implicit), with `hN`: at least 2

The result is the equation. -/
theorem fanoBits_even {N : ℝ} (hN : 2 ≤ N) : fanoBits N (1 - 1 / N) = Real.logb 2 N := by
  have hN' : N - 1 ≠ 0 := by linarith
  have hNp : N ≠ 0 := by linarith
  have h1 : (1 - 1 / N) / (N - 1) = N⁻¹ := by field_simp
  have h2 : 1 - (1 - 1 / N) = N⁻¹ := by rw [sub_sub_cancel, one_div]
  unfold fanoBits
  rw [h1, h2, Real.logb_inv]
  ring

/-- the entropy of the law that hits one thing and misses it evenly is Fano's function.

* `G`: the things (implicit)
* `[Fintype G]`, `[DecidableEq G]`: `G` is finite; equality in `G` can be decided
* `h0`, `h1`: `0 ≤ x`; `x ≤ 1`
* `hN`: there are at least two things
* `x`: the chance to miss (implicit), with `h0`, `h1`: between 0 and 1
* `g`: the thing aimed at

The result is the equation, with a minus sign on the right side. -/
theorem sum_aim_logb [DecidableEq G] (hN : 2 ≤ Fintype.card G) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (g : G) : ∑ y, aim G x g y * Real.logb 2 (aim G x g y) = -fanoBits (Fintype.card G) x := by
  have e : ∀ y, aim G x g y * Real.logb 2 (aim G x g y) = aim G x g y * (if y = g then
      Real.logb 2 (1 - x) else Real.logb 2 (x / (Fintype.card G - 1))) := fun y => by
    by_cases h : y = g <;> simp [aim, h]
  have hg : aim G x g g = 1 - x := ite_eq_left rfl
  rw [Finset.sum_congr rfl fun y _ => e y, sum_hit (aim_law hN h0 h1 g).2 g, hg]
  unfold fanoBits
  ring

/-! ### Fano's inequality -/

/-- where one thing is certain, no other has a chance.

* `G`: the things (implicit)
* `[Fintype G]`: `G` is finite
* `hw`, `h`, `hy`: `GoalFree.IsLaw w`; `w g = 1`; `y ≠ g`
* `w`: the law (implicit), with `hw`: a probability law
* `g`, `y`: the two things (implicit), with `h`: `g` is certain, `hy`: `y` is another one

The result is that `y` has no chance. -/
theorem eq_zero_of_certain {w : G → ℝ} (hw : IsLaw w) {g y : G} (h : w g = 1) (hy : y ≠ g) :
    w y = 0 := by
  classical
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {g, y})
    fun z _ _ => hw.1 z
  rw [Finset.sum_pair (Ne.symm hy), h, hw.2] at h1
  exact le_antisymm (by linarith) (hw.1 y)

/-- if all things are equally likely, their chances are a probability law.

* `[Fintype G]`, `[Nonempty G]`: `G` is finite; `G` is not empty
* `G`: the things, finitely many and at least one

The result is the property. -/
theorem evenLaw (G : Type) [Fintype G] [Nonempty G] : IsLaw fun _ : G => 1 / (Fintype.card G : ℝ) :=
  ⟨fun _ => by positivity, by simp⟩

/-- **Fano's inequality.** One of `N` equally likely things is drawn, and another one is reported.
If the report is wrong with a mean chance of at most `x`, it tells at least `log₂ N − f(x)` bits
about the thing drawn, with Fano's function `f`.

* `G`: the things (implicit)
* `[Fintype G]`, `[Nonempty G]`: `G` is finite; `G` is not empty
* `hW`, `h`, `hx`: `∀ (g : G), GoalFree.IsLaw (W g)`; `1 - (∑ g, W g g) / ↑(Fintype.card G) ≤ x`; `x
  ≤ 1 - 1 / ↑(Fintype.card G)`
* `W`: the law of the report for each thing (implicit), with `hW`: probability laws
* `hN`: there are at least two things
* `x`: the bound (implicit), with `h`: the mean chance of a wrong report is at most `x`, `hx`: it is
  at most the chance to miss of an even draw

The result is the inequality. -/
theorem fano_le_info [Nonempty G] {W : G → G → ℝ} (hW : ∀ g, IsLaw (W g))
    (hN : 2 ≤ Fintype.card G) {x : ℝ} (h : 1 - (∑ g, W g g) / Fintype.card G ≤ x)
    (hx : x ≤ 1 - 1 / Fintype.card G) :
    Real.logb 2 (Fintype.card G) - fanoBits (Fintype.card G) x
      ≤ info (Menu.mk G W) fun _ => 1 / (Fintype.card G : ℝ) := by
  classical
  have hN' : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hN
  have hNp : (0 : ℝ) < Fintype.card G := by linarith
  have h1 : ∀ g, W g g ≤ 1 := fun g => by
    rw [← (hW g).2]
    exact Finset.single_le_sum (fun y _ => (hW g).1 y) (Finset.mem_univ g)
  have h2 : ∑ g, W g g ≤ Fintype.card G := by
    refine (Finset.sum_le_sum fun g _ => h1 g).trans (le_of_eq ?_)
    simp
  have h0 : 0 ≤ 1 - (∑ g, W g g) / Fintype.card G := sub_nonneg.2 ((div_le_one hNp).2 h2)
  have hx1 : x < 1 := lt_of_le_of_lt hx (sub_lt_self _ (by positivity))
  have hA := fun g : G => aim_law hN (h0.trans h) hx1.le g
  have hz : ∀ g y, W g y ≠ 0 → aim G x g y ≠ 0 := fun g y hw => by
    unfold aim
    by_cases hy : y = g
    · rw [ite_eq_left hy]
      exact (sub_pos.2 hx1).ne'
    rw [ite_eq_right hy]
    refine div_ne_zero (fun h3 => hw (eq_zero_of_certain (hW g) ?_ hy)) (by linarith)
    rw [h3] at h
    have h4 : ∑ g, W g g = ∑ _ : G, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact (div_eq_one_iff_eq hNp.ne').1 (by linarith)
    exact (Finset.sum_eq_sum_iff_of_le fun g _ => h1 g).1 h4 g (Finset.mem_univ g)
  have h5 := le_info (M := Menu.mk G W) hW (evenLaw G) (q := fun y g => aim G x g y)
    (fun y g => (hA g).1 y) (fun y => by
      show ∑ g, aim G x g y ≤ 1
      simp only [aim_comm x _ y]
      exact (hA y).2.le) fun g y _ hw => hz g y hw
  have h6 : ∀ g, ∑ y, W g y * Real.logb 2 (aim G x g y / (1 / (Fintype.card G : ℝ)))
      = Real.logb 2 (Fintype.card G) + (W g g * Real.logb 2 (1 - x)
        + (1 - W g g) * Real.logb 2 (x / (Fintype.card G - 1))) := fun g => by
    have e : ∀ y, W g y * Real.logb 2 (aim G x g y / (1 / (Fintype.card G : ℝ)))
        = W g y * Real.logb 2 (Fintype.card G) + W g y * (if y = g then Real.logb 2 (1 - x)
          else Real.logb 2 (x / (Fintype.card G - 1))) := fun y => by
      by_cases hw : W g y = 0
      · rw [hw, zero_mul, zero_mul, zero_mul, add_zero]
      · rw [div_div_eq_mul_div, div_one, Real.logb_mul (hz g y hw) hNp.ne', ← mul_add, add_comm]
        by_cases hy : y = g <;> simp [aim, hy]
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, ← Finset.sum_mul, (hW g).2,
      one_mul, sum_hit (hW g).2 g]
  have h7 : ∑ g : G, 1 / (Fintype.card G : ℝ)
        * ∑ y, W g y * Real.logb 2 (aim G x g y / (1 / (Fintype.card G : ℝ)))
      = Real.logb 2 (Fintype.card G)
        - crossBits (Fintype.card G) (1 - (∑ g, W g g) / Fintype.card G) x := by
    simp only [h6]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    unfold crossBits
    field_simp
    ring
  exact (sub_le_sub_left (crossBits_le hN' h0 h hx) _).trans (h7.symm.le.trans h5)

end GoalFree

end SafeAgents
