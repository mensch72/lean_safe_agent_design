import Trial.Rules.Ledger
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Help with a record and with probabilities

The way to help in `Ledger.lean` takes one action for sure. Here the robot keeps the same record,
but it draws its action, with probabilities that are near those of the lot:

`softLedger lam θ γ`: the probability of an action `a` is proportional to `lot(a) ·
after(a)^(−γ)`, where `after(a)` is the lack after this action, with the strength `lam` as in
`Ledger.lean`.

For `γ = 0` this is the lot itself (`softLedger_zero`). The greater `γ`, the smaller the mean of the
lack after the choice (`softLedger_mono`).

* `softLedger_near_lot`: every probability stays within the factor `exp(lam G γ)` of the one in the
  lot.
* `soft_lack`: after `n` choices the mean of the lack is at most `N c^n`, for `N` persons, if the
  lot lets it grow by at most the factor `c` in each choice.
* `soft_share`: so the probability that somebody gets less than `θ due − x` is at most `N
  exp(−2(1−θ)x/G)`, for `lam = 2(1−θ)/G`.
* `soft_loss`: the probability that after `n` choices somebody lacks `y` or more is at most `N
  exp(−2y²/(n G²))`, for `θ = 1` and `lam = 4y/(n G²)`.
* `lot_exact`: if a new lot is drawn in every choice, each person gets on average exactly what is
  due.

These bounds hold for every `γ ≥ 0`, so for the lot, too. In the plays here the offer may depend on
all actions so far: `env h` is the offer after the actions `h`.
-/

namespace SafeAgents.Ledger

open Finset

variable {A P : Type} [Fintype A]

/-- a way to help with probabilities. It reads what is due to each person so far, what each has got,
and the present offer.

* `A`: the robot's actions
* `P`: the persons

The result is the type of functions that give the probability of each action. -/
abbrev Way (A P : Type) := (P → ℝ) → (P → ℝ) → Offer A P → A → ℝ

/-- the way gives probabilities that add up to 1, if the lot does.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `r`: the way to help

The result is a statement on the way. -/
def Way.IsLaw (r : Way A P) : Prop := ∀ D T o, SafeAgents.IsLaw o.lot → SafeAgents.IsLaw (r D T o)

/-- **the mean of a number `f` at the end of a play** of a given number of further choices. The
number reads what is due to each person and what each has got. The arguments after the colon are:
the number of choices that are left, the actions so far, what is due so far, and what each person
has got so far.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `env`: the offer after each list of actions, the newest action first
* `r`: the way to help
* `f`: a number that reads what is due and what each person has got

The result is a number. -/
def onAverage (env : List A → Offer A P) (r : Way A P) (f : (P → ℝ) → (P → ℝ) → ℝ) :
    ℕ → List A → (P → ℝ) → (P → ℝ) → ℝ
  | 0, _, D, T => f D T
  | n + 1, h, D, T => ∑ a, r D T (env h) a *
      onAverage env r f n (a :: h) (fun j => D j + (env h).mean j) (fun j => T j + (env h).gain a j)

/-- a greater number has a greater mean.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `env`: the offer after each list of actions, the newest action first (implicit)
* `r`: the way to help (implicit)
* `he`: `∀ (h : List A), IsLaw (env h).lot`
* `hr`: `r.IsLaw`
* `f`: a number that reads what is due and what each person has got (implicit)
* `g`: a number that is at least as great (implicit)
* `hfg`: `∀ (D T : P → ℝ), f D T ≤ g D T`
* `n`: the number of choices
* `h`: `List A`
* `D`: what is due to each person so far
* `T`: what each person has got so far

The result is the inequality for each number of choices, all actions so far and each record. -/
theorem onAverage_mono {env : List A → Offer A P} {r : Way A P} (he : ∀ h, IsLaw (env h).lot)
    (hr : r.IsLaw) {f g : (P → ℝ) → (P → ℝ) → ℝ} (hfg : ∀ D T, f D T ≤ g D T) :
    ∀ n h D T, onAverage env r f n h D T ≤ onAverage env r g n h D T
  | 0, _, D, T => hfg D T
  | n + 1, h, D, T => sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (onAverage_mono he hr hfg n _ _ _) ((hr D T _ (he h)).1 a)

/-- a constant factor can be taken out of the mean.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `env`: the offer after each list of actions, the newest action first
* `r`: the way to help
* `c`: the factor
* `f`: a number that reads what is due and what each person has got
* `n`: the number of choices
* `h`: `List A`
* `D`: what is due to each person so far
* `T`: what each person has got so far

The result is the equation for each number of choices, all actions so far and each record. -/
theorem onAverage_mul (env : List A → Offer A P) (r : Way A P) (c : ℝ)
    (f : (P → ℝ) → (P → ℝ) → ℝ) :
    ∀ n h D T, onAverage env r (fun D T => c * f D T) n h D T = c * onAverage env r f n h D T
  | 0, _, _, _ => rfl
  | n + 1, h, D, T => by
    simp only [onAverage, onAverage_mul env r c f n, mul_sum]
    exact sum_congr rfl fun a _ => by ring

/-- if a number grows on average by at most the factor `c` in every choice, its mean after `n`
choices is at most `c^n` times its present value.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `env`: the offer after each list of actions, the newest action first (implicit)
* `r`: the way to help (implicit)
* `he`: `∀ (h : List A), IsLaw (env h).lot`
* `hr`: `r.IsLaw`
* `f`: a number that reads what is due and what each person has got (implicit)
* `c`, `h0`: the factor, not negative (the number is implicit)
* `hf`: in every choice the mean of `f` after it is at most `c` times `f` before it
* `n`: the number of choices
* `h`: `List A`
* `D`: what is due to each person so far
* `T`: what each person has got so far

The result is the inequality for each number of choices, all actions so far and each record. -/
theorem onAverage_le {env : List A → Offer A P} {r : Way A P} (he : ∀ h, IsLaw (env h).lot)
    (hr : r.IsLaw) {f : (P → ℝ) → (P → ℝ) → ℝ} {c : ℝ} (h0 : 0 ≤ c)
    (hf : ∀ h D T, ∑ a, r D T (env h) a *
      f (fun j => D j + (env h).mean j) (fun j => T j + (env h).gain a j) ≤ f D T * c) :
    ∀ n h D T, onAverage env r f n h D T ≤ f D T * c ^ n
  | 0, _, _, _ => by simp [onAverage]
  | n + 1, h, D, T => by
    have h1 : onAverage env r f (n + 1) h D T ≤ ∑ a, r D T (env h) a *
        (f (fun j => D j + (env h).mean j) (fun j => T j + (env h).gain a j) * c ^ n) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (onAverage_le he hr h0 hf n _ _ _) ((hr D T _ (he h)).1 a)
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right (hf h D T) (pow_nonneg h0 n)
    calc _ = (∑ a, r D T (env h) a *
          f (fun j => D j + (env h).mean j) (fun j => T j + (env h).gain a j)) * c ^ n := by
            rw [sum_mul]
            exact sum_congr rfl fun a _ => (mul_assoc ..).symm
      _ ≤ f D T * c * c ^ n := h2
      _ = f D T * c ^ (n + 1) := by rw [pow_succ']; ring

/-- if the chances are changed in favour of the actions with small `L`, the mean of `L` does not
rise.

* `A`: the robot's actions (implicit)
* `[Fintype A]`: finitely many actions
* `p`: the lot (implicit)
* `L`: a positive number for each action (implicit)
* `hp`: `IsLaw p`
* `hL`: `∀ (a : A), 0 < L a`
* `γ`: how strongly the record changes the chances of the lot (implicit)
* `hγ`: `0 ≤ γ`

The result is the inequality, multiplied by the sum of the new weights. -/
theorem tilt_le {p L : A → ℝ} (hp : IsLaw p) (hL : ∀ a, 0 < L a) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∑ a, p a * L a ^ (-γ) * L a) ≤ (∑ a, p a * L a ^ (-γ)) * ∑ a, p a * L a := by
  have key : 0 ≤ ∑ a, ∑ b, p a * p b * ((L a - L b) * (L b ^ (-γ) - L a ^ (-γ))) := by
    refine sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hp.1 a) (hp.1 b)) ?_
    rcases le_total (L a) (L b) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
        (sub_nonpos.2 (Real.rpow_le_rpow_of_nonpos (hL a) h (neg_nonpos.2 hγ)))
    · exact mul_nonneg (sub_nonneg.2 h)
        (sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos (hL b) h (neg_nonpos.2 hγ)))
  have e : ∑ a, ∑ b, p a * p b * ((L a - L b) * (L b ^ (-γ) - L a ^ (-γ))) =
      2 * ((∑ a, p a * L a ^ (-γ)) * ∑ a, p a * L a) -
        2 * ((∑ a, p a) * ∑ a, p a * L a ^ (-γ) * L a) := by
    have e1 : (∑ a, p a * L a) * ∑ b, p b * L b ^ (-γ) =
        ∑ a, ∑ b, p a * L a * (p b * L b ^ (-γ)) := sum_mul_sum ..
    have e2 : (∑ a, p a * L a ^ (-γ)) * ∑ b, p b * L b =
        ∑ a, ∑ b, p a * L a ^ (-γ) * (p b * L b) := sum_mul_sum ..
    have e3 : (∑ a, p a * L a ^ (-γ) * L a) * ∑ b, p b =
        ∑ a, ∑ b, p a * L a ^ (-γ) * L a * p b := sum_mul_sum ..
    have e4 : (∑ a, p a) * ∑ b, p b * L b ^ (-γ) * L b =
        ∑ a, ∑ b, p a * (p b * L b ^ (-γ) * L b) := sum_mul_sum ..
    have e5 : ∀ a b, p a * p b * ((L a - L b) * (L b ^ (-γ) - L a ^ (-γ))) =
        p a * L a * (p b * L b ^ (-γ)) + p a * L a ^ (-γ) * (p b * L b) -
          p a * L a ^ (-γ) * L a * p b - p a * (p b * L b ^ (-γ) * L b) := fun a b => by ring
    simp only [e5, sum_sub_distrib, sum_add_distrib, ← e1, ← e2, ← e3, ← e4]
    ring
  rw [e, hp.2] at key
  linarith

/-- **if a new lot is drawn in every choice, each person gets on average exactly what is due.**

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `env`: the offer after each list of actions, the newest action first (implicit)
* `he`: `∀ (h : List A), IsLaw (env h).lot`
* `j`: the person
* `n`: the number of choices
* `h`: `List A`
* `D`: what is due to each person so far
* `T`: what each person has got so far

The result is the equation for each number of choices, all actions so far and each record. -/
theorem lot_exact {env : List A → Offer A P} (he : ∀ h, IsLaw (env h).lot) (j : P) :
    ∀ n h D T, onAverage env (fun _ _ o => o.lot) (fun D T => T j - D j) n h D T = T j - D j
  | 0, _, _, _ => rfl
  | n + 1, h, D, T => by
    simp only [onAverage, lot_exact he j n]
    have e : ∀ a, (env h).lot a * (T j + (env h).gain a j - (D j + (env h).mean j)) =
        (env h).lot a * (T j - D j - (env h).mean j) + (env h).lot a * (env h).gain a j :=
      fun a => by ring
    simp only [e, sum_add_distrib, ← sum_mul, (he h).2, one_mul]
    show T j - D j - (env h).mean j + (env h).mean j = _
    ring

variable [Fintype P]

/-- the lack after an action.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `lam`: how strongly a lack counts
* `θ`: the part of what is due that is to be reached
* `D`: what is due to each person so far
* `T`: what each person has got so far
* `o`: the offer
* `a`: the action

The result is a positive number. -/
noncomputable def after (lam θ : ℝ) (D T : P → ℝ) (o : Offer A P) (a : A) : ℝ :=
  lack lam θ (fun j => D j + o.mean j) (fun j => T j + o.gain a j)

/-- **the way to help with a record and with probabilities.** The chances of the lot are changed in
favour of the actions after which less is lacking.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `lam`: how strongly a lack counts
* `θ`: the part of what is due that is to be reached
* `γ`: how strongly the record changes the chances of the lot

The result is a way to help. -/
noncomputable def softLedger (lam θ γ : ℝ) : Way A P := fun D T o a =>
  o.lot a * after lam θ D T o a ^ (-γ) / ∑ b, o.lot b * after lam θ D T o b ^ (-γ)

/-- the lack is positive.

* `P`: the persons (implicit)
* `[Fintype P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `lam`: how strongly a lack counts
* `θ`: the part of what is due that is to be reached
* `D`: what is due to each person so far
* `T`: what each person has got so far

The result is the inequality. -/
theorem lack_pos [Nonempty P] (lam θ : ℝ) (D T : P → ℝ) : 0 < lack lam θ D T :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

/-- the sum by which the weights are divided is positive.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `lam`: how strongly a lack counts
* `θ`: the part of what is due that is to be reached
* `γ`: how strongly the record changes the chances of the lot
* `D`: what is due to each person so far
* `T`: what each person has got so far
* `o`: the offer (implicit)
* `ho`: `IsLaw o.lot`

The result is the inequality. -/
theorem weight_pos [Nonempty P] (lam θ γ : ℝ) (D T : P → ℝ) {o : Offer A P} (ho : IsLaw o.lot) :
    0 < ∑ b, o.lot b * after lam θ D T o b ^ (-γ) := by
  have h : ∃ a, 0 < o.lot a := by
    by_contra hcon
    push Not at hcon
    have := ho.2 ▸ sum_nonpos fun a (_ : a ∈ univ) => hcon a
    linarith
  obtain ⟨a, ha⟩ := h
  exact sum_pos' (fun b _ => mul_nonneg (ho.1 b) (Real.rpow_nonneg (lack_pos ..).le _))
    ⟨a, mem_univ a, mul_pos ha (Real.rpow_pos_of_pos (lack_pos ..) _)⟩

/-- the probabilities add up to 1.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `lam`: how strongly a lack counts
* `θ`: the part of what is due that is to be reached
* `γ`: how strongly the record changes the chances of the lot

The result is this statement. -/
theorem softLedger_isLaw [Nonempty P] (lam θ γ : ℝ) :
    (softLedger (A := A) (P := P) lam θ γ).IsLaw :=
  fun D T o ho => ⟨fun a => div_nonneg (mul_nonneg (ho.1 a) (Real.rpow_nonneg (lack_pos ..).le _))
    (weight_pos lam θ γ D T ho).le, by
      simp only [softLedger, ← Finset.sum_div]
      exact div_self (weight_pos lam θ γ D T ho).ne'⟩

/-- with `γ = 0` the robot just draws the lot.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `lam`: how strongly a lack counts
* `θ`: the part of what is due that is to be reached
* `D`: what is due to each person so far
* `T`: what each person has got so far
* `o`: the offer (implicit)
* `ho`: `IsLaw o.lot`

The result is the equation of the two laws. -/
theorem softLedger_zero (lam θ : ℝ) (D T : P → ℝ) {o : Offer A P} (ho : IsLaw o.lot) :
    softLedger lam θ 0 D T o = o.lot := by
  funext a
  simp [softLedger, ho.2]

/-- if the lot is drawn, the lack grows on average by at most the factor `c`, if this holds for each
person.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `lam`: how strongly a lack counts (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `c`: the factor (implicit)
* `D`: what is due to each person so far
* `T`: what each person has got so far
* `o`: the offer (implicit)
* `hc`: with the lot the exponential of what a person lacks grows on average by at most `c`

The result is the inequality. -/
theorem lot_lack {lam θ c : ℝ} (D T : P → ℝ) {o : Offer A P}
    (hc : ∀ j, ∑ a, o.lot a * Real.exp (lam * (θ * o.mean j - o.gain a j)) ≤ c) :
    ∑ a, o.lot a * after lam θ D T o a ≤ lack lam θ D T * c := by
  calc ∑ a, o.lot a * after lam θ D T o a
      = ∑ j, Real.exp (lam * (θ * D j - T j)) *
          ∑ a, o.lot a * Real.exp (lam * (θ * o.mean j - o.gain a j)) := by
        simp only [after, lack, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
    _ ≤ ∑ j, Real.exp (lam * (θ * D j - T j)) * c :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (Real.exp_pos _).le
    _ = lack lam θ D T * c := by rw [← sum_mul, lack]

/-- **the greater `γ`, the smaller the mean of the lack after the choice.**

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `lam`: how strongly a lack counts (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `γ`: how strongly the record changes the chances of the lot (implicit)
* `γ'`: a greater number of this kind (implicit)
* `hγ`: `γ ≤ γ'`
* `D`: what is due to each person so far
* `T`: what each person has got so far
* `o`: the offer (implicit)
* `ho`: `IsLaw o.lot`

The result is the inequality. -/
theorem softLedger_mono [Nonempty P] {lam θ γ γ' : ℝ} (hγ : γ ≤ γ') (D T : P → ℝ) {o : Offer A P}
    (ho : IsLaw o.lot) :
    ∑ a, softLedger lam θ γ' D T o a * after lam θ D T o a ≤
      ∑ a, softLedger lam θ γ D T o a * after lam θ D T o a := by
  have pos : ∀ a, 0 < after lam θ D T o a := fun a => lack_pos ..
  have h := tilt_le (softLedger_isLaw lam θ γ D T o ho) pos (sub_nonneg.2 hγ)
  have hZ := weight_pos lam θ γ D T ho
  have hZ' := weight_pos lam θ γ' D T ho
  have e : ∀ a, softLedger lam θ γ D T o a * after lam θ D T o a ^ (-(γ' - γ)) =
      o.lot a * after lam θ D T o a ^ (-γ') / ∑ b, o.lot b * after lam θ D T o b ^ (-γ) :=
        fun a => by
    rw [softLedger, div_mul_eq_mul_div, mul_assoc, ← Real.rpow_add (pos a)]
    ring_nf
  simp only [e, div_mul_eq_mul_div, ← Finset.sum_div] at h
  rw [div_le_div_iff_of_pos_right hZ] at h
  have e' : ∑ a, softLedger lam θ γ' D T o a * after lam θ D T o a =
      (∑ a, o.lot a * after lam θ D T o a ^ (-γ') * after lam θ D T o a) /
        ∑ b, o.lot b * after lam θ D T o b ^ (-γ') := by
    simp only [softLedger, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [e', div_le_iff₀ hZ', mul_comm (∑ a, softLedger lam θ γ D T o a * after lam θ D T o a)]
  exact h

/-- for `γ ≥ 0` the mean of the lack after the choice is at most the one of the lot.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `lam`: how strongly a lack counts (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `γ`: how strongly the record changes the chances of the lot (implicit)
* `hγ`: `0 ≤ γ`
* `D`: what is due to each person so far
* `T`: what each person has got so far
* `o`: the offer (implicit)
* `ho`: `IsLaw o.lot`

The result is the inequality. -/
theorem softLedger_lack [Nonempty P] {lam θ γ : ℝ} (hγ : 0 ≤ γ) (D T : P → ℝ) {o : Offer A P}
    (ho : IsLaw o.lot) :
    ∑ a, softLedger lam θ γ D T o a * after lam θ D T o a ≤ ∑ a, o.lot a * after lam θ D T o a := by
  have h := softLedger_mono (lam := lam) (θ := θ) hγ D T ho
  rwa [softLedger_zero lam θ D T ho] at h

/-- **the mean of the lack after `n` choices is at most the number of persons times `c^n`**, if the
lot lets the lack grow by at most the factor `c`.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `env`: the offer after each list of actions, the newest action first (implicit)
* `lam`: how strongly a lack counts (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `γ`: how strongly the record changes the chances of the lot (implicit)
* `c`, `h0`: the factor, not negative (the number is implicit)
* `hγ`: `0 ≤ γ`
* `he`: each offer has a law as its lot, and with it the exponential of what a person lacks grows on
  average by at most `c`
* `n`: the number of choices

The result is the inequality. -/
theorem soft_lack [Nonempty P] {env : List A → Offer A P} {lam θ γ c : ℝ} (h0 : 0 ≤ c)
    (hγ : 0 ≤ γ) (he : ∀ h, IsLaw (env h).lot ∧
      ∀ j, ∑ a, (env h).lot a * Real.exp (lam * (θ * (env h).mean j - (env h).gain a j)) ≤ c)
    (n : ℕ) :
    onAverage env (softLedger lam θ γ) (lack lam θ) n [] 0 0 ≤ Fintype.card P * c ^ n := by
  refine (onAverage_le (fun h => (he h).1) (softLedger_isLaw lam θ γ) h0 (fun h D T =>
    (softLedger_lack hγ D T (he h).1).trans (lot_lack D T (he h).2)) n [] 0 0).trans ?_
  simp [lack]

open Classical in
/-- 1 if somebody has got at least `x` less than the part `θ` of what is due, and 0 if not. Its mean
is the probability of this event.

* `P`: the persons (implicit)
* `[Fintype P]`: finitely many persons
* `θ`: the part of what is due that is to be reached
* `x`: the shortfall
* `D`: what is due to each person so far
* `T`: what each person has got so far

The result is 0 or 1. -/
noncomputable def shortBy (θ x : ℝ) (D T : P → ℝ) : ℝ := if ∃ j, T j ≤ θ * D j - x then 1 else 0

/-- the probability that somebody lacks much, for any strength `lam`.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `env`: the offer after each list of actions, the newest action first (implicit)
* `lam`, `hl`: how strongly a lack counts, not negative (the number is implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `γ`: how strongly the record changes the chances of the lot (implicit)
* `c`, `h0`: a factor, not negative (the number is implicit)
* `hγ`: `0 ≤ γ`
* `he`: each offer has a law as its lot, and with it the exponential of what a person lacks grows on
  average by at most `c`
* `n`: the number of choices
* `x`: the shortfall

The result is the inequality. -/
theorem soft_short [Nonempty P] {env : List A → Offer A P} {lam θ γ c : ℝ} (hl : 0 ≤ lam)
    (h0 : 0 ≤ c) (hγ : 0 ≤ γ) (he : ∀ h, IsLaw (env h).lot ∧
      ∀ j, ∑ a, (env h).lot a * Real.exp (lam * (θ * (env h).mean j - (env h).gain a j)) ≤ c)
    (n : ℕ) (x : ℝ) :
    onAverage env (softLedger lam θ γ) (shortBy θ x) n [] 0 0 ≤
      Fintype.card P * c ^ n * Real.exp (-(lam * x)) := by
  have h2 : ∀ D T : P → ℝ, shortBy θ x D T ≤ Real.exp (-(lam * x)) * lack lam θ D T := by
    intro D T
    unfold shortBy
    split_ifs with h
    · obtain ⟨j, hj⟩ := h
      have a1 : Real.exp (lam * x) ≤ lack lam θ D T :=
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hl)).trans
          (single_le_sum (f := fun j => Real.exp (lam * (θ * D j - T j)))
            (fun j _ => (Real.exp_pos _).le) (mem_univ j))
      calc (1 : ℝ) = Real.exp (-(lam * x)) * Real.exp (lam * x) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le
    · exact mul_nonneg (Real.exp_pos _).le (lack_pos ..).le
  refine (onAverage_mono (fun h => (he h).1) (softLedger_isLaw lam θ γ) h2 n [] 0 0).trans ?_
  rw [onAverage_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (soft_lack h0 hγ he n) (Real.exp_pos _).le

/-- **the probability that somebody lacks much is small.** The bound does not depend on the length
of the play.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `env`: the offer after each list of actions, the newest action first (implicit)
* `G`: the greatest gain in one choice (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `γ`: how strongly the record changes the chances of the lot (implicit)
* `hG`: `0 < G`
* `h1`: `θ ≤ 1`
* `hγ`: `0 ≤ γ`
* `he`: `∀ (h : List A), (env h).Within G`
* `n`: the number of choices
* `x`: the shortfall

The result is the inequality. -/
theorem soft_share [Nonempty P] {env : List A → Offer A P} {G θ γ : ℝ} (hG : 0 < G)
    (h1 : θ ≤ 1) (hγ : 0 ≤ γ) (he : ∀ h, (env h).Within G) (n : ℕ) (x : ℝ) :
    onAverage env (softLedger (2 * (1 - θ) / G) θ γ) (shortBy θ x) n [] 0 0 ≤
      Fintype.card P * Real.exp (-(2 * (1 - θ) / G * x)) := by
  have h := soft_short (θ := θ) (div_nonneg (by linarith : 0 ≤ 2 * (1 - θ)) hG.le) zero_le_one hγ
    (fun h => ⟨(he h).law, fun j =>
      exp_mean_le (he h).law hG h1 (fun a => (he h).nonneg a j) fun a => (he h).le a j⟩) n x
  rwa [one_pow, mul_one] at h

/-- **the probability that after `n` choices somebody lacks `y` or more is at most `N exp(−2y²/(n
G²))`**, for `N` persons, with `θ = 1` and `lam = 4y/(n G²)`.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `env`: the offer after each list of actions, the newest action first (implicit)
* `G`: the greatest gain in one choice (implicit)
* `γ`: how strongly the record changes the chances of the lot (implicit)
* `hG`: `0 < G`
* `hγ`: `0 ≤ γ`
* `he`: `∀ (h : List A), (env h).Within G`
* `n`: the number of choices (implicit)
* `hn`: `0 < n`
* `y`: the shortfall (implicit)
* `hy`: `0 ≤ y`

The result is the inequality. -/
theorem soft_loss [Nonempty P] {env : List A → Offer A P} {G γ : ℝ} (hG : 0 < G) (hγ : 0 ≤ γ)
    (he : ∀ h, (env h).Within G) {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    onAverage env (softLedger (4 * y / (n * G ^ 2)) 1 γ) (shortBy 1 y) n [] 0 0 ≤
      Fintype.card P * Real.exp (-(2 * y ^ 2 / (n * G ^ 2))) := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set lam := 4 * y / (n * G ^ 2) with hlam
  have h := soft_short (θ := 1) (lam := lam) (by positivity)
    (Real.exp_pos (lam ^ 2 * G ^ 2 / 8)).le hγ (fun h => ⟨(he h).law, fun j => by
      simp only [one_mul]
      exact exp_mean_le_eighth (he h).law (fun a b => by
        linarith [(he h).le a j, (he h).nonneg b j]) lam⟩) n y
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  rw [hlam]
  field_simp
  ring

/-- whatever the robot does in one choice, the lack changes only by a limited factor.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `lam`, `hl`: how strongly a lack counts, not negative (the number is implicit)
* `G`: the greatest gain in one choice (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `D`: what is due to each person so far
* `T`: what each person has got so far
* `o`: the offer (implicit)
* `ho`: `o.Within G`
* `a`: the action
* `b`: another action

The result is the inequality. -/
theorem after_ratio {lam G θ : ℝ} (hl : 0 ≤ lam) (D T : P → ℝ) {o : Offer A P}
    (ho : o.Within G) (a b : A) :
    after lam θ D T o a ≤ Real.exp (lam * G) * after lam θ D T o b := by
  unfold after lack
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 := mul_le_mul_of_nonneg_left (by linarith [ho.nonneg a j, ho.le b j] :
    o.gain b j - o.gain a j ≤ G) hl
  dsimp only
  nlinarith [h2]

/-- **every probability stays within the factor `exp(lam G γ)` of the one in the lot.**

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty P]`: there is at least one person
* `lam`, `hl`: how strongly a lack counts, not negative (the number is implicit)
* `G`: the greatest gain in one choice (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `γ`: how strongly the record changes the chances of the lot (implicit)
* `hγ`: `0 ≤ γ`
* `D`: what is due to each person so far
* `T`: what each person has got so far
* `o`: the offer (implicit)
* `ho`: `o.Within G`
* `a`: the action

The result is the two inequalities. -/
theorem softLedger_near_lot [Nonempty P] {lam G θ γ : ℝ} (hl : 0 ≤ lam) (hγ : 0 ≤ γ)
    (D T : P → ℝ) {o : Offer A P} (ho : o.Within G) (a : A) :
    softLedger lam θ γ D T o a ≤ Real.exp (lam * G * γ) * o.lot a ∧
      Real.exp (-(lam * G * γ)) * o.lot a ≤ softLedger lam θ γ D T o a := by
  have pos : ∀ a, 0 < after lam θ D T o a := fun a => lack_pos ..
  have ratio : ∀ a b, after lam θ D T o a ^ (-γ) ≤
      Real.exp (lam * G * γ) * after lam θ D T o b ^ (-γ) := fun a b => by
    have h2 := Real.rpow_le_rpow (pos b).le (after_ratio hl D T ho b a) hγ
    rw [Real.mul_rpow (Real.exp_pos _).le (pos a).le, ← Real.exp_mul] at h2
    rw [Real.rpow_neg (pos a).le, Real.rpow_neg (pos b).le, ← div_eq_mul_inv, le_div_iff₀
      (Real.rpow_pos_of_pos (pos b) _), ← div_eq_inv_mul, div_le_iff₀
      (Real.rpow_pos_of_pos (pos a) _)]
    exact h2
  have hZ := weight_pos lam θ γ D T ho.law
  constructor
  · unfold softLedger
    rw [div_le_iff₀ hZ, mul_sum]
    calc o.lot a * after lam θ D T o a ^ (-γ)
        = ∑ b, o.lot b * (o.lot a * after lam θ D T o a ^ (-γ)) := by
          rw [← sum_mul, ho.law.2, one_mul]
      _ ≤ ∑ b, Real.exp (lam * G * γ) * o.lot a * (o.lot b * after lam θ D T o b ^ (-γ)) := by
          refine sum_le_sum fun b _ => ?_
          have := mul_le_mul_of_nonneg_left (ratio a b) (mul_nonneg (ho.law.1 b) (ho.law.1 a))
          calc _ = o.lot b * o.lot a * after lam θ D T o a ^ (-γ) := by ring
            _ ≤ _ := this
            _ = _ := by ring
  · unfold softLedger
    rw [le_div_iff₀ hZ, mul_sum]
    calc ∑ b, Real.exp (-(lam * G * γ)) * o.lot a * (o.lot b * after lam θ D T o b ^ (-γ))
        ≤ ∑ b, o.lot b * (o.lot a * after lam θ D T o a ^ (-γ)) := by
          refine sum_le_sum fun b _ => ?_
          have h2 := mul_le_mul_of_nonneg_left (ratio b a) (Real.exp_pos (-(lam * G * γ))).le
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
          have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (ho.law.1 b) (ho.law.1 a))
          calc _ = o.lot b * o.lot a * (Real.exp (-(lam * G * γ)) *
                after lam θ D T o b ^ (-γ)) := by ring
            _ ≤ _ := this
            _ = _ := by ring
      _ = o.lot a * after lam θ D T o a ^ (-γ) := by rw [← sum_mul, ho.law.2, one_mul]

end SafeAgents.Ledger
