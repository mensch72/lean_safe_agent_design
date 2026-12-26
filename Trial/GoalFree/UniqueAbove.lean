import Trial.GoalFree.Own
import Trial.GoalFree.UniqueForm

/-!
# Power without goals: no metric on the list counts more than the note (trial, for review)

Fourth part of the proof that the axioms of `Situations.lean` force the metric of the published
note. `above`: the count `2^(ζ X)` of a metric on the list is at most `∑_y v_y^(1−ζ) (e^(−r d_y)
m_y)^ζ`, where `m_y` is the best chance of the outcome `y`.

The idea is to simulate the situation by a seen lot. Take numbers `g_y` that are not smaller than
any chance of `y`, with the sum `K`. Draw an outcome `y` with the chance `g_y/K` and show it; the
plan `a` accepts it with the chance `W_a(y)/g_y`; after a rejection forget what was drawn. This has,
with the chance `1/K`, the law of the plan `a`, and else one further outcome. The lot of draws has a
count that the axioms give; so the count of the situation is at most `ζ + ∑_y v_y^(1−ζ) (e^(−r d_y)
g_y)^ζ` (`above_aux`). Now let `g_y` tend to `m_y` (`above_lim`), and remove the summand `ζ` by a
free choice among many further outcomes (`above`).

**Status**: proved with the standard axioms only; no `sorry`. New definitions: `accept`,
`forgetRejected`, devices of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {ζ r : ℝ}

/-! ### Accept or reject -/

/-- **one outcome is drawn, and the plan accepts or rejects it.**

* `S`: the situation that is simulated
* `g`: numbers not smaller than the chances of the outcomes
* `y`: the outcome that was drawn

The result is a situation with two outcomes, `true` for accepted. The plan `i` accepts with the
chance `W_i(y)/g_y`; the volume of `y` is divided by `g_y`, and a rejection has the volume 1 and
comes at once. -/
noncomputable def accept (S : Situation) (g : S.Out → ℝ) (y : S.Out) : Situation where
  Out := Bool
  menu := ⟨S.menu.Opt, fun i b => cond b (S.menu.law i y / g y) (1 - S.menu.law i y / g y)⟩
  vol := fun b => cond b (S.vol y / g y) 1
  delay := fun b => cond b (S.delay y) 0

/-- it is a situation with its laws.

* `hS`, `hg`, `hm`: `S.Ok`; `∀ (y : S.Out), 0 < g y`; `∀ (i : S.menu.Opt) (y : S.Out), S.menu.law i
  y ≤ g y`
* `S`: the situation (implicit), with `hS`: its laws
* `g`: the numbers (implicit), with `hg`: positive, `hm`: not smaller than the chances
* `y`: the outcome that was drawn

The result is the property. -/
theorem ok_accept {S : Situation} (hS : S.Ok) {g : S.Out → ℝ} (hg : ∀ y, 0 < g y)
    (hm : ∀ i y, S.menu.law i y ≤ g y) (y : S.Out) : (accept S g y).Ok where
  menu := fun (i : S.menu.Opt) => ⟨fun (b : Bool) => by
    cases b
    · exact sub_nonneg.2 ((div_le_one (hg y)).2 (hm i y))
    · exact div_nonneg ((hS.menu i).1 y) (hg y).le, by
    refine (Fintype.sum_bool _).trans ?_
    show S.menu.law i y / g y + (1 - S.menu.law i y / g y) = 1
    ring⟩
  vol := fun (b : Bool) => by
    cases b
    exacts [one_pos, div_pos (hS.vol y) (hg y)]
  delay := fun (b : Bool) => by
    cases b
    exacts [le_rfl, hS.delay y]

/-- the count of the choice whether to accept is at most that of a free choice between the two
outcomes.

* `h`, `hX`, `hS`, `hg`: `GoalFree.HasCount X ζ r`; `GoalFree.AxiomsShared X`; `S.Ok`; `∀ (y :
  S.Out), 0 < g y`
* `hm`: `∀ (i : S.menu.Opt) (y : S.Out), S.menu.law i y ≤ g y`
* `X`, `ζ`, `r`: the metric, the exponent, the rate (implicit), with `h`: `2^(ζ X)` is the count,
  `hX`: the shared axioms
* `S`: the situation (implicit), with `hS`: its laws
* `g`: the numbers (implicit), with `hg`: positive, `hm`: not smaller than the chances
* `y`: the outcome that was drawn

The result is the inequality. -/
theorem accept_le (h : HasCount X ζ r) (hX : AxiomsShared X) {S : Situation} (hS : S.Ok)
    {g : S.Out → ℝ} (hg : ∀ y, 0 < g y) (hm : ∀ i y, S.menu.law i y ≤ g y) (y : S.Out) :
    (2 : ℝ) ^ (ζ * X (accept S g y))
      ≤ (S.vol y / g y) ^ (1 - ζ) * Real.exp (-(r * S.delay y)) ^ ζ + 1 := by
  have ok := ok_accept hS hg hm y
  have a := hX.morePlans Bool (accept S g y).vol (accept S g y).delay (accept S g y).menu
    (pickOne Bool) ok.vol ok.delay ok.menu (pickOne_ok Bool).1 fun (i : S.menu.Opt) =>
      ⟨fun b : Bool => (accept S g y).menu.law i b, (ok.menu i).1, (ok.menu i).2, fun b => ?_⟩
  · have c := count_pick h hX Bool (accept S g y).vol (accept S g y).delay ok.vol ok.delay
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left a (zero_le_one.trans h.exponent))).trans (c.trans ?_).le
    refine (Fintype.sum_bool _).trans ?_
    show (S.vol y / g y) ^ (1 - ζ) * Real.exp (-(r * S.delay y)) ^ ζ
      + (1 : ℝ) ^ (1 - ζ) * Real.exp (-(r * 0)) ^ ζ = _
    simp
  · refine ((Finset.sum_eq_single b (fun c _ hc => ?_) fun hb => ?_).trans ?_).symm
    · rw [pickOne_law_ne hc.symm, mul_zero]
    · exact absurd (Finset.mem_univ _) hb
    · rw [pickOne_law_self, mul_one]

/-! ### Forgetting what was rejected -/

/-- **after a rejection the drawn outcome is forgotten.**

* `S`: the situation that is simulated
* `T`: a situation for the case of a rejection
* `u`: its outcome that stands for a rejection

The result maps the outcomes of "draw, then accept or reject" to those of a lot over `S` and `T`. -/
def forgetRejected (S T : Situation) (u : T.Out) :
    (Σ _ : S.Out, Bool) → Σ b : Bool, (cond b S T).Out := fun z => match z with
  | ⟨y, true⟩ => ⟨true, y⟩
  | ⟨_, false⟩ => ⟨false, u⟩

/-- a sum over what becomes the outcome `y`: only "`y` was drawn and accepted" is left.

* `S`, `T`: the situations (implicit)
* `u`: the outcome that stands for a rejection
* `G`: the terms
* `y`: the outcome

The result is the equation. -/
theorem sum_forget_true {S T : Situation} (u : T.Out) (G : (Σ _ : S.Out, Bool) → ℝ) (y : S.Out) :
    ∑ z, G z * mergeBy (forgetRejected S T u) z ⟨true, y⟩ = G ⟨y, true⟩ := by
  rw [Finset.sum_eq_single (⟨y, true⟩ : Σ _ : S.Out, Bool)]
  · have : forgetRejected S T u ⟨y, true⟩ = ⟨true, y⟩ := rfl
    simp [mergeBy, this]
  · rintro ⟨x, _ | _⟩ _ hne
    · have : forgetRejected S T u ⟨x, false⟩ ≠ ⟨true, y⟩ := fun h =>
        Bool.noConfusion (congrArg Sigma.fst h)
      simp [mergeBy, this]
    · have : forgetRejected S T u ⟨x, true⟩ ≠ ⟨true, y⟩ := fun h => by
        have e : x = y := eq_of_heq (Sigma.mk.inj_iff.1 h).2
        exact hne (by rw [e])
      simp [mergeBy, this]
  · simp

/-- a sum over what becomes a rejection: all outcomes, each drawn and rejected.

* `hu`: `v = u`
* `S`, `T`: the situations (implicit)
* `u`, `v`: the outcome that stands for a rejection, with `hu`: both names are the same
* `G`: the terms

The result is the equation. -/
theorem sum_forget_false {S T : Situation} (u v : T.Out) (hu : v = u)
    (G : (Σ _ : S.Out, Bool) → ℝ) :
    ∑ z, G z * mergeBy (forgetRejected S T u) z ⟨false, v⟩ = ∑ y, G ⟨y, false⟩ := by
  subst hu
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_bool]
  have a : forgetRejected S T v ⟨y, true⟩ ≠ ⟨false, v⟩ := fun h =>
    Bool.noConfusion (congrArg Sigma.fst h)
  have b : forgetRejected S T v ⟨y, false⟩ = ⟨false, v⟩ := rfl
  simp [mergeBy, a, b]

/-- **simulation by draws**: the lot over the situation and one further sure outcome has at most the
power of the draws with the choice whether to accept.

* `hX`, `hS`, `hg`, `hm`: `GoalFree.AxiomsShared X`; `S.Ok`; `∀ (y : S.Out), 0 < g y`; `∀ (i :
  S.menu.Opt) (y : S.Out), S.menu.law i y ≤ g y`
* `h1`: `1 < K`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `S`: the situation (implicit), with `hS`: its laws
* `g`: the numbers (implicit), with `hg`: positive, `hm`: not smaller than the chances
* `K`: their sum, as `b1` says (implicit), with `h1`: more than 1
* `a0`, `a1`: the chances `1/K` and `1 − 1/K` are positive and add up to 1
* `b0`, `b1`: the chances `g_y/K` are positive and add up to 1
* `ok1`: the further sure outcome is a situation with its laws

The result is the inequality. -/
theorem above_lot (hX : AxiomsShared X) {S : Situation} (hS : S.Ok) {g : S.Out → ℝ}
    (hg : ∀ y, 0 < g y) (hm : ∀ i y, S.menu.law i y ≤ g y) {K : ℝ} (h1 : 1 < K)
    (a0 : ∀ b : Bool, 0 < cond b (1 / K) (1 - 1 / K))
    (a1 : ∑ b : Bool, cond b (1 / K) (1 - 1 / K) = 1) (b0 : ∀ y, 0 < g y / K)
    (b1 : ∑ y, g y / K = 1) (ok1 : (sure (K / (K - 1)) 0).Ok) :
    X (lot (fun b : Bool => cond b (1 / K) (1 - 1 / K)) fun b => cond b S (sure (K / (K - 1)) 0))
      ≤ X (lot (fun y => g y / K) (accept S g)) := by
  have K0 : K ≠ 0 := by linarith
  have K1 : K - 1 ≠ 0 := by linarith
  refine le_of_merge hX (ok_lot b0 b1 (ok_accept hS hg hm)) (ok_lot a0 a1 (ok_cond hS ok1))
    (forgetRejected S (sure (K / (K - 1)) 0) ()) ?_ ?_ ?_
  · rintro ⟨_ | _, z⟩
    · refine Eq.trans ?_ (sum_forget_false (T := sure (K / (K - 1)) 0) () z rfl
        (fun w : (Σ _ : S.Out, Bool) => g w.1 / K * (accept S g w.1).vol w.2)).symm
      show (1 - 1 / K) * (K / (K - 1)) = ∑ y, g y / K * 1
      simp only [mul_one, b1]
      field_simp
    · refine Eq.trans ?_ (sum_forget_true (T := sure (K / (K - 1)) 0) ()
        (fun w : (Σ _ : S.Out, Bool) => g w.1 / K * (accept S g w.1).vol w.2) z).symm
      show 1 / K * S.vol z = g z / K * (S.vol z / g z)
      have := (hg z).ne'
      field_simp
  · rintro ⟨y, _ | _⟩
    · exact le_refl (0 : ℝ)
    · exact le_refl (S.delay y)
  · intro i
    refine ⟨fun _ => i true, ?_⟩
    rintro ⟨_ | _, z⟩
    · refine Eq.trans ?_ (sum_forget_false (T := sure (K / (K - 1)) 0) () z rfl
        (fun w : (Σ _ : S.Out, Bool) => g w.1 / K * (accept S g w.1).menu.law (i true) w.2)).symm
      show (1 - 1 / K) * 1 = ∑ y, g y / K * (1 - S.menu.law (i true) y / g y)
      have e : ∀ y, g y / K * (1 - S.menu.law (i true) y / g y)
          = g y / K - S.menu.law (i true) y / K := fun y => by
        have := (hg y).ne'
        field_simp
      have s : ∑ y, S.menu.law (i true) y = 1 := (hS.menu (i true)).2
      simp only [e, Finset.sum_sub_distrib, b1]
      rw [← Finset.sum_div, s, mul_one]
    · refine Eq.trans ?_ (sum_forget_true (T := sure (K / (K - 1)) 0) ()
        (fun w : (Σ _ : S.Out, Bool) => g w.1 / K * (accept S g w.1).menu.law (i true) w.2) z).symm
      show 1 / K * S.menu.law (i true) z = g z / K * (S.menu.law (i true) z / g z)
      have := (hg z).ne'
      field_simp

/-- Bernoulli's inequality in the form that is needed.

* `h1`, `hζ`: `1 < K`; `1 ≤ ζ`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `K`: a number (implicit), with `h1`: more than 1

The result is the inequality. -/
theorem bernoulli_form {K : ℝ} (h1 : 1 < K) (hζ : 1 ≤ ζ) :
    K - ζ ≤ (K - 1) * (K / (K - 1)) ^ (1 - ζ) := by
  have K0 : 0 < K := by linarith
  have p : 0 < 1 - 1 / K := sub_pos.2 ((div_lt_one K0).2 h1)
  have e : K / (K - 1) = (1 - 1 / K)⁻¹ := by
    have : K - 1 ≠ 0 := by linarith
    field_simp
  have b := one_add_mul_self_le_rpow_one_add (s := -(1 / K)) (by
    have : 1 / K < 1 := (div_lt_one K0).2 h1
    linarith) hζ
  rw [← sub_eq_add_neg] at b
  have f : (1 - 1 / K) ^ ζ = (1 - 1 / K) * (1 - 1 / K) ^ (ζ - 1) := by
    nth_rewrite 2 [← Real.rpow_one (1 - 1 / K)]
    rw [← Real.rpow_add p]
    congr 1
    ring
  rw [e, Real.inv_rpow p.le, ← Real.rpow_neg p.le, neg_sub]
  calc K - ζ = K * (1 + ζ * -(1 / K)) := by field_simp; ring
    _ ≤ K * (1 - 1 / K) ^ ζ := mul_le_mul_of_nonneg_left b K0.le
    _ = _ := by rw [f]; field_simp

/-- one term of the sum over the draws, rewritten.

* `hg`, `hv`, `hE`: `0 < g`; `0 < v`; `0 < E`
* `g`: the number of the outcome (implicit), with `hg`: positive
* `K`: the sum of these numbers (implicit)
* `v`: the volume (implicit), with `hv`: positive
* `E`: the factor of the delay (implicit), with `hE`: positive
* `ζ`: the exponent

The result is the equation. -/
theorem term_form {g K v E : ℝ} (hg : 0 < g) (hv : 0 < v) (hE : 0 < E) (ζ : ℝ) :
    g / K * ((v / g) ^ (1 - ζ) * E ^ ζ) = v ^ (1 - ζ) * (E * g) ^ ζ / K := by
  have e : g ^ ζ * g ^ (1 - ζ) = g := by
    rw [← Real.rpow_add hg]
    simp
  have p := Real.rpow_pos_of_pos hg (1 - ζ)
  rw [Real.div_rpow hv.le hg.le, Real.mul_rpow hE.le hg.le]
  field_simp
  rw [mul_comm (g ^ (1 - ζ)), e]

/-- the count of a situation is at most `ζ` plus the count of the note with larger chances.

* `h`, `hX`, `hS`, `hg`: `GoalFree.HasCount X ζ r`; `GoalFree.AxiomsShared X`; `S.Ok`; `∀ (y :
  S.Out), 0 < g y`
* `hm`, `h1`: `∀ (i : S.menu.Opt) (y : S.Out), S.menu.law i y ≤ g y`; `1 < ∑ y, g y`
* `X`, `ζ`, `r`: the metric, the exponent, the rate (implicit), with `h`: `2^(ζ X)` is the count,
  `hX`: the shared axioms
* `S`: the situation (implicit), with `hS`: its laws
* `g`: the larger chances (implicit), with `hg`: positive, `hm`: not smaller than the chances, `h1`:
  of a sum above 1

The result is the inequality. -/
theorem above_aux (h : HasCount X ζ r) (hX : AxiomsShared X) {S : Situation} (hS : S.Ok)
    {g : S.Out → ℝ} (hg : ∀ y, 0 < g y) (hm : ∀ i y, S.menu.law i y ≤ g y) (h1 : 1 < ∑ y, g y) :
    (2 : ℝ) ^ (ζ * X S)
      ≤ ζ + ∑ y, S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * g y) ^ ζ := by
  obtain ⟨K, hK⟩ : ∃ K, ∑ y, g y = K := ⟨_, rfl⟩
  rw [hK] at h1
  have K0 : 0 < K := by linarith
  have K1 : 0 < K - 1 := by linarith
  have ok1 : (sure (K / (K - 1)) 0).Ok := ok_sure (div_pos K0 K1) le_rfl
  have a0 : ∀ b : Bool, 0 < cond b (1 / K) (1 - 1 / K) := by
    rintro (_ | _)
    exacts [sub_pos.2 ((div_lt_one K0).2 h1), by show 0 < 1 / K; positivity]
  have a1 : ∑ b : Bool, cond b (1 / K) (1 - 1 / K) = 1 := by
    rw [Fintype.sum_bool]
    show 1 / K + (1 - 1 / K) = 1
    ring
  have b0 : ∀ y, 0 < g y / K := fun y => div_pos (hg y) K0
  have b1 : ∑ y, g y / K = 1 := by rw [← Finset.sum_div, hK, div_self K0.ne']
  have le := Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left
    (above_lot hX hS hg hm h1 a0 a1 b0 b1 ok1) (zero_le_one.trans h.exponent))
  rw [h.lot _ _ _ a0 a1 (ok_cond hS ok1), h.lot _ _ _ b0 b1 (ok_accept hS hg hm),
    Fintype.sum_bool] at le
  have s := h.sure (div_pos K0 K1) (le_refl 0)
  rw [mul_zero, neg_zero, Real.exp_zero, Real.one_rpow, mul_one] at s
  have le1 : 1 / K * (2 : ℝ) ^ (ζ * X S) + (1 - 1 / K) * (K / (K - 1)) ^ (1 - ζ)
      ≤ ∑ y, g y / K * 2 ^ (ζ * X (accept S g y)) := by
    rw [← s]
    exact le
  have t : ∑ y, g y / K * (2 : ℝ) ^ (ζ * X (accept S g y))
      ≤ (∑ y, S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * g y) ^ ζ) / K + 1 := by
    calc _ ≤ ∑ y, g y / K * ((S.vol y / g y) ^ (1 - ζ) * Real.exp (-(r * S.delay y)) ^ ζ + 1) :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (accept_le h hX hS hg hm y) (b0 y).le
      _ = _ := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, b1, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun y _ => term_form (hg y) (hS.vol y) (Real.exp_pos _) ζ
  have le2 := mul_le_mul_of_nonneg_left (le1.trans t) K0.le
  have b := bernoulli_form h1 h.exponent
  have e1 : K * (1 / K * (2 : ℝ) ^ (ζ * X S) + (1 - 1 / K) * (K / (K - 1)) ^ (1 - ζ))
      = 2 ^ (ζ * X S) + (K - 1) * (K / (K - 1)) ^ (1 - ζ) := by field_simp
  have e2 : ∀ x : ℝ, K * (x / K + 1) = x + K := fun x => by field_simp
  rw [e1, e2] at le2
  linarith

open Filter Topology in
/-- the count of a situation is at most `ζ` plus the count of the note.

* `h`, `hX`, `hS`: `GoalFree.HasCount X ζ r`; `GoalFree.AxiomsShared X`; `S.Ok`
* `X`, `ζ`, `r`: the metric, the exponent, the rate (implicit), with `h`: `2^(ζ X)` is the count,
  `hX`: the shared axioms
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem above_lim (h : HasCount X ζ r) (hX : AxiomsShared X) {S : Situation} (hS : S.Ok) :
    (2 : ℝ) ^ (ζ * X S) ≤ ζ + value ζ r S := by
  have z0 : 0 ≤ ζ := zero_le_one.trans h.exponent
  have cont : Continuous fun ε : ℝ => ζ + ∑ y, S.vol y ^ (1 - ζ)
      * (Real.exp (-(r * S.delay y)) * (S.menu.reach y + ε)) ^ ζ :=
    continuous_const.add (continuous_finsetSum _ fun y _ => continuous_const.mul
      ((continuous_const.mul (continuous_const.add continuous_id)).rpow_const
        fun _ => Or.inr z0))
  have ht := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine (ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => ?_)).trans_eq
    (by simp only [add_zero, value])
  have hε : 0 < ε := hε
  have hm : ∀ i y, S.menu.law i y ≤ S.menu.reach y + ε := fun i y =>
    (S.menu.le_reach y i).trans (by linarith)
  refine above_aux h hX hS (fun y => add_pos_of_nonneg_of_pos (Menu.reach_nonneg hS.menu y) hε)
    hm ?_
  let i : S.menu.Opt := Classical.arbitrary _
  have ne : (Finset.univ : Finset S.Out).Nonempty := by
    by_contra hc
    have := (hS.menu i).2
    rw [Finset.not_nonempty_iff_eq_empty.1 hc, Finset.sum_empty] at this
    exact zero_ne_one this
  calc (1 : ℝ) = ∑ y, S.menu.law i y := (hS.menu i).2.symm
    _ < _ := Finset.sum_lt_sum_of_nonempty ne fun y _ =>
        lt_of_le_of_lt (S.menu.le_reach y i) (by linarith)

/-- the note's count of a free choice among sure outcomes.

* `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is not empty
* `ζ`, `r`: the exponent and the rate
* `ι`: the outcomes, finitely many and at least one (implicit)
* `a`: the volume of each
* `δ`: the delay of each

The result is the equation. -/
theorem value_pick (ζ r : ℝ) {ι : Type} [Fintype ι] [Nonempty ι] (a δ : ι → ℝ) :
    value ζ r (pick ι a δ) = ∑ i, a i ^ (1 - ζ) * Real.exp (-(r * δ i)) ^ ζ := by
  refine Finset.sum_congr rfl fun (i : ι) _ => ?_
  show a i ^ (1 - ζ) * (Real.exp (-(r * δ i)) * (pickOne ι).reach i) ^ ζ = _
  rw [(pickOne_ok ι).2, mul_one]

/-- **the count of a metric on the list is at most the count of the note's metric.**

* `h`, `hX`, `hS`: `GoalFree.HasCount X ζ r`; `GoalFree.AxiomsShared X`; `S.Ok`
* `X`, `ζ`, `r`: the metric, the exponent, the rate (implicit), with `h`: `2^(ζ X)` is the count,
  `hX`: the shared axioms
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem above (h : HasCount X ζ r) (hX : AxiomsShared X) {S : Situation} (hS : S.Ok) :
    (2 : ℝ) ^ (ζ * X S) ≤ value ζ r S := by
  by_contra hn
  push Not at hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (ζ / ((2 : ℝ) ^ (ζ * X S) - value ζ r S))
  have ok : (pick (Fin (n + 1)) (fun _ => 1) fun _ => 0).Ok :=
    ok_pick (fun _ => one_pos) fun _ => le_rfl
  have a := above_lim h hX (hS.andThen ok)
  rw [hX.oneAfterOther _ _ hS ok, mul_add, Real.rpow_add two_pos, value_andThen ζ r hS ok,
    count_pick h hX _ _ _ (fun _ => one_pos) (fun _ => le_rfl), value_pick] at a
  simp only [Real.one_rpow, mul_zero, neg_zero, Real.exp_zero, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a
  rw [div_lt_iff₀ (sub_pos.2 hn)] at hn'
  push_cast at a
  have : 0 < (2 : ℝ) ^ (ζ * X S) - value ζ r S := sub_pos.2 hn
  linarith

end GoalFree

end SafeAgents
