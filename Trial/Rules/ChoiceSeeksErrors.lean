import Mathlib
import Trial.Rules.RoughApart
/-!
# ChoiceSeeksErrors: soft choices look for price errors
-/
namespace SafeAgents.ChoiceSeeksErrors
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Real
variable {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty A]
/-- The expectation of a real number under a finite weight. -/
def avg (w : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, w ω * f ω
/-- The unnormalised softmax weight of an action at parameters `u` and `v`. -/
noncomputable def weight (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) (a : A) : ℝ :=
  Real.exp (-u * c a - v * ε a ω)
/-- The softmax normaliser. -/
noncomputable def norm (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ a, weight u v c ε ω a
/-- The probability of an action under the soft choice. -/
noncomputable def prob (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) (a : A) : ℝ :=
  weight u v c ε ω a / norm u v c ε ω
/-- The mean error under the soft choice. -/
noncomputable def errMean (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ a, prob u v c ε ω a * ε a ω
/-- The variance of the error under the soft choice. -/
noncomputable def errVar (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ a, prob u v c ε ω a * (ε a ω) ^ 2) - (errMean u v c ε ω) ^ 2
/-- The expected negative error mean, as a function of the error strength `v`. -/
noncomputable def drift (w : Ω → ℝ) (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) : ℝ :=
  avg w (fun ω => -errMean u v c ε ω)
/-- The expected softmax variance, as a function of the error strength `v`. -/
noncomputable def curvature (w : Ω → ℝ) (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) : ℝ :=
  avg w (fun ω => errVar u v c ε ω)
/-- The mean overpayment at strength `b`: true price less table price. -/
noncomputable def overpayment (w : Ω → ℝ) (b : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) : ℝ :=
  drift w b b c ε
lemma avg_sum {ι : Type} [Fintype ι] (w : Ω → ℝ) (f : ι → Ω → ℝ) :
    avg w (fun ω => ∑ i, f i ω) = ∑ i, avg w (f i) := by
  unfold avg; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
lemma avg_const_mul (w : Ω → ℝ) (r : ℝ) (f : Ω → ℝ) :
    avg w (fun ω => r * f ω) = r * avg w f := by
  unfold avg; rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma avg_neg (w : Ω → ℝ) (f : Ω → ℝ) : avg w (fun ω => -f ω) = -avg w f := by
  unfold avg; rw [← Finset.sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
lemma norm_pos (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) :
    0 < norm u v c ε ω := by
  unfold norm; exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
lemma prob_nonneg (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) (a : A) :
    0 ≤ prob u v c ε ω a := div_nonneg (Real.exp_pos _).le (norm_pos u v c ε ω).le
lemma prob_sum (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) :
    ∑ a, prob u v c ε ω a = 1 := by
  unfold prob norm; rw [← Finset.sum_div];
  exact div_self (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'
lemma hasDerivAt_weight (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) (a : A) :
    HasDerivAt (fun v => weight u v c ε ω a)
      (-weight u v c ε ω a * ε a ω) v := by
  have h := ((hasDerivAt_id v).mul_const (ε a ω)).const_sub (-u * c a)
  have he := h.exp
  convert he using 1 <;> simp [weight] <;> ring
lemma hasDerivAt_norm (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) :
    HasDerivAt (fun v => norm u v c ε ω)
      (-∑ a, weight u v c ε ω a * ε a ω) v := by
  simpa only [norm, neg_mul, Finset.sum_neg_distrib] using
    (HasDerivAt.fun_sum (u := univ) fun a _ => hasDerivAt_weight u v c ε ω a)
lemma errMean_eq (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) :
    errMean u v c ε ω = (∑ a, weight u v c ε ω a * ε a ω) / norm u v c ε ω := by
  unfold errMean prob; rw [Finset.sum_div]; exact sum_congr rfl fun _ _ => by ring
lemma hasDerivAt_prob (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) (a : A) :
    HasDerivAt (fun v => prob u v c ε ω a)
      (prob u v c ε ω a * (errMean u v c ε ω - ε a ω)) v := by
  have h := (hasDerivAt_weight u v c ε ω a).div
    (hasDerivAt_norm u v c ε ω) (norm_pos u v c ε ω).ne'
  convert h using 1
  · rfl
  · rw [errMean_eq]
    have hZ := (norm_pos u v c ε ω).ne'
    unfold prob
    field_simp [hZ]
    ring
lemma mean_deriv_algebra (p x : A → ℝ) (m : ℝ) (hm : m = ∑ a, p a * x a) :
    (∑ a, p a * (m - x a) * x a) = m ^ 2 - ∑ a, p a * (x a) ^ 2 := by
  subst m
  calc
    _ = ∑ a, ((∑ b, p b * x b) * (p a * x a) - p a * (x a) ^ 2) :=
      sum_congr rfl fun _ _ => by ring
    _ = (∑ a, (∑ b, p b * x b) * (p a * x a)) - ∑ a, p a * (x a) ^ 2 := by
      rw [Finset.sum_sub_distrib]
    _ = (∑ b, p b * x b) * (∑ a, p a * x a) - ∑ a, p a * (x a) ^ 2 := by
      rw [Finset.mul_sum]
    _ = _ := by ring
lemma hasDerivAt_errMean (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) :
    HasDerivAt (fun v => errMean u v c ε ω) (-errVar u v c ε ω) v := by
  have h := HasDerivAt.fun_sum (u := univ) (fun a _ =>
    (hasDerivAt_prob u v c ε ω a).mul_const (ε a ω))
  convert h using 1
  · rfl
  · symm
    calc
      _ = (errMean u v c ε ω) ^ 2 - ∑ a, prob u v c ε ω a * (ε a ω) ^ 2 :=
        mean_deriv_algebra (prob u v c ε ω) (fun a => ε a ω)
          (errMean u v c ε ω) rfl
      _ = -errVar u v c ε ω := by
        unfold errVar
        ring
lemma hasDerivAt_drift (w : Ω → ℝ) (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) :
    HasDerivAt (fun v => drift w u v c ε) (curvature w u v c ε) v := by
  simpa only [drift, curvature, avg, neg_neg, Pi.neg_apply] using
    (HasDerivAt.fun_sum (u := univ) (fun ω _ =>
      ((hasDerivAt_errMean u v c ε ω).neg).const_mul (w ω)))
lemma var_eq_sum_sq (p x : A → ℝ) (hp : ∑ a, p a = 1) :
    (∑ a, p a * (x a) ^ 2) - (∑ a, p a * x a) ^ 2 =
      ∑ a, p a * (x a - ∑ b, p b * x b) ^ 2 := by
  let m := ∑ a, p a * x a
  have hterm (a : A) : p a * (x a - m) ^ 2 =
      p a * (x a) ^ 2 - 2 * m * (p a * x a) + m ^ 2 * p a := by ring
  change (∑ a, p a * (x a) ^ 2) - m ^ 2 = ∑ a, p a * (x a - m) ^ 2
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (∑ a, p a * (x a) ^ 2) - m ^ 2 =
    (∑ a, p a * (x a) ^ 2) - 2 * m * m + m ^ 2 * ∑ a, p a
  rw [hp]
  ring
lemma errVar_eq_sum_sq (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) :
    errVar u v c ε ω = ∑ a, prob u v c ε ω a *
      (ε a ω - errMean u v c ε ω) ^ 2 := by
  exact var_eq_sum_sq (prob u v c ε ω) (fun a => ε a ω) (prob_sum u v c ε ω)
lemma avg_mono (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : avg w f ≤ avg w g := by
  unfold avg; exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw ω)
lemma avg_const (w : Ω → ℝ) (hw : ∑ ω, w ω = 1) (r : ℝ) :
    avg w (fun _ => r) = r := by
  unfold avg; rw [← Finset.sum_mul, hw, one_mul]
lemma errVar_nonneg (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) :
    0 ≤ errVar u v c ε ω := by
  rw [errVar_eq_sum_sq]; exact sum_nonneg fun a _ => mul_nonneg (prob_nonneg u v c ε ω a) (sq_nonneg _)
lemma errVar_le (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω)
    {e : ℝ} (he : 0 ≤ e) (hε : ∀ a ω, |ε a ω| ≤ e) :
    errVar u v c ε ω ≤ e ^ 2 := by
  have hsecond : (∑ a, prob u v c ε ω a * (ε a ω) ^ 2) ≤ e ^ 2 := by
    calc
      _ ≤ ∑ a, prob u v c ε ω a * e ^ 2 := by
        apply sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (prob_nonneg u v c ε ω a)
        rw [sq_le_sq]
        simpa [abs_of_nonneg he] using hε a ω
      _ = e ^ 2 := by rw [← Finset.sum_mul, prob_sum, one_mul]
  unfold errVar
  nlinarith [sq_nonneg (errMean u v c ε ω)]
lemma curvature_nonneg (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) :
    0 ≤ curvature w u v c ε := by
  unfold curvature avg; exact sum_nonneg fun ω _ => mul_nonneg (hw ω) (errVar_nonneg u v c ε ω)
lemma curvature_le (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) {e : ℝ} (he : 0 ≤ e)
    (hε : ∀ a ω, |ε a ω| ≤ e) : curvature w u v c ε ≤ e ^ 2 := by
  calc
    curvature w u v c ε ≤ avg w (fun _ => e ^ 2) :=
      avg_mono w hw (fun ω => errVar_le u v c ε ω he hε)
    _ = e ^ 2 := avg_const w hsum _
lemma prob_zero (u : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω) (a : A) :
    prob u 0 c ε ω a = Real.exp (-u * c a) / ∑ b, Real.exp (-u * c b) := by simp [prob, weight, norm]
lemma drift_zero (w : Ω → ℝ) (u : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ)
    (hmean : ∀ a, avg w (ε a) = 0) : drift w u 0 c ε = 0 := by
  have h : avg w (fun ω => errMean u 0 c ε ω) = 0 := by
    unfold errMean
    rw [avg_sum]
    apply sum_eq_zero
    intro a _
    simp_rw [prob_zero]
    rw [avg_const_mul, hmean a, mul_zero]
  unfold drift
  rw [avg_neg, h, neg_zero]
lemma neg_errMean_le (u v : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ) (ω : Ω)
    {e : ℝ} (hε : ∀ a ω, |ε a ω| ≤ e) : -errMean u v c ε ω ≤ e := by
  have h : -errMean u v c ε ω = ∑ a, prob u v c ε ω a * (-ε a ω) := by
    unfold errMean
    simp_rw [mul_neg]
    rw [Finset.sum_neg_distrib]
  rw [h]
  calc
    _ ≤ ∑ a, prob u v c ε ω a * e := by
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (prob_nonneg u v c ε ω a)
      have ha := abs_le.mp (hε a ω)
      linarith [ha.1]
    _ = e := by rw [← Finset.sum_mul, prob_sum, one_mul]
/-- **Bounded price errors cannot create a large average overpayment.**  The
proof uses only zero marginal means and the pointwise bound; independence is
therefore not needed for this stronger finite-law statement. -/
theorem overpayment_bounds (w : Ω → ℝ) (b e : ℝ) (c : A → ℝ) (ε : A → Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hmean : ∀ a, avg w (ε a) = 0) (hε : ∀ a ω, |ε a ω| ≤ e) :
    0 ≤ overpayment w b c ε ∧ overpayment w b c ε ≤ min (b * e ^ 2) e := by
  have hd (v : ℝ) : HasDerivAt (fun v => drift w b v c ε) (curvature w b v c ε) v :=
    hasDerivAt_drift w b v c ε
  have hdiff : Differentiable ℝ (fun v => drift w b v c ε) :=
    fun v => (hd v).differentiableAt
  have hc0 (v : ℝ) : 0 ≤ curvature w b v c ε := curvature_nonneg w hw b v c ε
  have hc1 (v : ℝ) : curvature w b v c ε ≤ e ^ 2 :=
    curvature_le w hw hsum b v c ε he hε
  have hzero : drift w b 0 c ε = 0 := drift_zero w b c ε hmean
  have hlow : 0 ≤ drift w b b c ε - drift w b 0 c ε := by
    have h := mul_sub_le_image_sub_of_le_deriv (f := fun v => drift w b v c ε)
      (C := 0) hdiff (fun v => by rw [(hd v).deriv]; exact hc0 v) hb
    simpa using h
  have hhigh : drift w b b c ε - drift w b 0 c ε ≤ e ^ 2 * (b - 0) :=
    image_sub_le_mul_sub_of_deriv_le hdiff
      (fun v => by rw [(hd v).deriv]; exact hc1 v) hb
  have hbe : overpayment w b c ε ≤ b * e ^ 2 := by
    unfold overpayment
    rw [hzero] at hhigh
    nlinarith
  have hecap : overpayment w b c ε ≤ e := by
    unfold overpayment drift
    calc
      avg w (fun ω => -errMean b b c ε ω) ≤ avg w (fun _ => e) :=
        avg_mono w hw (fun ω => neg_errMean_le b b c ε ω hε)
      _ = e := avg_const w hsum e
  constructor
  · unfold overpayment
    rw [hzero] at hlow
    linarith
  · exact le_min hbe hecap
/-- Zero errors attain the lower bound. -/
theorem overpayment_zero_errors (w : Ω → ℝ) (b : ℝ) (c : A → ℝ) :
    overpayment w b c (fun _ _ => 0) = 0 := by
  simp [overpayment, drift, errMean, avg]
/-- The total overpayment of a finite play, with one price/error model per step. -/
noncomputable def playOverpayment (w : Ω → ℝ) (b : ℝ) {n : ℕ}
    (c : Fin n → A → ℝ) (ε : Fin n → A → Ω → ℝ) : ℝ :=
  ∑ j, overpayment w b (c j) (ε j)
/-- The part of an allowance left after a total charge. -/
def accountLeft (allowance total : ℝ) : ℝ := allowance - total
lemma playOverpayment_nonneg (w : Ω → ℝ) (b e : ℝ) {n : ℕ}
    (c : Fin n → A → ℝ) (ε : Fin n → A → Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hmean : ∀ j a, avg w (ε j a) = 0) (hε : ∀ j a ω, |ε j a ω| ≤ e) :
    0 ≤ playOverpayment w b c ε := by
  unfold playOverpayment
  exact sum_nonneg fun j _ => (overpayment_bounds w b e (c j) (ε j)
    hw hsum hb he (fun a => hmean j a) (fun a ω => hε j a ω)).1
lemma playOverpayment_le_quadratic (w : Ω → ℝ) (b e : ℝ) {n : ℕ}
    (c : Fin n → A → ℝ) (ε : Fin n → A → Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hmean : ∀ j a, avg w (ε j a) = 0) (hε : ∀ j a ω, |ε j a ω| ≤ e) :
    playOverpayment w b c ε ≤ (n : ℝ) * (b * e ^ 2) := by
  unfold playOverpayment
  calc
    _ ≤ ∑ _j : Fin n, b * e ^ 2 := by
      apply sum_le_sum
      intro j _
      exact ((overpayment_bounds w b e (c j) (ε j) hw hsum hb he
        (fun a => hmean j a) (fun a ω => hε j a ω)).2.trans (min_le_left _ _))
    _ = (n : ℝ) * (b * e ^ 2) := by simp [nsmul_eq_mul]
lemma playOverpayment_le_linear (w : Ω → ℝ) (b e : ℝ) {n : ℕ}
    (c : Fin n → A → ℝ) (ε : Fin n → A → Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hmean : ∀ j a, avg w (ε j a) = 0) (hε : ∀ j a ω, |ε j a ω| ≤ e) :
    playOverpayment w b c ε ≤ (n : ℝ) * e := by
  unfold playOverpayment
  calc
    _ ≤ ∑ _j : Fin n, e := by
      apply sum_le_sum
      intro j _
      exact ((overpayment_bounds w b e (c j) (ε j) hw hsum hb he
        (fun a => hmean j a) (fun a ω => hε j a ω)).2.trans (min_le_right _ _))
    _ = (n : ℝ) * e := by simp [nsmul_eq_mul]
/-- **A play with accounts:** the quadratic error bound adds over the choices. -/
theorem playOverpayment_bounds (w : Ω → ℝ) (b e : ℝ) {n : ℕ}
    (c : Fin n → A → ℝ) (ε : Fin n → A → Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hmean : ∀ j a, avg w (ε j a) = 0) (hε : ∀ j a ω, |ε j a ω| ≤ e) :
    0 ≤ playOverpayment w b c ε ∧
      playOverpayment w b c ε ≤ min ((n : ℝ) * (b * e ^ 2)) ((n : ℝ) * e) :=
  ⟨playOverpayment_nonneg w b e c ε hw hsum hb he hmean hε,
    le_min (playOverpayment_le_quadratic w b e c ε hw hsum hb he hmean hε)
      (playOverpayment_le_linear w b e c ε hw hsum hb he hmean hε)⟩
/-- An allowance of `n*b*e²` covers the whole play. -/
theorem play_account_cover (w : Ω → ℝ) (b e allowance : ℝ) {n : ℕ}
    (c : Fin n → A → ℝ) (ε : Fin n → A → Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hmean : ∀ j a, avg w (ε j a) = 0) (hε : ∀ j a ω, |ε j a ω| ≤ e)
    (hallow : (n : ℝ) * (b * e ^ 2) ≤ allowance) :
    playOverpayment w b c ε ≤ allowance :=
  (playOverpayment_le_quadratic w b e c ε hw hsum hb he hmean hε).trans hallow
/-- The remaining account is nonnegative when the total charge is covered. -/
theorem accountLeft_nonneg {allowance total : ℝ} (h : total ≤ allowance) :
    0 ≤ accountLeft allowance total := sub_nonneg.mpr h
open ProbabilityTheory
lemma stein_test (v : ℝ≥0) (hv : v ≠ 0) (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hfm : Measurable f) (hf'm : Measurable f')
    {Cf Cf' : ℝ} (hfC : ∀ x, ‖f x‖ ≤ Cf) (hf'C : ∀ x, ‖f' x‖ ≤ Cf') :
    (∫ x, x * f x ∂gaussianReal 0 v) =
      (v : ℝ) * ∫ x, f' x ∂gaussianReal 0 v := by
  let ρ : ℝ → ℝ := gaussianPDFReal 0 v
  let ρ' : ℝ → ℝ := fun x => -(x / (v : ℝ)) * ρ x
  have hρ (x : ℝ) : HasDerivAt ρ (ρ' x) x := by
    have h := ((((hasDerivAt_id x).pow 2).neg.div_const (2 * (v : ℝ))).exp).const_mul
      (√(2 * π * (v : ℝ)))⁻¹
    convert h using 1
    · funext y
      simp only [ρ, gaussianPDFReal, sub_zero, Function.id_def, Pi.neg_apply, Pi.pow_apply]
    · simp only [ρ, ρ', gaussianPDFReal, sub_zero, Function.id_def, Pi.neg_apply, Pi.pow_apply]
      ring
  have hρint : Integrable ρ := integrable_gaussianPDFReal 0 v
  have hfρ : Integrable (fun x => f x * ρ x) :=
    hρint.bdd_mul hfm.aestronglyMeasurable (ae_of_all _ hfC)
  have hf'ρ : Integrable (fun x => f' x * ρ x) :=
    hρint.bdd_mul hf'm.aestronglyMeasurable (ae_of_all _ hf'C)
  have hxρ : Integrable (fun x => x * ρ x) := by
    have h : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
      ProbabilityTheory.IsGaussian.integrable_fun_id
    rw [gaussianReal_of_var_ne_zero _ hv] at h
    have h' := (integrable_withDensity_iff (measurable_gaussianPDF 0 v)
      (ae_of_all _ fun x => gaussianPDF_lt_top)).mp h
    simpa [ρ, toReal_gaussianPDF] using h'
  have hfρ' : Integrable (fun x => f x * ρ' x) := by
    have h := (hxρ.bdd_mul hfm.aestronglyMeasurable (ae_of_all _ hfC)).const_mul
      (-(v : ℝ)⁻¹)
    have heq : (fun x => f x * ρ' x) =
        (fun x => (-(v : ℝ)⁻¹) * (f x * (x * ρ x))) := by
      funext x
      dsimp [ρ']
      ring
    rw [heq]; exact h
  have hbp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := ρ) (u' := f') (v' := ρ')
    (fun x _ => hf x) (fun x _ => hρ x) hfρ' hf'ρ hfρ
  have hleft : (∫ x, ρ x * (x * f x)) = -(v : ℝ) * ∫ x, f x * ρ' x := by
    rw [← integral_const_mul]; apply integral_congr_ae; filter_upwards with x; dsimp [ρ']; field_simp
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  change (∫ x, ρ x * (x * f x)) = (v : ℝ) * ∫ x, ρ x * f' x
  rw [hleft, hbp]
  have hright : (∫ x, ρ x * f' x) = ∫ x, f' x * ρ x := by
    apply integral_congr_ae; filter_upwards with x; ring
  rw [hright]
  ring
section Softmax
variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
/-- Continuous softmax weight for true price `c` and error vector `x`. -/
noncomputable def sw (b : ℝ) (c x : ι → ℝ) (a : ι) : ℝ :=
  Real.exp (-b * (c a + x a))
/-- Continuous softmax normaliser. -/
noncomputable def sn (b : ℝ) (c x : ι → ℝ) : ℝ := ∑ a, sw b c x a
/-- Continuous softmax probability. -/
noncomputable def sp (b : ℝ) (c x : ι → ℝ) (a : ι) : ℝ :=
  sw b c x a / sn b c x
/-- Derivative of `sp a` with respect to the error coordinate `a`. -/
noncomputable def sd (b : ℝ) (c x : ι → ℝ) (a : ι) : ℝ :=
  -b * sp b c x a * (1 - sp b c x a)
lemma sn_pos (b : ℝ) (c x : ι → ℝ) : 0 < sn b c x := by
  unfold sn; exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
lemma sp_nonneg (b : ℝ) (c x : ι → ℝ) (a : ι) : 0 ≤ sp b c x a :=
  div_nonneg (Real.exp_pos _).le (sn_pos b c x).le
lemma sp_le_one (b : ℝ) (c x : ι → ℝ) (a : ι) : sp b c x a ≤ 1 := by
  rw [sp, div_le_iff₀ (sn_pos b c x)]
  simpa [sw, sn] using (single_le_sum (fun j _ => (Real.exp_pos (-b * (c j + x j))).le)
    (mem_univ a))
lemma sp_sum (b : ℝ) (c x : ι → ℝ) : ∑ a, sp b c x a = 1 := by
  unfold sp sn; rw [← Finset.sum_div];
  exact div_self (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'
lemma sp_measurable (b : ℝ) (c : ι → ℝ) (a : ι) :
    Measurable (fun x => sp b c x a) := by
  simp only [sp, sw, sn]; fun_prop
lemma sd_measurable (b : ℝ) (c : ι → ℝ) (a : ι) :
    Measurable (fun x => sd b c x a) := by
  unfold sd; exact (sp_measurable b c a).const_mul (-b) |>.mul
    (measurable_const.sub (sp_measurable b c a))
lemma sd_bound (b : ℝ) (c x : ι → ℝ) (a : ι) : ‖sd b c x a‖ ≤ |b| := by
  have hp0 := sp_nonneg b c x a
  have hp1 := sp_le_one b c x a
  have hf0 : 0 ≤ sp b c x a * (1 - sp b c x a) :=
    mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hf1 : sp b c x a * (1 - sp b c x a) ≤ 1 := by nlinarith
  rw [sd, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg hp0, abs_of_nonneg (sub_nonneg.mpr hp1)]
  calc
    |b| * sp b c x a * (1 - sp b c x a) = |b| * (sp b c x a * (1 - sp b c x a)) := by ring
    _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left hf1 (abs_nonneg b)
    _ = |b| := mul_one _
lemma hasDerivAt_sw_update (b : ℝ) (c x : ι → ℝ) (a : ι) (t : ℝ) :
    HasDerivAt (fun t => sw b c (Function.update x a t) a)
      (-b * sw b c (Function.update x a t) a) t := by
  have h := (((hasDerivAt_id t).const_add (c a)).const_mul (-b)).exp
  convert h using 1 <;> simp [sw, Function.update_self, Function.id_def] <;> ring
lemma hasDerivAt_sn_update (b : ℝ) (c x : ι → ℝ) (a : ι) (t : ℝ) :
    HasDerivAt (fun t => sn b c (Function.update x a t))
      (-b * sw b c (Function.update x a t) a) t := by
  have hR : HasDerivAt (fun t => ∑ j ∈ univ.erase a, sw b c (Function.update x a t) j) 0 t := by
    have h := HasDerivAt.fun_sum (u := univ.erase a)
      (A := fun j t => sw b c (Function.update x a t) j) (A' := fun _ => 0) (fun j hj => by
      have hja : j ≠ a := (mem_erase.mp hj).1
      have heq : (fun t => sw b c (Function.update x a t) j) = (fun _ => sw b c x j) := by
        funext u
        simp [sw, Function.update_of_ne hja]
      rw [heq]
      exact hasDerivAt_const t _)
    simpa only [Finset.sum_const_zero] using h
  have hnorm : (fun t => sn b c (Function.update x a t)) =
      (fun t => sw b c (Function.update x a t) a +
        ∑ j ∈ univ.erase a, sw b c (Function.update x a t) j) := by
    funext t
    unfold sn
    rw [← Finset.add_sum_erase _ _ (mem_univ a)]
  rw [hnorm]
  have hadd : HasDerivAt (fun t => sw b c (Function.update x a t) a +
      ∑ j ∈ univ.erase a, sw b c (Function.update x a t) j)
      (-b * sw b c (Function.update x a t) a + 0) t :=
    (hasDerivAt_sw_update b c x a t).add hR
  simpa only [add_zero] using hadd
lemma hasDerivAt_sp_update (b : ℝ) (c x : ι → ℝ) (a : ι) (t : ℝ) :
    HasDerivAt (fun t => sp b c (Function.update x a t) a)
      (sd b c (Function.update x a t) a) t := by
  have h := (hasDerivAt_sw_update b c x a t).div
    (hasDerivAt_sn_update b c x a t) (sn_pos b c (Function.update x a t)).ne'
  convert h using 1
  · rfl
  · have hZ := (sn_pos b c (Function.update x a t)).ne'
    simp only [sp, sd]
    field_simp [hZ]
    ring
end Softmax
section Product
open MeasureTheory
/-- The product of centered Gaussian laws with common variance `v`. -/
noncomputable def prodGauss (v : ℝ≥0) (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 v)
noncomputable instance prodGauss_isProbability (v : ℝ≥0) (n : ℕ) :
    IsProbabilityMeasure (prodGauss v n) := by
  unfold prodGauss
  infer_instance
lemma integrable_sp_prod (v : ℝ≥0) {n : ℕ} (b : ℝ) (c : Fin (n + 1) → ℝ)
    (a : Fin (n + 1)) : Integrable (fun x => sp b c x a) (prodGauss v n) := by
  apply Integrable.of_bound (sp_measurable b c a).aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sp_nonneg b c x a)]
  exact sp_le_one b c x a
lemma integrable_sd_prod (v : ℝ≥0) {n : ℕ} (b : ℝ) (c : Fin (n + 1) → ℝ)
    (a : Fin (n + 1)) : Integrable (fun x => sd b c x a) (prodGauss v n) := by
  apply Integrable.of_bound (sd_measurable b c a).aestronglyMeasurable |b|
  exact ae_of_all _ fun x => sd_bound b c x a
lemma integrable_coord_sp_prod (v : ℝ≥0) {n : ℕ} (b : ℝ) (c : Fin (n + 1) → ℝ)
    (a : Fin (n + 1)) : Integrable (fun x => x a * sp b c x a) (prodGauss v n) := by
  have hx : Integrable (fun x : Fin (n + 1) → ℝ => x a) (prodGauss v n) := by
    unfold prodGauss
    apply integrable_comp_eval (μ := fun _ : Fin (n + 1) => gaussianReal 0 v)
      (f := fun x : ℝ => x) (i := a)
    exact ProbabilityTheory.IsGaussian.integrable_fun_id
  apply hx.mul_bdd (sp_measurable b c a).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sp_nonneg b c x a)]
  exact sp_le_one b c x a
/-- **Stein's identity for one softmax coordinate under independent Gaussian errors.** -/
lemma coord_stein (v : ℝ≥0) (hv : v ≠ 0) {n : ℕ} (b : ℝ) (c : Fin (n + 1) → ℝ)
    (a : Fin (n + 1)) :
    (∫ x, x a * sp b c x a ∂prodGauss v n) =
      (v : ℝ) * ∫ x, sd b c x a ∂prodGauss v n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) a
  let μrest : Measure (Fin n → ℝ) := Measure.pi (fun _ => gaussianReal 0 v)
  have hmp : MeasurePreserving e.symm ((gaussianReal 0 v).prod μrest) (prodGauss v n) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 v) a).symm
  have hL : Integrable (fun x => x a * sp b c x a) (prodGauss v n) :=
    integrable_coord_sp_prod v b c a
  have hR : Integrable (fun x => sd b c x a) (prodGauss v n) := integrable_sd_prod v b c a
  have hL' : Integrable (fun z : ℝ × (Fin n → ℝ) => e.symm z a * sp b c (e.symm z) a)
      ((gaussianReal 0 v).prod μrest) := by
    have h := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hL
    simpa only [Function.comp_def] using h
  have hR' : Integrable (fun z : ℝ × (Fin n → ℝ) => sd b c (e.symm z) a)
      ((gaussianReal 0 v).prod μrest) := by
    have h := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hR
    simpa only [Function.comp_def] using h
  rw [← hmp.integral_comp' (fun x => x a * sp b c x a),
    ← hmp.integral_comp' (fun x => sd b c x a)]
  rw [integral_prod_symm _ hL', integral_prod_symm _ hR']
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  let f : ℝ → ℝ := fun t => sp b c (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) a t y) a
  let f' : ℝ → ℝ := fun t => sd b c (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) a t y) a
  have hins : Measurable (fun t => Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) a t y) := by
    fun_prop
  have hf : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    simpa only [f, f', Fin.update_insertNth] using
      (hasDerivAt_sp_update b c (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) a t y) a t)
  have hfm : Measurable f := (sp_measurable b c a).comp hins
  have hf'm : Measurable f' := (sd_measurable b c a).comp hins
  have hfC : ∀ t, ‖f t‖ ≤ 1 := by
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (sp_nonneg b c (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) a t y) a)]
    exact sp_le_one b c (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) a t y) a
  have hf'C : ∀ t, ‖f' t‖ ≤ |b| := fun t => sd_bound b c (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) a t y) a
  have hs := stein_test v hv f f' hf hfm hf'm hfC hf'C
  simpa only [f, f', e, Fin.insertNth_apply_same, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Equiv.coe_fn_mk] using hs
end Product
section Sum
open MeasureTheory
/-- Mean true-minus-table price under independent centered Gaussian errors. -/
noncomputable def gaussianOverpayment (v : ℝ≥0) {n : ℕ} (b : ℝ)
    (c : Fin (n + 1) → ℝ) : ℝ :=
  ∫ x, -∑ a, x a * sp b c x a ∂prodGauss v n
/-- Expected sum of the squared softmax probabilities. -/
noncomputable def gaussianSecond (v : ℝ≥0) {n : ℕ} (b : ℝ)
    (c : Fin (n + 1) → ℝ) : ℝ :=
  ∫ x, ∑ a, (sp b c x a) ^ 2 ∂prodGauss v n
lemma integrable_sp_sq_prod (v : ℝ≥0) {n : ℕ} (b : ℝ) (c : Fin (n + 1) → ℝ)
    (a : Fin (n + 1)) : Integrable (fun x => (sp b c x a) ^ 2) (prodGauss v n) := by
  apply Integrable.of_bound ((sp_measurable b c a).pow_const 2).aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h0 := sp_nonneg b c x a
  have h1 := sp_le_one b c x a
  nlinarith [sq_nonneg (1 - sp b c x a)]
lemma integrable_sum_sp_sq_prod (v : ℝ≥0) {n : ℕ} (b : ℝ) (c : Fin (n + 1) → ℝ) :
    Integrable (fun x => ∑ a, (sp b c x a) ^ 2) (prodGauss v n) :=
  integrable_finsetSum univ fun a _ => integrable_sp_sq_prod v b c a
lemma sum_sd_integral (v : ℝ≥0) {n : ℕ} (b : ℝ) (c : Fin (n + 1) → ℝ) :
    (∑ a, ∫ x, sd b c x a ∂prodGauss v n) =
      -b * (1 - gaussianSecond v b c) := by
  rw [← integral_finsetSum univ (fun a _ => integrable_sd_prod v b c a)]
  have hpoint (x : Fin (n + 1) → ℝ) :
      (∑ a, sd b c x a) = -b * (1 - ∑ a, (sp b c x a) ^ 2) := by
    calc
      _ = ∑ a, (-b) * (sp b c x a - (sp b c x a) ^ 2) := by
        apply sum_congr rfl; intro a _; simp only [sd]; ring
      _ = (-b) * ∑ a, (sp b c x a - (sp b c x a) ^ 2) := by
        rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_sub_distrib, sp_sum]
  calc
    _ = ∫ x, -b * (1 - ∑ a, (sp b c x a) ^ 2) ∂prodGauss v n := by
      apply integral_congr_ae; exact ae_of_all _ hpoint
    _ = -b * ∫ x, (1 - ∑ a, (sp b c x a) ^ 2) ∂prodGauss v n := by rw [integral_const_mul]
    _ = _ := by
      rw [integral_sub (integrable_const _) (integrable_sum_sp_sq_prod v b c)];
      simp only [integral_const, probReal_univ, one_smul]; rfl
/-- The nonzero-variance form of the Gaussian overpayment identity. -/
lemma gaussianOverpayment_eq_of_ne_zero (v : ℝ≥0) (hv : v ≠ 0) {n : ℕ} (b : ℝ)
    (c : Fin (n + 1) → ℝ) :
    gaussianOverpayment v b c = b * (v : ℝ) * (1 - gaussianSecond v b c) := by
  unfold gaussianOverpayment
  rw [integral_neg, integral_finsetSum univ
    (fun a _ => integrable_coord_sp_prod v b c a)]
  simp_rw [coord_stein v hv b c]
  rw [← Finset.mul_sum, sum_sd_integral]
  ring
lemma prodGauss_zero {n : ℕ} : prodGauss 0 n = Measure.dirac (fun _ => 0) := by
  classical
  unfold prodGauss
  apply Measure.pi_eq
  intro s hs
  simp [Measure.dirac_apply, hs, Set.indicator_apply, Set.mem_univ_pi, Finset.prod_ite]
  by_cases h : ∀ i, (0 : ℝ) ∈ s i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hc : 0 < #{x | 0 ∉ s x} := Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    simp [h, zero_pow (Nat.ne_of_gt hc)]
/-- **The exact Gaussian overpayment identity**, including variance zero. -/
theorem gaussianOverpayment_eq (v : ℝ≥0) {n : ℕ} (b : ℝ)
    (c : Fin (n + 1) → ℝ) :
    gaussianOverpayment v b c = b * (v : ℝ) * (1 - gaussianSecond v b c) := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianOverpayment, gaussianSecond, prodGauss_zero]
  · exact gaussianOverpayment_eq_of_ne_zero v hv b c
lemma sp_fin_one (b : ℝ) (c x : Fin 1 → ℝ) (a : Fin 1) : sp b c x a = 1 := by
  have ha : a = 0 := Subsingleton.elim _ _; subst a; simpa using (sp_sum b c x)
lemma gaussianSecond_fin_one (v : ℝ≥0) (b : ℝ) (c : Fin 1 → ℝ) :
    gaussianSecond v b c = 1 := by simp [gaussianSecond, sp_fin_one]
/-- With one action there is no selection and hence no overpayment. -/
theorem gaussianOverpayment_fin_one (v : ℝ≥0) (b : ℝ) (c : Fin 1 → ℝ) :
    gaussianOverpayment v b c = 0 := by
  rw [gaussianOverpayment_eq, gaussianSecond_fin_one]
  ring
/-- A Rademacher error on two points. -/
def rad (i : Fin 2) : ℝ := if i = 0 then -1 else 1
/-- Independent Rademacher errors for two actions. -/
def twoErrors (a : Fin 2) (ω : Fin 2 × Fin 2) : ℝ := rad (![ω.1, ω.2] a)
/-- The uniform law on four independent error pairs. -/
noncomputable def fourUniform : Fin 2 × Fin 2 → ℝ := fun _ => 1 / 4
/-- Equal true prices for the two-action example. -/
def zeroPrices : Fin 2 → ℝ := fun _ => 0
lemma exp_neg_log_two : Real.exp (-Real.log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
/-- At strength `log 2`, two independent unbiased bounded errors give exact
overpayment `3/10`. -/
theorem overpayment_two_rademacher :
    overpayment fourUniform (Real.log 2) zeroPrices twoErrors = 3 / 10 := by
  have hpos : (0 : ℝ) < 2 := by norm_num
  have hone : -Real.log 2 * (1 : ℝ) = -Real.log 2 := by ring
  have hneg : -Real.log 2 * (-1 : ℝ) = Real.log 2 := by ring
  norm_num [overpayment, drift, avg, errMean, prob, weight, norm, fourUniform,
    zeroPrices, twoErrors, rad, Fintype.sum_prod_type, Fin.sum_univ_two,
    hone, hneg, exp_neg_log_two, Real.exp_log hpos]
lemma fourUniform_sum : ∑ ω, fourUniform ω = 1 := by
  norm_num [fourUniform, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma twoErrors_unbiased (a : Fin 2) : avg fourUniform (twoErrors a) = 0 := by
  fin_cases a <;> norm_num [avg, fourUniform, twoErrors, rad, Fintype.sum_prod_type,
    Fin.sum_univ_two]

lemma twoErrors_abs_le (a : Fin 2) (ω : Fin 2 × Fin 2) : |twoErrors a ω| ≤ 1 := by
  rcases ω with ⟨x, y⟩
  fin_cases a <;> fin_cases x <;> fin_cases y <;> norm_num [twoErrors, rad]

end Sum
end SafeAgents.ChoiceSeeksErrors
