import Trial.Rules.TeamWeak

/-!
# Weak interplay when references read the present choice

The usual bound for a shortfall treats its reference as fixed.  Here both sides of the
comparison may move with the present lotteries.  If their sways are bounded separately, the
positive part of their difference still has an `Answers` bound, with twice the sum of the two
sway matrices.  Applying this to the power reference and to the overseer cap gives a weakness
condition that does not assume `LaterOnly`.
-/

namespace SafeAgents.Constrained

open Finset

variable {Rb A : Type} [Fintype Rb]

/-- **A positive part of a difference answers twice the sum of the sways of its two sides.**
Both `f` and `g` may read all the present choices. -/
theorem answers_pos_sub {t : Rb → Finset A}
    {f g : (Rb → A → ℝ) → Rb → A → ℝ} {Kf Kg : Rb → Rb → ℝ}
    (hf : Sways t f Kf) (hg : Sways t g Kg) :
    Answers t (fun q i x => max 0 (f q i x - g q i x))
      (fun i j => 2 * (Kf i j + Kg i j)) := by
  intro q hq q' hq' i x hx y hy
  let d : Rb → ℝ := fun j => apart (t j) (q j) (q' j)
  let S : ℝ := ∑ j, (Kf i j + Kg i j) * d j
  have key : ∀ z ∈ t i,
      |max 0 (f q i z - g q i z) - max 0 (f q' i z - g q' i z)| ≤ S := by
    intro z hz
    calc
      |max 0 (f q i z - g q i z) - max 0 (f q' i z - g q' i z)| ≤
          |(f q i z - g q i z) - (f q' i z - g q' i z)| := pos_part_near _ _
      _ = |(f q i z - f q' i z) - (g q i z - g q' i z)| := by
        congr 1
        ring
      _ ≤ |f q i z - f q' i z| + |g q i z - g q' i z| := abs_sub _ _
      _ ≤ (∑ j, Kf i j * d j) + ∑ j, Kg i j * d j := by
        simpa only [d] using add_le_add (hf q hq q' hq' i z hz) (hg q hq q' hq' i z hz)
      _ = S := by
        dsimp only [S]
        rw [← Finset.sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
  have hx' := (abs_le.1 (key x hx)).2
  have hy' := (abs_le.1 (key y hy)).1
  dsimp only [S, d] at hx' hy'
  rw [show (∑ j, 2 * (Kf i j + Kg i j) * apart (t j) (q j) (q' j)) =
      2 * ∑ j, (Kf i j + Kg i j) * apart (t j) (q j) (q' j) by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring]
  linarith

/-- **The score with references that may read the present choice.** `w` is the rest of the
score, `r` and `m` are the power reference and overseer cap, and `L` and `M` are the values
after an action.  The strengths `b` and `c` are constant in the reference. -/
noncomputable def presentScore
    (w : (Rb → A → ℝ) → Rb → A → ℝ) (b c : Rb → ℝ)
    (r m : (Rb → A → ℝ) → Rb → ℝ)
    (L M : (Rb → A → ℝ) → Rb → A → ℝ)
    (q : Rb → A → ℝ) (i : Rb) (x : A) : ℝ :=
  w q i x - b i * max 0 (r q i - L q i x) - c i * max 0 (M q i x - m q i)

/-- **The link matrix for `presentScore`.** Each moving reference contributes its own sway as
well as that of the action value. -/
noncomputable def presentLinks
    (Kw Kr KL KM Km : Rb → Rb → ℝ) (b c : Rb → ℝ) (i j : Rb) : ℝ :=
  Kw i j + b i * (2 * (Kr i j + KL i j)) + c i * (2 * (KM i j + Km i j))

/-- **The full score answers by `presentLinks`, even when `r` and `m` read the present choice.** -/
theorem presentScore_answers {t : Rb → Finset A}
    {w : (Rb → A → ℝ) → Rb → A → ℝ} {b c : Rb → ℝ}
    {r m : (Rb → A → ℝ) → Rb → ℝ} {L M : (Rb → A → ℝ) → Rb → A → ℝ}
    {Kw Kr KL KM Km : Rb → Rb → ℝ}
    (hw : Answers t w Kw)
    (hr : Sways t (fun q i _ => r q i) Kr) (hL : Sways t L KL)
    (hM : Sways t M KM) (hm : Sways t (fun q i _ => m q i) Km)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    Answers t (presentScore w b c r m L M) (presentLinks Kw Kr KL KM Km b c) := by
  have hs := (answers_pos_sub hr hL).smul hb
  have ho := (answers_pos_sub hM hm).smul hc
  have h := (hw.add hs.neg).add ho.neg
  unfold presentScore presentLinks
  simpa only [sub_eq_add_neg] using h

omit [Fintype Rb] in
/-- The link matrix is nonnegative when all its inputs are. -/
theorem presentLinks_nonneg {Kw Kr KL KM Km : Rb → Rb → ℝ} {b c : Rb → ℝ}
    (hKw : ∀ i j, 0 ≤ Kw i j) (hKr : ∀ i j, 0 ≤ Kr i j) (hKL : ∀ i j, 0 ≤ KL i j)
    (hKM : ∀ i j, 0 ≤ KM i j) (hKm : ∀ i j, 0 ≤ Km i j)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (i j : Rb) :
    0 ≤ presentLinks Kw Kr KL KM Km b c i j := by
  unfold presentLinks
  exact add_nonneg
    (add_nonneg (hKw i j) (mul_nonneg (hb i)
      (mul_nonneg zero_le_two (add_nonneg (hKr i j) (hKL i j)))))
    (mul_nonneg (hc i) (mul_nonneg zero_le_two (add_nonneg (hKM i j) (hKm i j))))

/-- **Weak interplay leaves one behaviour when the references read the present choice.**
No `LaterOnly` assumption is made.  It suffices to bound the sways of the references themselves
and of the action values, and to make the resulting weighted row sums less than four. -/
theorem once_unique_of_presentRefs {t : Rb → Finset A}
    {w : (Rb → A → ℝ) → Rb → A → ℝ} {b c : Rb → ℝ}
    {r m : (Rb → A → ℝ) → Rb → ℝ} {L M : (Rb → A → ℝ) → Rb → A → ℝ}
    {Kw Kr KL KM Km : Rb → Rb → ℝ} {weights : Rb → ℝ}
    (hw : Answers t w Kw)
    (hr : Sways t (fun q i _ => r q i) Kr) (hL : Sways t L KL)
    (hM : Sways t M KM) (hm : Sways t (fun q i _ => m q i) Km)
    (hKw : ∀ i j, 0 ≤ Kw i j) (hKr : ∀ i j, 0 ≤ Kr i j) (hKL : ∀ i j, 0 ≤ KL i j)
    (hKM : ∀ i j, 0 ≤ KM i j) (hKm : ∀ i j, 0 ≤ Km i j)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (hweights : ∀ i, 0 < weights i)
    (h4 : ∀ i, ∑ j, presentLinks Kw Kr KL KM Km b c i j * weights j < 4 * weights i)
    {q q' : Rb → A → ℝ}
    (hq : SolvesOnce t (presentScore w b c r m L M) q)
    (hq' : SolvesOnce t (presentScore w b c r m L M) q') : q = q' := by
  refine once_unique (σ := presentScore w b c r m L M) ?_ hq hq'
  refine ⟨presentLinks Kw Kr KL KM Km b c, weights,
    presentScore_answers hw hr hL hM hm hb hc, ?_, hweights, h4⟩
  exact presentLinks_nonneg hKw hKr hKL hKM hKm hb hc

/-- **Exactly one whole behaviour follows a team rule whose references read the present choice.**
The score may have any rest `w`; all references and action values may read the present lotteries.
The ordinary `TeamRule.Ok` hypothesis is retained, but no `LaterOnly` condition is imposed. -/
theorem TeamRule.exactly_one_of_presentRefs {X : Type} [DecidableEq Rb]
    {R : TeamRule X Rb A}
    {w : (X → (Rb → A) → ℝ) → X → (Rb → A → ℝ) → Rb → A → ℝ} {b c : Rb → ℝ}
    {r m : (X → (Rb → A) → ℝ) → X → (Rb → A → ℝ) → Rb → ℝ}
    {L M : (X → (Rb → A) → ℝ) → X → (Rb → A → ℝ) → Rb → A → ℝ}
    {Kw Kr KL KM Km : (X → (Rb → A) → ℝ) → X → Rb → Rb → ℝ}
    (hR : R.Ok)
    (hscore : ∀ P s q i x, R.score P s q i x =
      presentScore (w P s) b c (r P s) (m P s) (L P s) (M P s) q i x)
    (hw : ∀ P, R.whole.Laws P → ∀ s, R.moves s →
      Answers (R.menu s) (w P s) (Kw P s))
    (hr : ∀ P, R.whole.Laws P → ∀ s, R.moves s →
      Sways (R.menu s) (fun q i _ => r P s q i) (Kr P s))
    (hL : ∀ P, R.whole.Laws P → ∀ s, R.moves s → Sways (R.menu s) (L P s) (KL P s))
    (hM : ∀ P, R.whole.Laws P → ∀ s, R.moves s → Sways (R.menu s) (M P s) (KM P s))
    (hm : ∀ P, R.whole.Laws P → ∀ s, R.moves s →
      Sways (R.menu s) (fun q i _ => m P s q i) (Km P s))
    (hKw : ∀ P, R.whole.Laws P → ∀ s, R.moves s → ∀ i j, 0 ≤ Kw P s i j)
    (hKr : ∀ P, R.whole.Laws P → ∀ s, R.moves s → ∀ i j, 0 ≤ Kr P s i j)
    (hKL : ∀ P, R.whole.Laws P → ∀ s, R.moves s → ∀ i j, 0 ≤ KL P s i j)
    (hKM : ∀ P, R.whole.Laws P → ∀ s, R.moves s → ∀ i j, 0 ≤ KM P s i j)
    (hKm : ∀ P, R.whole.Laws P → ∀ s, R.moves s → ∀ i j, 0 ≤ Km P s i j)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h4 : ∀ P, R.whole.Laws P → ∀ s, R.moves s → ∃ weights : Rb → ℝ,
      (∀ i, 0 < weights i) ∧
        ∀ i, ∑ j, presentLinks (Kw P s) (Kr P s) (KL P s) (KM P s) (Km P s) b c i j *
          weights j < 4 * weights i) :
    ∃ p, R.Follows p ∧ ∀ p', R.Follows p' → ∀ s, R.moves s → p' s = p s := by
  refine TeamRule.exactly_one_of_weak hR ?_
  intro P hP s hs
  obtain ⟨weights, hweights, h4⟩ := h4 P hP s hs
  have hA : Answers (R.menu s) (R.score P s)
      (presentLinks (Kw P s) (Kr P s) (KL P s) (KM P s) (Km P s) b c) := by
    intro q hq q' hq' i x hx y hy
    rw [hscore P s q i x, hscore P s q' i x, hscore P s q i y, hscore P s q' i y]
    exact presentScore_answers (hw P hP s hs) (hr P hP s hs) (hL P hP s hs)
      (hM P hP s hs) (hm P hP s hs) hb hc q hq q' hq' i x hx y hy
  exact ⟨presentLinks (Kw P s) (Kr P s) (KL P s) (KM P s) (Km P s) b c, weights, hA,
    presentLinks_nonneg (hKw P hP s hs) (hKr P hP s hs) (hKL P hP s hs)
      (hKM P hP s hs) (hKm P hP s hs) hb hc, hweights, h4⟩

end SafeAgents.Constrained
