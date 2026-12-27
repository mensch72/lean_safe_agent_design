import Trial.Rules.AppraisalVersions
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Ratings that add up, and ratings by the worst of several beliefs

An appraisal (`Appraisal.lean`) rates, before a move, a number that depends on what comes next. A
great number stands for something bad. This file has the mathematics of one such rating `N`, for
finitely many cases that can come next. A rating is *sound* if it is monotone and if a constant can
be taken out of it (`Rating.Sound`). Which sound ratings are there?

* `adds_iff`: **the rating of every sum is the sum of the ratings** if and only if the rating is the
  mean under one law, that is, under one belief about what comes next.
* `subAdds_iff`: **the rating of a sum is at most the sum of the ratings, and factors can be taken
  out**, if and only if the rating is the greatest mean over some set of laws: the worst of several
  beliefs counts.
* `superAdds_iff`: with "at least" in the place of "at most" it is the least mean over some set of
  laws: the best of several beliefs counts.

The second statement is well known for measures of risk (Artzner, Delbaen, Eber and Heath 1999), and
the third one for choice under uncertainty (Gilboa and Schmeidler 1989). The proof takes a linear
map below the rating that agrees with it at one number (the theorem of Hahn and Banach).

`AppraisalPossible.lean` applies this to the robot's contribution to harm.
-/

namespace SafeAgents.Constrained

open scoped NNReal

namespace Rating

variable {X : Type*}

/-- **A rating is sound**: it is monotone, and a constant can be taken out of it.

* `X`: the cases that can come next (implicit)
* `N`: the rating: a real number for each number that depends on the case

The result is a proposition. -/
structure Sound (N : (X → ℝ) → ℝ) : Prop where
  /-- a number that is nowhere greater has no greater rating

  * `f`, `g`: the two numbers -/
  mono : ∀ f g : X → ℝ, (∀ x, f x ≤ g x) → N f ≤ N g
  /-- if a constant is added to the number, the rating rises by this constant

  * `f`: the number
  * `c`: the constant -/
  shift : ∀ (f : X → ℝ) (c : ℝ), N (fun x => f x + c) = N f + c

/-- **The rating of a sum is the sum of the ratings.**

* `X`: the cases that can come next (implicit)
* `N`: the rating: a real number for each number that depends on the case

The result is a proposition. -/
def Adds (N : (X → ℝ) → ℝ) : Prop := ∀ f g, N (fun x => f x + g x) = N f + N g

/-- A factor that is not negative can be taken out of the rating.

* `X`: the cases that can come next (implicit)
* `N`: the rating: a real number for each number that depends on the case

The result is a proposition. -/
def Scales (N : (X → ℝ) → ℝ) : Prop := ∀ (b : ℝ≥0) f, N (fun x => (b : ℝ) * f x) = b * N f

/-- **The rating of a sum is at most the sum of the ratings.**

* `X`: the cases that can come next (implicit)
* `N`: the rating: a real number for each number that depends on the case

The result is a proposition. -/
def SubAdds (N : (X → ℝ) → ℝ) : Prop := ∀ f g, N (fun x => f x + g x) ≤ N f + N g

/-- **The rating of a sum is at least the sum of the ratings.**

* `X`: the cases that can come next (implicit)
* `N`: the rating: a real number for each number that depends on the case

The result is a proposition. -/
def SuperAdds (N : (X → ℝ) → ℝ) : Prop := ∀ f g, N f + N g ≤ N (fun x => f x + g x)

/-- The mean of a number under a law.

* `X`: the cases that can come next (implicit)
* `[Fintype X]`: finitely many cases
* `p`: the probability of each case
* `f`: the number that is rated

The result is a real number. -/
def meanBy [Fintype X] (p f : X → ℝ) : ℝ := ∑ x, p x * f x

variable [Fintype X] {N : (X → ℝ) → ℝ}

omit [Fintype X] in
/-- If a sound rating exists, something can come next.

* `X`: the cases that can come next (implicit)
* `N`: the rating: a real number for each number that depends on the case (implicit)
* `h`: the rating is sound

The result is this statement. -/
theorem Sound.nonempty (h : Sound N) : Nonempty X := by
  by_contra hX
  have e : (fun x : X => (0 : ℝ) + 1) = fun _ => 0 := funext fun x => (hX ⟨x⟩).elim
  have := h.shift (fun _ => 0) 1
  rw [e] at this
  linarith

omit [Fintype X] in
/-- A constant is rated by itself, if 0 is.

* `X`: the cases that can come next (implicit)
* `N`: the rating: a real number for each number that depends on the case (implicit)
* `h`: the rating is sound
* `h0`: 0 is rated by 0
* `c`: the constant

The result is an equation. -/
theorem Sound.const (h : Sound N) (h0 : N (fun _ => 0) = 0) (c : ℝ) : N (fun _ => c) = c := by
  have := h.shift (fun _ => 0) c
  simp only [zero_add] at this
  rw [this, h0, zero_add]

/-- A linear map that is monotone and maps the constant 1 to 1 is the mean under a law.

* `X`: the cases that can come next (implicit)
* `[Fintype X]`: finitely many cases
* `g`: the linear map
* `h1`: it is monotone
* `h2`: it maps the constant 1 to 1

The result is this law. -/
theorem law_of_linear (g : (X → ℝ) →ₗ[ℝ] ℝ) (h1 : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ g f)
    (h2 : g (fun _ => 1) = 1) : ∃ p, IsLaw p ∧ ∀ f, g f = meanBy p f := by
  classical
  have e : ∀ f, g f = meanBy (fun x => g fun j => if x = j then 1 else 0) f := fun f => by
    rw [LinearMap.pi_apply_eq_sum_univ g f]
    exact Finset.sum_congr rfl fun x _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨_, ⟨fun x => h1 _ fun j => ?_, ?_⟩, e⟩
  · split_ifs <;> norm_num
  · have := e fun _ => 1
    rw [h2] at this
    simpa [meanBy] using this.symm

/-- **The ratings that add up are the means under one law.**

* `X`: the cases that can come next (implicit)
* `[Fintype X]`: finitely many cases
* `N`: the rating: a real number for each number that depends on the case (implicit)
* `h`: the rating is sound

The result is the equivalence. -/
theorem adds_iff (h : Sound N) : Adds N ↔ ∃ p, IsLaw p ∧ ∀ f, N f = meanBy p f := by
  constructor
  · intro ha
    have h0 : N (fun _ => 0) = 0 := by
      have := ha (fun _ => 0) (fun _ => 0)
      simp only [add_zero] at this
      linarith
    let φ : (X → ℝ) →+ ℝ := ⟨⟨N, h0⟩, fun f g => ha f g⟩
    have hc : Continuous φ := by
      refine (LipschitzWith.of_le_add fun f g => ?_).continuous
      show N f ≤ N g + dist f g
      rw [← h.shift]
      refine h.mono _ _ fun x => ?_
      have := (le_abs_self _).trans (dist_le_pi_dist f g x)
      linarith
    obtain ⟨p, hp, e⟩ := law_of_linear (φ.toRealLinearMap hc).toLinearMap
      (fun f hf => by
        show 0 ≤ N f
        rw [← h0]
        exact h.mono _ _ hf) (h.const h0 1)
    exact ⟨p, hp, e⟩
  · rintro ⟨p, -, e⟩ f g
    rw [e, e, e, meanBy, meanBy, meanBy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => mul_add _ _ _

/-- For each number there is a law whose mean is the rating of this number, and whose means are
nowhere above the ratings.

* `X`: the cases that can come next (implicit)
* `[Fintype X]`: finitely many cases
* `N`: the rating: a real number for each number that depends on the case (implicit)
* `h`: the rating is sound
* `hS`: factors can be taken out of a rating
* `hA`: the rating of a sum is at most the sum of the ratings
* `f`: the number that is rated

The result is this law. -/
theorem law_below (h : Sound N) (hS : Scales N) (hA : SubAdds N) (f : X → ℝ) :
    ∃ p, IsLaw p ∧ (∀ g, meanBy p g ≤ N g) ∧ meanBy p f = N f := by
  have h0 : N (fun _ => 0) = 0 := by simpa using hS 0 fun _ => 0
  have hh : ∀ c : ℝ, 0 < c → ∀ g : X → ℝ, N (c • g) = c * N g := fun c hc g => hS ⟨c, hc.le⟩ g
  -- a linear map below `N` that agrees with it at `k`
  have key : ∀ k : X → ℝ, k ≠ 0 → ∃ g : (X → ℝ) →ₗ[ℝ] ℝ, g k = N k ∧ ∀ j, g j ≤ N j := by
    intro k hk
    obtain ⟨g, e, hg⟩ := exists_extension_of_le_sublinear
      (LinearPMap.mkSpanSingleton k (N k) hk) N hh hA fun x => by
        obtain ⟨x, hx⟩ := x
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        rw [LinearPMap.mkSpanSingleton'_apply]
        show c * N k ≤ N (c • k)
        rcases lt_trichotomy c 0 with hc | hc | hc
        · have h1 := hh (-c) (neg_pos.2 hc) k
          have h2 := hA (c • k) (-c • k)
          have h3 : (fun x => (c • k) x + (-c • k) x) = fun _ => (0 : ℝ) := by
            funext x
            simp
          rw [h3, h0, h1] at h2
          linarith
        · rw [hc, zero_mul, zero_smul]
          exact h0.ge
        · exact (hh c hc k).ge
    refine ⟨g, ?_, hg⟩
    have := e ⟨k, Submodule.mem_span_singleton_self k⟩
    rwa [LinearPMap.mkSpanSingleton_apply] at this
  obtain ⟨g, e, hg⟩ : ∃ g : (X → ℝ) →ₗ[ℝ] ℝ, g f = N f ∧ ∀ k, g k ≤ N k := by
    by_cases hf : f = 0
    · obtain ⟨x⟩ := h.nonempty
      obtain ⟨g, -, hg⟩ := key (fun _ => 1) fun h => one_ne_zero (congrFun h x)
      refine ⟨g, ?_, hg⟩
      rw [hf, map_zero]
      exact h0.symm
    · exact key f hf
  obtain ⟨p, hp, ep⟩ := law_of_linear g
    (fun k hk => by
      have h1 := hg (-k)
      have h2 : N (-k) ≤ N fun _ => 0 := h.mono _ _ fun x => neg_nonpos.2 (hk x)
      rw [map_neg] at h1
      linarith)
    (le_antisymm ((hg _).trans (h.const h0 1).le) (by
      have h1 := hg fun _ => -1
      have h2 : (fun _ : X => (-1 : ℝ)) = -fun _ => 1 := rfl
      rw [h.const h0, h2, map_neg] at h1
      linarith))
  exact ⟨p, hp, fun k => (ep k).symm.trans_le (hg k), (ep f).symm.trans e⟩

/-- **The ratings by the worst of several laws**: factors can be taken out, and the rating of a sum
is at most the sum of the ratings.

* `X`: the cases that can come next (implicit)
* `[Fintype X]`: finitely many cases
* `N`: the rating: a real number for each number that depends on the case (implicit)
* `h`: the rating is sound

The result is the equivalence. -/
theorem subAdds_iff (h : Sound N) : (Scales N ∧ SubAdds N) ↔
    ∃ P : Set (X → ℝ), (∀ p ∈ P, IsLaw p) ∧ ∀ f, IsGreatest ((fun p => meanBy p f) '' P) (N f) := by
  constructor
  · rintro ⟨hS, hA⟩
    refine ⟨{p | IsLaw p ∧ ∀ g, meanBy p g ≤ N g}, fun p hp => hp.1, fun f => ⟨?_, ?_⟩⟩
    · obtain ⟨p, h1, h2, h3⟩ := law_below h hS hA f
      exact ⟨p, ⟨h1, h2⟩, h3⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hp.2 f
  · rintro ⟨P, -, hN⟩
    constructor
    · intro b f
      obtain ⟨p, hp, e⟩ := (hN f).1
      obtain ⟨q, hq, e'⟩ := (hN fun x => (b : ℝ) * f x).1
      have hm : ∀ p : X → ℝ, meanBy p (fun x => (b : ℝ) * f x) = b * meanBy p f := fun p => by
        rw [meanBy, meanBy, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      refine le_antisymm ?_ ?_
      · rw [← e']
        show meanBy q _ ≤ _
        rw [hm]
        exact mul_le_mul_of_nonneg_left ((hN f).2 ⟨q, hq, rfl⟩) b.2
      · rw [← e]
        show _ * meanBy p f ≤ _
        rw [← hm]
        exact (hN _).2 ⟨p, hp, rfl⟩
    · intro f g
      obtain ⟨p, hp, e⟩ := (hN fun x => f x + g x).1
      rw [← e]
      have : meanBy p (fun x => f x + g x) = meanBy p f + meanBy p g := by
        rw [meanBy, meanBy, meanBy, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => mul_add _ _ _
      show meanBy p _ ≤ _
      rw [this]
      exact add_le_add ((hN f).2 ⟨p, hp, rfl⟩) ((hN g).2 ⟨p, hp, rfl⟩)

/-- **The ratings by the best of several laws**: factors can be taken out, and the rating of a sum
is at least the sum of the ratings.

* `X`: the cases that can come next (implicit)
* `[Fintype X]`: finitely many cases
* `N`: the rating: a real number for each number that depends on the case (implicit)
* `h`: the rating is sound

The result is the equivalence. -/
theorem superAdds_iff (h : Sound N) : (Scales N ∧ SuperAdds N) ↔
    ∃ P : Set (X → ℝ), (∀ p ∈ P, IsLaw p) ∧ ∀ f, IsLeast ((fun p => meanBy p f) '' P) (N f) := by
  -- the same for the negatives
  have hs : Sound fun f => -N fun x => -f x := by
    refine ⟨fun f g hfg => neg_le_neg (h.mono _ _ fun x => neg_le_neg (hfg x)), fun f c => ?_⟩
    have := h.shift (fun x => -f x) (-c)
    have e : (fun x => -(f x + c)) = fun x => -f x + -c := funext fun x => neg_add _ _
    show -N (fun x => -(f x + c)) = _
    rw [e, this]
    ring
  have e1 : (Scales N ∧ SuperAdds N) ↔
      (Scales (fun f => -N fun x => -f x) ∧ SubAdds fun f => -N fun x => -f x) := by
    refine and_congr ⟨fun hS b f => ?_, fun hS b f => ?_⟩ ⟨fun hA f g => ?_, fun hA f g => ?_⟩
    · have := hS b fun x => -f x
      show -N (fun x => -((b : ℝ) * f x)) = b * -N fun x => -f x
      rw [mul_neg, ← this]
      exact congrArg (fun k => -N k) (funext fun x => by ring)
    · have := hS b fun x => -f x
      simp only [neg_neg, mul_neg] at this
      exact neg_injective this
    · have := hA (fun x => -f x) fun x => -g x
      show -N (fun x => -(f x + g x)) ≤ (-N fun x => -f x) + -N fun x => -g x
      have e : (fun x => -(f x + g x)) = fun x => -f x + -g x := funext fun x => neg_add _ _
      rw [e]
      linarith
    · have := hA (fun x => -f x) fun x => -g x
      simp only [neg_add_rev, neg_neg] at this
      have e : (fun x => f x + g x) = fun x => g x + f x := funext fun x => add_comm _ _
      rw [e]
      linarith
  rw [e1, subAdds_iff hs]
  have hm : ∀ p f : X → ℝ, meanBy p (fun x => -f x) = -meanBy p f := fun p f => by
    rw [meanBy, meanBy, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => mul_neg _ _
  refine exists_congr fun P => and_congr_right fun _ => ⟨fun hP f => ?_, fun hP f => ?_⟩
  · obtain ⟨⟨p, hp, e⟩, h2⟩ := hP fun x => -f x
    simp only [neg_neg] at e h2
    refine ⟨⟨p, hp, ?_⟩, ?_⟩
    · have : meanBy p (fun x => -f x) = -N f := e
      rw [hm] at this
      exact neg_injective this
    · rintro _ ⟨q, hq, rfl⟩
      have : meanBy q (fun x => -f x) ≤ -N f := h2 ⟨q, hq, rfl⟩
      rw [hm] at this
      exact neg_le_neg_iff.1 this
  · obtain ⟨⟨p, hp, e⟩, h2⟩ := hP fun x => -f x
    refine ⟨⟨p, hp, ?_⟩, ?_⟩
    · show meanBy p f = _
      rw [← e]
      show _ = -meanBy p fun x => -f x
      rw [hm, neg_neg]
    · rintro _ ⟨q, hq, rfl⟩
      have : N (fun x => -f x) ≤ meanBy q fun x => -f x := h2 ⟨q, hq, rfl⟩
      rw [hm] at this
      show meanBy q f ≤ _
      linarith

end Rating

end SafeAgents.Constrained
