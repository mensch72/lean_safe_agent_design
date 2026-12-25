import Trial.Power.WholeLowRivals

/-!
# Trial: a share of the expectation and a share of the largest value

A device for `WholeLowWorstRule.lean`, where rules for long-term power give extra weight to the
worst branch. For a law with finitely many outcomes:

* `topOf`: the largest value of a function over the outcomes that occur (`topOf_isGreatest`,
  `topOf_bind`)
* `meanTop θ`: the share `θ` of the expectation plus the share `1 − θ` of the largest value, with
  its behaviour at sure outcomes, images, affine functions and mixtures of two outcomes
* `mem_support_map`, `mem_support_bind`: what occurs in an image, and in two steps in a row, when no
  weight is negative

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

/-! ### Supports of images and mixtures -/

/-- the image of an outcome that occurs, occurs.

* `α`, `β`: the outcomes (implicit)
* `d`: the law (implicit)
* `hd`: its weights are not negative
* `a`: an outcome (implicit)
* `ha`: it is in the support
* `f`: the map

The result is `f a ∈ (Meas.map f d).support`. -/
theorem mem_support_map {α β : Type} {d : Meas ℝ α} (hd : Meas.NonNeg d) {a : α}
    (ha : a ∈ d.support) (f : α → β) : f a ∈ (Meas.map f d).support := by
  classical
  by_contra hcon
  have h0 : Meas.expect (Meas.map f d) (fun b => if b = f a then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun b hb => by
      have hne : b ≠ f a := fun e => hcon (e ▸ hb)
      simp only [ite_eq_right hne, smul_zero]
  rw [Meas.expect_map] at h0
  have h1 : 0 < Meas.expect d fun x => if f x = f a then (1 : ℝ) else 0 := by
    refine Finset.sum_pos' (fun x _ => mul_nonneg (hd x) (ite_nonneg zero_le_one le_rfl))
      ⟨a, ha, ?_⟩
    · simpa using lt_of_le_of_ne (hd a) (Finsupp.mem_support_iff.1 ha).symm
  exact h1.ne' h0

/-- an outcome that occurs after a first outcome that occurs, occurs in the two steps together.

* `α`, `β`: the outcomes (implicit)
* `d`: the law of the first step (implicit)
* `hd`: its weights are not negative
* `k`: the law of the second step (implicit)
* `hk`: its weights are not negative
* `a`: a first outcome (implicit)
* `ha`: it is in the support
* `b`: a second outcome (implicit)
* `hb`: it is in the support after `a`

The result is `b ∈ (Meas.bind d k).support`. -/
theorem mem_support_bind {α β : Type} {d : Meas ℝ α} (hd : Meas.NonNeg d) {k : α → Meas ℝ β}
    (hk : ∀ a ∈ d.support, Meas.NonNeg (k a)) {a : α} (ha : a ∈ d.support) {b : β}
    (hb : b ∈ (k a).support) : b ∈ (Meas.bind d k).support := by
  classical
  by_contra hcon
  have h0 : Meas.expect (Meas.bind d k) (fun c => if c = b then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun c hc => by
      have hne : c ≠ b := fun e => hcon (e ▸ hc)
      simp only [ite_eq_right hne, smul_zero]
  rw [Meas.expect_bind] at h0
  have hin : ∀ x ∈ d.support, 0 ≤ Meas.expect (k x) fun c => if c = b then (1 : ℝ) else 0 :=
    fun x hx => Finset.sum_nonneg fun c _ =>
      mul_nonneg (hk x hx c) (ite_nonneg zero_le_one le_rfl)
  have hpos : 0 < Meas.expect (k a) fun c => if c = b then (1 : ℝ) else 0 := by
    refine Finset.sum_pos' (fun c _ => mul_nonneg (hk a ha c) (ite_nonneg zero_le_one le_rfl))
      ⟨b, hb, ?_⟩
    · simpa using lt_of_le_of_ne (hk a ha b) (Finsupp.mem_support_iff.1 hb).symm
  have h1 : 0 < Meas.expect d fun x => Meas.expect (k x) fun c => if c = b then (1 : ℝ) else 0 :=
    Finset.sum_pos' (fun x hx => mul_nonneg (hd x) (hin x hx))
      ⟨a, ha, mul_pos (lt_of_le_of_ne (hd a) (Finsupp.mem_support_iff.1 ha).symm) hpos⟩
  exact h1.ne' h0

/-! ### The largest value of a law -/

/-- **The largest value of `f` over the outcomes that occur.**

* `α`: the outcomes (implicit)
* `d`: the law
* `f`: the function

The result is a real; it is attained when `d` is a probability (`topOf_isGreatest`). -/
noncomputable def topOf {α : Type} (d : Meas ℝ α) (f : α → ℝ) : ℝ := sSup (f '' d.support)

/-- the largest value is attained.

* `α`: the outcomes (implicit)
* `d`: the law (implicit)
* `hd`: it is a probability
* `f`: the function

The result is `IsGreatest (f '' d.support) (topOf d f)`. -/
theorem topOf_isGreatest {α : Type} {d : Meas ℝ α} (hd : Meas.IsProb d) (f : α → ℝ) :
    IsGreatest (f '' d.support) (topOf d f) := by
  have hfin : (f '' (d.support : Set α)).Finite := d.support.finite_toSet.image f
  have hne : (d.support : Set α).Nonempty := by
    rw [Finset.coe_nonempty, Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := hd.2
    rw [Meas.mass, Finsupp.sum, h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact ⟨(hne.image f).csSup_mem hfin, fun x hx => le_csSup hfin.bddAbove hx⟩

/-- a number that is attained and bounds all values is the largest value.

* `α`: the outcomes (implicit)
* `d`: the law (implicit)
* `hd`: it is a probability
* `f`: the function (implicit)
* `t`: the number (implicit)
* `a`: an outcome with this value (implicit)
* `ha`: it occurs
* `e`: its value is `t`
* `h`: `t` bounds the values of all outcomes that occur

The result is `topOf d f = t`. -/
theorem topOf_eq {α : Type} {d : Meas ℝ α} (hd : Meas.IsProb d) {f : α → ℝ} {t : ℝ} {a : α}
    (ha : a ∈ d.support) (e : f a = t) (h : ∀ b ∈ d.support, f b ≤ t) : topOf d f = t :=
  (topOf_isGreatest hd f).unique ⟨⟨a, ha, e⟩, fun x hx => by
    obtain ⟨b, hb, rfl⟩ := hx
    exact h b hb⟩

/-- no value exceeds the largest.

* `α`: the outcomes (implicit)
* `d`: the law (implicit)
* `hd`: it is a probability
* `f`: the function
* `a`: an outcome (implicit)
* `ha`: it occurs

The result is `f a ≤ topOf d f`. -/
theorem le_topOf {α : Type} {d : Meas ℝ α} (hd : Meas.IsProb d) (f : α → ℝ) {a : α}
    (ha : a ∈ d.support) : f a ≤ topOf d f := (topOf_isGreatest hd f).2 ⟨a, ha, rfl⟩

/-! ### A share of the expectation and a share of the largest value -/

/-- **A share `θ` of the expectation and a share `1 − θ` of the largest value.**

* `α`: the outcomes (implicit)
* `θ`: the share of the expectation
* `d`: the law
* `f`: the function

The result is `θ E f + (1 − θ) max f`. -/
noncomputable def meanTop {α : Type} (θ : ℝ) (d : Meas ℝ α) (f : α → ℝ) : ℝ :=
  θ * Meas.expect d f + (1 - θ) * topOf d f

/-- at a sure outcome it is the value there.

* `α`: the outcomes (implicit)
* `θ`: the share of the expectation
* `a`: the outcome
* `f`: the function

The result is `meanTop θ (Meas.pure a) f = f a`. -/
theorem meanTop_pure {α : Type} (θ : ℝ) (a : α) (f : α → ℝ) :
    meanTop θ (Meas.pure a) f = f a := by
  have ha : a ∈ (Meas.pure a : Meas ℝ α).support := by
    rw [Finsupp.mem_support_iff, Meas.pure, Finsupp.single_eq_same]
    exact one_ne_zero
  rw [meanTop, Meas.expect_pure, topOf_eq (Meas.isProb_pure a) ha rfl fun b hb => by
    rw [eq_of_mem_support_pure hb]]
  ring

/-- at an image it is that of the composed function.

* `α`, `β`: the outcomes (implicit)
* `θ`: the share of the expectation
* `g`: the map
* `d`: the law (implicit)
* `hd`: it is a probability
* `f`: the function

The result is `meanTop θ (Meas.map g d) f = meanTop θ d fun a => f (g a)`. -/
theorem meanTop_map {α β : Type} (θ : ℝ) (g : α → β) {d : Meas ℝ α} (hd : Meas.IsProb d)
    (f : β → ℝ) : meanTop θ (Meas.map g d) f = meanTop θ d fun a => f (g a) := by
  obtain ⟨a, ha, e⟩ := (topOf_isGreatest hd fun a => f (g a)).1
  rw [meanTop, meanTop, Meas.expect_map, topOf_eq (hd.map g) (mem_support_map hd.1 ha g) e
    fun b hb => by
      obtain ⟨c, hc, rfl⟩ := exists_of_mem_support_map hb
      exact le_topOf hd (fun a => f (g a)) hc]

/-- it reads the function at the outcomes that occur only.

* `α`: the outcomes (implicit)
* `θ`: the share of the expectation
* `d`: the law (implicit)
* `f`, `f'`: two functions (implicit)
* `h`: they agree at the outcomes that occur

The result is `meanTop θ d f = meanTop θ d f'`. -/
theorem meanTop_congr {α : Type} (θ : ℝ) {d : Meas ℝ α} {f f' : α → ℝ}
    (h : ∀ a ∈ d.support, f a = f' a) : meanTop θ d f = meanTop θ d f' := by
  have e : f '' d.support = f' '' d.support := Set.image_congr h
  rw [meanTop, meanTop, Meas.expect_congr h, topOf, topOf, e]

/-- at an affine function with a positive factor.

* `α`: the outcomes (implicit)
* `θ`: the share of the expectation
* `d`: the law (implicit)
* `hd`: it is a probability
* `B`: the factor (implicit)
* `hB`: it is positive
* `A`: the constant
* `f`: the function

The result is `meanTop θ d (A + B f) = A + B * meanTop θ d f`. -/
theorem meanTop_affine {α : Type} (θ : ℝ) {d : Meas ℝ α} (hd : Meas.IsProb d) {B : ℝ}
    (hB : 0 < B) (A : ℝ) (f : α → ℝ) :
    (meanTop θ d fun a => A + B * f a) = A + B * meanTop θ d f := by
  obtain ⟨a, ha, e⟩ := (topOf_isGreatest hd f).1
  rw [meanTop, meanTop, expect_const_add hd, topOf_eq hd ha (t := A + B * topOf d f) (by rw [e])
    fun b hb => by
      have := mul_le_mul_of_nonneg_left (le_topOf hd f hb) hB.le
      linarith]
  ring

/-- it is positive when the function is.

* `α`: the outcomes (implicit)
* `θ`: the share of the expectation (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `d`: the law (implicit)
* `hd`: it is a probability
* `f`: the function (implicit)
* `hf`: it is positive at the outcomes that occur

The result is `0 < meanTop θ d f`. -/
theorem meanTop_pos {α : Type} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {d : Meas ℝ α}
    (hd : Meas.IsProb d) {f : α → ℝ} (hf : ∀ a ∈ d.support, 0 < f a) : 0 < meanTop θ d f := by
  have e1 := expect_pos_on hd hf
  obtain ⟨a, ha, e⟩ := (topOf_isGreatest hd f).1
  have e2 : 0 < topOf d f := e ▸ hf a ha
  rcases h0.eq_or_lt with rfl | h0
  · rw [meanTop, zero_mul, zero_add, sub_zero, one_mul]
    exact e2
  · exact add_pos_of_pos_of_nonneg (mul_pos h0 e1) (mul_nonneg (sub_nonneg.2 h1) e2.le)

/-- at a mixture of two sure outcomes.

* `α`: the outcomes (implicit)
* `θ`: the share of the expectation
* `q`: the weight of the first outcome (implicit)
* `h0`, `h1`: it lies strictly between 0 and 1
* `x`, `y`: the two outcomes
* `f`: the function

The result is `θ (q f(x) + (1 − q) f(y)) + (1 − θ) max(f(x), f(y))`. -/
theorem meanTop_coin {α : Type} (θ : ℝ) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (x y : α) (f : α → ℝ) :
    meanTop θ (q • Meas.pure x + (1 - q) • Meas.pure y) f =
      θ * (q * f x + (1 - q) * f y) + (1 - θ) * max (f x) (f y) := by
  classical
  have hp : Meas.IsProb (q • Meas.pure x + (1 - q) • Meas.pure y : Meas ℝ α) :=
    isProb_mixture (Meas.isProb_pure x) (Meas.isProb_pure y) ⟨h0.le, h1.le⟩
  have hs : ∀ a b : α, 0 ≤ (Meas.pure a : Meas ℝ α) b := fun a b => (Meas.isProb_pure a).1 b
  have hone : ∀ a : α, (Meas.pure a : Meas ℝ α) a = 1 := fun a => Finsupp.single_eq_same
  have hx : x ∈ (q • Meas.pure x + (1 - q) • Meas.pure y : Meas ℝ α).support := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      hone, smul_eq_mul, smul_eq_mul]
    exact (add_pos_of_pos_of_nonneg (mul_pos h0 one_pos)
      (mul_nonneg (sub_pos.2 h1).le (hs y x))).ne'
  have hy : y ∈ (q • Meas.pure x + (1 - q) • Meas.pure y : Meas ℝ α).support := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      hone, smul_eq_mul, smul_eq_mul]
    exact (add_pos_of_nonneg_of_pos (mul_nonneg h0.le (hs x y))
      (mul_pos (sub_pos.2 h1) one_pos)).ne'
  have ht : topOf (q • Meas.pure x + (1 - q) • Meas.pure y : Meas ℝ α) f = max (f x) (f y) := by
    have hb : ∀ b ∈ (q • Meas.pure x + (1 - q) • Meas.pure y : Meas ℝ α).support,
        f b ≤ max (f x) (f y) := fun b hb => by
      rcases eq_or_eq_of_mem_support hb with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    rcases le_total (f x) (f y) with h | h
    · exact topOf_eq hp hy (max_eq_right h).symm hb
    · exact topOf_eq hp hx (max_eq_left h).symm hb
  rw [meanTop, ht, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
    Meas.expect_pure, smul_eq_mul, smul_eq_mul]

/-- the largest value over two steps is the largest over the first of the largest over the second.

* `α`, `β`: the outcomes (implicit)
* `d`: the law of the first step (implicit)
* `hd`: it is a probability
* `k`: the law of the second step (implicit)
* `hk`: it is a probability after every first outcome that occurs
* `f`: the function

The result is `topOf (Meas.bind d k) f = topOf d fun a => topOf (k a) f`. -/
theorem topOf_bind {α β : Type} {d : Meas ℝ α} (hd : Meas.IsProb d) {k : α → Meas ℝ β}
    (hk : ∀ a ∈ d.support, Meas.IsProb (k a)) (f : β → ℝ) :
    topOf (Meas.bind d k) f = topOf d fun a => topOf (k a) f := by
  obtain ⟨a, ha, e⟩ := (topOf_isGreatest hd fun a => topOf (k a) f).1
  obtain ⟨b, hb, e'⟩ := (topOf_isGreatest (hk a ha) f).1
  exact topOf_eq (hd.bind hk) (mem_support_bind hd.1 (fun a ha => (hk a ha).1) ha hb)
    (e'.trans e) fun c hc => by
      obtain ⟨a', ha', hc'⟩ := exists_of_mem_support_bind hc
      exact (le_topOf (hk a' ha') f hc').trans (le_topOf hd (fun a => topOf (k a) f) ha')

end WholeLow

end SafeAgents
