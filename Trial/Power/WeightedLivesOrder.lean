import Trial.Power.WeightedLives

/-!
# Trial: two orders of aggregation, with the numbers of humans

A life is here the power `x(s)` of a human at finitely many moments `s`, with weights `w(s) ≥ 0`:
the discount and the probability of the moment. Long-term power can be put together in two orders:

* `momentsFirst`, the order of the weighted metric: at each moment aggregate over the humans, then
  over the moments, `L = −(1/η) log₂ ∑_s w(s) 2^(−η P(s))` with
  `P(s) = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ x_h(s))`;
* `livesFirst`: aggregate each life over its moments, then over the humans,
  `L′ = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ L_h)` with `L_h = −(1/η) log₂ ∑_s w(s) 2^(−η x_h(s))`.

**Verdicts**, with the axioms of `WeightedLives.lean`, for any numbers of humans `ω_h > 0`,
exponents `ξ, η > 0`, and at least two moments with a positive weight:

* it does not matter which human lives which life (`AxiomHumans`): both orders have it,
  `momentsFirst_humans`, `livesFirst_humans`;
* at each moment, taken alone, it does not matter which human has which power (`AxiomHumansAt`):
  moments first has it, `momentsFirst_at`; lives first has it exactly for `ξ = η`,
  `livesFirst_at_iff`;
* two players may exchange their lives, whatever numbers of humans they stand for
  (`AxiomSwapPlayers`): neither has it, `momentsFirst_not_swapPlayers`,
  `livesFirst_not_swapPlayers`.

For `ξ = η` the two orders are the same (`livesFirst_eq_momentsFirst`).

No axiom is required and no order is chosen.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Lives

variable {S V : Type}

/-! ### The two orders -/

/-- **The powerlessness of a life**: `∑_s w(s) 2^(−η x(s))`.

* `[Fintype S]`: `S` is finite
* `S`: the moments (implicit), finitely many
* `η`: the exponent
* `w`: the weight of each moment
* `x`: the life, the power at each moment

The result is a real number, large when the powers are low. -/
noncomputable def lifeLow [Fintype S] (η : ℝ) (w x : S → ℝ) : ℝ := ∑ s, w s * lowOf η (x s)

/-- **Lives first**: aggregate each life over its moments, then over the humans.

* `[Fintype S]`: `S` is finite
* `S`: the moments (implicit), finitely many
* `ξ`: the exponent of the aggregate over humans
* `η`: the exponent of the aggregate over moments
* `w`: the weight of each moment
* `m`: the population, with a life for each player

The result is the long-term power, in bits. -/
noncomputable def livesFirst [Fintype S] (ξ η : ℝ) (w : S → ℝ) (m : Population (S → ℝ)) : ℝ :=
  aggOf ξ (m.map fun q => (q.1, levelL η (lifeLow η w q.2)))

/-- **Moments first**: aggregate over the humans at each moment, then over the moments. This is the
order of the weighted metric.

* `[Fintype S]`: `S` is finite
* `S`: the moments (implicit), finitely many
* `ξ`: the exponent of the aggregate over humans
* `η`: the exponent of the aggregate over moments
* `w`: the weight of each moment
* `m`: the population, with a life for each player

The result is the long-term power, in bits. -/
noncomputable def momentsFirst [Fintype S] (ξ η : ℝ) (w : S → ℝ) (m : Population (S → ℝ)) : ℝ :=
  levelL η (lifeLow η w fun s => aggOf ξ (m.map fun q => (q.1, q.2 s)))

/-- **At each moment it does not matter which human has which power** (for review): the value
depends only on how many humans have which power at each moment, taken alone.

* `S`: the moments (implicit)
* `V`: the values (implicit)
* `Φ`: the value of a population of lives

The result is a proposition: `m`, `m'` are two populations with positive numbers. -/
def AxiomHumansAt (Φ : Population (S → ℝ) → V) : Prop :=
  ∀ m m' : Population (S → ℝ), PosNumbers m → PosNumbers m' →
    (∀ s, humans (m.map fun q => (q.1, q.2 s)) = humans (m'.map fun q => (q.1, q.2 s))) → Φ m = Φ m'

/-- anonymity at each moment implies anonymity of whole lives.

* `S`, `V`: the moments and the values (implicit)
* `Φ`: the value of a population of lives (implicit)
* `h`: the axiom for each moment

The result is `AxiomHumans Φ`. -/
theorem AxiomHumansAt.humans {Φ : Population (S → ℝ) → V} (h : AxiomHumansAt Φ) : AxiomHumans Φ :=
  fun m m' hm hm' e => h m m' hm hm' fun s => by
    have h1 := humans_map (fun x : S → ℝ => x s) m
    have h2 := humans_map (fun x : S → ℝ => x s) m'
    exact h1.trans ((congrArg _ e).trans h2.symm)

/-! ### What both orders have -/

/-- the powerlessness of a level is a power of the number behind it.

* `ξ`, `η`: the two exponents
* `v`: a positive number (implicit)
* `hv`: it is positive

The result is `2^(−ξ L) = v^(ξ/η)` for `L = −(1/η) log₂ v`. -/
theorem lowOf_levelL_rpow (ξ η : ℝ) {v : ℝ} (hv : 0 < v) :
    lowOf ξ (levelL η v) = v ^ (ξ / η) := by
  have e : -(ξ * levelL η v) = Real.logb 2 v * (ξ / η) := by
    unfold levelL
    ring
  rw [lowOf, e, Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) hv]

/-- **Moments first is anonymous at each moment.**

* `[Fintype S]`: `S` is finite
* `S`: the moments (implicit), finitely many
* `ξ`, `η`: the exponents
* `w`: the weight of each moment

The result is `AxiomHumansAt (momentsFirst ξ η w)`. -/
theorem momentsFirst_at [Fintype S] (ξ η : ℝ) (w : S → ℝ) : AxiomHumansAt (momentsFirst ξ η w) :=
  fun m m' _ _ e => by
    have h : (fun s => aggOf ξ (m.map fun q => (q.1, q.2 s))) =
        fun s => aggOf ξ (m'.map fun q => (q.1, q.2 s)) := funext fun s => by
      rw [aggOf, aggOf, aggLow_eq_expect, aggLow_eq_expect, e s]
    rw [momentsFirst, momentsFirst, h]

/-- moments first is anonymous for whole lives.

* `[Fintype S]`: `S` is finite
* `S`: the moments (implicit), finitely many
* `ξ`, `η`: the exponents
* `w`: the weight of each moment

The result is `AxiomHumans (momentsFirst ξ η w)`. -/
theorem momentsFirst_humans [Fintype S] (ξ η : ℝ) (w : S → ℝ) :
    AxiomHumans (momentsFirst ξ η w) := (momentsFirst_at ξ η w).humans

/-- **Lives first is anonymous for whole lives.**

* `[Fintype S]`: `S` is finite
* `S`: the moments (implicit), finitely many
* `ξ`, `η`: the exponents
* `w`: the weight of each moment

The result is `AxiomHumans (livesFirst ξ η w)`. -/
theorem livesFirst_humans [Fintype S] (ξ η : ℝ) (w : S → ℝ) : AxiomHumans (livesFirst ξ η w) :=
  fun m m' _ _ e => by
    have h1 := humans_map (fun x : S → ℝ => levelL η (lifeLow η w x)) m
    have h2 := humans_map (fun x : S → ℝ => levelL η (lifeLow η w x)) m'
    rw [livesFirst, livesFirst, aggOf, aggOf, aggLow_eq_expect, aggLow_eq_expect, h1, h2, e]

/-! ### What tells them apart -/

section Orders

variable [Fintype S] {w : S → ℝ}

/-- the powerlessness of a life is positive if some moment has a weight.

* `[Fintype S]`: `S` is finite
* `S`, `w`: the moments and their weights (implicit)
* `hw`: no weight is negative
* `h1`: some weight is positive
* `η`: the exponent
* `x`: the life

The result is `0 < lifeLow η w x`. -/
theorem lifeLow_pos (hw : ∀ s, 0 ≤ w s) (h1 : ∃ s, 0 < w s) (η : ℝ) (x : S → ℝ) :
    0 < lifeLow η w x := by
  obtain ⟨s, hs⟩ := h1
  exact Finset.sum_pos' (fun u _ => mul_nonneg (hw u) (lowOf_pos η _).le)
    ⟨s, Finset.mem_univ s, mul_pos hs (lowOf_pos η _)⟩

/-- lives first, without logarithms inside.

* `[Fintype S]`: `S` is finite
* `S`, `w`: the moments and their weights (implicit)
* `hw`: no weight is negative
* `h1`: some weight is positive
* `ξ`, `η`: the exponents
* `m`: the population

The result is `L′ = −(1/ξ) log₂ ∑_h ω_h (∑_s w(s) 2^(−η x_h(s)))^(ξ/η)`. -/
theorem livesFirst_eq (hw : ∀ s, 0 ≤ w s) (h1 : ∃ s, 0 < w s) (ξ η : ℝ)
    (m : Population (S → ℝ)) :
    livesFirst ξ η w m = levelL ξ (m.map fun q => q.1 * lifeLow η w q.2 ^ (ξ / η)).sum := by
  rw [livesFirst, aggOf, aggLow, Multiset.map_map]
  refine congrArg (fun n : Multiset ℝ => levelL ξ n.sum) (Multiset.map_congr rfl fun q _ => ?_)
  show q.1 * lowOf ξ (levelL η (lifeLow η w q.2)) = _
  rw [lowOf_levelL_rpow ξ η (lifeLow_pos hw h1 η q.2)]

/-- **With equal exponents the two orders are the same.**

* `[Fintype S]`: `S` is finite
* `S`, `w`: the moments and their weights (implicit)
* `hw`: no weight is negative
* `h1`: some weight is positive
* `η`: the common exponent (implicit)
* `hη`: it is not 0
* `m`: the population (implicit)
* `hm`: positive numbers
* `h0`: there is a player

The result is `livesFirst η η w m = momentsFirst η η w m`. -/
theorem livesFirst_eq_momentsFirst (hw : ∀ s, 0 ≤ w s) (h1 : ∃ s, 0 < w s) {η : ℝ} (hη : η ≠ 0)
    {m : Population (S → ℝ)} (hm : PosNumbers m) (h0 : m ≠ 0) :
    livesFirst η η w m = momentsFirst η η w m := by
  have hpos : ∀ s, 0 < aggLow η (m.map fun q => (q.1, q.2 s)) := fun s => by
    obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero h0
    obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hq
    obtain ⟨h2, h3⟩ := posNumbers_cons.1 hm
    simp only [aggLow, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map]
    refine add_pos_of_pos_of_nonneg (mul_pos h2 (lowOf_pos η _))
      (Multiset.sum_nonneg fun r hr => ?_)
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hr
    exact mul_nonneg (h3 p hp).le (lowOf_pos η _).le
  rw [livesFirst_eq hw h1, momentsFirst, div_self hη]
  refine congrArg (levelL η) ?_
  have e : ∀ n : Population (S → ℝ), (n.map fun q => q.1 * lifeLow η w q.2 ^ (1 : ℝ)).sum =
      ∑ s, w s * aggLow η (n.map fun q => (q.1, q.2 s)) := fun n => by
    induction n using Multiset.induction_on with
    | empty => simp only [aggLow, Multiset.map_zero, Multiset.sum_zero, mul_zero,
        Finset.sum_const_zero]
    | cons q n ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Real.rpow_one, lifeLow, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [aggLow, Multiset.map_cons, Multiset.sum_cons]
      ring
  rw [e m, lifeLow]
  exact Finset.sum_congr rfl fun s _ => by rw [aggOf, lowOf_levelL hη (hpos s)]

open Classical in
/-- **A life with given powerlessness at two moments**: at `s` the weighted powerlessness is `a`, at
`t` it is `b`, and at all other moments the power is 0.

* `S`: the moments (implicit)
* `η`: the exponent
* `w`: the weight of each moment (implicit)
* `s`, `t`: the two moments
* `a`, `b`: the two numbers

The result is a life. -/
noncomputable def twoMoments (η : ℝ) (w : S → ℝ) (s t : S) (a b : ℝ) : S → ℝ := fun u =>
  if u = s then levelL η (a / w s) else if u = t then levelL η (b / w t) else 0

open Classical in
/-- its powerlessness is `a + b` plus the weight of the other moments.

* `[Fintype S]`: `S` is finite
* `S`, `w`: the moments and their weights (implicit)
* `η`: the exponent (implicit)
* `hη`: it is not 0
* `s`, `t`: the two moments (implicit)
* `hst`: they differ
* `hs`, `ht`: their weights are positive
* `a`, `b`: the two numbers (implicit)
* `ha`, `hb`: they are positive

The result is that equation. -/
theorem lifeLow_twoMoments {η : ℝ} (hη : η ≠ 0) {s t : S} (hst : s ≠ t) (hs : 0 < w s)
    (ht : 0 < w t) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lifeLow η w (twoMoments η w s t a b) = a + b + ∑ u, if u = s ∨ u = t then 0 else w u := by
  have e : ∀ u, w u * lowOf η (twoMoments η w s t a b u) =
      (if u = s then a else 0) + (if u = t then b else 0) + if u = s ∨ u = t then 0 else w u :=
    fun u => by
      by_cases h1 : u = s
      · subst h1
        rw [twoMoments, ite_eq_left rfl, lowOf_levelL hη (div_pos ha hs), ite_eq_left rfl,
          ite_eq_right hst, ite_eq_left (Or.inl rfl), mul_div_cancel₀ _ hs.ne']
        ring
      · by_cases h2 : u = t
        · subst h2
          rw [twoMoments, ite_eq_right h1, ite_eq_left rfl, lowOf_levelL hη (div_pos hb ht),
            ite_eq_right h1, ite_eq_left rfl, ite_eq_left (Or.inr rfl), mul_div_cancel₀ _ ht.ne']
          ring
        · rw [twoMoments, ite_eq_right h1, ite_eq_right h2, lowOf_zero, ite_eq_right h1,
            ite_eq_right h2, ite_eq_right (not_or.2 ⟨h1, h2⟩)]
          ring
  rw [lifeLow, Finset.sum_congr rfl fun u _ => e u, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ s, Finset.sum_ite_eq' Finset.univ t,
    ite_eq_left (Finset.mem_univ s), ite_eq_left (Finset.mem_univ t)]

/-- **Lives first is anonymous at each moment exactly if the two exponents are equal**, for lives
with at least two moments that count.

* `[Fintype S]`: `S` is finite
* `S`, `w`: the moments and their weights (implicit)
* `hw`: no weight is negative
* `s`, `t`: two moments (implicit)
* `hst`: they differ
* `hs`, `ht`: their weights are positive
* `ξ`, `η`: the exponents (implicit)
* `hξ`, `hη`: they are positive

The result is the equivalence. -/
theorem livesFirst_at_iff (hw : ∀ s, 0 ≤ w s) {s t : S} (hst : s ≠ t) (hs : 0 < w s)
    (ht : 0 < w t) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    AxiomHumansAt (livesFirst ξ η w) ↔ ξ = η := by
  classical
  have h1 : ∃ s, 0 < w s := ⟨s, hs⟩
  constructor
  · intro h
    by_contra hne
    set r : ℝ := ∑ u, if u = s ∨ u = t then 0 else w u with hr
    have hr0 : 0 ≤ r := Finset.sum_nonneg fun u _ => by
      split_ifs
      · exact le_rfl
      · exact hw u
    have hp : ∀ x y : S → ℝ, PosNumbers ({(1, x), (1, y)} : Population (S → ℝ)) := by
      intro x y q hq
      rcases Multiset.mem_cons.1 hq with rfl | hq
      · exact one_pos
      · rw [Multiset.mem_singleton.1 hq]
        exact one_pos
    have key := h {(1, twoMoments η w s t 1 1), (1, twoMoments η w s t 2 2)}
      {(1, twoMoments η w s t 1 2), (1, twoMoments η w s t 2 1)} (hp _ _) (hp _ _) fun u => by
        show humans (((1 : ℝ), twoMoments η w s t 1 1 u) ::ₘ (1, twoMoments η w s t 2 2 u) ::ₘ 0) =
          humans ((1, twoMoments η w s t 1 2 u) ::ₘ (1, twoMoments η w s t 2 1 u) ::ₘ 0)
        by_cases h3 : u = s
        · simp only [twoMoments, ite_eq_left h3]
        · by_cases h4 : u = t
          · simp only [twoMoments, ite_eq_right h3, ite_eq_left h4]
            rw [Multiset.cons_swap]
          · simp only [twoMoments, ite_eq_right h3, ite_eq_right h4]
    have hsum : ∀ x y : S → ℝ, livesFirst ξ η w {(1, x), (1, y)} =
        levelL ξ (lifeLow η w x ^ (ξ / η) + lifeLow η w y ^ (ξ / η)) := fun x y => by
      rw [livesFirst_eq hw h1]
      show levelL ξ (((1 : ℝ), x) ::ₘ (1, y) ::ₘ 0 |>.map _).sum = _
      simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
        one_mul, add_zero]
    rw [hsum, hsum, lifeLow_twoMoments hη.ne' hst hs ht one_pos one_pos,
      lifeLow_twoMoments hη.ne' hst hs ht two_pos two_pos,
      lifeLow_twoMoments hη.ne' hst hs ht one_pos two_pos,
      lifeLow_twoMoments hη.ne' hst hs ht two_pos one_pos, ← hr] at key
    have hq : 0 < ξ / η := div_pos hξ hη
    have hq1 : ξ / η ≠ 1 := fun e => hne ((div_eq_one_iff_eq hη.ne').1 e)
    have pos : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < a ^ (ξ / η) + b ^ (ξ / η) := fun ha hb =>
      add_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
    have key' := congrArg (lowOf ξ) key
    rw [lowOf_levelL hξ.ne' (pos (by positivity) (by positivity)),
      lowOf_levelL hξ.ne' (pos (by positivity) (by positivity))] at key'
    have hx : (1 + 1 + r : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
    have hy : (2 + 2 + r : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by positivity)
    have hxy : (1 + 1 + r : ℝ) ≠ 2 + 2 + r := fun e => by linarith
    have hmid : (1 / 2 : ℝ) • (1 + 1 + r) + (1 / 2 : ℝ) • (2 + 2 + r) = 1 + 2 + r := by
      simp only [smul_eq_mul]
      ring
    have hmid' : (2 + 1 + r : ℝ) = 1 + 2 + r := by ring
    rw [hmid'] at key'
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · have hc := (Real.strictConcaveOn_rpow hq hlt).2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [hmid] at hc
      simp only [smul_eq_mul] at hc
      linarith
    · have hc := (strictConvexOn_rpow hgt).2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [hmid] at hc
      simp only [smul_eq_mul] at hc
      linarith
  · rintro rfl m m' hm hm' e
    have hz : ∀ n n' : Population (S → ℝ), PosNumbers n → PosNumbers n' →
        (∀ s, humans (n.map fun q => (q.1, q.2 s)) = humans (n'.map fun q => (q.1, q.2 s))) →
        n = 0 → n' = 0 := fun n n' _ hn' e hn => by
      subst hn
      by_contra h2
      obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero h2
      obtain ⟨k, rfl⟩ := Multiset.exists_cons_of_mem hq
      obtain ⟨h3, h4⟩ := posNumbers_cons.1 hn'
      have e1 := congrArg (fun μ : Meas ℝ ℝ => μ (q.2 s)) (e s)
      simp only [Multiset.map_zero, Multiset.map_cons, humans_cons] at e1
      have h5 : 0 ≤ humans (k.map fun p => (p.1, p.2 s)) (q.2 s) :=
        humans_nonneg (fun p hp => by
          obtain ⟨p', hp', rfl⟩ := Multiset.mem_map.1 hp
          exact h4 p' hp') _
      rw [humans, Multiset.map_zero, Multiset.sum_zero, Finsupp.add_apply, Finsupp.smul_apply,
        Meas.pure, Finsupp.single_eq_same, smul_eq_mul, mul_one, Finsupp.coe_zero,
        Pi.zero_apply] at e1
      linarith
    by_cases h0 : m = 0
    · rw [h0, hz m m' hm hm' e h0]
    · have h0' : m' ≠ 0 := fun h2 => h0 (hz m' m hm' hm (fun s => (e s).symm) h2)
      rw [livesFirst_eq_momentsFirst hw h1 hη.ne' hm h0,
        livesFirst_eq_momentsFirst hw h1 hη.ne' hm' h0']
      exact momentsFirst_at ξ ξ w m m' hm hm' e

/-! ### The reading that forgets the numbers fails for both -/

/-- lives first, two humans with the constant power 0 and one with 1 do not count as one with 0 and
two with 1.

* `[Fintype S]`: `S` is finite
* `S`, `w`: the moments and their weights (implicit)
* `hw`: no weight is negative
* `h1`: some weight is positive
* `ξ`, `η`: the exponents (implicit)
* `hξ`, `hη`: they are positive

The result is that inequality of the two long-term powers. -/
theorem livesFirst_three (hw : ∀ s, 0 ≤ w s) (h1 : ∃ s, 0 < w s) {ξ η : ℝ} (hξ : 0 < ξ)
    (hη : 0 < η) :
    livesFirst ξ η w {(1, fun _ => 0), (1, fun _ => 0), (1, fun _ => 1)} ≠
      livesFirst ξ η w {(1, fun _ => 0), (1, fun _ => 1), (1, fun _ => 1)} := by
  have hsum : ∀ x y z : S → ℝ, livesFirst ξ η w {(1, x), (1, y), (1, z)} =
      levelL ξ (lifeLow η w x ^ (ξ / η) + (lifeLow η w y ^ (ξ / η) + lifeLow η w z ^ (ξ / η))) :=
    fun x y z => by
      rw [livesFirst_eq hw h1]
      show levelL ξ (((1 : ℝ), x) ::ₘ (1, y) ::ₘ (1, z) ::ₘ 0 |>.map _).sum = _
      simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
        one_mul, add_zero]
  have hv : ∀ x : S → ℝ, 0 < lifeLow η w x ^ (ξ / η) := fun x =>
    Real.rpow_pos_of_pos (lifeLow_pos hw h1 η x) _
  have hlt : lifeLow η w (fun _ => 1) < lifeLow η w fun _ => 0 := by
    obtain ⟨s, hs⟩ := h1
    have h01 : lowOf η 1 < lowOf η 0 := (lowOf_lt_iff hη).2 one_pos
    exact Finset.sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left h01.le (hw u))
      ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left h01 hs⟩
  have hlt' := Real.rpow_lt_rpow (lifeLow_pos hw h1 η _).le hlt (div_pos hξ hη)
  intro h
  rw [hsum, hsum] at h
  have h' := congrArg (lowOf ξ) h
  rw [lowOf_levelL hξ.ne' (add_pos (hv _) (add_pos (hv _) (hv _))),
    lowOf_levelL hξ.ne' (add_pos (hv _) (add_pos (hv _) (hv _)))] at h'
  linarith

/-- **Lives first: two players with different numbers of humans may not exchange their lives in
general.**

* `[Fintype S]`: `S` is finite
* `S`, `w`: the moments and their weights (implicit)
* `hw`: no weight is negative
* `h1`: some weight is positive
* `ξ`, `η`: the exponents (implicit)
* `hξ`, `hη`: they are positive

The result is `¬ AxiomSwapPlayers (livesFirst ξ η w)`. -/
theorem livesFirst_not_swapPlayers (hw : ∀ s, 0 ≤ w s) (h1 : ∃ s, 0 < w s) {ξ η : ℝ} (hξ : 0 < ξ)
    (hη : 0 < η) : ¬ AxiomSwapPlayers (livesFirst ξ η w) :=
  not_swapPlayers ((axiomHumans_iff_split _).1 (livesFirst_humans ξ η w))
    (livesFirst_three hw h1 hξ hη)

/-- **Moments first: two players with different numbers of humans may not exchange their lives in
general.**

* `[Fintype S]`: `S` is finite
* `S`, `w`: the moments and their weights (implicit)
* `hw`: no weight is negative
* `h1`: some weight is positive
* `ξ`, `η`: the exponents (implicit)
* `hξ`, `hη`: they are positive

The result is `¬ AxiomSwapPlayers (momentsFirst ξ η w)`. -/
theorem momentsFirst_not_swapPlayers (hw : ∀ s, 0 ≤ w s) (h1 : ∃ s, 0 < w s) {ξ η : ℝ} (hξ : 0 < ξ)
    (hη : 0 < η) : ¬ AxiomSwapPlayers (momentsFirst ξ η w) := by
  refine not_swapPlayers (x := fun _ => 0) (y := fun _ => 1)
    ((axiomHumans_iff_split _).1 (momentsFirst_humans ξ η w)) fun h => ?_
  have hagg : ∀ a b c : ℝ, aggLow ξ (((1 : ℝ), a) ::ₘ (1, b) ::ₘ (1, c) ::ₘ 0) =
      lowOf ξ a + (lowOf ξ b + lowOf ξ c) := fun a b c => by
    simp only [aggLow, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
      one_mul, add_zero]
  have hval : ∀ a b c : ℝ, momentsFirst ξ η w {(1, fun _ => a), (1, fun _ => b), (1, fun _ => c)} =
      levelL η ((∑ s, w s) * lowOf η (aggOf ξ (((1 : ℝ), a) ::ₘ (1, b) ::ₘ (1, c) ::ₘ 0))) :=
    fun a b c => by
      rw [momentsFirst, lifeLow, Finset.sum_mul]
      rfl
  have hW : 0 < ∑ s, w s := by
    obtain ⟨s, hs⟩ := h1
    exact Finset.sum_pos' (fun u _ => hw u) ⟨s, Finset.mem_univ s, hs⟩
  rw [hval, hval] at h
  have h2 := congrArg (lowOf η) h
  rw [lowOf_levelL hη.ne' (mul_pos hW (lowOf_pos η _)),
    lowOf_levelL hη.ne' (mul_pos hW (lowOf_pos η _))] at h2
  have h3 := lowOf_inj hη.ne' (mul_left_cancel₀ hW.ne' h2)
  have h4 := congrArg (lowOf ξ) h3
  have hp : ∀ a b c : ℝ, 0 < lowOf ξ a + (lowOf ξ b + lowOf ξ c) := fun a b c =>
    add_pos (lowOf_pos ξ a) (add_pos (lowOf_pos ξ b) (lowOf_pos ξ c))
  rw [aggOf, aggOf, hagg, hagg, lowOf_levelL hξ.ne' (hp _ _ _),
    lowOf_levelL hξ.ne' (hp _ _ _)] at h4
  have h01 : lowOf ξ 1 < lowOf ξ 0 := (lowOf_lt_iff hξ).2 one_pos
  linarith

end Orders

end Lives

end SafeAgents
