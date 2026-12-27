import Trial.Power.DecisionNamesForms

/-!
# Certainty equivalents, if a better law need not have a higher one

`certEquiv_iff` (`SafeAgents/Power/CertEquiv.lean`) characterises the numbers that can stand for a
law of long-term power: a sure value is its own equivalent (M1), raising a value on a part of the
law raises the equivalent (M2), a part can be replaced by a law that is as good (M3), and a common
shift shifts the equivalent (M4). They are `−(1/λ) log₂ E 2^(−λL)`, with the mean for `λ = 0`.

Here (M2) is weakened (`AxiomM2Weak`): raising a value on a part never lowers the equivalent.

* **`certEquiv_closed_iff`**: then exactly two more numbers can stand for a law: the least value
  that has a positive probability, and the greatest one. They are the cases `λ = ∞` and `λ = −∞`. So
  a number that is not one of these two answers to every improvement of a part of the law.

**The proof.** Let `F(κ; x, c)` be the equivalent of the law that gives `x` with the chance `κ` and
`c < x` otherwise.

1. If `F(κ; x, c) = c` for one such law, then (M3), read in both directions, gives it for all
   chances below 1, and with (M4) for all distances: the lot with `c + 2d` and `c + d`, half and
   half, on a part of `c`, is worth `c`, and it is better than one with `c + 2d` on half of this
   part. By (M3) again every law is worth its least value. Likewise at the upper end.
2. Otherwise `c < F(κ; x, c) < x` always. Let `low(d)` be the worth of a tiny chance of `d`, the
   greatest lower bound of `F(κ; d, 0)`. It vanishes for small `d`. On a tiny part of 0, let `a` and
   `b > a` have the chances `1 − s` and `s`. The value of this part, some `w(s)` between `a` and
   `b`, depends on `s`, but `low(w(s))` does not: a smaller part with more of `b` in it has no more
   of `b` than the greater one and less of `a`. So `low` is constant near every point, and it
   vanishes. The same holds at the upper end. From this (M2) follows, and `certEquiv_iff` applies.

* `ends_not_strict`: neither of the two is a member of the family. They are its limits
  (`Trial/Power/CertEquivOrder.lean`).
* **`weakCertRule_iff`**: the decision rules that read each law through such an equivalent are
  `π(a) ∝ 2^(β m(a))` with `β ≥ 0`, under the same axioms at sure values as before.

New definitions: `AxiomM2Weak`, `IsWeakCertEquiv`; for the proofs `twoValues`, `lowWorth`,
`mirrored`.
-/

namespace SafeAgents

open Set

/-! ### The weaker axiom -/

/-- **(M2) weakened**: if a part of the law with the weight `α ∈ (0, 1)` is a sure value, raising
that value does not lower the equivalent.

* `m`: the certainty equivalent

The result is that proposition; `ρ` is the rest of the law, `x < y` are the two values. -/
def AxiomM2Weak (m : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ ρ : Meas ℝ ℝ, ρ.IsProb → ∀ x y : ℝ, x < y → ∀ α ∈ Ioo (0 : ℝ) 1,
    m (α • Meas.pure x + (1 - α) • ρ) ≤ m (α • Meas.pure y + (1 - α) • ρ)

/-- A certainty equivalent in the sense of (M1), the weakened (M2), (M3) and (M4).

* `m`: a function of laws of `L`

The result is the conjunction. -/
structure IsWeakCertEquiv (m : Meas ℝ ℝ → ℝ) : Prop where
  /-- (M1): a sure value is its own equivalent. -/
  sure : AxiomM1 m
  /-- (M2), weakened: raising the value on a part does not lower the equivalent. -/
  mono : AxiomM2Weak m
  /-- (M3): a part can be replaced by a law that is as good. -/
  subst : AxiomM3 m
  /-- (M4): a shift of `L` shifts the equivalent. -/
  shift : AxiomM4 m

/-! ### Laws with two values -/

/-- **The equivalent of a law with two values.**

* `m`: the certainty equivalent
* `κ`, `x`: the chance of the first value, and this value
* `c`: the other value

The result is the equivalent. -/
noncomputable def twoValues (m : Meas ℝ ℝ → ℝ) (κ x c : ℝ) : ℝ :=
  m (κ • Meas.pure x + (1 - κ) • Meas.pure c)

/-- The two values can be named in the other order.

* `m`, `κ`, `x`, `c`: as in `twoValues`

The result is an equality. -/
theorem twoValues_swap (m : Meas ℝ ℝ → ℝ) (κ x c : ℝ) :
    twoValues m κ x c = twoValues m (1 - κ) c x := by
  rw [twoValues, twoValues, sub_sub_cancel, add_comm]

/-- The rest of a chance is a chance.

* `κ`, `h`: a number strictly between 0 and 1 (`κ` implicit)

The result is the same for `1 − κ`. -/
theorem one_sub_mem_Ioo {κ : ℝ} (h : κ ∈ Ioo (0 : ℝ) 1) : 1 - κ ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.2 h.2, sub_lt_self _ h.1⟩

/-- The product of two chances is a chance.

* `κ`, `θ`, `h`, `h'`: two numbers strictly between 0 and 1 (`κ`, `θ` implicit)

The result is the same for the product. -/
theorem mul_mem_Ioo {κ θ : ℝ} (h : κ ∈ Ioo (0 : ℝ) 1) (h' : θ ∈ Ioo (0 : ℝ) 1) :
    κ * θ ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos h.1 h'.1, (mul_lt_mul_of_pos_right h.2 h'.1).trans (by rw [one_mul]; exact h'.2)⟩

namespace IsWeakCertEquiv

variable {m : Meas ℝ ℝ → ℝ}

/-- **Each part of a mixture can be replaced by its equivalent.**

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `ℓ`, `ρ`, `hℓ`, `hρ`: two laws (implicit)
* `κ`, `hκ`: the weight of the first (`κ` implicit)

The result is an equality. -/
theorem replace (h : IsWeakCertEquiv m) {ℓ ρ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) (hρ : ρ.IsProb) {κ : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) 1) : m (κ • ℓ + (1 - κ) • ρ) = twoValues m κ (m ℓ) (m ρ) := by
  have h1 := h.subst ℓ (Meas.pure (m ℓ)) ρ hℓ (Meas.isProb_pure _) hρ κ hκ (h.sure _).symm
  have h2 := h.subst ρ (Meas.pure (m ρ)) (Meas.pure (m ℓ)) hρ (Meas.isProb_pure _)
    (Meas.isProb_pure _) (1 - κ) (one_sub_mem_Ioo hκ) (h.sure _).symm
  rw [sub_sub_cancel] at h2
  rw [h1, add_comm, h2, add_comm]
  rfl

/-- Higher values do not lower the equivalent.

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `κ`, `hκ`: the chance (`κ` implicit)
* `x`, `x'`, `c`, `c'`, `hx`, `hc`: two values, and two that are at least as high (the first four
  implicit)

The result is an inequality. -/
theorem two_mono (h : IsWeakCertEquiv m) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) {x x' c c' : ℝ}
    (hx : x ≤ x') (hc : c ≤ c') : twoValues m κ x c ≤ twoValues m κ x' c' := by
  have key : ∀ {κ : ℝ}, κ ∈ Ioo (0 : ℝ) 1 → ∀ {x x' : ℝ} (c : ℝ), x ≤ x' →
      twoValues m κ x c ≤ twoValues m κ x' c := fun {κ} hκ {x x'} c hx => by
    rcases hx.eq_or_lt with rfl | hx
    · exact le_rfl
    · exact h.mono _ (Meas.isProb_pure c) x x' hx κ hκ
  refine (key hκ c hx).trans ?_
  rw [twoValues_swap m κ x' c, twoValues_swap m κ x' c']
  exact key (one_sub_mem_Ioo hκ) x' hc

/-- Two equal values are a sure value.

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `κ`, `x`: the chance and the value

The result is an equality. -/
theorem two_self (h : IsWeakCertEquiv m) (κ x : ℝ) : twoValues m κ x x = x := by
  rw [twoValues, ← add_smul, add_sub_cancel, one_smul]
  exact h.sure x

/-- The equivalent lies between the two values.

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `κ`, `hκ`: the chance (`κ` implicit)
* `x`, `c`, `hc`: two values with `c ≤ x` (the first two implicit)

The result is two inequalities. -/
theorem two_mem (h : IsWeakCertEquiv m) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) {x c : ℝ} (hc : c ≤ x) :
    c ≤ twoValues m κ x c ∧ twoValues m κ x c ≤ x :=
  ⟨(h.two_self κ c).symm.le.trans (h.two_mono hκ hc le_rfl),
    (h.two_mono hκ le_rfl hc).trans (h.two_self κ x).le⟩

/-- A common shift of the two values shifts the equivalent.

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `κ`, `hκ`: the chance (`κ` implicit)
* `x`, `c`, `t`: the values and the shift

The result is an equality. -/
theorem two_shift (h : IsWeakCertEquiv m) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (x c t : ℝ) :
    twoValues m κ (x + t) (c + t) = twoValues m κ x c + t := by
  rw [twoValues, twoValues, ← h.shift _ (isProb_mix (Meas.isProb_pure x) (Meas.isProb_pure c)
    ⟨hκ.1.le, hκ.2.le⟩) t]
  simp only [Meas.map, Meas.pure, Finsupp.mapDomain_add, Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single]

/-- Only the distance of the two values counts, up to the shift.

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `κ`, `hκ`: the chance (`κ` implicit)
* `x`, `c`: the values

The result is an equality. -/
theorem two_eq (h : IsWeakCertEquiv m) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (x c : ℝ) :
    twoValues m κ x c = twoValues m κ (x - c) 0 + c := by
  rw [← h.two_shift hκ, sub_add_cancel, zero_add]

/-- **A chance of a chance is the product.**

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `θ`, `κ`, `hθ`, `hκ`: two chances (the first two implicit)
* `x`, `c`: the values

The result is an equality. -/
theorem two_two (h : IsWeakCertEquiv m) {θ κ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hκ : κ ∈ Ioo (0 : ℝ) 1) (x c : ℝ) :
    twoValues m θ (twoValues m κ x c) c = twoValues m (θ * κ) x c := by
  have e := h.replace (isProb_mix (Meas.isProb_pure x) (Meas.isProb_pure c) ⟨hκ.1.le, hκ.2.le⟩)
    (Meas.isProb_pure c) hθ
  rw [h.sure c] at e
  refine e.symm.trans ?_
  show m _ = m _
  congr 1
  module

/-- **A chance of the greater value or else a chance of it.**

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `θ`, `κ`, `hθ`, `hκ`: two chances (the first two implicit)
* `x`, `c`: the values

The result is an equality: the greater value fails only if both chances fail. -/
theorem two_twice (h : IsWeakCertEquiv m) {θ κ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hκ : κ ∈ Ioo (0 : ℝ) 1) (x c : ℝ) :
    twoValues m θ x (twoValues m κ x c) = twoValues m (1 - (1 - θ) * (1 - κ)) x c := by
  rw [twoValues_swap m θ, twoValues_swap m κ, h.two_two (one_sub_mem_Ioo hθ) (one_sub_mem_Ioo hκ),
    twoValues_swap m _ x c, sub_sub_cancel]

/-- A greater chance of the higher value does not lower the equivalent.

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `κ`, `κ'`, `hκ`, `hκ'`, `hle`: two chances with `κ ≤ κ'` (the first two implicit)
* `x`, `c`, `hc`: two values with `c ≤ x` (the first two implicit)

The result is an inequality. -/
theorem two_chance (h : IsWeakCertEquiv m) {κ κ' : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hκ' : κ' ∈ Ioo (0 : ℝ) 1) (hle : κ ≤ κ') {x c : ℝ} (hc : c ≤ x) :
    twoValues m κ x c ≤ twoValues m κ' x c := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hθ : κ / κ' ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hκ.1 hκ'.1, (div_lt_one hκ'.1).2 hlt⟩
    have e := h.two_two hθ hκ' x c
    rw [div_mul_cancel₀ _ hκ'.1.ne'] at e
    rw [← e]
    exact (h.two_mem hθ (h.two_mem hκ' hc).1).2

/-! ### The mirror image -/

/-- The equivalent with the signs of all values changed.

* `m`: the certainty equivalent

The result is a function of laws. -/
noncomputable def _root_.SafeAgents.mirrored (m : Meas ℝ ℝ → ℝ) : Meas ℝ ℝ → ℝ := fun ℓ =>
  -m (ℓ.map fun x => -x)

/-- The mirror image of a law with two values.

* `m`: the certainty equivalent
* `κ`, `x`, `c`: as in `twoValues`

The result is an equality. -/
theorem _root_.SafeAgents.mirrored_two (m : Meas ℝ ℝ → ℝ) (κ x c : ℝ) :
    twoValues (mirrored m) κ x c = -twoValues m κ (-x) (-c) := by
  rw [twoValues, twoValues, mirrored]
  simp only [Meas.map, Meas.pure, Finsupp.mapDomain_add, Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single]

/-- **The mirror image is a weak certainty equivalent, too.**

* `m`, `h`: a weak certainty equivalent (`m` implicit)

The result is the same for `mirrored m`. -/
theorem mirror (h : IsWeakCertEquiv m) : IsWeakCertEquiv (mirrored m) := by
  have hmap : ∀ (α : ℝ) (ℓ ρ : Meas ℝ ℝ), (α • ℓ + (1 - α) • ρ).map (fun x => -x) =
      α • ℓ.map (fun x => -x) + (1 - α) • ρ.map fun x => -x := fun α ℓ ρ => by
    simp only [Meas.map, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
  have hpure : ∀ x : ℝ, (Meas.pure x : Meas ℝ ℝ).map (fun x => -x) = Meas.pure (-x) := fun x =>
    Finsupp.mapDomain_single
  refine ⟨fun x => ?_, fun ρ hρ x y hxy α hα => ?_, fun ℓ₁ ℓ₂ ρ h₁ h₂ hρ α hα e => ?_,
    fun ℓ hℓ t => ?_⟩
  · rw [mirrored, hpure, h.sure, neg_neg]
  · rw [mirrored, mirrored, hmap, hmap, hpure, hpure]
    exact neg_le_neg (h.mono _ (hρ.map _) _ _ (neg_lt_neg hxy) α hα)
  · rw [mirrored, mirrored, hmap, hmap]
    exact congrArg Neg.neg (h.subst _ _ _ (h₁.map _) (h₂.map _) (hρ.map _) α hα (neg_injective e))
  · have e : (ℓ.map fun x => x + t).map (fun x => -x) =
        (ℓ.map fun x => -x).map fun x => x + -t := by
      rw [Meas.map_map, Meas.map_map]
      congr 1
      funext x
      simp only [Function.comp_apply]
      ring
    rw [mirrored, mirrored, e, h.shift _ (hℓ.map _)]
    ring

/-! ### If one law with two values is worth no more than the lower one -/

/-- **If a chance of a higher value is worth nothing once, it always is.**

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `κ`, `hκ`, `D`, `hD`: a chance and a positive number (`κ`, `D` implicit)
* `h0`: the chance `κ` of `D` instead of 0 is worth nothing
* `κ'`, `hκ'`, `x`, `c`, `hc`: another chance, and two values with `c ≤ x` (`κ'`, `x`, `c` implicit)

The result is that the chance `κ'` of `x` instead of `c` is worth nothing. -/
theorem worthless (h : IsWeakCertEquiv m) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) {D : ℝ} (hD : 0 < D)
    (h0 : twoValues m κ D 0 = 0) {κ' : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) 1) {x c : ℝ} (hc : c ≤ x) :
    twoValues m κ' x c = c := by
  -- for all chances
  have all : ∀ {κ D : ℝ}, κ ∈ Ioo (0 : ℝ) 1 → 0 < D → twoValues m κ D 0 = 0 →
      ∀ {κ' : ℝ}, κ' ∈ Ioo (0 : ℝ) 1 → twoValues m κ' D 0 = 0 := by
    intro κ D hκ hD h0 κ' hκ'
    have hp : ∀ n : ℕ, (1 - κ) ^ (n + 1) ∈ Ioo (0 : ℝ) 1 := fun n =>
      ⟨pow_pos (one_sub_mem_Ioo hκ).1 _,
        pow_lt_one₀ (one_sub_mem_Ioo hκ).1.le (one_sub_mem_Ioo hκ).2
        n.succ_ne_zero⟩
    have hn : ∀ n : ℕ, twoValues m (1 - (1 - κ) ^ (n + 1)) D 0 = 0 := fun n => by
      induction n with
      | zero => rwa [zero_add, pow_one, sub_sub_cancel]
      | succ n ih =>
        have e := h.two_twice hκ (one_sub_mem_Ioo (hp n)) D 0
        rw [ih, h0, sub_sub_cancel, ← pow_succ'] at e
        exact e.symm
    obtain ⟨n, hlt⟩ := exists_pow_lt_of_lt_one (one_sub_mem_Ioo hκ').1 (one_sub_mem_Ioo hκ).2
    have hle : (1 - κ) ^ (n + 1) ≤ (1 - κ) ^ n :=
      pow_le_pow_of_le_one (one_sub_mem_Ioo hκ).1.le (one_sub_mem_Ioo hκ).2.le n.le_succ
    exact le_antisymm ((h.two_chance hκ' (one_sub_mem_Ioo (hp n)) (by linarith) hD.le).trans
      (hn n).le) (h.two_mem hκ' hD.le).1
  have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- twice the distance
  have twice : ∀ n : ℕ, twoValues m (1 / 2) (2 ^ n * D) 0 = 0 := fun n => by
    induction n with
    | zero => simpa using all hκ hD h0 half
    | succ n ih =>
      have hE : 0 < 2 ^ n * D := by positivity
      set E := 2 ^ n * D with hEdef
      have e1 : twoValues m (1 / 2) (2 ^ (n + 1) * D) E = E := by
        rw [h.two_eq half, show 2 ^ (n + 1) * D - E = E by rw [hEdef]; ring, ih, zero_add]
      have h2E : E ≤ 2 ^ (n + 1) * D := by rw [pow_succ]; linarith
      have e2 : twoValues m (1 / 2 * (1 / 2)) (2 ^ (n + 1) * D) 0 = 0 := by
        refine le_antisymm ?_ (h.two_mem (mul_mem_Ioo half half) (hE.le.trans h2E)).1
        rw [← h.two_two half half]
        refine (h.two_mono half (h.two_mono half le_rfl hE.le) le_rfl).trans ?_
        rw [e1, ih]
      exact all (mul_mem_Ioo half half) (hE.trans_le h2E) e2 half
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((x - c) / D) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hD] at hn
  rw [h.two_eq hκ', le_antisymm ((h.two_mono hκ' hn.le le_rfl).trans
    (all half (by positivity) (twice n) hκ').le) (h.two_mem hκ' (sub_nonneg.2 hc)).1, zero_add]

/-! ### If every law with two values is worth something strictly between them -/

/-- **What a tiny chance is worth**: the greatest lower bound of what a chance of `D` instead of 0
is worth.

* `m`: the certainty equivalent
* `D`: the value

The result is a number. -/
noncomputable def _root_.SafeAgents.lowWorth (m : Meas ℝ ℝ → ℝ) (D : ℝ) : ℝ :=
  sInf ((fun κ => twoValues m κ D 0) '' Ioo (0 : ℝ) 1)

/-- A chance is worth at least what a tiny chance is worth.

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `D`, `hD`: a value that is not negative (`D` implicit)
* `κ`, `hκ`: a chance (`κ` implicit)

The result is an inequality. -/
theorem low_le (h : IsWeakCertEquiv m) {D : ℝ} (hD : 0 ≤ D) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    lowWorth m D ≤ twoValues m κ D 0 :=
  csInf_le ⟨0, by rintro _ ⟨κ, hκ, rfl⟩; exact (h.two_mem hκ hD).1⟩ (mem_image_of_mem _ hκ)

/-- What every chance is worth at least, a tiny chance is worth.

* `m`: the certainty equivalent (implicit)
* `D`, `b`, `hb`: a value, and a lower bound for the worth of all chances (`D`, `b` implicit)

The result is an inequality. -/
theorem le_low {D b : ℝ} (hb : ∀ κ ∈ Ioo (0 : ℝ) 1, b ≤ twoValues m κ D 0) : b ≤ lowWorth m D :=
  le_csInf ⟨_, mem_image_of_mem _
      (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)⟩ (by
    rintro _ ⟨κ, hκ, rfl⟩
    exact hb κ hκ)

/-- Some chance is worth less than any number above this bound.

* `m`: the certainty equivalent (implicit)
* `D`, `b`, `hb`: a value, and a number above the worth of a tiny chance (`D`, `b` implicit)

The result is such a chance. -/
theorem exists_lt_of_low {D b : ℝ} (hb : lowWorth m D < b) :
    ∃ κ ∈ Ioo (0 : ℝ) 1, twoValues m κ D 0 < b := by
  obtain ⟨_, ⟨κ, hκ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ⟨_, mem_image_of_mem _
    (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)⟩ hb
  exact ⟨κ, hκ, hlt⟩

/-- A tiny chance of a higher value is not worth less.

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `D`, `D'`, `hD`, `hle`: two values with `0 ≤ D ≤ D'` (the first two implicit)

The result is an inequality. -/
theorem low_mono (h : IsWeakCertEquiv m) {D D' : ℝ} (hD : 0 ≤ D) (hle : D ≤ D') :
    lowWorth m D ≤ lowWorth m D' :=
  le_low fun _ hκ => (h.low_le hD hκ).trans (h.two_mono hκ hle le_rfl)

/-- **A tiny chance of a small value is worth nothing.**

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `hS`: a chance of a positive value `D` is worth less than `D`

The result is a positive bound below which the worth of a tiny chance is 0. -/
theorem low_near_zero (h : IsWeakCertEquiv m)
    (hS : ∀ D, 0 < D → ∀ κ ∈ Ioo (0 : ℝ) 1, twoValues m κ D 0 < D) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e, 0 ≤ e → e < e₀ → lowWorth m e = 0 := by
  have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have nonneg : ∀ e, 0 ≤ e → 0 ≤ lowWorth m e := fun e he => le_low fun κ hκ => (h.two_mem hκ he).1
  by_cases hz : ∃ D, 0 < D ∧ 0 < lowWorth m D
  · obtain ⟨D, hD, hpos⟩ := hz
    refine ⟨D - lowWorth m D, sub_pos.2 ((h.low_le hD.le half).trans_lt (hS D hD _ half)),
      fun e he hlt => ?_⟩
    by_contra hne
    have he' : 0 < lowWorth m e := lt_of_le_of_ne (nonneg e he) (Ne.symm hne)
    obtain ⟨κ, hκ, hv⟩ := exists_lt_of_low (m := m) (D := D)
      (b := lowWorth m D + min (lowWorth m e) (D - lowWorth m D - e))
      (lt_add_of_pos_right _ (lt_min he' (by linarith)))
    have hκ₂ : κ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hκ.1, (half_lt_self hκ.1).trans hκ.2⟩
    have hne1 : (1 - κ / 2) ≠ 0 := (one_sub_mem_Ioo hκ₂).1.ne'
    have hθ : 1 - (1 - κ) / (1 - κ / 2) ∈ Ioo (0 : ℝ) 1 := one_sub_mem_Ioo
      ⟨div_pos (one_sub_mem_Ioo hκ).1 (one_sub_mem_Ioo hκ₂).1,
        (div_lt_one (one_sub_mem_Ioo hκ₂).1).2 (by linarith [hκ.1])⟩
    have e1 := h.two_twice hθ hκ₂ D 0
    rw [sub_sub_cancel, div_mul_cancel₀ _ hne1, sub_sub_cancel, h.two_eq hθ] at e1
    have hmin1 := min_le_left (lowWorth m e) (D - lowWorth m D - e)
    have hmin2 := min_le_right (lowWorth m e) (D - lowWorth m D - e)
    have hle2 : twoValues m (κ / 2) D 0 ≤ twoValues m κ D 0 :=
      h.two_chance hκ₂ hκ (half_le_self hκ.1.le) hD.le
    have h2 : lowWorth m D ≤ twoValues m (κ / 2) D 0 := h.low_le hD.le hκ₂
    have h3 : lowWorth m e ≤
        twoValues m (1 - (1 - κ) / (1 - κ / 2)) (D - twoValues m (κ / 2) D 0) 0 :=
      (h.low_mono he (by linarith)).trans (h.low_le (by linarith) hθ)
    linarith
  · refine ⟨1, one_pos, fun e he _ => ?_⟩
    rcases he.eq_or_lt with rfl | he
    · exact le_antisymm ((h.low_le le_rfl half).trans (h.two_self _ _).le) (nonneg 0 le_rfl)
    · exact le_antisymm (not_lt.1 fun hlt => hz ⟨e, he, hlt⟩) (nonneg e he.le)

/-- **A tiny chance of a lot does not depend on the chances in the lot**, if a lot between two
positive values.

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `a`, `b`, `ha`, `hab`: two values with `0 < a < b` (the first two implicit)
* `s`, `s'`, `hs`, `hs'`: two chances of `b` instead of `a` (the first two implicit)

The result: a tiny chance of what the second lot is worth is worth no more than one of the first. -/
theorem low_lot (h : IsWeakCertEquiv m) {a b : ℝ} (ha : 0 < a) (hab : a < b) {s s' : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1) :
    lowWorth m (twoValues m s' b a) ≤ lowWorth m (twoValues m s b a) := by
  have hpos : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → 0 ≤ twoValues m s b a := fun hs =>
    ha.le.trans (h.two_mem hs hab.le).1
  rcases le_or_gt s' s with hle | hlt
  · exact h.low_mono (hpos hs') (h.two_chance hs' hs hle hab.le)
  refine le_low fun t ht => ?_
  -- a smaller part, with the same amount of `b` in it
  have hr : s / s' ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hs.1 hs'.1, (div_lt_one hs'.1).2 hlt⟩
  have ht₀ : t * (s / s') ∈ Ioo (0 : ℝ) 1 := mul_mem_Ioo ht hr
  refine (h.low_le (hpos hs') ht₀).trans ?_
  set t₀ := t * (s / s') with ht₀def
  have hts : t₀ * s' = t * s := by rw [ht₀def, mul_assoc, div_mul_cancel₀ _ hs'.1.ne']
  have hlt₀ : t₀ < t := mul_lt_of_lt_one_right ht.1 hr.2
  have hα : t - t₀ ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hlt₀, by linarith [ht.2, ht₀.1]⟩
  have hu1 : 0 < 1 - (t - t₀) := (one_sub_mem_Ioo hα).1
  have hu : t₀ / (1 - (t - t₀)) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht₀.1 hu1,
    (div_lt_one hu1).2 (by linarith [ht.2])⟩
  have hu2 : (1 - (t - t₀)) * (t₀ / (1 - (t - t₀))) = t₀ := mul_div_cancel₀ _ hu1.ne'
  set u := t₀ / (1 - (t - t₀)) with hudef
  have hlot : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
      Meas.IsProb (s • Meas.pure b + (1 - s) • Meas.pure a : Meas ℝ ℝ) := fun hs =>
    isProb_mix (Meas.isProb_pure b) (Meas.isProb_pure a) ⟨hs.1.le, hs.2.le⟩
  have h0 := Meas.isProb_pure (K := ℝ) (0 : ℝ)
  have key := h.mono (u • (s' • Meas.pure b + (1 - s') • Meas.pure a) + (1 - u) • Meas.pure 0)
    (isProb_mix (hlot hs') h0 ⟨hu.1.le, hu.2.le⟩) 0 a ha (t - t₀) hα
  have e1 := h.replace (hlot hs) h0 ht
  have e2 := h.replace (hlot hs') h0 ht₀
  rw [h.sure 0] at e1 e2
  have c1 : (t • (s • Meas.pure b + (1 - s) • Meas.pure a) + (1 - t) • Meas.pure 0 : Meas ℝ ℝ) =
      (t - t₀) • Meas.pure a + (1 - (t - t₀)) • (u • (s' • Meas.pure b + (1 - s') • Meas.pure a) +
        (1 - u) • Meas.pure 0) := by
    have k1 : (1 - (t - t₀)) * u * s' = t * s := by rw [hu2, hts]
    have k2 : t - t₀ + (1 - (t - t₀)) * u * (1 - s') = t * (1 - s) := by
      rw [hu2]; linear_combination -hts
    have k3 : (1 - (t - t₀)) * (1 - u) = 1 - t := by linear_combination -hu2
    calc (t • (s • Meas.pure b + (1 - s) • Meas.pure a) + (1 - t) • Meas.pure 0 : Meas ℝ ℝ)
        = (t * s) • Meas.pure b + (t * (1 - s)) • Meas.pure a + (1 - t) • Meas.pure 0 := by module
      _ = ((1 - (t - t₀)) * u * s') • Meas.pure b +
          (t - t₀ + (1 - (t - t₀)) * u * (1 - s')) • Meas.pure a +
            ((1 - (t - t₀)) * (1 - u)) • Meas.pure 0 := by rw [k1, k2, k3]
      _ = _ := by module
  have c2 : (t₀ • (s' • Meas.pure b + (1 - s') • Meas.pure a) + (1 - t₀) • Meas.pure 0 : Meas ℝ ℝ) =
      (t - t₀) • Meas.pure 0 + (1 - (t - t₀)) • (u • (s' • Meas.pure b + (1 - s') • Meas.pure a) +
        (1 - u) • Meas.pure 0) := by
    have k3 : t - t₀ + (1 - (t - t₀)) * (1 - u) = 1 - t₀ := by linear_combination -hu2
    calc (t₀ • (s' • Meas.pure b + (1 - s') • Meas.pure a) + (1 - t₀) • Meas.pure 0 : Meas ℝ ℝ)
        = ((1 - (t - t₀)) * u) • (s' • Meas.pure b + (1 - s') • Meas.pure a) +
          (t - t₀ + (1 - (t - t₀)) * (1 - u)) • Meas.pure 0 := by rw [hu2, k3]
      _ = _ := by module
  rw [← c1, ← c2] at key
  exact e2.symm.le.trans (key.trans e1.le)

/-- The worth of a chance in the mirror image is what the rest of the chance leaves to the full
value.

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `κ`, `hκ`: a chance (`κ` implicit)
* `D`: the value

The result is an equality. -/
theorem mirrored_zero (h : IsWeakCertEquiv m) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (D : ℝ) :
    twoValues (mirrored m) κ D 0 = D - twoValues m (1 - κ) D 0 := by
  have e := h.two_shift (one_sub_mem_Ioo hκ) 0 (-D) D
  rw [zero_add, neg_add_cancel] at e
  rw [mirrored_two, neg_zero, twoValues_swap, e]
  ring

/-- **A tiny chance is worth nothing**, if a chance of a positive value `D` is always worth
something strictly between 0 and `D`.

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `hS`: this condition
* `D`, `hD`: a positive value (`D` implicit)

The result is that the greatest lower bound of the worth of a chance of `D` is not above 0. -/
theorem low_zero (h : IsWeakCertEquiv m)
    (hS : ∀ D, 0 < D → ∀ κ ∈ Ioo (0 : ℝ) 1, 0 < twoValues m κ D 0 ∧ twoValues m κ D 0 < D) {D : ℝ}
    (hD : 0 < D) : lowWorth m D ≤ 0 := by
  obtain ⟨e₀, he₀, hz⟩ := h.low_near_zero fun D hD κ hκ => (hS D hD κ hκ).2
  obtain ⟨e₁, he₁, hz'⟩ := h.mirror.low_near_zero fun D hD κ hκ => by
    rw [h.mirrored_zero hκ]
    linarith [(hS D hD _ (one_sub_mem_Ioo hκ)).1]
  -- near every point the worth of a tiny chance is constant
  have const : ∀ {a b : ℝ}, 0 < a → a < b → b - a < min e₀ e₁ → ∀ {u u' : ℝ}, a < u → u < b →
      a < u' → u' < b → lowWorth m u' ≤ lowWorth m u := by
    intro a b ha hab hlt u u' hu _ hu' hub'
    obtain ⟨s, hs, h1⟩ := exists_lt_of_low (m := m) (D := b - a) (b := u - a)
      (by rw [hz _ (sub_pos.2 hab).le (hlt.trans_le (min_le_left _ _))]; exact sub_pos.2 hu)
    obtain ⟨κ, hκ, h2⟩ := exists_lt_of_low (m := mirrored m) (D := b - a) (b := b - u')
      (by rw [hz' _ (sub_pos.2 hab).le (hlt.trans_le (min_le_right _ _))]; exact sub_pos.2 hub')
    rw [h.mirrored_zero hκ] at h2
    have hs' := one_sub_mem_Ioo hκ
    have w1 : twoValues m s b a ≤ u := by rw [h.two_eq hs]; linarith
    have w2 : u' ≤ twoValues m (1 - κ) b a := by rw [h.two_eq hs']; linarith
    exact (h.low_mono (ha.trans hu').le w2).trans ((h.low_lot ha hab hs hs').trans
      (h.low_mono (ha.le.trans (h.two_mem hs hab.le).1) w1))
  -- small steps from `D` down to 0
  by_contra hne
  have hpos := not_le.1 hne
  obtain ⟨n, hn⟩ := exists_nat_gt (max (D / lowWorth m D) (2 * D / min e₀ e₁))
  have hn0 : (0 : ℝ) < n := (div_pos hD hpos).trans ((le_max_left _ _).trans_lt hn)
  have hmin : 0 < min e₀ e₁ := lt_min he₀ he₁
  have h1 : D / n < lowWorth m D := by
    rw [div_lt_iff₀ hn0, mul_comm, ← div_lt_iff₀ hpos]
    exact (le_max_left _ _).trans_lt hn
  have h2 : 2 * (D / n) < min e₀ e₁ := by
    rw [← mul_div_assoc, div_lt_iff₀ hn0, mul_comm (min e₀ e₁), ← div_lt_iff₀ hmin]
    exact (le_max_right _ _).trans_lt hn
  have hd : 0 < D / n := div_pos hD hn0
  set d := D / n with hddef
  have steps : ∀ k : ℕ, lowWorth m ((k + 1 : ℕ) * d) ≤ lowWorth m d := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k * d := mul_nonneg (Nat.cast_nonneg k) hd.le
      refine (const (a := (k + 1 : ℕ) * d - d / 2) (b := (k + 1 + 1 : ℕ) * d + d / 2) ?_ ?_ ?_
        (u := (k + 1 : ℕ) * d) ?_ ?_ ?_ ?_).trans ih <;> push_cast <;> linarith
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel (Nat.cast_pos.1 hn0)).symm⟩
  have hDn : ((k + 1 : ℕ) : ℝ) * d = D := by rw [hddef, mul_div_cancel₀ _ hn0.ne']
  have h3 := steps k
  rw [hDn] at h3
  have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  linarith [(h.low_le hd.le half).trans (h.two_mem half hd.le).2]

/-- **Then a higher value on a part gives a higher equivalent**, the axiom (M2).

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `hS`: a chance of a positive value `D` is always worth something strictly between 0 and `D`

The result is (M2). -/
theorem strict (h : IsWeakCertEquiv m)
    (hS : ∀ D, 0 < D → ∀ κ ∈ Ioo (0 : ℝ) 1, 0 < twoValues m κ D 0 ∧ twoValues m κ D 0 < D) :
    AxiomM2 m := by
  have hS' : ∀ {x c κ : ℝ}, c < x → κ ∈ Ioo (0 : ℝ) 1 →
      c < twoValues m κ x c ∧ twoValues m κ x c < x := fun {x c κ} hc hκ => by
    rw [h.two_eq hκ]
    constructor <;> linarith [hS _ (sub_pos.2 hc) κ hκ]
  have hSm : ∀ D, 0 < D → ∀ κ ∈ Ioo (0 : ℝ) 1, 0 < twoValues (mirrored m) κ D 0 ∧
      twoValues (mirrored m) κ D 0 < D := fun D hD κ hκ => by
    rw [h.mirrored_zero hκ]
    constructor <;> linarith [hS D hD _ (one_sub_mem_Ioo hκ)]
  -- a greater chance of the higher value is better
  have chance : ∀ {κ κ' x c : ℝ}, κ ∈ Ioo (0 : ℝ) 1 → κ' ∈ Ioo (0 : ℝ) 1 → κ < κ' → c < x →
      twoValues m κ x c < twoValues m κ' x c := fun {κ κ' x c} hκ hκ' hlt hc => by
    have hθ : κ / κ' ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hκ.1 hκ'.1, (div_lt_one hκ'.1).2 hlt⟩
    have e := h.two_two hθ hκ' x c
    rw [div_mul_cancel₀ _ hκ'.1.ne'] at e
    rw [← e]
    exact (hS' (hS' hc hκ').1 hθ).2
  intro ρ hρ x y hxy α hα
  rw [h.replace (Meas.isProb_pure x) hρ hα, h.replace (Meas.isProb_pure y) hρ hα, h.sure, h.sure]
  generalize m ρ = c
  rcases le_or_gt c x with hc | hc
  · -- the other value is below both
    have hcy := hc.trans_lt hxy
    obtain ⟨κ, hκ, hlt⟩ := exists_lt_of_low (m := mirrored m) (D := y - c) (b := y - x)
      ((h.mirror.low_zero hSm (sub_pos.2 hcy)).trans_lt (sub_pos.2 hxy))
    rw [h.mirrored_zero hκ] at hlt
    have hκ₁ := one_sub_mem_Ioo hκ
    have hx : x ≤ twoValues m (1 - κ) y c := by rw [h.two_eq hκ₁]; linarith
    refine (h.two_mono hα hx le_rfl).trans_lt ?_
    rw [h.two_two hα hκ₁]
    exact chance (mul_mem_Ioo hα hκ₁) hα (mul_lt_of_lt_one_right hα.1 hκ₁.2) hcy
  · rcases le_or_gt y c with hc' | hc'
    · -- the other value is above both
      obtain ⟨κ, hκ, hlt⟩ := exists_lt_of_low (m := m) (D := c - x) (b := y - x)
        ((h.low_zero hS (sub_pos.2 hc)).trans_lt (sub_pos.2 hxy))
      have hκ₁ := one_sub_mem_Ioo hκ
      have hy : twoValues m (1 - κ) x c ≤ y := by
        rw [twoValues_swap, sub_sub_cancel, h.two_eq hκ]
        linarith
      refine lt_of_lt_of_le ?_ (h.two_mono hα hy le_rfl)
      rw [h.two_two hα hκ₁, twoValues_swap m α, twoValues_swap m (α * (1 - κ))]
      exact chance (one_sub_mem_Ioo hα) (one_sub_mem_Ioo (mul_mem_Ioo hα hκ₁))
        (sub_lt_sub_left (mul_lt_of_lt_one_right hα.1 hκ₁.2) 1) hc
    · -- it is between them
      rw [twoValues_swap m α x c]
      exact (hS' hc (one_sub_mem_Ioo hα)).2.trans (hS' hc' hα).1

end IsWeakCertEquiv

/-! ### Laws with any number of values -/

/-- **A law with at least two values is a mixture of one of them and a law on the others.**

* `ℓ`, `hℓ`: the law (`ℓ` implicit)
* `b`, `hb`: a value with a positive probability (`b` implicit)
* `ho`: there is another one

The result is the law on the others, with the probability of `b` as the weight of `b`. -/
theorem exists_rest {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) {b : ℝ} (hb : b ∈ ℓ.support)
    (ho : ∃ a ∈ ℓ.support, a ≠ b) : ∃ ℓ' : Meas ℝ ℝ, ℓ'.IsProb ∧ ℓ'.support = ℓ.support.erase b ∧
      ℓ b ∈ Ioo (0 : ℝ) 1 ∧ ℓ = ℓ b • Meas.pure b + (1 - ℓ b) • ℓ' := by
  obtain ⟨a, ha, hab⟩ := ho
  have hb0 : 0 < ℓ b := lt_of_le_of_ne (hℓ.1 b) (Finsupp.mem_support_iff.1 hb).symm
  have ha0 : 0 < ℓ a := lt_of_le_of_ne (hℓ.1 a) (Finsupp.mem_support_iff.1 ha).symm
  have hs : ℓ = Finsupp.single b (ℓ b) + ℓ.erase b := (Finsupp.single_add_erase b ℓ).symm
  have hmass : ℓ b + Meas.mass (ℓ.erase b) = 1 := by
    have h := hℓ.2
    rw [hs, Meas.mass_eq_expect, Meas.expect_add, ← Meas.mass_eq_expect, ← Meas.mass_eq_expect] at h
    rwa [show Meas.mass (Finsupp.single b (ℓ b)) = ℓ b from Finsupp.sum_single_index rfl] at h
  have hrest : 0 < Meas.mass (ℓ.erase b) := by
    refine Finset.sum_pos' (fun x _ => ?_) ⟨a, ?_, ?_⟩
    · show 0 ≤ ℓ.erase b x
      rcases eq_or_ne x b with rfl | hx
      · rw [Finsupp.erase_same]
      · rw [Finsupp.erase_ne hx]; exact hℓ.1 x
    · rw [Finsupp.support_erase]
      exact Finset.mem_erase.2 ⟨hab, ha⟩
    · show 0 < ℓ.erase b a
      rwa [Finsupp.erase_ne hab]
  have h1 : Meas.mass (ℓ.erase b) = 1 - ℓ b := by linarith
  have h1' : 0 < 1 - ℓ b := h1 ▸ hrest
  refine ⟨(1 - ℓ b)⁻¹ • ℓ.erase b, ⟨fun x => ?_, ?_⟩, ?_, ⟨hb0, by linarith⟩, ?_⟩
  · show 0 ≤ (1 - ℓ b)⁻¹ * ℓ.erase b x
    refine mul_nonneg (inv_nonneg.2 h1'.le) ?_
    rcases eq_or_ne x b with rfl | hx
    · rw [Finsupp.erase_same]
    · rw [Finsupp.erase_ne hx]; exact hℓ.1 x
  · rw [Meas.mass_eq_expect, Meas.expect_smul, ← Meas.mass_eq_expect, h1, smul_eq_mul,
      inv_mul_cancel₀ h1'.ne']
  · rw [Finsupp.support_smul_eq (inv_ne_zero h1'.ne'), Finsupp.support_erase]
  · rw [smul_smul, mul_inv_cancel₀ h1'.ne', one_smul, Meas.pure, Finsupp.smul_single, smul_eq_mul,
      mul_one]
    exact hs

/-- The possible values of a mixture are those of its parts.

* `ℓ`, `ρ`, `hℓ`, `hρ`: two laws (the first two implicit)
* `α`, `hα`: the weight of the first (`α` implicit)
* `x`: a value

The result is an equivalence. -/
theorem mem_support_mix {ℓ ρ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) (hρ : ρ.IsProb) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    x ∈ (α • ℓ + (1 - α) • ρ).support ↔ x ∈ ℓ.support ∨ x ∈ ρ.support := by
  have h1 : 0 ≤ α * ℓ x := mul_nonneg hα.1.le (hℓ.1 x)
  have h2 : 0 ≤ (1 - α) * ρ x := mul_nonneg (one_sub_mem_Ioo hα).1.le (hρ.1 x)
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  show ¬ α * ℓ x + (1 - α) * ρ x = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg h1 h2, not_and_or, mul_eq_zero, mul_eq_zero, not_or, not_or]
  exact ⟨fun h => h.imp And.right And.right, fun h => h.imp (fun h => ⟨hα.1.ne', h⟩)
    fun h => ⟨(one_sub_mem_Ioo hα).1.ne', h⟩⟩

/-- **If a chance of a higher value is always worth nothing, a law is worth its least value.**

* `m`, `h`: a weak certainty equivalent (`m` implicit)
* `hw`: a chance `κ` of `x` instead of `c ≤ x` is worth `c`
* `ℓ`, `hℓ`: a law

The result: its equivalent is the least of the values with a positive probability. -/
theorem IsWeakCertEquiv.isLeast {m : Meas ℝ ℝ → ℝ} (h : IsWeakCertEquiv m)
    (hw : ∀ κ ∈ Ioo (0 : ℝ) 1, ∀ x c, c ≤ x → twoValues m κ x c = c) (ℓ : Meas ℝ ℝ)
    (hℓ : ℓ.IsProb) : IsLeast (ℓ.support : Set ℝ) (m ℓ) := by
  induction hn : ℓ.support.card using Nat.strong_induction_on generalizing ℓ with
  | _ n ih =>
    subst hn
    have hne : ℓ.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have h1 := hℓ.2
      rw [Finsupp.support_eq_empty.1 h0] at h1
      exact zero_ne_one h1
    set a := ℓ.support.min' hne with ha
    have hmem : a ∈ ℓ.support := Finset.min'_mem _ _
    have hle : ∀ x ∈ ℓ.support, a ≤ x := fun x hx => Finset.min'_le _ _ hx
    by_cases ho : ∃ b ∈ ℓ.support, b ≠ a
    · obtain ⟨b, hb, hba⟩ := ho
      obtain ⟨ℓ', hℓ', hs', hbI, he⟩ := exists_rest hℓ hb ⟨a, hmem, hba.symm⟩
      have h1 := ih _ (by rw [hs']; exact Finset.card_erase_lt_of_mem hb) ℓ' hℓ' rfl
      have h2 : IsLeast (ℓ'.support : Set ℝ) a := by
        rw [hs']
        exact ⟨Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hba.symm, hmem⟩), fun x hx =>
          hle x (Finset.mem_of_mem_erase (Finset.mem_coe.1 hx))⟩
      have h3 : m ℓ = a := by
        have e := h.replace (Meas.isProb_pure b) hℓ' hbI
        rw [← he, h.sure, h1.unique h2, hw _ hbI _ _ (hle b hb)] at e
        exact e
      rw [h3]
      exact ⟨hmem, hle⟩
    · have hall : ∀ b ∈ ℓ.support, b = a := fun b hb => by
        by_contra hba
        exact ho ⟨b, hb, hba⟩
      have he : ℓ = Meas.pure a := by
        ext x
        rcases eq_or_ne x a with rfl | hx
        · have h1 := hℓ.2
          rw [Meas.mass, Finsupp.sum, Finset.sum_eq_single_of_mem _ hmem fun b hb hba =>
            absurd (hall b hb) hba] at h1
          rw [h1]
          exact (Finsupp.single_eq_same).symm
        · rw [Finsupp.notMem_support_iff.1 fun hx' => hx (hall x hx')]
          exact (Finsupp.single_eq_of_ne hx).symm
      have h3 : m ℓ = a := by rw [he]; exact h.sure a
      rw [h3]
      exact ⟨hmem, hle⟩

/-- **The least possible value is a weak certainty equivalent.**

* `m`, `h`: a function that gives, for each law, the least of its values with a positive probability
  (`m` implicit)

The result is `IsWeakCertEquiv m`. -/
theorem isWeakCertEquiv_of_isLeast {m : Meas ℝ ℝ → ℝ}
    (h : ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsLeast (ℓ.support : Set ℝ) (m ℓ)) : IsWeakCertEquiv m := by
  have hp : ∀ x : ℝ, m (Meas.pure x) = x := fun x => by
    have h1 := (h _ (Meas.isProb_pure x)).1
    rw [Meas.pure, Finsupp.support_single x one_ne_zero] at h1
    exact Finset.mem_singleton.1 (Finset.mem_coe.1 h1)
  have hmem : ∀ {ℓ : Meas ℝ ℝ}, ℓ.IsProb → m ℓ ∈ ℓ.support := fun hℓ => Finset.mem_coe.1 (h _ hℓ).1
  have hle : ∀ {ℓ : Meas ℝ ℝ}, ℓ.IsProb → ∀ {x}, x ∈ ℓ.support → m ℓ ≤ x := fun hℓ x hx =>
    (h _ hℓ).2 (Finset.mem_coe.2 hx)
  have hmix : ∀ {ℓ ρ : Meas ℝ ℝ}, ℓ.IsProb → ρ.IsProb → ∀ {α : ℝ}, α ∈ Ioo (0 : ℝ) 1 →
      (α • ℓ + (1 - α) • ρ).IsProb := fun hℓ hρ _ hα => isProb_mix hℓ hρ ⟨hα.1.le, hα.2.le⟩
  -- a part that is worth no less makes the mixture worth no less
  have key : ∀ {ℓ₁ ℓ₂ ρ : Meas ℝ ℝ}, ℓ₁.IsProb → ℓ₂.IsProb → ρ.IsProb → ∀ {α : ℝ},
      α ∈ Ioo (0 : ℝ) 1 → m ℓ₁ ≤ m ℓ₂ → m (α • ℓ₁ + (1 - α) • ρ) ≤ m (α • ℓ₂ + (1 - α) • ρ) := by
    intro ℓ₁ ℓ₂ ρ h₁ h₂ hρ α hα hm
    rcases (mem_support_mix h₂ hρ hα _).1 (hmem (hmix h₂ hρ hα)) with hx | hx
    · exact (hle (hmix h₁ hρ hα) ((mem_support_mix h₁ hρ hα _).2 (Or.inl (hmem h₁)))).trans
        (hm.trans (hle h₂ hx))
    · exact hle (hmix h₁ hρ hα) ((mem_support_mix h₁ hρ hα _).2 (Or.inr hx))
  refine ⟨hp, fun ρ hρ x y hxy α hα => key (Meas.isProb_pure x) (Meas.isProb_pure y) hρ hα
    (by rw [hp, hp]; exact hxy.le), fun ℓ₁ ℓ₂ ρ h₁ h₂ hρ α hα e => le_antisymm
      (key h₁ h₂ hρ hα e.le) (key h₂ h₁ hρ hα e.ge), fun ℓ hℓ t => ?_⟩
  refine (h _ (hℓ.map _)).unique ?_
  have hs : ((ℓ.map fun x => x + t).support : Set ℝ) = (fun x => x + t) '' (ℓ.support : Set ℝ) := by
    classical
    rw [Meas.map, Finsupp.mapDomain_support_of_injective (add_left_injective t), Finset.coe_image]
  rw [hs]
  exact ⟨mem_image_of_mem _ (h ℓ hℓ).1, by
    rintro _ ⟨x, hx, rfl⟩
    exact add_le_add_left ((h ℓ hℓ).2 hx) t⟩

/-- The least value in the mirror image is the greatest value.

* `m`: a function of laws (implicit)

The result is an equivalence, for all laws at once. -/
theorem mirrored_isLeast {m : Meas ℝ ℝ → ℝ} :
    (∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsLeast (ℓ.support : Set ℝ) (mirrored m ℓ)) ↔
      ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsGreatest (ℓ.support : Set ℝ) (m ℓ) := by
  have hs : ∀ ℓ : Meas ℝ ℝ, ((ℓ.map fun x => -x).support : Set ℝ) =
      (fun x => -x) '' (ℓ.support : Set ℝ) := fun ℓ => by
    classical
    rw [Meas.map, Finsupp.mapDomain_support_of_injective neg_injective, Finset.coe_image]
  have hback : ∀ ℓ : Meas ℝ ℝ, (ℓ.map fun x => -x).map (fun x => -x) = ℓ := fun ℓ => by
    rw [Meas.map_map, show ((fun x : ℝ => -x) ∘ fun x => -x) = id from funext fun x => neg_neg x]
    exact Finsupp.mapDomain_id
  constructor
  · intro h ℓ hℓ
    have h1 := h _ (hℓ.map fun x => -x)
    rw [mirrored, hback, hs] at h1
    obtain ⟨⟨x, hx, hx'⟩, h2⟩ := h1
    refine ⟨neg_injective hx' ▸ hx, fun y hy => neg_le_neg_iff.1 (h2 (mem_image_of_mem _ hy))⟩
  · intro h ℓ hℓ
    have h1 := h _ (hℓ.map fun x => -x)
    rw [hs] at h1
    obtain ⟨⟨x, hx, hx'⟩, h2⟩ := h1
    have e : mirrored m ℓ = x := by rw [mirrored, ← hx', neg_neg]
    rw [e]
    refine ⟨hx, fun y hy => ?_⟩
    have h3 := h2 (mem_image_of_mem (fun x => -x) hy)
    rw [← hx'] at h3
    exact neg_le_neg_iff.1 h3

/-- **The certainty equivalents, if a better law need not have a higher one**: (M1), the weakened
(M2), (M3) and (M4) hold exactly for `−(1/λ) log₂ E 2^(−λL)`, with the mean for `λ = 0`, for the
least value with a positive probability (`λ = ∞`), and for the greatest one (`λ = −∞`).

* `m`: a function of laws of `L`

The result is the equivalence. -/
theorem certEquiv_closed_iff (m : Meas ℝ ℝ → ℝ) : IsWeakCertEquiv m ↔
    (∃ lam : ℝ, ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → m ℓ = certEquiv lam ℓ) ∨
      (∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsLeast (ℓ.support : Set ℝ) (m ℓ)) ∨
        ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsGreatest (ℓ.support : Set ℝ) (m ℓ) := by
  constructor
  · intro h
    by_cases hS : ∀ D, 0 < D → ∀ κ ∈ Ioo (0 : ℝ) 1,
        0 < twoValues m κ D 0 ∧ twoValues m κ D 0 < D
    · exact Or.inl ((certEquiv_iff m).1 ⟨h.sure, h.strict hS, h.subst, h.shift⟩)
    · push Not at hS
      obtain ⟨D, hD, κ, hκ, hn⟩ := hS
      obtain ⟨h0, h1⟩ := h.two_mem hκ hD.le
      rcases h0.eq_or_lt with h0 | h0
      · exact Or.inr (Or.inl (h.isLeast fun κ' hκ' x c hc => h.worthless hκ hD h0.symm hκ' hc))
      · have e : twoValues (mirrored m) (1 - κ) D 0 = 0 := by
          rw [h.mirrored_zero (one_sub_mem_Ioo hκ), sub_sub_cancel, le_antisymm h1 (hn h0),
            sub_self]
        exact Or.inr (Or.inr (mirrored_isLeast.1 (h.mirror.isLeast fun κ' hκ' x c hc =>
          h.mirror.worthless (one_sub_mem_Ioo hκ) hD e hκ' hc)))
  · rintro (h | h | h)
    · have h' := (certEquiv_iff m).2 h
      exact ⟨h'.sure, fun ρ hρ x y hxy α hα => (h'.mono ρ hρ x y hxy α hα).le, h'.subst, h'.shift⟩
    · exact isWeakCertEquiv_of_isLeast h
    · have h1 := (isWeakCertEquiv_of_isLeast (mirrored_isLeast.2 h)).mirror
      have e : mirrored (mirrored m) = m := funext fun ℓ => by
        rw [mirrored, mirrored, neg_neg, Meas.map_map,
          show ((fun x : ℝ => -x) ∘ fun x => -x) = id from funext fun x => neg_neg x]
        exact congrArg m Finsupp.mapDomain_id
      rwa [e] at h1

/-! ### The two ends of the family -/

/-- The mirror image of a member of the family is the one with the other sign.

* `lam`, `ℓ`: the number `λ` and a law

The result is an equality. -/
theorem mirrored_certEquiv (lam : ℝ) (ℓ : Meas ℝ ℝ) :
    mirrored (certEquiv lam) ℓ = certEquiv (-lam) ℓ := by
  rcases eq_or_ne lam 0 with rfl | h
  · rw [mirrored, neg_zero, certEquiv, certEquiv, ite_eq_left rfl, ite_eq_left rfl, Meas.expect_map]
    show -∑ x ∈ ℓ.support, ℓ x • -x = ∑ x ∈ ℓ.support, ℓ x • x
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [smul_neg, neg_neg]
  · rw [mirrored, certEquiv, certEquiv, ite_eq_right h, ite_eq_right (neg_ne_zero.2 h),
      Meas.expect_map, one_div_neg_eq_neg_one_div]
    simp only [mul_neg, neg_mul, neg_neg]

/-- **The two ends do not meet the strict axiom (M2)**, so they are no members of the family.

* `m`: a function of laws (implicit)
* `h`: it gives the least value of each law, or the greatest value of each law

The result is that (M2) fails. -/
theorem ends_not_strict {m : Meas ℝ ℝ → ℝ}
    (h : (∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsLeast (ℓ.support : Set ℝ) (m ℓ)) ∨
      ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsGreatest (ℓ.support : Set ℝ) (m ℓ)) : ¬ AxiomM2 m := by
  have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp := fun x => Meas.isProb_pure (K := ℝ) (x : ℝ)
  have hmix := fun x c : ℝ => isProb_mix (hp x) (hp c) ⟨half.1.le, half.2.le⟩
  have hs : ∀ x c y : ℝ, y ∈ ((1 / 2 : ℝ) • Meas.pure x + (1 - 1 / 2 : ℝ) • Meas.pure c :
      Meas ℝ ℝ).support ↔ y = x ∨ y = c := fun x c y => by
    rw [mem_support_mix (hp x) (hp c) half, Meas.pure, Meas.pure,
      Finsupp.support_single x one_ne_zero, Finsupp.support_single c one_ne_zero,
      Finset.mem_singleton, Finset.mem_singleton]
  intro hM
  rcases h with h | h
  · -- 1 or 2, instead of 0
    have h1 := hM (Meas.pure 0) (hp 0) 1 2 one_lt_two (1 / 2) half
    have e : ∀ x : ℝ, 0 ≤ x →
        m ((1 / 2 : ℝ) • Meas.pure x + (1 - 1 / 2 : ℝ) • Meas.pure 0) = 0 := fun x hx =>
      (h _ (hmix x 0)).unique ⟨Finset.mem_coe.2 ((hs x 0 0).2 (Or.inr rfl)), fun y hy => by
        rcases (hs x 0 y).1 (Finset.mem_coe.1 hy) with rfl | rfl
        · exact hx
        · exact le_rfl⟩
    rw [e 1 zero_le_one, e 2 zero_le_two] at h1
    exact lt_irrefl _ h1
  · have h1 := hM (Meas.pure 2) (hp 2) 0 1 one_pos (1 / 2) half
    have e : ∀ x : ℝ, x ≤ 2 →
        m ((1 / 2 : ℝ) • Meas.pure x + (1 - 1 / 2 : ℝ) • Meas.pure 2) = 2 := fun x hx =>
      (h _ (hmix x 2)).unique ⟨Finset.mem_coe.2 ((hs x 2 2).2 (Or.inr rfl)), fun y hy => by
        rcases (hs x 2 y).1 (Finset.mem_coe.1 hy) with rfl | rfl
        · exact hx
        · exact le_rfl⟩
    rw [e 0 zero_le_two, e 1 one_le_two] at h1
    exact lt_irrefl _ h1

/-! ### Decision rules -/

/-- **The decision rules that read each law through such an equivalent**: with at least three
actions they are `π(a) ∝ 2^(β m(a))` with some `β ≥ 0`, under the same four axioms at sure values as
in `certRule_iff_four`. By `certEquiv_closed_iff` the number `m(a)` is `m_λ(a)`, or the least or the
greatest value of long-term power that can come after `a`.

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `R`, `hR`: the rule on laws, with its laws (`R` implicit)

The result is the equivalence. -/
theorem weakCertRule_iff {A : Type} (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {R : DataRule (FinDist ℝ ℝ) A} (hR : R.IsRuleOn succLaws) :
    ((∃ m : Meas ℝ ℝ → ℝ, IsWeakCertEquiv m ∧ AxiomD1 succLaws (fun d => m d.toFinsupp) R) ∧
      AxiomD3 univ (onSure R) ∧ AxiomD4 univ (onSure R) ∧
      (∀ t : ℝ, InvariantUnder univ (fun x => x + t) (onSure R)) ∧
      AxiomD6 univ (fun x => -x) (onSure R)) ↔
      ∃ m : Meas ℝ ℝ → ℝ, IsWeakCertEquiv m ∧ ∃ β : ℝ, 0 ≤ β ∧
        SameOn succLaws R (luceRule fun d => (2 : ℝ) ^ (β * m d.toFinsupp)) := by
  have hR' := onSure_isRuleOn hR
  have hpure : ∀ {m : Meas ℝ ℝ → ℝ}, IsWeakCertEquiv m → ∀ x : ℝ,
      m (FinDist.pure x : FinDist ℝ ℝ).toFinsupp = x := fun hm x => by
    rw [FinDist.toFinsupp_pure]
    exact hm.sure x
  constructor
  · rintro ⟨⟨m, hm, h1⟩, h3, h4, h5, h6⟩
    obtain ⟨β, hβ, hB⟩ := (sureForm_iff hA hR').1
      ⟨names_of_order hA hR' h4 h6, h3, h4, h5, h6⟩
    refine ⟨m, hm, β, hβ, fun l d hd a ha => ?_⟩
    rw [h1 l d (fun b => FinDist.pure (m (d b).toFinsupp)) hd
      ⟨hd.ne_nil, hd.nodup, fun _ _ => FinDist.isProb_pure _⟩ (fun _ _ => (hpure hm _).symm) a ha]
    exact hB l _ ⟨hd.ne_nil, hd.nodup, fun _ _ => trivial⟩ a ha
  · rintro ⟨m, hm, β, hβ, hs⟩
    obtain ⟨-, h3, h4, h5, h6⟩ := (sureForm_iff hA hR').2 ⟨β, hβ, fun l x hx a ha => by
      refine (hs l _ ⟨hx.ne_nil, hx.nodup, fun _ _ => FinDist.isProb_pure _⟩ a ha).trans ?_
      show actProb (luceRule fun x => (2 : ℝ) ^ (β * x)) l
        (fun b => m (FinDist.pure (x b) : FinDist ℝ ℝ).toFinsupp) a = _
      simp only [hpure hm]⟩
    exact ⟨⟨m, hm, (axiomD1_iff_factor _ _ _).2 ⟨luceRule fun x => (2 : ℝ) ^ (β * x),
      fun l y y' h => luceRule_reads _ h, hs⟩⟩, h3, h4, h5, h6⟩

end SafeAgents
