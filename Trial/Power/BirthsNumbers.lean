import Trial.Power.BirthsMeansForm
import SafeAgents.Power.WholeAggForm

/-!
# What births and deaths leave open: one function of the number of humans

The list (P1) to (P5) of the total (`SafeAgents/Power/WholeAggRule.lean`) compares groups of any
sizes in (P2). Here (P2) is asked only for groups **of the same number of humans**
(`AxiomSepEqual`); the axioms on splitting players (P1) and on a common gain (P3) stay as they are.
Then (`equalNumbers_iff`)

`Φ m = meanOf lam m + g (number of humans in m)`

for a real `lam` and a function `g`, and every such value meets the three axioms. With (P4), no
compensation, `lam = ξ > 0`, and the value can be written with a **divisor** `u` (`numbers_iff`):

`Φ m = −(1/ξ) log₂ (∑_h ω_h 2^(−ξ x_h) / u(∑_h ω_h))`.

So all that a version can still decide about births and deaths, as long as it keeps these axioms, is
by which positive number `u(N)` the sum over `N` humans is divided: `1` gives the total, `N` the
mean. What the usual axioms on births ask of `u` is in `Trial/Power/BirthsNumbersTable.lean`. The
versions with a critical level break (P3) and are characterised in
`Trial/Power/BirthsCritical.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

/-! ### The axioms -/

/-- **(P2) for equal numbers**: one and the same further player does not change the comparison of
two groups of the same number of humans. Nothing is said on groups of different sizes.

* `Φ`: the value of a group

The result is a proposition. -/
def AxiomSepEqual (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (q : ℝ × ℝ) (m m' : Multiset (ℝ × ℝ)), 0 < q.1 → 0 ≤ q.2 → IsProfile m → IsProfile m' →
    size m = size m' → (Φ (q ::ₘ m) ≤ Φ (q ::ₘ m') ↔ Φ m ≤ Φ m')

/-- **The axioms that say nothing on births and deaths**: (P1), (P3), and (P2) for equal numbers.

* `Φ`: the value of a group

The result is a proposition, the conjunction of the fields. -/
structure EqualNumbers (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop where
  /-- (P1): a player counts as two players with the same power -/
  split : AxiomSplit Φ
  /-- (P2) for groups of the same number of humans -/
  sep : AxiomSepEqual Φ
  /-- (P3): a common gain counts in full -/
  ratio : AxiomRatio Φ

/-! ### Profiles and groups -/

/-- The numbers of a profile are positive.

* `m`, `hm`: the profile

The result is `AllPos m`. -/
theorem _root_.SafeAgents.WholeAgg.IsProfile.allPos {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) :
    AllPos m := hm.weight_pos

/-- One player with a power of at least 0 is a profile.

* `N`, `hN`: its number of humans
* `x`, `hx`: its power

The result is `IsProfile {(N, x)}`. -/
theorem isProfile_one {N x : ℝ} (hN : 0 < N) (hx : 0 ≤ x) : IsProfile {(N, x)} :=
  ⟨Multiset.singleton_ne_zero _, fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hN,
    fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hx⟩

/-- A profile with one more player.

* `q`, `hq`, `hq'`: the player; the number is positive, the power at least 0
* `m`, `hm`: the profile

The result is `IsProfile (q ::ₘ m)`. -/
theorem isProfile_cons {q : ℝ × ℝ} (hq : 0 < q.1) (hq' : 0 ≤ q.2) {m : Multiset (ℝ × ℝ)}
    (hm : IsProfile m) : IsProfile (q ::ₘ m) :=
  ⟨Multiset.cons_ne_zero, Multiset.forall_mem_cons.2 ⟨hq, hm.weight_pos⟩,
    Multiset.forall_mem_cons.2 ⟨hq', hm.power_nonneg⟩⟩

/-! ### What is above the value of equally many humans without power -/

/-- **The value of a group above that of equally many humans with the power 0.**

* `Φ`: the value of a group
* `m`: the group

The result is the difference. -/
noncomputable def excess (Φ : Multiset (ℝ × ℝ) → ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  Φ m - Φ {(size m, 0)}

namespace EqualNumbers

variable {Φ : Multiset (ℝ × ℝ) → ℝ}

/-- A common gain counts in full in the excess.

* `Φ`, `h`: a value with the three axioms

The result is (P3) for the excess. -/
theorem excess_ratio (h : EqualNumbers Φ) : AxiomRatio (excess Φ) := fun c m hc hm => by
  rw [excess, excess, size_raise, h.ratio c m hc hm]
  ring

/-- **The excess, for powers of any sign, is a mean.**

* `Φ`, `h`: a value with the three axioms

The result is `IsMean`; `ext` raises all powers until none is negative and takes the amount off
again. -/
theorem isMean (h : EqualNumbers Φ) : IsMean (ext (excess Φ)) where
  one ω x hω := by
    have hx : 0 ≤ x + |x| := by linarith [neg_abs_le x]
    have p0 := isProfile_one hω le_rfl
    rw [ext_eq h.excess_ratio (Multiset.singleton_ne_zero _) (allPos_one hω x) (t := |x|)
      fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hx]
    have e := h.ratio (x + |x|) _ hx p0
    rw [raise, Multiset.map_singleton, zero_add] at e
    rw [excess, raise, Multiset.map_singleton, size_one, e]
    ring
  raise c m hne hm := ext_raise h.excess_ratio hne hm c
  split ω ω' x m hω hω' hm := by
    have p1 : AllPos ((ω + ω', x) ::ₘ m) := allPos_cons (add_pos hω hω') hm
    have p2 : AllPos ((ω, x) ::ₘ (ω', x) ::ₘ m) := allPos_cons hω (allPos_cons hω' hm)
    obtain ⟨t, ht⟩ : ∃ t, ∀ r ∈ (ω, x) ::ₘ (ω', x) ::ₘ m, 0 ≤ r.2 + t :=
      ⟨_, fun r hr => lift_spec hr⟩
    have ht' : ∀ r ∈ (ω + ω', x) ::ₘ m, 0 ≤ r.2 + t := fun r hr => by
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact ht (ω, x) (Multiset.mem_cons_self _ _)
      · exact ht r (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
    have hp := isProfile_raise Multiset.cons_ne_zero p2 ht
    rw [ext_eq h.excess_ratio Multiset.cons_ne_zero p1 ht',
      ext_eq h.excess_ratio Multiset.cons_ne_zero p2 ht]
    rw [raise_cons, raise_cons] at hp
    have es : size ((ω + ω', x + t) ::ₘ raise t m) =
        size ((ω, x + t) ::ₘ (ω', x + t) ::ₘ raise t m) := by
      rw [size_cons, size_cons, size_cons, add_assoc]
    rw [excess, excess, raise_cons, raise_cons, raise_cons, h.split ω ω' (x + t) _ hp]
    show Φ _ - Φ {(size ((ω + ω', x + t) ::ₘ raise t m), 0)} - t = _
    rw [es]
  sep q m m' hq hne hne' hm hm' e := by
    -- one amount that serves all three groups
    obtain ⟨t, ht⟩ : ∃ t, ∀ r ∈ q ::ₘ (m + m'), 0 ≤ r.2 + t := ⟨_, fun r hr => lift_spec hr⟩
    have tq : 0 ≤ q.2 + t := ht q (Multiset.mem_cons_self _ _)
    have tm : ∀ r ∈ m, 0 ≤ r.2 + t := fun r hr =>
      ht r (Multiset.mem_cons_of_mem (Multiset.mem_add.2 (Or.inl hr)))
    have tm' : ∀ r ∈ m', 0 ≤ r.2 + t := fun r hr =>
      ht r (Multiset.mem_cons_of_mem (Multiset.mem_add.2 (Or.inr hr)))
    have both : ∀ {n : Multiset (ℝ × ℝ)}, (∀ r ∈ n, 0 ≤ r.2 + t) → ∀ r ∈ q ::ₘ n, 0 ≤ r.2 + t :=
      fun {n} hn => Multiset.forall_mem_cons.2 ⟨tq, hn⟩
    have hR := h.excess_ratio
    rw [ext_eq hR Multiset.cons_ne_zero (allPos_cons hq hm) (both tm),
      ext_eq hR Multiset.cons_ne_zero (allPos_cons hq hm') (both tm'), ext_eq hR hne hm tm,
      ext_eq hR hne' hm' tm', sub_le_sub_iff_right, sub_le_sub_iff_right, excess, excess, excess,
      excess, size_raise, size_raise, size_raise, size_raise,
      show size (q ::ₘ m) = q.1 + size m from size_cons q.1 q.2 m,
      show size (q ::ₘ m') = q.1 + size m' from size_cons q.1 q.2 m', e, sub_le_sub_iff_right,
      sub_le_sub_iff_right, raise_cons, raise_cons]
    exact h.sep (q.1, q.2 + t) _ _ hq tq (isProfile_raise hne hm tm) (isProfile_raise hne' hm' tm')
      (by rw [size_raise, size_raise, e])

end EqualNumbers

/-! ### The theorem -/

/-- **What the axioms without a comparison of different numbers leave open**: a real `lam` and one
function `g` of the number of humans.

* `Φ`: a value of groups

The result is the equivalence: the three axioms hold exactly for the values that are, on every
profile, a mean `meanOf lam` plus `g` of the number of humans. -/
theorem equalNumbers_iff (Φ : Multiset (ℝ × ℝ) → ℝ) :
    EqualNumbers Φ ↔
      ∃ (lam : ℝ) (g : ℝ → ℝ), ∀ m, IsProfile m → Φ m = meanOf lam m + g (size m) := by
  constructor
  · intro h
    obtain ⟨lam, hl⟩ := isMean_form h.isMean
    refine ⟨lam, fun N => Φ {(N, 0)}, fun m hm => ?_⟩
    rw [← hl m hm.ne_zero hm.allPos, ext_of_profile h.excess_ratio hm, excess, sub_add_cancel]
  · rintro ⟨lam, g, h⟩
    have hM := isMean_meanOf lam
    refine ⟨fun ω ω' x m hm => ?_, fun q m m' hq hq' hm hm' e => ?_, fun c m hc hm => ?_⟩
    · have hω : 0 < ω := hm.weight_pos (ω, x) (Multiset.mem_cons_self _ _)
      have hω' : 0 < ω' := hm.weight_pos (ω', x)
        (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hx : 0 ≤ x := hm.power_nonneg (ω, x) (Multiset.mem_cons_self _ _)
      have hw : AllPos m := fun r hr =>
        hm.weight_pos r (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
      have hp : IsProfile ((ω + ω', x) ::ₘ m) :=
        ⟨Multiset.cons_ne_zero, allPos_cons (q := (ω + ω', x)) (add_pos hω hω') hw,
          Multiset.forall_mem_cons.2 ⟨hx, fun r hr =>
            hm.power_nonneg r (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))⟩⟩
      rw [h _ hp, h _ hm, hM.split _ _ _ _ hω hω' hw, size_cons, size_cons, size_cons, add_assoc]
    · rw [h _ (isProfile_cons hq hq' hm), h _ (isProfile_cons hq hq' hm'), h _ hm, h _ hm',
        show size (q ::ₘ m) = q.1 + size m from size_cons q.1 q.2 m,
        show size (q ::ₘ m') = q.1 + size m' from size_cons q.1 q.2 m', e, add_le_add_iff_right,
        add_le_add_iff_right]
      exact hM.sep _ _ _ hq hm.ne_zero hm'.ne_zero hm.allPos hm'.allPos e
    · have hp : IsProfile (raise c m) := isProfile_raise hm.ne_zero hm.weight_pos fun q hq =>
        add_nonneg (hm.power_nonneg q hq) hc
      rw [h _ hp, h _ hm, hM.raise _ _ hm.ne_zero hm.allPos, size_raise]
      ring

/-! ### No compensation: the form with a divisor -/

/-- **The value with the divisor `u`**: `−(1/ξ) log₂ (∑_h ω_h 2^(−ξ x_h) / u(∑_h ω_h))`.

* `ξ`: the exponent, positive in all statements
* `u`: the number by which the sum over `N` humans is divided, as a function of `N`
* `m`: the group

The result is a power. -/
noncomputable def dividedBy (ξ : ℝ) (u : ℝ → ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  levelL ξ (aggLow ξ m / u (size m))

/-- The value with a divisor is the total plus a term that reads the number of humans.

* `ξ`: the exponent
* `u`, `hu`: the divisor, positive for positive numbers
* `m`, `hne`, `hm`: the group

The result is an equation. -/
theorem dividedBy_eq (ξ : ℝ) {u : ℝ → ℝ} (hu : ∀ N, 0 < N → 0 < u N) {m : Multiset (ℝ × ℝ)}
    (hne : m ≠ 0) (hm : AllPos m) :
    dividedBy ξ u m = aggOf ξ m + 1 / ξ * Real.logb 2 (u (size m)) := by
  rw [dividedBy, aggOf, levelL, levelL, Real.logb_div (aggLow_pos ξ hne hm).ne'
    (hu _ (size_pos' hne hm)).ne']
  ring

/-- The total is the value with the divisor 1.

* `ξ`, `m`: the exponent and the group

The result is an equation. -/
theorem dividedBy_one (ξ : ℝ) (m : Multiset (ℝ × ℝ)) : dividedBy ξ (fun _ => 1) m = aggOf ξ m := by
  rw [dividedBy, div_one, aggOf]

/-- The mean is the value with the number of humans as the divisor.

* `ξ`, `hξ`: the exponent
* `m`, `hne`, `hm`: the group

The result is an equation. -/
theorem dividedBy_size {ξ : ℝ} (hξ : ξ ≠ 0) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hm : AllPos m) :
    dividedBy ξ (fun N => N) m = meanOf ξ m := by
  rw [dividedBy_eq ξ (fun N hN => hN) hne hm, meanOf, ite_eq_right hξ]

/-- For `lam ≤ 0` the generator grows without bound.

* `lam`, `h`: the parameter
* `K`: a bound

The result is a power `x ≥ 0` at which the generator exceeds the bound. -/
theorem exists_certGen_gt {lam : ℝ} (h : lam ≤ 0) (K : ℝ) : ∃ x, 0 ≤ x ∧ K < certGen lam x := by
  rcases h.eq_or_lt with rfl | h0
  · refine ⟨|K| + 1, by positivity, ?_⟩
    rw [certGen, ite_eq_left rfl]
    linarith [le_abs_self K]
  · -- `2^y ≥ y/2`, so the generator is at least `x/2`
    have h1 : ∀ y : ℝ, 0 ≤ y → y / 2 ≤ (2 : ℝ) ^ y := fun y hy => by
      have h2 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := y + 1) (by linarith)
      have h3 : (2 : ℝ) ^ (y + 1) = 2 * 2 ^ y := by
        rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, h3] at h2
      linarith
    have hne := h0.ne
    have hx : 0 ≤ 2 * |K| + 2 := by positivity
    refine ⟨2 * |K| + 2, hx, ?_⟩
    rw [certGen, ite_eq_right hne]
    have h4 := h1 (-(lam * (2 * |K| + 2)))
      (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg h0.le hx))
    have h5 : 0 < -(1 / lam) := by
      rw [neg_pos]
      exact one_div_neg.2 h0
    have h6 := mul_le_mul_of_nonneg_left h4 h5.le
    have h7 : -(1 / lam) * (-(lam * (2 * |K| + 2)) / 2) = |K| + 1 := by
      field_simp
    rw [h7] at h6
    linarith [le_abs_self K]

/-- **With no compensation the parameter is positive.**

* `Φ`: a value of groups
* `lam`, `g`, `h`: its form, a mean plus a function of the number of humans
* `h4`: (P4), the gain of one player alone is bounded

The result is `0 < lam`. -/
theorem lam_pos_of_noComp {Φ : Multiset (ℝ × ℝ) → ℝ} {lam : ℝ} {g : ℝ → ℝ}
    (h : ∀ m, IsProfile m → Φ m = meanOf lam m + g (size m)) (h4 : AxiomNoComp Φ) : 0 < lam := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨ω, B, m, hω, hm, hB⟩ := h4
  obtain ⟨N, hN⟩ : ∃ N, N = ω + size m := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ add_pos hω (size_pos' hm.ne_zero hm.allPos)
  obtain ⟨S, hS⟩ : ∃ S, S = (m.map fun q => q.1 * certGen lam q.2).sum := ⟨_, rfl⟩
  obtain ⟨x, hx, hK⟩ := exists_certGen_gt hle ((certGen lam (B - g N) * N - S) / ω)
  have hp := isProfile_cons (q := (ω, x)) hω hx hm
  have h1 := hB x hx
  have e := certGen_meanOf lam hp.ne_zero hp.allPos
  rw [h _ hp, size_cons, ← hN] at h1
  rw [size_cons, ← hN, Multiset.map_cons, Multiset.sum_cons, ← hS] at e
  have h2 : certGen lam (meanOf lam ((ω, x) ::ₘ m)) ≤ certGen lam (B - g N) :=
    (certGen_strictMono lam).le_iff_le.2 (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h2 hN0.le
  rw [e] at h3
  rw [div_lt_iff₀ hω] at hK
  have h4 : ω * certGen lam x = certGen lam x * ω := mul_comm _ _
  simp only at h3
  linarith

/-- **Births and deaths decide only by which number the sum is divided.** The axioms (P1), (P3),
(P4) and (P2) for groups of equal numbers hold exactly for the values with a divisor.

* `Φ`: a value of groups

The result is the equivalence: for some `ξ > 0` and some function `u`, positive for positive
numbers, `Φ m = −(1/ξ) log₂ (∑ ω 2^(−ξ x) / u(∑ ω))` on every profile. -/
theorem numbers_iff (Φ : Multiset (ℝ × ℝ) → ℝ) :
    (EqualNumbers Φ ∧ AxiomNoComp Φ) ↔ ∃ (ξ : ℝ) (u : ℝ → ℝ), 0 < ξ ∧ (∀ N, 0 < N → 0 < u N) ∧
      ∀ m, IsProfile m → Φ m = dividedBy ξ u m := by
  constructor
  · rintro ⟨h, h4⟩
    obtain ⟨ξ, g, hg⟩ := (equalNumbers_iff Φ).1 h
    have hξ := lam_pos_of_noComp hg h4
    refine ⟨ξ, fun N => N * (2 : ℝ) ^ (ξ * g N), hξ,
      fun N hN => mul_pos hN (Real.rpow_pos_of_pos two_pos _), fun m hm => ?_⟩
    have hN := size_pos' hm.ne_zero hm.allPos
    rw [hg m hm, dividedBy_eq ξ (fun N hN => mul_pos hN (Real.rpow_pos_of_pos two_pos _))
      hm.ne_zero hm.allPos, meanOf, ite_eq_right hξ.ne',
      Real.logb_mul hN.ne' (Real.rpow_pos_of_pos two_pos _).ne',
      Real.logb_rpow two_pos (by norm_num)]
    field_simp
    ring
  · rintro ⟨ξ, u, hξ, hu, h⟩
    refine ⟨(equalNumbers_iff Φ).2 ⟨ξ, fun N => 1 / ξ * (Real.logb 2 (u N) - Real.logb 2 N),
      fun m hm => ?_⟩, 1, dividedBy ξ u ((1, 0) ::ₘ {(1, 0)}) + 1 / ξ, {(1, 0)}, one_pos,
      isProfile_one one_pos le_rfl, fun x hx => ?_⟩
    · rw [h m hm, dividedBy_eq ξ hu hm.ne_zero hm.allPos, meanOf, ite_eq_right hξ.ne']
      ring
    · have p1 := isProfile_cons (q := (1, x)) one_pos hx (isProfile_one one_pos le_rfl)
      have p0 := isProfile_cons (q := (1, 0)) one_pos le_rfl (isProfile_one one_pos le_rfl)
      rw [h _ p1, dividedBy_eq ξ hu p1.ne_zero p1.allPos, dividedBy_eq ξ hu p0.ne_zero p0.allPos,
        size_cons, size_cons]
      have h1 := aggOf_cons_le hξ (q := (1, x)) one_pos (m := {(1, 0)})
        (Multiset.singleton_ne_zero _) (allPos_one one_pos 0)
      have h2 : aggOf ξ ((1, 0) ::ₘ {(1, 0)}) = aggOf ξ {(1, 0)} - 1 / ξ := by
        rw [aggOf, aggOf, aggLow_cons, aggLow_singleton, levelL, levelL, one_mul,
          show lowOf ξ (0 : ℝ) = 1 by rw [lowOf, mul_zero, neg_zero, Real.rpow_zero],
          show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_one, Real.logb_self_eq_one (by norm_num)]
        ring
      linarith

end Births

end SafeAgents
