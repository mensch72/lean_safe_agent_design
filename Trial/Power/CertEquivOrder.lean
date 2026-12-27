import Trial.Power.CertEquivLimits

/-!
# The family of certainty equivalents is ordered by `λ`

The certainty equivalents `m_λ(ℓ) = −(1/λ) log₂ E 2^(−λL)` of a law `ℓ` of long-term power, with
the mean for `λ = 0` (`certEquiv`, `SafeAgents/Power/CertEquiv.lean`):

* **`certEquiv_strictAnti`**: at every law with two different values `m_λ` falls strictly with `λ`;
  so it is above the mean for `λ < 0` and below it for `λ > 0`. `certEquiv_antitone`: at every law
  it never rises.
* `tendsto_certEquiv_least`, `tendsto_certEquiv_greatest`: for `λ → ∞` it tends to the least value
  with a positive probability, for `λ → −∞` to the greatest one. These are the two numbers that
  join the family with the weaker axiom (M2) (`certEquiv_closed_iff`).
* **`present_of_next_iff`**: for `ρ ≠ 1` the present long-term power is no function of the one at
  the successor, since the present term stands inside the power: `E (c + γ Z)^ρ` is a function of
  `E Z^ρ` exactly for `ρ = 1`. So the axioms (M5), (M6) and (D8), which use such a step
  (`Trial/Power/CertEquivConsistent.lean`), are axioms on `ρ = 1`; `certEquiv_metric_iff` needs no
  such step.

No new definitions.
-/

namespace SafeAgents

open Set

/-! ### The equivalent falls with `λ` -/

/-- **Jensen's inequality for a law with at least two values.**

* `ℓ`, `hℓ`: a law (`ℓ` implicit)
* `ho`: it has two different values with a positive probability
* `g`, `hg`: a one-to-one function on the values (`g` implicit)
* `D`, `f`, `hf`, `hD`: a strictly convex function on a set that contains all `g x` (`D`, `f`
  implicit)

The result is a strict inequality. -/
theorem jensen_lt {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) (ho : ∃ a ∈ ℓ.support, ∃ b ∈ ℓ.support, a ≠ b)
    {g : ℝ → ℝ} (hg : Function.Injective g) {D : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ D f)
    (hD : ∀ x, g x ∈ D) : f (ℓ.expect g) < ℓ.expect fun x => f (g x) := by
  obtain ⟨a, ha, b, hb, hab⟩ := ho
  exact hf.map_sum_lt (t := ℓ.support) (w := fun x => ℓ x) (p := g)
    (fun x hx => lt_of_le_of_ne (hℓ.1 x) (Finsupp.mem_support_iff.1 hx).symm) hℓ.2 (fun x _ => hD x)
    ⟨a, ha, b, hb, hg.ne hab⟩

/-- A strictly monotone law of powers: for `0 < λ < λ'` the equivalent is higher for `λ`.

* `ℓ`, `hℓ`, `ho`: a law with two different values (`ℓ` implicit)
* `lam`, `lam'`, `h0`, `hlt`: two numbers with `0 < λ < λ'` (the first two implicit)

The result is a strict inequality. -/
theorem certEquiv_lt_pos {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb)
    (ho : ∃ a ∈ ℓ.support, ∃ b ∈ ℓ.support, a ≠ b) {lam lam' : ℝ} (h0 : 0 < lam) (hlt : lam < lam') :
    certEquiv lam' ℓ < certEquiv lam ℓ := by
  have h0' := h0.trans hlt
  have hinj : Function.Injective fun x : ℝ => (2 : ℝ) ^ (-(lam * x)) := fun x y hxy => by
    have h1 := congrArg (Real.logb 2) hxy
    simp only [Real.logb_rpow two_pos (show (2 : ℝ) ≠ 1 by norm_num)] at h1
    exact mul_left_cancel₀ h0.ne' (neg_injective h1)
  have key := jensen_lt hℓ ho hinj (strictConvexOn_rpow ((one_lt_div h0).2 hlt))
    fun x => (Real.rpow_pos_of_pos two_pos _).le
  have e : ∀ x : ℝ, ((2 : ℝ) ^ (-(lam * x))) ^ (lam' / lam) = (2 : ℝ) ^ (-(lam' * x)) := fun x => by
    rw [← Real.rpow_mul two_pos.le]
    congr 1
    field_simp
  simp only [e] at key
  have hpos : 0 < ℓ.expect fun x => (2 : ℝ) ^ (-(lam * x)) :=
    expect_pos_of_pos hℓ fun x => Real.rpow_pos_of_pos two_pos _
  have h2 := Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos hpos _) key
  rw [Real.logb_rpow_eq_mul_logb_of_pos hpos] at h2
  rw [certEquiv, certEquiv, ite_eq_right h0'.ne', ite_eq_right h0.ne']
  have h3 := mul_lt_mul_of_pos_left h2 (inv_pos.2 h0')
  rw [← mul_assoc, show lam'⁻¹ * (lam' / lam) = lam⁻¹ by field_simp] at h3
  rw [one_div, one_div]
  linarith

/-- For `λ > 0` the equivalent is below the mean.

* `ℓ`, `hℓ`, `ho`: a law with two different values (`ℓ` implicit)
* `lam`, `h0`: a positive number (`lam` implicit)

The result is a strict inequality. -/
theorem certEquiv_lt_mean {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb)
    (ho : ∃ a ∈ ℓ.support, ∃ b ∈ ℓ.support, a ≠ b) {lam : ℝ} (h0 : 0 < lam) :
    certEquiv lam ℓ < certEquiv 0 ℓ := by
  have hl : 0 < Real.log 2 * lam := mul_pos (Real.log_pos one_lt_two) h0
  have hinj : Function.Injective fun x : ℝ => -(Real.log 2 * lam) * x := fun x y hxy =>
    mul_left_cancel₀ (neg_ne_zero.2 hl.ne') hxy
  have key := jensen_lt hℓ ho hinj strictConvexOn_exp fun x => mem_univ _
  have e : ∀ x : ℝ, Real.exp (-(Real.log 2 * lam) * x) = (2 : ℝ) ^ (-(lam * x)) := fun x => by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    ring
  have e1 : ℓ.expect (fun x => -(Real.log 2 * lam) * x) =
      -(Real.log 2 * lam) * ℓ.expect fun x => x := by
    show ∑ x ∈ ℓ.support, ℓ x • (-(Real.log 2 * lam) * x) = _ * ∑ x ∈ ℓ.support, ℓ x • x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp only [smul_eq_mul]; ring
  simp only [e, e1] at key
  have h2 := Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos two_pos _) key
  rw [Real.logb_rpow two_pos (by norm_num)] at h2
  rw [certEquiv, certEquiv, ite_eq_right h0.ne', ite_eq_left rfl]
  have h3 := mul_lt_mul_of_pos_left h2 (inv_pos.2 h0)
  rw [mul_neg, inv_mul_cancel_left₀ h0.ne'] at h3
  rw [one_div]
  linarith

/-- **The equivalent falls strictly with `λ`** at every law with at least two values: from above the
mean for `λ < 0`, through the mean for `λ = 0`, to below the mean for `λ > 0`.

* `ℓ`, `hℓ`, `ho`: a law with two different values (`ℓ` implicit)

The result is `StrictAnti fun lam => certEquiv lam ℓ`. -/
theorem certEquiv_strictAnti {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb)
    (ho : ∃ a ∈ ℓ.support, ∃ b ∈ ℓ.support, a ≠ b) : StrictAnti fun lam => certEquiv lam ℓ := by
  -- the same law with the other sign
  have ho' : ∃ a ∈ (ℓ.map fun x => -x).support, ∃ b ∈ (ℓ.map fun x => -x).support, a ≠ b := by
    classical
    obtain ⟨a, ha, b, hb, hab⟩ := ho
    rw [Meas.map, Finsupp.mapDomain_support_of_injective neg_injective]
    exact ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb,
      fun h => hab (neg_injective h)⟩
  have hs : ∀ lam : ℝ, certEquiv lam ℓ = -certEquiv (-lam) (ℓ.map fun x => -x) := fun lam => by
    have h := mirrored_certEquiv (-lam) ℓ
    rw [neg_neg] at h
    exact h.symm
  have hle : ∀ {lam lam' : ℝ}, 0 ≤ lam → lam < lam' → ∀ {ℓ : Meas ℝ ℝ}, ℓ.IsProb →
      (∃ a ∈ ℓ.support, ∃ b ∈ ℓ.support, a ≠ b) → certEquiv lam' ℓ < certEquiv lam ℓ := by
    intro lam lam' h0 hlt ℓ hℓ ho
    rcases h0.eq_or_lt with rfl | h0
    · exact certEquiv_lt_mean hℓ ho hlt
    · exact certEquiv_lt_pos hℓ ho h0 hlt
  have hneg : ∀ {lam lam' : ℝ}, lam < lam' → lam' ≤ 0 → certEquiv lam' ℓ < certEquiv lam ℓ := by
    intro lam lam' hlt h0
    rw [hs lam, hs lam']
    exact neg_lt_neg (hle (neg_nonneg.2 h0) (neg_lt_neg hlt) (hℓ.map _) ho')
  intro lam lam' hlt
  show certEquiv lam' ℓ < certEquiv lam ℓ
  rcases le_or_gt 0 lam with h0 | h0
  · exact hle h0 hlt hℓ ho
  · rcases le_or_gt lam' 0 with h1 | h1
    · exact hneg hlt h1
    · exact (hle le_rfl h1 hℓ ho).trans (hneg h0 le_rfl)

/-- A law with only one value is that sure value.

* `ℓ`, `hℓ`: the law (`ℓ` implicit)
* `h`: it has no two different values with a positive probability

The result is the value. -/
theorem exists_eq_pure {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb)
    (h : ¬ ∃ a ∈ ℓ.support, ∃ b ∈ ℓ.support, a ≠ b) : ∃ a : ℝ, ℓ = Meas.pure a := by
  have hne : ℓ.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := hℓ.2
    rw [Finsupp.support_eq_empty.1 h0] at h1
    exact zero_ne_one h1
  obtain ⟨a, ha⟩ := hne
  have hall : ∀ b ∈ ℓ.support, b = a := fun b hb => by
    by_contra hba
    exact h ⟨b, hb, a, ha, hba⟩
  refine ⟨a, Finsupp.ext fun x => ?_⟩
  rcases eq_or_ne x a with rfl | hx
  · have h1 := hℓ.2
    rw [Meas.mass, Finsupp.sum, Finset.sum_eq_single_of_mem _ ha fun b hb hba =>
      absurd (hall b hb) hba] at h1
    rw [h1]
    exact (Finsupp.single_eq_same).symm
  · rw [Finsupp.notMem_support_iff.1 fun hx' => hx (hall x hx')]
    exact (Finsupp.single_eq_of_ne hx).symm

/-- **The equivalent never rises with `λ`**, at every law.

* `ℓ`, `hℓ`: a law (`ℓ` implicit)

The result is `Antitone fun lam => certEquiv lam ℓ`. -/
theorem certEquiv_antitone {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) :
    Antitone fun lam => certEquiv lam ℓ := by
  by_cases ho : ∃ a ∈ ℓ.support, ∃ b ∈ ℓ.support, a ≠ b
  · exact (certEquiv_strictAnti hℓ ho).antitone
  · obtain ⟨a, rfl⟩ := exists_eq_pure hℓ ho
    have hp := fun lam => ((certEquiv_iff (certEquiv lam)).2 ⟨lam, fun _ _ => rfl⟩).sure a
    intro lam lam' _
    exact ((hp lam').trans (hp lam).symm).le

/-! ### The two ends of the family -/

/-- **For `λ → ∞` the equivalent tends to the least value.** So the least value is the case `λ = ∞`.

* `ℓ`, `hℓ`: a law (`ℓ` implicit)
* `a`, `ha`: the least of its values with a positive probability (`a` implicit)

The result is the limit. -/
theorem tendsto_certEquiv_least {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) {a : ℝ}
    (ha : IsLeast (ℓ.support : Set ℝ) a) :
    Filter.Tendsto (fun lam => certEquiv lam ℓ) Filter.atTop (nhds a) := by
  have hpos : 0 < ℓ a := lt_of_le_of_ne (hℓ.1 a) (Finsupp.mem_support_iff.1 ha.1).symm
  have hlim : Filter.Tendsto (fun lam : ℝ => a + lam⁻¹ * -Real.logb 2 (ℓ a)) Filter.atTop
      (nhds a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      (tendsto_inv_atTop_zero.mul_const (-Real.logb 2 (ℓ a)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_ <;>
    filter_upwards [Filter.eventually_gt_atTop 0] with lam hlam
  all_goals
    have hE1 : ℓ a * (2 : ℝ) ^ (-(lam * a)) ≤ ℓ.expect fun x => (2 : ℝ) ^ (-(lam * x)) := by
      refine (Finset.single_le_sum (f := fun x => ℓ x • (2 : ℝ) ^ (-(lam * x))) (fun x _ =>
        smul_nonneg (hℓ.1 x) (Real.rpow_pos_of_pos two_pos _).le) (Finset.mem_coe.1 ha.1))
    have hE0 : 0 < ℓ.expect fun x => (2 : ℝ) ^ (-(lam * x)) :=
      (mul_pos hpos (Real.rpow_pos_of_pos two_pos _)).trans_le hE1
    rw [certEquiv, ite_eq_right hlam.ne', one_div]
  · -- not below the least value
    have hE2 : ℓ.expect (fun x => (2 : ℝ) ^ (-(lam * x))) ≤ (2 : ℝ) ^ (-(lam * a)) := by
      have h1 : ℓ.expect (fun x => (2 : ℝ) ^ (-(lam * x))) ≤
          ℓ.expect fun _ => (2 : ℝ) ^ (-(lam * a)) := Finset.sum_le_sum fun x hx =>
        smul_le_smul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
          (neg_le_neg (mul_le_mul_of_nonneg_left (ha.2 (Finset.mem_coe.2 hx)) hlam.le))) (hℓ.1 x)
      refine h1.trans (le_of_eq ?_)
      show ∑ x ∈ ℓ.support, ℓ x • (2 : ℝ) ^ (-(lam * a)) = _
      rw [← Finset.sum_smul, show ∑ x ∈ ℓ.support, ℓ x = 1 from hℓ.2, one_smul]
    have h2 := (Real.logb_le_logb_of_le one_lt_two hE0 hE2)
    rw [Real.logb_rpow two_pos (by norm_num)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hlam).le
    rw [mul_neg, inv_mul_cancel_left₀ hlam.ne'] at h3
    linarith
  · have h2 := Real.logb_le_logb_of_le one_lt_two
      (mul_pos hpos (Real.rpow_pos_of_pos two_pos _)) hE1
    rw [Real.logb_mul hpos.ne' (Real.rpow_pos_of_pos two_pos _).ne', Real.logb_rpow two_pos
      (by norm_num)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hlam).le
    rw [mul_add, mul_neg, inv_mul_cancel_left₀ hlam.ne'] at h3
    linarith

/-- **For `λ → −∞` the equivalent tends to the greatest value.** So the greatest value is the case
`λ = −∞`.

* `ℓ`, `hℓ`: a law (`ℓ` implicit)
* `b`, `hb`: the greatest of its values with a positive probability (`b` implicit)

The result is the limit. -/
theorem tendsto_certEquiv_greatest {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) {b : ℝ}
    (hb : IsGreatest (ℓ.support : Set ℝ) b) :
    Filter.Tendsto (fun lam => certEquiv lam ℓ) Filter.atBot (nhds b) := by
  have h1 : IsLeast ((ℓ.map fun x => -x).support : Set ℝ) (-b) := by
    classical
    rw [Meas.map, Finsupp.mapDomain_support_of_injective neg_injective, Finset.coe_image]
    exact ⟨mem_image_of_mem _ hb.1, by
      rintro _ ⟨x, hx, rfl⟩
      exact neg_le_neg (hb.2 hx)⟩
  have h2 := ((tendsto_certEquiv_least (hℓ.map _) h1).comp Filter.tendsto_neg_atBot_atTop).neg
  rw [neg_neg] at h2
  refine h2.congr fun lam => ?_
  show mirrored (certEquiv (-lam)) ℓ = _
  rw [mirrored_certEquiv, neg_neg]

/-! ### Why the exponent `ρ ≠ 1` has no such step -/

/-- **With `ρ ≠ 1` the present long-term power is no function of the successor's.** With the count
`Z` of the trajectories from the successor on, the successor's long-term power is a function of
`E Z^ρ`, and the present one of `E (c + γ Z)^ρ`, with the present term `c > 0`. The second number is
a function of the first one, over all laws of `Z`, exactly for `ρ = 1`.

* `ρ`, `hρ`: a positive exponent (`ρ` implicit)
* `c`, `γ`, `hc`, `hγ`: a positive present term and discount factor (the first two implicit)

The result is the equivalence. -/
theorem present_of_next_iff {ρ c γ : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hγ : 0 < γ) :
    (∃ F : ℝ → ℝ, ∀ ζ : Meas ℝ ℝ, ζ.IsProb → (∀ z ∈ ζ.support, 0 ≤ z) →
      (ζ.expect fun z => (c + γ * z) ^ ρ) = F (ζ.expect fun z => z ^ ρ)) ↔ ρ = 1 := by
  constructor
  · rintro ⟨F, hF⟩
    -- a chance `p = n^(-ρ)` of `n c / γ` instead of 0 has the same `E Z^ρ` as `c / γ` for sure
    have hz : ∀ x : ℝ, 0 ≤ x → (c + γ * x) ^ ρ = F (x ^ ρ) := fun x hx => by
      have h := hF (Meas.pure x) (Meas.isProb_pure x) (fun z hz => by
        rw [Meas.pure, Finsupp.support_single x one_ne_zero] at hz
        exact (Finset.mem_singleton.1 hz) ▸ hx)
      rwa [Meas.expect_pure, Meas.expect_pure] at h
    have key : ∀ n : ℝ, 1 < n →
        (1 - n⁻¹ ^ ρ) * c ^ ρ + c ^ ρ * (n⁻¹ + 1) ^ ρ = 2 ^ ρ * c ^ ρ := fun n hn => by
      have hn0 : 0 < n := one_pos.trans hn
      have hp : n⁻¹ ^ ρ ∈ Ioo (0 : ℝ) 1 := ⟨Real.rpow_pos_of_pos (inv_pos.2 hn0) _,
        Real.rpow_lt_one (inv_pos.2 hn0).le (inv_lt_one_of_one_lt₀ hn) hρ⟩
      have hx : 0 ≤ n * (c / γ) := (mul_pos hn0 (div_pos hc hγ)).le
      have h := hF (n⁻¹ ^ ρ • Meas.pure (n * (c / γ)) + (1 - n⁻¹ ^ ρ) • Meas.pure 0)
        (isProb_mix (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨hp.1.le, hp.2.le⟩) (fun z hz => by
          rcases (mem_support_mix (Meas.isProb_pure _) (Meas.isProb_pure _) hp z).1 hz with hz | hz
          · rw [Meas.pure, Finsupp.support_single _ one_ne_zero] at hz
            exact (Finset.mem_singleton.1 hz) ▸ hx
          · rw [Meas.pure, Finsupp.support_single _ one_ne_zero] at hz
            exact (Finset.mem_singleton.1 hz).ge)
      simp only [Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul] at h
      rw [Real.zero_rpow hρ.ne', mul_zero, add_zero, mul_zero, add_zero,
        ← Real.mul_rpow (inv_pos.2 hn0).le hx, inv_mul_cancel_left₀ hn0.ne',
        ← hz _ (div_pos hc hγ).le, ← Real.mul_rpow (inv_pos.2 hn0).le (by positivity),
        mul_div_cancel₀ _ hγ.ne'] at h
      rw [show n⁻¹ * (c + γ * (n * (c / γ))) = c * (n⁻¹ + 1) by field_simp,
        Real.mul_rpow hc.le (by positivity), ← two_mul, Real.mul_rpow two_pos.le hc.le] at h
      linarith
    -- `n → ∞`
    have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have l1 : Filter.Tendsto (fun n : ℝ => n⁻¹ ^ ρ) Filter.atTop (nhds 0) := by
      have h := (Real.continuousAt_rpow_const 0 ρ (Or.inr hρ.le)).tendsto.comp hinv
      rwa [Real.zero_rpow hρ.ne'] at h
    have l2 : Filter.Tendsto (fun n : ℝ => (n⁻¹ + 1) ^ ρ) Filter.atTop (nhds 1) := by
      have h := (Real.continuousAt_rpow_const (0 + 1) ρ (Or.inr hρ.le)).tendsto.comp
        (hinv.add_const 1)
      rwa [zero_add, Real.one_rpow] at h
    have l3 := ((l1.const_sub 1).mul_const (c ^ ρ)).add (l2.const_mul (c ^ ρ))
    have hlim := tendsto_nhds_unique l3 (tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_gt_atTop 1] with n hn
      exact (key n hn).symm))
    have h2 : (2 : ℝ) ^ ρ = 2 := by
      have hcρ : 0 < c ^ ρ := Real.rpow_pos_of_pos hc _
      refine mul_right_cancel₀ hcρ.ne' ?_
      rw [← hlim]
      ring
    have h3 := congrArg (Real.logb 2) h2
    rwa [Real.logb_rpow two_pos (by norm_num), Real.logb_self_eq_one one_lt_two] at h3
  · rintro rfl
    refine ⟨fun x => c + γ * x, fun ζ hζ _ => ?_⟩
    simp only [Real.rpow_one]
    show ∑ z ∈ ζ.support, ζ z • (c + γ * z) = c + γ * ∑ z ∈ ζ.support, ζ z • z
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, show ∑ z ∈ ζ.support, ζ z = 1 from hζ.2, one_smul, Finset.mul_sum]
    exact congrArg (c + ·) (Finset.sum_congr rfl fun z _ => by simp only [smul_eq_mul]; ring)

end SafeAgents
