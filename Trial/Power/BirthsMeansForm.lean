import Trial.Power.BirthsMeansScale

/-!
# The form of all means over groups of people

**Theorem** (`isMean_iff`): a value of groups of people meets the axioms `IsMean` if and only if it
is one of the means `meanOf lam`: for `lam ≠ 0`

`−(1/lam) log₂ (∑_h ω_h 2^(−lam x_h) / ∑_h ω_h)`,

and for `lam = 0` the plain average `∑_h ω_h x_h / ∑_h ω_h`. No continuity is assumed. The proof
passes from groups to laws: a group whose numbers add up to 1 is a law on the powers, the axioms of
a mean become those of a certainty equivalent, and `certEquiv_iff` applies.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

/-! ### Groups as laws on the powers -/

/-- **How many humans have each power.**

* `m`: the group

The result is a finitely supported function: for each power the number of humans who have it. -/
noncomputable def countOf (m : Multiset (ℝ × ℝ)) : Meas ℝ ℝ :=
  (m.map fun q => Finsupp.single q.2 q.1).sum

/-- **One player for each power.**

* `ℓ`: for each power a number of humans

The result is the group with one player for each power that somebody has. -/
noncomputable def canon (ℓ : Meas ℝ ℝ) : Multiset (ℝ × ℝ) := ℓ.support.val.map fun x => (ℓ x, x)

/-- One player more.

* `q`, `m`: the player and the others

The result is an equation. -/
theorem countOf_cons (q : ℝ × ℝ) (m : Multiset (ℝ × ℝ)) :
    countOf (q ::ₘ m) = Finsupp.single q.2 q.1 + countOf m := by
  rw [countOf, Multiset.map_cons, Multiset.sum_cons, countOf]

/-- Two groups together.

* `m`, `n`: the groups

The result is an equation. -/
theorem countOf_add (m n : Multiset (ℝ × ℝ)) : countOf (m + n) = countOf m + countOf n := by
  rw [countOf, Multiset.map_add, Multiset.sum_add, countOf, countOf]

/-- One player.

* `ω`, `x`: the number and the power

The result is an equation. -/
theorem countOf_one (ω x : ℝ) : countOf {(ω, x)} = Finsupp.single x ω := by
  rw [countOf, Multiset.map_singleton, Multiset.sum_singleton]

/-- A multiplied group.

* `k`, `m`: the factor and the group

The result is an equation. -/
theorem countOf_scaled (k : ℝ) (m : Multiset (ℝ × ℝ)) : countOf (scaled k m) = k • countOf m := by
  induction m using Multiset.induction_on with
  | empty => simp [countOf, scaled]
  | cons q m ih => rw [scaled_cons, countOf_cons, ih, countOf_cons, smul_add, Finsupp.smul_single,
      smul_eq_mul]

/-- A group in which everybody gains `c`.

* `c`, `m`: the gain and the group

The result is an equation. -/
theorem countOf_raise (c : ℝ) (m : Multiset (ℝ × ℝ)) :
    countOf (raise c m) = (countOf m).map fun x => x + c := by
  induction m using Multiset.induction_on with
  | empty => simp [countOf, raise, Meas.map]
  | cons q m ih =>
    rw [raise_cons, countOf_cons, ih, countOf_cons, Meas.map, Meas.map, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single]

/-- The mean of a function over a group.

* `m`: the group
* `f`: the function of the power

The result is an equation: the sum over the players, weighted with their numbers. -/
theorem expect_countOf (m : Multiset (ℝ × ℝ)) (f : ℝ → ℝ) :
    (countOf m).expect f = (m.map fun q => q.1 * f q.2).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [countOf, Meas.expect]
  | cons q m ih =>
    rw [countOf_cons, Multiset.map_cons, Multiset.sum_cons, ← ih, Meas.expect_add]
    refine congrArg (· + _) ?_
    rw [Meas.expect, Finsupp.sum_single_index (by rw [zero_smul]), smul_eq_mul]

/-- The number of humans, read off the counts.

* `m`: the group

The result is an equation. -/
theorem mass_countOf (m : Multiset (ℝ × ℝ)) : Meas.mass (countOf m) = size m := by
  rw [Meas.mass_eq_expect, expect_countOf, size]
  simp only [mul_one]

/-- The counts of a group with positive numbers are not negative.

* `m`, `hm`: the group
* `x`: the power

The result is an inequality for each power. -/
theorem countOf_nonneg {m : Multiset (ℝ × ℝ)} (hm : AllPos m) (x : ℝ) : 0 ≤ countOf m x := by
  induction m using Multiset.induction_on with
  | empty => simp [countOf]
  | cons q m ih =>
    rw [countOf_cons, Finsupp.add_apply]
    refine add_nonneg ?_ (ih fun r hr => hm r (Multiset.mem_cons_of_mem hr))
    rw [Finsupp.single_apply]
    split_ifs
    · exact (hm q (Multiset.mem_cons_self _ _)).le
    · exact le_rfl

/-- One player for each power gives the counts back.

* `ℓ`: the counts

The result is an equation. -/
theorem countOf_canon (ℓ : Meas ℝ ℝ) : countOf (canon ℓ) = ℓ := by
  rw [countOf, canon, Multiset.map_map]
  exact Finsupp.sum_single ℓ

/-- One player for each power that somebody has: the numbers are positive.

* `ℓ`, `h`: counts that are not negative

The result is `AllPos (canon ℓ)`. -/
theorem allPos_canon {ℓ : Meas ℝ ℝ} (h : ∀ x, 0 ≤ ℓ x) : AllPos (canon ℓ) := fun q hq => by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hq
  exact lt_of_le_of_ne (h x) (Finsupp.mem_support_iff.1 hx).symm

namespace IsMean

variable {E : Multiset (ℝ × ℝ) → ℝ}

/-- A further player can be put to those who have the same power.

* `E`, `h`: a mean
* `ℓ`, `hℓ`: counts that are not negative
* `ω`, `hω`, `x`: the further player
* `t`, `ht`: the others

The result is an equation. -/
theorem canon_single (h : IsMean E) {ℓ : Meas ℝ ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) {ω : ℝ} (hω : 0 < ω) (x : ℝ)
    {t : Multiset (ℝ × ℝ)} (ht : AllPos t) :
    E (canon (Finsupp.single x ω + ℓ) + t) = E ((ω, x) ::ₘ canon ℓ + t) := by
  classical
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', ℓ' = Finsupp.single x ω + ℓ := ⟨_, rfl⟩
  have hx : ℓ' x = ω + ℓ x := by rw [hℓ', Finsupp.add_apply, Finsupp.single_eq_same]
  have hy : ∀ y, y ≠ x → ℓ' y = ℓ y := fun y hne => by
    rw [hℓ', Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
  have hsupp : ℓ'.support = insert x (ℓ.support.erase x) := by
    ext y
    rw [Finset.mem_insert, Finset.mem_erase, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    rcases eq_or_ne y x with rfl | hne
    · exact ⟨fun _ => Or.inl rfl, fun _ => by
        rw [hx]; exact (add_pos_of_pos_of_nonneg hω (hℓ y)).ne'⟩
    · rw [hy y hne]
      exact ⟨fun h1 => Or.inr ⟨hne, h1⟩, fun h1 => (h1.resolve_left hne).2⟩
  obtain ⟨r, hr⟩ : ∃ r : Multiset (ℝ × ℝ), r = (ℓ.support.erase x).val.map fun y => (ℓ y, y) :=
    ⟨_, rfl⟩
  have e1 : canon ℓ' = (ω + ℓ x, x) ::ₘ r := by
    rw [canon, hsupp, Finset.insert_val_of_notMem (Finset.notMem_erase x _), Multiset.map_cons, hx,
      hr]
    refine congrArg _ (Multiset.map_congr rfl fun y hy' => ?_)
    have hy2 : y ∈ ℓ.support.erase x := hy'
    rw [hy y (Finset.ne_of_mem_erase hy2)]
  have pr : AllPos r := fun q hq => by
    rw [hr] at hq
    obtain ⟨y, hy', rfl⟩ := Multiset.mem_map.1 hq
    have hy2 : y ∈ ℓ.support.erase x := hy'
    have h1 := Finset.mem_of_mem_erase hy2
    exact lt_of_le_of_ne (hℓ y) (Finsupp.mem_support_iff.1 h1).symm
  rw [← hℓ', e1]
  by_cases h0 : ℓ x = 0
  · have e2 : canon ℓ = r := by
      rw [canon, hr, Finset.erase_eq_of_notMem fun h1 => Finsupp.mem_support_iff.1 h1 h0]
    rw [h0, add_zero, e2]
  · have h1 : 0 < ℓ x := lt_of_le_of_ne (hℓ x) (Ne.symm h0)
    have e2 : canon ℓ = (ℓ x, x) ::ₘ r := by
      have e3 : ℓ.support = insert x (ℓ.support.erase x) :=
        (Finset.insert_erase (Finsupp.mem_support_iff.2 h0)).symm
      rw [canon, e3, Finset.insert_val_of_notMem (Finset.notMem_erase x _), Multiset.map_cons, hr]
    rw [e2, Multiset.cons_add, h.split _ _ _ _ hω h1 (allPos_add pr ht), Multiset.cons_add,
      Multiset.cons_add]

/-- Only the number of humans at each power is read.

* `E`, `h`: a mean
* `m`, `hm`: the group
* `t`, `ht`: the others

The result is an equation: one player for each power would do. -/
theorem canon_eq (h : IsMean E) {m : Multiset (ℝ × ℝ)} (hm : AllPos m) {t : Multiset (ℝ × ℝ)}
    (ht : AllPos t) : E (m + t) = E (canon (countOf m) + t) := by
  induction m using Multiset.induction_on generalizing t with
  | empty => simp [countOf, canon]
  | cons q m ih =>
    have hq := hm q (Multiset.mem_cons_self _ _)
    have hm' : AllPos m := fun r hr => hm r (Multiset.mem_cons_of_mem hr)
    rw [countOf_cons, h.canon_single (countOf_nonneg hm') hq q.2 ht, Multiset.cons_add,
      ← Multiset.add_cons, ih hm' (allPos_cons hq ht), Multiset.add_cons, Multiset.cons_add]

/-- Two groups with the same number of humans at each power have the same value.

* `E`, `h`: a mean
* `m`, `m'`, `hm`, `hm'`, `e`: the groups

The result is an equation. -/
theorem eq_of_count (h : IsMean E) {m m' : Multiset (ℝ × ℝ)} (hm : AllPos m) (hm' : AllPos m')
    (e : countOf m = countOf m') : E m = E m' := by
  have none : AllPos (0 : Multiset (ℝ × ℝ)) := fun q hq => absurd hq (Multiset.notMem_zero q)
  have h1 := h.canon_eq hm none
  have h2 := h.canon_eq hm' none
  rw [add_zero, add_zero] at h1 h2
  rw [h1, h2, e]

/-- **A mean over groups is a certainty equivalent of laws.**

* `E`, `h`: a mean

The result is that the four axioms (M1) to (M4) hold for the value of the group with one player for
each power. -/
theorem isCertEquiv (h : IsMean E) : IsCertEquiv fun ℓ => E (canon ℓ) := by
  have nz : ∀ {ℓ : Meas ℝ ℝ}, ℓ.IsProb → canon ℓ ≠ 0 := fun {ℓ} hℓ h0 => by
    have h1 := mass_countOf (canon ℓ)
    rw [countOf_canon, hℓ.2, h0] at h1
    simp [size] at h1
  have sz : ∀ {ℓ : Meas ℝ ℝ}, ℓ.IsProb → size (canon ℓ) = 1 := fun {ℓ} hℓ => by
    rw [← mass_countOf, countOf_canon, hℓ.2]
  -- the group of a mixture
  have back : ∀ {m : Multiset (ℝ × ℝ)}, AllPos m → E (canon (countOf m)) = E m := fun {m} hm =>
    h.eq_of_count (allPos_canon (countOf_nonneg hm)) hm (countOf_canon _)
  refine ⟨fun x => ?_, fun ρ hρ x y hxy α hα => ?_, fun ℓ₁ ℓ₂ ρ h₁ h₂ hρ α hα e => ?_,
    fun ℓ hℓ t => ?_⟩
  · have e := back (allPos_one one_pos x)
    rw [countOf_one] at e
    exact e.trans (h.one 1 x one_pos)
  · have pρ := allPos_scaled (sub_pos.2 hα.2) (allPos_canon hρ.1)
    have e : ∀ z, α • Meas.pure z + (1 - α) • ρ =
        countOf ((α, z) ::ₘ Births.scaled (1 - α) (canon ρ)) := fun z => by
      rw [countOf_cons, countOf_scaled, countOf_canon, Meas.pure, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    show E (canon _) < E (canon _)
    rw [e, e, back (allPos_cons (q := (α, x)) hα.1 pρ), back (allPos_cons (q := (α, y)) hα.1 pρ)]
    exact not_le.1 fun hle => absurd ((h.cons_le hα.1 pρ).1 hle) (not_le.2 hxy)
  · have pρ := allPos_scaled (sub_pos.2 hα.2) (allPos_canon hρ.1)
    have p₁ := allPos_scaled hα.1 (allPos_canon h₁.1)
    have p₂ := allPos_scaled hα.1 (allPos_canon h₂.1)
    have e' : ∀ {ℓ : Meas ℝ ℝ}, α • ℓ + (1 - α) • ρ =
        countOf (Births.scaled α (canon ℓ) + Births.scaled (1 - α) (canon ρ)) := fun {ℓ} => by
      rw [countOf_add, countOf_scaled, countOf_scaled, countOf_canon, countOf_canon]
    show E (canon _) = E (canon _)
    rw [e', e', back (allPos_add p₁ pρ), back (allPos_add p₂ pρ)]
    exact h.add_congr (scaled_ne_zero _ (nz h₁)) (scaled_ne_zero _ (nz h₂)) p₁ p₂
      (by rw [size_scaled, size_scaled, sz h₁, sz h₂]) pρ
      (by rw [h.scaled hα.1 (nz h₁) (allPos_canon h₁.1),
        h.scaled hα.1 (nz h₂) (allPos_canon h₂.1)]; exact e)
  · have p := allPos_canon hℓ.1
    have pr : AllPos (WholeAgg.raise t (canon ℓ)) := fun q hq => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
      exact p r hr
    have e := back pr
    rw [countOf_raise, countOf_canon] at e
    exact e.trans (h.raise t _ (nz hℓ) p)

end IsMean

/-! ### The family -/

/-- **The means with the parameter `lam`**: for `lam ≠ 0` the number
`−(1/lam) log₂ (∑_h ω_h 2^(−lam x_h) / ∑_h ω_h)`, and for `lam = 0` the plain average.

* `lam`: the parameter
* `m`: the group

The result is a power. -/
noncomputable def meanOf (lam : ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  if lam = 0 then (m.map fun q => q.1 * q.2).sum / size m
  else aggOf lam m + 1 / lam * Real.logb 2 (size m)

/-- The mean of a group is the certainty equivalent of the law of the powers.

* `lam`: the parameter
* `m`, `hne`, `hm`: the group

The result is an equation; the law gives each power the share of the humans who have it. -/
theorem meanOf_eq (lam : ℝ) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hm : AllPos m) :
    meanOf lam m = certEquiv lam (countOf (scaled (1 / size m) m)) := by
  have hN := size_pos' hne hm
  have e : ∀ f : ℝ → ℝ, (countOf (scaled (1 / size m) m)).expect f =
      (m.map fun q => q.1 * f q.2).sum / size m := fun f => by
    rw [countOf_scaled, Meas.expect_smul, expect_countOf, smul_eq_mul]
    ring
  rw [meanOf, certEquiv]
  split_ifs with h0
  · exact (e fun x => x).symm
  · have h1 := aggLow_pos lam hne hm
    rw [e fun x => (2 : ℝ) ^ (-(lam * x)), aggOf, levelL]
    show _ = -(1 / lam) * Real.logb 2 (aggLow lam m / size m)
    rw [Real.logb_div h1.ne' hN.ne']
    ring

/-- The law of the powers in a group: the share of the humans who have each power.

* `m`, `hne`, `hm`: the group

The result is that this is a probability distribution. -/
theorem isProb_shares {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hm : AllPos m) :
    (countOf (scaled (1 / size m) m)).IsProb := by
  have hN := size_pos' hne hm
  exact ⟨countOf_nonneg (allPos_scaled (one_div_pos.2 hN) hm),
    by rw [mass_countOf, size_scaled, one_div_mul_cancel hN.ne']⟩

/-- **The mean keeps the sum of the generator**: if everybody had the mean as power, the sum over
the humans of `certGen lam` of the power would be the same.

* `lam`: the parameter
* `m`, `hne`, `hm`: the group

The result is an equation. -/
theorem certGen_meanOf (lam : ℝ) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hm : AllPos m) :
    certGen lam (meanOf lam m) * size m = (m.map fun q => q.1 * certGen lam q.2).sum := by
  have hN := size_pos' hne hm
  rw [meanOf_eq lam hne hm, certGen_certEquiv lam (isProb_shares hne hm), countOf_scaled,
    Meas.expect_smul, expect_countOf, smul_eq_mul, mul_comm (1 / size m), mul_assoc,
    one_div_mul_cancel hN.ne', mul_one]

/-- Two powers are equal if their generators are, times a positive number.

* `lam`: the parameter
* `N`, `hN`: the positive number
* `x`, `y`: the powers
* `h`: the equation of the generators

The result is `x = y`. -/
theorem eq_of_certGen {lam N : ℝ} (hN : 0 < N) {x y : ℝ}
    (h : certGen lam x * N = certGen lam y * N) : x = y :=
  (certGen_strictMono lam).injective (mul_right_cancel₀ hN.ne' h)

/-- **Every member of the family is a mean.**

* `lam`: the parameter

The result is `IsMean (meanOf lam)`. -/
theorem isMean_meanOf (lam : ℝ) : IsMean (meanOf lam) where
  one ω x hω := by
    have e := certGen_meanOf lam (Multiset.singleton_ne_zero (ω, x)) (allPos_one hω x)
    rw [size_one, Multiset.map_singleton, Multiset.sum_singleton, mul_comm ω] at e
    exact eq_of_certGen hω e
  raise c m hne hm := by
    have hN := size_pos' hne hm
    have hne' : WholeAgg.raise c m ≠ 0 := fun h0 => hne (Multiset.map_eq_zero.1 h0)
    have hm' : AllPos (WholeAgg.raise c m) := fun q hq => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
      exact hm r hr
    obtain ⟨A, B, hAB⟩ := certGen_shift lam c
    have e := certGen_meanOf lam hne' hm'
    rw [size_raise] at e
    refine eq_of_certGen hN (e.trans ?_)
    rw [hAB, add_mul, mul_assoc, certGen_meanOf lam hne hm, WholeAgg.raise, Multiset.map_map]
    simp only [Function.comp, hAB]
    clear e hne' hm' hne hN
    induction m using Multiset.induction_on with
    | empty => simp [size]
    | cons q m ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih fun r hr => hm r (Multiset.mem_cons_of_mem hr),
        Multiset.map_cons, Multiset.sum_cons, show size (q ::ₘ m) = q.1 + size m from
          size_cons q.1 q.2 m]
      ring
  split ω ω' x m hω hω' hm := by
    have p1 : AllPos ((ω + ω', x) ::ₘ m) := allPos_cons (add_pos hω hω') hm
    have p2 : AllPos ((ω, x) ::ₘ (ω', x) ::ₘ m) := allPos_cons hω (allPos_cons hω' hm)
    have e1 := certGen_meanOf lam Multiset.cons_ne_zero p1
    have e2 := certGen_meanOf lam Multiset.cons_ne_zero p2
    have es : size ((ω, x) ::ₘ (ω', x) ::ₘ m) = size ((ω + ω', x) ::ₘ m) := by
      rw [size_cons, size_cons, size_cons, add_assoc]
    rw [es] at e2
    refine eq_of_certGen (size_pos' Multiset.cons_ne_zero p1) (e1.trans (Eq.trans ?_ e2.symm))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    ring
  sep q m m' hq hne hne' hm hm' e := by
    have hN := size_pos' hne hm
    have h1 := certGen_meanOf lam Multiset.cons_ne_zero (allPos_cons hq hm)
    have h2 := certGen_meanOf lam Multiset.cons_ne_zero (allPos_cons hq hm')
    have h3 := certGen_meanOf lam hne hm
    have h4 := certGen_meanOf lam hne' hm'
    rw [show size (q ::ₘ m) = q.1 + size m from size_cons q.1 q.2 m, Multiset.map_cons,
      Multiset.sum_cons] at h1
    rw [show size (q ::ₘ m') = q.1 + size m' from size_cons q.1 q.2 m', Multiset.map_cons,
      Multiset.sum_cons, ← e] at h2
    rw [← e] at h4
    rw [← (certGen_strictMono lam).le_iff_le, ← mul_le_mul_iff_left₀ (add_pos hq hN), h1, h2,
      add_le_add_iff_left, ← h3, ← h4, mul_le_mul_iff_left₀ hN, (certGen_strictMono lam).le_iff_le]

/-- Every mean over groups of people is a member of the family.

* `E`, `h`: a mean

The result is the parameter, and the equation for groups in which somebody is and all numbers are
positive. -/
theorem isMean_form {E : Multiset (ℝ × ℝ) → ℝ} (h : IsMean E) :
    ∃ lam, ∀ m, m ≠ 0 → AllPos m → E m = meanOf lam m := by
  obtain ⟨lam, hl⟩ := (certEquiv_iff _).1 h.isCertEquiv
  refine ⟨lam, fun m hne hm => ?_⟩
  have hN := size_pos' hne hm
  have hk := one_div_pos.2 hN
  have ps := allPos_scaled hk hm
  rw [meanOf_eq lam hne hm, ← hl _ (isProb_shares hne hm), ← h.scaled hk hne hm]
  exact h.eq_of_count ps (allPos_canon (countOf_nonneg ps)) (countOf_canon _).symm

/-- **The means over groups of people are exactly the family `meanOf`.**

* `E`: a value of groups

The result is the equivalence, for groups in which somebody is and all numbers are positive. -/
theorem isMean_iff (E : Multiset (ℝ × ℝ) → ℝ) :
    IsMean E ↔ ∃ lam, ∀ m, m ≠ 0 → AllPos m → E m = meanOf lam m := by
  refine ⟨isMean_form, ?_⟩
  rintro ⟨lam, h⟩
  have hM := isMean_meanOf lam
  have hr : ∀ {c : ℝ} {m : Multiset (ℝ × ℝ)}, AllPos m → AllPos (raise c m) := by
    intro c m hm q hq
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    exact hm r hr
  refine ⟨fun ω x hω => ?_, fun c m hne hm => ?_, fun ω ω' x m hω hω' hm => ?_,
    fun q m m' hq hne hne' hm hm' e => ?_⟩
  · rw [h _ (Multiset.singleton_ne_zero _) (allPos_one hω x), hM.one _ _ hω]
  · have hne' : raise c m ≠ 0 := fun h0 => hne (Multiset.map_eq_zero.1 h0)
    rw [h _ hne' (hr hm), hM.raise _ _ hne hm, h _ hne hm]
  · rw [h _ Multiset.cons_ne_zero (allPos_cons (q := (ω + ω', x)) (add_pos hω hω') hm),
      h _ Multiset.cons_ne_zero (allPos_cons (q := (ω, x)) hω (allPos_cons (q := (ω', x)) hω' hm)),
      hM.split _ _ _ _ hω hω' hm]
  · rw [h _ Multiset.cons_ne_zero (allPos_cons hq hm),
      h _ Multiset.cons_ne_zero (allPos_cons hq hm'),
      h _ hne hm, h _ hne' hm', hM.sep _ _ _ hq hne hne' hm hm' e]

end Births

end SafeAgents
