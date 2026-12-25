import Trial.Power.WholeAggForm

/-!
# Trial: the axioms on aggregate power are independent

For each of the axioms (P1) to (P5) of `WholeAggRule.lean`, a function on profiles that meets the
other four and not this one. So none of the five follows from the others, and each says something
of its own about the form of `WholeAggForm.lean`:

| Axiom | A function that meets only the others |
|---|---|
| (P1) split | the weights are ignored: `−log₂ ∑_h 2^(−I_h)` (`exists_not_split`) |
| (P2) separable | `ξ` depends on the total weight (`exists_not_separable`) |
| (P3) ratio | another scale: `1/∑_h (ω_h/(1 + I_h)) − 1` (`exists_not_ratio`) |
| (P4) no compensation | `ξ = −1`: `log₂ ∑_h ω_h 2^(I_h)` (`exists_not_noComp`) |
| (P5) unit | the form plus 1 (`exists_not_unit`) |

Every function on profiles belongs to an aggregate power on hierarchies (`hasProfile_profileAgg`,
`WholeAggHier.lean`), so the axioms are independent there too.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeAgg

open WholeLow

/-- one player is a profile.

* `ω`: the weight (implicit)
* `hω`: it is positive
* `x`: the power (implicit)
* `hx`: it is at least 0

The result is `IsProfile {(ω, x)}`. -/
theorem isProfile_singleton {ω : ℝ} (hω : 0 < ω) {x : ℝ} (hx : 0 ≤ x) : IsProfile {(ω, x)} :=
  ⟨Multiset.singleton_ne_zero _, fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hω,
    fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hx⟩

/-- a profile with one more player is a profile.

* `q`: the player (implicit)
* `hq`: its weight is positive
* `hq'`: its power is at least 0
* `m`: the profile (implicit)
* `hm`: it is one

The result is `IsProfile (q ::ₘ m)`. -/
theorem IsProfile.cons {q : ℝ × ℝ} (hq : 0 < q.1) (hq' : 0 ≤ q.2) {m : Multiset (ℝ × ℝ)}
    (hm : IsProfile m) : IsProfile (q ::ₘ m) :=
  ⟨Multiset.cons_ne_zero, fun r hr => by
    rcases Multiset.mem_cons.1 hr with rfl | hr
    · exact hq
    · exact hm.weight_pos r hr, fun r hr => by
    rcases Multiset.mem_cons.1 hr with rfl | hr
    · exact hq'
    · exact hm.power_nonneg r hr⟩

/-- **(P1) does not follow from the others**: ignore the weights.

The result is a function on profiles that meets (P2) to (P5) and not (P1). -/
theorem exists_not_split : ∃ Φ : Multiset (ℝ × ℝ) → ℝ, ¬ AxiomSplit Φ ∧ AxiomSeparable Φ ∧
    AxiomRatio Φ ∧ AxiomNoComp Φ ∧ AxiomUnit Φ := by
  -- the profile with all weights 1
  obtain ⟨f, hf⟩ : ∃ f : Multiset (ℝ × ℝ) → Multiset (ℝ × ℝ),
      ∀ m, f m = m.map fun q => (1, q.2) := ⟨_, fun _ => rfl⟩
  have hcons : ∀ q m, f (q ::ₘ m) = (1, q.2) ::ₘ f m := fun q m => by
    rw [hf, Multiset.map_cons, hf]
  have hp : ∀ {m}, IsProfile m → IsProfile (f m) := fun {m} hm => by
    rw [hf]
    refine ⟨fun e => hm.ne_zero (Multiset.map_eq_zero.1 e), fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hq
      exact one_pos
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
      exact hm.power_nonneg r hr
  have h1 : ∀ x : ℝ, f {(1, x)} = {(1, x)} := fun x => by rw [hf, Multiset.map_singleton]
  refine ⟨fun m => aggOf 1 (f m), fun h => ?_, fun q m m' _ hq' hm hm' => ?_, fun c m hc hm => ?_,
    ⟨1, aggOf 1 {(1, 0)}, {(1, 0)}, one_pos, isProfile_singleton one_pos le_rfl, fun x _ => ?_⟩,
    fun x _ => ?_⟩
  · -- one player of weight 2 has the value of one of weight 1, two players do not
    have e := h 1 1 0 0 (IsProfile.cons one_pos le_rfl (isProfile_singleton one_pos le_rfl))
    simp only [hcons, hf, Multiset.map_zero] at e
    rw [aggOf, aggOf, aggLow_cons, aggLow_cons, aggLow_cons] at e
    simp only [lowOf_zero, aggLow, Multiset.map_zero, Multiset.sum_zero, levelL] at e
    norm_num at e
  · show aggOf 1 (f _) ≤ aggOf 1 (f _) ↔ _
    rw [hcons, hcons]
    exact aggOf_separable one_ne_zero (1, q.2) _ _ one_pos hq' (hp hm) (hp hm')
  · have e : f (raise c m) = raise c (f m) := by
      simp only [hf, raise, Multiset.map_map, Function.comp_def]
    show aggOf 1 (f _) = _
    rw [e]
    exact aggOf_ratio one_ne_zero c _ hc (hp hm)
  · show aggOf 1 (f _) ≤ _
    rw [hcons, h1]
    exact aggOf_cons_le one_pos one_pos (Multiset.singleton_ne_zero _)
      (isProfile_singleton one_pos le_rfl).weight_pos
  · show aggOf 1 (f _) = x
    rw [h1, aggOf_one one_ne_zero]

/-- **(P2) does not follow from the others**: let the exponent depend on the total weight.

The result is a function on profiles that meets (P1) and (P3) to (P5) and not (P2). -/
theorem exists_not_separable : ∃ Φ : Multiset (ℝ × ℝ) → ℝ, ¬ AxiomSeparable Φ ∧ AxiomSplit Φ ∧
    AxiomRatio Φ ∧ AxiomNoComp Φ ∧ AxiomUnit Φ := by
  -- the exponent: 1 plus the total weight
  obtain ⟨w, hw⟩ : ∃ w : Multiset (ℝ × ℝ) → ℝ, ∀ m, w m = 1 + (m.map Prod.fst).sum :=
    ⟨_, fun _ => rfl⟩
  have hpos : ∀ {m}, IsProfile m → 0 < w m := fun {m} hm => by
    rw [hw]
    refine add_pos_of_pos_of_nonneg one_pos (Multiset.sum_nonneg fun x hx => ?_)
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
    exact (hm.weight_pos q hq).le
  have hsplit : AxiomSplit fun m => aggOf (w m) m := fun ω ω' x m hm => by
    have e : w ((ω + ω', x) ::ₘ m) = w ((ω, x) ::ₘ (ω', x) ::ₘ m) := by
      simp only [hw, Multiset.map_cons, Multiset.sum_cons, add_assoc]
    show aggOf (w _) _ = aggOf (w _) _
    rw [e]
    exact aggOf_split _ ω ω' x m hm
  have hratio : AxiomRatio fun m => aggOf (w m) m := fun c m hc hm => by
    have e : w (raise c m) = w m := by
      simp only [hw, raise, Multiset.map_map, Function.comp_def]
    show aggOf (w _) _ = _
    rw [e]
    exact aggOf_ratio (hpos hm).ne' c m hc hm
  have hno : AxiomNoComp fun m => aggOf (w m) m := by
    refine ⟨1, aggOf 3 {(1, 0)}, {(1, 0)}, one_pos, isProfile_singleton one_pos le_rfl,
      fun x _ => ?_⟩
    have e : w ((1, x) ::ₘ {(1, 0)}) = 3 := by
      rw [hw, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton]
      norm_num
    show aggOf (w _) _ ≤ _
    rw [e]
    exact aggOf_cons_le (by norm_num) one_pos (Multiset.singleton_ne_zero _)
      (isProfile_singleton one_pos le_rfl).weight_pos
  have hunit : AxiomUnit fun m => aggOf (w m) m := fun x hx =>
    aggOf_one (hpos (isProfile_singleton one_pos hx)).ne' x
  refine ⟨_, fun h => ?_, hsplit, hratio, hno, hunit⟩
  -- otherwise one exponent would serve players of weight 2 and of weight 4
  obtain ⟨ξ, _, e⟩ := (aggAxioms_iff _).1 ⟨hsplit, h, hratio, hno, hunit⟩
  have e2 := e _ (isProfile_singleton (ω := 2) two_pos le_rfl)
  have e4 := e _ (isProfile_singleton (ω := 4) four_pos le_rfl)
  have w2 : w {((2 : ℝ), (0 : ℝ))} = 3 := by
    rw [hw, Multiset.map_singleton, Multiset.sum_singleton]
    norm_num
  have w4 : w {((4 : ℝ), (0 : ℝ))} = 5 := by
    rw [hw, Multiset.map_singleton, Multiset.sum_singleton]
    norm_num
  have l4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)]
  simp only [w2, w4, aggOf, aggLow_singleton, lowOf_zero, mul_one, levelL, l4,
    Real.logb_self_eq_one one_lt_two] at e2 e4
  norm_num at e2 e4
  linarith

/-- **(P3) does not follow from the others**: another scale, `1/∑_h (ω_h/(1 + I_h)) − 1`.

The result is a function on profiles that meets (P1), (P2), (P4) and (P5) and not (P3). -/
theorem exists_not_ratio : ∃ Φ : Multiset (ℝ × ℝ) → ℝ, ¬ AxiomRatio Φ ∧ AxiomSplit Φ ∧
    AxiomSeparable Φ ∧ AxiomNoComp Φ ∧ AxiomUnit Φ := by
  obtain ⟨u, hu⟩ : ∃ u : Multiset (ℝ × ℝ) → ℝ, ∀ m, u m = (m.map fun q => q.1 / (1 + q.2)).sum :=
    ⟨_, fun _ => rfl⟩
  have hcons : ∀ q m, u (q ::ₘ m) = q.1 / (1 + q.2) + u m := fun q m => by
    rw [hu, Multiset.map_cons, Multiset.sum_cons, hu]
  have hone : ∀ q : ℝ × ℝ, u {q} = q.1 / (1 + q.2) := fun q => by
    rw [hu, Multiset.map_singleton, Multiset.sum_singleton]
  have hterm : ∀ {q : ℝ × ℝ}, 0 < q.1 → 0 ≤ q.2 → 0 < q.1 / (1 + q.2) := fun hq hq' =>
    div_pos hq (by linarith)
  have hpos : ∀ {m}, IsProfile m → 0 < u m := fun {m} hm => by
    obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hm.ne_zero
    obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hq
    rw [hcons]
    refine add_pos_of_pos_of_nonneg (hterm (hm.weight_pos q hq) (hm.power_nonneg q hq)) ?_
    rw [hu]
    refine Multiset.sum_nonneg fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hr' : r ∈ q ::ₘ n := Multiset.mem_cons_of_mem hr
    exact (hterm (hm.weight_pos r hr') (hm.power_nonneg r hr')).le
  have hle : ∀ {x y : ℝ}, 0 < x → 0 < y → (1 / x - 1 ≤ 1 / y - 1 ↔ y ≤ x) := fun hx hy => by
    rw [sub_le_sub_iff_right, one_div_le_one_div hx hy]
  refine ⟨fun m => 1 / u m - 1, fun h => ?_, fun ω ω' x m _ => ?_, fun q m m' hq hq' hm hm' => ?_,
    ⟨1, 1 / u {(1, 0)} - 1, {(1, 0)}, one_pos, isProfile_singleton one_pos le_rfl,
      fun x hx => ?_⟩, fun x hx => ?_⟩
  · have e := h 1 {(2, 0)} zero_le_one (isProfile_singleton two_pos le_rfl)
    simp only [raise, Multiset.map_singleton, hone] at e
    norm_num at e
  · show 1 / u _ - 1 = 1 / u _ - 1
    rw [hcons, hcons, hcons]
    ring
  · show 1 / u _ - 1 ≤ 1 / u _ - 1 ↔ 1 / u _ - 1 ≤ 1 / u _ - 1
    have hq2 := hterm hq hq'
    rw [hcons, hcons, hle (add_pos hq2 (hpos hm)) (add_pos hq2 (hpos hm')),
      hle (hpos hm) (hpos hm'), add_le_add_iff_left]
  · have h0 := hpos (isProfile_singleton one_pos le_rfl)
    have h1 := hterm (q := (1, x)) one_pos hx
    show 1 / u _ - 1 ≤ _
    rw [hcons, hle (add_pos h1 h0) h0]
    linarith
  · show 1 / u _ - 1 = x
    rw [hone, one_div_one_div]
    ring

/-- **(P4) does not follow from the others**: a negative exponent.

The result is a function on profiles that meets (P1) to (P3) and (P5) and not (P4). -/
theorem exists_not_noComp : ∃ Φ : Multiset (ℝ × ℝ) → ℝ, ¬ AxiomNoComp Φ ∧ AxiomSplit Φ ∧
    AxiomSeparable Φ ∧ AxiomRatio Φ ∧ AxiomUnit Φ := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  have hunit : AxiomUnit (aggOf (-1)) := fun x _ => aggOf_one hne x
  refine ⟨aggOf (-1), fun h => ?_, aggOf_split _, aggOf_separable hne, aggOf_ratio hne, hunit⟩
  obtain ⟨ξ, hξ, e⟩ := (aggAxioms_iff _).1
    ⟨aggOf_split _, aggOf_separable hne, aggOf_ratio hne, h, hunit⟩
  have := aggOf_unique e
  linarith

/-- **(P5) does not follow from the others**: add a constant.

The result is a function on profiles that meets (P1) to (P4) and not (P5). -/
theorem exists_not_unit : ∃ Φ : Multiset (ℝ × ℝ) → ℝ, ¬ AxiomUnit Φ ∧ AxiomSplit Φ ∧
    AxiomSeparable Φ ∧ AxiomRatio Φ ∧ AxiomNoComp Φ := by
  obtain ⟨h1, h2, h3⟩ := (aggForms_iff fun m => aggOf 1 m + 1).2 ⟨1, 1, one_ne_zero, fun _ _ => rfl⟩
  refine ⟨_, fun h => ?_, h1, h2, h3,
    ⟨1, aggOf 1 {(1, 0)} + 1, {(1, 0)}, one_pos, isProfile_singleton one_pos le_rfl,
      fun x _ => ?_⟩⟩
  · have e := h 0 le_rfl
    simp only [aggOf_one one_ne_zero] at e
    norm_num at e
  · show aggOf 1 _ + 1 ≤ _
    rw [add_le_add_iff_right]
    exact aggOf_cons_le one_pos one_pos (Multiset.singleton_ne_zero _)
      (isProfile_singleton one_pos le_rfl).weight_pos

end WholeAgg

end SafeAgents
