import SafeAgents.Power.Axioms.SemiMarkovReadings

/-!
# (M7) with the profiles that its argument reads: (I6n) conflicts with (I2a)

The claims `FindingI6nI2aSM` (`Trial/Power/SemiMarkovReadings.lean`) and `FindingI6nI2aTick`
(`Trial/Power/TickReadings.lean`) say that no individual power meets (I2a) and (I6n) where the
profiles `{1, y, y}` for `y ∈ (0, 1)`, `{1, 1, 1}` and `{1, 1}` are realised.  The argument of
`notes/tick-domain.md`, Section 3.3, (M7), reads three more profiles: `I(1, 1, 1) > I(1, 1, 0) =
I(1, 1)` needs `{1, 1, 0}`, and `I(1, t, t) → I(1, 0, 0) = I(1, 0) < I(1, 1)` as `t → 0` needs
`{1, 0, 0}` and `{1, 0}`.  With these three realised the conflict holds; (I1a) and the scaled
profiles that the claims assume are not used.

## What is here

* `I6nI2a.conflict`: the argument for a relation `R` between profiles and powers, with (I4b),
  the two parts of (I2a) and (I6n) stated for `R`; it serves both domains (`R = SMIPAt C I`,
  `R = TickIPAt C I`).
* `I6nI2a.conflict_of_ones`: the same where every profile `m · {1} + k · {y}` with `m ≥ 1` and
  `y ∈ [0, 1]` is related to a power (for the gadgets of `I6nI2aPow.lean`).
* `FindingI6nI2aSMZero`, `FindingI6nI2aTickZero`: the two claims with the three profiles added
  and without (I1a) and the scaled profiles (ruling 112, the repairs);
  `findingI6nI2aSMZero`, `findingI6nI2aTickZero`: they hold.

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace I6nI2a

/-- the profile `2 · {1}` with no entry below 1 is `{1, 1}`. -/
private theorem rep2 : (Multiset.replicate 2 (1 : ℝ) + 0) = {1, 1} := rfl

/-- the profile `1 · {1} + {y, y}` is `{1, y, y}`.

* `y`: the entry below 1 -/
private theorem rep1 (y : ℝ) : (Multiset.replicate 1 (1 : ℝ) + {y, y}) = {1, y, y} := rfl

/-- the scaling of `2 · {1}` with no entry below 1 is `{1, 1}`.

* `γ`: the factor -/
private theorem rep2map (γ : ℝ) :
    (Multiset.replicate 2 (1 : ℝ) + (0 : Multiset ℝ).map fun a => γ * a) = {1, 1} := rfl

/-- the scaling of `1 · {1} + {y, y}` is `{1, γ y, γ y}`.

* `γ`: the factor
* `y`: the entry below 1 -/
private theorem rep1map (γ y : ℝ) :
    (Multiset.replicate 1 (1 : ℝ) + ({y, y} : Multiset ℝ).map fun a => γ * a)
      = {1, γ * y, γ * y} := rfl

/-- **(I6n) conflicts with (I2a), for a relation between profiles and powers**: if `R` relates
the profiles `{1, y, y}` for `y ∈ (0, 1)`, `{1, 1, 1}`, `{1, 1}`, `{1, 1, 0}`, `{1, 0, 0}` and
`{1, 0}` to powers, then (I4b), the two parts of (I2a) and (I6n) for `R` cannot all hold.

The argument of (M7): `I(1, 1) = I(1, 1, 0) < I(1, 1, 1)` and `I(1, 0, 0) = I(1, 0) < I(1, 1)`.
If `I(1, 1) < I(1, y, y)` for some `y < 1`, (I6n) gives `I(1, 1) < I(1, γ y, γ y)` for every
`γ ∈ (0, 1)`, against the continuity at `{1, 0, 0}`.  So `I(1, y, y) ≤ I(1, 1) < I(1, 1, 1)` for
every `y < 1`, against the continuity at `{1, 1, 1}`.

* `R`: the relation between a profile of capabilities and a power (`SMIPAt C I`,
  `TickIPAt C I`)
* `h4b`: (I4b) for `R`: one more entry 0 does not change the power
* `hmono`: the first part of (I2a) for `R`: strictly increasing in one entry
* `hcont`: the second part of (I2a) for `R`: continuous for `NearProfile`
* `h6n`: (I6n) for `R`: the scaling of the entries below 1 keeps the strict order
* `hy`: every profile `{1, y, y}` with `y ∈ (0, 1)` is related to a power
* `h111`, `h11`, `h110`, `h100`, `h10`: the profiles `{1, 1, 1}`, `{1, 1}`, `{1, 1, 0}`,
  `{1, 0, 0}` and `{1, 0}` are related to powers

The result is `False`: the hypotheses are contradictory. -/
theorem conflict {R : Multiset ℝ → ℝ → Prop}
    (h4b : ∀ (m : Multiset ℝ) (v v' : ℝ), R m v → R (0 ::ₘ m) v' → v = v')
    (hmono : ∀ (r : Multiset ℝ) (x y v w : ℝ), R (x ::ₘ r) v → R (y ::ₘ r) w → x < y →
      v < w)
    (hcont : ∀ (m : Multiset ℝ) (v : ℝ), R m v → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (m' : Multiset ℝ) (v' : ℝ), R m' v' → NearProfile δ m m' → |v' - v| < ε)
    (h6n : ∀ (k k' : ℕ) (x x' : Multiset ℝ) (γ v v' w w' : ℝ), 0 < γ → γ < 1 →
      (∀ a ∈ x, a < 1) → (∀ a ∈ x', a < 1) →
      R (Multiset.replicate k 1 + x) v → R (Multiset.replicate k' 1 + x') v' →
      R (Multiset.replicate k 1 + x.map fun a => γ * a) w →
      R (Multiset.replicate k' 1 + x'.map fun a => γ * a) w' → v < v' → w < w')
    (hy : ∀ y : ℝ, 0 < y → y < 1 → ∃ v, R {1, y, y} v)
    (h111 : ∃ v, R {1, 1, 1} v) (h11 : ∃ v, R {1, 1} v) (h110 : ∃ v, R {1, 1, 0} v)
    (h100 : ∃ v, R {1, 0, 0} v) (h10 : ∃ v, R {1, 0} v) : False := by
  obtain ⟨v₃, h3⟩ := h111
  obtain ⟨v₂, h2⟩ := h11
  obtain ⟨a₁, hA⟩ := h110
  obtain ⟨b₁, hB⟩ := h100
  obtain ⟨c₁, hC⟩ := h10
  -- the three profiles with an entry 0, with that entry first
  have eA : ({1, 1, 0} : Multiset ℝ) = 0 ::ₘ {1, 1} :=
    Multiset.coe_eq_coe.2 (List.perm_append_comm (l₁ := [1, 1]) (l₂ := [0]))
  have eB : ({1, 0, 0} : Multiset ℝ) = 0 ::ₘ {1, 0} := Multiset.cons_swap 1 0 {0}
  have eC : ({1, 0} : Multiset ℝ) = 0 ::ₘ {1} := Multiset.pair_comm 1 0
  have hA' : R (0 ::ₘ {1, 1}) a₁ := eA ▸ hA
  have hB' : R (0 ::ₘ {1, 0}) b₁ := eB ▸ hB
  have hC' : R (0 ::ₘ {1}) c₁ := eC ▸ hC
  -- `I(1, 1) = I(1, 1, 0) < I(1, 1, 1)`
  have h23 : v₂ < v₃ := by
    have e : v₂ = a₁ := h4b {1, 1} v₂ a₁ h2 hA'
    have l : a₁ < v₃ := hmono {1, 1} 0 1 a₁ v₃ hA' h3 zero_lt_one
    linarith
  -- `I(1, 0, 0) = I(1, 0) < I(1, 1)`
  have hb2 : b₁ < v₂ := by
    have e : c₁ = b₁ := h4b {1, 0} c₁ b₁ hC hB'
    have l : c₁ < v₂ := hmono {1} 0 1 c₁ v₂ hC' h2 zero_lt_one
    linarith
  -- every power of `{1, y, y}` with `y < 1` is at most `I(1, 1)`
  have hle : ∀ y : ℝ, 0 < y → y < 1 → ∀ u : ℝ, R {1, y, y} u → u ≤ v₂ := by
    intro y hy0 hy1 u hu
    by_contra hlt
    have hlt' : v₂ < u := not_le.1 hlt
    obtain ⟨δ, hδ, hnear⟩ := hcont {1, 0, 0} b₁ hB (v₂ - b₁) (by linarith)
    have hγ0 : 0 < min (1 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (by linarith)
    have hγ1 : min (1 / 2 : ℝ) (δ / 2) < 1 :=
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hγδ : min (1 / 2 : ℝ) (δ / 2) ≤ δ / 2 := min_le_right _ _
    have hprod0 : 0 < min (1 / 2 : ℝ) (δ / 2) * y := mul_pos hγ0 hy0
    have hsub : 0 < min (1 / 2 : ℝ) (δ / 2) * (1 - y) := mul_pos hγ0 (sub_pos.2 hy1)
    have hprod1 : min (1 / 2 : ℝ) (δ / 2) * y < 1 := by nlinarith
    have hprodδ : min (1 / 2 : ℝ) (δ / 2) * y < δ := by nlinarith
    obtain ⟨w, hw⟩ := hy _ hprod0 hprod1
    have h6 : v₂ < w := h6n 2 1 0 {y, y} (min (1 / 2 : ℝ) (δ / 2)) v₂ u v₂ w hγ0 hγ1
      (fun a ha => absurd ha (Multiset.notMem_zero a))
      (fun a ha => by
        have e : a = y := by simpa using ha
        rw [e]; exact hy1)
      (by rw [rep2]; exact h2) (by rw [rep1]; exact hu)
      (by rw [rep2map]; exact h2) (by rw [rep1map]; exact hw) hlt'
    have hz : |(0 : ℝ) - min (1 / 2 : ℝ) (δ / 2) * y| < δ := by
      rw [zero_sub, abs_neg, abs_of_pos hprod0]; exact hprodδ
    have hn := hnear {1, min (1 / 2 : ℝ) (δ / 2) * y, min (1 / 2 : ℝ) (δ / 2) * y} w hw
      ⟨[1, 0, 0], [1, min (1 / 2 : ℝ) (δ / 2) * y, min (1 / 2 : ℝ) (δ / 2) * y], rfl, rfl,
        List.Forall₂.cons (by rw [sub_self, abs_zero]; exact hδ)
          (List.Forall₂.cons hz (List.Forall₂.cons hz List.Forall₂.nil))⟩
    have := (abs_lt.1 hn).2
    linarith
  -- against the continuity at `{1, 1, 1}`
  obtain ⟨δ, hδ, hnear⟩ := hcont {1, 1, 1} v₃ h3 (v₃ - v₂) (by linarith)
  have hy0 : 0 < max (1 / 2 : ℝ) (1 - δ / 2) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hy1 : max (1 / 2 : ℝ) (1 - δ / 2) < 1 := max_lt (by norm_num) (by linarith)
  have hyδ : 1 - δ / 2 ≤ max (1 / 2 : ℝ) (1 - δ / 2) := le_max_right _ _
  obtain ⟨u, hu⟩ := hy _ hy0 hy1
  have hz : |(1 : ℝ) - max (1 / 2 : ℝ) (1 - δ / 2)| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
  have hn := hnear {1, max (1 / 2 : ℝ) (1 - δ / 2), max (1 / 2 : ℝ) (1 - δ / 2)} u hu
    ⟨[1, 1, 1], [1, max (1 / 2 : ℝ) (1 - δ / 2), max (1 / 2 : ℝ) (1 - δ / 2)], rfl, rfl,
      List.Forall₂.cons (by rw [sub_self, abs_zero]; exact hδ)
        (List.Forall₂.cons hz (List.Forall₂.cons hz List.Forall₂.nil))⟩
  have h1 := (abs_lt.1 hn).1
  have h2' := hle _ hy0 hy1 u hu
  linarith

/-- **(I6n) conflicts with (I2a) where the profiles of ones and of one more value are related
to powers**: `I6nI2a.conflict` with its six profiles read from one family, the profiles
`m · {1} + k · {y}` with `m ≥ 1` and `y ∈ [0, 1]` (`{1, y, y}`, `{1, 1, 1}`, `{1, 1}`,
`{1, 1, 0}`, `{1, 0, 0}`, `{1, 0}`), which one gadget realises on each domain.

* `R`: the relation between a profile of capabilities and a power
* `h4b`: (I4b) for `R`
* `hmono`: the first part of (I2a) for `R`
* `hcont`: the second part of (I2a) for `R`
* `h6n`: (I6n) for `R`
* `hreal`: every profile `m · {1} + k · {y}` with `m ≥ 1` and `y ∈ [0, 1]` is related to a
  power

The result is `False`: the hypotheses are contradictory. -/
theorem conflict_of_ones {R : Multiset ℝ → ℝ → Prop}
    (h4b : ∀ (m : Multiset ℝ) (v v' : ℝ), R m v → R (0 ::ₘ m) v' → v = v')
    (hmono : ∀ (r : Multiset ℝ) (x y v w : ℝ), R (x ::ₘ r) v → R (y ::ₘ r) w → x < y →
      v < w)
    (hcont : ∀ (m : Multiset ℝ) (v : ℝ), R m v → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (m' : Multiset ℝ) (v' : ℝ), R m' v' → NearProfile δ m m' → |v' - v| < ε)
    (h6n : ∀ (k k' : ℕ) (x x' : Multiset ℝ) (γ v v' w w' : ℝ), 0 < γ → γ < 1 →
      (∀ a ∈ x, a < 1) → (∀ a ∈ x', a < 1) →
      R (Multiset.replicate k 1 + x) v → R (Multiset.replicate k' 1 + x') v' →
      R (Multiset.replicate k 1 + x.map fun a => γ * a) w →
      R (Multiset.replicate k' 1 + x'.map fun a => γ * a) w' → v < v' → w < w')
    (hreal : ∀ (m k : ℕ) (y : ℝ), 0 < m → 0 ≤ y → y ≤ 1 →
      ∃ v, R (Multiset.replicate m 1 + Multiset.replicate k y) v) : False :=
  conflict h4b hmono hcont h6n (fun y hy0 hy1 => hreal 1 2 y one_pos hy0.le hy1.le)
    (hreal 3 0 0 (by norm_num) le_rfl zero_le_one)
    (hreal 2 0 0 (by norm_num) le_rfl zero_le_one)
    (hreal 2 1 0 (by norm_num) le_rfl zero_le_one)
    (hreal 1 2 0 one_pos le_rfl zero_le_one) (hreal 1 1 0 one_pos le_rfl zero_le_one)

end I6nI2a

/-- **(M7) on the SemiMarkov domain with the profiles that its argument reads** (ruling 112, the
repair of `FindingI6nI2aSM`): (I6n) conflicts with (I2a) where, beside the profiles of
`FindingI6nI2aSM`, the profiles `{1, 1, 0}`, `{1, 0, 0}` and `{1, 0}` are realised.  The argument
compares `I(1, y, y)` with `I(1, 1)`: it needs `I(1, 1, 1) > I(1, 1, 0) = I(1, 1)` and
`I(1, t, t) → I(1, 0, 0) = I(1, 0) < I(1, 1)` as `t → 0`, so these three profiles; (I1a) and
`ScaledRealisedSM`, which `FindingI6nI2aSM` assumes, are not used and not asked.
**Status**: [proved] (`findingI6nI2aSMZero`, 24 December 2026).

The claim has no parameters; inside it, for every capability object `C` and individual power `I`
on the general layer over ℝ, the hypotheses are: (I4b) on the domain (`AxiomI4bSM`), and the
profiles `{1, y, y}` for every `y ∈ (0, 1)`, `{1, 1, 1}`, `{1, 1}`, `{1, 1, 0}`, `{1, 0, 0}` and
`{1, 0}` are realised (`SMIPAt`).  Its conclusion: (I2a) and (I6n) (`AxiomI2aSM`, `AxiomI6nSM`)
do not both hold. -/
def FindingI6nI2aSMZero : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ), AxiomI4bSM C I →
    (∀ y : ℝ, 0 < y → y < 1 → ∃ v, SMIPAt C I {1, y, y} v) →
    (∃ v, SMIPAt C I {1, 1, 1} v) → (∃ v, SMIPAt C I {1, 1} v) →
    (∃ v, SMIPAt C I {1, 1, 0} v) → (∃ v, SMIPAt C I {1, 0, 0} v) →
    (∃ v, SMIPAt C I {1, 0} v) →
    ¬ (AxiomI2aSM C I ∧ AxiomI6nSM C I)

/-- **`FindingI6nI2aSMZero` holds** [proved]: by `I6nI2a.conflict` with the relation
`SMIPAt C I`.

It has no parameters; the result is the claim `FindingI6nI2aSMZero`. -/
theorem findingI6nI2aSMZero : FindingI6nI2aSMZero :=
  fun C I h4 hy h111 h11 h110 h100 h10 h =>
    I6nI2a.conflict (R := SMIPAt C I) h4 h.1.1 h.1.2 h.2 hy h111 h11 h110 h100 h10

/-- **(M7) on the Tick domain with the profiles that its argument reads** (ruling 112, the
repair of `FindingI6nI2aTick`): (I6n) conflicts with (I2a) where, beside the profiles of
`FindingI6nI2aTick`, the profiles `{1, 1, 0}`, `{1, 0, 0}` and `{1, 0}` are realised; as
`FindingI6nI2aSMZero`.  (I1a) and `ScaledRealised`, which `FindingI6nI2aTick` assumes, are not
used and not asked.
**Status**: [proved] (`findingI6nI2aTickZero`, 24 December 2026).

The claim has no parameters; inside it, for every capability object `C` and individual power `I`
on the general layer over ℝ, the hypotheses are: (I4b) on the Tick domain (`AxiomI4bTick`), and
the profiles `{1, y, y}` for every `y ∈ (0, 1)`, `{1, 1, 1}`, `{1, 1}`, `{1, 1, 0}`, `{1, 0, 0}`
and `{1, 0}` are realised (`TickIPAt`).  Its conclusion: (I2a) and (I6n) (`AxiomI2aTick`,
`AxiomI6nTick`) do not both hold. -/
def FindingI6nI2aTickZero : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ), AxiomI4bTick C I →
    (∀ y : ℝ, 0 < y → y < 1 → ∃ v, TickIPAt C I {1, y, y} v) →
    (∃ v, TickIPAt C I {1, 1, 1} v) → (∃ v, TickIPAt C I {1, 1} v) →
    (∃ v, TickIPAt C I {1, 1, 0} v) → (∃ v, TickIPAt C I {1, 0, 0} v) →
    (∃ v, TickIPAt C I {1, 0} v) →
    ¬ (AxiomI2aTick C I ∧ AxiomI6nTick C I)

/-- **`FindingI6nI2aTickZero` holds** [proved]: by `I6nI2a.conflict` with the relation
`TickIPAt C I`.

It has no parameters; the result is the claim `FindingI6nI2aTickZero`. -/
theorem findingI6nI2aTickZero : FindingI6nI2aTickZero :=
  fun C I h4 hy h111 h11 h110 h100 h10 h =>
    I6nI2a.conflict (R := TickIPAt C I) h4 h.1.1 h.1.2 h.2 hy h111 h11 h110 h100 h10

end SafeAgents
