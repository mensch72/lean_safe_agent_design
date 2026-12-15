import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Functional-equation steps on values: F1, F2, F3 and F7

The steps of the necessity proofs of Phase A that need no model (`notes/phase-a-gac-ip.md`,
Section 9; plan task 3.8 (d)): statements on real functions, with Mathlib only, over ℝ
(decision 15). The results on models apply them through the realisation lemmas (the note's
steps R); no statement here speaks of models, capabilities or axioms.

* **F1** `lagSign`, with `lagSign_le_iff` (the note's Section 3, item (G), the lag-sign lemma):
  if `u` is continuous on `[0, 1]` and the sign of `u t − u s` is that of `u (t − s) − u 0` for
  `0 ≤ s < t ≤ 1`, the sign of `u d − u 0` is the same for all `d ∈ (0, 1]`. For step T1;
  `sign_sub_eq_of_lt_iff` turns two orderings into the hypothesis.
* **F2** `jensen_affine_Icc`: a function continuous on `[a, b]` that satisfies Jensen's equation
  there is affine there. For step T6 (the note's Section 6, step 3), and for F3.
* **F3** `halfLine_affine` (Section 6, step 4): `H` continuous on `[0, ∞)` such that, for every
  `t > s₀`, `H (u + t) − H u` does not depend on `u ≥ 0`, is affine on `[0, ∞)`. For step T6.
* **F7** `strictConvexOn_Icc_of_transfer` (Section 5.3, as adopted by ruling 98): `φ` continuous
  on `[a, b]` such that every spreading transfer within `[a, b]` between two distinct entries
  raises `φ x + φ y` is strictly convex on `[a, b]`. For the corrected part 2 of
  `FirstTheoremIP4S`, with `[a, b] = [0, γ_C]`.
* By-products: `convexOn_Icc_of_midpoint` and `strictConvexOn_Icc_of_midpoint`, Jensen's theorem
  on an interval (midpoint convexity and continuity give convexity), used by F7.

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).

**Mathlib and what is new.** Mathlib has neither Jensen's theorem on midpoint-convex functions nor
a result on Jensen's equation, and its Cauchy equation (`map_real_smul`: a continuous additive map
between real vector spaces is linear) asks additivity on the whole line, not on a half-line. All
statements here are new; the proofs use Mathlib's extreme value theorem
(`IsCompact.exists_isMaxOn`), its reduction of convexity to pairs `x < y`
(`LinearOrder.convexOn_of_lt`, `LinearOrder.strictConvexOn_of_lt`), `SignType.sign`, `Nat.floor`
and limits within an interval.

**Proofs.** One maximum principle serves F2 and F7: a function `g` continuous on `[x, y]`, with
`g x ≤ 0`, `g y ≤ 0` and `2 g ((p + q) / 2) ≤ g p + g q` for `p < q`, is at most 0 on `[x, y]`
(a maximiser `z₀` with `g z₀ > 0` would give the same value at `z₀ ± h`, `h` the distance to the
nearer end, and so at an end); with a strict inequality, `g < 0` inside. It is applied to the gap
between a function and its chord. F3 reduces to F2: shifting by one `T > max s₀ 0` makes
`H (u + t) − H u = H t − H 0` for all `t ≥ 0`, which gives Jensen's equation on every `[0, R]`.
F7 differs from the sketch of the note's Section 5.3 (convexity from a limit, then no affine
piece): one transfer and one limit at the midpoint give strict midpoint convexity, and the strict
maximum principle gives strict convexity. F1 follows the note, directly: multiples `k h` keep
the sign of `h` (sums of lags with one sign), and a multiple of `e / n` close to `d` has the sign
of `d` when that sign is not 0 (continuity), so `e` has it too.
-/

namespace SafeAgents

open Set Filter Topology

/-! ### The maximum principle for midpoint-convex functions -/

/-- **maximum principle**: a function continuous on `[x, y]`, at most 0 at both ends, with
`2 g ((p + q) / 2) ≤ g p + g q` for `p < q` in `[x, y]`, is at most 0 on `[x, y]` -/
private theorem nonpos_of_midpoint_Icc {g : ℝ → ℝ} {x y : ℝ} (hg : ContinuousOn g (Icc x y))
    (hx : g x ≤ 0) (hy : g y ≤ 0)
    (hmid : ∀ p ∈ Icc x y, ∀ q ∈ Icc x y, p < q → 2 * g ((p + q) / 2) ≤ g p + g q) :
    ∀ z ∈ Icc x y, g z ≤ 0 := by
  intro z hz
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨z₀, hz₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨z, hz⟩ hg
  rw [isMaxOn_iff] at hmax
  have hM : 0 < g z₀ := lt_of_lt_of_le hcon (hmax z hz)
  have hxz : x < z₀ := lt_of_le_of_ne hz₀.1 (by rintro rfl; linarith)
  have hzy : z₀ < y := lt_of_le_of_ne hz₀.2 (by rintro rfl; linarith)
  obtain ⟨h, hh⟩ : ∃ h, h = min (z₀ - x) (y - z₀) := ⟨_, rfl⟩
  have h1 : h ≤ z₀ - x := hh ▸ min_le_left _ _
  have h2 : h ≤ y - z₀ := hh ▸ min_le_right _ _
  have hpos : 0 < h := hh ▸ lt_min (by linarith) (by linarith)
  have hp : z₀ - h ∈ Icc x y := ⟨by linarith, by linarith⟩
  have hq : z₀ + h ∈ Icc x y := ⟨by linarith, by linarith⟩
  have key := hmid _ hp _ hq (by linarith)
  rw [show (z₀ - h + (z₀ + h)) / 2 = z₀ by ring] at key
  have hgp := hmax _ hp
  have hgq := hmax _ hq
  rcases min_choice (z₀ - x) (y - z₀) with hc | hc
  · rw [show z₀ - h = x by rw [hh, hc]; ring] at key
    linarith
  · rw [show z₀ + h = y by rw [hh, hc]; ring] at key
    linarith

/-- **strict maximum principle**: as `nonpos_of_midpoint_Icc` with a strict midpoint inequality;
then the function is negative inside `[x, y]` -/
private theorem neg_of_strict_midpoint_Ioo {g : ℝ → ℝ} {x y : ℝ}
    (hg : ContinuousOn g (Icc x y)) (hx : g x ≤ 0) (hy : g y ≤ 0)
    (hmid : ∀ p ∈ Icc x y, ∀ q ∈ Icc x y, p < q → 2 * g ((p + q) / 2) < g p + g q) :
    ∀ z ∈ Ioo x y, g z < 0 := by
  have hle := nonpos_of_midpoint_Icc hg hx hy fun p hp q hq hpq => (hmid p hp q hq hpq).le
  intro z hz
  by_contra hcon
  rw [not_lt] at hcon
  have hz0 : g z = 0 := le_antisymm (hle z (Ioo_subset_Icc_self hz)) hcon
  obtain ⟨h, hh⟩ : ∃ h, h = min (z - x) (y - z) := ⟨_, rfl⟩
  have h1 : h ≤ z - x := hh ▸ min_le_left _ _
  have h2 : h ≤ y - z := hh ▸ min_le_right _ _
  have hpos : 0 < h := hh ▸ lt_min (by linarith [hz.1]) (by linarith [hz.2])
  have hp : z - h ∈ Icc x y := ⟨by linarith, by linarith [hz.2]⟩
  have hq : z + h ∈ Icc x y := ⟨by linarith [hz.1], by linarith⟩
  have key := hmid _ hp _ hq (by linarith)
  rw [show (z - h + (z + h)) / 2 = z by ring, hz0] at key
  linarith [hle _ hp, hle _ hq]

/-! ### The gap between a function and its chord -/

/-- the gap between `f` at `z` and the chord of `f` over `[x, y]` -/
private noncomputable def chordGap (f : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  f z - (f x + (f y - f x) / (y - x) * (z - x))

private theorem chordGap_left (f : ℝ → ℝ) (x y : ℝ) : chordGap f x y x = 0 := by
  simp [chordGap]

private theorem chordGap_right (f : ℝ → ℝ) {x y : ℝ} (hxy : x ≠ y) : chordGap f x y y = 0 := by
  have : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  simp only [chordGap]
  field_simp
  ring

/-- the chord is affine, so the gap has the midpoint defect of `f` -/
private theorem chordGap_mid (f : ℝ → ℝ) (x y p q : ℝ) :
    2 * chordGap f x y ((p + q) / 2) - (chordGap f x y p + chordGap f x y q) =
      2 * f ((p + q) / 2) - (f p + f q) := by
  simp only [chordGap]
  ring

private theorem chordGap_comb (f : ℝ → ℝ) {x y : ℝ} (hxy : x ≠ y) {s t : ℝ} (hst : s + t = 1) :
    chordGap f x y (s * x + t * y) = f (s * x + t * y) - (s * f x + t * f y) := by
  have : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  obtain rfl : s = 1 - t := by linarith
  simp only [chordGap]
  field_simp
  ring

private theorem continuousOn_chordGap {f : ℝ → ℝ} {S : Set ℝ} (hf : ContinuousOn f S)
    (x y : ℝ) : ContinuousOn (chordGap f x y) S := by
  unfold chordGap
  fun_prop

private theorem comb_mem_Ioo {x y s t : ℝ} (hxy : x < y) (hs : 0 < s) (ht : 0 < t)
    (hst : s + t = 1) : s * x + t * y ∈ Ioo x y := by
  obtain rfl : s = 1 - t := by linarith
  constructor <;> nlinarith

/-! ### Jensen's theorem on an interval -/

/-- **Midpoint convexity and continuity give convexity** (Jensen's theorem, on an interval): a
function continuous on `[a, b]` with `2 f ((x + y) / 2) ≤ f x + f y` for `x < y` in `[a, b]` is
convex there.

Classical (J. L. W. V. Jensen, *Acta Mathematica* 30 (1906); the source not seen); not in
Mathlib, which derives convexity from slopes or derivatives. New here: the statement and the proof
(the maximum principle applied to the gap between `f` and a chord). -/
theorem convexOn_Icc_of_midpoint {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hmid : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → 2 * f ((x + y) / 2) ≤ f x + f y) :
    ConvexOn ℝ (Icc a b) f := by
  refine LinearOrder.convexOn_of_lt (convex_Icc a b) ?_
  intro x hx y hy hxy s t hs ht hst
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have h := nonpos_of_midpoint_Icc (continuousOn_chordGap (hf.mono hsub) x y)
    (chordGap_left f x y).le (chordGap_right f hxy.ne).le
    (fun p hp q hq hpq => by
      have := chordGap_mid f x y p q
      have := hmid p (hsub hp) q (hsub hq) hpq
      linarith)
    _ (Ioo_subset_Icc_self (comb_mem_Ioo hxy hs ht hst))
  rw [chordGap_comb f hxy.ne hst] at h
  simp only [smul_eq_mul]
  linarith

/-- **Strict midpoint convexity and continuity give strict convexity**: a function continuous on
`[a, b]` with `2 f ((x + y) / 2) < f x + f y` for `x < y` in `[a, b]` is strictly convex there.

The strict form of `convexOn_Icc_of_midpoint`; not in Mathlib. New here: the statement and the
proof (the strict maximum principle applied to the gap between `f` and a chord). -/
theorem strictConvexOn_Icc_of_midpoint {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hmid : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → 2 * f ((x + y) / 2) < f x + f y) :
    StrictConvexOn ℝ (Icc a b) f := by
  refine LinearOrder.strictConvexOn_of_lt (convex_Icc a b) ?_
  intro x hx y hy hxy s t hs ht hst
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have h := neg_of_strict_midpoint_Ioo (continuousOn_chordGap (hf.mono hsub) x y)
    (chordGap_left f x y).le (chordGap_right f hxy.ne).le
    (fun p hp q hq hpq => by
      have := chordGap_mid f x y p q
      have := hmid p (hsub hp) q (hsub hq) hpq
      linarith)
    _ (comb_mem_Ioo hxy hs ht hst)
  rw [chordGap_comb f hxy.ne hst] at h
  simp only [smul_eq_mul]
  linarith

/-! ### F2: Jensen's equation on an interval -/

/-- **F2: a continuous solution of Jensen's equation on an interval is affine there**: if `f` is
continuous on `[a, b]` and `f ((x + y) / 2) = (f x + f y) / 2` for `x, y ∈ [a, b]`, then
`f x = c x + d` on `[a, b]` for some `c` and `d`.

Step F2 of `notes/phase-a-gac-ip.md`, Section 9; used in Section 6, step 3 (for
`ψ_c = f (c · f⁻¹ (·))` on `[0, f γ]`), and here for F3. Classical; not in Mathlib. New here: the
statement and the proof (the maximum principle for the gap between `f` and its chord over
`[a, b]`, and for its negative). -/
theorem jensen_affine_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hJ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f ((x + y) / 2) = (f x + f y) / 2) :
    ∃ c d : ℝ, ∀ x ∈ Icc a b, f x = c * x + d := by
  rcases lt_or_ge a b with hab | hab
  · have hmid : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p < q →
        2 * chordGap f a b ((p + q) / 2) = chordGap f a b p + chordGap f a b q := by
      intro p hp q hq _
      have := chordGap_mid f a b p q
      have := hJ p hp q hq
      linarith
    have hcont := continuousOn_chordGap hf a b
    have hle := nonpos_of_midpoint_Icc hcont (chordGap_left f a b).le
      (chordGap_right f hab.ne).le fun p hp q hq hpq => (hmid p hp q hq hpq).le
    have hge := nonpos_of_midpoint_Icc (g := fun z => -chordGap f a b z) hcont.neg
      (by simp [chordGap_left]) (by simp [chordGap_right f hab.ne])
      fun p hp q hq hpq => by have := hmid p hp q hq hpq; linarith
    refine ⟨(f b - f a) / (b - a), f a - (f b - f a) / (b - a) * a, fun x hx => ?_⟩
    have h1 := hle x hx
    have h2 := hge x hx
    simp only [chordGap] at h1 h2
    linarith
  · refine ⟨0, f a, fun x hx => ?_⟩
    rw [le_antisymm (hx.2.trans hab) hx.1]
    ring

/-! ### F3: the shift equation on a half-line -/

/-- **F3: the shift equation on a half-line**: if `H` is continuous on `[0, ∞)` and, for every
`t > s₀`, the difference `H (u + t) − H u` does not depend on `u ≥ 0`, then `H` is affine on
`[0, ∞)`. Any real `s₀` is allowed; the values of `H` at negative points are not read.

Step F3 of `notes/phase-a-gac-ip.md`, Section 9; Section 6, step 4, with
`H u = log f (γ e^{−u})` and `s₀ = −log γ`. A hypothesis of the form `H (u + t) − H u = a t`
gives this one at once. Not in Mathlib: its Cauchy equation (`map_real_smul`) asks additivity on
the whole line. New here: the statement and the proof (with one `T > max s₀ 0`,
`H (u + t) − H u = H t − H 0` for all `t ≥ 0`; hence Jensen's equation on every `[0, R]`, and F2,
`jensen_affine_Icc`). -/
theorem halfLine_affine {H : ℝ → ℝ} {s₀ : ℝ} (hH : ContinuousOn H (Ici 0))
    (hshift : ∀ t, s₀ < t → ∀ u, 0 ≤ u → ∀ v, 0 ≤ v → H (u + t) - H u = H (v + t) - H v) :
    ∃ a b : ℝ, ∀ u, 0 ≤ u → H u = a * u + b := by
  obtain ⟨T, hT⟩ : ∃ T, T = max s₀ 0 + 1 := ⟨_, rfl⟩
  have hT0 : 0 < T := by have := le_max_right s₀ 0; linarith
  have hTs : s₀ < T := by have := le_max_left s₀ 0; linarith
  -- additivity on the half-line
  have hadd : ∀ u, 0 ≤ u → ∀ t, 0 ≤ t → H (u + t) = H u + H t - H 0 := by
    intro u hu t ht
    have e1 := hshift (t + T) (by linarith) u hu 0 le_rfl
    have e2 := hshift T hTs (u + t) (by linarith) t ht
    rw [zero_add, ← add_assoc] at e1
    linarith
  -- Jensen's equation on every `[0, R]`
  have hJ : ∀ R, ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, H ((x + y) / 2) = (H x + H y) / 2 := by
    intro R x hx y hy
    have hm : 0 ≤ (x + y) / 2 := by linarith [hx.1, hy.1]
    have e1 := hadd _ hm _ hm
    have e2 := hadd x hx.1 y hy.1
    rw [add_halves] at e1
    linarith
  refine ⟨H 1 - H 0, H 0, fun u hu => ?_⟩
  obtain ⟨c, d, hcd⟩ := jensen_affine_Icc (hH.mono Icc_subset_Ici_self) (hJ (u + 1))
  have h0 := hcd 0 ⟨le_rfl, by linarith⟩
  have h1 := hcd 1 ⟨zero_le_one, by linarith⟩
  have hu' := hcd u ⟨hu, by linarith⟩
  rw [hu', h1, h0]
  ring

/-! ### F7: transfers give strict convexity -/

/-- **F7: transfers give strict convexity**: if `φ` is continuous on `[a, b]` and every
spreading transfer within `[a, b]` between two distinct entries raises the sum (for `x < y`,
`δ > 0`, `a ≤ x − δ` and `y + δ ≤ b`: `φ x + φ y < φ (x − δ) + φ (y + δ)`), then `φ` is strictly
convex on `[a, b]`.

Step F7 of `notes/phase-a-gac-ip.md`, Section 9; Section 5.3, as adopted by ruling 98: with
`[a, b] = [0, γ_C]`, (I5a) on the realised profiles `{1, x, y}` and `{1, x − δ, y + δ}` gives the
hypothesis, in the order of the binders of `AxiomI5a`. Continuity is needed (by hand:
`x ↦ x² + A x`, with `A` additive and not linear, meets the transfer condition and is not
convex). Not in Mathlib. New here: the statement
and the proof (one transfer from `w = (3 p + q) / 4` outwards, and the limit at the midpoint of
the transfers from points between `w` and the midpoint to `w`, give
`2 φ ((p + q) / 2) < φ p + φ q`; then `strictConvexOn_Icc_of_midpoint`). -/
theorem strictConvexOn_Icc_of_transfer {φ : ℝ → ℝ} {a b : ℝ} (hφ : ContinuousOn φ (Icc a b))
    (htr : ∀ x y δ : ℝ, x < y → 0 < δ → a ≤ x - δ → y + δ ≤ b →
      φ x + φ y < φ (x - δ) + φ (y + δ)) :
    StrictConvexOn ℝ (Icc a b) φ := by
  refine strictConvexOn_Icc_of_midpoint hφ fun p hp q hq hpq => ?_
  obtain ⟨m, hm⟩ : ∃ m, m = (p + q) / 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (p + m) / 2 := ⟨_, rfl⟩
  have hpw : p < w := by rw [hw, hm]; linarith
  have hwm : w < m := by rw [hw, hm]; linarith
  have hwy : w < p + q - w := by rw [hm] at hwm; linarith
  -- the outer pair `p, q` beats the pair `w, p + q − w`
  have h1 : φ w + φ (p + q - w) < φ p + φ q := by
    have := htr w (p + q - w) (w - p) hwy (by linarith)
      (by rw [sub_sub_cancel]; exact hp.1)
      (by rw [show p + q - w + (w - p) = q by ring]; exact hq.2)
    rwa [sub_sub_cancel, show p + q - w + (w - p) = q by ring] at this
  -- the pair `w, p + q − w` beats every pair `z, p + q − z` with `w < z < m`
  have h2 : ∀ z ∈ Ioo w m, φ z + φ (p + q - z) < φ w + φ (p + q - w) := by
    intro z hz
    have := htr z (p + q - z) (z - w) (by rw [hm] at hz; linarith [hz.2]) (by linarith [hz.1])
      (by rw [sub_sub_cancel]; linarith [hp.1])
      (by rw [show p + q - z + (z - w) = p + q - w by ring]; linarith [hq.2])
    rwa [sub_sub_cancel, show p + q - z + (z - w) = p + q - w by ring] at this
  -- the limit at the midpoint
  have hsub : Icc p q ⊆ Icc a b := Icc_subset_Icc hp.1 hq.2
  have hcont : ContinuousOn (fun z => φ z + φ (p + q - z)) (Icc p q) := by
    refine (hφ.mono hsub).add ((hφ.mono hsub).comp (by fun_prop) ?_)
    intro z hz
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hmem : m ∈ Icc p q := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  have hlim : Tendsto (fun z => φ z + φ (p + q - z)) (𝓝[Ioo w m] m)
      (𝓝 (φ m + φ (p + q - m))) :=
    ((hcont m hmem).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hpw.le hmem.2))).tendsto
  have := right_nhdsWithin_Ioo_neBot hwm
  have h3 : φ m + φ (p + q - m) ≤ φ w + φ (p + q - w) :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun z hz => (h2 z hz).le)
  rw [show p + q - m = m by rw [hm]; ring] at h3
  rw [← hm]
  linarith

/-! ### F1: the lag-sign lemma -/

/-- two numbers of one sign have a sum of that sign -/
private theorem sign_add_eq {a b : ℝ} {σ : SignType} (ha : SignType.sign a = σ)
    (hb : SignType.sign b = σ) : SignType.sign (a + b) = σ := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [sign_neg h] at ha
    subst ha
    rw [sign_eq_neg_one_iff] at hb ⊢
    linarith
  · rw [h, sign_zero] at ha
    subst ha
    rw [sign_eq_zero_iff] at hb ⊢
    linarith
  · rw [sign_pos h] at ha
    subst ha
    rw [sign_eq_one_iff] at hb ⊢
    linarith

/-- the multiples `k h` keep the sign of the lag `h` (sums of lags of one sign) -/
private theorem lagSign_mul {u : ℝ → ℝ}
    (hlag : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      SignType.sign (u t - u s) = SignType.sign (u (t - s) - u 0))
    {h : ℝ} (hh : 0 < h) :
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) * h ≤ 1 →
      SignType.sign (u (k * h) - u 0) = SignType.sign (u h - u 0) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    intro hk1
    push_cast at hk1 ⊢
    have hkh : (k : ℝ) * h ≤ 1 := by nlinarith
    have hs := hlag (k * h) ((k + 1) * h) (by positivity) (by nlinarith) hk1
    rw [show (k + 1 : ℝ) * h - k * h = h by ring] at hs
    rw [show u ((k + 1 : ℝ) * h) - u 0 = (u ((k + 1) * h) - u (k * h)) + (u (k * h) - u 0) by
      ring]
    exact sign_add_eq hs (ih hkh)

/-- a number closer to `b` than `b` is to 0 has the sign of `b` -/
private theorem sign_eq_of_abs_sub_lt {a b : ℝ} (h : |a - b| < |b|) :
    SignType.sign a = SignType.sign b := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [abs_of_neg hb] at h
    rw [sign_neg hb, sign_neg (by linarith [(abs_lt.1 h).2])]
  · rw [hb, abs_zero] at h
    exact absurd (abs_nonneg _) (not_le.2 h)
  · rw [abs_of_pos hb] at h
    rw [sign_pos hb, sign_pos (by linarith [(abs_lt.1 h).1])]

/-- a sign other than 0 at one lag `d` spreads to every lag `e` in `(0, 1]` -/
private theorem lagSign_spread {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hlag : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      SignType.sign (u t - u s) = SignType.sign (u (t - s) - u 0))
    {d : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (hne : SignType.sign (u d - u 0) ≠ 0)
    {e : ℝ} (he : e ∈ Ioc (0 : ℝ) 1) :
    SignType.sign (u e - u 0) = SignType.sign (u d - u 0) := by
  have hne' : u d - u 0 ≠ 0 := fun h => hne (by rw [h, sign_zero])
  have hε : 0 < |u d - u 0| := abs_pos.2 hne'
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hu d ⟨hd.1.le, hd.2⟩) _ hε
  -- a step `h = e / n` below `δ` and below `d`
  obtain ⟨n, hn⟩ := exists_nat_gt (max (e / δ) (e / d))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_of_le_left (div_pos he.1 hδ).le) hn
  obtain ⟨h, hh⟩ : ∃ h, h = e / n := ⟨_, rfl⟩
  have hpos : 0 < h := hh ▸ div_pos he.1 hn0
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hn0]
    have := (div_lt_iff₀ hδ).1 (lt_of_le_of_lt (le_max_left _ _) hn)
    linarith
  have hhd : h < d := by
    rw [hh, div_lt_iff₀ hn0]
    have := (div_lt_iff₀ hd.1).1 (lt_of_le_of_lt (le_max_right _ _) hn)
    linarith
  have hnh : (n : ℝ) * h = e := by rw [hh]; field_simp
  -- the largest multiple `k h` with `k h ≤ d`
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊d / h⌋₊ := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := hk ▸ Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hpos]; linarith)
  have hkd : (k : ℝ) * h ≤ d := by
    have := Nat.floor_le (div_pos hd.1 hpos).le
    rwa [← hk, le_div_iff₀ hpos] at this
  have hdk : d < (k : ℝ) * h + h := by
    have := Nat.lt_floor_add_one (d / h)
    rw [← hk, div_lt_iff₀ hpos] at this
    linarith
  have hk0 : 0 ≤ (k : ℝ) * h := by positivity
  -- `k h` is close to `d`, so it has the sign of `d`
  have hclose : SignType.sign (u (k * h) - u 0) = SignType.sign (u d - u 0) := by
    apply sign_eq_of_abs_sub_lt
    have := hball (x := (k : ℝ) * h) ⟨hk0, hkd.trans hd.2⟩
      (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    rw [Real.dist_eq] at this
    rwa [show u (k * h) - u 0 - (u d - u 0) = u (k * h) - u d by ring]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h0 => by
    rw [h0, Nat.cast_zero] at hn0
    exact lt_irrefl 0 hn0
  have he' := lagSign_mul hlag hpos n hn1 (by rw [hnh]; exact he.2)
  rw [hnh] at he'
  rw [he', ← lagSign_mul hlag hpos k hk1 (hkd.trans hd.2), hclose]

/-- **F1: the lag-sign lemma**: if `u` is continuous on `[0, 1]` and the sign of `u t − u s` is
that of `u (t − s) − u 0` for `0 ≤ s < t ≤ 1`, then the sign `σ d` of `u d − u 0` is the same
for all `d ∈ (0, 1]`.

Step F1 of `notes/phase-a-gac-ip.md`, Section 9; Section 3, item (G), with
`u t = Φ (t ℓ₂ + (1 − t) ℓ₁)`. Not in Mathlib (`SignType.sign` is Mathlib's). New here: the
statement and the proof, which follows the note: the multiples of a lag keep its sign, and a
multiple of `e / n` close to `d` has the sign of `d` when that sign is not 0 (continuity), so
`σ e = σ d`; the sets of positive and negative sign are thus empty or all of `(0, 1]`. -/
theorem lagSign {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hlag : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      SignType.sign (u t - u s) = SignType.sign (u (t - s) - u 0))
    {d d' : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (hd' : d' ∈ Ioc (0 : ℝ) 1) :
    SignType.sign (u d - u 0) = SignType.sign (u d' - u 0) := by
  by_cases h : SignType.sign (u d - u 0) = 0
  · by_cases h' : SignType.sign (u d' - u 0) = 0
    · rw [h, h']
    · exact lagSign_spread hu hlag hd' h' hd
  · exact (lagSign_spread hu hlag hd h hd').symm

/-- **the lag condition from two orderings**: if `a < b ↔ c < d` and `b < a ↔ d < c`, the signs
of `b − a` and `d − c` agree. The form in which a replacement of a common part, read in both
directions (as (C6a) gives it), yields the hypothesis of `lagSign`, with `a = u s`, `b = u t`,
`c = u 0`, `d = u (t − s)`. -/
theorem sign_sub_eq_of_lt_iff {a b c d : ℝ} (h₁ : a < b ↔ c < d) (h₂ : b < a ↔ d < c) :
    SignType.sign (b - a) = SignType.sign (d - c) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [sign_pos (sub_pos.2 h), sign_pos (sub_pos.2 (h₁.1 h))]
  · subst h
    have hcd : c = d := le_antisymm (not_lt.1 fun h' => lt_irrefl a (h₂.2 h'))
      (not_lt.1 fun h' => lt_irrefl a (h₁.2 h'))
    rw [hcd, sub_self, sub_self]
  · rw [sign_neg (sub_neg.2 h), sign_neg (sub_neg.2 (h₂.1 h))]

/-- **F1 as an order**: under the hypotheses of `lagSign`, `u 0 ≤ u d ↔ u 0 ≤ u d'` for
`d, d' ∈ (0, 1]`; the form in which the independence of `QuasiArithRepLottery` reads it (the
note's Section 3, item (G), with `d = 1` and `d' = α`). -/
theorem lagSign_le_iff {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hlag : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      SignType.sign (u t - u s) = SignType.sign (u (t - s) - u 0))
    {d d' : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (hd' : d' ∈ Ioc (0 : ℝ) 1) :
    u 0 ≤ u d ↔ u 0 ≤ u d' := by
  rw [← sub_nonneg, ← sign_nonneg_iff, lagSign hu hlag hd hd', sign_nonneg_iff, sub_nonneg]

end SafeAgents
