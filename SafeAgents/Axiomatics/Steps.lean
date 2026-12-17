import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.Order.Archimedean
import SafeAgents.Axiomatics.Classical

/-!
# Functional-equation steps on values: F1, F2, F3, F4, F7, U4, U5 and X1

The steps of the necessity proofs of Phase A that need no model (`notes/phase-a-gac-ip.md`,
Section 9, "the note" below, and for U4 and U5 `notes/phase-a-ip-findings.md`, Section 7; plan
task 3.8 (d)): statements on real functions, with Mathlib only, over ℝ (decision 15); F4 also
takes the named hypothesis `AdditiveOuter` (`Axiomatics/Classical`) as an argument (rule 8a).
The results on models apply them through the realisation lemmas (the note's steps R); no
statement here speaks of models, capabilities or axioms. The steps on lotteries, F5 and F6, are
in `Axiomatics/Lotteries`.

* **F1** `lagSign`, with `lagSign_le_iff` (the note's Section 3, item (G), the lag-sign lemma):
  if `u` is continuous on `[0, 1]` and the sign of `u t − u s` is that of `u (t − s) − u 0` for
  `0 ≤ s < t ≤ 1`, the sign of `u d − u 0` is the same for all `d ∈ (0, 1]`. For step T1;
  `sign_sub_eq_of_lt_iff` turns two orderings into the hypothesis.
* **F2** `jensen_affine_Icc`: a function continuous on `[a, b]` that satisfies Jensen's equation
  there is affine there. For step T6 (the note's Section 6, step 3), and for F3.
* **F3** `halfLine_affine` (Section 6, step 4): `H` continuous on `[0, ∞)` such that, for every
  `t > s₀`, `H (u + t) − H u` does not depend on `u ≥ 0`, is affine on `[0, ∞)`. For step T6.
* **F4** `logOuter_of_multipliers` (Section 5.1, steps 2 to 4): `F` continuous and strictly
  increasing on `[α, ∞)`, `α > 0`, with `F (k X) = F X + F (k α)` for integers `k ≥ 1` and
  `X ≥ α`, is `λ log₂ (· / α)` there with `λ > 0`, given `AdditiveOuter`. For steps T3 and T6
  (Section 6, step 6); `logOuter_of_multipliers_one` is the case `α = 1`, in the note's `G`, and
  `logOuter_extension_of_multipliers` its step 3 (step U15): `G` extends to `L` on `(0, ∞)`,
  strictly increasing, with `L (x y) = L x + L y`, before `AdditiveOuter` is applied.
* **F7** `strictConvexOn_Icc_of_transfer` (Section 5.3, as adopted by ruling 98): `φ` continuous
  on `[a, b]` such that every spreading transfer within `[a, b]` between two distinct entries
  raises `φ x + φ y` is strictly convex on `[a, b]`. For the corrected part 2 of
  `FirstTheoremIP4S`, with `[a, b] = [0, γ_C]`.
* **U4** `jensen_pairs_unique`: if `f` is continuous and strictly increasing on `[0, γ₀]`,
  `f 0 = 0`, `g` is continuous there, `g 0 = 0`, and `f x + f y = 2 f z` implies
  `g x + g y = 2 g z`, then `g = a f` on `[0, γ₀]`. For the step P3 of `FirstTheoremIP7S`
  (`notes/phase-a-ip-findings.md`, Section 6); with `g = f (c ·)`, step 3 of
  `FirstTheoremIP34E`.
* **U5** `sumForm_common_generator`: a symmetric `F (∑ᵢ fᵢ (xᵢ))` on `Sⁿ`, of the form that Q1
  gives, is `G (∑ᵢ h (xᵢ))` with one generator `h`, 0 at a given point of `S`, and `G` with the
  same properties as `F`. For the symmetrisation in P3.
* **X1** `shift_linear`, the shift lemma (`notes/phase-a-ptl-findings.md`, Sections 6.1 and 7):
  `F` continuous on `[0, ∞)` with `F (x + c ld k) = F x + F (c ld k)` for `c > 0`, `x ≥ 0` and
  integers `k ≥ 1` is linear there, `F x = κ x`. For `FirstTheoremPOne`.
* By-products: `convexOn_Icc_of_midpoint` and `strictConvexOn_Icc_of_midpoint`, Jensen's theorem
  on an interval (midpoint convexity and continuity give convexity), used by F7.

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`); F4 under its named hypothesis, taken as an argument.

**Mathlib and what is new.** Mathlib has neither Jensen's theorem on midpoint-convex functions nor
a result on Jensen's equation, and its Cauchy equation (`map_real_smul`: a continuous additive map
between real vector spaces is linear) asks additivity on the whole line, not on a half-line, and
not for integer multipliers only. All statements here are new; the proofs use Mathlib's extreme
value theorem (`IsCompact.exists_isMaxOn`), its reduction of convexity to pairs `x < y`
(`LinearOrder.convexOn_of_lt`, `LinearOrder.strictConvexOn_of_lt`), `SignType.sign`, `Nat.floor`,
limits within an interval, for F4 the density of the rationals (`Rat.denseRange_cast`) with
`Continuous.ext_on`, for U4 the continuity of order isomorphisms (`OrderIso.continuous`) and the
intermediate value theorem (`intermediate_value_Icc`), for U5 `Function.update_comp_equiv`, and
for X1 the density of the rationals in the form `exists_rat_btwn`.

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
of `d` when that sign is not 0 (continuity), so `e` has it too. F4 takes the rational
multipliers first, then the real ones by continuity, so that `G (a b) = G a + G b` for
`a, b ≥ 1`; then `G (x m) − G m`, for any `m ≥ 1` with `x m ≥ 1`, extends `G` to `(0, ∞)`.
U4 reduces to F2: `g ∘ f⁻¹` satisfies Jensen's equation on `[0, f γ₀]`. U5 exchanges two
entries: since `F` is injective on the sums, `fᵢ − f_{i₀}` is constant on `S`. X1 reduces to F3:
the shifts `c ld (k / j)`, dense in `(0, ∞)`, have differences that do not depend on the point,
and continuity carries this to every shift `t > 0`.
-/

namespace SafeAgents

open Set Filter Topology

/-! ### The maximum principle for midpoint-convex functions -/

/-- **maximum principle**: a function continuous on `[x, y]`, at most 0 at both ends, with
`2 g ((p + q) / 2) ≤ g p + g q` for `p < q` in `[x, y]`, is at most 0 on `[x, y]`.

* `g`: the real function
* `x`, `y`: the ends of the interval
* `hg`: `g` is continuous on `[x, y]`
* `hx`, `hy`: `g x ≤ 0` and `g y ≤ 0`
* `hmid`: midpoint convexity of `g` on `[x, y]`, in the form above
* `z`: the point; the unnamed hypothesis after it says `z ∈ [x, y]`

The result is `g z ≤ 0` for every `z ∈ [x, y]`. -/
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
then the function is negative inside `[x, y]`.

* `g`: the real function
* `x`, `y`: the ends of the interval
* `hg`: `g` is continuous on `[x, y]`
* `hx`, `hy`: `g x ≤ 0` and `g y ≤ 0`
* `hmid`: strict midpoint convexity: `2 g ((p + q) / 2) < g p + g q` for `p < q` in `[x, y]`
* `z`: the point; the unnamed hypothesis after it says `z ∈ (x, y)`

The result is `g z < 0` for every `z ∈ (x, y)`. -/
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

/-- the gap between `f` at `z` and the chord of `f` over `[x, y]`:
`f z − (f x + (f y − f x) / (y − x) · (z − x))`.

* `f`: the real function
* `x`, `y`: the ends of the chord
* `z`: the point at which the gap is taken

The result is the real number above. -/
private noncomputable def chordGap (f : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  f z - (f x + (f y - f x) / (y - x) * (z - x))

/-- the chord gap vanishes at the left end of the chord.

* `f`: the real function
* `x`, `y`: the ends of the chord

The result is `chordGap f x y x = 0`. -/
private theorem chordGap_left (f : ℝ → ℝ) (x y : ℝ) : chordGap f x y x = 0 := by
  simp [chordGap]

/-- the chord gap vanishes at the right end of the chord, if the ends differ.

* `f`: the real function
* `x`, `y`: the ends of the chord
* `hxy`: `x ≠ y`

The result is `chordGap f x y y = 0`. -/
private theorem chordGap_right (f : ℝ → ℝ) {x y : ℝ} (hxy : x ≠ y) : chordGap f x y y = 0 := by
  have : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  simp only [chordGap]
  field_simp
  ring

/-- the chord is affine, so the gap has the midpoint defect of `f`.

* `f`: the real function
* `x`, `y`: the ends of the chord
* `p`, `q`: the two points whose midpoint is taken

The result is the equation of the midpoint defects of `chordGap f x y` and of `f`. -/
private theorem chordGap_mid (f : ℝ → ℝ) (x y p q : ℝ) :
    2 * chordGap f x y ((p + q) / 2) - (chordGap f x y p + chordGap f x y q) =
      2 * f ((p + q) / 2) - (f p + f q) := by
  simp only [chordGap]
  ring

/-- at an affine combination `s x + t y` of the ends, the chord gap is the defect of `f` from the
combination of its values.

* `f`: the real function
* `x`, `y`: the ends of the chord
* `hxy`: `x ≠ y`
* `s`, `t`: the coefficients of the combination
* `hst`: `s + t = 1`

The result is `chordGap f x y (s x + t y) = f (s x + t y) − (s f x + t f y)`. -/
private theorem chordGap_comb (f : ℝ → ℝ) {x y : ℝ} (hxy : x ≠ y) {s t : ℝ} (hst : s + t = 1) :
    chordGap f x y (s * x + t * y) = f (s * x + t * y) - (s * f x + t * f y) := by
  have : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  obtain rfl : s = 1 - t := by linarith
  simp only [chordGap]
  field_simp
  ring

/-- the chord gap of a function continuous on `S` is continuous on `S`.

* `f`: the real function
* `S`: the set of points
* `hf`: `f` is continuous on `S`
* `x`, `y`: the ends of the chord

The result is that `chordGap f x y` is continuous on `S`. -/
private theorem continuousOn_chordGap {f : ℝ → ℝ} {S : Set ℝ} (hf : ContinuousOn f S)
    (x y : ℝ) : ContinuousOn (chordGap f x y) S := by
  unfold chordGap
  fun_prop

/-- a combination of `x < y` with positive coefficients of sum 1 lies strictly between them.

* `x`, `y`: the two points
* `s`, `t`: the coefficients
* `hxy`: `x < y`
* `hs`, `ht`: `0 < s` and `0 < t`
* `hst`: `s + t = 1`

The result is `s x + t y ∈ (x, y)`. -/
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
(the maximum principle applied to the gap between `f` and a chord).

* `f`: the real function
* `a`, `b`: the ends of the interval
* `hf`: `f` is continuous on `[a, b]`
* `hmid`: midpoint convexity on `[a, b]`, in the form above

The result is that `f` is convex on `[a, b]` (Mathlib's `ConvexOn`). -/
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
proof (the strict maximum principle applied to the gap between `f` and a chord).

* `f`: the real function
* `a`, `b`: the ends of the interval
* `hf`: `f` is continuous on `[a, b]`
* `hmid`: strict midpoint convexity on `[a, b]`, in the form above

The result is that `f` is strictly convex on `[a, b]` (Mathlib's `StrictConvexOn`). -/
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
`[a, b]`, and for its negative).

* `f`: the real function
* `a`, `b`: the ends of the interval
* `hf`: `f` is continuous on `[a, b]`
* `hJ`: Jensen's equation on `[a, b]`

The result is the existence of `c` and `d` with `f x = c x + d` on `[a, b]`. -/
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
`jensen_affine_Icc`).

* `H`: the real function
* `s₀`: the threshold above which the shifts `t` are taken
* `hH`: `H` is continuous on `[0, ∞)`
* `hshift`: for `t > s₀` and `u, v ≥ 0`, `H (u + t) − H u = H (v + t) − H v`

The result is the existence of `a` and `b` with `H u = a u + b` for every `u ≥ 0`. -/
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

/-! ### X1: the shift lemma -/

/-- the shifts `c ld (k / j)`, `k > j ≥ 1`, are dense in `(0, ∞)`: between `a > 0` and `b > a`
lies one of them (a rational strictly between `2^(a / c)` and `2^(b / c)`, `exists_rat_btwn`).

* `c`: the factor of the shifts
* `a`, `b`: the ends of the interval
* `hc`: `0 < c`
* `ha`: `0 < a`
* `hab`: `a < b`

The result is the existence of integers `k > j ≥ 1` with `a < c (ld k − ld j) < b`. -/
private theorem shift_dense {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a < b) :
    ∃ k j : ℕ, 1 ≤ j ∧ j < k ∧ a < c * (Real.logb 2 k - Real.logb 2 j) ∧
      c * (Real.logb 2 k - Real.logb 2 j) < b := by
  have hlo : (1 : ℝ) < 2 ^ (a / c) := Real.one_lt_rpow one_lt_two (div_pos ha hc)
  have hlohi : (2 : ℝ) ^ (a / c) < 2 ^ (b / c) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (div_lt_div_of_pos_right hab hc)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlohi
  have hq0 : (0 : ℝ) < q := by linarith
  have hqn : 0 < q.num := Rat.num_pos.2 (by exact_mod_cast hq0)
  have hk : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hqn.le]
  have hj : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hqkj : (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by rw [hk, Rat.cast_def]
  have hkpos : (0 : ℝ) < (q.num.toNat : ℝ) := by rw [hk]; exact_mod_cast hqn
  have hld : Real.logb 2 (q.num.toNat : ℝ) - Real.logb 2 (q.den : ℝ) = Real.logb 2 q := by
    rw [hqkj, Real.logb_div hkpos.ne' hj.ne']
  have hlq1 : a / c < Real.logb 2 q := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two hq0]; exact hq1
  have hlq2 : Real.logb 2 q < b / c := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hq0]; exact hq2
  refine ⟨q.num.toNat, q.den, q.den_pos, ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) < (q.num.toNat : ℝ) / (q.den : ℝ) := hqkj ▸ (hlo.trans hq1)
    rw [one_lt_div hj] at h1
    exact_mod_cast h1
  · rw [hld]; rw [div_lt_iff₀ hc] at hlq1; linarith
  · rw [hld]; rw [lt_div_iff₀ hc] at hlq2; linarith

/-- **X1: the shift lemma**: if `F` is continuous on `[0, ∞)`, `c > 0`, and
`F (x + c ld k) = F x + F (c ld k)` for every `x ≥ 0` and every integer `k ≥ 1` (`ld = log₂`),
then `F` is linear on `[0, ∞)`: `F x = κ x`.

Step X1 of `notes/phase-a-ptl-findings.md`, Section 7 (its Section 6.1): for `FirstTheoremPOne`,
where (P8-S) with a static component in `k` goals gives the relation with `c = λ_I`. Not in
Mathlib. New here: the statement and the proof, the note's: `k = 1` gives `F 0 = 0`; for
`k > j ≥ 1` the relation at `j` and at `k` gives
`F (u + c ld (k / j)) − F u = F (c ld k) − F (c ld j)` for every `u ≥ 0`; these shifts are dense
in `(0, ∞)` (`exists_rat_btwn`), so by continuity `F (u + t) − F u` does not depend on `u ≥ 0`
for any `t > 0`, and F3 (`halfLine_affine`) makes `F` affine, with `F 0 = 0`.

* `F`: the real function
* `c`: the factor of the shifts `c ld k`
* `hF`: `F` is continuous on `[0, ∞)`
* `hc`: `0 < c`
* `hshift`: for `x ≥ 0` and integers `k ≥ 1`, `F (x + c ld k) = F x + F (c ld k)`

The result is the existence of `κ` with `F x = κ x` for every `x ≥ 0`. -/
theorem shift_linear {F : ℝ → ℝ} {c : ℝ} (hF : ContinuousOn F (Ici 0)) (hc : 0 < c)
    (hshift : ∀ x, 0 ≤ x → ∀ k : ℕ, 1 ≤ k →
      F (x + c * Real.logb 2 k) = F x + F (c * Real.logb 2 k)) :
    ∃ κ : ℝ, ∀ x, 0 ≤ x → F x = κ * x := by
  have hF0 : F 0 = 0 := by
    have := hshift 0 le_rfl 1 le_rfl
    simp only [Nat.cast_one, Real.logb_one, mul_zero, add_zero] at this
    linarith
  -- the differences over the shifts `c ld (k / j)` do not depend on the point
  have hdiff : ∀ k j : ℕ, 1 ≤ j → j < k → ∀ u, 0 ≤ u →
      F (u + c * (Real.logb 2 k - Real.logb 2 j)) - F u
        = F (c * Real.logb 2 k) - F (c * Real.logb 2 j) := by
    intro k j hj hjk u hu
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hlk : Real.logb 2 j < Real.logb 2 k :=
      Real.logb_lt_logb one_lt_two hj0 (by exact_mod_cast hjk)
    have ht : 0 ≤ u + c * (Real.logb 2 k - Real.logb 2 j) := by
      have := mul_pos hc (sub_pos.2 hlk); linarith
    have e1 := hshift _ ht j hj
    have e2 := hshift u hu k (by omega)
    rw [show u + c * (Real.logb 2 k - Real.logb 2 j) + c * Real.logb 2 j
      = u + c * Real.logb 2 k by ring] at e1
    linarith
  -- by continuity, for every shift `t > 0`
  have hall : ∀ t, 0 < t → ∀ u, 0 ≤ u → ∀ v, 0 ≤ v →
      F (u + t) - F u = F (v + t) - F v := by
    intro t ht u hu v hv
    by_contra hne
    set g : ℝ → ℝ := fun s => (F (u + s) - F u) - (F (v + s) - F v) with hg
    have hg0 : g t ≠ 0 := sub_ne_zero.2 hne
    have hsh : ∀ w, 0 ≤ w → ContinuousOn (fun s => F (w + s)) (Ici 0) := fun w hw =>
      hF.comp (continuousOn_const.add continuousOn_id) fun s hs => by
        simp only [mem_Ici] at hs ⊢; linarith
    have hgc : ContinuousOn g (Ici 0) :=
      ((hsh u hu).sub continuousOn_const).sub ((hsh v hv).sub continuousOn_const)
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousOn_iff.1 hgc t (mem_Ici.2 ht.le) |g t|
      (abs_pos.2 hg0)
    obtain ⟨k, j, hj, hjk, h1, h2⟩ := shift_dense hc ht (show t < t + δ by linarith)
    have hz : g (c * (Real.logb 2 k - Real.logb 2 j)) = 0 := by
      simp only [hg]; rw [hdiff k j hj hjk u hu, hdiff k j hj hjk v hv]; ring
    have := hδg _ (mem_Ici.2 (ht.trans h1).le)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [hz, Real.dist_eq, zero_sub, abs_neg] at this
    exact lt_irrefl _ this
  obtain ⟨a, b, hab⟩ := halfLine_affine hF hall
  refine ⟨a, fun x hx => ?_⟩
  have h0 := hab 0 le_rfl
  rw [hF0, mul_zero, zero_add] at h0
  rw [hab x hx, ← h0, add_zero]

/-! ### U4: Jensen pairs determine a generator up to a factor -/

/-- **U4: Jensen pairs determine a generator up to a factor**: if `f` is continuous and strictly
increasing on `[0, γ₀]` with `f 0 = 0`, `g` is continuous on `[0, γ₀]` with `g 0 = 0`, and
`f x + f y = 2 f z` implies `g x + g y = 2 g z` for `x, y, z ∈ [0, γ₀]`, then `g = a f` on
`[0, γ₀]` for some `a`.

Step U4 of `notes/phase-a-ip-findings.md`, Section 7: for Section 6, P3 (two generators of the
sum forms of two sizes, `g = f̄ₙ`, `f = f̄₃`); with `g = f (c ·)` it is step 3 of
`FirstTheoremIP34E`. Not in Mathlib. New here: the statement and the proof: `ψ = g ∘ f⁻¹`, with the
inverse of `f` continuous (`f` is an order isomorphism from `[0, γ₀]` onto `[0, f γ₀]`, so
`OrderIso.continuous`, extended to `ℝ` by `Set.projIcc`), satisfies Jensen's equation on
`[0, f γ₀]`; so F2 (`jensen_affine_Icc`) makes it affine, and `ψ 0 = 0`.

* `f`: the reference function
* `g`: the function compared with it
* `γ₀`: the right end of the interval `[0, γ₀]`
* `hfc`: `f` is continuous on `[0, γ₀]`
* `hfm`: `f` is strictly increasing on `[0, γ₀]`
* `hf0`: `f 0 = 0`
* `hgc`: `g` is continuous on `[0, γ₀]`
* `hg0`: `g 0 = 0`
* `hpair`: for `x, y, z ∈ [0, γ₀]`, `f x + f y = 2 f z` gives `g x + g y = 2 g z`

The result is the existence of `a` with `g x = a f x` for every `x ∈ [0, γ₀]`. -/
theorem jensen_pairs_unique {f g : ℝ → ℝ} {γ₀ : ℝ} (hfc : ContinuousOn f (Icc 0 γ₀))
    (hfm : StrictMonoOn f (Icc 0 γ₀)) (hf0 : f 0 = 0) (hgc : ContinuousOn g (Icc 0 γ₀))
    (hg0 : g 0 = 0)
    (hpair : ∀ x ∈ Icc 0 γ₀, ∀ y ∈ Icc 0 γ₀, ∀ z ∈ Icc 0 γ₀, f x + f y = 2 * f z →
      g x + g y = 2 * g z) :
    ∃ a : ℝ, ∀ x ∈ Icc 0 γ₀, g x = a * f x := by
  rcases le_or_gt γ₀ 0 with hγ₀ | hγ₀
  · -- the interval is `{0}` or empty
    refine ⟨0, fun x hx => ?_⟩
    rw [le_antisymm (hx.2.trans hγ₀) hx.1, hg0, zero_mul]
  have hγ₀m : γ₀ ∈ Icc 0 γ₀ := ⟨hγ₀.le, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc 0 γ₀ := ⟨le_rfl, hγ₀.le⟩
  have hfγ : 0 < f γ₀ := hf0 ▸ hfm h0m hγ₀m hγ₀
  have hmaps : ∀ x ∈ Icc 0 γ₀, f x ∈ Icc 0 (f γ₀) := fun x hx =>
    ⟨hf0 ▸ hfm.monotoneOn h0m hx hx.1, hfm.monotoneOn hx hγ₀m hx.2⟩
  -- `f` as an order isomorphism from `[0, γ₀]` onto `[0, f γ₀]`
  let φ : Icc (0 : ℝ) γ₀ → Icc (0 : ℝ) (f γ₀) := fun x => ⟨f x, hmaps x x.2⟩
  have hφ : StrictMono φ := fun x y hxy => hfm x.2 y.2 hxy
  have hφs : Function.Surjective φ := by
    rintro ⟨u, hu⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hγ₀.le hfc (by rw [hf0]; exact hu)
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  -- its inverse, extended to `ℝ` by the projection onto `[0, f γ₀]`, is continuous
  let e : ℝ → ℝ := fun u =>
    ((StrictMono.orderIsoOfSurjective φ hφ hφs).symm (projIcc 0 (f γ₀) hfγ.le u) : ℝ)
  have hec : Continuous e :=
    continuous_subtype_val.comp
      ((StrictMono.orderIsoOfSurjective φ hφ hφs).symm.continuous.comp continuous_projIcc)
  have hem : ∀ u, e u ∈ Icc 0 γ₀ := fun u => Subtype.property _
  have hfe : ∀ u ∈ Icc 0 (f γ₀), f (e u) = u := by
    intro u hu
    have := congrArg Subtype.val (StrictMono.orderIsoOfSurjective_self_symm_apply φ hφ hφs
      (projIcc 0 (f γ₀) hfγ.le u))
    rw [projIcc_of_mem _ hu] at this
    simp only [e]
    rw [projIcc_of_mem _ hu]
    exact this
  have hef : ∀ x ∈ Icc 0 γ₀, e (f x) = x := fun x hx =>
    hfm.injOn (hem _) hx (hfe _ (hmaps x hx))
  have he0 : e 0 = 0 := by
    have := hef 0 h0m
    rwa [hf0] at this
  -- `ψ = g ∘ e` satisfies Jensen's equation on `[0, f γ₀]` and is continuous
  have hψc : ContinuousOn (fun u => g (e u)) (Icc 0 (f γ₀)) :=
    (hgc.comp_continuous hec hem).continuousOn
  have hJ : ∀ u ∈ Icc 0 (f γ₀), ∀ v ∈ Icc 0 (f γ₀),
      g (e ((u + v) / 2)) = (g (e u) + g (e v)) / 2 := by
    intro u hu v hv
    have hm : (u + v) / 2 ∈ Icc 0 (f γ₀) := ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
    have := hpair (e u) (hem u) (e v) (hem v) (e ((u + v) / 2)) (hem _)
      (by rw [hfe u hu, hfe v hv, hfe _ hm]; ring)
    linarith
  obtain ⟨a, b, hab⟩ := jensen_affine_Icc hψc hJ
  have hb : b = 0 := by
    have := hab 0 ⟨le_rfl, hfγ.le⟩
    rw [he0, hg0, mul_zero, zero_add] at this
    exact this.symm
  refine ⟨a, fun x hx => ?_⟩
  have := hab (f x) (hmaps x hx)
  rw [hef x hx, hb, add_zero] at this
  exact this

/-! ### U5: a common generator for a symmetric sum form -/

/-- the sum of `g` over a point with one entry changed: `∑ₖ (update g j v) k = ∑ₖ g k − g j + v`.

* `n`: the number of entries
* `g`: the summands
* `j`: the entry changed
* `v`: its new value

The result is `∑ₖ (update g j v) k = ∑ₖ g k − g j + v`. -/
private theorem steps_sum_update {n : ℕ} (g : Fin n → ℝ) (j : Fin n) (v : ℝ) :
    ∑ k, Function.update g j v k = ∑ k, g k - g j + v := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.add_sum_erase _ g (Finset.mem_univ j),
    Finset.sdiff_singleton_eq_erase]
  ring

/-- **U5: a common generator, 0 at a point, for a symmetric sum form**: if `x ↦ F (∑ᵢ fᵢ (xᵢ))`
is symmetric on `Sⁿ` (`n ≥ 1`), the `fᵢ` are continuous and strictly increasing on `S`, and `F`
is continuous and strictly increasing on the set of the sums `∑ᵢ fᵢ (xᵢ)` over `Sⁿ` (the form
that Q1, `QuasiArithRepSeq`, gives), then for every `x₀ ∈ S` the same function is
`G (∑ᵢ h (xᵢ))` on `Sⁿ`, with one `h`, continuous and strictly increasing on `S` with `h x₀ = 0`,
and `G` continuous and strictly increasing on the set of the sums `∑ᵢ h (xᵢ)` over `Sⁿ`.

Step U5 of `notes/phase-a-ip-findings.md`, Section 7: Section 6, P3, the symmetrisation, with
`S = [0, γ]`, `x₀ = 0` and `F (∑ᵢ fᵢ (xᵢ)) = Φ ({1} + x)`. Not in Mathlib. New here: the
statement and the proof, which differs from P3's sketch (the mean of the `fᵢ` over the cyclic
shifts): since `F` is injective on the sums, exchanging the entries `i` and `i₀` of a point
whose other entries are `x₀` gives `fᵢ a − f_{i₀} a = fᵢ x₀ − f_{i₀} x₀` for `a ∈ S`; so
`h = f_{i₀} − f_{i₀} x₀`, `c = ∑ᵢ fᵢ x₀`, `∑ᵢ fᵢ (xᵢ) = ∑ᵢ h (xᵢ) + c` on `Sⁿ`, and
`G u = F (u + c)`.

* `n`: the number of entries
* `S`: the set of the entries
* `x₀`: the point where the generator is 0
* `f`: the generators of the entries, `f i` for the entry `i`
* `F`: the outer function
* `hn`: `n ≥ 1`
* `hx₀`: `x₀ ∈ S`
* `hf`: every `f i` is continuous and strictly increasing on `S`
* `hFc`: `F` is continuous on the set of the sums `∑ᵢ fᵢ (xᵢ)` over `Sⁿ`
* `hFm`: `F` is strictly increasing there
* `hsymm`: `F (∑ᵢ fᵢ (x (σ i))) = F (∑ᵢ fᵢ (xᵢ))` for every `x ∈ Sⁿ` and every permutation `σ`

The result is the existence of `h` and `G` such that `h` is continuous and strictly increasing on
`S`, `h x₀ = 0`, `G` is continuous and strictly increasing on the set of the sums `∑ᵢ h (xᵢ)`
over `Sⁿ`, and `F (∑ᵢ fᵢ (xᵢ)) = G (∑ᵢ h (xᵢ))` for every `x ∈ Sⁿ`. -/
theorem sumForm_common_generator {n : ℕ} {S : Set ℝ} {x₀ : ℝ} {f : Fin n → ℝ → ℝ} {F : ℝ → ℝ}
    (hn : 0 < n) (hx₀ : x₀ ∈ S) (hf : ∀ i, ContinuousOn (f i) S ∧ StrictMonoOn (f i) S)
    (hFc : ContinuousOn F ((fun x : Fin n → ℝ => ∑ i, f i (x i)) '' {x | ∀ i, x i ∈ S}))
    (hFm : StrictMonoOn F ((fun x : Fin n → ℝ => ∑ i, f i (x i)) '' {x | ∀ i, x i ∈ S}))
    (hsymm : ∀ x : Fin n → ℝ, (∀ i, x i ∈ S) → ∀ σ : Equiv.Perm (Fin n),
      F (∑ i, f i (x (σ i))) = F (∑ i, f i (x i))) :
    ∃ h G : ℝ → ℝ, ContinuousOn h S ∧ StrictMonoOn h S ∧ h x₀ = 0 ∧
      ContinuousOn G ((fun x : Fin n → ℝ => ∑ i, h (x i)) '' {x | ∀ i, x i ∈ S}) ∧
      StrictMonoOn G ((fun x : Fin n → ℝ => ∑ i, h (x i)) '' {x | ∀ i, x i ∈ S}) ∧
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ S) → F (∑ i, f i (x i)) = G (∑ i, h (x i)) := by
  set i₀ : Fin n := ⟨0, hn⟩
  set c : ℝ := ∑ i, f i x₀
  -- the generators differ by constants on `S`
  have hdiff : ∀ i, ∀ a ∈ S, f i a = f i₀ a - f i₀ x₀ + f i x₀ := by
    intro i a ha
    obtain ⟨x, hxd⟩ : ∃ x : Fin n → ℝ, x = Function.update (fun _ => x₀) i₀ a := ⟨_, rfl⟩
    have hx : ∀ k, x k ∈ S := fun k => by
      by_cases hk : k = i₀
      · rw [hxd, hk, Function.update_self]; exact ha
      · rw [hxd, Function.update_of_ne hk]; exact hx₀
    have hxσ : (fun k => x (Equiv.swap i i₀ k)) = Function.update (fun _ => x₀) i a := by
      have := Function.update_comp_equiv (fun _ : Fin n => x₀) (Equiv.swap i i₀) i₀ a
      rw [Equiv.symm_swap, Equiv.swap_apply_right] at this
      rw [hxd]
      exact this
    have hmem : ∀ y : Fin n → ℝ, (∀ k, y k ∈ S) →
        ∑ k, f k (y k) ∈ (fun x : Fin n → ℝ => ∑ i, f i (x i)) '' {x | ∀ i, x i ∈ S} :=
      fun y hy => ⟨y, hy, rfl⟩
    have heq : ∑ k, f k (Function.update (fun _ => x₀) i a k) = ∑ k, f k (x k) := by
      rw [← hxσ]
      exact hFm.injOn (hmem _ fun k => hx _) (hmem x hx) (hsymm x hx (Equiv.swap i i₀))
    have e1 : ∑ k, f k (Function.update (fun _ => x₀) i a k) = c - f i x₀ + f i a := by
      rw [show (fun k => f k (Function.update (fun _ => x₀) i a k)) =
          Function.update (fun k => f k x₀) i (f i a) from
          funext fun k => Function.apply_update (fun k => f k) _ i a k, steps_sum_update]
    have e2 : ∑ k, f k (x k) = c - f i₀ x₀ + f i₀ a := by
      rw [hxd, show (fun k => f k (Function.update (fun _ => x₀) i₀ a k)) =
          Function.update (fun k => f k x₀) i₀ (f i₀ a) from
          funext fun k => Function.apply_update (fun k => f k) _ i₀ a k, steps_sum_update]
    rw [e1, e2] at heq
    linarith
  have hsum : ∀ x : Fin n → ℝ, (∀ i, x i ∈ S) →
      ∑ i, f i (x i) = ∑ i, (f i₀ (x i) - f i₀ x₀) + c := by
    intro x hx
    rw [Finset.sum_congr rfl fun i _ => hdiff i (x i) (hx i), ← Finset.sum_add_distrib]
  have hmaps : MapsTo (fun u => u + c)
      ((fun x : Fin n → ℝ => ∑ i, (f i₀ (x i) - f i₀ x₀)) '' {x | ∀ i, x i ∈ S})
      ((fun x : Fin n → ℝ => ∑ i, f i (x i)) '' {x | ∀ i, x i ∈ S}) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, hsum x hx⟩
  refine ⟨fun t => f i₀ t - f i₀ x₀, fun u => F (u + c), (hf i₀).1.sub continuousOn_const,
    fun a ha b hb hab => sub_lt_sub_right ((hf i₀).2 ha hb hab) _, sub_self _,
    hFc.comp (continuousOn_id.add continuousOn_const) hmaps,
    fun u hu v hv huv => hFm (hmaps hu) (hmaps hv) (show u + c < v + c by linarith),
    fun x hx => by rw [hsum x hx]⟩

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
`2 φ ((p + q) / 2) < φ p + φ q`; then `strictConvexOn_Icc_of_midpoint`).

* `φ`: the real function
* `a`, `b`: the ends of the interval
* `hφ`: `φ` is continuous on `[a, b]`
* `htr`: every spreading transfer raises the sum, in the form above

The result is that `φ` is strictly convex on `[a, b]`. -/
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

/-- two numbers of one sign have a sum of that sign.

* `a`, `b`: the two real numbers
* `σ`: the sign (`SignType`: negative, zero or positive)
* `ha`, `hb`: `a` and `b` have the sign `σ`

The result is that `a + b` has the sign `σ`. -/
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

/-- the multiples `k h` keep the sign of the lag `h` (sums of lags of one sign).

* `u`: the real function on `[0, 1]`
* `hlag`: the lag condition of `lagSign`
* `h`: the lag
* `hh`: `h > 0`
* `k`: the multiplier; the unnamed hypotheses after it are `1 ≤ k` and `k h ≤ 1`

The result is, for every natural `k ≥ 1` with `k h ≤ 1`, that `u (k h) − u 0` has the sign of
`u h − u 0`. -/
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

/-- a number closer to `b` than `b` is to 0 has the sign of `b`.

* `a`, `b`: the two real numbers
* `h`: `|a − b| < |b|`

The result is that `a` and `b` have the same sign. -/
private theorem sign_eq_of_abs_sub_lt {a b : ℝ} (h : |a - b| < |b|) :
    SignType.sign a = SignType.sign b := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [abs_of_neg hb] at h
    rw [sign_neg hb, sign_neg (by linarith [(abs_lt.1 h).2])]
  · rw [hb, abs_zero] at h
    exact absurd (abs_nonneg _) (not_le.2 h)
  · rw [abs_of_pos hb] at h
    rw [sign_pos hb, sign_pos (by linarith [(abs_lt.1 h).1])]

/-- a sign other than 0 at one lag `d` spreads to every lag `e` in `(0, 1]`.

* `u`: the real function on `[0, 1]`
* `hu`: `u` is continuous on `[0, 1]`
* `hlag`: the lag condition of `lagSign`
* `d`: the lag whose sign is known
* `hd`: `d ∈ (0, 1]`
* `hne`: the sign of `u d − u 0` is not 0
* `e`: the other lag
* `he`: `e ∈ (0, 1]`

The result is that `u e − u 0` has the sign of `u d − u 0`. -/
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
`σ e = σ d`; the sets of positive and negative sign are thus empty or all of `(0, 1]`.

* `u`: the real function on `[0, 1]`
* `hu`: `u` is continuous on `[0, 1]`
* `hlag`: the lag condition: for `0 ≤ s < t ≤ 1`, `u t − u s` has the sign of `u (t − s) − u 0`
* `d`, `d'`: two lags
* `hd`, `hd'`: `d, d' ∈ (0, 1]`

The result is that `u d − u 0` and `u d' − u 0` have the same sign (`SignType.sign`). -/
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
`c = u 0`, `d = u (t − s)`.

* `a`, `b`, `c`, `d`: the four real numbers; `b − a` and `d − c` are compared
* `h₁`: `a < b` if and only if `c < d`
* `h₂`: `b < a` if and only if `d < c`

The result is that `b − a` and `d − c` have the same sign. -/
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
note's Section 3, item (G), with `d = 1` and `d' = α`).

* `u`: the real function on `[0, 1]`
* `hu`: `u` is continuous on `[0, 1]`
* `hlag`: the lag condition of `lagSign`
* `d`, `d'`: two lags
* `hd`, `hd'`: `d, d' ∈ (0, 1]`

The result is `u 0 ≤ u d ↔ u 0 ≤ u d'`. -/
theorem lagSign_le_iff {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hlag : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      SignType.sign (u t - u s) = SignType.sign (u (t - s) - u 0))
    {d d' : ℝ} (hd : d ∈ Ioc (0 : ℝ) 1) (hd' : d' ∈ Ioc (0 : ℝ) 1) :
    u 0 ≤ u d ↔ u 0 ≤ u d' := by
  rw [← sub_nonneg, ← sign_nonneg_iff, lagSign hu hlag hd hd', sign_nonneg_iff, sub_nonneg]

/-! ### F4: the logarithmic outer function from integer multipliers -/

/-- `G 1 = 0`, from the multiplier `1`.

* `G`: the real function on `[1, ∞)`
* `hmul`: `G (k y) = G y + G k` for every natural `k ≥ 1` and every `y ≥ 1`

The result is `G 1 = 0`. -/
private theorem logOuter_map_one {G : ℝ → ℝ}
    (hmul : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, 1 ≤ y → G (k * y) = G y + G k) : G 1 = 0 := by
  have h := hmul 1 le_rfl 1 le_rfl
  rw [Nat.cast_one, one_mul] at h
  linarith

/-- the rational multipliers `p / q ≥ 1`, with `p` and `q` natural numbers.

* `G`: the real function on `[1, ∞)`
* `hmul`: `G (k y) = G y + G k` for every natural `k ≥ 1` and every `y ≥ 1`
* `p`, `q`: the numerator and the denominator
* `hq`: `q ≥ 1`
* `hpq`: `p / q ≥ 1`
* `a`: the point that is multiplied
* `ha`: `a ≥ 1`

The result is `G (a · p / q) = G a + G (p / q)`. -/
private theorem logOuter_mul_ratio {G : ℝ → ℝ}
    (hmul : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, 1 ≤ y → G (k * y) = G y + G k)
    {p q : ℕ} (hq : 1 ≤ q) (hpq : (1 : ℝ) ≤ p / q) {a : ℝ} (ha : 1 ≤ a) :
    G (a * (p / q)) = G a + G (p / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqp : (q : ℝ) ≤ p := by rwa [le_div_iff₀ hq0, one_mul] at hpq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 1 ≤ p := by exact_mod_cast hq1.trans hqp
  have e1 := hmul q hq (a * (p / q)) (one_le_mul_of_one_le_of_one_le ha hpq)
  have e2 := hmul p hp a ha
  have e3 := hmul q hq (p / q) hpq
  have e4 := hmul p hp 1 le_rfl
  rw [show (q : ℝ) * (a * (p / q)) = p * a by field_simp] at e1
  rw [show (q : ℝ) * (p / q) = p * 1 by field_simp] at e3
  have := logOuter_map_one hmul
  linarith

/-- the real multipliers: `G (a b) = G a + G b` for `a, b ≥ 1`, by continuity from the rational
ones (the rationals are dense, `Rat.denseRange_cast`).

* `G`: the real function on `[1, ∞)`
* `hc`: `G` is continuous on `[1, ∞)`
* `hmul`: `G (k y) = G y + G k` for every natural `k ≥ 1` and every `y ≥ 1`
* `a`, `b`: the two factors
* `ha`, `hb`: `a ≥ 1` and `b ≥ 1`

The result is `G (a b) = G a + G b`. -/
private theorem logOuter_mul {G : ℝ → ℝ} (hc : ContinuousOn G (Ici 1))
    (hmul : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, 1 ≤ y → G (k * y) = G y + G k)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : G (a * b) = G a + G b := by
  have hm : Continuous fun t : ℝ => max t 1 := continuous_id.max continuous_const
  have hc₁ : Continuous fun t : ℝ => G (a * max t 1) :=
    hc.comp_continuous (continuous_const.mul hm)
      fun t => one_le_mul_of_one_le_of_one_le ha (le_max_right t 1)
  have hc₂ : Continuous fun t : ℝ => G a + G (max t 1) :=
    continuous_const.add (hc.comp_continuous hm fun t => le_max_right t 1)
  have hext := Continuous.ext_on (Rat.denseRange_cast (𝕜 := ℝ)) hc₁ hc₂ (by
    rintro _ ⟨r, rfl⟩
    rcases le_or_gt (r : ℝ) 1 with hr | hr
    · simp only [max_eq_right hr, mul_one, logOuter_map_one hmul, add_zero]
    · simp only [max_eq_left hr.le]
      have hr0 : 0 < r := by exact_mod_cast (zero_lt_one.trans hr)
      obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 hr0.le)
      have hrpq : (r : ℝ) = p / r.den := by
        rw [Rat.cast_def, hp]
        push_cast
        rfl
      rw [hrpq] at hr ⊢
      exact logOuter_mul_ratio hmul (Nat.one_le_iff_ne_zero.2 r.den_nz) hr.le ha)
  have := congrFun hext b
  simpa only [max_eq_left hb] using this

/-- **Step 3 of F4: integer multipliers give an extension that turns products into sums**: if
`G` is continuous and strictly increasing on `[1, ∞)` and `G (k y) = G y + G k` for every integer
`k ≥ 1` and every `y ≥ 1`, then some `L`, strictly increasing on `(0, ∞)` with
`L (x y) = L x + L y` for `x, y > 0`, agrees with `G` on `[1, ∞)`.

`notes/phase-a-gac-ip.md`, Section 5.1, step 3, in the note's `G` (step U15 of
`notes/phase-a-ip-findings.md`, Section 7); used by `logOuter_of_multipliers_one`, where
`AdditiveOuter` applies to `L`. Not in Mathlib, whose Cauchy equations (`map_real_smul`) ask
additivity on a whole group. New here: the statement and the proof, which takes the limits in
another order than the note: the rational multipliers `p / q ≥ 1` (integer multipliers on both
sides), then the real ones by continuity and the density of the rationals
(`Rat.denseRange_cast`, `Continuous.ext_on`), so `G (a b) = G a + G b` for `a, b ≥ 1`; then
`L x = G (x m) − G m`, the same for every `m ≥ 1` with `x m ≥ 1`.

* `G`: the real function on `[1, ∞)`
* `hc`: `G` is continuous on `[1, ∞)`
* `hmono`: `G` is strictly increasing on `[1, ∞)`
* `hmul`: `G (k y) = G y + G k` for every natural `k ≥ 1` and every `y ≥ 1`

The result is the existence of `L`, strictly increasing on `(0, ∞)`, with `L (x y) = L x + L y`
for all `x, y > 0` and `L y = G y` for every `y ≥ 1`. -/
theorem logOuter_extension_of_multipliers {G : ℝ → ℝ} (hc : ContinuousOn G (Ici 1))
    (hmono : StrictMonoOn G (Ici 1))
    (hmul : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, 1 ≤ y → G (k * y) = G y + G k) :
    ∃ L : ℝ → ℝ, StrictMonoOn L (Ioi 0) ∧ (∀ x y : ℝ, 0 < x → 0 < y → L (x * y) = L x + L y) ∧
      ∀ y : ℝ, 1 ≤ y → L y = G y := by
  have hG1 := logOuter_map_one hmul
  -- for `x > 0`, the multiplier `max 1 x⁻¹ ≥ 1` lifts `x` into `[1, ∞)`
  have hn : ∀ x : ℝ, 0 < x → 1 ≤ x * max 1 x⁻¹ := fun x hx => by
    calc (1 : ℝ) = x * x⁻¹ := (mul_inv_cancel₀ hx.ne').symm
      _ ≤ x * max 1 x⁻¹ := mul_le_mul_of_nonneg_left (le_max_right _ _) hx.le
  -- the extension `L x = G (x m) − G m`, the same for every admissible `m`
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℝ, L = fun x => G (x * max 1 x⁻¹) - G (max 1 x⁻¹) := ⟨_, rfl⟩
  have hLm : ∀ x m : ℝ, 0 < x → 1 ≤ m → 1 ≤ x * m → L x = G (x * m) - G m := by
    intro x m hx hm hxm
    have e1 := logOuter_mul hc hmul (hn x hx) hm
    have e2 := logOuter_mul hc hmul hxm (le_max_left 1 x⁻¹)
    rw [show x * m * max 1 x⁻¹ = x * max 1 x⁻¹ * m by ring] at e2
    rw [hL]
    linarith
  have hLmul : ∀ x y : ℝ, 0 < x → 0 < y → L (x * y) = L x + L y := by
    intro x y hx hy
    have hmx := le_max_left 1 x⁻¹
    have hmy := le_max_left 1 y⁻¹
    have hxy : x * y * (max 1 x⁻¹ * max 1 y⁻¹) = x * max 1 x⁻¹ * (y * max 1 y⁻¹) := by ring
    have e := hLm (x * y) (max 1 x⁻¹ * max 1 y⁻¹) (mul_pos hx hy)
      (one_le_mul_of_one_le_of_one_le hmx hmy)
      (by rw [hxy]; exact one_le_mul_of_one_le_of_one_le (hn x hx) (hn y hy))
    rw [e, hxy, logOuter_mul hc hmul (hn x hx) (hn y hy), logOuter_mul hc hmul hmx hmy,
      hLm x _ hx hmx (hn x hx), hLm y _ hy hmy (hn y hy)]
    ring
  have hLmono : StrictMonoOn L (Ioi 0) := by
    intro x hx y hy hxy
    have hmx := le_max_left 1 x⁻¹
    have hxm := hn x hx
    have hym : x * max 1 x⁻¹ < y * max 1 x⁻¹ :=
      mul_lt_mul_of_pos_right hxy (zero_lt_one.trans_le hmx)
    rw [hLm x _ hx hmx hxm, hLm y _ (lt_trans hx hxy) hmx (hxm.trans hym.le)]
    have := hmono (mem_Ici.2 hxm) (mem_Ici.2 (hxm.trans hym.le)) hym
    linarith
  refine ⟨L, hLmono, hLmul, fun y hy => ?_⟩
  have := hLm y 1 (zero_lt_one.trans_le hy) le_rfl (by rwa [mul_one])
  rw [mul_one, hG1, sub_zero] at this
  exact this

/-- **F4 on `[1, ∞)`: integer multipliers give the logarithm**: if `G` is continuous and strictly
increasing on `[1, ∞)` and `G (k y) = G y + G k` for every integer `k ≥ 1` and every `y ≥ 1`, then
`G y = λ log₂ y` on `[1, ∞)` for some `λ > 0`, given the named hypothesis `AdditiveOuter` (Q3,
taken as an argument, rule 8a).

`notes/phase-a-gac-ip.md`, Section 5.1, steps 3 and 4, in the note's `G`; the form in `F` is
`logOuter_of_multipliers`. Not in Mathlib, whose Cauchy equations (`map_real_smul`) ask
additivity on a whole group. New here: the statement and the proof: step 3 is
`logOuter_extension_of_multipliers`, which extends `G` to an `L` on `(0, ∞)`, strictly
increasing with `L (x y) = L x + L y`; `AdditiveOuter` applies to `L` (step 4).

* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `G`: the real function on `[1, ∞)`
* `hc`: `G` is continuous on `[1, ∞)`
* `hmono`: `G` is strictly increasing on `[1, ∞)`
* `hmul`: `G (k y) = G y + G k` for every natural `k ≥ 1` and every `y ≥ 1`

The result is the existence of `λ > 0` (`lam`) with `G y = λ log₂ y` for every `y ≥ 1`. -/
theorem logOuter_of_multipliers_one (hAO : AdditiveOuter) {G : ℝ → ℝ}
    (hc : ContinuousOn G (Ici 1)) (hmono : StrictMonoOn G (Ici 1))
    (hmul : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, 1 ≤ y → G (k * y) = G y + G k) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ y : ℝ, 1 ≤ y → G y = lam * Real.logb 2 y := by
  obtain ⟨L, hLmono, hLmul, hLG⟩ := logOuter_extension_of_multipliers hc hmono hmul
  obtain ⟨lam, hlam, hlog⟩ := hAO L hLmono hLmul
  exact ⟨lam, hlam, fun y hy => by rw [← hLG y hy, hlog y (zero_lt_one.trans_le hy)]⟩

/-- **F4: the logarithmic outer function from integer multipliers**: if `α > 0`, `F` is continuous
and strictly increasing on `[α, ∞)` and `F (k X) = F X + F (k α)` for every integer `k ≥ 1` and
every `X ≥ α`, then `F X = λ log₂ (X / α)` on `[α, ∞)` for some `λ > 0`, given the named
hypothesis `AdditiveOuter` (Q3, taken as an argument, rule 8a).

Step F4 of `notes/phase-a-gac-ip.md`, Section 9; Section 5.1, steps 2 to 4. In step T3,
`α = f 1` and `X` ranges over the sums of `f` over the realised profiles, which fill `[α, ∞)`
(V4); (I7-S) with a static component in `k` goals gives the hypothesis (step 1), and the
conclusion with `φ = f / α` is `IPLogForm`. In step T6 (Section 6, step 6) `α = β`. Not in
Mathlib. New here: the statement; the proof applies `logOuter_of_multipliers_one` to
`G y = F (α y)` (step 2).

* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `F`: the real function on `[α, ∞)`, the outer function
* `α`: the left end of the half-line (in step T3, `f 1`)
* `hα`: `α > 0`
* `hc`: `F` is continuous on `[α, ∞)`
* `hmono`: `F` is strictly increasing on `[α, ∞)`
* `hmul`: `F (k X) = F X + F (k α)` for every natural `k ≥ 1` and every `X ≥ α`

The result is the existence of `λ > 0` (`lam`) with `F X = λ log₂ (X / α)` for every `X ≥ α`. -/
theorem logOuter_of_multipliers (hAO : AdditiveOuter) {F : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : ContinuousOn F (Ici α)) (hmono : StrictMonoOn F (Ici α))
    (hmul : ∀ k : ℕ, 1 ≤ k → ∀ X : ℝ, α ≤ X → F (k * X) = F X + F (k * α)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ X : ℝ, α ≤ X → F X = lam * Real.logb 2 (X / α) := by
  have hmaps : MapsTo (fun y => α * y) (Ici 1) (Ici α) := fun y hy => by
    simpa using mul_le_mul_of_nonneg_left (mem_Ici.1 hy) hα.le
  obtain ⟨lam, hlam, hG⟩ := logOuter_of_multipliers_one (G := fun y => F (α * y)) hAO
    (hc.comp (by fun_prop) hmaps)
    (fun x hx y hy hxy => hmono (hmaps hx) (hmaps hy) (mul_lt_mul_of_pos_left hxy hα))
    (fun k hk y hy => by
      have := hmul k hk (α * y) (hmaps hy)
      show F (α * (k * y)) = F (α * y) + F (α * k)
      rw [show α * (k * y) = k * (α * y) by ring, this, mul_comm α k])
  refine ⟨lam, hlam, fun X hX => ?_⟩
  have := hG (X / α) (by rwa [le_div_iff₀ hα, one_mul])
  rwa [mul_div_cancel₀ X hα.ne'] at this

end SafeAgents
