import Trial.Power.OwnReference.ParMiddleOwnBranch
import Trial.Power.OwnReference.ParGeneralOwnHomotopy
import Trial.Power.OwnReference.RoundChoiceStrengthHomotopy

/-!
# Zero-strength fibres of the constrained own-reference equation

There are two different zero-strength operations in the development.  `parScale P 0`
zeroes the assistance and power strengths but leaves the shortfall penalty active;
`P.withStrengthScale 0` zeroes all three score strengths.  This file separates the
two fibres.  In the latter case the law is uniform and the own reference is unique.
In the former case a two-action affine-present equation retains an explicit residual
penalty term, with exact conditions for the two fibres to agree.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open Set Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParGeneralOwnHomotopy

variable {A : Type}

/-! ### The fully zeroed three-strength fibre -/

/-- The constant-score Boltzmann law on the menu of a choice point. -/
noncomputable def zeroStrengthUniformLaw (c : ChoicePoint A) : A → ℝ :=
  fun a => (boltz c.menu (fun _ => 0)).toFinsupp a

/-- At zero scale of all three score strengths, the law is independent of the
reference and is the constant-score Boltzmann law. -/
theorem withStrengthScale_zero_law {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (r : ℝ) :
    (P.withStrengthScale 0).law c r = zeroStrengthUniformLaw c := by
  have hβ0 : 0 < (P.withStrengthScale 0).beta := by
    rw [Par.withStrengthScale_beta]
    exact hβ
  funext a
  have h := congrFun (SafeAgents.Constrained.ParHomotopy.law_eq_boltz hβ0 c r) a
  simpa only [Par.withStrengthScale_zero_net, zeroStrengthUniformLaw] using h

/-- An available action has uniform probability at fully zero strength. -/
theorem zeroStrengthUniformLaw_apply_of_mem {c : ChoicePoint A}
    (hn : c.menu.Nodup) {a : A} (ha : a ∈ c.menu) :
    zeroStrengthUniformLaw c a = 1 / (c.menu.length : ℝ) := by
  simpa [zeroStrengthUniformLaw] using
    (SafeAgents.SoftmaxHomotopy.apply_zero hn (fun _ : A => (0 : ℝ)) ha)

/-- An action outside the menu has probability zero at fully zero strength. -/
theorem zeroStrengthUniformLaw_apply_of_not_mem {c : ChoicePoint A}
    {a : A} (ha : a ∉ c.menu) : zeroStrengthUniformLaw c a = 0 := by
  exact boltz_apply_out _ ha

/-- The fully zeroed own-reference fibre is the singleton determined by the
present value of the uniform law. -/
theorem own_withStrengthScale_zero_iff {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (r : ℝ) :
    own (P.withStrengthScale 0) c r ↔ r = c.present (zeroStrengthUniformLaw c) := by
  change c.present ((P.withStrengthScale 0).law c r) = r ↔ _
  rw [withStrengthScale_zero_law hβ]
  exact eq_comm

/-- Every choice point has exactly one own reference when all three score
strengths vanish.  No nonemptiness or nodup assumption is needed. -/
theorem existsUnique_own_withStrengthScale_zero {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) : ∃! r, own (P.withStrengthScale 0) c r := by
  refine ⟨c.present (zeroStrengthUniformLaw c),
    (own_withStrengthScale_zero_iff hβ c _).2 rfl, ?_⟩
  intro r hr
  exact (own_withStrengthScale_zero_iff hβ c r).1 hr

/-- The unique fully zeroed own reference is its least own reference. -/
theorem ownLeast_withStrengthScale_zero_iff {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (r : ℝ) :
    ownLeast (P.withStrengthScale 0) c r ↔
      r = c.present (zeroStrengthUniformLaw c) := by
  constructor
  · intro h
    exact (own_withStrengthScale_zero_iff hβ c r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (own_withStrengthScale_zero_iff hβ c _).2 rfl
    · intro y hy
      rw [(own_withStrengthScale_zero_iff hβ c y).1 hy]

/-- The unique fully zeroed own reference is its greatest own reference. -/
theorem ownGreatest_withStrengthScale_zero_iff {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (r : ℝ) :
    ownGreatest (P.withStrengthScale 0) c r ↔
      r = c.present (zeroStrengthUniformLaw c) := by
  constructor
  · intro h
    exact (own_withStrengthScale_zero_iff hβ c r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (own_withStrengthScale_zero_iff hβ c _).2 rfl
    · intro y hy
      rw [(own_withStrengthScale_zero_iff hβ c y).1 hy]

/-! ### The zero scale with residual shortfall penalty -/

/-- When only assistance and power strengths are scaled to zero, the net score
is exactly the negative residual shortfall penalty. -/
theorem parScale_zero_net (P : Par) (c : ChoicePoint A) (r : ℝ) (a : A) :
    (parScale P 0).net c r a = -P.penalty r * max 0 (r - c.after a) := by
  rw [Par.net_eq]
  change P.weight r * (0 * P.betaA) * c.assist a -
      P.penalty r * max 0 (r - c.after a) +
      (1 - P.weight r) * (0 * P.betaP) * c.after a = _
  ring

/-- If the shortfall is constant on the menu, the residual penalty is a common
score shift and the zero-scale law agrees with the fully zeroed uniform law. -/
theorem parScale_zero_law_eq_of_shortfall_const {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (r k : ℝ)
    (hk : ∀ a ∈ c.menu, max 0 (r - c.after a) = k) :
    (parScale P 0).law c r = zeroStrengthUniformLaw c := by
  rw [← withStrengthScale_zero_law hβ c r]
  have hβ0 : 0 < (parScale P 0).beta := by
    simpa only [parScale, Par.withStrengths] using hβ
  have hβ1 : 0 < (P.withStrengthScale 0).beta := by
    rw [Par.withStrengthScale_beta]
    exact hβ
  apply law_congr hβ0 hβ1 rfl (-P.penalty r * k)
  intro a ha
  rw [parScale_zero_net, Par.withStrengthScale_zero_net, hk a ha]
  ring

/-- On a reference region where the shortfall is constant on the menu, the
residual-penalty own fibre is exactly the fully zeroed singleton fibre. -/
theorem own_parScale_zero_iff_of_shortfall_const {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (r k : ℝ)
    (hk : ∀ a ∈ c.menu, max 0 (r - c.after a) = k) :
    own (parScale P 0) c r ↔ r = c.present (zeroStrengthUniformLaw c) := by
  change c.present ((parScale P 0).law c r) = r ↔ _
  rw [parScale_zero_law_eq_of_shortfall_const hβ c r k hk]
  exact eq_comm

/-- Equal continuation values make the residual shortfall constant, so the
zero-scale own fibre is the uniform-law singleton. -/
theorem own_parScale_zero_iff_of_after_const {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (a₀ : A)
    (hafter : ∀ a ∈ c.menu, c.after a = c.after a₀) (r : ℝ) :
    own (parScale P 0) c r ↔ r = c.present (zeroStrengthUniformLaw c) := by
  exact own_parScale_zero_iff_of_shortfall_const hβ c r
    (max 0 (r - c.after a₀)) (fun a ha => by rw [hafter a ha])

/-- Below every continuation value all shortfalls vanish, and again the two
zero-strength fibres agree. -/
theorem own_parScale_zero_iff_of_le_after {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (r : ℝ) (hr : ∀ a ∈ c.menu, r ≤ c.after a) :
    own (parScale P 0) c r ↔ r = c.present (zeroStrengthUniformLaw c) := by
  exact own_parScale_zero_iff_of_shortfall_const hβ c r 0
    (fun a ha => max_eq_left (sub_nonpos.mpr (hr a ha)))

/-! ### Exact affine two-action reductions at zero scale -/

/-- At fully zero strength, an affine-present two-action own equation has the
explicit unique solution `α + δ / 2`. -/
theorem own_withStrengthScale_zero_pair_affine_iff {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b])
    (α δ : ℝ) (hpres : ∀ p ∈ lawsOn c.menu, c.present p = α + δ * p a) (r : ℝ) :
    own (P.withStrengthScale 0) c r ↔ r = α + δ / 2 := by
  have hβ0 : 0 < (P.withStrengthScale 0).beta := by
    rw [Par.withStrengthScale_beta]
    exact hβ
  rw [own_iff_pair_affine hβ0 hab hm α δ hpres r]
  simp only [Par.withStrengthScale_zero_net, sub_self, Real.sigmoid_zero]
  have hδ : α + δ * (2 : ℝ)⁻¹ = α + δ / 2 := by ring
  rw [hδ]

/-- At zero assistance and power strengths, an affine-present two-action own
equation retains exactly the residual shortfall-penalty sigmoid. -/
theorem own_parScale_zero_pair_affine_iff {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b])
    (α δ : ℝ) (hpres : ∀ p ∈ lawsOn c.menu, c.present p = α + δ * p a) (r : ℝ) :
    own (parScale P 0) c r ↔
      r = α + δ * Real.sigmoid (-P.penalty r *
        (max 0 (r - c.after a) - max 0 (r - c.after b))) := by
  have hβ0 : 0 < (parScale P 0).beta := by
    simpa only [parScale, Par.withStrengths] using hβ
  rw [own_iff_pair_affine hβ0 hab hm α δ hpres r]
  have hnet : (parScale P 0).net c r a - (parScale P 0).net c r b =
      -P.penalty r * (max 0 (r - c.after a) - max 0 (r - c.after b)) := by
    rw [parScale_zero_net, parScale_zero_net]
    ring
  rw [hnet]

/-- If the two residual shortfalls agree at a reference, the zero-scale
affine-present equation collapses to the uniform-law value at that reference. -/
theorem own_parScale_zero_pair_affine_iff_of_shortfall_eq {P : Par}
    (hβ : 0 < P.beta) {c : ChoicePoint A} {a b : A} (hab : a ≠ b)
    (hm : c.menu = [a, b]) (α δ : ℝ)
    (hpres : ∀ p ∈ lawsOn c.menu, c.present p = α + δ * p a) (r : ℝ)
    (hs : max 0 (r - c.after a) = max 0 (r - c.after b)) :
    own (parScale P 0) c r ↔ r = α + δ / 2 := by
  rw [own_parScale_zero_pair_affine_iff hβ hab hm α δ hpres r, hs, sub_self]
  simp only [mul_zero, Real.sigmoid_zero]
  have hδ : α + δ * (2 : ℝ)⁻¹ = α + δ / 2 := by ring
  rw [hδ]

/-! ### Explicit branches: residual penalty can separate the zero fibres -/

/-- The uniform-law present value of the original high point. -/
theorem high_zeroStrengthUniformLaw_present :
    highPoint.present (zeroStrengthUniformLaw highPoint) = 5 / 4 := by
  change 1 + zeroStrengthUniformLaw highPoint true / 2 = 5 / 4
  rw [zeroStrengthUniformLaw_apply_of_mem (c := highPoint)
    (by simp [highPoint]) (by simp [highPoint])]
  norm_num [highPoint]

/-- The uniform-law present value of the original low point. -/
theorem low_zeroStrengthUniformLaw_present :
    lowPoint.present (zeroStrengthUniformLaw lowPoint) = -3 / 4 := by
  change -1 + zeroStrengthUniformLaw lowPoint true / 2 = -3 / 4
  rw [zeroStrengthUniformLaw_apply_of_mem (c := lowPoint)
    (by simp [lowPoint]) (by simp [lowPoint])]
  norm_num [lowPoint]

/-- The uniform-law present value of the penalised high point. -/
theorem penaltyHigh_zeroStrengthUniformLaw_present :
    penaltyHighPoint.present (zeroStrengthUniformLaw penaltyHighPoint) = 5 / 4 := by
  change 1 + zeroStrengthUniformLaw penaltyHighPoint true / 2 = 5 / 4
  rw [zeroStrengthUniformLaw_apply_of_mem (c := penaltyHighPoint)
    (by simp [penaltyHighPoint]) (by simp [penaltyHighPoint])]
  norm_num [penaltyHighPoint]

/-- The uniform-law present value of the penalised low point. -/
theorem penaltyLow_zeroStrengthUniformLaw_present :
    penaltyLowPoint.present (zeroStrengthUniformLaw penaltyLowPoint) = -3 / 4 := by
  change -1 + zeroStrengthUniformLaw penaltyLowPoint true / 2 = -3 / 4
  rw [zeroStrengthUniformLaw_apply_of_mem (c := penaltyLowPoint)
    (by simp [penaltyLowPoint]) (by simp [penaltyLowPoint])]
  norm_num [penaltyLowPoint]

/-- The original high point has the same unique zero-scale reference under
both zero-strength operations. -/
theorem high_own_withStrengthScale_zero_iff (r : ℝ) :
    own (strengthPar.withStrengthScale 0) highPoint r ↔ r = 5 / 4 := by
  rw [own_withStrengthScale_zero_iff (P := strengthPar)
    (by norm_num [strengthPar]) highPoint r, high_zeroStrengthUniformLaw_present]

/-- Equal continuations make the residual-penalty zero fibre of the original
high point agree with the fully zeroed fibre. -/
theorem high_own_parScale_zero_iff (r : ℝ) :
    own (parScale strengthPar 0) highPoint r ↔ r = 5 / 4 := by
  rw [own_parScale_zero_iff_of_after_const (P := strengthPar)
    (by norm_num [strengthPar]) highPoint false
    (by intro a ha; simp [highPoint]) r, high_zeroStrengthUniformLaw_present]

/-- The two zero-strength fibres of the original high point coincide. -/
theorem high_zero_fibres_agree (r : ℝ) :
    own (parScale strengthPar 0) highPoint r ↔
      own (strengthPar.withStrengthScale 0) highPoint r := by
  rw [high_own_parScale_zero_iff, high_own_withStrengthScale_zero_iff]

/-- The original low point also has the same unique reference under both
zero-strength operations. -/
theorem low_own_withStrengthScale_zero_iff (r : ℝ) :
    own (strengthPar.withStrengthScale 0) lowPoint r ↔ r = -3 / 4 := by
  rw [own_withStrengthScale_zero_iff (P := strengthPar)
    (by norm_num [strengthPar]) lowPoint r, low_zeroStrengthUniformLaw_present]

/-- The residual-penalty zero fibre of the original low point is the explicit
low branch at zero power strength. -/
theorem low_own_parScale_zero_iff (r : ℝ) :
    own (parScale strengthPar 0) lowPoint r ↔ r = -3 / 4 := by
  simpa [parScale, Par.withStrengths, strengthPar, lowRef_zero] using
    (low_own_iff 0 0 r)

/-- The two zero-strength fibres of the original low point coincide. -/
theorem low_zero_fibres_agree (r : ℝ) :
    own (parScale strengthPar 0) lowPoint r ↔
      own (strengthPar.withStrengthScale 0) lowPoint r := by
  rw [low_own_parScale_zero_iff, low_own_withStrengthScale_zero_iff]

/-- The fully zeroed penalised high point has unique own reference `5 / 4`. -/
theorem penaltyHigh_own_withStrengthScale_zero_iff (r : ℝ) :
    own (strengthPar.withStrengthScale 0) penaltyHighPoint r ↔ r = 5 / 4 := by
  rw [own_withStrengthScale_zero_iff (P := strengthPar)
    (by norm_num [strengthPar]) penaltyHighPoint r,
    penaltyHigh_zeroStrengthUniformLaw_present]

/-- With only assistance and power strengths zeroed, the penalised high point
retains its explicit residual-penalty branch. -/
theorem penaltyHigh_own_parScale_zero_iff (r : ℝ) :
    own (parScale strengthPar 0) penaltyHighPoint r ↔ r = penaltyHighRef 0 := by
  simpa [parScale, Par.withStrengths, strengthPar] using
    (penaltyHigh_own_iff 0 0 r)

/-- The residual penalty strictly raises the penalised high zero reference
above its uniform-law value. -/
theorem five_quarters_lt_penaltyHighRef_zero : 5 / 4 < penaltyHighRef 0 := by
  have h := Real.sigmoid_strictMono (show (0 : ℝ) < 1 by norm_num)
  rw [Real.sigmoid_zero] at h
  simp only [penaltyHighRef, zero_add]
  linarith

/-- The two zero-strength fibres of the penalised high point are different. -/
theorem penaltyHigh_zero_fibres_differ :
    ¬ ∀ r, own (parScale strengthPar 0) penaltyHighPoint r ↔
      own (strengthPar.withStrengthScale 0) penaltyHighPoint r := by
  intro h
  have hfull : own (strengthPar.withStrengthScale 0) penaltyHighPoint (5 / 4) :=
    (penaltyHigh_own_withStrengthScale_zero_iff (5 / 4)).2 rfl
  have hpar : own (parScale strengthPar 0) penaltyHighPoint (5 / 4) :=
    (h (5 / 4)).2 hfull
  have heq := (penaltyHigh_own_parScale_zero_iff (5 / 4)).1 hpar
  have hgt := five_quarters_lt_penaltyHighRef_zero
  linarith

/-- The fully zeroed penalised low point has unique own reference `-3 / 4`. -/
theorem penaltyLow_own_withStrengthScale_zero_iff (r : ℝ) :
    own (strengthPar.withStrengthScale 0) penaltyLowPoint r ↔ r = -3 / 4 := by
  rw [own_withStrengthScale_zero_iff (P := strengthPar)
    (by norm_num [strengthPar]) penaltyLowPoint r,
    penaltyLow_zeroStrengthUniformLaw_present]

/-- With only assistance and power strengths zeroed, the penalised low point
retains its explicit residual-penalty branch. -/
theorem penaltyLow_own_parScale_zero_iff (r : ℝ) :
    own (parScale strengthPar 0) penaltyLowPoint r ↔ r = penaltyLowRef 0 := by
  simpa [parScale, Par.withStrengths, strengthPar] using
    (penaltyLow_own_iff 0 0 r)

/-- The residual penalty strictly raises the penalised low zero reference
above its uniform-law value. -/
theorem neg_three_quarters_lt_penaltyLowRef_zero : -3 / 4 < penaltyLowRef 0 := by
  have h := Real.sigmoid_strictMono (show (0 : ℝ) < 1 by norm_num)
  rw [Real.sigmoid_zero] at h
  simp only [penaltyLowRef, add_zero]
  linarith

/-- The two zero-strength fibres of the penalised low point are different. -/
theorem penaltyLow_zero_fibres_differ :
    ¬ ∀ r, own (parScale strengthPar 0) penaltyLowPoint r ↔
      own (strengthPar.withStrengthScale 0) penaltyLowPoint r := by
  intro h
  have hfull : own (strengthPar.withStrengthScale 0) penaltyLowPoint (-3 / 4) :=
    (penaltyLow_own_withStrengthScale_zero_iff (-3 / 4)).2 rfl
  have hpar : own (parScale strengthPar 0) penaltyLowPoint (-3 / 4) :=
    (h (-3 / 4)).2 hfull
  have heq := (penaltyLow_own_parScale_zero_iff (-3 / 4)).1 hpar
  have hgt := neg_three_quarters_lt_penaltyLowRef_zero
  linarith

end SafeAgents.Constrained.ParOwnBranch
