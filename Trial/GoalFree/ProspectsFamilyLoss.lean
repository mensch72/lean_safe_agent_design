import Trial.GoalFree.ProspectsFamilyIff

/-!
# What failing and waiting cost in the family of metrics (trial, for review)

No axiom of the list `ProspectOptionAxioms` says how a random wait counts, or what a chance to fail
costs. For the metrics that meet it (`prospectOptionAxioms_iff`) both follow. With the number
`κ = ζ − 1 + 1/β`, which is at least `ζ` and equal to it for `β = 1`:

* **`prospectFamily_thin`**: if every plan is carried out only with the chance `p`, and otherwise
  nothing comes of it, the metric falls by `κ log₂ (1/p)` bits, whatever the prospect is.
* **`prospectFamily_wait`**: a random wait `D` for one sure outcome of volume 1 has the value
  `κ log₂ E[e^(−(ζ r / κ) D)]`. A fixed wait `d` costs `ζ r d / ln 2` bits for each `β`
  (`prospectFamily_wait_fixed`).

**Status**: proved with the standard axioms only; no `sorry`. Definition for review:
`Prospect.wait`, an example.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

/-- **One outcome of volume 1 after a random wait**, without any choice.

* `μ`: the law of the wait; if it has less than the mass 1, the outcome may fail to come

The result is a prospect. -/
noncomputable def Prospect.wait (μ : Measure ℝ) : Prospect where
  Out := Unit
  Opt := Unit
  law := fun _ _ => μ
  vol := fun _ => 1

open Prospect

variable {β ζ r : ℝ} {μ : Measure ℝ}

/-- the prospect with one outcome has one outcome only.

* `μ`: the law of the wait

The result is the instance of `Unique`. -/
instance (μ : Measure ℝ) : Unique (wait μ).Out := inferInstanceAs (Unique Unit)

/-- the laws of one outcome after a random wait.

* `h1`, `h0`, `hμ`: `μ Set.univ ≤ 1`; `μ (Set.Iio 0) = 0`; `μ ≠ 0`
* `μ`: the law of the wait (implicit), with `h1`: its mass is at most 1, `h0`: nothing comes before
  now, `hμ`: the outcome can come

The result is `Prospect.Ok`. -/
theorem ok_wait (h1 : μ univ ≤ 1) (h0 : μ (Iio 0) = 0) (hμ : μ ≠ 0) : (wait μ).Ok where
  mass := fun _ => (Fintype.sum_unique _).le.trans h1
  later := fun _ _ => h0
  vol := fun _ => one_pos
  some := ⟨(), (), hμ⟩

/-- the greatest sum for one outcome after a random wait.

* `μ`: an element of `MeasureTheory.Measure ℝ`
* `α`, `z`, `s`: a number (implicit)
* `h1`, `h0`, `hμ`, `hs`: `μ Set.univ ≤ 1`; `μ (Set.Iio 0) = 0`; `μ ≠ 0`; `0 ≤ s`
* `hα`, `hz`: `0 < α`; `0 ≤ z`
* `μ` (implicit), with `h1`, `h0`, `hμ` as in `ok_wait`
* `α`, `z`, `s` (implicit), with `hs`: a rate that is not negative, `hα`: a positive order, `hz`: an
  exponent that is not negative

The result is the equation. -/
theorem bestSum_wait (h1 : μ univ ≤ 1) (h0 : μ (Iio 0) = 0) (hμ : μ ≠ 0) {α z s : ℝ} (hs : 0 ≤ s)
    (hα : 0 < α) (hz : 0 ≤ z) : (wait μ).bestSum α z s = (meanDisc s μ).toReal ^ z := by
  have m0 : 0 ≤ (meanDisc s μ).toReal := ENNReal.toReal_nonneg
  have e : ∀ {J : Type} [Fintype J] (h : J → Unit) {w : J → ℝ}, IsLaw w →
      rowSum α z (wait μ).vol (fun j => (wait μ).disc s (h j)) w = (meanDisc s μ).toReal ^ z :=
    fun {J} _ h {w} hw => by
      refine (Fintype.sum_unique _).trans ?_
      have hm : meanOrder α w (fun _ : J => (meanDisc s μ).toReal) = (meanDisc s μ).toReal := by
        rw [meanOrder, ← Finset.sum_mul, hw.2, one_mul, ← Real.rpow_mul m0,
          mul_one_div_cancel hα.ne', Real.rpow_one]
      show (1 : ℝ) ^ (1 - z) * meanOrder α w (fun _ : J => (meanDisc s μ).toReal) ^ z = _
      rw [hm, Real.one_rpow, one_mul]
  have hw : IsLaw fun _ : Unit => (1 : ℝ) := ⟨fun _ => zero_le_one, by simp⟩
  exact le_antisymm (bestSum_le fun n h w hw => (e h hw).le) ((e (fun _ : Unit => ()) hw).ge.trans
    ((ok_wait h1 h0 hμ).rowSum_le hs hα hz (fun _ : Unit => ()) hw))

/-- **What a random wait counts**: `κ log₂ E[e^(−(ζ r / κ) D)]` with `κ = ζ − 1 + 1/β`.

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `hb`, `hb'`, `hζ`, `hr`: `0 < β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `h1`, `h0`, `hμ`: `μ Set.univ ≤ 1`; `μ (Set.Iio 0) = 0`; `μ ≠ 0`
* `β` (implicit), with `hb`, `hb'`: positive and at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `μ`: the law of the wait (implicit), with `h1`, `h0`, `hμ` as in `ok_wait`

The result is the equation. -/
theorem prospectFamily_wait (hb : 0 < β) (hb' : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r)
    (h1 : μ univ ≤ 1) (h0 : μ (Iio 0) = 0) (hμ : μ ≠ 0) :
    prospectFamily β ζ r (wait μ) = (ζ - 1 + 1 / β)
      * Real.logb 2 (meanDisc (ζ * r / (ζ - 1 + 1 / β)) μ).toReal := by
  have z0 : 0 < ζ := one_pos.trans_le hζ
  have hO := ok_wait h1 h0 hμ
  have pos : ∀ {s : ℝ}, 0 ≤ s → 0 < (meanDisc s μ).toReal := fun hs =>
    ENNReal.toReal_pos (fun h' => hμ ((meanDisc_eq_zero_iff _ _).1 h'))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hO.meanDisc_le_one hs () ()))
  rcases hb'.eq_or_lt with rfl | hb'
  · have e : prospectValue ζ r (wait μ) = (meanDisc r μ).toReal ^ ζ := by
      refine (Fintype.sum_unique _).trans ?_
      have hbest : (wait μ).best r () = (meanDisc r μ).toReal :=
        congrArg ENNReal.toReal (iSup_const (ι := Unit) (a := meanDisc r μ))
      show (1 : ℝ) ^ (1 - ζ) * (wait μ).best r () ^ ζ = _
      rw [hbest, Real.one_rpow, one_mul]
    rw [prospectFamily, ite_eq_left rfl, prospectPower, e,
      Real.logb_rpow_eq_mul_logb_of_pos (pos hr), div_one, sub_add_cancel,
      mul_div_cancel_left₀ _ z0.ne']
    field_simp
  · have hz : (0 : ℝ) < 1 + (ζ - 1) * β := one_pos.trans_le (one_le_betweenExp hb.le hζ)
    have hs : 0 ≤ ζ * r * β / (1 + (ζ - 1) * β) :=
      div_nonneg (mul_nonneg (mul_nonneg z0.le hr) hb.le) hz.le
    have e1 : ζ - 1 + 1 / β = (1 + (ζ - 1) * β) / β := by
      field_simp
      ring
    have e2 : ζ * r / (ζ - 1 + 1 / β) = ζ * r * β / (1 + (ζ - 1) * β) := by
      rw [e1, div_div_eq_mul_div]
    rw [prospectFamily, ite_eq_right hb'.ne, prospectBetween, bestSum_wait h1 h0 hμ hs
      (one_pos.trans (one_lt_betweenOrder hb hb' hζ)) hz.le,
      Real.logb_rpow_eq_mul_logb_of_pos (pos hs), e2, e1]
    ring

/-- **What a chance to fail costs**: if every plan is carried out with the chance `p` only, the
metric falls by `κ log₂ (1/p)` with `κ = ζ − 1 + 1/β`, the same for all prospects.

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `hb`, `hb'`, `hζ`, `hr`: `0 < β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `hS`, `hp`, `hp'`: `S.Ok`; `0 < p`; `p ≤ 1`
* `β` (implicit), with `hb`, `hb'`: positive and at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `S`: the prospect (implicit), with `hS`: its laws
* `p`: the chance (implicit), with `hp`, `hp'`: `0 < p ≤ 1`

The result is the equation. -/
theorem prospectFamily_thin (hb : 0 < β) (hb' : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S : Prospect}
    (hS : S.Ok) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) : prospectFamily β ζ r (S.thin p)
      = prospectFamily β ζ r S - (ζ - 1 + 1 / β) * Real.logb 2 (1 / p) := by
  have hO : (point p 1 0).Ok := ok_point hp hp' one_pos le_rfl
  have h1 : (ENNReal.ofReal p • Measure.dirac 0 : Measure ℝ) univ ≤ 1 := hO.law_le () ()
  have h0 : (ENNReal.ofReal p • Measure.dirac 0 : Measure ℝ) (Iio 0) = 0 := hO.later () ()
  have hμ : (ENNReal.ofReal p • Measure.dirac 0 : Measure ℝ) ≠ 0 := by
    obtain ⟨_, _, h⟩ := hO.some
    exact h
  have h := prospectFamily_wait hb hb' hζ hr h1 h0 hμ
  have e : prospectFamily β ζ r (point p 1 0) = (ζ - 1 + 1 / β) * Real.logb 2 p := by
    refine h.trans ?_
    rw [meanDisc_smul, meanDisc_dirac, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
      mul_one, ENNReal.toReal_ofReal hp.le]
  rw [(prospectFamily_axioms hb hb' hζ hr).1.thin_eq hS hp hp', e, one_div p, Real.logb_inv]
  ring

/-- **A fixed wait costs the same for each member of the family with the same `ζ` and `r`.**

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `hb`, `hb'`, `hζ`, `hr`: `0 < β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `hd`: `0 ≤ d`
* `β` (implicit), with `hb`, `hb'`: positive and at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `d`: the wait (implicit), with `hd`: not negative

The result is the equation: the wait costs `ζ r d / ln 2` bits. -/
theorem prospectFamily_wait_fixed (hb : 0 < β) (hb' : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {d : ℝ}
    (hd : 0 ≤ d) : prospectFamily β ζ r (wait (Measure.dirac d)) = -(ζ * r * d / Real.log 2) := by
  have h0 : (Measure.dirac d : Measure ℝ) (Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio, indicator_of_notMem (by simpa using hd)]
  have hμ : (Measure.dirac d : Measure ℝ) ≠ 0 := fun h => by
    have h2 : (Measure.dirac d : Measure ℝ) univ = 0 := by
      rw [h]
      rfl
    rw [measure_univ] at h2
    exact one_ne_zero h2
  have hκ : 0 < ζ - 1 + 1 / β := add_pos_of_nonneg_of_pos (sub_nonneg.2 hζ) (one_div_pos.2 hb)
  rw [prospectFamily_wait hb hb' hζ hr (measure_univ).le h0 hμ, meanDisc_dirac,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.logb, Real.log_exp]
  field_simp

end GoalFree

end SafeAgents
