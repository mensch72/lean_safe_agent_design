import Trial.GoalFree.ProspectsUnique

/-!
# Trial: No metric meets the axioms of the regularised empowerment once plans may come to nothing

On situations two kinds of metrics share the first four axioms: the individual power of the
published note, and the regularised version of Klyubin's empowerment (`regKlyubin`), whose value
after a seen lot is the mean **in bits**. This file shows that the second kind does not extend to
prospects, where the chances of all outcomes together may be less than 1.

* `ProspectShared.scale_bounded`: suppose that a plan which comes to nothing with the chance 1/2
  costs anything at all. Then every scale on which the metric after a seen lot is a mean is bounded
  below. The reason: a lot may bring, with the chance 1/2, a prospect that almost surely comes to
  nothing. The other half is worth something, whatever happens in the first one. But failing twice,
  three times, … costs twice, three times, … as many bits, without a bound.
* `ProspectShared.half_loss`: the chance 1/2 of coming to nothing costs at least as much as the
  choice between two doors is worth, compared with one door of the same total volume.
* **`ProspectShared.not_bits`**: so no metric meets the four axioms with the mean in bits, if the
  choice between two doors is worth more than one door of the same total volume.
* **`ProspectShared.mean_order`**: the mean after a seen lot is that of the numbers `2^(β X)`, with
  one `β > 0`. (For the note's metric `β = ζ`.) Orders below 0 are excluded as well.
* **`not_regProspect`**: no metric on prospects meets the five axioms that hold on situations
  exactly for `regKlyubin ζ r` (`regAxioms_iff`).

**Status**: trial, all proved, no `sorry`. New definitions: the axioms `Prospect.AxiomSeenLotBits`,
`Prospect.AxiomSeenLotMean`, `Prospect.AxiomOptionsAdd`, the examples `Prospect.twoDoors`,
`Prospect.halfOnly`, and `ProspectShared.values`, a device of the proof.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

variable {X : Prospect → ℝ}

namespace Prospect

/-! ### Axioms -/

/-- **After a lot that the human sees, power is the mean of the powers, in bits**
(`AxiomSeenLotBits` for prospects).

* `X`: the metric

The axiom quantifies over the results `C` of the lot, their chances `γ` and the prospect `S` after
each result. The result is a proposition. -/
def AxiomSeenLotBits (X : Prospect → ℝ) : Prop :=
  ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Prospect), (∀ c, 0 < γ c) → ∑ c, γ c = 1 →
    (∀ c, (S c).Ok) → X (lot γ S) = ∑ c, γ c * X (S c)

/-- **After a lot that the human sees, `2^(β X)` is the mean of its values** (`AxiomSeenLotMean` for
prospects).

* `β`: the order of the mean
* `X`: the metric

The axiom quantifies over the results `C` of the lot, their chances `γ` and the prospect `S` after
each result. The result is a proposition. -/
def AxiomSeenLotMean (β : ℝ) (X : Prospect → ℝ) : Prop :=
  ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Prospect), (∀ c, 0 < γ c) → ∑ c, γ c = 1 →
    (∀ c, (S c).Ok) → (2 : ℝ) ^ (β * X (lot γ S)) = ∑ c, γ c * 2 ^ (β * X (S c))

/-- **Over the choice between two separate prospects the numbers of options `2^X` add up**
(`AxiomOptionsAdd` for prospects).

* `X`: the metric

The axiom quantifies over the two prospects. The result is a proposition. -/
def AxiomOptionsAdd (X : Prospect → ℝ) : Prop :=
  ∀ S T : Prospect, S.Ok → T.Ok → (2 : ℝ) ^ X (S.choice T) = 2 ^ X S + 2 ^ X T

/-! ### Two examples -/

/-- **Two doors**: the choice between two outcomes of volume 1, each of which comes surely and at
once if it is chosen. The result is a prospect. -/
noncomputable def twoDoors : Prospect := (point 1 1 0).choice (point 1 1 0)

/-- the two doors have their laws -/
theorem ok_twoDoors : twoDoors.Ok :=
  (ok_point one_pos le_rfl one_pos le_rfl).choice (ok_point one_pos le_rfl one_pos le_rfl)

/-- **One outcome with the chance 1/2, and else nothing**: no choice; the other outcome never comes.
Both have the volume 1/2. The result is a prospect. -/
noncomputable def halfOnly : Prospect where
  Out := Bool
  Opt := Unit
  law := fun _ b => cond b (ENNReal.ofReal (1 / 2) • Measure.dirac 0) 0
  vol := fun _ => 1 / 2

/-- it has its laws -/
theorem ok_halfOnly : halfOnly.Ok where
  mass := fun _ => by
    change ∑ b : Bool, (cond b (ENNReal.ofReal (1 / 2) • Measure.dirac 0) 0 : Measure ℝ) univ ≤ 1
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    simp only [FunLike.coe_zero, Pi.zero_apply, add_zero]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  later := fun _ b => by
    change (cond b (ENNReal.ofReal (1 / 2) • Measure.dirac 0) 0 : Measure ℝ) (Iio 0) = 0
    cases b
    · rfl
    · simp only [Bool.cond_true]
      rw [_root_.smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
        indicator_of_notMem (by simp), smul_zero]
  vol := fun _ => by
    change (0 : ℝ) < 1 / 2
    norm_num
  some := ⟨(), true, fun h => by
    have h1 : (ENNReal.ofReal (1 / 2) • Measure.dirac 0 : Measure ℝ) = 0 := h
    have h2 : (ENNReal.ofReal (1 / 2) • Measure.dirac 0 : Measure ℝ) univ = 0 := by
      rw [h1]
      rfl
    rw [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.ofReal_eq_zero] at h2
    norm_num at h2⟩

end Prospect

open Prospect

/-! ### What a plan that may fail costs -/

/-- the value of one sure outcome of volume 1 that comes at once is 0.

* `hX`: `GoalFree.ProspectShared X`
* `X`: the metric (implicit), with `hX`: the four shared axioms

The result is the equation. -/
theorem ProspectShared.point_one (hX : ProspectShared X) : X (point 1 1 0) = 0 :=
  sureWorld_of hX.fixed

/-- to fail several times costs that many times as much.

* `hX`, `hp`, `hp'`: `GoalFree.ProspectShared X`; `0 < p`; `p ≤ 1`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `p`: the chance that the plan is carried out (implicit), with `hp`, `hp'`: `0 < p ≤ 1`
* `n`: how often

The result is the equation. -/
theorem ProspectShared.loss_pow (hX : ProspectShared X) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ∀ n : ℕ, X (point (p ^ n) 1 0) = n * X (point p 1 0)
  | 0 => by rw [pow_zero, Nat.cast_zero, zero_mul, hX.point_one]
  | n + 1 => by
      have e := hX.thin_eq (ok_point (pow_pos hp n) (pow_le_one₀ hp.le hp') one_pos le_rfl) hp hp'
      rw [thin_point hp.le, hX.loss_pow hp hp' n] at e
      rw [pow_succ', e]
      push_cast
      ring

/-- **On every scale the prospect that almost surely fails is not far below.** If the metric after a
seen lot is the mean on the scale `φ`, then `φ` of a prospect that fails with any chance `1 − q` is
at least a fixed number.

* `hX`, `hφ`, `hq`, `hq'`: `GoalFree.ProspectShared X`; `StrictMono φ`; `0 < q`; `q ≤ 1`
* `h`: `∀ (C : Type) [inst : Fintype C] (γ : C → ℝ) (S : C → GoalFree.Prospect), (∀ (c : C), 0 < γ
  c) → ∑ c, γ c = 1 → (∀ (c : C), (S c).Ok) → φ (X (GoalFree.Prospect.lot γ S)) = ∑ c, γ c * φ (X (S
  c))`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `φ`: the scale (implicit), with `hφ`: strictly increasing, `h`: the equation for seen lots
* `q`: the chance that the plan is carried out (implicit), with `hq`, `hq'`: `0 < q ≤ 1`

The result is the inequality. -/
theorem ProspectShared.scale_ge (hX : ProspectShared X) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (h : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Prospect), (∀ c, 0 < γ c) → ∑ c, γ c = 1 →
      (∀ c, (S c).Ok) → φ (X (Prospect.lot γ S)) = ∑ c, γ c * φ (X (S c))) {q : ℝ} (hq : 0 < q)
    (hq' : q ≤ 1) : 2 * φ (X halfOnly) - φ 0 ≤ φ (X (point q 1 0)) := by
  have g0 : ∀ _ : Bool, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
  have g1 : ∑ _b : Bool, (1 / 2 : ℝ) = 1 := by rw [Fintype.sum_bool]; norm_num
  have hS : ∀ b : Bool, (point (cond b 1 q) 1 0).Ok := by
    rintro (_ | _)
    exacts [ok_point hq hq' one_pos le_rfl, ok_point one_pos le_rfl one_pos le_rfl]
  have hL := Prospect.ok_lot g0 g1 hS
  have le : X halfOnly ≤
      X (Prospect.lot (fun _ : Bool => 1 / 2) fun b => point (cond b 1 q) 1 0) := by
    refine hX.le_of_equiv ok_halfOnly hL
      ⟨fun b => ⟨b, ()⟩, fun z => z.1, fun _ => rfl, fun _ => rfl⟩ (fun _ => ?_) fun _ =>
        ⟨fun _ => (), fun b t => ?_⟩
    · change (1 / 2 : ℝ) * 1 = 1 / 2
      norm_num
    · change (cond b (ENNReal.ofReal (1 / 2) • Measure.dirac 0) 0 : Measure ℝ) (Iic t) ≤
        (ENNReal.ofReal (1 / 2) • ENNReal.ofReal (cond b 1 q) • Measure.dirac 0 : Measure ℝ) (Iic t)
      cases b
      · exact zero_le
      · simp only [Bool.cond_true, ENNReal.ofReal_one, one_smul]
        exact le_rfl
  have e := h Bool _ _ g0 g1 hS
  rw [Fintype.sum_bool] at e
  simp only [Bool.cond_true, Bool.cond_false] at e
  rw [hX.point_one] at e
  have l := hφ.monotone le
  rw [e] at l
  linarith

/-- **If failing costs anything, every scale of the seen lot is bounded below.**

* `hX`, `hφ`: `GoalFree.ProspectShared X`; `StrictMono φ`
* `h`: `∀ (C : Type) [inst : Fintype C] (γ : C → ℝ) (S : C → GoalFree.Prospect), (∀ (c : C), 0 < γ
  c) → ∑ c, γ c = 1 → (∀ (c : C), (S c).Ok) → φ (X (GoalFree.Prospect.lot γ S)) = ∑ c, γ c * φ (X (S
  c))`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `hn`: a plan that comes to nothing with the chance 1/2 is worth less than one that does not
* `φ`: the scale (implicit), with `hφ`: strictly increasing, `h`: the equation for seen lots

The result is the existence of a bound. -/
theorem ProspectShared.scale_bounded (hX : ProspectShared X) (hn : X (point (1 / 2) 1 0) < 0)
    {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (h : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Prospect), (∀ c, 0 < γ c) → ∑ c, γ c = 1 →
      (∀ c, (S c).Ok) → φ (X (Prospect.lot γ S)) = ∑ c, γ c * φ (X (S c))) :
    ∃ m, ∀ x, m ≤ φ x := by
  refine ⟨2 * φ (X halfOnly) - φ 0, fun x => ?_⟩
  obtain ⟨n, hn'⟩ := exists_nat_ge (x / X (point (1 / 2) 1 0))
  have h1 : (n : ℝ) * X (point (1 / 2) 1 0) ≤ x := by
    rwa [div_le_iff_of_neg hn] at hn'
  have h2 := hX.scale_ge hφ h (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)
    (pow_le_one₀ (by norm_num) (by norm_num))
  rw [hX.loss_pow (by norm_num) (by norm_num) n] at h2
  exact h2.trans (hφ.monotone h1)

/-- **To fail with the chance 1/2 costs at least what the choice between two doors is worth**,
compared with one door of the same total volume.

* `hX`: `GoalFree.ProspectShared X`
* `X`: the metric (implicit), with `hX`: the four shared axioms

The result is the inequality. -/
theorem ProspectShared.half_loss (hX : ProspectShared X) :
    X (point (1 / 2) 1 0) ≤ X (point 1 2 0) - X twoDoors := by
  have g0 : ∀ _ : Bool, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
  have g1 : ∑ _b : Bool, (1 / 2 : ℝ) = 1 := by rw [Fintype.sum_bool]; norm_num
  have o2 : (point 1 2 0).Ok := ok_point one_pos le_rfl two_pos le_rfl
  have hL := Prospect.ok_lot g0 g1 fun _ : Bool => o2
  have hT := ok_twoDoors.thin (p := 1 / 2) (by norm_num) (by norm_num)
  have e1 := hX.thin_eq ok_twoDoors (p := 1 / 2) (by norm_num) (by norm_num)
  have e2 : X (Prospect.lot (fun _ : Bool => 1 / 2) fun _ => point 1 2 0) = X (point 1 2 0) := by
    obtain ⟨φ, hφ, h⟩ := hX.seenLot
    refine hφ.injective ?_
    rw [h Bool _ _ g0 g1 fun _ => o2, Fintype.sum_bool]
    ring
  have le : X (twoDoors.thin (1 / 2)) ≤
      X (Prospect.lot (fun _ : Bool => 1 / 2) fun _ => point 1 2 0) := by
    refine hX.le_of_equiv hT hL
      ⟨Sum.elim (fun _ => ⟨true, ()⟩) fun _ => ⟨false, ()⟩,
        fun z => cond z.1 (Sum.inl ()) (Sum.inr ()), by rintro (_ | _) <;> rfl,
        by rintro ⟨_ | _, _⟩ <;> rfl⟩ ?_ fun a => ⟨fun _ => (), fun y t => ?_⟩
    · rintro (_ | _) <;> exact by
        change (1 / 2 : ℝ) * 2 = 1
        norm_num
    · rcases a with a | a <;> rcases y with y | y
      · exact le_rfl
      · change (ENNReal.ofReal (1 / 2) • (0 : Measure ℝ)) (Iic t) ≤ _
        simp
      · change (ENNReal.ofReal (1 / 2) • (0 : Measure ℝ)) (Iic t) ≤ _
        simp
      · exact le_rfl
  rw [e1, e2] at le
  linarith

/-! ### No mean in bits -/

/-- **No metric averages bits after a seen lot, once plans may fail**: not if it meets the four
shared axioms and the choice between two doors is worth more than one door of the same total
volume.

* `hX`: `GoalFree.ProspectShared X`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `hd`: the choice between two doors is worth something

The result is the negation of the axiom. -/
theorem ProspectShared.not_bits (hX : ProspectShared X) (hd : X (point 1 2 0) < X twoDoors) :
    ¬ Prospect.AxiomSeenLotBits X := fun hb => by
  have hn : X (point (1 / 2) 1 0) < 0 := hX.half_loss.trans_lt (sub_neg.2 hd)
  obtain ⟨m, hm⟩ := hX.scale_bounded hn (φ := id) strictMono_id hb
  have := hm (m - 1)
  simp only [id] at this
  linarith

/-- **No metric on prospects meets the five axioms of the regularised version of Klyubin's
empowerment**: those that hold on situations exactly for `regKlyubin ζ r` with `ζ ≥ 1` and
`r ≥ 0` (`regAxioms_iff`).

* `hX`: `GoalFree.ProspectShared X`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `hb`: the mean in bits after a seen lot
* `ho`: over a choice the numbers of options add up

The result is a contradiction. -/
theorem not_regProspect (hX : ProspectShared X) (hb : Prospect.AxiomSeenLotBits X)
    (ho : Prospect.AxiomOptionsAdd X) : False := by
  have hR : RegAxioms fun S => X S.toProspect := by
    refine ⟨hX.fixed.unsteered, hX.fixed.morePlans, hX.fixed.oneAfterOther, ?_, ?_⟩
    · intro C _ γ S h0 h1 hS
      change X (GoalFree.lot γ S).toProspect = _
      rw [toProspect_lot fun c => (h0 c).le]
      exact hb C γ _ h0 h1 fun c => (hS c).toProspect
    · intro S T hS hT
      change (2 : ℝ) ^ X (S.choice T).toProspect = _
      rw [toProspect_choice]
      exact ho _ _ hS.toProspect hT.toProspect
  obtain ⟨ζ, r, hζ, _, h⟩ := (regAxioms_iff _).1 hR
  have o1 := ok_point one_pos le_rfl one_pos (le_refl (0 : ℝ))
  have e2 : X (point 1 2 0) = -(ζ - 1) := by
    have e := h _ (ok_sure two_pos le_rfl)
    rw [regKlyubin_sure, Real.logb_self_eq_one one_lt_two, mul_one, mul_zero, sub_zero] at e
    exact e
  have e1 : X twoDoors = 1 := by
    have e := ho _ _ o1 o1
    rw [hX.point_one, Real.rpow_zero, one_add_one_eq_two] at e
    exact (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective
      (e.trans (Real.rpow_one 2).symm)
  exact hX.not_bits (by rw [e1, e2]; linarith) hb

/-! ### The order of the mean is positive -/

/-- a positive multiple of a metric meets the shared axioms, too.

* `hX`, `hc`: `GoalFree.ProspectShared X`; `0 < c`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `c`: the factor (implicit), with `hc`: `0 < c`

The result is the list of the four axioms for the multiple. -/
theorem ProspectShared.smul (hX : ProspectShared X) {c : ℝ} (hc : 0 < c) :
    ProspectShared fun S => c * X S := by
  refine ⟨fun S Ω _ κ hS hκ hz => ?_, fun Ω _ v A B _ _ P Q hP hQ h => ?_, fun S T hS hT => ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (hX.unsteered S Ω κ hS hκ hz) hc.le
  · exact mul_le_mul_of_nonneg_left (hX.morePlans Ω v A B P Q hP hQ h) hc.le
  · simp only [hX.oneAfterOther S T hS hT, mul_add]
  · obtain ⟨φ, hφ, h⟩ := hX.seenLot
    refine ⟨fun x => φ (c⁻¹ * x), fun x y hxy =>
      hφ (mul_lt_mul_of_pos_left hxy (inv_pos.2 hc)), fun C _ γ S h0 h1 hS => ?_⟩
    simp only [inv_mul_cancel_left₀ hc.ne']
    exact h C γ S h0 h1 hS

/-- **The values of the metric on prospects**; sums of values are values.

* `hX`: `GoalFree.ProspectShared X`
* `X`: the metric (implicit), with `hX`: the four shared axioms

The result is the set of the values, with addition. -/
def ProspectShared.values (hX : ProspectShared X) : AddSubsemigroup ℝ where
  carrier := {x | ∃ S : Prospect, S.Ok ∧ X S = x}
  add_mem' := by
    rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    exact ⟨S.andThen T, hS.andThen hT, hX.oneAfterOther S T hS hT⟩

/-- **On prospects the scale of a seen lot is linear or exponential** (`seenLot_form` for
prospects).

* `hX`, `hb`: `GoalFree.ProspectShared X`; `∃ S, S.Ok ∧ X S = 1`
* `X`: the metric (implicit), with `hX`: the four shared axioms, `hb`: it has the value 1

The result: the mean in bits, or that of an order `l ≠ 0`. -/
theorem ProspectShared.lot_form (hX : ProspectShared X) (hb : ∃ S : Prospect, S.Ok ∧ X S = 1) :
    Prospect.AxiomSeenLotBits X ∨ ∃ l : ℝ, l ≠ 0 ∧ Prospect.AxiomSeenLotMean l X := by
  obtain ⟨φ, hφ, H⟩ := hX.seenLot
  have hD : 0 < φ 1 - φ 0 := sub_pos.2 (hφ zero_lt_one)
  set ψ : ℝ → ℝ := fun x => (φ x - φ 0) / (φ 1 - φ 0) with hψ
  have Hψ : ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Prospect), (∀ c, 0 < γ c) →
      ∑ c, γ c = 1 → (∀ c, (S c).Ok) → ψ (X (Prospect.lot γ S)) = ∑ c, γ c * ψ (X (S c)) := by
    intro C _ γ S h0 h1 hS
    simp only [hψ]
    rw [H C γ S h0 h1 hS, eq_comm]
    simp only [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, h1, one_mul]
  have data : ScaleData hX.values ψ := by
    refine ⟨⟨_, ok_point one_pos le_rfl one_pos le_rfl, hX.point_one⟩, hb, fun x y hxy => ?_,
      by simp [hψ], div_self hD.ne', ?_⟩
    · exact div_lt_div_of_pos_right (sub_lt_sub_right (hφ hxy) _) hD
    · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ c c0 c1
      have g0 : ∀ b : Bool, 0 < cond b c (1 - c) := by
        rintro (_ | _)
        exacts [sub_pos.2 c1, c0]
      have g1 : ∑ b : Bool, cond b c (1 - c) = 1 := by
        rw [Fintype.sum_bool]
        change c + (1 - c) = 1
        ring
      have gS : ∀ b : Bool, (cond b S T).Ok := by
        rintro (_ | _)
        exacts [hT, hS]
      refine ⟨_, ⟨_, Prospect.ok_lot g0 g1 gS, rfl⟩, ?_⟩
      rintro _ ⟨K, hK, rfl⟩
      rw [← hX.lot_andThen g0 g1 gS hK, Hψ _ _ _ g0 g1 fun b => (gS b).andThen hK,
        Fintype.sum_bool]
      change c * ψ (X (S.andThen K)) + (1 - c) * ψ (X (T.andThen K)) = _
      rw [hX.oneAfterOther S K hS hK, hX.oneAfterOther T K hT hK]
  rcases data.linear_or_exp with h | ⟨l, a, l0, a0, h⟩
  · left
    intro C _ γ S h0 h1 hS
    have := Hψ C γ S h0 h1 hS
    rw [h _ ⟨_, Prospect.ok_lot h0 h1 hS, rfl⟩] at this
    rw [this]
    exact Finset.sum_congr rfl fun c _ => by rw [h _ ⟨_, hS c, rfl⟩]
  · right
    refine ⟨l, l0, fun C _ γ S h0 h1 hS => ?_⟩
    have e := congrArg (a * ·) (Hψ C γ S h0 h1 hS)
    simp only [Finset.mul_sum] at e
    rw [h _ ⟨_, Prospect.ok_lot h0 h1 hS, rfl⟩] at e
    have e2 : ∑ c, a * (γ c * ψ (X (S c))) = ∑ c, γ c * 2 ^ (l * X (S c)) - 1 := by
      rw [← h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := h _ ⟨_, hS c, rfl⟩
      calc a * (γ c * ψ (X (S c))) = γ c * (a * ψ (X (S c))) := by ring
        _ = _ := by rw [this]; ring
    linarith

/-- **Once plans may fail, the mean after a seen lot has a positive order**: for a metric that meets
the four shared axioms, and for which the choice between two doors is worth more than one door of
the same total volume, there is `β > 0` such that after each seen lot `2^(β X)` is the mean of its
values.

* `hX`: `GoalFree.ProspectShared X`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `hd`: the choice between two doors is worth something

The result is the existence of the order. -/
theorem ProspectShared.mean_order (hX : ProspectShared X) (hd : X (point 1 2 0) < X twoDoors) :
    ∃ β, 0 < β ∧ Prospect.AxiomSeenLotMean β X := by
  set a := X twoDoors - X (point 1 2 0) with ha'
  have ha : 0 < a := sub_pos.2 hd
  have hi : 0 < a⁻¹ := inv_pos.2 ha
  have hY := hX.smul hi
  have oh : (point 1 (1 / 2) 0).Ok := ok_point one_pos le_rfl (by norm_num) le_rfl
  have half : X (point 1 2 0) + X (point 1 (1 / 2) 0) = 0 := by
    have e := GoalFree.sure_andThen hX.fixed two_pos (by norm_num : (0 : ℝ) < 1 / 2) (le_refl 0)
      (le_refl 0)
    simp only [toProspect_sure, add_zero] at e
    rw [← e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, hX.point_one]
  have hb : ∃ S : Prospect, S.Ok ∧ a⁻¹ * X S = 1 := by
    refine ⟨twoDoors.andThen (point 1 (1 / 2) 0), ok_twoDoors.andThen oh, ?_⟩
    rw [hX.oneAfterOther _ _ ok_twoDoors oh,
      show X twoDoors + X (point 1 (1 / 2) 0) = a by linarith, inv_mul_cancel₀ ha.ne']
  rcases hY.lot_form hb with h | ⟨l, l0, h⟩
  · exact absurd h (hY.not_bits (mul_lt_mul_of_pos_left hd hi))
  · have hl : 0 < l := by
      by_contra hl
      have lneg : l < 0 := lt_of_le_of_ne (not_lt.1 hl) l0
      have hn : a⁻¹ * X (point (1 / 2) 1 0) < 0 :=
        mul_neg_of_pos_of_neg hi (hX.half_loss.trans_lt (sub_neg.2 hd))
      obtain ⟨m, hm⟩ := hY.scale_bounded hn (φ := fun x => -(2 : ℝ) ^ (l * x))
        (fun x y hxy => neg_lt_neg (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
          (mul_lt_mul_of_neg_left hxy lneg)))
        fun C _ γ S h0 h1 hS => by
          rw [h C γ S h0 h1 hS, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun c _ => (mul_neg _ _).symm
      have h1 := hm (Real.logb 2 (|m| + 1) / l)
      have h2 : (0 : ℝ) < |m| + 1 := by positivity
      simp only [mul_div_cancel₀ _ l0] at h1
      rw [Real.rpow_logb two_pos (by norm_num) h2] at h1
      have h3 := neg_abs_le m
      linarith
    refine ⟨l * a⁻¹, mul_pos hl hi, fun C _ γ S h0 h1 hS => ?_⟩
    simpa only [mul_assoc] using h C γ S h0 h1 hS

end GoalFree

end SafeAgents
