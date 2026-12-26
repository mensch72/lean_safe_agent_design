import SafeAgents.GoalFree.Unique

/-!
# Average times when outcomes blur: the axioms and the main step

If chance turns the outcomes of a situation into others, each new outcome needs a volume and a time.
The present list of axioms lets it have any time that is not earlier than those of the outcomes from
which it comes. Here it gets the average of their times, weighted by the volumes that they bring
(`Situation.meanDelay`); the list `MeanTimeAxioms` has this change only.

* `MeanTimeAxioms.goalFree_now`: If nothing takes time, the axioms are the present ones.
* `MeanTimeAxioms.merge_le`: A likely case and a rare one are merged, outcome by outcome. If the
  rare one has great volumes, it moves the average times as far as one likes.
* `MeanTimeAxioms.between_le`: So other times change power at most by a number that depends only on
  how far one goes from the old times to the new ones.

What follows from this, that time does not count at all, is in
`Trial/GoalFree/VersionsMeanTime.lean`.
-/

namespace SafeAgents.GoalFree

open Pool

/-! ### The axiom with average times -/

/-- **the average delay of a new outcome**: the mean of the delays of the outcomes from which it
comes, weighted by the volumes that they bring.

* `S`: the situation
* `Ω`: the new outcomes (implicit)
* `κ`: the chance with which each outcome turns into each new one
* `z`: a new outcome

The result is a real. -/
noncomputable def Situation.meanDelay (S : Situation) {Ω : Type} (κ : S.Out → Ω → ℝ) (z : Ω) : ℝ :=
  (∑ y, S.vol y * κ y z * S.delay y) / ∑ y, S.vol y * κ y z

/-- **a change of the outcome that nobody steers does not raise power, if the new outcomes get the
average of the delays.**

* `X`: the metric

The result is a proposition. -/
def AxiomUnsteeredMean (X : Situation → ℝ) : Prop := ∀ (S : Situation) (Ω : Type) [Fintype Ω]
  (κ : S.Out → Ω → ℝ), S.Ok → IsChannel κ → (∀ z, ∃ y, κ y z ≠ 0) →
    X (S.noise κ (S.meanDelay κ)) ≤ X S

/-- **the list of axioms with average delays**: that of `GoalFreeAxioms`, with this change only.

* `X`: the metric

The result is a proposition, the conjunction of the fields. -/
structure MeanTimeAxioms (X : Situation → ℝ) : Prop where
  /-- a change of the outcome that nobody steers does not raise power; delays are averaged -/
  unsteered : AxiomUnsteeredMean X
  /-- a further plan does not lower power, and mixtures add nothing -/
  morePlans : AxiomMorePlans X
  /-- of two unrelated situations, one after the other, the powers add up -/
  oneAfterOther : AxiomOneAfterOther X
  /-- after a lot that is seen, power is the mean of the powers on one scale -/
  seenLot : AxiomSeenLot X
  /-- a fair lot in the place of a choice between two situations costs exactly one bit -/
  lotForChoice : AxiomLotForChoice X

/-- the situation with other delays.

* `S`: the situation
* `d`: the new delay of each outcome

The result is a situation. -/
def Situation.retime (S : Situation) (d : S.Out → ℝ) : Situation where
  Out := S.Out
  menu := S.menu
  vol := S.vol
  delay := d

/-- with other delays that are not negative, a situation keeps its laws.

* `S`: the situation (implicit)
* `hS`: its laws hold
* `d`: the new delays (implicit)
* `hd`: it is not negative

The result is `Situation.Ok`. -/
theorem Situation.Ok.retime {S : Situation} (hS : S.Ok) {d : S.Out → ℝ} (hd : ∀ y, 0 ≤ d y) :
    (S.retime d).Ok := ⟨hS.menu, hS.vol, hd⟩

/-- the situation with all volumes multiplied by a number, and with other delays.

* `S`: the situation
* `w`: the factor of the volumes
* `d`: the new delay of each outcome

The result is a situation. -/
def Situation.rescale (S : Situation) (w : ℝ) (d : S.Out → ℝ) :
    Situation where
  Out := S.Out
  menu := S.menu
  vol := fun y => w * S.vol y
  delay := d

/-- its laws hold.

* `S`: the situation (implicit)
* `hS`: its laws hold
* `w`: the factor (implicit)
* `hw`: it is positive
* `d`: the new delays (implicit)
* `hd`: it is not negative

The result is `Situation.Ok`. -/
theorem Situation.Ok.rescale {S : Situation} (hS : S.Ok) {w : ℝ}
    (hw : 0 < w) {d : S.Out → ℝ} (hd : ∀ y, 0 ≤ d y) : (S.rescale w d).Ok :=
  ⟨hS.menu, fun y => mul_pos hw (hS.vol y), hd⟩

variable {X : Situation → ℝ}

/-- **what can be imitated is worth no less**: `T` is a merger of the outcomes of `S`, each with the
average delay, and every plan of `T` is one of `S` seen through the merger.

* `X`: the metric (implicit)
* `h1`, `h2`: the axioms on unsteered changes, with average delays, and on more plans
* `S`, `T`: the situations (implicit)
* `hS`, `hT`: their laws hold
* `κ`: the merger
* `hκ`: it is a channel
* `hv`: the volumes of `T` are those that come together
* `hd`: the delays of `T` are the averages, written without a division
* `hl`: each law of `T` is a law of `S` seen through the merger

The result is the inequality. -/
theorem le_of_simulated_mean (h1 : AxiomUnsteeredMean X) (h2 : AxiomMorePlans X) {S T : Situation}
    (hS : S.Ok) (hT : T.Ok) (κ : S.Out → T.Out → ℝ) (hκ : IsChannel κ)
    (hv : ∀ z, T.vol z = ∑ y, S.vol y * κ y z)
    (hd : ∀ z, T.delay z * T.vol z = ∑ y, S.vol y * κ y z * S.delay y)
    (hl : ∀ i, ∃ j, ∀ z, T.menu.law i z = ∑ y, S.menu.law j y * κ y z) : X T ≤ X S := by
  have hr : ∀ z, ∃ y, κ y z ≠ 0 := fun z => by
    by_contra h
    push Not at h
    have := hT.vol z
    rw [hv, Finset.sum_eq_zero fun y _ => by rw [h y, mul_zero]] at this
    exact lt_irrefl _ this
  have h3 := h1 S T.Out κ hS hκ hr
  have e : S.noise κ (S.meanDelay κ) = ⟨T.Out, S.menu.garble κ, T.vol, T.delay⟩ := by
    unfold Situation.noise
    congr 1
    · funext z
      exact (hv z).symm
    · funext z
      rw [Situation.meanDelay, ← hd z, ← hv z]
      exact mul_div_cancel_right₀ _ (hT.vol z).ne'
  rw [e] at h3
  refine (h2 T.Out T.vol T.delay T.menu (S.menu.garble κ) hT.vol hT.delay hT.menu
    (hS.menu.garble hκ.1 hκ.2) (Menu.Sub.within fun i => ?_)).trans h3
  obtain ⟨j, hj⟩ := hl i
  exact ⟨j, funext fun z => (hj z).symm⟩

/-- **names of outcomes do not matter.**

* `X`: the metric (implicit)
* `h1`, `h2`: the axioms on unsteered changes, with average delays, and on more plans
* `S`, `T`: the situations (implicit)
* `hS`, `hT`: their laws hold
* `e`: the new names of the outcomes
* `hv`, `hd`: volumes and delays are the same
* `hl`, `hl'`: the two have the same laws

The result is the equation. -/
theorem eq_of_relabel_mean (h1 : AxiomUnsteeredMean X) (h2 : AxiomMorePlans X) {S T : Situation}
    (hS : S.Ok) (hT : T.Ok) (e : S.Out ≃ T.Out) (hv : ∀ y, T.vol (e y) = S.vol y)
    (hd : ∀ y, T.delay (e y) = S.delay y)
    (hl : ∀ i, ∃ j, ∀ y, T.menu.law i (e y) = S.menu.law j y)
    (hl' : ∀ j, ∃ i, ∀ y, S.menu.law j y = T.menu.law i (e y)) : X T = X S := by
  refine le_antisymm ?_ ?_
  · refine le_of_simulated_mean h1 h2 hS hT (mergeBy e) (mergeBy_channel e) (fun z => ?_)
      (fun z => ?_) fun i => ?_
    · rw [sum_mergeBy, ← hv, e.apply_symm_apply]
    · simp only [mul_right_comm _ (mergeBy _ _ _)]
      rw [sum_mergeBy e (fun y => S.vol y * S.delay y), ← hv, ← hd, e.apply_symm_apply, mul_comm]
    · obtain ⟨j, hj⟩ := hl i
      exact ⟨j, fun z => by rw [sum_mergeBy, ← hj, e.apply_symm_apply]⟩
  · refine le_of_simulated_mean h1 h2 hT hS (mergeBy e.symm) (mergeBy_channel e.symm) (fun z => ?_)
      (fun z => ?_) fun j => ?_
    · rw [sum_mergeBy, Equiv.symm_symm, hv]
    · simp only [mul_right_comm _ (mergeBy _ _ _)]
      rw [sum_mergeBy e.symm (fun y => T.vol y * T.delay y), Equiv.symm_symm, hv, hd, mul_comm]
    · obtain ⟨i, hi⟩ := hl' j
      exact ⟨i, fun z => by rw [sum_mergeBy, Equiv.symm_symm, hi]⟩

namespace MeanTimeAxioms

variable (hX : MeanTimeAxioms X)

include hX

/-- **if nothing takes time the axioms are the present ones.**

* `X`: the metric (implicit)
* `hX`: it meets the axioms with average delays

The result is that `X`, read on situations in which all delays are set to 0, meets the present
list. -/
theorem goalFree_now : GoalFreeAxioms fun S => X (S.retime fun _ => 0) where
  unsteered S Ω _ κ d hS hκ hr hd := by
    refine le_of_simulated_mean hX.unsteered hX.morePlans (hS.retime fun _ => le_rfl)
      ((hS.noise hκ hr hd).retime fun _ => le_rfl) κ hκ (fun _ => rfl) (fun z => ?_)
      fun i => ⟨i, fun _ => rfl⟩
    show 0 * _ = ∑ y, S.vol y * κ y z * 0
    simp only [mul_zero, zero_mul, Finset.sum_const_zero]
  morePlans Ω _ v _ M L hv _ hM hL hML := hX.morePlans Ω v (fun _ => 0) M L hv (fun _ => le_rfl)
    hM hL hML
  oneAfterOther S T hS hT := by
    have e : (S.andThen T).retime (fun _ => 0)
        = (S.retime fun _ => 0).andThen (T.retime fun _ => 0) := by
      unfold Situation.retime Situation.andThen
      congr 1
      exact funext fun _ => (add_zero (0 : ℝ)).symm
    show X ((S.andThen T).retime fun _ => 0) = _
    rw [e]
    exact hX.oneAfterOther _ _ (hS.retime fun _ => le_rfl) (hT.retime fun _ => le_rfl)
  seenLot := by
    obtain ⟨φ, hφ, H⟩ := hX.seenLot
    exact ⟨φ, hφ, fun C _ γ S h0 h1 hS =>
      H C γ (fun c => (S c).retime fun _ => 0) h0 h1 fun c => (hS c).retime fun _ => le_rfl⟩
  lotForChoice S T hS hT := by
    have h0 : (Sum.elim (fun _ : S.Out => (0 : ℝ)) fun _ : T.Out => 0) = fun _ => 0 :=
      funext fun z => by cases z <;> rfl
    have h := hX.lotForChoice (S.retime fun _ => 0) (T.retime fun _ => 0)
      (hS.retime fun _ => le_rfl) (hT.retime fun _ => le_rfl)
    unfold Situation.retime Situation.coin Situation.choice at h ⊢
    rw [h0] at h
    exact h

/-- **a factor on all volumes and a delay of everything** change power by what one sure outcome of
this volume and delay is worth.

* `X`: the metric (implicit)
* `hX`: it meets the axioms with average delays
* `S`: the situation (implicit)
* `hS`: its laws hold
* `w`, `δ`: the factor and the delay (implicit)
* `hw`, `hδ`: the first is positive, the second is not negative
* `d`: the delays before (implicit)
* `hd`: it is not negative

The result is the equation. -/
theorem rescale_eq {S : Situation} (hS : S.Ok) {w δ : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ)
    {d : S.Out → ℝ} (hd : ∀ y, 0 ≤ d y) :
    X (S.rescale w fun y => d y + δ) = X (S.retime d) + X (sure w δ) := by
  have h1 := hS.retime hd
  have h2 := ok_sure hw hδ
  rw [← hX.oneAfterOther _ _ h1 h2]
  exact eq_of_relabel_mean hX.unsteered hX.morePlans (h1.andThen h2)
    (hS.rescale hw fun y => add_nonneg (hd y) hδ) (Equiv.prodPUnit S.Out)
    (fun y => mul_comm _ _) (fun _ => rfl)
    (fun i => ⟨(i, fun _ => ()), fun _ => (mul_one _).symm⟩) fun j => ⟨j.1, fun _ => mul_one _⟩

/-- the same without a delay.

* `X`: the metric (implicit)
* `hX`: it meets the axioms with average delays
* `S`: the situation (implicit)
* `hS`: its laws hold
* `w`: the factor (implicit)
* `hw`: it is positive
* `d`: the delays (implicit)
* `hd`: it is not negative

The result is the equation. -/
theorem rescale_now {S : Situation} (hS : S.Ok) {w : ℝ} (hw : 0 < w) {d : S.Out → ℝ}
    (hd : ∀ y, 0 ≤ d y) : X (S.rescale w d) = X (S.retime d) + X (sure w 0) := by
  have h := hX.rescale_eq hS hw le_rfl hd
  simpa only [add_zero] using h

/-- **a likely case is merged with a rare one**, outcome by outcome.

* `X`: the metric (implicit)
* `hX`: it meets the axioms with average delays
* `S`: the situation (implicit)
* `hS`: its laws hold
* `d`, `t`: the delays in the likely and in the rare case (implicit)
* `hd`, `ht`: they are not negative
* `ε`: the chance of the rare case (implicit)
* `h0`, `h1`: it lies strictly between 0 and 1
* `w`: the factor of the volumes in the rare case (implicit)
* `hw`: it is positive

The result says that the merged situation has at most the power of the seen lot between the two. -/
theorem merge_le {S : Situation} (hS : S.Ok) {d t : S.Out → ℝ} (hd : ∀ y, 0 ≤ d y)
    (ht : ∀ y, 0 ≤ t y) {ε w : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hw : 0 < w) :
    X (S.rescale (1 - ε + ε * w) fun y =>
        ((1 - ε) * d y + ε * w * t y) / (1 - ε + ε * w)) ≤
      X (lot (fun b : Bool => cond b (1 - ε) ε) fun b =>
        S.rescale (cond b 1 w) fun y => cond b (d y) (t y)) := by
  have e0 : 0 < 1 - ε := sub_pos.2 h1
  have q0 : 0 < 1 - ε + ε * w := add_pos e0 (mul_pos h0 hw)
  have hL : (lot (fun b : Bool => cond b (1 - ε) ε) fun b =>
      S.rescale (cond b 1 w) fun y => cond b (d y) (t y)).Ok := by
    refine ok_lot (fun b => ?_) (by simp) fun b => ?_
    · cases b
      exacts [h0, e0]
    · cases b
      exacts [hS.rescale hw ht, hS.rescale one_pos hd]
  have key : ∀ (g : Bool → S.Out → ℝ) (z : S.Out),
      ∑ x : (Σ _ : Bool, S.Out), g x.1 x.2 * mergeBy (fun x : (Σ _ : Bool, S.Out) => x.2) x z
        = g true z + g false z := fun g z => by
    rw [Fintype.sum_sigma, Fintype.sum_bool]
    exact congrArg₂ (· + ·) (sum_mergeBy (Equiv.refl S.Out) (g true) z)
      (sum_mergeBy (Equiv.refl S.Out) (g false) z)
  refine le_of_simulated_mean hX.unsteered hX.morePlans hL
    (hS.rescale q0 fun y => div_nonneg (add_nonneg (mul_nonneg e0.le (hd y))
      (mul_nonneg (mul_pos h0 hw).le (ht y))) q0.le)
    (mergeBy fun x : (Σ _ : Bool, S.Out) => x.2) (mergeBy_channel _) (fun z => ?_) (fun z => ?_)
    fun i => ⟨fun _ => i, fun z => ?_⟩
  · refine Eq.trans ?_ (key (fun b y => cond b (1 - ε) ε * (cond b 1 w * S.vol y)) z).symm
    show (1 - ε + ε * w) * S.vol z = (1 - ε) * (1 * S.vol z) + ε * (w * S.vol z)
    ring
  · have h2 := key (fun b y => cond b (1 - ε) ε * (cond b 1 w * S.vol y) * cond b (d y) (t y)) z
    refine Eq.trans ?_ (h2.symm.trans (Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _))
    show ((1 - ε) * d z + ε * w * t z) / (1 - ε + ε * w) * ((1 - ε + ε * w) * S.vol z)
      = (1 - ε) * (1 * S.vol z) * d z + ε * (w * S.vol z) * t z
    rw [← mul_assoc, div_mul_cancel₀ _ q0.ne']
    ring
  · refine Eq.trans ?_ (key (fun b y => cond b (1 - ε) ε * S.menu.law i y) z).symm
    show S.menu.law i z = (1 - ε) * S.menu.law i z + ε * S.menu.law i z
    ring

/-- **delays that lie on the way from `d` to `t`** give at most the power that `d` gives, up to a
number that depends only on the share of the way.

* `X`: the metric (implicit)
* `hX`: it meets the axioms with average delays
* `ζ`: the exponent (implicit)
* `hζ`: it is at least 1
* `hs`: one sure outcome that takes no time is worth what the metric with exponent `ζ` says
* `S`: the situation (implicit)
* `hS`: its laws hold
* `d`, `t`: two lists of delays (implicit)
* `hd`, `ht`: they are not negative
* `θ`: the share of the way (implicit)
* `h0`, `h1`: it lies strictly between 0 and 1

The result is the inequality. -/
theorem between_le {ζ : ℝ} (hζ : 1 ≤ ζ)
    (hs : ∀ w : ℝ, 0 < w → X (sure w 0) = (1 - ζ) / ζ * Real.logb 2 w) {S : Situation}
    (hS : S.Ok) {d t : S.Out → ℝ} (hd : ∀ y, 0 ≤ d y) (ht : ∀ y, 0 ≤ t y) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) :
    X (S.retime fun y => (1 - θ) * d y + θ * t y) ≤
      X (S.retime d) + (1 - ζ) / ζ * Real.logb 2 (1 - θ) := by
  obtain ⟨φ, hφ, H⟩ := hX.seenLot
  have t0 : 0 < 1 - θ := sub_pos.2 h1
  have hc : (1 - ζ) / ζ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hζ) (zero_le_one.trans hζ)
  have hp : ∀ y, 0 ≤ (1 - θ) * d y + θ * t y := fun y =>
    add_nonneg (mul_nonneg t0.le (hd y)) (mul_nonneg h0.le (ht y))
  have step : ∀ ε : ℝ, 0 < ε → ε ≤ θ →
      φ (X (S.retime fun y => (1 - θ) * d y + θ * t y) - (1 - ζ) / ζ * Real.logb 2 (1 - θ)) ≤
        (1 - ε) * φ (X (S.retime d)) + ε * φ (X (S.retime t)) := fun ε e0 e1 => by
    have e2 : 0 < 1 - ε := sub_pos.2 (e1.trans_lt h1)
    have hw : 0 < (1 - ε) * θ / (ε * (1 - θ)) := div_pos (mul_pos e2 h0) (mul_pos e0 t0)
    have hw1 : 1 ≤ (1 - ε) * θ / (ε * (1 - θ)) :=
      (one_le_div (mul_pos e0 t0)).2 (by nlinarith)
    have hq : 1 - ε + ε * ((1 - ε) * θ / (ε * (1 - θ))) = (1 - ε) / (1 - θ) := by
      field_simp
      ring
    have q0 : 0 < (1 - ε) / (1 - θ) := div_pos e2 t0
    have h2 := hX.merge_le hS hd ht e0 (e1.trans_lt h1) hw
    have h3 : ∀ y, ((1 - ε) * d y + ε * ((1 - ε) * θ / (ε * (1 - θ))) * t y) /
        (1 - ε + ε * ((1 - ε) * θ / (ε * (1 - θ)))) = (1 - θ) * d y + θ * t y + 0 := fun y => by
      rw [hq]
      field_simp
      ring
    simp only [h3] at h2
    rw [hq, hX.rescale_eq hS q0 le_rfl hp, hs _ q0, Real.logb_div e2.ne' t0.ne'] at h2
    have h4 := H Bool (fun b => cond b (1 - ε) ε)
      (fun b => S.rescale (cond b 1 ((1 - ε) * θ / (ε * (1 - θ)))) fun y => cond b (d y) (t y))
      (fun b => by cases b; exacts [e0, e2]) (by simp)
      (fun b => by cases b; exacts [hS.rescale hw ht, hS.rescale one_pos hd])
    rw [Fintype.sum_bool] at h4
    have h5 : X (S.rescale 1 d) = X (S.retime d) := by
      rw [hX.rescale_now hS one_pos hd, hs 1 one_pos, Real.logb_one, mul_zero, add_zero]
    have h6 : X (S.rescale ((1 - ε) * θ / (ε * (1 - θ))) t) ≤ X (S.retime t) := by
      rw [hX.rescale_now hS hw ht, hs _ hw]
      linarith [mul_nonpos_of_nonpos_of_nonneg hc (Real.logb_nonneg one_lt_two hw1)]
    have h7 : 0 ≤ (1 - ζ) / ζ * Real.logb 2 (1 - ε) :=
      mul_nonneg_of_nonpos_of_nonpos hc (Real.logb_nonpos one_lt_two e2.le (by linarith))
    refine (hφ.monotone (le_trans ?_ h2)).trans (h4.le.trans ?_)
    · linarith
    · show (1 - ε) * φ (X (S.rescale 1 d)) +
        ε * φ (X (S.rescale ((1 - ε) * θ / (ε * (1 - θ))) t)) ≤ _
      rw [h5]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hφ.monotone h6) e0.le) _
  have lim : Filter.Tendsto (fun ε : ℝ => (1 - ε) * φ (X (S.retime d)) + ε * φ (X (S.retime t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ (X (S.retime d)))) := by
    have h : Continuous fun ε : ℝ => (1 - ε) * φ (X (S.retime d)) + ε * φ (X (S.retime t)) := by
      fun_prop
    have h' := h.tendsto 0
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have h := hφ.le_iff_le.1 (ge_of_tendsto lim (Filter.eventually_of_mem
    (Ioc_mem_nhdsGT h0) fun ε h => step ε h.1 h.2))
  linarith

end MeanTimeAxioms

end SafeAgents.GoalFree
