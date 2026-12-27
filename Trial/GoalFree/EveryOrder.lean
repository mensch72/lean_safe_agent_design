import Trial.GoalFree.LowPowerUnique

/-!
# Metrics for which only what is possible counts

For a metric that meets the axioms on options and takes the mean of the order `β < 0` after a seen
lot, the exponent `b` of the volumes is at most `−1/β` (`SureForm.mul_order_le_one`). This file
treats the boundary `b = −1/β`. There the chances of the outcomes do not matter, as long as the same
outcomes are possible under each plan (`AxiomOnlyPossible`, `SureForm.onlyPossible`). In all other
cases, that is below the boundary, for positive orders, and for the plain mean in bits, the chances
do matter (`SureForm.order_of_onlyPossible`, `SureForm.not_onlyPossible_of_bits`).

**Why they do not matter at the boundary** (`SureForm.le_of_possible`). Let the laws `L_i` make
nothing possible that the plans `W_i` do not. Then `L_i` with some chance `c > 0` is a part of
`W_i`. A seen lot decides between this part and the rest, and nearly all of the volumes go to the
part. The situation can be made from this one, so it has at least the loss of this one. In the loss
of the part the chance `c` and the volumes, which are larger by the factor `1/c`, cancel at the
boundary.

Definitions: `AxiomOnlyPossible`, `twoCases`.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {X : Situation → ℝ} {b s ρ β ζ r : ℝ}

/-- **Only what is possible counts**: power does not change when the chances of the outcomes change,
as long as under each plan the same outcomes have the chance 0.

* `X`: the metric

The axiom quantifies over the situation `S` and over other laws `L` for its plans. The result is a
proposition. -/
def AxiomOnlyPossible (X : Situation → ℝ) : Prop :=
  ∀ (S : Situation) (L : S.menu.Opt → S.Out → ℝ), S.Ok → (∀ i, IsLaw (L i)) →
    (∀ i y, L i y = 0 ↔ S.menu.law i y = 0) → X ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩ = X S

/-- all volumes times one factor.

* `hX`, `hS`, `ha`: `GoalFree.AxiomsShared X`; `S.Ok`; `0 < a`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `S`: the situation (implicit), with `hS`: its laws
* `a`: the factor (implicit), with `ha`: positive

The result is the equation: power changes by the power of one sure outcome with the volume `a`. -/
theorem rescale_vol (hX : AxiomsShared X) {S : Situation} (hS : S.Ok) {a : ℝ} (ha : 0 < a) :
    X ⟨S.Out, S.menu, fun y => a * S.vol y, S.delay⟩ = X S + X (sure a 0) := by
  have ok := ok_sure ha (le_refl 0)
  have e : X ⟨S.Out, S.menu, fun y => a * S.vol y, S.delay⟩ = X (S.andThen (sure a 0)) :=
    eq_of_relabel hX (hS.andThen ok) ⟨hS.menu, fun y => mul_pos ha (hS.vol y), hS.delay⟩
      (Equiv.prodPUnit S.Out) (fun y => mul_comm _ _) (fun _ => (add_zero _).symm)
      (fun i => ⟨(i, fun _ => ()), fun _ => (mul_one _).symm⟩) fun j => ⟨j.1, fun _ => mul_one _⟩
  rw [e, hX.oneAfterOther _ _ hS ok]

/-- **at the boundary fewer possible outcomes under each plan do not lower power**, whatever the
chances are.

* `h`, `h0`, `hr`, `hq`, `hS`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ)
  X`; `b * ρ = 1`; `S.Ok`
* `hL`, `hp`: `∀ (i : S.menu.Opt), SafeAgents.IsLaw (L i)`; `∀ i y, S.menu.law i y = 0 → L i y = 0`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hq`: the
  boundary
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `L`: other laws for the plans (implicit), with `hL`: laws, `hp`: they make nothing possible that
  was not

The result is the inequality. -/
theorem SureForm.le_of_possible (h : SureForm X b s) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    (hq : b * ρ = 1) {S : Situation} (hS : S.Ok) {L : S.menu.Opt → S.Out → ℝ}
    (hL : ∀ i, IsLaw (L i)) (hp : ∀ i y, S.menu.law i y = 0 → L i y = 0) :
    X S ≤ X ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩ := by
  classical
  have ok' : (⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩ : Situation).Ok := ⟨hL, hS.vol, hS.delay⟩
  rw [← loss_le_iff h0]
  obtain ⟨c, ⟨c0, c1⟩, hc⟩ : ∃ c : ℝ, (0 < c ∧ c < 1) ∧ ∀ i y, c * L i y ≤ S.menu.law i y := by
    have ev : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i y, c * L i y ≤ S.menu.law i y := by
      refine eventually_all.2 fun i => eventually_all.2 fun y => ?_
      rcases eq_or_ne (S.menu.law i y) 0 with hz | hz
      · exact Eventually.of_forall fun c => by rw [hz, hp i y hz, mul_zero]
      · have w0 := ((hS.menu i).1 y).lt_of_ne' hz
        have l : Tendsto (fun c : ℝ => c * L i y) (𝓝[>] 0) (𝓝 (0 * L i y)) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
        rw [zero_mul] at l
        filter_upwards [l.eventually_lt_const w0] with c h using h.le
    obtain ⟨c, h1, h2⟩ := (ev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact ⟨c, h2, h1⟩
  have part : ∀ t : ℝ, 0 < t → t < 1 →
      t * (2 : ℝ) ^ (-ρ * X ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩) ≤ 2 ^ (-ρ * X S) :=
    fun t t0 t1 => by
      have c1' : 0 < 1 - c := sub_pos.2 c1
      have t1' : 0 < 1 - t := sub_pos.2 t1
      have okA : (⟨S.Out, ⟨S.menu.Opt, L⟩, fun y => t / c * S.vol y, S.delay⟩ : Situation).Ok :=
        ⟨hL, fun y => mul_pos (div_pos t0 c0) (hS.vol y), hS.delay⟩
      have okB : (⟨S.Out, ⟨S.menu.Opt, fun i y => (S.menu.law i y - c * L i y) / (1 - c)⟩,
          fun y => (1 - t) / (1 - c) * S.vol y, S.delay⟩ : Situation).Ok :=
        ⟨fun i => ⟨fun y => div_nonneg (sub_nonneg.2 (hc i y)) c1'.le, by
          show ∑ y, (S.menu.law i y - c * L i y) / (1 - c) = 1
          rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, (hS.menu i).2, (hL i).2,
            mul_one, div_self c1'.ne']⟩,
          fun y => mul_pos (div_pos t1' c1') (hS.vol y), hS.delay⟩
      have one : ∀ (f : S.Out → ℝ) (y : S.Out), ∑ a, f a * (if a = y then 1 else 0) = f y :=
        fun f y => by simp
      have sums : ∀ (f g : S.Out → ℝ) (y : S.Out), ∑ z : S.Out ⊕ S.Out, Sum.elim f g z
          * (if Sum.elim id id z = y then 1 else 0) = f y + g y := fun f g y => by
        rw [Fintype.sum_sum_type]
        exact congrArg₂ (· + ·) (one f y) (one g y)
      have le := le_of_simulated h.shared (ok_either okA okB c0 c1) hS
        (fun z y => if Sum.elim id id z = y then 1 else 0)
        ⟨fun z y => ite_nonneg zero_le_one le_rfl, fun z => by simp⟩ (fun y => ?_)
        (fun z y hz => ?_) fun i => ⟨(i, i), fun y => ?_⟩
      · have l := (loss_le_iff h0).2 le
        rw [either_mean h.shared hr okA okB c0 c1,
          show X ⟨S.Out, ⟨S.menu.Opt, L⟩, fun y => t / c * S.vol y, S.delay⟩
            = X ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩ + X (GoalFree.sure (t / c) 0) from
              rescale_vol h.shared ok' (div_pos t0 c0), mul_add, Real.rpow_add two_pos,
          h.sure (div_pos t0 c0) le_rfl] at l
        have e : (2 : ℝ) ^ (-ρ * (-(b * Real.logb 2 (t / c)) - s * 0)) = t / c := by
          rw [show -ρ * (-(b * Real.logb 2 (t / c)) - s * 0) = b * ρ * Real.logb 2 (t / c) by ring,
            hq, one_mul, Real.rpow_logb two_pos (by norm_num) (div_pos t0 c0)]
        rw [e] at l
        refine le_trans ?_ ((le_add_of_nonneg_right (mul_nonneg c1'.le
          (Real.rpow_nonneg two_pos.le _))).trans l)
        refine le_of_eq ?_
        field_simp
      · refine Eq.trans ?_ (sums (fun y => c * (t / c * S.vol y))
          (fun y => (1 - c) * ((1 - t) / (1 - c) * S.vol y)) y).symm
        field_simp
        ring
      · have e : Sum.elim id id z = y := by
          by_contra hn
          exact hz (by simp only [hn, ite_false])
        rcases z with z | z
        · exact le_of_eq (congrArg S.delay e)
        · exact le_of_eq (congrArg S.delay e)
      · refine Eq.trans ?_ (sums (fun y => c * L i y)
          (fun y => (1 - c) * ((S.menu.law i y - c * L i y) / (1 - c))) y).symm
        field_simp
        ring
  have lim : Tendsto (fun t : ℝ => t * (2 : ℝ) ^ (-ρ * X ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩))
      (𝓝[<] 1) (𝓝 (1 * 2 ^ (-ρ * X ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
  rw [one_mul] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact part t ht.1 ht.2

/-- **at the boundary only what is possible counts.**

* `h`, `h0`, `hr`, `hq`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ) X`; `b
  * ρ = 1`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hq`: the
  boundary
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive

The result is the axiom. -/
theorem SureForm.onlyPossible (h : SureForm X b s) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    (hq : b * ρ = 1) : AxiomOnlyPossible X := fun S L hS hL hp =>
  le_antisymm (h.le_of_possible h0 hr hq (S := ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩)
      ⟨hL, hS.vol, hS.delay⟩ (L := S.menu.law) hS.menu fun i y hy => (hp i y).1 hy)
    (h.le_of_possible h0 hr hq hS hL fun i y hy => (hp i y).2 hy)

/-- a continuous function that is constant strictly between 0 and 1 has this value at 0 and at 1.

* `hF`, `h`: `Continuous F`; `∀ (c : ℝ), 0 < c → c < 1 → F c = k`
* `F`: the function (implicit), with `hF`: continuous
* `k`: the value (implicit), with `h`: it is taken between 0 and 1

The result: the two equations. -/
theorem const_ends {F : ℝ → ℝ} (hF : Continuous F) {k : ℝ}
    (h : ∀ c, 0 < c → c < 1 → F c = k) : F 0 = k ∧ F 1 = k := by
  constructor
  · refine tendsto_nhds_unique ((hF.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c hc using (h c hc.1 hc.2).symm
  · refine tendsto_nhds_unique ((hF.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc using (h c hc.1 hc.2).symm

/-- **two cases that the human sees**: with the chance `c` a free choice between two things,
otherwise one sure outcome. All three outcomes have the volume 1 and no delay.

* `c`: the chance of the first case

The result is a situation. -/
noncomputable def twoCases (c : ℝ) : Situation :=
  ⟨Bool ⊕ Unit, eitherLot c (pickOne Bool) (Menu.single fun _ => 1), fun _ => 1, fun _ => 0⟩

/-- it is a seen lot between a free choice and a sure outcome whose volumes make up for the chances.

* `c0`, `c1`: `0 < c`; `c < 1`
* `c`: the chance of the first case (implicit), with `c0`, `c1`: strictly between 0 and 1

The result is the equation. -/
theorem twoCases_eq {c : ℝ} (c0 : 0 < c) (c1 : c < 1) : twoCases c
    = (pick Bool (fun _ => 1 / c) fun _ => 0).either c (sure (1 / (1 - c)) 0) := by
  have e1 : (fun _ => 1 : Bool ⊕ Unit → ℝ) = Sum.elim (fun _ => c * (1 / c))
      fun _ => (1 - c) * (1 / (1 - c)) := by
    funext z
    rcases z with z | z
    · exact (mul_one_div_cancel c0.ne').symm
    · exact (mul_one_div_cancel (sub_pos.2 c1).ne').symm
  have e2 : (fun _ => 0 : Bool ⊕ Unit → ℝ) = Sum.elim (fun _ => 0) fun _ => 0 := by
    funext z
    rcases z with z | z <;> rfl
  show (⟨Bool ⊕ Unit, eitherLot c (pickOne Bool) (Menu.single fun _ => 1), fun _ => 1, fun _ => 0⟩ :
    Situation) = ⟨Bool ⊕ Unit, eitherLot c (pickOne Bool) (Menu.single fun _ => 1),
      Sum.elim (fun _ => c * (1 / c)) fun _ => (1 - c) * (1 / (1 - c)),
      Sum.elim (fun _ => 0) fun _ => 0⟩
  rw [← e1, ← e2]

/-- it is a situation with its laws.

* `c0`, `c1`: `0 < c`; `c < 1`
* `c`: the chance of the first case (implicit), with `c0`, `c1`: strictly between 0 and 1

The result: laws, positive volumes, and delays that are not negative. -/
theorem ok_twoCases {c : ℝ} (c0 : 0 < c) (c1 : c < 1) : (twoCases c).Ok := by
  rw [twoCases_eq c0 c1]
  exact ok_either (ok_pick (fun _ => one_div_pos.2 c0) fun _ => le_rfl)
    (ok_sure (one_div_pos.2 (sub_pos.2 c1)) le_rfl) c0 c1

/-- if only what is possible counts, the chance of the first case does not matter.

* `hp`, `c0`, `c1`: `GoalFree.AxiomOnlyPossible X`; `0 < c`; `c < 1`
* `X`: the metric (implicit), with `hp`: only what is possible counts
* `c`: the chance of the first case (implicit), with `c0`, `c1`: strictly between 0 and 1

The result is the equation with the fair lot between the two cases. -/
theorem AxiomOnlyPossible.twoCases (hp : AxiomOnlyPossible X) {c : ℝ} (c0 : 0 < c) (c1 : c < 1) :
    X (twoCases c) = X (GoalFree.twoCases (1 / 2)) := by
  refine hp (GoalFree.twoCases (1 / 2)) (GoalFree.twoCases c).menu.law
    (ok_twoCases one_half_pos one_half_lt_one) (ok_twoCases c0 c1).menu ?_
  show ∀ (i : Bool × Unit) (y : Bool ⊕ Unit), Sum.elim (fun y => c * (pickOne Bool).law i.1 y)
    (fun _ => (1 - c) * 1) y = 0 ↔ Sum.elim (fun y => 1 / 2 * (pickOne Bool).law i.1 y)
      (fun _ => (1 - 1 / 2) * 1) y = 0
  rintro i (y | y)
  · simp [c0.ne']
  · simp only [Sum.elim_inr, mul_one]
    exact iff_of_false (sub_pos.2 c1).ne' (by norm_num)

/-- **if only what is possible counts, the metric is at the boundary.**

* `h`, `b0`, `hm`, `hp`: `GoalFree.SureForm X b s`; `β ≠ 0`; `GoalFree.AxiomSeenLotMean β X`;
  `GoalFree.AxiomOnlyPossible X`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hm`: after a seen lot it takes the mean of order `β`, `hp`: only what is
  possible counts
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit)
* `β`: the order (implicit), with `b0`: not 0

The result is the equation `1 + b β = 0`. -/
theorem SureForm.order_of_onlyPossible (h : SureForm X b s) (b0 : β ≠ 0)
    (hm : AxiomSeenLotMean β X) (hp : AxiomOnlyPossible X) : 1 + b * β = 0 := by
  have z0 : 0 ≤ 1 + b * β := by
    rcases b0.lt_or_gt with n | n
    · have := h.mul_order_le_one (ρ := -β) (by rwa [neg_neg]) (neg_pos.2 n)
      linarith
    · have := mul_nonneg h.vol n.le
      linarith
  by_contra hz
  have z1 : 0 < 1 + b * β := lt_of_le_of_ne z0 (Ne.symm hz)
  have cont : Continuous fun c : ℝ => 2 ^ β * c ^ (1 + b * β) + (1 - c) ^ (1 + b * β) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr z0)).add
      ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr z0)
  have val : ∀ c : ℝ, 0 < c → c < 1 → 2 ^ β * c ^ (1 + b * β) + (1 - c) ^ (1 + b * β)
      = (2 : ℝ) ^ (β * X (GoalFree.twoCases (1 / 2))) := fun c c0 c1 => by
    have c1' : 0 < 1 - c := sub_pos.2 c1
    have okP : (pick Bool (fun _ => 1 / c) fun _ => 0).Ok :=
      ok_pick (fun _ => one_div_pos.2 c0) fun _ => le_rfl
    have okS : (GoalFree.sure (1 / (1 - c)) 0).Ok := ok_sure (one_div_pos.2 c1') le_rfl
    have sc : ∀ {x : ℝ}, 0 < x → sureCount b s (1 / x) 0 = x ^ b := fun {x} x0 => by
      rw [sureCount, mul_zero, neg_zero, Real.rpow_zero, mul_one, one_div, Real.inv_rpow x0.le,
        Real.rpow_neg x0.le, inv_inv]
    have key := fun {x : ℝ} (x0 : 0 < x) => (Real.rpow_mul x0.le b β).symm
    rw [← hp.twoCases c0 c1, twoCases_eq c0 c1, either_mean h.shared hm okP okS c0 c1, mul_comm β,
      Real.rpow_mul two_pos.le, h.two_rpow_pick _ _ _ (fun _ => one_div_pos.2 c0) fun _ => le_rfl,
      mul_comm β, Real.rpow_mul two_pos.le, h.two_rpow_sure (one_div_pos.2 c1') le_rfl, sc c1',
      Fintype.sum_bool, sc c0, ← two_mul, Real.mul_rpow two_pos.le (Real.rpow_nonneg c0.le _),
      key c0, key c1', Real.rpow_add c0, Real.rpow_add c1', Real.rpow_one, Real.rpow_one]
    ring
  obtain ⟨e0, e1⟩ := const_ends cont val
  simp only [Real.zero_rpow z1.ne', mul_zero, sub_zero, Real.one_rpow, zero_add] at e0
  simp only [Real.one_rpow, mul_one, sub_self, Real.zero_rpow z1.ne', add_zero] at e1
  rw [← e0] at e1
  have : β * Real.log 2 = 0 := by
    rw [← Real.log_rpow two_pos, e1, Real.log_one]
  exact b0 ((mul_eq_zero.1 this).resolve_right (Real.log_pos one_lt_two).ne')

/-- with the plain mean in bits after a seen lot the chances matter.

* `h`, `hb`: `GoalFree.SureForm X b s`; `GoalFree.AxiomSeenLotBits X`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hb`: after a seen lot it takes the mean in bits
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit)

The result: the axiom that only what is possible counts does not hold. -/
theorem SureForm.not_onlyPossible_of_bits (h : SureForm X b s) (hb : AxiomSeenLotBits X) :
    ¬ AxiomOnlyPossible X := by
  intro hp
  have cont : Continuous fun c : ℝ => c + b / Real.log 2 * (c * Real.log c
      + (1 - c) * Real.log (1 - c)) :=
    continuous_id.add (continuous_const.mul (Real.continuous_mul_log.add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))))
  have val : ∀ c : ℝ, 0 < c → c < 1 → c + b / Real.log 2 * (c * Real.log c
      + (1 - c) * Real.log (1 - c)) = X (GoalFree.twoCases (1 / 2)) := fun c c0 c1 => by
    have c1' : 0 < 1 - c := sub_pos.2 c1
    have okP : (pick Bool (fun _ => 1 / c) fun _ => 0).Ok :=
      ok_pick (fun _ => one_div_pos.2 c0) fun _ => le_rfl
    have okS : (GoalFree.sure (1 / (1 - c)) 0).Ok := ok_sure (one_div_pos.2 c1') le_rfl
    have eP : X (pick Bool (fun _ => 1 / c) fun _ => 0) = 1 + b * Real.logb 2 c := by
      have e := h.two_rpow_pick Bool (fun _ => 1 / c) (fun _ => 0) (fun _ => one_div_pos.2 c0)
        fun _ => le_rfl
      have e2 : ∑ _ : Bool, sureCount b s (1 / c) 0 = 2 * c ^ b := by
        rw [Fintype.sum_bool, sureCount, mul_zero, neg_zero, Real.rpow_zero, mul_one, one_div,
          Real.inv_rpow c0.le, Real.rpow_neg c0.le, inv_inv, two_mul]
      rw [e2] at e
      rw [← Real.logb_rpow (b := 2) (x := X _) two_pos (by norm_num), e,
        Real.logb_mul two_ne_zero (Real.rpow_pos_of_pos c0 b).ne', Real.logb_self_eq_one one_lt_two,
        Real.logb_rpow_eq_mul_logb_of_pos c0]
    obtain ⟨g0, g1, e⟩ := either_lot h.shared okP okS c0 c1
    rw [← hp.twoCases c0 c1, twoCases_eq c0 c1, e, hb Bool _ _ g0 g1 (ok_cond okP okS),
      Fintype.sum_bool]
    show _ = c * X (pick Bool (fun _ => 1 / c) fun _ => 0)
      + (1 - c) * X (GoalFree.sure (1 / (1 - c)) 0)
    rw [eP, h.sure (one_div_pos.2 c1') le_rfl, one_div (1 - c), Real.logb_inv, Real.logb, Real.logb]
    ring
  obtain ⟨e0, e1⟩ := const_ends cont val
  simp only [zero_mul, sub_zero, Real.log_one, mul_zero, add_zero] at e0
  simp only [sub_self, zero_mul, Real.log_one, mul_zero, add_zero] at e1
  rw [← e1] at e0
  exact zero_ne_one e0

end GoalFree

end SafeAgents
