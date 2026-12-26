import Trial.AxiomPool.Channels

/-!
# The pool of axioms without goals: outcomes split by lot, and names (trial, for review)

| Axiom | the note's metric, for `ζ > 0` | another version |
|---|---|---|
| `AxiomSplit` | holds | fails for the number of reachable outcomes |
| `AxiomReliable` | holds exactly for `ζ > 1` | fails for the number of reachable outcomes |
| `AxiomUnreachable` | holds | fails if all sets of outcomes are goals (`setMetric`) |
| `AxiomCoordinates` | holds | see `ChannelsCoordinates.lean` |

* `AxiomSplit`: **a distinction that nobody controls changes nothing.** An outcome is split by a lot
  that nobody influences. The reading: the parts share the volume in proportion to their chances.
* `AxiomReliable`: **two sure outcomes give more power than two lotteries.** An outcome is split by
  a lot, and each part keeps the volume of the whole: each part is worth as much as the outcome was,
  and comes less surely.
* The two axioms speak about the same operation. `split_reliable_volumes`: a metric that does not
  read the volumes cannot satisfy both. The note's metric with `ζ > 1` satisfies both.
* `AxiomUnreachable`: **an outcome that the person can never reach changes nothing**, whatever its
  volume.
* `AxiomCoordinates`: **other names for the same outcomes change nothing**, if the volumes and the
  times go along with the names.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `setMetric`, the axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-! ### Splitting outcomes -/

/-- **a share of a goal**: if the volume and the capability of a goal shrink by the same factor, its
term in the count shrinks by this factor.

* `hζ`, `ha`, `hv`, `hc`: `0 < ζ`; `0 ≤ a`; `0 ≤ v`; `0 ≤ c`
* `ζ`: the exponent, with `hζ`: positive
* `a`: the factor, with `ha`: not negative
* `v`: the volume, with `hv`: not negative
* `c`: the capability, with `hc`: not negative

The result is the equation. -/
theorem share_term {ζ : ℝ} (hζ : 0 < ζ) {a v c : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hc : 0 ≤ c) :
    (v * a) ^ (1 - ζ) * (c * a) ^ ζ = a * (v ^ (1 - ζ) * c ^ ζ) := by
  rcases ha.eq_or_lt with rfl | h
  · rw [mul_zero, mul_zero, Real.zero_rpow hζ.ne', mul_zero, zero_mul]
  · have e : a ^ (1 - ζ) * a ^ ζ = a := by
      rw [← Real.rpow_add h, sub_add_cancel, Real.rpow_one]
    calc _ = v ^ (1 - ζ) * a ^ (1 - ζ) * (c ^ ζ * a ^ ζ) := by
          rw [Real.mul_rpow hv ha, Real.mul_rpow hc ha]
      _ = a ^ (1 - ζ) * a ^ ζ * (v ^ (1 - ζ) * c ^ ζ) := by ring
      _ = _ := by rw [e]

omit [Fintype Ω'] in
/-- a total over the outcomes that can precede `z` has one term if the outcome can be recovered.

* `[Fintype Ω]`: `Ω` is finite
* `hf`: `∀ (y : Ω) (z : Ω'), κ y z ≠ 0 → f z = y`
* `Ω`, `Ω'`: the old and the new outcomes (implicit)
* `κ`: the channel
* `f`: the old outcome that belongs to each new one, with `hf`: nothing else leads to it
* `F`: a number for each old outcome
* `z`: a new outcome

The result is the equation. -/
theorem split_sum {κ : Ω → Ω' → ℝ} {f : Ω' → Ω} (hf : ∀ y z, κ y z ≠ 0 → f z = y) (F : Ω → ℝ)
    (z : Ω') : ∑ y, F y * κ y z = F (f z) * κ (f z) z :=
  Finset.sum_eq_single (f z) (fun y _ hy => by
    have : κ y z = 0 := by
      by_contra h
      exact hy (hf y z h).symm
    rw [this, mul_zero]) (by simp)

omit [Fintype Ω'] in
/-- the greatest chance of a part is that of the outcome times the chance of the part.

* `[Fintype Ω]`: `Ω` is finite
* `h0`, `hf`: `∀ (y : Ω) (z : Ω'), 0 ≤ κ y z`; `∀ (y : Ω) (z : Ω'), κ y z ≠ 0 → f z = y`
* `Ω`, `Ω'`: the old and the new outcomes (implicit)
* `κ`: the channel, with `h0`: not negative
* `f`: the old outcome that belongs to each new one, with `hf`: nothing else leads to it
* `M`: the menu
* `z`: a new outcome

The result is the equation. -/
theorem split_reach {κ : Ω → Ω' → ℝ} (h0 : ∀ y z, 0 ≤ κ y z) {f : Ω' → Ω}
    (hf : ∀ y z, κ y z ≠ 0 → f z = y) (M : Menu Ω) (z : Ω') :
    (M.garble κ).reach z = M.reach (f z) * κ (f z) z := by
  have hl : ∀ i : M.Opt, (M.garble κ).law i z = M.law i (f z) * κ (f z) z := fun i =>
    split_sum hf (M.law i) z
  refine le_antisymm (Menu.reach_le fun (i : M.Opt) => ?_) ?_
  · exact (hl i).le.trans (mul_le_mul_of_nonneg_right (M.le_reach (f z) i) (h0 _ z))
  · obtain ⟨i, hi⟩ := M.exists_reach (f z)
    rw [hi, ← hl]
    exact (M.garble κ).le_reach z i

/-- **a distinction that nobody controls changes nothing.** An outcome is split by a lot that nobody
influences. The reading: the parts share the volume in proportion to their chances.

* `X`: the metric

The axiom quantifies over the outcomes `Ω` and the finer outcomes `Ω'`, the chance `κ y z` that the
outcome `y` shows itself as `z`, the map `f` that gives the outcome of each finer one, the volumes
`w`, the discount factors `t`, and the menu `M`. The result is a proposition. -/
def AxiomSplit (X : MenuMetric) : Prop := ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω']
  (κ : Ω → Ω' → ℝ) (f : Ω' → Ω) (w t : Ω → ℝ) (M : Menu Ω), IsChannel κ →
    (∀ y z, κ y z ≠ 0 → f z = y) → (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok →
      X Ω' (through κ w) (fun z => t (f z)) (M.garble κ) = X Ω w t M

/-- **two sure outcomes give more power than two lotteries.** The reading: an outcome is split by a
lot that nobody influences, and each part keeps the volume of the whole. Then power falls if some
outcome that the person can reach is really split.

* `X`: the metric

The axiom quantifies over the outcomes `Ω` and the parts `Ω'`, the chance `κ y z` that the outcome
`y` shows itself as `z`, the map `f` that gives the outcome of each part, the volumes `w`, the
discount factors `t`, the menu `M`, and the part `z` that is neither sure nor impossible. The result
is a proposition. -/
def AxiomReliable (X : MenuMetric) : Prop := ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω']
  (κ : Ω → Ω' → ℝ) (f : Ω' → Ω) (w t : Ω → ℝ) (M : Menu Ω) (z : Ω'), IsChannel κ →
    (∀ y z, κ y z ≠ 0 → f z = y) → (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok →
      0 < M.reach (f z) → 0 < κ (f z) z → κ (f z) z < 1 →
        X Ω' (fun z => w (f z)) (fun z => t (f z)) (M.garble κ) < X Ω w t M

/-- **the note's metric does not change if outcomes are split by lot**, for every positive `ζ`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the axiom. -/
theorem note_split {ζ : ℝ} (hζ : 0 < ζ) : AxiomSplit (noteMetric ζ) := by
  intro Ω Ω' _ _ κ f w t M hκ hf hw ht hM
  have hr := Menu.reach_nonneg hM
  have h : goalCount ζ (stepGoals (through κ w) fun z => t (f z)) (M.garble κ)
      = goalCount ζ (stepGoals w t) M := by
    rw [goalCount_step ζ _ (fun z => (ht (f z)).1.le) (hM.garble hκ.1 hκ.2),
      goalCount_step ζ w (fun y => (ht y).1.le) hM]
    congr 1
    have e : ∀ z, through κ w z ^ (1 - ζ) * (t (f z) * (M.garble κ).reach z) ^ ζ
        = ∑ y, w y ^ (1 - ζ) * (t y * M.reach y) ^ ζ * κ y z := fun z => by
      rw [split_sum hf, split_reach hκ.1 hf, through, split_sum hf, ← mul_assoc,
        share_term hζ (hκ.1 _ z) (hw _).le (mul_nonneg (ht _).1.le (hr _)), mul_comm]
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, hκ.2, mul_one]
  show 1 / ζ * Real.logb 2 _ = 1 / ζ * Real.logb 2 _
  rw [h]

/-- the menu whose only option leads to the only outcome. -/
noncomputable def sureUnit : Menu Unit := Menu.single fun _ => 1

/-- the example is a menu.

The result is the property. -/
theorem sureUnit_ok : sureUnit.Ok := Menu.ok_single (fun _ => zero_le_one) (by simp)

/-- the fair lot, seen as a channel that splits the only outcome into two.

The result is the property. -/
theorem half_channel : IsChannel fun (_ : Unit) (_ : Bool) => (1 : ℝ) / 2 :=
  ⟨fun _ _ => by norm_num, fun _ => by simp⟩

/-- **two sure outcomes give more power than two lotteries exactly if `ζ > 1`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem reliable_iff {ζ : ℝ} (hζ : 0 < ζ) : AxiomReliable (noteMetric ζ) ↔ 1 < ζ := by
  have h1 : ∀ _ : Bool, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  constructor
  · intro H
    have h := H Unit Bool (fun _ _ => 1 / 2) (fun _ => ()) (fun _ => 1) (fun _ => 1) sureUnit true
      half_channel (fun _ _ _ => rfl) (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) sureUnit_ok
      (zero_lt_one.trans_le (sureUnit.le_reach () ())) (by norm_num) (by norm_num)
    rw [sureUnit, single_forget (by simp)] at h
    have e : noteMenu ζ (fun _ => 1) (fun _ => 1) sureUnit
        = noteMenu ζ (fun _ => 1) (fun _ => 1) sureTrue := by
      show 1 / ζ * Real.logb 2 _ = 1 / ζ * Real.logb 2 _
      rw [(count_luck hζ).1, count_even ζ sureUnit_ok (x := 1) fun _ =>
        reach_eq_one sureUnit_ok ⟨(), rfl⟩]
      norm_num
    exact not_le.1 fun h2 => h.not_ge (e.le.trans ((coin_sure_iff hζ).2.2 h2))
  · intro h Ω Ω' _ _ κ f w t M z₀ hκ hf hw ht hM hr0 hk0 hk1
    have hr := Menu.reach_nonneg hM
    have hg := hM.garble hκ.1 hκ.2
    refine not_le.1 fun hle => ?_
    rw [show noteMetric ζ Ω w t M = noteMenu ζ w t M from rfl,
      show noteMetric ζ Ω' (fun z => w (f z)) (fun z => t (f z)) (M.garble κ)
        = noteMenu ζ (fun z => w (f z)) (fun z => t (f z)) (M.garble κ) from rfl,
      channels_le_iff hζ (fun y => (hw y).le) (fun y => (ht y).1.le) (fun z => (hw (f z)).le)
        (fun z => (ht (f z)).1.le) hM hg, goalCount_step ζ w (fun y => (ht y).1.le) hM,
      goalCount_step ζ _ (fun z => (ht (f z)).1.le) hg] at hle
    refine absurd (le_of_add_le_add_left hle) (not_le.2 ?_)
    have hT : ∀ y, 0 ≤ w y ^ (1 - ζ) * (t y * M.reach y) ^ ζ := fun y =>
      mul_nonneg (Real.rpow_nonneg (hw y).le _)
        (Real.rpow_nonneg (mul_nonneg (ht y).1.le (hr y)) _)
    have hk : ∀ z, κ (f z) z ≤ 1 := fun z => by
      rw [← hκ.2 (f z)]
      exact Finset.single_le_sum (fun x _ => hκ.1 (f z) x) (Finset.mem_univ z)
    have e : ∀ z, w (f z) ^ (1 - ζ) * (t (f z) * (M.garble κ).reach z) ^ ζ
        = w (f z) ^ (1 - ζ) * (t (f z) * M.reach (f z)) ^ ζ * κ (f z) z ^ ζ := fun z => by
      rw [split_reach hκ.1 hf, ← mul_assoc,
        Real.mul_rpow (mul_nonneg (ht _).1.le (hr _)) (hκ.1 _ z), mul_assoc]
    have hle' : ∀ z, κ (f z) z ^ ζ ≤ κ (f z) z := fun z => by
      have := Real.rpow_le_rpow_of_exponent_ge' (hκ.1 (f z) z) (hk z) zero_le_one h.le
      rwa [Real.rpow_one] at this
    calc ∑ z, w (f z) ^ (1 - ζ) * (t (f z) * (M.garble κ).reach z) ^ ζ
        < ∑ z, w (f z) ^ (1 - ζ) * (t (f z) * M.reach (f z)) ^ ζ * κ (f z) z := by
          refine Finset.sum_lt_sum (fun z _ => ?_) ⟨z₀, Finset.mem_univ _, ?_⟩
          · rw [e]
            exact mul_le_mul_of_nonneg_left (hle' z) (hT _)
          · rw [e]
            refine mul_lt_mul_of_pos_left ?_ (mul_pos (Real.rpow_pos_of_pos (hw _) _)
              (Real.rpow_pos_of_pos (mul_pos (ht _).1 hr0) _))
            have := Real.rpow_lt_rpow_of_exponent_gt hk0 hk1 h
            rwa [Real.rpow_one] at this
      _ = ∑ z, ∑ y, w y ^ (1 - ζ) * (t y * M.reach y) ^ ζ * κ y z :=
          Finset.sum_congr rfl fun z _ =>
            (split_sum hf (fun y => w y ^ (1 - ζ) * (t y * M.reach y) ^ ζ) z).symm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, hκ.2, mul_one]

/-- **both axioms on lotteries hold only for metrics that read the volumes.**

* `hS`, `hR`: `Pool.AxiomSplit X`; `Pool.AxiomReliable X`
* `X`: the metric, with `hS`: a distinction that nobody controls changes nothing, and `hR`: two sure
  outcomes give more power than two lotteries

The result: `X` is not the same for all volumes. -/
theorem split_reliable_volumes {X : MenuMetric} (hS : AxiomSplit X) (hR : AxiomReliable X) :
    ¬ ∀ (Ω : Type) [Fintype Ω] (w w' t : Ω → ℝ) (M : Menu Ω), X Ω w t M = X Ω w' t M := by
  intro H
  have h1 := hR Unit Bool (fun _ _ => 1 / 2) (fun _ => ()) (fun _ => 1) (fun _ => 1) sureUnit true
    half_channel (fun _ _ _ => rfl) (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) sureUnit_ok
    (zero_lt_one.trans_le (sureUnit.le_reach () ())) (by norm_num) (by norm_num)
  have h2 := hS Unit Bool (fun _ _ => 1 / 2) (fun _ => ()) (fun _ => 1) (fun _ => 1) sureUnit
    half_channel (fun _ _ _ => rfl) (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) sureUnit_ok
  exact h1.ne ((H _ _ _ _ _).trans h2)

/-- **the number of reachable outcomes rises if a sure outcome is split by lot**, so it fails both
axioms.

The result is the pair of the two negations. -/
theorem not_reach_split : ¬ AxiomSplit reachMetric ∧ ¬ AxiomReliable reachMetric := by
  have h0 : ∀ w t : Unit → ℝ, reachMetric Unit w t sureUnit = 0 := fun w t => by
    have : sureUnit.reachable.card ≤ 1 := by
      simpa using Finset.card_le_univ sureUnit.reachable
    show Real.logb 2 sureUnit.reachable.card = 0
    interval_cases sureUnit.reachable.card <;> simp
  have e : sureUnit.garble (fun _ _ => 1 / 2) = coinMenu := single_forget (by simp) _
  constructor
  · intro H
    have h := H Unit Bool (fun _ _ => 1 / 2) (fun _ => ()) (fun _ => 1) (fun _ => 1) sureUnit
      half_channel (fun _ _ _ => rfl) (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) sureUnit_ok
    rw [e, (reachMetric_coin_sure _ _).1, h0] at h
    exact one_ne_zero h
  · intro H
    have h := H Unit Bool (fun _ _ => 1 / 2) (fun _ => ()) (fun _ => 1) (fun _ => 1) sureUnit true
      half_channel (fun _ _ _ => rfl) (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) sureUnit_ok
      (zero_lt_one.trans_le (sureUnit.le_reach () ())) (by norm_num) (by norm_num)
    rw [e, (reachMetric_coin_sure _ _).1, h0] at h
    exact absurd h (by norm_num)

/-! ### Outcomes out of reach, and names -/

/-- **an outcome that the person can never reach changes nothing**, whatever its volume and its
time.

* `X`: the metric

The axiom quantifies over the outcomes `Ω` of the menu `M`, the longer list `Ω'` of outcomes into
which `f` embeds them, and the volumes `w` and discount factors `t` of all outcomes of this list.
The result is a proposition. -/
def AxiomUnreachable (X : MenuMetric) : Prop := ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω']
  (f : Ω → Ω') (w t : Ω' → ℝ) (M : Menu Ω), Function.Injective f → (∀ y, 0 < w y) →
    (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok →
      X Ω' w t (M.garble (mergeBy f)) = X Ω (fun y => w (f y)) (fun y => t (f y)) M

/-- **other names for the same outcomes change nothing**, if the volumes and the times go along.

* `X`: the metric

The axiom quantifies over the outcomes `Ω` and their new names `Ω'`, the one-to-one renaming `f`,
the volumes `w` and discount factors `t` under the new names, and the menu `M`. The result is a
proposition. -/
def AxiomCoordinates (X : MenuMetric) : Prop := ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω']
  (f : Ω ≃ Ω') (w t : Ω' → ℝ) (M : Menu Ω), (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok →
    X Ω' w t (M.garble (mergeBy f)) = X Ω (fun y => w (f y)) (fun y => t (f y)) M

/-- a metric that ignores what is out of reach also ignores the names.

* `h`: `Pool.AxiomUnreachable X`
* `X`: the metric, with `h`: the first axiom

The result is the second axiom. -/
theorem AxiomUnreachable.coordinates {X : MenuMetric} (h : AxiomUnreachable X) :
    AxiomCoordinates X := fun Ω Ω' _ _ f w t M => h Ω Ω' f w t M f.injective

/-- **the note's metric ignores outcomes out of reach and the names**, for every positive `ζ`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the pair of the two axioms. -/
theorem note_unreachable {ζ : ℝ} (hζ : 0 < ζ) :
    AxiomUnreachable (noteMetric ζ) ∧ AxiomCoordinates (noteMetric ζ) := by
  suffices H : AxiomUnreachable (noteMetric ζ) from ⟨H, H.coordinates⟩
  intro Ω Ω' _ _ f w t M hf hw ht hM
  have hl : ∀ i y, (M.garble (mergeBy f)).law i (f y) = M.law i y := fun i y => by
    show ∑ x, M.law i x * mergeBy f x (f y) = _
    rw [Finset.sum_eq_single y (fun x _ hx => by simp [mergeBy, hf.ne hx]) (by simp)]
    simp [mergeBy]
  have hr : ∀ y, (M.garble (mergeBy f)).reach (f y) = M.reach y := fun y =>
    le_antisymm (Menu.reach_le fun i => (hl i y).le.trans (M.le_reach y i))
      (Menu.reach_le fun i => (hl i y).ge.trans ((M.garble (mergeBy f)).le_reach (f y) i))
  have h0 : ∀ z ∉ Set.range f, (M.garble (mergeBy f)).reach z = 0 := fun z hz => by
    have : ∀ i, (M.garble (mergeBy f)).law i z = 0 := fun i =>
      Finset.sum_eq_zero fun x _ => by
        have hx : f x ≠ z := fun h => hz ⟨x, h⟩
        simp [mergeBy, hx]
    obtain ⟨i, hi⟩ := (M.garble (mergeBy f)).exists_reach z
    rw [hi, this]
  have h : goalCount ζ (stepGoals w t) (M.garble (mergeBy f))
      = goalCount ζ (stepGoals (fun y => w (f y)) fun y => t (f y)) M := by
    rw [goalCount_step ζ w (fun z => (ht z).1.le)
      (hM.garble (mergeBy_channel f).1 (mergeBy_channel f).2),
      goalCount_step ζ _ (fun y => (ht (f y)).1.le) hM]
    congr 1
    refine (Fintype.sum_of_injective f hf _ _ (fun z hz => ?_) fun y => ?_).symm
    · rw [h0 z hz, mul_zero, Real.zero_rpow hζ.ne', mul_zero]
    · rw [hr]
  show 1 / ζ * Real.logb 2 _ = 1 / ζ * Real.logb 2 _
  rw [h]

open Classical in
/-- **the metric for which every set of outcomes is a goal of its own**, of volume 1.

* `ζ`: the exponent

The result is `(1/ζ) log₂ ∑_S (max_a P(S | a))^ζ`, the sum being over all sets `S` of outcomes. -/
noncomputable def setMetric (ζ : ℝ) : MenuMetric := fun _ _ _ _ M =>
  1 / ζ * Real.logb 2 (∑ S : Finset _, (M.best fun y => if y ∈ S then 1 else 0) ^ ζ)

/-- **if every set of outcomes is a goal, an outcome out of reach raises power**: with it there are
more sets that contain an outcome within reach.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the negation of the axiom. -/
theorem not_set_unreachable {ζ : ℝ} (hζ : 0 < ζ) : ¬ AxiomUnreachable (setMetric ζ) := by
  intro H
  have h := H Unit Bool (fun _ => true) (fun _ => 1) (fun _ => 1) sureUnit
    (fun _ _ _ => rfl) (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) sureUnit_ok
  have e : ∀ u : Bool → ℝ, (sureUnit.garble (mergeBy fun _ => true)).best u = u true := fun u => by
    refine best_eq_of_const fun i => ?_
    show ∑ y, (∑ _ : Unit, (1 : ℝ) * mergeBy (fun _ => true) () y) * u y = u true
    simp [mergeBy]
  have e' : ∀ u : Unit → ℝ, sureUnit.best u = u () := fun u =>
    best_eq_of_const fun i => by
      show ∑ y : Unit, (1 : ℝ) * u y = u ()
      simp
  have u2 : (Finset.univ : Finset (Finset Bool)) = {∅, {true}, {false}, {true, false}} := by decide
  have u1 : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by decide
  unfold setMetric at h
  simp only [e, e', u1, u2] at h
  have hz := Real.zero_rpow hζ.ne'
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton] at h
  simp [hz] at h
  norm_num [hζ.ne'] at h

end Pool

end SafeAgents
