import Trial.AxiomPool.ShortList

/-!
# A short list of axioms that names no goal (trial, for review)

The metric reads the outcomes of one round with their volumes and discount factors, and the menu
(`MenuMetric`); it names no goal. Three axioms:

* `AxiomOutcomeSum`: power is a strictly increasing function of a sum over the outcomes. What an
  outcome adds reads its volume and the greatest discounted chance to reach it, and grows strictly
  with this chance from 0. (`AxiomSeparable` in `ChannelsNumbers.lean` is the version that does not
  ask for strict growth.)
* `AxiomCommonDelay`: if all outcomes come later by the same time, no comparison of two menus
  changes.
* `AxiomSplitParts`: an outcome that a lot, which nobody influences, divides into parts counts as
  before, if the parts share the volume in proportion to their chances. (`AxiomSplit` in
  `ChannelsSplit.lean` also covers parts that cannot occur.)

**`menuList_iff`**: a metric meets the three axioms if and only if it is a strictly increasing
function of the metric of the published note for one round, for exactly one `ζ > 0`. So the three
axioms single out how menus are ranked, over all sets of outcomes; the scale stays open, since no
axiom here speaks about it. No continuity is assumed. **`menuList_needed`**: none of the three can
be dropped.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `AxiomOutcomeSum`, `AxiomCommonDelay`, `AxiomSplitParts`.
-/

namespace SafeAgents.Pool

variable {Ω : Type}

/-! ### The axioms -/

/-- **power is a strictly increasing function of a sum of contributions of the outcomes.** The
contribution of an outcome reads its volume and the greatest discounted chance to reach it. It grows
strictly with this chance, and is 0 for an outcome out of reach.

* `X`: the metric

The axiom asks for the function `Φ` and the contributions `ψ`, and quantifies over the outcomes `Ω`,
their volumes `w` and discount factors `t`, and the menu `M`. The result is a proposition. -/
def AxiomOutcomeSum (X : MenuMetric) : Prop := ∃ (Φ : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ),
  StrictMonoOn Φ (Set.Ioi 0) ∧
    (∀ v, 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0) ∧
    ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (M : Menu Ω), (∀ y, 0 < w y) →
      (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = Φ (∑ y, ψ (w y) (t y * M.reach y))

/-- **if all outcomes come later by the same time, no comparison of two menus changes.**

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, their volumes `w` and discount factors `t`, the discount
`d` for the common delay, and the menus `M` and `L`. The result is a proposition. -/
def AxiomCommonDelay (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (d : ℝ)
  (M L : Menu Ω), (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → 0 < d → d ≤ 1 → M.Ok → L.Ok →
    (X Ω w t M ≤ X Ω w t L ↔ X Ω w (fun y => d * t y) M ≤ X Ω w (fun y => d * t y) L)

/-- **a division of outcomes by a lot that nobody influences changes nothing**, if the parts share
the volume in proportion to their chances. Every part can occur.

* `X`: the metric

The axiom quantifies over the outcomes `Ω` and the finer outcomes `Ω'`, the chance `κ y z` that the
outcome `y` shows itself as `z`, the map `f` that gives the outcome of each finer one, the volumes
`w`, the discount factors `t`, and the menu `M`. The result is a proposition. -/
def AxiomSplitParts (X : MenuMetric) : Prop := ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω']
  (κ : Ω → Ω' → ℝ) (f : Ω' → Ω) (w t : Ω → ℝ) (M : Menu Ω), IsChannel κ →
    (∀ y z, κ y z ≠ 0 → f z = y) → (∀ z, 0 < κ (f z) z) → (∀ y, 0 < w y) →
      (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok →
        X Ω' (through κ w) (fun z => t (f z)) (M.garble κ) = X Ω w t M

/-- `AxiomSplit` contains `AxiomSplitParts`.

* `h`: `Pool.AxiomSplit X`
* `X`: the metric (implicit), with `h`: it meets `AxiomSplit`

The result is `AxiomSplitParts`. -/
theorem AxiomSplit.parts {X : MenuMetric} (h : AxiomSplit X) : AxiomSplitParts X :=
  fun Ω Ω' _ _ κ f w t M hκ hf _ hw ht hM => h Ω Ω' κ f w t M hκ hf hw ht hM

/-! ### A choice among some of the outcomes -/

open Classical in
/-- **the choice among the outcomes that a map lists**, each of them for sure.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `Ω`: the outcomes (implicit)
* `B`: the options, finitely many and at least one (implicit)
* `e`: the outcome of each option

The result is a menu on `Ω`. -/
noncomputable def pickFrom {B : Type} [Fintype B] [Nonempty B] (e : B → Ω) : Menu Ω :=
  acts fun b y => if y = e b then 1 else 0

/-- the choice among listed outcomes is a menu, reaches each of them for sure, and no other.

* `[Fintype Ω]`, `[Fintype B]`, `[Nonempty B]`: `Ω` is finite; `B` is finite; `B` is not empty
* `Ω`: the outcomes, finitely many (implicit)
* `B`: the options, finitely many and at least one (implicit)
* `e`: the outcome of each option

The result is the conjunction of the three facts. -/
theorem pickFrom_facts [Fintype Ω] {B : Type} [Fintype B] [Nonempty B] (e : B → Ω) :
    (pickFrom e).Ok ∧ (∀ b, (pickFrom e).reach (e b) = 1) ∧
      ∀ y, (∀ b, y ≠ e b) → (pickFrom e).reach y = 0 := by
  classical
  have h : (pickFrom e).Ok := fun (b : B) => by
    refine ⟨fun y => ?_, ?_⟩
    · show (0 : ℝ) ≤ if y = e b then 1 else 0
      split_ifs <;> norm_num
    · show ∑ y, (if y = e b then (1 : ℝ) else 0) = 1
      simp
  refine ⟨h, fun b => reach_eq_one h ⟨b, ite_eq_left rfl⟩, fun y hy => ?_⟩
  refine le_antisymm (Menu.reach_le fun (b : B) => ?_) (Menu.reach_nonneg h y)
  exact (ite_eq_right (hy b)).le

/-- some outcome is within reach.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: its options are probability laws

The result is an outcome with a positive greatest chance. -/
theorem exists_reachable [Fintype Ω] {M : Menu Ω} (hM : M.Ok) : ∃ y, 0 < M.reach y := by
  by_contra h
  push Not at h
  have i : M.Opt := Classical.arbitrary _
  have h1 := (hM i).2
  rw [Finset.sum_eq_zero fun y _ => le_antisymm ((M.le_reach y i).trans (h y)) ((hM i).1 y)] at h1
  exact zero_ne_one h1

/-- what a sum of contributions is positive for: some outcome is within reach.

* `[Fintype Ω]`: `Ω` is finite
* `hw`, `ht`, `hM`: `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`; `M.Ok`
* `h0`: `∀ (v : ℝ), 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0`
* `Ω`: the outcomes, finitely many (implicit)
* `ψ`: the contributions (implicit), with `h0`: they grow strictly from 0
* `w`, `t`: the volumes and the discount factors (implicit), with `hw`: positive, `ht`: positive and
  at most 1
* `M`: the menu (implicit), with `hM`: its options are probability laws

The result is that the sum is positive. -/
theorem outcomeSum_pos [Fintype Ω] {ψ : ℝ → ℝ → ℝ}
    (h0 : ∀ v, 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0) {w t : Ω → ℝ}
    (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 < t y ∧ t y ≤ 1) {M : Menu Ω} (hM : M.Ok) :
    0 < ∑ y, ψ (w y) (t y * M.reach y) := by
  have mem : ∀ y, t y * M.reach y ∈ Set.Icc (0 : ℝ) 1 := fun y =>
    ⟨mul_nonneg (ht y).1.le (Menu.reach_nonneg hM y),
      mul_at_most_one (ht y).2 (Menu.reach_nonneg hM y) (Menu.reach_le_one hM y)⟩
  have z : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨y, hy⟩ := exists_reachable hM
  exact Finset.sum_pos' (fun y _ => (h0 _ (hw y)).2.symm.le.trans
      ((h0 _ (hw y)).1.monotoneOn z (mem y) (mem y).1))
    ⟨y, Finset.mem_univ y, (h0 _ (hw y)).2.symm.trans_lt
      ((h0 _ (hw y)).1 z (mem y) (mul_pos (ht y).1 hy))⟩

/-! ### From the axioms to the ranking -/

/-- **a common delay makes the contributions multiply**: with the axioms on contributions and on
common delays, `ψ v (d c) · ψ 1 1 = ψ v c · ψ 1 d`.

* `hD`, `hΦ`, `hv`, `h1`: `Pool.AxiomCommonDelay X`; `StrictMonoOn Φ (Set.Ioi 0)`; `0 < v`; `0 ≤ c`
* `h2`, `h3`, `h4`: `c ≤ 1`; `0 ≤ d`; `d ≤ 1`
* `h0`: `∀ (v : ℝ), 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0`
* `hX`: `∀ (Ω : Type) [inst : Fintype Ω] (w t : Ω → ℝ) (M : Pool.Menu Ω), (∀ (y : Ω), 0 < w y) → (∀
  (y : Ω), 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = Φ (∑ y, ψ (w y) (t y * M.reach y))`
* `X`: the metric (implicit), with `hD`: it meets `AxiomCommonDelay`
* `Φ`, `ψ`: the function and the contributions (implicit), with `hΦ`: strictly increasing, `h0`:
  they grow strictly from 0, `hX`: they give the metric
* `v`, `c`, `d`: a volume and two chances (implicit), with `hv`: positive, `h1`, `h2`, `h3`, `h4`:
  between 0 and 1

The result is the equation. -/
theorem delay_mul {X : MenuMetric} (hD : AxiomCommonDelay X) {Φ : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hΦ : StrictMonoOn Φ (Set.Ioi 0))
    (h0 : ∀ v, 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0)
    (hX : ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (M : Menu Ω), (∀ y, 0 < w y) →
      (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = Φ (∑ y, ψ (w y) (t y * M.reach y)))
    {v c d : ℝ} (hv : 0 < v) (h1 : 0 ≤ c) (h2 : c ≤ 1) (h3 : 0 ≤ d) (h4 : d ≤ 1) :
    ψ v (d * c) * ψ 1 1 = ψ v c * ψ 1 d := by
  rcases h1.eq_or_lt with rfl | hc
  · rw [mul_zero, (h0 v hv).2, zero_mul, zero_mul]
  rcases h3.eq_or_lt with rfl | hd
  · rw [zero_mul, (h0 v hv).2, (h0 1 one_pos).2, zero_mul, mul_zero]
  have pos : ∀ {v c : ℝ}, 0 < v → 0 < c → c ≤ 1 → 0 < ψ v c := fun {v c} hv hc hc' =>
    (h0 v hv).2.symm.trans_lt ((h0 v hv).1 ⟨le_rfl, zero_le_one⟩ ⟨hc.le, hc'⟩ hc)
  refine eq_of_nat_compare (pos hv hc h2).le (pos one_pos one_pos le_rfl)
    (pos hv (mul_pos hd hc) (mul_at_most_one h4 h1 h2)).le (pos one_pos hd h4) fun k l hk hl => ?_
  -- `k` outcomes of volume `v` with the discount `c`, and `l` outcomes of volume 1 without discount
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let w : Fin k ⊕ Fin l → ℝ := Sum.elim (fun _ => v) fun _ => 1
  let t : Fin k ⊕ Fin l → ℝ := Sum.elim (fun _ => c) fun _ => 1
  obtain ⟨o1, r1, n1⟩ := pickFrom_facts (Sum.inl : Fin k → Fin k ⊕ Fin l)
  obtain ⟨o2, r2, n2⟩ := pickFrom_facts (Sum.inr : Fin l → Fin k ⊕ Fin l)
  have hw : ∀ y, 0 < w y := fun y => by cases y <;> simp [w, hv]
  have ht : ∀ y, 0 < t y ∧ t y ≤ 1 := fun y => by cases y <;> simp [t, hc, h2]
  have ht' : ∀ y, 0 < d * t y ∧ d * t y ≤ 1 := fun y =>
    ⟨mul_pos hd (ht y).1, mul_at_most_one h4 (ht y).1.le (ht y).2⟩
  have s1 : ∀ s : Fin k ⊕ Fin l → ℝ, ∑ y, ψ (w y) (s y * (pickFrom Sum.inl).reach y) =
      ∑ i : Fin k, ψ v (s (Sum.inl i)) := fun s => by
    have e1 : ∀ i : Fin k, ψ (w (Sum.inl i)) (s (Sum.inl i) * (pickFrom Sum.inl).reach
        (Sum.inl i : Fin k ⊕ Fin l)) = ψ v (s (Sum.inl i)) := fun i => by
      rw [r1 i, mul_one]
      rfl
    have e2 : ∀ j : Fin l, ψ (w (Sum.inr j)) (s (Sum.inr j) * (pickFrom Sum.inl).reach
        (Sum.inr j : Fin k ⊕ Fin l)) = 0 := fun j => by
      rw [n1 (Sum.inr j) fun b => Sum.inr_ne_inl, mul_zero]
      exact (h0 _ (hw _)).2
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun i _ => e1 i,
      Finset.sum_eq_zero fun j _ => e2 j, add_zero]
  have s2 : ∀ s : Fin k ⊕ Fin l → ℝ, ∑ y, ψ (w y) (s y * (pickFrom Sum.inr).reach y) =
      ∑ j : Fin l, ψ 1 (s (Sum.inr j)) := fun s => by
    have e1 : ∀ i : Fin k, ψ (w (Sum.inl i)) (s (Sum.inl i) * (pickFrom Sum.inr).reach
        (Sum.inl i : Fin k ⊕ Fin l)) = 0 := fun i => by
      rw [n2 (Sum.inl i) fun b => Sum.inl_ne_inr, mul_zero]
      exact (h0 _ (hw _)).2
    have e2 : ∀ j : Fin l, ψ (w (Sum.inr j)) (s (Sum.inr j) * (pickFrom Sum.inr).reach
        (Sum.inr j : Fin k ⊕ Fin l)) = ψ 1 (s (Sum.inr j)) := fun j => by
      rw [r2 j, mul_one]
      rfl
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun i _ => e1 i,
      Finset.sum_congr rfl fun j _ => e2 j, zero_add]
  have p1 := Set.mem_Ioi.2 (outcomeSum_pos h0 hw ht o1)
  have p2 := Set.mem_Ioi.2 (outcomeSum_pos h0 hw ht o2)
  have p3 := Set.mem_Ioi.2 (outcomeSum_pos h0 hw ht' o1)
  have p4 := Set.mem_Ioi.2 (outcomeSum_pos h0 hw ht' o2)
  have h := hD _ w t d (pickFrom Sum.inl) (pickFrom Sum.inr) hw ht hd h4 o1 o2
  rw [hX _ w t _ hw ht o1, hX _ w t _ hw ht o2, hX _ w _ _ hw ht' o1, hX _ w _ _ hw ht' o2,
    hΦ.le_iff_le p1 p2, hΦ.le_iff_le p3 p4, s1, s2, s1, s2] at h
  simpa [t] using h

/-- **a division by a lot makes the contributions add up** in proportion to the volumes.

* `hS`, `hΦ`, `hv`, `hv'`: `Pool.AxiomSplitParts X`; `StrictMonoOn Φ (Set.Ioi 0)`; `0 < v`; `0 < v'`
* `h0`: `∀ (v : ℝ), 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0`
* `hX`: `∀ (Ω : Type) [inst : Fintype Ω] (w t : Ω → ℝ) (M : Pool.Menu Ω), (∀ (y : Ω), 0 < w y) → (∀
  (y : Ω), 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = Φ (∑ y, ψ (w y) (t y * M.reach y))`
* `X`: the metric (implicit), with `hS`: it meets `AxiomSplitParts`
* `Φ`, `ψ`: the function and the contributions (implicit), with `hΦ`: strictly increasing, `h0`:
  they grow strictly from 0, `hX`: they give the metric
* `v`, `v'`: two volumes (implicit), with `hv`, `hv'`: positive

The result is the equation. -/
theorem parts_add {X : MenuMetric} (hS : AxiomSplitParts X) {Φ : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hΦ : StrictMonoOn Φ (Set.Ioi 0))
    (h0 : ∀ v, 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0)
    (hX : ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (M : Menu Ω), (∀ y, 0 < w y) →
      (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = Φ (∑ y, ψ (w y) (t y * M.reach y)))
    {v v' : ℝ} (hv : 0 < v) (hv' : 0 < v') :
    ψ v (v / (v + v')) + ψ v' (v' / (v + v')) = ψ (v + v') 1 := by
  have hs := add_pos hv hv'
  let κ : Unit → Bool → ℝ := fun _ z => if z then v / (v + v') else v' / (v + v')
  have hκ0 : ∀ z, 0 < κ () z := fun z => by
    cases z
    · exact div_pos hv' hs
    · exact div_pos hv hs
  have hκ : IsChannel κ := ⟨fun _ z => (hκ0 z).le, fun _ => by
    rw [Fintype.sum_bool]
    show v / (v + v') + v' / (v + v') = 1
    rw [← add_div, div_self hs.ne']⟩
  have h := hS Unit Bool κ (fun _ => ()) (fun _ => v + v') (fun _ => 1) sureUnit hκ
    (fun _ _ _ => rfl) hκ0 (fun _ => hs) (fun _ => ⟨one_pos, le_rfl⟩) sureUnit_ok
  have r0 : sureUnit.reach () = 1 := reach_eq_one sureUnit_ok ⟨(), rfl⟩
  have hw : ∀ z, 0 < through κ (fun _ => v + v') z := fun z =>
    Finset.sum_pos (fun _ _ => mul_pos hs (hκ0 z)) Finset.univ_nonempty
  have hO := sureUnit_ok.garble hκ.1 hκ.2
  rw [hX Unit _ _ sureUnit (fun _ => hs) (fun _ => ⟨one_pos, le_rfl⟩) sureUnit_ok,
    hX Bool _ _ _ hw (fun _ => ⟨one_pos, le_rfl⟩) hO] at h
  have e := hΦ.injOn (Set.mem_Ioi.2 (outcomeSum_pos h0 hw (fun _ => ⟨one_pos, le_rfl⟩) hO))
    (Set.mem_Ioi.2 (outcomeSum_pos h0 (fun _ : Unit => hs) (fun _ => ⟨one_pos, le_rfl⟩)
      sureUnit_ok)) h
  have t1 : through κ (fun _ => v + v') true = v := by
    show ∑ _ : Unit, (v + v') * (v / (v + v')) = v
    rw [Finset.univ_unique, Finset.sum_singleton, mul_div_cancel₀ _ hs.ne']
  have t2 : through κ (fun _ => v + v') false = v' := by
    show ∑ _ : Unit, (v + v') * (v' / (v + v')) = v'
    rw [Finset.univ_unique, Finset.sum_singleton, mul_div_cancel₀ _ hs.ne']
  rw [Fintype.sum_bool, t1, t2, split_reach (f := fun _ => ()) hκ.1 (fun _ _ _ => rfl),
    split_reach (f := fun _ => ()) hκ.1 (fun _ _ _ => rfl), Finset.univ_unique,
    Finset.sum_singleton, r0, one_mul, one_mul, one_mul, one_mul, one_mul] at e
  exact e

/-! ### The note's metric and the ranking -/

/-- the contributions of the note's metric grow strictly from 0.

* `hζ`, `hv`: `0 < ζ`; `0 < v`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `v`: the volume (implicit), with `hv`: positive

The result is the pair of the two facts. -/
theorem noteTerm_ok {ζ : ℝ} (hζ : 0 < ζ) {v : ℝ} (hv : 0 < v) :
    StrictMonoOn (fun c : ℝ => v ^ (1 - ζ) * c ^ ζ) (Set.Icc 0 1) ∧
      v ^ (1 - ζ) * (0 : ℝ) ^ ζ = 0 :=
  ⟨fun a ha b _ hab => mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.1 hab hζ)
    (Real.rpow_pos_of_pos hv _), by rw [Real.zero_rpow hζ.ne', mul_zero]⟩

/-- the note's metric is positive, and gives back what the outcomes add to the count.

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`, `hM`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`; `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent (implicit), with `hζ`: positive
* `w`, `t`: the volumes and the discount factors (implicit), with `hw`: positive, `ht`: positive and
  at most 1
* `M`: the menu (implicit), with `hM`: its options are probability laws

The result: the sum is positive, the metric is positive, and `2^(ζ X) = 1 +` the sum. -/
theorem note_facts [Fintype Ω] {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) {M : Menu Ω} (hM : M.Ok) :
    0 < ∑ y, w y ^ (1 - ζ) * (t y * M.reach y) ^ ζ ∧ 0 < noteMetric ζ Ω w t M ∧
      (2 : ℝ) ^ (ζ * noteMetric ζ Ω w t M) = 1 + ∑ y, w y ^ (1 - ζ) * (t y * M.reach y) ^ ζ := by
  have hs := outcomeSum_pos (ψ := fun v c => v ^ (1 - ζ) * c ^ ζ) (fun v hv => noteTerm_ok hζ hv)
    hw ht hM
  have e : noteMetric ζ Ω w t M =
      1 / ζ * Real.logb 2 (1 + ∑ y, w y ^ (1 - ζ) * (t y * M.reach y) ^ ζ) := by
    show 1 / ζ * Real.logb 2 _ = _
    rw [goalCount_step ζ w (fun y => (ht y).1.le) hM]
  refine ⟨hs, ?_, ?_⟩
  · rw [e]
    exact mul_pos (one_div_pos.2 hζ) (Real.logb_pos one_lt_two (by linarith))
  · rw [e, ← mul_assoc, mul_one_div_cancel hζ.ne', one_mul,
      Real.rpow_logb two_pos (by norm_num) (by linarith)]

/-- the note's metric ranks menus by what the outcomes add to the count.

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`, `hM`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`; `M.Ok`
* `hL`: `L.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent (implicit), with `hζ`: positive
* `w`, `t`: the volumes and the discount factors (implicit), with `hw`: positive, `ht`: positive and
  at most 1
* `M`, `L`: the menus (implicit), with `hM`, `hL`: their options are probability laws

The result is the equivalence. -/
theorem note_rank [Fintype Ω] {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok) :
    noteMetric ζ Ω w t M ≤ noteMetric ζ Ω w t L ↔
      ∑ y, w y ^ (1 - ζ) * (t y * M.reach y) ^ ζ ≤ ∑ y, w y ^ (1 - ζ) * (t y * L.reach y) ^ ζ := by
  refine (channels_le_iff hζ (fun y => (hw y).le) (fun y => (ht y).1.le) (fun y => (hw y).le)
    (fun y => (ht y).1.le) hM hL).trans ?_
  rw [goalCount_step ζ w (fun y => (ht y).1.le) hM, goalCount_step ζ w (fun y => (ht y).1.le) hL,
    add_le_add_iff_left]

/-- **every strictly increasing function of the note's metric meets the three axioms**, for every
`ζ > 0`.

* `hζ`, `hf`: `0 < ζ`; `StrictMonoOn f (Set.Ioi 0)`
* `h`: `∀ (Ω : Type) [inst : Fintype Ω] (w t : Ω → ℝ) (M : Pool.Menu Ω), (∀ (y : Ω), 0 < w y) → (∀
  (y : Ω), 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = f (Pool.noteMetric ζ Ω w t M)`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `X`: the metric (implicit)
* `f`: the function (implicit), with `hf`: strictly increasing on the positive numbers, `h`: it
  gives the metric

The result is the three axioms. -/
theorem menuList_holds {ζ : ℝ} (hζ : 0 < ζ) {X : MenuMetric} {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    (h : ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (M : Menu Ω), (∀ y, 0 < w y) →
      (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = f (noteMetric ζ Ω w t M)) :
    AxiomOutcomeSum X ∧ AxiomCommonDelay X ∧ AxiomSplitParts X := by
  refine ⟨⟨fun x => f (1 / ζ * Real.logb 2 (1 + x)), fun v c => v ^ (1 - ζ) * c ^ ζ, ?_,
    fun v hv => noteTerm_ok hζ hv, fun Ω _ w t M hw ht hM => ?_⟩, ?_, ?_⟩
  · intro a (ha : 0 < a) b _ hab
    have p : 0 < 1 / ζ := one_div_pos.2 hζ
    have p1 : 0 < Real.logb 2 (1 + a) := Real.logb_pos one_lt_two (by linarith)
    have p2 : Real.logb 2 (1 + a) < Real.logb 2 (1 + b) :=
      Real.logb_lt_logb one_lt_two (by linarith) (by linarith)
    exact hf (Set.mem_Ioi.2 (mul_pos p p1)) (Set.mem_Ioi.2 (mul_pos p (p1.trans p2)))
      (mul_lt_mul_of_pos_left p2 p)
  · rw [h Ω w t M hw ht hM]
    show f (1 / ζ * Real.logb 2 _) = _
    rw [goalCount_step ζ w (fun y => (ht y).1.le) hM]
  · intro Ω _ w t d M L hw ht hd hd' hM hL
    have ht' : ∀ y, 0 < d * t y ∧ d * t y ≤ 1 := fun y =>
      ⟨mul_pos hd (ht y).1, mul_at_most_one hd' (ht y).1.le (ht y).2⟩
    have s : ∀ {N : Menu Ω}, N.Ok → ∑ y, w y ^ (1 - ζ) * (d * t y * N.reach y) ^ ζ =
        d ^ ζ * ∑ y, w y ^ (1 - ζ) * (t y * N.reach y) ^ ζ := fun {N} hN => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_assoc d, Real.mul_rpow hd.le (mul_nonneg (ht y).1.le (Menu.reach_nonneg hN y))]
      ring
    rw [h Ω w t M hw ht hM, h Ω w t L hw ht hL, h Ω w _ M hw ht' hM, h Ω w _ L hw ht' hL,
      hf.le_iff_le (Set.mem_Ioi.2 (note_facts hζ hw ht hM).2.1)
        (Set.mem_Ioi.2 (note_facts hζ hw ht hL).2.1),
      hf.le_iff_le (Set.mem_Ioi.2 (note_facts hζ hw ht' hM).2.1)
        (Set.mem_Ioi.2 (note_facts hζ hw ht' hL).2.1),
      note_rank hζ hw ht hM hL, note_rank hζ hw ht' hM hL, s hM, s hL]
    exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hd ζ)).symm
  · intro Ω Ω' _ _ κ g w t M hκ hg hpos hw ht hM
    have hw' : ∀ z, 0 < through κ w z := fun z =>
      (mul_pos (hw (g z)) (hpos z)).trans_eq (split_sum hg w z).symm
    rw [h Ω' _ _ _ hw' (fun z => ht (g z)) (hM.garble hκ.1 hκ.2), h Ω w t M hw ht hM]
    exact congrArg f (note_split hζ Ω Ω' κ g w t M hκ hg hw ht hM)

/-- **the ranking tells the exponent**: no metric is a strictly increasing function of the note's
metrics for two different exponents.

* `hζ`, `hlt`, `hf`, `hf'`: `0 < ζ`; `ζ < ζ'`; `StrictMonoOn f (Set.Ioi 0)`; `StrictMonoOn f'
  (Set.Ioi 0)`
* `h`: `∀ (Ω : Type) [inst : Fintype Ω] (w t : Ω → ℝ) (M : Pool.Menu Ω), (∀ (y : Ω), 0 < w y) → (∀
  (y : Ω), 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = f (Pool.noteMetric ζ Ω w t M)`
* `h'`: `∀ (Ω : Type) [inst : Fintype Ω] (w t : Ω → ℝ) (M : Pool.Menu Ω), (∀ (y : Ω), 0 < w y) → (∀
  (y : Ω), 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = f' (Pool.noteMetric ζ' Ω w t M)`
* `ζ`, `ζ'`: the exponents (implicit), with `hζ`: positive, `hlt`: `ζ < ζ'`
* `X`: the metric (implicit)
* `f`, `f'`: the functions (implicit), with `hf`, `hf'`: strictly increasing on the positive
  numbers, `h`, `h'`: they give the metric

The result is a contradiction. -/
theorem rank_tells_exponent {ζ ζ' : ℝ} (hζ : 0 < ζ) (hlt : ζ < ζ') {X : MenuMetric}
    {f f' : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ioi 0)) (hf' : StrictMonoOn f' (Set.Ioi 0))
    (h : ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (M : Menu Ω), (∀ y, 0 < w y) →
      (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = f (noteMetric ζ Ω w t M))
    (h' : ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (M : Menu Ω), (∀ y, 0 < w y) →
      (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = f' (noteMetric ζ' Ω w t M)) : False := by
  have hζ' := hζ.trans hlt
  -- two outcomes with the discount `c`, and one without, for an exponent in between
  set m := (ζ + ζ') / 2 with hm
  have hm0 : 0 < m := by positivity
  set c := (2 : ℝ) ^ (-(1 / m)) with hc
  have c0 : 0 < c := Real.rpow_pos_of_pos two_pos _
  have c1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (neg_nonpos.2 (one_div_pos.2 hm0).le)
  let t : Option Bool → ℝ := fun y => y.elim 1 fun _ => c
  have ht : ∀ y, 0 < t y ∧ t y ≤ 1 := fun y => by cases y <;> simp [t, c0, c1]
  have hw : ∀ _ : Option Bool, (0 : ℝ) < 1 := fun _ => one_pos
  obtain ⟨o1, r1, n1⟩ := pickFrom_facts (some : Bool → Option Bool)
  obtain ⟨o2, r2, n2⟩ := pickFrom_facts (fun _ : Unit => (none : Option Bool))
  have s1 : ∀ {z : ℝ}, 0 < z → ∑ y, (1 : ℝ) ^ (1 - z) * (t y * (pickFrom some).reach y) ^ z =
      2 * c ^ z := fun {z} hz => by
    rw [Fintype.sum_option, n1 none (fun b => (Option.some_ne_none b).symm), Fintype.sum_bool, r1,
      r1, mul_zero, Real.zero_rpow hz.ne']
    simp only [t, Option.elim, Real.one_rpow, one_mul, mul_one, zero_add]
    ring
  have s2 : ∀ {z : ℝ}, 0 < z → ∑ y, (1 : ℝ) ^ (1 - z) *
      (t y * (pickFrom fun _ : Unit => (none : Option Bool)).reach y) ^ z = 1 := fun {z} hz => by
    rw [Fintype.sum_option, r2 (), Fintype.sum_bool, n2 (some true) fun _ => Option.some_ne_none _,
      n2 (some false) fun _ => Option.some_ne_none _, mul_zero, mul_zero, Real.zero_rpow hz.ne']
    simp [t]
  have val : ∀ z : ℝ, 2 * c ^ z = 2 ^ (1 - z / m) := fun z => by
    rw [hc, ← Real.rpow_mul two_pos.le, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
    congr 2
    ring
  have b1 : ¬ 2 * c ^ ζ ≤ 1 := by
    rw [val, not_le]
    exact Real.one_lt_rpow one_lt_two (sub_pos.2 ((div_lt_one hm0).2 (by rw [hm]; linarith)))
  have b2 : 2 * c ^ ζ' ≤ 1 := by
    rw [val]
    exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (sub_nonpos.2 ((one_le_div hm0).2 (by rw [hm]; linarith)))
  have q1 := note_rank hζ hw ht o1 o2
  have q2 := note_rank hζ' hw ht o1 o2
  rw [s1 hζ, s2 hζ] at q1
  rw [s1 hζ', s2 hζ'] at q2
  have x2 := (hf'.le_iff_le (Set.mem_Ioi.2 (note_facts hζ' hw ht o1).2.1)
    (Set.mem_Ioi.2 (note_facts hζ' hw ht o2).2.1)).2 (q2.2 b2)
  rw [← h' _ _ _ _ hw ht o1, ← h' _ _ _ _ hw ht o2, h _ _ _ _ hw ht o1, h _ _ _ _ hw ht o2,
    hf.le_iff_le (Set.mem_Ioi.2 (note_facts hζ hw ht o1).2.1)
      (Set.mem_Ioi.2 (note_facts hζ hw ht o2).2.1)] at x2
  exact b1 (q1.1 x2)

/-- **The three axioms single out the ranking of menus by the note's metric**: a metric meets them
if and only if it is a strictly increasing function of the note's metric, for exactly one `ζ > 0`,
over all sets of outcomes, volumes, discount factors and menus.

* `X`: the metric (implicit)

The result is the equivalence. -/
theorem menuList_iff {X : MenuMetric} :
    (AxiomOutcomeSum X ∧ AxiomCommonDelay X ∧ AxiomSplitParts X) ↔
      ∃! ζ : ℝ, 0 < ζ ∧ ∃ f : ℝ → ℝ, StrictMonoOn f (Set.Ioi 0) ∧
        ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (M : Menu Ω), (∀ y, 0 < w y) →
          (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = f (noteMetric ζ Ω w t M) := by
  constructor
  · rintro ⟨⟨Φ, ψ, hΦ, h0, hX⟩, hD, hS⟩
    obtain ⟨ha, ζ, hζ, form⟩ := contribution_form h0
      (fun v c d hv h1 h2 h3 h4 => delay_mul hD hΦ h0 hX hv h1 h2 h3 h4)
      fun v v' hv hv' => parts_add hS hΦ h0 hX hv hv'
    have hf : StrictMonoOn (fun p => Φ (ψ 1 1 * (2 ^ (ζ * p) - 1))) (Set.Ioi 0) := by
      intro p (hp : 0 < p) q _ hpq
      have h1 : (1 : ℝ) < 2 ^ (ζ * p) := Real.one_lt_rpow one_lt_two (mul_pos hζ hp)
      have h2 : (2 : ℝ) ^ (ζ * p) < 2 ^ (ζ * q) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left hpq hζ)
      exact hΦ (Set.mem_Ioi.2 (mul_pos ha (by linarith))) (Set.mem_Ioi.2 (mul_pos ha (by linarith)))
        (mul_lt_mul_of_pos_left (by linarith) ha)
    have h : ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (M : Menu Ω), (∀ y, 0 < w y) →
        (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok →
          X Ω w t M = Φ (ψ 1 1 * (2 ^ (ζ * noteMetric ζ Ω w t M) - 1)) :=
      fun Ω _ w t M hw ht hM => by
        rw [(note_facts hζ hw ht hM).2.2, add_sub_cancel_left, hX Ω w t M hw ht hM, Finset.mul_sum]
        exact congrArg Φ (Finset.sum_congr rfl fun y _ => form _ _ (hw y)
          (mul_nonneg (ht y).1.le (Menu.reach_nonneg hM y))
          (mul_at_most_one (ht y).2 (Menu.reach_nonneg hM y) (Menu.reach_le_one hM y)))
    refine ⟨ζ, ⟨hζ, _, hf, h⟩, ?_⟩
    rintro ζ' ⟨hζ', f', hf', h'⟩
    rcases lt_trichotomy ζ' ζ with hl | he | hl
    · exact (rank_tells_exponent hζ' hl hf' hf h' h).elim
    · exact he
    · exact (rank_tells_exponent hζ hl hf hf' h h').elim
  · rintro ⟨ζ, ⟨hζ, f, hf, h⟩, -⟩
    exact menuList_holds hζ hf h

/-! ### None of the three can be dropped -/

/-- the greatest discounted chance per volume over the outcomes.

The result is a metric. -/
noncomputable def bestOutcomeMetric : MenuMetric := fun _ _ w t M => ⨆ y, t y * M.reach y / w y

/-- **the greatest chance per volume meets the other two axioms, but not the one on contributions**:
a second sure outcome adds nothing.

The result is the three verdicts. -/
theorem bestOutcome_verdicts : ¬ AxiomOutcomeSum bestOutcomeMetric ∧
    AxiomCommonDelay bestOutcomeMetric ∧ AxiomSplitParts bestOutcomeMetric := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨Φ, ψ, hΦ, h0, hX⟩
    have ha : 0 < ψ 1 1 := (h0 1 one_pos).2.symm.trans_lt
      ((h0 1 one_pos).1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos)
    have e : ∀ {B : Type} [Fintype B] [Nonempty B], Φ ((Fintype.card B : ℝ) * ψ 1 1) = 1 :=
      fun {B _ _} => by
        have h := hX B (fun _ => 1) (fun _ => 1) (pickOne B) (fun _ => one_pos)
          (fun _ => ⟨one_pos, le_rfl⟩) (pickOne_ok B).1
        simp only [(pickOne_ok B).2, mul_one, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul] at h
        rw [← h]
        show (⨆ y, 1 * (pickOne B).reach y / 1) = 1
        simp only [(pickOne_ok B).2, mul_one, div_one, ciSup_const]
    have e1 := (e (B := Unit)).trans (e (B := Bool)).symm
    have := hΦ.injOn (by simpa using ha) (by simpa using ha) e1
    simp only [Fintype.card_unit, Fintype.card_bool, Nat.cast_one, Nat.cast_ofNat, one_mul] at this
    linarith
  · intro Ω _ w t d M L _ _ hd _ _ _
    have s : ∀ N : Menu Ω, bestOutcomeMetric Ω w (fun y => d * t y) N =
        d * bestOutcomeMetric Ω w t N := fun N => by
      show (⨆ y, d * t y * N.reach y / w y) = d * ⨆ y, t y * N.reach y / w y
      rw [Real.mul_iSup_of_nonneg hd.le]
      exact iSup_congr fun y => by rw [mul_assoc, mul_div_assoc]
    rw [s, s]
    exact (mul_le_mul_iff_right₀ hd).symm
  · intro Ω Ω' _ _ κ f w t M hκ hf hpos hw ht hM
    have v : ∀ z, t (f z) * (M.garble κ).reach z / through κ w z =
        t (f z) * M.reach (f z) / w (f z) := fun z => by
      have e : through κ w z = w (f z) * κ (f z) z := split_sum hf w z
      rw [split_reach hκ.1 hf, e, ← mul_assoc, mul_div_mul_right _ _ (hpos z).ne']
    show (⨆ z, t (f z) * (M.garble κ).reach z / through κ w z) = ⨆ y, t y * M.reach y / w y
    rw [iSup_congr v]
    have hs : Function.Surjective f := fun y => by
      by_contra h
      push Not at h
      have h1 := hκ.2 y
      rw [Finset.sum_eq_zero fun z _ => not_not.1 fun hz => h z (hf y z hz)] at h1
      exact zero_ne_one h1
    exact hs.iSup_comp fun y => t y * M.reach y / w y

/-- the counts for `ζ = 1` and for `ζ = 2`, added up.

The result is a metric. -/
noncomputable def twoCounts : MenuMetric := fun Ω _ w t M =>
  2 ^ (1 * noteMetric 1 Ω w t M) + 2 ^ (2 * noteMetric 2 Ω w t M)

/-- **the sum of two counts meets the other two axioms, but not the one on common delays**: a delay
counts more for the count with the greater exponent.

The result is the three verdicts. -/
theorem twoCounts_verdicts : AxiomOutcomeSum twoCounts ∧ ¬ AxiomCommonDelay twoCounts ∧
    AxiomSplitParts twoCounts := by
  have val : ∀ {Ω : Type} [Fintype Ω] {w t : Ω → ℝ} {M : Menu Ω}, (∀ y, 0 < w y) →
      (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → twoCounts Ω w t M =
        2 + ∑ y, (w y ^ (1 - 1 : ℝ) * (t y * M.reach y) ^ (1 : ℝ) +
          w y ^ (1 - 2 : ℝ) * (t y * M.reach y) ^ (2 : ℝ)) := fun {Ω _ w t M} hw ht hM => by
    show (2 : ℝ) ^ (1 * noteMetric 1 Ω w t M) + (2 : ℝ) ^ (2 * noteMetric 2 Ω w t M) = _
    rw [(note_facts one_pos hw ht hM).2.2, (note_facts two_pos hw ht hM).2.2,
      Finset.sum_add_distrib]
    ring
  refine ⟨⟨fun x => 2 + x, fun v c => v ^ (1 - 1 : ℝ) * c ^ (1 : ℝ) + v ^ (1 - 2 : ℝ) * c ^ (2 : ℝ),
    fun a _ b _ hab => ?_, fun v hv => ⟨?_, ?_⟩, fun Ω _ w t M hw ht hM => val hw ht hM⟩, ?_, ?_⟩
  · beta_reduce
    linarith
  · exact (noteTerm_ok one_pos hv).1.add (noteTerm_ok two_pos hv).1
  · beta_reduce
    rw [(noteTerm_ok one_pos hv).2, (noteTerm_ok two_pos hv).2, add_zero]
  · -- two outcomes of volume 4 with the discount 3/4, and one of volume 1 without; the delay 1/2
    intro H
    let w : Option Bool → ℝ := fun y => y.elim 1 fun _ => 4
    let t : Option Bool → ℝ := fun y => y.elim 1 fun _ => 3 / 4
    have hw : ∀ y, 0 < w y := fun y => by cases y <;> simp [w]
    have ht : ∀ y, 0 < t y ∧ t y ≤ 1 := fun y => by cases y <;> norm_num [t]
    have ht' : ∀ y, 0 < 1 / 2 * t y ∧ 1 / 2 * t y ≤ 1 := fun y => by cases y <;> norm_num [t]
    obtain ⟨o1, r1, n1⟩ := pickFrom_facts (some : Bool → Option Bool)
    obtain ⟨o2, r2, n2⟩ := pickFrom_facts (fun _ : Unit => (none : Option Bool))
    have a1 := n1 none fun b => (Option.some_ne_none b).symm
    have a2 := fun b => n2 (some b) fun _ => Option.some_ne_none b
    have h := H _ w t (1 / 2) (pickFrom some) (pickFrom fun _ : Unit => none) hw ht (by norm_num)
      (by norm_num) o1 o2
    rw [val hw ht o1, val hw ht o2, val hw ht' o1, val hw ht' o2] at h
    simp only [Fintype.sum_option, Fintype.sum_bool, r1, r2 (), a1, a2, w, t, Option.elim, sub_self,
      Real.rpow_zero, Real.rpow_one, Real.rpow_two, show (1 - 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one] at h
    norm_num at h
  · intro Ω Ω' _ _ κ f w t M hκ hf _ hw ht hM
    show (2 : ℝ) ^ (1 * noteMetric 1 Ω' _ _ _) + (2 : ℝ) ^ (2 * noteMetric 2 Ω' _ _ _) = _
    rw [note_split one_pos Ω Ω' κ f w t M hκ hf hw ht hM,
      note_split two_pos Ω Ω' κ f w t M hκ hf hw ht hM]
    rfl

/-- the squares of the discounted chances, added up, without the volumes.

The result is a metric. -/
noncomputable def flatSquares : MenuMetric := fun _ _ _ t M => ∑ y, (t y * M.reach y) ^ 2

/-- **the sum of squares without volumes meets the other two axioms, but not the one on divisions by
a lot**: two halves of a sure outcome give `1/4 + 1/4`.

The result is the three verdicts. -/
theorem flatSquares_verdicts : AxiomOutcomeSum flatSquares ∧ AxiomCommonDelay flatSquares ∧
    ¬ AxiomSplitParts flatSquares := by
  refine ⟨⟨fun x => x, fun _ c => c ^ 2, fun a _ b _ hab => hab, fun v _ => ⟨?_, by norm_num⟩,
    fun Ω _ w t M _ _ _ => rfl⟩, ?_, ?_⟩
  · exact fun a ha b _ hab => pow_lt_pow_left₀ hab ha.1 two_ne_zero
  · intro Ω _ w t d M L _ _ hd _ _ _
    have s : ∀ N : Menu Ω, flatSquares Ω w (fun y => d * t y) N =
        d ^ 2 * flatSquares Ω w t N := fun N => by
      show ∑ y, (d * t y * N.reach y) ^ 2 = d ^ 2 * ∑ y, (t y * N.reach y) ^ 2
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [s, s]
    exact (mul_le_mul_iff_right₀ (pow_pos hd 2)).symm
  · intro H
    have hκ : IsChannel fun (_ : Unit) (_ : Bool) => (1 / 2 : ℝ) := ⟨fun _ _ => by norm_num,
      fun _ => by rw [Fintype.sum_bool]; norm_num⟩
    have h := H Unit Bool (fun _ _ => 1 / 2) (fun _ => ()) (fun _ => 1) (fun _ => 1) sureUnit hκ
      (fun _ _ _ => rfl) (fun _ => by norm_num) (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩)
      sureUnit_ok
    have r0 : sureUnit.reach () = 1 := reach_eq_one sureUnit_ok ⟨(), rfl⟩
    simp only [flatSquares, split_reach (f := fun _ => ()) hκ.1 (fun _ _ _ => rfl), r0,
      Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton] at h
    norm_num at h

/-- **None of the three axioms can be dropped**: for each there is a metric that fails it and meets
the other two.

The result is the conjunction of the three statements. -/
theorem menuList_needed :
    (∃ X, ¬ AxiomOutcomeSum X ∧ AxiomCommonDelay X ∧ AxiomSplitParts X) ∧
      (∃ X, AxiomOutcomeSum X ∧ ¬ AxiomCommonDelay X ∧ AxiomSplitParts X) ∧
      ∃ X, AxiomOutcomeSum X ∧ AxiomCommonDelay X ∧ ¬ AxiomSplitParts X :=
  ⟨⟨_, bestOutcome_verdicts⟩, ⟨_, twoCounts_verdicts⟩, _, flatSquares_verdicts⟩

end SafeAgents.Pool
