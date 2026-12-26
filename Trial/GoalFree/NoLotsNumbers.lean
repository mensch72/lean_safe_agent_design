import Trial.GoalFree.NoLotsBasics

/-!
# Prospects without the axiom on seen lots: the three numbers of a metric

A metric that meets the five axioms `NoLotAxioms` (`NoLotsBasics.lean`) has three numbers `c ≥ 0`,
`χ ≥ 1 + c` and `ρ ≥ 0`: one outcome that comes with the chance `p` after the time `δ` and has the
volume `a` gives the number of options `2^X = p^χ a^(-c) 2^(-ρ δ)`.

* `PointForm`: the metric meets the five axioms and has these numbers.
* **`NoLotAxioms.exists_pointForm`**: every metric that meets them has such numbers. For one outcome
  power is monotone in the chance, the volume and the time (`NoLotAxioms.point_le`) and adds up if
  one outcome comes after another (`NoLotAxioms.point_mul`), so it is linear in the logarithms.
  `χ ≥ 1 + c` holds because the choice between two outcomes, each with the chance 1/2 and the volume
  1/2, is no better than a fair lot whose result is seen, which has power 0.
* **`PointForm.pool`**: over a choice between finitely many outcomes, each with its own chance,
  volume and time, the numbers of options add up.
* `NoLotAxioms.timed_le_equiv`, `NoLotAxioms.timed_equiv`: comparison of two prospects with fixed
  times whose outcomes correspond to each other.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

open Prospect

variable {X : Prospect → ℝ} {A B Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] [Nonempty A] [Nonempty B]
  {q : A → Ω → ℝ} {v d : Ω → ℝ} {q' : B → Ω' → ℝ} {v' d' : Ω' → ℝ}

/-- comparison of two prospects with fixed times whose outcomes correspond to each other.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `B`, `Ω'`, `[Nonempty B]`, `[Fintype Ω']`: the further plans (implicit), at least one; the further
  outcomes (implicit), finitely many
* `q'`, `v'`, `d'`: the chance of each outcome under each plan; the volume and the time of each
  outcome (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `h'`: the further ones make one, too
* `e`: the outcome of the second prospect that corresponds to an outcome of the first one
* `hv`, `hd`: the outcomes of the second prospect have no larger volumes and come no later
* `ha`: each plan of the first prospect does no better than some plan of the second one

The result is the inequality. -/
theorem NoLotAxioms.timed_le_equiv (hX : NoLotAxioms X) (h : TimedOk q v d) (h' : TimedOk q' v' d')
    (e : Ω ≃ Ω') (hv : ∀ y, v' (e y) ≤ v y) (hd : ∀ y, d' (e y) ≤ d y)
    (ha : ∀ a, ∃ b, ∀ y, q a y ≤ q' b (e y)) : X (timed q v d) ≤ X (timed q' v' d') := by
  classical
  have s : ∀ (F : Ω' → ℝ) (y : Ω), ∑ z, (if e y = z then (1 : ℝ) else 0) * F z = F (e y) :=
    fun F y => by simp
  refine hX.timed_le h h' (κ := fun z y => if e y = z then 1 else 0)
    (fun z y => by split_ifs <;> norm_num) (fun z => ?_) (fun y => ?_) (fun z y hz => ?_)
    fun a => ?_
  · have k : ∀ y, (if e y = z then (1 : ℝ) else 0) = if y = e.symm z then 1 else 0 := fun y => by
      simp only [Equiv.eq_symm_apply]
    rw [Finset.sum_congr rfl fun y _ => k y]
    simp
  · refine le_trans (le_of_eq ?_) (hv y)
    rw [← s v' y]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  · have k : e y = z := by
      by_contra hn
      exact hz (ite_eq_right hn)
    exact k ▸ hd y
  · obtain ⟨b, hb⟩ := ha a
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => b, ⟨fun _ => zero_le_one, by simp⟩,
      fun y => ?_⟩
    rw [Fintype.sum_unique, one_mul, s]
    exact hb y

/-- two prospects with fixed times that differ in names only have the same power.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `B`, `Ω'`, `[Nonempty B]`, `[Fintype Ω']`: the further plans (implicit), at least one; the further
  outcomes (implicit), finitely many
* `q'`, `v'`, `d'`: the chance of each outcome under each plan; the volume and the time of each
  outcome (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `h'`: the further ones make one, too
* `e`: the outcome of the second prospect that corresponds to an outcome of the first one
* `hv`, `hd`: the volumes and the times are the same
* `ha`, `hb`: each plan of either prospect does the same as some plan of the other one

The result is the equation. -/
theorem NoLotAxioms.timed_equiv (hX : NoLotAxioms X) (h : TimedOk q v d) (h' : TimedOk q' v' d')
    (e : Ω ≃ Ω') (hv : ∀ y, v' (e y) = v y) (hd : ∀ y, d' (e y) = d y)
    (ha : ∀ a, ∃ b, ∀ y, q a y = q' b (e y)) (hb : ∀ b, ∃ a, ∀ y, q a y = q' b (e y)) :
    X (timed q v d) = X (timed q' v' d') := by
  refine le_antisymm (hX.timed_le_equiv h h' e (fun y => (hv y).le) (fun y => (hd y).le)
    fun a => ?_) (hX.timed_le_equiv h' h e.symm (fun z => ?_) (fun z => ?_) fun b => ?_)
  · obtain ⟨b, hb⟩ := ha a
    exact ⟨b, fun y => (hb y).le⟩
  · rw [← hv, Equiv.apply_symm_apply]
  · rw [← hd, Equiv.apply_symm_apply]
  · obtain ⟨a, ha⟩ := hb b
    exact ⟨a, fun z => by rw [ha, Equiv.apply_symm_apply]⟩

/-! ### One outcome -/

/-- one outcome that comes with the chance `p` after the time `δ` and has the volume `a`.

* `p`, `hp`, `hp'`: the chance (implicit), `0 < p ≤ 1`
* `a`, `ha`: the volume (implicit), positive
* `δ`, `hδ`: the time (implicit), not negative

The result is `Prospect.TimedOk`. -/
theorem timedOk_point {p a δ : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < a) (hδ : 0 ≤ δ) :
    TimedOk (fun (_ : Unit) (_ : Unit) => p) (fun _ => a) fun _ => δ where
  nonneg := fun _ _ => hp.le
  total := fun _ => by simpa using hp'
  vol := fun _ => ha
  delay := fun _ => hδ
  some := ⟨(), (), hp⟩

/-- a single outcome gives no less power if it is surer, smaller and sooner.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `p`, `p'`, `hp`, `hpp`, `hp'`: the two chances (implicit), `0 < p ≤ p' ≤ 1`
* `a`, `a'`, `ha'`, `haa`: the two volumes (implicit), `0 < a' ≤ a`
* `δ`, `δ'`, `hδ'`, `hδδ`: the two times (implicit), `0 ≤ δ' ≤ δ`

The result is the inequality. -/
theorem NoLotAxioms.point_le (hX : NoLotAxioms X) {p a δ p' a' δ' : ℝ} (hp : 0 < p) (hpp : p ≤ p')
    (hp' : p' ≤ 1) (ha' : 0 < a') (haa : a' ≤ a) (hδ' : 0 ≤ δ') (hδδ : δ' ≤ δ) :
    X (point p a δ) ≤ X (point p' a' δ') :=
  hX.timed_le_equiv (timedOk_point hp (hpp.trans hp') (ha'.trans_le haa) (hδ'.trans hδδ))
    (timedOk_point (hp.trans_le hpp) hp' ha' hδ') (Equiv.refl _) (fun _ => haa) (fun _ => hδδ)
    fun _ => ⟨(), fun _ => hpp⟩

/-- the powers of two single outcomes add up if the chances and the volumes multiply and the times
add up.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `p`, `p'`, `hp`, `hp1`, `hp'`, `hp1'`: the two chances (implicit), positive and at most 1
* `a`, `a'`, `ha`, `ha'`: the two volumes (implicit), positive
* `δ`, `δ'`, `hδ`, `hδ'`: the two times (implicit), not negative

The result is the equation. -/
theorem NoLotAxioms.point_mul (hX : NoLotAxioms X) {p a δ p' a' δ' : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hp' : 0 < p') (hp1' : p' ≤ 1) (ha' : 0 < a') (hδ' : 0 ≤ δ') :
    X (point (p * p') (a * a') (δ + δ')) = X (point p a δ) + X (point p' a' δ') := by
  have o := timedOk_point hp hp1 ha hδ
  have o' := timedOk_point hp' hp1' ha' hδ'
  refine Eq.trans ?_ (hX.timed_mul o o')
  exact hX.timed_equiv (timedOk_point (mul_pos hp hp')
    ((mul_le_of_le_one_left hp'.le hp1).trans hp1') (mul_pos ha ha') (add_nonneg hδ hδ'))
    (o.mul o') ⟨fun _ => ((), ()), fun _ => (), fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
    (fun _ => rfl) (fun _ => ⟨((), fun _ => ()), fun _ => rfl⟩) fun _ => ⟨(), fun _ => rfl⟩

/-! ### The numbers of a metric -/

/-- **A metric with its three numbers.** It meets the five axioms, and one outcome that comes with
the chance `p` after the time `δ` and has the volume `a` gives the number of options `2^X = p^χ
a^(-c) 2^(-ρ δ)`.

* `X`: the metric, in bits
* `c`, `χ`, `ρ`: the numbers, which say what more volume, a smaller chance and a wait cost

The result is a proposition, the conjunction of the fields. -/
structure PointForm (X : Prospect → ℝ) (c χ ρ : ℝ) : Prop where
  /-- the five axioms -/
  ax : NoLotAxioms X
  /-- more volume does not raise power -/
  vol : 0 ≤ c
  /-- a smaller chance costs so much that a mere guess does not help -/
  chance : 1 + c ≤ χ
  /-- a longer wait does not raise power -/
  rate : 0 ≤ ρ
  /-- the number of options that one outcome gives -/
  point : ∀ {p a δ : ℝ}, 0 < p → p ≤ 1 → 0 < a → 0 ≤ δ →
    (2 : ℝ) ^ X (point p a δ) = p ^ χ * sureCount c ρ a δ

/-- the choice between two prospects with fixed times is one prospect with fixed times.

* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `B`, `Ω'`, `[Nonempty B]`, `[Fintype Ω']`: the further plans (implicit), at least one; the further
  outcomes (implicit), finitely many
* `q'`, `v'`, `d'`: the chance of each outcome under each plan; the volume and the time of each
  outcome (implicit)

The result is the equation. -/
theorem timed_choice :
    (timed q v d).choice (timed q' v' d') =
      timed (Sum.elim (fun a => Sum.elim (q a) fun _ => 0) fun b => Sum.elim (fun _ => 0) (q' b))
        (Sum.elim v v') (Sum.elim d d') := by
  unfold timed Prospect.choice
  congr 1
  funext i z
  rcases i with a | b <;> rcases z with y | z
  · rfl
  · show (0 : Measure ℝ) = ENNReal.ofReal 0 • _
    rw [ENNReal.ofReal_zero, zero_smul]
  · show (0 : Measure ℝ) = ENNReal.ofReal 0 • _
    rw [ENNReal.ofReal_zero, zero_smul]
  · rfl

omit [Nonempty A] [Nonempty B] in
/-- the chances, volumes and times of the choice between two prospects.

* `A`, `Ω`, `[Fintype Ω]`: the plans (implicit); the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `B`, `Ω'`, `[Fintype Ω']`: the further plans (implicit); the further outcomes (implicit), finitely
  many
* `q'`, `v'`, `d'`: the chance of each outcome under each plan; the volume and the time of each
  outcome (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `h'`: the further ones make one, too

The result is `Prospect.TimedOk`. -/
theorem _root_.SafeAgents.GoalFree.Prospect.TimedOk.choice (h : TimedOk q v d)
    (h' : TimedOk q' v' d') :
    TimedOk (Sum.elim (fun a => Sum.elim (q a) fun _ => 0) fun b => Sum.elim (fun _ => 0) (q' b))
      (Sum.elim v v') (Sum.elim d d') where
  nonneg := by
    rintro (a | b) (y | z)
    exacts [h.nonneg a y, le_rfl, le_rfl, h'.nonneg b z]
  total := by
    rintro (a | b)
    · rw [Fintype.sum_sum_type]
      simpa using h.total a
    · rw [Fintype.sum_sum_type]
      simpa using h'.total b
  vol := by
    rintro (y | z)
    exacts [h.vol y, h'.vol z]
  delay := by
    rintro (y | z)
    exacts [h.delay y, h'.delay z]
  some := by
    obtain ⟨a, y, p⟩ := h.some
    exact ⟨Sum.inl a, Sum.inl y, p⟩

open Classical in
/-- a choice between finitely many outcomes, each with its own chance, volume and time: under the
plan `i` the outcome `i` comes with the chance `p i`, and nothing comes otherwise.

* `ι`, `[Fintype ι]`, `[Nonempty ι]`: the outcomes (implicit), finitely many and at least one
* `p`, `hp`, `hp'`: their chances (implicit), positive and at most 1
* `v`, `hv`: their volumes (implicit), positive
* `t`, `ht`: their times (implicit), not negative

The result is `Prospect.TimedOk`. -/
theorem timedOk_pool {ι : Type} [Fintype ι] [Nonempty ι] {p v t : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hp' : ∀ i, p i ≤ 1) (hv : ∀ i, 0 < v i) (ht : ∀ i, 0 ≤ t i) :
    TimedOk (fun i j => if i = j then p j else 0) v t where
  nonneg := fun i j => by
    split_ifs
    exacts [(hp j).le, le_rfl]
  total := fun i => by simpa using hp' i
  vol := hv
  delay := ht
  some := ⟨Classical.arbitrary ι, Classical.arbitrary ι, by simpa using hp _⟩

open Classical in
/-- **The options of a choice between finitely many outcomes add up.**

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `ι`, `[Finite ι]`, `[Fintype ι]`, `[Nonempty ι]`: the outcomes, finitely many and at least one
* `p`, `v`, `t`: their chances, volumes and times

If the chances are positive and at most 1, the volumes positive and the times not negative, the
result is the equation. -/
theorem PointForm.pool {c χ ρ : ℝ} (h : PointForm X c χ ρ) (ι : Type) [Finite ι] :
    ∀ [Fintype ι] [Nonempty ι] (p v t : ι → ℝ), (∀ i, 0 < p i) → (∀ i, p i ≤ 1) →
      (∀ i, 0 < v i) → (∀ i, 0 ≤ t i) →
      (2 : ℝ) ^ X (timed (fun i j => if i = j then p j else 0) v t) =
        ∑ i, p i ^ χ * sureCount c ρ (v i) (t i) := by
  refine Finite.induction_empty_option (P := fun ι => ∀ [Fintype ι] [Nonempty ι] (p v t : ι → ℝ),
    (∀ i, 0 < p i) → (∀ i, p i ≤ 1) → (∀ i, 0 < v i) → (∀ i, 0 ≤ t i) →
      (2 : ℝ) ^ X (timed (fun i j => if i = j then p j else 0) v t) =
        ∑ i, p i ^ χ * sureCount c ρ (v i) (t i)) ?_ ?_ ?_ ι
  · intro α β e ih _ _ p v t hp hp' hv ht
    let _ := Fintype.ofEquiv β e.symm
    have : Nonempty α := e.nonempty
    have s := ih (fun i => p (e i)) (fun i => v (e i)) (fun i => t (e i)) (fun i => hp (e i))
      (fun i => hp' (e i)) (fun i => hv (e i)) fun i => ht (e i)
    rw [← Fintype.sum_equiv e _ (fun i => p i ^ χ * sureCount c ρ (v i) (t i)) fun _ => rfl, ← s]
    congr 1
    refine (h.ax.timed_equiv (timedOk_pool (fun i => hp (e i)) (fun i => hp' (e i))
      (fun i => hv (e i)) fun i => ht (e i)) (timedOk_pool hp hp' hv ht) e (fun _ => rfl)
      (fun _ => rfl) (fun a => ⟨e a, fun y => ?_⟩) fun b => ⟨e.symm b, fun y => ?_⟩).symm
    · simp only [EmbeddingLike.apply_eq_iff_eq]
    · simp only [Equiv.symm_apply_eq]
  · intro _ hn
    exact (not_nonempty_pempty hn).elim
  · intro α _ ih _ _ p v t hp hp' hv ht
    have o := timedOk_pool hp hp' hv ht
    have o2 := timedOk_point (hp none) (hp' none) (hv none) (ht none)
    have pt := h.point (hp none) (hp' none) (hv none) (ht none)
    rcases isEmpty_or_nonempty α with hα | hα
    · have hu : ∀ x : Option α, x = none := fun x => by
        rcases x with _ | x
        exacts [rfl, hα.elim x]
      rw [Fintype.sum_eq_single none fun x hx => absurd (hu x) hx, ← pt]
      congr 1
      refine (h.ax.timed_equiv o2 o ⟨fun _ => none, fun _ => (), fun _ => rfl,
        fun x => (hu x).symm⟩ (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨none, fun _ => ?_⟩)
        fun b => ⟨(), fun _ => ?_⟩).symm
      · exact (ite_eq_left rfl).symm
      · exact (ite_eq_left (hu b)).symm
    · have o3 := timedOk_pool (fun i : α => hp (some i)) (fun i => hp' (some i))
        (fun i => hv (some i)) fun i => ht (some i)
      have s := ih (fun i => p (some i)) (fun i => v (some i)) (fun i => t (some i))
        (fun i => hp (some i)) (fun i => hp' (some i)) (fun i => hv (some i))
        fun i => ht (some i)
      have add := h.ax.optionsAdd _ _ o3.ok o2.ok
      have so : ∑ i, p i ^ χ * sureCount c ρ (v i) (t i) = p none ^ χ * sureCount c ρ (v none)
          (t none) + ∑ i, p (some i) ^ χ * sureCount c ρ (v (some i)) (t (some i)) := by
        convert Fintype.sum_option fun i => p i ^ χ * sureCount c ρ (v i) (t i)
      rw [so, ← pt, add_comm, ← s]
      refine Eq.trans ?_ add
      rw [timed_choice]
      congr 1
      refine h.ax.timed_equiv o (o3.choice o2) (Equiv.optionEquivSumPUnit α) ?_ ?_ ?_ ?_
      · rintro (_ | y) <;> rfl
      · rintro (_ | y) <;> rfl
      · rintro (_ | i)
        · refine ⟨Sum.inr (), ?_⟩
          rintro (_ | y)
          · exact ite_eq_left rfl
          · exact ite_eq_right (Option.some_ne_none y).symm
        · refine ⟨Sum.inl i, ?_⟩
          rintro (_ | y)
          · exact ite_eq_right (Option.some_ne_none i)
          · simp [Equiv.optionEquivSumPUnit]
      · rintro (i | _)
        · refine ⟨some i, ?_⟩
          rintro (_ | y)
          · exact ite_eq_right (Option.some_ne_none i)
          · simp [Equiv.optionEquivSumPUnit]
        · refine ⟨none, ?_⟩
          rintro (_ | y)
          · exact ite_eq_left rfl
          · exact ite_eq_right (Option.some_ne_none y).symm

/-- **Every metric that meets the five axioms has three such numbers.**

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms

The result has the numbers. -/
theorem NoLotAxioms.exists_pointForm (hX : NoLotAxioms X) : ∃ c χ ρ : ℝ, PointForm X c χ ρ := by
  -- the chance
  have p0 : ∀ x : delays, 0 < (2 : ℝ) ^ (-(x : ℝ)) := fun x => Real.rpow_pos_of_pos two_pos _
  have p1 : ∀ x : delays, (2 : ℝ) ^ (-(x : ℝ)) ≤ 1 := fun x =>
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (mem_Ici.1 x.2))
  obtain ⟨χ, _, hχ⟩ := Steerability.monotone_additive_linear delays
    (ω := fun x => -X (point (2 ^ (-(x : ℝ))) 1 0))
    (fun x y hxy => neg_le_neg (hX.point_le (p0 y) (Real.rpow_le_rpow_of_exponent_le one_le_two
      (neg_le_neg hxy)) (p1 x) one_pos le_rfl le_rfl le_rfl)) fun x y => by
    have := hX.point_mul (p0 x) (p1 x) one_pos le_rfl (p0 y) (p1 y) one_pos (le_refl (0 : ℝ))
    rw [← Real.rpow_add two_pos, mul_one, add_zero, ← neg_add] at this
    show -X (point (2 ^ (-((x : ℝ) + y))) 1 0) = _
    rw [this]
    ring
  -- the volume
  have v0 : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos _
  obtain ⟨c, c0, hc⟩ := Steerability.monotone_additive_linear ⊤
    (ω := fun x => -X (point 1 (2 ^ (x : ℝ)) 0))
    (fun x y hxy => neg_le_neg (hX.point_le one_pos le_rfl le_rfl (v0 x)
      (Real.rpow_le_rpow_of_exponent_le one_le_two hxy) le_rfl le_rfl)) fun x y => by
    have := hX.point_mul one_pos le_rfl (v0 x) le_rfl one_pos le_rfl (v0 y) (le_refl (0 : ℝ))
    rw [← Real.rpow_add two_pos, mul_one, add_zero] at this
    show -X (point 1 (2 ^ ((x : ℝ) + y)) 0) = _
    rw [this]
    ring
  -- the time
  obtain ⟨ρ, r0, hρ⟩ := Steerability.monotone_additive_linear delays
    (ω := fun x => -X (point 1 1 (x : ℝ)))
    (fun x y hxy => neg_le_neg (hX.point_le one_pos le_rfl le_rfl one_pos le_rfl
      (mem_Ici.1 x.2) hxy)) fun x y => by
    have := hX.point_mul one_pos le_rfl one_pos (mem_Ici.1 x.2) one_pos le_rfl one_pos
      (mem_Ici.1 y.2)
    rw [mul_one] at this
    show -X (point 1 1 ((x : ℝ) + y)) = _
    rw [this]
    ring
  have ep : ∀ {p : ℝ}, 0 < p → p ≤ 1 → X (point p 1 0) = χ * Real.logb 2 p := fun {p} hp hp' => by
    have := hχ ⟨-Real.logb 2 p, mem_Ici.2 (neg_nonneg.2 (Real.logb_nonpos one_lt_two hp.le hp'))⟩
    simp only [neg_neg, Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1) hp] at this
    linarith
  have ea : ∀ {a : ℝ}, 0 < a → X (point 1 a 0) = -(c * Real.logb 2 a) := fun {a} ha => by
    have := hc ⟨Real.logb 2 a, trivial⟩
    simp only [Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1) ha] at this
    linarith
  have ed : ∀ {δ : ℝ}, 0 ≤ δ → X (point 1 1 δ) = -(ρ * δ) := fun {δ} hδ => by
    have := hρ ⟨δ, mem_Ici.2 hδ⟩
    simp only at this
    linarith
  have two : ∀ {p a δ : ℝ}, 0 < p → p ≤ 1 → 0 < a → 0 ≤ δ →
      (2 : ℝ) ^ X (point p a δ) = p ^ χ * sureCount c ρ a δ := fun {p a δ} hp hp' ha hδ => by
    have e1 := hX.point_mul hp hp' one_pos le_rfl one_pos le_rfl ha hδ
    have e2 := hX.point_mul one_pos le_rfl ha le_rfl one_pos le_rfl one_pos hδ
    rw [mul_one, one_mul, zero_add] at e1
    rw [mul_one, mul_one, zero_add] at e2
    have k : ∀ {x : ℝ} (y : ℝ), 0 < x → (2 : ℝ) ^ (y * Real.logb 2 x) = x ^ y := fun {x} y hx => by
      rw [mul_comm, Real.rpow_mul two_pos.le,
        Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1) hx]
    rw [e1, e2, ep hp hp', ea ha, ed hδ, Real.rpow_add two_pos, Real.rpow_add two_pos,
      k χ hp, ← neg_mul, k (-c) ha]
    rfl
  -- two outcomes, each with the chance and the volume one half
  have half : (0 : ℝ) < 1 / 2 := one_half_pos
  refine ⟨c, χ, ρ, hX, c0, ?_, r0, two⟩
  have o := timedOk_point half one_half_lt_one.le half (le_refl (0 : ℝ))
  have oT := timedOk_seen (C := Unit ⊕ Unit) (γ := fun _ => (1 / 2 : ℝ)) (fun _ => half) (by simp)
  have add := hX.optionsAdd _ _ o.ok o.ok
  rw [timed_choice] at add
  have le := hX.timed_le_equiv (o.choice o) oT (Equiv.refl _)
    (by rintro (_ | _) <;> exact le_rfl) (by rintro (_ | _) <;> exact le_rfl) fun a => ⟨(), by
      rcases a with _ | _ <;> rintro (_ | _)
      exacts [le_rfl, half.le, half.le, le_rfl]⟩
  rw [hX.seen_eq (C := Unit ⊕ Unit) (γ := fun _ => (1 / 2 : ℝ)) (fun _ => half) (by simp)] at le
  have l2 := Real.rpow_le_rpow_of_exponent_le one_le_two le
  rw [add, Real.rpow_zero] at l2
  have e : (2 : ℝ) ^ X (point (1 / 2) (1 / 2) 0) = (1 / 2) ^ (χ - c) := by
    rw [two half one_half_lt_one.le half le_rfl, sureCount, mul_zero, neg_zero, Real.rpow_zero,
      mul_one, ← Real.rpow_add half, sub_eq_add_neg]
  have l3 : (1 / 2 : ℝ) ^ (χ - c) ≤ (1 / 2) ^ (1 : ℝ) := by
    rw [Real.rpow_one, ← e]
    have l2' : (2 : ℝ) ^ X (point (1 / 2) (1 / 2) 0) + 2 ^ X (point (1 / 2) (1 / 2) 0) ≤ 1 := l2
    linarith
  have := (Real.rpow_le_rpow_left_iff_of_base_lt_one half one_half_lt_one).1 l3
  linarith

end GoalFree

end SafeAgents
