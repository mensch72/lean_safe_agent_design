import Trial.GoalFree.LowPowerUnused

/-!
# A mean of negative order after a seen lot: plans drawn by means of slots

**The idea.** Each of `|G|` slots stands for a plan. Somebody who wants to tell one of `|G|` things,
`M`, sees a random shift `c`, uses the plan of the slot `M + c`, and then says a label for the
outcome and a number. Whoever knows the shift, the outcome, the label and the number can read off
the slot, up to the slots whose plans can lead to this outcome with this label; the number tells
which of them it is, and what else can be told (`exists_slotReads`). So the situation with a further
free choice of a label and a number has at least the power of a free choice of `M`, followed by a
lot over the pairs of an outcome and a label, with a free choice for each pair.

`SureForm.slots_loss` compares the losses of the two. With the chance `q_p` of the pair `p = (y,
v)`, the number `K_p` of its slots, the number `V` of labels and the number `ω_y` of options of `y`
as a sure outcome the bound is `V^ρ ∑_p q_p^(1 − b ρ) (K_p/|G|)^(ρ + b ρ) ω_y^(−ρ)`.

Definition: `slotsAt`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {b s ρ : ℝ}

open Classical in
/-- the slots whose plan can lead to a given outcome with a given label.

* `S`: the situation (implicit)
* `G`: the slots, finitely many (implicit)
* `V`: the labels (implicit)
* `[Fintype G]`: `G` is finite
* `i`: the plan that each slot stands for
* `lab`: the label that is told for each slot and outcome
* `p`: the outcome and the label

The result is a finite set of slots. -/
noncomputable def slotsAt {S : Situation} {G V : Type} [Fintype G] (i : G → S.menu.Opt)
    (lab : G → S.Out → V) (p : S.Out × V) : Finset G :=
  Finset.univ.filter fun s => lab s p.1 = p.2 ∧ S.menu.law (i s) p.1 ≠ 0

/-- which slots these are.

* `[Fintype G]`: `G` is finite
* `S`: the situation (implicit)
* `G`, `V`: the slots, finitely many, and the labels (implicit)
* `i`: the plan that each slot stands for (implicit)
* `lab`: the label that is told for each slot and outcome (implicit)
* `p`: the outcome and the label (implicit)
* `s`: a slot (implicit)

The result is the equivalence. -/
theorem mem_slotsAt {S : Situation} {G V : Type} [Fintype G] {i : G → S.menu.Opt}
    {lab : G → S.Out → V} {p : S.Out × V} {s : G} :
    s ∈ slotsAt i lab p ↔ lab s p.1 = p.2 ∧ S.menu.law (i s) p.1 ≠ 0 := by
  unfold slotsAt
  simp

/-- for one outcome, adding up over the labels and the slots that can lead there is adding up over
all slots.

* `[Fintype G]`, `[Fintype V]`: `G` is finite; `V` is finite
* `S`: the situation (implicit)
* `G`, `V`: the slots and the labels, finitely many (implicit)
* `i`: the plan that each slot stands for
* `lab`: the label that is told for each slot and outcome
* `y`: the outcome
* `f`: a number for each slot (implicit)
* `hf`: `∀ (s : G), S.menu.law (i s) y = 0 → f s = 0`, it is 0 where the plan of the slot does not
  lead to `y`
* `Ψ`: a number for each label

The result is the equation. -/
theorem sum_slotsAt_one {S : Situation} {G V : Type} [Fintype G] [Fintype V] (i : G → S.menu.Opt)
    (lab : G → S.Out → V) (y : S.Out) {f : G → ℝ} (hf : ∀ s, S.menu.law (i s) y = 0 → f s = 0)
    (Ψ : V → ℝ) : ∑ v, (∑ s ∈ slotsAt i lab (y, v), f s) * Ψ v = ∑ s, f s * Ψ (lab s y) := by
  classical
  have e : ∀ v : V, (∑ s ∈ slotsAt i lab (y, v), f s) * Ψ v
      = ∑ s, if lab s y = v then f s * Ψ v else 0 := fun v => by
    unfold slotsAt
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : lab s y = v
    · by_cases h2 : S.menu.law (i s) y = 0
      · simp [h1, h2, hf s h2]
      · simp [h1, h2]
    · simp [h1]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- adding up over the outcomes and labels and the slots that can lead there is adding up over all
slots and outcomes.

* `[Fintype G]`, `[Fintype V]`: `G` is finite; `V` is finite
* `S`: the situation (implicit)
* `G`, `V`: the slots and the labels, finitely many (implicit)
* `i`: the plan that each slot stands for
* `lab`: the label that is told for each slot and outcome
* `Ψ`: a number for each outcome and label

The result is the equation. -/
theorem sum_slotsAt {S : Situation} {G V : Type} [Fintype G] [Fintype V] (i : G → S.menu.Opt)
    (lab : G → S.Out → V) (Ψ : S.Out × V → ℝ) :
    ∑ p, (∑ s ∈ slotsAt i lab p, S.menu.law (i s) p.1) * Ψ p
      = ∑ s, ∑ y, S.menu.law (i s) y * Ψ (y, lab s y) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ (α := G))]
  exact Finset.sum_congr rfl fun y _ => sum_slotsAt_one i lab y (fun s h => h) fun v => Ψ (y, v)

open Classical in
/-- only pairs of an outcome and a label with a slot that can lead there count.

* `[Fintype G]`, `[Fintype V]`: `G` is finite; `V` is finite
* `S`: the situation (implicit)
* `G`, `V`: the slots and the labels, finitely many (implicit)
* `i`: the plan that each slot stands for
* `lab`: the label that is told for each slot and outcome
* `c`: a factor
* `Ψ`: a number for each outcome and label

The result is the equation of the two sums. -/
theorem sum_slots_subtype {S : Situation} {G V : Type} [Fintype G] [Fintype V]
    (i : G → S.menu.Opt) (lab : G → S.Out → V) (c : ℝ) (Ψ : S.Out × V → ℝ) :
    ∑ p : {p // (slotsAt i lab p).Nonempty},
        (c * ∑ s ∈ slotsAt i lab p.1, S.menu.law (i s) p.1.1) * Ψ p.1
      = ∑ p, (c * ∑ s ∈ slotsAt i lab p, S.menu.law (i s) p.1) * Ψ p := by
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun p => (slotsAt i lab p).Nonempty),
    Finset.sum_subtype (Finset.univ.filter fun p => (slotsAt i lab p).Nonempty)
      (p := fun p => (slotsAt i lab p).Nonempty) (fun p => by simp)]
  intro p _ hp
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  exact hp (by rw [hc, Finset.sum_empty, mul_zero, zero_mul])

open Classical in
/-- for a random slot, the chances of the outcomes and labels are a law, without zeros among those
that a slot can lead to.

* `[Fintype G]`, `[Nonempty G]`, `[Fintype V]`: `G` is finite; `G` is not empty; `V` is finite
* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws
* `G`, `V`: the slots and the labels, finitely many (implicit)
* `i`: the plan that each slot stands for
* `lab`: the label that is told for each slot and outcome

The result is the conjunction of the two properties. -/
theorem slots_law {S : Situation} (hS : S.Ok) {G V : Type} [Fintype G] [Nonempty G] [Fintype V]
    (i : G → S.menu.Opt) (lab : G → S.Out → V) :
    (∀ p : {p // (slotsAt i lab p).Nonempty},
      0 < 1 / (Fintype.card G : ℝ) * ∑ s ∈ slotsAt i lab p.1, S.menu.law (i s) p.1.1) ∧
    ∑ p : {p // (slotsAt i lab p).Nonempty},
      1 / (Fintype.card G : ℝ) * ∑ s ∈ slotsAt i lab p.1, S.menu.law (i s) p.1.1 = 1 := by
  have n0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun p => mul_pos (one_div_pos.2 n0) (Finset.sum_pos (fun s hs => ?_) p.2), ?_⟩
  · exact ((hS.menu (i s)).1 _).lt_of_ne' (mem_slotsAt.1 hs).2
  · have h1 := sum_slots_subtype i lab (1 / (Fintype.card G : ℝ)) fun _ => 1
    have h2 := sum_slotsAt i lab fun _ => 1
    simp only [mul_one, (hS.menu _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
    rw [h1, ← Finset.mul_sum, h2, one_div_mul_cancel n0.ne']

open Classical in
/-- **the numbers and how they are read.** The numbers up to `N` for a pair of an outcome and a
label are the pairs of a slot from the set of this pair and a further number.

* `[Fintype G]`, `[AddCommGroup G]`: `G` is finite; `G` is a commutative group
* `hN`, `hm`: `0 < N`; `∀ p, (E p).card * (m p + 1) = N`
* `G`: the slots, finitely many, with an addition (implicit)
* `Y`: the outcomes (implicit)
* `V`: the labels (implicit)
* `lab`: the label that is told for each slot and outcome
* `E`: for each pair of an outcome and a label a set of slots
* `N`: the number of numbers (implicit), with `hN`: positive
* `m`: for each pair with at least one slot, one less than how much more can be told, with `hm`: the
  numbers are used up

The result: the reading `g`, which gives nothing for a pair without slots, and the numbers `a` to
say; the pair that is read off is the one that occurred; summed over the shifts and the numbers,
each thing to be told is read off as often as the pair has slots; and what was to be told is read
off. -/
theorem exists_slotReads {G Y V : Type} [Fintype G] [AddCommGroup G] (lab : G → Y → V)
    (E : Y × V → Finset G) {N : ℕ} (hN : 0 < N) (m : {p // (E p).Nonempty} → ℕ)
    (hm : ∀ p, (E p.1).card * (m p + 1) = N) :
    ∃ (g : (Σ _ : G, Y) × (V × Fin N) → Option (G × Σ p, Fin (m p + 1)))
      (a : G → (∀ p, Fin (m p + 1)) → (Σ _ : G, Y) → V × Fin N),
        (∀ c y v k w, g (⟨c, y⟩, (v, k)) = some w → w.2.1.1 = (y, v)) ∧
        (∀ (y : Y) (v : V) (F : G × (Σ p, Fin (m p + 1)) → ℝ),
          ∑ c, ∑ k, (g (⟨c, y⟩, (v, k))).elim 0 F = if h : (E (y, v)).Nonempty then
            (E (y, v)).card * ∑ M, ∑ r, F (M, ⟨⟨(y, v), h⟩, r⟩) else 0) ∧
        ∀ M f c y (h : M + c ∈ E (y, lab (M + c) y)),
          g (⟨c, y⟩, a M f ⟨c, y⟩)
            = some (M, ⟨⟨(y, lab (M + c) y), ⟨_, h⟩⟩, f ⟨_, ⟨_, h⟩⟩⟩) := by
  have hσ : ∀ p : {p // (E p).Nonempty}, ∃ _ : Fin N ≃ {s // s ∈ E p.1} × Fin (m p + 1), True :=
    fun p => ⟨Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hm p]), trivial⟩
  choose σ _ using hσ
  refine ⟨fun w => if h : (E (w.1.2, w.2.1)).Nonempty then
      some ((σ ⟨_, h⟩ w.2.2).1.1 - w.1.1, ⟨⟨_, h⟩, (σ ⟨_, h⟩ w.2.2).2⟩) else none,
    fun M f w => (lab (M + w.1) w.2, if h : M + w.1 ∈ E (w.2, lab (M + w.1) w.2) then
      (σ ⟨_, ⟨_, h⟩⟩).symm (⟨M + w.1, h⟩, f ⟨_, ⟨_, h⟩⟩) else ⟨0, hN⟩), ?_, ?_, ?_⟩
  · intro c y v k w hw
    by_cases h : (E (y, v)).Nonempty
    · simp only [h, dite_true, Option.some.injEq] at hw
      rw [← hw]
    · simp only [h, dite_false, reduceCtorEq] at hw
  · intro y v F
    by_cases h : (E (y, v)).Nonempty
    · simp only [h, dite_true, Option.elim_some]
      have e : ∀ c : G, ∑ k, F ((σ ⟨(y, v), h⟩ k).1.1 - c, ⟨⟨(y, v), h⟩, (σ ⟨(y, v), h⟩ k).2⟩)
          = ∑ u : {s // s ∈ E (y, v)}, ∑ r, F (u.1 - c, ⟨⟨(y, v), h⟩, r⟩) := fun c => by
        rw [Equiv.sum_comp (σ ⟨(y, v), h⟩) fun w : {s // s ∈ E (y, v)} × Fin (m ⟨(y, v), h⟩ + 1) =>
          F (w.1.1 - c, ⟨⟨(y, v), h⟩, w.2⟩), Fintype.sum_prod_type]
      rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_comm]
      have e2 : ∀ u : {s // s ∈ E (y, v)}, ∑ c : G, ∑ r, F (u.1 - c, ⟨⟨(y, v), h⟩, r⟩)
          = ∑ M, ∑ r, F (M, ⟨⟨(y, v), h⟩, r⟩) := fun u =>
        Equiv.sum_comp (Equiv.subLeft u.1) fun M => ∑ r, F (M, ⟨⟨(y, v), h⟩, r⟩)
      rw [Finset.sum_congr rfl fun u _ => e2 u, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul]
    · simp only [h, dite_false, Option.elim_none, Finset.sum_const_zero]
  · intro M f c y h
    have h' : (E (y, lab (M + c) y)).Nonempty := ⟨_, h⟩
    simp only [h, h', dite_true, Equiv.apply_symm_apply, add_sub_cancel_right]

/-- a sum over the cases with a property as a sum over all cases.

* `[Fintype ι]`, `[DecidablePred P]`, `[Fintype {p // P p}]`: `ι` is finite; `P` can be decided; the
  cases with the property are finitely many
* `ι`: the cases (implicit)
* `P`: the property
* `f`: the terms

The result is the equation. -/
theorem sum_subtype_dite {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    [Fintype {p // P p}] (f : {p // P p} → ℝ) :
    ∑ p : {p // P p}, f p = ∑ p, if h : P p then f ⟨p, h⟩ else 0 := by
  have e : ∀ p : {p // P p}, f p = (fun q => if h : P q then f ⟨q, h⟩ else 0) p.1 := fun p => by
    simp [p.2]
  rw [Finset.sum_congr rfl fun p _ => e p,
    ← Finset.sum_subtype (Finset.univ.filter P) (by simp) fun q => if h : P q then f ⟨q, h⟩ else 0,
    Finset.sum_filter_of_ne]
  intro p _ hp
  by_contra hc
  exact hp (by simp [hc])

/-- the calculation for one pair of an outcome and a label.

* `q0`, `K0`, `g0`, `N0`, `ω0`, `hv`: `0 < q`; `0 < K`; `0 < g`; `0 < N`; `0 < ω`; `v = K / g / q`
* `b`: the exponent of the volumes (implicit)
* `q`: the chance of the pair (implicit), with `q0`: positive
* `K`, `g`, `N`: how many slots the pair has, how many there are in all, and how many numbers
  (implicit), with `K0`, `g0`, `N0`: positive
* `v`: the factor of the volume (implicit), with `hv`: its value
* `ω`: the number of options of the outcome (implicit), with `ω0`: positive
* `ρ`: the number that fixes the order

The result is the equation. -/
theorem slot_term {q K g N v ω : ℝ} (q0 : 0 < q) (K0 : 0 < K) (g0 : 0 < g)
    (N0 : 0 < N) (ω0 : 0 < ω) (hv : v = K / g / q) (ρ : ℝ) :
    q * (N / K * (v ^ (-b) * ω)) ^ (-ρ)
      = N ^ (-ρ) * g ^ ρ * (q ^ (1 - b * ρ) * (K / g) ^ (ρ + b * ρ) * ω ^ (-ρ)) := by
  have k0 : 0 < K / g := div_pos K0 g0
  have v0 : 0 < v := hv ▸ div_pos k0 q0
  have e1 : N / K = N / g * (K / g)⁻¹ := by field_simp
  rw [e1, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg v0.le _) ω0.le, ← Real.rpow_mul v0.le, neg_mul_neg,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow k0.le, Real.rpow_neg k0.le,
    inv_inv,
    Real.div_rpow N0.le g0.le, Real.rpow_neg g0.le, hv, Real.div_rpow k0.le q0.le,
    Real.rpow_sub q0, Real.rpow_one, Real.rpow_add k0, div_inv_eq_mul]
  ring

open Classical in
/-- **the bound for slots with labels.**

* `[Fintype G]`, `[AddCommGroup G]`, `[Fintype V]`: `G` is finite; `G` is a commutative group; `V`
  is finite
* `h`, `h0`, `hr`, `hp`, `hS`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ)
  X`; `GoalFree.PartialReads X`; `S.Ok`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`, `hp`: what can be made
  from a situation has at most its power, also if some outcomes have no reading
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit)
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `G`: the slots (implicit)
* `V`: the labels (implicit)
* `i`: the plan that each slot stands for
* `lab`: the label that is told for each slot and outcome

The result is the inequality: a sum over the pairs of an outcome and a label. -/
theorem SureForm.slots_loss (h : SureForm X b s) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    (hp : PartialReads X) {S : Situation} (hS : S.Ok) {G V : Type} [Fintype G] [AddCommGroup G]
    [Fintype V] (i : G → S.menu.Opt) (lab : G → S.Out → V) :
    (2 : ℝ) ^ (-ρ * X S) ≤ (Fintype.card V : ℝ) ^ ρ * ∑ p,
      (1 / (Fintype.card G : ℝ) * ∑ t ∈ slotsAt i lab p, S.menu.law (i t) p.1) ^ (1 - b * ρ)
        * ((slotsAt i lab p).card / Fintype.card G) ^ (ρ + b * ρ)
        * sureCount b s (S.vol p.1) (S.delay p.1) ^ (-ρ) := by
  have n0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have c0 : (0 : ℝ) < 1 / Fintype.card G := one_div_pos.2 n0
  obtain ⟨y₀⟩ := nonempty_out hS.menu
  have : Nonempty V := ⟨lab 0 y₀⟩
  have v0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨N, hN⟩ : ∃ N, N = (Fintype.card G).factorial := ⟨_, rfl⟩
  have N0 : 0 < N := hN ▸ Nat.factorial_pos _
  have N0' : (0 : ℝ) < N := Nat.cast_pos.2 N0
  have : Nonempty (Fin N) := ⟨⟨0, N0⟩⟩
  have hm : ∀ p : {p // (slotsAt i lab p).Nonempty}, ∃ m : ℕ,
      (slotsAt i lab p.1).card * (m + 1) = N := fun p => by
    obtain ⟨k, hk⟩ : (slotsAt i lab p.1).card ∣ N :=
      hN ▸ Nat.dvd_factorial p.2.card_pos (Finset.card_le_univ _)
    rcases k with _ | k
    · omega
    · exact ⟨k, hk.symm⟩
  choose m hm using hm
  obtain ⟨q, hq'⟩ : ∃ q : {p // (slotsAt i lab p).Nonempty} → ℝ, q = fun p =>
    1 / (Fintype.card G : ℝ) * ∑ t ∈ slotsAt i lab p.1, S.menu.law (i t) p.1.1 := ⟨_, rfl⟩
  have q0 : ∀ p, 0 < q p := hq' ▸ (slots_law hS i lab).1
  have q1 : ∑ p, q p = 1 := hq' ▸ (slots_law hS i lab).2
  have g1 : ∑ _ : G, 1 / (Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel n0.ne']
  have K0 : ∀ p : {p // (slotsAt i lab p).Nonempty}, (0 : ℝ) < (slotsAt i lab p.1).card := fun p =>
    Nat.cast_pos.2 p.2.card_pos
  obtain ⟨w, hw⟩ : ∃ w : {p // (slotsAt i lab p).Nonempty} → ℝ, w = fun p =>
    ((slotsAt i lab p.1).card : ℝ) / Fintype.card G / q p := ⟨_, rfl⟩
  have w0 : ∀ p, 0 < w p := fun p => by
    rw [hw]
    exact div_pos (div_pos (K0 p) n0) (q0 p)
  -- the two situations
  obtain ⟨L, hL⟩ : ∃ L : {p // (slotsAt i lab p).Nonempty} → Situation, L = fun p =>
    pick (Fin (m p + 1)) (fun _ => w p * S.vol p.1.1) fun _ => S.delay p.1.1 := ⟨_, rfl⟩
  have okp : ∀ p, (L p).Ok := fun p => by
    rw [hL]
    exact ok_pick (fun _ => mul_pos (w0 p) (hS.vol _)) fun _ => hS.delay _
  have okL : (lot q L).Ok := ok_lot q0 q1 okp
  subst hL
  have okG : (lot (fun _ : G => 1 / (Fintype.card G : ℝ)) fun _ => S).Ok :=
    ok_lot (fun _ => c0) g1 fun _ => hS
  have okT := (ok_freeChoice G).andThen okL
  have okS := okG.andThen (ok_freeChoice (V × Fin N))
  obtain ⟨g, a, g1', g2, g3⟩ := exists_slotReads lab (slotsAt i lab) N0 m hm
  have key := (loss_le_iff h0).2 (hp okS okT g ?_ ?_ ?_)
  · -- the numbers
    have fc : ∀ (B : Type) [Fintype B] [Nonempty B],
        (2 : ℝ) ^ (-ρ * X (freeChoice B)) = (Fintype.card B : ℝ) ^ (-ρ) := fun B _ _ => by
      rw [h.freeChoice_eq, two_rpow_mul_logb (Nat.cast_pos.2 Fintype.card_pos)]
    rw [h.shared.oneAfterOther _ _ (ok_freeChoice G) okL, h.shared.oneAfterOther _ _ okG
      (ok_freeChoice (V × Fin N)), lot_same h.shared (fun _ => c0) g1 (fun _ => hS)
      fun _ => rfl, mul_add, mul_add, Real.rpow_add two_pos, Real.rpow_add two_pos, fc, fc,
      hr _ _ _ q0 q1 okp, Fintype.card_prod, Fintype.card_fin] at key
    push_cast at key
    have term : ∀ p : {p // (slotsAt i lab p).Nonempty}, q p * (2 : ℝ) ^ (-ρ
        * X (pick (Fin (m p + 1)) (fun _ => w p * S.vol p.1.1) fun _ => S.delay p.1.1))
        = (N : ℝ) ^ (-ρ) * (Fintype.card G : ℝ) ^ ρ * (q p ^ (1 - b * ρ)
          * ((slotsAt i lab p.1).card / (Fintype.card G : ℝ)) ^ (ρ + b * ρ)
          * sureCount b s (S.vol p.1.1) (S.delay p.1.1) ^ (-ρ)) := fun p => by
      have e1 : ((m p + 1 : ℕ) : ℝ) = N / (slotsAt i lab p.1).card := by
        rw [eq_div_iff (K0 p).ne', mul_comm]
        exact_mod_cast hm p
      rw [two_rpow_neg_mul, h.two_rpow_pick _ _ _ (fun _ => mul_pos (w0 p) (hS.vol _))
        fun _ => hS.delay _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e1,
        sureCount_smul (hS.vol _) (w0 p)]
      exact slot_term (q0 p) (K0 p) n0 N0' (sureCount_pos (hS.vol _) _) (by rw [hw]) ρ
    rw [Finset.sum_congr rfl fun p _ => term p, ← Finset.mul_sum] at key
    have sub : ∑ p : {p // (slotsAt i lab p).Nonempty}, (q p ^ (1 - b * ρ)
          * ((slotsAt i lab p.1).card / (Fintype.card G : ℝ)) ^ (ρ + b * ρ)
          * sureCount b s (S.vol p.1.1) (S.delay p.1.1) ^ (-ρ))
        = ∑ p, (1 / (Fintype.card G : ℝ) * ∑ t ∈ slotsAt i lab p, S.menu.law (i t) p.1)
            ^ (1 - b * ρ) * ((slotsAt i lab p).card / Fintype.card G) ^ (ρ + b * ρ)
          * sureCount b s (S.vol p.1) (S.delay p.1) ^ (-ρ) := by
      rw [sum_subtype_dite fun p => (slotsAt i lab p).Nonempty]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : (slotsAt i lab p).Nonempty
      · rw [dite_eq_left hp, hq']
      · rw [dite_eq_right hp]
        rw [Finset.not_nonempty_iff_eq_empty] at hp
        have := mul_nonneg h.vol h0.le
        rw [hp, Finset.card_empty, Nat.cast_zero, zero_div, Real.zero_rpow (by linarith), mul_zero,
          zero_mul]
    rw [sub] at key
    obtain ⟨tot, htot⟩ : ∃ x : ℝ, x = ∑ p, (1 / (Fintype.card G : ℝ) * ∑ t ∈ slotsAt i lab p,
      S.menu.law (i t) p.1) ^ (1 - b * ρ) * ((slotsAt i lab p).card / Fintype.card G) ^ (ρ + b * ρ)
          * sureCount b s (S.vol p.1) (S.delay p.1) ^ (-ρ) := ⟨_, rfl⟩
    rw [← htot] at key ⊢
    have vN : (0 : ℝ) < Fintype.card V * N := mul_pos v0 N0'
    calc (2 : ℝ) ^ (-ρ * X S) = 2 ^ (-ρ * X S) * (Fintype.card V * N : ℝ) ^ (-ρ)
          * (Fintype.card V * N : ℝ) ^ ρ := by
          rw [mul_assoc, ← Real.rpow_add vN, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right key (Real.rpow_pos_of_pos vN _).le
      _ = _ := by
          have Nρ := (Real.rpow_pos_of_pos N0' ρ).ne'
          have Gρ := (Real.rpow_pos_of_pos n0 ρ).ne'
          rw [Real.mul_rpow v0.le N0'.le, Real.rpow_neg n0.le, Real.rpow_neg N0'.le]
          field_simp
  · -- the volumes
    intro F
    have l : ∑ z : G × (Σ p : {p // (slotsAt i lab p).Nonempty}, Fin (m p + 1)),
        1 * (q z.2.1 * (w z.2.1 * S.vol z.2.1.1.1)) * F z
        = ∑ p : {p // (slotsAt i lab p).Nonempty}, 1 / (Fintype.card G : ℝ) * S.vol p.1.1
          * ((slotsAt i lab p.1).card * ∑ M, ∑ r, F (M, ⟨p, r⟩)) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_sigma]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hw]
      have := (q0 p).ne'
      field_simp
      rfl
    refine l.trans ?_
    rw [sum_subtype_dite fun p => (slotsAt i lab p).Nonempty]
    have r : ∑ z : (Σ _ : G, S.Out) × (V × Fin N), 1 / (Fintype.card G : ℝ) * S.vol z.1.2 * 1
        * (g z).elim 0 F = ∑ y, ∑ v, 1 / (Fintype.card G : ℝ) * S.vol y
          * ∑ c, ∑ k, (g (⟨c, y⟩, (v, k))).elim 0 F := by
      rw [Fintype.sum_prod_type, Fintype.sum_sigma, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [mul_one, ← Finset.mul_sum]
    refine Eq.trans ?_ r.symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
    rw [g2 y v F]
    by_cases hp : (slotsAt i lab (y, v)).Nonempty
    · rw [dite_eq_left hp, dite_eq_left hp]
      rfl
    · rw [dite_eq_right hp, dite_eq_right hp, mul_zero]
  · -- the delays
    rintro ⟨⟨c, y⟩, v, k⟩ z hz
    have e := g1' c y v k z hz
    show S.delay y + 0 ≤ 0 + S.delay z.2.1.1.1
    rw [e, add_zero, zero_add]
  · -- the plans
    intro (j : G × (G → ∀ p, Fin (m p + 1)))
    refine ⟨((fun c => i (j.1 + c)), a j.1 (j.2 j.1)), fun F => ?_⟩
    obtain ⟨M, f⟩ := j
    have sumP : ∀ Ψ : S.Out × V → ℝ, ∑ p, q p * Ψ p.1
        = ∑ t, 1 / (Fintype.card G : ℝ) * ∑ y, S.menu.law (i t) y * Ψ (y, lab t y) := fun Ψ => by
      rw [hq', sum_slots_subtype i lab _ Ψ, ← Finset.mul_sum, ← sum_slotsAt i lab Ψ,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
    refine (sum_andThen (freeChoice G) (lot q fun p => pick (Fin (m p + 1))
      (fun _ => w p * S.vol p.1.1) fun _ => S.delay p.1.1) (M, f) F).trans (Eq.trans ?_
        (sum_andThen (lot (fun _ : G => 1 / (Fintype.card G : ℝ)) fun _ => S)
          (freeChoice (V × Fin N)) (fun c => i (M + c), a M (f M)) fun z => (g z).elim 0 F).symm)
    refine (sum_pickOne M fun y => ∑ y', (lot q fun p => pick (Fin (m p + 1))
      (fun _ => w p * S.vol p.1.1) fun _ => S.delay p.1.1).menu.law (f y) y' * F (y, y')).trans ?_
    refine (sum_lot q (fun p => pick (Fin (m p + 1)) (fun _ => w p * S.vol p.1.1)
      fun _ => S.delay p.1.1) (f M) fun y' => F (M, y')).trans (Eq.trans ?_
        (sum_lot _ (fun _ : G => S) (fun c => i (M + c)) _).symm)
    have e : ∀ p, ∑ r, (pickOne (Fin (m p + 1))).law (f M p) r * F (M, ⟨p, r⟩)
        = F (M, ⟨p, f M p⟩) := fun p => sum_pickOne (f M p) fun r => F (M, ⟨p, r⟩)
    have e' : ∀ p : {p // (slotsAt i lab p).Nonempty}, F (M, ⟨p, f M p⟩)
        = if h : (slotsAt i lab p.1).Nonempty then F (M, ⟨⟨p.1, h⟩, f M ⟨p.1, h⟩⟩) else 0 :=
      fun p => by rw [dite_eq_left p.2]
    refine (Finset.sum_congr rfl fun p _ => congrArg (q p * ·) ((e p).trans (e' p))).trans
      ((sumP fun p => if h : (slotsAt i lab p).Nonempty then F (M, ⟨⟨p, h⟩, f M ⟨p, h⟩⟩)
        else 0).trans ?_)
    rw [← Equiv.sum_comp (Equiv.addLeft M)]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Equiv.coe_addLeft]
    rcases eq_or_ne (S.menu.law (i (M + c)) y) 0 with hz | hz
    · rw [hz, zero_mul, zero_mul]
    · have ht : M + c ∈ slotsAt i lab (y, lab (M + c) y) := mem_slotsAt.2 ⟨rfl, hz⟩
      have r : ∑ y', (freeChoice (V × Fin N)).menu.law (a M (f M) ⟨c, y⟩) y'
          * (g (⟨c, y⟩, y')).elim 0 F = (g (⟨c, y⟩, a M (f M) ⟨c, y⟩)).elim 0 F :=
        sum_pickOne (a M (f M) ⟨c, y⟩) fun y' => (g (⟨c, y⟩, y')).elim 0 F
      rw [dite_eq_left ⟨_, ht⟩]
      refine congrArg _ (Eq.trans ?_ r.symm)
      rw [g3 M (f M) c y ht]
      rfl

end GoalFree

end SafeAgents
