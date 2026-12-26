import Trial.GoalFree.AllOrdersBasics

/-!
# A free choice between slots, made from one situation

`S` is a situation, and `G` a finite set of slots with an addition, such as the clock numbers
`0, …, n − 1`. Each slot `s` stands for a plan `i s` of `S`, and `lab s y` is a label that is told
when the plan of the slot `s` has led to the outcome `y`.

**What can be made.** A slot `c` is drawn at random and shown. The human plays the plan of the slot
`M + c`, sees the outcome `y`, and then says the label `v = lab (M + c) y` and one of `N` numbers.
From what was said everybody can read off the set of slots that can have led to `y` with the label
`v`; there are `K(y, v)` of them. The `N` numbers are split into one equal share for each of these
slots. So the human's number tells the slot `M + c`, and with it `M`, and it leaves a free choice
among `N / K(y, v)`. Seen from outside: `M` has been chosen freely, and *after* this a lot that does
not depend on `M` has decided how large a second free choice is.

`MenuAxioms.slots_power` compares the powers of the two:
`log₂ |G| + X(lot of free choices among N / K) ≤ X(S) + log₂ (|V| N)`.
`MenuAxioms.slots_mean` writes this with a mean of the order `−ρ < 0` after a seen lot. There `N`
drops out.

Definition: `slotsAt`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ}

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
/-- **the numbers and how they are read.** For each outcome and label with at least one slot that
can lead there, the `N` numbers are split into equal shares, one for each of these slots.

* `[Fintype G]`, `[AddCommGroup G]`: `G` is finite; `G` is a commutative group
* `hN`: `0 < N`
* `G`, `Y`, `V`: the slots, the outcomes and the labels (implicit)
* `lab`: the label that is told for each slot and outcome
* `E`: the slots that can lead to each outcome and label
* `N`: how many numbers can be told (implicit), with `hN`: at least one
* `m`: how many numbers there are in a share, less 1
* `hm`: `∀ (p : { p // (E p).Nonempty }), (E ↑p).card * (m p + 1) = N`, the shares are equal
* `z₀`: any value, for what cannot happen

The result: there are a reading `g` of the drawn slot, the outcome, the label and the number, and an
answer `a` for each chosen slot `M` and each choice `f` that is to be made afterwards, such that
every pair of a slot and a later choice can be read, and the answer is always read as `M` and the
choice of `f`. -/
theorem exists_slotMaps {G Y V : Type} [Fintype G] [AddCommGroup G] (lab : G → Y → V)
    (E : Y × V → Finset G) {N : ℕ} (hN : 0 < N) (m : {p // (E p).Nonempty} → ℕ)
    (hm : ∀ p, (E p.1).card * (m p + 1) = N) (z₀ : G × Σ p, Fin (m p + 1)) :
    ∃ (g : (Σ _ : G, Y) × (V × Fin N) → G × Σ p, Fin (m p + 1))
      (a : G → (∀ p, Fin (m p + 1)) → (Σ _ : G, Y) → V × Fin N), Function.Surjective g ∧
        ∀ M f c y (h : M + c ∈ E (y, lab (M + c) y)),
          g (⟨c, y⟩, a M f ⟨c, y⟩) = (M, ⟨⟨(y, lab (M + c) y), ⟨_, h⟩⟩, f ⟨_, ⟨_, h⟩⟩⟩) := by
  have hσ : ∀ p : {p // (E p).Nonempty}, ∃ _ : Fin N ≃ {s // s ∈ E p.1} × Fin (m p + 1), True :=
    fun p => ⟨Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hm p]), trivial⟩
  choose σ _ using hσ
  refine ⟨fun w => if h : (E (w.1.2, w.2.1)).Nonempty then
      ((σ ⟨_, h⟩ w.2.2).1.1 - w.1.1, ⟨⟨_, h⟩, (σ ⟨_, h⟩ w.2.2).2⟩) else z₀,
    fun M f w => (lab (M + w.1) w.2, if h : M + w.1 ∈ E (w.2, lab (M + w.1) w.2) then
      (σ ⟨_, ⟨_, h⟩⟩).symm (⟨M + w.1, h⟩, f ⟨_, ⟨_, h⟩⟩) else ⟨0, hN⟩), ?_, ?_⟩
  · rintro ⟨M, ⟨⟨⟨y, v⟩, h⟩, r⟩⟩
    obtain ⟨s, hs⟩ := id h
    refine ⟨(⟨s - M, y⟩, (v, (σ ⟨(y, v), h⟩).symm (⟨s, hs⟩, r))), ?_⟩
    simp only [h, dite_true, Equiv.apply_symm_apply, sub_sub_cancel]
  · intro M f c y h
    have h' : (E (y, lab (M + c) y)).Nonempty := ⟨_, h⟩
    simp only [h, h', dite_true, Equiv.apply_symm_apply, add_sub_cancel_right]

open Classical in
/-- **a free choice between slots, and then a free choice of a size that a lot decides, can be made
from one situation and a free choice among labels and numbers.**

* `[Fintype G]`, `[AddCommGroup G]`, `[Fintype V]`: `G` is finite; `G` is a commutative group; `V`
  is finite
* `hX`, `hS`: `GoalFree.MenuAxioms X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `S`: the situation (implicit), with `hS`: its laws
* `G`, `V`: the slots and the labels (implicit)
* `i`: the plan that each slot stands for
* `lab`: the label that is told for each slot and outcome
* `N`: how many numbers can be told (implicit)
* `hN`: `0 < N`
* `m`: how many numbers are left for each outcome and label, less 1
* `hm`: `∀ (p : { p // (GoalFree.slotsAt i lab p).Nonempty }), (GoalFree.slotsAt i lab ↑p).card *
  (m p + 1) = N`, the numbers are split into equal shares for the slots that can lead there

The result is the inequality between the powers, in bits. -/
theorem MenuAxioms.slots_power (hX : MenuAxioms X) {S : Situation} (hS : S.Ok) {G V : Type}
    [Fintype G] [AddCommGroup G] [Fintype V] (i : G → S.menu.Opt) (lab : G → S.Out → V) {N : ℕ}
    (hN : 0 < N) (m : {p // (slotsAt i lab p).Nonempty} → ℕ)
    (hm : ∀ p, (slotsAt i lab p.1).card * (m p + 1) = N) :
    Real.logb 2 (Fintype.card G) + X (lot (fun p : {p // (slotsAt i lab p).Nonempty} =>
      1 / (Fintype.card G : ℝ) * ∑ s ∈ slotsAt i lab p.1, S.menu.law (i s) p.1.1)
        fun p => freeChoice (Fin (m p + 1)))
      ≤ X S + Real.logb 2 (Fintype.card V * N) := by
  have n0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have c0 : (0 : ℝ) < 1 / Fintype.card G := one_div_pos.2 n0
  obtain ⟨y₀⟩ := nonempty_out hS.menu
  have : Nonempty V := ⟨lab 0 y₀⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨q, hq⟩ : ∃ q : {p // (slotsAt i lab p).Nonempty} → ℝ, q = fun p =>
    1 / (Fintype.card G : ℝ) * ∑ s ∈ slotsAt i lab p.1, S.menu.law (i s) p.1.1 := ⟨_, rfl⟩
  rw [← hq]
  -- the means over the outcomes and labels
  have sumP : ∀ Ψ : S.Out × V → ℝ, ∑ p, q p * Ψ p.1
      = ∑ s, 1 / (Fintype.card G : ℝ) * ∑ y, S.menu.law (i s) y * Ψ (y, lab s y) := fun Ψ => by
    rw [hq, sum_slots_subtype i lab _ Ψ, ← Finset.mul_sum,
      ← sum_slotsAt i lab Ψ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => mul_assoc _ _ _
  have q0 : ∀ p, 0 < q p := hq ▸ (slots_law hS i lab).1
  have q1 : ∑ p, q p = 1 := hq ▸ (slots_law hS i lab).2
  have g1 : ∑ _ : G, 1 / (Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel n0.ne']
  -- the two situations
  have okL : (lot q fun p => freeChoice (Fin (m p + 1))).Ok :=
    ok_lot q0 q1 fun p => ok_freeChoice (Fin (m p + 1))
  have okG : (lot (fun _ : G => 1 / (Fintype.card G : ℝ)) fun _ => S).Ok :=
    ok_lot (fun _ => c0) g1 fun _ => hS
  have okT := (ok_freeChoice G).andThen okL
  have okS := okG.andThen (ok_freeChoice (V × Fin N))
  obtain ⟨z₀⟩ := nonempty_out okT.menu
  obtain ⟨g, a, hg, hga⟩ := exists_slotMaps lab (slotsAt i lab) hN m hm z₀
  have hl : ∀ (M : G) (f : G → ∀ p, Fin (m p + 1)) (F : G × (Σ p, Fin (m p + 1)) → ℝ),
      ∑ y, (pickOne G).law M y * ∑ y', (lot q fun p => freeChoice (Fin (m p + 1))).menu.law (f y) y'
          * F (y, y')
        = ∑ w : Σ _ : G, S.Out, (lot (fun _ : G => 1 / (Fintype.card G : ℝ)) fun _ => S).menu.law
          (fun c => i (M + c)) w * ∑ w', (pickOne (V × Fin N)).law (a M (f M) w) w'
            * F (g (w, w')) := fun M f F => by
    simp only [sum_pickOne]
    refine (sum_lot q (fun p => freeChoice (Fin (m p + 1))) (f M) fun y' => F (M, y')).trans
      (Eq.trans ?_ (sum_lot _ (fun _ : G => S) (fun c => i (M + c)) fun w =>
        F (g (w, a M (f M) w))).symm)
    have e : ∀ p, ∑ r, (freeChoice (Fin (m p + 1))).menu.law (f M p) r * F (M, ⟨p, r⟩)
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
    · have hs : M + c ∈ slotsAt i lab (y, lab (M + c) y) := mem_slotsAt.2 ⟨rfl, hz⟩
      rw [hga M (f M) c y hs, dite_eq_left ⟨_, hs⟩]
  have key := hX.le_of_map okS okT (g := g) hg
    fun (j : G × (G → ∀ p, Fin (m p + 1))) => ⟨(fun c => i (j.1 + c), a j.1 (j.2 j.1)), fun F =>
      (sum_andThen (freeChoice G) (lot q fun p => freeChoice (Fin (m p + 1))) j F).trans
        ((hl j.1 j.2 F).trans (sum_andThen (lot (fun _ : G => 1 / (Fintype.card G : ℝ)) fun _ => S)
          (freeChoice (V × Fin N)) (fun c => i (j.1 + c), a j.1 (j.2 j.1)) fun w =>
            F (g w)).symm)⟩
  rw [hX.oneAfterOther _ _ (ok_freeChoice G) okL, hX.oneAfterOther _ _ okG
    (ok_freeChoice (V × Fin N)), lot_same hX.toAxiomsShared (fun _ => c0) g1 (fun _ => hS)
    fun _ => rfl, hX.freeChoice_eq, hX.freeChoice_eq, Fintype.card_prod, Fintype.card_fin] at key
  push_cast at key
  exact key

/-- **the same with a mean of negative order after a seen lot**: `2^(−ρ X)` is at most
`|V|^ρ ∑ q (K / |G|)^ρ`, over the outcomes and labels, with the chance `q` of each pair for a random
slot and the number `K` of the slots that can lead there.

* `[Fintype G]`, `[AddCommGroup G]`, `[Fintype V]`: `G` is finite; `G` is a commutative group; `V`
  is finite
* `hX`, `h0`, `hr`, `hS`: `GoalFree.MenuAxioms X`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ) X`;
  `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `hr`: after a seen lot it
  takes the mean of order `−ρ`
* `ρ`: the number (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `G`, `V`: the slots and the labels (implicit)
* `i`: the plan that each slot stands for
* `lab`: the label that is told for each slot and outcome

The result is the inequality. -/
theorem MenuAxioms.slots_mean (hX : MenuAxioms X) {ρ : ℝ} (h0 : 0 < ρ)
    (hr : AxiomSeenLotMean (-ρ) X) {S : Situation} (hS : S.Ok) {G V : Type} [Fintype G]
    [AddCommGroup G] [Fintype V] (i : G → S.menu.Opt) (lab : G → S.Out → V) :
    (2 : ℝ) ^ (-ρ * X S) ≤ (Fintype.card V : ℝ) ^ ρ * ∑ p,
      (1 / (Fintype.card G : ℝ) * ∑ s ∈ slotsAt i lab p, S.menu.law (i s) p.1)
        * ((slotsAt i lab p).card / Fintype.card G) ^ ρ := by
  have n0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨y₀⟩ := nonempty_out hS.menu
  have : Nonempty V := ⟨lab 0 y₀⟩
  have v0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨N, hN⟩ : ∃ N, N = (Fintype.card G).factorial := ⟨_, rfl⟩
  have N0 : 0 < N := hN ▸ Nat.factorial_pos _
  have N0' : (0 : ℝ) < N := Nat.cast_pos.2 N0
  have hm : ∀ p : {p // (slotsAt i lab p).Nonempty}, ∃ m : ℕ,
      (slotsAt i lab p.1).card * (m + 1) = N := fun p => by
    obtain ⟨k, hk⟩ : (slotsAt i lab p.1).card ∣ N :=
      hN ▸ Nat.dvd_factorial p.2.card_pos (Finset.card_le_univ _)
    rcases k with _ | k
    · omega
    · exact ⟨k, hk.symm⟩
  choose m hm using hm
  have key := hX.slots_power hS i lab N0 m hm
  obtain ⟨q0, q1⟩ := slots_law hS i lab
  have L := hr _ _ (fun p => freeChoice (Fin (m p + 1))) q0 q1 fun p => ok_freeChoice _
  have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonpos_left key (neg_nonpos.2 h0.le))
  rw [mul_add, mul_add, Real.rpow_add two_pos, Real.rpow_add two_pos,
    two_rpow_mul_logb (mul_pos v0 N0'), two_rpow_mul_logb n0, L] at h1
  have e : ∀ p : {p // (slotsAt i lab p).Nonempty}, (2 : ℝ) ^ (-ρ * X (freeChoice (Fin (m p + 1))))
      = N ^ (-ρ) * ((slotsAt i lab p.1).card : ℝ) ^ ρ := fun p => by
    have k0 : (0 : ℝ) < (slotsAt i lab p.1).card := Nat.cast_pos.2 p.2.card_pos
    have e1 : ((m p + 1 : ℕ) : ℝ) = N / (slotsAt i lab p.1).card := by
      rw [eq_div_iff k0.ne', mul_comm]
      exact_mod_cast hm p
    rw [hX.freeChoice_eq, Fintype.card_fin, e1, two_rpow_mul_logb (div_pos N0' k0),
      Real.div_rpow N0'.le k0.le, Real.rpow_neg k0.le, div_inv_eq_mul]
  simp only [e] at h1
  rw [← sum_slots_subtype i lab _ fun p => ((slotsAt i lab p).card / (Fintype.card G : ℝ)) ^ ρ]
  have vN : (0 : ℝ) < Fintype.card V * N := mul_pos v0 N0'
  calc (2 : ℝ) ^ (-ρ * X S) = 2 ^ (-ρ * X S) * (Fintype.card V * N : ℝ) ^ (-ρ)
        * (Fintype.card V * N : ℝ) ^ ρ := by
        rw [mul_assoc, ← Real.rpow_add vN, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos vN _).le
    _ = _ := by
        rw [Real.mul_rpow v0.le N0'.le, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have Nρ := (Real.rpow_pos_of_pos N0' ρ).ne'
        have Gρ := (Real.rpow_pos_of_pos n0 ρ).ne'
        rw [Real.div_rpow (Nat.cast_nonneg _) n0.le, Real.rpow_neg n0.le, Real.rpow_neg N0'.le]
        field_simp

end GoalFree

end SafeAgents
