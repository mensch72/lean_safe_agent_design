import Trial.GoalFree.BitsNeededNoise
import Trial.GoalFree.Guess

/-!
# Power without goals, in bits: the axiom on further plans is needed, and so all six are (trial)

`BitsNeeded.lean` and `BitsNeededNoise.lean` show for five of the six axioms of the list
`BitsAxioms` that they cannot be left out. The last one is `AxiomMorePlans`.

**The metric.** `evenInfo S` is the mutual information between plan and outcome if every plan is
drawn with the same chance, in place of the chances that make it greatest. If the plans are drawn
independently for the parts of a situation, this information adds up over two situations, one after
the other, and it is the mean of the values after a lot that is seen (`info_andThen`, `info_lot`).
The even chances are of this kind (`even_pair`, `even_table`). Noise does not raise the information
for any fixed chances of the plans. But a further plan can lower it: let two plans have the sure
outcome `true` and one the sure outcome `false`. Then `evenInfo` is `(1/3) log₂ (27/4) < 1`, while
the two different plans alone have one bit.

**Main results.** `bits_morePlans_needed`; **`bits_all_needed`**: for each of the six axioms there
is a metric that meets the other five and not this one.

**Status**: proved with the standard axioms only; no `sorry`. Definitions for review: `evenInfo`,
`twoAndOne`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### The information for plans that are drawn independently for the parts -/

open Classical in
/-- **the information adds up over two situations, one after the other**, if the plan for the second
one is drawn independently, with the same chances after each outcome of the first.

* `hS`, `hT`, `hp`, `hq`: `S.Ok`; `T.Ok`; `GoalFree.IsLaw p`; `GoalFree.IsLaw q`
* `p0`, `q0`: `∀ (i : S.menu.Opt), 0 < p i`; `∀ (j : T.menu.Opt), 0 < q j`
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws
* `P`: the chances of the plans for both (implicit)
* `p`, `q`: the chances of the plans for the first and for the second one (implicit), with `hp`,
  `hq`: laws, `p0`, `q0`: all positive
* `h1`, `h2`: what `P`, `p` and `q` have to do with each other, in the form that the proof needs

The result is the equation. -/
theorem info_andThen {S T : Situation} (hS : S.Ok) (hT : T.Ok) {P : (S.andThen T).menu.Opt → ℝ}
    {p : S.menu.Opt → ℝ} {q : T.menu.Opt → ℝ} (hp : IsLaw p) (hq : IsLaw q) (p0 : ∀ i, 0 < p i)
    (q0 : ∀ j, 0 < q j)
    (h1 : ∀ F : S.menu.Opt → ℝ, ∑ k : S.menu.Opt × (S.Out → T.menu.Opt), P k * F k.1
      = ∑ i, p i * F i)
    (h2 : ∀ (y : S.Out) (F : S.menu.Opt → ℝ) (G : T.menu.Opt → ℝ),
      ∑ k : S.menu.Opt × (S.Out → T.menu.Opt), P k * (F k.1 * G (k.2 y))
        = (∑ i, p i * F i) * ∑ j, q j * G j) :
    info (S.andThen T).menu P = info S.menu p + info T.menu q := by
  have e : ∀ y z, play (S.andThen T).menu P (y, z) = play S.menu p y * play T.menu q z :=
    fun y z => h2 y (fun i => S.menu.law i y) fun j => T.menu.law j z
  have hr : ∀ (i : S.menu.Opt) (f : S.Out → T.menu.Opt),
      relEnt ((S.andThen T).menu.law (i, f)) (play (S.andThen T).menu P)
        = relEnt (S.menu.law i) (play S.menu p)
          + ∑ y, S.menu.law i y * relEnt (T.menu.law (f y)) (play T.menu q) := fun i f => by
    refine (Fintype.sum_prod_type _).trans ?_
    rw [relEnt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [e]
    refine (relEnt_scale (hT.menu (f y)).2 (fun _ => play_covers hT.menu hq.1 (q0 (f y)).ne')
      (play_covers hS.menu hp.1 (p0 i).ne' y)).trans (mul_add _ _ _)
  calc info (S.andThen T).menu P
      = ∑ k : S.menu.Opt × (S.Out → T.menu.Opt), (P k * relEnt (S.menu.law k.1) (play S.menu p)
          + ∑ y, P k * (S.menu.law k.1 y * relEnt (T.menu.law (k.2 y)) (play T.menu q))) :=
        Finset.sum_congr rfl fun k _ => by
          rw [show relEnt ((S.andThen T).menu.law k) (play (S.andThen T).menu P) = _ from
            hr k.1 k.2, mul_add, Finset.mul_sum]
    _ = info S.menu p + ∑ y, play S.menu p y * info T.menu q := by
        rw [Finset.sum_add_distrib, h1 fun i => relEnt (S.menu.law i) (play S.menu p),
          Finset.sum_comm]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun y _ => ?_)
        exact h2 y (fun i => S.menu.law i y) fun j => relEnt (T.menu.law j) (play T.menu q)
    _ = _ := by rw [← Finset.sum_mul, (play_law hS.menu hp).2, one_mul]

/-- **after a lot that is seen the information is the mean of its values**, if the plans for the
results of the lot are drawn with given chances for each result.

* `[Fintype C]`: `C` is finite
* `h0`, `hS`, `hp`, `p0`: `∀ (c : C), 0 < γ c`; `∀ (c : C), (S c).Ok`; `∀ (c : C), GoalFree.IsLaw (p
  c)`; `∀ (c : C) (i : (S c).menu.Opt), 0 < p c i`
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: positive
* `S`: the situation after each result (implicit), with `hS`: their laws
* `P`: the chances of the plans for all results (implicit)
* `p`: the chances of the plans after each result (implicit), with `hp`: laws, `p0`: all positive
* `h`: under `P` the plan after the result `c` has the chances `p_c`

The result is the equation. -/
theorem info_lot {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Situation} (h0 : ∀ c, 0 < γ c)
    (hS : ∀ c, (S c).Ok) {P : (lot γ S).menu.Opt → ℝ} {p : ∀ c, (S c).menu.Opt → ℝ}
    (hp : ∀ c, IsLaw (p c)) (p0 : ∀ c i, 0 < p c i)
    (h : ∀ (c : C) (F : (S c).menu.Opt → ℝ),
      ∑ f : (lot γ S).menu.Opt, P f * F (f c) = ∑ i, p c i * F i) :
    info (lot γ S).menu P = ∑ c, γ c * info (S c).menu (p c) := by
  have e : ∀ c y, play (lot γ S).menu P ⟨c, y⟩ = γ c * play (S c).menu (p c) y := fun c y => by
    have h1 := h c fun i => γ c * (S c).menu.law i y
    refine h1.trans ?_
    rw [play, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hr : ∀ f : (lot γ S).menu.Opt, relEnt ((lot γ S).menu.law f) (play (lot γ S).menu P)
      = ∑ c, γ c * relEnt ((S c).menu.law (f c)) (play (S c).menu (p c)) := fun f => by
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun c _ => ?_)
    simp only [e]
    refine (relEnt_scale ((hS c).menu (f c)).2
      (fun _ => play_covers (hS c).menu (hp c).1 (p0 c (f c)).ne') fun hc => hc).trans ?_
    rw [div_self (h0 c).ne', Real.logb_one, zero_add]
  calc info (lot γ S).menu P
      = ∑ c, ∑ f : (lot γ S).menu.Opt,
          P f * (γ c * relEnt ((S c).menu.law (f c)) (play (S c).menu (p c))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => by rw [hr f, Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl fun c _ => by
        rw [h c fun i => γ c * relEnt ((S c).menu.law i) (play (S c).menu (p c)), info,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-! ### Even chances -/

/-- under even chances of all pairs the first entry has even chances.

* `[Fintype I]`, `[Fintype K]`, `[Nonempty K]`: `I` is finite; `K` is finite; `K` is not empty
* `I`, `K`: the possible entries, finitely many and at least one for the second place (implicit)
* `F`: what is averaged

The result is the equation. -/
theorem even_fst {I K : Type} [Fintype I] [Fintype K] [Nonempty K] (F : I → ℝ) :
    ∑ k : I × K, 1 / (Fintype.card (I × K) : ℝ) * F k.1 = ∑ i, 1 / (Fintype.card I : ℝ) * F i := by
  have n : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ∑ _y : K, 1 / (Fintype.card (I × K) : ℝ) * F i = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
    ← one_div_mul_one_div]
  calc _ = (Fintype.card K : ℝ) * (1 / Fintype.card K) * (1 / Fintype.card I * F i) := by ring
    _ = _ := by rw [mul_one_div_cancel n, one_mul]

/-- under even chances of all tables the entry at each place has even chances.

* `[Finite C]`, `[(c : C) → Fintype (O c)]`, `[∀ (c : C), Nonempty (O c)]`, `[Fintype ((c : C) → O
  c)]`: `C` is finite; each `O c` is finite; each `O c` is not empty; `((c : C) → O c)` is finite
* `C`: the places of a table, finitely many (implicit)
* `O`: the possible entries at each place, finitely many and at least one (implicit)
* `c`: the place that is read
* `F`: what is averaged

The result is the equation. -/
theorem even_table {C : Type} [Finite C] {O : C → Type} [∀ c, Fintype (O c)]
    [∀ c, Nonempty (O c)] [Fintype (∀ c, O c)] (c : C) (F : O c → ℝ) :
    ∑ f : ∀ c, O c, 1 / (Fintype.card (∀ c, O c) : ℝ) * F (f c)
      = ∑ i, 1 / (Fintype.card (O c) : ℝ) * F i := by
  classical
  have := Fintype.ofFinite (∀ j : { j // j ≠ c }, O j)
  rw [Fintype.card_congr (Equiv.piSplitAt c O)]
  exact (Fintype.sum_equiv (Equiv.piSplitAt c O) _ (fun z => 1 / (Fintype.card (O c ×
    ∀ j : { j // j ≠ c }, O j) : ℝ) * F z.1) fun f => rfl).trans (even_fst F)

/-- even chances of the pairs of a plan and a table are even chances of the plan, and independent
even chances of the plan and of each entry of the table.

* `[Fintype I]`, `[Finite Y]`, `[Fintype J]`, `[Nonempty J]`, `[Fintype (Y → J)]`: `I` is finite;
  `Y` is finite; `J` is finite; `J` is not empty; `Y → J` is finite
* `I`, `Y`, `J`: the plans, the places of a table and its possible entries, finitely many and at
  least one entry (implicit)
* `y`: the place that is read
* `F`, `G`: what is averaged

The result is the equation. -/
theorem even_pair {I Y J : Type} [Fintype I] [Finite Y] [Fintype J] [Nonempty J]
    [Fintype (Y → J)] (y : Y) (F : I → ℝ) (G : J → ℝ) :
    ∑ k : I × (Y → J), 1 / (Fintype.card (I × (Y → J)) : ℝ) * (F k.1 * G (k.2 y))
      = (∑ i, 1 / (Fintype.card I : ℝ) * F i) * ∑ j, 1 / (Fintype.card J : ℝ) * G j := by
  rw [← even_table (C := Y) (O := fun _ => J) y G, Fintype.sum_prod_type, Finset.sum_mul_sum,
    Fintype.card_prod, Nat.cast_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun f _ => by
    rw [← one_div_mul_one_div]
    ring

/-! ### The metric -/

/-- **The information between plan and outcome if every plan is equally likely**: the mutual
information of `Information.lean` for even chances of the plans. Klyubin's empowerment takes the
chances for which it is greatest.

* `S`: the situation

The result is a real, in bits. -/
noncomputable def evenInfo (S : Situation) : ℝ :=
  info S.menu fun _ => 1 / (Fintype.card S.menu.Opt : ℝ)

/-- it is at most Klyubin's empowerment.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem evenInfo_le_klyubin {S : Situation} (hS : S.Ok) : evenInfo S ≤ klyubin S :=
  info_le_klyubin hS.menu (evenLaw S.menu.Opt)

/-- the information for the free choice between two sure outcomes is one bit.

The result is the equation. -/
theorem evenInfo_freeChoice : evenInfo (freeChoice Bool) = 1 := by
  have e : ∀ y, play (pickOne Bool) (fun _ => 1 / (Fintype.card Bool : ℝ)) y = 1 / 2 := fun y =>
    (mix_pickOne (fun _ => 1 / (Fintype.card Bool : ℝ)) y).trans (by simp)
  have r : ∀ b : Bool, relEnt ((pickOne Bool).law b) (fun _ => 1 / 2) = 1 := fun b => by
    rw [relEnt, Fintype.sum_eq_single b fun y hy => by rw [pickOne_law_ne hy, zero_mul],
      pickOne_law_self, one_mul, one_div_one_div, Real.logb_self_eq_one one_lt_two]
  show ∑ b : Bool, 1 / (Fintype.card Bool : ℝ) * relEnt ((pickOne Bool).law b)
    (play (pickOne Bool) fun _ => 1 / (Fintype.card Bool : ℝ)) = 1
  rw [funext e]
  simp only [r]
  simp

/-- **three plans, two of which have the same sure outcome**: the plans `inl` and `inr true` lead
to `true`, and the plan `inr false` leads to `false`.

The result is a menu on two outcomes. -/
noncomputable def twoAndOne : Menu Bool :=
  ⟨Unit ⊕ Bool, Sum.elim (fun _ => (pickOne Bool).law true) (pickOne Bool).law⟩

/-- the information for these three plans is less than one bit.

The result is the value and the inequality. -/
theorem evenInfo_twoAndOne :
    evenInfo (bare twoAndOne) = 1 / 3 * Real.logb 2 (27 / 4) ∧ evenInfo (bare twoAndOne) < 1 := by
  have c3 : (Fintype.card (Unit ⊕ Bool) : ℝ) = 3 := by norm_num [Fintype.card_sum]
  have pt : play twoAndOne (fun _ => 1 / 3) true = 2 / 3 := by
    show ∑ i : Unit ⊕ Bool, 1 / 3 * twoAndOne.law i true = 2 / 3
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool]
    show (1 : ℝ) / 3 * (pickOne Bool).law true true + (1 / 3 * (pickOne Bool).law true true
      + 1 / 3 * (pickOne Bool).law false true) = 2 / 3
    rw [pickOne_law_self, pickOne_law_ne (show true ≠ false by decide)]
    norm_num
  have pf : play twoAndOne (fun _ => 1 / 3) false = 1 / 3 := by
    show ∑ i : Unit ⊕ Bool, 1 / 3 * twoAndOne.law i false = 1 / 3
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool]
    show (1 : ℝ) / 3 * (pickOne Bool).law true false + (1 / 3 * (pickOne Bool).law true false
      + 1 / 3 * (pickOne Bool).law false false) = 1 / 3
    rw [pickOne_law_self, pickOne_law_ne (show false ≠ true by decide)]
    norm_num
  have r : ∀ (b : Bool) (q : Bool → ℝ), relEnt ((pickOne Bool).law b) q = Real.logb 2 (1 / q b) :=
    fun b q => by
      rw [relEnt, Fintype.sum_eq_single b fun y hy => by rw [pickOne_law_ne hy, zero_mul],
        pickOne_law_self, one_mul]
  have e : evenInfo (bare twoAndOne) = 1 / 3 * Real.logb 2 (27 / 4) := by
    show ∑ i : Unit ⊕ Bool, 1 / (Fintype.card (Unit ⊕ Bool) : ℝ) * relEnt (twoAndOne.law i)
      (play twoAndOne fun _ => 1 / (Fintype.card (Unit ⊕ Bool) : ℝ)) = _
    rw [c3, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_bool]
    show (1 : ℝ) / 3 * relEnt ((pickOne Bool).law true) _
      + (1 / 3 * relEnt ((pickOne Bool).law true) _ + 1 / 3 * relEnt ((pickOne Bool).law false) _)
        = _
    rw [r, r, pt, pf, ← mul_add, ← mul_add, ← Real.logb_mul (by norm_num) (by norm_num),
      ← Real.logb_mul (by norm_num) (by norm_num)]
    norm_num
  refine ⟨e, ?_⟩
  have h : Real.logb 2 (27 / 4) < 3 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
    norm_num
  rw [e]
  linarith

/-- **`AxiomMorePlans` cannot be left out**: the information for equally likely plans meets the
other five axioms and not this one.

The result is the negation of the axiom and the conjunction of the other five. -/
theorem bits_morePlans_needed : ¬ AxiomMorePlans evenInfo ∧ AxiomUnsteered evenInfo ∧
    AxiomOneAfterOther evenInfo ∧ AxiomSeenLotBits evenInfo ∧ AxiomMenuOnly evenInfo ∧
      AxiomOneBit evenInfo := by
  classical
  have hL : twoAndOne.Ok := by
    rintro (i | i)
    exacts [(pickOne_ok Bool).1 true, (pickOne_ok Bool).1 i]
  refine ⟨fun H => ?_, fun S Ω _ κ d hS hκ _ _ => info_garble_le hS.menu (evenLaw S.menu.Opt) hκ,
    fun S T hS hT => ?_, fun C _ γ S h0 h1 hS => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
    evenInfo_freeChoice⟩
  · -- the two different plans alone tell more than the three plans
    have h := H Bool (fun _ => 1) (fun _ => 0) (pickOne Bool) twoAndOne (fun _ => one_pos)
      (fun _ => le_rfl) (pickOne_ok Bool).1 hL (Menu.Sub.within fun i => ⟨Sum.inr i, rfl⟩)
    exact absurd (evenInfo_freeChoice.symm.trans_le h) evenInfo_twoAndOne.2.not_ge
  · exact info_andThen hS hT (evenLaw S.menu.Opt) (evenLaw T.menu.Opt)
      (fun _ => one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
      (fun _ => one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)) (fun F => even_fst F)
      fun y F G => even_pair y F G
  · exact info_lot h0 hS (fun c => evenLaw (S c).menu.Opt)
      (fun c _ => one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)) fun c F =>
        even_table (O := fun c => (S c).menu.Opt) c F

/-- **None of the six axioms of Klyubin's empowerment can be left out.**

The result: for each axiom of the list `BitsAxioms`, in the order of the list, a metric that meets
the other five and not this one. -/
theorem bits_all_needed :
    (∃ X, ¬ AxiomUnsteered X ∧ AxiomMorePlans X ∧ AxiomOneAfterOther X ∧ AxiomSeenLotBits X ∧
        AxiomMenuOnly X ∧ AxiomOneBit X) ∧
      (∃ X, AxiomUnsteered X ∧ ¬ AxiomMorePlans X ∧ AxiomOneAfterOther X ∧ AxiomSeenLotBits X ∧
        AxiomMenuOnly X ∧ AxiomOneBit X) ∧
      (∃ X, AxiomUnsteered X ∧ AxiomMorePlans X ∧ ¬ AxiomOneAfterOther X ∧ AxiomSeenLotBits X ∧
        AxiomMenuOnly X ∧ AxiomOneBit X) ∧
      (∃ X, AxiomUnsteered X ∧ AxiomMorePlans X ∧ AxiomOneAfterOther X ∧ ¬ AxiomSeenLotBits X ∧
        AxiomMenuOnly X ∧ AxiomOneBit X) ∧
      (∃ X, AxiomUnsteered X ∧ AxiomMorePlans X ∧ AxiomOneAfterOther X ∧ AxiomSeenLotBits X ∧
        ¬ AxiomMenuOnly X ∧ AxiomOneBit X) ∧
      ∃ X, AxiomUnsteered X ∧ AxiomMorePlans X ∧ AxiomOneAfterOther X ∧ AxiomSeenLotBits X ∧
        AxiomMenuOnly X ∧ ¬ AxiomOneBit X := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bits_morePlans_needed
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := bits_after_needed
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := bits_seenLot_needed
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := bits_menuOnly_needed
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bits_oneBit_needed
  exact ⟨⟨_, bits_unsteered_needed⟩, ⟨_, b2, b1, b3, b4, b5, b6⟩, ⟨_, c2, c3, c1, c4, c5, c6⟩,
    ⟨_, d2, d3, d4, d1, d5, d6⟩, ⟨_, e2, e3, e4, e5, e1, e6⟩, ⟨_, f2, f3, f4, f5, f6, f1⟩⟩

end GoalFree

end SafeAgents
