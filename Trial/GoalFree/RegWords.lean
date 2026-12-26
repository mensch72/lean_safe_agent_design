import Trial.GoalFree.RegLots

/-!
# The regularised version: the power of a code (trial, for review)

First part of the lower bound of `RegBelow.lean`. A *code* is a set of words, each of which stands
for a plan, and a decoder that reads a word, or none, off the outcome (as in `BitsBelow.lean`). Here
volumes and delays matter, so the decoder shall read words only off outcomes that are *good* for the
plan of the word: likely compared with the average over the plans, likely compared with the volume,
and not late.

* `exists_goodWords`: if a plan that is drawn at random mostly has a good outcome, there is a code
  with many words, each of which is read correctly with a chance of at least `1 − β`, and only off
  good outcomes (Feinstein's argument).
* `RegForm.words_le`: the power of a menu with such a code. To be told whether the word is read
  correctly adds at most `1 + b` (`told_of`, `RegForm.twoHalves_eq`). With this knowledge the menu
  is a lot between a free choice of a word, where the outcomes of a word become one sure outcome of
  a small volume, and one sure outcome for the rest (`partly_le`).
* `RegForm.le_of_typical`: both together, for one situation.

The comparison with the lot uses no mean after a seen lot, so it is proved for each metric of the
form `SureForm X b ρ` (`SureForm.exists_wordLot`).

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {b ρ : ℝ} {S : Situation}

/-! ### Codes -/

open Classical in
/-- **a menu whose plans mostly have good outcomes has a code with many words.**

* `[Fintype Ω]`: `Ω` is finite
* `hL`, `hp`, `ht`, `h`: `L.Ok`; `GoalFree.IsLaw p`; `0 < t`; `(∑ i, p i * ∑ y, if good i y then 0
  else L.law i y) ≤ ε`
* `hK`: `↑K ≤ t * (β - ε)`
* `hg`: `∀ (i : L.Opt) (y : Ω), good i y → t * GoalFree.play L p y < L.law i y`
* `Ω`: the outcomes, finitely many (implicit)
* `L`: the menu (implicit), with `hL`: probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law
* `t`: the threshold (implicit), with `ht`: positive
* `good`: which outcomes are good for which plan (implicit), with `hg`: such a plan makes the
  outcome more than `t` times as likely as it is on average
* `β`: the chance that a word is read wrongly (implicit)
* `ε`: a chance (implicit), with `h`: the outcome of the drawn plan is not good for it with at most
  this chance
* `K`: the number of the words, with `hK`: at most `t (β − ε)`

The result: there are the words `W`, the plan `c w` for each word, and the decoder `d`, such that
each word is read correctly with a chance of at least `1 − β`, and only off outcomes that are good
for its plan. -/
theorem exists_goodWords {Ω : Type} [Fintype Ω] {L : Menu Ω} (hL : L.Ok) {p : L.Opt → ℝ}
    (hp : IsLaw p) {t β ε : ℝ} (ht : 0 < t) {good : L.Opt → Ω → Prop}
    (hg : ∀ i y, good i y → t * play L p y < L.law i y)
    (h : ∑ i, p i * ∑ y, (if good i y then 0 else L.law i y) ≤ ε) (K : ℕ)
    (hK : (K : ℝ) ≤ t * (β - ε)) :
    ∃ (W : Type) (_ : Fintype W) (c : W → L.Opt) (d : Ω → Option W), Fintype.card W = K ∧
      (∀ w, 1 - β ≤ ∑ y, if d y = some w then L.law (c w) y else 0) ∧
        ∀ w y, d y = some w → good (c w) y := by
  induction K with
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, fun _ => none, by simp, fun w => w.elim,
      fun w => w.elim⟩
  | succ K ih =>
    rw [Nat.cast_succ] at hK
    obtain ⟨W, _, c, d, hW, h1, h2⟩ := ih (by linarith)
    have used : t * ∑ y, (if d y = none then 0 else play L p y) ≤ K := by
      have e : ∀ y, (if d y = none then 0 else play L p y)
          = ∑ w, if d y = some w then play L p y else 0 := fun y => by
        cases hy : d y <;> simp
      calc _ = ∑ w, ∑ y, t * (if d y = some w then play L p y else 0) := by
            rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => Finset.mul_sum _ _ _
        _ ≤ ∑ _w : W, (1 : ℝ) := Finset.sum_le_sum fun w _ => by
            rw [← (hL (c w)).2]
            refine Finset.sum_le_sum fun y _ => ?_
            split_ifs with hy
            · exact (hg _ _ (h2 w y hy)).le
            · rw [mul_zero]
              exact (hL _).1 y
        _ = K := by simp [hW]
    obtain ⟨i, hi⟩ : ∃ i, 1 - β ≤ ∑ y, if d y = none ∧ good i y then L.law i y else 0 := by
      by_contra hc
      push Not at hc
      have a : ∀ i, 1 ≤ (1 - β) + ∑ y, (if d y = none then 0 else L.law i y)
          + ∑ y, (if good i y then 0 else L.law i y) := fun i => by
        have e : ∑ y, L.law i y
            ≤ ∑ y, (if d y = none ∧ good i y then L.law i y else 0)
              + ∑ y, (if d y = none then 0 else L.law i y)
              + ∑ y, (if good i y then 0 else L.law i y) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun y _ => ?_
          have := (hL i).1 y
          by_cases e1 : d y = none <;> by_cases e2 : good i y <;> simp [e1, e2, this]
        rw [(hL i).2] at e
        linarith [hc i]
      have s1 : ∑ i, p i * 1 ≤ ∑ i, p i * ((1 - β) + ∑ y, (if d y = none then 0 else L.law i y)
          + ∑ y, (if good i y then 0 else L.law i y)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a i) (hp.1 i)
      have s2 : ∑ i, p i * ∑ y, (if d y = none then 0 else L.law i y)
          = ∑ y, (if d y = none then 0 else play L p y) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · simp
        · rfl
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul, s2] at s1
      have s3 : t * (β - ε) ≤ t * ∑ y, (if d y = none then 0 else play L p y) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
      linarith
    obtain ⟨d', hd⟩ : ∃ d' : Ω → Option (Option W), ∀ y, d' y
        = if d y = none ∧ good i y then some none else (d y).map some := ⟨_, fun _ => rfl⟩
    have f1 : ∀ y, d' y = some none ↔ d y = none ∧ good i y := fun y => by
      rw [hd]
      split_ifs with hy
      · simp [hy]
      · cases hy' : d y <;> simp_all
    have f2 : ∀ w y, d' y = some (some w) ↔ d y = some w := fun w y => by
      rw [hd]
      split_ifs with hy
      · simp [hy.1]
      · simp
    refine ⟨Option W, inferInstance, fun w => w.elim i c, d', by rw [Fintype.card_option, hW],
      ?_, ?_⟩
    · rintro (_ | w)
      · exact hi.trans_eq (Finset.sum_congr rfl fun y _ =>
          (ite_congr (propext (f1 y)) (fun _ => rfl) fun _ => rfl).symm)
      · exact (h1 w).trans_eq (Finset.sum_congr rfl fun y _ =>
          (ite_congr (propext (f2 w y)) (fun _ => rfl) fun _ => rfl).symm)
    · rintro (_ | w) y hy
      · exact ((f1 y).1 hy).2
      · exact h2 w y ((f2 w y).1 hy)

/-! ### The power of a code -/

/-- a free choice among sure outcomes with small volumes and the same delay.

* `[Fintype W]`, `[Nonempty W]`: `W` is finite; `W` is not empty
* `h`, `a0`, `t0`, `ha`: `GoalFree.RegForm X b ρ`; `∀ (w : W), 0 < a w`; `0 < t`; `∀ (w : W), a w ≤
  1 / t`
* `δ0`: `0 ≤ δ`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `W`: the outcomes, finitely many and at least one (implicit)
* `a`: the volumes (implicit), with `a0`: positive
* `t`: a number (implicit), with `t0`: positive, `ha`: no volume is above `1 / t`
* `δ`: the delay (implicit), with `δ0`: not negative

The result is the inequality. -/
theorem RegForm.le_pick (h : RegForm X b ρ) {W : Type} [Fintype W] [Nonempty W] {a : W → ℝ}
    (a0 : ∀ w, 0 < a w) {t δ : ℝ} (t0 : 0 < t) (ha : ∀ w, a w ≤ 1 / t) (δ0 : 0 ≤ δ) :
    Real.logb 2 (Fintype.card W) + b * Real.logb 2 t - ρ * δ ≤ X (pick W a fun _ => δ) := by
  have n0 : (0 : ℝ) < Fintype.card W := Nat.cast_pos.2 Fintype.card_pos
  have c0 : 0 < sureCount b ρ (1 / t) δ := sureCount_pos (one_div_pos.2 t0) δ
  have e := h.two_rpow_pick W a (fun _ => δ) a0 fun _ => δ0
  have l : Fintype.card W * sureCount b ρ (1 / t) δ ≤ (2 : ℝ) ^ X (pick W a fun _ => δ) := by
    rw [e, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (a0 w) (ha w) (neg_nonpos.2 h.vol))
      (Real.rpow_nonneg two_pos.le _)
  have m := Real.logb_le_logb_of_le one_lt_two (mul_pos n0 c0) l
  rw [Real.logb_rpow two_pos (by norm_num), Real.logb_mul n0.ne' c0.ne',
    logb_sureCount (one_div_pos.2 t0), one_div, Real.logb_inv] at m
  linarith

open Classical in
/-- **a menu with a code, compared with a seen lot between a free choice of a word and one sure
outcome.** This uses no mean after a seen lot.

* `[Fintype W]`, `[Nonempty W]`: `W` is finite; `W` is not empty
* `h`, `hS`, `hL`, `k0`: `GoalFree.SureForm X b ρ`; `S.Ok`; `L.Ok`; `0 < κ`
* `k1`, `δ0`, `hδ`, `hD`: `κ < 1`; `0 ≤ δ`; `∀ (w : W) (y : S.Out), d y = some w → S.delay y ≤ δ`;
  `∀ (y : S.Out), S.delay y ≤ D`
* `hw`: `∀ (w : W), κ ≤ ∑ y, if d y = some w then L.law (c w) y else 0`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form
* `S`: the situation (implicit), with `hS`: its laws
* `L`: the menu on its outcomes (implicit), with `hL`: probability laws
* `W`: the words, finitely many and at least one (implicit)
* `c`: the plan for each word (implicit)
* `d`: the decoder (implicit)
* `κ`: a chance (implicit), with `k0`, `k1`: strictly between 0 and 1, `hw`: each word is read
  correctly with a chance of at least `κ`
* `δ`: a time (implicit), with `δ0`: not negative, `hδ`: words are read only off outcomes that come
  not later
* `D`: a time (implicit), with `hD`: no outcome comes later

The result: there are the volume `a w` for each word, half the volume of its outcomes divided by
`κ`, and the volume `R` of the rest, such that the lot which yields the choice among the words with
the chance `κ` has at most the power of the menu and `1 + b`; the summand `1 + b` pays for the
knowledge whether the word is right. -/
theorem SureForm.exists_wordLot (h : SureForm X b ρ) (hS : S.Ok) {L : Menu S.Out} (hL : L.Ok)
    {W : Type} [Fintype W] [Nonempty W] {c : W → L.Opt} {d : S.Out → Option W} {κ : ℝ}
    (k0 : 0 < κ) (k1 : κ < 1) (hw : ∀ w, κ ≤ ∑ y, if d y = some w then L.law (c w) y else 0)
    {δ D : ℝ} (δ0 : 0 ≤ δ) (hδ : ∀ w y, d y = some w → S.delay y ≤ δ)
    (hD : ∀ y, S.delay y ≤ D) :
    ∃ (a : W → ℝ) (R : ℝ), (∀ w, 0 < a w) ∧
      (∀ w, κ * a w = ∑ y, if d y = some w then S.vol y / 2 else 0) ∧ 0 < R ∧
        (1 - κ) * R ≤ ∑ y, S.vol y ∧ (pick W a fun _ => δ).Ok ∧ (GoalFree.sure R D).Ok ∧
          X ((pick W a fun _ => δ).either κ (GoalFree.sure R D)) ≤ X (S.withMenu L) + (1 + b) := by
  have k2 : 0 < 1 - κ := sub_pos.2 k1
  obtain ⟨y₀⟩ := nonempty_out hS.menu
  have D0 : 0 ≤ D := (hS.delay y₀).trans (hD y₀)
  obtain ⟨G, hG⟩ : ∃ G : W → ℝ, ∀ w, ∑ y, (if d y = some w then L.law (c w) y else 0) = G w :=
    ⟨_, fun _ => rfl⟩
  have G1 : ∀ w, κ ≤ G w := fun w => hG w ▸ hw w
  have G0 : ∀ w, 0 < G w := fun w => k0.trans_le (G1 w)
  -- the part of the chance that is told to be right: exactly `κ` for each word
  obtain ⟨P, hP⟩ : ∃ P : W → S.Out → ℝ, ∀ w y,
      P w y = κ / G w * if d y = some w then L.law (c w) y else 0 := ⟨_, fun _ _ => rfl⟩
  have P0 : ∀ w y, 0 ≤ P w y := fun w y => by
    rw [hP]
    refine mul_nonneg (div_pos k0 (G0 w)).le ?_
    split_ifs
    exacts [(hL _).1 y, le_rfl]
  have P1 : ∀ w y, P w y ≤ L.law (c w) y := fun w y => by
    have r1 : κ / G w ≤ 1 := (div_le_one (G0 w)).2 (G1 w)
    rw [hP]
    split_ifs
    · exact mul_le_of_le_one_left ((hL _).1 y) r1
    · rw [mul_zero]
      exact (hL _).1 y
  have P2 : ∀ w, ∑ y, P w y = κ := fun w => by
    simp only [hP]
    rw [← Finset.mul_sum, hG, div_mul_cancel₀ _ (G0 w).ne']
  obtain ⟨M, hO, hf, ht⟩ : ∃ M : Menu (S.Out × Bool), M.Ok ∧ (forget M).Sub L ∧
      ∀ w, ∃ j, ∀ y, M.law j (y, true) = P w y := by
    refine ⟨⟨W, fun w z => cond z.2 (P w z.1) (L.law (c w) z.1 - P w z.1)⟩, fun (w : W) => ⟨?_, ?_⟩,
      fun (w : W) => ⟨c w, funext fun y => ?_⟩, fun w => ⟨w, fun _ => rfl⟩⟩
    · rintro ⟨y, _ | _⟩
      exacts [sub_nonneg.2 (P1 w y), P0 w y]
    · rw [Fintype.sum_prod_type, ← (hL (c w)).2]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_bool]
      exact add_sub_cancel _ _
    · show L.law (c w) y = ∑ b, cond b (P w y) (L.law (c w) y - P w y)
      rw [Fintype.sum_bool]
      exact (add_sub_cancel _ _).symm
  have told := told_of h.shared S.Out S.vol S.delay M hS.vol hS.delay hO
  rw [h.twoHalves_eq] at told
  have more : X ⟨S.Out, forget M, S.vol, S.delay⟩ ≤ X (S.withMenu L) :=
    h.shared.morePlans S.Out S.vol S.delay _ _ hS.vol hS.delay (ok_forget hO) hL hf.within
  have okT : (⟨S.Out × Bool, M, fun z => S.vol z.1 / 2, fun z => S.delay z.1⟩ : Situation).Ok :=
    ⟨hO, fun z => half_pos (hS.vol z.1), fun z => hS.delay z.1⟩
  obtain ⟨f, f0, f1⟩ : ∃ f : S.Out × Bool → W ⊕ Unit, (∀ y, f (y, false) = Sum.inr ()) ∧
      ∀ y, f (y, true) = (d y).elim (Sum.inr ()) Sum.inl :=
    ⟨fun z => cond z.2 ((d z.1).elim (Sum.inr ()) Sum.inl) (Sum.inr ()), fun _ => rfl, fun _ => rfl⟩
  have m1 : ∀ y v, mergeBy f (y, true) (Sum.inl v) = if d y = some v then 1 else 0 := fun y v => by
    unfold mergeBy
    rw [f1]
    cases d y <;> simp
  have m0 : ∀ y v, mergeBy f (y, false) (Sum.inl v) = 0 := fun y v => by simp [mergeBy, f0]
  have m2 : mergeBy f (y₀, false) (Sum.inr ()) = 1 := by simp [mergeBy, f0]
  -- the volumes of the words and of the rest
  obtain ⟨A, hA⟩ : ∃ A : W ⊕ Unit → ℝ, ∀ u,
      ∑ z : S.Out × Bool, S.vol z.1 / 2 * mergeBy f z u = A u := ⟨_, fun _ => rfl⟩
  have A1 : ∀ w, A (Sum.inl w) = ∑ y, if d y = some w then S.vol y / 2 else 0 := fun w => by
    rw [← hA, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_bool, m0, m1, mul_zero, add_zero, mul_ite, mul_one, mul_zero]
  have A0 : ∀ w, 0 < A (Sum.inl w) := fun w => by
    obtain ⟨y, hy⟩ : ∃ y, d y = some w := by
      by_contra hc
      push Not at hc
      have g := G0 w
      rw [← hG, Finset.sum_eq_zero fun y _ => ite_eq_right (hc y)] at g
      exact lt_irrefl _ g
    rw [A1]
    refine Finset.sum_pos' (fun y _ => ?_) ⟨y, Finset.mem_univ y, ?_⟩
    · split_ifs
      exacts [(half_pos (hS.vol y)).le, le_rfl]
    · rw [ite_eq_left hy]
      exact half_pos (hS.vol y)
  have R0 : 0 < A (Sum.inr ()) := by
    rw [← hA]
    refine Finset.sum_pos' (fun z _ => mul_nonneg (half_pos (hS.vol z.1)).le
      ((mergeBy_channel f).1 z _)) ⟨(y₀, false), Finset.mem_univ _, ?_⟩
    rw [m2, mul_one]
    exact half_pos (hS.vol y₀)
  have R1 : A (Sum.inr ()) ≤ ∑ y, S.vol y := by
    rw [← hA, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun y _ => ?_
    have le : ∀ z, mergeBy f z (Sum.inr ()) ≤ 1 := fun z => by
      unfold mergeBy
      split_ifs
      exacts [le_rfl, zero_le_one]
    have v0 := (half_pos (hS.vol y)).le
    rw [Fintype.sum_bool]
    linarith [mul_le_mul_of_nonneg_left (le (y, true)) v0,
      mul_le_mul_of_nonneg_left (le (y, false)) v0]
  have okP : (pick W (fun w => A (Sum.inl w) / κ) fun _ => δ).Ok :=
    ok_pick (fun w => div_pos (A0 w) k0) fun _ => δ0
  have le1 := either_le h.shared okT okP (c := κ) (a := A (Sum.inr ()) / (1 - κ)) (D := D) k0 k1
    (div_pos R0 k2) D0 f
    (fun w => (mul_div_cancel₀ _ k0.ne').trans (hA (Sum.inl w)).symm)
    (by
      rw [mul_div_cancel₀ _ k2.ne']
      exact (hA (Sum.inr ())).symm)
    (by
      rintro ⟨y, _ | _⟩
      · rw [f0]
        exact hD y
      · rw [f1]
        cases hy : d y with
        | none => exact hD y
        | some w => exact hδ w y hy)
    fun (w : W) => by
      obtain ⟨j, hj⟩ := ht w
      refine ⟨j, fun (v : W) => ?_⟩
      show ∑ z : S.Out × Bool, M.law j z * mergeBy f z (Sum.inl v) = κ * (pickOne W).law w v
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, m0, m1, hj, mul_zero, add_zero]
      by_cases hv : v = w
      · rw [hv, pickOne_law_self, mul_one, ← P2 w]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hP]
        split_ifs <;> simp
      · rw [pickOne_law_ne hv, mul_zero]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [hP]
        by_cases hy : d y = some v
        · have : d y ≠ some w := fun h' => hv (Option.some.inj (hy.symm.trans h'))
          rw [ite_eq_right this, mul_zero, zero_mul]
        · rw [ite_eq_right hy, mul_zero]
  refine ⟨_, A (Sum.inr ()) / (1 - κ), fun w => div_pos (A0 w) k0,
    fun w => (mul_div_cancel₀ _ k0.ne').trans (A1 w), div_pos R0 k2, ?_, okP,
    ok_sure (div_pos R0 k2) D0, ?_⟩
  · rw [mul_div_cancel₀ _ k2.ne']
    exact R1
  · exact le1.trans (told.trans (add_le_add_left more _))

open Classical in
/-- **the power of a menu with a code whose words are read off good outcomes.**

* `[Fintype W]`, `[Nonempty W]`: `W` is finite; `W` is not empty
* `h`, `hS`, `hL`, `b0`: `GoalFree.RegForm X b ρ`; `S.Ok`; `L.Ok`; `0 < β`
* `b1`, `t0`, `δ0`, `hD`: `β ≤ 1 / 2`; `0 < t`; `0 ≤ δ`; `∀ (y : S.Out), S.delay y ≤ D`
* `hw`: `∀ (w : W), 1 - β ≤ ∑ y, if d y = some w then L.law (c w) y else 0`
* `hg`: `∀ (w : W) (y : S.Out), d y = some w → t * S.vol y ≤ L.law (c w) y ∧ S.delay y ≤ δ`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `S`: the situation (implicit), with `hS`: its laws
* `L`: the menu on its outcomes (implicit), with `hL`: probability laws
* `W`: the words, finitely many and at least one (implicit)
* `c`: the plan for each word (implicit)
* `d`: the decoder (implicit)
* `β`: the chance that a word is read wrongly (implicit), with `b0`, `b1`: positive and at most 1/2,
  `hw`: each word is read correctly with a chance of at least `1 − β`
* `t`: a threshold (implicit), with `t0`: positive
* `δ`: a time (implicit), with `δ0`: not negative, `hg`: words are read only off outcomes with at
  least `t` times their volume as chance, and not later than `δ`
* `D`: a time (implicit), with `hD`: no outcome comes later

The result is the inequality; the last summand on the right pays for the knowledge whether the word
is right. -/
theorem RegForm.words_le (h : RegForm X b ρ) (hS : S.Ok) {L : Menu S.Out} (hL : L.Ok) {W : Type}
    [Fintype W] [Nonempty W] {c : W → L.Opt} {d : S.Out → Option W} {β : ℝ} (b0 : 0 < β)
    (b1 : β ≤ 1 / 2) (hw : ∀ w, 1 - β ≤ ∑ y, if d y = some w then L.law (c w) y else 0)
    {t δ D : ℝ} (t0 : 0 < t) (δ0 : 0 ≤ δ)
    (hg : ∀ w y, d y = some w → t * S.vol y ≤ L.law (c w) y ∧ S.delay y ≤ δ)
    (hD : ∀ y, S.delay y ≤ D) :
    (1 - β) * (Real.logb 2 (Fintype.card W) + b * Real.logb 2 t - ρ * δ)
      - β * (b * Real.logb 2 ((∑ y, S.vol y) / β) + ρ * D) ≤ X (S.withMenu L) + (1 + b) := by
  have b2 : 0 < 1 - β := by linarith
  have v0 : 0 ≤ ∑ y, S.vol y := Finset.sum_nonneg fun y _ => (hS.vol y).le
  obtain ⟨a, R, a0, a1, R0, R1, okP, okR, le1⟩ := h.sureForm.exists_wordLot hS hL b2 (by linarith)
    hw δ0 (fun w y hy => (hg w y hy).2) hD
  rw [either_eq h.onList okP okR b2 (by linarith), sub_sub_cancel] at le1
  rw [sub_sub_cancel] at R1
  have a2 : ∀ w, a w ≤ 1 / t := fun w => by
    have e : (1 - β) * a w * (2 * t) ≤ 1 := by
      rw [a1, ← (hL (c w)).2, Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with hy
      · linarith [(hg w y hy).1]
      · rw [zero_mul]
        exact (hL _).1 y
    rw [le_div_iff₀ t0]
    nlinarith [mul_pos (a0 w) t0]
  have le2 := h.le_pick a0 t0 a2 δ0
  have le3 : -(b * Real.logb 2 ((∑ y, S.vol y) / β)) - ρ * D ≤ X (GoalFree.sure R D) := by
    rw [h.sure R0 (show 0 ≤ D from okR.delay ())]
    have := mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two R0
      ((le_div_iff₀' b0).2 R1)) h.vol
    linarith
  have le4 := mul_le_mul_of_nonneg_left le2 b2.le
  have le5 := mul_le_mul_of_nonneg_left le3 b0.le
  linarith

/-! ### Both together -/

open Classical in
/-- **a lower bound of power from good outcomes**, for one situation.

* `h`, `hS`, `hL`, `hp`: `GoalFree.RegForm X b ρ`; `S.Ok`; `L.Ok`; `GoalFree.IsLaw p`
* `h1`, `h2`, `δ0`, `hD`: `0 < t₁`; `0 < t₂`; `0 ≤ δ`; `∀ (y : S.Out), S.delay y ≤ D`
* `b0`, `b1`, `hβ`: `0 < β`; `β ≤ 1 / 2`; `2 ≤ t₁ * β`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `S`: the situation (implicit), with `hS`: its laws
* `L`: a menu on its outcomes (implicit), with `hL`: probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law
* `t₁`, `t₂`: the thresholds for the chance of the outcome under the plan, compared with that on
  average and with the volume (implicit), with `h1`, `h2`: positive
* `δ`: a time (implicit), with `δ0`: not negative
* `D`: a time (implicit), with `hD`: no outcome comes later
* `β`: a chance (implicit), with `b0`, `b1`: positive and at most 1/2, `hβ`: at least `2 / t₁`
* `hbad`: the drawn plan and its outcome miss one of the thresholds, or the outcome comes after `δ`,
  with a chance of at most `β / 2`

The result is the inequality. -/
theorem RegForm.le_of_typical (h : RegForm X b ρ) (hS : S.Ok) {L : Menu S.Out} (hL : L.Ok)
    {p : L.Opt → ℝ} (hp : IsLaw p) {t₁ t₂ δ D β : ℝ} (h1 : 0 < t₁) (h2 : 0 < t₂) (δ0 : 0 ≤ δ)
    (hD : ∀ y, S.delay y ≤ D) (b0 : 0 < β) (b1 : β ≤ 1 / 2) (hβ : 2 ≤ t₁ * β)
    (hbad : ∑ i, p i * ∑ y, (if t₁ * play L p y < L.law i y ∧ t₂ * S.vol y < L.law i y ∧
      S.delay y ≤ δ then 0 else L.law i y) ≤ β / 2) :
    (1 - β) * (Real.logb 2 (t₁ * β / 4) + b * Real.logb 2 t₂ - ρ * δ)
      - β * (b * Real.logb 2 ((∑ y, S.vol y) / β) + ρ * D) ≤ X (S.withMenu L) + (1 + b) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ⌊t₁ * β / 2⌋₊ = K := ⟨_, rfl⟩
  have K1 : 1 ≤ K := hK ▸ (Nat.one_le_floor_iff _).2 (by linarith)
  have K2 : (K : ℝ) ≤ t₁ * β / 2 := hK ▸ Nat.floor_le (by positivity)
  have K3 : t₁ * β / 2 < K + 1 := hK ▸ Nat.lt_floor_add_one _
  have K4 : (1 : ℝ) ≤ K := by exact_mod_cast K1
  obtain ⟨W, _, c, d, hW, w1, w2⟩ := exists_goodWords hL hp h1 (β := β) (ε := β / 2)
    (good := fun i y => t₁ * play L p y < L.law i y ∧ t₂ * S.vol y < L.law i y ∧ S.delay y ≤ δ)
    (fun i y hy => hy.1) (by convert hbad) K (by linarith)
  have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  have le := h.words_le hS hL b0 b1 (by convert w1) h2 δ0
    (fun w y hy => ⟨(w2 w y hy).2.1.le, (w2 w y hy).2.2⟩) hD
  have m : Real.logb 2 (t₁ * β / 4) ≤ Real.logb 2 (Fintype.card W) := by
    rw [hW]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left m (by linarith : 0 ≤ 1 - β)
  linarith

end GoalFree

end SafeAgents
