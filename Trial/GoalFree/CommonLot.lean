import Trial.GoalFree.Veil

/-!
# Trial: a lot that everybody sees

Definitions for review (plan rule 37), and theorems. A lot with the results `c` and the chances
`γ_c` decides which situation `S c h` each player `h` will have, and everybody will see the result.
Before the draw each player has the situation `lot γ (S · h)`. What does the draw do to the power of
all, `P(m) = −(1/ξ) log₂ ∑ w 2^(−ξ X(S))` with `ξ > 0`?

* **`commonLot_mean`**, `commonLot_bits`: if for one human `X` takes the mean of order `β > 0`
  after a lot that is seen, the number `2^P` of all has, before the draw, at least the mean of order
  `β` of its values after the draw. With the mean in bits for one human the same holds in bits.
* **`peoplePower_lotNoGain`**: so if to draw a lot does not raise the power of one human on average,
  it does not raise the power of all on average either (`AxiomPeopleLotNoGain`), for each metric of
  the family.
* `lot_for_the_better`: of two players for equally many humans one will have the better of two
  situations. As long as it is not drawn, a fair lot that decides who is worth more than to give
  the better situation to one of them at once.
* `lack_le_of_mean`: the inequality behind these theorems.

After the draw nothing is left of the difference in the last point: `P` reads only the situations
that the players then have. What the draw takes away is seen by a metric that adds up over time.

**Status**: definition, for review; theorems proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

namespace GoalFree

open WholeAgg WholeLow

variable {X : Situation → ℝ}

/-- **To draw a lot that everybody sees does not raise the value of a group on average.**

* `Φ`: the value of a group

The axiom quantifies over the players `H`, their numbers `w` of humans, the results `C` of the lot,
their chances `γ`, and the situation `S c h` of each player `h` after each result `c`. The result is
a proposition. -/
def AxiomPeopleLotNoGain (Φ : Multiset (ℝ × Situation) → ℝ) : Prop :=
  ∀ (H C : Type) [Fintype H] [Nonempty H] [Fintype C] (w : H → ℝ) (γ : C → ℝ)
    (S : C → H → Situation), (∀ h, 0 < w h) → (∀ c, 0 < γ c) → ∑ c, γ c = 1 →
      (∀ c h, (S c h).Ok) →
        ∑ c, γ c * Φ (people w (S c)) ≤ Φ (people w fun h => lot γ fun c => S c h)

/-! ### The inequality -/

section Core

variable {ξ : ℝ} {H C : Type} [Fintype H] [Fintype C] {w : H → ℝ}

/-- **the inequality behind the theorems on common lots.** The numbers `p c` are the powers of all
after the results `c`; if each player has, before the draw, at least `Q` plus a mean of what they
will have above `p c`, then the lack of power of all is at most that of the power `Q`.

* `H`, `C`: the players; the results of the lot, finitely many (implicit)
* `[Fintype H]`, `[Fintype C]`: `H` is finite; `C` is finite
* `hξ`, `hw`, `hl`, `hl1`: `0 < ξ`; `∀ (h : H), 0 ≤ w h`; `∀ (c : C), 0 ≤ l c`; `∑ c, l c = 1`
* `hy`: `∀ (h : H), Q + ∑ c, l c * (x c h - p c) ≤ y h`
* `hp`: `∀ (c : C), ∑ h, w h * WholeLow.lowOf ξ (x c h) = WholeLow.lowOf ξ (p c)`
* `ξ`: the exponent (implicit), with `hξ`: positive
* `w`: the numbers of humans (implicit), with `hw`: not negative
* `l`: the weights of the mean (implicit), with `hl`: not negative, `hl1`: they sum to 1
* `x`: the powers of the players after each result (implicit)
* `p`: the powers of all after each result (implicit), with `hp`
* `y`: the powers of the players before the draw (implicit)
* `Q`: a number (implicit), with `hy`: the bound on `y`

The result is the inequality. -/
theorem lack_le_of_mean (hξ : 0 < ξ) (hw : ∀ h, 0 ≤ w h) {l : C → ℝ} (hl : ∀ c, 0 ≤ l c)
    (hl1 : ∑ c, l c = 1) {x : C → H → ℝ} {p : C → ℝ}
    (hp : ∀ c, ∑ h, w h * lowOf ξ (x c h) = lowOf ξ (p c)) {y : H → ℝ} {Q : ℝ}
    (hy : ∀ h, Q + ∑ c, l c * (x c h - p c) ≤ y h) :
    ∑ h, w h * lowOf ξ (y h) ≤ lowOf ξ Q := by
  have step : ∀ h, lowOf ξ (y h) ≤
      lowOf ξ Q * ∑ c, l c * (lowOf ξ (x c h) * lowOf ξ (-p c)) := fun h => by
    have a : lowOf ξ (y h) ≤ lowOf ξ (Q + ∑ c, l c * (x c h - p c)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (neg_le_neg (mul_le_mul_of_nonneg_left (hy h) hξ.le))
    refine a.trans ?_
    rw [lowOf_add]
    refine mul_le_mul_of_nonneg_left ?_ (lowOf_pos ξ Q).le
    have j := (convexOn_rpow_left (b := (2 : ℝ)) two_pos).map_sum_le (t := Finset.univ) (w := l)
      (p := fun c => -(ξ * (x c h - p c))) (fun c _ => hl c) hl1 fun c _ => Set.mem_univ _
    simp only [smul_eq_mul] at j
    have e : -(ξ * ∑ c, l c * (x c h - p c)) = ∑ c, l c * -(ξ * (x c h - p c)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [lowOf, e]
    refine j.trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
    rw [← lowOf_add, ← sub_eq_add_neg, lowOf]
  calc ∑ h, w h * lowOf ξ (y h)
      ≤ ∑ h, w h * (lowOf ξ Q * ∑ c, l c * (lowOf ξ (x c h) * lowOf ξ (-p c))) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (step h) (hw h)
    _ = lowOf ξ Q * ∑ c, l c * (lowOf ξ (-p c) * ∑ h, w h * lowOf ξ (x c h)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun h _ => by ring
    _ = lowOf ξ Q := by
        have e : ∀ c, l c * (lowOf ξ (-p c) * ∑ h, w h * lowOf ξ (x c h)) = l c := fun c => by
          rw [hp c, ← lowOf_add, neg_add_cancel, lowOf_zero, mul_one]
        rw [Finset.sum_congr rfl fun c _ => e c, hl1, mul_one]

/-- the same for the power of all: under the bound on the powers of the players, the power of all
before the draw is at least `Q`.

* `H`, `C`: the players; the results of the lot, finitely many (implicit)
* `[Fintype H]`, `[Fintype C]`, `[Nonempty H]`: `H` is finite; `C` is finite; `H` is not empty
* `hξ`, `hw`, `hl`, `hl1`: `0 < ξ`; `∀ (h : H), 0 < w h`; `∀ (c : C), 0 ≤ l c`; `∑ c, l c = 1`
* `hy`: `∀ (h : H), Q + ∑ c, l c * (X (S c h) - GoalFree.peoplePower ξ X (GoalFree.people w (S c)))
  ≤ X (T h)`
* `ξ`: the exponent (implicit), with `hξ`: positive
* `X`: the metric for one human
* `w`: the numbers of humans (implicit), with `hw`: positive
* `l`: the weights of the mean (implicit), with `hl`: not negative, `hl1`: they sum to 1
* `S`: the situations of the players after each result
* `T`: their situations before the draw
* `Q`: a number (implicit), with `hy`: the bound

The result is `Q ≤ peoplePower ξ X (people w T)`. -/
theorem le_peoplePower_of_mean [Nonempty H] (hξ : 0 < ξ) (X : Situation → ℝ) (hw : ∀ h, 0 < w h)
    {l : C → ℝ} (hl : ∀ c, 0 ≤ l c) (hl1 : ∑ c, l c = 1) (S : C → H → Situation)
    (T : H → Situation) {Q : ℝ}
    (hy : ∀ h, Q + ∑ c, l c * (X (S c h) - peoplePower ξ X (people w (S c))) ≤ X (T h)) :
    Q ≤ peoplePower ξ X (people w T) := by
  have pos : ∀ z : H → ℝ, 0 < ∑ h, w h * lowOf ξ (z h) := fun z =>
    Finset.sum_pos (fun h _ => mul_pos (hw h) (lowOf_pos ξ _)) Finset.univ_nonempty
  have k := lack_le_of_mean hξ (fun h => (hw h).le) hl hl1 (x := fun c h => X (S c h))
    (p := fun c => peoplePower ξ X (people w (S c)))
    (fun c => by rw [peoplePower_people, lowOf_levelL hξ.ne' (pos _)]) hy
  rw [peoplePower_people]
  calc Q = levelL ξ (lowOf ξ Q) := (levelL_lowOf hξ.ne' Q).symm
    _ ≤ _ := (levelL_le_iff hξ (lowOf_pos ξ Q) (pos _)).2 k

/-- **a mean of order `β` as a mean in bits**, about any numbers `p c`: weight each result with
`γ_c 2^(β p_c)`.

* `C`: the results of the lot, finitely many (implicit)
* `[Fintype C]`: `C` is finite
* `hβ`, `h0`, `hG`, `G0`: `0 < β`; `∀ (c : C), 0 < γ c`; `G = ∑ c, γ c * 2 ^ (β * p c)`; `0 < G`
* `hQ`, `hy`: `2 ^ (β * Q) = G`; `2 ^ (β * y) = ∑ c, γ c * 2 ^ (β * x c)`
* `β`: the order (implicit), with `hβ`: positive
* `γ`: the chances (implicit), with `h0`: positive
* `p`: the numbers (implicit)
* `G`: their mean, before the logarithm (implicit), with `hG`, `G0`: positive
* `Q`: their mean of order `β` (implicit), with `hQ`
* `x`: the values after each result (implicit)
* `y`: their mean of order `β` (implicit), with `hy`

The result is the inequality. -/
theorem bits_le_mean {β : ℝ} (hβ : 0 < β) {γ : C → ℝ} (h0 : ∀ c, 0 < γ c) {p : C → ℝ} {G : ℝ}
    (hG : G = ∑ c, γ c * (2 : ℝ) ^ (β * p c)) (G0 : 0 < G) {Q : ℝ} (hQ : (2 : ℝ) ^ (β * Q) = G)
    {x : C → ℝ} {y : ℝ} (hy : (2 : ℝ) ^ (β * y) = ∑ c, γ c * 2 ^ (β * x c)) :
    Q + ∑ c, γ c * (2 : ℝ) ^ (β * p c) / G * (x c - p c) ≤ y := by
  have t0 : ∀ z : ℝ, (0 : ℝ) < 2 ^ z := fun z => Real.rpow_pos_of_pos two_pos z
  have hl1 : ∑ c, γ c * (2 : ℝ) ^ (β * p c) / G = 1 := by
    rw [← Finset.sum_div, ← hG, div_self G0.ne']
  have j := (convexOn_rpow_left (b := (2 : ℝ)) two_pos).map_sum_le (t := Finset.univ)
    (w := fun c => γ c * (2 : ℝ) ^ (β * p c) / G) (p := fun c => β * (x c - p c))
    (fun c _ => div_nonneg (mul_pos (h0 c) (t0 _)).le G0.le) hl1 fun c _ => Set.mem_univ _
  simp only [smul_eq_mul] at j
  have a : (2 : ℝ) ^ (β * (Q + ∑ c, γ c * (2 : ℝ) ^ (β * p c) / G * (x c - p c))) ≤
      2 ^ (β * y) := by
    rw [mul_add, Real.rpow_add two_pos, hQ, hy]
    have s : β * ∑ c, γ c * (2 : ℝ) ^ (β * p c) / G * (x c - p c) =
        ∑ c, γ c * (2 : ℝ) ^ (β * p c) / G * (β * (x c - p c)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [s]
    refine (mul_le_mul_of_nonneg_left j G0.le).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have f : (2 : ℝ) ^ (β * p c) * 2 ^ (β * (x c - p c)) = 2 ^ (β * x c) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    rw [← f]
    field_simp
  exact le_of_mul_le_mul_left ((Real.rpow_le_rpow_left_iff one_lt_two).1 a) hβ

end Core

/-! ### The theorems -/

section Lots

variable {ξ : ℝ} {H C : Type} [Fintype H] [Nonempty H] [Fintype C] {w : H → ℝ} {γ : C → ℝ}
  {S : C → H → Situation}

/-- **A common lot, with the mean in bits for one human**: the power of all before the draw is at
least the mean of its values after the draw.

* `H`, `C`: the players; the results of the lot, finitely many (implicit)
* `[Fintype H]`, `[Nonempty H]`, `[Fintype C]`: `H` is finite; `H` is not empty; `C` is finite
* `hξ`, `hX`, `hw`, `h0`: `0 < ξ`; `GoalFree.AxiomSeenLotBits X`; `∀ (h : H), 0 < w h`; `∀ (c : C),
  0 < γ c`
* `h1`, `hS`: `∑ c, γ c = 1`; `∀ (c : C) (h : H), (S c h).Ok`
* `ξ`: the exponent (implicit), with `hξ`: positive
* `X`: the metric for one human (implicit), with `hX`: after a lot that is seen it takes the mean in
  bits
* `w`: the numbers of humans (implicit), with `hw`: positive
* `γ`: the chances (implicit), with `h0`: positive, `h1`: they sum to 1
* `S`: the situations after each result (implicit), with `hS`: sound

The result is the inequality. -/
theorem commonLot_bits (hξ : 0 < ξ) (hX : AxiomSeenLotBits X) (hw : ∀ h, 0 < w h)
    (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1) (hS : ∀ c h, (S c h).Ok) :
    ∑ c, γ c * peoplePower ξ X (people w (S c)) ≤
      peoplePower ξ X (people w fun h => lot γ fun c => S c h) :=
  le_peoplePower_of_mean hξ X hw (fun c => (h0 c).le) h1 S _ fun h => by
    rw [hX C γ (fun c => S c h) h0 h1 fun c => hS c h, ← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun c _ => by ring)

/-- **A common lot, with the mean of order `β` for one human**: the number `2^P` of all before the
draw is at least the mean of the same order of its values after the draw.

* `H`, `C`: the players; the results of the lot, finitely many (implicit)
* `[Fintype H]`, `[Nonempty H]`, `[Fintype C]`: `H` is finite; `H` is not empty; `C` is finite
* `hξ`, `hβ`, `hX`, `hw`: `0 < ξ`; `0 < β`; `GoalFree.AxiomSeenLotMean β X`; `∀ (h : H), 0 < w h`
* `h0`, `h1`, `hS`: `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C) (h : H), (S c h).Ok`
* `ξ`: the exponent (implicit), with `hξ`: positive
* `β`: the order (implicit), with `hβ`: positive
* `X`: the metric for one human (implicit), with `hX`: after a lot that is seen it takes this mean
* `w`: the numbers of humans (implicit), with `hw`: positive
* `γ`: the chances (implicit), with `h0`: positive, `h1`: they sum to 1
* `S`: the situations after each result (implicit), with `hS`: sound

The result is the inequality. -/
theorem commonLot_mean {β : ℝ} (hξ : 0 < ξ) (hβ : 0 < β) (hX : AxiomSeenLotMean β X)
    (hw : ∀ h, 0 < w h) (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1) (hS : ∀ c h, (S c h).Ok) :
    ∑ c, γ c * (2 : ℝ) ^ (β * peoplePower ξ X (people w (S c))) ≤
      2 ^ (β * peoplePower ξ X (people w fun h => lot γ fun c => S c h)) := by
  have hC : Nonempty C := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have t0 : ∀ z : ℝ, (0 : ℝ) < 2 ^ z := fun z => Real.rpow_pos_of_pos two_pos z
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ c, γ c * (2 : ℝ) ^ (β * peoplePower ξ X (people w (S c))) :=
    ⟨_, rfl⟩
  have G0 : 0 < G := hG ▸ Finset.sum_pos (fun c _ => mul_pos (h0 c) (t0 _)) Finset.univ_nonempty
  obtain ⟨Q, hQ⟩ : ∃ Q, (2 : ℝ) ^ (β * Q) = G := ⟨Real.logb 2 G / β, by
    rw [mul_div_cancel₀ _ hβ.ne', Real.rpow_logb two_pos (by norm_num) G0]⟩
  have key : Q ≤ peoplePower ξ X (people w fun h => lot γ fun c => S c h) :=
    le_peoplePower_of_mean hξ X hw
      (l := fun c => γ c * (2 : ℝ) ^ (β * peoplePower ξ X (people w (S c))) / G)
      (fun c => div_nonneg (mul_pos (h0 c) (t0 _)).le G0.le)
      (by rw [← Finset.sum_div, ← hG, div_self G0.ne']) S _ fun h =>
        bits_le_mean hβ h0 hG G0 hQ (hX C γ (fun c => S c h) h0 h1 fun c => hS c h)
  rw [← hG, ← hQ]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left key hβ.le)

/-- **What holds for one human holds for all: to draw a lot does not raise power on average.** This
is so for each metric that meets the list of `family_iff`.

* `hξ`, `hX`, `hs`, `hg`: `0 < ξ`; `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLot X`;
  `GoalFree.AxiomLotNoGain X`
* `ξ`: the exponent (implicit), with `hξ`: positive
* `X`: the metric for one human (implicit), with `hX`: the option axioms, `hs`: a scale after a lot
  that is seen, `hg`: no gain on average by drawing a lot

The result is `AxiomPeopleLotNoGain (peoplePower ξ X)`. -/
theorem peoplePower_lotNoGain (hξ : 0 < ξ) (hX : OptionAxioms X) (hs : AxiomSeenLot X)
    (hg : AxiomLotNoGain X) : AxiomPeopleLotNoGain (peoplePower ξ X) := by
  intro H C _ _ _ w γ S hw h0 h1 hS
  rcases bits_or_mean hX hs hg with hb | ⟨β, hβ, _, hm⟩
  · exact commonLot_bits hξ hb hw h0 h1 hS
  · have a := commonLot_mean hξ hβ hm hw h0 h1 hS
    have j := (convexOn_rpow_left (b := (2 : ℝ)) two_pos).map_sum_le (t := Finset.univ) (w := γ)
      (p := fun c => β * peoplePower ξ X (people w (S c))) (fun c _ => (h0 c).le) h1
      fun c _ => Set.mem_univ _
    simp only [smul_eq_mul] at j
    have b := (Real.rpow_le_rpow_left_iff one_lt_two).1 (j.trans a)
    have s : ∑ c, γ c * (β * peoplePower ξ X (people w (S c))) =
        β * ∑ c, γ c * peoplePower ξ X (people w (S c)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [s] at b
    exact le_of_mul_le_mul_left b hβ

end Lots

/-! ### Who gets the better situation -/

/-- **A fair lot that decides who of two gets the better situation is worth more than to decide at
once**, as long as it is not drawn.

* `hξ`, `hg`, `hS`, `hT`: `0 < ξ`; `GoalFree.AxiomLotNoGain X`; `S.Ok`; `T.Ok`
* `hne`, `hw`: `X S ≠ X T`; `0 < w`
* `ξ`: the exponent (implicit), with `hξ`: positive
* `X`: the metric for one human (implicit), with `hg`: no gain on average by drawing a lot
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: sound, `hne`: their powers differ
* `w`: the number of humans of each of the two players (implicit), with `hw`: positive

The result is the strict inequality. -/
theorem lot_for_the_better {ξ : ℝ} (hξ : 0 < ξ) (hg : AxiomLotNoGain X) {S T : Situation}
    (hS : S.Ok) (hT : T.Ok) (hne : X S ≠ X T) {w : ℝ} (hw : 0 < w) :
    peoplePower ξ X {(w, S), (w, T)} <
      peoplePower ξ X {(w, lot (fun _ : Bool => 1 / 2) fun b => cond b S T),
        (w, lot (fun _ : Bool => 1 / 2) fun b => cond b T S)} := by
  have half : ∀ {A B : Situation}, A.Ok → B.Ok → (X A + X B) / 2 ≤
      X (lot (fun _ : Bool => 1 / 2) fun b => cond b A B) := fun {A B} hA hB => by
    have g := hg Bool (fun _ => 1 / 2) (fun b => cond b A B) (fun _ => one_half_pos)
      (by rw [Fintype.sum_bool]; norm_num) (ok_cond hA hB)
    rw [Fintype.sum_bool] at g
    replace g : 1 / 2 * X A + 1 / 2 * X B ≤
      X (lot (fun _ : Bool => 1 / 2) fun b => cond b A B) := g
    linarith
  have two : ∀ A B : Situation, peoplePower ξ X {(w, A), (w, B)} =
      levelL ξ (w * lowOf ξ (X A) + w * lowOf ξ (X B)) := fun A B => by
    rw [peoplePower, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, aggOf,
      aggLow_cons, aggLow_singleton]
  have pos : ∀ a b : ℝ, 0 < w * lowOf ξ a + w * lowOf ξ b := fun a b =>
    add_pos (mul_pos hw (lowOf_pos ξ a)) (mul_pos hw (lowOf_pos ξ b))
  have anti : ∀ {a b : ℝ}, a ≤ b → lowOf ξ b ≤ lowOf ξ a := fun {a b} h =>
    Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (mul_le_mul_of_nonneg_left h hξ.le))
  rw [two, two, ← not_le, levelL_le_iff hξ (pos _ _) (pos _ _), not_le]
  have m1 := anti (half hS hT)
  have m2 := anti (half hT hS)
  rw [add_comm (X T)] at m2
  -- the lack of power of the mean is the geometric mean of the two lacks
  have q : lowOf ξ ((X S + X T) / 2) = lowOf ξ (X S / 2) * lowOf ξ (X T / 2) := by
    rw [← lowOf_add]
    congr 1
    ring
  have sq : ∀ a : ℝ, lowOf ξ a = lowOf ξ (a / 2) * lowOf ξ (a / 2) := fun a => by
    rw [← lowOf_add]
    congr 1
    ring
  have ne : lowOf ξ (X S / 2) ≠ lowOf ξ (X T / 2) := fun h => hne (by
    have e := congrArg (levelL ξ) h
    rw [levelL_lowOf hξ.ne', levelL_lowOf hξ.ne'] at e
    linarith)
  have d := sq_pos_of_ne_zero (sub_ne_zero.2 ne)
  rw [q] at m1 m2
  rw [sq (X S), sq (X T), ← mul_add, ← mul_add]
  refine mul_lt_mul_of_pos_left ?_ hw
  nlinarith

end GoalFree

end SafeAgents
