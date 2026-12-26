import Trial.GoalFree.BitsChoice
import Trial.GoalFree.BitsSpread

/-!
# Power without goals, in bits: at least Klyubin's empowerment (trial, for review)

Second half of the main theorem of `Bits.lean`: a metric that meets the axioms `BitsAxioms` is at
least `klyubin` (`klyubin_le_bits`). In terms of information theory this is Shannon's coding
theorem: many messages can be sent through the menu with few errors.

1. **Code.** A *code* is a set of words, each of which stands for a plan, and a decoder that reads a
   word, or none, off the outcome. If a plan that is drawn at random mostly makes its outcome more
   than `t` times as likely as it is on average, there is a code with any number of words up to
   about `t`, in which each word is read correctly with a chance of at least `1 − β`
   (`exists_words`). The proof adds one word after the other (Feinstein's argument).
2. **Power of a code.** To be told in addition whether the word is read correctly adds at most one
   bit (`told_of`). With this knowledge the code is a lot between a free choice of a word and
   nothing (`words_le`). So the menu has at least the power `(1 − β) log₂ K − 1` for `K` words; the
   form with `t` is `below_once`.
3. **Many copies.** For the situation `n` times one can take `t = 2^(n (E − τ))` (`copies_spread`),
   where `E` is Klyubin's empowerment. Divide by `n`, and let `n → ∞`, `β → 0`, `τ → 0`.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {Ω : Type} [Fintype Ω]

/-! ### Codes -/

open Classical in
/-- **a menu whose plans stand out has a code with many words.**

* `[Fintype Ω]`: `Ω` is finite
* `hL`, `hp`, `ht`, `hK`: `L.Ok`; `GoalFree.IsLaw p`; `0 < t`; `↑K ≤ t * (β - ε)`
* `h`: `(∑ i, p i * ∑ y, if t * GoalFree.play L p y < L.law i y then 0 else L.law i y) ≤ ε`
* `Ω`: the outcomes, finitely many (implicit)
* `L`: the menu (implicit), with `hL`: probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law
* `t`: the threshold (implicit), with `ht`: positive
* `β`: the chance that a word is read wrongly (implicit)
* `ε`: a chance (implicit), with `h`: the drawn plan makes its outcome at most `t` times as likely
  as it is on average with at most this chance
* `K`: the number of the words, with `hK`: at most `t (β − ε)`

The result: there are the words `W`, the plan `c w` for each word, and the decoder `d`, such that
each word is read correctly with a chance of at least `1 − β`, and only off outcomes that its plan
makes more than `t` times as likely as they are on average. -/
theorem exists_words {L : Menu Ω} (hL : L.Ok) {p : L.Opt → ℝ} (hp : IsLaw p) {t β ε : ℝ}
    (ht : 0 < t)
    (h : ∑ i, p i * ∑ y, (if t * play L p y < L.law i y then 0 else L.law i y) ≤ ε) (K : ℕ)
    (hK : (K : ℝ) ≤ t * (β - ε)) :
    ∃ (W : Type) (_ : Fintype W) (c : W → L.Opt) (d : Ω → Option W), Fintype.card W = K ∧
      (∀ w, 1 - β ≤ ∑ y, if d y = some w then L.law (c w) y else 0) ∧
        ∀ w y, d y = some w → t * play L p y < L.law (c w) y := by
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
            · exact (h2 w y hy).le
            · rw [mul_zero]
              exact (hL _).1 y
        _ = K := by simp [hW]
    obtain ⟨i, hi⟩ : ∃ i, 1 - β ≤ ∑ y,
        if d y = none ∧ t * play L p y < L.law i y then L.law i y else 0 := by
      by_contra hc
      push Not at hc
      have a : ∀ i, 1 ≤ (1 - β) + ∑ y, (if d y = none then 0 else L.law i y)
          + ∑ y, (if t * play L p y < L.law i y then 0 else L.law i y) := fun i => by
        have e : ∑ y, L.law i y
            ≤ ∑ y, (if d y = none ∧ t * play L p y < L.law i y then L.law i y else 0)
              + ∑ y, (if d y = none then 0 else L.law i y)
              + ∑ y, (if t * play L p y < L.law i y then 0 else L.law i y) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun y _ => ?_
          have := (hL i).1 y
          by_cases e1 : d y = none <;> by_cases e2 : t * play L p y < L.law i y <;>
            simp [e1, e2, this]
        rw [(hL i).2] at e
        linarith [hc i]
      have s1 : ∑ i, p i * 1 ≤ ∑ i, p i * ((1 - β) + ∑ y, (if d y = none then 0 else L.law i y)
          + ∑ y, (if t * play L p y < L.law i y then 0 else L.law i y)) :=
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
        = if d y = none ∧ t * play L p y < L.law i y then some none else (d y).map some :=
      ⟨_, fun _ => rfl⟩
    have f1 : ∀ y, d' y = some none ↔ d y = none ∧ t * play L p y < L.law i y := fun y => by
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

open Classical in
/-- **a menu with a code has almost the power of a free choice of a word.**

* `[Fintype Ω]`, `[Fintype W]`, `[Nonempty W]`: `Ω` is finite; `W` is finite; `W` is not empty
* `hX`, `hL`, `b0`, `b1`: `GoalFree.BitsAxioms X`; `L.Ok`; `0 < β`; `β < 1`
* `h`: `∀ (w : W), 1 - β ≤ ∑ y, if d y = some w then L.law (c w) y else 0`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`: the outcomes, finitely many (implicit)
* `L`: the menu (implicit), with `hL`: probability laws
* `W`: the words, finitely many and at least one (implicit)
* `c`: the plan for each word (implicit)
* `d`: the decoder (implicit)
* `β`: the chance that a word is read wrongly (implicit), with `b0`, `b1`: strictly between 0 and 1,
  `h`: each word is read correctly with a chance of at least `1 − β`

The result is the inequality; the one bit pays for the knowledge whether the word is right. -/
theorem words_le (hX : BitsAxioms X) {L : Menu Ω} (hL : L.Ok) {W : Type} [Fintype W] [Nonempty W]
    {c : W → L.Opt} {d : Ω → Option W} {β : ℝ} (b0 : 0 < β) (b1 : β < 1)
    (h : ∀ w, 1 - β ≤ ∑ y, if d y = some w then L.law (c w) y else 0) :
    (1 - β) * X (freeChoice W) ≤ X (bare L) + 1 := by
  have b2 : 0 < 1 - β := sub_pos.2 b1
  obtain ⟨G, hG⟩ : ∃ G : W → ℝ, ∀ w, ∑ y, (if d y = some w then L.law (c w) y else 0) = G w :=
    ⟨_, fun _ => rfl⟩
  have G1 : ∀ w, 1 - β ≤ G w := fun w => hG w ▸ h w
  have G0 : ∀ w, 0 < G w := fun w => b2.trans_le (G1 w)
  -- the part of the chance that is told to be right: exactly `1 − β` for each word
  obtain ⟨P, hP⟩ : ∃ P : W → Ω → ℝ, ∀ w y,
      P w y = (1 - β) / G w * if d y = some w then L.law (c w) y else 0 := ⟨_, fun _ _ => rfl⟩
  have P0 : ∀ w y, 0 ≤ P w y := fun w y => by
    rw [hP]
    refine mul_nonneg (div_pos b2 (G0 w)).le ?_
    split_ifs
    exacts [(hL _).1 y, le_rfl]
  have P1 : ∀ w y, P w y ≤ L.law (c w) y := fun w y => by
    have r1 : (1 - β) / G w ≤ 1 := (div_le_one (G0 w)).2 (G1 w)
    rw [hP]
    split_ifs
    · exact mul_le_of_le_one_left ((hL _).1 y) r1
    · rw [mul_zero]
      exact (hL _).1 y
  have P2 : ∀ w, ∑ y, P w y = 1 - β := fun w => by
    simp only [hP]
    rw [← Finset.mul_sum, hG, div_mul_cancel₀ _ (G0 w).ne']
  obtain ⟨M, hO, hf, ht⟩ : ∃ M : Menu (Ω × Bool), M.Ok ∧ (forget M).Sub L ∧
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
  have t0 := told_of hX.shared Ω (fun _ => 1) (fun _ => 0) M (fun _ => one_pos) (fun _ => le_rfl) hO
  have t1 : X twoHalves = 1 := (hX.eq_bare ok_twoHalves).trans hX.oneBit
  have t2 : X (bare (forget M)) ≤ X (bare L) := bare_within hX (ok_forget hO) hL hf.within
  have t3 := hX.eq_bare (S := ⟨Ω × Bool, M, fun _ => 1 / 2, fun _ => 0⟩)
    ⟨hO, fun _ => one_half_pos, fun _ => le_rfl⟩
  obtain ⟨f, f0, f1⟩ : ∃ f : Ω × Bool → W ⊕ Unit, (∀ y, f (y, false) = Sum.inr ()) ∧
      ∀ y, f (y, true) = (d y).elim (Sum.inr ()) Sum.inl :=
    ⟨fun z => cond z.2 ((d z.1).elim (Sum.inr ()) Sum.inl) (Sum.inr ()), fun _ => rfl, fun _ => rfl⟩
  have m1 : ∀ y v, mergeBy f (y, true) (Sum.inl v) = if d y = some v then 1 else 0 := fun y v => by
    unfold mergeBy
    rw [f1]
    cases d y <;> simp
  have m0 : ∀ y v, mergeBy f (y, false) (Sum.inl v) = 0 := fun y v => by simp [mergeBy, f0]
  have le1 := bare_partly hX hO (pickOne_ok W).1 (c := 1 - β) b2 (by linarith) f (by
    rintro (w | u)
    · by_contra hc
      have : ∀ y, d y ≠ some w := fun y hy => hc ⟨(y, true), by rw [f1, hy]; rfl⟩
      have g := G0 w
      rw [← hG, Finset.sum_eq_zero fun y _ => ite_eq_right (this y)] at g
      exact lt_irrefl _ g
    · obtain ⟨y⟩ := nonempty_out hL
      exact ⟨(y, false), f0 y⟩) fun (w : W) => by
    obtain ⟨j, hj⟩ := ht w
    refine ⟨j, fun v => ?_⟩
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
  have le2 : (1 - β) * X (freeChoice W) ≤ X (bare M) := le1
  rw [← t3] at le2
  rw [t1] at t0
  exact le2.trans (t0.trans (add_le_add t2 le_rfl))

/-- **both steps together**: a lower bound of power.

* `[Fintype Ω]`: `Ω` is finite
* `hX`, `hL`, `hp`, `ht`: `GoalFree.BitsAxioms X`; `L.Ok`; `GoalFree.IsLaw p`; `0 < t`
* `b0`, `b1`, `hx`: `0 < β`; `β < 1`; `2 ^ x ≤ t * (β - ε)`
* `h`: `(∑ i, p i * ∑ y, if t * GoalFree.play L p y < L.law i y then 0 else L.law i y) ≤ ε`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`: the outcomes, finitely many (implicit)
* `L`: the menu (implicit), with `hL`: probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law
* `t`: the threshold (implicit), with `ht`: positive
* `β`: the chance that a word is read wrongly (implicit), with `b0`, `b1`: strictly between 0 and 1
* `ε`: a chance (implicit), with `h`: the drawn plan makes its outcome at most `t` times as likely
  as it is on average with at most this chance
* `x`: a number of bits (implicit), with `hx`: there is a code with `2^x` words, rounded down

The result is the inequality. -/
theorem below_once (hX : BitsAxioms X) {L : Menu Ω} (hL : L.Ok) {p : L.Opt → ℝ} (hp : IsLaw p)
    {t β ε : ℝ} (ht : 0 < t) (b0 : 0 < β) (b1 : β < 1)
    (h : ∑ i, p i * ∑ y, (if t * play L p y < L.law i y then 0 else L.law i y) ≤ ε) {x : ℝ}
    (hx : (2 : ℝ) ^ x ≤ t * (β - ε)) : (1 - β) * (x - 1) ≤ X (bare L) + 1 := by
  classical
  have n0 := bare_nonneg hX hL
  have b2 : 0 < 1 - β := sub_pos.2 b1
  rcases lt_or_ge x 0 with hx0 | hx0
  · nlinarith
  · obtain ⟨W, _, c, d, hW, h1, -⟩ := exists_words hL hp ht (by convert h) (2 ^ ⌊x⌋₊) (by
      refine le_trans ?_ hx
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hx0))
    have : Nonempty W := Fintype.card_pos_iff.1 (by rw [hW]; positivity)
    have le1 := words_le hX hL b0 b1 h1
    have le2 := le_freeChoice hX (B := W) (k := ⌊x⌋₊) hW.ge
    have le3 := (Nat.lt_floor_add_one x).le
    exact (mul_le_mul_of_nonneg_left (by linarith) b2.le).trans le1

/-! ### Many copies -/

open Filter Topology in
/-- **a metric that meets the axioms is at least Klyubin's empowerment.**

* `hX`, `hS`: `GoalFree.BitsAxioms X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem klyubin_le_bits (hX : BitsAxioms X) {S : Situation} (hS : S.Ok) : klyubin S ≤ X S := by
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  obtain ⟨p, hp, θ, hθ, hb⟩ := exists_spread hS.menu (half_pos hτ)
  obtain ⟨e, he⟩ : ∃ e : ℝ, (2 : ℝ) ^ (-(θ * (τ / 2))) = e := ⟨_, rfl⟩
  have e0 : 0 < e := he ▸ Real.rpow_pos_of_pos two_pos _
  have e1 : e < 1 := he ▸ Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_neg_of_pos (mul_pos hθ (half_pos hτ)))
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one e0.le e1
  have step : ∀ β : ℝ, 0 < β → β < 1 → (1 - β) * (klyubin S - τ) ≤ X S := fun β b0 b1 => by
    obtain ⟨z, hz⟩ : ∃ z, (1 - β) * (Real.logb 2 (β / 2) - 1) - 1 = z := ⟨_, rfl⟩
    have key : ∀ᶠ n : ℕ in atTop,
        (1 - β) * (klyubin S - τ) + z * (1 / (n : ℝ)) ≤ X S := by
      filter_upwards [eventually_ge_atTop 1,
        lim.eventually (Iic_mem_nhds (half_pos b0))] with n hn hen
      have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      obtain ⟨L, r, hL, hs, hr, hb'⟩ := copies_spread hS hp hb n
      have t0 : (0 : ℝ) < 2 ^ (n * (klyubin S - τ)) := Real.rpow_pos_of_pos two_pos _
      have tail := tail_play_le hL hr hθ t0 (ε := e ^ n) (hb'.trans (by
        rw [← he, two_rpow_pow, two_rpow_pow, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two (le_of_eq ?_)
        show θ * (τ / 2 - klyubin S) * n = _
        ring))
      have le1 := below_once hX hL hr t0 b0 b1 tail
        (x := n * (klyubin S - τ) + Real.logb 2 (β / 2)) (by
          rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (half_pos b0)]
          have : e ^ n ≤ β / 2 := hen
          exact mul_le_mul_of_nonneg_left (by linarith) t0.le)
      have o := ok_copies hS n
      have le2 : X (bare L) ≤ n * X S := by
        rw [← copies_power hX.shared hS n, hX.eq_bare o]
        exact bare_within hX hL o.menu hs.within
      refine le_of_mul_le_mul_left ?_ n0
      calc (n : ℝ) * ((1 - β) * (klyubin S - τ) + z * (1 / n))
          = (1 - β) * (n * (klyubin S - τ) + Real.logb 2 (β / 2) - 1) - 1 := by
            rw [← hz]
            field_simp
            ring
        _ ≤ n * X S := by linarith
    have t := (tendsto_const_nhds (x := (1 - β) * (klyubin S - τ))).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul z)
    rw [mul_zero, add_zero] at t
    exact le_of_tendsto t key
  have t := (by fun_prop : Continuous fun β : ℝ => (1 - β) * (klyubin S - τ)).tendsto 0
  have t' := le_of_tendsto (t.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) (b := X S) (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with β hβ
    exact step β hβ.1 hβ.2)
  simp only [sub_zero, one_mul] at t'
  linarith

end GoalFree

end SafeAgents
