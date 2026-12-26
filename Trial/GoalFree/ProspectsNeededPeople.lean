import Trial.GoalFree.ProspectsPeople
import Trial.Power.RandNeededRules

/-!
# Trial: no axiom on several persons can be left out, for prospects

`PeopleNeeded.lean` shows this for situations with fixed times and finitely many plans. Its examples
use that no power is negative, which holds there. The power of a *prospect* (random times, plans
that may come to nothing) can be negative. So here are examples that need no such bound. They work
for every metric `X` for one human under which the powers of two unrelated outlooks add up and every
number from 0 on is a power; every metric with the five axioms on prospects is one
(`ProspectAxioms.exists_value`).

For each axiom there is a value `Φ` of groups that meets the other three and not this one, and has
`alone Φ = X` for one human alone:

| Left out | The value of a group | Theorem |
|---|---|---|
| `AxiomPeopleSplit` | count players instead of humans | `people_split_needed` |
| `AxiomPeopleSeparable` | the exponent `ξ` is the number of humans | `people_separable_needed` |
| `AxiomPeopleAlike` | sums of `2^(−X) + 4^(−X)` over the humans | `people_alike_needed` |
| `AxiomPeopleNoComp` | the exponent `ξ = −1` | `people_noComp_needed` |

`peoplePower_noComp`: for `ξ > 0` the form meets "no compensation", whatever the metric for one
human is.

**Status**: every theorem is proved in Lean, with the standard axioms only; no new definition.
-/

namespace SafeAgents

namespace GoalFree

open WholeAgg WholeLow

variable {σ : Type*} [Outlook σ] {X : σ → ℝ}

/-- **For a positive exponent there is no compensation**, whatever the metric for one human is.

* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hξ`, `h₀`: `0 < ξ`; `GoalFree.Outlook.Ok S₀`
* `σ`: the kind of outlook (implicit)
* `ξ`: the exponent (implicit), with `hξ`: positive
* `X`: the metric for one human
* `S₀`: an outlook (implicit), with `h₀`: sound

The result is `AxiomPeopleNoComp (peoplePower ξ X)`. -/
theorem peoplePower_noComp {ξ : ℝ} (hξ : 0 < ξ) (X : σ → ℝ) {S₀ : σ} (h₀ : Outlook.Ok S₀) :
    AxiomPeopleNoComp (peoplePower ξ X) :=
  ⟨1, _, _, one_pos, isPeople_one one_pos h₀, fun S _ =>
    peoplePower_cons_le hξ X one_pos S (isPeople_one one_pos h₀)⟩

/-- the sum of a positive number for each player of a group is positive.

* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hm`, `hf`: `GoalFree.IsPeople m`; `∀ q ∈ m, 0 < f q`
* `σ`: the kind of outlook (implicit)
* `m`: the group (implicit), with `hm`
* `f`: the number of a player (implicit), with `hf`: positive

The result is the inequality. -/
theorem IsPeople.sum_pos {m : Multiset (ℝ × σ)} (hm : IsPeople m) {f : ℝ × σ → ℝ}
    (hf : ∀ q ∈ m, 0 < f q) : 0 < (m.map f).sum := by
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hm.ne_zero
  obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hq
  rw [Multiset.map_cons, Multiset.sum_cons]
  exact add_pos_of_pos_of_nonneg (hf q hq) (Multiset.sum_nonneg fun x hx => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
    exact (hf p (Multiset.mem_cons_of_mem hp)).le)

/-- **The axiom on splitting a player cannot be left out**: count players instead of humans.

* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `ho`: `GoalFree.Outlook.AxiomOneAfterOther X`
* `σ`: the kind of outlook (implicit)
* `X`: the metric for one human (implicit), with `ho`: the powers of two unrelated outlooks add up
* `hv`: every number from 0 on is the power of a sound outlook

The result is a value of groups that meets the other axioms on several persons and not this one, and
is `X` for one human alone. -/
theorem people_split_needed (ho : Outlook.AxiomOneAfterOther X)
    (hv : ∀ x, 0 ≤ x → ∃ T : σ, Outlook.Ok T ∧ X T = x) : ∃ Φ : Multiset (ℝ × σ) → ℝ,
      alone Φ = X ∧ ¬ AxiomPeopleSplit Φ ∧ AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧
        AxiomPeopleNoComp Φ := by
  obtain ⟨S₀, h₀, e₀⟩ := hv 0 le_rfl
  have hP : PeopleAxioms (peoplePower 1 X) := peoplePower_axioms one_ne_zero ho
  -- every player counts as one human
  obtain ⟨c, hc⟩ : ∃ c : ℝ × σ → ℝ × σ, ∀ q, c q = (1, q.2) := ⟨_, fun _ => rfl⟩
  have hm : ∀ {m : Multiset (ℝ × σ)}, IsPeople m → IsPeople (m.map c) := fun {m} hm =>
    ⟨fun e => hm.ne_zero (Multiset.map_eq_zero.1 e), fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
      rw [hc]
      exact ⟨one_pos, (hm.member p hp).2⟩⟩
  have ha : ∀ S, peoplePower 1 X (Multiset.map c {(1, S)}) = X S := fun S => by
    rw [Multiset.map_singleton, hc]
    exact alone_peoplePower one_ne_zero X S
  refine ⟨fun m => peoplePower 1 X (m.map c), funext ha, fun h => ?_, fun w S m m' _ hS h1 h2 => ?_,
    fun T m hT h1 => ?_, 1, peoplePower 1 X (Multiset.map c {(1, S₀)}), {(1, S₀)}, one_pos,
      isPeople_one one_pos h₀, fun S _ => ?_⟩
  · -- one human in two parts
    have e := h 1 1 S₀ 0 ⟨Multiset.cons_ne_zero, fun q hq => by
      rcases Multiset.mem_cons.1 hq with rfl | hq
      · exact ⟨one_pos, h₀⟩
      · rcases Multiset.mem_cons.1 hq with rfl | hq
        · exact ⟨one_pos, h₀⟩
        · exact absurd hq (Multiset.notMem_zero _)⟩
    have e2 := congrArg (lowOf 1) e
    simp only [peoplePower, aggOf, Multiset.map_cons, Multiset.map_zero, hc, aggLow_cons, e₀,
      lowOf_zero] at e2
    have z : aggLow 1 0 = 0 := by rw [aggLow, Multiset.map_zero, Multiset.sum_zero]
    rw [z, lowOf_levelL one_ne_zero (by norm_num), lowOf_levelL one_ne_zero (by norm_num)] at e2
    norm_num at e2
  · have e := hP.separable 1 S _ _ one_pos hS (hm h1) (hm h2)
    simp only [Multiset.map_cons, hc] at e ⊢
    exact e
  · have e := hP.alike T _ hT (hm h1)
    have k : (alike T m).map c = alike T (m.map c) := by
      rw [alike, alike, Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun q _ => by simp only [Function.comp, hc]
    show peoplePower 1 X ((alike T m).map c) = _ + peoplePower 1 X (Multiset.map c {(1, T)})
    rw [k, e, ha, alone_peoplePower one_ne_zero]
  · have e := peoplePower_cons_le one_pos X one_pos S (hm (isPeople_one one_pos h₀))
    simp only [Multiset.map_cons, hc] at e ⊢
    exact e

/-- **The axiom on a further player cannot be left out**: let the exponent be the number of humans.

* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `ho`: `GoalFree.Outlook.AxiomOneAfterOther X`
* `σ`: the kind of outlook (implicit)
* `X`: the metric for one human (implicit), with `ho`: the powers of two unrelated outlooks add up
* `hv`: every number from 0 on is the power of a sound outlook

The result is a value of groups that meets the other axioms on several persons and not this one, and
is `X` for one human alone. -/
theorem people_separable_needed (ho : Outlook.AxiomOneAfterOther X)
    (hv : ∀ x, 0 ≤ x → ∃ T : σ, Outlook.Ok T ∧ X T = x) : ∃ Φ : Multiset (ℝ × σ) → ℝ,
      alone Φ = X ∧ AxiomPeopleSplit Φ ∧ ¬ AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧
        AxiomPeopleNoComp Φ := by
  obtain ⟨S₀, h₀, e₀⟩ := hv 0 le_rfl
  obtain ⟨n, hn⟩ : ∃ n : Multiset (ℝ × σ) → ℝ, ∀ m, n m = (m.map Prod.fst).sum :=
    ⟨_, fun _ => rfl⟩
  have n0 : n 0 = 0 := by rw [hn, Multiset.map_zero, Multiset.sum_zero]
  have nc : ∀ q m, n (q ::ₘ m) = q.1 + n m := fun q m => by
    rw [hn, hn, Multiset.map_cons, Multiset.sum_cons]
  have npos : ∀ {m}, IsPeople m → 0 < n m := fun {m} h => by
    rw [hn]
    exact h.sum_pos fun q hq => (h.member q hq).1
  have n1 : ∀ (w : ℝ) (S : σ), n {(w, S)} = w := fun w S => by
    rw [hn, Multiset.map_singleton, Multiset.sum_singleton]
  have ha : ∀ S, peoplePower (n {(1, S)}) X {(1, S)} = X S := fun S => by
    rw [n1]
    exact alone_peoplePower one_ne_zero X S
  have hs : AxiomPeopleSplit fun m => peoplePower (n m) X m := fun w w' S m hm => by
    have e := (peoplePower_axioms (npos hm).ne' ho).split w w' S m hm
    have k : n ((w + w', S) ::ₘ m) = n ((w, S) ::ₘ (w', S) ::ₘ m) := by
      rw [nc, nc, nc, add_assoc]
    show peoplePower (n ((w + w', S) ::ₘ m)) X _ = _
    rw [k, e]
  have hk : AxiomPeopleAlike fun m => peoplePower (n m) X m := fun T m hT hm => by
    have e := (peoplePower_axioms (npos hm).ne' ho).alike T m hT hm
    have k : n (alike T m) = n m := by
      rw [hn, hn, alike, Multiset.map_map]
      rfl
    show peoplePower (n (alike T m)) X _ = _ + peoplePower (n {(1, T)}) X {(1, T)}
    rw [k, e, ha, alone_peoplePower (npos hm).ne']
  refine ⟨fun m => peoplePower (n m) X m, funext ha, hs, fun h => ?_, hk,
    1, peoplePower 2 X {(1, S₀)}, {(1, S₀)}, one_pos, isPeople_one one_pos h₀, fun S _ => ?_⟩
  · -- the values of 2 and of 4 humans with the power 0 agree, which no single exponent allows
    obtain ⟨ξ, hξ, e⟩ := people_form ⟨hs, h, hk⟩ fun x hx => by
      obtain ⟨T, hT, eT⟩ := hv x hx
      exact ⟨T, hT, (ha T).trans eT⟩
    have hal : alone (fun m => peoplePower (n m) X m) = X := funext ha
    have key : ∀ w : ℝ, 0 < w → levelL w w = levelL ξ w := fun w hw => by
      have k := e _ (isPeople_one hw h₀)
      rw [hal] at k
      simp only [n1, peoplePower, aggOf, Multiset.map_singleton, aggLow_singleton, e₀, lowOf_zero,
        mul_one] at k
      exact k
    have k2 := key 2 two_pos
    have k4 := key 4 four_pos
    have l2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
    have l4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, l2]
      norm_num
    rw [levelL, levelL, l2] at k2
    rw [levelL, levelL, l4] at k4
    have : 1 / ξ ≠ 0 := one_div_ne_zero hξ
    exact this (by linarith)
  · have k : n ((1, S) ::ₘ {(1, S₀)}) = 2 := by
      rw [nc, n1]
      norm_num
    show peoplePower (n ((1, S) ::ₘ {(1, S₀)})) X _ ≤ _
    rw [k]
    exact peoplePower_cons_le two_pos X one_pos S (isPeople_one one_pos h₀)

/-- **The axiom on a common further outlook cannot be left out**: add up another lack of power over
the humans, `2^(−X) + 4^(−X)`.

* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `ho`: `GoalFree.Outlook.AxiomOneAfterOther X`
* `σ`: the kind of outlook (implicit)
* `X`: the metric for one human (implicit), with `ho`: the powers of two unrelated outlooks add up
* `hv`: every number from 0 on is the power of a sound outlook

The result is a value of groups that meets the other axioms on several persons and not this one, and
is `X` for one human alone. -/
theorem people_alike_needed (ho : Outlook.AxiomOneAfterOther X)
    (hv : ∀ x, 0 ≤ x → ∃ T : σ, Outlook.Ok T ∧ X T = x) : ∃ Φ : Multiset (ℝ × σ) → ℝ,
      alone Φ = X ∧ AxiomPeopleSplit Φ ∧ AxiomPeopleSeparable Φ ∧ ¬ AxiomPeopleAlike Φ ∧
        AxiomPeopleNoComp Φ := by
  obtain ⟨S₀, h₀, e₀⟩ := hv 0 le_rfl
  obtain ⟨T₁, h₁, e₁⟩ := hv 1 zero_le_one
  obtain ⟨y, hy⟩ : ∃ y : Multiset (ℝ × σ) → ℝ, ∀ m, y m =
      (m.map fun q => q.1 * twoLow (X q.2)).sum := ⟨_, fun _ => rfl⟩
  have yc : ∀ q m, y (q ::ₘ m) = q.1 * twoLow (X q.2) + y m := fun q m => by
    rw [hy, hy, Multiset.map_cons, Multiset.sum_cons]
  have y1 : ∀ (w : ℝ) (S : σ), y {(w, S)} = w * twoLow (X S) := fun w S => by
    rw [hy, Multiset.map_singleton, Multiset.sum_singleton]
  have ypos : ∀ {m}, IsPeople m → 0 < y m := fun {m} h => by
    rw [hy]
    exact h.sum_pos fun q hq => mul_pos (h.member q hq).1 (twoLow_pos _)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Multiset (ℝ × σ) → ℝ, (∀ m, 0 < y m → twoLow (Φ m) = y m) ∧
      ∀ m m', y m = y m' → Φ m = Φ m' :=
    ⟨fun m => Function.invFun twoLow (y m), fun m h => Function.invFun_eq (exists_twoLow h),
      fun m m' e => congrArg (Function.invFun twoLow) e⟩
  have le_iff : ∀ {m m'}, 0 < y m → 0 < y m' → (Φ m ≤ Φ m' ↔ y m' ≤ y m) := fun {m m'} h h' => by
    rw [← hΦ.1 m h, ← hΦ.1 m' h', twoLow_strictAnti.le_iff_ge]
  have hal : ∀ S, alone Φ S = X S := fun S => twoLow_strictAnti.injective (by
    have p : 0 < y {(1, S)} := by
      rw [y1, one_mul]
      exact twoLow_pos _
    exact (hΦ.1 _ p).trans (by rw [y1, one_mul]))
  refine ⟨Φ, funext hal, fun w w' S m _ => hΦ.2 _ _ (by rw [yc, yc, yc]; ring),
    fun w S m m' hw _ hm hm' => ?_, fun h => ?_,
    1, Φ {(1, S₀)}, {(1, S₀)}, one_pos, isPeople_one one_pos h₀, fun S _ => ?_⟩
  · have p := mul_pos hw (twoLow_pos (X S))
    rw [le_iff (by rw [yc]; exact add_pos p (ypos hm)) (by rw [yc]; exact add_pos p (ypos hm')),
      le_iff (ypos hm) (ypos hm'), yc, yc, add_le_add_iff_left]
  · -- two humans with the power 0, who then both gain the power 1
    obtain ⟨v0, v1, _⟩ := twoLow_values
    have g := isPeople_one two_pos h₀
    have e := h T₁ _ h₁ g
    have k : y (alike T₁ {(2, S₀)}) = 3 / 2 := by
      rw [alike, Multiset.map_singleton, y1, ho _ _ h₀ h₁, e₀, e₁, zero_add, v1]
      norm_num
    have g1 := hΦ.1 _ (ypos g)
    have g2 := hΦ.1 (alike T₁ {(2, S₀)}) (by rw [k]; norm_num)
    rw [y1, e₀, v0] at g1
    rw [k, e, hal, e₁] at g2
    have l1 : lowOf 1 1 = 1 / 2 := by
      rw [lowOf, mul_one, Real.rpow_neg_one]
      norm_num
    obtain ⟨u, hu⟩ : ∃ u, u = lowOf 1 (Φ {(2, S₀)}) := ⟨_, rfl⟩
    rw [twoLow, lowOf_two, ← hu] at g1
    rw [twoLow, lowOf_two, lowOf_add, l1, ← hu] at g2
    have k1 : u = 2 := by linarith
    rw [k1] at g1
    norm_num at g1
  · have g := isPeople_one one_pos h₀
    have p := mul_pos one_pos (twoLow_pos (X S))
    rw [le_iff (by rw [yc]; exact add_pos p (ypos g)) (ypos g), yc]
    exact le_add_of_nonneg_left p.le

/-- **"No compensation" cannot be left out**: take the exponent −1.

* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `ho`: `GoalFree.Outlook.AxiomOneAfterOther X`
* `σ`: the kind of outlook (implicit)
* `X`: the metric for one human (implicit), with `ho`: the powers of two unrelated outlooks add up
* `hv`: every number from 0 on is the power of a sound outlook

The result is a value of groups that meets the other axioms on several persons and not this one, and
is `X` for one human alone. -/
theorem people_noComp_needed (ho : Outlook.AxiomOneAfterOther X)
    (hv : ∀ x, 0 ≤ x → ∃ T : σ, Outlook.Ok T ∧ X T = x) : ∃ Φ : Multiset (ℝ × σ) → ℝ,
      alone Φ = X ∧ AxiomPeopleSplit Φ ∧ AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧
        ¬ AxiomPeopleNoComp Φ := by
  have h1 : (-1 : ℝ) ≠ 0 := by norm_num
  have hP := peoplePower_axioms h1 ho
  refine ⟨peoplePower (-1) X, funext (alone_peoplePower h1 X), hP.split, hP.separable, hP.alike,
    fun h => ?_⟩
  have e := (peoplePower_noComp_iff h1 fun b => by
    obtain ⟨T, hT, eT⟩ := hv (|b| + 1) (by positivity)
    exact ⟨T, hT, by rw [eT]; linarith [le_abs_self b]⟩).1 h
  norm_num at e

end GoalFree

end SafeAgents
