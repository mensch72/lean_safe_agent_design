import Trial.GoalFree.People

/-!
# Trial: the power of all, characterised without goals

The theorems on several persons (`People.lean`), for any list of axioms on one human.

* `exists_value`: with the shared axioms, and a mean in bits or of a positive order after a lot that
  is seen, every number from 0 on is the power of some situation.
* **`people_iff_of`**: take a list of axioms on a metric for one human that gives this, and with
  which the powers of two unrelated situations add up. A value `Φ` of groups meets the axioms on
  several persons, "no compensation", and the list for one human alone, exactly if
  `Φ(m) = −(1/ξ) log₂ ∑ w 2^(−ξ X(S))` with `ξ > 0` and a metric `X` that meets the list.
* **`people_iff`**: with the list `GoalFreeAxioms` this is the power of all of the published note,
  `X = power ζ r`; no axiom names a goal or a separate metric for one human.
* `people_reg_iff`: with the list `RegAxioms`, `X` is `regKlyubin ζ r`.
* `people_family_iff`: with the list of `family_iff`, `X` is a metric of the family between the two.
* `people_numbers`, `people_family_numbers`: the numbers are determined.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

namespace GoalFree

open WholeAgg WholeLow

/-! ### Every number from 0 on is a power -/

section OneHuman

variable {X : Situation → ℝ}

/-- some situation has the power `n a`, if some situation has the power `a`.

* `hX`, `hS`: `GoalFree.AxiomsShared X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: the shared axioms
* `S`: the situation (implicit), with `hS`: sound
* `n`: the number of repetitions

The result is a situation with this power. -/
theorem exists_multiple (hX : AxiomsShared X) {S : Situation} (hS : S.Ok) (n : ℕ) :
    ∃ T : Situation, T.Ok ∧ X T = n * X S := by
  induction n with
  | zero => exact ⟨sure 1 0, ok_sure one_pos le_rfl, by rw [sureWorld_of hX]; simp⟩
  | succ n ih =>
    obtain ⟨T, hT, e⟩ := ih
    refine ⟨T.andThen S, hT.andThen hS, ?_⟩
    rw [hX.oneAfterOther T S hT hS, e, Nat.cast_succ]
    ring

/-- **Every number from 0 on is the power of some situation**, if after a lot that is seen the
metric takes the mean in bits or of a positive order.

* `hX`, `hS`, `h0`, `hx`: `GoalFree.AxiomsShared X`; `S.Ok`; `0 < X S`; `0 ≤ x`
* `hl`: `GoalFree.AxiomSeenLotBits X ∨ ∃ β, 0 < β ∧ GoalFree.AxiomSeenLotMean β X`
* `X`: the metric (implicit), with `hX`: the shared axioms, `hl`: the mean
* `S`: a situation (implicit), with `hS`: sound, `h0`: its power is positive
* `x`: the number (implicit), with `hx`: not negative

The result is a situation with this power. -/
theorem exists_value (hX : AxiomsShared X)
    (hl : AxiomSeenLotBits X ∨ ∃ β, 0 < β ∧ AxiomSeenLotMean β X) {S : Situation} (hS : S.Ok)
    (h0 : 0 < X S) {x : ℝ} (hx : 0 ≤ x) : ∃ T : Situation, T.Ok ∧ X T = x := by
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  have s1 : X (sure 1 0) = 0 := sureWorld_of hX
  rcases hx.eq_or_lt with rfl | hx
  · exact ⟨_, o1, s1⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (x / X S)
  obtain ⟨T, hT, e⟩ := exists_multiple hX hS n
  have hlt : x < X T := by
    rw [e]
    exact (div_lt_iff₀ h0).1 hn
  -- the lot gives `T` with the chance `t` and otherwise nothing
  have lawful : ∀ {t : ℝ}, 0 < t → t < 1 → (∀ b : Bool, 0 < cond b t (1 - t)) ∧
      ∑ b : Bool, cond b t (1 - t) = 1 := fun {t} h1 h2 =>
    ⟨fun b => by cases b <;> [exact sub_pos.2 h2; exact h1], by
      rw [Fintype.sum_bool]
      exact add_sub_cancel t 1⟩
  have ok : ∀ b, (cond b T (sure 1 0)).Ok := ok_cond hT o1
  rcases hl with hb | ⟨β, hβ, hm⟩
  · have hT0 : 0 < X T := hx.trans hlt
    obtain ⟨p, q⟩ := lawful (div_pos hx hT0) ((div_lt_one hT0).2 hlt)
    refine ⟨lot (fun b : Bool => cond b (x / X T) (1 - x / X T)) fun b => cond b T (sure 1 0),
      ok_lot p q ok, ?_⟩
    rw [hb Bool _ _ p q ok, Fintype.sum_bool]
    show x / X T * X T + (1 - x / X T) * X (sure 1 0) = x
    rw [s1, mul_zero, add_zero, div_mul_cancel₀ _ hT0.ne']
  · have k1 : (1 : ℝ) < 2 ^ (β * x) := Real.one_lt_rpow one_lt_two (mul_pos hβ hx)
    have k2 : (2 : ℝ) ^ (β * x) < 2 ^ (β * X T) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left hlt hβ)
    have k3 : (0 : ℝ) < 2 ^ (β * X T) - 1 := by linarith
    obtain ⟨t, ht⟩ : ∃ t, t = ((2 : ℝ) ^ (β * x) - 1) / (2 ^ (β * X T) - 1) := ⟨_, rfl⟩
    have t1 : 0 < t := ht ▸ div_pos (by linarith) k3
    have t2 : t < 1 := by
      rw [ht, div_lt_one k3]
      linarith
    obtain ⟨p, q⟩ := lawful t1 t2
    refine ⟨lot (fun b : Bool => cond b t (1 - t)) fun b => cond b T (sure 1 0), ok_lot p q ok, ?_⟩
    have v := hm Bool _ _ p q ok
    rw [Fintype.sum_bool] at v
    replace v : (2 : ℝ) ^ (β * X (lot (fun b : Bool => cond b t (1 - t)) fun b =>
        cond b T (sure 1 0))) = t * 2 ^ (β * X T) + (1 - t) * 2 ^ (β * X (sure 1 0)) := v
    rw [s1, mul_zero, Real.rpow_zero, mul_one] at v
    have v' : t * (2 : ℝ) ^ (β * X T) + (1 - t) = 2 ^ (β * x) := by
      have := div_mul_cancel₀ ((2 : ℝ) ^ (β * x) - 1) k3.ne'
      rw [← ht] at this
      linarith
    rw [v'] at v
    have w := congrArg (Real.logb 2) v
    rw [Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num)] at w
    exact mul_left_cancel₀ hβ.ne' w

end OneHuman

/-! ### The form meets the axioms -/

variable {σ : Type*} [Outlook σ] {X : σ → ℝ} {Φ : Multiset (ℝ × σ) → ℝ}

omit [Outlook σ] in
/-- the powers of a group matter only for the situations in it.

* `σ`: the situations that a person can be in (implicit)
* `h`: `∀ q ∈ m, X q.2 = Y q.2`
* `ξ`: the exponent (implicit)
* `X`, `Y`: two metrics for one human (implicit)
* `m`: the group (implicit), with `h`: the metrics agree on its situations

The result is the equation of the two values. -/
theorem peoplePower_congr {ξ : ℝ} {X Y : σ → ℝ} {m : Multiset (ℝ × σ)}
    (h : ∀ q ∈ m, X q.2 = Y q.2) : peoplePower ξ X m = peoplePower ξ Y m :=
  congrArg (aggOf ξ) (Multiset.map_congr rfl fun q hq => by rw [h q hq])

omit [Outlook σ] in
/-- for one human alone the form gives the metric for one human.

* `σ`: the situations that a person can be in (implicit)
* `hξ`: `ξ ≠ 0`
* `ξ`: the exponent (implicit), with `hξ`: not 0
* `X`: the metric for one human
* `S`: the situation

The result is `alone (peoplePower ξ X) S = X S`. -/
theorem alone_peoplePower {ξ : ℝ} (hξ : ξ ≠ 0) (X : σ → ℝ) (S : σ) :
    alone (peoplePower ξ X) S = X S := by
  rw [alone, peoplePower, Multiset.map_singleton, aggOf_one hξ]

/-- the sum of the lacks of power of a group is positive.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hm`: `GoalFree.IsPeople m`
* `ξ`: the exponent
* `X`: the metric for one human
* `m`: the group (implicit), with `hm`

The result is the inequality. -/
theorem peopleLow_pos (ξ : ℝ) (X : σ → ℝ) {m : Multiset (ℝ × σ)}
    (hm : IsPeople m) : 0 < aggLow ξ (m.map fun q => (q.1, X q.2)) :=
  aggLow_pos ξ (fun e => hm.ne_zero (Multiset.map_eq_zero.1 e)) fun r hr => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hr
    exact (hm.member p hp).1

/-- **the form meets the axioms on several persons**, for an exponent of either sign.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hξ`, `hX`: `ξ ≠ 0`; `GoalFree.Outlook.AxiomOneAfterOther X`
* `ξ`: the exponent (implicit), with `hξ`: not 0
* `X`: the metric for one human (implicit), with `hX`: the powers of two unrelated situations add up

The result is `PeopleAxioms (peoplePower ξ X)`. -/
theorem peoplePower_axioms {ξ : ℝ} (hξ : ξ ≠ 0) (hX : Outlook.AxiomOneAfterOther X) :
    PeopleAxioms (peoplePower ξ X) where
  split w w' S m _ := by
    simp only [peoplePower, aggOf, Multiset.map_cons, aggLow_cons]
    refine congrArg (levelL ξ) ?_
    ring
  separable w S m m' hw _ hm hm' := by
    have hp := mul_pos hw (lowOf_pos ξ (X S))
    have h1 := peopleLow_pos ξ X hm
    have h2 := peopleLow_pos ξ X hm'
    simp only [peoplePower, aggOf, Multiset.map_cons, aggLow_cons]
    rcases lt_or_gt_of_ne hξ with h | h
    · rw [levelL_le_iff_neg h (add_pos hp h1) (add_pos hp h2), levelL_le_iff_neg h h1 h2,
        add_le_add_iff_left]
    · rw [levelL_le_iff h (add_pos hp h1) (add_pos hp h2), levelL_le_iff h h1 h2,
        add_le_add_iff_left]
  alike T m hT hm := by
    have e : (alike T m).map (fun q => (q.1, X q.2)) = raise (X T) (m.map fun q => (q.1, X q.2)) :=
      by
        rw [alike, raise, Multiset.map_map, Multiset.map_map]
        exact Multiset.map_congr rfl fun q hq => by
          simp only [Function.comp]
          rw [hX _ _ (hm.member q hq).2 hT]
    rw [alone_peoplePower hξ, peoplePower, e, aggOf, aggLow_raise,
      levelL_mul ξ (lowOf_pos ξ _) (peopleLow_pos ξ X hm), levelL_lowOf hξ, add_comm]
    rfl

/-- for a positive exponent a further player never raises the power of all.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hξ`, `hw`, `hm`: `0 < ξ`; `0 < w`; `GoalFree.IsPeople m`
* `ξ`: the exponent (implicit), with `hξ`: positive
* `X`: the metric for one human
* `w`: the number of humans of the further player (implicit), with `hw`: positive
* `S`: their situation
* `m`: the group (implicit), with `hm`

The result is the inequality. -/
theorem peoplePower_cons_le {ξ : ℝ} (hξ : 0 < ξ) (X : σ → ℝ) {w : ℝ} (hw : 0 < w)
    (S : σ) {m : Multiset (ℝ × σ)} (hm : IsPeople m) :
    peoplePower ξ X ((w, S) ::ₘ m) ≤ peoplePower ξ X m := by
  have hp := mul_pos hw (lowOf_pos ξ (X S))
  have h1 := peopleLow_pos ξ X hm
  simp only [peoplePower, aggOf, Multiset.map_cons, aggLow_cons]
  rw [levelL_le_iff hξ (add_pos hp h1) h1]
  linarith

/-- for a negative exponent the power of all is at least that of each player.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hξ`, `hw`, `hm`: `ξ < 0`; `0 < w`; `GoalFree.IsPeople m`
* `ξ`: the exponent (implicit), with `hξ`: negative
* `X`: the metric for one human
* `w`: the number of humans of one player (implicit), with `hw`: positive
* `S`: their situation
* `m`: the other players (implicit), with `hm`

The result is the inequality. -/
theorem le_peoplePower_cons {ξ : ℝ} (hξ : ξ < 0) (X : σ → ℝ) {w : ℝ} (hw : 0 < w)
    (S : σ) {m : Multiset (ℝ × σ)} (hm : IsPeople m) :
    levelL ξ w + X S ≤ peoplePower ξ X ((w, S) ::ₘ m) := by
  rw [peoplePower, Multiset.map_cons]
  exact le_aggOf_cons_of_neg hξ hw _ fun r hr => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hr
    exact (hm.member p hp).1

/-- **no compensation says that the exponent is positive**, if the metric for one human is not
bounded.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hξ`, `hX`: `ξ ≠ 0`; `∀ (b : ℝ), ∃ S, GoalFree.Outlook.Ok S ∧ b < X S`
* `ξ`: the exponent (implicit), with `hξ`: not 0
* `X`: the metric for one human (implicit), with `hX`: it exceeds every bound

The result is `AxiomPeopleNoComp (peoplePower ξ X) ↔ 0 < ξ`. -/
theorem peoplePower_noComp_iff {ξ : ℝ} (hξ : ξ ≠ 0) (hX : ∀ b, ∃ S : σ, Outlook.Ok S ∧ b < X S) :
    AxiomPeopleNoComp (peoplePower ξ X) ↔ 0 < ξ := by
  constructor
  · rintro ⟨w, B, m, hw, hm, hB⟩
    by_contra hcon
    have hneg : ξ < 0 := lt_of_le_of_ne (not_lt.1 hcon) hξ
    obtain ⟨S, hS, hb⟩ := hX (B - levelL ξ w)
    linarith [le_peoplePower_cons hneg X hw S hm, hB S hS]
  · intro h
    obtain ⟨S₁, h₁, _⟩ := hX 0
    have hm := isPeople_one one_pos h₁
    exact ⟨1, _, _, one_pos, hm, fun S _ => peoplePower_cons_le h X one_pos S hm⟩

/-! ### The characterisation, for any list on one human -/

/-- the axioms on several persons read a value only on groups.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `hΨ`: `GoalFree.PeopleAxioms Ψ`
* `Φ`: the value of a group (implicit)
* `Ψ`: another one (implicit), with `hΨ`: it meets the axioms
* `h`: the two agree on all groups

The result is `PeopleAxioms Φ`. -/
theorem PeopleAxioms.congr {Ψ : Multiset (ℝ × σ) → ℝ} (hΨ : PeopleAxioms Ψ)
    (h : ∀ m, IsPeople m → Φ m = Ψ m) : PeopleAxioms Φ where
  split w w' S m hm := by
    have h1 := hm.member (w, S) (Multiset.mem_cons_self _ _)
    have h2 := hm.member (w', S) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have hm' : IsPeople ((w + w', S) ::ₘ m) := ⟨Multiset.cons_ne_zero, fun q hq => by
      rcases Multiset.mem_cons.1 hq with rfl | hq
      · exact ⟨add_pos h1.1 h2.1, h1.2⟩
      · exact hm.member q (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hq))⟩
    rw [h _ hm, h _ hm', hΨ.split w w' S m hm]
  separable w S m m' hw hS hm hm' := by
    have c : ∀ {n : Multiset (ℝ × σ)}, IsPeople n → IsPeople ((w, S) ::ₘ n) := fun hn => by
      rw [← Multiset.singleton_add]
      exact (isPeople_one hw hS).add hn
    rw [h _ (c hm), h _ (c hm'), h _ hm, h _ hm']
    exact hΨ.separable w S m m' hw hS hm hm'
  alike T m hT hm := by
    rw [h _ (hm.alike hT), h _ hm, alone, h _ (isPeople_one one_pos hT)]
    exact hΨ.alike T m hT hm

/-- **The power of all, for any list of axioms on one human.** The axioms on several persons, "no
compensation", and the list for one human alone hold together exactly for the form
`−(1/ξ) log₂ ∑ w 2^(−ξ X(S))` with `ξ > 0` and a metric `X` that meets the list.

* `σ`: the situations that a person can be in (implicit)
* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `A`: the list, a property of a metric for one human (implicit), with
  * `h1`: it says that the powers of two unrelated situations add up
  * `h2`: it gives every number from 0 on as the power of some situation
  * `h3`: it reads a metric only on sound situations
* `Φ`: the value of a group

The result is the equivalence. -/
theorem people_iff_of {A : (σ → ℝ) → Prop} (h1 : ∀ X, A X → Outlook.AxiomOneAfterOther X)
    (h2 : ∀ X, A X → ∀ x, 0 ≤ x → ∃ T : σ, Outlook.Ok T ∧ X T = x)
    (h3 : ∀ X Y, (∀ S : σ, Outlook.Ok S → X S = Y S) → A Y → A X)
    (Φ : Multiset (ℝ × σ) → ℝ) :
    (PeopleAxioms Φ ∧ AxiomPeopleNoComp Φ ∧ A (alone Φ)) ↔
      ∃ (ξ : ℝ) (X : σ → ℝ), 0 < ξ ∧ A X ∧
        ∀ m, IsPeople m → Φ m = peoplePower ξ X m := by
  have big : ∀ X, A X → ∀ b, ∃ S : σ, Outlook.Ok S ∧ b < X S := fun X hX b => by
    obtain ⟨T, hT, e⟩ := h2 X hX (|b| + 1) (by positivity)
    exact ⟨T, hT, by rw [e]; linarith [le_abs_self b]⟩
  constructor
  · rintro ⟨hp, hn, ha⟩
    obtain ⟨ξ, hξ, e⟩ := people_form hp (h2 _ ha)
    have hn' : AxiomPeopleNoComp (peoplePower ξ (alone Φ)) := by
      obtain ⟨w, B, m, hw, hm, hB⟩ := hn
      exact ⟨w, B, m, hw, hm, fun S hS => by
        have hc : IsPeople ((w, S) ::ₘ m) := by
          rw [← Multiset.singleton_add]
          exact (isPeople_one hw hS).add hm
        rw [← e _ hc]
        exact hB S hS⟩
    exact ⟨ξ, alone Φ, (peoplePower_noComp_iff hξ (big _ ha)).1 hn', ha, e⟩
  · rintro ⟨ξ, X, hξ, hX, e⟩
    refine ⟨(peoplePower_axioms hξ.ne' (h1 X hX)).congr e, ?_, h3 _ X (fun S hS => ?_) hX⟩
    · obtain ⟨w, B, m, hw, hm, hB⟩ := (peoplePower_noComp_iff hξ.ne' (big X hX)).2 hξ
      exact ⟨w, B, m, hw, hm, fun S hS => by
        have hc : IsPeople ((w, S) ::ₘ m) := by
          rw [← Multiset.singleton_add]
          exact (isPeople_one hw hS).add hm
        rw [e _ hc]
        exact hB S hS⟩
    · rw [alone, e _ (isPeople_one one_pos hS)]
      exact alone_peoplePower hξ.ne' X S

end GoalFree

end SafeAgents
