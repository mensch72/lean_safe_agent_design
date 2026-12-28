import Trial.Rules.HierActual

/-!
# Births that cost others something

A robot decides whether somebody is born. If so, somebody who lives now will have less power, for
example because the robot will care for the new person, too. What does each way to count say to
this?

* **`OpenHier.care_seen`**: if everybody counts, those who are never born included, the birth is the
  more likely choice exactly if what it gives the new person is more than what it costs the other
  one (`OpenHier.careGain`, `OpenHier.careCost`). If somebody who is never born adds nothing, it is
  the less likely choice, however much power the new person would have. This is so if those count
  who live there, or those who live now, or both, and under the asymmetry.
* **`OpenHier.care_will`**: under the necessitarian view the birth is the less likely choice, too.
  Under the actualist view it is the more likely one exactly if the cost is less than the gain times
  the chance of this birth itself. So the more likely the robot makes the birth, the more speaks for
  it.
* **`OpenHier.care_level`**: with a critical level the birth is the more likely choice exactly if
  the new person has so much more power than this level that it makes up for the cost.

So a robot that counts only who lives now, or who will live in any case, avoids the birth of persons
whom it would later help at a cost to others. After the birth it counts them like everybody else.
-/

namespace SafeAgents.OpenHier

open Births (PersonTerm asymTerm)
open WholeLow (lowOf lowOf_pos)

variable {H : Type} [Fintype H] [DecidableEq H] {m : MetricPar} {ω : H → ℝ} {v : Bool → H → ℝ}
  {now : H → Bool} {there : Bool → H → Bool} {g k : H} {len : Sit Unit Fork → ℝ}

/-- **A birth that affects somebody else, too**: the robot decides whether the person `k` is born,
and the power of the person `g`, who lives in any case, can depend on it.

* `H`: the persons (implicit)
* `[DecidableEq H]`: equality of persons is decided
* `g`, `k`: the person who lives in any case, and the one who may be born
* `ω`, `v`: the number of humans for whom each person stands, and what each person can choose from
  after each action
* `now`, `there`: who lives at the start, and who lives after which action

The result is the assumption. -/
structure Care (g k : H) (ω : H → ℝ) (v : Bool → H → ℝ) (now : H → Bool)
    (there : Bool → H → Bool) : Prop where
  /-- nobody else is affected -/
  only : Only {g, k} ω v now there
  /-- they are two persons -/
  ne : g ≠ k
  /-- the first one lives now -/
  now_g : now g = true
  /-- and in any case later -/
  there_g : ∀ a, there a g = true
  /-- the other person does not live yet -/
  now_k : now k = false
  /-- he or she will live after the first choice -/
  born : there true k = true
  /-- and not after the second one -/
  not_born : there false k = false
  /-- who is not born has no power -/
  none : v false k = 1

/-- What the birth costs the person `g` who lives already: how much larger the lack of power is.

* `H`: the persons (implicit)
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action
* `g`: the person who lives in any case

The result is a number. -/
noncomputable def careCost (m : MetricPar) (ω : H → ℝ) (v : Bool → H → ℝ) (g : H) : ℝ :=
  ω g * (lowOf m.ξ (levelI m.ζ (v true g)) - lowOf m.ξ (levelI m.ζ (v false g)))

/-- What the birth gives the person who is born, against having no power.

* `H`: the persons (implicit)
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action
* `k`: the person who may be born

The result is a number. -/
noncomputable def careGain (m : MetricPar) (ω : H → ℝ) (v : Bool → H → ℝ) (k : H) : ℝ :=
  ω k * (1 - lowOf m.ξ (levelI m.ζ (v true k)))

omit [Fintype H] in
/-- The birth costs the person `g` something exactly if it takes power from this person.

* `H`, `[DecidableEq H]`, `ω`, `v`, `now`, `there`, `g`, `k`: as in `Care`
* `m`: the example: the parameters of the metric, the numbers of humans, and what each person can
  choose from after each action (implicit)
* `hξ`: the exponent for persons is positive
* `hC`: only these two are affected, and the robot decides whether the second one is born

The result is an equivalence. -/
theorem careCost_pos (hξ : 0 < m.ξ) (hC : Care g k ω v now there) :
    0 < careCost m ω v g ↔ levelI m.ζ (v true g) < levelI m.ζ (v false g) := by
  rw [careCost, mul_pos_iff_of_pos_left (hC.only.pos g), sub_pos, WholeLow.lowOf_lt_iff hξ]

/-- **When the birth is the more likely choice, and when the less likely one**, for any way to count
in which each person adds a term that reads the power and who lives now and there.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `[DecidableEq H]`: equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `g`, `k`: the person who lives in any case, and the one who may be born (implicit)
* `len`, `hm`: how long each end counts; it is the same for both ends, and the parameters are
  positive
* `hC`: only these two are affected, and the robot decides whether the second one is born
* `T`, `h0`, `h1`: the term of a person, not negative; it is positive for who lives now and there
* `p`, `hp`: the robot's behaviour; it follows the soft rule for this way to count

The result is two equivalences. -/
theorem care_iff (hm : EqualEnds m len) (hC : Care g k ω v now there) {T : PersonTerm}
    (h0 : ∀ q x, 0 ≤ T q x) (h1 : ∀ x, 0 < T (true, true) x) {p : Sit Unit Fork → Bool → ℝ}
    (hp : ((choice m ω v).byTerm (choice_ok m ω v)
      ((choice m ω v).seenTerm T (aliveAt now there)) len).Follows p) :
    (p start false < p start true ↔
      ω g * (T (true, true) (levelI m.ζ (v true g)) - T (true, true) (levelI m.ζ (v false g))) <
        ω k * (T (false, false) (levelI m.ζ 1) - T (false, true) (levelI m.ζ (v true k)))) ∧
    (p start true < p start false ↔
      ω k * (T (false, false) (levelI m.ζ 1) - T (false, true) (levelI m.ζ (v true k))) <
      ω g * (T (true, true) (levelI m.ζ (v true g)) - T (true, true) (levelI m.ζ (v false g)))) :=
          by
  have key := seen_iff hm hC.only h0 h1 hp
  have hs : ∀ f : H → ℝ, ∑ h ∈ {g, k}, f h = f g + f k := fun f => Finset.sum_pair hC.ne
  constructor
  · rw [key, hs, hs, hC.now_g, hC.there_g, hC.there_g, hC.now_k, hC.born, hC.not_born, hC.none]
    constructor <;> intro h <;> linarith
  · rw [key, hs, hs, hC.now_g, hC.there_g, hC.there_g, hC.now_k, hC.born, hC.not_born, hC.none]
    constructor <;> intro h <;> linarith

/-- **Births that cost others something**: if everybody counts, the birth is the more likely choice
exactly if the cost is less than the gain. If somebody who is never born adds nothing, and under the
asymmetry, it is the less likely choice.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `[DecidableEq H]`: equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `g`, `k`: the person who lives in any case, and the one who may be born (implicit)
* `len`, `hm`: how long each end counts; it is the same for both ends, and the parameters are
  positive
* `hC`: only these two are affected, and the robot decides whether the second one is born
* `hc`: the birth costs the other person something
* `p`: the robot's behaviour; it follows the soft rule for this way to count (implicit)

The result is the three statements. -/
theorem care_seen (hm : EqualEnds m len) (hC : Care g k ω v now there) (hc : 0 < careCost m ω v g)
    {p : Sit Unit Fork → Bool → ℝ} :
    (((choice m ω v).byTerm (choice_ok m ω v) ((choice m ω v).seenTerm
      (seenBy (fun _ => true) m.ξ) (aliveAt now there)) len).Follows p →
        (p start false < p start true ↔ careCost m ω v g < careGain m ω v k)) ∧
    (∀ c : Births.SeenKind → Bool, c (true, true) = true → c (false, false) = false →
      ((choice m ω v).byTerm (choice_ok m ω v) ((choice m ω v).seenTerm
        (seenBy c m.ξ) (aliveAt now there)) len).Follows p → p start true < p start false) ∧
    (∀ b, ((choice m ω v).byTerm (choice_ok m ω v) ((choice m ω v).seenTerm
      (asymTerm m.ξ b) (aliveAt now there)) len).Follows p → p start true < p start false) := by
  have h1 : lowOf m.ξ (levelI m.ζ 1) = 1 := by
    rw [levelI, Real.logb_one, mul_zero, WholeLow.lowOf_zero]
  have hk := hC.only.pos k
  refine ⟨fun hp => ?_, fun c c1 c2 hp => ?_, fun b hp => ?_⟩
  · have h := (care_iff hm hC (T := seenBy (fun _ => true) m.ξ)
      (fun q x => by unfold seenBy; split_ifs; exacts [(lowOf_pos _ _).le, le_rfl])
      (fun x => by unfold seenBy; rw [ite_eq_left rfl]; exact lowOf_pos _ _) hp).1
    simp only [seenBy, ite_true, h1] at h
    exact h
  · refine (care_iff hm hC (T := seenBy c m.ξ)
      (fun q x => by unfold seenBy; split_ifs; exacts [(lowOf_pos _ _).le, le_rfl])
      (fun x => by unfold seenBy; rw [ite_eq_left c1]; exact lowOf_pos _ _) hp).2.2 ?_
    have h2 : 0 ≤ seenBy c m.ξ (false, true) (levelI m.ζ (v true k)) := by
      unfold seenBy
      split_ifs
      exacts [(lowOf_pos _ _).le, le_rfl]
    have h3 : seenBy c m.ξ (false, false) (levelI m.ζ 1) = 0 := ite_eq_right (by rw [c2]; decide)
    have h4 : ∀ x, seenBy c m.ξ (true, true) x = lowOf m.ξ x := fun x => ite_eq_left c1
    rw [h3, h4, h4]
    exact (mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith)).trans_lt hc
  · refine (care_iff hm hC (T := asymTerm m.ξ b) (asym_nonneg m.ξ b)
      (fun x => (Births.asym_apply m.ξ b x).1 true ▸ lowOf_pos _ _) hp).2.2 ?_
    rw [(Births.asym_apply _ _ _).1, (Births.asym_apply _ _ _).1, (Births.asym_apply _ _ _).2.1,
      (Births.asym_apply _ _ _).2.2]
    exact (mul_nonpos_of_nonneg_of_nonpos hk.le
      (by linarith [le_max_right (lowOf m.ξ (levelI m.ζ (v true k)) - lowOf m.ξ b) 0])).trans_lt hc

/-- **Births that cost others something, under two more views**: under the necessitarian view the
birth is the less likely choice; under the actualist view it is the more likely one exactly if the
cost is less than the gain times the chance of the birth.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `[DecidableEq H]`: equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `g`, `k`: the person who lives in any case, and the one who may be born (implicit)
* `len`, `hm`: how long each end counts; it is the same for both ends, and the parameters are
  positive
* `hC`: only these two are affected, and the robot decides whether the second one is born
* `hc`: the birth costs the other person something
* `p`: the robot's behaviour; it follows the soft rule for this way to count (implicit)

The result is the two statements. -/
theorem care_will (hm : EqualEnds m len) (hC : Care g k ω v now there) (hc : 0 < careCost m ω v g)
    {p : Sit Unit Fork → Bool → ℝ} :
    (((choice m ω v).byTerm (choice_ok m ω v) ((choice m ω v).sureTerm (aliveAt now there))
      len).Follows p → p start true < p start false) ∧
    ((choice m ω v).FitsActual (choice_ok m ω v) (aliveAt now there) len p →
      (p start false < p start true ↔ careCost m ω v g < p start true * careGain m ω v k)) := by
  have h1 : lowOf m.ξ (levelI m.ζ 1) = 1 := by
    rw [levelI, Real.logb_one, mul_zero, WholeLow.lowOf_zero]
  have hs : ∀ f : H → ℝ, ∑ h ∈ {g, k}, f h = f g + f k := fun f => Finset.sum_pair hC.ne
  unfold careCost at hc ⊢
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rw [sure_iff hm hC.only hp, hs, hs, hC.now_g, hC.now_k, hC.not_born]
    simp only [true_or, ite_true, Bool.false_eq_true, and_false, or_false, ite_false, mul_one,
      mul_zero, zero_mul, add_zero]
    linarith
  · have h2 : counts now there (p start) g = 1 := ite_eq_left hC.now_g
    have h3 : counts now there (p start) k = p start true := by
      unfold counts
      rw [hC.now_k, ite_eq_right Bool.false_ne_true, Fintype.sum_bool, hC.born, hC.not_born,
        ite_eq_left rfl, ite_eq_right Bool.false_ne_true, mul_one, mul_zero, add_zero]
    rw [actual_iff hm hC.only hp, hs, hs, h2, h3, hC.none, h1, careGain]
    constructor <;> intro h <;> linarith

/-- **Births that cost others something, with a critical level**: the birth is the more likely
choice exactly if the lack of the new person is less than the one at the critical level by more than
the cost.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `[DecidableEq H]`: equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `g`, `k`: the person who lives in any case, and the one who may be born (implicit)
* `len`, `hm`: how long each end counts; it is the same for both ends, and the parameters are
  positive
* `hC`: only these two are affected, and the robot decides whether the second one is born
* `c`: the critical level (implicit)
* `b`, `hb`: the number that `signedPow` uses for negative arguments, positive
* `f`, `hf`: how the lack is turned into the value of an action; less lack is better
* `p`, `hp`: the robot's behaviour; it follows the soft rule for this way to count

The result is an equivalence. -/
theorem care_level (hm : EqualEnds m len) (hC : Care g k ω v now there) {c b : ℝ} (hb : 0 < b)
    {f : Sit Unit Fork → ℝ → ℝ} (hf : StrictAnti (f start)) {p : Sit Unit Fork → Bool → ℝ}
    (hp : (levelLack m ω v now there len c b).FollowsBy f p) :
    p start false < p start true ↔
      careCost m ω v g < ω k * (lowOf m.ξ c - lowOf m.ξ (levelI m.ζ (v true k))) := by
  have h1 : ∀ a, ∑ h, (if there a h = true then ω h else 0) *
      (lowOf m.ξ (levelI m.ζ (v a h)) - lowOf m.ξ c) =
        ω g * (lowOf m.ξ (levelI m.ζ (v a g)) - lowOf m.ξ c) +
          (if there a k = true then ω k else 0) *
            (lowOf m.ξ (levelI m.ζ (v a k)) - lowOf m.ξ c) +
        ∑ h ∈ ({g, k} : Finset H)ᶜ, (if there true h = true then ω h else 0) *
          (lowOf m.ξ (levelI m.ζ (v true h)) - lowOf m.ξ c) := fun a => by
    rw [← Finset.sum_add_sum_compl {g, k}, Finset.sum_pair hC.ne, hC.there_g, ite_eq_left rfl]
    exact congrArg _ (Finset.sum_congr rfl fun h hh => by
      have h5 := hC.only.same h (Finset.mem_compl.1 hh) a true
      rw [h5.1, h5.2])
  have he : ∀ a, (levelLack m ω v now there len c b).edge start (endOf a) =
      Births.signedPow (m.η / m.ξ) b
        (∑ h, (if there a h = true then ω h else 0) *
          (lowOf m.ξ (levelI m.ζ (v a h)) - lowOf m.ξ c)) * len (endOf true) := fun a =>
    congrArg (_ * ·) (hm.same a)
  rw [choice_lt_iff hm.beta hp, hf.lt_iff_gt, he, he, mul_lt_mul_iff_left₀ hm.pos,
    (Births.signedPow_strictMono (div_pos hm.eta hm.xi) hb).lt_iff_lt, h1, h1, hC.born,
    hC.not_born, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, careCost]
  constructor <;> intro h <;> linarith

end SafeAgents.OpenHier
