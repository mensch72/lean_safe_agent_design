import Trial.Power.BirthsAnyLists
import Trial.Power.BirthsKindsNumbersForm

/-!
# Births and deaths over time: the weights and the divisor

The setting is that of `Trial/Power/BirthsSeen.lean`: long-term power is evaluated at one situation,
the powers are put together at a later one, and of each human a metric sees whether it lives **now**
and whether it lives **there**. So there are four kinds of players, `(now, there)`. The axioms of
`Trial/Power/BirthsKindsNumbers.lean` compare only groups with the same number of humans of each
kind, and they leave a weight `c(now, there) ≥ 0` for each kind, with `c(1,1) = 1`, and a divisor
`u` that reads the four numbers (`kindsNumbers_iff`).

**Each demand over time is a condition on the weights and on what the divisor reads**; each line is
an equivalence:

| Demand | weights | the divisor reads only |
|---|---|---|
| *absent* (`divided_absent_iff`) | `c(0,0) = 0` | the numbers of the other three kinds |
| *death* (`divided_death_iff`) | `c(1,0) = 1`, `c(0,0) = c(0,1)` | how many live now or not |
| *own values* (`divided_own_iff`) | `c(0,1) = 1`, `c(0,0) = c(1,0)` | how many live there or not |

So one demand alone leaves weights open and lets the divisor read the numbers of kinds that are not
counted. Two demands together leave one of three rules on who counts, and a divisor that reads the
number of those who count; and all three contradict each other (`divided_lists`).

The first part of the file has the two facts behind it for players of any kinds: when a kind changes
nothing (`HasKindDivisor.countsNot_iff`), and when kinds can be exchanged
(`HasKindDivisor.sameKind_iff`).
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

variable {K : Type*} {k₀ : K} {ξ : ℝ} {c : K → ℝ} {u : (K →₀ ℝ) → ℝ}
  {Φ : Multiset (K × ℝ × ℝ) → ℝ}

/-! ### Kinds that change nothing, and kinds that can be exchanged -/

/-- **The divisor reads only `f` of the numbers of the kinds**: if `f` agrees for two groups, so
does the divisor.

* `K`, `β`: the kinds, and the values of `f` (implicit)
* `k₀`: the reference kind
* `u`: the divisor
* `f`: what is read of the numbers

The result is a proposition. -/
def DivisorReads {β : Type*} (k₀ : K) (u : (K →₀ ℝ) → ℝ) (f : (K →₀ ℝ) → β) : Prop :=
  ∀ m m' : Multiset (K × ℝ × ℝ), IsKindGroup k₀ m → IsKindGroup k₀ m' →
    f (kindNumbers m) = f (kindNumbers m') → u (kindNumbers m) = u (kindNumbers m')

/-- the power 1 is less powerlessness than the power 0.

* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)

The result is `2^(−ξ) < 1`. -/
theorem lowOf_one_lt {ξ : ℝ} (hξ : 0 < ξ) : lowOf ξ 1 < 1 := by
  have e := (lowOf_lt_iff hξ (x := 0) (y := 1)).2 one_pos
  rwa [lowOf_zero] at e

/-- two sums with divisors that agree also after a common gain of a part.

* `A`, `A'`, `L`, `U`, `U'`, `r`: the parts that stay, the common part, the divisors, and the factor
  of the common gain (implicit)
* `hL`, `hr`, `hU`, `hU'`: the common part and the divisors are positive, and the factor is below 1
* `e0`, `e1`: the quotients agree before and after the gain

The result is that the divisors agree, and the parts that stay. -/
theorem divisors_eq {A A' L U U' r : ℝ} (hL : 0 < L) (hr : r < 1) (hU : 0 < U) (hU' : 0 < U')
    (e0 : (A + L) / U = (A' + L) / U') (e1 : (A + r * L) / U = (A' + r * L) / U') :
    U = U' ∧ A = A' := by
  rw [div_eq_div_iff hU.ne' hU'.ne'] at e0 e1
  have h : (1 - r) * L * U' = (1 - r) * L * U := by linear_combination e0 - e1
  obtain rfl := mul_left_cancel₀ (mul_pos (sub_pos.2 hr) hL).ne' h
  exact ⟨rfl, by linarith [mul_right_cancel₀ hU'.ne' e0]⟩

/-- the powerlessness of a group with a further player who has the power 0, before and after a
common gain of the others.

* `K`, `k₀`, `ξ`, `c`, `u`, `Φ`: the kinds, the reference kind, the exponent, the weights, the
  divisor and the power of a group (implicit)
* `h`: the power has these weights and this divisor
* `k`: the kind of the further player
* `ω`, `hω`: its number of beings, which is positive (`ω` implicit)
* `t`, `ht`: the gain of the others, not negative (`t` implicit)
* `m`, `hm`: the others (`m` implicit)

The result is the equation. -/
theorem HasKindDivisor.low_cons (h : HasKindDivisor k₀ ξ c u Φ) (k : K) {ω : ℝ} (hω : 0 < ω) {t : ℝ}
    (ht : 0 ≤ t) {m : Multiset (K × ℝ × ℝ)} (hm : IsKindGroup k₀ m) :
    lowOf ξ (Φ ((k, ω, 0) ::ₘ raiseAll t m)) =
      (ω * c k + lowOf ξ t * kindLow ξ c m) / u (Finsupp.single k ω + kindNumbers m) := by
  have hg : IsKindGroup k₀ ((k, ω, 0) ::ₘ raiseAll t m) :=
    (isKindGroup_raiseAll ht hm).cons (q := (k, ω, 0)) hω le_rfl
  rw [h.low hg, kindLow_cons, kindLow_raise, kindNumbers_cons, lowOf_zero, mul_one,
    show kindNumbers (raiseAll t m) = kindNumbers m from kindNumbers_map (fun x => x + t) m]

/-- **When a kind changes nothing**: its weight is 0, and the divisor does not read its number.

* `K`, `k₀`, `ξ`, `c`, `u`, `Φ`: the kinds, the reference kind, the exponent, the weights, the
  divisor and the power of a group (implicit)
* `h`: the power has these weights and this divisor
* `k`: the kind

The result is the equivalence. -/
theorem HasKindDivisor.countsNot_iff (h : HasKindDivisor k₀ ξ c u Φ) (k : K) :
    CountsNot k₀ Φ k ↔ c k = 0 ∧ DivisorReads k₀ u fun N => N.erase k := by
  classical
  have hl := lowOf_one_lt h.pos
  constructor
  · intro hn
    have key : ∀ ω m, 0 < ω → IsKindGroup k₀ m →
        u (Finsupp.single k ω + kindNumbers m) = u (kindNumbers m) ∧ ω * c k = 0 := by
      intro ω m hω hm
      have ev : ∀ t : ℝ, 0 ≤ t →
          (ω * c k + lowOf ξ t * kindLow ξ c m) / u (Finsupp.single k ω + kindNumbers m) =
            (0 + lowOf ξ t * kindLow ξ c m) / u (kindNumbers m) := fun t ht => by
        have hg := isKindGroup_raiseAll ht hm
        rw [← h.low_cons k hω ht hm, hn ω 0 _ hω le_rfl hg, h.low hg, kindLow_raise, zero_add,
          show kindNumbers (raiseAll t m) = kindNumbers m from kindNumbers_map (fun x => x + t) m]
      have e0 := ev 0 le_rfl
      rw [lowOf_zero, one_mul] at e0
      exact divisors_eq (kindLow_pos ξ h.nonneg h.one hm) hl (h.num_pos _) (h.num_pos _) e0
        (ev 1 zero_le_one)
    have hlone : IsKindGroup k₀ (ofKind k₀ {(1, 0)}) :=
      isKindGroup_ofKind k₀ (isProfile_one one_pos le_rfl)
    refine ⟨by simpa using (key 1 _ one_pos hlone).2, ?_⟩
    -- two groups that differ in the number of this kind only
    have less : ∀ m m', IsKindGroup k₀ m → (kindNumbers m).erase k = (kindNumbers m').erase k →
        kindNumbers m k < kindNumbers m' k → u (kindNumbers m) = u (kindNumbers m') := by
      intro m m' hm e hlt
      have e' : kindNumbers m' =
          Finsupp.single k (kindNumbers m' k - kindNumbers m k) + kindNumbers m := by
        ext j
        rcases eq_or_ne j k with rfl | hj
        · rw [Finsupp.add_apply, Finsupp.single_eq_same, sub_add_cancel]
        · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, zero_add,
            ← Finsupp.erase_ne (f := kindNumbers m') hj, ← e, Finsupp.erase_ne hj]
      rw [e']
      exact (key _ m (sub_pos.2 hlt) hm).1.symm
    intro m m' hm hm' e
    rcases lt_trichotomy (kindNumbers m k) (kindNumbers m' k) with hlt | he | hlt
    · exact less m m' hm e hlt
    · congr 1
      ext j
      rcases eq_or_ne j k with rfl | hj
      · exact he
      · have e' : (kindNumbers m).erase k = (kindNumbers m').erase k := e
        rw [← Finsupp.erase_ne (f := kindNumbers m) hj, e', Finsupp.erase_ne hj]
    · exact (less m' m hm' (Eq.symm e) hlt).symm
  · rintro ⟨h0, hr⟩ ω x g hω hx hg
    have hg' : IsKindGroup k₀ ((k, ω, x) ::ₘ g) := hg.cons (q := (k, ω, x)) hω hx
    have e : (kindNumbers ((k, ω, x) ::ₘ g)).erase k = (kindNumbers g).erase k := by
      rw [kindNumbers_cons, Finsupp.erase_add, Finsupp.erase_single, zero_add]
    rw [h.form _ hg', h.form _ hg, kindDivided, kindDivided, hr _ _ hg' hg e, kindLow_cons, h0,
      mul_zero, zero_mul, zero_add]

/-- **When kinds can be exchanged**: they have the same weight, and the divisor reads only their
numbers together. Each class of kinds that can be exchanged has one representative.

* `K`, `k₀`, `ξ`, `c`, `u`, `Φ`: the kinds, the reference kind, the exponent, the weights, the
  divisor and the power of a group (implicit)
* `h`: the power has these weights and this divisor
* `J`: the classes (implicit)
* `r`: the class of a kind
* `s`: the representative of a class
* `hs`: it is in its class
* `h₀`: the reference kind is one

The result is the equivalence: each kind can be exchanged for the representative of its class
exactly if both have the same weight, and the divisor reads only the numbers of the classes. -/
theorem HasKindDivisor.sameKind_iff (h : HasKindDivisor k₀ ξ c u Φ) {J : Type*} (r : K → J)
    (s : J → K) (hs : ∀ j, r (s j) = j) (h₀ : s (r k₀) = k₀) :
    (∀ k, SameKind k₀ Φ k (s (r k))) ↔
      (∀ k, c k = c (s (r k))) ∧ DivisorReads k₀ u fun N => N.mapDomain r := by
  have hmap : ∀ m : Multiset (K × ℝ × ℝ), kindNumbers (m.map fun q => (s (r q.1), q.2)) =
      ((kindNumbers m).mapDomain r).mapDomain s := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp [kindNumbers]
    | cons q m ih =>
      rw [Multiset.map_cons, kindNumbers_cons, ih, kindNumbers_cons, Finsupp.mapDomain_add,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  constructor
  · intro hk
    have hc : ∀ k, c k = c (s (r k)) := fun k => by
      have hm : IsKindGroup k₀ (ofKind k₀ {(1, 0)}) :=
        isKindGroup_ofKind k₀ (isProfile_one one_pos le_rfl)
      have ev : ∀ t : ℝ, 0 ≤ t → _ := fun t ht =>
        (h.low_cons k one_pos ht hm).symm.trans
          ((congrArg (lowOf ξ) (hk k 1 0 _ one_pos le_rfl (isKindGroup_raiseAll ht hm))).trans
            (h.low_cons (s (r k)) one_pos ht hm))
      have e0 := ev 0 le_rfl
      rw [lowOf_zero, one_mul (kindLow ξ c (ofKind k₀ {(1, 0)}))] at e0
      have e := (divisors_eq (kindLow_pos ξ h.nonneg h.one hm) (lowOf_one_lt h.pos) (h.num_pos _)
        (h.num_pos _) e0 (ev 1 zero_le_one)).2
      rwa [one_mul, one_mul] at e
    refine ⟨hc, fun m m' hm hm' e => ?_⟩
    -- the divisor is the same if every player gets the representative of its class
    have key : ∀ m, IsKindGroup k₀ m →
        u (((kindNumbers m).mapDomain r).mapDomain s) = u (kindNumbers m) := fun m hm => by
      have hg := isKindGroup_map (f := fun k => s (r k)) h₀ hm
      have ev := congrArg (lowOf ξ) (map_kinds (f := fun k => s (r k)) h₀ hk hm)
      have el : kindLow ξ c (m.map fun q => (s (r q.1), q.2)) = kindLow ξ c m := by
        rw [kindLow, Multiset.map_map, kindLow]
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
        show q.2.1 * c (s (r q.1)) * lowOf ξ q.2.2 = _
        rw [← hc]
      rw [h.low hg, h.low hm, el, hmap, div_eq_div_iff (h.num_pos _).ne' (h.num_pos _).ne'] at ev
      exact (mul_left_cancel₀ (kindLow_pos ξ h.nonneg h.one hm).ne' ev).symm
    have e' : (kindNumbers m).mapDomain r = (kindNumbers m').mapDomain r := e
    rw [← key m hm, ← key m' hm', e']
  · rintro ⟨hc, hr⟩ k ω x g hω hx hg
    have h1 : IsKindGroup k₀ ((k, ω, x) ::ₘ g) := hg.cons (q := (k, ω, x)) hω hx
    have h2 : IsKindGroup k₀ ((s (r k), ω, x) ::ₘ g) := hg.cons (q := (s (r k), ω, x)) hω hx
    have e : (kindNumbers ((k, ω, x) ::ₘ g)).mapDomain r =
        (kindNumbers ((s (r k), ω, x) ::ₘ g)).mapDomain r := by
      rw [kindNumbers_cons, kindNumbers_cons, Finsupp.mapDomain_add, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single, hs]
    rw [h.form _ h1, h.form _ h2, kindDivided, kindDivided, hr _ _ h1 h2 e, kindLow_cons,
      kindLow_cons, ← hc]

/-! ### The demands over time -/

section Seen

variable {ξ : ℝ} {c : SeenKind → ℝ} {u : (SeenKind →₀ ℝ) → ℝ} {Φ : SeenPower}

/-- **Absent**: who lives in no situation from now on changes nothing, exactly if who lives at
neither moment has the weight 0 and the divisor does not read the number of these humans.

* `ξ`, `c`, `u`, `Φ`: the exponent, the weights, the divisor and the power of a group (implicit)
* `p`: the parameters over time
* `h`: the power has these weights and this divisor

The result is the equivalence. -/
theorem divided_absent_iff (p : LongPar) (h : HasKindDivisor (true, true) ξ c u Φ) :
    AxiomSeenAbsent p Φ ↔
      c (false, false) = 0 ∧ DivisorReads (true, true) u fun N => N.erase (false, false) := by
  rw [absent_moment, h.countsNot_iff]

/-- **Death**: an earlier death changes nothing before it, exactly if who lives now has the weight 1
also where they are dead, all others have one weight, and the divisor reads only how many live now
and how many do not.

* `ξ`, `c`, `u`, `Φ`: the exponent, the weights, the divisor and the power of a group (implicit)
* `p`: the parameters over time
* `h`: the power has these weights and this divisor

The result is the equivalence. -/
theorem divided_death_iff (p : LongPar) (h : HasKindDivisor (true, true) ξ c u Φ) :
    AxiomSeenDeathSame p Φ ↔ (c (true, false) = 1 ∧ c (false, false) = c (false, true)) ∧
      DivisorReads (true, true) u fun N => N.mapDomain Prod.fst := by
  have e : AxiomSeenDeathSame p Φ ↔ ∀ k : SeenKind, SameKind (true, true) Φ k (k.1, true) := by
    rw [death_moment]
    refine ⟨fun hd k => ?_, fun hd a => hd (a, false)⟩
    obtain ⟨a, b⟩ := k
    cases b
    · exact hd a
    · exact fun _ _ _ _ _ _ => rfl
  rw [e, h.sameKind_iff Prod.fst (fun a => (a, true)) (fun _ => rfl) rfl]
  refine and_congr_left fun _ => ⟨fun hc => ⟨(hc (true, false)).trans h.one, hc (false, false)⟩, ?_⟩
  rintro ⟨h1, h2⟩ ⟨a, b⟩
  cases a <;> cases b
  exacts [h2, rfl, h1.trans h.one.symm, rfl]

/-- **Own values**: the metric's own values in the next situations suffice, exactly if who lives
there has the weight 1 also if they do not live now, all others have one weight, and the divisor
reads only how many live there and how many do not.

* `ξ`, `c`, `u`, `Φ`: the exponent, the weights, the divisor and the power of a group (implicit)
* `p`: the parameters over time
* `h`: the power has these weights and this divisor

The result is the equivalence. -/
theorem divided_own_iff (p : LongPar) (h : HasKindDivisor (true, true) ξ c u Φ) :
    AxiomSeenOwn p Φ ↔ (c (false, true) = 1 ∧ c (false, false) = c (true, false)) ∧
      DivisorReads (true, true) u fun N => N.mapDomain Prod.snd := by
  have e : AxiomSeenOwn p Φ ↔ ∀ k : SeenKind, SameKind (true, true) Φ k (true, k.2) := by
    rw [own_moment p h.axioms.ratio]
    refine ⟨fun hd k => ?_, fun hd b => hd (false, b)⟩
    obtain ⟨a, b⟩ := k
    cases a
    · exact hd b
    · exact fun _ _ _ _ _ _ => rfl
  rw [e, h.sameKind_iff Prod.snd (fun b => (true, b)) (fun _ => rfl) rfl]
  refine and_congr_left fun _ => ⟨fun hc => ⟨(hc (false, true)).trans h.one, hc (false, false)⟩, ?_⟩
  rintro ⟨h1, h2⟩ ⟨a, b⟩
  cases a <;> cases b
  exacts [h2, h1.trans h.one.symm, rfl, rfl]

end Seen

end Births

end SafeAgents
