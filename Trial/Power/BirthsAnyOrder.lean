import Trial.Power.BirthsAnyLists

/-!
# Births and deaths over time: the order of later situations, for any metric of one moment

`Trial/Power/BirthsAny.lean` shows what the metric's *own values* ask of an arbitrary metric of one
moment. A weaker demand is that **the earlier and the later robot rank alike** (`AxiomSeenOrder`):
if two situations can come next, they compare in the same way as counted from an earlier evaluation
and as counted from a later one. For the sum over humans the two demands say the same
(`order_iff`, `own_iff` in `BirthsSeenAxioms.lean`). In general they do not. For every metric in
which a common gain counts in full:

* `order_moment`: the earlier and the later robot rank alike exactly if the power of a group is the
  one it would have if everybody lived now, **plus a term that reads only who lives now, with the
  numbers of humans**. Such a term is the same for all later situations and changes no comparison;
* `order_of_own`: own values are the case without this term, so they imply the weaker demand;
* `any_not_order`: still, *absent*, *death* and the weaker demand contradict each other;
* `perNow_spec`: a metric that meets the weaker demand, and *absent*, but not own values. It sums
  over those who live where the powers are put together, and divides by the number of those who live
  at the evaluation.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {Φ : SeenPower}

/-! ### What the term reads -/

/-- a group, as if everybody lived now.

* `g`: the group

The result is a group: who lives there, the numbers and the powers stay as they are. -/
def nowAll (g : Multiset (SeenKind × ℝ × ℝ)) : Multiset (SeenKind × ℝ × ℝ) :=
  g.map fun q => ((true, q.1.2), q.2)

/-- a group, as if everybody lived there, and without power.

* `g`: the group

The result is a group: who lives now and the numbers stay as they are. -/
def thereAll (g : Multiset (SeenKind × ℝ × ℝ)) : Multiset (SeenKind × ℝ × ℝ) :=
  g.map fun q => ((q.1.1, true), q.2.1, 0)

/-- who lives now, with the numbers of humans.

* `g`: a group

The result lists for each player whether it lives now, and its number of humans. -/
def nowNumbers (g : Multiset (SeenKind × ℝ × ℝ)) : Multiset (Bool × ℝ) :=
  g.map fun q => (q.1.1, q.2.1)

/-- a player more.

* `q`, `g`: the further player and the group

The result is the conjunction of the two equations. -/
theorem nowAll_cons (q : SeenKind × ℝ × ℝ) (g : Multiset (SeenKind × ℝ × ℝ)) :
    nowAll (q ::ₘ g) = ((true, q.1.2), q.2) ::ₘ nowAll g ∧
      nowNumbers (q ::ₘ g) = (q.1.1, q.2.1) ::ₘ nowNumbers g :=
  ⟨Multiset.map_cons _ _ _, Multiset.map_cons _ _ _⟩

/-- the group as if everybody lived now, and as if everybody lived there, are groups.

* `g`, `hg`: the group (`g` implicit)

The result is the conjunction of the two facts. -/
theorem isKindGroup_alls {g : Multiset (SeenKind × ℝ × ℝ)} (hg : IsKindGroup (true, true) g) :
    IsKindGroup (true, true) (nowAll g) ∧ IsKindGroup (true, true) (thereAll g) := by
  refine ⟨isKindGroup_map (f := fun k => (true, k.2)) rfl hg, ?_⟩
  obtain ⟨r, hr, hk⟩ := hg.some
  refine ⟨⟨_, Multiset.mem_map_of_mem _ hr, by rw [hk]⟩, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hs
    exact hg.pos q hq
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hs
    exact le_rfl

/-! ### The example -/

/-- a life of the example, which has two ends.

* `a`, `b`: whether it is lived before the present, and at the left end
* `x`, `y`: the powers at the left and at the right end

The result is a life, which is lived at the present and at the right end. -/
def endsLife (a b : Bool) (x y : ℝ) : Life Four :=
  ⟨fun | .left => x | .right => y | _ => 0,
    fun | .before => a = true | .left => b = true | _ => True⟩

/-- a population for a given group: seen from `before`, the group at the left end is the given one,
with a common gain; at the right end everybody lives and has the same power.

* `t`, `t'`: the gain at the left end, and the power at the right end
* `g`: the group

The result is a population of lives. -/
def endsPop (t t' : ℝ) (g : Multiset (SeenKind × ℝ × ℝ)) : Population (Life Four) :=
  g.map fun q => (q.2.1, endsLife q.1.1 q.1.2 (q.2.2 + t) t')

/-- what is seen of this population at the two ends.

* `t`, `t'`, `g`: as in `endsPop`

The result is the conjunction of the four groups: seen from `before` and from `now`, at the left and
at the right end. -/
theorem seenGroup_endsPop (t t' : ℝ) (g : Multiset (SeenKind × ℝ × ℝ)) :
    seenGroup (endsPop t t' g) .before .left = raiseAll t g ∧
    seenGroup (endsPop t t' g) .before .right = raiseAll t' (thereAll g) ∧
    seenGroup (endsPop t t' g) .now .left = raiseAll t (nowAll g) ∧
    seenGroup (endsPop t t' g) .now .right = raiseAll t' (nowAll (thereAll g)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [seenGroup, endsPop, Multiset.map_map, raiseAll]
    refine Multiset.map_congr rfl fun q _ => ?_
    exact Prod.ext (seen_eq (l := endsLife q.1.1 q.1.2 (q.2.2 + t) t') (s := .before) (u := .left)
      Iff.rfl Iff.rfl) rfl
  · rw [seenGroup, endsPop, Multiset.map_map, raiseAll, thereAll, Multiset.map_map]
    refine Multiset.map_congr rfl fun q _ => ?_
    refine Prod.ext (seen_eq (l := endsLife q.1.1 q.1.2 (q.2.2 + t) t') (s := .before)
      (u := .right) Iff.rfl (iff_of_true trivial rfl)) (Prod.ext rfl ?_)
    exact (zero_add t').symm
  · rw [seenGroup, endsPop, Multiset.map_map, raiseAll, nowAll, Multiset.map_map]
    refine Multiset.map_congr rfl fun q _ => ?_
    exact Prod.ext (seen_eq (l := endsLife q.1.1 q.1.2 (q.2.2 + t) t') (s := .now) (u := .left)
      (iff_of_true trivial rfl) Iff.rfl) rfl
  · rw [seenGroup, endsPop, Multiset.map_map, raiseAll, nowAll, thereAll, Multiset.map_map,
      Multiset.map_map]
    refine Multiset.map_congr rfl fun q _ => ?_
    refine Prod.ext (seen_eq (l := endsLife q.1.1 q.1.2 (q.2.2 + t) t') (s := .now)
      (u := .right) (iff_of_true trivial rfl) (iff_of_true trivial rfl)) (Prod.ext rfl ?_)
    exact (zero_add t').symm

/-- this is a population for the axioms.

* `t`, `t'`, `ht`, `ht'`: the two numbers, not negative (`t`, `t'` implicit)
* `g`, `hg`: a group in which somebody lives now and there (`g` implicit)

The result is the condition of the axioms over time. -/
theorem populated_endsPop {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    {g : Multiset (SeenKind × ℝ × ℝ)} (hg : IsKindGroup (true, true) g) :
    Populated (endsPop t t' g) := by
  obtain ⟨r, hr, hk⟩ := hg.some
  refine ⟨⟨fun q hq => ?_, _, Multiset.mem_map_of_mem _ hr, fun u => ?_⟩, fun q hq u => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hq
    exact hg.pos s hs
  · show (endsLife r.1.1 r.1.2 (r.2.2 + t) t').alive u
    rw [hk]
    cases u with
    | before => rfl
    | left => rfl
    | now => trivial
    | right => trivial
  · obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hq
    cases u with
    | left => exact add_nonneg (hg.nonneg s hs) ht
    | right => exact ht'
    | before => exact le_rfl
    | now => exact le_rfl

/-! ### The order of later situations -/

/-- a constant factor of the present powerlessness is a factor of the long-term powerlessness.

* `S`, `F`: the situations and the course of events (implicit)
* `p`: the parameters
* `k`, `y`: the factor and the present powerlessness
* `s`: the situation

The result is the equation. -/
theorem longLow_scale {S : Type} {F : Flow S} (p : LongPar) (k : ℝ) (y : S → ℝ) (s : S) :
    longLow F p (fun x => k * y x) s = k * longLow F p y s := by
  induction hn : F.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : F.edge s
    · rw [longLow_edge hs, longLow_edge hs, mul_left_comm]
    · rw [longLow_step hs, longLow_step hs, ← expect_mul_left]
      refine Meas.expect_congr fun a ha => ?_
      rw [ih _ (hn ▸ F.lower s hs a ha) a.2 rfl]
      ring

/-- **The earlier and the later robot rank alike**, exactly if the power of a group is the one it
would have if everybody lived now, plus a term that reads only who lives now, with the numbers of
humans. A common gain has to count in full.

* `p`: the parameters over time
* `Φ`, `hG`: the power of a group, in which a common gain counts in full (`Φ` implicit)

The result is the equivalence. -/
theorem order_moment (p : LongPar) (hG : CommonGain (true, true) Φ) :
    AxiomSeenOrder p Φ ↔ ∃ D : Multiset (Bool × ℝ) → ℝ, ∀ g, IsKindGroup (true, true) g →
      Φ g = Φ (nowAll g) + D (nowNumbers g) := by
  constructor
  · intro hA
    refine ⟨fun n => Φ (n.map fun r => ((r.1, true), r.2, 0)) -
      Φ (n.map fun r => ((true, true), r.2, 0)), fun g hg => ?_⟩
    have e1 : (nowNumbers g).map (fun r => (((r.1, true) : SeenKind), r.2, (0 : ℝ))) =
        thereAll g := Multiset.map_map _ _ _
    have e2 : (nowNumbers g).map (fun r => (((true, true) : SeenKind), r.2, (0 : ℝ))) =
        nowAll (thereAll g) := by
      rw [nowNumbers, nowAll, thereAll, Multiset.map_map, Multiset.map_map]
      rfl
    show Φ g = Φ (nowAll g) + (Φ ((nowNumbers g).map _) - Φ ((nowNumbers g).map _))
    rw [e1, e2]
    have hT := (isKindGroup_alls hg).2
    obtain ⟨t, t', ht, ht', et⟩ := exists_gains (Φ g) (Φ (thereAll g))
    have hm := populated_endsPop ht ht' hg
    obtain ⟨s1, s2, s3, s4⟩ := seenGroup_endsPop t t' g
    generalize endsPop t t' g = m at hm s1 s2 s3 s4
    have hv : ∀ s : Four, seenFrom fork p Φ m s .left =
        p.κ * lowOf p.η (Φ (seenGroup m s .left)) ∧ seenFrom fork p Φ m s .right =
          p.κ * lowOf p.η (Φ (seenGroup m s .right)) := fun s =>
      ⟨longLow_edge (F := fork) (Or.inl rfl), longLow_edge (F := fork) (Or.inr rfl)⟩
    have h0 : seenFrom fork p Φ m .before .left = seenFrom fork p Φ m .before .right := by
      rw [(hv _).1, (hv _).2, s1, s2, hG t _ ht hg, hG t' _ ht' hT, et]
    have h1 : seenFrom fork p Φ m .now .left = seenFrom fork p Φ m .now .right :=
      le_antisymm ((hA Four fork m .before .now hm (.single fork_moves.1) .left .right
        fork_moves.2.1 fork_moves.2.2).1 h0.le) ((hA Four fork m .before .now hm
          (.single fork_moves.1) .right .left fork_moves.2.2 fork_moves.2.1).1 h0.ge)
    rw [(hv _).1, (hv _).2, s3, s4] at h1
    have e := lowOf_inj p.η_pos.ne' (mul_left_cancel₀ p.κ_pos.ne' h1)
    rw [hG t _ ht (isKindGroup_alls hg).1, hG t' _ ht' (isKindGroup_alls hT).1] at e
    linarith
  · rintro ⟨D, h⟩ S F m s s' hm - u v - -
    -- the evaluation enters only through a constant factor
    have key : ∀ s : S, ∃ k : ℝ, 0 < k ∧ ∀ u : S, seenFrom F p Φ m s u =
        k * longLow F p (fun x => lowOf p.η (Φ (nowAll (seenGroup m x x)))) u := fun s => by
      refine ⟨lowOf p.η (D (nowNumbers (seenGroup m s s))), lowOf_pos _ _, fun u => ?_⟩
      rw [← longLow_scale]
      refine longLow_congr p u fun x _ => ?_
      have e1 : nowAll (seenGroup m s x) = nowAll (seenGroup m x x) := by
        rw [nowAll, nowAll, seenGroup, seenGroup, Multiset.map_map, Multiset.map_map]
        rfl
      have e2 : nowNumbers (seenGroup m s x) = nowNumbers (seenGroup m s s) := by
        rw [nowNumbers, nowNumbers, seenGroup, seenGroup, Multiset.map_map, Multiset.map_map]
        rfl
      rw [h _ (hm.group s x), e1, e2, add_comm, lowOf_add]
    obtain ⟨k, hk, e⟩ := key s
    obtain ⟨k', hk', e'⟩ := key s'
    rw [e, e, e', e', mul_le_mul_iff_right₀ hk, mul_le_mul_iff_right₀ hk']

/-- **If the metric's own values suffice, the earlier and the later robot rank alike.**

* `p`: the parameters over time
* `Φ`, `hG`: the power of a group, in which a common gain counts in full (`Φ` implicit)
* `h`: the metric's own later values suffice

The result is the axiom on the order. -/
theorem order_of_own (p : LongPar) (hG : CommonGain (true, true) Φ) (h : AxiomSeenOwn p Φ) :
    AxiomSeenOrder p Φ := by
  refine (order_moment p hG).2 ⟨fun _ => 0, fun g hg => ?_⟩
  have hs := (own_moment p hG).1 h
  rw [add_zero, nowAll]
  refine (map_kinds (f := fun k => (true, k.2)) rfl (fun k => ?_) hg).symm
  obtain ⟨a, b⟩ := k
  cases a
  · exact hs b
  · exact fun _ _ _ _ _ _ => rfl

/-- **Absent, death and the order contradict each other**, for every metric of one moment in which a
common gain counts in full: who lives in no situation from now on changes nothing, an earlier death
changes nothing before it, and the earlier and the later robot rank alike.

* `p`: the parameters over time
* `Φ`, `hG`: the power of a group, in which a common gain counts in full (`Φ` implicit)

The result is that not all three hold. By the first two, a second human who does not live now
changes nothing; by the third, whether it lives now changes the power only by an amount that reads
the numbers. So the power of two humans who both live now and there is that of the first of them up
to a constant, and also that of the second. -/
theorem any_not_order (p : LongPar) (hG : CommonGain (true, true) Φ) :
    ¬ (AxiomSeenAbsent p Φ ∧ AxiomSeenDeathSame p Φ ∧ AxiomSeenOrder p Φ) := by
  rw [absent_moment, death_moment, order_moment p hG]
  rintro ⟨ha, hd, D, hD⟩
  have hn : CountsNot (true, true) Φ (false, true) := (hd false).symm.not ha
  have h0 := (oneHuman_spec 0).1
  have h1 := isKindGroup_raiseAll zero_le_one h0
  have e : raiseAll 1 oneHuman = {((true, true), 1, 1)} := by
    rw [oneHuman, raiseAll, Multiset.map_singleton, zero_add]
  -- two humans who live now and there, one of them with the power 1
  have e0 := hn 1 1 _ one_pos zero_le_one h0
  have e1 := hn 1 0 _ one_pos le_rfl h1
  rw [hD _ (h0.cons (q := ((false, true), 1, 1)) one_pos zero_le_one)] at e0
  rw [hD _ (h1.cons (q := ((false, true), 1, 0)) one_pos le_rfl), hG 1 _ zero_le_one h0] at e1
  have e2 : nowAll (((false, true), (1 : ℝ), (1 : ℝ)) ::ₘ oneHuman) =
      nowAll (((false, true), (1 : ℝ), (0 : ℝ)) ::ₘ raiseAll 1 oneHuman) := by
    rw [e, oneHuman, (nowAll_cons _ _).1, (nowAll_cons _ _).1, nowAll, nowAll,
      Multiset.map_singleton, Multiset.map_singleton]
    exact Multiset.pair_comm _ _
  have e3 : nowNumbers (((false, true), (1 : ℝ), (1 : ℝ)) ::ₘ oneHuman) =
      nowNumbers (((false, true), (1 : ℝ), (0 : ℝ)) ::ₘ raiseAll 1 oneHuman) := by
    rw [e, oneHuman, (nowAll_cons _ _).2, (nowAll_cons _ _).2, nowNumbers, nowNumbers,
      Multiset.map_singleton, Multiset.map_singleton]
  rw [e2, e3] at e0
  linarith

/-! ### A metric that meets the weaker demand and not the stronger one -/

/-- **The sum over those who live there, divided by the number of those who live now.**

* `ξ`: the exponent
* `g`: the group

The result is a power. -/
noncomputable def perNow (ξ : ℝ) (g : Multiset (SeenKind × ℝ × ℝ)) : ℝ :=
  aggOf ξ (countedOf livesThere g) + 1 / ξ * Real.logb 2 (size (countedOf livesNow g))

/-- **What this metric meets**: a common gain counts in full, who never lives again changes nothing,
and the earlier and the later robot rank alike; but its own values do not suffice.

* `p`: the parameters over time
* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)

The result is the conjunction of the four facts. -/
theorem perNow_spec (p : LongPar) {ξ : ℝ} (hξ : 0 < ξ) :
    CommonGain (true, true) (perNow ξ) ∧ AxiomSeenAbsent p (perNow ξ) ∧
      AxiomSeenOrder p (perNow ξ) ∧
      ¬ AxiomSeenOwn p (perNow ξ) := by
  have hraise : ∀ (w : SeenKind → Bool) (c : ℝ) (g : Multiset (SeenKind × ℝ × ℝ)),
      countedOf w (raiseAll c g) = raise c (countedOf w g) := fun w c g => by
    rw [countedOf, raiseAll, countedOf, raise, Multiset.filter_map, Multiset.map_map,
      Multiset.map_map]
    rfl
  have hG : CommonGain (true, true) (perNow ξ) := fun c g hc hg => by
    rw [perNow, hraise, hraise, size_raise,
      aggOf_ratio hξ.ne' c _ hc (isProfile_countedOf rfl hg), perNow]
    ring
  refine ⟨hG, (absent_moment p _).2 fun ω x g _ _ _ => ?_, (order_moment p hG).2
    ⟨fun n => 1 / ξ * Real.logb 2 ((n.filter fun r => r.1 = true).map Prod.snd).sum -
      1 / ξ * Real.logb 2 (n.map Prod.snd).sum, fun g hg => ?_⟩, fun h => ?_⟩
  · rw [perNow, (countedOf_cases (w := livesThere) g).2 rfl,
      (countedOf_cases (w := livesNow) g).2 rfl, perNow]
  · have e1 : countedOf livesThere (nowAll g) = countedOf livesThere g := by
      rw [countedOf, nowAll, Multiset.filter_map, Multiset.map_map, countedOf]
      rfl
    have e2 : size (countedOf livesNow (nowAll g)) = ((nowNumbers g).map Prod.snd).sum := by
      rw [countedOf, nowAll, Multiset.filter_map, Multiset.map_map, size, Multiset.map_map,
        nowNumbers, Multiset.map_map]
      refine congrArg Multiset.sum (congrArg (Multiset.map _) (Multiset.filter_eq_self.2 ?_))
      exact fun _ _ => rfl
    have e3 : size (countedOf livesNow g) =
        (((nowNumbers g).filter fun r => r.1 = true).map Prod.snd).sum := by
      rw [countedOf, size, Multiset.map_map, nowNumbers, Multiset.filter_map, Multiset.map_map]
      rfl
    rw [perNow, perNow, e1, e2, e3]
    ring
  · have e := (own_moment p hG).1 h false 1 0 _ one_pos le_rfl (oneHuman_spec 0).1
    have s1 : countedOf livesNow oneHuman = {(1, 0)} :=
      (countedOf_cases (w := livesNow) (q := ((true, true), 1, 0)) 0).1 rfl
    rw [perNow, perNow, (countedOf_cases (w := livesThere) oneHuman).2 rfl,
      (countedOf_cases (w := livesThere) oneHuman).2 rfl,
      (countedOf_cases (w := livesNow) oneHuman).2 rfl,
      (countedOf_cases (w := livesNow) oneHuman).1 rfl, s1, size_one, size_cons, size_one,
      Real.logb_one, mul_zero, add_right_inj, one_add_one_eq_two,
      Real.logb_self_eq_one one_lt_two, mul_one] at e
    exact (one_div_pos.2 hξ).ne e

end Births

end SafeAgents
