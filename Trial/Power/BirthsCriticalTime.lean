import Trial.Power.BirthsAny

/-!
# Births and deaths over time with a critical level: rankings of courses of events

At one moment, a critical level `c` ranks groups by `∑ ω (2^(−ξ x) − 2^(−ξ c))` over those who live,
where less ranks higher (`critical_iff`, `Trial/Power/BirthsCritical.lean`). The sum can be 0 or
less, so the group has no power; but if the exponent `η` over time is `ξ`, the long-term value can
still be the mean of the discounted sums (`termAt`), a real of any sign that ranks the courses of
events from a situation. Each human adds a term that reads its power, whether it lives *now*, where
the value is evaluated, and whether it lives *there*, where the sum is taken (`PersonTerm`). Given
is only the term of those who live at both moments, `2^(−ξ x) − k` (`LevelTerm`), with
`k = 2^(−ξ c)` for a critical level `c`, and `k = 0` without one.

This file defines three demands on the ranking, for one population: who is born under one course of
events and not under the other is a player of both. Each asks exactly this of the terms
`T(now, there, x)` (`BirthsCriticalTimeDemands.lean`):

| This changes no comparison | what it asks of the terms | theorem |
|---|---|---|
| *absent*: a human who will not live any more | `T(0,0,x)` does not read `x` | `termAbsent_iff` |
| *death*: an earlier death, before it happens | `T(a,0,x) = T(a,1,x)` | `termDeath_iff` |
| *order*: a later evaluation | `T(0,b,x) = T(1,b,x) + K` | `termOrder_iff` |

What a human adds in all situations alike is not seen in the ranking (`longLow_add_const`): the last
situation of a model lasts for ever, so all courses of events have the same discounted weight. Which
rules pairs of the demands leave is in `BirthsCriticalTimeLists.lean`, and what the demands say of
the values themselves in `BirthsCriticalTimeValues.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {S : Type}

/-! ### The long-term value -/

/-- **What a human adds to the sum**, as a function of what is seen of it, `(now, there)`, and of
its power there. -/
abbrev PersonTerm : Type := SeenKind → ℝ → ℝ

/-- **The term of those who live at both moments** is powerlessness, less an amount.

* `ξ`: the exponent
* `k`: the amount: `2^(−ξ c)` for a critical level `c`, and 0 without a level
* `T`: the terms

The result is a proposition; nothing is said of humans who do not live at both moments. -/
def LevelTerm (ξ k : ℝ) (T : PersonTerm) : Prop :=
  ∀ x, 0 ≤ x → T (true, true) x = lowOf ξ x - k

/-- the sum of the terms at a situation, as counted from another one.

* `S`: the situations (implicit)
* `T`: the terms
* `m`: the population of lives
* `s`, `u`: the situation of the evaluation, and the one where the sum is taken

The result is a real of any sign. -/
noncomputable def personSum (T : PersonTerm) (m : Population (Life S)) (s u : S) : ℝ :=
  (m.map fun q => q.1 * T (seen q.2 s u) (q.2.power u)).sum

/-- **The long-term value**, as counted from one evaluation: the mean of the discounted sums. This
is the recursion of the metric for `η = ξ`, so the exponent `p.η` is not read.

What else could be meant: for `η ≠ ξ` the metric takes a power of the sum, which has no meaning if
the sum is negative. And if the last situations of a model ended, courses of events would differ in
their discounted weight, and the ranking would see also what a human adds in all situations alike.

* `S`: the situations (implicit)
* `F`, `p`: the course of events and the parameters
* `T`: the terms
* `m`: the population of lives
* `s`, `u`: the situation of the evaluation, and the one whose value is asked for

The result is a real of any sign; less ranks higher. -/
noncomputable def termFrom (F : Flow S) (p : LongPar) (T : PersonTerm) (m : Population (Life S))
    (s u : S) : ℝ :=
  longLow F p (personSum T m s) u

/-- the long-term value at the situation of the evaluation.

* `S`: the situations (implicit)
* `F`, `p`, `T`, `m`, `s`: as in `termFrom`

The result is a real of any sign; less ranks higher. -/
noncomputable def termAt (F : Flow S) (p : LongPar) (T : PersonTerm) (m : Population (Life S))
    (s : S) : ℝ :=
  termFrom F p T m s s

/-! ### The demands on the ranking -/

/-- the type of demands on the terms, for given parameters. -/
abbrev TermAxiom : Type := LongPar → PersonTerm → Prop

/-- **Absent human, for the ranking**: a further player who is alive in no situation that either of
two courses of events can still reach changes no comparison of the two.

What else could be meant: such a player changes no value (`AxiomValueAbsent`), or no comparison
between different populations, which is the same (`value_eq_iff`). -/
def AxiomTermAbsent : TermAxiom := fun p T => ∀ (S : Type) (F F' : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l : Life S) (s : S), 0 < ω → Populated m →
    (∀ u, 0 ≤ l.power u) → (∀ u, F.Reach s u → ¬ l.alive u) → (∀ u, F'.Reach s u → ¬ l.alive u) →
      (termAt F p T ((ω, l) ::ₘ m) s ≤ termAt F' p T ((ω, l) ::ₘ m) s ↔
        termAt F p T m s ≤ termAt F' p T m s)

/-- **Death, for the ranking**: an earlier death changes no comparison of two courses of events
before it. It is the same shorter life `l'` in both, but the situations `D` after the death may be
reached in one of them only.

What else could be meant: an earlier death is only no gain (`there_noGain` has when). -/
def AxiomTermDeath : TermAxiom := fun p T => ∀ (S : Type) (F F' : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l l' : Life S) (D : S → Prop) (s : S), 0 < ω → Populated m →
    (∀ u, 0 ≤ l.power u) → Shorter F l l' D s → Shorter F' l l' D s →
      (termAt F p T ((ω, l') ::ₘ m) s ≤ termAt F' p T ((ω, l') ::ₘ m) s ↔
        termAt F p T ((ω, l) ::ₘ m) s ≤ termAt F' p T ((ω, l) ::ₘ m) s)

/-- **The earlier and the later robot rank alike**: two courses of events that both can lead from
`s` to `s'` compare from `s'` on in the same way as counted from `s` and as counted from `s'`.

What else could be meant: the same for two situations in one course of events, which asks the same
(`AxiomTermNext`, `termNext_iff`), or that the values of the later robot suffice for those of the
earlier one, which asks more (`AxiomValueOwn`). -/
def AxiomTermOrder : TermAxiom := fun p T => ∀ (S : Type) (F F' : Flow S)
  (m : Population (Life S)) (s s' : S), Populated m → F.Reach s s' → F'.Reach s s' →
    (termFrom F p T m s s' ≤ termFrom F' p T m s s' ↔
      termFrom F p T m s' s' ≤ termFrom F' p T m s' s')

/-- **The earlier and the later robot rank the next situations alike**, the form of the demand in
`AxiomSeenOrder`: in one course of events, two next situations of `s'` compare in the same way as
counted from `s` and as counted from `s'`. -/
def AxiomTermNext : TermAxiom := fun p T => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (s s' : S), Populated m → F.Reach s s' → ∀ u v, F.Moves s' u → F.Moves s' v →
    (termFrom F p T m s u ≤ termFrom F p T m s v ↔
      termFrom F p T m s' u ≤ termFrom F p T m s' v)

/-! ### Constants are not seen -/

/-- **An amount that is added in all situations alike** adds the same to the long-term value,
whatever the course of events.

* `S`, `F`: the situations and the course of events (implicit)
* `p`: the parameters
* `y`, `k`: the present amounts, and what is added
* `s`: the situation

The result is the equation. -/
theorem longLow_add_const {F : Flow S} (p : LongPar) (y : S → ℝ) (k : ℝ) (s : S) :
    longLow F p (fun x => y x + k) s = longLow F p y s + p.κ * k := by
  induction hn : F.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : F.edge s
    · rw [longLow_edge hs, longLow_edge hs, mul_add]
    · have e := expect_const_add (F.prob s hs) 1 (p.κ * k) fun m : ℝ × S =>
        p.κ * (1 - expFactor p.r m.1) * y s + expFactor p.r m.1 * longLow F p y m.2
      rw [longLow_step hs, longLow_step hs]
      refine (Meas.expect_congr fun a ha => ?_).trans (e.trans (by rw [one_mul, add_comm]))
      rw [ih _ (hn ▸ F.lower s hs a ha) a.2 rfl]
      ring

/-- one player more.

* `S`: the situations (implicit)
* `T`: the terms
* `ω`, `l`: the further player's number of humans and life
* `m`: the others
* `s`, `u`: the situation of the evaluation, and the one where the sum is taken

The result is the equation. -/
theorem personSum_cons (T : PersonTerm) (ω : ℝ) (l : Life S) (m : Population (Life S)) (s u : S) :
    personSum T ((ω, l) ::ₘ m) s u = ω * T (seen l s u) (l.power u) + personSum T m s u := by
  rw [personSum, Multiset.map_cons, Multiset.sum_cons, personSum]

/-- **Two terms that differ by an amount that reads only who lives now** give values that differ by
an amount that reads neither the course of events nor the situation.

* `S`: the situations (implicit)
* `p`: the parameters
* `T`, `T'`, `K`: the two terms, and the amount for those who live now or not (implicit)
* `h`: the terms differ by it
* `m`, `hm`: the population, whose powers are not negative (`m` implicit)
* `s`: the situation of the evaluation

The result is that such an amount exists. -/
theorem termFrom_shift (p : LongPar) {T T' : PersonTerm} {K : Bool → ℝ}
    (h : ∀ a b x, 0 ≤ x → T (a, b) x = T' (a, b) x + K a) {m : Population (Life S)}
    (hm : ∀ q ∈ m, ∀ u, 0 ≤ q.2.power u) (s : S) :
    ∃ C : ℝ, ∀ (F : Flow S) (u : S), termFrom F p T m s u = termFrom F p T' m s u + C := by
  classical
  refine ⟨p.κ * (m.map fun q => q.1 * K (decide (q.2.alive s))).sum, fun F u => ?_⟩
  rw [termFrom, termFrom, ← longLow_add_const]
  refine congrArg (fun y => longLow F p y u) (funext fun x => ?_)
  rw [personSum, personSum, ← Multiset.sum_map_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => ?_)
  show q.1 * T (decide (q.2.alive s), decide (q.2.alive x)) (q.2.power x) = _
  rw [h _ _ _ (hm q hq x), mul_add]
  congr!

/-! ### The example -/

/-- the two ends of the example, named by the two truth values.

The result is `left` for `true` and `right` for `false`. -/
def endOf : Bool → Four
  | true => .left
  | false => .right

/-- **A course of events without chance**: from `before` to `now`, and from there to one of the two
ends, which lasts for ever; both steps take the time 1.

* `b`: which end

The result is a course of events. -/
noncomputable def toEnd (b : Bool) : Flow Four :=
  path (fun | .before => 2 | .now => 1 | _ => 0) (fun | .before => .now | _ => endOf b)
    fun x hx => by
      cases x with
      | before => exact Nat.lt_succ_self 1
      | now => cases b <;> exact Nat.zero_lt_one
      | left => exact absurd rfl hx
      | right => exact absurd rfl hx

/-- what can happen in the example.

* `b`: which end

The result is that `before` leads to `now`, that `now` leads on to the end, and that no step leads
on from `left` or `right`. -/
theorem toEnd_spec (b : Bool) : (toEnd b).Reach .before .now ∧ (toEnd b).Moves .now (endOf b) ∧
    ∀ v, ¬ (toEnd b).Moves .left v ∧ ¬ (toEnd b).Moves .right v :=
  ⟨.single (path_moves.2 ⟨two_ne_zero, rfl⟩), path_moves.2 ⟨one_ne_zero, rfl⟩,
    fun _ => ⟨fun h => (path_moves.1 h).1 rfl, fun h => (path_moves.1 h).1 rfl⟩⟩

/-- the value at `now`.

* `b`: which end
* `p`: the parameters
* `y`: the present amounts

The result is the discounted sum over `now` and the end. -/
theorem toEnd_value (b : Bool) (p : LongPar) (y : Four → ℝ) : longLow (toEnd b) p y .now =
    p.κ * (1 - expFactor p.r 1) * y .now + expFactor p.r 1 * p.κ * y (endOf b) := by
  have h1 : (toEnd b).edge (endOf b) := by cases b <;> rfl
  have h2 : longLow (toEnd b) p y .now = p.κ * (1 - expFactor p.r 1) * y .now +
      expFactor p.r 1 * longLow (toEnd b) p y (endOf b) := path_value p y one_ne_zero
  rw [h2, longLow_edge h1, mul_assoc (expFactor p.r 1)]

/-- the two courses of events, compared at `now`.

* `p`: the parameters
* `y`: the present amounts

The result is that they compare as the amounts at the two ends. -/
theorem toEnd_compare (p : LongPar) (y : Four → ℝ) :
    (longLow (toEnd true) p y .now ≤ longLow (toEnd false) p y .now ↔ y .left ≤ y .right) ∧
      (longLow (toEnd false) p y .now ≤ longLow (toEnd true) p y .now ↔ y .right ≤ y .left) := by
  rw [toEnd_value, toEnd_value, add_le_add_iff_left, mul_le_mul_iff_right₀ (step_pos p).2,
    add_le_add_iff_left, mul_le_mul_iff_right₀ (step_pos p).2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- a life that is lived in given situations and has given powers.

* `S`: the situations (implicit)
* `f`: whether it is lived in a situation
* `x`: its powers

The result is a life. -/
def livedIn (f : S → Bool) (x : S → ℝ) : Life S := ⟨x, fun u => f u = true⟩

/-- one human with such a life, beside others who live in all situations.

* `S`: the situations (implicit)
* `T`: the terms
* `f`, `x`: as in `livedIn`
* `N`, `z`: the number of the others and their powers
* `s`, `u`: the situation of the evaluation, and the one where the sum is taken

The result is the sum of the terms. -/
theorem personSum_test (T : PersonTerm) (f : S → Bool) (x : S → ℝ) (N : ℝ) (z : S → ℝ) (s u : S) :
    personSum T ((1, livedIn f x) ::ₘ {(N, always z)}) s u =
      T (f s, f u) (x u) + N * T (true, true) (z u) := by
  have e1 : seen (livedIn f x) s u = (f s, f u) := seen_eq Iff.rfl Iff.rfl
  have e2 : seen (always z) s u = (true, true) :=
    seen_eq (iff_of_true trivial rfl) (iff_of_true trivial rfl)
  have e3 : personSum T {(N, always z)} s u = N * T (true, true) (z u) := by
    show personSum T ((N, always z) ::ₘ 0) s u = _
    rw [personSum_cons, e2, personSum, Multiset.map_zero, Multiset.sum_zero, add_zero]
    rfl
  rw [personSum_cons, e1, e3, one_mul]
  rfl

/-- a life of the example.

* `a`, `n`, `b`, `e`: whether it is lived at `before`, at `now`, at `left`, and at `right`
* `x`, `y`: its power at `left`, and elsewhere

The result is a life. -/
def testLife (a n b e : Bool) (x y : ℝ) : Life Four :=
  livedIn (fun | .before => a | .now => n | .left => b | .right => e) fun | .left => x | _ => y

/-- **The population of the example**: one human, and others who live in all situations.

* `a`, `n`, `b`, `e`, `x`, `y`: the life of the one, as in `testLife`
* `N`, `z`, `z'`: the number of the others, their power at `left`, and elsewhere

The result is a population of lives. -/
def testPop (a n b e : Bool) (x y N z z' : ℝ) : Population (Life Four) :=
  (1, testLife a n b e x y) ::ₘ {(N, always fun | .left => z | _ => z')}

/-- the population of the example is one for the demands.

* `a`, `n`, `b`, `e`: as in `testPop`
* `x`, `y`, `N`, `z`, `z'`: as in `testPop` (implicit)
* `hx`, `hy`, `hN`, `hz`, `hz'`: the powers are not negative, and the number is positive

The result is the conjunction for the population and for the others alone. -/
theorem populated_testPop (a n b e : Bool) {x y N z z' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hN : 0 < N)
    (hz : 0 ≤ z) (hz' : 0 ≤ z') : Populated (testPop a n b e x y N z z') ∧
      Populated ({(N, always fun | .left => z | _ => z')} : Population (Life Four)) := by
  have h : Populated ({(N, always fun | .left => z | _ => z')} : Population (Life Four)) :=
    populated_always hN fun u => by cases u <;> assumption
  exact ⟨h.cons one_pos fun u => by cases u <;> assumption, h⟩

/-- the sums at the two ends, as counted from `before` and as counted from `now`.

* `T`: the terms
* `a`, `n`, `b`, `e`, `x`, `y`, `N`, `z`, `z'`: as in `testPop`

The result is the conjunction of the four equations. -/
theorem testPop_sum (T : PersonTerm) (a n b e : Bool) (x y N z z' : ℝ) :
    (personSum T (testPop a n b e x y N z z') .before .left =
        T (a, b) x + N * T (true, true) z ∧
      personSum T (testPop a n b e x y N z z') .before .right =
        T (a, e) y + N * T (true, true) z') ∧
      personSum T (testPop a n b e x y N z z') .now .left = T (n, b) x + N * T (true, true) z ∧
        personSum T (testPop a n b e x y N z z') .now .right =
          T (n, e) y + N * T (true, true) z' :=
  ⟨⟨personSum_test _ _ _ _ _ _ _, personSum_test _ _ _ _ _ _ _⟩,
    personSum_test _ _ _ _ _ _ _, personSum_test _ _ _ _ _ _ _⟩

/-! ### Differences from comparisons -/

/-- other humans can make up for any difference: for each amount there are a number of humans and
two powers, not negative, between which their powerlessness differs by it.

* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)
* `δ`: the amount

The result is that they exist. -/
theorem exists_equaliser {ξ : ℝ} (hξ : 0 < ξ) (δ : ℝ) :
    ∃ N z z' : ℝ, 0 < N ∧ 0 ≤ z ∧ 0 ≤ z' ∧ N * (lowOf ξ z - lowOf ξ z') = δ := by
  have h : 0 < lowOf ξ 0 - lowOf ξ 1 := sub_pos.2 ((lowOf_lt_iff hξ).2 one_pos)
  rcases lt_trichotomy δ 0 with hd | rfl | hd
  · exact ⟨-δ / (lowOf ξ 0 - lowOf ξ 1), 1, 0, div_pos (neg_pos.2 hd) h, zero_le_one, le_rfl, by
      rw [← neg_sub (lowOf ξ 0), mul_neg, div_mul_cancel₀ _ h.ne', neg_neg]⟩
  · exact ⟨1, 0, 0, one_pos, le_rfl, le_rfl, by rw [sub_self, mul_zero]⟩
  · exact ⟨δ / (lowOf ξ 0 - lowOf ξ 1), 0, 1, div_pos hd h, le_rfl, zero_le_one,
      div_mul_cancel₀ _ h.ne'⟩

/-- if two amounts compare, beside any others, only if two further amounts do, then the second
difference is not above the first.

* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)
* `k`, `k'`: what is taken off for each of the others in the two comparisons (implicit)
* `A`, `B`, `A'`, `B'`: the amounts (implicit)
* `h`: if the first two compare, so do the second two

The result is the inequality. -/
theorem diff_le {ξ k k' A B A' B' : ℝ} (hξ : 0 < ξ)
    (h : ∀ N z z' : ℝ, 0 < N → 0 ≤ z → 0 ≤ z' →
      A + N * (lowOf ξ z - k) ≤ B + N * (lowOf ξ z' - k) →
        A' + N * (lowOf ξ z - k') ≤ B' + N * (lowOf ξ z' - k')) : A' - B' ≤ A - B := by
  obtain ⟨N, z, z', hN, hz, hz', e⟩ := exists_equaliser hξ (B - A)
  have e1 := h N z z' hN hz hz' (by linarith)
  linarith

/-- **Two terms that lead to the same comparisons differ by an amount.**

* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)
* `k`, `k'`: what is taken off for each of the others in the two comparisons (implicit)
* `A`, `A'`: the terms, which read whether somebody lives there, and the power there (implicit)
* `h`: beside any others, the first terms of two humans compare like the second ones

The result is that there is such an amount. -/
theorem exists_shift {ξ k k' : ℝ} {A A' : Bool → ℝ → ℝ} (hξ : 0 < ξ)
    (h : ∀ (b e : Bool) (x y N z z' : ℝ), 0 ≤ x → 0 ≤ y → 0 < N → 0 ≤ z → 0 ≤ z' →
      (A b x + N * (lowOf ξ z - k) ≤ A e y + N * (lowOf ξ z' - k) ↔
        A' b x + N * (lowOf ξ z - k') ≤ A' e y + N * (lowOf ξ z' - k'))) :
    ∃ K, ∀ b x, 0 ≤ x → A b x = A' b x + K := by
  refine ⟨A true 0 - A' true 0, fun b x hx => ?_⟩
  have h1 := diff_le hξ fun N z z' hN hz hz' => (h b true x 0 N z z' hx le_rfl hN hz hz').1
  have h2 := diff_le hξ fun N z z' hN hz hz' => (h b true x 0 N z z' hx le_rfl hN hz hz').2
  linarith

end Births

end SafeAgents
