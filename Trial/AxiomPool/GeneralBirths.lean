import Trial.AxiomPool.Newborn

/-!
# The pool of axioms in general: births and deaths with time and chance (trial, for review)

Four axioms on births and deaths were stated for one moment (`AxiomAddition`, `AxiomNoSadistic`,
`AxiomNeutralBirths` and `AxiomNoGainReplace` in `Trial/Power/BirthsMoment.lean`). Here they are
stated in a world with time and chance (`Flow`): the evaluation is made in a situation `s`, and the
births and deaths are still to come. Every player stands for a number of humans. A world without a
birth is written with the same players, who are then never born (`unborn c`); `c` is the power that
is entered for those who do not live. The four rules of `Trial/Power/BirthsTime.lean` say who is
counted; the metric of the published note counts everybody at all times (`countAll`), and only this
rule reads `c` for humans who are never born.

| Axiom | `countAll` | `countEver` | `countThere` | `countNow` |
|---|---|---|---|---|
| `AxiomAdditionTime c` | holds | fails | fails | holds |
| `AxiomNeutralBirthsTime c` | fails | fails | fails | holds |
| `AxiomNoSadisticTime c b` | iff `b = c` | fails | fails | holds |
| `AxiomNoGainReplaceTime c` | fails | holds | fails | holds |

* `AxiomAdditionTime`: **mere addition**: from some power on, a birth does not lower the value.
* `AxiomNeutralBirthsTime`: a birth does not change the value.
* `AxiomNoSadisticTime`: **no sadistic conclusion**: births of humans with less than `b` are never
  better than births of humans with more than `b`.
* `AxiomNoGainReplaceTime`: the value does not rise if humans die and as many others are born; the
  dead have at most the power that they would have had alive.
* For `countAll` a replacement raises the value exactly if the newborn have more power than those
  who die would have had, if both powers are constant from the replacement on, and the replacement
  can come and lasts for some time (`countAll_replace_iff`).
* `countNow` meets all four because it does not count humans who are born after `s`; for the same
  reason it fails `AxiomNewborn`.
* For one moment `countEver` and `countThere` are the same rule. With time a replacement leaves a
  term for the dead in the sum of `countEver`, and none in that of `countThere`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `unborn`, `neverBorn`, `ToCome`, `endsIn` and the four axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {S : Type} {F : Flow S}

/-! ### Lives with a birth or a death still to come -/

/-- **the life of humans who are never born.**

* `S`: the situations (implicit)
* `c`: the power that is entered for them

The result is a life that is lived in no situation. -/
def unborn (c : ℝ) : Life S := ⟨fun _ => c, fun _ => False⟩

/-- **a population that is never born.**

* `S`: the situations (implicit)
* `c`: the power that is entered for them
* `n`: the population, with its numbers of humans

The result has the same numbers of humans, and nobody of them lives in any situation. -/
def neverBorn (c : ℝ) (n : Population (Life S)) : Population (Life S) :=
  n.map fun q => (q.1, unborn c)

/-- **a life still to come**, seen from `s`.

* `S`: the situations (implicit)
* `F`: the course of events
* `c`: the power that is entered where the life is not lived
* `s`: the situation of the evaluation
* `l`: the life

The structure is a proposition. -/
structure ToCome (F : Flow S) (c : ℝ) (s : S) (l : Life S) : Prop where
  /-- the birth has not happened yet -/
  not_yet : ¬ l.alive s
  /-- it may happen -/
  later : ∃ u, F.Reach s u ∧ l.alive u
  /-- the entry for those who do not live -/
  entry : ∀ u, ¬ l.alive u → l.power u = c

/-- a life that begins with the entry into some situations, with one power from then on.

* `S`: the situations (implicit)
* `D`: the situations in which it is lived
* `c`: the power that is entered elsewhere
* `x`: the power in `D`

The result is a life. -/
noncomputable def bornIn (D : S → Prop) (c x : ℝ) : Life S :=
  ⟨twoPart D (fun _ => x) fun _ => c, D⟩

/-- **a life that ends** with the entry into some situations.

* `S`: the situations (implicit)
* `D`: the situations after the death
* `c`: the power that is entered for the dead
* `l`: the life without this death

The result is the shorter life. -/
noncomputable def endsIn (D : S → Prop) (c : ℝ) (l : Life S) : Life S :=
  ⟨twoPart D (fun _ => c) l.power, fun u => l.alive u ∧ ¬ D u⟩

/-! ### Tools -/

/-- the powers of a life that begins, and of one that ends, with the entry into `D`.

* `S`: the situations (implicit)
* `l`: an element of `Births.Life S`
* `D`: the situations
* `c`: the power that is entered where nobody lives
* `x`: the power of the newborn; `l`: the life that ends
* `u`: the situation

The result is the four equations. -/
theorem bornIn_endsIn (D : S → Prop) (c x : ℝ) (l : Life S) (u : S) :
    ((D u → (bornIn D c x).power u = x) ∧ (¬ D u → (bornIn D c x).power u = c)) ∧
      (D u → (endsIn D c l).power u = c) ∧ (¬ D u → (endsIn D c l).power u = l.power u) :=
  ⟨twoPart_eq D (fun _ => x) (fun _ => c) u, twoPart_eq D (fun _ => c) l.power u⟩

/-- a sum over those who are counted that is nowhere greater gives no more long-term powerlessness.

* `S`: the situations (implicit)
* `F`: the course of events (implicit)
* `hm`: `Lives.PosNumbers m`
* `p`, `w`: the parameters and who is counted
* `m`, `m'`: the two populations (implicit), with `hm`: positive numbers in the first
* `s`: the situation of the evaluation (implicit)
* `h`: the inequality of the two sums

The result is the inequality. -/
theorem lowAt_le (p : LongPar) (w : CountRule) {m m' : Population (Life S)} (hm : PosNumbers m)
    {s : S} (h : ∀ u, counted p w m s u ≤ counted p w m' s u) :
    lowAt F p w m s ≤ lowAt F p w m' s :=
  longLow_mono p s fun u _ => present_mono p w hm (h u)

/-- the same, strictly, if the first sum is less in one situation that can be reached and lasts.

* `S`: the situations (implicit)
* `F`: the course of events (implicit)
* `hm`, `ht`, `hl`: `Lives.PosNumbers m`; `F.Reach s t`; `F.Lasts t`
* `p`, `w`: the parameters and who is counted
* `m`, `m'`: the two populations (implicit), with `hm`: positive numbers in the first
* `s`, `t`: the evaluation and that situation (implicit), with `ht` and `hl`
* `h`, `hs`: the inequality of the two sums, strict in `t`

The result is the inequality. -/
theorem lowAt_lt (p : LongPar) (w : CountRule) {m m' : Population (Life S)} (hm : PosNumbers m)
    {s t : S} (ht : F.Reach s t) (hl : F.Lasts t)
    (h : ∀ u, counted p w m s u ≤ counted p w m' s u)
    (hs : counted p w m s t < counted p w m' s t) : lowAt F p w m s < lowAt F p w m' s :=
  longLow_strict p ht (fun u _ => present_mono p w hm (h u)) hl (present_strict p w hm hs)

/-- the sum over two populations together.

* `S`: the situations (implicit)
* `p`, `w`: the parameters and who is counted
* `m`, `n`: the populations
* `s`, `u`: the evaluation and the situation that is added up

The result is the equation. -/
theorem counted_add (p : LongPar) (w : CountRule) (m n : Population (Life S)) (s u : S) :
    counted p w (m + n) s u = counted p w m s u + counted p w n s u := by
  rw [counted, Multiset.map_add, Multiset.sum_add]
  rfl

/-- nobody who is counted, no sum.

* `S`: the situations (implicit)
* `p`, `w`: the parameters and who is counted
* `n`: the population (implicit)
* `s`, `u`: the evaluation and the situation that is added up (implicit)
* `h`: none of them is counted

The result is that the sum is 0. -/
theorem counted_none (p : LongPar) (w : CountRule) {n : Population (Life S)} {s u : S}
    (h : ∀ q ∈ n, ¬ w S q.2 s u) : counted p w n s u = 0 := by
  classical
  refine Multiset.sum_eq_zero fun r hr => ?_
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
  exact ite_eq_right (h q hq)

/-- a birth in the example is still to come at `now`.

* `c`, `x`: the entry before the birth, and the power after it

The result is the property. -/
theorem fork_toCome (c x : ℝ) : ToCome fork c .now (bornIn fork.edge c x) :=
  ⟨fork_future.2.1, ⟨.left, fork_future.2.2.1, Or.inl rfl⟩, fun u hu =>
    (bornIn_endsIn fork.edge c x stay u).1.2 hu⟩

/-- two worlds of the example compared at `now`: if the sum over those who are counted is less after
the branching, and nowhere greater before it, long-term powerlessness is less.

* `hm`: `Lives.PosNumbers m`
* `p`, `w`: the parameters and who is counted
* `m`, `m'`: the two populations (implicit), with `hm`: positive numbers in the first
* `h`, `h'`: the two inequalities

The result is the inequality. -/
theorem fork_lt (p : LongPar) (w : CountRule) {m m' : Population (Life Four)} (hm : PosNumbers m)
    (h : ∀ u, ¬ fork.edge u → counted p w m .now u ≤ counted p w m' .now u)
    (h' : ∀ u, fork.edge u → counted p w m .now u < counted p w m' .now u) :
    lowAt fork p w m .now < lowAt fork p w m' .now :=
  lowAt_lt p w hm fork_future.2.2.1 fork_future.2.2.2
    (fun u => (em (fork.edge u)).elim (fun hu => (h' u hu).le) (h u)) (h' .left (Or.inl rfl))

/-! ### Mere addition and neutral births -/

/-- **Mere addition, with time and chance**: from some power `b` on, a birth that is still to come
does not lower the value; `b` is the same for all worlds and populations.

* `c`: the power that is entered for those who do not live
* `p`, `w`: the parameters and who is counted

The axiom quantifies over the situations and the course of events, the others `m`, the number `ω` of
the newborn, their life `l`, and the situation `s` of the evaluation. The result is a
proposition. -/
def AxiomAdditionTime (c : ℝ) : BirthAxiom := fun p w => ∃ b : ℝ, ∀ (S : Type) (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l : Life S) (s : S), 0 < ω → Peopled m → ToCome F c s l →
    (∀ u, l.alive u → b ≤ l.power u) →
    lowAt F p w ((ω, l) ::ₘ m) s ≤ lowAt F p w ((ω, unborn c) ::ₘ m) s

/-- **Neutral births, with time and chance**: a birth that is still to come leaves the value
unchanged, whatever power the newborn will have.

* `c`: the power that is entered for those who do not live
* `p`, `w`: the parameters and who is counted

The axiom quantifies over the same things as `AxiomAdditionTime`. The result is a proposition. -/
def AxiomNeutralBirthsTime (c : ℝ) : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l : Life S) (s : S), 0 < ω → Peopled m → ToCome F c s l →
    lowAt F p w ((ω, l) ::ₘ m) s = lowAt F p w ((ω, unborn c) ::ₘ m) s

/-- if births are neutral, they do not lower the value.

* `c`, `p`, `w`: the entry, the parameters and who is counted (implicit)
* `h`: births are neutral

The result is `AxiomAdditionTime c p w`. -/
theorem AxiomNeutralBirthsTime.addition {c : ℝ} {p : LongPar} {w : CountRule}
    (h : AxiomNeutralBirthsTime c p w) : AxiomAdditionTime c p w :=
  ⟨0, fun S F m ω l s hω hm hl _ => (h S F m ω l s hω hm hl).le⟩

/-- **The verdicts on mere addition and on neutral births.** The rule that counts everybody always
meets the first, with the entry `c` as the bound, and not the second. The rules that count whoever
lives at some time, or at the moment that is added up, fail both: a birth adds a term. The rule that
counts those who live now meets both.

* `p`: the parameters
* `c`: the power that is entered for those who do not live

The result is the conjunction of the verdicts. -/
theorem additionTime_verdicts (p : LongPar) (c : ℝ) :
    (AxiomAdditionTime c p countAll ∧ ¬ AxiomAdditionTime c p countEver ∧
      ¬ AxiomAdditionTime c p countThere ∧ AxiomAdditionTime c p countNow) ∧
    (¬ AxiomNeutralBirthsTime c p countAll ∧ ¬ AxiomNeutralBirthsTime c p countEver ∧
      ¬ AxiomNeutralBirthsTime c p countThere ∧ AxiomNeutralBirthsTime c p countNow) := by
  have pow := fun (x : ℝ) (u : Four) => (bornIn_endsIn fork.edge c x stay u).1
  have fails : ∀ w : CountRule, (∀ u, ¬ w Four (unborn c) .now u) →
      (∀ x u, fork.edge u → w Four (bornIn fork.edge c x) .now u) → ¬ AxiomAdditionTime c p w :=
    fun w h0 h1 ⟨b, H⟩ => by
      refine (H Four fork {(1, stay)} 1 (bornIn fork.edge c b) .now one_pos peopled_stay
        (fork_toCome c b) fun u hu => ((pow b u).1 hu).ge).not_gt ?_
      refine fork_lt p w (peopled_stay.pos_cons one_pos _) (fun u _ => counted_swap p w one_pos _ _
        u (fun h => absurd h (h0 u)) fun h => absurd h (h0 u)) fun u hu => ?_
      rw [(counted_cons p w 1 _ _ _ _).2 (h0 u), (counted_cons p w 1 _ _ _ _).1 (h1 b u hu)]
      exact lt_add_of_pos_left _ (mul_pos one_pos (lowOf_pos _ _))
  have ever := fails countEver (fun _ h => h.elim fun _ h => h) fun _ _ _ => ⟨.left, Or.inl rfl⟩
  have there := fails countThere (fun _ h => h) fun _ _ h => h
  have now : AxiomNeutralBirthsTime c p countNow := fun S F m ω l s _ _ hl => by
    rw [lowAt_cons_of_not F p countNow ω l m s fun _ _ => hl.not_yet,
      lowAt_cons_of_not F p countNow ω (unborn c) m s fun _ _ h => h]
  refine ⟨⟨⟨c, fun S F m ω l s hω hm hl hb => ?_⟩, ever, there, now.addition⟩,
    fun H => ?_, fun H => ever H.addition, fun H => there H.addition, now⟩
  · refine lowAt_le p countAll (hm.pos_cons hω l) fun u =>
      counted_swap p countAll hω m s u (fun _ => trivial) fun _ => ?_
    by_cases hu : l.alive u
    · exact hb u hu
    · exact (hl.entry u hu).ge
  · refine (H Four fork {(1, stay)} 1 (bornIn fork.edge c (c + 1)) .now one_pos peopled_stay
      (fork_toCome c _)).not_lt ?_
    exact fork_lt p countAll (peopled_stay.pos_cons one_pos _)
      (fun u hu => counted_swap p countAll one_pos _ _ u (fun _ => trivial) fun _ =>
        ((pow _ u).2 hu).ge) fun u hu => counted_swap_lt p countAll one_pos _ _ _ trivial trivial
          ((lt_add_one c).trans_eq ((pow _ u).1 hu).symm)

/-! ### No sadistic conclusion -/

/-- **No sadistic conclusion, with time and chance**, for the level `b`: births of humans `a` who
will all have less than `b` as long as they live are never better than births of humans `d` who will
all have more than `b` as long as they live, in the same world.

* `c`: the power that is entered for those who do not live
* `b`: the level that separates the two kinds of births
* `p`, `w`: the parameters and who is counted

The axiom quantifies over the situations and the course of events, the others `m`, the two
populations `a` and `d`, of which one is born and the other is not, and the situation `s` of the
evaluation. The result is a proposition. -/
def AxiomNoSadisticTime (c b : ℝ) : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S)
  (m a d : Population (Life S)) (s : S), Peopled m → PosNumbers a → PosNumbers d → a ≠ 0 → d ≠ 0 →
    (∀ q ∈ a, ToCome F c s q.2 ∧ ∀ u, q.2.alive u → q.2.power u < b) →
    (∀ q ∈ d, ToCome F c s q.2 ∧ ∀ u, q.2.alive u → b < q.2.power u) →
    lowAt F p w (d + (neverBorn c a + m)) s ≤ lowAt F p w (a + (neverBorn c d + m)) s

/-- **The verdicts on the sadistic conclusion.** The rule that counts everybody always avoids it
exactly for the level `b = c`, the entry for those who do not live. The rules that count whoever
lives at some time, or at the moment that is added up, do not avoid it at any level: many births
above it are worse than one below it. The rule that counts those who live now avoids it always.

* `p`: the parameters
* `c`, `b`: the entry and the level

The result is the conjunction of the verdicts. -/
theorem noSadisticTime_verdicts (p : LongPar) (c b : ℝ) :
    (AxiomNoSadisticTime c b p countAll ↔ b = c) ∧ ¬ AxiomNoSadisticTime c b p countEver ∧
    ¬ AxiomNoSadisticTime c b p countThere ∧ AxiomNoSadisticTime c b p countNow := by
  have hlow : ∀ x y : ℝ, x < y → lowOf p.ξ y < lowOf p.ξ x := fun x y h =>
    (lowOf_lt_iff p.ξ_pos).2 h
  have pow := fun (x : ℝ) (u : Four) => (bornIn_endsIn fork.edge c x stay u).1
  have ex : ∀ (w : CountRule) {i j x y : ℝ}, 0 < i → 0 < j → x < b → b < y →
      (0 < i → 0 < j → lowAt fork p w ((i, bornIn fork.edge c x) ::ₘ (j, unborn c) ::ₘ {(1, stay)})
        .now < lowAt fork p w ((j, bornIn fork.edge c y) ::ₘ (i, unborn c) ::ₘ {(1, stay)}) .now) →
      ¬ AxiomNoSadisticTime c b p w := fun w {i j x y} hi hj hx hy hlt H => by
    have one : ∀ {k : ℝ} (l : Life Four), 0 < k → PosNumbers {(k, l)} := fun l hk q hq => by
      rw [Multiset.mem_singleton.1 hq]; exact hk
    have h := H Four fork {(1, stay)} {(i, bornIn fork.edge c x)} {(j, bornIn fork.edge c y)} .now
      peopled_stay (one _ hi) (one _ hj) (Multiset.singleton_ne_zero _)
      (Multiset.singleton_ne_zero _) (fun q hq => by
        rw [Multiset.mem_singleton.1 hq]
        exact ⟨fork_toCome c x, fun u hu => ((pow x u).1 hu).trans_lt hx⟩) fun q hq => by
        rw [Multiset.mem_singleton.1 hq]
        exact ⟨fork_toCome c y, fun u hu => hy.trans_eq ((pow y u).1 hu).symm⟩
    simp only [neverBorn, Multiset.map_singleton, Multiset.singleton_add] at h
    exact h.not_gt (hlt hi hj)
  have hP : ∀ {i j : ℝ} (l l' : Life Four), 0 < i → 0 < j →
      PosNumbers ((i, l) ::ₘ (j, l') ::ₘ {(1, stay)}) := fun l l' hi hj =>
    Multiset.forall_mem_cons.2 ⟨hi, peopled_stay.pos_cons hj l'⟩
  have fails : ∀ w : CountRule, (∀ u, ¬ w Four (unborn c) .now u) →
      (∀ x u, fork.edge u → w Four (bornIn fork.edge c x) .now u) →
      (∀ x y u, w Four (bornIn fork.edge c x) .now u → w Four (bornIn fork.edge c y) .now u) →
      ¬ AxiomNoSadisticTime c b p w := fun w h0 h1 h2 => by
    have hq : 0 < lowOf p.ξ (b - 1) / lowOf p.ξ (b + 1) := div_pos (lowOf_pos _ _) (lowOf_pos _ _)
    refine ex w one_pos (add_pos one_pos hq) (sub_one_lt b) (lt_add_one b) fun hi hj =>
      fork_lt p w (hP _ _ hi hj) (fun u hu => ?_) fun u hu => ?_
    · by_cases hw : w Four (bornIn fork.edge c (b - 1)) .now u
      · rw [(counted_cons p w _ _ _ _ _).1 hw, (counted_cons p w _ _ _ _ _).2 (h0 u),
          (counted_cons p w _ _ _ _ _).1 (h2 _ _ u hw), (counted_cons p w _ _ _ _ _).2 (h0 u),
          (pow _ u).2 hu, (pow _ u).2 hu, add_mul]
        linarith [mul_pos hq (lowOf_pos p.ξ c)]
      · rw [(counted_cons p w _ _ _ _ _).2 hw, (counted_cons p w _ _ _ _ _).2 (h0 u),
          (counted_cons p w _ _ _ _ _).2 fun h => hw (h2 _ _ u h),
          (counted_cons p w _ _ _ _ _).2 (h0 u)]
    · rw [(counted_cons p w _ _ _ _ _).1 (h1 _ u hu), (counted_cons p w _ _ _ _ _).2 (h0 u),
        (counted_cons p w _ _ _ _ _).1 (h1 _ u hu), (counted_cons p w _ _ _ _ _).2 (h0 u),
        (pow _ u).1 hu, (pow _ u).1 hu, add_mul, div_mul_cancel₀ _ (lowOf_pos _ _).ne']
      linarith [lowOf_pos p.ξ (b + 1)]
  have all : ∀ {i j x y : ℝ}, 0 < i → 0 < j → x < b → b < y →
      i * lowOf p.ξ x + j * lowOf p.ξ c < j * lowOf p.ξ y + i * lowOf p.ξ c →
      ¬ AxiomNoSadisticTime c b p countAll := fun {i j x y} hi hj hx hy hlt => by
    have e : ∀ (k k' z : ℝ) (u : Four), counted p countAll ((k, bornIn fork.edge c z) ::ₘ
        (k', unborn c) ::ₘ {(1, stay)}) .now u = k * lowOf p.ξ ((bornIn fork.edge c z).power u) +
          (k' * lowOf p.ξ c + counted p countAll {(1, stay)} .now u) := fun k k' z u => by
      rw [(counted_cons p countAll _ _ _ _ _).1 trivial,
        (counted_cons p countAll _ _ _ _ _).1 trivial]
      rfl
    refine ex countAll hi hj hx hy fun _ _ => fork_lt p countAll (hP _ _ hi hj) (fun u hu => ?_)
      fun u hu => ?_
    · rw [e, e, (pow _ u).2 hu, (pow _ u).2 hu]
      linarith
    · rw [e, e, (pow _ u).1 hu, (pow _ u).1 hu]
      linarith
  refine ⟨⟨fun H => ?_, ?_⟩, fails countEver (fun _ h => h.elim fun _ h => h)
      (fun _ _ _ => ⟨.left, Or.inl rfl⟩) fun _ _ _ h => h, fails countThere (fun _ h => h)
      (fun _ _ h => h) fun _ _ _ h => h, fun S F m a d s _ _ _ _ _ ha hd => ?_⟩
  · by_contra hbc
    rcases lt_or_gt_of_ne hbc with h | h
    · have h1 : lowOf p.ξ c < lowOf p.ξ ((b + c) / 2) := hlow _ _ (by linarith)
      refine all one_pos (div_pos (lowOf_pos p.ξ (b - 1)) (sub_pos.2 h1)) (sub_one_lt b)
        (show b < (b + c) / 2 by linarith) ?_ H
      have h2 := div_mul_cancel₀ (lowOf p.ξ (b - 1)) (sub_pos.2 h1).ne'
      rw [mul_sub] at h2
      linarith [lowOf_pos p.ξ c]
    · have h1 : lowOf p.ξ ((b + c) / 2) < lowOf p.ξ c := hlow _ _ (by linarith)
      refine all (div_pos (lowOf_pos p.ξ c) (sub_pos.2 h1)) one_pos
        (show (b + c) / 2 < b by linarith) (lt_add_one b) ?_ H
      have h2 := div_mul_cancel₀ (lowOf p.ξ c) (sub_pos.2 h1).ne'
      rw [mul_sub] at h2
      linarith [lowOf_pos p.ξ (b + 1)]
  · rintro rfl S F m a d s hm hpa hpd _ _ ha hd
    have e : ∀ (n : Population (Life S)) (u : S), counted p countAll n s u =
        (n.map fun q => q.1 * lowOf p.ξ (q.2.power u)).sum := fun n u =>
      congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ite_eq_left trivial)
    refine lowAt_le p countAll (fun q hq => (Multiset.mem_add.1 hq).elim (hpd q) fun h =>
      (Multiset.mem_add.1 h).elim (fun h => ?_) (hm.1 q)) fun u => ?_
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 h
      exact hpa r hr
    · have h1 : counted p countAll d s u ≤ counted p countAll (neverBorn b d) s u := by
        rw [e, e, neverBorn, Multiset.map_map]
        exact Multiset.sum_map_le_sum_map _ _ fun q hq => mul_le_mul_of_nonneg_left
          ((lowOf_le_iff p.ξ_pos).2 ((em (q.2.alive u)).elim (fun h => ((hd q hq).2 u h).le)
            fun h => ((hd q hq).1.entry u h).ge)) (hpd q hq).le
      have h2 : counted p countAll (neverBorn b a) s u ≤ counted p countAll a s u := by
        rw [e, e, neverBorn, Multiset.map_map]
        exact Multiset.sum_map_le_sum_map _ _ fun q hq => mul_le_mul_of_nonneg_left
          ((lowOf_le_iff p.ξ_pos).2 ((em (q.2.alive u)).elim (fun h => ((ha q hq).2 u h).le)
            fun h => ((ha q hq).1.entry u h).le)) (hpa q hq).le
      rw [counted_add, counted_add, counted_add, counted_add]
      linarith
  · have hn : ∀ n : Population (Life S), ∀ q ∈ neverBorn c n, ¬ q.2.alive s := fun n q hq => by
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hq
      exact id
    refine (longLow_congr p s fun u _ => congrArg (· ^ (p.η / p.ξ)) ?_).le
    rw [counted_add, counted_add, counted_add, counted_add,
      counted_none p countNow fun q hq => (hd q hq).1.not_yet, counted_none p countNow (hn a),
      counted_none p countNow fun q hq => (ha q hq).1.not_yet, counted_none p countNow (hn d)]

/-! ### No gain from a replacement -/

/-- **No gain from a replacement, with time and chance**: if with the entry into the situations `D`
humans die, and as many others are born there, the value is not higher than if the first live on and
the others are never born; this is asked for whatever power the newborn will have. Reading: the dead
have at most the power that they would have had alive.

* `c`: the power that is entered for those who do not live
* `p`, `w`: the parameters and who is counted

The axiom quantifies over the situations and the course of events, the others `m`, the number `ω` of
those who die and of those who are born, the life `l` that the first would have, the life `n` of the
newborn, the situations `D`, which no step leaves, and the situation `s` of the evaluation, in which
the first live. The result is a proposition. -/
def AxiomNoGainReplaceTime (c : ℝ) : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l n : Life S) (D : S → Prop) (s : S), 0 < ω → Peopled m →
    (∀ u v, D u → F.Moves u v → D v) → l.alive s → ¬ D s → (∀ u, D u → c ≤ l.power u) →
    ToCome F c s n → (∀ u, n.alive u → D u) →
    lowAt F p w ((ω, unborn c) ::ₘ (ω, l) ::ₘ m) s ≤
      lowAt F p w ((ω, n) ::ₘ (ω, endsIn D c l) ::ₘ m) s

/-- **The exact condition for a gain, if everybody is counted always**: with one power `x` after the
entry into `D` for those who would live on, and one power `y` for the newborn, the replacement does
not raise the value exactly for `y ≤ x`.

* `S`: the situations (implicit)
* `F`: the course of events (implicit)
* `D`: a property of situations (implicit)
* `x`: a number (implicit)
* `hm`, `hω`, `hx`, `ht`: `Lives.PosNumbers m`; `0 < ω`; `∀ (u : S), D u → l.power u = x`; `F.Reach
  s t`
* `hl`, `hD`: `F.Lasts t`; `D t`
* `p`: the parameters
* `c`: the power that is entered for those who do not live
* `m`: the others (implicit), with `hm`: positive numbers
* `ω`: the number of humans in each group (implicit), with `hω`: positive
* `l`: the life without the death (implicit), with `hx`: its power in `D` is `x`
* `y`: the power of the newborn; `D`: the situations after the replacement (implicit)
* `s`, `t`: the evaluation and a situation in `D` (implicit), with `ht`, `hl`, `hD`: it can be
  reached, lasts, and lies in `D`

The result is the equivalence. -/
theorem countAll_replace_iff (p : LongPar) (c : ℝ) {m : Population (Life S)} (hm : PosNumbers m)
    {ω : ℝ} (hω : 0 < ω) {l : Life S} {D : S → Prop} {x : ℝ} (hx : ∀ u, D u → l.power u = x) (y : ℝ)
    {s t : S} (ht : F.Reach s t) (hl : F.Lasts t) (hD : D t) :
    lowAt F p countAll ((ω, unborn c) ::ₘ (ω, l) ::ₘ m) s ≤
      lowAt F p countAll ((ω, bornIn D c y) ::ₘ (ω, endsIn D c l) ::ₘ m) s ↔ y ≤ x := by
  have hP : ∀ a b : Life S, PosNumbers ((ω, a) ::ₘ (ω, b) ::ₘ m) := fun a b =>
    Multiset.forall_mem_cons.2 ⟨hω, Multiset.forall_mem_cons.2 ⟨hω, hm⟩⟩
  have e : ∀ (a b : Life S) (u : S), counted p countAll ((ω, a) ::ₘ (ω, b) ::ₘ m) s u =
      ω * lowOf p.ξ (a.power u) + (ω * lowOf p.ξ (b.power u) + counted p countAll m s u) :=
    fun a b u => by
      rw [(counted_cons p countAll _ _ _ _ _).1 trivial,
        (counted_cons p countAll _ _ _ _ _).1 trivial]
  have b1 : ∀ u, (D u → (bornIn D c y).power u = y) ∧ (¬ D u → (bornIn D c y).power u = c) :=
    fun u => (bornIn_endsIn D c y l u).1
  have b2 : ∀ u, (D u → (endsIn D c l).power u = c) ∧
      (¬ D u → (endsIn D c l).power u = l.power u) := fun u => (bornIn_endsIn D c y l u).2
  refine ⟨fun h => not_lt.1 fun hxy => h.not_gt ?_, fun h => lowAt_le p _ (hP _ _) fun u => ?_⟩
  · have hlt := mul_lt_mul_of_pos_left ((lowOf_lt_iff p.ξ_pos).2 hxy) hω
    refine lowAt_lt p _ (hP _ _) ht hl (fun u => ?_) ?_
    · rw [e, e]
      by_cases hu : D u
      · rw [(b1 u).1 hu, (b2 u).1 hu, hx u hu]
        show _ ≤ ω * lowOf p.ξ c + _
        linarith
      · rw [(b1 u).2 hu, (b2 u).2 hu]
        exact le_rfl
    · rw [e, e, (b1 t).1 hD, (b2 t).1 hD, hx t hD]
      show _ < ω * lowOf p.ξ c + _
      linarith
  · have hle := mul_le_mul_of_nonneg_left ((lowOf_le_iff p.ξ_pos).2 h) hω.le
    rw [e, e]
    by_cases hu : D u
    · rw [(b1 u).1 hu, (b2 u).1 hu, hx u hu]
      show ω * lowOf p.ξ c + _ ≤ _
      linarith
    · rw [(b1 u).2 hu, (b2 u).2 hu]
      exact le_rfl

/-- **The verdicts on replacements.** The rule that counts everybody always, and the one that counts
those who live at the moment that is added up, fail the axiom: newborn with more power raise the
value. The rule that counts everybody who ever lives meets it, since the dead keep their term; so
does the one that counts those who live now, since it does not count the newborn.

* `p`: the parameters
* `c`: the power that is entered for those who do not live

The result is the conjunction of the verdicts. -/
theorem noGainReplaceTime_verdicts (p : LongPar) (c : ℝ) : ¬ AxiomNoGainReplaceTime c p countAll ∧
    AxiomNoGainReplaceTime c p countEver ∧ ¬ AxiomNoGainReplaceTime c p countThere ∧
    AxiomNoGainReplaceTime c p countNow := by
  have holds : ∀ w : CountRule, (∀ (S : Type) (s u : S), ¬ w S (unborn c) s u) →
      (∀ (S : Type) (l : Life S) (D : S → Prop) (s u : S), l.alive s → ¬ D s →
        w S (endsIn D c l) s u) → AxiomNoGainReplaceTime c p w :=
    fun w h0 h1 S F m ω l n D s hω hm _ hl hs hc _ _ => by
      refine lowAt_le p w (Multiset.forall_mem_cons.2 ⟨hω, hm.pos_cons hω l⟩) fun u => ?_
      rw [(counted_cons p w ω (unborn c) _ s u).2 (h0 S s u)]
      refine (counted_swap p w hω m s u (fun _ => h1 S l D s u hl hs) fun _ => ?_).trans ?_
      · by_cases hu : D u
        · exact ((bornIn_endsIn D c c l u).2.1 hu).trans_le (hc u hu)
        · exact ((bornIn_endsIn D c c l u).2.2 hu).le
      · by_cases hn : w S n s u
        · rw [(counted_cons p w ω n _ s u).1 hn]
          exact le_add_of_nonneg_left (mul_pos hω (lowOf_pos _ _)).le
        · exact ((counted_cons p w ω n _ s u).2 hn).ge
  have ex := fun w (H : AxiomNoGainReplaceTime c p w) => H Four fork {(1, stay)} 1
    ⟨fun _ => c, fun _ => True⟩ (bornIn fork.edge c (c + 1)) fork.edge .now one_pos peopled_stay
    fork_future.1 trivial fork_future.2.1 (fun _ _ => le_rfl) (fork_toCome c _) fun _ h => h
  refine ⟨fun H => ?_, holds countEver (fun _ _ _ h => h.elim fun _ h => h)
    fun _ _ _ s _ hl hs => ⟨s, hl, hs⟩, fun H => (ex _ H).not_gt ?_,
    holds countNow (fun _ _ _ h => h) fun _ _ _ _ _ hl hs => ⟨hl, hs⟩⟩
  · exact (lt_add_one c).not_ge ((countAll_replace_iff p c peopled_stay.1 one_pos (fun _ _ => rfl)
      (c + 1) fork_future.2.2.1 fork_future.2.2.2 (Or.inl rfl)).1 (ex _ H))
  · have h1 := fun (l : Life Four) (m : Population (Life Four)) (u : Four) =>
      counted_cons p countThere 1 l m .now u
    refine fork_lt p countThere (Multiset.forall_mem_cons.2 ⟨one_pos, peopled_stay.pos_cons one_pos
      _⟩) (fun u hu => ?_) fun u hu => ?_
    · rw [(h1 (bornIn fork.edge c (c + 1)) _ u).2 hu, (h1 (endsIn _ _ _) _ u).1 ⟨trivial, hu⟩,
        (h1 (unborn c) _ u).2 id, (h1 ⟨fun _ => c, fun _ => True⟩ _ u).1 trivial,
        (bornIn_endsIn _ c c _ u).2.2 hu]
    · rw [(h1 (bornIn fork.edge c (c + 1)) _ u).1 hu, (h1 (endsIn _ _ _) _ u).2 fun h => h.2 hu,
        (h1 (unborn c) _ u).2 id, (h1 ⟨fun _ => c, fun _ => True⟩ _ u).1 trivial,
        (bornIn_endsIn _ c _ stay u).1.1 hu]
      linarith [(lowOf_lt_iff p.ξ_pos).2 (lt_add_one c)]

end Births

end SafeAgents
