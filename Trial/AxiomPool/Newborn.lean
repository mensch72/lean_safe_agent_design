import Trial.Power.BirthsMomentTable
import Trial.Power.BirthsTimeVerdicts

/-!
# The pool of axioms: births, deaths and trades with those who come later (trial, for review)

Six more axioms on **who is counted** when the members of a population are born and die, with a
verdict for each of the four rules of `Trial/Power/BirthsTime.lean`: everybody at all times
(`countAll`, the rule of the published note, whose models have the same players in every situation),
everybody who ever lives (`countEver`), those who live at the moment that is added up
(`countThere`), and those who live at the moment of the evaluation (`countNow`). Every player stands
for a number of humans.

| Axiom | `countAll` | `countEver` | `countThere` | `countNow` |
|---|---|---|---|---|
| `AxiomDeathPasses` | holds | holds | fails | holds |
| `AxiomNewborn` | holds | holds | holds | fails |
| `AxiomNewbornNext` | holds | holds | holds | holds |
| `AxiomLaterLoss` | holds | holds | holds | fails |
| `AxiomTradeLater` | holds | holds | holds | fails |
| `AxiomOneLevel c` | holds | fails | fails | fails |

* `AxiomDeathPasses`: **no gain from a death**, also where the dying humans acted before and now do
  not, if the others are not affected. Reading: the dead have at most the power that they would have
  had alive (the rules that count the dead read the power that is entered for them).
* `AxiomNewborn`, `AxiomNewbornNext`: **the start of a newborn counts**: of two branches after both
  of which these humans are born, and which are alike for all others, the one with more power for
  them has more long-term power. In the first the branches are compared by those who are counted
  before the branch, in the second by those who are counted at its first situation, where the
  newborn already live.
* `AxiomLaterLoss`: **a loss of power of humans who are not yet born is a loss now.**
* `AxiomTradeLater`: a trade that takes the later power of humans who are **not yet born**, and who
  would then have the power of the traders, is no better than the same trade against the own
  future of equally many traders. The three rules that
  meet it give the two trades the same value (`tradeLater_equal`), because they read only how many
  humans have which power at each moment; so the stricter reading "worse" is met by none of the
  four.
* `AxiomOneLevel c`: **births and deaths have one level**: if the unborn and the dead have the power
  `c`, a birth into the power `x` changes nothing exactly if `x = c`, and a death out of the power
  `x` changes nothing exactly if `x = c`. For `countAll` the sum is then
  `∑_{alive} ω_h (2^(−ξ I_h) − 2^(−ξ c))` and a constant (`counted_level`).

The proofs rest on `longLow_strict`: long-term powerlessness rises strictly if the present
powerlessness rises in one situation that can be reached and lasts for some time.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Flow.Lasts`, `Alike`, the six axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {S : Type} {F : Flow S}

/-! ### Strict monotonicity -/

/-- **the situation lasts for some time**: it is the last one, or with positive probability it takes
a positive time until the next.

* `S`: the situations (implicit)
* `F`: the course of events
* `u`: the situation

The result is a proposition. -/
def Flow.Lasts (F : Flow S) (u : S) : Prop := F.edge u ∨ ∃ m ∈ (F.next u).support, 0 < m.1

/-- a mean rises strictly if no value falls and one value of positive weight rises.

* `hd`, `h`, `hs`: `∀ (x : X), 0 ≤ d x`; `∀ x ∈ d.support, f x ≤ g x`; `∃ x ∈ d.support, f x < g x`
* `X`: the values
* `d`: the law, with `hd`: no weight is negative
* `f`, `g`: the two functions, with `h`: `f` is at most `g` where the law has weight, and `hs`:
  strictly somewhere there

The result is the inequality. -/
theorem expect_lt {X : Type} {d : Meas ℝ X} (hd : ∀ x, 0 ≤ d x) {f g : X → ℝ}
    (h : ∀ x ∈ d.support, f x ≤ g x) (hs : ∃ x ∈ d.support, f x < g x) :
    Meas.expect d f < Meas.expect d g := by
  obtain ⟨x, hx, hlt⟩ := hs
  refine Finset.sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left (h y hy) (hd y)) ⟨x, hx, ?_⟩
  exact mul_lt_mul_of_pos_left hlt (lt_of_le_of_ne (hd x) (Finsupp.mem_support_iff.1 hx).symm)

/-- **long-term powerlessness rises strictly** if present powerlessness falls nowhere and rises in
one situation that can be reached and lasts for some time.

* `S`: the situations (implicit)
* `ht`: `F.Reach s t`
* `F`: the course of events
* `p`: the parameters
* `y`, `y'`: two courses of present powerlessness
* `s`, `t`: the situation of the evaluation and the one where it rises, with `ht`: `s` leads to `t`
* `h`: nowhere after `s` is `y` greater than `y'`
* `hl`: `t` lasts for some time
* `hy`: at `t` the first is smaller

The result is the inequality. -/
theorem longLow_strict (p : LongPar) {y y' : S → ℝ} {s t : S} (ht : F.Reach s t)
    (h : ∀ u, F.Reach s u → y u ≤ y' u) (hl : F.Lasts t) (hy : y t < y' t) :
    longLow F p y s < longLow F p y' s := by
  induction ht using ReflTransGen.head_induction_on with
  | refl =>
    by_cases he : F.edge t
    · rw [longLow_edge he, longLow_edge he]
      exact mul_lt_mul_of_pos_left hy p.κ_pos
    · rw [longLow_step he, longLow_step he]
      obtain ⟨m, hm, hm0⟩ := hl.resolve_left he
      have hd : ∀ a ∈ (F.next t).support, expFactor p.r a.1 ≤ 1 := fun a ha => Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg p.r_pos.le (F.wait_nonneg t he a ha)))
      have hv : ∀ a ∈ (F.next t).support, longLow F p y a.2 ≤ longLow F p y' a.2 := fun a ha =>
        longLow_mono p a.2 fun u hu => h u (ReflTransGen.head ⟨he, a.1, ha⟩ hu)
      refine expect_lt (F.prob t he).1 (fun a ha => ?_) ⟨m, hm, ?_⟩
      · exact add_le_add (mul_le_mul_of_nonneg_left hy.le (mul_nonneg p.κ_pos.le
          (sub_nonneg.2 (hd a ha)))) (mul_le_mul_of_nonneg_left (hv a ha) (Real.exp_pos _).le)
      · have h1 : expFactor p.r m.1 < 1 :=
          Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos p.r_pos hm0))
        exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hy (mul_pos p.κ_pos (sub_pos.2 h1)))
          (mul_le_mul_of_nonneg_left (hv m hm) (Real.exp_pos _).le)
  | head hsu hut ih =>
    rename_i s u
    obtain ⟨he, d, hd⟩ := hsu
    have h1 := ih fun v hv => h v (ReflTransGen.head ⟨he, d, hd⟩ hv)
    rw [longLow_step he, longLow_step he]
    refine expect_lt (F.prob s he).1 (fun a ha => ?_) ⟨(d, u), hd, ?_⟩
    · have h2 : expFactor p.r a.1 ≤ 1 := Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg p.r_pos.le (F.wait_nonneg s he a ha)))
      exact add_le_add (mul_le_mul_of_nonneg_left (h s ReflTransGen.refl) (mul_nonneg p.κ_pos.le
        (sub_nonneg.2 h2))) (mul_le_mul_of_nonneg_left (longLow_mono p a.2 fun v hv =>
          h v (ReflTransGen.head ⟨he, a.1, ha⟩ hv)) (Real.exp_pos _).le)
    · have h2 : expFactor p.r d ≤ 1 := Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg p.r_pos.le (F.wait_nonneg s he (d, u) hd)))
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (h s ReflTransGen.refl)
        (mul_nonneg p.κ_pos.le (sub_nonneg.2 h2))) (mul_lt_mul_of_pos_left h1 (Real.exp_pos _))

/-! ### The sum over those who are counted -/

/-- the sum over those who are counted is not negative.

* `S`: the situations (implicit)
* `hm`: `Lives.PosNumbers m`
* `p`: the parameters
* `w`: who is counted
* `m`: the population, with `hm`: positive numbers of humans
* `s`, `u`: the moment of the evaluation and the one that is added up

The result is the inequality. -/
theorem counted_nonneg (p : LongPar) (w : CountRule) {m : Population (Life S)} (hm : PosNumbers m)
    (s u : S) : 0 ≤ counted p w m s u := by
  refine Multiset.sum_nonneg fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
  split_ifs
  · exact mul_nonneg (hm q hq).le (lowOf_pos _ _).le
  · exact le_rfl

/-- present powerlessness follows the sum over those who are counted.

* `S`: the situations (implicit)
* `hm`: `Lives.PosNumbers m`
* `p`: the parameters
* `w`: who is counted
* `m`, `m'`: two populations, with `hm`: positive numbers of humans in the first
* `s`, `u`: the moment of the evaluation and the one that is added up
* `s'`, `u'`: the same two for the second population
* `h`: the first sum is at most the second

The result is the inequality. -/
theorem present_mono (p : LongPar) (w : CountRule) {m m' : Population (Life S)}
    (hm : PosNumbers m) {s u s' u' : S} (h : counted p w m s u ≤ counted p w m' s' u') :
    present p w m s u ≤ present p w m' s' u' :=
  Real.rpow_le_rpow (counted_nonneg p w hm s u) h (div_nonneg p.η_pos.le p.ξ_pos.le)

/-- present powerlessness follows the sum over those who are counted, strictly.

* `S`: the situations (implicit)
* `hm`: `Lives.PosNumbers m`
* `p`: the parameters
* `w`: who is counted
* `m`, `m'`: two populations, with `hm`: positive numbers of humans in the first
* `s`, `u`: the moment of the evaluation and the one that is added up
* `s'`, `u'`: the same two for the second population
* `h`: the first sum is less than the second

The result is the inequality. -/
theorem present_strict (p : LongPar) (w : CountRule) {m m' : Population (Life S)}
    (hm : PosNumbers m) {s u s' u' : S} (h : counted p w m s u < counted p w m' s' u') :
    present p w m s u < present p w m' s' u' :=
  Real.rpow_lt_rpow (counted_nonneg p w hm s u) h (div_pos p.η_pos p.ξ_pos)

/-- the sum over those who are counted when one player has another life with at most the power
there.

* `S`: the situations (implicit)
* `hω`: `0 < ω`
* `p`: the parameters
* `w`: who is counted
* `ω`: the number of humans of the player, with `hω`: positive
* `l`, `l'`: the two lives
* `m`: the others
* `s`, `u`: the moment of the evaluation and the one that is added up
* `hw`: whoever counts with the life `l` counts with the life `l'` too
* `hp`: if it counts with the life `l`, its power is at most that of `l`

The result is the inequality. -/
theorem counted_swap (p : LongPar) (w : CountRule) {ω : ℝ} (hω : 0 < ω) {l l' : Life S}
    (m : Population (Life S)) (s u : S) (hw : w S l s u → w S l' s u)
    (hp : w S l s u → l'.power u ≤ l.power u) :
    counted p w ((ω, l) ::ₘ m) s u ≤ counted p w ((ω, l') ::ₘ m) s u := by
  by_cases h : w S l s u
  · rw [(counted_cons p w ω l m s u).1 h, (counted_cons p w ω l' m s u).1 (hw h)]
    have h1 := mul_le_mul_of_nonneg_left ((lowOf_le_iff p.ξ_pos).2 (hp h)) hω.le
    linarith
  · rw [(counted_cons p w ω l m s u).2 h]
    by_cases h' : w S l' s u
    · rw [(counted_cons p w ω l' m s u).1 h']
      have h1 := mul_pos hω (lowOf_pos p.ξ (l'.power u))
      linarith
    · rw [(counted_cons p w ω l' m s u).2 h']

/-- the same, strictly, for a player who counts and has strictly less power.

* `S`: the situations (implicit)
* `hω`: `0 < ω`
* `p`: the parameters
* `w`: who is counted
* `ω`: the number of humans of the player, with `hω`: positive
* `l`, `l'`: the two lives
* `m`: the others
* `s`, `u`: the moment of the evaluation and the one that is added up
* `hw`, `hw'`: the player counts with both lives
* `hp`: its power with the life `l'` is less

The result is the inequality. -/
theorem counted_swap_lt (p : LongPar) (w : CountRule) {ω : ℝ} (hω : 0 < ω) {l l' : Life S}
    (m : Population (Life S)) (s u : S) (hw : w S l s u) (hw' : w S l' s u)
    (hp : l'.power u < l.power u) :
    counted p w ((ω, l) ::ₘ m) s u < counted p w ((ω, l') ::ₘ m) s u := by
  rw [(counted_cons p w ω l m s u).1 hw, (counted_cons p w ω l' m s u).1 hw']
  have h1 := mul_lt_mul_of_pos_left ((lowOf_lt_iff p.ξ_pos).2 hp) hω
  linarith

/-- the sum over those who are counted is the same if everybody counts at both places or at neither,
with the same power.

* `S`: the situations (implicit)
* `p`: the parameters
* `w`: who is counted
* `m`: the population
* `s`, `u`: the moment of the evaluation and the one that is added up
* `s'`, `u'`: two other such moments
* `h`: each member counts at both or at neither, with the same power

The result is the equation. -/
theorem counted_congr (p : LongPar) (w : CountRule) {m : Population (Life S)} {s u s' u' : S}
    (h : ∀ q ∈ m, (w S q.2 s u ↔ w S q.2 s' u') ∧ q.2.power u = q.2.power u') :
    counted p w m s u = counted p w m s' u' := by
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => ?_)
  obtain ⟨h1, h2⟩ := h q hq
  by_cases hw : w S q.2 s u
  · rw [ite_eq_left hw, ite_eq_left (h1.1 hw), h2]
  · rw [ite_eq_right hw, ite_eq_right fun h' => hw (h1.2 h')]

/-- one player more keeps the numbers of humans positive.

* `S`: the situations (implicit)
* `hm`, `hω`: `Births.Peopled m`; `0 < ω`
* `m`: the population, with `hm`: somebody lives in every situation, and numbers are positive
* `ω`: the number of humans of the new player, with `hω`: positive
* `l`: its life

The result is the property. -/
theorem Peopled.pos_cons {m : Population (Life S)} (hm : Peopled m) {ω : ℝ} (hω : 0 < ω)
    (l : Life S) : PosNumbers ((ω, l) ::ₘ m) := Multiset.forall_mem_cons.2 ⟨hω, hm.1⟩

/-! ### Deaths of those who acted -/

/-- **No gain from a death, also where the dying acted before**, if the others are not affected.
Reading: the dead have at most the power that they would have had alive.

* `p`: the parameters
* `w`: who is counted

The axiom quantifies over: the situations `S` and the course of events `F`; the others `m`, of whom
one lives in every situation; the number `ω` of the humans who die; their life `l` without the death
and `l'` with it; the situations `D` after the death, which nothing leaves; and the situation `s` of
the evaluation, before the death. Outside `D` the powers agree. The result is a proposition. -/
def AxiomDeathPasses : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l l' : Life S) (D : S → Prop) (s : S), 0 < ω → Peopled m →
    (∀ u v, D u → F.Moves u v → D v) → (∃ u, l.alive u ∧ ¬ D u) →
    (∀ u, ¬ D u → l'.power u = l.power u) → (∀ u, D u → l'.power u ≤ l.power u) →
    (∀ u, l'.alive u ↔ l.alive u ∧ ¬ D u) → ¬ D s →
    lowAt F p w ((ω, l) ::ₘ m) s ≤ lowAt F p w ((ω, l') ::ₘ m) s

/-- a rule that counts the dead wherever it would count them alive meets the axiom.

* `p`: the parameters
* `w`: who is counted
* `h`: whoever counts with a life counts also if the life ends after a moment at which it was
  counted or lived

The result is the axiom. -/
theorem deathPasses_of (p : LongPar) {w : CountRule} (h : ∀ (S : Type) (l l' : Life S)
    (D : S → Prop) (s u : S), (∃ u, l.alive u ∧ ¬ D u) → (∀ u, l'.alive u ↔ l.alive u ∧ ¬ D u) →
      ¬ D s → w S l s u → w S l' s u) : AxiomDeathPasses p w := by
  intro S F m ω l l' D s hω hm _ hl h0 h1 ha hs
  refine longLow_mono p s fun u _ => present_mono p w (hm.pos_cons hω l)
    (counted_swap p w hω m s u (h S l l' D s u hl ha hs) fun _ => ?_)
  by_cases hD : D u
  · exact h1 u hD
  · exact (h0 u hD).le

/-- **the verdicts on deaths of those who acted**: met by the rules that count everybody, everybody
who ever lives, and those who live now; not by the one that counts those who live at the moment
that is added up, because there a death takes a term out of the sum.

* `p`: the parameters

The result is the conjunction of the four. -/
theorem deathPasses_verdicts (p : LongPar) : AxiomDeathPasses p countAll ∧
    AxiomDeathPasses p countEver ∧ ¬ AxiomDeathPasses p countThere ∧
    AxiomDeathPasses p countNow := by
  refine ⟨deathPasses_of p fun _ _ _ _ _ _ _ _ _ _ => trivial,
    deathPasses_of p fun _ _ _ _ _ _ hl ha _ _ => hl.imp fun u hu => (ha u).2 hu,
    fun H => (countThere_verdicts p).2.2.1 ?_,
    deathPasses_of p fun _ _ _ _ s _ _ ha hs hw => (ha s).2 ⟨hw, hs⟩⟩
  exact fun S F m ω l l' D s hω hm hD hl h0 ha hs =>
    H S F m ω l l' D s hω hm hD hl (fun u _ => congrFun h0 u) (fun u _ => (congrFun h0 u).le) ha hs

/-! ### Newborn humans -/

/-- **two branches that run alike**: the map `φ` carries the course of events after `u` onto the one
after `φ u`.

* `S`: the situations (implicit)
* `F`: the course of events
* `φ`: the map
* `u`: the first situation of the one branch

The structure is a proposition. -/
structure Alike (F : Flow S) (φ : S → S) (u : S) : Prop where
  /-- the two branches end at the same places -/
  edge : ∀ x, F.Reach u x → (F.edge (φ x) ↔ F.edge x)
  /-- they go on alike, with the same times and probabilities -/
  next : ∀ x, F.Reach u x → ¬ F.edge x →
    F.next (φ x) = Meas.map (fun m => (m.1, φ m.2)) (F.next x)

/-- the long-term powerlessness of one of two branches that run alike, read on the other.

* `S`: the situations (implicit)
* `h`: `Births.Alike F φ u`
* `F`: the course of events
* `p`: the parameters
* `y`: a course of present powerlessness
* `φ`: the map between the branches
* `u`: the first situation of the one branch, with `h`: the branches run alike

The result is the equation. -/
theorem longLow_alike (p : LongPar) (y : S → ℝ) {φ : S → S} {u : S} (h : Alike F φ u) :
    longLow F p y (φ u) = longLow F p (fun x => y (φ x)) u := by
  induction hn : F.rank u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hu : F.edge u
    · rw [longLow_edge hu, longLow_edge ((h.edge u ReflTransGen.refl).2 hu)]
    · rw [longLow_step hu, longLow_step fun e => hu ((h.edge u ReflTransGen.refl).1 e),
        h.next u ReflTransGen.refl hu, Meas.expect_map]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hr : ∀ x, F.Reach a.2 x → F.Reach u x := fun x hx =>
        ReflTransGen.head ⟨hu, a.1, ha⟩ hx
      have h1 := ih _ (hn ▸ F.lower u hu a ha) (u := a.2)
        ⟨fun x hx => h.edge x (hr x hx), fun x hx => h.next x (hr x hx)⟩ rfl
      simp only [h1]

/-- **the start of a newborn counts, for those who are counted before the branch**: of two branches
that run alike for all others, the one in which humans who are not yet born will have more power has
more long-term power (less powerlessness).

* `p`: the parameters
* `w`: who is counted

The axiom quantifies over: the situations and the course of events; the others `m`; the number `ω`
of the newborn humans and their life `l`; the map `φ` between the branches; the situation `s` before
the branch; the first situations `u` and `φ u` of the two; and a situation `t` of the first branch
that lasts for some time, in which they live and have strictly more power than in its counterpart.
The result is a proposition. -/
def AxiomNewborn : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l : Life S) (φ : S → S) (s u t : S), 0 < ω → Peopled m → ¬ l.alive s →
    F.Moves s u → F.Moves s (φ u) → Alike F φ u →
    (∀ q ∈ m, ∀ x, F.Reach u x →
      (q.2.alive x ↔ q.2.alive (φ x)) ∧ q.2.power x = q.2.power (φ x)) →
    (∀ x, F.Reach u x → (l.alive x ↔ l.alive (φ x)) ∧ l.power (φ x) ≤ l.power x) →
    F.Reach u t → F.Lasts t → l.alive t → l.power (φ t) < l.power t →
    lowFrom F p w ((ω, l) ::ₘ m) s u < lowFrom F p w ((ω, l) ::ₘ m) s (φ u)

/-- **the start of a newborn counts, for those who are counted at the next situation**, where the
newborn already live.

* `p`: the parameters
* `w`: who is counted

The axiom quantifies over the same data as `AxiomNewborn`; the newborn live in the first situations
of both branches, and each branch is evaluated there. The result is a proposition. -/
def AxiomNewbornNext : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l : Life S) (φ : S → S) (s u t : S), 0 < ω → Peopled m →
    ¬ l.alive s → F.Moves s u → F.Moves s (φ u) → Alike F φ u →
    (∀ q ∈ m, ∀ x, F.Reach u x →
      (q.2.alive x ↔ q.2.alive (φ x)) ∧ q.2.power x = q.2.power (φ x)) →
    (∀ x, F.Reach u x → (l.alive x ↔ l.alive (φ x)) ∧ l.power (φ x) ≤ l.power x) →
    F.Reach u t → F.Lasts t → l.alive t → l.power (φ t) < l.power t → l.alive u →
    lowAt F p w ((ω, l) ::ₘ m) u < lowAt F p w ((ω, l) ::ₘ m) (φ u)

/-- the comparison of two branches that run alike, for any rule that counts the newborn where their
power differs.

* `S`: the situations (implicit)
* `F`: the course of events (implicit)
* `hm`, `hω`, `ha`, `ht`: `Lives.PosNumbers m`; `0 < ω`; `Births.Alike F φ u`; `F.Reach u t`
* `hl`, `hw`, `hw'`, `hp`: `F.Lasts t`; `w S l s t`; `w S l s' (φ t)`; `l.power (φ t) < l.power t`
* `p`: the parameters
* `w`: who is counted
* `m`: the others, with `hm`: positive numbers of humans
* `ω`: the number of the newborn humans, with `hω`: positive
* `l`: their life
* `φ`: the map between the branches
* `s`, `s'`: the moments of the evaluation of the two branches
* `u`: the first situation of the first branch, with `ha`: the branches run alike
* `h1`: every other member counts in both or in neither, with the same power
* `h2`: the newborn count in the second branch where they count in the first, with at most the power
* `t`: a situation of the first branch, with `ht`: it can be reached, `hl`: it lasts, `hw`, `hw'`:
  they count in both, and `hp`: they have strictly more power in the first

The result is the inequality. -/
theorem newborn_of (p : LongPar) (w : CountRule) {m : Population (Life S)} (hm : PosNumbers m)
    {ω : ℝ} (hω : 0 < ω) {l : Life S} {φ : S → S} {s s' u t : S} (ha : Alike F φ u)
    (h1 : ∀ q ∈ m, ∀ x, F.Reach u x →
      (w S q.2 s x ↔ w S q.2 s' (φ x)) ∧ q.2.power x = q.2.power (φ x))
    (h2 : ∀ x, F.Reach u x → (w S l s x → w S l s' (φ x)) ∧ l.power (φ x) ≤ l.power x)
    (ht : F.Reach u t) (hl : F.Lasts t) (hw : w S l s t) (hw' : w S l s' (φ t))
    (hp : l.power (φ t) < l.power t) :
    lowFrom F p w ((ω, l) ::ₘ m) s u < lowFrom F p w ((ω, l) ::ₘ m) s' (φ u) := by
  have hpos : PosNumbers ((ω, l) ::ₘ m) := Multiset.forall_mem_cons.2 ⟨hω, hm⟩
  have hc : ∀ x, F.Reach u x → counted p w m s x = counted p w m s' (φ x) := fun x hx =>
    counted_congr p w fun q hq => h1 q hq x hx
  rw [lowFrom, lowFrom, longLow_alike p _ ha]
  refine longLow_strict p ht (fun x hx => present_mono p w hpos ?_) hl (present_strict p w hpos ?_)
  · by_cases hx1 : w S l s x
    · rw [(counted_cons p w ω l m s x).1 hx1,
        (counted_cons p w ω l m s' (φ x)).1 ((h2 x hx).1 hx1), hc x hx]
      have h3 := mul_le_mul_of_nonneg_left ((lowOf_le_iff p.ξ_pos).2 (h2 x hx).2) hω.le
      linarith
    · rw [(counted_cons p w ω l m s x).2 hx1, hc x hx]
      by_cases hx2 : w S l s' (φ x)
      · rw [(counted_cons p w ω l m s' (φ x)).1 hx2]
        have h3 := mul_pos hω (lowOf_pos p.ξ (l.power (φ x)))
        linarith
      · rw [(counted_cons p w ω l m s' (φ x)).2 hx2]
  · rw [(counted_cons p w ω l m s t).1 hw, (counted_cons p w ω l m s' (φ t)).1 hw', hc t ht]
    have h3 := mul_lt_mul_of_pos_left ((lowOf_lt_iff p.ξ_pos).2 hp) hω
    linarith

/-- the last situations of the example form a future that nothing leaves; it can be reached and
lasts.

The result is the conjunction of the four facts. -/
theorem fork_future : (∀ u v, fork.edge u → fork.Moves u v → fork.edge v) ∧ ¬ fork.edge .now ∧
    fork.Reach .now .left ∧ fork.Lasts .left :=
  ⟨fun _ _ h hm => absurd h hm.1, fork_not_edge.2, ReflTransGen.single fork_moves.2.1,
    Or.inl (Or.inl rfl)⟩

/-- the map of the example that carries every situation to `right`.

The result is that the branches after `left` and `right` run alike. -/
theorem fork_alike : Alike fork (fun _ => .right) .left where
  edge x hx := by
    have e : x = .left := by
      rcases ReflTransGen.cases_head hx with h | ⟨_, h, _⟩
      · exact h.symm
      · exact absurd (Or.inl rfl) h.1
    subst e
    exact ⟨fun _ => Or.inl rfl, fun _ => Or.inr rfl⟩
  next x hx hn := by
    have e : x = .left := by
      rcases ReflTransGen.cases_head hx with h | ⟨_, h, _⟩
      · exact h.symm
      · exact absurd (Or.inl rfl) h.1
    subst e
    exact absurd (Or.inl rfl) hn

/-- a life that starts after `now`: the power 1 at `left`, 0 elsewhere. -/
def born : Life Four := ⟨fun | .left => 1 | _ => 0, fork.edge⟩

/-- **the verdicts on newborn humans.** Compared by those who are counted before the branch, the
start of a newborn counts for every rule but the one that counts those who live now; compared by
those who are counted at the next situation, it counts for all four.

* `p`: the parameters

The result is the conjunction of the verdicts. -/
theorem newborn_verdicts (p : LongPar) :
    (AxiomNewborn p countAll ∧ AxiomNewborn p countEver ∧ AxiomNewborn p countThere ∧
      ¬ AxiomNewborn p countNow) ∧
    (AxiomNewbornNext p countAll ∧ AxiomNewbornNext p countEver ∧ AxiomNewbornNext p countThere ∧
      AxiomNewbornNext p countNow) := by
  refine ⟨⟨?_, ?_, ?_, fun H => ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact fun S F m ω l φ s u t hω hm _ _ _ ha h1 h2 ht hl hw hp => newborn_of p countAll hm.1 hω ha
      (fun q hq x hx => ⟨Iff.rfl, (h1 q hq x hx).2⟩) (fun x hx => ⟨fun _ => trivial, (h2 x hx).2⟩)
      ht hl trivial trivial hp
  · exact fun S F m ω l φ s u t hω hm _ _ _ ha h1 h2 ht hl hw hp =>
      newborn_of p countEver hm.1 hω ha
      (fun q hq x hx => ⟨Iff.rfl, (h1 q hq x hx).2⟩) (fun x hx => ⟨id, (h2 x hx).2⟩)
      ht hl ⟨t, hw⟩ ⟨t, hw⟩ hp
  · exact fun S F m ω l φ s u t hω hm _ _ _ ha h1 h2 ht hl hw hp =>
      newborn_of p countThere hm.1 hω ha
      h1 (fun x hx => ⟨(h2 x hx).1.1, (h2 x hx).2⟩) ht hl hw ((h2 t ht).1.1 hw) hp
  · have hne : ¬ countNow Four born .now .left := fork_future.2.1
    have hne' : ¬ countNow Four born .now .right := fork_future.2.1
    have h := H Four fork {(1, stay)} 1 born (fun _ => .right) .now .left .left one_pos peopled_stay
      fork_future.2.1 fork_moves.2.1 fork_moves.2.2 fork_alike
      (fun q hq x _ => by rw [Multiset.mem_singleton.1 hq]; exact ⟨Iff.rfl, rfl⟩)
      (fun x hx => by
        have e : x = .left := by
          rcases ReflTransGen.cases_head hx with h | ⟨_, h, _⟩
          · exact h.symm
          · exact absurd (Or.inl rfl) h.1
        subst e
        exact ⟨⟨fun _ => Or.inr rfl, fun _ => Or.inl rfl⟩, zero_le_one⟩)
      ReflTransGen.refl fork_future.2.2.2 (Or.inl rfl) (zero_lt_one (α := ℝ))
    rw [lowFrom, lowFrom, longLow_edge (F := fork) (u := .left) (Or.inl rfl),
      longLow_edge (F := fork) (u := .right) (Or.inr rfl), (present_stay p countNow born .now .left
        trivial).2.2 hne, (present_stay p countNow born .now .right trivial).2.2 hne'] at h
    exact lt_irrefl _ h
  · exact fun S F m ω l φ s u t hω hm _ _ _ ha h1 h2 ht hl hw hp _ =>
      newborn_of p countAll hm.1 hω ha
      (fun q hq x hx => ⟨Iff.rfl, (h1 q hq x hx).2⟩) (fun x hx => ⟨fun _ => trivial, (h2 x hx).2⟩)
      ht hl trivial trivial hp
  · exact fun S F m ω l φ s u t hω hm _ _ _ ha h1 h2 ht hl hw hp _ => newborn_of p countEver hm.1 hω
      ha (fun q hq x hx => ⟨Iff.rfl, (h1 q hq x hx).2⟩) (fun x hx => ⟨id, (h2 x hx).2⟩)
      ht hl ⟨t, hw⟩ ⟨t, hw⟩ hp
  · exact fun S F m ω l φ s u t hω hm _ _ _ ha h1 h2 ht hl hw hp _ =>
      newborn_of p countThere hm.1 hω
      ha h1 (fun x hx => ⟨(h2 x hx).1.1, (h2 x hx).2⟩) ht hl hw ((h2 t ht).1.1 hw) hp
  · exact fun S F m ω l φ s u t hω hm _ _ _ ha h1 h2 ht hl hw hp hu => newborn_of p countNow hm.1 hω
      ha (fun q hq x hx => ⟨(h1 q hq u ReflTransGen.refl).1, (h1 q hq x hx).2⟩)
      (fun x hx => ⟨fun _ => (h2 u ReflTransGen.refl).1.1 hu, (h2 x hx).2⟩)
      ht hl hu ((h2 u ReflTransGen.refl).1.1 hu) hp

/-! ### Losses of humans who are not yet born -/

/-- **a loss of power of humans who are not yet born is a loss now.**

* `p`: the parameters
* `w`: who is counted

The axiom quantifies over: the situations and the course of events; the others `m`; the number `ω`
of the humans who come later; their life `l` and their life `l'` after the loss, with the same times
of living and nowhere more power; the situation `s` of the evaluation, before their birth; and a
situation `t` that can be reached and lasts, in which they live and have strictly less. The result
is a proposition. -/
def AxiomLaterLoss : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l l' : Life S) (s t : S), 0 < ω → Peopled m → ¬ l.alive s →
    (∀ u, l'.alive u ↔ l.alive u) → (∀ u, l'.power u ≤ l.power u) → F.Reach s t → F.Lasts t →
    l.alive t → l'.power t < l.power t →
    lowAt F p w ((ω, l) ::ₘ m) s < lowAt F p w ((ω, l') ::ₘ m) s

/-- a rule that counts the later humans where they lose meets the axiom.

* `p`: the parameters
* `w`: who is counted
* `h1`: the rule reads of a life only when it is lived
* `h2`: it counts at every moment those who live there

The result is the axiom. -/
theorem laterLoss_of (p : LongPar) {w : CountRule}
    (h1 : ∀ (S : Type) (l l' : Life S) (s u : S), (∀ u, l'.alive u ↔ l.alive u) → w S l s u →
      w S l' s u)
    (h2 : ∀ (S : Type) (l : Life S) (s u : S), l.alive u → w S l s u) : AxiomLaterLoss p w :=
  fun S _ m _ l l' s t hω hm _ ha hp ht hl hw hlt => longLow_strict p ht
    (fun u _ => present_mono p w (hm.pos_cons hω l)
      (counted_swap p w hω m s u (h1 S l l' s u ha) fun _ => hp u)) hl
    (present_strict p w (hm.pos_cons hω l) (counted_swap_lt p w hω m s t (h2 S l s t hw)
      (h2 S l' s t ((ha t).2 hw)) hlt))

/-- **the verdicts on losses of humans who are not yet born**: met by every rule but the one that
counts those who live now.

* `p`: the parameters

The result is the conjunction of the four. -/
theorem laterLoss_verdicts (p : LongPar) : AxiomLaterLoss p countAll ∧
    AxiomLaterLoss p countEver ∧ AxiomLaterLoss p countThere ∧ ¬ AxiomLaterLoss p countNow := by
  refine ⟨laterLoss_of p (fun _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ => trivial,
    laterLoss_of p (fun _ _ _ _ _ ha h => h.imp fun u hu => (ha u).2 hu) fun _ _ _ u h => ⟨u, h⟩,
    laterLoss_of p (fun _ _ _ _ u ha h => (ha u).2 h) fun _ _ _ _ h => h, fun H => ?_⟩
  have h := H Four fork {(1, stay)} 1 born ⟨fun _ => 0, fork.edge⟩ .now .left one_pos peopled_stay
    fork_future.2.1 (fun _ => Iff.rfl) (fun u => by cases u <;> simp [born]) fork_future.2.2.1
    fork_future.2.2.2 (Or.inl rfl) (zero_lt_one (α := ℝ))
  refine absurd h (le_of_eq ?_).not_gt
  refine longLow_congr p _ fun u _ => ?_
  rw [(present_stay p countNow born .now u trivial).2.2 fork_future.2.1,
    (present_stay p countNow ⟨fun _ => 0, fork.edge⟩ .now u trivial).2.2 fork_future.2.1]

/-! ### Trades with those who come later -/

open Classical in
/-- **one value after a certain moment and another before.**

* `u`: a situation
* `S`: the situations (implicit)
* `D`: the situations after that moment
* `a`: the value there
* `b`: the value elsewhere

The result is a function of the situation. -/
noncomputable def twoPart (D : S → Prop) (a b : S → ℝ) (u : S) : ℝ := if D u then a u else b u

/-- the value after the moment and the one before.

* `S`: the situations (implicit)
* `D`: the situations after that moment
* `a`, `b`: the values there and elsewhere
* `u`: the situation

The result is the pair of equations. -/
theorem twoPart_eq (D : S → Prop) (a b : S → ℝ) (u : S) :
    (D u → twoPart D a b u = a u) ∧ (¬ D u → twoPart D a b u = b u) := by
  classical
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

/-- **the two players after a trade.** The first lives always and has a gain before the moment `D`;
the second lives after that moment only. Where `own` holds, the first pays with its own later power;
otherwise the second pays.

* `S`: the situations (implicit)
* `ω`: the number of humans of each of the two
* `D`: the situations after the moment
* `gain`: the power of the first before the moment
* `rest`: the entry for the second before it is born
* `hi`, `lo`: later power without the loss and with it
* `m`: the others

The results are the two populations: first the trade against the own future, then the one against
those who come later. -/
noncomputable def trades (ω : ℝ) (D : S → Prop) (gain rest hi lo : S → ℝ)
    (m : Population (Life S)) : Population (Life S) × Population (Life S) :=
  ((ω, ⟨twoPart D lo gain, fun _ => True⟩) ::ₘ (ω, ⟨twoPart D hi rest, D⟩) ::ₘ m,
    (ω, ⟨twoPart D hi gain, fun _ => True⟩) ::ₘ (ω, ⟨twoPart D lo rest, D⟩) ::ₘ m)

/-- **a trade that takes the later power of humans who are not yet born is no better than the same
trade against the own future** of equally many traders.

* `p`: the parameters
* `w`: who is counted

The axiom quantifies over: the situations and the course of events; the others `m`; the number `ω`
of the traders, and of those who come later; the situations `D` after the birth, which nothing
leaves; the powers `gain`, `rest`, `hi` and `lo` of `trades`, with `lo` at most `hi`; and the
situation `s` of the evaluation, before the birth. The result is a proposition. -/
def AxiomTradeLater : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (D : S → Prop) (gain rest hi lo : S → ℝ) (s : S), 0 < ω → Peopled m →
    (∀ u v, D u → F.Moves u v → D v) → ¬ D s → (∀ u, lo u ≤ hi u) →
    lowAt F p w (trades ω D gain rest hi lo m).1 s ≤ lowAt F p w (trades ω D gain rest hi lo m).2 s

/-- **both trades have the same value** for a rule that counts after the moment `D` both players or
neither, and before it treats the two trades alike.

* `S`: the situations (implicit)
* `F`: the course of events
* `p`: the parameters
* `w`: who is counted
* `ω`: the number of humans of each of the two
* `D`: the situations after the moment
* `gain`, `rest`, `hi`, `lo`: the powers of `trades`
* `m`: the others
* `s`: the situation of the evaluation
* `h1`: both players count at every moment after `D`
* `h2`: whether a player counts does not depend on its powers

The result is the equation. -/
theorem trades_eq (F : Flow S) (p : LongPar) (w : CountRule) (ω : ℝ) (D : S → Prop)
    (gain rest hi lo : S → ℝ) (m : Population (Life S)) (s : S)
    (h1 : ∀ (l : Life S) (u : S), D u → l.alive u → w S l s u)
    (h2 : ∀ (l l' : Life S) (u : S), l.alive = l'.alive → (w S l s u ↔ w S l' s u)) :
    lowAt F p w (trades ω D gain rest hi lo m).1 s
      = lowAt F p w (trades ω D gain rest hi lo m).2 s := by
  refine longLow_congr p s fun u _ => congrArg (· ^ (p.η / p.ξ)) ?_
  have hs : ∀ (l : Life S) (m : Population (Life S)), counted p w ((ω, l) ::ₘ m) s u
      = (counted p w {(ω, l)} s u) + counted p w m s u := fun l m => by
    rw [counted, Multiset.map_cons, Multiset.sum_cons, counted, Multiset.map_singleton,
      Multiset.sum_singleton]
    rfl
  have h0 : ∀ (l l' : Life S), l.alive = l'.alive → l.power u = l'.power u →
      counted p w {(ω, l)} s u = counted p w {(ω, l')} s u := fun l l' ha hp => by
    by_cases h : w S l s u
    · simp only [counted, Multiset.map_singleton, Multiset.sum_singleton]
      rw [ite_eq_left h, ite_eq_left ((h2 l l' u ha).1 h), hp]
    · simp only [counted, Multiset.map_singleton, Multiset.sum_singleton]
      rw [ite_eq_right h, ite_eq_right fun h' => h ((h2 l l' u ha).2 h')]
  simp only [trades]
  rw [hs, hs, hs _ ((ω, _) ::ₘ m), hs _ m]
  by_cases hD : D u
  · have h3 : ∀ (l l' : Life S), l.alive u → l'.alive u → l.power u = l'.power u →
        counted p w {(ω, l)} s u = counted p w {(ω, l')} s u := fun l l' ha ha' hp => by
      simp only [counted, Multiset.map_singleton, Multiset.sum_singleton]
      rw [ite_eq_left (h1 l u hD ha), ite_eq_left (h1 l' u hD ha'), hp]
    rw [h3 ⟨twoPart D lo gain, fun _ => True⟩ ⟨twoPart D lo rest, D⟩ trivial hD
        (((twoPart_eq D lo gain u).1 hD).trans ((twoPart_eq D lo rest u).1 hD).symm),
      h3 ⟨twoPart D hi rest, D⟩ ⟨twoPart D hi gain, fun _ => True⟩ hD trivial
        (((twoPart_eq D hi rest u).1 hD).trans ((twoPart_eq D hi gain u).1 hD).symm)]
    ring
  · rw [h0 ⟨twoPart D lo gain, fun _ => True⟩ ⟨twoPart D hi gain, fun _ => True⟩ rfl
        (((twoPart_eq D lo gain u).2 hD).trans ((twoPart_eq D hi gain u).2 hD).symm),
      h0 ⟨twoPart D hi rest, D⟩ ⟨twoPart D lo rest, D⟩ rfl
        (((twoPart_eq D hi rest u).2 hD).trans ((twoPart_eq D lo rest u).2 hD).symm)]

/-- **the verdicts on trades with those who come later**: met, with equality, by every rule but the
one that counts those who live now; for that one the loss of those who come later is free.

* `p`: the parameters

The result is the conjunction of the four. -/
theorem tradeLater_verdicts (p : LongPar) : AxiomTradeLater p countAll ∧
    AxiomTradeLater p countEver ∧ AxiomTradeLater p countThere ∧ ¬ AxiomTradeLater p countNow := by
  refine ⟨fun S F m ω D gain rest hi lo s _ _ _ _ _ => (trades_eq F p _ ω D gain rest hi lo m s
      (fun _ _ _ _ => trivial) fun _ _ _ _ => Iff.rfl).le,
    fun S F m ω D gain rest hi lo s _ _ _ _ _ => (trades_eq F p _ ω D gain rest hi lo m s
      (fun _ u _ h => ⟨u, h⟩) fun l l' _ e => by simp only [countEver, e]).le,
    fun S F m ω D gain rest hi lo s _ _ _ _ _ => (trades_eq F p _ ω D gain rest hi lo m s
      (fun _ _ _ h => h) fun l l' _ e => by simp only [countThere, e]).le, fun H => ?_⟩
  have h := H Four fork {(1, stay)} 1 fork.edge (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    .now one_pos peopled_stay fork_future.1 fork_future.2.1 fun _ => zero_le_one
  refine absurd h (not_le.2 ?_)
  have hn : ∀ (l : Life Four), l.alive = fork.edge → ∀ u, ¬ countNow Four l .now u :=
    fun l e u h => fork_future.2.1 (e ▸ h)
  have hd : ∀ (l l' : Life Four), l'.alive = fork.edge → ∀ u,
      counted p countNow ((1, l) ::ₘ (1, l') ::ₘ {(1, stay)}) .now u
        = counted p countNow ((1, l) ::ₘ {(1, stay)}) .now u := fun l l' e u => by
    have h2 := (counted_cons p countNow 1 l' {(1, stay)} .now u).2 (hn l' e u)
    by_cases hl : countNow Four l .now u
    · rw [(counted_cons p countNow 1 l _ .now u).1 hl,
        (counted_cons p countNow 1 l _ .now u).1 hl, h2]
    · rw [(counted_cons p countNow 1 l _ .now u).2 hl,
        (counted_cons p countNow 1 l _ .now u).2 hl, h2]
  have hpos := fun l => peopled_stay.pos_cons (one_pos (α := ℝ)) l
  have hle : ∀ u, twoPart fork.edge (fun _ => (0 : ℝ)) (fun _ => 0) u
      ≤ twoPart fork.edge (fun _ => 1) (fun _ => 0) u := fun u => by
    by_cases hu : fork.edge u
    · rw [(twoPart_eq _ _ _ u).1 hu, (twoPart_eq _ _ _ u).1 hu]; exact zero_le_one
    · rw [(twoPart_eq _ _ _ u).2 hu, (twoPart_eq _ _ _ u).2 hu]
  have hmain : lowAt fork p countNow
      ((1, ⟨twoPart fork.edge (fun _ => 1) (fun _ => 0), fun _ => True⟩)
      ::ₘ {(1, stay)}) .now < lowAt fork p countNow
        ((1, ⟨twoPart fork.edge (fun _ => 0) (fun _ => 0), fun _ => True⟩) ::ₘ {(1, stay)}) .now :=
    longLow_strict p fork_future.2.2.1 (fun u _ => present_mono p _ (hpos _)
      (counted_swap p countNow one_pos _ _ u (fun _ => trivial) fun _ => hle u))
      fork_future.2.2.2 (present_strict p _ (hpos _)
        (counted_swap_lt p countNow one_pos _ _ _ trivial
        trivial (by
          have hl : fork.edge .left := Or.inl rfl
          show twoPart fork.edge (fun _ => (0 : ℝ)) (fun _ => 0) .left
            < twoPart fork.edge (fun _ => 1) (fun _ => 0) .left
          rw [(twoPart_eq fork.edge (fun _ => (0 : ℝ)) (fun _ => 0) _).1 hl,
            (twoPart_eq fork.edge (fun _ => (1 : ℝ)) (fun _ => 0) _).1 hl]
          exact zero_lt_one)))
  have e1 : ∀ (l l' : Life Four), l'.alive = fork.edge →
      lowAt fork p countNow ((1, l) ::ₘ (1, l') ::ₘ {(1, stay)}) .now
        = lowAt fork p countNow ((1, l) ::ₘ {(1, stay)}) .now := fun l l' e =>
    longLow_congr p _ fun u _ => congrArg (· ^ (p.η / p.ξ)) (hd l l' e u)
  simp only [trades]
  rw [e1 _ _ rfl, e1 _ _ rfl]
  exact hmain

/-- **no trade is strictly worse for being against those who come later**: the three rules that meet
`AxiomTradeLater` give both trades the same value.

* `S`: the situations (implicit)
* `F`: the course of events
* `p`: the parameters
* `ω`: the number of humans of each of the two
* `D`: the situations after the birth
* `gain`, `rest`, `hi`, `lo`: the powers of `trades`
* `m`: the others
* `s`: the situation of the evaluation

The result is the conjunction of the three equations. -/
theorem tradeLater_equal (F : Flow S) (p : LongPar) (ω : ℝ) (D : S → Prop)
    (gain rest hi lo : S → ℝ) (m : Population (Life S)) (s : S) :
    lowAt F p countAll (trades ω D gain rest hi lo m).1 s
        = lowAt F p countAll (trades ω D gain rest hi lo m).2 s ∧
      lowAt F p countEver (trades ω D gain rest hi lo m).1 s
        = lowAt F p countEver (trades ω D gain rest hi lo m).2 s ∧
      lowAt F p countThere (trades ω D gain rest hi lo m).1 s
        = lowAt F p countThere (trades ω D gain rest hi lo m).2 s :=
  ⟨trades_eq F p _ ω D gain rest hi lo m s (fun _ _ _ _ => trivial) fun _ _ _ _ => Iff.rfl,
    trades_eq F p _ ω D gain rest hi lo m s (fun _ u _ h => ⟨u, h⟩)
      fun l l' _ e => by simp only [countEver, e],
    trades_eq F p _ ω D gain rest hi lo m s (fun _ _ _ h => h)
      fun l l' _ e => by simp only [countThere, e]⟩

/-! ### One level for births and deaths -/

/-- **births and deaths have one level** `c`, the power of the unborn and of the dead: a birth into
the power `x`, compared with never being born, changes nothing exactly if `x = c`; and a death,
compared with living on with the power `x`, changes nothing exactly if `x = c`.

* `c`: the level
* `p`: the parameters
* `w`: who is counted

The axiom quantifies over: the situations and the course of events; the others `m`; the number `ω`
of the humans who are born or die; the situations `D` after that moment, which nothing leaves; the
power `y` before the death; the power `x`; the situation `s` of the evaluation, before the moment;
and a situation `t` after it that can be reached and lasts. The result is a proposition. -/
def AxiomOneLevel (c : ℝ) : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (D : S → Prop) (y : S → ℝ) (x : ℝ) (s t : S), 0 < ω →
    Peopled m → (∀ u v, D u → F.Moves u v → D v) → ¬ D s → F.Reach s t → F.Lasts t → D t →
    (lowAt F p w ((ω, ⟨twoPart D (fun _ => x) (fun _ => c), D⟩) ::ₘ m) s
        = lowAt F p w ((ω, ⟨fun _ => c, fun _ => False⟩) ::ₘ m) s ↔ x = c) ∧
      (lowAt F p w ((ω, ⟨twoPart D (fun _ => c) y, fun u => ¬ D u⟩) ::ₘ m) s
        = lowAt F p w ((ω, ⟨twoPart D (fun _ => x) y, fun _ => True⟩) ::ₘ m) s ↔ x = c)

/-- for the rule that counts everybody always, two lives that differ only in a constant power after
a moment have the same value exactly if the constants are equal.

* `S`: the situations (implicit)
* `hm`, `hω`, `ht`, `hl`: `Births.Peopled m`; `0 < ω`; `F.Reach s t`; `F.Lasts t`
* `hD`: `D t`
* `F`: the course of events
* `p`: the parameters
* `m`: the others, with `hm`: somebody lives in every situation, and numbers are positive
* `ω`: the number of humans, with `hω`: positive
* `D`: the situations after the moment
* `y`: the power elsewhere
* `a`, `b`: the two constants
* `A`, `B`: where the two lives are lived
* `s`, `t`: the evaluation and a situation in `D`, with `ht`, `hl`, `hD`: it can be reached, lasts
  and lies in `D`

The result is the equivalence. -/
theorem countAll_later_iff (p : LongPar) {m : Population (Life S)} (hm : Peopled m) {ω : ℝ}
    (hω : 0 < ω) (D : S → Prop) (y : S → ℝ) (a b : ℝ) (A B : S → Prop) {s t : S}
    (ht : F.Reach s t) (hl : F.Lasts t) (hD : D t) :
    lowAt F p countAll ((ω, ⟨twoPart D (fun _ => a) y, A⟩) ::ₘ m) s
      = lowAt F p countAll ((ω, ⟨twoPart D (fun _ => b) y, B⟩) ::ₘ m) s ↔ a = b := by
  have hlt : ∀ (a b : ℝ) (A B : S → Prop), a < b →
      lowAt F p countAll ((ω, ⟨twoPart D (fun _ => b) y, B⟩) ::ₘ m) s
        < lowAt F p countAll ((ω, ⟨twoPart D (fun _ => a) y, A⟩) ::ₘ m) s := fun a b A B hab => by
    refine longLow_strict p ht (fun u _ => present_mono p _ (hm.pos_cons hω _)
      (counted_swap p countAll
      hω m s u (fun _ => trivial) fun _ => ?_)) hl (present_strict p _ (hm.pos_cons hω _)
        (counted_swap_lt p countAll hω m s t trivial trivial ?_))
    · show twoPart D (fun _ => a) y u ≤ twoPart D (fun _ => b) y u
      by_cases hu : D u
      · rw [(twoPart_eq _ _ _ u).1 hu, (twoPart_eq _ _ _ u).1 hu]; exact hab.le
      · rw [(twoPart_eq _ _ _ u).2 hu, (twoPart_eq _ _ _ u).2 hu]
    · show twoPart D (fun _ => a) y t < twoPart D (fun _ => b) y t
      rw [(twoPart_eq _ _ _ t).1 hD, (twoPart_eq _ _ _ t).1 hD]; exact hab
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd h (hlt a b A B hab).ne'
    · exact hab
    · exact absurd h (hlt b a B A hab).ne
  · subst h
    exact lowAt_replace F p countAll ω m s rfl fun _ => Iff.rfl

/-- **the verdicts on one level for births and deaths**: met, at every level, by the rule that
counts everybody always, with the unborn and the dead at this level. The rule that counts those who
live now finds births neutral at every power; for the two others the birth of humans with the power
of the unborn adds a term, so no level is neutral.

* `p`: the parameters
* `c`: the level

The result is the conjunction of the four. -/
theorem oneLevel_verdicts (p : LongPar) (c : ℝ) : AxiomOneLevel c p countAll ∧
    ¬ AxiomOneLevel c p countEver ∧ ¬ AxiomOneLevel c p countThere ∧
    ¬ AxiomOneLevel c p countNow := by
  have hbirth : ∀ w : CountRule, (∀ u, ¬ w Four ⟨fun _ => c, fun _ => False⟩ .now u) →
      w Four ⟨twoPart fork.edge (fun _ => c) (fun _ => c), fork.edge⟩ .now .left →
      ¬ AxiomOneLevel c p w := fun w h0 h1 H => by
    have h := (H Four fork {(1, stay)} 1 fork.edge (fun _ => 0) c .now .left one_pos peopled_stay
      fork_future.1 fork_future.2.1 fork_future.2.2.1 fork_future.2.2.2 (Or.inl rfl)).1.2 rfl
    refine absurd h (ne_of_gt ?_)
    refine longLow_strict p fork_future.2.2.1 (fun u _ => present_mono p w (peopled_stay.pos_cons
      one_pos _) (counted_swap p w one_pos _ _ u (fun h => absurd h (h0 u))
        fun h => absurd h (h0 u)))
      fork_future.2.2.2 (present_strict p w (peopled_stay.pos_cons one_pos _) ?_)
    rw [(counted_cons p w 1 _ _ _ _).2 (h0 _), (counted_cons p w 1 _ _ _ _).1 h1]
    have h3 := mul_pos (one_pos (α := ℝ))
      (lowOf_pos p.ξ (twoPart fork.edge (fun _ => c) (fun _ => c) .left))
    linarith
  refine ⟨fun S F m ω D y x s t hω hm _ _ ht hl hD => ⟨?_, ?_⟩,
    hbirth countEver (fun _ h => h.elim fun _ h => h) ⟨.left, Or.inl rfl⟩,
    hbirth countThere (fun _ h => h) (Or.inl rfl), fun H => ?_⟩
  · have e : (fun _ : S => c) = twoPart D (fun _ => c) (fun _ => c) := by
      funext u
      by_cases hu : D u
      · exact ((twoPart_eq D (fun _ => c) (fun _ => c) u).1 hu).symm
      · exact ((twoPart_eq D (fun _ => c) (fun _ => c) u).2 hu).symm
    have h := countAll_later_iff (F := F) p hm hω D (fun _ => c) x c D (fun _ => False) ht hl hD
    rw [← e] at h
    exact h
  · rw [countAll_later_iff p hm hω D y c x _ _ ht hl hD, eq_comm]
  · have h := (H Four fork {(1, stay)} 1 fork.edge (fun _ => 0) (c + 1) .now .left one_pos
      peopled_stay fork_future.1 fork_future.2.1 fork_future.2.2.1 fork_future.2.2.2
      (Or.inl rfl)).1.1 (longLow_congr p _ fun u _ => congrArg (· ^ (p.η / p.ξ)) (by
        rw [(counted_cons p countNow 1 ⟨twoPart fork.edge (fun _ => c + 1) (fun _ => c), fork.edge⟩
            _ .now u).2 fork_future.2.1,
          (counted_cons p countNow 1 ⟨fun _ => c, fun _ => False⟩ _ .now u).2 id]))
    linarith

open Classical in
/-- **the sum with one level for births and deaths**: if all who are not alive have the power `c`,
the rule that counts everybody always adds up `ω_h (2^(−ξ I_h) − 2^(−ξ c))` over those who live, and
a constant that depends on the numbers of humans only.

* `S`: the situations (implicit)
* `h`: `∀ q ∈ m, ∀ (u : S), ¬q.2.alive u → q.2.power u = c`
* `p`: the parameters
* `c`: the level
* `m`: the population, with `h`: whoever is not alive has the power `c`
* `s`, `u`: the moment of the evaluation and the one that is added up

The result is the equation. -/
theorem counted_level (p : LongPar) (c : ℝ) {m : Population (Life S)}
    (h : ∀ q ∈ m, ∀ u, ¬ q.2.alive u → q.2.power u = c) (s u : S) :
    counted p countAll m s u =
      (m.map fun q => if q.2.alive u then q.1 * (lowOf p.ξ (q.2.power u) - lowOf p.ξ c)
        else 0).sum + (m.map Prod.fst).sum * lowOf p.ξ c := by
  induction m using Multiset.induction_on with
  | empty => simp [counted]
  | cons q m ih =>
    obtain ⟨hq, hm⟩ := Multiset.forall_mem_cons.1 h
    rw [(counted_cons p countAll q.1 q.2 m s u).1 trivial, ih hm, Multiset.map_cons,
      Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    by_cases ha : q.2.alive u
    · rw [ite_eq_left ha]; ring
    · rw [ite_eq_right ha, hq u ha]; ring

end Births

end SafeAgents
