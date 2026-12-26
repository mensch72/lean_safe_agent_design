import Trial.Power.BirthsNumbersLists
import Trial.Power.BirthsWhole
import Trial.Power.BirthsAnyKinds

/-!
# Births and deaths over time, whatever one does at one moment

`Trial/Power/BirthsSeenLists.lean` shows for the sum over humans that each two of three demands on
births and deaths over time leave exactly one rule on who is counted, and that all three contradict
each other. Here nothing is said on how the powers of a group are put together at one moment. It may
be the sum, a mean per human, a sum divided by any function of the number of humans, or something
that has nothing to do with sums. The only assumption is that **a common gain counts in full**
(`CommonGain`): if the power of everybody rises by `c`, so does the power of the group.

As there, a metric sees of each human whether it lives **now**, where long-term power is evaluated,
and whether it lives **there**, where the powers are put together. The three demands:

* *absent* (`AxiomSeenAbsent`): who lives in no situation from now on changes nothing;
* *death* (`AxiomSeenDeathSame`): an earlier death changes nothing before it;
* *own values* (`AxiomSeenOwn`): the metric's own values in the next situations suffice.

**Each demand over time is an identity at one moment**, for every metric: `absent_moment`,
`death_moment` and, if a common gain counts in full, `own_moment`. So (`any_all_iff`,
`any_there_iff`, `any_now_iff`, `any_not_three`):

| Demands | leave exactly |
|---|---|
| death, own values | the metric of one moment, applied to **everybody** |
| absent, own values | the metric of one moment, applied to **who lives there** |
| absent, death | the metric of one moment, applied to **who lives now** |
| all three | nothing |

Here the *metric of one moment* (`atOnce`) is the one for groups whose members all live in both
situations. So two questions are independent of each other: *who is counted*, which the demands over
time answer, and *how the powers of those who are counted are put together*, which axioms on groups
answer. With the axioms of `Trial/Power/BirthsNumbers.lean` one gets the sum over those who are
counted, divided by a function of **their** number (`counted_divided_iff`), and with "a group of
equals has their power" the mean over them (`counted_mean_iff`, `mean_over_time`).

**What is assumed.** Somebody lives in every situation, and no power is negative, as in
`BirthsSeen.lean`. The proofs of the direction from the demands to the rules use one course of
events with a single step (`nowLeft`), and one in which nothing happens. Metrics that look at whole
lives are the topic of `Trial/Power/BirthsAnyWhole.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

/-! ### Who counts -/

/-- everybody counts. -/
def everybody : SeenKind → Bool := fun _ => true

/-- who lives there counts. -/
def livesThere : SeenKind → Bool := fun k => k.2

/-- who lives now counts. -/
def livesNow : SeenKind → Bool := fun k => k.1

variable {Φ : SeenPower}

/-! ### The example -/

/-- **One step**, from `now` to `left`; `before` and `right` stand apart. -/
noncomputable def nowLeft : Flow Four := oneStep (a := Four.now) (b := Four.left) nofun

/-- a life of the example: it is also lived in the two situations that stand apart.

* `a`, `b`: whether it is lived at `now`, and at `left`
* `y`, `x`: the power at `now`, and elsewhere

The result is a life. -/
def placed (a b : Bool) (y x : ℝ) : Life Four :=
  ⟨fun | .now => y | _ => x, fun | .now => a = true | .left => b = true | _ => True⟩

/-- the powers of such a life are not negative if the two numbers are not.

* `a`, `b`, `y`, `x`: as in `placed`
* `hy`, `hx`: the two powers are not negative
* `u`: the place

The result is the inequality for every situation. -/
theorem placed_nonneg (a b : Bool) {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) :
    ∀ u, 0 ≤ (placed a b y x).power u := fun u => by
  cases u with
  | now => exact hy
  | before => exact hx
  | left => exact hx
  | right => exact hx

/-- **A population for a given group**: seen from `now`, the group at `left` is the given one, and
at `now` everybody has the same power.

* `y`: the power at `now`
* `g`: the group

The result is a population of lives. -/
def popOf (y : ℝ) (g : Multiset (SeenKind × ℝ × ℝ)) : Population (Life Four) :=
  g.map fun q => (q.2.1, placed q.1.1 q.1.2 y q.2.2)

/-- what a metric sees at `now` of the population for a group.

* `y`: the power at `now`
* `g`: the group

The result is a group whose members live now and there, or at neither moment. -/
def nowOf (y : ℝ) (g : Multiset (SeenKind × ℝ × ℝ)) : Multiset (SeenKind × ℝ × ℝ) :=
  g.map fun q => ((q.1.1, q.1.1), q.2.1, y)

/-- a group, as it is seen by an evaluation where the powers are put together.

* `g`: the group

The result is a group whose members live now and there, or at neither moment. -/
def ownOf (g : Multiset (SeenKind × ℝ × ℝ)) : Multiset (SeenKind × ℝ × ℝ) :=
  g.map fun q => ((q.1.2, q.1.2), q.2)

/-- what is seen of the population for a group.

* `y`, `g`: the power at `now`, and the group

The result is the group itself at `left` as seen from `now`, and the two groups above as seen where
they are. -/
theorem seenGroup_popOf (y : ℝ) (g : Multiset (SeenKind × ℝ × ℝ)) :
    seenGroup (popOf y g) .now .left = g ∧ seenGroup (popOf y g) .now .now = nowOf y g ∧
      seenGroup (popOf y g) .left .left = ownOf g := by
  refine ⟨?_, ?_, ?_⟩
  · rw [seenGroup, popOf, Multiset.map_map]
    refine (Multiset.map_congr rfl fun q _ => ?_).trans (Multiset.map_id g)
    exact Prod.ext (seen_eq (l := placed q.1.1 q.1.2 y q.2.2) (s := .now) (u := .left) Iff.rfl
      Iff.rfl) rfl
  · rw [seenGroup, popOf, Multiset.map_map, nowOf]
    refine Multiset.map_congr rfl fun q _ => ?_
    exact Prod.ext (seen_eq (l := placed q.1.1 q.1.2 y q.2.2) (s := .now) (u := .now) Iff.rfl
      Iff.rfl) rfl
  · rw [seenGroup, popOf, Multiset.map_map, ownOf]
    refine Multiset.map_congr rfl fun q _ => ?_
    exact Prod.ext (seen_eq (l := placed q.1.1 q.1.2 y q.2.2) (s := .left) (u := .left) Iff.rfl
      Iff.rfl) rfl

/-- the population for a group is one for the axioms.

* `y`, `hy`: the power at `now`, which is not negative (`y` implicit)
* `g`, `hg`: a group in which somebody lives now and there (`g` implicit)

The result is the condition of the axioms over time. -/
theorem populated_popOf {y : ℝ} (hy : 0 ≤ y) {g : Multiset (SeenKind × ℝ × ℝ)}
    (hg : IsKindGroup (true, true) g) : Populated (popOf y g) := by
  obtain ⟨r, hr, hk⟩ := hg.some
  refine ⟨⟨fun q hq => ?_, _, Multiset.mem_map_of_mem _ hr, fun u => ?_⟩, fun q hq u => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hq
    exact hg.pos s hs
  · show (placed r.1.1 r.1.2 y r.2.2).alive u
    rw [hk]
    cases u with
    | now => rfl
    | left => rfl
    | before => trivial
    | right => trivial
  · obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hq
    exact placed_nonneg _ _ hy (hg.nonneg s hs) u

/-- the value where nothing happens.

* `Φ`: the power of a group (implicit)
* `p`, `m`, `s`: the parameters, the population and the situation

The result is the present powerlessness, with the unit. -/
theorem seenAt_stays (p : LongPar) (m : Population (Life Four)) (s : Four) :
    seenAt stays p Φ m s = p.κ * lowOf p.η (Φ (seenGroup m s s)) :=
  longLow_edge (F := stays) trivial

/-- **The value at `now` tells the power at `left`**, if the powers at `now` agree.

* `Φ`: the power of a group (implicit)
* `p`: the parameters (implicit)
* `m`, `m'`: two populations (implicit)
* `h0`: they have the same power at `now`
* `h1`: they have the same long-term powerlessness at `now`

The result is that they have the same power at `left`, as seen from `now`. -/
theorem left_of_value {p : LongPar} {m m' : Population (Life Four)}
    (h0 : Φ (seenGroup m .now .now) = Φ (seenGroup m' .now .now))
    (h1 : seenAt nowLeft p Φ m .now = seenAt nowLeft p Φ m' .now) :
    Φ (seenGroup m .now .left) = Φ (seenGroup m' .now .left) := by
  have hv := fun m : Population (Life Four) => oneStep_value (a := Four.now) (b := Four.left) nofun
    p fun x => lowOf p.η (Φ (seenGroup m .now x))
  have e := (hv m).symm.trans (h1.trans (hv m'))
  rw [h0, add_right_inj] at e
  exact lowOf_inj p.η_pos.ne' (mul_left_cancel₀ (step_pos p).2.ne' e)

/-! ### Each demand over time is an identity at one moment -/

/-- **Absent**: who lives in no situation from now on changes nothing, exactly if a player who lives
neither now nor there changes the power of no group. No assumption is made on the metric.

* `p`: the parameters over time
* `Φ`: the power of a group

The result is the equivalence. -/
theorem absent_moment (p : LongPar) (Φ : SeenPower) :
    AxiomSeenAbsent p Φ ↔ CountsNot (true, true) Φ (false, false) := by
  constructor
  · intro hA ω x g hω hx hg
    have hm := populated_popOf (y := 0) le_rfl hg
    have hc : popOf 0 (((false, false), ω, x) ::ₘ g) =
        (ω, placed false false 0 x) ::ₘ popOf 0 g := Multiset.map_cons _ _ _
    have h0 := hA Four stays _ ω (placed false false 0 x) .now hω hm
      (placed_nonneg _ _ le_rfl hx) fun u hu => by rw [stays_reach hu]; exact Bool.false_ne_true
    have h1 := hA Four nowLeft _ ω (placed false false 0 x) .now hω hm
      (placed_nonneg _ _ le_rfl hx) fun u hu => by
        rcases oneStep_reach _ hu with rfl | rfl <;> exact Bool.false_ne_true
    rw [← hc] at h0 h1
    rw [seenAt_stays, seenAt_stays] at h0
    have e := left_of_value (lowOf_inj p.η_pos.ne' (mul_left_cancel₀ p.κ_pos.ne' h0)) h1
    rwa [(seenGroup_popOf _ _).1, (seenGroup_popOf _ _).1] at e
  · intro h S F m ω l s hω hm hl hd
    refine longLow_congr p s fun u hu => congrArg (lowOf p.η) ?_
    rw [seenGroup, Multiset.map_cons, seen_eq (iff_of_false (hd s .refl) Bool.false_ne_true)
      (iff_of_false (hd u hu) Bool.false_ne_true)]
    exact h ω (l.power u) _ hω (hl u) (hm.group s u)

/-- **Death**: an earlier death changes nothing before it, exactly if no group sees a difference
between a player who lives there and one who does not. No assumption is made on the metric.

* `p`: the parameters over time
* `Φ`: the power of a group

The result is the equivalence. -/
theorem death_moment (p : LongPar) (Φ : SeenPower) :
    AxiomSeenDeathSame p Φ ↔ ∀ a, SameKind (true, true) Φ (a, false) (a, true) := by
  constructor
  · intro hA a ω x g hω hx hg
    have hm := populated_popOf (y := 0) le_rfl hg
    have hc : ∀ b : Bool, popOf 0 (((a, b), ω, x) ::ₘ g) = (ω, placed a b 0 x) ::ₘ popOf 0 g :=
      fun b => Multiset.map_cons _ _ _
    have hs : Shorter nowLeft (placed a true 0 x) (placed a false 0 x) (fun u => u = .left) .now :=
      { closed := fun u v hu hv => by
          rw [((oneStep_moves _).1 hv).2]
        lived := ⟨.before, trivial, nofun⟩
        power := rfl
        alive := fun u => by
          cases u with
          | now => exact ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩
          | left => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd rfl h.2⟩
          | before => exact ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩
          | right => exact ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩
        before := nofun }
    have h1 := hA Four nowLeft _ ω _ _ _ .now hω hm (placed_nonneg _ _ le_rfl hx) hs
    rw [← hc, ← hc] at h1
    have e := left_of_value (by
      rw [(seenGroup_popOf _ _).2.1, (seenGroup_popOf _ _).2.1, nowOf, nowOf, Multiset.map_cons,
        Multiset.map_cons]) h1
    rwa [(seenGroup_popOf _ _).1, (seenGroup_popOf _ _).1] at e
  · intro h S F m ω l l' D s hω hm hl hs
    refine longLow_congr p s fun u _ => congrArg (lowOf p.η) ?_
    rw [seenGroup, seenGroup, Multiset.map_cons, Multiset.map_cons, hs.power]
    rcases hs.kinds u with e | ⟨a, -, e1, e2⟩
    · rw [e]
    · rw [e1, e2]
      exact h a ω (l.power u) _ hω (hl u) (hm.group s u)

/-- a common gain in a group as it is seen where the powers are put together.

* `t`, `g`: the gain and the group

The result is that the order of the two steps does not matter. -/
theorem raiseAll_ownOf (t : ℝ) (g : Multiset (SeenKind × ℝ × ℝ)) :
    raiseAll t (ownOf g) = ownOf (raiseAll t g) := by
  rw [raiseAll, ownOf, ownOf, raiseAll, Multiset.map_map, Multiset.map_map]
  rfl

/-- one human who always lives, with the power 0, as a group: the measure in the next proof. -/
def oneHuman : Multiset (SeenKind × ℝ × ℝ) := {((true, true), 1, 0)}

/-- this is a group, and it looks the same from everywhere, also after a gain.

* `t`: the gain

The result is the conjunction of the two facts. -/
theorem oneHuman_spec (t : ℝ) :
    IsKindGroup (true, true) oneHuman ∧ ownOf (raiseAll t oneHuman) = raiseAll t oneHuman := by
  refine ⟨⟨⟨_, Multiset.mem_singleton_self _, rfl⟩,
    fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact one_pos,
    fun q hq => by rw [Multiset.mem_singleton.1 hq]⟩, ?_⟩
  rw [oneHuman, raiseAll, ownOf, Multiset.map_singleton, Multiset.map_singleton]

/-- for two groups, their powers at `now` can be chosen such that the present powers agree.

* `Φ`, `hG`: the power of a group, in which a common gain counts in full (`Φ` implicit)
* `g`, `g'`, `hg`, `hg'`: the groups (`g`, `g'` implicit)

The result is that there are two such powers, none negative. -/
theorem exists_now (hG : CommonGain (true, true) Φ) {g g' : Multiset (SeenKind × ℝ × ℝ)}
    (hg : IsKindGroup (true, true) g) (hg' : IsKindGroup (true, true) g') :
    ∃ y y' : ℝ, 0 ≤ y ∧ 0 ≤ y' ∧ Φ (nowOf y g) = Φ (nowOf y' g') := by
  have hnow : ∀ (y : ℝ) (g : Multiset (SeenKind × ℝ × ℝ)), nowOf y g = raiseAll y (nowOf 0 g) :=
    fun y g => by
      rw [nowOf, nowOf, raiseAll, Multiset.map_map]
      refine Multiset.map_congr rfl fun q _ => ?_
      rw [Function.comp_apply, zero_add]
  have hn0 : ∀ {g : Multiset (SeenKind × ℝ × ℝ)}, IsKindGroup (true, true) g →
      IsKindGroup (true, true) (nowOf 0 g) := fun {g} hg => by
    obtain ⟨q, hq, hk⟩ := hg.some
    refine ⟨⟨_, Multiset.mem_map_of_mem _ hq, by rw [hk]⟩, fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hs
      exact hg.pos q hq
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hs
      exact le_rfl
  obtain ⟨y, y', hy, hy', e⟩ := exists_gains (Φ (nowOf 0 g)) (Φ (nowOf 0 g'))
  exact ⟨y, y', hy, hy', by rw [hnow y, hnow y', hG y _ hy (hn0 hg), hG y' _ hy' (hn0 hg'), e]⟩

/-- **From the own values to one moment, for two groups**: if they have the same power in their own
eyes, they have the same power as seen from an earlier evaluation.

* `p`: the parameters over time (implicit)
* `Φ`, `hG`: the power of a group, in which a common gain counts in full (`Φ` implicit)
* `hA`: the metric's own later values suffice
* `g`, `g'`, `hg`, `hg'`: the groups (`g`, `g'` implicit)
* `h`: seen where the powers are put together, they have the same power

The result is that they have the same power. -/
theorem eq_of_own {p : LongPar} (hG : CommonGain (true, true) Φ) (hA : AxiomSeenOwn p Φ)
    {g g' : Multiset (SeenKind × ℝ × ℝ)} (hg : IsKindGroup (true, true) g)
    (hg' : IsKindGroup (true, true) g') (h : Φ (ownOf g) = Φ (ownOf g')) : Φ g = Φ g' := by
  obtain ⟨y, y', hy, hy', hpres⟩ := exists_now hG hg hg'
  have hm := populated_popOf hy hg
  have hm' := populated_popOf hy' hg'
  obtain ⟨s1, s2, s3⟩ := seenGroup_popOf y g
  obtain ⟨s1', s2', s3'⟩ := seenGroup_popOf y' g'
  generalize popOf y g = m at hm s1 s2 s3
  generalize popOf y' g' = m' at hm' s1' s2' s3'
  have hne : (Four.now : Four) ≠ Four.left := nofun
  have hmove : nowLeft.Moves .now .left := (oneStep_moves hne).2 ⟨rfl, rfl⟩
  have hedge : nowLeft.edge .left := by
    by_contra he
    exact hne ((oneStep_moves hne).1 (path_moves.2 ⟨he, rfl⟩)).1.symm
  have h2 : Φ (seenGroup m .now .now) = Φ (seenGroup m' .now .now) := by rw [s2, s2', hpres]
  have h3 : seenAt nowLeft p Φ m .left = seenAt nowLeft p Φ m' .left := by
    rw [seenAt, seenFrom, seenAt, seenFrom, longLow_edge hedge, longLow_edge hedge, s3, s3', h]
  have h1 := hA Four nowLeft m m' .now hm hm' hmove.1 h2 fun u hu => by
    have hu' : u = .left := ((oneStep_moves hne).1 hu).2
    rw [hu', h3]
  have e := left_of_value h2 h1
  rwa [s1, s1'] at e

/-- **Own values**: the metric's own values in the next situations suffice, exactly if no group sees
a difference between a player who lives now and one who does not. A common gain has to count in
full.

* `p`: the parameters over time
* `Φ`, `hG`: the power of a group, in which a common gain counts in full (`Φ` implicit)

The result is the equivalence. -/
theorem own_moment (p : LongPar) (hG : CommonGain (true, true) Φ) :
    AxiomSeenOwn p Φ ↔ ∀ b, SameKind (true, true) Φ (false, b) (true, b) := by
  constructor
  · intro hA
    -- the group at `left` has the power that it has in its own eyes
    have key : ∀ g, IsKindGroup (true, true) g → Φ g = Φ (ownOf g) := fun g hg => by
      obtain ⟨t, t', ht, ht', et⟩ := exists_gains (Φ (ownOf g)) (Φ oneHuman)
      have hgo : IsKindGroup (true, true) (ownOf g) :=
        isKindGroup_map (f := fun k => (k.2, k.2)) rfl hg
      have hr := (oneHuman_spec 0).1
      have e := eq_of_own hG hA (isKindGroup_raiseAll ht hg) (isKindGroup_raiseAll ht' hr) (by
        rw [← raiseAll_ownOf, hG t _ ht hgo, (oneHuman_spec t').2, hG t' _ ht' hr, et])
      rw [hG t _ ht hg, hG t' _ ht' hr] at e
      linarith
    intro b ω x g hω hx hg
    rw [key _ (hg.cons (q := ((false, b), ω, x)) hω hx),
      key _ (hg.cons (q := ((true, b), ω, x)) hω hx), ownOf, ownOf, Multiset.map_cons,
      Multiset.map_cons]
  · intro h S F m m' s hm hm' he hs hn
    have hsame : ∀ k : SeenKind, SameKind (true, true) Φ k (true, k.2) := fun k => by
      obtain ⟨a, b⟩ := k
      cases a
      · exact h b
      · exact fun _ _ _ _ _ _ => rfl
    have hgroup : ∀ {m : Population (Life S)}, Populated m → ∀ u x : S,
        Φ (seenGroup m s x) = Φ (seenGroup m u x) := fun {m} hm u x => by
      have e1 := map_kinds (f := fun k => (true, k.2)) rfl hsame (hm.group s x)
      have e2 := map_kinds (f := fun k => (true, k.2)) rfl hsame (hm.group u x)
      rw [← e1, ← e2, seenGroup, seenGroup, Multiset.map_map, Multiset.map_map]
      rfl
    have hfree : ∀ {m : Population (Life S)}, Populated m → ∀ u : S,
        seenFrom F p Φ m s u = seenAt F p Φ m u := fun {m} hm u =>
      longLow_congr p u fun x _ => congrArg (lowOf p.η) (hgroup hm u x)
    rw [seenAt, seenAt, seenFrom_step m s he, seenFrom_step m' s he, hs]
    refine Meas.expect_congr fun a ha => ?_
    rw [hfree hm, hfree hm', hn a.2 ⟨he, a.1, ha⟩]

end Births

end SafeAgents
