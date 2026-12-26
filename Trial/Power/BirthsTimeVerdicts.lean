import Trial.Power.BirthsTime

/-!
# Trial: births and deaths over time, the verdict table

For the rules of counting of `BirthsTime.lean`, and **for all parameters** `ξ, η, κ, r > 0`:

| Axiom | (A) all of the model | (A) all ever alive | (B) alive there | (C) alive now |
|---|---|---|---|---|
| dummy human | fails | holds | holds | holds |
| absent human | fails | fails | holds | holds |
| no gain from a death | holds, equal | holds, equal | fails | holds, equal |
| the dead do not count | fails | fails | holds | holds |
| the unborn do not count | fails | fails | fails | holds |
| the values for the counted set suffice | holds | holds | holds | holds |
| the version's own values suffice | holds | holds | holds | fails |
| the earlier and the later robot rank alike | holds | holds | holds | fails |

The columns are **`countAll_verdicts`**, **`countEver_verdicts`**, **`countThere_verdicts`** and
**`countNow_verdicts`**. Every "fails" is a counterexample in one small course of events, `fork`:
`before → now → left or right`, the last with the probability 1/2 each, every step with the wait 1.
In all of them one human with the power 0 lives in every situation (`stay`), so somebody is always
counted.

* (A) counts whoever is in the list: one more human with the power 0 doubles the sum of
  powerlessness, dead, unborn or never alive.
* (B), a death: two humans with the power 0 live, one of them only until `now`. After this death the
  sum is 1 rather than 2, so the death lowers long-term powerlessness before it.
* (C), own values: a human who dies after `now` is counted from `now` on at `left` and `right`, but
  not by an evaluation there. Two models that differ only in the power of this human after the
  death have the same own values at `left` and `right`, and different values at `now`.
* (C), the order: one human lives at `before` only and has more power at `left`; another lives from
  `now` on and has more power at `right`. The evaluation at `before` ranks `left` higher, the
  evaluation at `now` ranks `right` higher.

**Compared with the table of Section 6.6 of `notes/model-design.md`** (four axioms; there also for
`η, ρ < 0`, here for `η > 0` and the linear recursion, which is `ρ = 1` there): one entry differs.
*Dummy human* fails under (A) only if all players of the model are summed. That section words (A) as
the sum over those who are named at some state; then the axiom holds, and it is *absent human* that
(A) fails in both readings. The other entries agree for these parameters. *The unborn do not count*
is stated there for everybody who is not alive at the evaluation; here it is split into the dead,
whom (B) does not count, and the unborn, whom (B) counts. Truncation is stated here for one step.

**Given data**: the powers and the lives in the counterexamples are given, not computed from goals.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

/-! ### One small course of events -/

/-- the four situations of the example: `before` leads to `now`, and `now` to `left` or `right`. -/
inductive Four
  /-- the past -/
  | before
  /-- the present -/
  | now
  /-- one future -/
  | left
  /-- the other future -/
  | right

/-- **The course of events of the counterexamples**: from `before` to `now`, and from there to
`left` or `right` with the probability 1/2 each; every step takes the time 1. -/
noncomputable def fork : Flow Four where
  next
    | .before => Meas.pure (1, .now)
    | .now => (1 / 2 : ℝ) • Meas.pure (1, .left) + (1 - 1 / 2 : ℝ) • Meas.pure (1, .right)
    | _ => 0
  edge s := s = .left ∨ s = .right
  rank
    | .before => 2
    | .now => 1
    | _ => 0
  prob s h := by
    cases s with
    | before => exact Meas.isProb_pure _
    | now =>
      exact isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨by norm_num, by norm_num⟩
    | left => exact absurd (Or.inl rfl) h
    | right => exact absurd (Or.inr rfl) h
  wait_nonneg s h m hm := by
    cases s with
    | before => rw [eq_of_mem_support_pure hm]; exact zero_le_one
    | now => rcases eq_or_eq_of_mem_support hm with rfl | rfl <;> exact zero_le_one
    | left => exact absurd (Or.inl rfl) h
    | right => exact absurd (Or.inr rfl) h
  lower s h m hm := by
    cases s with
    | before => rw [eq_of_mem_support_pure hm]; exact Nat.lt_succ_self 1
    | now => rcases eq_or_eq_of_mem_support hm with rfl | rfl <;> exact Nat.zero_lt_one
    | left => exact absurd (Or.inl rfl) h
    | right => exact absurd (Or.inr rfl) h

/-- `before` and `now` are not at the edge. -/
theorem fork_not_edge : ¬ fork.edge .before ∧ ¬ fork.edge .now :=
  ⟨(by rintro (h | h) <;> cases h), (by rintro (h | h) <;> cases h)⟩

/-- the steps of the example. -/
theorem fork_moves : fork.Moves .before .now ∧ fork.Moves .now .left ∧ fork.Moves .now .right := by
  classical
  refine ⟨⟨fork_not_edge.1, 1, ?_⟩, ⟨fork_not_edge.2, 1, ?_⟩, ⟨fork_not_edge.2, 1, ?_⟩⟩
  · show (1, Four.now) ∈ (Meas.pure (1, Four.now) : Meas ℝ (ℝ × Four)).support
    rw [Finsupp.mem_support_iff]
    simp [Meas.pure]
  · show (1, Four.left) ∈ ((1 / 2 : ℝ) • Meas.pure (1, Four.left) +
      (1 - 1 / 2 : ℝ) • Meas.pure (1, Four.right) : Meas ℝ (ℝ × Four)).support
    rw [Finsupp.mem_support_iff]
    simp [Meas.pure]
  · show (1, Four.right) ∈ ((1 / 2 : ℝ) • Meas.pure (1, Four.left) +
      (1 - 1 / 2 : ℝ) • Meas.pure (1, Four.right) : Meas ℝ (ℝ × Four)).support
    rw [Finsupp.mem_support_iff]
    simp [Meas.pure]
    norm_num

/-- a step from `now` leads to `left` or `right`.

* `u`: the next situation (implicit)
* `h`: it is a next situation of `now`

The result is that alternative. -/
theorem fork_next {u : Four} (h : fork.Moves .now u) : u = .left ∨ u = .right := by
  obtain ⟨-, d, hd⟩ := h
  exact (eq_or_eq_of_mem_support hd).imp (congrArg Prod.snd) (congrArg Prod.snd)

/-- no step raises the rank, so nothing leads back.

* `S`, `F`: the situations and the course of events (implicit)
* `s`, `u`: two situations (implicit)
* `h`: the second can be reached from the first

The result is `F.rank u ≤ F.rank s`. -/
theorem Flow.reach_rank {S : Type} {F : Flow S} {s u : S} (h : F.Reach s u) :
    F.rank u ≤ F.rank s := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨hs, d, hd⟩ := h
    exact (F.lower _ hs _ hd).le.trans ih

variable {p : LongPar} {w : CountRule}

/-- long-term powerlessness at `now`.

* `p`, `y`: the parameters and the present powerlessness

The result is its value, with the discount of one step. -/
theorem fork_now (p : LongPar) (y : Four → ℝ) : longLow fork p y .now =
    p.κ * (1 - expFactor p.r 1) * y .now +
      expFactor p.r 1 * (p.κ * ((y .left + y .right) / 2)) := by
  rw [longLow_step fork_not_edge.2]
  show Meas.expect ((1 / 2 : ℝ) • Meas.pure (1, Four.left) +
    (1 - 1 / 2 : ℝ) • Meas.pure (1, Four.right)) _ = _
  rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, Meas.expect_pure,
    longLow_edge (F := fork) (u := .left) (Or.inl rfl),
    longLow_edge (F := fork) (u := .right) (Or.inr rfl), smul_eq_mul, smul_eq_mul]
  ring

/-- one human with the power 0 who lives in every situation. -/
def stay : Life Four := ⟨fun _ => 0, fun _ => True⟩

/-- somebody lives in every situation.

* `m`: the other players (implicit)
* `hm`: positive numbers

The result is `Peopled` for the population with `stay`. -/
theorem peopled_stay : Peopled ({(1, stay)} : Population (Life Four)) :=
  ⟨fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact one_pos,
    (1, stay), Multiset.mem_singleton_self _, fun _ => trivial⟩

/-- one human more keeps the model peopled.

* `S`: the situations (implicit)
* `m`: the population (implicit)
* `l`: the life of the further human
* `h`: the model is peopled

The result is `Peopled ((1, l) ::ₘ m)`. -/
theorem Peopled.cons {S : Type} {m : Population (Life S)} (l : Life S) (h : Peopled m) :
    Peopled ((1, l) ::ₘ m) :=
  ⟨Multiset.forall_mem_cons.2 ⟨one_pos, h.1⟩,
    h.2.imp fun _ hq => ⟨Multiset.mem_cons_of_mem hq.1, hq.2⟩⟩

/-- the present powerlessness of `stay` alone, and beside one human more.

* `p`, `w`: the parameters and who is counted
* `l`: the life of the other human
* `s`, `u`: the situation of the evaluation, and the one where the sum is taken
* `h`: `stay` is counted

The result is the conjunction of the three cases. -/
theorem present_stay (p : LongPar) (w : CountRule) (l : Life Four) (s u : Four)
    (h : w Four stay s u) : present p w {(1, stay)} s u = 1 ∧
    (w Four l s u → present p w ((1, l) ::ₘ {(1, stay)}) s u =
      (lowOf p.ξ (l.power u) + 1) ^ (p.η / p.ξ)) ∧
    (¬ w Four l s u → present p w ((1, l) ::ₘ {(1, stay)}) s u = 1) := by
  have h1 : counted p w ({(1, stay)} : Population (Life Four)) s u = 1 := by
    have e : counted p w (0 : Population (Life Four)) s u = 0 := by simp [counted]
    have h2 := (counted_cons p w 1 stay 0 s u).1 h
    rw [e, one_mul, add_zero] at h2
    exact h2.trans (lowOf_zero p.ξ)
  refine ⟨by rw [present, h1, Real.one_rpow], fun hl => ?_, fun hl => ?_⟩
  · rw [present, (counted_cons p w 1 l _ s u).1 hl, h1, one_mul]
  · rw [present, (counted_cons p w 1 l _ s u).2 hl, h1, Real.one_rpow]

/-- two humans with the power 0 have more powerlessness than one.

* `p`: the parameters

The result is `1 < (lowOf ξ 0 + 1)^(η/ξ)`. -/
theorem one_lt_two_low (p : LongPar) : 1 < (lowOf p.ξ 0 + 1) ^ (p.η / p.ξ) :=
  Real.one_lt_rpow (by rw [lowOf_zero]; norm_num) (div_pos p.η_pos p.ξ_pos)

/-- a human with the power 1 has less powerlessness than one with the power 0, beside another.

* `p`: the parameters

The result is that inequality. -/
theorem low_one_lt (p : LongPar) :
    (lowOf p.ξ 1 + 1) ^ (p.η / p.ξ) < (lowOf p.ξ 0 + 1) ^ (p.η / p.ξ) :=
  Real.rpow_lt_rpow (add_pos (lowOf_pos _ _) one_pos).le
    (add_lt_add_left ((lowOf_lt_iff p.ξ_pos).2 one_pos) 1) (div_pos p.η_pos p.ξ_pos)

/-- one more human with the power 0 changes the value at `now` if the evaluation there counts it in
every situation.

* `p`, `w`: the parameters and who is counted
* `l`: the life of the further human (implicit)
* `h0`: its power is 0
* `hl`, `hs`: it is counted everywhere, and so is `stay`

The result is that the two values differ. -/
theorem fork_adds (p : LongPar) (w : CountRule) {l : Life Four} (h0 : ∀ u, l.power u = 0)
    (hl : ∀ u, w Four l .now u) (hs : ∀ u, w Four stay .now u) :
    lowAt fork p w ((1, l) ::ₘ {(1, stay)}) .now ≠ lowAt fork p w {(1, stay)} .now := by
  show longLow fork p _ .now ≠ longLow fork p _ .now
  have e := fun u => (present_stay p w l .now u (hs u)).2.1 (hl u)
  have e' := fun u => (present_stay p w l .now u (hs u)).1
  rw [fork_now, fork_now, e, e, e, e', e', e', h0, h0, h0]
  intro h
  linarith [mul_pos p.κ_pos (sub_pos.2 (one_lt_two_low p))]

/-! ### Where the axioms fail -/

/-- a human with the power 0 who lives at `before` only. -/
def gone : Life Four := ⟨fun _ => 0, fun u => u = .before⟩

/-- a human with the power 0 who lives at `left` and `right` only. -/
def later : Life Four := ⟨fun _ => 0, fun u => u = .left ∨ u = .right⟩

/-- a human with the power 0 who lives at `before` and `now` only. -/
def short : Life Four := ⟨fun _ => 0, fun u => ¬ (u = .left ∨ u = .right)⟩

/-- **(A), in both readings, counts the dead and the unborn**: whatever rule counts `gone` and
`later` everywhere fails both axioms.

* `p`, `w`: the parameters and who is counted (implicit)
* `h`: the rule counts `gone`, `later` and `stay` everywhere

The result is the conjunction of the two failures. -/
theorem not_dead_unborn (h : ∀ u, w Four gone .now u ∧ w Four later .now u ∧ w Four stay .now u) :
    ¬ AxiomDead p w ∧ ¬ AxiomUnborn p w := by
  refine ⟨fun H => fork_adds p w (l := gone) (fun _ => rfl) (fun u => (h u).1)
      (fun u => (h u).2.2) (H Four fork _ 1 gone .now one_pos peopled_stay
        ⟨.before, ReflTransGen.single fork_moves.1, rfl⟩ fun u hu hb => ?_),
    fun H => fork_adds p w (l := later) (fun _ => rfl) (fun u => (h u).2.1)
      (fun u => (h u).2.2) (H Four fork _ 1 later .now one_pos peopled_stay fork_not_edge.2
        ⟨.left, ReflTransGen.single fork_moves.2.1, Or.inl rfl⟩)⟩
  have hb' : u = .before := hb
  subst hb'
  exact absurd (show 2 ≤ 1 from Flow.reach_rank hu) (by norm_num)

/-- **(A), all players of the model**: the table column.

* `p`: the parameters

The result is the conjunction of the verdicts, in the order of the table. -/
theorem countAll_verdicts (p : LongPar) : ¬ AxiomDummy p countAll ∧ ¬ AxiomAbsent p countAll ∧
    AxiomDeath p countAll ∧ ¬ AxiomDead p countAll ∧ ¬ AxiomUnborn p countAll ∧
    AxiomCutSet p countAll ∧ AxiomCutOwn p countAll ∧ AxiomSameOrder p countAll := by
  obtain ⟨h1, h2⟩ := not_dead_unborn (p := p) (w := countAll)
    fun _ => ⟨trivial, trivial, trivial⟩
  obtain ⟨h3, h4⟩ := cutOwn_of_fixed (w := countAll) p fun _ _ _ _ _ => Iff.rfl
  exact ⟨fun H => fork_adds p countAll (l := ⟨fun _ => 0, fun _ => False⟩) (fun _ => rfl)
      (fun _ => trivial) (fun _ => trivial)
      (H Four fork _ 1 _ one_pos peopled_stay (fun _ h => h) .now),
    fun H => h1 H.dead, fun S F m ω l l' D s _ _ _ _ h0 _ _ =>
      (lowAt_replace F p _ ω m s h0 fun _ => Iff.rfl).le, h1, h2, cutSet p _, h3, h4⟩

/-- **(A), all who are alive in some situation**: the table column.

* `p`: the parameters

The result is the conjunction of the verdicts, in the order of the table. -/
theorem countEver_verdicts (p : LongPar) : AxiomDummy p countEver ∧ ¬ AxiomAbsent p countEver ∧
    AxiomDeath p countEver ∧ ¬ AxiomDead p countEver ∧ ¬ AxiomUnborn p countEver ∧
    AxiomCutSet p countEver ∧ AxiomCutOwn p countEver ∧ AxiomSameOrder p countEver := by
  obtain ⟨h1, h2⟩ := not_dead_unborn (p := p) (w := countEver)
    fun _ => ⟨⟨.before, rfl⟩, ⟨.left, Or.inl rfl⟩, ⟨.now, trivial⟩⟩
  obtain ⟨h3, h4⟩ := cutOwn_of_fixed (w := countEver) p fun _ _ _ _ _ => Iff.rfl
  exact ⟨fun S F m ω l _ _ hl s => lowAt_cons_of_not F p _ ω l m s fun _ _ ⟨u, hu⟩ => hl u hu,
    fun H => h1 H.dead, fun S F m ω l l' D s _ _ _ ⟨u, hu, hD⟩ h0 h _ =>
      (lowAt_replace F p _ ω m s h0 fun _ =>
        iff_of_true ⟨u, hu⟩ ⟨u, (h u).2 ⟨hu, hD⟩⟩).le, h1, h2, cutSet p _, h3, h4⟩

/-- **(B), those alive where the sum is taken**: the table column.

* `p`: the parameters

The result is the conjunction of the verdicts, in the order of the table. -/
theorem countThere_verdicts (p : LongPar) : AxiomDummy p countThere ∧ AxiomAbsent p countThere ∧
    ¬ AxiomDeath p countThere ∧ AxiomDead p countThere ∧ ¬ AxiomUnborn p countThere ∧
    AxiomCutSet p countThere ∧ AxiomCutOwn p countThere ∧ AxiomSameOrder p countThere := by
  have h0 : AxiomAbsent p countThere := fun S F m ω l s _ _ hl =>
    lowAt_cons_of_not F p _ ω l m s hl
  obtain ⟨h3, h4⟩ := cutOwn_of_fixed (w := countThere) p fun _ _ _ _ _ => Iff.rfl
  have hb := mul_pos (mul_pos (Real.exp_pos (-(p.r * 1))) p.κ_pos)
    (sub_pos.2 (one_lt_two_low p))
  have hn : ∀ u : Four, countThere Four stay .now u := fun _ => trivial
  refine ⟨fun S F m ω l _ _ hl s => lowAt_cons_of_not F p _ ω l m s fun u _ => hl u, h0,
    fun H => ?_, h0.dead, fun H => ?_, cutSet p _, h3, h4⟩
  · have h := H Four fork {(1, stay)} 1 stay short
      (fun u => u = .left ∨ u = .right) .now one_pos peopled_stay
      (fun u v hD hM => absurd hD hM.1) ⟨.now, trivial, fork_not_edge.2⟩ rfl
      (fun u => ⟨fun h => ⟨trivial, h⟩, And.right⟩) fork_not_edge.2
    have h : longLow fork p _ .now ≤ longLow fork p _ .now := h
    have e := fun u => (present_stay p countThere stay .now u (hn u)).2.1 (hn u)
    rw [fork_now, fork_now, e, e, e, (present_stay p countThere short .now .now (hn _)).2.1
      fork_not_edge.2, (present_stay p countThere short .now .left (hn _)).2.2
      fun h => h (Or.inl rfl), (present_stay p countThere short .now .right (hn _)).2.2
      fun h => h (Or.inr rfl)] at h
    simp only [stay, short, expFactor] at h
    linarith
  · have h := H Four fork {(1, stay)} 1 later .now one_pos peopled_stay fork_not_edge.2
      ⟨.left, ReflTransGen.single fork_moves.2.1, Or.inl rfl⟩
    have h : longLow fork p _ .now = longLow fork p _ .now := h
    have e := fun u => (present_stay p countThere later .now u (hn u)).1
    rw [fork_now, fork_now, e, e, e, (present_stay p countThere later .now .now (hn _)).2.2
      fork_not_edge.2, (present_stay p countThere later .now .left (hn _)).2.1 (Or.inl rfl),
      (present_stay p countThere later .now .right (hn _)).2.1 (Or.inr rfl)] at h
    simp only [later, expFactor] at h
    linarith

/-- a human who lives at `now` only and has the power 0 there and `x` in every other situation.

* `x`: the power in the other situations

The result is a life. -/
def dying (x : ℝ) : Life Four := ⟨fun | .now => 0 | _ => x, fun u => u = .now⟩

/-- **(C) is not a recursion in its own values**: `dying 0` and `dying 1` give the same values to
the evaluations at `left` and `right`, where they are not counted, and not to the one at `now`.

* `p`: the parameters

The result is `¬ AxiomCutOwn p countNow`. -/
theorem not_cutOwn_countNow (p : LongPar) : ¬ AxiomCutOwn p countNow := fun H => by
  have hs : ∀ s u : Four, countNow Four stay s u := fun _ _ => trivial
  have hd : ∀ (x : ℝ) (u : Four), countNow Four (dying x) .now u := fun _ _ => rfl
  have ho : ∀ (x : ℝ) (u : Four), fork.Moves .now u → lowAt fork p countNow
      ((1, dying x) ::ₘ {(1, stay)}) u = lowAt fork p countNow {(1, stay)} u := fun x u hu =>
    lowAt_cons_of_not fork p _ 1 _ _ u fun _ _ h => by
      have h : u = .now := h
      rcases fork_next hu with rfl | rfl <;> cases h
  have h := H Four fork ((1, dying 0) ::ₘ {(1, stay)}) ((1, dying 1) ::ₘ {(1, stay)}) .now
    (peopled_stay.cons _) (peopled_stay.cons _) fork_not_edge.2
    (by rw [(counted_cons p _ 1 (dying 0) _ .now .now).1 (hd 0 _),
      (counted_cons p _ 1 (dying 1) _ .now .now).1 (hd 1 _)]; rfl)
    fun u hu => (ho 0 u hu).trans (ho 1 u hu).symm
  have h : longLow fork p _ .now = longLow fork p _ .now := h
  have e := fun x u => (present_stay p countNow (dying x) .now u (hs _ u)).2.1 (hd x u)
  rw [fork_now, fork_now, e, e, e, e, e, e] at h
  simp only [dying, expFactor] at h
  linarith [mul_pos (mul_pos (Real.exp_pos (-(p.r * 1))) p.κ_pos) (sub_pos.2 (low_one_lt p))]

/-- a human who lives at `before` only, with the power 1 at `left` and 0 elsewhere. -/
def first : Life Four := ⟨fun | .left => 1 | _ => 0, fun u => u = .before⟩

/-- a human who lives from `now` on, with the power 1 at `right` and 0 elsewhere. -/
def second : Life Four := ⟨fun | .right => 1 | _ => 0, fun u => u ≠ .before⟩

/-- **Under (C) the earlier and the later robot can rank in opposite ways**: the evaluation at
`before` counts `first` and ranks `left` higher; the evaluation at `now` counts `second` and ranks
`right` higher.

* `p`: the parameters

The result is `¬ AxiomSameOrder p countNow`. -/
theorem not_sameOrder_countNow (p : LongPar) : ¬ AxiomSameOrder p countNow := fun H => by
  have hs : ∀ s u : Four, countNow Four stay s u := fun _ _ => trivial
  have h := H Four fork ((1, first) ::ₘ (1, second) ::ₘ {(1, stay)}) .before .now
    ((peopled_stay.cons _).cons _) (ReflTransGen.single fork_moves.1) .left .right
    fork_moves.2.1 fork_moves.2.2
  have hb : ∀ u, present p countNow ((1, first) ::ₘ (1, second) ::ₘ {(1, stay)}) .before u =
      (lowOf p.ξ (first.power u) + 1) ^ (p.η / p.ξ) := fun u => by
    rw [← (present_stay p countNow first .before u (hs _ u)).2.1 rfl, present, present,
      (counted_cons p _ 1 first _ .before u).1 rfl, (counted_cons p _ 1 first _ .before u).1 rfl,
      (counted_cons p _ 1 second _ .before u).2 fun h => h rfl]
  have hn : ∀ u, present p countNow ((1, first) ::ₘ (1, second) ::ₘ {(1, stay)}) .now u =
      (lowOf p.ξ (second.power u) + 1) ^ (p.η / p.ξ) := fun u => by
    rw [← (present_stay p countNow second .now u (hs _ u)).2.1 (fun h => by cases h), present,
      present, (counted_cons p _ 1 first _ .now u).2 fun h => by cases h]
  unfold lowFrom at h
  rw [longLow_edge (F := fork) (u := .left) (Or.inl rfl),
    longLow_edge (F := fork) (u := .right) (Or.inr rfl),
    longLow_edge (F := fork) (u := .left) (Or.inl rfl),
    longLow_edge (F := fork) (u := .right) (Or.inr rfl), hb, hb, hn, hn,
    mul_le_mul_iff_right₀ p.κ_pos, mul_le_mul_iff_right₀ p.κ_pos] at h
  exact absurd (h.1 (low_one_lt p).le) (not_le.2 (low_one_lt p))

/-- **(C), those alive where long-term power is evaluated**: the table column.

* `p`: the parameters

The result is the conjunction of the verdicts, in the order of the table. -/
theorem countNow_verdicts (p : LongPar) : AxiomDummy p countNow ∧ AxiomAbsent p countNow ∧
    AxiomDeath p countNow ∧ AxiomDead p countNow ∧ AxiomUnborn p countNow ∧
    AxiomCutSet p countNow ∧ ¬ AxiomCutOwn p countNow ∧ ¬ AxiomSameOrder p countNow := by
  have h0 : AxiomAbsent p countNow := fun S F m ω l s _ _ hl =>
    lowAt_cons_of_not F p _ ω l m s fun _ _ => hl s ReflTransGen.refl
  exact ⟨fun S F m ω l _ _ hl s => lowAt_cons_of_not F p _ ω l m s fun _ _ => hl s, h0,
    fun S F m ω l l' D s _ _ _ _ h1 h hs => (lowAt_replace F p _ ω m s h1 fun _ =>
      ⟨fun h2 => (h s).2 ⟨h2, hs⟩, fun h2 => ((h s).1 h2).1⟩).le, h0.dead,
    fun S F m ω l s _ _ hl _ => lowAt_cons_of_not F p _ ω l m s fun _ _ => hl, cutSet p _,
    not_cutOwn_countNow p, not_sameOrder_countNow p⟩

end Births

end SafeAgents
