import Trial.Power.BirthsSeenAxioms

/-!
# Births and deaths over time: three axioms, each two of which single out one rule

The setting is that of `Trial/Power/BirthsSeen.lean`: a metric sees of each human whether it lives
at the evaluation ("now") and whether it lives where the powers are added up ("there"). Take the
axioms at one moment (`SeenAxioms`), and three axioms over time:

1. *absent*: who lives neither now nor in any situation still to come changes nothing,
2. *death*: an earlier death changes nothing for long-term power before it,
3. *own values*: the later values of the metric itself suffice to compute the present one; for these
   metrics this is the same as that the earlier and the later robot rank alike.

| Axioms over time | leave exactly | theorem |
|---|---|---|
| death, own values | everybody counts at all times (`countAll`) | `all_iff` |
| absent, own values | who lives there counts (`countThere`) | `there_iff` |
| absent, death | who lives now counts, at all later situations (`countNow`) | `now_iff` |
| absent, death, own values | nothing: they contradict each other | `not_all_three` |

**One axiom alone** leaves more. With *own values* those who do not live there count with one number
`γ ≥ 0` (`own_family`); with *death* those who do not live now count with one number `γ ≥ 0`
(`death_family`). In both families `γ = 1` counts everybody, and `γ = 0` gives the rule of the
table. With *absent* two numbers stay open: one for those who live now and will have died, one for
those who are still to be born (`absent_family`).

**Weaker lists for the third rule** (`now_iff_unborn`): that the unborn do not count, and that the
death of somebody who lives now changes nothing now.

That these metrics are the rules of `Trial/Power/BirthsTime.lean` is `HasWeights.seenFrom_eq` with
`seenFrom_all`, `seenFrom_there` and `seenFrom_now`; that every choice of weights occurs is
`hasWeights_self`. The rule `countEver` (whoever lives in some situation of the model counts) looks
at the whole life, so it is not among the metrics considered here. No rule is chosen.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {S : Type} {p : LongPar} {c : SeenKind → ℝ} {Φ : SeenPower} {F : Flow S}

/-! ### The weights of the three rules -/

/-- everybody counts in full. -/
def weightAll : SeenKind → ℝ := fun _ => 1

/-- who lives there counts in full, the others not at all. -/
def weightThere : SeenKind → ℝ := fun k => if k.2 then 1 else 0

/-- who lives now counts in full, the others not at all. -/
def weightNow : SeenKind → ℝ := fun k => if k.1 then 1 else 0

/-- every choice of weights gives such a metric.

* `ξ`: the exponent
* `c`, `hc`, `h1`: the weights, none negative, 1 for who lives at both moments

The result is that the formula defines a metric with these weights. -/
theorem hasWeights_self (ξ : ℝ) {c : SeenKind → ℝ} (hc : ∀ k, 0 ≤ c k) (h1 : c (true, true) = 1) :
    HasWeights ξ c fun m => levelL ξ (kindLow ξ c m) :=
  ⟨hc, h1, fun _ _ => rfl⟩

/-- the metric determines its weights.

* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)
* `c`, `c'`, `h`, `h'`: two choices of weights, both of which the metric has (`c`, `c'` implicit)
* `Φ`: the metric (implicit)

The result is that they are the same. -/
theorem HasWeights.unique {ξ : ℝ} (hξ : 0 < ξ) {c c' : SeenKind → ℝ} (h : HasWeights ξ c Φ)
    (h' : HasWeights ξ c' Φ) : c = c' :=
  (kinds_unique hξ hξ h.one h'.one h.nonneg h'.nonneg h.eq h'.eq).2

/-- weights are given by their four values.

* `c`, `c'`: two choices of weights (implicit)
* `h11`, `h10`, `h01`, `h00`: they agree for each of the four kinds

The result is that they are the same. -/
theorem weights_ext {c c' : SeenKind → ℝ} (h11 : c (true, true) = c' (true, true))
    (h10 : c (true, false) = c' (true, false)) (h01 : c (false, true) = c' (false, true))
    (h00 : c (false, false) = c' (false, false)) : c = c' := by
  funext ⟨a, b⟩
  cases a <;> cases b <;> assumption

/-! ### The three rules of the verdict table -/

/-- **The metric of a rule**: if the weight is 1 for those whom a rule counts and 0 for the others,
long-term powerlessness is that of the rule.

* `S`, `F`: the situations and the course of events (implicit)
* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights
* `w`, `hw`: the rule, and that the weights are 1 where it counts and 0 elsewhere (`w` implicit)
* `m`, `hm`: the population (`m` implicit)
* `s`, `u`: the situation of the evaluation, and the one whose value is asked for

The result is the equation. -/
theorem HasWeights.seenFrom_eq (h : HasWeights p.ξ c Φ) {w : CountRule}
    (hw : ∀ (l : Life S) (s u : S),
      (w S l s u → c (seen l s u) = 1) ∧ (¬ w S l s u → c (seen l s u) = 0))
    {m : Population (Life S)} (hm : Populated m) (s u : S) :
    seenFrom F p Φ m s u = lowFrom F p w m s u := by
  have hx : (fun x => lowOf p.η (Φ (seenGroup m s x))) = present p w m s := funext fun x => by
    have hg := hm.group s x
    have e : counted p w m s x = kindLow p.ξ c (seenGroup m s x) := by
      rw [counted, kindLow, seenGroup, Multiset.map_map]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
      show _ = q.1 * c (seen q.2 s x) * lowOf p.ξ (q.2.power x)
      split_ifs with hq
      · rw [(hw q.2 s x).1 hq, mul_one]
      · rw [(hw q.2 s x).2 hq, mul_zero, zero_mul]
    rw [h.eq _ hg, present, e, lowOf_levelL_rpow _ _ (kindLow_pos _ h.nonneg h.one hg)]
  exact congrFun (congrArg (longLow F p) hx) u

/-- the weights `weightAll` give the rule that counts everybody.

* `S`, `F`, `p`, `Φ`: the situations, the course of events, the parameters and the metric (implicit)
* `h`: the metric has the weights
* `m`, `hm`: the population (`m` implicit)
* `s`, `u`: the situation of the evaluation, and the one whose value is asked for

The result is the equation. -/
theorem seenFrom_all (h : HasWeights p.ξ weightAll Φ) {m : Population (Life S)} (hm : Populated m)
    (s u : S) : seenFrom F p Φ m s u = lowFrom F p countAll m s u :=
  h.seenFrom_eq (fun _ _ _ => ⟨fun _ => rfl, fun hn => absurd trivial hn⟩) hm s u

/-- the weights `weightThere` give the rule that counts those who live there.

* `S`, `F`, `p`, `Φ`: the situations, the course of events, the parameters and the metric (implicit)
* `h`: the metric has the weights
* `m`, `hm`: the population (`m` implicit)
* `s`, `u`: the situation of the evaluation, and the one whose value is asked for

The result is the equation. -/
theorem seenFrom_there (h : HasWeights p.ξ weightThere Φ) {m : Population (Life S)}
    (hm : Populated m) (s u : S) : seenFrom F p Φ m s u = lowFrom F p countThere m s u := by
  classical
  refine h.seenFrom_eq (fun l s u => ⟨fun hu => ?_, fun hu => ?_⟩) hm s u
  · rw [seen_eq decide_eq_true_iff.symm (iff_of_true hu rfl)]; rfl
  · rw [seen_eq decide_eq_true_iff.symm (iff_of_false hu Bool.false_ne_true)]; rfl

/-- the weights `weightNow` give the rule that counts those who live now.

* `S`, `F`, `p`, `Φ`: the situations, the course of events, the parameters and the metric (implicit)
* `h`: the metric has the weights
* `m`, `hm`: the population (`m` implicit)
* `s`, `u`: the situation of the evaluation, and the one whose value is asked for

The result is the equation. -/
theorem seenFrom_now (h : HasWeights p.ξ weightNow Φ) {m : Population (Life S)}
    (hm : Populated m) (s u : S) : seenFrom F p Φ m s u = lowFrom F p countNow m s u := by
  classical
  refine h.seenFrom_eq (fun l s u => ⟨fun hs => ?_, fun hs => ?_⟩) hm s u
  · rw [seen_eq (iff_of_true hs rfl) decide_eq_true_iff.symm]; rfl
  · rw [seen_eq (iff_of_false hs Bool.false_ne_true) decide_eq_true_iff.symm]; rfl

/-! ### Two axioms over time -/

/-- **An earlier death changes nothing before it, and the metric's own values suffice**: exactly the
metric that counts everybody at all times.

* `p`: the parameters
* `Φ`: the power of a group with kinds

The result is the equivalence. -/
theorem all_iff (p : LongPar) (Φ : SeenPower) :
    SeenAxioms p.ξ Φ ∧ AxiomSeenDeathSame p Φ ∧ AxiomSeenOwn p Φ ↔
      HasWeights p.ξ weightAll Φ := by
  constructor
  · rintro ⟨h, h2, h3⟩
    obtain ⟨c, hc⟩ := (seenAxioms_iff p.ξ_pos).1 h
    obtain ⟨a1, -⟩ := (deathSame_iff hc).1 h2
    obtain ⟨b1, b0⟩ := (own_iff hc).1 h3
    have e : c = weightAll := weights_ext hc.one a1 b1 (b0.symm.trans a1)
    exact e ▸ hc
  · exact fun h => ⟨(seenAxioms_iff p.ξ_pos).2 ⟨_, h⟩, (deathSame_iff h).2 ⟨rfl, rfl⟩,
      (own_iff h).2 ⟨rfl, rfl⟩⟩

/-- **Those who live in no situation from now on do not count, and the metric's own values
suffice**: exactly the metric that counts those who live where the powers are added up.

* `p`: the parameters
* `Φ`: the power of a group with kinds

The result is the equivalence. -/
theorem there_iff (p : LongPar) (Φ : SeenPower) :
    SeenAxioms p.ξ Φ ∧ AxiomSeenAbsent p Φ ∧ AxiomSeenOwn p Φ ↔
      HasWeights p.ξ weightThere Φ := by
  constructor
  · rintro ⟨h, h1, h3⟩
    obtain ⟨c, hc⟩ := (seenAxioms_iff p.ξ_pos).1 h
    have a0 := (absent_iff hc).1 h1
    obtain ⟨b1, b0⟩ := (own_iff hc).1 h3
    have e : c = weightThere := weights_ext hc.one (b0.trans a0) b1 a0
    exact e ▸ hc
  · exact fun h => ⟨(seenAxioms_iff p.ξ_pos).2 ⟨_, h⟩, (absent_iff h).2 rfl,
      (own_iff h).2 ⟨rfl, rfl⟩⟩

/-- **Those who live in no situation from now on do not count, and an earlier death changes nothing
before it**: exactly the metric that counts those who live at the evaluation, at all later
situations.

* `p`: the parameters
* `Φ`: the power of a group with kinds

The result is the equivalence. -/
theorem now_iff (p : LongPar) (Φ : SeenPower) :
    SeenAxioms p.ξ Φ ∧ AxiomSeenAbsent p Φ ∧ AxiomSeenDeathSame p Φ ↔
      HasWeights p.ξ weightNow Φ := by
  constructor
  · rintro ⟨h, h1, h2⟩
    obtain ⟨c, hc⟩ := (seenAxioms_iff p.ξ_pos).1 h
    have a0 := (absent_iff hc).1 h1
    obtain ⟨b1, b0⟩ := (deathSame_iff hc).1 h2
    have e : c = weightNow := weights_ext hc.one b1 (b0.trans a0) a0
    exact e ▸ hc
  · exact fun h => ⟨(seenAxioms_iff p.ξ_pos).2 ⟨_, h⟩, (absent_iff h).2 rfl,
      (deathSame_iff h).2 ⟨rfl, rfl⟩⟩

/-- **The same rule from two other axioms**: the unborn do not count, and the death of somebody who
lives now changes nothing now.

* `p`: the parameters
* `Φ`: the power of a group with kinds

The result is the equivalence. -/
theorem now_iff_unborn (p : LongPar) (Φ : SeenPower) :
    SeenAxioms p.ξ Φ ∧ AxiomSeenUnborn p Φ ∧ AxiomSeenDeathNow p Φ ↔
      HasWeights p.ξ weightNow Φ := by
  constructor
  · rintro ⟨h, h1, h2⟩
    obtain ⟨c, hc⟩ := (seenAxioms_iff p.ξ_pos).1 h
    obtain ⟨a0, a1⟩ := (unborn_iff hc).1 h1
    have e : c = weightNow := weights_ext hc.one ((deathNow_iff hc).1 h2) a1 a0
    exact e ▸ hc
  · exact fun h => ⟨(seenAxioms_iff p.ξ_pos).2 ⟨_, h⟩, (unborn_iff h).2 ⟨rfl, rfl⟩,
      (deathNow_iff h).2 rfl⟩

/-- **The three axioms contradict each other.**

* `p`: the parameters
* `Φ`: the power of a group with kinds

The result is that no metric meets all of them. -/
theorem not_all_three (p : LongPar) (Φ : SeenPower) :
    ¬ (SeenAxioms p.ξ Φ ∧ AxiomSeenAbsent p Φ ∧ AxiomSeenDeathSame p Φ ∧ AxiomSeenOwn p Φ) := by
  rintro ⟨h, h1, h2, h3⟩
  obtain ⟨c, hc⟩ := (seenAxioms_iff p.ξ_pos).1 h
  have a0 := (absent_iff hc).1 h1
  have a1 := ((deathSame_iff hc).1 h2).1
  have a2 := ((own_iff hc).1 h3).2
  exact one_ne_zero (a1.symm.trans (a2.trans a0))

/-! ### One axiom over time -/

/-- **Own values alone**: who does not live there counts with one number `γ ≥ 0`, whether it lives
now or not.

* `p`: the parameters
* `Φ`: the power of a group with kinds

The result is the equivalence. -/
theorem own_family (p : LongPar) (Φ : SeenPower) : SeenAxioms p.ξ Φ ∧ AxiomSeenOwn p Φ ↔
    ∃ γ : ℝ, 0 ≤ γ ∧ HasWeights p.ξ (fun k => if k.2 then 1 else γ) Φ := by
  constructor
  · rintro ⟨h, h3⟩
    obtain ⟨c, hc⟩ := (seenAxioms_iff p.ξ_pos).1 h
    obtain ⟨b1, b0⟩ := (own_iff hc).1 h3
    refine ⟨c (false, false), hc.nonneg _, ?_⟩
    have e : c = fun k => if k.2 then 1 else c (false, false) := weights_ext hc.one b0 b1 rfl
    rw [← e]
    exact hc
  · rintro ⟨γ, -, h⟩
    exact ⟨(seenAxioms_iff p.ξ_pos).2 ⟨_, h⟩, (own_iff h).2 ⟨rfl, rfl⟩⟩

/-- **The axiom on deaths alone**: who does not live now counts with one number `γ ≥ 0`, whether it
lives there or not.

* `p`: the parameters
* `Φ`: the power of a group with kinds

The result is the equivalence. -/
theorem death_family (p : LongPar) (Φ : SeenPower) : SeenAxioms p.ξ Φ ∧ AxiomSeenDeathSame p Φ ↔
    ∃ γ : ℝ, 0 ≤ γ ∧ HasWeights p.ξ (fun k => if k.1 then 1 else γ) Φ := by
  constructor
  · rintro ⟨h, h2⟩
    obtain ⟨c, hc⟩ := (seenAxioms_iff p.ξ_pos).1 h
    obtain ⟨b1, b0⟩ := (deathSame_iff hc).1 h2
    refine ⟨c (false, false), hc.nonneg _, ?_⟩
    have e : c = fun k => if k.1 then 1 else c (false, false) := weights_ext hc.one b1 b0 rfl
    rw [← e]
    exact hc
  · rintro ⟨γ, -, h⟩
    exact ⟨(seenAxioms_iff p.ξ_pos).2 ⟨_, h⟩, (deathSame_iff h).2 ⟨rfl, rfl⟩⟩

/-- **The axiom on absent humans alone**: one number `α ≥ 0` for who lives now but no longer there,
and one number `β ≥ 0` for who lives there but not yet now.

* `p`: the parameters
* `Φ`: the power of a group with kinds

The result is the equivalence. -/
theorem absent_family (p : LongPar) (Φ : SeenPower) : SeenAxioms p.ξ Φ ∧ AxiomSeenAbsent p Φ ↔
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ HasWeights p.ξ
      (fun k => if k.1 then (if k.2 then 1 else α) else if k.2 then β else 0) Φ := by
  constructor
  · rintro ⟨h, h1⟩
    obtain ⟨c, hc⟩ := (seenAxioms_iff p.ξ_pos).1 h
    refine ⟨c (true, false), c (false, true), hc.nonneg _, hc.nonneg _, ?_⟩
    have e : c = fun k => if k.1 then (if k.2 then 1 else c (true, false)) else
        if k.2 then c (false, true) else 0 := weights_ext hc.one rfl rfl ((absent_iff hc).1 h1)
    rw [← e]
    exact hc
  · rintro ⟨α, β, -, -, h⟩
    exact ⟨(seenAxioms_iff p.ξ_pos).2 ⟨_, h⟩, (absent_iff h).2 rfl⟩

end Births

end SafeAgents
