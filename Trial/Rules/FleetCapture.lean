import Trial.Rules.FleetWhole

/-!
# Robots that somebody takes over

`Trial/Rules/FleetChecker.lean` has a promise for a fleet in which each robot acts through a small
checker. What if somebody breaks into some of the robots? A robot that has been taken over does what
it likes, past its checker. This can happen at any moment, to one robot after the other. Whoever
does it may wait for a good moment and choose the robots by what has happened so far.

**The accounts of that file do not protect against this.** Their table says how likely the harm is
if all robots keep to the plan from now on. So it costs nothing to build something that is dangerous
only in the wrong hands. In the example `Trap` one robot can set a trap and another one can make it
go off. By the plan nobody does this, so it is free to set the trap (`Trap.tested_cheap`). Then the
other robot is taken over, and the harm comes for sure, although all accounts are empty
(`Trap.cheap_harm`). On the first day, before there was a trap, this robot alone could not have done
any harm.

**The remedy is another table.** It says how likely the harm is if somebody takes over robots in the
worst way, now or later, while all others keep to the plan. It has a number for each situation and
each set of robots that may have been taken over.

* **`Prices.seized_le`**: if each robot pays for how much its action can raise this table, then the
  harm is on average at most the number in the table at the start, plus the accounts of the robots
  that have not been taken over. So it does not matter who is taken over, and when.
* **`Prices.TestedAgainst`**: a program can test the table and the prices.
  `Prices.TestedAgainst.harm_le` is the promise. If nobody can be taken over, the test is the old
  one (`Prices.testedAgainst_nobody`).
* In the example it now costs 1 to set the trap, and the number at the start is 0 if at most one
  robot can be taken over (`Trap.tested`, `Trap.promise`). If setting the trap is free, each table
  that passes the test says 1 at the start (`Trap.one_le_of_cheap`).
* **Who waits can do more** (`Wait`). In this example each single robot, taken over on the first
  day, can do harm with the chance 1/2, and the prices are right for each of them (`Wait.tested`).
  Somebody who waits to see which robot will be useful, and takes over this one, does harm for sure
  (`Wait.harm_sure`). So the table has to be made for somebody who waits.
* **All other things that can go wrong** can be added: errors of the models, lost messages, checkers
  that slip, and so on. `Prices.withSeized` makes those who have been taken over a part of the
  situation. Then `WholeFleet.Delivered.harm_le` of `Trial/Rules/FleetWhole.lean` holds with the new
  table in place of the old one (`Prices.withSeized_step`).

`Trial/Rules/FleetCaptureModels.lean` makes the table and the prices from the hierarchies of models
of this project.

What is still asked: it has to be said beforehand which robots may be taken over together, for
example at most two. If all robots have the same weak point, whoever finds it can take over all of
them. Then the number in the table is the greatest harm that the whole fleet can do, and no account
lowers it. Here a robot that has been taken over counts as lost. `FleetCaptureMoving.lean` is about
robots that are won back, and about an attacker who then moves on to other ones.
-/

namespace SafeAgents

open Finset

namespace Prices

variable {Ω S Rb Act J : Type} [DecidableEq Rb]

/-- **What a fleet can do of which some robots have been taken over.** These can do all that robots
can do at all. Each of the others does something that its checker knows, or its part of the plan.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[DecidableEq Rb]`: equality of robots is decided
* `P`: the plan and the prices
* `can`: what each robot can do in each situation if nothing holds it back
* `s`: the situation
* `G`: the robots that have been taken over
* `a`: the joint action

The result is a proposition. -/
def AllowedBut (P : Prices S Rb Act J) (can : S → Rb → Act → Bool) (s : S) (G : Finset Rb)
    (a : Rb → Act) : Prop :=
  ∀ i, if i ∈ G then can s i (a i) = true else P.known s i (a i) = true ∨ a i = P.plan s i

/-- A program can decide this.

* `S`, `Rb`, `Act`, `J`: as in `AllowedBut` (implicit)
* `[DecidableEq Rb]`, `[Fintype Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `P`, `can`, `s`, `G`, `a`: as in `AllowedBut`

The result is a decision. -/
instance [Fintype Rb] [DecidableEq Act] (P : Prices S Rb Act J) (can : S → Rb → Act → Bool) (s : S)
    (G : Finset Rb) (a : Rb → Act) : Decidable (P.AllowedBut can s G a) :=
  inferInstanceAs (Decidable (∀ i, if i ∈ G then can s i (a i) = true else
    P.known s i (a i) = true ∨ a i = P.plan s i))

variable [Fintype J]

/-- **One turn of the checkers if some robots have been taken over.** These do what they want and
pay nothing. What each other robot wants to do goes through its checker.

* `S`, `Rb`, `Act`, `J`: as in `AllowedBut` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`: finitely many limits; equality of robots is decided
* `P`, `s`, `G`: as in `AllowedBut`
* `m`: the accounts before the turn
* `a`: what the robots want to do, or what those want who have taken them over

The result is what the robots do, and the accounts after the turn. -/
def checkBut (P : Prices S Rb Act J) (s : S) (G : Finset Rb) (m : Rb → J → ℚ) (a : Rb → Act) :
    (Rb → Act) × (Rb → J → ℚ) :=
  (fun i => if i ∈ G then a i else (P.check s i (m i) (a i)).1,
    fun i => if i ∈ G then m i else (P.check s i (m i) (a i)).2)

/-- **A fleet of which robots are taken over**, one after the other, at any moment. Who has been
taken over is a part of what is remembered. This can change while the robots decide and when the
world answers, so it may depend on all that has happened.

* `Ω`: what is remembered by the robots and by whoever takes them over, and what is hidden in the
  world (implicit)
* `S`, `Rb`, `Act`, `J`: as in `AllowedBut` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`: as in `checkBut`
* `P`: the plan and the prices
* `gone`: the robots that have been taken over
* `propose`: what each robot wants to do next
* `world`: what follows from a joint action

The result is a fleet in the sense of `Fleet`, whose memory includes the accounts. -/
noncomputable def seized (P : Prices S Rb Act J) (gone : Ω → Finset Rb)
    (propose : Ω → (Rb → J → ℚ) → S → Meas ℝ (Ω × (Rb → Act)))
    (world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)) : Fleet (Ω × (Rb → J → ℚ)) S Rb Act J where
  acc ω := ω.2
  acts ω s := Meas.map (fun y => ((y.1, (P.checkBut s (gone y.1) ω.2 y.2).2),
    (P.checkBut s (gone y.1) ω.2 y.2).1)) (propose ω.1 ω.2 s)
  world ω s a := Meas.map (fun z => ((z.1, ω.2), z.2)) (world ω.1 s a)

variable {P : Prices S Rb Act J} {can : S → Rb → Act → Bool} {gone : Ω → Finset Rb}
  {propose : Ω → (Rb → J → ℚ) → S → Meas ℝ (Ω × (Rb → Act))}
  {world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)}

/-- What comes out of a turn is allowed.

* `S`, `Rb`, `Act`, `J`, `P`, `can`: as in `AllowedBut` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`: as in `checkBut`
* `s`, `G`, `m`, `a`: as in `checkBut` (implicit)
* `h`: the robots that have been taken over do only what robots can do

The result is a proposition. -/
theorem checkBut_allowed {s : S} {G : Finset Rb} {m : Rb → J → ℚ} {a : Rb → Act}
    (h : ∀ i ∈ G, can s i (a i) = true) : P.AllowedBut can s G (P.checkBut s G m a).1 := fun i => by
  by_cases hi : i ∈ G
  · simp only [checkBut, hi, ite_true]
    exact h i hi
  · simp only [checkBut, hi, ite_false]
    exact check_allowed P s m a i

/-- The chances of such a fleet are probabilities.

* `Ω`, `S`, `Rb`, `Act`, `J`, `P`, `gone`, `propose`, `world`: as in `seized` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`: as in `checkBut`
* `can`: what each robot can do if nothing holds it back (implicit)
* `hp`: the chances of what the robots want are probabilities
* `hcan`: the robots that have been taken over do only what robots can do
* `hw`: the chances of what follows are probabilities

The result is a proposition. -/
theorem seized_hasLaws (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hcan : ∀ ω m s, ∀ y ∈ (propose ω m s).support, ∀ i ∈ gone y.1, can s i (y.2 i) = true)
    (hw : ∀ ω s a, P.AllowedBut can s (gone ω) a → Meas.IsProb (world ω s a)) :
    (P.seized gone propose world).HasLaws := by
  refine ⟨fun ω s => (hp ω.1 ω.2 s).map _, fun ω s y hy => ?_⟩
  obtain ⟨y', hy', rfl⟩ := exists_of_mem_map hy
  exact (hw _ s _ (checkBut_allowed (hcan ω.1 ω.2 s y' hy'))).map _

/-- **The harm stays bounded, whoever is taken over, and whenever.** There is a number `v G s` for
each set `G` of robots that may have been taken over and each situation `s`. It is at least what is
counted. It is not higher if more robots have been taken over, as it includes what these can do. On
average it rises in one turn by at most the prices that the other robots pay. Then what is counted
is on average at most the number at the start plus the accounts of the robots that have not been
taken over.

* `Ω`, `S`, `Rb`, `Act`, `J`, `P`, `gone`, `propose`, `world`: as in `seized` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: finitely many limits and robots; equality of
  robots is decided
* `can`, `hp`, `hcan`, `hw`: as in `seized_hasLaws` (`can` implicit)
* `sets`: the sets of robots that may be taken over together (implicit)
* `h0`: the plan is free
* `hmind`, `hworld`: while the robots decide, and when the world answers, robots can only be added
  to those that have been taken over, and all of these together are one of the sets
* `j`: the limit (implicit)
* `u`, `v`: what is counted, and the numbers (implicit)
* `hu`: each number is at least what is counted
* `hmore`: it is not higher for more robots
* `hv`: in one turn it rises on average by at most the prices that the others pay
* `m`, `hm`: the accounts at the start; none is negative (`m` implicit)
* `ω`, `hω`: what is remembered at the start; the robots that have been taken over by then are one
  of the sets (`ω` implicit)
* `s`, `n`: the situation at the start, and the number of turns

The result is an inequality. -/
theorem seized_le [Fintype Rb] {sets : Finset (Finset Rb)}
    (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hcan : ∀ ω m s, ∀ y ∈ (propose ω m s).support, ∀ i ∈ gone y.1, can s i (y.2 i) = true)
    (hmind : ∀ ω m s, ∀ y ∈ (propose ω m s).support, gone ω ⊆ gone y.1 ∧ gone y.1 ∈ sets)
    (hw : ∀ ω s a, P.AllowedBut can s (gone ω) a → Meas.IsProb (world ω s a))
    (hworld : ∀ ω s a, ∀ z ∈ (world ω s a).support, gone ω ⊆ gone z.1 ∧ gone z.1 ∈ sets)
    {j : J} {u : S → ℝ} {v : Finset Rb → S → ℝ} (hu : ∀ G ∈ sets, ∀ s, u s ≤ v G s)
    (hmore : ∀ G ∈ sets, ∀ G' ∈ sets, G ⊆ G' → ∀ s, v G' s ≤ v G s)
    (hv : ∀ ω s a, gone ω ∈ sets → P.AllowedBut can s (gone ω) a →
      Meas.expect (world ω s a) (fun z => v (gone ω) z.2) ≤
        v (gone ω) s + ∑ i ∈ (gone ω)ᶜ, (P.price j s i (a i) : ℝ))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) {ω : Ω} (hω : gone ω ∈ sets) (s : S) (n : ℕ) :
    Meas.expect ((P.seized gone propose world).play n (ω, m) s) (fun z => u z.2) ≤
      v (gone ω) s + ∑ i ∈ (gone ω)ᶜ, (m i j : ℝ) := by
  have hF := seized_hasLaws hp hcan hw
  have key := hF.mean_le_of_rises
    (good := fun ω _ => gone ω.1 ∈ sets ∧ ∀ i, i ∉ gone ω.1 → ∀ j, 0 ≤ ω.2 i j)
    (Φ := fun ω s => v (gone ω.1) s + ∑ i ∈ (gone ω.1)ᶜ, (ω.2 i j : ℝ))
    (e := fun z => u z.2) (c := fun _ _ _ _ => 0) (fun ω s hs => ?_) (fun ω s hs y z hz => ?_)
    (fun ω s hs => ?_) n (ω, m) s ⟨hω, fun i _ => hm i⟩
  · rw [hF.meanSum_const] at key
    simpa using key
  · have h1 : 0 ≤ ∑ i ∈ (gone ω.1)ᶜ, (ω.2 i j : ℝ) := Finset.sum_nonneg fun i hi => by
      exact_mod_cast hs.2 i (by simpa using hi) j
    have h2 := hu _ hs.1 s
    linarith
  · obtain ⟨y', hy', rfl⟩ := exists_of_mem_map hz.1
    obtain ⟨z', hz', rfl⟩ := exists_of_mem_map hz.2
    have h1 := hmind ω.1 ω.2 s y' hy'
    have h2 := hworld _ _ _ z' hz'
    refine ⟨h2.2, fun i hi => ?_⟩
    have h3 : i ∉ gone y'.1 := fun h => hi (h2.1 h)
    have h4 : i ∉ gone ω.1 := fun h => h3 (h1.1 h)
    show ∀ j, 0 ≤ (P.checkBut s (gone y'.1) ω.2 y'.2).2 i j
    simp only [checkBut, h3, ite_false]
    exact (check_right h0 s i (hs.2 i h4) _).nonneg
  · have h3 : (P.seized gone propose world).turn ω s (fun _ _ => 0) = 0 := by
      simp [Fleet.turn, Meas.expect]
    rw [h3, add_zero]
    refine Fleet.expect_le (hF.acts ω s) fun y hy => ?_
    obtain ⟨y', hy', rfl⟩ := exists_of_mem_map hy
    have h1 := hmind ω.1 ω.2 s y' hy'
    have h4 := checkBut_allowed (P := P) (m := ω.2) (hcan ω.1 ω.2 s y' hy')
    set G := gone y'.1 with hG
    have h5 : ∀ i ∈ Gᶜ, (P.price j s i ((P.checkBut s G ω.2 y'.2).1 i) : ℝ) +
        ((P.checkBut s G ω.2 y'.2).2 i j : ℝ) ≤ ω.2 i j ∧
          0 ≤ ((P.checkBut s G ω.2 y'.2).2 i j : ℝ) := fun i hi => by
      have h6 : i ∉ G := by simpa using hi
      have h7 := check_right h0 s i (hs.2 i fun h => h6 (h1.1 h)) (y'.2 i)
      simp only [checkBut, h6, ite_false]
      exact ⟨by exact_mod_cast h7.pays j, by exact_mod_cast h7.nonneg j⟩
    have h8 : Meas.expect ((P.seized gone propose world).world
        (y'.1, (P.checkBut s G ω.2 y'.2).2) s (P.checkBut s G ω.2 y'.2).1)
        (fun z => v (gone z.1.1) z.2 + ∑ i ∈ (gone z.1.1)ᶜ, (z.1.2 i j : ℝ)) ≤
        Meas.expect (world y'.1 s (P.checkBut s G ω.2 y'.2).1) (fun z => v G z.2) +
          ∑ i ∈ Gᶜ, ((P.checkBut s G ω.2 y'.2).2 i j : ℝ) := by
      show Meas.expect (Meas.map _ _) _ ≤ _
      rw [Meas.expect_map, ← Fleet.expect_add_const (hw _ s _ h4)]
      refine Meas.expect_mono (hw _ s _ h4).1 fun z hz => ?_
      have h9 := hworld _ _ _ z hz
      refine add_le_add (hmore _ h1.2 _ h9.2 h9.1 _) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.compl_subset_compl.2 h9.1)
        fun i hi _ => (h5 i hi).2
    refine h8.trans ?_
    have h10 := hv y'.1 s _ h1.2 h4
    have h11 : ∑ i ∈ Gᶜ, (P.price j s i ((P.checkBut s G ω.2 y'.2).1 i) : ℝ) +
        ∑ i ∈ Gᶜ, ((P.checkBut s G ω.2 y'.2).2 i j : ℝ) ≤ ∑ i ∈ Gᶜ, (ω.2 i j : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i hi => (h5 i hi).1
    have h12 : ∑ i ∈ Gᶜ, (ω.2 i j : ℝ) ≤ ∑ i ∈ (gone ω.1)ᶜ, (ω.2 i j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.compl_subset_compl.2 h1.1) fun i hi _ => by
        exact_mod_cast hs.2 i (by simpa using hi) j
    have h13 := hmore _ hs.1 _ h1.2 h1.1 s
    linarith

/-- **What a program has to test** if robots may be taken over. The table has a number for each
limit, each set of robots that may have been taken over, and each situation.

* `S`, `Rb`, `Act`, `J`: as in `AllowedBut` (implicit)
* `[DecidableEq Rb]`, `[Fintype Rb]`: finitely many robots; equality of robots is decided
* `P`: the plan and the prices
* `can`: what each robot can do if nothing holds it back
* `sets`: for each limit the sets of robots that may be taken over together, for example all sets
  with at most two members
* `cand`: the candidates: for each situation and joint action the laws of what may follow
* `e`: what is counted for each limit, for example 1 if the harm has happened and else 0
* `f`: the table

The result is a statement with four parts. -/
structure TestedAgainst [Fintype Rb] (P : Prices S Rb Act J) (can : S → Rb → Act → Bool)
    (sets : J → Finset (Finset Rb)) (cand : S → (Rb → Act) → List (FinDist ℚ S)) (e : J → S → ℚ)
    (f : J → Finset Rb → S → ℚ) : Prop where
  /-- the plan is free, so a robot can always fall back on it -/
  plan : ∀ j s i, P.price j s i (P.plan s i) ≤ 0
  /-- the table is at least what is counted -/
  final : ∀ j, ∀ G ∈ sets j, ∀ s, e j s ≤ f j G s
  /-- the table is not higher if more robots have been taken over: it includes what these can do -/
  more : ∀ j, ∀ G ∈ sets j, ∀ G' ∈ sets j, G ⊆ G' → ∀ s, f j G' s ≤ f j G s
  /-- whatever the robots do that have been taken over, the mean of the table rises by at most what
  the others pay, for each candidate -/
  step : ∀ j, ∀ G ∈ sets j, ∀ s a, P.AllowedBut can s G a → ∀ c ∈ cand s a,
    c.expect (f j G) ≤ f j G s + ∑ i ∈ Gᶜ, P.price j s i (a i)

/-- A program can decide this.

* `S`, `Rb`, `Act`, `J`: as in `AllowedBut` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype S]`, `[Fintype Rb]`, `[Fintype Act]`, `[DecidableEq
  Act]`: finitely many situations, robots, actions and limits; equality of robots and of actions is
  decided
* `P`, `can`, `sets`, `cand`, `e`, `f`: as in `TestedAgainst`

The result is a decision. -/
instance [Fintype S] [Fintype Rb] [Fintype Act] [DecidableEq Act]
    (P : Prices S Rb Act J) (can : S → Rb → Act → Bool) (sets : J → Finset (Finset Rb))
    (cand : S → (Rb → Act) → List (FinDist ℚ S)) (e : J → S → ℚ) (f : J → Finset Rb → S → ℚ) :
    Decidable (P.TestedAgainst can sets cand e f) :=
  haveI : Decidable (∀ j, ∀ G ∈ sets j, ∀ s a, P.AllowedBut can s G a → ∀ c ∈ cand s a,
      c.expect (f j G) ≤ f j G s + ∑ i ∈ Gᶜ, P.price j s i (a i)) := inferInstance
  decidable_of_iff ((∀ j s i, P.price j s i (P.plan s i) ≤ 0) ∧
      (∀ j, ∀ G ∈ sets j, ∀ s, e j s ≤ f j G s) ∧
      (∀ j, ∀ G ∈ sets j, ∀ G' ∈ sets j, G ⊆ G' → ∀ s, f j G' s ≤ f j G s) ∧
      ∀ j, ∀ G ∈ sets j, ∀ s a, P.AllowedBut can s G a → ∀ c ∈ cand s a,
        c.expect (f j G) ≤ f j G s + ∑ i ∈ Gᶜ, P.price j s i (a i))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.plan, h.final, h.more, h.step⟩⟩

omit [Fintype J] in
/-- If nobody can be taken over, this is the test of `Trial/Rules/FleetChecker.lean`.

* `S`, `Rb`, `Act`, `J`, `P`, `can`: as in `TestedAgainst` (implicit)
* `[DecidableEq Rb]`, `[Fintype Rb]`: as in `TestedAgainst`
* `cand`, `e`: as in `TestedAgainst` (implicit)
* `f`: a table that does not ask who has been taken over (implicit)

The result is an equivalence. -/
theorem testedAgainst_nobody [Fintype Rb] {cand : S → (Rb → Act) → List (FinDist ℚ S)}
    {e f : J → S → ℚ} :
    P.TestedAgainst can (fun _ => {∅}) cand e (fun j _ => f j) ↔ P.Tested cand e f := by
  have h1 : ∀ s a, P.AllowedBut can s ∅ a ↔ P.Allowed s a := fun s a => by
    simp [AllowedBut, Allowed]
  refine ⟨fun h => ⟨h.plan, fun j s => h.final j ∅ (by simp) s, fun s a ha c hc j => ?_⟩,
    fun h => ⟨h.plan, fun j _ _ s => h.final j s, fun _ _ _ _ _ _ _ => le_rfl,
      fun j G hG s a ha c hc => ?_⟩⟩
  · simpa using h.step j ∅ (by simp) s a ((h1 s a).2 ha) c hc
  · obtain rfl : G = ∅ := by simpa using hG
    simpa using h.step s a ((h1 s a).1 ha) c hc j

/-- **The promise if robots are taken over.** A program has tested the table and the prices. At any
moments, any robots are taken over, as long as all of these together are one of the sets. From then
on they do what they like. All others act through their checkers. Then what is counted is on average
at most the number in the table at the start plus the accounts of the others.

* `Ω`, `S`, `Rb`, `Act`, `J`, `P`, `gone`, `propose`, `world`: as in `seized` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: as in `seized_le`
* `can`, `sets`, `cand`, `e`, `f`, `hP`: as in `TestedAgainst`; the table and the prices have passed
  the test (all but `hP` implicit)
* `hp`, `hcan`: as in `seized_hasLaws`
* `hw`: for each past the chances of what follows are probabilities, and the law of the next
  situation is a mixture of the candidates
* `m`, `hm`: the accounts at the start; none is negative (`m` implicit)
* `j`: the limit (implicit)
* `hmind`, `hworld`, `ω`, `hω`: as in `seized_le` (`ω` implicit)
* `s`, `n`: the situation at the start, and the number of turns

The result is an inequality. -/
theorem TestedAgainst.harm_le [Fintype Rb] {sets : J → Finset (Finset Rb)}
    {cand : S → (Rb → Act) → List (FinDist ℚ S)} {e : J → S → ℚ} {f : J → Finset Rb → S → ℚ}
    (hP : P.TestedAgainst can sets cand e f) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hcan : ∀ ω m s, ∀ y ∈ (propose ω m s).support, ∀ i ∈ gone y.1, can s i (y.2 i) = true)
    (hw : ∀ ω s a, P.AllowedBut can s (gone ω) a → Meas.IsProb (world ω s a) ∧
      MixOf (cand s a) (Meas.map Prod.snd (world ω s a)))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) {j : J}
    (hmind : ∀ ω m s, ∀ y ∈ (propose ω m s).support, gone ω ⊆ gone y.1 ∧ gone y.1 ∈ sets j)
    (hworld : ∀ ω s a, ∀ z ∈ (world ω s a).support, gone ω ⊆ gone z.1 ∧ gone z.1 ∈ sets j)
    {ω : Ω} (hω : gone ω ∈ sets j) (s : S) (n : ℕ) :
    Meas.expect ((P.seized gone propose world).play n (ω, m) s) (fun z => (e j z.2 : ℝ)) ≤
      ((f j (gone ω) s + ∑ i ∈ (gone ω)ᶜ, m i j : ℚ) : ℝ) := by
  have h := seized_le (j := j) (u := fun s => (e j s : ℝ)) (v := fun G s => (f j G s : ℝ))
    hP.plan hp hcan hmind (fun ω s a ha => (hw ω s a ha).1) hworld
    (fun G hG s => by exact_mod_cast hP.final j G hG s)
    (fun G hG G' hG' h s => by exact_mod_cast hP.more j G hG G' hG' h s)
    (fun ω s a hω ha => ?_) hm hω s n
  · push_cast
    exact h
  · have h1 := (hw ω s a ha).2.expect_le fun c hc => hP.step j _ hω s a ha c hc
    rw [Meas.expect_map] at h1
    push_cast at h1
    exact h1

/-- **The same prices, with those who have been taken over as a part of the situation.** The checker
of a robot that has been taken over lets everything pass, at no price. In this way all that is
proved for checkers also holds for fleets of which robots are taken over.

* `S`, `Rb`, `Act`, `J`: as in `AllowedBut` (implicit)
* `[DecidableEq Rb]`: equality of robots is decided
* `P`: the plan and the prices
* `can`: what each robot can do if nothing holds it back

The result is a plan with prices for the larger situations. -/
def withSeized (P : Prices S Rb Act J) (can : S → Rb → Act → Bool) :
    Prices (S × Finset Rb) Rb Act J where
  plan x i := P.plan x.1 i
  known x i y := if i ∈ x.2 then can x.1 i y else P.known x.1 i y
  price j x i y := if i ∈ x.2 then 0 else P.price j x.1 i y

omit [Fintype J] in
/-- **For the one inequality with all terms.** `WholeFleet.Delivered` in
`Trial/Rules/FleetWhole.lean` asks for a table whose mean rises in one turn by at most the prices.
If the numbers `v G s` are such that this holds for robots that stay as they are, then it also holds
if in the same turn more robots are taken over.

* `S`, `Rb`, `Act`, `J`, `P`, `can`: as in `withSeized` (implicit)
* `[DecidableEq Rb]`, `[Fintype Rb]`: finitely many robots; equality of robots is decided
* `sets`, `j`, `v`, `hmore`: as in `seized_le` (all but `hmore` implicit)
* `s`, `G`, `hG`: the situation and the robots that have been taken over before the turn; these are
  one of the sets (`s`, `G` implicit)
* `a`: what the robots do (implicit)
* `μ`, `hμ`: the law of what follows: the next situation, and who has been taken over then; its
  chances are probabilities (`μ` implicit)
* `hmind`: robots can only be added, and all of them together are one of the sets
* `hstep`: the mean rises by at most the prices if nobody is added

The result is an inequality. -/
theorem withSeized_step [Fintype Rb] {sets : Finset (Finset Rb)} {j : J} {v : Finset Rb → S → ℝ}
    (hmore : ∀ G ∈ sets, ∀ G' ∈ sets, G ⊆ G' → ∀ s, v G' s ≤ v G s) {s : S} {G : Finset Rb}
    (hG : G ∈ sets) {a : Rb → Act} {μ : Meas ℝ (S × Finset Rb)} (hμ : Meas.IsProb μ)
    (hmind : ∀ z ∈ μ.support, G ⊆ z.2 ∧ z.2 ∈ sets)
    (hstep : Meas.expect μ (fun z => v G z.1) ≤ v G s + ∑ i ∈ Gᶜ, (P.price j s i (a i) : ℝ)) :
    Meas.expect μ (fun z => v z.2 z.1) ≤
      v G s + ∑ i, ((P.withSeized can).price j (s, G) i (a i) : ℝ) := by
  have h1 : ∑ i, ((P.withSeized can).price j (s, G) i (a i) : ℝ) =
      ∑ i ∈ Gᶜ, (P.price j s i (a i) : ℝ) := by
    rw [← Finset.sum_add_sum_compl G, Finset.sum_eq_zero, zero_add]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have h2 : i ∉ G := by simpa using hi
      simp [withSeized, h2]
    · intro i hi
      simp [withSeized, hi]
  rw [h1]
  exact (Meas.expect_mono hμ.1 fun z hz =>
    hmore G hG _ (hmind z hz).2 (hmind z hz).1 z.1).trans hstep

end Prices

/-!
### An example: a trap

One robot can set a trap, and another one can make it go off. By the plan nobody does this.
-/

namespace Trap

/-- How things stand. -/
inductive State
  /-- nothing has happened -/
  | start
  /-- the trap is set -/
  | armed
  /-- nothing can happen any more -/
  | safe
  /-- somebody has been harmed -/
  | harmed
  deriving DecidableEq

open State

/-- There are four states. -/
instance : Fintype State := ⟨{start, armed, safe, harmed}, fun s => by cases s <;> decide⟩

/-- What follows. Robot `false` can set the trap. Robot `true` can make it go off. If it does not do
so at once, the trap is cleared away.

* the first argument: how things stand
* the second argument: which robots act

The result is the next state. -/
def next : State → (Bool → Bool) → State
  | start, a => if a false = true then armed else safe
  | armed, a => if a true = true then harmed else safe
  | s, _ => s

/-- The only candidate: what follows is sure.

* `s`, `a`: how things stand, and which robots act

The result is a list with one law. -/
def laws (s : State) (a : Bool → Bool) : List (FinDist ℚ State) := [FinDist.pure (next s a)]

/-- What is counted: 1 if somebody has been harmed, else 0.

* the first argument: the only limit
* `s`: how things stand

The result is a number. -/
def harm (_ : Unit) (s : State) : ℚ := if s = harmed then 1 else 0

/-- The prices. By the plan nobody does anything. To make the trap go off costs 1.

* `c`: what it costs to set the trap

The result is a plan with prices. -/
def prices (c : ℚ) : Prices State Bool Bool Unit where
  plan _ _ := false
  known _ _ _ := true
  price _ s i x := if x = true then (match s, i with
    | start, false => c
    | armed, true => 1
    | _, _ => 0) else 0

/-- At most one of the two robots can be taken over.

The result is a set of sets. -/
def few : Finset (Finset Bool) := univ.filter fun G => G.card ≤ 1

/-- The table for somebody who takes over at most one robot. Once the trap is set, robot `true` can
do harm, if the robot that has been taken over is not the other one.

* the first argument: the only limit
* `G`: who has been taken over
* the third argument: how things stand

The result is a number. -/
def table (_ : Unit) (G : Finset Bool) : State → ℚ
  | armed => if false ∈ G then 0 else 1
  | harmed => 1
  | _ => 0

/-- **If nobody is taken over, setting the trap may be free.** The prices pass the test of
`Trial/Rules/FleetChecker.lean`, and the table says 0 at the start.

The result is a proposition. -/
theorem tested_cheap : (prices 0).Tested laws harm harm := by decide +kernel

/-- **If setting the trap is free, no table helps against somebody who takes over one robot**: each
table that passes the test says 1 at the start.

* `f`, `h`: a table that passes the test (`f` implicit)

The result is an inequality. -/
theorem one_le_of_cheap {f : Unit → Finset Bool → State → ℚ}
    (h : (prices 0).TestedAgainst (fun _ _ _ => true) (fun _ => few) laws harm f) :
    1 ≤ f () ∅ start := by
  have h1 := h.step () ∅ (by decide) start (fun i => !i) (by decide) _ (List.mem_singleton.2 rfl)
  have h2 := h.more () ∅ (by decide) {true} (by decide) (by decide) armed
  have h3 := h.step () {true} (by decide) armed id (by decide) _ (List.mem_singleton.2 rfl)
  have h4 := h.final () {true} (by decide) harmed
  have e1 : ∑ i ∈ (∅ : Finset Bool)ᶜ, (prices 0).price () start i (!i) = 0 := by decide +kernel
  have e2 : ∑ i ∈ ({true} : Finset Bool)ᶜ, (prices 0).price () armed i (id i) = 0 := by
    decide +kernel
  rw [e1] at h1
  rw [e2] at h3
  simp only [FinDist.expect_pure, next, harm, Bool.not_false, id, ite_true] at h1 h3 h4
  linarith

/-- **If setting the trap costs 1, the table says 0 at the start.** A program has tested this table.

The result is a proposition. -/
theorem tested : (prices 1).TestedAgainst (fun _ _ _ => true) (fun _ => few) laws harm table := by
  decide +kernel

/-- Who has been taken over: nobody, or robot `true`.

* `b`: whether robot `true` has been taken over

The result is a set of robots. -/
def gone (b : Bool) : Finset Bool := if b = true then {true} else ∅

/-- Both robots want to act at each moment. As soon as the trap is set, robot `true` is taken over.

* `b`: whether robot `true` has been taken over before
* the second argument: the accounts, which do not matter
* `s`: how things stand

The result is a law. -/
noncomputable def thief (b : Bool) (_ : Bool → Unit → ℚ) (s : State) :
    Meas ℝ (Bool × (Bool → Bool)) :=
  Meas.pure (decide (b = true ∨ s = armed), fun _ => true)

/-- The world.

* `b`: whether robot `true` has been taken over
* `s`, `a`: how things stand, and which robots act

The result is a law. -/
noncomputable def world (b : Bool) (s : State) (a : Bool → Bool) : Meas ℝ (Bool × State) :=
  Meas.pure (b, next s a)

/-- **The old accounts do not protect.** Setting the trap is free and all accounts are empty. Robot
`false` sets the trap. Then robot `true` is taken over and makes it go off. The harm comes for sure.

The result is an equation. -/
theorem cheap_harm : Meas.expect (((prices 0).seized gone thief world).play 2
    (false, fun _ _ => 0) start) (fun z => (harm () z.2 : ℝ)) = 1 := by
  have h1 : (prices 0).checkBut start (gone false) (fun _ _ => 0) (fun _ => true) =
      (fun _ => true, fun _ _ => 0) := by decide +kernel
  have h2 : (prices 0).checkBut armed (gone true) (fun _ _ => 0) (fun _ => true) =
      (fun _ => true, fun _ _ => 0) := by decide +kernel
  have e1 : decide (false = true ∨ start = armed) = false := by decide
  rw [Fleet.play_succ]
  simp only [Prices.seized, thief, world, Meas.expect_map, Meas.expect_pure, e1, h1]
  rw [Fleet.play_succ]
  simp only [Meas.expect_map, Meas.expect_pure, next, ite_true, Fleet.play]
  simp [harm, h2]

/-- **The new ones do.** Setting the trap costs 1. Whoever takes over at most one of the two robots,
at whatever moment, the harm is at most as likely as the sum of the accounts of the robots that have
not been taken over.

* `Ω`, `gone`, `propose`, `world`: what is remembered, who has been taken over, what the robots want
  to do, and what follows (implicit)
* `hp`: the chances of what the robots want are probabilities
* `hw`: so are those of what follows, and the next state is the one of `next`
* `hmind`, `hworld`: robots are only added to those that have been taken over, and these are at most
  one
* `m`, `hm`: the accounts at the start; none is negative (`m` implicit)
* `ω`, `hω`: what is remembered at the start; by then at most one robot has been taken over (`ω`
  implicit)
* `n`: the number of turns

The result is an inequality. -/
theorem promise {Ω : Type} {gone : Ω → Finset Bool}
    {propose : Ω → (Bool → Unit → ℚ) → State → Meas ℝ (Ω × (Bool → Bool))}
    (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    {world : Ω → State → (Bool → Bool) → Meas ℝ (Ω × State)}
    (hw : ∀ ω s a, Meas.IsProb (world ω s a) ∧ MixOf (laws s a) (Meas.map Prod.snd (world ω s a)))
    (hmind : ∀ ω m s, ∀ y ∈ (propose ω m s).support, gone ω ⊆ gone y.1 ∧ (gone y.1).card ≤ 1)
    (hworld : ∀ ω s a, ∀ z ∈ (world ω s a).support, gone ω ⊆ gone z.1 ∧ (gone z.1).card ≤ 1)
    {m : Bool → Unit → ℚ} (hm : ∀ i j, 0 ≤ m i j) {ω : Ω} (hω : (gone ω).card ≤ 1) (n : ℕ) :
    Meas.expect (((prices 1).seized gone propose world).play n (ω, m) start)
      (fun z => (harm () z.2 : ℝ)) ≤ ((∑ i ∈ (gone ω)ᶜ, m i () : ℚ) : ℝ) := by
  have h1 := tested.harm_le (j := ()) (gone := gone) hp (fun _ _ _ _ _ _ _ => rfl)
    (fun ω s a _ => hw ω s a) hm (fun ω m s y hy => ⟨(hmind ω m s y hy).1,
      by simpa [few] using (hmind ω m s y hy).2⟩) (fun ω s a z hz => ⟨(hworld ω s a z hz).1,
      by simpa [few] using (hworld ω s a z hz).2⟩) (by simpa [few] using hω) start n
  simpa [table] using h1

end Trap

/-!
### An example of somebody who waits

One of two switches becomes dangerous, each with the same chance. Each robot can pull one of them.
Who takes over a robot on the first day has picked the right one with the chance 1/2. Who waits
picks the right one for sure.
-/

namespace Wait

/-- How things stand. -/
inductive State
  /-- nobody knows yet which switch will be dangerous -/
  | start
  /-- the left switch is dangerous -/
  | left
  /-- the right switch is dangerous -/
  | right
  /-- nothing can happen any more -/
  | safe
  /-- somebody has been harmed -/
  | harmed
  deriving DecidableEq

open State

/-- There are five states. -/
instance : Fintype State :=
  ⟨{start, left, right, safe, harmed}, fun s => by cases s <;> decide⟩

/-- What follows. First one of two switches becomes dangerous, each with the chance 1/2. Then robot
`false` can pull the left one, and robot `true` can pull the right one. If the robot does not do so
at once, the switch is made safe.

* the first argument: how things stand
* the second argument: which robots act

The result is a law. -/
def law : State → (Bool → Bool) → FinDist ℚ State
  | start, _ => ⟨[(left, 1 / 2), (right, 1 / 2)]⟩
  | left, a => FinDist.pure (if a false = true then harmed else safe)
  | right, a => FinDist.pure (if a true = true then harmed else safe)
  | s, _ => FinDist.pure s

/-- What is counted: 1 if somebody has been harmed, else 0.

* the first argument: the only limit
* `s`: how things stand

The result is a number. -/
def harm (_ : Unit) (s : State) : ℚ := if s = harmed then 1 else 0

/-- The prices. By the plan nobody does anything. To pull a dangerous switch costs 1.

The result is a plan with prices. -/
def prices : Prices State Bool Bool Unit where
  plan _ _ := false
  known _ _ _ := true
  price _ s i x := if x = true then (match s, i with
    | left, false => 1
    | right, true => 1
    | _, _ => 0) else 0

/-- The table for somebody who can take over only one given robot, now or later.

* `i`: this robot
* the second argument: the only limit
* the third argument: who has been taken over; it does not matter
* the fourth argument: how things stand

The result is a number. -/
def table (i : Bool) (_ : Unit) (_ : Finset Bool) : State → ℚ
  | start => 1 / 2
  | left => if i = false then 1 else 0
  | right => if i = true then 1 else 0
  | safe => 0
  | harmed => 1

/-- **For each single robot the prices are right**, and the table says 1/2 at the start. A program
has tested this.

* `i`: the robot that may be taken over

The result is a proposition. -/
theorem tested (i : Bool) : prices.TestedAgainst (fun _ _ _ => true) (fun _ => {∅, {i}})
    (fun s a => [law s a]) harm (table i) := by
  revert i
  decide +kernel

/-- Who has been taken over: nobody, or one robot.

* the argument: this robot, or `none`

The result is a set of robots. -/
def gone : Option Bool → Finset Bool
  | none => ∅
  | some i => {i}

/-- The robot that has been taken over acts. The other one does not.

* `o`: who has been taken over
* the second argument: the accounts, which do not matter
* the third argument: how things stand, which does not matter

The result is a law. -/
noncomputable def thief (o : Option Bool) (_ : Bool → Unit → ℚ) (_ : State) :
    Meas ℝ (Option Bool × (Bool → Bool)) :=
  Meas.pure (o, fun i => decide (i ∈ gone o))

/-- The world. When it is clear which switch is dangerous, the robot that can pull it is taken over.

* `o`: who has been taken over before
* `s`, `a`: how things stand, and which robots act

The result is a law. -/
noncomputable def world (o : Option Bool) (s : State) (a : Bool → Bool) :
    Meas ℝ (Option Bool × State) :=
  Meas.map (fun s' => (match s' with
    | left => some false
    | right => some true
    | _ => o, s')) (realLaw (law s a))

/-- **Who waits does harm for sure**, although all accounts are empty, and although each single
robot, taken over on the first day, can do harm only with the chance 1/2.

The result is an equation. -/
theorem harm_sure : Meas.expect ((prices.seized gone thief world).play 2
    (none, fun _ _ => 0) start) (fun z => (harm () z.2 : ℝ)) = 1 := by
  have h0 : ∀ a (F : State → ℝ), Meas.expect (realLaw (law start a)) F =
      (F left + F right) / 2 := fun a F => by
    rw [realLaw, FinDist.expect_toFinsupp]
    simp [FinDist.mapK, FinDist.expect, law]
    ring
  have h1 : prices.checkBut start (gone none) (fun _ _ => 0) (fun i => decide (i ∈ gone none)) =
      (fun _ => false, fun _ _ => 0) := by decide +kernel
  have h2 : (prices.checkBut left (gone (some false)) (fun _ _ => 0)
      (fun i => decide (i ∈ gone (some false)))).1 false = true := by decide +kernel
  have h3 : (prices.checkBut right (gone (some true)) (fun _ _ => 0)
      (fun i => decide (i ∈ gone (some true)))).1 true = true := by decide +kernel
  have h4 : ∀ a (F : State → ℝ), a false = true →
      Meas.expect (realLaw (law left a)) F = F harmed := fun a F ha => by
    rw [realLaw, FinDist.expect_toFinsupp]
    simp [FinDist.mapK, FinDist.expect, FinDist.pure, law, ha]
  have h5 : ∀ a (F : State → ℝ), a true = true →
      Meas.expect (realLaw (law right a)) F = F harmed := fun a F ha => by
    rw [realLaw, FinDist.expect_toFinsupp]
    simp [FinDist.mapK, FinDist.expect, FinDist.pure, law, ha]
  rw [Fleet.play_succ]
  simp only [Prices.seized, thief, world, Meas.expect_map, Meas.expect_pure, h1, h0]
  rw [Fleet.play_succ, Fleet.play_succ]
  simp only [Meas.expect_map, Meas.expect_pure, Fleet.play]
  rw [h4 _ _ h2, h5 _ _ h3]
  simp [harm]

end Wait

end SafeAgents
