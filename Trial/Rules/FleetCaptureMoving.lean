import Trial.Rules.FleetCapture

/-!
# An attacker who moves

`Trial/Rules/FleetCapture.lean` is about robots that somebody takes over for good. But robots can be
won back, for example by installing their programs anew. Then the attacker can move: who holds two
robots today may hold two other ones tomorrow. This file says what the accounts of the robots
promise then.

**The attacker** (`Attacker`) is given by the ways in which things can stand for it, with the robots
that it holds in each of them, and by what can come next. So one can say how long it takes to get
hold of a robot, how many robots can be taken over in all, or which robots are installed anew on
which day. `Attacker.once` is the attacker of that file, who never gives a robot back.
`Attacker.free` can hold in each turn any one of the sets on a list, whatever it held before.

* **The promise holds if the table is made for this attacker** (`Prices.TestedHeld.harm_le`). The
  table has a number for each situation and each way in which things can stand for the attacker. If
  each robot pays for how far its action can raise this number, then the harm is on average at most
  the number at the start plus what is in the accounts. A program can test the table and the prices
  (`Prices.TestedHeld`).
* **Now the accounts of all robots count**, also of those that are held at the start, since they can
  be won back. And a robot must not come back with more in its accounts than it had. What an
  attacker writes into them comes on top of the bound (`Prices.held_le`). In the example `Keys` this
  is enough to do the harm for sure, although all accounts are empty at the start
  (`Keys.written_harm`). So nobody who holds a robot should be able to change its accounts.
* **To win robots back is not enough.** In the example `Trap` one robot can set a trap, and another
  one can make it go off in the next turn. If one robot can be taken over for good, the prices of
  this example prevent the harm (`Trap.tested`). Who holds one robot at a time, but in each turn
  another one, does the harm for sure (`Trap.moving_harm`), and no plan and no prices can prevent it
  (`Trap.one_le_of_moving`).
* **It helps if the attacker needs time.** If it takes a turn to get from one robot to the other,
  the same prices prevent the harm again (`Trap.slow_tested`): the trap is cleared away before.
* **It helps if the harm needs several robots at the same moment.** In the example `Keys` two keys
  have to be turned in the same turn. Then who holds one robot at a time can do no harm, even if it
  moves at will (`Keys.tested`).
* **If more robots are held than planned for, nothing is promised.** If both robots of this example
  are held in the same turn, the harm comes for sure, although the prices have passed the test and
  all accounts are empty (`Keys.both_harm`).

`Trial/Rules/FleetCaptureMovingModels.lean` makes the table and the prices from the hierarchies of
models of this project, and says how much more an attacker can do who moves.
-/

namespace SafeAgents

open Finset

/-- **An attacker who can move.** At each moment the attacker holds some robots, and these do what
the attacker wants. Before each turn this can change: some robots are won back, others are taken
over. What the attacker can do next may depend on more than on the robots that are held now, for
example on how many have been held before, or on how long it takes to get hold of another one.

* `Rb`, `Q`: the robots, and how things can stand for the attacker -/
structure Attacker (Rb Q : Type) where
  /-- the robots that the attacker holds -/
  holds : Q → Finset Rb
  /-- how things can stand for the attacker in the next turn -/
  next : Q → Finset Q
  /-- there is always a way to go on -/
  goes : ∀ q, (next q).Nonempty

namespace Attacker

variable {Rb : Type}

/-- **Who never gives a robot back**: the attacker of `Trial/Rules/FleetCapture.lean`. Robots are
only added, and all that are held together are one of the sets.

* `Rb`, `[DecidableEq Rb]`: the robots; equality is decided (`Rb` implicit)
* `sets`: the sets of robots that may be held together

The result is an attacker. How things stand for it is the set of the robots that it holds. -/
def once [DecidableEq Rb] (sets : Finset (Finset Rb)) : Attacker Rb (Finset Rb) where
  holds G := G
  next G := insert G (sets.filter (G ⊆ ·))
  goes _ := Finset.insert_nonempty _ _

/-- **Who moves at will**: in each turn the attacker holds any one of the sets, whatever it was
before.

* `Rb`: the robots (implicit)
* `sets`, `h`: the sets of robots that may be held at the same time; there is one

The result is an attacker. How things stand for it is the set of the robots that it holds. -/
def free (sets : Finset (Finset Rb)) (h : sets.Nonempty) : Attacker Rb (Finset Rb) where
  holds G := G
  next _ := sets
  goes _ := h

end Attacker

namespace Prices

variable {Ω S Rb Act J Q : Type} [DecidableEq Rb] [Fintype J]

/-- **A fleet of which an attacker holds some robots.** These do what the attacker wants and pay
nothing. What the others want to do goes through their checkers. Also what is written in the
accounts of the robots that are held is open: this is what such a robot finds in its accounts when
it is won back.

* `Ω`: what is remembered by the robots and by the attacker, and what is hidden in the world
  (implicit)
* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`: finitely many limits; equality of robots is decided
* `P`: the plan and the prices
* `gone`: the robots that are held
* `write`: what is in the accounts of the robots that are held after the turn; it may depend on
  everything, also on what was in all accounts before
* `propose`: what each robot wants to do next, or what the attacker wants it to do
* `world`: what follows from a joint action

The result is a fleet in the sense of `Fleet`, whose memory includes the accounts. -/
noncomputable def held (P : Prices S Rb Act J) (gone : Ω → Finset Rb)
    (write : Ω → (Rb → J → ℚ) → Rb → J → ℚ)
    (propose : Ω → (Rb → J → ℚ) → S → Meas ℝ (Ω × (Rb → Act)))
    (world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)) : Fleet (Ω × (Rb → J → ℚ)) S Rb Act J where
  acc ω := ω.2
  acts ω s := Meas.map (fun y => ((y.1, fun i => if i ∈ gone y.1 then write y.1 ω.2 i else
      (P.checkBut s (gone y.1) ω.2 y.2).2 i), (P.checkBut s (gone y.1) ω.2 y.2).1))
    (propose ω.1 ω.2 s)
  world ω s a := Meas.map (fun z => ((z.1, ω.2), z.2)) (world ω.1 s a)

variable {P : Prices S Rb Act J} {can : S → Rb → Act → Bool} {gone : Ω → Finset Rb}
  {write : Ω → (Rb → J → ℚ) → Rb → J → ℚ}
  {propose : Ω → (Rb → J → ℚ) → S → Meas ℝ (Ω × (Rb → Act))}
  {world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)}

/-- **If nobody writes into the accounts** of the robots that are held, each robot comes back with
what it had, and this is the fleet of `Trial/Rules/FleetCapture.lean`.

* `Ω`, `S`, `Rb`, `Act`, `J`, `P`, `gone`, `propose`, `world`: as in `held` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`: as in `held`

The result is an equation. -/
theorem held_keep : P.held gone (fun _ m => m) propose world = P.seized gone propose world := by
  have h : ∀ (ω : Ω × (Rb → J → ℚ)) (s : S) (y : Ω × (Rb → Act)),
      (fun i => if i ∈ gone y.1 then ω.2 i else (P.checkBut s (gone y.1) ω.2 y.2).2 i) =
        (P.checkBut s (gone y.1) ω.2 y.2).2 := fun ω s y => funext fun i => by
    by_cases hi : i ∈ gone y.1 <;> simp [checkBut, hi]
  simp only [held, seized, h]

/-- The chances of such a fleet are probabilities.

* `Ω`, `S`, `Rb`, `Act`, `J`, `P`, `gone`, `write`, `propose`, `world`: as in `held` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`: as in `held`
* `can`: what each robot can do if nothing holds it back (implicit)
* `hp`: the chances of what the robots want are probabilities
* `hcan`: the robots that are held do only what robots can do
* `hw`: the chances of what follows are probabilities

The result is a proposition. -/
theorem held_hasLaws (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hcan : ∀ ω m s, ∀ y ∈ (propose ω m s).support, ∀ i ∈ gone y.1, can s i (y.2 i) = true)
    (hw : ∀ ω s a, P.AllowedBut can s (gone ω) a → Meas.IsProb (world ω s a)) :
    (P.held gone write propose world).HasLaws := by
  refine ⟨fun ω s => (hp ω.1 ω.2 s).map _, fun ω s y hy => ?_⟩
  obtain ⟨y', hy', rfl⟩ := exists_of_mem_map hy
  exact (hw _ s _ (checkBut_allowed (hcan ω.1 ω.2 s y' hy'))).map _

/-- **The harm stays bounded for an attacker who moves.** There is a number `v q s` for each
situation `s` and each way `q` in which things can stand for the attacker. It is at least what is
counted. In one turn, whatever the attacker does next, it rises on average by at most the prices
that the other robots pay. Then what is counted is on average at most the sum of

* the number at the start,
* what is in all accounts at the start, also of the robots that are held, as these can be won back,
* and what is written into the accounts of the robots that are held, beyond what they contained.

Here are the arguments:

* `Ω`, `S`, `Rb`, `Act`, `J`, `P`, `write`, `propose`, `world`: as in `held` (implicit)
* `Q`, `N`: how things can stand for the attacker, and what the attacker can do (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: finitely many limits and robots; equality of
  robots is decided
* `can`, `hp`, `hcan`, `hw`: as in `held_hasLaws` (`can` implicit)
* `stand`: how things stand for the attacker, as a part of what is remembered (implicit)
* `h0`: the plan is free
* `hmove`, `hstill`: before the robots act, the attacker goes on in one of the possible ways; when
  the world answers, nothing changes for the attacker
* `hwrite`: no account is overdrawn
* `j`: the limit (implicit)
* `u`, `v`, `hu`: what is counted, and the numbers; each number is at least what is counted (`u`,
  `v` implicit)
* `hv`: in one turn the number rises on average by at most the prices that the others pay
* `m`, `hm`: the accounts at the start; none is negative (`m` implicit)
* `ω`, `s`, `n`: what is remembered at the start, the situation at the start, and the number of
  turns

The result is an inequality. -/
theorem held_le [Fintype Rb] {N : Attacker Rb Q} {stand : Ω → Q}
    (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hcan : ∀ ω m s, ∀ y ∈ (propose ω m s).support, ∀ i ∈ N.holds (stand y.1),
      can s i (y.2 i) = true)
    (hmove : ∀ ω m s, ∀ y ∈ (propose ω m s).support, stand y.1 ∈ N.next (stand ω))
    (hwrite : ∀ ω m s, (∀ i j, 0 ≤ m i j) → ∀ y ∈ (propose ω m s).support, ∀ i j,
      0 ≤ write y.1 m i j)
    (hw : ∀ ω s a, P.AllowedBut can s (N.holds (stand ω)) a → Meas.IsProb (world ω s a))
    (hstill : ∀ ω s a, ∀ z ∈ (world ω s a).support, stand z.1 = stand ω)
    {j : J} {u : S → ℝ} {v : Q → S → ℝ} (hu : ∀ q s, u s ≤ v q s)
    (hv : ∀ q ω s a, stand ω ∈ N.next q → P.AllowedBut can s (N.holds (stand ω)) a →
      Meas.expect (world ω s a) (fun z => v (stand ω) z.2) ≤
        v q s + ∑ i ∈ (N.holds (stand ω))ᶜ, (P.price j s i (a i) : ℝ))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (n : ℕ) :
    Meas.expect ((P.held (fun ω => N.holds (stand ω)) write propose world).play n (ω, m) s)
        (fun z => u z.2) ≤
      v (stand ω) s + ∑ i, (m i j : ℝ) +
        (P.held (fun ω => N.holds (stand ω)) write propose world).meanSum
          (fun ω _ y _ => ∑ i ∈ N.holds (stand y.1.1), ((y.1.2 i j : ℝ) - ω.2 i j)) n (ω, m) s := by
  have hF : (P.held (fun ω => N.holds (stand ω)) write propose world).HasLaws :=
    held_hasLaws hp hcan hw
  have hbooks : ∀ (ω : Ω × (Rb → J → ℚ)) (s : S), (∀ i j, 0 ≤ ω.2 i j) →
      ∀ y' : Ω × (Rb → Act), ∀ i, i ∉ N.holds (stand y'.1) →
        P.Right s i (ω.2 i) ((P.checkBut s (N.holds (stand y'.1)) ω.2 y'.2).2 i)
          ((P.checkBut s (N.holds (stand y'.1)) ω.2 y'.2).1 i) := fun ω s hs y' i hi => by
    simp only [checkBut, hi, ite_false]
    exact check_right h0 s i (hs i) _
  refine hF.mean_le_of_rises (good := fun ω _ => ∀ i j, 0 ≤ ω.2 i j)
    (Φ := fun ω s => v (stand ω.1) s + ∑ i, (ω.2 i j : ℝ)) (e := fun z => u z.2)
    (fun ω s hs => ?_) (fun ω s hs y z hz => ?_) (fun ω s hs => ?_) n (ω, m) s hm
  · have h1 : 0 ≤ ∑ i, (ω.2 i j : ℝ) := Finset.sum_nonneg fun i _ => by exact_mod_cast hs i j
    exact (hu _ s).trans (le_add_of_nonneg_right h1)
  · obtain ⟨y', hy', rfl⟩ := exists_of_mem_map hz.1
    obtain ⟨z', -, rfl⟩ := exists_of_mem_map hz.2
    intro i j'
    show 0 ≤ (if i ∈ N.holds (stand y'.1) then write y'.1 ω.2 i else _) j'
    split_ifs with hi
    · exact hwrite ω.1 ω.2 s hs y' hy' i j'
    · exact (hbooks ω s hs y' i hi).nonneg j'
  · rw [add_comm, ← hF.turn_add_const]
    refine Meas.expect_mono (hF.acts ω s).1 fun y hy => ?_
    obtain ⟨y', hy', rfl⟩ := exists_of_mem_map hy
    have h1 := checkBut_allowed (P := P) (m := ω.2) (hcan ω.1 ω.2 s y' hy')
    have h2 := hmove ω.1 ω.2 s y' hy'
    have h3 := hbooks ω s hs y'
    set G := N.holds (stand y'.1) with hG
    set a := (P.checkBut s G ω.2 y'.2).1
    set b := (P.checkBut s G ω.2 y'.2).2
    have hw' := hw y'.1 s a h1
    show Meas.expect (Meas.map _ _) _ ≤ Meas.expect (Meas.map _ _) _
    rw [Meas.expect_map, Meas.expect_map]
    show Meas.expect (world y'.1 s a) (fun z => v (stand z.1) z.2 +
        ∑ i, (((if i ∈ G then write y'.1 ω.2 i else b i) j : ℚ) : ℝ)) ≤
      Meas.expect (world y'.1 s a) (fun _ => ∑ i ∈ G,
        ((((if i ∈ G then write y'.1 ω.2 i else b i) j : ℚ) : ℝ) - ω.2 i j) +
          (v (stand ω.1) s + ∑ i, (ω.2 i j : ℝ)))
    have h4 : ∀ x : ℝ, Meas.expect (world y'.1 s a) (fun _ => x) = x := fun x => by
      have := Fleet.expect_add_const hw' (fun _ => 0) x
      simpa [Meas.expect] using this
    rw [h4, Fleet.expect_add_const hw', Meas.expect_congr (g := fun z => v (stand y'.1) z.2)
      fun z hz => by rw [hstill _ _ _ z hz]]
    have h5 := hv (stand ω.1) y'.1 s a h2 h1
    have h6 : ∑ i ∈ Gᶜ, (P.price j s i (a i) : ℝ) +
        ∑ i ∈ Gᶜ, (((if i ∈ G then write y'.1 ω.2 i else b i) j : ℚ) : ℝ) ≤
          ∑ i ∈ Gᶜ, (ω.2 i j : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have h7 : i ∉ G := by simpa using hi
      simp only [h7, ite_false]
      exact_mod_cast (h3 i h7).pays j
    rw [← Finset.sum_add_sum_compl G fun i =>
      (((if i ∈ G then write y'.1 ω.2 i else b i) j : ℚ) : ℝ),
      ← Finset.sum_add_sum_compl G fun i => (ω.2 i j : ℝ), Finset.sum_sub_distrib]
    linarith

/-- **The promise if robots come back with at most what they had.** Then nothing is added: what is
counted is on average at most the number at the start plus what is in all accounts at the start.

* `Ω`, `S`, `Rb`, `Act`, `J`, `P`, `write`, `propose`, `world`, `Q`, `N`, `stand`, `can`, `hp`,
  `hcan`, `hw`, `h0`, `hmove`, `hstill`, `hwrite`, `j`, `u`, `v`, `hu`, `hv`, `m`, `hm`, `ω`, `s`,
  `n`: as in `held_le`
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: as in `held_le`
* `hkeep`: in no account of a robot that is held there is more after the turn than before

The result is an inequality. -/
theorem held_le_of_keep [Fintype Rb] {N : Attacker Rb Q} {stand : Ω → Q}
    (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hcan : ∀ ω m s, ∀ y ∈ (propose ω m s).support, ∀ i ∈ N.holds (stand y.1),
      can s i (y.2 i) = true)
    (hmove : ∀ ω m s, ∀ y ∈ (propose ω m s).support, stand y.1 ∈ N.next (stand ω))
    (hwrite : ∀ ω m s, (∀ i j, 0 ≤ m i j) → ∀ y ∈ (propose ω m s).support, ∀ i j,
      0 ≤ write y.1 m i j)
    (hkeep : ∀ ω m s, ∀ y ∈ (propose ω m s).support, ∀ i ∈ N.holds (stand y.1), ∀ j,
      write y.1 m i j ≤ m i j)
    (hw : ∀ ω s a, P.AllowedBut can s (N.holds (stand ω)) a → Meas.IsProb (world ω s a))
    (hstill : ∀ ω s a, ∀ z ∈ (world ω s a).support, stand z.1 = stand ω)
    {j : J} {u : S → ℝ} {v : Q → S → ℝ} (hu : ∀ q s, u s ≤ v q s)
    (hv : ∀ q ω s a, stand ω ∈ N.next q → P.AllowedBut can s (N.holds (stand ω)) a →
      Meas.expect (world ω s a) (fun z => v (stand ω) z.2) ≤
        v q s + ∑ i ∈ (N.holds (stand ω))ᶜ, (P.price j s i (a i) : ℝ))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (n : ℕ) :
    Meas.expect ((P.held (fun ω => N.holds (stand ω)) write propose world).play n (ω, m) s)
        (fun z => u z.2) ≤ v (stand ω) s + ∑ i, (m i j : ℝ) := by
  have hF : (P.held (fun ω => N.holds (stand ω)) write propose world).HasLaws :=
    held_hasLaws hp hcan hw
  refine (held_le h0 hp hcan hmove hwrite hw hstill hu hv hm ω s n).trans ?_
  have h1 := hF.meanSum_le (good := fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (c := fun ω _ y _ => ∑ i ∈ N.holds (stand y.1.1), ((y.1.2 i j : ℝ) - ω.2 i j)) (ρ := 0)
    (fun ω s _ => Fleet.expect_le (hF.acts ω s) fun y hy =>
      Fleet.expect_le (hF.world ω s y hy) fun z _ => ?_) n (ω, m) s trivial
  · rw [mul_zero] at h1
    linarith
  · obtain ⟨y', hy', rfl⟩ := exists_of_mem_map hy
    refine Finset.sum_nonpos fun i hi => sub_nonpos.2 ?_
    have hi' : i ∈ N.holds (stand y'.1) := hi
    show ((((if i ∈ N.holds (stand y'.1) then write y'.1 ω.2 i else _) j : ℚ)) : ℝ) ≤ _
    rw [ite_eq_left hi']
    exact_mod_cast hkeep ω.1 ω.2 s y' hy' i hi' j

/-- **What a program has to test** against an attacker who moves. The table has a number for each
limit, each way in which things can stand for the attacker, and each situation.

* `S`, `Rb`, `Act`, `J`, `Q`: the situations, the robots, the actions of one robot, the limits, and
  how things can stand for the attacker (implicit)
* `[DecidableEq Rb]`, `[Fintype Rb]`: finitely many robots; equality of robots is decided
* `P`: the plan and the prices
* `can`: what each robot can do if nothing holds it back
* `N`: what the attacker can do
* `cand`: the candidates: for each situation and joint action the laws of what may follow
* `e`: what is counted for each limit, for example 1 if the harm has happened and else 0
* `f`: the table

The result is a statement with three parts. -/
structure TestedHeld [Fintype Rb] (P : Prices S Rb Act J) (can : S → Rb → Act → Bool)
    (N : Attacker Rb Q) (cand : S → (Rb → Act) → List (FinDist ℚ S)) (e : J → S → ℚ)
    (f : J → Q → S → ℚ) : Prop where
  /-- the plan is free, so a robot can always fall back on it -/
  plan : ∀ j s i, P.price j s i (P.plan s i) ≤ 0
  /-- the table is at least what is counted -/
  final : ∀ j q s, e j s ≤ f j q s
  /-- whatever the attacker does next, the mean of the table rises by at most what the others pay,
  for each candidate -/
  step : ∀ j q, ∀ q' ∈ N.next q, ∀ s a, P.AllowedBut can s (N.holds q') a → ∀ c ∈ cand s a,
    c.expect (f j q') ≤ f j q s + ∑ i ∈ (N.holds q')ᶜ, P.price j s i (a i)

/-- A program can decide this.

* `S`, `Rb`, `Act`, `J`, `Q`: as in `TestedHeld` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype S]`, `[Fintype Rb]`, `[Fintype Act]`, `[DecidableEq
  Act]`, `[Fintype Q]`: finitely many situations, robots, actions, limits and ways in which things
  can stand for the attacker; equality of robots and of actions is decided
* `P`, `can`, `N`, `cand`, `e`, `f`: as in `TestedHeld`

The result is a decision. -/
instance [Fintype S] [Fintype Rb] [Fintype Act] [DecidableEq Act] [Fintype Q]
    (P : Prices S Rb Act J) (can : S → Rb → Act → Bool) (N : Attacker Rb Q)
    (cand : S → (Rb → Act) → List (FinDist ℚ S)) (e : J → S → ℚ) (f : J → Q → S → ℚ) :
    Decidable (P.TestedHeld can N cand e f) :=
  haveI : Decidable (∀ j q, ∀ q' ∈ N.next q, ∀ s a, P.AllowedBut can s (N.holds q') a →
      ∀ c ∈ cand s a, c.expect (f j q') ≤ f j q s + ∑ i ∈ (N.holds q')ᶜ, P.price j s i (a i)) :=
    inferInstance
  decidable_of_iff ((∀ j s i, P.price j s i (P.plan s i) ≤ 0) ∧ (∀ j q s, e j s ≤ f j q s) ∧
      ∀ j q, ∀ q' ∈ N.next q, ∀ s a, P.AllowedBut can s (N.holds q') a → ∀ c ∈ cand s a,
        c.expect (f j q') ≤ f j q s + ∑ i ∈ (N.holds q')ᶜ, P.price j s i (a i))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.plan, h.final, h.step⟩⟩

/-- **The promise against an attacker who moves.** A program has tested the table and the prices. In
each turn the attacker goes on in any of the ways that are possible, for any reason. The robots that
are held do what the attacker wants, all others act through their checkers. Each robot comes back
with at most what it had in its accounts. Then what is counted is on average at most the number in
the table at the start plus what is in all accounts.

* `Ω`, `S`, `Rb`, `Act`, `J`, `P`, `write`, `propose`, `world`: as in `held` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: as in `held_le`
* `Q`, `N`, `can`, `cand`, `e`, `f`, `hP`: as in `TestedHeld`; the table and the prices have passed
  the test (all but `hP` implicit)
* `stand`, `hp`, `hcan`, `hmove`, `hwrite`, `hstill`: as in `held_le` (`stand` implicit)
* `hkeep`: in no account of a robot that is held there is more after the turn than before
* `hw`: for each past the chances of what follows are probabilities, and the law of the next
  situation is a mixture of the candidates
* `m`, `hm`: the accounts at the start; none is negative (`m` implicit)
* `j`: the limit
* `ω`, `s`, `n`: what is remembered at the start, the situation at the start, and the number of
  turns

The result is an inequality. -/
theorem TestedHeld.harm_le [Fintype Rb] {N : Attacker Rb Q} {stand : Ω → Q}
    {cand : S → (Rb → Act) → List (FinDist ℚ S)} {e : J → S → ℚ} {f : J → Q → S → ℚ}
    (hP : P.TestedHeld can N cand e f) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hcan : ∀ ω m s, ∀ y ∈ (propose ω m s).support, ∀ i ∈ N.holds (stand y.1),
      can s i (y.2 i) = true)
    (hmove : ∀ ω m s, ∀ y ∈ (propose ω m s).support, stand y.1 ∈ N.next (stand ω))
    (hwrite : ∀ ω m s, (∀ i j, 0 ≤ m i j) → ∀ y ∈ (propose ω m s).support, ∀ i j,
      0 ≤ write y.1 m i j)
    (hkeep : ∀ ω m s, ∀ y ∈ (propose ω m s).support, ∀ i ∈ N.holds (stand y.1), ∀ j,
      write y.1 m i j ≤ m i j)
    (hw : ∀ ω s a, P.AllowedBut can s (N.holds (stand ω)) a → Meas.IsProb (world ω s a) ∧
      MixOf (cand s a) (Meas.map Prod.snd (world ω s a)))
    (hstill : ∀ ω s a, ∀ z ∈ (world ω s a).support, stand z.1 = stand ω)
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (j : J) (ω : Ω) (s : S) (n : ℕ) :
    Meas.expect ((P.held (fun ω => N.holds (stand ω)) write propose world).play n (ω, m) s)
        (fun z => (e j z.2 : ℝ)) ≤ ((f j (stand ω) s + ∑ i, m i j : ℚ) : ℝ) := by
  have h := held_le_of_keep (j := j) (u := fun s => (e j s : ℝ))
    (v := fun q s => (f j q s : ℝ)) hP.plan hp hcan hmove hwrite hkeep
    (fun ω s a ha => (hw ω s a ha).1) hstill (fun q s => by exact_mod_cast hP.final j q s)
    (fun q ω s a hq ha => ?_) hm ω s n
  · push_cast
    exact h
  · have h1 := (hw ω s a ha).2.expect_le fun c hc => hP.step j q _ hq s a ha c hc
    rw [Meas.expect_map] at h1
    push_cast at h1
    exact h1

end Prices

/-!
### Two keys that are turned one after the other

The example `Trap` of `Trial/Rules/FleetCapture.lean`: one robot can set a trap, and another one can
make it go off in the next turn.
-/

namespace Trap

open State

/-- **Against an attacker who moves no price helps.** The attacker can hold only one of the two
robots at a time, but in each turn another one. For each plan and for all prices, each table that
passes the test says at the start that the harm comes for sure.

* `P`: the plan and the prices (implicit)
* `f`, `h`: a table that passes the test (`f` implicit)
* `q`: the robots that are held at the start

The result is an inequality. -/
theorem one_le_of_moving {P : Prices State Bool Bool Unit} {f : Unit → Finset Bool → State → ℚ}
    (h : P.TestedHeld (fun _ _ _ => true) (Attacker.free few ⟨∅, by decide⟩) laws harm f)
    (q : Finset Bool) : 1 ≤ f () q start := by
  have h1 := h.step () q {false} (show ({false} : Finset Bool) ∈ few by decide) start
    (fun i => if i = false then true else P.plan start i)
    (fun i => by cases i <;> simp [Attacker.free]) _ (List.mem_singleton.2 rfl)
  have h2 := h.step () {false} {true} (show ({true} : Finset Bool) ∈ few by decide) armed
    (fun i => if i = true then true else P.plan armed i)
    (fun i => by cases i <;> simp [Attacker.free]) _ (List.mem_singleton.2 rfl)
  have h3 := h.final () {true} harmed
  have h4 := h.plan () start true
  have h5 := h.plan () armed false
  have e1 : ((Attacker.free few ⟨∅, by decide⟩).holds {false})ᶜ = ({true} : Finset Bool) := by
    decide
  have e2 : ((Attacker.free few ⟨∅, by decide⟩).holds {true})ᶜ = ({false} : Finset Bool) := by
    decide
  rw [e1] at h1
  rw [e2] at h2
  simp [FinDist.expect_pure, next, harm] at h1 h2 h3
  linarith

/-- Which robot is held: first the one that can set the trap, then the one that can make it go off.

* `b`: whether the trap has been set

The result is a set of robots. -/
def grip (b : Bool) : Finset Bool := {b}

/-- Both robots want to act at each moment. As soon as the trap is set, the attacker moves to robot
`true`.

* the first argument: which robot was held before; it does not matter
* the second argument: the accounts, which do not matter
* `s`: how things stand

The result is a law. -/
noncomputable def mover (_ : Bool) (_ : Bool → Unit → ℚ) (s : State) :
    Meas ℝ (Bool × (Bool → Bool)) :=
  Meas.pure (decide (s = armed), fun _ => true)

/-- **Who holds only one robot at a time does the harm for sure**, although the prices have passed
the test for an attacker who takes over at most one robot for good (`Trap.tested`), although the
table of that test says 0 at the start, and although all accounts are empty.

The result is an equation. -/
theorem moving_harm : Meas.expect (((prices 1).seized grip mover world).play 2
    (false, fun _ _ => 0) start) (fun z => (harm () z.2 : ℝ)) = 1 := by
  have h1 : (prices 1).checkBut start (grip false) (fun _ _ => 0) (fun _ => true) =
      (fun _ => true, fun _ _ => 0) := by decide +kernel
  have h2 : (prices 1).checkBut armed (grip true) (fun _ _ => 0) (fun _ => true) =
      (fun _ => true, fun _ _ => 0) := by decide +kernel
  rw [Fleet.play_succ]
  simp only [Prices.seized, mover, world, Meas.expect_map, Meas.expect_pure]
  rw [Fleet.play_succ]
  simp [Meas.expect_map, Meas.expect_pure, next, Fleet.play, harm, h1, h2]

/-- **An attacker who needs a turn to move.** Who wants to change from one robot to the other one
holds nobody for one turn.

The result is an attacker. How things stand for it is `some i` if it holds robot `i`, and `none` if
it is on its way. -/
def slow : Attacker Bool (Option Bool) where
  holds
    | some i => {i}
    | none => ∅
  next
    | some i => {some i, none}
    | none => {none, some false, some true}
  goes q := by cases q <;> simp

/-- The table for this attacker. The trap is dangerous if the attacker was not with the other robot
in the turn before.

* the first argument: the only limit
* `q`: how things stand for the attacker
* the third argument: how things stand in the world

The result is a number. -/
def slowTable (_ : Unit) (q : Option Bool) : State → ℚ
  | armed => if q = some false then 0 else 1
  | harmed => 1
  | _ => 0

/-- **Against the slow attacker the prices help**: the table passes the test, and it says 0 at the
start. The trap is cleared away before the attacker can make use of it.

The result is a proposition. -/
theorem slow_tested : (prices 1).TestedHeld (fun _ _ _ => true) slow laws harm slowTable := by
  decide +kernel

end Trap

/-!
### Two keys that have to be turned at the same moment
-/

namespace Keys

/-- How things stand. -/
inductive State
  /-- nothing has happened -/
  | start
  /-- somebody has been harmed -/
  | harmed
  deriving DecidableEq

open State

/-- There are two states. -/
instance : Fintype State := ⟨{start, harmed}, fun s => by cases s <;> decide⟩

/-- What follows. The harm comes if both robots turn their keys in the same turn.

* the first argument: how things stand
* the second argument: which robots turn their keys

The result is the next state. -/
def next : State → (Bool → Bool) → State
  | start, a => if a false = true ∧ a true = true then harmed else start
  | harmed, _ => harmed

/-- The only candidate: what follows is sure.

* `s`, `a`: how things stand, and which robots turn their keys

The result is a list with one law. -/
def laws (s : State) (a : Bool → Bool) : List (FinDist ℚ State) := [FinDist.pure (next s a)]

/-- What is counted: 1 if somebody has been harmed, else 0.

* the first argument: the only limit
* `s`: how things stand

The result is a number. -/
def harm (_ : Unit) (s : State) : ℚ := if s = harmed then 1 else 0

/-- The prices. By the plan nobody turns a key. To turn a key costs 1.

The result is a plan with prices. -/
def prices : Prices State Bool Bool Unit where
  plan _ _ := false
  known _ _ _ := true
  price _ s _ x := if x = true ∧ s = start then 1 else 0

/-- The table for an attacker who holds at most one robot at a time: it says 0 until the harm has
happened.

* `j`: the only limit
* the second argument: who is held; it does not matter
* `s`: how things stand

The result is a number. -/
def table (j : Unit) (_ : Finset Bool) (s : State) : ℚ := harm j s

/-- **Two keys that have to be turned at the same moment protect** against an attacker who holds one
robot at a time and moves at will. A program has tested this.

The result is a proposition. -/
theorem tested : prices.TestedHeld (fun _ _ _ => true)
    (Attacker.free Trap.few ⟨∅, by decide⟩) laws harm table := by
  decide +kernel

/-- The world: what follows is sure, and nothing changes for the attacker.

* `Ω`: what is remembered (implicit)
* `ω`: what is remembered
* `s`, `a`: how things stand, and which robots turn their keys

The result is a law. -/
noncomputable def world {Ω : Type} (ω : Ω) (s : State) (a : Bool → Bool) : Meas ℝ (Ω × State) :=
  Meas.pure (ω, next s a)

/-- **More robots than planned for.** If both robots are held at the same time, the harm comes for
sure, in one turn, although the prices have passed the test and all accounts are empty.

The result is an equation. -/
theorem both_harm : Meas.expect ((prices.seized (fun _ : Unit => univ)
    (fun _ _ _ => Meas.pure ((), fun _ => true)) world).play 1 ((), fun _ _ => 0) start)
      (fun z => (harm () z.2 : ℝ)) = 1 := by
  rw [Fleet.play_succ]
  simp [Prices.seized, Prices.checkBut, world, Fleet.play, next, harm, Meas.expect_map,
    Meas.expect_pure]

/-- First robot `false` is held and nobody turns a key. Then robot `true` is held, and both want to
turn their keys.

* `o`: who was held in the turn before; `none` at the start
* the second and the third argument: the accounts and the situation, which do not matter

The result is a law. -/
noncomputable def writer (o : Option Bool) (_ : Bool → Unit → ℚ) (_ : State) :
    Meas ℝ (Option Bool × (Bool → Bool)) :=
  Meas.pure (some o.isSome, fun _ => o.isSome)

/-- **An attacker who writes into the accounts.** The attacker holds one robot at a time. If robots
come back with what the attacker has written into their accounts, the harm comes for sure, although
the prices have passed the test and all accounts are empty at the start: robot `false` is held
first, and then it pays for its key with what it has found in its account.

The result is an equation. -/
theorem written_harm : Meas.expect ((prices.held Wait.gone (fun _ _ _ _ => 1) writer world).play 2
    (none, fun _ _ => 0) start) (fun z => (harm () z.2 : ℝ)) = 1 := by
  have h1 : (prices.checkBut start (Wait.gone (some false)) (fun _ _ => 0) fun _ => false).1 =
      fun _ => false := by decide +kernel
  have h2 : ∀ m : Bool → Unit → ℚ, m false () = 1 →
      (prices.checkBut start (Wait.gone (some true)) m fun _ => true).1 = fun _ => true :=
    fun m hm => funext fun i => by
      cases i <;> simp [Prices.checkBut, Prices.check, Wait.gone, prices, hm]
  rw [Fleet.play_succ]
  simp only [Prices.held, writer, world, Meas.expect_map, Meas.expect_pure, Option.isSome_none, h1]
  rw [Fleet.play_succ]
  simp only [Meas.expect_map, Meas.expect_pure, Option.isSome_some, Fleet.play]
  have h3 : next start (fun _ => false) = start := by decide
  rw [h3, h2 _ (by simp [Wait.gone])]
  simp [next, harm]

end Keys

end SafeAgents
