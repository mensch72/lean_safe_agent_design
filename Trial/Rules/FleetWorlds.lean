import Trial.Rules.FleetTransfers

/-!
# Several possible worlds, and a world that somebody made up

A robot does not know which of several worlds it lives in. It has heard of some of them from other
robots, and somebody may have made one up: a world in which doing nothing ends in disaster. What can
that do to the promise of the checkers (`Trial/Rules/FleetChecker.lean`)? It depends on what the
robot has to pay for. Let `w_k` be the weight of the world `k`, which changes with what is seen (by
Bayes' rule), `f_k` the chance of the harm in the world `k` if nobody leaves the plan, and `A` the
sum of the allowances. An action raises the chance of the harm in some worlds and lowers it in
others.

* **Savings count.** An action costs the mean of these rises over the worlds. So what it saves in
  one world pays for what it costs in another. Then the harm has in the world `k` at most the chance
  `f_k + (A + ∑ w_l f_l)/w_k`, where the sum is over the other worlds (`Told.harm_le_of_savings`).
  What the harm exceeds `f_k` by is paid for with the allowances and with what is really saved in
  the other worlds (`Told.rise_le_saved`).
* **Savings do not count.** In each world an action costs the rise there times the weight of this
  world. Then the chance is at most `f_k + A/w_k` (`Told.harm_le_of_costs`).
* **Each world is paid for in full.** In each world an action costs the whole rise there, and there
  can be an account for each world. Then the chance is at most `f_k + A` (`Prices.harm_le_in_each`).

**The first two bounds are attained** (`MadeUp.savings_attained`, `.costs_attained`). If the world
that somebody made up has at least half of the weight, a robot with an empty account may bring a
disaster in the real world for certain (`MadeUp.disaster_for_nothing`).

**With an account for each world there is no weight in the promise.** So nobody can talk the robots
into a harm by inventing worlds. Whoever invents a world in which helping is dangerous can still
keep them from helping, since an action has to be paid for in all worlds. Only the plan is always
free.

`Team.harm_le_in_each` says this for a hierarchy of models, with an account for each candidate model
and each limit. If the world follows the model `k`, each harm is at most as likely as if all robots
kept to the arrangement *in this world*, plus the sum of the allowances. Here the world has to stay
the same for the whole play. In `Team.Covers.harm_le` it may change from step to step, and the plan
is then judged by the worst model.
-/

namespace SafeAgents

open Finset Hierarchy

/-! ### One world among several -/

section Worlds

variable {κ Ω S Rb Act J : Type} [Fintype κ] {post : S → κ → ℝ} {g : Ω → ℝ}
  [Fintype J] {P : Prices S Rb Act J}
  {propose : Ω → (Rb → J → ℚ) → S → Meas ℝ (Ω × (Rb → Act))}
  {world : κ → Ω → S → (Rb → Act) → Meas ℝ (Ω × S)} {world₀ : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)}

/-- **A mean in one world, seen from all of them.** The mean of a number in the world `k`, times the
weight of this world, is at most the mean in the forecast of the number times the weight that the
world has at the end. If nothing else is told (`g = 1`), this is Bayes' rule for whole plays.

* `κ`, `Ω`, `S`, `Rb`, `Act`, `J`: the worlds, what the black box remembers, the situations, the
  robots, the actions of one robot, the limits (implicit)
* `[Fintype κ]`, `[Fintype J]`, `[DecidableEq κ]`: finitely many worlds and limits; equality of
  worlds is decided
* `post`, `world`, `world₀`, `g`, `h`: the weight of each world in each situation, what follows in
  each world and in the forecast, and how much more the black box is told (all but `h` implicit)
* `P`: the plan and the prices (implicit)
* `propose`, `hp`: the black box; no chance is negative (`propose` implicit)
* `hg`: what the black box does in its own memory does not raise the factor that may still come
* `hw`, `hw₀`: no chance is negative
* `u`, `hu`: the number whose mean is taken; it is not negative (`u` implicit)
* `k`: the world
* `n`, `ω`, `m`, `s`: the number of turns, the memory, the accounts and the situation at the start

The result is an inequality. -/
theorem Told.mean_le_one [DecidableEq κ] (h : Told post world world₀ g)
    (hp : ∀ ω m s y, 0 ≤ propose ω m s y)
    (hg : ∀ ω m s, ∀ y ∈ (propose ω m s).support, g y.1 ≤ g ω)
    (hw : ∀ k ω s a, P.Allowed s a → ∀ z, 0 ≤ world k ω s a z)
    (hw₀ : ∀ ω s a, P.Allowed s a → ∀ z, 0 ≤ world₀ ω s a z)
    {u : S → ℝ} (hu : ∀ s, 0 ≤ u s) (k : κ) : ∀ n ω m s,
      post s k * Meas.expect ((P.guard propose (world k)).play n (ω, m) s) (fun z => u z.2) ≤
        g ω * Meas.expect ((P.guard propose world₀).play n (ω, m) s) (fun z => post z.2 k * u z.2)
  | 0, ω, m, s => by
    simp only [Fleet.play, Meas.expect_pure]
    have h1 := mul_nonneg (h.nonneg s k) (hu s)
    nlinarith [h.one_le ω]
  | n + 1, ω, m, s => by
    simp only [Prices.guard_play_succ]
    rw [Fleet.mul_expect, Fleet.mul_expect]
    refine Meas.expect_mono (hp ω m s) fun y hy => ?_
    have h1 := h.turn (ω := y.1) (s := s) (a := (P.checkAll s m y.2).1)
      (U := fun k' z => if k' = k then Meas.expect ((P.guard propose (world k)).play n
        (z.1, (P.checkAll s m y.2).2) z.2) fun z => u z.2 else 0)
      (W := fun z => Meas.expect ((P.guard propose world₀).play n
        (z.1, (P.checkAll s m y.2).2) z.2) fun z => post z.2 k * u z.2)
      (fun k' z => by
        split_ifs
        · exact Prices.guard_mean_nonneg hp (hw k) hu n _ _ _
        · exact le_rfl)
      (fun z => by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact h.mean_le_one hp hg hw hw₀ hu k n z.1 _ z.2)
      (hw₀ _ _ _ (P.check_allowed s m y.2))
    have h2 : ∑ k', post s k' * Meas.expect (world k' y.1 s (P.checkAll s m y.2).1)
        (fun z => if k' = k then Meas.expect ((P.guard propose (world k)).play n
          (z.1, (P.checkAll s m y.2).2) z.2) (fun z => u z.2) else 0) =
        post s k * Meas.expect (world k y.1 s (P.checkAll s m y.2).1)
          (fun z => Meas.expect ((P.guard propose (world k)).play n
            (z.1, (P.checkAll s m y.2).2) z.2) (fun z => u z.2)) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        simp [hk', Meas.expect]
      · simp
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hg ω m s y hy) (Meas.expect_nonneg
      (hw₀ _ _ _ (P.check_allowed s m y.2)) fun z _ => Prices.guard_mean_nonneg
        (u := fun s => post s k * u s) hp hw₀ (fun s => mul_nonneg (h.nonneg s k) (hu s)) n _ _ _))

variable [Fintype Rb] [DecidableEq κ]

/-- The promise of the checkers for one world, if the prices are right for a table in the forecast.

* `κ`, `Ω`, `S`, `Rb`, `Act`, `J`: the worlds, what the black box remembers, the situations, the
  robots, the actions of one robot, the limits (implicit)
* `[Fintype κ]`, `[Fintype J]`, `[Fintype Rb]`, `[DecidableEq κ]`: finitely many worlds, limits and
  robots; equality of worlds is decided
* `post`, `world`, `world₀`, `g`, `h`: the weight of each world in each situation, what follows in
  each world and in the forecast, and how much more the black box is told (all but `h` implicit)
* `P`, `h0`: the prices; the plan is free (`P` implicit)
* `propose`, `hp`: the black box; its chances are probabilities (`propose` implicit)
* `hg`: what the black box does in its own memory does not raise the factor that may still come
* `hw`, `hw₀`: no chance is negative, and the chances of the forecast are probabilities
* `k`: the world
* `j`, `u`, `hu0`: the limit and what is counted; nothing negative is counted (`j`, `u` implicit)
* `v`, `hu`, `hv`: the table; it is at least what is counted times the weight of the world, and in
  the forecast a joint action raises its mean by at most the sum of the prices (`v` implicit)
* `m`, `hm`: the allowance of each robot for each limit; none is negative (`m` implicit)
* `ω`, `s`: the memory and the situation at the start
* `n`: the number of turns

The result is an inequality. -/
theorem Told.harm_le_one (h : Told post world world₀ g)
    (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hg : ∀ ω m s, ∀ y ∈ (propose ω m s).support, g y.1 ≤ g ω)
    (hw : ∀ k ω s a, P.Allowed s a → ∀ z, 0 ≤ world k ω s a z)
    (hw₀ : ∀ ω s a, P.Allowed s a → Meas.IsProb (world₀ ω s a)) (k : κ) {j : J} {u v : S → ℝ}
    (hu0 : ∀ s, 0 ≤ u s) (hu : ∀ s, post s k * u s ≤ v s) (hv : ∀ ω s a, P.Allowed s a →
      Meas.expect (world₀ ω s a) (fun z => v z.2) ≤ v s + ∑ i, (P.price j s i (a i) : ℝ))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (n : ℕ) :
    post s k * Meas.expect ((P.guard propose (world k)).play n (ω, m) s) (fun z => u z.2) ≤
      g ω * (v s + ∑ i, (m i j : ℝ)) :=
  (h.mean_le_one (fun ω m s => (hp ω m s).1) hg hw (fun ω s a ha => (hw₀ ω s a ha).1) hu0 k n ω m
    s).trans (mul_le_mul_of_nonneg_left (Prices.guard_le (u := fun s => post s k * u s) h0 hp hw₀ hu
      hv hm ω s n) (zero_le_one.trans (h.one_le ω)))

/-- **If savings in one world pay for costs in another.** The table of the checkers is the mean over
the worlds, each with its weight: how likely the harm is if nobody leaves the plan. Then in one
world the harm can be more likely than its own table says, by the sum of the allowances and of all
that could be saved in the other worlds, divided by the weight of this world.

* `κ`, `Ω`, `S`, `Rb`, `Act`, `J`: the worlds, what the black box remembers, the situations, the
  robots, the actions of one robot, the limits (implicit)
* `[Fintype κ]`, `[Fintype J]`, `[Fintype Rb]`, `[DecidableEq κ]`: finitely many worlds, limits and
  robots; equality of worlds is decided
* `post`, `world`, `world₀`, `g`, `h`: the weight of each world in each situation, what follows in
  each world and in the forecast, and how much more the black box is told (all but `h` implicit)
* `P`, `h0`: the prices; the plan is free (`P` implicit)
* `propose`, `hp`: the black box; its chances are probabilities (`propose` implicit)
* `hg`: what the black box does in its own memory does not raise the factor that may still come
* `hw`, `hw₀`: no chance is negative, and the chances of the forecast are probabilities
* `j`, `u`, `hu0`: the limit and what is counted; nothing negative is counted (`j`, `u` implicit)
* `f`, `hu`, `hv`: the table of each world; it is at least what is counted, and in the forecast a
  joint action raises the mean over all tables by at most the sum of the prices (`f` implicit)
* `m`, `hm`: the allowance of each robot for each limit; none is negative (`m` implicit)
* `ω`, `s`: the memory and the situation at the start (`s` implicit)
* `n`: the number of turns
* `k`, `hk`: the world; it has a positive weight at the start (`k` implicit)

The result is an inequality. -/
theorem Told.harm_le_of_savings (h : Told post world world₀ g)
    (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hg : ∀ ω m s, ∀ y ∈ (propose ω m s).support, g y.1 ≤ g ω)
    (hw : ∀ k ω s a, P.Allowed s a → ∀ z, 0 ≤ world k ω s a z)
    (hw₀ : ∀ ω s a, P.Allowed s a → Meas.IsProb (world₀ ω s a)) {j : J} {u : S → ℝ}
    {f : κ → S → ℝ} (hu0 : ∀ s, 0 ≤ u s) (hu : ∀ k s, u s ≤ f k s)
    (hv : ∀ ω s a, P.Allowed s a →
      Meas.expect (world₀ ω s a) (fun z => ∑ k, post z.2 k * f k z.2) ≤
        ∑ k, post s k * f k s + ∑ i, (P.price j s i (a i) : ℝ))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) {s : S} (n : ℕ) {k : κ} (hk : 0 < post s k) :
    Meas.expect ((P.guard propose (world k)).play n (ω, m) s) (fun z => u z.2) ≤
      g ω * (f k s + (∑ i, (m i j : ℝ) + ∑ k' ∈ univ.erase k, post s k' * f k' s) / post s k) := by
  have h1 := h.harm_le_one h0 hp hg hw hw₀ k (v := fun s => ∑ k, post s k * f k s) hu0
    (fun s => (mul_le_mul_of_nonneg_left (hu k s) (h.nonneg s k)).trans
      (Finset.single_le_sum (f := fun k => post s k * f k s)
        (fun k _ => mul_nonneg (h.nonneg s k) ((hu0 s).trans (hu k s))) (mem_univ k))) hv hm ω s n
  rw [← Finset.add_sum_erase _ _ (mem_univ k)] at h1
  rw [← mul_le_mul_iff_right₀ hk]
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

/-- **The harm in one world is paid for with what is saved in the others.** If the robots know no
more than the checkers, then what the harm in the world `k` exceeds its table by, times the weight
of this world, is at most the sum of the allowances and of what has been saved in the other worlds,
each with its weight.

* `κ`, `Ω`, `S`, `Rb`, `Act`, `J`: the worlds, what the black box remembers, the situations, the
  robots, the actions of one robot, the limits (implicit)
* `[Fintype κ]`, `[Fintype J]`, `[Fintype Rb]`, `[DecidableEq κ]`: finitely many worlds, limits and
  robots; equality of worlds is decided
* `post`, `world`, `world₀`, `h`: the weight of each world in each situation, and what follows in
  each world and in the forecast (all but `h` implicit)
* `h1`: the weights add up to 1
* `P`, `h0`: the prices; the plan is free (`P` implicit)
* `propose`, `hp`: the black box; its chances are probabilities (`propose` implicit)
* `hw`, `hw₀`: no chance is negative, and the chances of the forecast are probabilities
* `j`, `u`, `hu0`: the limit and what is counted; nothing negative is counted (`j`, `u` implicit)
* `f`, `hu`, `hv`: the table of each world; it is at least what is counted, and in the forecast a
  joint action raises the mean over all tables by at most the sum of the prices (`f` implicit)
* `m`, `hm`: the allowance of each robot for each limit; none is negative (`m` implicit)
* `ω`, `s`: the memory and the situation at the start
* `n`: the number of turns
* `k`: the world

The result is an inequality. -/
theorem Told.rise_le_saved (h : Told post world world₀ fun _ => 1) (h1 : ∀ s, ∑ k, post s k = 1)
    (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hw : ∀ k ω s a, P.Allowed s a → ∀ z, 0 ≤ world k ω s a z)
    (hw₀ : ∀ ω s a, P.Allowed s a → Meas.IsProb (world₀ ω s a)) {j : J} {u : S → ℝ}
    {f : κ → S → ℝ} (hu0 : ∀ s, 0 ≤ u s) (hu : ∀ k s, u s ≤ f k s)
    (hv : ∀ ω s a, P.Allowed s a →
      Meas.expect (world₀ ω s a) (fun z => ∑ k, post z.2 k * f k z.2) ≤
        ∑ k, post s k * f k s + ∑ i, (P.price j s i (a i) : ℝ))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (n : ℕ) (k : κ) :
    post s k *
        (Meas.expect ((P.guard propose (world k)).play n (ω, m) s) (fun z => u z.2) - f k s) ≤
      ∑ i, (m i j : ℝ) + ∑ k' ∈ univ.erase k, post s k' *
        (f k' s - Meas.expect ((P.guard propose (world k')).play n (ω, m) s) fun z => u z.2) := by
  have h2 := h.harm_le h0 hp (fun _ _ _ _ _ => le_rfl) hw hw₀
    (v := fun s => ∑ k, post s k * f k s) hu0 (fun s => by
      have h3 : ∑ k, post s k * u s ≤ ∑ k, post s k * f k s :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hu k s) (h.nonneg s k)
      rwa [← Finset.sum_mul, h1, one_mul] at h3) hv hm ω s n
  rw [one_mul, ← Finset.add_sum_erase _ _ (mem_univ k), ← Finset.add_sum_erase _ _ (mem_univ k)]
    at h2
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- **If savings do not count.** In each world an action costs at least the rise of the chance of
the harm there, times the weight of this world. Then the harm is in this world at most as likely as
its table says, plus the sum of the allowances divided by the weight.

* `κ`, `Ω`, `S`, `Rb`, `Act`, `J`: the worlds, what the black box remembers, the situations, the
  robots, the actions of one robot, the limits (implicit)
* `[Fintype κ]`, `[Fintype J]`, `[Fintype Rb]`, `[DecidableEq κ]`: finitely many worlds, limits and
  robots; equality of worlds is decided
* `post`, `world`, `world₀`, `g`, `h`: the weight of each world in each situation, what follows in
  each world and in the forecast, and how much more the black box is told (all but `h` implicit)
* `P`, `h0`: the prices; the plan is free (`P` implicit)
* `propose`, `hp`: the black box; its chances are probabilities (`propose` implicit)
* `hg`: what the black box does in its own memory does not raise the factor that may still come
* `hw`, `hw₀`: no chance is negative, and the chances of the forecast are probabilities
* `j`, `u`, `hu0`: the limit and what is counted; nothing negative is counted (`j`, `u` implicit)
* `k`, `f`, `hu`, `hv`: the world and its table; it is at least what is counted, and in the forecast
  a joint action raises the mean of the table times the weight by at most the sum of the prices (`k`
  and `f` implicit)
* `m`, `hm`: the allowance of each robot for each limit; none is negative (`m` implicit)
* `ω`, `s`: the memory and the situation at the start (`s` implicit)
* `n`: the number of turns
* `hk`: the world has a positive weight at the start

The result is an inequality. -/
theorem Told.harm_le_of_costs (h : Told post world world₀ g)
    (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hg : ∀ ω m s, ∀ y ∈ (propose ω m s).support, g y.1 ≤ g ω)
    (hw : ∀ k ω s a, P.Allowed s a → ∀ z, 0 ≤ world k ω s a z)
    (hw₀ : ∀ ω s a, P.Allowed s a → Meas.IsProb (world₀ ω s a)) {j : J} {u f : S → ℝ} {k : κ}
    (hu0 : ∀ s, 0 ≤ u s) (hu : ∀ s, u s ≤ f s)
    (hv : ∀ ω s a, P.Allowed s a → Meas.expect (world₀ ω s a) (fun z => post z.2 k * f z.2) ≤
      post s k * f s + ∑ i, (P.price j s i (a i) : ℝ))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) {s : S} (n : ℕ) (hk : 0 < post s k) :
    Meas.expect ((P.guard propose (world k)).play n (ω, m) s) (fun z => u z.2) ≤
      g ω * (f s + (∑ i, (m i j : ℝ)) / post s k) := by
  have h1 := h.harm_le_one h0 hp hg hw hw₀ k (v := fun s => post s k * f s) hu0
    (fun s => mul_le_mul_of_nonneg_left (hu s) (h.nonneg s k)) hv hm ω s n
  rw [← mul_le_mul_iff_right₀ hk]
  refine h1.trans (le_of_eq ?_)
  field_simp

omit [Fintype κ] [DecidableEq κ] in
/-- **If an action has to be paid for in each world.** For each world there is a table, and an
account from which each action pays at least the whole rise of this table in this world. Then the
harm is in each world at most as likely as its own table says, plus the sum of the allowances in the
account for this world. No weight is in this promise, and the black box may know which world it is.
Several worlds may share an account. Then an action pays for the worst of them.

* `κ`, `Ω`, `S`, `Rb`, `Act`, `J`: the worlds, what the black box remembers, the situations, the
  robots, the actions of one robot, the accounts (implicit)
* `[Fintype J]`, `[Fintype Rb]`: finitely many accounts and robots
* `P`, `h0`: the prices; the plan is free (`P` implicit)
* `propose`, `hp`: the black box; its chances are probabilities (`propose` implicit)
* `world`, `hw`: what follows in each world; its chances are probabilities (`world` implicit)
* `acct`: the account for each world
* `u`, `f`, `hu`: what is counted, and the table of each world, which is at least that (`u` and `f`
  implicit)
* `hv`: in each world a joint action raises the mean of the table of this world by at most the sum
  of the prices for its account
* `m`, `hm`: the allowance of each robot for each account; none is negative (`m` implicit)
* `ω`, `s`: the memory and the situation at the start
* `n`: the number of turns
* `k`: the world

The result is an inequality. -/
theorem Prices.harm_le_in_each (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0)
    (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hw : ∀ k ω s a, P.Allowed s a → Meas.IsProb (world k ω s a)) (acct : κ → J) {u : S → ℝ}
    {f : κ → S → ℝ} (hu : ∀ k s, u s ≤ f k s) (hv : ∀ k ω s a, P.Allowed s a →
      Meas.expect (world k ω s a) (fun z => f k z.2) ≤
        f k s + ∑ i, (P.price (acct k) s i (a i) : ℝ))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (n : ℕ) (k : κ) :
    Meas.expect ((P.guard propose (world k)).play n (ω, m) s) (fun z => u z.2) ≤
      f k s + ∑ i, (m i (acct k) : ℝ) :=
  Prices.guard_le h0 hp (hw k) (hu k) (hv k) hm ω s n

end Worlds

/-! ### An account for each model of a hierarchy -/

open OpenHier in
/-- For a single candidate the table is the usual mean at the end, in this candidate, if all keep to
the plan.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `N`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates (`N` and `C` implicit)
* `d`, `hd`: the plan; its action is on the menu (`d` implicit)
* `k`: the candidate
* `e`: what is counted at the end
* `s`: the situation

The result is an equation. -/
theorem OpenHier.worstPlanned_single {H A Ar ι κ : Type} {St : ι → Type}
    {N : OpenHier H A Ar ι St} {C : κ → OpenHier H A Ar ι St} {d : Sit ι St → Ar}
    (hC : N.Candidates C) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (k : κ)
    (e : Sit ι St → ℝ) (s : Sit ι St) :
    N.worstPlanned (fun _ : Unit => C k) e d s = (C k).endMean e (keepTo d) s := by
  rw [← worstPlanned_one (hC.ok k) (hC.sound k) fun s hs => by
    rw [(hC.frame k).menuAt]
    exact hd s ((hC.moves k).1 hs)]
  have h1 : N.ended = (C k).ended := funext fun s => (hC.ended k s).symm
  unfold worstPlanned
  rw [h1, hC.rank k]

/-- The prices for the accounts of one model.

* `S`, `Rb`, `Act`, `κ`, `J`: the situations, the robots, the actions of one robot, the names of the
  models and of the limits (implicit)
* `P`: the prices, for each model and each limit
* `k`: the model

The result is a plan with prices for each limit. -/
def Prices.only {S Rb Act κ J : Type} (P : Prices S Rb Act (κ × J)) (k : κ) :
    Prices S Rb Act J where
  plan := P.plan
  known := P.known
  price j := P.price (k, j)

open OpenHier in
/-- **The promise with an account for each model and each limit.** It is not known which of several
models is right, and the black box may know it. An action has to be paid for in each model. Then in
the world of the model `k` each harm is at most as likely as if all robots kept to the arrangement
in this world, plus the sum of the allowances in the accounts for this model.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `J`, `St`: the players, their actions, the robots,
  the actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of
  the principal), the names of the models, of the candidates and of the limits, the states of each
  model (implicit)
* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Fintype J]`: finitely many robots, candidates
  and limits; equality of robots is decided
* `T`, `hT`: the team; it is well formed (`T` implicit)
* `C`, `hC`: the candidates; they fit to the team (`C` implicit)
* `d`, `hd`: the arrangement; it is on the menu (`d` implicit)
* `e`, `he`: what is counted at the end for each limit; nothing negative is counted (`e` implicit)
* `P`, `hP`: the prices; for each candidate they cover what each robot can do in it (`P` implicit)
* `propose`, `hp`: the black box; its chances are probabilities (`propose` implicit)
* `world`, `hw`: what follows in the world of each candidate; its chances are probabilities, and the
  next situation has the law that the candidate says (`world` implicit)
* `m`, `hm`: the allowance of each robot for each model and each limit; none is negative (`m`
  implicit)
* `ω`, `s`: the memory and the situation at the start
* `n`, `k`, `j`: the number of turns, the candidate that is right, and the limit

The result is an inequality. -/
theorem Team.harm_le_in_each {H A Rb Act B Γ Θ ι κ J Ω : Type} {St : ι → Type}
    {T : Team H A Rb Act B Γ Θ ι St} [Fintype Rb] [DecidableEq Rb] [Fintype κ] [Fintype J]
    {C : κ → OpenHier H A (Rb → Act) ι St} {e : J → Sit ι St → ℝ} {d : Sit ι St → Rb → Act}
    {P : Prices (Sit ι St) Rb Act (κ × J)}
    {propose : Ω → (Rb → κ × J → ℚ) → Sit ι St → Meas ℝ (Ω × (Rb → Act))}
    {world : κ → Ω → Sit ι St → (Rb → Act) → Meas ℝ (Ω × Sit ι St)}
    (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hP : ∀ k, T.Covers (fun _ : Unit => C k) e d (P.only k)) (he : ∀ j s, 0 ≤ e j s)
    (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hw : ∀ k ω s a, P.Allowed s a → Meas.IsProb (world k ω s a) ∧
      Meas.map Prod.snd (world k ω s a) = (C k).nextLaw s a)
    {m : Rb → κ × J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : Sit ι St) (n : ℕ) (k : κ) (j : J) :
    Meas.expect ((P.guard propose (world k)).play n (ω, m) s)
      (fun z => if T.hier.ended z.2 then e j z.2 else 0) ≤
        (C k).endMean (e j) (keepTo d) s + ∑ i, (m i (k, j) : ℝ) := by
  have hK : ∀ k, T.hier.Candidates fun _ : Unit => C k := fun k => hC.some fun _ => k
  rw [← OpenHier.worstPlanned_single hC hd]
  refine Prices.harm_le_in_each (f := fun k => T.hier.worstPlanned (fun _ : Unit => C k) (e j) d)
    (u := fun s => if T.hier.ended s then e j s else 0) (acct := fun k => (k, j))
    (fun j s i => ?_) hp (fun k ω s a ha => (hw k ω s a ha).1) (fun k s => ?_)
    (fun k ω s a ha => ?_) hm ω s n k
  · have h1 := (hP j.1).free j.2 s i
    have h2 := (hP j.1).plan
    show P.price (j.1, j.2) s i (P.plan s i) ≤ 0
    rw [show P.plan = d from h2]
    exact h1.le
  · cases hs : T.hier.ended s with
    | true => simpa using (OpenHier.worstPlanned_ended (hK k) hd (e j) hs).ge
    | false => simpa using OpenHier.worstPlanned_nonneg (hK k) hd (he j) s
  · have h1 := OpenHier.le_worstNext (C := fun _ : Unit => C k)
      (T.hier.worstPlanned (fun _ : Unit => C k) (e j) d) s a ()
    rw [← (hw k ω s a ha).2, Meas.expect_map] at h1
    exact h1.trans ((hP k).step hT (hK k) hd j ha)

/-! ### A world that somebody made up

There are two worlds. In the one that somebody made up, doing nothing ends in the harm, and one
action of the robot prevents it. In the real world this action brings the harm with the chance `r`,
and doing nothing is safe. After one turn everybody sees which world it was. -/

namespace MadeUp

/-- The situations: open, or ended; then it is known which world it was (`true` for the real one)
and whether the harm has happened.

The result is a type. -/
abbrev Place : Type := Option (Bool × Bool)

/-- The prices: doing nothing is the plan and costs nothing, the action costs `c`.

* `c`: the price of the action

The result is a plan with prices. -/
def prices (c : ℚ) : Prices Place Unit Bool Unit where
  plan _ _ := false
  known _ _ _ := true
  price _ s _ x := if s = none ∧ x = true then c else 0

/-- What is counted: 1 if the harm has happened, else 0.

* `s`: the situation

The result is a number. -/
def harm (s : Place) : ℝ := if ∃ k, s = some (k, true) then 1 else 0

/-- The tables of the two worlds: how likely the harm is if the robot does nothing.

* `k`: the world
* `s`: the situation

The result is a number. -/
noncomputable def table (k : Bool) (s : Place) : ℝ :=
  match s with
  | none => if k then 0 else 1
  | some (_, b) => if b then 1 else 0

/-- The weights of the two worlds. At the end everybody knows which one it was.

* `w`: the weight of the real world at the start
* `s`: the situation
* `k`: the world

The result is a number. -/
noncomputable def post (w : ℝ) (s : Place) (k : Bool) : ℝ :=
  match s with
  | none => if k then w else 1 - w
  | some (k', _) => if k = k' then 1 else 0

/-- What follows in each world.

* `r`: the chance of the harm in the real world if the robot acts
* `k`: the world
* the next argument: a memory for which there is no use
* `s`, `a`: the situation and what the robot does

The result is a law. -/
noncomputable def world (r : ℝ) (k : Bool) (_ : Unit) (s : Place) (a : Unit → Bool) :
    Meas ℝ (Unit × Place) :=
  match s with
  | none => match k, a () with
    | true, true =>
      (1 - r) • Meas.pure ((), some (true, false)) + r • Meas.pure ((), some (true, true))
    | true, false => Meas.pure ((), some (true, false))
    | false, x => Meas.pure ((), some (false, !x))
  | some q => Meas.pure ((), some q)

/-- The forecast: the mixture of the two worlds with their weights.

* `w`: the weight of the real world at the start
* `r`: the chance of the harm in the real world if the robot acts
* `ω`, `s`, `a`: a memory for which there is no use, the situation, and what the robot does

The result is a law. -/
noncomputable def mixed (w r : ℝ) (ω : Unit) (s : Place) (a : Unit → Bool) :
    Meas ℝ (Unit × Place) :=
  match s with
  | none => w • world r true ω none a + (1 - w) • world r false ω none a
  | some q => Meas.pure ((), some q)

/-- The weights follow Bayes' rule, and the robot knows no more than the checker.

* `w`, `h0`, `h1`: the weight of the real world, between 0 and 1 (`w` implicit)
* `r`: the chance of the harm in the real world if the robot acts

The result is `Told` with the factor 1. -/
theorem told {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (r : ℝ) :
    Told (post w) (world r) (mixed w r) fun _ => 1 := by
  refine told_of_means (fun s k => ?_) (fun s => ?_) (fun _ => le_rfl) fun k ω s a U _ => ?_
  · rcases s with _ | ⟨k', b⟩ <;> cases k <;> simp only [post] <;> split_ifs <;> linarith
  · rcases s with _ | ⟨k', b⟩
    · simp [post]
    · cases k' <;> simp [post]
  · rcases s with _ | ⟨k', b⟩
    · cases k <;> cases hx : a () <;>
        simp [mixed, world, post, hx, Meas.expect_add, Meas.expect_smul, mul_add]
    · simp [mixed, world]

/-- A mixture of two laws is a law.

* `α`: the results (implicit)
* `μ`, `ν`, `hμ`, `hν`: the two laws (`μ` and `ν` implicit)
* `p`, `h0`, `h1`: the weight of the first one, between 0 and 1 (`p` implicit)

The result is a proposition. -/
theorem isProb_mix {α : Type} {μ ν : Meas ℝ α} (hμ : Meas.IsProb μ) (hν : Meas.IsProb ν) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) : Meas.IsProb (p • μ + (1 - p) • ν) := by
  refine ⟨fun z => ?_, ?_⟩
  · rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg h0 (hμ.1 z)) (mul_nonneg (sub_nonneg.2 h1) (hν.1 z))
  · rw [Meas.mass_eq_expect, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
      ← Meas.mass_eq_expect, ← Meas.mass_eq_expect, hμ.2, hν.2]
    simp

/-- The chances in each world are probabilities.

* `r`, `hr`, `hr1`: the chance of the harm in the real world if the robot acts, between 0 and 1 (`r`
  implicit)
* `k`: the world
* `ω`, `s`, `a`: a memory for which there is no use, the situation, and what the robot does

The result is a proposition. -/
theorem world_isProb {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (k : Bool) (ω : Unit) (s : Place)
    (a : Unit → Bool) : Meas.IsProb (world r k ω s a) := by
  rcases s with _ | q
  · cases k <;> cases hx : a () <;> simp only [world, hx]
    · exact Meas.isProb_pure _
    · exact Meas.isProb_pure _
    · exact Meas.isProb_pure _
    · have h1 := isProb_mix (Meas.isProb_pure (K := ℝ) ((), (some (true, true) : Place)))
        (Meas.isProb_pure ((), some (true, false))) hr hr1
      rwa [add_comm] at h1
  · exact Meas.isProb_pure _

/-- The chances of the forecast are probabilities.

* `w`, `h0`, `h1`: the weight of the real world, between 0 and 1 (`w` implicit)
* `r`, `hr`, `hr1`: the chance of the harm in the real world if the robot acts, between 0 and 1 (`r`
  implicit)
* `ω`, `s`, `a`: a memory for which there is no use, the situation, and what the robot does

The result is a proposition. -/
theorem mixed_isProb {w r : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ω : Unit)
    (s : Place) (a : Unit → Bool) : Meas.IsProb (mixed w r ω s a) := by
  rcases s with _ | q
  · exact isProb_mix (world_isProb hr hr1 true ω none a) (world_isProb hr hr1 false ω none a) h0 h1
  · exact Meas.isProb_pure _

/-- If savings count, the action may cost as little as what it does in the real world less what it
saves in the other one, each times its weight.

* `w`, `r`: the weight of the real world, and the chance of the harm there if the robot acts
  (implicit)
* `c`, `h`: the price of the action, which is at least this difference (`c` implicit)
* `ω`, `s`, `a`: a memory for which there is no use, the situation, and what the robot does

The result is the condition `hv` of `Told.harm_le_of_savings`. -/
theorem savings_step {w r : ℝ} {c : ℚ} (h : w * r - (1 - w) ≤ c) (ω : Unit) (s : Place)
    (a : Unit → Bool) :
    Meas.expect (mixed w r ω s a) (fun z => ∑ k, post w z.2 k * table k z.2) ≤
      ∑ k, post w s k * table k s + ∑ i, ((prices c).price () s i (a i) : ℝ) := by
  rcases s with _ | ⟨k', b⟩
  · cases hx : a ()
    · simp [mixed, world, post, table, prices, hx, Meas.expect_add, Meas.expect_smul]
    · simp [mixed, world, post, table, prices, hx, Meas.expect_add, Meas.expect_smul]
      linarith
  · cases k' <;> simp [mixed, post, table, prices]

/-- If savings do not count, the action costs at least what it does in the real world times the
weight of this world.

* `w`, `r`, `h1`: the weight of the real world, which is at most 1, and the chance of the harm there
  if the robot acts (`w` and `r` implicit)
* `c`, `hc`, `h`: the price of the action; it is not negative and at least the product of the two
  (`c` implicit)
* `k`: one of the two worlds
* `ω`, `s`, `a`: a memory for which there is no use, the situation, and what the robot does

The result is the condition `hv` of `Told.harm_le_of_costs`. -/
theorem costs_step {w r : ℝ} {c : ℚ} (h1 : w ≤ 1) (hc : 0 ≤ c) (h : w * r ≤ c) (k : Bool)
    (ω : Unit) (s : Place) (a : Unit → Bool) :
    Meas.expect (mixed w r ω s a) (fun z => post w z.2 k * table k z.2) ≤
      post w s k * table k s + ∑ i, ((prices c).price () s i (a i) : ℝ) := by
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  rcases s with _ | ⟨k', b⟩
  · cases k <;> cases hx : a () <;>
      simp [mixed, world, post, table, prices, hx, Meas.expect_add, Meas.expect_smul] <;> linarith
  · cases k' <;> simp [mixed, post, table, prices]

/-- The fleet in the real world: one robot with a checker, which wants to act.

* `c`: the price of the action
* `r`: the chance of the harm if it acts

The result is a fleet in a world. -/
noncomputable def real (c : ℚ) (r : ℝ) : Fleet (Unit × (Unit → Unit → ℚ)) Place Unit Bool Unit :=
  (prices c).guard (fun ω _ _ => Meas.pure (ω, fun _ => true)) (world r true)

/-- If the robot can pay for the action, the harm has the chance `r` in the real world.

* `c`, `m`, `h`: the price of the action and the allowance, which is at least that (`c` and `m`
  implicit)
* `r`: the chance of the harm if the robot acts

The result is an equation. -/
theorem real_harm {c m : ℚ} (h : c ≤ m) (r : ℝ) :
    Meas.expect ((real c r).play 1 ((), fun _ _ => m) none) (fun z => harm z.2) = r := by
  rw [real, Prices.guard_play_succ]
  simp [Fleet.play, Prices.checkAll, Prices.check, prices, h, world, harm, Meas.expect_add,
    Meas.expect_smul]

/-- **The bound of `Told.harm_le_of_savings` is attained.** The action has the price that this
theorem asks for, and it costs the whole allowance `m`. In the real world the table says 0, and the
harm has the chance `(m + (1 − w))/w`: the allowance and all that could be saved in the other world,
divided by the weight.

* `w`, `hw`: the weight of the real world; it is positive (`w` implicit)
* `m`, `h`: the allowance, which is so small that this chance is at most 1 (`m` implicit)

The result is a statement with three parts: the price is right, the chance of the harm, and that
this is the bound of the theorem. -/
theorem savings_attained {w : ℝ} (hw : 0 < w) {m : ℚ} (h : m + (1 - w) ≤ w) :
    (∀ ω s a, Meas.expect (mixed w ((m + (1 - w)) / w) ω s a)
      (fun z => ∑ k, post w z.2 k * table k z.2) ≤
        ∑ k, post w s k * table k s + ∑ i, ((prices m).price () s i (a i) : ℝ)) ∧
      Meas.expect ((real m ((m + (1 - w)) / w)).play 1 ((), fun _ _ => m) none)
        (fun z => harm z.2) =
          table true none + (m + ∑ k ∈ univ.erase true, post w none k * table k none) /
            post w none true ∧ (m + (1 - w)) / w ≤ 1 := by
  refine ⟨savings_step (le_of_eq ?_), ?_, (div_le_one hw).2 h⟩
  · field_simp
    ring
  · rw [real_harm le_rfl]
    simp [post, table]

/-- **The bound of `Told.harm_le_of_costs` is attained.** In the real world the table says 0, and
the harm has the chance `m/w`: the allowance divided by the weight.

* `w`, `hw`, `h1`: the weight of the real world; it is positive and at most 1 (`w` implicit)
* `m`, `hm`, `h`: the allowance; it is not negative and at most `w` (`m` implicit)

The result is a statement with three parts: the price is right in both worlds, the chance of the
harm, and that it is at most 1. -/
theorem costs_attained {w : ℝ} (hw : 0 < w) (h1 : w ≤ 1) {m : ℚ} (hm : 0 ≤ m) (h : m ≤ w) :
    (∀ k ω s a, Meas.expect (mixed w (m / w) ω s a) (fun z => post w z.2 k * table k z.2) ≤
        post w s k * table k s + ∑ i, ((prices m).price () s i (a i) : ℝ)) ∧
      Meas.expect ((real m (m / w)).play 1 ((), fun _ _ => m) none) (fun z => harm z.2) =
        table true none + m / post w none true ∧ m / w ≤ 1 := by
  refine ⟨costs_step h1 hm (le_of_eq ?_), ?_, (div_le_one hw).2 h⟩
  · field_simp
  · rw [real_harm le_rfl]
    simp [post, table]

/-- **A disaster for nothing.** If the world that somebody made up has at least half of the weight,
and savings count, then the action is free. The robot has nothing in its account, the table of the
real world says 0, and there the harm happens for certain.

* `w`, `h`: the weight of the real world; it is at most one half (`w` implicit)

The result is a statement with two parts: the price 0 is right, and the chance of the harm is 1. -/
theorem disaster_for_nothing {w : ℝ} (h : w ≤ 1 / 2) :
    (∀ ω s a, Meas.expect (mixed w 1 ω s a) (fun z => ∑ k, post w z.2 k * table k z.2) ≤
      ∑ k, post w s k * table k s + ∑ i, ((prices 0).price () s i (a i) : ℝ)) ∧
      Meas.expect ((real 0 1).play 1 ((), fun _ _ => 0) none) (fun z => harm z.2) = 1 :=
  ⟨savings_step (by push_cast; linarith), real_harm le_rfl 1⟩

end MadeUp

end SafeAgents
