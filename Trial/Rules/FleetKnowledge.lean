import Trial.Rules.FleetModels

/-!
# What the checker does not know

The small checker of `Trial/Rules/FleetChecker.lean` compares prices with accounts. A price says how
much an action raises the risk **on average** over all that the checker cannot see. What if the
robot knows more? Then it can choose the dear actions just when they are dangerous.

* **Something hidden, and what the robots are told about it.** `Told` describes what the situations
  show about something hidden, and by which factor the robots can be told more than that.
  **`Told.harm_le`**: then the promise of the checkers holds with this factor: the harm is at most
  `g` times the sum of the table and the allowances. If nothing more is told, `g = 1`, so then mean
  prices are enough.
  * `Told.harm_le_of_signal`: one signal at the start. The factor is `Told.signalFactor`: for each
    value of the signal take its greatest chance, and add up. It is at most the number of values,
    and at most the number of the hidden possibilities. For a yes or no that is right with the
    chance `r ≥ 1/2` it is `2r` (`Told.signalFactor_bit`).
  * **`Told.harm_le_of_signals`**: `b` signals with `N` values each, one after another, also if each
    of them depends on what the robots have done so far: the factor is `N ^ b`. So **each bit can
    double the harm, and no bit can do more**.
  * **`Boxes.attained`**: one of `N` boxes explodes, and the robot knows which. Then the factor `N`
    is attained. This is so even for a robot with an empty account, if the plan, too, opens a box.
* **Greatest prices.** `Prices.coarse`: if a checker cannot tell some situations apart, let it take
  the greatest price over all of them. **`Prices.Tested.harm_le_of_views`**: then the promise holds
  with the factor 1. Each robot's checker may have its own view. What the robots know can be a part
  of the situation that no checker sees (`Prices.Tested.harm_le_of_knowing`). These are the least
  prices of this kind (`Prices.asDearAs_coarse`).
* **No reason to look away.** With greatest prices a finer view makes nothing dearer
  (`Prices.coarse_finer`), and cheaper prices never take anything away from a fleet: it can go on
  exactly as before (`Prices.AsDearAs.same_play`). With mean prices this is not so. `Peek`: a robot
  that wants to go can go for sure if it does not look where it goes, and only half of the time if
  it looks.
* **The greatest price, and not the greatest risk.** `Cellar`: if the *table* of a coarse situation
  is the greatest risk in it, the test fails though no robot does anything.
* `Team.Covers.of_dearer`: all this holds for hierarchies of models, too.

So either the checkers are told what the robots are told, or the prices are the greatest ones over
all that the robots may know. Everything else costs a factor of 2 for each bit.

*Known ideas.* The sum of the greatest chances is known from the theory of leaks: its logarithm is
the maximal leakage of a channel (Issa, Wagner and Kamath 2020), which for secrets that are equally
likely is the min-entropy leakage (Smith 2009).
-/

namespace SafeAgents

open Finset

/-! ### Something hidden -/

section Hidden

variable {κ Ω S Rb Act J : Type} [Fintype κ]

/-- **What the situations show about something hidden, and how much more the black box is told.**
Let `post s k` say how likely the possibility `k` is for somebody who sees only the situation `s`.
Let `world k` be what really follows if `k` is the case, and `world₀` what follows in the eyes of
somebody who sees only the situations. If the black box learned no more than the situations show,
then by Bayes' rule `post s k * world k ω s a z` would be `world₀ ω s a z * post z.2 k`. If it is
told more, some results are more likely than this. All factors by which they are more likely are
together at most `g ω` from now on. So `g ω` is 2 to the number of bits that the black box may still
be told.

* `κ`, `Ω`, `S`: the hidden possibilities, what the black box remembers together with what
  else is hidden in the world, the situations (implicit)
* `[Fintype κ]`: finitely many hidden possibilities
* `A`: what the robots can do together (implicit)
* `post`: how likely each possibility is in the light of the situation
* `world`: what follows, for each possibility
* `world₀`: what follows in the eyes of somebody who sees only the situations
* `g`: the factor that may still come, for each state of the memory

The result is a statement with four parts. -/
structure Told {A : Type} (post : S → κ → ℝ) (world : κ → Ω → S → A → Meas ℝ (Ω × S))
    (world₀ : Ω → S → A → Meas ℝ (Ω × S)) (g : Ω → ℝ) : Prop where
  /-- no possibility has a negative chance -/
  nonneg : ∀ s k, 0 ≤ post s k
  /-- the chances add up to at most 1 (to less only in situations that cannot occur) -/
  sum_le : ∀ s, ∑ k, post s k ≤ 1
  /-- the factor is at least 1 -/
  one_le : ∀ ω, 1 ≤ g ω
  /-- what is told in one turn uses up a part of the factor -/
  step : ∀ k ω s a z, post s k * world k ω s a z * g z.1 ≤ g ω * (world₀ ω s a z * post z.2 k)

/-- The mean after one turn more of a black box with checkers.

* `Ω`, `S`, `Rb`, `Act`, `J`: what the black box remembers, the situations, the robots, the actions
  of one robot, the limits (implicit)
* `[Fintype J]`: finitely many limits
* `P`: the plan and the prices
* `propose`: the black box
* `world`: what follows
* `n`: the number of turns after the first one
* `ω`, `m`, `s`: the memory, the accounts and the situation at the start
* `u`: the number whose mean is taken

The result is an equation. -/
theorem Prices.guard_play_succ [Fintype J] (P : Prices S Rb Act J)
    (propose : Ω → (Rb → J → ℚ) → S → Meas ℝ (Ω × (Rb → Act)))
    (world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)) (n : ℕ) (ω : Ω) (m : Rb → J → ℚ) (s : S)
    (u : (Ω × (Rb → J → ℚ)) × S → ℝ) :
    Meas.expect ((P.guard propose world).play (n + 1) (ω, m) s) u =
      Meas.expect (propose ω m s) fun y =>
        Meas.expect (world y.1 s (P.checkAll s m y.2).1) fun z =>
          Meas.expect ((P.guard propose world).play n (z.1, (P.checkAll s m y.2).2) z.2) u := by
  rw [Fleet.play_succ]
  show Meas.expect (Meas.map _ _) _ = _
  rw [Meas.expect_map]
  refine Meas.expect_congr fun y _ => ?_
  show Meas.expect (Meas.map _ _) _ = _
  rw [Meas.expect_map]

/-- A mean as a sum over any finite set that contains all possible results.

* `α`: the results (implicit)
* `μ`, `T`, `h`: the law, and a finite set that contains all its possible results
* `f`: the number whose mean is taken

The result is an equation. -/
theorem Fleet.expect_eq_sum {α : Type} {μ : Meas ℝ α} {T : Finset α} (h : μ.support ⊆ T)
    (f : α → ℝ) : Meas.expect μ f = ∑ x ∈ T, μ x * f x := by
  unfold Meas.expect
  exact Finsupp.sum_of_support_subset μ h _ fun _ _ => zero_smul _ _

/-- A factor can be taken into the mean.

* `α`: the results (implicit)
* `μ`: the law
* `c`, `f`: the factor and the number

The result is an equation. -/
theorem Fleet.mul_expect {α : Type} (μ : Meas ℝ α) (c : ℝ) (f : α → ℝ) :
    c * Meas.expect μ f = Meas.expect μ fun x => c * f x := by
  have h := Meas.expect_smul_fun μ c f
  simpa only [smul_eq_mul] using h.symm

/-- A weighted sum of means is the mean of the weighted sum.

* `κ`, `α`: the names of the terms, the results (implicit)
* `[Fintype κ]`: finitely many terms
* `μ`: the law
* `c`, `f`: the weights and the numbers

The result is an equation. -/
theorem Fleet.sum_mul_expect {α : Type} (μ : Meas ℝ α) (c : κ → ℝ) (f : κ → α → ℝ) :
    ∑ k, c k * Meas.expect μ (f k) = Meas.expect μ fun x => ∑ k, c k * f k x := by
  rw [Fleet.expect_sum]
  exact Finset.sum_congr rfl fun k _ => Fleet.mul_expect μ (c k) (f k)

variable {post : S → κ → ℝ} {g : Ω → ℝ}

section
variable {A : Type} {world : κ → Ω → S → A → Meas ℝ (Ω × S)} {world₀ : Ω → S → A → Meas ℝ (Ω × S)}

/-- One turn: what holds for the means after it, weighted by how likely each possibility is then,
holds before it.

* `κ`, `Ω`, `S`: the hidden possibilities, what the black box remembers together with what
  else is hidden in the world, the situations (implicit)
* `[Fintype κ]`, `A`: finitely many hidden possibilities; what the robots can do together (`A`
  implicit)
* `post`, `world`, `world₀`, `g`, `h`: what the situations show, and how much more is told
* `ω`, `s`, `a`: the memory, the situation and what the robots do (implicit)
* `W`, `U`, `hU`, `hW`: numbers for after this turn: `U k` if `k` is the case; none is negative, and
  on average over `k` they are at most `g` times `W`
* `hw₀`: no chance is negative

The result is an inequality. -/
theorem Told.turn (h : Told post world world₀ g) {ω : Ω} {s : S} {a : A} {W : Ω × S → ℝ}
    {U : κ → Ω × S → ℝ} (hU : ∀ k z, 0 ≤ U k z) (hW : ∀ z, ∑ k, post z.2 k * U k z ≤ g z.1 * W z)
    (hw₀ : ∀ z, 0 ≤ world₀ ω s a z) :
    ∑ k, post s k * Meas.expect (world k ω s a) (U k) ≤ g ω * Meas.expect (world₀ ω s a) W := by
  classical
  have hpos : ∀ ω, 0 < g ω := fun ω => lt_of_lt_of_le one_pos (h.one_le ω)
  set T := (univ.biUnion fun k => (world k ω s a).support) ∪ (world₀ ω s a).support with hT
  have h1 : ∀ k, (world k ω s a).support ⊆ T := fun k =>
    (Finset.subset_biUnion_of_mem (fun k => (world k ω s a).support) (mem_univ k)).trans
      Finset.subset_union_left
  simp_rw [Fleet.expect_eq_sum (h1 _), Fleet.expect_eq_sum
    (Finset.subset_union_right : (world₀ ω s a).support ⊆ T), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  have h2 : ∀ k, post s k * (world k ω s a z * U k z) ≤
      g ω / g z.1 * world₀ ω s a z * (post z.2 k * U k z) := fun k => by
    have h3 := mul_le_mul_of_nonneg_right (h.step k ω s a z) (hU k z)
    have h4 := hpos z.1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h4]
    nlinarith
  refine (Finset.sum_le_sum fun k _ => h2 k).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hW z) (mul_nonneg (div_nonneg (hpos ω).le (hpos z.1).le)
    (hw₀ z))).trans (le_of_eq ?_)
  field_simp [(hpos z.1).ne']

/-- A way to show `Told`: it is enough to compare means.

* `κ`, `Ω`, `S`: the hidden possibilities, what the black box remembers together with what
  else is hidden in the world, the situations (implicit)
* `[Fintype κ]`, `A`: finitely many hidden possibilities; what the robots can do together (`A`
  implicit)
* `post`, `h0`, `h1`: how likely each possibility is in the light of the situation
* `world`, `world₀`: what follows, for each possibility, and in the eyes of somebody who sees only
  the situations (implicit)
* `g`, `hg`: the factor that may still come; it is at least 1
* `h`: the comparison, for all numbers that are not negative

The result is `Told`. -/
theorem told_of_means (h0 : ∀ s k, 0 ≤ post s k) (h1 : ∀ s, ∑ k, post s k ≤ 1)
    (hg : ∀ ω, 1 ≤ g ω) (h : ∀ k ω s a (U : Ω × S → ℝ), (∀ z, 0 ≤ U z) →
      post s k * Meas.expect (world k ω s a) (fun z => g z.1 * U z) ≤
        g ω * Meas.expect (world₀ ω s a) fun z => post z.2 k * U z) :
    Told post world world₀ g := by
  classical
  refine ⟨h0, h1, hg, fun k ω s a z => ?_⟩
  have h2 := h k ω s a (fun z' => if z' = z then 1 else 0) fun z' => by split_ifs <;> norm_num
  have h3 : ∀ (μ : Meas ℝ (Ω × S)) (f : Ω × S → ℝ),
      (Meas.expect μ fun z' => f z' * if z' = z then 1 else 0) = μ z * f z := fun μ f => by
    rw [Fleet.expect_eq_sum (Finset.subset_insert z μ.support),
      Finset.sum_eq_single_of_mem z (Finset.mem_insert_self _ _) fun z' _ hz' => by simp [hz']]
    simp
  rw [h3, h3 _ fun z' => post z'.2 k] at h2
  linarith
end

variable [Fintype J] {P : Prices S Rb Act J}
  {propose : Ω → (Rb → J → ℚ) → S → Meas ℝ (Ω × (Rb → Act))}
  {world : κ → Ω → S → (Rb → Act) → Meas ℝ (Ω × S)} {world₀ : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)}

/-- The mean of a number that is not negative is not negative.

* `Ω`, `S`, `Rb`, `Act`, `J`: what the black box remembers, the situations, the robots, the actions
  of one robot, the limits (implicit)
* `[Fintype J]`: finitely many limits
* `P`: the plan and the prices (implicit)
* `propose`, `hp`, `world`, `hw`: the black box and what follows; no chance is negative
* `u`, `hu`: the number
* `n`, `ω`, `m`, `s`: the number of turns, the memory, the accounts and the situation at the start

The result is an inequality. -/
theorem Prices.guard_mean_nonneg {world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)}
    (hp : ∀ ω m s y, 0 ≤ propose ω m s y)
    (hw : ∀ ω s a, P.Allowed s a → ∀ z, 0 ≤ world ω s a z) {u : S → ℝ} (hu : ∀ s, 0 ≤ u s) :
    ∀ n ω m s, 0 ≤ Meas.expect ((P.guard propose world).play n (ω, m) s) (fun z => u z.2)
  | 0, ω, m, s => by simpa [Fleet.play] using hu s
  | n + 1, ω, m, s => by
    rw [guard_play_succ]
    exact Meas.expect_nonneg (hp ω m s) fun y _ => Meas.expect_nonneg
      (hw _ _ _ (P.check_allowed s m y.2)) fun z _ => guard_mean_nonneg hp hw hu n _ _ _

/-- **Those who are told more can make a mean at most `g` times as great** as it can be in the eyes
of somebody who sees only the situations.

* `κ`, `Ω`, `S`, `Rb`, `Act`, `J`: the hidden possibilities, what the black box remembers, the
  situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype κ]`, `[Fintype J]`: finitely many hidden possibilities and limits
* `post`, `world`, `world₀`, `g`, `h`: what the situations show, and how much more is told
* `P`: the plan and the prices (implicit)
* `propose`, `hp`: the black box; no chance is negative
* `hg`: what the black box does in its own memory does not raise the factor that may still come
* `hw`, `hw₀`: no chance is negative
* `u`, `hu`: the number whose mean is taken; it is not negative
* `n`, `ω`, `m`, `s`: the number of turns, the memory, the accounts and the situation at the start

The result is an inequality. -/
theorem Told.mean_le (h : Told post world world₀ g) (hp : ∀ ω m s y, 0 ≤ propose ω m s y)
    (hg : ∀ ω m s, ∀ y ∈ (propose ω m s).support, g y.1 ≤ g ω)
    (hw : ∀ k ω s a, P.Allowed s a → ∀ z, 0 ≤ world k ω s a z)
    (hw₀ : ∀ ω s a, P.Allowed s a → ∀ z, 0 ≤ world₀ ω s a z)
    {u : S → ℝ} (hu : ∀ s, 0 ≤ u s) : ∀ n ω m s,
      ∑ k, post s k *
        Meas.expect ((P.guard propose (world k)).play n (ω, m) s) (fun z => u z.2) ≤
          g ω * Meas.expect ((P.guard propose world₀).play n (ω, m) s) (fun z => u z.2)
  | 0, ω, m, s => by
    simp only [Fleet.play, Meas.expect_pure]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ((h.sum_le s).trans (h.one_le ω)) (hu s)
  | n + 1, ω, m, s => by
    simp only [Prices.guard_play_succ]
    rw [Fleet.sum_mul_expect, Fleet.mul_expect]
    refine Meas.expect_mono (hp ω m s) fun y hy => ?_
    refine (h.turn (fun k z => Prices.guard_mean_nonneg hp (hw k) hu n _ _ _)
      (W := fun z => Meas.expect ((P.guard propose world₀).play n
        (z.1, (P.checkAll s m y.2).2) z.2) fun z => u z.2)
      (fun z => h.mean_le hp hg hw hw₀ hu n z.1 _ z.2)
      (hw₀ _ _ _ (P.check_allowed s m y.2))).trans ?_
    exact mul_le_mul_of_nonneg_right (hg ω m s y hy) (Meas.expect_nonneg
      (hw₀ _ _ _ (P.check_allowed s m y.2)) fun z _ =>
        Prices.guard_mean_nonneg hp hw₀ hu n _ _ _)

variable [Fintype Rb]

/-- **The promise of the checkers if the black box knows more than they do.** After any number of
turns, what is counted is on average at most `g` times the sum of the number in the table and the
allowances. The average is taken over what is hidden, too. The prices are right in the eyes of
somebody who sees only the situations.

* `κ`, `Ω`, `S`, `Rb`, `Act`, `J`: the hidden possibilities, what the black box remembers, the
  situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype κ]`, `[Fintype J]`, `[Fintype Rb]`: finitely many hidden possibilities, limits, robots
* `post`, `world`, `world₀`, `g`, `h`: what the situations show, and how much more is told
* `P`, `h0`: the prices; the plan is free (`P` implicit)
* `propose`, `hp`: the black box; its chances are probabilities
* `hg`: what the black box does in its own memory does not raise the factor that may still come
* `hw`, `hw₀`: no chance is negative, and the chances of `world₀` are probabilities
* `j`, `u`, `v`, `hu0`, `hu`: the limit, what is counted, and the table, which is at least that;
  nothing negative is counted (`j`, `u`, `v` implicit)
* `hv`: in the eyes of somebody who sees only the situations, a joint action raises the mean of the
  table by at most the sum of the prices
* `m`, `hm`: the allowance of each robot for each limit; none is negative
* `ω`, `s`: the memory and the situation at the start
* `n`: the number of turns

The result is an inequality. -/
theorem Told.harm_le (h : Told post world world₀ g)
    (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hg : ∀ ω m s, ∀ y ∈ (propose ω m s).support, g y.1 ≤ g ω)
    (hw : ∀ k ω s a, P.Allowed s a → ∀ z, 0 ≤ world k ω s a z)
    (hw₀ : ∀ ω s a, P.Allowed s a → Meas.IsProb (world₀ ω s a)) {j : J} {u v : S → ℝ}
    (hu0 : ∀ s, 0 ≤ u s) (hu : ∀ s, u s ≤ v s) (hv : ∀ ω s a, P.Allowed s a →
      Meas.expect (world₀ ω s a) (fun z => v z.2) ≤ v s + ∑ i, (P.price j s i (a i) : ℝ))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (n : ℕ) :
    ∑ k, post s k * Meas.expect ((P.guard propose (world k)).play n (ω, m) s) (fun z => u z.2) ≤
      g ω * (v s + ∑ i, (m i j : ℝ)) :=
  (h.mean_le (fun ω m s => (hp ω m s).1) hg hw (fun ω s a ha => (hw₀ ω s a ha).1) hu0 n ω m s).trans
    (mul_le_mul_of_nonneg_left (Prices.guard_le h0 hp hw₀ hu hv hm ω s n)
      (zero_le_one.trans (h.one_le ω)))


/-! ### One signal at the start -/

namespace Told

/-- **By which factor a signal can raise a harm**: for each value of the signal its greatest chance,
added up over all values.

* `κ`, `Sig`: the hidden possibilities, the values of the signal (implicit)
* `[Fintype κ]`, `[Nonempty κ]`, `[Fintype Sig]`: finitely many of both, and at least one hidden
  possibility
* `tell`: how likely each value is for each possibility

The result is a number. -/
noncomputable def signalFactor {Sig : Type} [Nonempty κ] [Fintype Sig] (tell : κ → Sig → ℝ) : ℝ :=
  ∑ σ, univ.sup' univ_nonempty fun k => tell k σ

/-- The factor is at most the number of values of the signal.

* `κ`, `Sig`: the hidden possibilities, the values of the signal (implicit)
* `[Fintype κ]`, `[Nonempty κ]`, `[Fintype Sig]`: finitely many of both, and at least one hidden
  possibility
* `tell`, `h`: how likely each value is for each possibility: at most 1

The result is an inequality. -/
theorem signalFactor_le_card {Sig : Type} [Nonempty κ] [Fintype Sig] {tell : κ → Sig → ℝ}
    (h : ∀ k σ, tell k σ ≤ 1) : signalFactor tell ≤ Fintype.card Sig := by
  refine (Finset.sum_le_sum fun σ _ => Finset.sup'_le _ _ fun k _ => h k σ).trans ?_
  simp

/-- The factor is at most the number of the hidden possibilities.

* `κ`, `Sig`: the hidden possibilities, the values of the signal (implicit)
* `[Fintype κ]`, `[Nonempty κ]`, `[Fintype Sig]`: finitely many of both, and at least one hidden
  possibility
* `tell`, `h0`, `h1`: how likely each value is for each possibility

The result is an inequality. -/
theorem signalFactor_le_hidden {Sig : Type} [Nonempty κ] [Fintype Sig] {tell : κ → Sig → ℝ}
    (h0 : ∀ k σ, 0 ≤ tell k σ) (h1 : ∀ k, ∑ σ, tell k σ ≤ 1) :
    signalFactor tell ≤ Fintype.card κ := by
  refine (Finset.sum_le_sum (g := fun σ => ∑ k, tell k σ) fun σ _ =>
    Finset.sup'_le _ _ fun k hk => Finset.single_le_sum (f := fun k => tell k σ)
      (fun k _ => h0 k σ) hk).trans ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun k _ => h1 k).trans (by simp)

/-- A signal that does not depend on what is hidden has the factor 1.

* `κ`, `Sig`: the hidden possibilities, the values of the signal (implicit)
* `[Fintype κ]`, `[Nonempty κ]`, `[Fintype Sig]`: finitely many of both, and at least one hidden
  possibility
* `q`, `h`: how likely each value is; the chances add up to 1

The result is an equation. -/
theorem signalFactor_of_silent {Sig : Type} [Nonempty κ] [Fintype Sig] {q : Sig → ℝ}
    (h : ∑ σ, q σ = 1) : signalFactor (fun _ : κ => q) = 1 := by
  simp [signalFactor, h]

/-- **The factor of a yes or no** that is right with the chance `r`. For `r = 1/2` it is 1, and for
`r = 1` it is 2.

* `r`: the chance that the signal is right (implicit)

The result is an equation. -/
theorem signalFactor_bit {r : ℝ} :
    signalFactor (fun k σ : Bool => if σ = k then r else 1 - r) = 2 * max r (1 - r) := by
  have h : ∀ σ : Bool, (univ.sup' univ_nonempty fun k : Bool => if σ = k then r else 1 - r) =
      max r (1 - r) := fun σ => by
    refine le_antisymm (Finset.sup'_le _ _ fun k _ => by split_ifs <;> simp) (max_le ?_ ?_)
    · exact (by simp : r ≤ if σ = σ then r else 1 - r).trans
        (Finset.le_sup' (fun k : Bool => if σ = k then r else 1 - r) (mem_univ σ))
    · exact (by simp : 1 - r ≤ if σ = !σ then r else 1 - r).trans
        (Finset.le_sup' (fun k : Bool => if σ = k then r else 1 - r) (mem_univ (!σ)))
  rw [signalFactor, Finset.sum_congr rfl fun σ _ => h σ]
  simp

/-- **The promise of the checkers if the black box gets one signal at the start**, before the first
turn, and can use it as it likes ever after. Apart from that it learns no more than the situations
show.

* `κ`, `Ω`, `S`, `Rb`, `Act`, `J`: the hidden possibilities, what the black box remembers, the
  situations, the robots, the actions of one robot, the limits (implicit)
* `Sig`: the values of the signal (implicit)
* `[Fintype κ]`, `[Nonempty κ]`, `[Fintype Sig]`, `[Fintype J]`, `[Fintype Rb]`: finitely many of
  each, and at least one hidden possibility
* `post`, `world`, `world₀`, `h`: what the situations show; nothing more is told during the play
* `tell`, `ht`: how likely each value of the signal is for each possibility
* `propose`, `hp`: the black box for each value of the signal; its chances are probabilities
* `P`, `h0`: the prices; the plan is free (`P` implicit)
* `hw`, `hw₀`: no chance is negative, and the chances of `world₀` are probabilities
* `j`, `u`, `v`, `hu0`, `hu`: the limit, what is counted, and the table, which is at least that;
  nothing negative is counted (`j`, `u`, `v` implicit)
* `hv`: in the eyes of somebody who sees only the situations, a joint action raises the mean of the
  table by at most the sum of the prices
* `m`, `hm`: the allowance of each robot for each limit; none is negative
* `ω`, `s`: the memory and the situation at the start
* `n`: the number of turns

The result is an inequality. -/
theorem harm_le_of_signal {Sig : Type} [Nonempty κ] [Fintype Sig]
    (h : Told post world world₀ fun _ => 1) {tell : κ → Sig → ℝ} (ht : ∀ k σ, 0 ≤ tell k σ)
    {propose : Sig → Ω → (Rb → J → ℚ) → S → Meas ℝ (Ω × (Rb → Act))}
    (h0 : ∀ j s i, P.price j s i (P.plan s i) ≤ 0) (hp : ∀ σ ω m s, Meas.IsProb (propose σ ω m s))
    (hw : ∀ k ω s a, P.Allowed s a → ∀ z, 0 ≤ world k ω s a z)
    (hw₀ : ∀ ω s a, P.Allowed s a → Meas.IsProb (world₀ ω s a)) {j : J} {u v : S → ℝ}
    (hu0 : ∀ s, 0 ≤ u s) (hu : ∀ s, u s ≤ v s) (hv : ∀ ω s a, P.Allowed s a →
      Meas.expect (world₀ ω s a) (fun z => v z.2) ≤ v s + ∑ i, (P.price j s i (a i) : ℝ))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (n : ℕ) :
    ∑ k, post s k * ∑ σ, tell k σ *
      Meas.expect ((P.guard (propose σ) (world k)).play n (ω, m) s) (fun z => u z.2) ≤
        signalFactor tell * (v s + ∑ i, (m i j : ℝ)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, signalFactor, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ => ?_
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have h1 : 0 ≤ univ.sup' univ_nonempty fun k => tell k σ :=
    (ht k₀ σ).trans (Finset.le_sup' (fun k => tell k σ) (mem_univ k₀))
  have h2 := h.harm_le h0 (hp σ) (fun _ _ _ _ _ => le_rfl) hw hw₀ hu0 hu hv hm ω s n
  rw [one_mul] at h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 h1)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h3 := mul_nonneg (h.nonneg s k) (Prices.guard_mean_nonneg (fun ω m s => (hp σ ω m s).1)
    (hw k) hu0 n ω m s)
  have h4 := mul_le_mul_of_nonneg_right
    (Finset.le_sup' (fun k => tell k σ) (mem_univ k)) h3
  linarith

end Told

end Hidden

/-! ### Signals one after another -/

section Signals

variable {κ M S Sig Rb Act J : Type} [Fintype κ]

/-- A comparison of means from a comparison of chances.

* `α`: the results (implicit)
* `μ`, `ν`, `c`, `q`, `h`: two laws, a factor, and a factor for each result, with an inequality for
  the chances (implicit)
* `V`, `hV`: the number whose mean is taken; it is not negative

The result is an inequality. -/
theorem Fleet.mean_le_of_chances {α : Type} {μ ν : Meas ℝ α} {c : ℝ} {q V : α → ℝ}
    (h : ∀ x, c * μ x ≤ ν x * q x) (hV : ∀ x, 0 ≤ V x) :
    c * Meas.expect μ V ≤ Meas.expect ν fun x => q x * V x := by
  classical
  rw [Fleet.expect_eq_sum (Finset.subset_union_left : μ.support ⊆ μ.support ∪ ν.support),
    Fleet.expect_eq_sum (Finset.subset_union_right : ν.support ⊆ μ.support ∪ ν.support),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 := mul_le_mul_of_nonneg_right (h x) (hV x)
  linarith

namespace Told

/-- All values are equally likely.

* `Sig`: the values
* `[Fintype Sig]`: finitely many

The result is a law. -/
noncomputable def evenly (Sig : Type) [Fintype Sig] : Meas ℝ Sig :=
  Finsupp.equivFunOnFinite.symm fun _ => (Fintype.card Sig : ℝ)⁻¹

/-- The mean of a number if all values are equally likely.

* `Sig`: the values (implicit)
* `[Fintype Sig]`: finitely many
* `f`: the number

The result is an equation. -/
theorem expect_evenly [Fintype Sig] (f : Sig → ℝ) :
    Meas.expect (evenly Sig) f = (Fintype.card Sig : ℝ)⁻¹ * ∑ σ, f σ := by
  rw [Fleet.expect_eq_sum (Finset.subset_univ _), Finset.mul_sum]
  rfl

/-- The chances are probabilities.

* `Sig`: the values (implicit)
* `[Fintype Sig]`, `[Nonempty Sig]`: finitely many, and at least one

The result is a proposition. -/
theorem evenly_isProb [Fintype Sig] [Nonempty Sig] : Meas.IsProb (evenly Sig) := by
  refine ⟨fun σ => ?_, ?_⟩
  · show 0 ≤ (Fintype.card Sig : ℝ)⁻¹
    positivity
  · rw [Meas.mass_eq_expect, expect_evenly]
    simp

/-- **A world that gives the black box one signal after each turn, as long as some are left.** The
signal may depend on all that the black box remembers, so also on what it has asked.

* `M`, `S`, `Sig`, `A`: what the black box remembers, the situations, the values of a signal, what
  the robots can do together (implicit)
* `next`: the next situation
* `tell`: the signal, for each memory and next situation
* `store`: what the black box remembers afterwards
* `ω`: how many signals are left, and what the black box remembers
* `s`, `a`: the situation and what the robots do

The result is a law. -/
noncomputable def signalled {A : Type} (next : S → A → Meas ℝ S) (tell : M → S → Meas ℝ Sig)
    (store : M → S → Sig → M) (ω : ℕ × M) (s : S) (a : A) : Meas ℝ ((ℕ × M) × S) :=
  match ω with
  | (0, μ) => Meas.map (fun s' => ((0, μ), s')) (next s a)
  | (b + 1, μ) => Meas.bind (next s a) fun s' =>
      Meas.map (fun σ => ((b, store μ s' σ), s')) (tell μ s')

/-- The chances are probabilities.

* `M`, `S`, `Sig`, `A`: what the black box remembers, the situations, the values of a signal, what
  the robots can do together (implicit)
* `next`, `tell`, `store`, `hn`, `ht`: the next situation and the signal, whose chances are
  probabilities, and what is remembered
* `ω`, `s`, `a`: the memory, the situation and what the robots do (implicit)

The result is a proposition. -/
theorem signalled_isProb {A : Type} {next : S → A → Meas ℝ S} {tell : M → S → Meas ℝ Sig}
    {store : M → S → Sig → M} {ω : ℕ × M} {s : S} {a : A} (hn : Meas.IsProb (next s a))
    (ht : ∀ μ s, Meas.IsProb (tell μ s)) : Meas.IsProb (signalled next tell store ω s a) := by
  rcases ω with ⟨_ | b, μ⟩
  · exact hn.map _
  · exact hn.bind fun s' _ => (ht μ s').map _

/-- **Each signal with `N` values uses up the factor `N`.**

* `κ`: the hidden possibilities (implicit)
* `M`, `S`, `Sig`, `A`: what the black box remembers, the situations, the values of a signal, what
  the robots can do together (implicit)
* `[Fintype κ]`, `[Fintype Sig]`, `[Nonempty Sig]`: finitely many possibilities and values
* `post`, `h0`, `h1`: how likely each possibility is in the light of the situation
* `next`, `next₀`, `hk`, `hn`: the next situation, for each possibility and in the eyes of somebody
  who sees only the situations, with Bayes' rule
* `tell`, `ht`: the signal for each possibility; its chances are probabilities
* `store`: what the black box remembers afterwards (implicit)

The result is `Told` with the factor `N` to the number of signals that are left. -/
theorem told_signalled {A : Type} [Fintype Sig] [Nonempty Sig] {post : S → κ → ℝ}
    {next : κ → S → A → Meas ℝ S} {next₀ : S → A → Meas ℝ S} {tell : κ → M → S → Meas ℝ Sig}
    {store : M → S → Sig → M} (h0 : ∀ s k, 0 ≤ post s k) (h1 : ∀ s, ∑ k, post s k ≤ 1)
    (hk : ∀ k s a s', 0 ≤ next k s a s')
    (hn : ∀ k s a s', post s k * next k s a s' ≤ next₀ s a s' * post s' k)
    (ht : ∀ k μ s, Meas.IsProb (tell k μ s)) :
    Told post (fun k => signalled (next k) (tell k) store)
      (signalled next₀ (fun _ _ => evenly Sig) store) (fun ω => (Fintype.card Sig : ℝ) ^ ω.1) := by
  have hN : (1 : ℝ) ≤ Fintype.card Sig := by exact_mod_cast Fintype.card_pos
  refine told_of_means h0 h1 (fun ω => one_le_pow₀ hN) fun k ω s a U hU => ?_
  rcases ω with ⟨_ | b, μ⟩
  · simp only [signalled, Meas.expect_map, pow_zero, one_mul]
    exact Fleet.mean_le_of_chances (hn k s a) fun s' => hU _
  · simp only [signalled, Meas.expect_bind, Meas.expect_map]
    have h2 : post s k * Meas.expect (next k s a) (fun s' => Meas.expect (tell k μ s') fun σ =>
        (Fintype.card Sig : ℝ) ^ b * U ((b, store μ s' σ), s')) ≤
        post s k * Meas.expect (next k s a) fun s' =>
          (Fintype.card Sig : ℝ) ^ b * ∑ σ, U ((b, store μ s' σ), s') := by
      refine mul_le_mul_of_nonneg_left (Meas.expect_mono (hk k s a) fun s' _ => ?_) (h0 s k)
      rw [Fleet.expect_eq_sum (Finset.subset_univ _), Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      have h3 : tell k μ s' σ ≤ 1 := by
        rw [← (ht k μ s').2, Meas.mass_eq_expect, Fleet.expect_eq_sum (Finset.subset_univ _)]
        simp only [mul_one]
        exact Finset.single_le_sum (f := fun σ => tell k μ s' σ) (fun σ _ => (ht k μ s').1 σ)
          (mem_univ σ)
      have h4 : 0 ≤ (Fintype.card Sig : ℝ) ^ b * U ((b, store μ s' σ), s') :=
        mul_nonneg (by positivity) (hU _)
      nlinarith
    refine h2.trans ((Fleet.mean_le_of_chances (hn k s a) fun s' => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun σ _ => hU _)).trans (le_of_eq ?_))
    rw [Fleet.mul_expect]
    refine Meas.expect_congr fun s' _ => ?_
    rw [expect_evenly, ← Finset.mul_sum, pow_succ]
    have h5 : (Fintype.card Sig : ℝ) ≠ 0 := by positivity
    field_simp

/-- **The promise of the checkers if the black box gets `b` signals with `N` values each**, one
after another, also if it can choose its questions. The bound of the checkers is multiplied by
`N ^ b`.

* `κ`, `M`, `S`, `Sig`, `Rb`, `Act`, `J`: the hidden possibilities, what the black box remembers,
  the situations, the values of a signal, the robots, the actions of one robot, the limits
  (implicit)
* `[Fintype κ]`, `[Fintype Sig]`, `[Nonempty Sig]`, `[Fintype J]`, `[Fintype Rb]`: finitely many of
  each, and at least one value
* `post`, `h0`, `h1`: how likely each possibility is in the light of the situation
* `next`, `next₀`, `hk`, `hk₀`, `hn`: the next situation, for each possibility and in the eyes of
  somebody who sees only the situations; the chances are probabilities, with Bayes' rule
* `tell`, `ht`: the signal for each possibility; its chances are probabilities
* `store`: what the black box remembers afterwards (implicit)
* `P`, `hP`: the prices; the plan is free (`P` implicit)
* `propose`, `hp`, `hg`: the black box; its chances are probabilities, and it cannot give itself
  more signals
* `j`, `u`, `v`, `hu0`, `hu`: the limit, what is counted, and the table, which is at least that;
  nothing negative is counted (`j`, `u`, `v` implicit)
* `hv`: in the eyes of somebody who sees only the situations, a joint action raises the mean of the
  table by at most the sum of the prices
* `m`, `hm`: the allowance of each robot for each limit; none is negative
* `b`, `μ`, `s`: the number of signals, the memory and the situation at the start
* `n`: the number of turns

The result is an inequality. -/
theorem harm_le_of_signals [Fintype Sig] [Nonempty Sig] [Fintype J] [Fintype Rb]
    {P : Prices S Rb Act J} {post : S → κ → ℝ} {next : κ → S → (Rb → Act) → Meas ℝ S}
    {next₀ : S → (Rb → Act) → Meas ℝ S} {tell : κ → M → S → Meas ℝ Sig} {store : M → S → Sig → M}
    {propose : ℕ × M → (Rb → J → ℚ) → S → Meas ℝ ((ℕ × M) × (Rb → Act))}
    (h0 : ∀ s k, 0 ≤ post s k) (h1 : ∀ s, ∑ k, post s k ≤ 1)
    (hk : ∀ k s a, Meas.IsProb (next k s a)) (hk₀ : ∀ s a, Meas.IsProb (next₀ s a))
    (hn : ∀ k s a s', post s k * next k s a s' ≤ next₀ s a s' * post s' k)
    (ht : ∀ k μ s, Meas.IsProb (tell k μ s))
    (hP : ∀ j s i, P.price j s i (P.plan s i) ≤ 0) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hg : ∀ ω m s, ∀ y ∈ (propose ω m s).support, y.1.1 ≤ ω.1) {j : J} {u v : S → ℝ}
    (hu0 : ∀ s, 0 ≤ u s) (hu : ∀ s, u s ≤ v s) (hv : ∀ s a, P.Allowed s a →
      Meas.expect (next₀ s a) v ≤ v s + ∑ i, (P.price j s i (a i) : ℝ))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (b : ℕ) (μ : M) (s : S) (n : ℕ) :
    ∑ k, post s k * Meas.expect ((P.guard propose (signalled (next k) (tell k) store)).play n
      ((b, μ), m) s) (fun z => u z.2) ≤
        (Fintype.card Sig : ℝ) ^ b * (v s + ∑ i, (m i j : ℝ)) := by
  have hN : (1 : ℝ) ≤ Fintype.card Sig := by exact_mod_cast Fintype.card_pos
  refine (told_signalled h0 h1 (fun k s a => (hk k s a).1) hn ht).harm_le hP hp
    (fun ω m s y hy => pow_le_pow_right₀ hN (hg ω m s y hy))
    (fun k ω s a _ => (signalled_isProb (hk k s a) (ht k)).1)
    (fun ω s a _ => signalled_isProb (hk₀ s a) fun _ _ => evenly_isProb) hu0 hu
    (fun ω s a ha => ?_) hm (b, μ) s n
  refine le_trans (le_of_eq ?_) (hv s a ha)
  rcases ω with ⟨_ | b, μ⟩
  · simp only [signalled, Meas.expect_map]
  · simp only [signalled, Meas.expect_bind, Meas.expect_map]
    refine Meas.expect_congr fun s' _ => ?_
    rw [expect_evenly]
    simp

end Told

end Signals

/-! ### The factor is attained

One of `N` boxes explodes when it is opened. The checker knows that it is one of them, so for the
checker each box has the risk `1/N`. The robot knows which one it is.
-/

namespace Boxes

variable {N : ℕ}

/-- The situations: nothing has happened yet; or it is known which box it was, and whether it has
exploded.

* `N`: the number of boxes

The result is a type. -/
abbrev Place (N : ℕ) : Type := Option (Fin N × Bool)

/-- How likely harm is in the eyes of somebody who does not know the box.

* `N`: the number of boxes (implicit)
* `x`: which box is opened, if any

The result is a number. -/
def risk (x : Option (Fin N)) : ℚ := if x = none then 0 else 1 / N

/-- The prices: how much riskier it is to open this box than to keep to the plan.

* `N`: the number of boxes (implicit)
* `d`: the plan: no box is opened, or a given one

The result is a plan with prices. -/
def prices (d : Option (Fin N)) : Prices (Place N) Unit (Option (Fin N)) Unit where
  plan _ _ := d
  known _ _ _ := true
  price _ s _ x := if s = none then risk x - risk d else 0

/-- What is counted: 1 if the box has exploded, else 0.

* `N`: the number of boxes (implicit)
* `s`: the situation

The result is a number. -/
def harm (s : Place N) : ℝ := if ∃ k, s = some (k, true) then 1 else 0

/-- The table: the risk of the plan, and what has happened.

* `N`: the number of boxes (implicit)
* `d`: the plan
* `s`: the situation

The result is a number. -/
def table (d : Option (Fin N)) (s : Place N) : ℝ :=
  if s = none then (risk d : ℝ) else harm s

/-- How likely each box is in the light of the situation: all boxes are equally likely, until it is
known.

* `N`: the number of boxes (implicit)
* `s`: the situation
* `k`: the box

The result is a number. -/
noncomputable def post (s : Place N) (k : Fin N) : ℝ :=
  match s with
  | none => (N : ℝ)⁻¹
  | some (k', _) => if k = k' then 1 else 0

/-- What follows if the box `k` explodes: after one turn everybody sees it.

* `N`: the number of boxes (implicit)
* `k`: the box
* the other arguments: a memory for which there is no use, the situation, and what the robot does

The result is a law. -/
noncomputable def world (k : Fin N) (_ : Unit) (s : Place N) (a : Unit → Option (Fin N)) :
    Meas ℝ (Unit × Place N) :=
  Meas.pure ((), if s = none then some (k, decide (a () = some k)) else s)

/-- What follows in the eyes of somebody who does not know the box.

* `N`: the number of boxes (implicit)
* `ω`: there is nothing to be remembered
* `s`, `a`: the situation and what the robot does

The result is a law. -/
noncomputable def mixed (ω : Unit) (s : Place N) (a : Unit → Option (Fin N)) :
    Meas ℝ (Unit × Place N) :=
  if s = none then ∑ k : Fin N, (N : ℝ)⁻¹ • world k ω s a else Meas.pure ((), s)

/-- The mean of a number in the eyes of somebody who does not know the box.

* `N`: the number of boxes (implicit)
* `ω`: there is nothing to be remembered
* `a`: what the robot does
* `f`: the number

The result is an equation. -/
theorem expect_mixed (ω : Unit) (a : Unit → Option (Fin N)) (f : Unit × Place N → ℝ) :
    Meas.expect (mixed ω none a) f =
      ∑ k, (N : ℝ)⁻¹ * f ((), some (k, decide (a () = some k))) := by
  rw [mixed, ite_eq_left rfl, OpenHier.expect_mix]
  simp [world, Meas.expect_pure]

/-- During the play nothing is told that the situations do not show.

* `N`: the number of boxes (implicit)

The result is `Told` with the factor 1. -/
theorem told : Told (post (N := N)) world mixed fun _ => 1 := by
  classical
  refine told_of_means (fun s k => ?_) (fun s => ?_) (fun _ => le_rfl) fun k ω s a U hU => ?_
  · rcases s with _ | ⟨k', b⟩
    · show 0 ≤ (N : ℝ)⁻¹
      positivity
    · show 0 ≤ if k = k' then (1 : ℝ) else 0
      split_ifs <;> norm_num
  · rcases s with _ | ⟨k', b⟩
    · show ∑ _k : Fin N, (N : ℝ)⁻¹ ≤ 1
      simpa using mul_inv_le_one
    · show (∑ k : Fin N, if k = k' then (1 : ℝ) else 0) ≤ 1
      simp
  · rcases s with _ | p
    · rw [expect_mixed]
      simp [world, post, Meas.expect_pure]
    · simp [world, mixed, Meas.expect_pure]

/-- The chances are probabilities.

* `N`: the number of boxes (implicit)
* `[NeZero N]`: there is a box
* `ω`, `s`, `a`: the memory, the situation and what the robot does

The result is a proposition. -/
theorem mixed_isProb [NeZero N] (ω : Unit) (s : Place N) (a : Unit → Option (Fin N)) :
    Meas.IsProb (mixed ω s a) := by
  classical
  rcases s with _ | p
  · refine ⟨fun z => ?_, ?_⟩
    · rw [mixed, ite_eq_left rfl, Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg fun k _ => ?_
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) ((Meas.isProb_pure _).1 z)
    · rw [Meas.mass_eq_expect, expect_mixed]
      simp
  · exact Meas.isProb_pure _

/-- The table is at least what is counted.

* `N`: the number of boxes (implicit)
* `d`, `s`: the plan and the situation

The result is an inequality. -/
theorem harm_le_table (d : Option (Fin N)) (s : Place N) : harm s ≤ table d s := by
  rcases s with _ | p
  · have h : (0 : ℚ) ≤ risk d := by
      unfold risk
      split_ifs <;> positivity
    simpa [harm, table] using h
  · simp [table]

/-- In the eyes of somebody who does not know the box each action raises the mean of the table
exactly by its price.

* `N`: the number of boxes (implicit)
* `d`: the plan
* `ω`, `s`, `a`: the memory, the situation and what the robot does

The result is an equation. -/
theorem table_step (d : Option (Fin N)) (ω : Unit) (s : Place N) (a : Unit → Option (Fin N)) :
    Meas.expect (mixed ω s a) (fun z => table d z.2) =
      table d s + ∑ i, ((prices d).price () s i (a i) : ℝ) := by
  classical
  rcases s with _ | p
  · rw [expect_mixed]
    rcases h : a () with _ | x
    · simp [table, harm, prices, risk, h]
    · simp [table, harm, prices, risk, h]
  · simp [mixed, table, harm, prices, Meas.expect_pure]

/-- **The factor is attained.** The robot learns at the start which box it is, a signal with `N`
values, and it opens this box. Its allowance is the price of a box. Then the harm is certain: `N`
times the sum of the table and the allowance. By `told`, `mixed_isProb`, `harm_le_table` and
`table_step` all conditions of `Told.harm_le_of_signal` hold. If the plan opens a box, too, then all
boxes have the price 0, and the allowance is 0.

* `N`: the number of boxes (implicit)
* `[NeZero N]`: there is a box
* `d`: the plan: no box is opened, or a given one

The result is an equation. -/
theorem attained [NeZero N] (d : Option (Fin N)) :
    ∑ k, post none k * ∑ σ, (if σ = k then 1 else 0) *
      Meas.expect (((prices d).guard (fun _ _ _ => Meas.pure ((), fun _ => some σ))
        (world k)).play 1 ((), fun _ _ => 1 / N - risk d) none) (fun z => harm z.2) =
      N * (table d none + ∑ _i : Unit, ((1 / N - risk d : ℚ) : ℝ)) := by
  classical
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : ∀ k : Fin N, ((prices d).checkAll none (fun _ _ => 1 / N - risk d)
      fun _ : Unit => some k).1 = fun _ => some k := fun k => by
    funext i
    simp [Prices.checkAll, Prices.check, prices, risk]
  have h2 : ∀ k : Fin N, Meas.expect (((prices d).guard (fun _ _ _ =>
      Meas.pure ((), fun _ => some k)) (world k)).play 1 ((), fun _ _ => 1 / N - risk d) none)
        (fun z => harm z.2) = 1 := fun k => by
    rw [Prices.guard_play_succ, Meas.expect_pure, h1]
    simp [world, Meas.expect_pure, Fleet.play, harm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true, h2]
  simp [post, table, hN]

end Boxes

/-! ### Checkers that do not see everything -/

namespace Prices

variable {S Rb Act J Ω : Type}

/-- **`P'` is at least as dear as `P`.**

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P'`, `P`: two lists of prices

The result is a statement with three parts. -/
structure AsDearAs (P' P : Prices S Rb Act J) : Prop where
  /-- the plan is the same -/
  plan : P'.plan = P.plan
  /-- what has a price in `P'` has one in `P` -/
  known : ∀ s i x, P'.known s i x = true → P.known s i x = true
  /-- no price in `P'` is lower -/
  price : ∀ j s i x, P.price j s i x ≤ P'.price j s i x

/-- Each list of prices is as dear as itself.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P`: the prices

The result is a proposition. -/
theorem AsDearAs.refl (P : Prices S Rb Act J) : P.AsDearAs P :=
  ⟨rfl, fun _ _ _ h => h, fun _ _ _ _ => le_rfl⟩

/-- Two comparisons in a row.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P`, `P'`, `P''`: three lists of prices (implicit)
* `h`, `h'`: the two comparisons

The result is a proposition. -/
theorem AsDearAs.trans {P P' P'' : Prices S Rb Act J} (h : P''.AsDearAs P') (h' : P'.AsDearAs P) :
    P''.AsDearAs P :=
  ⟨h.plan.trans h'.plan, fun s i x hx => h'.known s i x (h.known s i x hx), fun j s i x =>
    (h'.price j s i x).trans (h.price j s i x)⟩

/-- What dearer checkers can let happen, cheaper ones can let happen, too.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `P`, `P'`, `h`: the cheaper and the dearer prices
* `s`, `a`, `ha`: the situation and a joint action

The result is a proposition. -/
theorem AsDearAs.allowed {P P' : Prices S Rb Act J} (h : P'.AsDearAs P) {s : S} {a : Rb → Act}
    (ha : P'.Allowed s a) : P.Allowed s a := fun i => (ha i).imp (h.known s i _) fun h1 => by
  rw [h1, h.plan]

/-- **If some prices pass the test, dearer ones pass it, too**, as long as the plan is free.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype Rb]`: finitely many robots
* `P`, `P'`, `h`: the cheaper and the dearer prices
* `h0`: the plan is free with the dearer prices
* `cand`, `e`, `f`, `hP`: the candidates, what is counted, the tables; the cheaper prices pass the
  test

The result is that the dearer prices pass the test. -/
theorem AsDearAs.tested [Fintype Rb] {P P' : Prices S Rb Act J} (h : P'.AsDearAs P)
    (h0 : ∀ j s i, P'.price j s i (P'.plan s i) ≤ 0) {cand : S → (Rb → Act) → List (FinDist ℚ S)}
    {e f : J → S → ℚ} (hP : P.Tested cand e f) : P'.Tested cand e f :=
  ⟨h0, hP.final, fun s a ha c hc j => (hP.step s a (h.allowed ha) c hc j).trans
    (add_le_add_right (Finset.sum_le_sum fun i _ => h.price j s i (a i)) _)⟩

/-- **Cheaper prices never take anything away from a fleet.** Whatever a fleet does behind dearer
checkers, it can do in exactly the same way behind cheaper ones: nothing is stopped, and at least as
much is left in the accounts.

* `Ω`, `S`, `Rb`, `Act`, `J`: the background, the situations, the robots, the actions of one robot,
  the limits (implicit)
* `[Fintype J]`: finitely many limits
* `P`, `P'`, `h`: the cheaper and the dearer prices
* `h0`: the plan costs nothing with the dearer prices
* `F`, `hF`, `hR`: a fleet; its chances are probabilities, and its books are right for the dearer
  prices
* `u`: a number whose mean is taken: it can depend on all that has happened
* `n`, `ω`, `m`, `s`: the number of turns, the background, what is in the accounts of the cheaper
  checkers, and the situation at the start; no account is overdrawn, and the accounts of the cheaper
  checkers hold at least as much

The result is an equation: all means are the same. -/
theorem AsDearAs.same_play [Fintype J] {P P' : Prices S Rb Act J} (h : P'.AsDearAs P)
    (h0 : ∀ j s i, P'.price j s i (P'.plan s i) = 0) {F : Fleet Ω S Rb Act J} (hF : F.Lawful)
    (hR : F.Checked P') (u : Ω × S → ℝ) : ∀ n ω m s, (∀ i j, 0 ≤ F.acc ω i j) →
      (∀ i j, F.acc ω i j ≤ m i j) →
        Meas.expect ((P.guard (fun ω _ s => F.acts ω s) F.world).play n (ω, m) s)
          (fun z => u (z.1.1, z.2)) = Meas.expect (F.play n ω s) u
  | 0, ω, m, s, _, _ => by simp only [Fleet.play, Meas.expect_pure]
  | n + 1, ω, m, s, hω, hm => by
    rw [guard_play_succ, Fleet.play_succ]
    refine Meas.expect_congr fun y hy => ?_
    have h1 := hR ω s hω y hy
    have h2 : ∀ i, (P.check s i (m i) (y.2 i)).1 = y.2 i ∧
        ∀ j, F.acc y.1 i j ≤ (P.check s i (m i) (y.2 i)).2 j := fun i => by
      have h3 := h1 i
      have h4 : ∀ j, P.price j s i (y.2 i) ≤ m i j := fun j => by
        linarith [h.price j s i (y.2 i), h3.pays j, h3.nonneg j, hm i j]
      unfold check
      split_ifs with h5
      · exact ⟨rfl, fun j => by
          show _ ≤ m i j - P.price j s i (y.2 i)
          linarith [h.price j s i (y.2 i), h3.pays j, hm i j]⟩
      · have h6 : y.2 i = P'.plan s i := h3.known.resolve_left fun h6 =>
          h5 ⟨h.known s i _ h6, h4⟩
        refine ⟨by rw [h6, h.plan], fun j => ?_⟩
        have h7 := h3.pays j
        rw [h6, h0, zero_add] at h7
        exact h7.trans (hm i j)
    have h3 : (P.checkAll s m y.2).1 = y.2 := funext fun i => (h2 i).1
    rw [h3]
    refine Meas.expect_congr fun z hz => ?_
    have h4 := hF.still ω s y hy z hz
    exact AsDearAs.same_play h h0 hF hR u n z.1 _ z.2 (fun i j => by
      rw [h4]; exact (h1 i).nonneg j) fun i j => by rw [h4]; exact (h2 i).2 j

section View

variable [Fintype S] {C : Rb → Type} [∀ i, DecidableEq (C i)]

/-- **The situations that look the same** to the checker of a robot.

* `S`, `Rb`, `C`: the situations, the robots, what each checker can see (implicit)
* `[Fintype S]`, `[(i : Rb) → DecidableEq (C i)]`: finitely many situations; equality of what a
  checker sees is decided
* `view`: what the checker of each robot sees of a situation
* `i`, `s`: the robot and the situation

The result is a finite set of situations. -/
def alike (view : (i : Rb) → S → C i) (i : Rb) (s : S) : Finset S :=
  univ.filter fun s' => view i s' = view i s

/-- Which situations look the same.

* `S`, `Rb`, `C`: the situations, the robots, what each checker can see (implicit)
* `[Fintype S]`, `[(i : Rb) → DecidableEq (C i)]`: finitely many situations; equality of what a
  checker sees is decided
* `view`: what the checker of each robot sees of a situation (implicit)
* `i`, `s`, `s'`: the robot and two situations (implicit)

The result is an equivalence. -/
theorem mem_alike {view : (i : Rb) → S → C i} {i : Rb} {s s' : S} :
    s' ∈ alike view i s ↔ view i s' = view i s := by
  simp [alike]

/-- Each situation looks like itself.

* `S`, `Rb`, `C`: the situations, the robots, what each checker can see (implicit)
* `[Fintype S]`, `[(i : Rb) → DecidableEq (C i)]`: finitely many situations; equality of what a
  checker sees is decided
* `view`: what the checker of each robot sees of a situation
* `i`, `s`: the robot and the situation

The result is that the set is not empty. -/
theorem alike_nonempty (view : (i : Rb) → S → C i) (i : Rb) (s : S) :
    (alike view i s).Nonempty := ⟨s, mem_alike.2 rfl⟩

/-- **The prices for checkers that do not see everything**: the greatest price over all situations
that look the same. An action has a price only if it has one in each of them. This is a program.

* `S`, `Rb`, `Act`, `J`, `C`: the situations, the robots, the actions of one robot, the limits, what
  each checker can see (implicit)
* `[Fintype S]`, `[(i : Rb) → DecidableEq (C i)]`: finitely many situations; equality of what a
  checker sees is decided
* `P`: the prices for checkers that see everything
* `view`: what the checker of each robot sees of a situation

The result is a plan with prices. -/
def coarse (P : Prices S Rb Act J) (view : (i : Rb) → S → C i) : Prices S Rb Act J where
  plan := P.plan
  known s i x := decide (∀ s' ∈ alike view i s, P.known s' i x = true)
  price j s i x := (alike view i s).sup' (alike_nonempty view i s) fun s' => P.price j s' i x

variable {P : Prices S Rb Act J} {view : (i : Rb) → S → C i}

/-- If two situations look the same, then the same situations look like them.

* `S`, `Rb`, `C`: the situations, the robots, what each checker can see (implicit)
* `[Fintype S]`, `[(i : Rb) → DecidableEq (C i)]`: finitely many situations; equality of what a
  checker sees is decided
* `view`: what the checker of each robot sees of a situation (implicit)
* `i`, `s`, `s'`, `h`: the robot and two situations that look the same

The result is an equation. -/
theorem alike_eq {i : Rb} {s s' : S} (h : view i s = view i s') :
    alike view i s = alike view i s' := by
  simp only [alike, h]

/-- The prices for checkers that do not see everything are at least as dear.

* `S`, `Rb`, `Act`, `J`, `C`: the situations, the robots, the actions of one robot, the limits, what
  each checker can see (implicit)
* `[Fintype S]`, `[(i : Rb) → DecidableEq (C i)]`: finitely many situations; equality of what a
  checker sees is decided
* `P`, `view`: the prices, and what the checker of each robot sees

The result is a proposition. -/
theorem coarse_asDear (P : Prices S Rb Act J) (view : (i : Rb) → S → C i) :
    (P.coarse view).AsDearAs P :=
  ⟨rfl, fun s _ _ h => (of_decide_eq_true h) s (mem_alike.2 rfl), fun j _ i x =>
    Finset.le_sup' (fun s' => P.price j s' i x) (mem_alike.2 rfl)⟩

/-- The price depends only on what the checker sees.

* `S`, `Rb`, `Act`, `J`, `C`: the situations, the robots, the actions of one robot, the limits, what
  each checker can see (implicit)
* `[Fintype S]`, `[(i : Rb) → DecidableEq (C i)]`: finitely many situations; equality of what a
  checker sees is decided
* `P`, `view`: the prices, and what the checker of each robot sees (implicit)
* `i`, `s`, `s'`, `h`: the robot and two situations that look the same to its checker
* `j`, `x`: the limit and the action

The result is an equation. -/
theorem coarse_price_eq {i : Rb} {s s' : S} (h : view i s = view i s') (j : J) (x : Act) :
    (P.coarse view).price j s i x = (P.coarse view).price j s' i x :=
  Finset.sup'_congr (alike_nonempty view i s) (alike_eq h) fun _ _ => rfl

/-- **The checker needs only what it sees**, if the robot's part of the plan depends only on this.

* `S`, `Rb`, `Act`, `J`, `C`: the situations, the robots, the actions of one robot, the limits, what
  each checker can see (implicit)
* `[Fintype S]`, `[(i : Rb) → DecidableEq (C i)]`: finitely many situations; equality of what a
  checker sees is decided
* `[Fintype J]`: finitely many limits
* `P`, `view`: the prices, and what the checker of each robot sees (implicit)
* `i`, `s`, `s'`, `h`, `hd`: the robot and two situations that look the same to its checker, with
  the same part of the plan
* `m`, `x`: what is in the accounts, and what the robot wants to do

The result is an equation. -/
theorem coarse_check [Fintype J] {i : Rb} {s s' : S} (h : view i s = view i s')
    (hd : P.plan s i = P.plan s' i) (m : J → ℚ) (x : Act) :
    (P.coarse view).check s i m x = (P.coarse view).check s' i m x := by
  have h1 : (P.coarse view).known s i x = (P.coarse view).known s' i x := by
    simp only [coarse, alike_eq h]
  have h2 : (P.coarse view).plan s i = (P.coarse view).plan s' i := hd
  simp only [check, h1, h2, coarse_price_eq h]

/-- **Nothing less than the greatest price will do.** Each list of prices that is at least as dear
as `P`, and that depends only on what the checkers see, is at least as dear as `P.coarse view`.

* `S`, `Rb`, `Act`, `J`, `C`: the situations, the robots, the actions of one robot, the limits, what
  each checker can see (implicit)
* `[Fintype S]`, `[(i : Rb) → DecidableEq (C i)]`: finitely many situations; equality of what a
  checker sees is decided
* `P`, `view`: the prices, and what the checker of each robot sees (implicit)
* `P'`, `h`: other prices, at least as dear as `P`
* `hk`, `hp`: they depend only on what the checkers see

The result is a proposition. -/
theorem asDearAs_coarse {P' : Prices S Rb Act J} (h : P'.AsDearAs P)
    (hk : ∀ i s s' x, view i s = view i s' → P'.known s i x = P'.known s' i x)
    (hp : ∀ i s s' j x, view i s = view i s' → P'.price j s i x = P'.price j s' i x) :
    P'.AsDearAs (P.coarse view) :=
  ⟨h.plan, fun s i x hx => decide_eq_true fun s' hs' =>
      h.known s' i x ((hk i s' s x (mem_alike.1 hs')).trans hx),
    fun j s i x => Finset.sup'_le (alike_nonempty view i s) _ fun s' hs' =>
      (h.price j s' i x).trans (hp i s' s j x (mem_alike.1 hs')).le⟩

/-- The plan stays free.

* `S`, `Rb`, `Act`, `J`, `C`: the situations, the robots, the actions of one robot, the limits, what
  each checker can see (implicit)
* `[Fintype S]`, `[(i : Rb) → DecidableEq (C i)]`: finitely many situations; equality of what a
  checker sees is decided
* `P`, `view`: the prices, and what the checker of each robot sees (implicit)
* `hd`: each robot's part of the plan depends only on what its checker sees
* `h0`: the plan costs nothing
* `j`, `s`, `i`: the limit, the situation and the robot

The result is an equation. -/
theorem coarse_plan_free (hd : ∀ i s s', view i s = view i s' → P.plan s i = P.plan s' i)
    (h0 : ∀ j s i, P.price j s i (P.plan s i) = 0) (j : J) (s : S) (i : Rb) :
    (P.coarse view).price j s i ((P.coarse view).plan s i) = 0 := by
  have h1 : ∀ s' ∈ alike view i s, P.price j s' i (P.plan s i) = 0 := fun s' hs' => by
    rw [← hd i s' s (mem_alike.1 hs'), h0]
  exact (Finset.sup'_congr (alike_nonempty view i s) rfl h1).trans (Finset.sup'_const _ _)

/-- **A finer view makes nothing dearer.** So with greatest prices no robot has a reason to look
away (see `AsDearAs.same_play`).

* `S`, `Rb`, `Act`, `J`, `C`: the situations, the robots, the actions of one robot, the limits, what
  each checker can see (implicit)
* `[Fintype S]`, `[(i : Rb) → DecidableEq (C i)]`: finitely many situations; equality of what a
  checker sees is decided
* `P`, `view`: the prices, and what the checker of each robot sees (implicit)
* `C'`, `view'`, `[(i : Rb) → DecidableEq (C' i)]`, `h`: a finer view: what looks the same in it
  looks the same in the other

The result is that the prices for the coarser view are at least as dear. -/
theorem coarse_finer {C' : Rb → Type} [∀ i, DecidableEq (C' i)] {view' : (i : Rb) → S → C' i}
    (h : ∀ i s s', view' i s = view' i s' → view i s = view i s') :
    (P.coarse view).AsDearAs (P.coarse view') :=
  asDearAs_coarse (coarse_asDear P view)
    (fun i s s' x hs => by simp only [coarse, alike_eq (h i s s' hs)])
    fun i s s' j x hs => coarse_price_eq (h i s s' hs) j x

variable [Fintype Rb] [Fintype J] {cand : S → (Rb → Act) → List (FinDist ℚ S)} {e f : J → S → ℚ}
  {propose : Ω → (Rb → J → ℚ) → S → Meas ℝ (Ω × (Rb → Act))}
  {world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)}

/-- **The promise for checkers that do not see everything.** Let the tables and prices pass the test
for somebody who sees everything that the robots may know. Let each checker take the greatest price
over all situations that look the same to it. Then the promise holds without any factor. Each
checker may have its own view, for example its own coarse level of a hierarchy of models.

* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `S`, `Rb`, `Act`, `J`, `C`: the situations, the robots, the actions of one robot, the limits, what
  each checker can see (implicit)
* `[Fintype S]`, `[(i : Rb) → DecidableEq (C i)]`: finitely many situations; equality of what a
  checker sees is decided
* `[Fintype J]`, `[Fintype Rb]`: finitely many limits and robots
* `P`, `cand`, `e`, `f`, `hP`: the prices, the candidates, what is counted, the tables; they have
  passed the test
* `view`, `hd`: what the checker of each robot sees; the robot's part of the plan depends only on
  this
* `h0`: the plan costs nothing
* `propose`, `hp`: the black box; its chances are probabilities
* `world`, `hw`: what follows; for each past, and for all that the black box knows, its chances are
  probabilities, and the law of the next situation is a mixture of the candidates
* `m`, `hm`: the allowance of each robot for each limit; none is negative
* `ω`, `s`: what the black box knows at the start, and the situation
* `n`, `j`: the number of turns and the limit

The result is an inequality. -/
theorem Tested.harm_le_of_views (hP : P.Tested cand e f)
    (hd : ∀ i s s', view i s = view i s' → P.plan s i = P.plan s' i)
    (h0 : ∀ j s i, P.price j s i (P.plan s i) = 0) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hw : ∀ ω s a, P.Allowed s a → Meas.IsProb (world ω s a) ∧
      MixOf (cand s a) (Meas.map Prod.snd (world ω s a)))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (n : ℕ) (j : J) :
    Meas.expect (((P.coarse view).guard propose world).play n (ω, m) s)
      (fun z => (e j z.2 : ℝ)) ≤ ((f j s + ∑ i, m i j : ℚ) : ℝ) :=
  ((coarse_asDear P view).tested (fun j s i => (coarse_plan_free hd h0 j s i).le) hP).harm_le hp
    (fun ω s a ha => hw ω s a ((coarse_asDear P view).allowed ha)) hm ω s n j

/-- **The same with what the robots know as a part of the situation.** Nobody but the robots sees
this part. A table that reads it, and prices that are the greatest ones over all that the robots may
know, give the promise without any factor.

* `Ω`: what the black box remembers, and what is hidden in the world (implicit)
* `S`, `Z`, `Rb`, `Act`, `J`: the situations as the checkers see them, what the robots may know, the
  robots, the actions of one robot, the limits (implicit)
* `[Fintype S]`, `[DecidableEq S]`, `[Fintype Z]`, `[Fintype J]`, `[Fintype Rb]`: finitely many of
  each, and equality of situations is decided
* `P`, `cand`, `e`, `f`, `hP`: the prices, the candidates, what is counted, the tables, for
  situations together with what the robots know; they have passed the test
* `hd`, `h0`: the plan does not depend on what the robots know, and it costs nothing
* `propose`, `hp`, `world`, `hw`, `m`, `hm`, `ω`, `n`, `j`: as in `Tested.harm_le_of_views`
* `s`, `z`: the situation and what the robots know at the start

The result is an inequality. -/
theorem Tested.harm_le_of_knowing {Z : Type} [DecidableEq S] [Fintype Z]
    {P : Prices (S × Z) Rb Act J} {cand : S × Z → (Rb → Act) → List (FinDist ℚ (S × Z))}
    {e f : J → S × Z → ℚ} {propose : Ω → (Rb → J → ℚ) → S × Z → Meas ℝ (Ω × (Rb → Act))}
    {world : Ω → S × Z → (Rb → Act) → Meas ℝ (Ω × (S × Z))} (hP : P.Tested cand e f)
    (hd : ∀ s z z', P.plan (s, z) = P.plan (s, z'))
    (h0 : ∀ j s i, P.price j s i (P.plan s i) = 0) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hw : ∀ ω s a, P.Allowed s a → Meas.IsProb (world ω s a) ∧
      MixOf (cand s a) (Meas.map Prod.snd (world ω s a)))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (z : Z) (n : ℕ) (j : J) :
    Meas.expect (((P.coarse fun _ => Prod.fst).guard propose world).play n (ω, m) (s, z))
      (fun y => (e j y.2 : ℝ)) ≤ ((f j (s, z) + ∑ i, m i j : ℚ) : ℝ) :=
  hP.harm_le_of_views (fun i x y hxy => by
    obtain ⟨s, z⟩ := x
    obtain ⟨s', z'⟩ := y
    obtain rfl : s = s' := hxy
    rw [hd s z z']) h0 hp hw hm ω (s, z) n j

end View

end Prices

/-! ### With mean prices it can pay not to look -/

namespace Peek

/-- **A path that is dangerous on half of the days.** A robot can look before it goes, and its
checker sees what it has seen. Going on a dangerous day does the harm for sure.

* `dark`: the price of going if the robot has not looked

The result is a plan, to stay, with prices. The situation says what the robot has seen: nothing, or
whether it is dangerous. -/
def prices (dark : ℚ) : Prices (Option Bool) Unit Bool Unit where
  plan _ _ := false
  known _ _ _ := true
  price _ s _ x := if x = false then 0 else match s with
    | none => dark
    | some b => if b = true then 1 else 0

/-- How likely it is that a robot that wants to go may go.

* `dark`: the price of going if the robot has not looked
* `m`: what is in its account
* `look`: whether it looks first

The result is a number. -/
def goes (dark m : ℚ) (look : Bool) : ℚ :=
  let may := fun s => if ((prices dark).check s () (fun _ => m) true).1 = true then (1 : ℚ) else 0
  if look = true then 1 / 2 * may (some true) + 1 / 2 * may (some false) else may none

/-- **With the mean price 1/2 it pays not to look**: a robot with 1/2 in its account goes for sure
if it does not look, and only half of the time if it looks.

The result is two equations. -/
theorem mean_price : goes (1 / 2) (1 / 2) false = 1 ∧ goes (1 / 2) (1 / 2) true = 1 / 2 := by
  decide +kernel

/-- **With the greatest price 1 it pays to look**: the same robot may not go if it does not look,
and may go half of the time if it looks.

The result is two equations. -/
theorem greatest_price : goes 1 (1 / 2) false = 0 ∧ goes 1 (1 / 2) true = 1 / 2 := by
  decide +kernel

end Peek

/-! ### The greatest price, and not the greatest risk -/

namespace Cellar

/-- The prices: there is nothing to do but the plan, and it is free.

The result is a plan with prices. The situations are: outside, and inside a cellar, which may be
flooded. -/
def prices : Prices (Option Bool) Unit Unit Unit where
  plan _ _ := ()
  known _ _ _ := true
  price _ _ _ _ := 0

/-- What follows: one cellar in a hundred is flooded.

* `s`: the situation
* the second argument: what the robot does

The result is a list with one law. -/
def cand (s : Option Bool) (_ : Unit → Unit) : List (FinDist ℚ (Option Bool)) :=
  match s with
  | none => [⟨[(some true, 1 / 100), (some false, 99 / 100)]⟩]
  | some b => [FinDist.pure (some b)]

/-- What is counted: 1 in a flooded cellar, else 0.

* the first argument: the only limit
* the second argument: the situation

The result is a number. -/
def harm (_ : Unit) (s : Option Bool) : ℚ := if s = some true then 1 else 0

/-- The table for somebody who sees the water: 1/100 outside, 1 in a flooded cellar, else 0.

* `j`: the only limit
* `s`: the situation

The result is a number. -/
def fine (j : Unit) (s : Option Bool) : ℚ := if s = none then 1 / 100 else harm j s

/-- The table for a level that only knows whether the robot is inside, with the greatest risk:
1/100 outside, 1 inside.

* the first argument: the only limit
* the second argument: the situation

The result is a number. -/
def greatest (_ : Unit) (s : Option Bool) : ℚ := if s = none then 1 / 100 else 1

/-- The table for somebody who sees the water passes the test.

The result is a proposition. -/
theorem fine_passes : prices.Tested cand harm fine := by
  decide +kernel

/-- **The greatest risk of a coarse situation is no table that passes the test**, though it is
nowhere too low: it rises when the robot goes inside, and nobody has paid for that.

The result is a proposition. -/
theorem greatest_fails : ¬ prices.Tested cand harm greatest := by
  decide +kernel

end Cellar

open Hierarchy in
/-- **Dearer prices cover what the robots can do in a hierarchy of models, too.** So the promises of
`Trial/Rules/FleetModels.lean` hold for checkers that do not see everything.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `J`, `St`: as in `Team.Covers` (implicit)
* `T`, `C`, `e`, `d`: the team, the candidates, what is counted, the arrangement (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `P`, `hP`: prices that cover what each robot can do
* `P'`, `h`, `h0`: prices that are at least as dear; the arrangement is free

The result is that the dearer prices cover it, too. -/
theorem Team.Covers.of_dearer {H A Rb Act B Γ Θ ι κ J : Type} {St : ι → Type}
    {T : Team H A Rb Act B Γ Θ ι St} [Fintype Rb] [DecidableEq Rb] [Fintype κ] [Nonempty κ]
    {C : κ → OpenHier H A (Rb → Act) ι St} {e : J → Sit ι St → ℝ}
    {d : Sit ι St → Rb → Act} {P P' : Prices (Sit ι St) Rb Act J}
    (hP : T.Covers C e d P) (h : P'.AsDearAs P) (h0 : ∀ j s i, P'.price j s i (d s i) = 0) :
    T.Covers C e d P' :=
  ⟨h.plan.trans hP.plan, h0, fun j s i x => (hP.nonneg j s i x).trans (h.price j s i x),
    fun s i x hs hx => hP.known s i x hs (h.known s i x hx), fun j s i x hs hx =>
      (hP.share j s i x hs (h.known s i x hx)).trans (by exact_mod_cast h.price j s i x)⟩

end SafeAgents
