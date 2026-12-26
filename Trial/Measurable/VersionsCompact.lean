import Trial.Measurable.VersionsCompactAhead

/-!
# Actions that form a continuum, such as the angle of a steering wheel

In the library each state offers finitely many actions.  Here the actions form a compact metric
space `A`, and chances, rewards and discounts of each move are continuous in the action
(`CompactMenu`, in `Trial/Measurable/VersionsCompactAhead.lean`).  The number of moves is `n`, and
finitely or countably many states can be reached from each state.

* A best behaviour exists (`exists_best`), and it needs to know the state and the number of moves
  left only: no behaviour that draws lots and remembers all that has happened gets more
  (`behave_le_best`).
* **Finer and finer finite menus** have best values that tend to the best value with all actions
  (`tendsto_bestOn`): it is enough that the greatest distance of an action from the menu tends to 0.
-/

namespace SafeAgents

open Filter Topology

namespace CompactMenu

variable {X A : Type} [MetricSpace A] (M : CompactMenu X A)

omit [MetricSpace A] in
/-- A mean of numbers between `-c` and `c` is between them, and a mean of numbers up to `c` is at
most `c`.

* `A`: the actions
* `[MetricSpace A]`: distances between the actions
* `d`: the law
* `hd`: the hypothesis that it is a probability
* `f`: the numbers
* `c`: the bound
* `h`: the hypothesis that it is one

The result is the bound for the mean. -/
theorem expect_le_of_le {d : FinDist ℝ A} (hd : d.IsProb) {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) :
    d.expect f ≤ c := by
  have h1 : d.expect f ≤ d.expect fun _ => c := by
    rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp]
    exact Meas.expect_mono hd.1.toFinsupp fun a _ => h a
  have h2 : (d.expect fun _ => c) = d.mass * c := by
    simp only [FinDist.mass, FinDist.expect, smul_eq_mul]
    exact List.sum_map_mul_right (l := d.entries) (f := Prod.snd) (r := c)
  rwa [h2, hd.2, one_mul] at h1

variable [Nonempty A]

/-- The best value is bounded.

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `[Nonempty A]`: the actions are not empty
* `n`: the number of moves left
* `x`: the state

The result is the bound. -/
theorem abs_best_le (n : ℕ) : ∀ x, |M.best n x| ≤ (n + 1) * M.bound := by
  induction n with
  | zero => intro x; simpa [best] using M.final_le x
  | succ n ih =>
    intro x
    have h := M.abs_ahead_le ih x
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hb : BddAbove (Set.range (M.ahead (M.best n) x)) :=
      ⟨_, by rintro _ ⟨a, rfl⟩; exact (abs_le.1 (h a)).2⟩
    rw [abs_le, best]
    push_cast
    constructor
    · exact le_trans (by linarith) ((abs_le.1 (h a₀)).1.trans (le_ciSup hb a₀))
    · exact (ciSup_le fun a => (abs_le.1 (h a)).2).trans (by linarith)

variable [CompactSpace A]

/-- **Some action is best**, whatever later states are worth, as long as this is bounded.

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `[Nonempty A]`: the actions are not empty
* `[CompactSpace A]`: the actions form a compact space
* `v`: what the states are worth afterwards
* `B`: a bound on it
* `hv`: the hypothesis that it is one
* `x`: the state

The result is such an action. -/
theorem exists_max {B : ℝ} {v : X → ℝ} (hv : ∀ y, |v y| ≤ B) (x : X) :
    ∃ a, ∀ b, M.ahead v x b ≤ M.ahead v x a := by
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (M.continuous_ahead hv x).continuousOn
  exact ⟨a, fun b => ha (Set.mem_univ b)⟩

omit [CompactSpace A] in
/-- **No behaviour gets more than the best value**, also with lots and with a memory for all that
has happened.

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `[Nonempty A]`: the actions are not empty
* `π`: the behaviour
* `hπ`: the hypothesis that its laws are probabilities
* `n`: the number of moves left
* `h`: the past
* `x`: the state

The result is that its value is bounded and at most the best one. -/
theorem behave_le_best (π : List (X × A) → X → FinDist ℝ A) (hπ : ∀ h x, (π h x).IsProb) (n : ℕ) :
    ∀ h x, |M.behave π n h x| ≤ (n + 1) * M.bound ∧ M.behave π n h x ≤ M.best n x := by
  induction n with
  | zero => intro h x; simpa [behave, best] using M.final_le x
  | succ n ih =>
    intro h x
    have h1 := fun a => M.abs_ahead_le (fun y => (ih (h ++ [(x, a)]) y).1) x a
    have hb : BddAbove (Set.range (M.ahead (M.best n) x)) :=
      ⟨_, by rintro _ ⟨a, rfl⟩; exact (abs_le.1 (M.abs_ahead_le (M.abs_best_le n) x a)).2⟩
    have hneg : -(M.behave π (n + 1) h x) ≤ M.bound + (n + 1) * M.bound := by
      rw [behave, ← neg_one_mul, ← FinDist.expect_toFinsupp, ← smul_eq_mul, ← Meas.expect_smul_fun,
        FinDist.expect_toFinsupp]
      exact expect_le_of_le (hπ h x) fun a => by
        rw [neg_one_smul]; linarith [(abs_le.1 (h1 a)).1]
    refine ⟨abs_le.2 ⟨by push_cast; linarith, ?_⟩, ?_⟩
    · rw [behave]
      exact expect_le_of_le (hπ h x) fun a => by push_cast; linarith [(abs_le.1 (h1 a)).2]
    · rw [behave, best]
      refine expect_le_of_le (hπ h x) fun a => le_trans ?_ (le_ciSup hb a)
      exact Summable.tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (ih _ y).2 (M.discount_nonneg x a y)) _) (M.chance_nonneg x a y))
        (M.summable_ahead (fun y => (ih _ y).1) x a) (M.summable_ahead (M.abs_best_le n) x a)

/-- **A best behaviour exists**: it draws no lots and reads only the state and the number of moves
left.

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `[Nonempty A]`: the actions are not empty
* `[CompactSpace A]`: the actions form a compact space
* `N`: the number of moves of the play

The result is a rule whose value is the best one, from every past and state with `n` moves left. -/
theorem exists_best (N : ℕ) : ∃ f : ℕ → X → A, ∀ n h x, h.length + n = N →
    M.behave (fun h x => FinDist.pure (f (N - h.length) x)) n h x = M.best n x := by
  choose f hf using fun n x => M.exists_max (M.abs_best_le n) x
  refine ⟨fun n => f (n - 1), fun n => ?_⟩
  induction n with
  | zero => intro h x _; rfl
  | succ n ih =>
    intro h x hN
    have h1 : N - h.length - 1 = n := by omega
    rw [behave, FinDist.expect_pure]
    change M.ahead (M.behave (fun h x => FinDist.pure (f (N - h.length - 1) x)) n
      (h ++ [(x, f (N - h.length - 1) x)])) x (f (N - h.length - 1) x) = _
    rw [h1, best]
    have h2 : (fun y => M.behave (fun h x => FinDist.pure (f (N - h.length - 1) x)) n
        (h ++ [(x, f n x)]) y) = M.best n := funext fun y => ih _ y (by simp; omega)
    exact (congrArg (fun v => M.ahead v x (f n x)) h2).trans (le_antisymm
      (le_ciSup (f := M.ahead (M.best n) x) ⟨_, by rintro _ ⟨a, rfl⟩; exact hf n x a⟩ (f n x))
      (ciSup_le (hf n x)))

/-- **Finer and finer finite menus have best values that tend to the best value.**

* `M`: the model
* `X`, `A`: the states and the actions
* `[MetricSpace A]`: distances between the actions
* `[Nonempty A]`: the actions are not empty
* `[CompactSpace A]`: the actions form a compact space
* `F`: the menus
* `hF`: the hypothesis that the greatest distance of an action from the menu tends to 0
* `n`: the number of moves left
* `x`: the state

The result is the limit. -/
theorem tendsto_bestOn {F : ℕ → Finset A}
    (hF : ∀ ε > 0, ∀ᶠ k in atTop, ∀ a, ∃ b ∈ F k, dist a b < ε) (n : ℕ) :
    ∀ x, Tendsto (fun k => M.bestOn (F k) n x) atTop (𝓝 (M.best n x)) ∧
      ∀ᶠ k in atTop, ∀ x, |M.bestOn (F k) n x| ≤ (n + 1) * M.bound := by
  have hne : ∀ᶠ k in atTop, Nonempty (F k) := by
    filter_upwards [hF 1 one_pos] with k hk
    obtain ⟨b, hb, -⟩ := hk (Classical.arbitrary A)
    exact ⟨⟨b, hb⟩⟩
  induction n with
  | zero => exact fun x => ⟨tendsto_const_nhds, .of_forall fun k x => by
      simpa [bestOn] using M.final_le x⟩
  | succ n ih =>
    intro x
    have hbd := (ih x).2
    have hbk : ∀ᶠ k in atTop, ∀ x, |M.bestOn (F k) (n + 1) x| ≤ ((n + 1 : ℕ) + 1) * M.bound := by
      filter_upwards [hbd, hne] with k hk ⟨⟨a₀, ha₀⟩⟩ x
      have h := M.abs_ahead_le hk x
      have hb : BddAbove (Set.range fun a : F k => M.ahead (M.bestOn (F k) n) x a) :=
        ⟨_, by rintro _ ⟨a, rfl⟩; exact (abs_le.1 (h a)).2⟩
      have : Nonempty (F k) := ⟨⟨a₀, ha₀⟩⟩
      rw [abs_le, bestOn]
      push_cast
      constructor
      · exact le_trans (by linarith) ((abs_le.1 (h a₀)).1.trans (le_ciSup hb ⟨a₀, ha₀⟩))
      · exact (ciSup_le fun a : F k => (abs_le.1 (h a)).2).trans (by linarith)
    refine ⟨?_, hbk⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C := M.bound + (n + 1) * M.bound with hC
    have hC0 : 0 ≤ C := by have := M.bound_nonneg x; positivity
    obtain ⟨s, hs⟩ := M.exists_carrier x (ε := ε / 8 / (C + 1)) (by positivity)
    have hsum : ∀ᶠ k in atTop, ∑ y ∈ s, |M.bestOn (F k) n y - M.best n y| < ε / 8 := by
      have : Tendsto (fun k => ∑ y ∈ s, |M.bestOn (F k) n y - M.best n y|) atTop (𝓝 0) := by
        rw [← Finset.sum_const_zero (s := s)]
        exact tendsto_finsetSum _ fun y _ => by
          simpa using (((ih y).1.sub_const (M.best n y)).abs)
      exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨a, ha⟩ := M.exists_max (M.abs_best_le n) x
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 (M.continuous_ahead (M.abs_best_le n) x) a
      (ε / 8) (by positivity)
    filter_upwards [hsum, hF δ hδ, hbd, hne] with k hk1 hk2 hk3 hk4
    have hclose : ∀ b, |M.ahead (M.bestOn (F k) n) x b - M.ahead (M.best n) x b|
        ≤ 3 * (ε / 8) := by
      intro b
      refine (M.abs_ahead_sub_le (M.abs_best_le n) hk3 x b s).trans ?_
      have h1 : (1 - ∑ y ∈ s, M.chance x b y) * C ≤ ε / 8 := by
        calc _ ≤ ε / 8 / (C + 1) * C := mul_le_mul_of_nonneg_right (hs b) hC0
          _ ≤ ε / 8 / (C + 1) * (C + 1) := by gcongr; linarith
          _ = ε / 8 := div_mul_cancel₀ _ (by positivity)
      linarith
    have hbest : M.best (n + 1) x = M.ahead (M.best n) x a := le_antisymm (ciSup_le ha)
      (le_ciSup (f := M.ahead (M.best n) x) ⟨_, by rintro _ ⟨b, rfl⟩; exact ha b⟩ a)
    obtain ⟨b, hb, hab⟩ := hk2 a
    have hup : ∀ c : F k, M.ahead (M.bestOn (F k) n) x c ≤ M.ahead (M.best n) x a + 3 * (ε / 8) :=
      fun c => by linarith [(abs_le.1 (hclose c)).2, ha c]
    have h2 : M.ahead (M.bestOn (F k) n) x b ≤ M.bestOn (F k) (n + 1) x :=
      le_ciSup (f := fun a : F k => M.ahead (M.bestOn (F k) n) x a)
        ⟨_, by rintro _ ⟨c, rfl⟩; exact hup c⟩ ⟨b, hb⟩
    have h3 : M.bestOn (F k) (n + 1) x ≤ M.ahead (M.best n) x a + 3 * (ε / 8) := ciSup_le hup
    have h4 := hcont b (by rwa [dist_comm])
    rw [Real.dist_eq, abs_lt] at h4
    rw [Real.dist_eq, hbest, abs_lt]
    constructor <;> linarith [(abs_le.1 (hclose b)).1, h4.1, h4.2]

end CompactMenu

end SafeAgents
