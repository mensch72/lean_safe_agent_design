import Trial.AxiomPool.OthersTwoStateMeanPayoff

/-!
# Potential certificates for undiscounted mean-payoff games

A play records a state and an action at every time.  Fixing a memoryless
strategy for one player only restricts the actions at that player's states;
the other actions remain arbitrary at every time, so the opposing player may
use the whole history.  Relative-value identities and inequalities telescope
along such plays.  On a finite arena the potential correction divided by the
time horizon vanishes, yielding exact Cesàro limits and one-sided liminf/limsup
guarantees.
-/

namespace SafeAgents.Others.PotentialMeanPayoff

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff

variable {S A : Type*}

/-- An infinite valid play of a deterministic turn-based arena. -/
structure Play (G : Arena S A) (s : S) where
  state : ℕ → S
  action : ℕ → A
  state_zero : state 0 = s
  valid : ∀ n, G.valid (state n) (action n)
  state_succ : ∀ n, state (n + 1) = G.step (state n) (action n)

namespace Play

variable {G : Arena S A} {s : S}

/-- The reward earned on move `n`. -/
def rewardAt (p : Play G s) (n : ℕ) : ℝ :=
  G.reward (p.state n) (p.action n)

/-- Total reward over the first `n` moves. -/
noncomputable def rewardSum (p : Play G s) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, p.rewardAt k

/-- The first-`n` Cesàro average; its value at zero is zero. -/
noncomputable def cesaro (p : Play G s) (n : ℕ) : ℝ :=
  p.rewardSum n / (n : ℝ)

@[simp] theorem rewardSum_zero (p : Play G s) : p.rewardSum 0 = 0 := by
  simp [rewardSum]

theorem rewardSum_succ (p : Play G s) (n : ℕ) :
    p.rewardSum (n + 1) = p.rewardSum n + p.rewardAt n := by
  simp [rewardSum, Finset.sum_range_succ]

end Play

/-- If a sequence `u` converges to `a` and is eventually below `v`, then `a`
is below the liminf of `v`.  The absolute bound supplies the boundedness
side conditions needed for real-valued liminf. -/
lemma le_liminf_of_tendsto_of_eventually_le {u v : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (huv : ∀ᶠ n in atTop, u n ≤ v n)
    (hv : ∃ C : ℝ, ∀ n, |v n| ≤ C) :
    a ≤ liminf v atTop := by
  obtain ⟨C, hC⟩ := hv
  have hlower (n : ℕ) : -C ≤ v n := (abs_le.mp (hC n)).1
  have hupper (n : ℕ) : v n ≤ C := (abs_le.mp (hC n)).2
  rw [Filter.le_liminf_iff
    (Filter.isCoboundedUnder_ge_of_le atTop hupper)
    (Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x2 ≤ x1)
      ⟨-C, hlower⟩)]
  intro y hy
  filter_upwards [hu.eventually (Ioi_mem_nhds hy), huv] with n hn hle
  exact hn.trans_le hle

/-- If a sequence `u` converges to `a` and is eventually above `v`, then the
limsup of `v` is at most `a`. -/
lemma limsup_le_of_tendsto_of_eventually_le {u v : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (huv : ∀ᶠ n in atTop, v n ≤ u n)
    (hv : ∃ C : ℝ, ∀ n, |v n| ≤ C) :
    limsup v atTop ≤ a := by
  obtain ⟨C, hC⟩ := hv
  have hlower (n : ℕ) : -C ≤ v n := (abs_le.mp (hC n)).1
  have hupper (n : ℕ) : v n ≤ C := (abs_le.mp (hC n)).2
  rw [Filter.limsup_le_iff
    (Filter.isCoboundedUnder_le_of_le atTop hlower)
    (Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x1 ≤ x2)
      ⟨C, hupper⟩)]
  intro y hy
  filter_upwards [hu.eventually (Iio_mem_nhds hy), huv] with n hn hle
  exact hle.trans_lt hn

/-- Cesàro averages on a finite arena are uniformly bounded. -/
lemma exists_abs_cesaro_le [Fintype S] [Fintype A] (G : Arena S A) {s : S}
    (p : Play G s) : ∃ C : ℝ, ∀ n, |p.cesaro n| ≤ C := by
  obtain ⟨C, hC⟩ := Finite.exists_le
    (fun x : S × A => |G.reward x.1 x.2|)
  have hC0 : 0 ≤ C :=
    (abs_nonneg _).trans (hC (p.state 0, p.action 0))
  refine ⟨C, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    simpa [Play.cesaro] using hC0
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hden : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    rw [Play.cesaro, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have hsum : |p.rewardSum n| ≤ (n : ℝ) * C := by
      calc
        |p.rewardSum n| ≤ ∑ k ∈ range n, |p.rewardAt k| := by
          unfold Play.rewardSum
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ range n, C := by
          apply Finset.sum_le_sum
          intro k _hk
          simpa [Play.rewardAt] using hC (p.state k, p.action k)
        _ = (n : ℝ) * C := by simp
    simpa [mul_comm] using hsum

/-- The potential difference along a play, divided by the time horizon, tends
to zero on a finite state space. -/
lemma tendsto_potential_sub_div [Fintype S] (V : S → ℝ) {G : Arena S A} {s : S}
    (p : Play G s) :
    Tendsto (fun n => (V s - V (p.state n)) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun t => |V t|)
  have hbound (n : ℕ) :
      |(V s - V (p.state n)) / (n : ℝ)| ≤ (2 * C) / (n : ℝ) := by
    rw [abs_div]
    have hnabs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [hnabs]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    calc
      |V s - V (p.state n)| ≤ |V s| + |V (p.state n)| := by
        simpa [sub_eq_add_neg] using abs_add_le (V s) (-V (p.state n))
      _ ≤ C + C := add_le_add (hC s) (hC (p.state n))
      _ = 2 * C := by ring
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  have habs : Tendsto
      (fun n => |(V s - V (p.state n)) / (n : ℝ)|) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => abs_nonneg _) hbound
    exact tendsto_const_div_atTop_nhds_zero_nat (2 * C)
  simpa [Function.comp_def] using habs

/-! ## Exact relative-value identities -/

/-- Every valid edge satisfies the relative-value identity with mean `μ`. -/
def EdgeIdentity (G : Arena S A) (μ : ℝ) (V : S → ℝ) : Prop :=
  ∀ s a, G.valid s a →
    G.reward s a = μ + V s - V (G.step s a)

variable {G : Arena S A} {s : S}

/-- The relative-value identity telescopes over every finite prefix of every
valid play. -/
theorem rewardSum_eq_of_edgeIdentity (p : Play G s) {μ : ℝ} {V : S → ℝ}
    (hV : EdgeIdentity G μ V) (n : ℕ) :
    p.rewardSum n = (n : ℝ) * μ + V s - V (p.state n) := by
  induction n with
  | zero => simp [p.state_zero]
  | succ n ih =>
      rw [p.rewardSum_succ, ih]
      have h := hV (p.state n) (p.action n) (p.valid n)
      simp only [Play.rewardAt]
      rw [h, p.state_succ n]
      push_cast
      ring

/-- For a positive horizon, the Cesàro average is the certified mean plus a
potential correction. -/
theorem cesaro_eq_of_edgeIdentity (p : Play G s) {μ : ℝ} {V : S → ℝ}
    (hV : EdgeIdentity G μ V) {n : ℕ} (hn : 0 < n) :
    p.cesaro n = μ + (V s - V (p.state n)) / (n : ℝ) := by
  rw [Play.cesaro, rewardSum_eq_of_edgeIdentity p hV n]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp [hn0]
  ring

/-- An exact relative-value potential forces the Cesàro averages of **every**
valid play to converge to `μ`, independently of either player's strategy. -/
theorem tendsto_cesaro_of_edgeIdentity [Fintype S] (p : Play G s)
    {μ : ℝ} {V : S → ℝ} (hV : EdgeIdentity G μ V) :
    Tendsto (fun n => p.cesaro n) atTop (𝓝 μ) := by
  have hcorr := tendsto_potential_sub_div V p
  have hadd := hcorr.const_add μ
  have heq : (fun n => μ + (V s - V (p.state n)) / (n : ℝ)) =ᶠ[atTop]
      (fun n => p.cesaro n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (cesaro_eq_of_edgeIdentity p hV hn).symm
  have ht : Tendsto (fun n => p.cesaro n) atTop (𝓝 (μ + 0)) :=
    hadd.congr' heq
  simpa using ht

/-- Under an exact relative-value identity, every play has liminf `μ`. -/
theorem liminf_cesaro_eq_of_edgeIdentity [Fintype S] (p : Play G s)
    {μ : ℝ} {V : S → ℝ} (hV : EdgeIdentity G μ V) :
    liminf (fun n => p.cesaro n) atTop = μ :=
  (tendsto_cesaro_of_edgeIdentity p hV).liminf_eq

/-- Under an exact relative-value identity, every play has limsup `μ`. -/
theorem limsup_cesaro_eq_of_edgeIdentity [Fintype S] (p : Play G s)
    {μ : ℝ} {V : S → ℝ} (hV : EdgeIdentity G μ V) :
    limsup (fun n => p.cesaro n) atTop = μ :=
  (tendsto_cesaro_of_edgeIdentity p hV).limsup_eq

/-! ## One-sided potentials and memoryless certificates -/

/-- A memoryless strategy chooses a valid action at every state. -/
structure Strategy (G : Arena S A) where
  choose : S → A
  valid : ∀ s, G.valid s (choose s)

/-- A play follows `σ` at Max states; actions at Min states are unrestricted. -/
def FollowsMax (G : Arena S A) {s : S} (p : Play G s) (σ : Strategy G) : Prop :=
  ∀ n, G.owner (p.state n) = .max → p.action n = σ.choose (p.state n)

/-- A play follows `τ` at Min states; actions at Max states are unrestricted. -/
def FollowsMin (G : Arena S A) {s : S} (p : Play G s) (τ : Strategy G) : Prop :=
  ∀ n, G.owner (p.state n) = .min → p.action n = τ.choose (p.state n)

/-- A lower potential and a Max strategy certify mean payoff at least `μ`.
Max's selected edges satisfy the inequality, and every valid Min edge does. -/
def MaxLowerCertificate (G : Arena S A) (μ : ℝ) (V : S → ℝ)
    (σ : Strategy G) : Prop :=
  (∀ s, G.owner s = .max →
    μ + V s - V (G.step s (σ.choose s)) ≤ G.reward s (σ.choose s)) ∧
  (∀ s a, G.owner s = .min → G.valid s a →
    μ + V s - V (G.step s a) ≤ G.reward s a)

/-- An upper potential and a Min strategy certify mean payoff at most `μ`.
Min's selected edges satisfy the inequality, and every valid Max edge does. -/
def MinUpperCertificate (G : Arena S A) (μ : ℝ) (V : S → ℝ)
    (τ : Strategy G) : Prop :=
  (∀ s, G.owner s = .min →
    G.reward s (τ.choose s) ≤ μ + V s - V (G.step s (τ.choose s))) ∧
  (∀ s a, G.owner s = .max → G.valid s a →
    G.reward s a ≤ μ + V s - V (G.step s a))

/-- One move of a play following a Max lower certificate has the required
relative-value inequality. -/
theorem edge_lower_of_maxCertificate {G : Arena S A} {s : S} (p : Play G s)
    {μ : ℝ} {V : S → ℝ} {σ : Strategy G}
    (hV : MaxLowerCertificate G μ V σ) (hp : FollowsMax G p σ) (n : ℕ) :
    μ + V (p.state n) - V (p.state (n + 1)) ≤ p.rewardAt n := by
  simp only [Play.rewardAt]
  rw [p.state_succ n]
  cases howner : G.owner (p.state n) with
  | max =>
      rw [hp n howner]
      exact hV.1 _ howner
  | min =>
      exact hV.2 _ _ howner (p.valid n)

/-- One move of a play following a Min upper certificate has the dual
relative-value inequality. -/
theorem edge_upper_of_minCertificate {G : Arena S A} {s : S} (p : Play G s)
    {μ : ℝ} {V : S → ℝ} {τ : Strategy G}
    (hV : MinUpperCertificate G μ V τ) (hp : FollowsMin G p τ) (n : ℕ) :
    p.rewardAt n ≤ μ + V (p.state n) - V (p.state (n + 1)) := by
  simp only [Play.rewardAt]
  rw [p.state_succ n]
  cases howner : G.owner (p.state n) with
  | max =>
      exact hV.2 _ _ howner (p.valid n)
  | min =>
      rw [hp n howner]
      exact hV.1 _ howner

/-- A Max lower certificate telescopes to a lower bound on every finite
reward sum, against every play following the certified strategy. -/
theorem rewardSum_lower_of_maxCertificate {G : Arena S A} {s : S} (p : Play G s)
    {μ : ℝ} {V : S → ℝ} {σ : Strategy G}
    (hV : MaxLowerCertificate G μ V σ) (hp : FollowsMax G p σ) (n : ℕ) :
    (n : ℝ) * μ + V s - V (p.state n) ≤ p.rewardSum n := by
  induction n with
  | zero => simp [p.state_zero]
  | succ n ih =>
      rw [p.rewardSum_succ]
      have h := edge_lower_of_maxCertificate p hV hp n
      push_cast
      linarith

/-- A Min upper certificate telescopes to an upper bound on every finite
reward sum, against every play following the certified strategy. -/
theorem rewardSum_upper_of_minCertificate {G : Arena S A} {s : S} (p : Play G s)
    {μ : ℝ} {V : S → ℝ} {τ : Strategy G}
    (hV : MinUpperCertificate G μ V τ) (hp : FollowsMin G p τ) (n : ℕ) :
    p.rewardSum n ≤ (n : ℝ) * μ + V s - V (p.state n) := by
  induction n with
  | zero => simp [p.state_zero]
  | succ n ih =>
      rw [p.rewardSum_succ]
      have h := edge_upper_of_minCertificate p hV hp n
      push_cast
      linarith

/-- The certified mean plus the normalized potential correction. -/
noncomputable def potentialAverage {G : Arena S A} {s : S} (p : Play G s)
    (μ : ℝ) (V : S → ℝ) (n : ℕ) : ℝ :=
  μ + (V s - V (p.state n)) / (n : ℝ)

/-- The normalized potential correction vanishes, so `potentialAverage` tends
to the certified mean. -/
theorem tendsto_potentialAverage [Fintype S] {G : Arena S A} {s : S}
    (p : Play G s) (μ : ℝ) (V : S → ℝ) :
    Tendsto (fun n => potentialAverage p μ V n) atTop (𝓝 μ) := by
  have h := (tendsto_potential_sub_div V p).const_add μ
  simpa [potentialAverage] using h

/-- Finite-horizon form of the Max lower guarantee. -/
theorem cesaro_lower_of_maxCertificate {G : Arena S A} {s : S} (p : Play G s)
    {μ : ℝ} {V : S → ℝ} {σ : Strategy G}
    (hV : MaxLowerCertificate G μ V σ) (hp : FollowsMax G p σ)
    {n : ℕ} (hn : 0 < n) :
    potentialAverage p μ V n ≤ p.cesaro n := by
  have hden : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Play.cesaro, le_div_iff₀ hden]
  have heq : potentialAverage p μ V n * (n : ℝ) =
      (n : ℝ) * μ + V s - V (p.state n) := by
    simp only [potentialAverage]
    field_simp [ne_of_gt hden]
    ring
  rw [heq]
  exact rewardSum_lower_of_maxCertificate p hV hp n

/-- Finite-horizon form of the Min upper guarantee. -/
theorem cesaro_upper_of_minCertificate {G : Arena S A} {s : S} (p : Play G s)
    {μ : ℝ} {V : S → ℝ} {τ : Strategy G}
    (hV : MinUpperCertificate G μ V τ) (hp : FollowsMin G p τ)
    {n : ℕ} (hn : 0 < n) :
    p.cesaro n ≤ potentialAverage p μ V n := by
  have hden : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Play.cesaro, div_le_iff₀ hden]
  have heq : potentialAverage p μ V n * (n : ℝ) =
      (n : ℝ) * μ + V s - V (p.state n) := by
    simp only [potentialAverage]
    field_simp [ne_of_gt hden]
    ring
  rw [heq]
  exact rewardSum_upper_of_minCertificate p hV hp n

/-- **Max lower-potential theorem.**  The memoryless strategy in the
certificate forces liminf at least `μ` against every valid play following it;
Min's actions may vary arbitrarily with the history. -/
theorem liminf_cesaro_ge_of_maxCertificate [Fintype S] [Fintype A]
    {G : Arena S A} {s : S} (p : Play G s) {μ : ℝ} {V : S → ℝ}
    {σ : Strategy G} (hV : MaxLowerCertificate G μ V σ)
    (hp : FollowsMax G p σ) :
    μ ≤ liminf (fun n => p.cesaro n) atTop := by
  refine le_liminf_of_tendsto_of_eventually_le
    (u := fun n => potentialAverage p μ V n) (v := fun n => p.cesaro n)
    (tendsto_potentialAverage p μ V) ?_ (exists_abs_cesaro_le G p)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact cesaro_lower_of_maxCertificate p hV hp hn

/-- **Min upper-potential theorem.**  The memoryless strategy in the
certificate forces limsup at most `μ` against every valid play following it;
Max's actions may vary arbitrarily with the history. -/
theorem limsup_cesaro_le_of_minCertificate [Fintype S] [Fintype A]
    {G : Arena S A} {s : S} (p : Play G s) {μ : ℝ} {V : S → ℝ}
    {τ : Strategy G} (hV : MinUpperCertificate G μ V τ)
    (hp : FollowsMin G p τ) :
    limsup (fun n => p.cesaro n) atTop ≤ μ := by
  refine limsup_le_of_tendsto_of_eventually_le
    (u := fun n => potentialAverage p μ V n) (v := fun n => p.cesaro n)
    (tendsto_potentialAverage p μ V) ?_ (exists_abs_cesaro_le G p)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact cesaro_upper_of_minCertificate p hV hp hn

/-! ## Strategy profiles and determinacy -/

/-- The action chosen by a memoryless strategy profile. -/
def profileAction (G : Arena S A) (σ τ : Strategy G) (s : S) : A :=
  match G.owner s with
  | .max => σ.choose s
  | .min => τ.choose s

/-- The state sequence generated by a memoryless strategy profile. -/
def profileState (G : Arena S A) (σ τ : Strategy G) (s : S) : ℕ → S
  | 0 => s
  | n + 1 => G.step (profileState G σ τ s n)
      (profileAction G σ τ (profileState G σ τ s n))

/-- The valid infinite play generated by a memoryless strategy profile. -/
def profilePlay (G : Arena S A) (σ τ : Strategy G) (s : S) : Play G s where
  state := profileState G σ τ s
  action n := profileAction G σ τ (profileState G σ τ s n)
  state_zero := rfl
  valid n := by
    cases h : G.owner (profileState G σ τ s n) with
    | max =>
        simpa [profileAction, h] using σ.valid (profileState G σ τ s n)
    | min =>
        simpa [profileAction, h] using τ.valid (profileState G σ τ s n)
  state_succ _ := rfl

/-- The profile play follows Max's component at every Max state. -/
theorem followsMax_profilePlay (G : Arena S A) (σ τ : Strategy G) (s : S) :
    FollowsMax G (profilePlay G σ τ s) σ := by
  intro n hn
  change G.owner (profileState G σ τ s n) = .max at hn
  change profileAction G σ τ (profileState G σ τ s n) = σ.choose (profileState G σ τ s n)
  simp [profileAction, hn]

/-- The profile play follows Min's component at every Min state. -/
theorem followsMin_profilePlay (G : Arena S A) (σ τ : Strategy G) (s : S) :
    FollowsMin G (profilePlay G σ τ s) τ := by
  intro n hn
  change G.owner (profileState G σ τ s n) = .min at hn
  change profileAction G σ τ (profileState G σ τ s n) = τ.choose (profileState G σ τ s n)
  simp [profileAction, hn]

/-- **Potential determinacy.**  Matching lower and upper certificates at the
same mean give a memoryless Max guarantee and a memoryless Min guarantee from
every initial state.  Each guarantee holds against all history-dependent
opposing plays, not merely memoryless ones. -/
theorem meanPayoff_determinacy_of_potentials [Fintype S] [Fintype A]
    {G : Arena S A} {μ : ℝ} {V W : S → ℝ} {σ τ : Strategy G}
    (hσ : MaxLowerCertificate G μ V σ) (hτ : MinUpperCertificate G μ W τ) (s : S) :
    (∀ p : Play G s, FollowsMax G p σ →
      μ ≤ liminf (fun n => p.cesaro n) atTop) ∧
    (∀ p : Play G s, FollowsMin G p τ →
      limsup (fun n => p.cesaro n) atTop ≤ μ) :=
  ⟨fun _p hp => liminf_cesaro_ge_of_maxCertificate _p hσ hp,
    fun _p hp => limsup_cesaro_le_of_minCertificate _p hτ hp⟩

/-- When both players use strategies from matching certificates, their profile
play has exact Cesàro liminf and limsup `μ`. -/
theorem profile_liminf_eq_and_limsup_eq_of_potentials [Fintype S] [Fintype A]
    {G : Arena S A} {μ : ℝ} {V W : S → ℝ} {σ τ : Strategy G}
    (hσ : MaxLowerCertificate G μ V σ) (hτ : MinUpperCertificate G μ W τ) (s : S) :
    liminf (fun n => (profilePlay G σ τ s).cesaro n) atTop = μ ∧
    limsup (fun n => (profilePlay G σ τ s).cesaro n) atTop = μ := by
  have hlow := liminf_cesaro_ge_of_maxCertificate
    (profilePlay G σ τ s) hσ (followsMax_profilePlay G σ τ s)
  have hupp := limsup_cesaro_le_of_minCertificate
    (profilePlay G σ τ s) hτ (followsMin_profilePlay G σ τ s)
  obtain ⟨C, hC⟩ := exists_abs_cesaro_le G (profilePlay G σ τ s)
  have hle : liminf (fun n => (profilePlay G σ τ s).cesaro n) atTop ≤
      limsup (fun n => (profilePlay G σ τ s).cesaro n) atTop := by
    apply Filter.liminf_le_limsup
    · refine Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x1 ≤ x2) ⟨C, ?_⟩
      intro n
      exact (abs_le.mp (hC n)).2
    · refine Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x2 ≤ x1) ⟨-C, ?_⟩
      intro n
      exact (abs_le.mp (hC n)).1
  exact ⟨le_antisymm (hle.trans hupp) hlow, le_antisymm hupp (hlow.trans hle)⟩

/-! ## The existing two-state arena solved by a potential pair -/

section TwoStateExample

open SafeAgents.Others.TwoStateMeanPayoff

/-- The two-state arena from `OthersTwoStateMeanPayoff`. -/
abbrev twoStateArena : Arena Bool Bool := TwoStateMeanPayoff.arena

/-- Turn an action function on the two-state arena into a valid memoryless
strategy; all actions are valid there. -/
def strategyOf (f : Bool → Bool) : Strategy twoStateArena where
  choose := f
  valid _ := trivial

/-- Max moves to `true`, as in `TwoStateMeanPayoff.maxCycle`. -/
abbrev maxStrategy : Strategy twoStateArena := strategyOf TwoStateMeanPayoff.maxCycle

/-- Min moves to `false`, as in `TwoStateMeanPayoff.minCycle`. -/
abbrev minStrategy : Strategy twoStateArena := strategyOf TwoStateMeanPayoff.minCycle

/-- A relative-value potential for mean `1 / 2`. -/
noncomputable def potential (s : Bool) : ℝ := cond s 0 (1 / 2)

@[simp] theorem potential_false : potential false = 1 / 2 := rfl
@[simp] theorem potential_true : potential true = 0 := rfl

/-- Max's cycle strategy and `potential` form a lower certificate at `1 / 2`. -/
theorem twoState_maxLowerCertificate :
    MaxLowerCertificate twoStateArena (1 / 2) potential maxStrategy := by
  constructor
  · intro s hs
    cases s <;> norm_num [maxStrategy, strategyOf, potential, twoStateArena,
      TwoStateMeanPayoff.maxCycle, TwoStateMeanPayoff.arena] at *
  · intro s a _hs _ha
    cases s <;> cases a <;> norm_num [potential, twoStateArena,
      TwoStateMeanPayoff.arena] at *

/-- Min's cycle strategy and the same potential form an upper certificate at
`1 / 2`. -/
theorem twoState_minUpperCertificate :
    MinUpperCertificate twoStateArena (1 / 2) potential minStrategy := by
  constructor
  · intro s hs
    cases s <;> norm_num [minStrategy, strategyOf, potential, twoStateArena,
      TwoStateMeanPayoff.minCycle, TwoStateMeanPayoff.arena] at *
  · intro s a _hs _ha
    cases s <;> cases a <;> norm_num [potential, twoStateArena,
      TwoStateMeanPayoff.arena] at *

/-- The potential pair solves the two-state arena at mean `1 / 2`, with the
same history-independent guarantees as the general determinacy theorem. -/
theorem twoState_meanPayoff_determinacy (s : Bool) :
    (∀ p : Play twoStateArena s, FollowsMax twoStateArena p maxStrategy →
      (1 : ℝ) / 2 ≤ liminf (fun n => p.cesaro n) atTop) ∧
    (∀ p : Play twoStateArena s, FollowsMin twoStateArena p minStrategy →
      limsup (fun n => p.cesaro n) atTop ≤ (1 : ℝ) / 2) :=
  meanPayoff_determinacy_of_potentials
    twoState_maxLowerCertificate twoState_minUpperCertificate s

/-- The general profile action is definitionally the existing two-state
`action` after cases on the Boolean state. -/
theorem profileAction_strategyOf (σ τ : Bool → Bool) (s : Bool) :
    profileAction twoStateArena (strategyOf σ) (strategyOf τ) s =
      TwoStateMeanPayoff.action σ τ s := by
  cases s <;> rfl

/-- The general profile state sequence agrees with the existing two-state
`play` for arbitrary action functions. -/
theorem profileState_strategyOf (σ τ : Bool → Bool) (s : Bool) (n : ℕ) :
    profileState twoStateArena (strategyOf σ) (strategyOf τ) s n =
      TwoStateMeanPayoff.play σ τ n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [profileState, TwoStateMeanPayoff.play, ih,
        TwoStateMeanPayoff.next, profileAction_strategyOf]

/-- The general profile Cesàro average agrees with the existing two-state
`cesaro` for arbitrary action functions. -/
theorem profilePlay_cesaro_strategyOf (σ τ : Bool → Bool) (s : Bool) (n : ℕ) :
    (profilePlay twoStateArena (strategyOf σ) (strategyOf τ) s).cesaro n =
      TwoStateMeanPayoff.cesaro σ τ s n := by
  have hsum : (profilePlay twoStateArena (strategyOf σ) (strategyOf τ) s).rewardSum n =
      TwoStateMeanPayoff.rewardSum σ τ s n := by
    simp only [Play.rewardSum, TwoStateMeanPayoff.rewardSum]
    apply Finset.sum_congr rfl
    intro k _hk
    change twoStateArena.reward (profileState twoStateArena (strategyOf σ) (strategyOf τ) s k)
      (profileAction twoStateArena (strategyOf σ) (strategyOf τ)
        (profileState twoStateArena (strategyOf σ) (strategyOf τ) s k)) = _
    rw [profileState_strategyOf, profileAction_strategyOf]
    rfl
  simp only [Play.cesaro, TwoStateMeanPayoff.cesaro, hsum]

/-- **Comparison with `OthersTwoStateMeanPayoff`.**  The new potential pair
recovers exactly the existing `meanPayoff_main` conclusion for its explicit
cycle strategies and arbitrary opposing action functions. -/
theorem twoState_meanPayoff_main (s : Bool) :
    (∀ τ : Bool → Bool,
      (1 : ℝ) / 2 ≤ liminf
        (fun n => TwoStateMeanPayoff.cesaro TwoStateMeanPayoff.maxCycle τ s n) atTop) ∧
    (∀ σ : Bool → Bool,
      limsup (fun n => TwoStateMeanPayoff.cesaro σ TwoStateMeanPayoff.minCycle s n) atTop ≤
        (1 : ℝ) / 2) := by
  constructor
  · intro τ
    have h := (twoState_meanPayoff_determinacy s).1
      (profilePlay twoStateArena maxStrategy (strategyOf τ) s)
      (followsMax_profilePlay twoStateArena maxStrategy (strategyOf τ) s)
    have heq : (fun n => (profilePlay twoStateArena maxStrategy (strategyOf τ) s).cesaro n) =
        (fun n => TwoStateMeanPayoff.cesaro TwoStateMeanPayoff.maxCycle τ s n) := by
      funext n
      exact profilePlay_cesaro_strategyOf TwoStateMeanPayoff.maxCycle τ s n
    rw [heq] at h
    exact h
  · intro σ
    have h := (twoState_meanPayoff_determinacy s).2
      (profilePlay twoStateArena (strategyOf σ) minStrategy s)
      (followsMin_profilePlay twoStateArena (strategyOf σ) minStrategy s)
    have heq : (fun n => (profilePlay twoStateArena (strategyOf σ) minStrategy s).cesaro n) =
        (fun n => TwoStateMeanPayoff.cesaro σ TwoStateMeanPayoff.minCycle s n) := by
      funext n
      exact profilePlay_cesaro_strategyOf σ TwoStateMeanPayoff.minCycle s n
    rw [heq] at h
    exact h

end TwoStateExample

end SafeAgents.Others.PotentialMeanPayoff
