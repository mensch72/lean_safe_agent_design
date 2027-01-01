import Trial.AxiomPool.OthersMeanPayoffHistoryOptimality

/-!
# Energy games with arbitrary history-dependent strategies

This file adds a finite-history strategy API to the turn-based arenas of
`OthersMeanPayoff`.  A history is the list of state/action pairs already
played; the current state is supplied separately to the strategy.  The main
results reduce history-dependent energy winning to the sign of the existing
memoryless mean-payoff value, and then use the closed-walk energy criterion.
-/

namespace SafeAgents.Others.EnergyHistoryDeterminacy

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.HistoryOptimality
open SafeAgents.Others.ClosedWalkOptimality
open SafeAgents.Others.MeanPayoffDeterminacy
open SafeAgents.Others.MeanPayoffHistoryOptimality
open SafeAgents.Others.JointProfile (FollowsFixedMin)

variable {S A : Type*}

/-! ## Finite walks and history-dependent strategies -/

/-- A finite valid walk, with no restriction on either player's actions. -/
def ValidWalk (G : Arena S A) : S → List (S × A) → Prop
  | _s, [] => True
  | s, (t, a) :: l =>
      t = s ∧ G.valid s a ∧ ValidWalk G (G.step s a) l

@[simp] theorem validWalk_nil (G : Arena S A) (s : S) :
    ValidWalk G s [] := by
  simp [ValidWalk]

@[simp] theorem validWalk_cons (G : Arena S A) (s t : S) (a : A)
    (l : List (S × A)) :
    ValidWalk G s ((t, a) :: l) ↔
      t = s ∧ G.valid s a ∧ ValidWalk G (G.step s a) l := by
  rfl

/-- Concatenation of valid walks. -/
theorem validWalk_append (G : Arena S A) (s : S)
    (l₁ l₂ : List (S × A)) :
    ValidWalk G s (l₁ ++ l₂) ↔
      ValidWalk G s l₁ ∧ ValidWalk G (endState G s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [ValidWalk]
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [List.cons_append, validWalk_cons, endState_cons]
      rw [ih]
      tauto

/-- Every prefix of a valid infinite play is a valid finite walk. -/
theorem validWalk_playPrefix {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    ValidWalk G s (playPrefix p n) := by
  induction n with
  | zero => simp [ValidWalk]
  | succ n ih =>
      rw [playPrefix_succ, validWalk_append]
      refine ⟨ih, ?_⟩
      rw [endState_playPrefix, validWalk_cons]
      exact ⟨rfl, p.valid n, validWalk_nil G _⟩

/-- A strategy depending on the finite edge history and the current state.
The validity field is required only at states owned by `pl`. -/
structure HistoryStrategy (G : Arena S A) (s : S) (pl : Player) where
  choose : List (S × A) → S → A
  valid : ∀ l : List (S × A), ValidWalk G s l →
    G.owner (endState G s l) = pl →
    G.valid (endState G s l) (choose l (endState G s l))

/-- A play follows a history-dependent strategy at the states of player `pl`. -/
def FollowsHistory (G : Arena S A) {s : S} (p : Play G s) (pl : Player)
    (σH : HistoryStrategy G s pl) : Prop :=
  ∀ n, G.owner (p.state n) = pl →
    p.action n = σH.choose (playPrefix p n) (p.state n)

/-- Safety of a history-dependent Max strategy against every valid opposing
play, hence against arbitrary history-dependent Min choices. -/
def HistoryMaxSafe (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (c : ℝ) : Prop :=
  ∀ p : Play G s, FollowsHistory G p .max σH →
    ∀ n, 0 ≤ c + p.rewardSum n

/-- A history-dependent Min strategy exhausts every credit on every play
following it. -/
def HistoryMinForce (G : Arena S A) {s : S}
    (τH : HistoryStrategy G s .min) : Prop :=
  ∀ p : Play G s, FollowsHistory G p .min τH →
    ∀ c : ℝ, ∃ n : ℕ, c + p.rewardSum n < 0

/-- The dual forcing predicate for a memoryless Min function. -/
def FixedMinForce (G : Arena S A) {s : S} (τ : S → A) : Prop :=
  ∀ p : Play G s, FollowsFixedMin G p τ →
    ∀ c : ℝ, ∃ n : ℕ, c + p.rewardSum n < 0

/-- Existence of a history-dependent Max energy winner. -/
def HistoryMaxWinning (G : Arena S A) (s : S) : Prop :=
  ∃ σH : HistoryStrategy G s .max, ∃ c : ℝ, 0 ≤ c ∧ HistoryMaxSafe G σH c

/-- Existence of a memoryless Max energy winner. -/
def MemorylessMaxWinning (G : Arena S A) (s : S) : Prop :=
  ∃ σ : S → A, MaxValid G σ ∧
    ∃ c : ℝ, 0 ≤ c ∧ HistorySafe G σ s c

/-! ## Memoryless strategies viewed as history strategies -/

/-- A memoryless Max function as a history-dependent strategy. -/
def fixedMaxHistory (G : Arena S A) {s : S} (σ : S → A)
    (hσ : MaxValid G σ) : HistoryStrategy G s .max where
  choose _l x := σ x
  valid _l _hl ho := hσ _ ho

/-- A memoryless Min function as a history-dependent strategy. -/
def fixedMinHistory (G : Arena S A) {s : S} (τ : S → A)
    (hτ : MinValid G τ) : HistoryStrategy G s .min where
  choose _l x := τ x
  valid _l _hl ho := hτ _ ho

@[simp] theorem followsHistory_fixedMax (G : Arena S A) {s : S}
    (σ : S → A) (hσ : MaxValid G σ) (p : Play G s)
    (hp : FollowsFixedMax G p σ) :
    FollowsHistory G p .max (fixedMaxHistory G σ hσ) := by
  intro n hn
  simpa [fixedMaxHistory] using hp n hn

@[simp] theorem followsHistory_fixedMin (G : Arena S A) {s : S}
    (τ : S → A) (hτ : MinValid G τ) (p : Play G s)
    (hp : FollowsFixedMin G p τ) :
    FollowsHistory G p .min (fixedMinHistory G τ hτ) := by
  intro n hn
  simpa [fixedMinHistory] using hp n hn

/-- Memoryless safety gives safety for the associated history strategy. -/
theorem historyMaxSafe_fixedMax (G : Arena S A) {s : S}
    (σ : S → A) (hσ : MaxValid G σ) {c : ℝ}
    (h : HistorySafe G σ s c) :
    HistoryMaxSafe G (fixedMaxHistory (s := s) G σ hσ) c := by
  intro p hp n
  apply h p ?_ n
  intro k hk
  have hka := hp k hk
  simpa [fixedMaxHistory] using hka

/-! ## The play generated by two history-dependent strategies -/

/-- The action selected at a trace `(current state, previous edges)`. -/
noncomputable def historyChoice (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min)
    (tr : S × List (S × A)) : A :=
  if G.owner tr.1 = .max then σH.choose tr.2 tr.1 else τH.choose tr.2 tr.1

/-- One extension of a finite trace. -/
noncomputable def historyNext (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min)
    (tr : S × List (S × A)) : S × List (S × A) :=
  (G.step tr.1 (historyChoice G σH τH tr),
    tr.2 ++ [(tr.1, historyChoice G σH τH tr)])

/-- The finite trace after `n` moves under two history strategies. -/
noncomputable def historyTrace (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min) :
    ℕ → S × List (S × A)
  | 0 => (s, [])
  | n + 1 => historyNext G σH τH (historyTrace G σH τH n)

@[simp] theorem historyTrace_zero (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min) :
    historyTrace G σH τH 0 = (s, []) := rfl

@[simp] theorem historyTrace_succ_fst (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min) (n : ℕ) :
    (historyTrace G σH τH (n + 1)).1 =
      G.step (historyTrace G σH τH n).1
        (historyChoice G σH τH (historyTrace G σH τH n)) := rfl

@[simp] theorem historyTrace_succ_snd (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min) (n : ℕ) :
    (historyTrace G σH τH (n + 1)).2 =
      (historyTrace G σH τH n).2 ++
        [((historyTrace G σH τH n).1,
          historyChoice G σH τH (historyTrace G σH τH n))] := rfl

/-- Validity of the selected action from a valid trace with the correct end
state. -/
theorem historyChoice_valid_of_spec (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min)
    (tr : S × List (S × A)) (hl : ValidWalk G s tr.2)
    (hend : endState G s tr.2 = tr.1) :
    G.valid tr.1 (historyChoice G σH τH tr) := by
  by_cases ho : G.owner tr.1 = .max
  · have h := σH.valid tr.2 hl (by rwa [hend])
    rw [hend] at h
    simpa [historyChoice, ho] using h
  · have hoMin : G.owner tr.1 = .min := by
      cases hown : G.owner tr.1 with
      | max => exact (ho hown).elim
      | min => rfl
    have h := τH.valid tr.2 hl (by rwa [hend])
    rw [hend] at h
    simpa [historyChoice, ho] using h

/-- The trace is a valid walk and its recorded state is its endpoint. -/
theorem historyTrace_spec (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min) (n : ℕ) :
    ValidWalk G s (historyTrace G σH τH n).2 ∧
      endState G s (historyTrace G σH τH n).2 = (historyTrace G σH τH n).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hchoice := historyChoice_valid_of_spec G σH τH
        (historyTrace G σH τH n) ih.1 ih.2
      constructor
      · rw [historyTrace_succ_snd, validWalk_append]
        refine ⟨ih.1, ?_⟩
        rw [ih.2, validWalk_cons]
        exact ⟨rfl, hchoice, validWalk_nil G _⟩
      · rw [historyTrace_succ_snd, endState_append, ih.2]
        simp [endState]

/-- The selected action is valid at every generated trace. -/
theorem historyChoice_valid (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min) (n : ℕ) :
    G.valid (historyTrace G σH τH n).1
      (historyChoice G σH τH (historyTrace G σH τH n)) := by
  exact historyChoice_valid_of_spec G σH τH (historyTrace G σH τH n)
    (historyTrace_spec G σH τH n).1 (historyTrace_spec G σH τH n).2

/-- The infinite valid play generated by two history-dependent strategies. -/
noncomputable def historyPlay (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min) : Play G s where
  state n := (historyTrace G σH τH n).1
  action n := historyChoice G σH τH (historyTrace G σH τH n)
  state_zero := rfl
  valid n := historyChoice_valid G σH τH n
  state_succ n := historyTrace_succ_fst G σH τH n

/-- The finite prefix of the generated play is exactly its trace. -/
theorem playPrefix_historyPlay (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min) (n : ℕ) :
    playPrefix (historyPlay G σH τH) n = (historyTrace G σH τH n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [playPrefix_succ, ih, historyTrace_succ_snd]
      rfl

/-- The generated play follows its Max history strategy. -/
theorem followsHistoryMax_historyPlay (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min) :
    FollowsHistory G (historyPlay G σH τH) .max σH := by
  intro n ho
  rw [playPrefix_historyPlay]
  change G.owner (historyTrace G σH τH n).1 = .max at ho
  change historyChoice G σH τH (historyTrace G σH τH n) =
    σH.choose (historyTrace G σH τH n).2 (historyTrace G σH τH n).1
  simp [historyChoice, ho]

/-- The generated play follows its Min history strategy. -/
theorem followsHistoryMin_historyPlay (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min) :
    FollowsHistory G (historyPlay G σH τH) .min τH := by
  intro n ho
  rw [playPrefix_historyPlay]
  change G.owner (historyTrace G σH τH n).1 = .min at ho
  change historyChoice G σH τH (historyTrace G σH τH n) =
    τH.choose (historyTrace G σH τH n).2 (historyTrace G σH τH n).1
  have hne : ¬G.owner (historyTrace G σH τH n).1 = .max := by
    cases hown : G.owner (historyTrace G σH τH n).1 with
    | max => simp [hown] at ho
    | min => simp
  simp [historyChoice, hne]

/-- Against a fixed memoryless Min function, the generated play follows that
function in the usual sense. -/
theorem followsFixedMin_historyPlay (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τ : S → A) (hτ : MinValid G τ) :
    FollowsFixedMin G (historyPlay G σH (fixedMinHistory G τ hτ)) τ := by
  intro n ho
  have h := followsHistoryMin_historyPlay G σH (fixedMinHistory G τ hτ) n ho
  simpa [fixedMinHistory] using h

/-- Against a fixed memoryless Max function, the generated play follows that
function in the usual sense. -/
theorem followsFixedMax_historyPlay (G : Arena S A) {s : S}
    (σ : S → A) (hσ : MaxValid G σ) (τH : HistoryStrategy G s .min) :
    FollowsFixedMax G (historyPlay G (fixedMaxHistory G σ hσ) τH) σ := by
  intro n ho
  have h := followsHistoryMax_historyPlay G (fixedMaxHistory G σ hσ) τH n ho
  simpa [fixedMaxHistory] using h

/-! ## Cesàro consequences of energy bounds -/

/-- A uniform lower bound on all partial sums gives nonnegative liminf
Cesàro average. -/
theorem liminf_cesaro_nonneg_of_bounded_below [Fintype S] [Fintype A]
    {G : Arena S A} {s : S} (p : Play G s) {c : ℝ}
    (h : ∀ n, 0 ≤ c + p.rewardSum n) :
    0 ≤ liminf (fun n => p.cesaro n) atTop := by
  obtain ⟨C, hC⟩ := exists_abs_cesaro_le G p
  apply le_liminf_of_tendsto_of_eventually_le
    (u := fun n : ℕ => -c / (n : ℝ)) (v := fun n => p.cesaro n) (a := 0)
  · simpa only [neg_div, neg_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat c).neg
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Play.cesaro]
    exact (div_le_div_iff_of_pos_right hnR).2 (by linarith [h n])
  · exact ⟨C, hC⟩

/-- Liminf is at most limsup for the bounded Cesàro averages of a play. -/
theorem liminf_le_limsup_cesaro [Fintype S] [Fintype A]
    {G : Arena S A} {s : S} (p : Play G s) :
    liminf (fun n => p.cesaro n) atTop ≤
      limsup (fun n => p.cesaro n) atTop := by
  obtain ⟨C, hC⟩ := exists_abs_cesaro_le G p
  apply Filter.liminf_le_limsup
  · refine Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x1 ≤ x2) ⟨C, ?_⟩
    intro n
    exact (abs_le.mp (hC n)).2
  · refine Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x2 ≤ x1) ⟨-C, ?_⟩
    intro n
    exact (abs_le.mp (hC n)).1

/-- A strictly negative limsup bound forces every credit to be exhausted. -/
theorem exists_negative_prefix_of_limsup_cesaro_neg [Fintype S] [Fintype A]
    {G : Arena S A} {s : S} (p : Play G s) {v : ℝ} (hv : v < 0)
    (hupper : limsup (fun n => p.cesaro n) atTop ≤ v) (c : ℝ) :
    ∃ n : ℕ, c + p.rewardSum n < 0 := by
  by_contra h
  push Not at h
  have hlow := liminf_cesaro_nonneg_of_bounded_below p h
  have hle := liminf_le_limsup_cesaro p
  linarith

/-! ## From the mean-payoff value to memoryless energy winning -/

/-- Subtracting zero leaves an arena unchanged. -/
@[simp] theorem shiftArena_zero (G : Arena S A) : shiftArena G 0 = G := by
  cases G with
  | mk owner valid step reward exists_valid => simp [shiftArena]

/-- Nonnegative memoryless mean-payoff value gives a memoryless Max energy
winner against arbitrary history-dependent Min plays. -/
theorem exists_memorylessMaxWinning_of_nonneg_maxMinValue [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) (hv : 0 ≤ maxMinValue G s) :
    MemorylessMaxWinning G s := by
  classical
  obtain ⟨⟨σ, hσmem, hσlow⟩, _⟩ :=
    SafeAgents.Others.MeanPayoffDeterminacy.memorylessDetermined G s
  have hσ : MaxValid G σ := mem_maxStrategies.mp hσmem
  have hlow : ∀ τ : S → A, MinValid G τ → 0 ≤ profileValue G σ τ s := by
    intro τ hτ
    exact hv.trans (hσlow τ (mem_minStrategies.mpr hτ))
  have hshift : AllReachableClosedWalksNonNeg (shiftArena G 0) σ s :=
    m8allReachableClosedWalksNonNeg_shift_of_le_profileValue G 0 σ hσ s hlow
  have hclosed : AllReachableClosedWalksNonNeg G σ s := by
    simpa only [shiftArena_zero] using hshift
  obtain ⟨c, hc, hsafe⟩ := (exists_credit_historySafe_iff G σ hσ s).mpr hclosed
  exact ⟨σ, hσ, c, hc, hsafe⟩

/-! ## History-dependent Max winning and the value sign -/

/-- A history-dependent Max energy winner forces the memoryless mean-payoff
value to be nonnegative.  Otherwise the optimal memoryless Min strategy would
exhaust the given credit on the generated play. -/
theorem nonneg_maxMinValue_of_historyMaxSafe [Fintype S] [Fintype A]
    (G : Arena S A) {s : S} (σH : HistoryStrategy G s .max) {c : ℝ}
    (hsafe : HistoryMaxSafe G σH c) : 0 ≤ maxMinValue G s := by
  classical
  by_contra h
  have hv : maxMinValue G s < 0 := lt_of_not_ge h
  obtain ⟨τ, hτ, hτopt⟩ := exists_min_strategy_history_optimal G s
  let p := historyPlay G σH (fixedMinHistory G τ hτ)
  have hpmax : FollowsHistory G p .max σH := by
    dsimp [p]
    exact followsHistoryMax_historyPlay G σH (fixedMinHistory G τ hτ)
  have hpmin : FollowsFixedMin G p τ := by
    dsimp [p]
    exact followsFixedMin_historyPlay G σH τ hτ
  obtain ⟨n, hn⟩ := exists_negative_prefix_of_limsup_cesaro_neg
    p hv (hτopt p hpmin) c
  exact (not_lt_of_ge (hsafe p hpmax n)) hn

/-- History-dependent Max winning implies memoryless Max winning. -/
theorem memorylessMaxWinning_of_historyMaxWinning [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) (h : HistoryMaxWinning G s) :
    MemorylessMaxWinning G s := by
  obtain ⟨σH, c, _hc, hsafe⟩ := h
  have hv := nonneg_maxMinValue_of_historyMaxSafe G σH hsafe
  exact exists_memorylessMaxWinning_of_nonneg_maxMinValue G s hv

/-- Memoryless Max winning gives history-dependent Max winning by forgetting
that the strategy ignores histories. -/
theorem historyMaxWinning_of_memorylessMaxWinning [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) (h : MemorylessMaxWinning G s) :
    HistoryMaxWinning G s := by
  obtain ⟨σ, hσ, c, hc, hsafe⟩ := h
  exact ⟨fixedMaxHistory (s := s) G σ hσ, c, hc,
    historyMaxSafe_fixedMax G σ hσ hsafe⟩

/-- The two notions of Max energy winning coincide. -/
theorem historyMaxWinning_iff_memorylessMaxWinning [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) :
    HistoryMaxWinning G s ↔ MemorylessMaxWinning G s :=
  ⟨memorylessMaxWinning_of_historyMaxWinning G s,
    historyMaxWinning_of_memorylessMaxWinning G s⟩

/-- A history-dependent Max winner also forces a nonnegative value. -/
theorem nonneg_maxMinValue_of_historyMaxWinning [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) (h : HistoryMaxWinning G s) :
    0 ≤ maxMinValue G s := by
  obtain ⟨σH, _c, _hc, hsafe⟩ := h
  exact nonneg_maxMinValue_of_historyMaxSafe G σH hsafe

/-- Memoryless Max energy winning is exactly nonnegativity of the finite
memoryless mean-payoff value. -/
theorem memorylessMaxWinning_iff_nonneg_maxMinValue [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) :
    MemorylessMaxWinning G s ↔ 0 ≤ maxMinValue G s := by
  constructor
  · intro h
    exact nonneg_maxMinValue_of_historyMaxWinning G s
      (historyMaxWinning_of_memorylessMaxWinning G s h)
  · exact exists_memorylessMaxWinning_of_nonneg_maxMinValue G s

/-! ## Dual Min forcing and energy determinacy -/

/-- Existence of a history-dependent Min strategy exhausting every credit. -/
def HistoryMinWinning (G : Arena S A) (s : S) : Prop :=
  ∃ τH : HistoryStrategy G s .min, HistoryMinForce G τH

/-- Existence of a memoryless Min strategy exhausting every credit. -/
def MemorylessMinWinning (G : Arena S A) (s : S) : Prop :=
  ∃ τ : S → A, MinValid G τ ∧ FixedMinForce (s := s) G τ

/-- A Min strategy that exhausts every credit is incompatible with any Max
strategy keeping that credit safe. -/
theorem not_historyMaxSafe_of_historyMinForce (G : Arena S A) {s : S}
    (σH : HistoryStrategy G s .max) (τH : HistoryStrategy G s .min) {c : ℝ}
    (hforce : HistoryMinForce G τH) : ¬HistoryMaxSafe G σH c := by
  intro hsafe
  let p := historyPlay G σH τH
  have hpmax : FollowsHistory G p .max σH := by
    dsimp [p]
    exact followsHistoryMax_historyPlay G σH τH
  have hpmin : FollowsHistory G p .min τH := by
    dsimp [p]
    exact followsHistoryMin_historyPlay G σH τH
  obtain ⟨n, hn⟩ := hforce p hpmin c
  exact (not_lt_of_ge (hsafe p hpmax n)) hn

/-- If history-dependent Min can exhaust every credit against every Max play,
the mean-payoff value is strictly negative. -/
theorem neg_maxMinValue_of_historyMinForce [Fintype S] [Fintype A]
    (G : Arena S A) {s : S} (τH : HistoryStrategy G s .min)
    (hforce : HistoryMinForce G τH) : maxMinValue G s < 0 := by
  classical
  by_cases hv : 0 ≤ maxMinValue G s
  · obtain ⟨σ, hσ, c, _hc, hsafe⟩ :=
      exists_memorylessMaxWinning_of_nonneg_maxMinValue G s hv
    have hhist : HistoryMaxSafe G (fixedMaxHistory (s := s) G σ hσ) c :=
      historyMaxSafe_fixedMax G σ hσ hsafe
    exfalso
    exact not_historyMaxSafe_of_historyMinForce G _ τH hforce hhist
  · exact lt_of_not_ge hv

/-- Strictly negative value gives a memoryless Min strategy that exhausts
every credit against every history-dependent Max play. -/
theorem exists_memorylessMinForce_of_neg_maxMinValue [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) (hv : maxMinValue G s < 0) :
    MemorylessMinWinning G s := by
  classical
  obtain ⟨τ, hτ, hτopt⟩ := exists_min_strategy_history_optimal G s
  refine ⟨τ, hτ, ?_⟩
  intro p hp c
  exact exists_negative_prefix_of_limsup_cesaro_neg p hv (hτopt p hp) c

/-- History-dependent Min forcing implies memoryless Min forcing. -/
theorem memorylessMinWinning_of_historyMinWinning [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) (h : HistoryMinWinning G s) :
    MemorylessMinWinning G s := by
  obtain ⟨τH, hforce⟩ := h
  have hv := neg_maxMinValue_of_historyMinForce G τH hforce
  exact exists_memorylessMinForce_of_neg_maxMinValue G s hv

/-- A memoryless Min forcing strategy is also a history-dependent one. -/
theorem historyMinWinning_of_memorylessMinWinning [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) (h : MemorylessMinWinning G s) :
    HistoryMinWinning G s := by
  obtain ⟨τ, hτ, hforce⟩ := h
  refine ⟨fixedMinHistory (s := s) G τ hτ, ?_⟩
  intro p hp c
  apply hforce p ?_ c
  intro n hn
  have h := hp n hn
  simpa [fixedMinHistory] using h

/-- The two notions of Min energy winning coincide. -/
theorem historyMinWinning_iff_memorylessMinWinning [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) :
    HistoryMinWinning G s ↔ MemorylessMinWinning G s :=
  ⟨memorylessMinWinning_of_historyMinWinning G s,
    historyMinWinning_of_memorylessMinWinning G s⟩

/-- Memoryless Min forcing is exactly strict negativity of the value. -/
theorem memorylessMinWinning_iff_neg_maxMinValue [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) :
    MemorylessMinWinning G s ↔ maxMinValue G s < 0 := by
  constructor
  · intro h
    obtain ⟨τH, hforce⟩ := historyMinWinning_of_memorylessMinWinning G s h
    exact neg_maxMinValue_of_historyMinForce G τH hforce
  · exact exists_memorylessMinForce_of_neg_maxMinValue G s

/-- **Memoryless energy determinacy.**  Exactly one side has a memoryless
winning strategy: Max keeps some credit safe when the value is nonnegative,
and Min exhausts every credit when it is negative. -/
theorem memoryless_energy_determinacy [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) :
    MemorylessMaxWinning G s ∨ MemorylessMinWinning G s := by
  by_cases hv : 0 ≤ maxMinValue G s
  · exact Or.inl (exists_memorylessMaxWinning_of_nonneg_maxMinValue G s hv)
  · exact Or.inr (exists_memorylessMinForce_of_neg_maxMinValue G s (lt_of_not_ge hv))

/-- **History-dependent energy determinacy.**  Arbitrary history-dependent
strategies give no additional winning power to either player. -/
theorem history_energy_determinacy [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) :
    HistoryMaxWinning G s ∨ HistoryMinWinning G s := by
  rcases memoryless_energy_determinacy G s with h | h
  · exact Or.inl (historyMaxWinning_of_memorylessMaxWinning G s h)
  · exact Or.inr (historyMinWinning_of_memorylessMinWinning G s h)

/-- The two memoryless winning predicates are mutually exclusive. -/
theorem memoryless_energy_winners_exclusive [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) :
    ¬(MemorylessMaxWinning G s ∧ MemorylessMinWinning G s) := by
  rintro ⟨hmax, hmin⟩
  have hmax' := (memorylessMaxWinning_iff_nonneg_maxMinValue G s).mp hmax
  have hmin' := (memorylessMinWinning_iff_neg_maxMinValue G s).mp hmin
  linarith

/-- The two history-dependent winning predicates are mutually exclusive. -/
theorem history_energy_winners_exclusive [Fintype S] [Fintype A]
    (G : Arena S A) (s : S) :
    ¬(HistoryMaxWinning G s ∧ HistoryMinWinning G s) := by
  rintro ⟨hmax, hmin⟩
  apply memoryless_energy_winners_exclusive G s
  exact ⟨(historyMaxWinning_iff_memorylessMaxWinning G s).mp hmax,
    (historyMinWinning_iff_memorylessMinWinning G s).mp hmin⟩

end SafeAgents.Others.EnergyHistoryDeterminacy
