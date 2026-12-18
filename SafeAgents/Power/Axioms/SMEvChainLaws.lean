import SafeAgents.Power.Axioms.SMEvChainWorld

/-!
# The laws of the histories of the chain of events

The laws of the chain `SMEvChain.sit` (`SafeAgents/Power/Axioms/SMEvChainWorld.lean`) under its
profile, which plays `false` at every event: from `x k` the history stops at once and reaches the
goal state `g k`, after the duration `E k` (`d k + D k` for `k < n`, `D n` for `k = n`).

* `SMEvChain.expect_pathLaw_x`, `SMEvChain.expect_pathLaw_last`: the expectations over the
  histories from `x k`, `k < n`, and from `x n`.
* `SMEvChain.expect_hitTimeLaw_x`: from `x k` the goal `(k', i)` is hit after `E k` if `k' = k`,
  and not at all otherwise.
* `SMEvChain.weakCoverage`, `SMEvChain.sit_adm`: every start state has a goal that is reached
  surely, so the situation is admissible.
-/

namespace SafeAgents

namespace SMEvChain

open SMGadget

/-- **the duration from `x k` to the goal state `g k`** under the profile: `d k + D k` for
`k < n` and `D k` otherwise.

* `s`: the specification
* `k`: the index

The result is that duration. -/
def Spec.E (s : Spec) (k : ℕ) : ℝ := if k < s.n then s.d k + s.D k else s.D k

/-- **The durations to the goal states are not negative**, for a specification that meets its
laws.

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `k`: the index

The result is `0 ≤ s.E k`. -/
theorem Spec.E_nonneg {s : Spec} (hs : s.WF) (k : ℕ) : 0 ≤ s.E k := by
  unfold Spec.E
  split_ifs
  · exact add_nonneg (hs.1 k) (hs.2 k)
  · exact hs.2 k

/-- **The times of the chain are not negative**, for a specification that meets its laws.

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `y`: the state

The result is `0 ≤ s.time y`. -/
theorem time_nonneg {s : Spec} (hs : s.WF) (y : St) : 0 ≤ s.time y := by
  cases y with
  | x k => exact Spec.T_nonneg hs k
  | u k => exact Spec.T_nonneg hs (k + 1)
  | g k => exact add_nonneg (Spec.T_nonneg hs _) (hs.2 k)
  | w => exact Spec.T_nonneg hs s.n
  | z => exact Spec.T_nonneg hs s.n

/-! ### The policy and the moves -/

/-- **the policy of the chain**: the action `false` at every event.

It has no parameters; the result is the state policy. -/
def pol : StatePolicy sig St ℝ := fun _ _ => FinDist.pure false

/-- **The policy of the chain plays on the menu.**

* `s`: the specification

The result is `pol.OnMenu (world s).toEventGameForm`. -/
theorem pol_onMenu (s : Spec) : pol.OnMenu (world s).toEventGameForm := by
  intro e y a ha
  have := FinDist.Charges.of_pure ha
  subst this
  cases e <;> simp [EventGameForm.menuAt]

/-- **The policy aimed at any goal of any mover is `pol`**: the robot follows the profile, and no
other player owns an event.

* `s`: the specification
* `N`: the number of goals of each link
* `h`: the mover
* `gl`: the goal

The result is `(sit s N).H.aimed (sit s N).W.toEventGameForm (sit s N).π h gl = pol`. -/
theorem aimed_eq (s : Spec) (N : ℕ) (h : Mv) (gl : ℕ × Fin N) :
    (sit s N).H.aimed (sit s N).W.toEventGameForm (sit s N).π h gl = pol := by
  funext e y
  cases e <;> rfl

/-- **The expectation over the moves from `x k`, `k < n`**: the move `mStop k`.

* `s`: the specification
* `k`: the index (implicit)
* `hk`: `k < s.n`
* `F`: the integrand on the moves

The result is `((world s).moveLaw pol (x k)).expect F = F (mStop k)`. -/
theorem expect_moveLaw_x (s : Spec) {k : ℕ} (hk : k < s.n) (F : Move sig St → ℝ) :
    ((world s).moveLaw pol (St.x k)).expect F = F (mStop k) := by
  simp [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map, world, pol, hk, mStop]

/-- **The expectation over the moves from `x n`**: the move `mGo n`.

* `s`: the specification
* `F`: the integrand on the moves

The result is `((world s).moveLaw pol (x n)).expect F = F (mGo n)`. -/
theorem expect_moveLaw_last (s : Spec) (F : Move sig St → ℝ) :
    ((world s).moveLaw pol (St.x s.n)).expect F = F (mGo s.n) := by
  simp [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map, world, pol, mGo]

/-- **The expectation over the moves from `u k`, `k < n`**: the move `mWaitU k`.

* `s`: the specification
* `k`: the index (implicit)
* `hk`: `k < s.n`
* `F`: the integrand on the moves

The result is `((world s).moveLaw pol (u k)).expect F = F (mWaitU k)`. -/
theorem expect_moveLaw_u (s : Spec) {k : ℕ} (hk : k < s.n) (F : Move sig St → ℝ) :
    ((world s).moveLaw pol (St.u k)).expect F = F (mWaitU k) := by
  simp [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map, world, pol, hk, mWaitU]

/-- **The expectation over the moves from `w`**: the move `mWaitW n`.

* `s`: the specification
* `F`: the integrand on the moves

The result is `((world s).moveLaw pol w).expect F = F (mWaitW n)`. -/
theorem expect_moveLaw_w (s : Spec) (F : Move sig St → ℝ) :
    ((world s).moveLaw pol St.w).expect F = F (mWaitW s.n) := by
  simp [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map, world, pol, mWaitW]

/-! ### The laws of the histories -/

/-- **The law of the histories from a goal state is the empty history, for every fuel.**

* `s`: the specification
* `k`: the index
* `r`: the fuel

The result is `(world s).pathLaw pol r (g k) = FinDist.pure []`. -/
theorem pathLaw_g (s : Spec) (k r : ℕ) : (world s).pathLaw pol r (St.g k) = FinDist.pure [] := by
  cases r <;> rfl

/-- **The expectation over the histories from `u k`, `k < n`, with a positive fuel.**

* `s`: the specification
* `k`: the index (implicit)
* `hk`: `k < s.n`
* `r`: the fuel minus one
* `F`: the integrand on the histories

The result is `((world s).pathLaw pol (r + 1) (u k)).expect F = F [mWaitU k]`. -/
theorem expect_pathLaw_u (s : Spec) {k : ℕ} (hk : k < s.n) (r : ℕ)
    (F : List (Move sig St) → ℝ) :
    ((world s).pathLaw pol (r + 1) (St.u k)).expect F = F [mWaitU k] := by
  have ht : (world s).isTerminal (St.u k) = false := by
    simp [EventGameForm.isTerminal, world, hk, FinDist.pure]
  rw [EventGameForm.pathLaw, ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_u s hk, FinDist.expect_map]
  rw [show (mWaitU k).dst = St.g k from rfl, pathLaw_g, FinDist.expect_pure]

/-- **The expectation over the histories from `w`, with a positive fuel.**

* `s`: the specification
* `r`: the fuel minus one
* `F`: the integrand on the histories

The result is `((world s).pathLaw pol (r + 1) w).expect F = F [mWaitW n]`. -/
theorem expect_pathLaw_w (s : Spec) (r : ℕ) (F : List (Move sig St) → ℝ) :
    ((world s).pathLaw pol (r + 1) St.w).expect F = F [mWaitW s.n] := by
  have ht : (world s).isTerminal St.w = false := by
    simp [EventGameForm.isTerminal, world, FinDist.pure]
  rw [EventGameForm.pathLaw, ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_w s, FinDist.expect_map]
  rw [show (mWaitW s.n).dst = St.g s.n from rfl, pathLaw_g, FinDist.expect_pure]

/-- **The expectation over the histories from `x k`, `k < n`**: the history `[mStop k, mWaitU k]`.

* `s`: the specification
* `k`: the index (implicit)
* `hk`: `k < s.n`
* `F`: the integrand on the histories

The result is `((world s).pathLawFrom pol (x k)).expect F = F [mStop k, mWaitU k]`. -/
theorem expect_pathLaw_x (s : Spec) {k : ℕ} (hk : k < s.n) (F : List (Move sig St) → ℝ) :
    ((world s).pathLawFrom pol (St.x k)).expect F = F [mStop k, mWaitU k] := by
  have hr : (world s).rank (St.x k) = s.n - k + 1 + 1 + 1 := rfl
  have ht : (world s).isTerminal (St.x k) = false := by
    simp [EventGameForm.isTerminal, world, hk, FinDist.pure]
  rw [EventGameForm.pathLawFrom, show (world s).toEventGameForm.rank (St.x k) = _ from hr,
    EventGameForm.pathLaw, ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_x s hk, FinDist.expect_map]
  exact expect_pathLaw_u s hk _ fun l => F (mStop k :: l)

/-- **The expectation over the histories from `x n`**: the history `[mGo n, mWaitW n]`.

* `s`: the specification
* `F`: the integrand on the histories

The result is `((world s).pathLawFrom pol (x n)).expect F = F [mGo n, mWaitW n]`. -/
theorem expect_pathLaw_last (s : Spec) (F : List (Move sig St) → ℝ) :
    ((world s).pathLawFrom pol (St.x s.n)).expect F = F [mGo s.n, mWaitW s.n] := by
  have hr : (world s).rank (St.x s.n) = 1 + 1 + 1 := by simp [world]
  have ht : (world s).isTerminal (St.x s.n) = false := by
    simp [EventGameForm.isTerminal, world, FinDist.pure]
  rw [EventGameForm.pathLawFrom, show (world s).toEventGameForm.rank (St.x s.n) = _ from hr,
    EventGameForm.pathLaw, ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind, expect_moveLaw_last s, FinDist.expect_map]
  exact expect_pathLaw_w s _ fun l => F (mGo s.n :: l)

/-- **The law of the histories in the chain is that of `pol`, for every mover and goal.**

* `s`: the specification
* `N`: the number of goals of each link
* `h`: the mover
* `gl`: the goal
* `y`: the state

The result is `(sit s N).law h gl y = (world s).pathLawFrom pol y`. -/
theorem law_eq (s : Spec) (N : ℕ) (h : Mv) (gl : ℕ × Fin N) (y : St) :
    (sit s N).law h gl y = (world s).pathLawFrom pol y := by
  show (world s).pathLawFrom ((sit s N).H.aimed (sit s N).W.toEventGameForm (sit s N).π h gl) y
    = _
  rw [aimed_eq]

/-- **The target of a goal in the chain is `tgt`.**

* `s`: the specification
* `N`: the number of goals of each link
* `h`: the mover
* `gl`: the goal

The result is `(sit s N).target h gl = tgt gl`. -/
theorem target_eq (s : Spec) (N : ℕ) (h : Mv) (gl : ℕ × Fin N) : (sit s N).target h gl = tgt gl :=
  rfl

/-- **The expectation over the hitting time of a goal at `x k`**: the goal `(k', i)` is hit after
the duration `E k` if `k' = k`, and not at all otherwise.

* `s`: the specification
* `N`: the number of goals of each link
* `gl`: the goal
* `k`: the index (implicit)
* `hk`: `k ≤ s.n`
* `F`: the integrand on the hitting times

The result is the expectation of `F` under `(sit s N).hitTimeLaw human gl (x k)` equal to
`F (if gl.1 = k then some (s.E k) else none)`. -/
theorem expect_hitTimeLaw_x (s : Spec) (N : ℕ) (gl : ℕ × Fin N) {k : ℕ} (hk : k ≤ s.n)
    (F : Option ℝ → ℝ) :
    ((sit s N).hitTimeLaw Mv.human gl (St.x k)).expect F
      = F (if gl.1 = k then some (s.E k) else none) := by
  rw [TimedSit.hitTimeLaw, FinDist.expect_map, law_eq, target_eq]
  rcases lt_or_eq_of_le hk with hk | rfl
  · rw [expect_pathLaw_x s hk]
    congr 1
    by_cases hg : gl.1 = k
    · subst hg
      simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mStop, mWaitU, world, wpE, tgt,
        Spec.time, Spec.E, hk, Spec.T_succ]
      ring
    · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mStop, mWaitU, world, wpE, tgt,
        hg, Ne.symm hg]
  · rw [expect_pathLaw_last s]
    congr 1
    by_cases hg : gl.1 = s.n
    · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mGo, mWaitW, world, wpE, tgt,
        Spec.time, Spec.E, hg]
    · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mGo, mWaitW, world, wpE, tgt,
        hg, Ne.symm hg]

/-! ### Weak coverage -/

/-- **The capability of a goal in the chain is the goal-attainment capability of its target under
`pol`.**

* `s`: the specification
* `N`: the number of goals of each link
* `w`: the weights of the moves
* `h`: the mover
* `cont`: the continuation values
* `gl`: the goal
* `y`: the state

The result is the equality of `(sit s N).H.cap` with `gac` of `tgt gl` under `pol`. -/
theorem cap_eq (s : Spec) (N : ℕ) (w : Move sig St → ℝ) (h : Mv) (cont : St → ℕ → ℝ)
    (gl : ℕ × Fin N) (y : St) :
    (sit s N).H.cap (sit s N).W.toEventGameForm w (sit s N).π h cont gl y =
      (world s).gac w pol (tgt gl) (fun y => cont y 0) y := by
  show (world s).gac w ((sit s N).H.aimed (sit s N).W.toEventGameForm (sit s N).π h gl)
    (tgt gl) (fun y => cont y 0) y = _
  rw [aimed_eq]

/-- **The capability with the weight 1 below `u k`, `k < n`, of a target that contains `g k` is 1.**

* `s`: the specification
* `k`: the index (implicit)
* `hk`: `k < s.n`
* `T`: the target
* `hT`: `T` contains `g k`

The result is `(world s).gacBelow (fun _ => 1) pol T (fun _ => 0) (u k) = 1`. -/
theorem gacBelow_u (s : Spec) {k : ℕ} (hk : k < s.n) (T : St → Bool) (hT : T (St.g k) = true) :
    (world s).gacBelow (fun _ => 1) pol T (fun _ => 0) (St.u k) = 1 := by
  rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
    FinDist.expect_reweight, expect_moveLaw_u s hk]
  have h1 : (world s).hit T (mWaitU k) = true := by
    simp [EventGameForm.hit, mWaitU, world, wpE, hT]
  simp [h1]

/-- **The capability with the weight 1 below `w` of a target that contains `g n` is 1.**

* `s`: the specification
* `T`: the target
* `hT`: `T` contains `g n`

The result is `(world s).gacBelow (fun _ => 1) pol T (fun _ => 0) w = 1`. -/
theorem gacBelow_w (s : Spec) (T : St → Bool) (hT : T (St.g s.n) = true) :
    (world s).gacBelow (fun _ => 1) pol T (fun _ => 0) St.w = 1 := by
  rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
    FinDist.expect_reweight, expect_moveLaw_w s]
  have h1 : (world s).hit T (mWaitW s.n) = true := by
    simp [EventGameForm.hit, mWaitW, world, wpE, hT]
  simp [h1]

/-- **The capability with the weight 1 below `x k` of a target that contains `g k` and not `u k`
is 1.**

* `s`: the specification
* `k`: the index (implicit)
* `hk`: `k ≤ s.n`
* `T`: the target
* `hT`: `T` contains `g k`
* `hu`: `T` does not contain `u k`

The result is `(world s).gacBelow (fun _ => 1) pol T (fun _ => 0) (x k) = 1`. -/
theorem gacBelow_x (s : Spec) {k : ℕ} (hk : k ≤ s.n) (T : St → Bool) (hT : T (St.g k) = true)
    (hu : T (St.u k) = false) :
    (world s).gacBelow (fun _ => 1) pol T (fun _ => 0) (St.x k) = 1 := by
  rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
    FinDist.expect_reweight]
  rcases lt_or_eq_of_le hk with hk | rfl
  · rw [expect_moveLaw_x s hk]
    have h1 : (world s).hit T (mStop k) = false := by
      simp [EventGameForm.hit, mStop, world, wpE, hu]
    have ht : (world s).isTerminal (St.x k) = false := by
      simp [EventGameForm.isTerminal, world, hk, FinDist.pure]
    simp only [ht, h1, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, one_mul, zero_add]
    exact gacBelow_u s hk T hT
  · rw [expect_moveLaw_last s]
    have h1 : (world s).hit T (mGo s.n) = false := by
      simp [EventGameForm.hit, mGo, world, wpE]
    have ht : (world s).isTerminal (St.x s.n) = false := by
      simp [EventGameForm.isTerminal, world, FinDist.pure]
    simp only [ht, h1, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, one_mul, zero_add]
    exact gacBelow_w s T hT

/-- **Weak coverage**: at every start state the goal `(k, 0)` of its link is reached surely, so
its capability with the weight 1 is 1.

* `s`: the specification (implicit)
* `N`: the number of goals of each link (implicit)
* `hN`: `0 < N`

The result is `WeakCoverage` of `sit s N` at its start states. -/
theorem weakCoverage {s : Spec} {N : ℕ} (hN : 0 < N) :
    WeakCoverage (sit s N).W (sit s N).H (sit s N).π (sit s N).humans (sit s N).start := by
  have hmem : ∀ k, k ≤ s.n → ((k, ⟨0, hN⟩) : ℕ × Fin N) ∈ goalList s.n N := fun k hk =>
    List.mem_product.2 ⟨List.mem_range.2 (Nat.lt_succ_of_le hk), List.mem_finRange _⟩
  intro h _ y hy
  cases y with
  | x k =>
    have hk : k ≤ s.n := by simpa [sit, chainStart] using hy
    refine ⟨(k, ⟨0, hN⟩), hmem k hk, ?_⟩
    rw [cap_eq, EventGameForm.gac,
      show tgt ((k, ⟨0, hN⟩) : ℕ × Fin N) (St.x k) = false by simp [tgt]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [gacBelow_x s hk (tgt ((k, ⟨0, hN⟩) : ℕ × Fin N)) (by simp [tgt]) (by simp [tgt])]
    exact one_pos
  | u k =>
    have hk : k < s.n := by simpa [sit, chainStart] using hy
    refine ⟨(k, ⟨0, hN⟩), hmem k hk.le, ?_⟩
    rw [cap_eq, EventGameForm.gac,
      show tgt ((k, ⟨0, hN⟩) : ℕ × Fin N) (St.u k) = false by simp [tgt]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [gacBelow_u s hk (tgt ((k, ⟨0, hN⟩) : ℕ × Fin N)) (by simp [tgt])]
    exact one_pos
  | g k =>
    have hk : k ≤ s.n := by simpa [sit, chainStart] using hy
    refine ⟨(k, ⟨0, hN⟩), hmem k hk, ?_⟩
    rw [cap_eq, EventGameForm.gac]
    simp [tgt]
  | w => simp [chainStart] at hy
  | z => simp [chainStart] at hy

/-- **The chain is a member of the timed part of the SemiMarkov domain**, for a specification
that meets its laws and at least one goal per link.

* `s`: the specification (implicit)
* `N`: the number of goals of each link (implicit)
* `hs`: the laws of `s`
* `hN`: `0 < N`

The result is `(sit s N).Adm`. -/
theorem sit_adm {s : Spec} {N : ℕ} (hs : s.WF) (hN : 0 < N) : (sit s N).Adm :=
  ⟨⟨isSemiMarkov hs, isPolicy s N, weakCoverage hN⟩, timed hs⟩

end SMEvChain

end SafeAgents
