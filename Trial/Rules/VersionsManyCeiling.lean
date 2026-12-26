import Trial.Rules.VersionsManySlow

/-!
# With an exponent below 1 a ceiling is enough: some policy fits the note's rule

Infinitely many situations may be possible, and plays may go on for ever. Suppose that the numbers
of goals have a **ceiling**: a number for each situation that no step of the recursion raises,
whatever the robot does. So the numbers are finite for every policy. Is some policy consistent with
the note's rule? The answer depends on the exponent `ζ` of the chances:

* **`steady_ceiling`**: if `ζ < 1`, yes, if moreover each move takes time (`TimeShrinks`).
* If `ζ ≥ 1`, not always (`Trial/Rules/VersionsManyGarden.lean`).

The reason is luck. Suppose that the cuts do not converge uniformly in the policy. Then there are a
situation and an `ε > 0` such that however far out one looks, some policy still collects `ε` beyond.
So there are `K` policies that each collect `ε`, in windows of time that do not overlap. The robot
can follow each of them with chance `1 / K`. A goal that is reached with chance `1 / K` counts
`(1 / K) ^ ζ`, so together this gives `K · K ^ (-ζ) · ε`. For `ζ < 1` this grows without bound as
`K` grows, and there is no ceiling.

* `share_rpow`: how a mixture of ways to act counts at one waypoint.
* `Ceiling.windows`: the mixture stays below the ceiling.
* **`Ceiling.count_settles`**: so the cuts converge uniformly if `ζ < 1`.

Definitions: `OpenHier.Ceiling`, `OpenHier.inWindow`.
-/

namespace SafeAgents

namespace OpenHier

open Hierarchy Constrained Filter Topology

/-- **How a mixture counts at one waypoint.** The way `k` has the share `l k`, reaches the waypoint
with chance `q k`, and is worth `X k` from there on. If no shares of these worths come to more than
`C`, then neither does what the mixture gets, for the chance that it has to reach the waypoint.

* `T`: the ways (implicit)
* `ζ`, `hζ`: the exponent, which is positive (the first implicit)
* `l`, `q`, `X`: the shares, the chances and the worths (implicit)
* `hl`, `hq`: the shares and the chances are not negative
* `C`, `h`: the bound for all shares that add up to 1 (the first implicit)

The result is an inequality. -/
theorem share_rpow {T : Finset ℕ} {ζ : ℝ} (hζ : 0 < ζ) {l q X : ℕ → ℝ} (hl : ∀ k, 0 ≤ l k)
    (hq : ∀ k, 0 ≤ q k) {C : ℝ} (h : ∀ m : ℕ → ℝ, (∀ k, 0 ≤ m k) → ∑ k ∈ T, m k = 1 →
      ∑ k ∈ T, m k ^ ζ * X k ≤ C) :
    ∑ k ∈ T, l k ^ ζ * (q k ^ ζ * X k) ≤ (∑ k ∈ T, l k * q k) ^ ζ * C := by
  have h0 : ∀ k, 0 ≤ l k * q k := fun k => mul_nonneg (hl k) (hq k)
  have e : ∀ k, l k ^ ζ * (q k ^ ζ * X k) = (l k * q k) ^ ζ * X k := fun k => by
    rw [Real.mul_rpow (hl k) (hq k), mul_assoc]
  simp only [e]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ k ∈ T, l k * q k := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact Finset.sum_nonneg fun k _ => h0 k
  rw [← hZ]
  rcases hZ0.eq_or_lt with hz | hz
  · have h1 : ∀ k ∈ T, l k * q k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 k).1 (hZ.symm.trans hz.symm)
    rw [← hz, Real.zero_rpow hζ.ne', zero_mul]
    exact (Finset.sum_eq_zero fun k hk => by rw [h1 k hk, Real.zero_rpow hζ.ne', zero_mul]).le
  · have h1 := h (fun k => l k * q k / Z) (fun k => div_nonneg (h0 k) hz.le)
      (by rw [← Finset.sum_div, ← hZ, div_self hz.ne'])
    calc ∑ k ∈ T, (l k * q k) ^ ζ * X k = Z ^ ζ * ∑ k ∈ T, (l k * q k / Z) ^ ζ * X k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Real.div_rpow (h0 k) hz.le, ← mul_assoc, mul_div_cancel₀ _
            (Real.rpow_pos_of_pos hz ζ).ne']
      _ ≤ Z ^ ζ * C := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hz.le _)

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- **A ceiling for the numbers of goals**: a number for each human and situation that no step of
the recursion raises, whatever the robot does.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `B`: the numbers

The result is a proposition. -/
structure Ceiling (N : OpenHier H A Ar ι St) (B : H → Sit ι St → ℝ) : Prop where
  /-- the numbers are at least 1

  * `h`, `s`: the human and the situation -/
  one_le : ∀ h s, 1 ≤ B h s
  /-- one step of the recursion does not raise them

  * `p`: the policy
  * `h`, `s`: the human and the situation -/
  step : ∀ p, N.Laws p → ∀ h s, N.countGiven h s + N.countPart p h (B h) s ≤ B h s

/-- The cuts of the numbers of goals stay below a ceiling.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `B`, `hB`: the data and a ceiling (the first two implicit)
* `hS`: the data are sound
* `p`, `hp`: a policy (the first implicit)
* `h`: the human
* `n`, `s`: the number of steps and the situation

The result is an inequality. -/
theorem Ceiling.within_le {B : H → Sit ι St → ℝ} (hB : N.Ceiling B) (hS : N.Sound)
    {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (h : H) : ∀ n s, N.countWithin p h n s ≤ B h s
  | 0, s => hB.one_le h s
  | n + 1, s => (add_le_add_right (countPart_mono hS hp h (hB.within_le hS hp h n) s) _).trans
      (hB.step p hp h s)

/-! ### What a policy collects in a window of time -/

/-- **Whether a step lies in a window**: 1 if `u ≤ d < v`, and 0 otherwise.

* `u`, `v`: the first step of the window, and the first step after it
* `d`: the step

The result is a number. -/
def inWindow (u v d : ℕ) : ℝ := if u ≤ d ∧ d < v then 1 else 0

/-- The cut after `n` steps, seen after `d` of them, at a hand-over: the mean of what it is one step
later.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hS`: the data, which are sound (the first implicit)
* `p`, `h`: the policy and the human
* `s`, `μ`, `hμ`: a situation where a hand-over is due, and its law (the first two implicit)
* `n`, `d`: the number of steps before the cut, and the number of steps that are over

The result is an equation. -/
theorem cut_hand (hS : N.Sound) (p : Sit ι St → Ar → ℝ) (h : H) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand s = some μ) (n d : ℕ) :
    N.countWithin p h (n - d) s = Meas.expect μ (N.countWithin p h (n - (d + 1))) := by
  rcases Nat.lt_or_ge d n with hd | hd
  · rw [show n - d = n - (d + 1) + 1 by omega]
    exact step_hand p h _ hμ
  · rw [show n - d = 0 by omega, show n - (d + 1) = 0 by omega]
    exact Eq.symm ((SafeAgents.expect_const μ (1 : ℝ)).trans (by
      rw [(hS.handed s μ hμ).2, one_mul]; rfl))

/-- What a policy collects in a window, at the edge: the given number less 1, if the window is open.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `p`, `h`: the policy and the human
* `s`, `hs`, `he`: a settled situation at the edge (the first implicit)
* `u`, `v`, `huv`: the window (the first two implicit)
* `d`: the number of steps that are over

The result is an equation. -/
theorem window_edge (p : Sit ι St → Ar → ℝ) (h : H) {s : Sit ι St} (hs : N.base.hand s = none)
    (he : N.base.atEdge s = true) {u v : ℕ} (huv : u ≤ v) (d : ℕ) :
    N.countWithin p h (v - d) s - N.countWithin p h (u - d) s =
      inWindow u v d * (N.edgeV h s - 1) := by
  have h1 : ∀ n, N.countWithin p h (n + 1) s = N.edgeV h s := fun n => step_edge p h _ hs he
  unfold inWindow
  rcases Nat.lt_or_ge d u with hu | hu
  · rw [show v - d = v - (d + 1) + 1 by omega, show u - d = u - (d + 1) + 1 by omega, h1, h1,
      sub_self, ite_eq_right (by omega), zero_mul]
  · rcases Nat.lt_or_ge d v with hv | hv
    · rw [show v - d = v - (d + 1) + 1 by omega, show u - d = 0 by omega, h1,
        ite_eq_left ⟨hu, hv⟩, one_mul]
      rfl
    · rw [show v - d = 0 by omega, show u - d = 0 by omega, sub_self,
        ite_eq_right (by omega), zero_mul]

/-- **What a policy collects in a window, where the robot chooses**: at each waypoint 1 if the
window is open, and what it collects from there on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `p`, `h`: the policy and the human
* `ix`, `up`, `hm`: a situation where the robot chooses (the first two implicit)
* `u`, `v`, `huv`: the window (the first two implicit)
* `d`: the number of steps that are over

The result is an equation. -/
theorem window_move (p : Sit ι St → Ar → ℝ) (h : H) {ix : Σ i, St i} {up : Sit ι St}
    (hm : N.Moves (ix :: up)) {u v : ℕ} (huv : u ≤ v) (d : ℕ) :
    N.countWithin p h (v - d) (ix :: up) - N.countWithin p h (u - d) (ix :: up) =
      ∑ y ∈ (N.base.model ix.1).ways h ix.2, N.wayTerm p h ix up y *
        (inWindow u v d + (N.countWithin p h (v - (d + 1)) ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) -
          N.countWithin p h (u - (d + 1)) ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))) := by
  have h1 : ∀ n, N.countWithin p h (n + 1) (ix :: up) = 1 +
      ∑ y ∈ (N.base.model ix.1).ways h ix.2, N.wayTerm p h ix up y *
        N.countWithin p h n ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := fun n => step_move p h _ hm
  have h0 : ∀ s, N.countWithin p h 0 s = 1 := fun _ => rfl
  unfold inWindow
  rcases Nat.lt_or_ge d u with hu | hu
  · rw [show v - d = v - (d + 1) + 1 by omega, show u - d = u - (d + 1) + 1 by omega, h1, h1,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ite_eq_right (by omega)]
    exact Finset.sum_congr rfl fun y _ => by rw [zero_add, mul_sub]
  · rcases Nat.lt_or_ge d v with hv | hv
    · rw [show v - d = v - (d + 1) + 1 by omega, show u - d = 0 by omega,
        show u - (d + 1) = 0 by omega, h1, h0, add_sub_cancel_left, ite_eq_left ⟨hu, hv⟩]
      exact Finset.sum_congr rfl fun y _ => by rw [h0, add_sub_cancel]
    · rw [show v - d = 0 by omega, show u - d = 0 by omega, show v - (d + 1) = 0 by omega,
        show u - (d + 1) = 0 by omega, sub_self, ite_eq_right (by omega)]
      exact (Finset.sum_eq_zero fun y _ => by rw [sub_self, add_zero, mul_zero]).symm

/-- If the windows do not overlap, shares of them come to at most 1 at each step.

* `T`: the ways (implicit)
* `ζ`, `hζ`: the exponent, which is not negative (the first implicit)
* `u`, `v`, `d`: the windows and the step (implicit)
* `hd`: at most one window is open at this step
* `m`, `hm`, `h1`: shares that add up to 1 (the first implicit)

The result is an inequality. -/
theorem shares_open {T : Finset ℕ} {ζ : ℝ} (hζ : 0 ≤ ζ) {u v : ℕ → ℕ} {d : ℕ}
    (hd : ∀ j ∈ T, ∀ k ∈ T, u j ≤ d → d < v j → u k ≤ d → d < v k → j = k) {m : ℕ → ℝ}
    (hm : ∀ k, 0 ≤ m k) (h1 : ∑ k ∈ T, m k = 1) :
    ∑ k ∈ T, m k ^ ζ * inWindow (u k) (v k) d ≤ 1 := by
  by_cases hex : ∃ j ∈ T, u j ≤ d ∧ d < v j
  · obtain ⟨j, hj, hj1, hj2⟩ := hex
    rw [Finset.sum_eq_single_of_mem j hj fun k hk hne => by
      rw [inWindow, ite_eq_right fun h => hne (hd j hj k hk hj1 hj2 h.1 h.2).symm, mul_zero],
      inWindow, ite_eq_left ⟨hj1, hj2⟩, mul_one]
    exact Real.rpow_le_one (hm j) ((Finset.single_le_sum (fun k _ => hm k) hj).trans h1.le) hζ
  · rw [Finset.sum_eq_zero fun k hk => by
      rw [inWindow, ite_eq_right fun h => hex ⟨k, hk, h⟩, mul_zero]]
    exact zero_le_one

/-! ### A mixture of policies stays below the ceiling -/

/-- A mixture of policies is a policy.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `T`: the names of the policies (implicit)
* `p`, `hp`: the policies (the first implicit)
* `l`, `hl`, `h1`: their shares, which add up to 1 (the first implicit)

The result is `Laws`. -/
theorem laws_mix {T : Finset ℕ} {p : ℕ → Sit ι St → Ar → ℝ} (hp : ∀ k, N.Laws (p k)) {l : ℕ → ℝ}
    (hl : ∀ k, 0 ≤ l k) (h1 : ∑ k ∈ T, l k = 1) : N.Laws fun s a => ∑ k ∈ T, l k * p k s a := by
  intro s hs
  have h2 := (convex_lawsOn (N.base.menuAt s).toList).sum_mem (fun k _ => hl k) h1
    fun k _ => hp k s hs
  convert h2 using 1
  funext a
  simp [Finset.sum_apply]

/-- **What policies collect in windows that do not overlap, taken in shares, stays below the
ceiling.** The share `l` counts `l ^ ζ`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `B`, `hB`: the data and a ceiling (the first two implicit)
* `hS`: the data are sound
* `T`: the names of the policies (implicit)
* `p`, `hp`: the policies (the first implicit)
* `h`: the human
* `u`, `v`, `huv`, `hd`: a window for each policy; they do not overlap (the first two implicit)
* `m`, `d`: the number of steps that are left, and the number of steps that are over
* the condition after them: all windows are over after these steps
* `l`: the shares, which add up to 1
* `s`: the situation

The result is an inequality. -/
theorem Ceiling.windows {B : H → Sit ι St → ℝ} (hB : N.Ceiling B) (hS : N.Sound) {T : Finset ℕ}
    {p : ℕ → Sit ι St → Ar → ℝ} (hp : ∀ k, N.Laws (p k)) (h : H) {u v : ℕ → ℕ}
    (huv : ∀ k, u k ≤ v k)
    (hd : ∀ d, ∀ j ∈ T, ∀ k ∈ T, u j ≤ d → d < v j → u k ≤ d → d < v k → j = k) :
    ∀ m d, (∀ k ∈ T, v k ≤ d + m) → ∀ l : ℕ → ℝ, (∀ k, 0 ≤ l k) → ∑ k ∈ T, l k = 1 → ∀ s,
      ∑ k ∈ T, l k ^ N.par.ζ * (N.countWithin (p k) h (v k - d) s -
        N.countWithin (p k) h (u k - d) s) ≤ B h s - 1 := by
  intro m
  induction m with
  | zero =>
    intro d hv l _ _ s
    rw [Finset.sum_eq_zero fun k hk => by
      have := hv k hk
      have := huv k
      rw [show v k - d = 0 by omega, show u k - d = 0 by omega, sub_self, mul_zero]]
    exact sub_nonneg.2 (hB.one_le h s)
  | succ m ih =>
    intro d hv l hl h1 s
    have ih' := ih (d + 1) fun k hk => (hv k hk).trans (by omega)
    have hstep := hB.step _ (laws_mix hp hl h1) h s
    cases hμ : N.base.hand s with
    | some μ =>
      rw [step_hand _ h _ hμ] at hstep
      have hP := hS.handed s μ hμ
      have h2 : ∀ k, l k ^ N.par.ζ * (N.countWithin (p k) h (v k - d) s -
          N.countWithin (p k) h (u k - d) s) = Meas.expect μ fun s' => l k ^ N.par.ζ *
            (N.countWithin (p k) h (v k - (d + 1)) s' -
              N.countWithin (p k) h (u k - (d + 1)) s') := fun k => by
        rw [cut_hand hS _ h hμ, cut_hand hS _ h hμ, ← SafeAgents.expect_sub_fun,
          SafeAgents.expect_mul_left]
      have h3 : ∑ k ∈ T, l k ^ N.par.ζ * (N.countWithin (p k) h (v k - d) s -
          N.countWithin (p k) h (u k - d) s) = Meas.expect μ fun s' => ∑ k ∈ T, l k ^ N.par.ζ *
            (N.countWithin (p k) h (v k - (d + 1)) s' -
              N.countWithin (p k) h (u k - (d + 1)) s') := by
        rw [Finset.sum_congr rfl fun k _ => h2 k]
        simp only [Meas.expect, Finsupp.sum, smul_eq_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s' _ => (Finset.mul_sum _ _ _).symm
      rw [h3]
      refine (Meas.expect_mono hP.1 fun s' _ => ih' l hl h1 s').trans ?_
      rw [SafeAgents.expect_sub_fun, SafeAgents.expect_const, hP.2, one_mul]
      exact sub_le_sub_right hstep 1
    | none =>
      cases he : N.base.atEdge s with
      | true =>
        rw [step_edge _ h _ hμ he] at hstep
        have h2 : ∑ k ∈ T, l k ^ N.par.ζ * (N.countWithin (p k) h (v k - d) s -
            N.countWithin (p k) h (u k - d) s) =
            (∑ k ∈ T, l k ^ N.par.ζ * inWindow (u k) (v k) d) * (N.edgeV h s - 1) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by
            rw [window_edge (p k) h hμ he (huv k), mul_assoc]
        rw [h2]
        exact (mul_le_of_le_one_left (sub_nonneg.2 (hS.one_le_edge h s))
          (shares_open hS.zeta.le (hd d) hl h1)).trans (sub_le_sub_right hstep 1)
      | false =>
        match s, hμ, he, hstep with
        | [], _, he, _ => exact absurd he (by simp [atEdge])
        | ix :: up, hμ, he, hstep =>
          have hm : N.Moves (ix :: up) := ⟨hμ, he⟩
          rw [step_move _ h _ hm] at hstep
          refine le_trans ?_ (le_sub_iff_add_le'.2 hstep)
          rw [Finset.sum_congr rfl fun k _ => by rw [window_move (p k) h hm (huv k),
            Finset.mul_sum], Finset.sum_comm]
          refine Finset.sum_le_sum fun y _ => ?_
          obtain ⟨c, hc⟩ : ∃ c, c = (N.base.model ix.1).wayW h y / N.par.p₀ := ⟨_, rfl⟩
          have hc0 : 0 ≤ c := by
            rw [hc]
            refine div_nonneg (mul_nonneg ?_ (hS.stateW _ _)) hS.unit
            cases y.1 with
            | none => exact zero_le_one
            | some a => exact hS.actW _ _ _
          obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, ∀ k, q k = ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
              p k (ix :: up) a * Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH) :=
            ⟨_, fun _ => rfl⟩
          have hq0 : ∀ k, 0 ≤ q k := fun k => by
            rw [hq]
            exact Finset.sum_nonneg fun a _ => mul_nonneg ((hp k _ hm).1 a)
              (Finset.sum_nonneg fun d _ => mul_nonneg (hS.aim ix.1 h ix.2 y a d)
                (Real.exp_pos _).le)
          have hw : ∀ k, N.wayTerm (p k) h ix up y = c ^ (1 - N.par.ζ) * q k ^ N.par.ζ :=
            fun k => by rw [hc, hq]; rfl
          have hw' : N.wayTerm (fun s a => ∑ k ∈ T, l k * p k s a) h ix up y =
              c ^ (1 - N.par.ζ) * (∑ k ∈ T, l k * q k) ^ N.par.ζ := by
            have h2 : ∑ k ∈ T, l k * q k = ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
                (∑ k ∈ T, l k * p k (ix :: up) a) *
                  Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH) := by
              simp only [hq, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
                (mul_assoc _ _ _).symm
            rw [hc, h2]
            rfl
          have h2 := mul_le_mul_of_nonneg_left (share_rpow (T := T) hS.zeta (l := l) (q := q)
            (X := fun k => inWindow (u k) (v k) d +
              (N.countWithin (p k) h (v k - (d + 1)) ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) -
                N.countWithin (p k) h (u k - (d + 1)) ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)))
            hl hq0 (C := B h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) fun m' hm0 hm1 => by
              have h3 := shares_open hS.zeta.le (hd d) hm0 hm1
              have h4 := ih' m' hm0 hm1 ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)
              simp only [mul_add, Finset.sum_add_distrib]
              linarith) (Real.rpow_nonneg hc0 (1 - N.par.ζ))
          rw [hw', mul_assoc]
          refine le_trans (le_of_eq ?_) h2
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [hw]; ring

/-! ### Uniform convergence, and a policy that fits -/

/-- **If `ζ < 1` and there is a ceiling, the cuts of the numbers of goals converge uniformly** in
the policy.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `B`, `hB`: the data and a ceiling (the first two implicit)
* `hS`: the data are sound
* `hζ`: the exponent of the chances is below 1
* `h`, `s`: the human and the situation

The result is a uniform limit. -/
theorem Ceiling.count_settles {B : H → Sit ι St → ℝ} (hB : N.Ceiling B) (hS : N.Sound)
    (hζ : N.par.ζ < 1) (h : H) (s : Sit ι St) :
    TendstoUniformlyOn (fun n p => N.countWithin p h n s) (fun p => N.countForever p h s) atTop
      {p | N.Laws p} := by
  have key : ∀ ε > 0, ∃ n, ∀ p, N.Laws p → ∀ m,
      N.countWithin p h m s - N.countWithin p h n s < ε := by
    intro ε hε
    by_contra hne
    push Not at hne
    choose p hp V hV using hne
    obtain ⟨u, hu0, hu⟩ : ∃ u : ℕ → ℕ, u 0 = 0 ∧ ∀ k, u (k + 1) = V (u k) :=
      ⟨fun k => Nat.rec 0 (fun _ n => V n) k, rfl, fun _ => rfl⟩
    have hlt : ∀ k, u k < u (k + 1) := fun k => by
      by_contra hle
      have h1 := countWithin_mono hS (hp (u k)) h s (not_lt.1 hle)
      have h2 := hV (u k)
      rw [← hu] at h2
      simp only at h1
      linarith
    have hmono : StrictMono u := strictMono_nat_of_lt_succ hlt
    have hd : ∀ d, ∀ j k : ℕ, u j ≤ d → d < u (j + 1) → u k ≤ d → d < u (k + 1) → j = k := by
      intro d j k h1 h2 h3 h4
      have h5 := hmono.lt_iff_lt.1 (h1.trans_lt h4)
      have h6 := hmono.lt_iff_lt.1 (h3.trans_lt h2)
      omega
    have h1 : ∀ K : ℕ, 0 < K → (K : ℝ) ^ (1 - N.par.ζ) * ε ≤ B h s - 1 := by
      intro K hK
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have h2 := hB.windows hS (T := Finset.range K) (p := fun k => p (u k))
        (fun k => hp _) h (u := u) (v := fun k => u (k + 1)) (fun k => (hlt k).le)
        (fun d j _ k _ => hd d j k) (u K) 0 (fun k hk => by
          rw [Nat.zero_add]
          exact hmono.monotone (Finset.mem_range.1 hk)) (fun _ => 1 / (K : ℝ))
        (fun _ => (one_div_pos.2 hK').le) (by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hK'.ne']) s
      refine le_trans ?_ h2
      have h3 : ∑ _k ∈ Finset.range K, (1 / (K : ℝ)) ^ N.par.ζ * ε =
          (K : ℝ) ^ (1 - N.par.ζ) * ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.rpow_sub hK', Real.rpow_one,
          one_div, Real.inv_rpow hK'.le]
        ring
      rw [← h3]
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
        (Real.rpow_nonneg (one_div_pos.2 hK').le _)
      have h4 := hV (u k)
      rw [← hu] at h4
      exact h4
    obtain ⟨K, hK, hK0⟩ := ((((tendsto_rpow_atTop (sub_pos.2 hζ)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop ((B h s - 1) / ε)).and
        (eventually_gt_atTop 0)).exists
    have h2 := h1 K hK0
    have h3 := (div_lt_iff₀ hε).1 hK
    exact absurd h2 (not_le.2 h3)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := key (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop n₀] with n hn p hp
  have ht := countForever_tendsto hS hp h fun n => hB.within_le hS hp h n s
  have h1 := (countWithin_mono hS hp h s).ge_of_tendsto ht n
  have h2 : N.countForever p h s ≤ N.countWithin p h n₀ s + ε / 2 :=
    le_of_tendsto' ht fun m => by linarith [hn₀ p hp m]
  have h3 := countWithin_mono hS hp h s hn
  simp only at h1 h3
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

/-- **If `ζ < 1`, the numbers of goals have a ceiling and each move takes time, some policy is
consistent with the note's rule in all situations**, however many there are.

* `[Fintype H]`, `[Finite Ar]`: finitely many humans, and finitely many actions of the robot
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `C`, `hC`: the data and a ceiling (the first two implicit)
* `hζ`: the exponent of the chances is below 1
* `q`, `B`, `hT`: each move takes time, and the values at the edge are bounded (the first two
  implicit)
* `hH`, `hS`: hand-overs lower the rank, and the data are sound
* `hx`, `he`: `ξ` and `η` are positive
* `hm`: the robot has some action wherever it chooses

The result is a policy with its numbers. -/
theorem steady_ceiling [Fintype H] [Finite Ar] {C : H → Sit ι St → ℝ} (hC : N.Ceiling C)
    (hζ : N.par.ζ < 1) {q B : ℝ} (hT : N.TimeShrinks q B) (hH : N.base.HandLaw) (hS : N.Sound)
    (hx : 0 < N.par.ξ) (he : 0 < N.par.η) (hm : ∀ s, N.Moves s → (N.base.menuAt s).Nonempty) :
    ∃ p, N.Laws p ∧ ∀ F, N.Steady F p (N.countForever p) (N.lowForever p) :=
  steady_of_counts (hC.count_settles hS hζ) hT hH hS hx he hm

end OpenHier

end SafeAgents
