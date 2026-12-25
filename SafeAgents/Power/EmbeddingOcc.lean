import SafeAgents.Power.EmbeddingLP
import SafeAgents.Power.Axioms.SMInstSums

/-!
# The embedding theorem, level L: the time integral and the sum per event differ by one factor

Plan task 3.1 (Phase B), point (d), the part on time.  On a model of the paper every round lasts
one unit of time.  The LP sum can count each start state of an event once (the paper's reading,
`SafeAgents/Power/EmbeddingLP.lean`), or integrate the discounted value over the time that is
spent in the event.  With the rate `ω_r = ln(1/γ_r)` of the robot the second is the first times
the discounted length of one round,

  `κ = ∫_0^1 γ_r^t dt = (1 − γ_r)/ω_r`,

if the last state of the trajectory is counted for one unit of time.

* `embOcc_stepPath`: the step path of a list of values with durations 1 is `t ↦ x_⌊t⌋`.
* `embOcc_integral`: for a list of values, `∫_0^m γ^t f(x_⌊t⌋) dt = κ ∑_{u<m} γ^u f(x_u)`.
* `smEvLP_onRound_integral` (**occupation form = κ · per-event form**): on an embedded model, with
  `ρ λ_T = 1` and `κ_L λ_L = 1`,
  `E ∫_0^{m+1} γ_r^t 2^(−η P(s_⌊t⌋)) dt = κ 2^(−κ_L L(s))`, `m` the number of the later states.
* `smEvLP_onRound_integral_logb`: in log units the factor is the additive constant
  `−λ_L ld κ`.
* `smEvLP_onRound_integral_terminal`: at a terminal state the integral is `κ 2^(−η P(s))`, the
  terminal value of the time integral.
* `embOcc_factor_pos`, `embOcc_factor_lt_one`: `0 < κ < 1` for `0 < γ_r < 1`, so the two forms
  differ by a scale that is never 1, and the policies are ordered the same way by both.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory

/-- **The step path of a list of values, each with the duration 1**, is `t ↦ x_⌊t⌋` on `[0, m)`,
`m` the number of the values, the last one held for one unit.

* `y`: the last value
* `d`: the value of `getD` outside the list (not reached)
* `xs`: the values before the last one
* `u`: the time
* `h0`: `0 ≤ u`
* `h1`: `u < |xs| + 1`

The result is `stepPath (xs with the durations 1) y u = (xs ++ [y])_⌊u⌋`. -/
theorem embOcc_stepPath (y d : ℝ) : ∀ (xs : List ℝ) (u : ℝ), 0 ≤ u → u < xs.length + 1 →
    stepPath (xs.map fun x => (x, (1 : ℝ))) y u = (xs ++ [y]).getD ⌊u⌋₊ d
  | [], u, h0, h1 => by
    have h : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.2 (by simpa using h1)
    simp [stepPath, not_lt.2 h0, h]
  | x :: xs, u, h0, h1 => by
    by_cases hu : u < 1
    · have h : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.2 hu
      simp [stepPath, prefixPath, not_lt.2 h0, hu, h]
    · have hu' : 1 ≤ u := not_lt.1 hu
      have e : ⌊u⌋₊ = ⌊u - 1⌋₊ + 1 := by
        have h2 := Nat.floor_pos.2 hu'
        rw [Nat.floor_sub_one]
        omega
      have h2 := embOcc_stepPath y d xs (u - 1) (by linarith)
        (by push_cast [List.length_cons] at h1; linarith)
      simp only [List.map_cons, stepPath, prefixPath, not_lt.2 h0, hu, ↓reduceIte]
      rw [h2, e]
      rfl

/-- **The time integral of a list of values, each held for one unit, is `κ` times their
discounted sum**: `∫_0^m γ^t f(x_⌊t⌋) dt = (1 − γ)/ln(1/γ) · ∑_{u < m} γ^u f(x_u)`.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `f`: the function of the values
* `l`: the list of the values
* `hl`: it is not empty
* `d`: the value of `getD` outside the list (not reached)

The result is that equation. -/
theorem embOcc_integral {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (f : ℝ → ℝ) (l : List ℝ)
    (hl : l ≠ []) (d : ℝ) :
    ∫ u in Set.Ico (0 : ℝ) l.length, γ ^ u * f (l.getD ⌊u⌋₊ d)
      = (1 - γ) / Real.log (1 / γ) * discSum γ (l.map f) := by
  obtain ⟨xs, y, rfl⟩ : ∃ xs y, l = xs ++ [y] :=
    ⟨l.dropLast, l.getLast hl, (List.dropLast_append_getLast hl).symm⟩
  have h := (stepPath_integral_end (f := f) hγ hγ1 y (xs.map fun x => (x, (1 : ℝ)))
    (fun p hp => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp; exact zero_le_one)).2
  have hlen : ((xs.map fun x => (x, (1 : ℝ))).map Prod.snd).sum + 1
      = ((xs ++ [y]).length : ℝ) := by
    simp [List.map_map, Function.comp_def]
  have hsum : ((xs.map fun x => (x, (1 : ℝ))) ++ [(y, (1 : ℝ))]).map
      (fun p : ℝ × ℝ => (f p.1, p.2)) = ((xs ++ [y]).map f).map fun x => (x, (1 : ℝ)) := by
    simp [List.map_map, Function.comp_def]
  rw [hsum, evDiscSum_unit γ hγ1.ne, integral_indicator measurableSet_Ico, hlen] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ico fun u hu => ?_
  have h1 : u < (xs.length : ℝ) + 1 := by have := hu.2; simpa using this
  rw [← embOcc_stepPath y d xs u hu.1 h1]

/-- **The factor `κ = (1 − γ)/ln(1/γ)` is positive** for `0 < γ < 1`.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`

The result is that inequality. -/
theorem embOcc_factor_pos {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    0 < (1 - γ) / Real.log (1 / γ) :=
  div_pos (by linarith) (Real.log_pos (by rw [lt_div_iff₀ hγ]; linarith))

/-- **The factor `κ = (1 − γ)/ln(1/γ)` is below 1** for `0 < γ < 1`: the discounted length of one
round is less than its duration.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`

The result is that inequality. -/
theorem embOcc_factor_lt_one {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    (1 - γ) / Real.log (1 / γ) < 1 := by
  have h1 : Real.log γ < γ - 1 := Real.log_lt_sub_one_of_pos hγ hγ1.ne
  rw [one_div, Real.log_inv, div_lt_one (by linarith [Real.log_neg hγ hγ1])]
  linarith

section RhoOne

variable (P : PPObject ℝ) {lamT lamL γ η ρ κL : ℝ} {n : ℕ} {St Ar Ah Γ : Type}
  {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} {who : List (Fin n)}

/-- **Occupation form = κ · per-event form** (plan task 3.1, point (d)).  On an embedded model,
with `ρ λ_T = 1` and `κ_L λ_L = 1`, the expected time integral of the discounted value
`2^(−η P)` along the paper's trajectory, the last state counted for one unit of time, is
`κ = (1 − γ)/ln(1/γ)` times `2^(−κ_L L(s))`, the per-event form.

* `P`: the aggregate object (level P) of the general layer
* `lamT`, `lamL`, `γ`, `η`, `ρ`, `κL`: the parameters of the forms of levels T and L (implicit)
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the paper's states, the robot's and the
  humans' actions and the goal labels (implicit)
* `M`: the model of the Round domain over ℝ (implicit)
* `πr`: the robot's policy (implicit)
* `who`: the counted humans (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hρ`: `ρ λ_T = 1`
* `hκ`: `κ_L λ_L = 1`
* `hadm`: the pair of the model and the policy is admissible in the Round domain
* `hwho`: no human is counted twice
* `hne`: some human is counted
* `s`: the state

The result is `E ∫_0^{m+1} γ^t 2^(−η P(s_⌊t⌋)) dt = κ 2^(−κ_L L(s))`, `m` the number of the later
states of the trajectory. -/
theorem smEvLP_onRound_integral (hγ : 0 < γ) (hγ1 : γ < 1) (hρ : ρ * lamT = 1)
    (hκ : κL * lamL = 1) (hadm : Adm (roundDomain ℝ) M πr) (hwho : who.Nodup) (hne : who ≠ [])
    (s : St) :
    ((M.restLaw πr M.joint s).expect fun rest =>
        ∫ u in Set.Ico (0 : ℝ) (s :: rest).length,
          γ ^ u * (2 : ℝ) ^ (-(η * P.onRound.val M πr who ((s :: rest).getD ⌊u⌋₊ s))))
      = (1 - γ) / Real.log (1 / γ) *
        (2 : ℝ) ^ (-(κL * (smEvLP (smEvTP P lamT γ η) lamL ρ).onRound.val M πr who s)) := by
  rw [smEvLP_onRound_occ P hγ.le hγ1.ne hρ hκ hadm hwho hne s, ← FinDist.expect_const_mul]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  have h := embOcc_integral hγ hγ1 (fun x => (2 : ℝ) ^ (-(η * x)))
    ((s :: p.1).map fun s' => P.onRound.val M πr who s') (by simp)
    (P.onRound.val M πr who s)
  rw [List.length_map, List.map_map] at h
  simp only [List.getD_map] at h
  exact h

/-- **In log units the factor is an additive constant**: with `λ_L ≠ 0` (which `κ_L λ_L = 1`
gives), `−λ_L ld (E ∫ …) = L(s) − λ_L ld κ`, `κ = (1 − γ)/ln(1/γ)`.

* `P`, `lamT`, `lamL`, `γ`, `η`, `ρ`, `κL`, `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `πr`, `who`, `hγ`,
  `hγ1`, `hρ`, `hκ`, `hadm`, `hwho`, `hne`: as in `smEvLP_onRound_integral`
* `s`: the state

The result is that equation. -/
theorem smEvLP_onRound_integral_logb (hγ : 0 < γ) (hγ1 : γ < 1) (hρ : ρ * lamT = 1)
    (hκ : κL * lamL = 1) (hadm : Adm (roundDomain ℝ) M πr) (hwho : who.Nodup) (hne : who ≠ [])
    (s : St) :
    -(lamL * Real.logb 2 ((M.restLaw πr M.joint s).expect fun rest =>
        ∫ u in Set.Ico (0 : ℝ) (s :: rest).length,
          γ ^ u * (2 : ℝ) ^ (-(η * P.onRound.val M πr who ((s :: rest).getD ⌊u⌋₊ s)))))
      = (smEvLP (smEvTP P lamT γ η) lamL ρ).onRound.val M πr who s
        - lamL * Real.logb 2 ((1 - γ) / Real.log (1 / γ)) := by
  rw [smEvLP_onRound_integral P hγ hγ1 hρ hκ hadm hwho hne s,
    Real.logb_mul (embOcc_factor_pos hγ hγ1).ne' (Real.rpow_pos_of_pos two_pos _).ne',
    Real.logb_rpow two_pos (by norm_num)]
  linear_combination ((smEvLP (smEvTP P lamT γ η) lamL ρ).onRound.val M πr who s) * hκ

/-- **The terminal value of the time integral** (plan task 3.1, point (d)): at a terminal state
the time integral, with the state counted for one unit of time, is `κ 2^(−η P(s))`,
`κ = (1 − γ)/ln(1/γ)`; the per-event terminal value is `2^(−η P(s))`
(`smEvLP_onRound_terminal`).

* `P`, `γ`, `η`, `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `πr`, `who`, `hγ`, `hγ1`: as in
  `smEvLP_onRound_integral`
* `s`: the state (implicit)
* `hs`: `s` is terminal

The result is that equation. -/
theorem smEvLP_onRound_integral_terminal (hγ : 0 < γ) (hγ1 : γ < 1) {s : St}
    (hs : M.terminal s = true) :
    ((M.restLaw πr M.joint s).expect fun rest =>
        ∫ u in Set.Ico (0 : ℝ) (s :: rest).length,
          γ ^ u * (2 : ℝ) ^ (-(η * P.onRound.val M πr who ((s :: rest).getD ⌊u⌋₊ s))))
      = (1 - γ) / Real.log (1 / γ) * (2 : ℝ) ^ (-(η * P.onRound.val M πr who s)) := by
  have h := embOcc_integral hγ hγ1 (fun x => (2 : ℝ) ^ (-(η * x)))
    ([s].map fun s' => P.onRound.val M πr who s') (by simp) (P.onRound.val M πr who s)
  rw [List.length_map, List.map_map] at h
  simp only [List.getD_map] at h
  rw [RoundModel.trajRestLaw_terminal hs, FinDist.expect_pure, h]
  simp [discSum]

end RhoOne

end SafeAgents
