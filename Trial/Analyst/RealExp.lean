import SafeAgents.Analyst.Partial
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The misspecification bound for the power count with real exponents (plan task 8.2)

`SafeAgents/Analyst/MisspecCount.lean` bounds the error of the power count `∑_g v_g^ζ` for natural
exponents.  Here `ζ` is real, over ℝ.  If every capability is wrong by at most `b`, the count of `N`
goals is wrong

* for `ζ ≥ 1` by at most `N (1 - (1 - b)^ζ)`, which is at most `N ζ b` (`capCountR_sub_le`,
  `capCountR_sub_le_mul`), as for natural exponents;
* for `0 ≤ ζ ≤ 1` by at most `N b^ζ` (`capCountR_sub_le_of_le_one`).

The bound `b` may come from any theorem on capabilities; `Comparable.capCountR_error_le` puts in
the one of `gac_error_le`: `ζ n q ε` per goal, with `n` events to go and the tolerance `ε`.
-/

namespace SafeAgents

/-- **the power count with a real exponent**: `∑_g gac_g(x)^ζ`.

* `S`, `X`, `D`, `Γ`: the signature, the states, the laws of waiting times and the goal labels
* `G`, `w`: the game form and the weights of the moves
* `σ`, `tgt`: the state policy and the target set of each goal
* `cont`, `ζ`, `gs`, `x`: the boundary values, the exponent, the list of goals and the state

The result is a real number. -/
noncomputable def EventGameForm.capCountR {S : GameSig} {X D Γ : Type} (G : EventGameForm S X ℝ D)
    (w : Move S X → ℝ) (σ : Γ → StatePolicy S X ℝ) (tgt : Γ → X → Bool) (cont : X → ℝ) (ζ : ℝ)
    (gs : List Γ) (x : X) : ℝ :=
  (gs.map fun g => G.gac w (σ g) (tgt g) cont x ^ ζ).sum

/-- for a natural exponent `capCountR` is `capCount`

* `S`, `X`, `D`, `Γ`, `G`, `w`, `σ`, `tgt`, `cont`, `gs`, `x`: as in `capCountR`
* `n`: the natural exponent

The result is an equality of real numbers. -/
theorem EventGameForm.capCountR_natCast {S : GameSig} {X D Γ : Type} (G : EventGameForm S X ℝ D)
    (w : Move S X → ℝ) (σ : Γ → StatePolicy S X ℝ) (tgt : Γ → X → Bool) (cont : X → ℝ) (n : ℕ)
    (gs : List Γ) (x : X) : G.capCountR w σ tgt cont n gs x = G.capCount w σ tgt cont n gs x := by
  simp only [capCountR, capCount, Real.rpow_natCast]

/-- **one power, `ζ ≥ 1`**: among all pairs in `[0, 1]` at distance at most `c` the powers differ
most at the top, by convexity.

* `hb`, `hab`, `ha`, `h`: `0 ≤ b`; `b ≤ a`; `a ≤ 1`; `a - b ≤ c`
* `hc`, `hζ`: `c ≤ 1`; `1 ≤ ζ`
* `a`, `b`, `c`, `ζ`: real numbers, with `hb`, `hab`, `ha`: `0 ≤ b ≤ a ≤ 1`, `h`: the distance is at
  most `c`, `hc`: `c ≤ 1`, and `hζ`: `1 ≤ ζ`

The result is `a ^ ζ - b ^ ζ ≤ 1 - (1 - c) ^ ζ`. -/
theorem rpow_sub_rpow_le {a b c ζ : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) (h : a - b ≤ c)
    (hc : c ≤ 1) (hζ : 1 ≤ ζ) : a ^ ζ - b ^ ζ ≤ 1 - (1 - c) ^ ζ := by
  have hm := Real.rpow_le_rpow (sub_nonneg.2 hc) (show 1 - c ≤ 1 - (a - b) by linarith)
    (zero_le_one.trans hζ)
  suffices key : a ^ ζ + (1 - (a - b)) ^ ζ ≤ b ^ ζ + 1 by linarith
  rcases eq_or_lt_of_le (hab.trans ha) with h1 | h1
  · have : a = 1 := le_antisymm ha (h1 ▸ hab)
    simp [this, h1]
  · have hd : 0 < 1 - b := sub_pos.2 h1
    have ht0 : 0 ≤ (1 - a) / (1 - b) := div_nonneg (sub_nonneg.2 ha) hd.le
    have ht1 : 0 ≤ (a - b) / (1 - b) := div_nonneg (sub_nonneg.2 hab) hd.le
    have hs : (1 - a) / (1 - b) + (a - b) / (1 - b) = 1 := by field_simp; ring
    have hc := convexOn_rpow hζ
    have e1 := hc.2 (Set.mem_Ici.2 hb) (Set.mem_Ici.2 zero_le_one) ht0 ht1 hs
    have e2 := hc.2 (Set.mem_Ici.2 hb) (Set.mem_Ici.2 zero_le_one) ht1 ht0 ((add_comm _ _).trans hs)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at e1 e2
    rw [show (1 - a) / (1 - b) * b + (a - b) / (1 - b) = a by field_simp; ring] at e1
    rw [show (a - b) / (1 - b) * b + (1 - a) / (1 - b) = 1 - (a - b) by field_simp; ring] at e2
    have e3 : (1 - a) / (1 - b) * b ^ ζ + (a - b) / (1 - b) * b ^ ζ = b ^ ζ := by
      rw [← add_mul, hs, one_mul]
    linarith

/-- **one power, `0 ≤ ζ ≤ 1`**: the powers differ by at most the power of the distance

* `hb`, `hab`, `h0`, `h1`: `0 ≤ b`; `b ≤ a`; `0 ≤ ζ`; `ζ ≤ 1`
* `a`, `b`, `ζ`: real numbers, with `hb`, `hab`: `0 ≤ b ≤ a`, and `h0`, `h1`: `0 ≤ ζ ≤ 1`

The result is `a ^ ζ - b ^ ζ ≤ (a - b) ^ ζ`. -/
theorem rpow_sub_rpow_le_of_le_one {a b ζ : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (h0 : 0 ≤ ζ)
    (h1 : ζ ≤ 1) : a ^ ζ - b ^ ζ ≤ (a - b) ^ ζ := by
  have h := NNReal.rpow_add_le_add_rpow ⟨a - b, sub_nonneg.2 hab⟩ ⟨b, hb⟩ h0 h1
  have h' : ((a - b) + b) ^ ζ ≤ (a - b) ^ ζ + b ^ ζ := by exact_mod_cast h
  rw [sub_add_cancel] at h'
  linarith

variable {Γ : Type} {u v : Γ → ℝ}

/-- a bound for one power, for both orders of the two numbers, passes to the sum over the goals

* `gs`: a list of goals
* `h`: `∀ (g : Γ), (v g ≤ u g → u g ^ ζ - v g ^ ζ ≤ B) ∧ (u g ≤ v g → v g ^ ζ - u g ^ ζ ≤ B)`
* `Γ`, `u`, `v`: the goal labels and the two families of capabilities; `gs`: the list of goals
* `ζ`, `B`: the exponent and the bound, with `h`: it holds for the larger minus the smaller power
* `hζ`, `hu`, `hv`: the exponent and the capabilities are not negative

The result is the bound `gs.length * B`. -/
theorem abs_sum_rpow_sub_le {ζ B : ℝ} (hζ : 0 ≤ ζ) (hu : ∀ g, 0 ≤ u g) (hv : ∀ g, 0 ≤ v g)
    (h : ∀ g, (v g ≤ u g → u g ^ ζ - v g ^ ζ ≤ B) ∧ (u g ≤ v g → v g ^ ζ - u g ^ ζ ≤ B))
    (gs : List Γ) :
    |(gs.map fun g => u g ^ ζ).sum - (gs.map fun g => v g ^ ζ).sum| ≤ gs.length * B := by
  refine abs_sum_map_sub_le (fun g => ?_) gs
  rcases le_total (v g) (u g) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (hv g) hle hζ))]
    exact (h g).1 hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (hu g) hle hζ))]
    exact (h g).2 hle

/-- **the count for `ζ ≥ 1`**: if every capability is wrong by at most `b`, the count of `N` goals
is wrong by at most `N (1 - (1 - b)^ζ)`.

* `hu`, `hv`, `h`, `hb`: `∀ (g : Γ), 0 ≤ u g ∧ u g ≤ 1`; `∀ (g : Γ), 0 ≤ v g ∧ v g ≤ 1`; `∀ (g : Γ),
  |u g - v g| ≤ b`; `b ≤ 1`
* `hζ`: `1 ≤ ζ`
* `Γ`, `u`, `v`: the goal labels, the capabilities in the model and in reality, with `hu`, `hv`: in
  `[0, 1]`
* `b`: the bound, with `h`: it holds for every goal, and `hb`: at most 1
* `ζ`, `gs`: the exponent, with `hζ`: at least 1, and the list of goals

The result is a bound for the distance of the two sums. -/
theorem capCountR_sub_le (hu : ∀ g, 0 ≤ u g ∧ u g ≤ 1) (hv : ∀ g, 0 ≤ v g ∧ v g ≤ 1) {b : ℝ}
    (h : ∀ g, |u g - v g| ≤ b) (hb : b ≤ 1) {ζ : ℝ} (hζ : 1 ≤ ζ) (gs : List Γ) :
    |(gs.map fun g => u g ^ ζ).sum - (gs.map fun g => v g ^ ζ).sum|
      ≤ gs.length * (1 - (1 - b) ^ ζ) :=
  abs_sum_rpow_sub_le (zero_le_one.trans hζ) (fun g => (hu g).1) (fun g => (hv g).1) (fun g =>
    ⟨fun hle => rpow_sub_rpow_le (hv g).1 hle (hu g).2 (abs_le.1 (h g)).2 hb hζ,
      fun hle => rpow_sub_rpow_le (hu g).1 hle (hv g).2 (by linarith [(abs_le.1 (h g)).1]) hb hζ⟩)
    gs

/-- **the linear form for `ζ ≥ 1`**: at most `N ζ b`, by Bernoulli's inequality.

* `Γ`, `u`, `v`, `hu`, `hv`, `b`, `h`, `hb`, `ζ`, `hζ`, `gs`: as in `capCountR_sub_le`

The result is a bound for the distance of the two sums. -/
theorem capCountR_sub_le_mul (hu : ∀ g, 0 ≤ u g ∧ u g ≤ 1) (hv : ∀ g, 0 ≤ v g ∧ v g ≤ 1) {b : ℝ}
    (h : ∀ g, |u g - v g| ≤ b) (hb : b ≤ 1) {ζ : ℝ} (hζ : 1 ≤ ζ) (gs : List Γ) :
    |(gs.map fun g => u g ^ ζ).sum - (gs.map fun g => v g ^ ζ).sum| ≤ gs.length * (ζ * b) := by
  refine (capCountR_sub_le hu hv h hb hζ gs).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have := one_add_mul_self_le_rpow_one_add (s := -b) (by linarith) hζ
  rw [← sub_eq_add_neg] at this
  linarith

/-- **the count for `0 ≤ ζ ≤ 1`**: at most `N b^ζ`.

* `hu`, `hv`, `h0`, `h1`: `∀ (g : Γ), 0 ≤ u g`; `∀ (g : Γ), 0 ≤ v g`; `0 ≤ ζ`; `ζ ≤ 1`
* `Γ`, `u`, `v`, `b`, `h`, `gs`: as in `capCountR_sub_le`, with `hu`, `hv`: not negative
* `ζ`: the exponent, with `h0`, `h1`: in `[0, 1]`

The result is a bound for the distance of the two sums. -/
theorem capCountR_sub_le_of_le_one (hu : ∀ g, 0 ≤ u g) (hv : ∀ g, 0 ≤ v g) {b : ℝ}
    (h : ∀ g, |u g - v g| ≤ b) {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (gs : List Γ) :
    |(gs.map fun g => u g ^ ζ).sum - (gs.map fun g => v g ^ ζ).sum| ≤ gs.length * b ^ ζ :=
  abs_sum_rpow_sub_le h0 hu hv (fun g =>
    ⟨fun hle => (rpow_sub_rpow_le_of_le_one (hv g) hle h0 h1).trans
        (Real.rpow_le_rpow (sub_nonneg.2 hle) (abs_le.1 (h g)).2 h0),
      fun hle => (rpow_sub_rpow_le_of_le_one (hu g) hle h0 h1).trans
        (Real.rpow_le_rpow (sub_nonneg.2 hle) (by linarith [(abs_le.1 (h g)).1]) h0)⟩) gs

/-- a capability with weights and boundary values in `[0, 1]` lies in `[0, 1]`

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `g`: a test of the states
* `cont`: a number for each state (implicit)
* `hcont`: `∀ (x : X), 0 ≤ cont x ∧ cont x ≤ 1`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`, `hG`, `σ`, `hσ`: a well-formed form and a policy at its draws
* `w`, `hw`: the weights, in `[0, 1]`; `g`: the goal; `cont`, `hcont`: boundary values in `[0, 1]`
* `x`: the state

The result is the pair of the two inequalities. -/
theorem EventGameForm.gac_mem_unit {S : GameSig} {X K D : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K} (hw : G.UnitWeight w)
    (g : X → Bool) {cont : X → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (x : X) :
    0 ≤ G.gac w σ g cont x ∧ G.gac w σ g cont x ≤ 1 := by
  unfold gac
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact G.gacBelow_mem_unit hG hσ hw g hcont _ x (Nat.lt_succ_self _)

/-- **the bound for the power count with a real exponent `ζ ≥ 1`**: `ζ n q ε` per goal.

* `h`, `hε0`, `hε1`: `∀ (i : Γ), φ.Comparable G (τ i) w G' (τ' i) w' q`; `0 ≤ ε`; `ε ≤ 1`
* `hnear`: `∀ (i : Γ) (x : X), G.isTerminal x = false → FinDist.Near ε (FinDist.map φ.move
  (G.moveLaw (τ i) x)) (G'.moveLaw (τ' i) (φ.st x))`
* `S`, `S'`, `X`, `X'`, `D`, `[WaitWF D]`, `Γ`: the signatures and the states of reality and of the
  model, the laws of waiting times and the goal labels
* `φ`, `G`, `w`, `G'`, `w'`, `q`: the interpretation map, reality and the model with their weights,
  and the largest weight
* `τ`, `τ'`: the policies of every goal, with `h`: the two models can be compared for every goal
* `ε`: the tolerance per event, with `hε0`, `hε1`: in `[0, 1]`, and `hnear`: it holds
* `tgt`, `cont`, `hcont`: the target sets and the boundary values, in `[0, 1]`
* `ζ`, `hζ`, `gs`, `x`: the exponent, at least 1, the list of goals and the state of reality

The result is a bound for the distance of the two power counts. -/
theorem InterpMap.Comparable.capCountR_error_le {S S' : GameSig} {X X' D : Type} [WaitWF D]
    {φ : InterpMap S S' X X'} {G : EventGameForm S X ℝ D} {w : Move S X → ℝ}
    {G' : EventGameForm S' X' ℝ D} {w' : Move S' X' → ℝ} {q : ℝ} {τ : Γ → StatePolicy S X ℝ}
    {τ' : Γ → StatePolicy S' X' ℝ} (h : ∀ i, φ.Comparable G (τ i) w G' (τ' i) w' q) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hnear : ∀ i x, G.isTerminal x = false →
      FinDist.Near ε ((G.moveLaw (τ i) x).map φ.move) (G'.moveLaw (τ' i) (φ.st x)))
    (tgt : Γ → X' → Bool) {cont : X' → ℝ} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) {ζ : ℝ}
    (hζ : 1 ≤ ζ) (gs : List Γ) (x : X) :
    |G'.capCountR w' τ' tgt cont ζ gs (φ.st x)
        - G.capCountR w τ (fun i => tgt i ∘ φ.st) (cont ∘ φ.st) ζ gs x|
      ≤ gs.length * (ζ * (G.rank x * (q * ε))) := by
  cases gs with
  | nil => simp [EventGameForm.capCountR]
  | cons i₀ gs =>
    have hi := h i₀
    refine (capCountR_sub_le_mul (b := errBound q ε (G.rank x))
      (fun i => EventGameForm.gac_mem_unit (h i).wf' (h i).pol' (fun m hm =>
        ⟨((h i).range' m hm).1, ((h i).range' m hm).2.trans (h i).q_le_one⟩) _ hcont _)
      (fun i => EventGameForm.gac_mem_unit (h i).wf (h i).pol (fun m hm =>
        ⟨((h i).range m hm).1, ((h i).range m hm).2.trans (h i).q_le_one⟩) _ (fun _ => hcont _) _)
      (fun i => (h i).gac_error_le hε0 hε1 (hnear i) (tgt i) hcont x)
      (errBound_mem hi.q_nonneg hi.q_le_one hε0 hε1 _).2 hζ _).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (errBound_le_mul hi.q_nonneg hi.q_le_one hε0 hε1 _) (zero_le_one.trans hζ))
      (Nat.cast_nonneg _)

end SafeAgents
