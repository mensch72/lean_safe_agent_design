import Trial.Analyst.VersionsWeightError

/-!
# Capabilities and power counts when only the waiting weights differ (P13)

`Trial/Analyst/VersionsWeightError.lean` bounds the error of a linear metric when an interpretation
map commutes with the closed dynamics, the contributions, continuation factors and end values agree
along it, and only the weights of a real move and its image differ, by at most `ε` at the source
state (`WeightGapAt`).  This file draws the consequences for capabilities and for the power count.

* `InterpMap.Commutes.gac_weight_error_le_met`: the capability of a goal is wrong by at most the
  mean met sum of the weight gaps along the plays of reality, until the goal is hit (the plain
  `metSum` of `VersionsWeightError.lean`, with the continuation factor killed on hits).
* `InterpMap.Commutes.gac_weight_error_le_met_sum`: the same bound with the plain sum of the gaps,
  without the weights (`metSum_le_sum`).
* `InterpMap.Commutes.gac_weight_error_le_rank`: if every gap is at most `ε₀`, the error is at most
  `rank x * ε₀`.
* `InterpMap.abs_sum_pow_sub_le`: if each term of two lists in `[0, 1]` differs by at most `b`, the
  sums of their `ζ`-th powers differ by at most `ζ * ∑ b`.
* `InterpMap.Commutes.capCount_weight_error_le_met_sum`: the power count of `ζ ∈ ℕ` is wrong by at
  most `ζ` times the plain sum of the per-goal mean sums of the gaps.
* `InterpMap.Commutes.capCount_weight_error_le_rank`: the same with `ε₀` and the rank of the start
  state, `ζ * N * rank x * ε₀` for `N` goals.

The measurable-reality half of P13 is not treated here; `K` always names the scalars.
-/

namespace SafeAgents


section PowerLipschitz

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the powers of two numbers in `[0, 1]` differ by at most `ζ` times their distance**, for
`b ≤ a`: an induction on `ζ` from `a^(n+1) - b^(n+1) = a (a^n - b^n) + (a - b) b^n`.

* `K`: the scalars, a linearly ordered field
* `a`, `b`: the two numbers in `[0, 1]`, with `0 ≤ b`, `b ≤ a` and `a ≤ 1`
* `n`: the exponent
* `ha`, `hb`: `a ≤ 1`; `0 ≤ b`
* `hba`: `b ≤ a`

The result is `a ^ n - b ^ n ≤ n * (a - b)`. -/
theorem pow_sub_pow_le_nat_mul {a b : K} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1) :
    ∀ n : ℕ, a ^ n - b ^ n ≤ (n : K) * (a - b)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_sub_pow_le_nat_mul hb hba ha n
    have hnonneg : 0 ≤ a ^ n - b ^ n := sub_nonneg.2 (pow_le_pow_left₀ hb hba n)
    have hbpow : b ^ n ≤ 1 := pow_le_one₀ (n := n) hb (hba.trans ha)
    have hstep : a ^ (n + 1) - b ^ (n + 1)
        = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [hstep]
    have h1 : a * (a ^ n - b ^ n) ≤ a ^ n - b ^ n := by
      simpa using mul_le_mul_of_nonneg_right ha hnonneg
    have h2 : (a - b) * b ^ n ≤ (a - b) * 1 :=
      mul_le_mul_of_nonneg_left hbpow (sub_nonneg.2 hba)
    rw [mul_one] at h2
    have hcast : ((n + 1 : ℕ) : K) = (n : K) + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- **the powers of two numbers in `[0, 1]` differ by at most `ζ` times their distance**.

* `K`: the scalars, a linearly ordered field
* `a`, `b`: the two numbers in `[0, 1]`
* `c`: a bound on their distance
* `ha0`, `ha1`, `hb0`, `hb1`: `0 ≤ a ≤ 1`; `0 ≤ b ≤ 1`
* `hc`: `|a - b| ≤ c`
* `ζ`: the exponent

The result is `|a ^ ζ - b ^ ζ| ≤ ζ * c`. -/
theorem abs_pow_sub_pow_le_mul {a b c : K} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hc : |a - b| ≤ c) (ζ : ℕ) :
    |a ^ ζ - b ^ ζ| ≤ (ζ : K) * c := by
  rcases le_total b a with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hb0 hle ζ))]
    have h1 := pow_sub_pow_le_nat_mul hb0 hle ha1 ζ
    have h2 : a - b ≤ c := (le_abs_self _).trans hc
    calc a ^ ζ - b ^ ζ ≤ (ζ : K) * (a - b) := h1
      _ ≤ (ζ : K) * c := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ ha0 hle ζ))]
    have h1 := pow_sub_pow_le_nat_mul ha0 hle hb1 ζ
    have h2 : b - a ≤ c := by
      rw [abs_sub_comm] at hc
      exact (le_abs_self (b - a)).trans hc
    calc b ^ ζ - a ^ ζ ≤ (ζ : K) * (b - a) := h1
      _ ≤ (ζ : K) * c := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- **the power sums of two families in `[0, 1]` differ by at most `ζ` times the sum of the
per-term bounds**, by termwise Lipschitz and the triangle inequality.

* `K`, `Γ`: the scalars and the labels
* `u`, `v`: the two families of numbers in `[0, 1]`
* `b`: the per-term bound
* `hu`, `hv`: `0 ≤ u g ≤ 1` and `0 ≤ v g ≤ 1` for every label
* `h`: `|u g - v g| ≤ b g` for every label
* `ζ`: the exponent
* `gs`: the list of labels

The result is
`|∑_{g ∈ gs} u g ^ ζ - ∑_{g ∈ gs} v g ^ ζ| ≤ ζ * ∑_{g ∈ gs} b g`. -/
theorem abs_sum_pow_sub_le {Γ : Type} {u v b : Γ → K}
    (hu : ∀ g, 0 ≤ u g ∧ u g ≤ 1) (hv : ∀ g, 0 ≤ v g ∧ v g ≤ 1)
    (h : ∀ g, |u g - v g| ≤ b g) (ζ : ℕ) (gs : List Γ) :
    |(gs.map fun g => u g ^ ζ).sum - (gs.map fun g => v g ^ ζ).sum|
      ≤ (ζ : K) * (gs.map b).sum := by
  induction gs with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have hterm := abs_pow_sub_pow_le_mul (hu i).1 (hu i).2 (hv i).1 (hv i).2 (h i) ζ
    have hsplit : u i ^ ζ + (l.map fun g => u g ^ ζ).sum
        - (v i ^ ζ + (l.map fun g => v g ^ ζ).sum)
        = (u i ^ ζ - v i ^ ζ)
          + ((l.map fun g => u g ^ ζ).sum - (l.map fun g => v g ^ ζ).sum) := by ring
    rw [hsplit]
    calc |(u i ^ ζ - v i ^ ζ)
          + ((l.map fun g => u g ^ ζ).sum - (l.map fun g => v g ^ ζ).sum)|
        ≤ |u i ^ ζ - v i ^ ζ|
          + |(l.map fun g => u g ^ ζ).sum - (l.map fun g => v g ^ ζ).sum| := abs_add_le _ _
      _ ≤ (ζ : K) * b i + (ζ : K) * (l.map b).sum := add_le_add hterm ih
      _ = (ζ : K) * (b i + (l.map b).sum) := by ring

end PowerLipschitz

namespace InterpMap

variable {S S' : GameSig} {X X' K D : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
  {φ : InterpMap S S' X X'} {G : EventGameForm S X K D} {σ : StatePolicy S X K}
  {G' : EventGameForm S' X' K D} {σ' : StatePolicy S' X' K}

/-- **the error of a capability when only the weights differ**: if the map commutes with the closed
dynamics, both weight functions are unit weights, the ends keep their values, and the weight of the
image of a move differs from the weight of the move by at most `ε` at its source, then the
capability of a goal in the model is wrong by at most the mean, over the plays of reality from `x`,
of the met sum of the gaps, where the factor of a move is its weight multiplied by zero at a hit and
by one elsewhere.

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures and states of reality and of the model, the scalars
  and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the arithmetic, the order
  and the laws of waiting times
* `φ`: the interpretation map
* `G`, `σ`, `G'`, `σ'`: reality, its policy, the model and its policy
* `h`: the map commutes with the closed dynamics
* `hG`, `hG'`: both forms are well formed
* `hσ`, `hσ'`: both policies are policies at the draws
* `w`, `w'`: the weights of the moves of reality and of the model
* `hw`, `hw'`: both weights lie in `[0, 1]` on the moves
* `ε`, `hε`: the tolerance at each real state, and its nonnegativity
* `hgap`: the weights differ by at most `ε` at each real move (`WeightGapAt`)
* `g`: the goal, a set of states of the model
* `cont`, `hcont`: the end values of the model, and the hypothesis that they lie in `[0, 1]`
* `x`: the state of reality

The result is
`|G'.gac w' σ' g cont (φ.st x) - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x| ≤ E[metSum (w * 1[not hit]) ε]`. -/
theorem Commutes.gac_weight_error_le_met
    (h : φ.Commutes G σ G' σ') (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hG' : G'.WF) (hσ' : σ'.IsPolicyAtDraws G')
    {w : Move S X → K} {w' : Move S' X' → K}
    (hw : G.UnitWeight w) (hw' : G'.UnitWeight w')
    {ε : X → K} (hε : ∀ x, 0 ≤ ε x) (hgap : WeightGapAt φ G w w' ε)
    (g : X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (x : X) :
    |G'.gac w' σ' g cont (φ.st x)
        - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x|
      ≤ (G.pathLawFrom σ x).expect
          (metSum (fun m => w m * if G.hit (g ∘ φ.st) m then 0 else 1) ε) := by
  have hhit : ∀ m, G'.hit g (φ.move m) = G.hit (g ∘ φ.st) m :=
    G.hit_map G' φ.E φ.A φ.st h.wp fun _ => rfl
  have hfac : ∀ m, G.IsMove m →
      0 ≤ w m * (if G.hit (g ∘ φ.st) m then (0 : K) else 1) := by
    intro m hm
    have h1 := hw m hm
    split_ifs
    · simp
    · simpa using h1.1
  have hrange : ∀ m, G.IsMove m →
      |(if G'.hit g (φ.move m) then (1 : K) else 0)
        + (if G'.hit g (φ.move m) then 0 else 1)
          * G'.linValue w' σ' (fun m => if G'.hit g m then 1 else 0)
              (fun m => if G'.hit g m then 0 else 1) cont (φ.move m).dst| ≤ 1 := by
    intro m hm
    have hbelow : ∀ y, 0 ≤ G'.gacBelow w' σ' g cont y
        ∧ G'.gacBelow w' σ' g cont y ≤ 1 := fun y =>
      G'.gacBelow_mem_unit hG' hσ' hw' g hcont _ y (Nat.lt_succ_self _)
    change |(if G'.hit g (φ.move m) then (1 : K) else 0)
        + (if G'.hit g (φ.move m) then 0 else 1)
          * G'.gacBelow w' σ' g cont (φ.move m).dst| ≤ 1
    split_ifs
    · simp
    · rw [zero_add, one_mul, abs_of_nonneg (hbelow (φ.move m).dst).1]
      exact (hbelow (φ.move m).dst).2
  have key := linValue_weight_error_le_met h hG hσ hG' hσ' (w := w)
    (cm := fun m => if G.hit (g ∘ φ.st) m then 1 else 0)
    (κ := fun m => if G.hit (g ∘ φ.st) m then 0 else 1) (cont := cont ∘ φ.st)
    (w' := w') (cm' := fun m => if G'.hit g m then 1 else 0)
    (κ' := fun m => if G'.hit g m then 0 else 1) (cont' := cont)
    (by intro x ht; rfl)
    (by
      intro m hm
      exact ⟨by rw [hhit], by rw [hhit]⟩)
    hfac hε hgap (R := 1) zero_le_one hrange x
  rw [one_mul] at key
  have hit_eq : ∀ y : X', G'.gac w' σ' g cont y
      = if g y then 1 else G'.gacBelow w' σ' g cont y := fun _ => rfl
  have hit_eq' : ∀ y : X, G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) y
      = if g (φ.st y) then 1 else G.gacBelow w σ (g ∘ φ.st) (cont ∘ φ.st) y := fun _ => rfl
  rw [hit_eq, hit_eq']
  by_cases hg : g (φ.st x) = true
  · simp only [hg, ite_true, sub_self, abs_zero]
    have h0 : (G.pathLawFrom σ x).expect (fun _ => (0 : K)) = 0 := by
      simp [FinDist.expect]
    refine h0.symm.le.trans ?_
    refine FinDist.expect_mono_charges (G.pathLaw_isProb hG σ hσ _ x).1 ?_
    intro l hl
    exact metSum_nonneg hε l fun m hm => hfac m (isMove_of_mem_history
      (G.pathLaw_sound hσ.onMenu _ x l hl).1 hm)
  · have hg0 : g (φ.st x) = false := by simpa using hg
    simp only [hg0, Bool.false_eq_true, ite_false]
    exact key

/-- **the error of a capability with the plain sum of the gaps**: the same bound as
`gac_weight_error_le_met`, with the weights removed from the sum of the gaps.

* `h`, `hG`, `hσ`, `hG'`, `hσ'`, `ε`, `hε`, `hgap`, `g`, `cont`, `hcont`, `x`: as in
  `gac_weight_error_le_met`
* `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `G'`, `σ`, `σ'`: as in `gac_weight_error_le_met`
* `w`, `w'`: the weights of the moves of reality and of the model, with `hw`, `hw'`: both lie in
  `[0, 1]` on the moves

The result is
`|G'.gac w' σ' g cont (φ.st x) - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x| ≤ E[∑ ε m.src]`. -/
theorem Commutes.gac_weight_error_le_met_sum
    (h : φ.Commutes G σ G' σ') (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hG' : G'.WF) (hσ' : σ'.IsPolicyAtDraws G')
    {w : Move S X → K} {w' : Move S' X' → K}
    (hw : G.UnitWeight w) (hw' : G'.UnitWeight w')
    {ε : X → K} (hε : ∀ x, 0 ≤ ε x) (hgap : WeightGapAt φ G w w' ε)
    (g : X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (x : X) :
    |G'.gac w' σ' g cont (φ.st x)
        - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x|
      ≤ (G.pathLawFrom σ x).expect (fun l => (l.map fun m => ε m.src).sum) := by
  refine (h.gac_weight_error_le_met hG hσ hG' hσ' hw hw' hε hgap g hcont x).trans ?_
  refine FinDist.expect_mono_charges (G.pathLaw_isProb hG σ hσ _ x).1 fun l hl => ?_
  have hκ : ∀ m ∈ l, 0 ≤ (fun m => w m * if G.hit (g ∘ φ.st) m then (0 : K) else 1) m
      ∧ (fun m => w m * if G.hit (g ∘ φ.st) m then (0 : K) else 1) m ≤ 1 := by
    intro m hm
    have h1 := hw m (isMove_of_mem_history (G.pathLaw_sound hσ.onMenu _ x l hl).1 hm)
    dsimp only
    split_ifs
    · simp
    · simpa using h1
  exact (metSum_le_sum hε l hκ).2

/-- **the error of a capability with one tolerance for all states**: if every gap is at most
`ε₀`, the capability is wrong by at most `rank x * ε₀`.

* `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `G'`, `σ`, `σ'`: as in
  `gac_weight_error_le_met`
* `h`, `hG`, `hσ`, `hG'`, `hσ'`, `w`, `w'`, `hw`, `hw'`, `ε`, `hgap`, `g`, `cont`, `hcont`, `x`:
  as in `gac_weight_error_le_met`
* `ε₀`, `h0`: the tolerance for all states and its nonnegativity
* `hε`: the hypothesis that every `ε x` is at most `ε₀`

The result is
`|G'.gac w' σ' g cont (φ.st x) - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x| ≤ rank x * ε₀`. -/
theorem Commutes.gac_weight_error_le_rank
    (h : φ.Commutes G σ G' σ') (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hG' : G'.WF) (hσ' : σ'.IsPolicyAtDraws G')
    {w : Move S X → K} {w' : Move S' X' → K}
    (hw : G.UnitWeight w) (hw' : G'.UnitWeight w')
    {ε : X → K} (hε : ∀ x, 0 ≤ ε x) (hgap : WeightGapAt φ G w w' ε)
    (g : X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1)
    {ε₀ : K} (h0 : 0 ≤ ε₀) (hle : ∀ x, ε x ≤ ε₀) (x : X) :
    |G'.gac w' σ' g cont (φ.st x)
        - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x|
      ≤ (G.rank x : K) * ε₀ :=
  (h.gac_weight_error_le_met_sum hG hσ hG' hσ' hw hw' hε hgap g hcont x).trans
    (expect_sum_met_le_rank hG hσ h0 hle x)

section Count

variable {Γ : Type} {τ : Γ → StatePolicy S X K} {τ' : Γ → StatePolicy S' X' K}

/-- **the error of the power count with the plain sum of the gaps**: for natural `ζ`, if the map
commutes for every goal, the weights are unit weights, the ends lie in `[0, 1]`, and the weights
differ by at most `ε` at each real state, then the power count is wrong by at most `ζ` times the
sum over the goals of the mean plain sum of the gaps along the real plays.

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures and states of reality and of the model, the scalars
  and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the arithmetic, the order
  and the laws of waiting times
* `φ`: the interpretation map
* `G`, `G'`: reality and the model
* `Γ`: the goal labels
* `τ`, `τ'`: the policy in force for each goal label, in reality and in the model
* `h`: for every goal label the map commutes with the closed dynamics
* `hG`, `hG'`: both forms are well formed
* `hτ`, `hτ'`: all policies are policies at the draws
* `w`, `w'`, `hw`, `hw'`: the weights of the moves and the hypothesis that they lie in `[0, 1]`
* `ε`, `hε`, `hgap`: the tolerance at each real state, its nonnegativity and the weight gap
* `tgt`: the target set of each goal label, in the model
* `cont`, `hcont`: the end values and the hypothesis that they lie in `[0, 1]`
* `ζ`: the exponent
* `gs`: the list of goal labels
* `x`: the state of reality

The result is
`|G'.capCount w' τ' tgt cont ζ gs (φ.st x) - G.capCount w τ (tgt ∘ φ.st) (cont ∘ φ.st) ζ gs x|`
`≤ ζ * ∑_{g ∈ gs} E_{plays of τ g from x}[∑ ε m.src]`. -/
theorem Commutes.capCount_weight_error_le_met_sum
    (h : ∀ g, φ.Commutes G (τ g) G' (τ' g))
    (hG : G.WF) (hτ : ∀ g, (τ g).IsPolicyAtDraws G)
    (hG' : G'.WF) (hτ' : ∀ g, (τ' g).IsPolicyAtDraws G')
    {w : Move S X → K} {w' : Move S' X' → K}
    (hw : G.UnitWeight w) (hw' : G'.UnitWeight w')
    {ε : X → K} (hε : ∀ x, 0 ≤ ε x) (hgap : WeightGapAt φ G w w' ε)
    (tgt : Γ → X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1)
    (ζ : ℕ) (gs : List Γ) (x : X) :
    |G'.capCount w' τ' tgt cont ζ gs (φ.st x)
        - G.capCount w τ (fun g => tgt g ∘ φ.st) (cont ∘ φ.st) ζ gs x|
      ≤ (ζ : K) * (gs.map fun g =>
          (G.pathLawFrom (τ g) x).expect
            (fun l => (l.map fun m => ε m.src).sum)).sum := by
  have hu : ∀ g, 0 ≤ G'.gac w' (τ' g) (tgt g) cont (φ.st x)
      ∧ G'.gac w' (τ' g) (tgt g) cont (φ.st x) ≤ 1 := by
    intro g
    unfold EventGameForm.gac
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact G'.gacBelow_mem_unit hG' (hτ' g) hw' (tgt g) hcont _ _
        (Nat.lt_succ_self _)
  have hv : ∀ g, 0 ≤ G.gac w (τ g) (tgt g ∘ φ.st) (cont ∘ φ.st) x
      ∧ G.gac w (τ g) (tgt g ∘ φ.st) (cont ∘ φ.st) x ≤ 1 := by
    intro g
    unfold EventGameForm.gac
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact G.gacBelow_mem_unit hG (hτ g) hw _ (fun _ => hcont _) _ _
        (Nat.lt_succ_self _)
  have hb : ∀ g, |G'.gac w' (τ' g) (tgt g) cont (φ.st x)
      - G.gac w (τ g) (tgt g ∘ φ.st) (cont ∘ φ.st) x|
      ≤ (G.pathLawFrom (τ g) x).expect
          (fun l => (l.map fun m => ε m.src).sum) := fun g =>
    (h g).gac_weight_error_le_met_sum hG (hτ g) hG' (hτ' g) hw hw' hε hgap
      (tgt g) hcont x
  have key := abs_sum_pow_sub_le hu hv hb ζ gs
  simpa only [EventGameForm.capCount, List.map_map, Function.comp_def] using key

/-- **the error of the power count with one tolerance for all states**: if every gap is at most
`ε₀`, the power count of `N` goals is wrong by at most `ζ * N * rank x * ε₀`.

* `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `G'`, `Γ`, `τ`, `τ'`, `h`, `hG`, `hτ`, `hG'`, `hτ'`,
  `w`, `w'`, `hw`, `hw'`, `ε`, `hgap`, `tgt`, `cont`, `hcont`, `ζ`, `gs`, `x`: as in
  `capCount_weight_error_le_met_sum`
* `ε₀`, `h0`, `hle`: the tolerance for all states, its nonnegativity and the hypothesis that every
  `ε x` is at most `ε₀`

The result is
`|G'.capCount w' τ' tgt cont ζ gs (φ.st x) - G.capCount w τ (tgt ∘ φ.st) (cont ∘ φ.st) ζ gs x|`
`≤ gs.length * (ζ * (rank x * ε₀))`. -/
theorem Commutes.capCount_weight_error_le_rank
    (h : ∀ g, φ.Commutes G (τ g) G' (τ' g))
    (hG : G.WF) (hτ : ∀ g, (τ g).IsPolicyAtDraws G)
    (hG' : G'.WF) (hτ' : ∀ g, (τ' g).IsPolicyAtDraws G')
    {w : Move S X → K} {w' : Move S' X' → K}
    (hw : G.UnitWeight w) (hw' : G'.UnitWeight w')
    {ε : X → K} (hε : ∀ x, 0 ≤ ε x) (hgap : WeightGapAt φ G w w' ε)
    (tgt : Γ → X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1)
    (ζ : ℕ) (gs : List Γ) (x : X) {ε₀ : K} (h0 : 0 ≤ ε₀) (hle : ∀ x, ε x ≤ ε₀) :
    |G'.capCount w' τ' tgt cont ζ gs (φ.st x)
        - G.capCount w τ (fun g => tgt g ∘ φ.st) (cont ∘ φ.st) ζ gs x|
      ≤ gs.length * ((ζ : K) * ((G.rank x : K) * ε₀)) := by
  refine (Commutes.capCount_weight_error_le_met_sum h hG hτ hG' hτ' hw hw' hε hgap tgt hcont
    ζ gs x).trans ?_
  have hsum : (gs.map fun g =>
      (G.pathLawFrom (τ g) x).expect
        (fun l => (l.map fun m => ε m.src).sum)).sum ≤
      (gs.length : K) * ((G.rank x : K) * ε₀) := by
    have habs : ∀ g ∈ gs, (G.pathLawFrom (τ g) x).expect
        (fun l => (l.map fun m => ε m.src).sum) ≤ (G.rank x : K) * ε₀ :=
      fun g _ => expect_sum_met_le_rank hG (hτ g) h0 hle x
    have hnonneg : 0 ≤ (G.rank x : K) * ε₀ :=
      mul_nonneg (Nat.cast_nonneg _) h0
    clear * - habs hnonneg
    induction gs with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := habs i List.mem_cons_self
      have h2 : (l.map fun g =>
          (G.pathLawFrom (τ g) x).expect
            (fun l => (l.map fun m => ε m.src).sum)).sum
          ≤ (l.length : K) * ((G.rank x : K) * ε₀) :=
        ih fun g hg => habs g (List.mem_cons_of_mem _ hg)
      calc (G.pathLawFrom (τ i) x).expect
            (fun l => (l.map fun m => ε m.src).sum)
          + (l.map fun g =>
            (G.pathLawFrom (τ g) x).expect
              (fun l => (l.map fun m => ε m.src).sum)).sum
          ≤ (G.rank x : K) * ε₀ + (l.length : K) * ((G.rank x : K) * ε₀) :=
            add_le_add h1 h2
        _ = ((l.length : K) + 1) * ((G.rank x : K) * ε₀) := by ring
  calc (ζ : K) * (gs.map fun g =>
        (G.pathLawFrom (τ g) x).expect
          (fun l => (l.map fun m => ε m.src).sum)).sum
      ≤ (ζ : K) * ((gs.length : K) * ((G.rank x : K) * ε₀)) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = gs.length * ((ζ : K) * ((G.rank x : K) * ε₀)) := by ring

end Count

end InterpMap


namespace InterpMap

variable {S S' : GameSig} {X X' D : Type} [WaitWF D]
  {φ : InterpMap S S' X X'} {G : EventGameForm S X ℝ D} {σ : StatePolicy S X ℝ}
  {G' : EventGameForm S' X' ℝ D} {σ' : StatePolicy S' X' ℝ}
  {Γ : Type} {τ : Γ → StatePolicy S X ℝ} {τ' : Γ → StatePolicy S' X' ℝ}

/-- **the real-exponent power count with one tolerance for all states**: over `ℝ`, if every
weight gap is at most `ε₀`, the rank times `ε₀` is at most one, and the exponent is at least one,
then the power count is wrong by at most `N (1 - (1 - rank x * ε₀)^ζ)`.

* `S`, `S'`, `X`, `X'`, `D`: the signatures and states of reality and of the model and the laws of
  waiting times
* `φ`, `G`, `G'`, `Γ`, `τ`, `τ'`, `h`, `hG`, `hτ`, `hG'`, `hτ'`, `w`, `w'`, `hw`, `hw'`, `ε`,
  `hgap`, `tgt`, `cont`, `hcont`, `gs`, `x`: as in `capCount_weight_error_le_met_sum`, over `ℝ`
* `ε₀`, `h0`, `hle`: the tolerance for all states, its nonnegativity and the hypothesis that every
  `ε x` is at most `ε₀`
* `ζ`, `hζ`: the exponent, at least one
* `hB`: `rank x * ε₀ ≤ 1`

The result is
`|G'.capCountR w' τ' tgt cont ζ gs (φ.st x) - G.capCountR w τ (tgt ∘ φ.st) (cont ∘ φ.st) ζ gs x|`
`≤ gs.length * (1 - (1 - rank x * ε₀) ^ ζ)`. -/
theorem Commutes.capCountR_weight_error_le_rank
    (h : ∀ g, φ.Commutes G (τ g) G' (τ' g))
    (hG : G.WF) (hτ : ∀ g, (τ g).IsPolicyAtDraws G)
    (hG' : G'.WF) (hτ' : ∀ g, (τ' g).IsPolicyAtDraws G')
    {w : Move S X → ℝ} {w' : Move S' X' → ℝ}
    (hw : G.UnitWeight w) (hw' : G'.UnitWeight w')
    {ε : X → ℝ} (hε : ∀ x, 0 ≤ ε x) (hgap : WeightGapAt φ G w w' ε)
    (tgt : Γ → X' → Bool) {cont : X' → ℝ} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1)
    {ε₀ : ℝ} (h0 : 0 ≤ ε₀) (hle : ∀ x, ε x ≤ ε₀) (ζ : ℝ) (hζ : 1 ≤ ζ)
    (gs : List Γ) (x : X) (hB : (G.rank x : ℝ) * ε₀ ≤ 1) :
    |G'.capCountR w' τ' tgt cont ζ gs (φ.st x)
        - G.capCountR w τ (fun g => tgt g ∘ φ.st) (cont ∘ φ.st) ζ gs x|
      ≤ (gs.length : ℝ) * (1 - (1 - ((G.rank x : ℝ) * ε₀)) ^ ζ) := by
  have hu : ∀ g, 0 ≤ G'.gac w' (τ' g) (tgt g) cont (φ.st x)
      ∧ G'.gac w' (τ' g) (tgt g) cont (φ.st x) ≤ 1 := by
    intro g
    unfold EventGameForm.gac
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact G'.gacBelow_mem_unit hG' (hτ' g) hw' (tgt g) hcont _ _
        (Nat.lt_succ_self _)
  have hv : ∀ g, 0 ≤ G.gac w (τ g) (tgt g ∘ φ.st) (cont ∘ φ.st) x
      ∧ G.gac w (τ g) (tgt g ∘ φ.st) (cont ∘ φ.st) x ≤ 1 := by
    intro g
    unfold EventGameForm.gac
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact G.gacBelow_mem_unit hG (hτ g) hw _ (fun _ => hcont _) _ _
        (Nat.lt_succ_self _)
  have hb : ∀ g, |G'.gac w' (τ' g) (tgt g) cont (φ.st x)
      - G.gac w (τ g) (tgt g ∘ φ.st) (cont ∘ φ.st) x|
      ≤ (G.rank x : ℝ) * ε₀ := fun g =>
    (h g).gac_weight_error_le_rank hG (hτ g) hG' (hτ' g) hw hw' hε hgap
      (tgt g) hcont h0 hle x
  have key := capCountR_sub_le hu hv hb hB hζ gs
  simpa only [EventGameForm.capCountR, List.map_map, Function.comp_def] using key

end InterpMap

end SafeAgents
