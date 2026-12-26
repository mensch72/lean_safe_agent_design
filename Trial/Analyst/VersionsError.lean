import SafeAgents.Analyst.Misspec

/-!
# How far off a model is, with a number for each state

`InterpMap.Comparable.gac_error_le` bounds the error of a capability by one number `ε` for all
states.  In another version each real state `x` has a number `ε x` of its own: the law of the next
move in reality, read in the model, and the law in the model differ by at most `ε x` in total
variation.

* `linSolve_abs_error_le`: **the error of a linear value is at most a range `R` times the mean sum
  of the numbers `ε x` met on the real play**, if at each state one step of the model is off by at
  most `R * ε x` for the model's own values.
* `InterpMap.linValue_error_le_met`: the same for the values of event game forms, with the sum of a
  play written out (`metSum`, `metSum_le_sum`).  The range `R` says how far apart the numbers lie
  that one move can bring in the model, the values after it included.

The sum is that of the real play: numbers at states that the real play hardly ever meets hardly
count.  `VersionsErrorGac.lean` has the case of a capability, `VersionsErrorModel.lean` the same
with the plays of the model, and `VersionsErrorEx.lean` a family of examples in which the bound is
reached.
-/

namespace SafeAgents

/-! ### Linear systems -/

/-- **The error of a linear value, with a number for each state**: if one step of the model, taken
with the model's own values, is off by at most `R * ε x` at each real state `x`, the model's value
is off by at most `R` times the solution of reality's own system with the constant `ε`, that is,
the mean sum of the numbers `ε` met on the real play.

* `K`: the scalars
* `X`, `Y`: the states of reality and of the model
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `p`: the map from the states of reality to those of the model
* `rank`, `rank'`: the ranks of the two systems
* `k`, `k'`: the kernels of reality and of the model
* `hk`, `hk'`: the hypotheses that each kernel lowers its rank
* `hn`: the hypothesis that the kernel of reality has no negative weight
* `c`, `c'`: the constants of reality and of the model
* `ε`: the number of each real state
* `R`: the range
* `hε`: the hypothesis on one step: what it gives in the model and in reality, both for the model's
  own values, differs by at most `R * ε x`
* `x`: the state of reality

The result is a bound for the absolute value of the difference. -/
theorem linSolve_abs_error_le {K X Y : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : X → Y) {rank : X → ℕ} {rank' : Y → ℕ} {k : Kern K X X} {k' : Kern K Y Y}
    (hk : RankDecreasing rank k) (hk' : RankDecreasing rank' k') (hn : ∀ x, Meas.NonNeg (k x))
    (c : X → K) (c' : Y → K) {ε : X → K} {R : K}
    (hε : ∀ x, |(c' (p x) + Meas.expect (k' (p x)) (linSolve rank' c' k'))
      - (c x + Meas.expect (k x) fun y => linSolve rank' c' k' (p y))| ≤ R * ε x) (x : X) :
    |linSolve rank' c' k' (p x) - linSolve rank c k x| ≤ R * linSolve rank ε k x := by
  rw [linSolve_error p hk hk' c c' x]
  have h1 := linSolve_smul (S := K) R rank ε k x
  have h2 := linSolve_smul (S := K) (-R) rank ε k x
  simp only [smul_eq_mul] at h1 h2
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← neg_mul, ← h2]
    exact linSolve_mono rank k hn _ _ (fun x => by
      rw [neg_mul]
      exact (abs_le.1 (hε x)).1) x
  · rw [← h1]
    exact linSolve_mono rank k hn _ _ (fun x => (abs_le.1 (hε x)).2) x

/-! ### The sum along a play -/

section Forms

variable {S S' : GameSig} {X X' K D : Type}

/-- **The numbers met on a play, added up**: for a play with the moves `m₁, m₂, …` from the states
`x₀, x₁, …` it is `ε x₀ + κ m₁ * (ε x₁ + κ m₂ * (ε x₂ + …))`.  A number counts at each state from
which a move is made.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the arithmetic of the scalars
* `κ`: the factor of each move, with which what comes after it counts
* `ε`: the number of each state

Applied to the list of the moves (the unnamed argument) the result is a scalar. -/
def metSum [Semiring K] (κ : Move S X → K) (ε : X → K) : List (Move S X) → K
  | [] => 0
  | m :: h => ε m.src + κ m * metSum κ ε h

/-- If factors lie between 0 and 1 and no number is negative, the sum with factors is at least 0 and
at most the plain sum.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `κ`: the factor of each move
* `ε`: the number of each state
* `hε`: the hypothesis that no number is negative
* `h`: the play
* `hκ`: the hypothesis that the factors of its moves lie between 0 and 1

The result is `0 ≤ metSum κ ε h ≤ ∑ ε (m.src)`, over the moves `m` of the play. -/
theorem metSum_le_sum [Field K] [LinearOrder K] [IsStrictOrderedRing K] {κ : Move S X → K}
    {ε : X → K} (hε : ∀ x, 0 ≤ ε x) : ∀ h : List (Move S X),
      (hκ : ∀ m ∈ h, 0 ≤ κ m ∧ κ m ≤ 1) →
      0 ≤ metSum κ ε h ∧ metSum κ ε h ≤ (h.map fun m => ε m.src).sum
  | [], _ => by simp [metSum]
  | m :: h, hκ => by
    have ih := metSum_le_sum hε h fun m' hm' => hκ m' (List.mem_cons_of_mem _ hm')
    have h1 := hκ m List.mem_cons_self
    rw [List.map_cons, List.sum_cons, metSum]
    exact ⟨add_nonneg (hε _) (mul_nonneg h1.1 ih.1),
      by linarith [mul_le_of_le_one_left ih.1 h1.2, ih.2]⟩

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Two integrands whose difference is bounded by a third one at each charged point: so are their
means.

* `K`, `α`: the scalars and the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `d`: the law
* `hd`: the hypothesis that it has no negative weight
* `f`, `g`: the two integrands
* `b`: the bound of each point
* `h`: the hypothesis that `|f a - g a| ≤ b a` at each charged point

The result is `|d.expect f - d.expect g| ≤ d.expect b`. -/
theorem FinDist.abs_expect_sub_le_expect {α : Type} {d : FinDist K α} (hd : d.NonNeg)
    {f g b : α → K} (h : ∀ a, d.Charges a → |f a - g a| ≤ b a) :
    |d.expect f - d.expect g| ≤ d.expect b := by
  have h1 : d.expect f ≤ d.expect g + d.expect b := by
    rw [← FinDist.expect_add_fun]
    exact FinDist.expect_mono_charges hd fun a ha => by linarith [(abs_le.1 (h a ha)).2]
  have h2 : d.expect g ≤ d.expect f + d.expect b := by
    rw [← FinDist.expect_add_fun]
    exact FinDist.expect_mono_charges hd fun a ha => by linarith [(abs_le.1 (h a ha)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Near laws and an integrand with a given range**: only the values at the charged points matter,
and only how far apart they lie.

* `K`, `α`: the scalars and the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `ε`: the tolerance
* `d`, `d'`: the two laws
* `h`: the hypothesis that they are `ε`-near
* `hd`, `hd'`: the hypotheses that both are probability laws
* `f`: the integrand
* `lo`, `R`: its lowest value and its range
* `hR`: the hypothesis `0 ≤ R`
* `hf`: the hypothesis `lo ≤ f a ≤ lo + R` at each point that one of the laws charges

The result is that the two means of `f` differ by at most `ε * R`. -/
theorem FinDist.Near.abs_sub_le_range {α : Type} {ε : K} {d d' : FinDist K α}
    (h : FinDist.Near ε d d') (hd : d.IsProb) (hd' : d'.IsProb) {f : α → K} {lo R : K} (hR : 0 ≤ R)
    (hf : ∀ a, d.Charges a ∨ d'.Charges a → lo ≤ f a ∧ f a ≤ lo + R) :
    |d.expect f - d'.expect f| ≤ ε * R := by
  have h1 := h R (fun a => max 0 (min (f a - lo) R)) hR fun a =>
    ⟨le_max_left _ _, max_le hR (min_le_right _ _)⟩
  have key : ∀ {e : FinDist K α}, e.IsProb → (∀ a, e.Charges a → lo ≤ f a ∧ f a ≤ lo + R) →
      e.expect (fun a => max 0 (min (f a - lo) R)) = e.expect f - lo := by
    intro e he hfe
    have h2 : e.expect f = e.expect (fun a => max 0 (min (f a - lo) R) + lo) := by
      refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
      have h3 := hfe p.1 ⟨p.2, hp, hp0⟩
      rw [min_eq_left (by linarith [h3.2]), max_eq_right (by linarith [h3.1])]
      ring
    rw [h2, FinDist.expect_add_const he.2]
    ring
  rw [key hd fun a ha => hf a (Or.inl ha), key hd' fun a ha => hf a (Or.inr ha)] at h1
  rwa [sub_sub_sub_cancel_right] at h1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- What a linear value is worth at an end: what the end is worth.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `hG`: the hypothesis that every move lowers the rank
* `w`, `cm`, `κ`, `cont`: the weight, the contribution and the factor of each move, and what the
  ends are worth
* `σ`: what everybody does
* `hσ`: the hypothesis that everybody chooses from the menus
* `x`: the state
* `ht`: the hypothesis that it is an end

The result is `G.linValue w σ cm κ cont x = cont x`. -/
theorem EventGameForm.linValue_of_terminal (G : EventGameForm S X K D) (hG : G.RankLaw)
    (w : Move S X → K) {σ : StatePolicy S X K} (hσ : σ.OnMenu G) (cm κ : Move S X → K)
    (cont : X → K) {x : X} (ht : G.isTerminal x = true) : G.linValue w σ cm κ cont x = cont x := by
  have h0 : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
  rw [G.linValue_eq hG w σ hσ]
  simp [ht, EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.reweight, FinDist.bind,
    FinDist.expect, h0]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A linear value at a state that is no end, as one mean over the next move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `hG`: the hypothesis that every move lowers the rank
* `w`, `cm`, `κ`, `cont`: the weight, the contribution and the factor of each move, and what the
  ends are worth
* `σ`: what everybody does
* `hσ`: the hypothesis that everybody chooses from the menus
* `x`: the state
* `ht`: the hypothesis that it is no end

The result is the equation of the value at `x` with the mean of what a move brings, the value after
it included. -/
theorem EventGameForm.linValue_of_not_terminal (G : EventGameForm S X K D) (hG : G.RankLaw)
    (w : Move S X → K) {σ : StatePolicy S X K} (hσ : σ.OnMenu G) (cm κ : Move S X → K)
    (cont : X → K) {x : X} (ht : G.isTerminal x = false) :
    G.linValue w σ cm κ cont x = (G.moveLaw σ x).expect fun m =>
      w m * (cm m + κ m * G.linValue w σ cm κ cont m.dst) := by
  rw [G.linValue_eq hG w σ hσ, ht, EventGameForm.moveLawAt, FinDist.expect_reweight]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, smul_eq_mul]

variable [WaitWF D]

/-- **The mean sum of the numbers met on a play is a linear value of its own**: each move brings the
number of the state from which it is made.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that it is well formed
* `σ`: what everybody does
* `hσ`: the hypothesis that `σ` is a policy at the draws
* `κ`: the factor of each move
* `ε`: the number of each state
* `x`: the start state

The result is the equation of the mean of `metSum κ ε` over the plays from `x` with this value. -/
theorem expect_metSum_eq_linValue {G : EventGameForm S X K D} (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) (κ : Move S X → K) (ε : X → K) (x : X) :
    (G.pathLawFrom σ x).expect (metSum κ ε)
      = G.linValue (fun _ => 1) σ (fun m => ε m.src) κ (fun _ => 0) x := by
  have key : ∀ (n : ℕ) (x : X), G.rank x ≤ n → (G.pathLaw σ n x).expect (metSum κ ε)
      = G.linValue (fun _ => 1) σ (fun m => ε m.src) κ (fun _ => 0) x := by
    have hend : ∀ (n : ℕ) (x : X), G.isTerminal x = true → (G.pathLaw σ n x).expect (metSum κ ε)
        = G.linValue (fun _ => 1) σ (fun m => ε m.src) κ (fun _ => 0) x := by
      intro n x ht
      rw [G.linValue_of_terminal hG.rank_lt _ hσ.onMenu _ κ _ ht]
      cases n <;> simp [EventGameForm.pathLaw, ht, FinDist.pure, FinDist.expect, metSum]
    intro n
    induction n with
    | zero =>
      intro x hx
      refine hend 0 x ?_
      by_contra hnt
      obtain ⟨m, hm, rfl⟩ := G.exists_move hG hσ (by simpa using hnt)
      have := hG.rank_lt m hm
      omega
    | succ n ih =>
      intro x hx
      by_cases ht : G.isTerminal x = true
      · exact hend _ x ht
      have ht0 : G.isTerminal x = false := by simpa using ht
      rw [G.linValue_of_not_terminal hG.rank_lt _ hσ.onMenu _ κ _ ht0, EventGameForm.pathLaw, ht0]
      simp only [Bool.false_eq_true, ↓reduceIte, FinDist.expect_bind, FinDist.expect_map, metSum,
        one_mul]
      refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
      obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ.onMenu ⟨p.2, hp, hp0⟩
      have hlt := hG.rank_lt p.1 hmv
      rw [hsrc] at hlt
      rw [← ih p.1.dst (by omega), ← FinDist.expect_const_mul, add_comm]
      simp only [add_comm (ε _)]
      exact FinDist.expect_add_const (G.pathLaw_isProb hG σ hσ n p.1.dst).2 _ _
  exact key _ x le_rfl

/-! ### The value of a wrong model -/

/-- **The error of a value is at most the range times the mean sum of the numbers met on the real
play.**  The real game form and the model agree in what the ends are worth and in what a move
brings; the laws of the next move differ by at most `ε x` at the real state `x`.

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures and the states of reality and of the model, the
  scalars and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `φ`: the interpretation map
* `G`, `G'`: reality and the model
* `hG`, `hG'`: the hypotheses that both are well formed
* `σ`, `σ'`: what everybody does in reality, and what the model expects
* `hσ`, `hσ'`: the hypotheses that both are policies at the draws
* `w`, `cm`, `κ`, `cont`: the weight, the contribution and the factor of each real move, and what
  the real ends are worth
* `w'`, `cm'`, `κ'`, `cont'`: the same data for the model
* `hterm`: the hypothesis that a real state is an end exactly if its image is one
* `hends`: the hypothesis that the ends are worth the same
* `hmove`: the hypothesis that each real move has the weight, contribution and factor of its image
* `hfac`: the hypothesis that the weight times the factor of a real move is not negative
* `ε`: the number of each real state
* `hnear`: the hypothesis that at each real state that is no end the law of the next move, read in
  the model, is `ε x`-near the law in the model
* `lo`, `R`: the lowest value of a move at each real state, and the range
* `hR`: the hypothesis `0 ≤ R`
* `hrange`: the hypothesis that what a move brings in the model, the model's value after it
  included, lies between `lo x` and `lo x + R`, for each move that the model or the image of reality
  makes at `x`
* `x`: the state of reality

The result is a bound for the absolute value of the difference; the sum counts what comes after a
move with its weight times its factor. -/
theorem InterpMap.linValue_error_le_met (φ : InterpMap S S' X X') {G : EventGameForm S X K D}
    (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) {G' : EventGameForm S' X' K D}
    (hG' : G'.WF) {σ' : StatePolicy S' X' K} (hσ' : σ'.IsPolicyAtDraws G') {w cm κ : Move S X → K}
    {cont : X → K} {w' cm' κ' : Move S' X' → K} {cont' : X' → K}
    (hterm : ∀ x, G'.isTerminal (φ.st x) = G.isTerminal x)
    (hends : ∀ x, G.isTerminal x = true → cont' (φ.st x) = cont x)
    (hmove : ∀ m, G.IsMove m → w' (φ.move m) = w m ∧ cm' (φ.move m) = cm m ∧ κ' (φ.move m) = κ m)
    (hfac : ∀ m, G.IsMove m → 0 ≤ w m * κ m) {ε : X → K}
    (hnear : ∀ x, G.isTerminal x = false →
      FinDist.Near (ε x) ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x)))
    {lo : X → K} {R : K} (hR : 0 ≤ R)
    (hrange : ∀ x, G.isTerminal x = false → ∀ m, ((G.moveLaw σ x).map φ.move).Charges m ∨
        (G'.moveLaw σ' (φ.st x)).Charges m →
      lo x ≤ w' m * (cm' m + κ' m * G'.linValue w' σ' cm' κ' cont' m.dst) ∧
        w' m * (cm' m + κ' m * G'.linValue w' σ' cm' κ' cont' m.dst) ≤ lo x + R) (x : X) :
    |G'.linValue w' σ' cm' κ' cont' (φ.st x) - G.linValue w σ cm κ cont x|
      ≤ R * (G.pathLawFrom σ x).expect (metSum (fun m => w m * κ m) ε) := by
  rw [expect_metSum_eq_linValue hG hσ]
  set V' := G'.linValue w' σ' cm' κ' cont' with hV'
  set V := G.linValue w σ cm κ cont with hV
  set U := G.linValue (fun _ => 1) σ (fun m => ε m.src) (fun m => w m * κ m) (fun _ => 0) with hU
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases ht : G.isTerminal x = true
    · rw [hU, hV, hV', G.linValue_of_terminal hG.rank_lt _ hσ.onMenu _ _ _ ht,
        G.linValue_of_terminal hG.rank_lt _ hσ.onMenu _ _ _ ht,
        G'.linValue_of_terminal hG'.rank_lt _ hσ'.onMenu _ _ _ ((hterm x).trans ht), hends x ht,
        sub_self, abs_zero, mul_zero]
    have ht0 : G.isTerminal x = false := by simpa using ht
    have hμ := G.moveLaw_isProb hG hσ ht0
    have e1 : V' (φ.st x) = (G'.moveLaw σ' (φ.st x)).expect fun m =>
        w' m * (cm' m + κ' m * V' m.dst) :=
      G'.linValue_of_not_terminal hG'.rank_lt w' hσ'.onMenu cm' κ' cont' ((hterm x).trans ht0)
    have e2 : V x = (G.moveLaw σ x).expect fun m => w m * (cm m + κ m * V m.dst) :=
      G.linValue_of_not_terminal hG.rank_lt w hσ.onMenu cm κ cont ht0
    have e3 : U x = ε x + (G.moveLaw σ x).expect fun m => w m * κ m * U m.dst := by
      rw [hU, G.linValue_of_not_terminal hG.rank_lt _ hσ.onMenu _ _ _ ht0, ← hU, add_comm,
        ← FinDist.expect_add_const hμ.2]
      refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
      obtain ⟨hsrc, -, -⟩ := G.moveLaw_charges hσ.onMenu ⟨p.2, hp, hp0⟩
      rw [hsrc, one_mul, add_comm]
    have h1 := FinDist.Near.abs_sub_le_range (hnear x ht0) (hμ.map _)
      (G'.moveLaw_isProb hG' hσ' ((hterm x).trans ht0)) hR (hrange x ht0)
    rw [FinDist.expect_map] at h1
    have h2 : |((G.moveLaw σ x).expect fun m =>
          w' (φ.move m) * (cm' (φ.move m) + κ' (φ.move m) * V' (φ.move m).dst))
        - (G.moveLaw σ x).expect fun m => w m * (cm m + κ m * V m.dst)|
        ≤ (G.moveLaw σ x).expect fun m => R * (w m * κ m * U m.dst) := by
      refine FinDist.abs_expect_sub_le_expect hμ.1 fun m hm => ?_
      obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
      obtain ⟨a1, a2, a3⟩ := hmove m hmv
      have hlt := hG.rank_lt m hmv
      rw [hsrc, hn] at hlt
      have h3 := mul_le_mul_of_nonneg_left (ih _ hlt m.dst rfl) (hfac m hmv)
      have h4 : w m * (cm m + κ m * V' (φ.st m.dst)) - w m * (cm m + κ m * V m.dst)
          = (w m * κ m) * (V' (φ.st m.dst) - V m.dst) := by ring
      rw [a1, a2, a3]
      change |w m * (cm m + κ m * V' (φ.st m.dst)) - w m * (cm m + κ m * V m.dst)| ≤ _
      rw [h4, abs_mul, abs_of_nonneg (hfac m hmv)]
      linarith
    rw [FinDist.expect_const_mul] at h2
    rw [e1, e2, e3, mul_add]
    have h5 := abs_le.1 h1
    have h6 := abs_le.1 h2
    exact abs_le.2 ⟨by linarith [h5.2, h6.1], by linarith [h5.1, h6.2]⟩

end Forms

end SafeAgents
