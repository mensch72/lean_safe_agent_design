import Trial.Analyst.RealExp
import Trial.Analyst.VersionsErrorWay

/-!
# Waiting weights that differ along an interpretation map (P13, first half)

An interpretation map gives each state, event type and action of an AI player's model a meaning
in reality.  `InterpMap.Commutes` says that it carries the closed laws of the moves; two results
(`InterpMap.Commutes.linValue_eq`, `InterpMap.Commutes.gac_eq`) then say that the values of
linear metrics and the capabilities agree when the weights of a real move and its image are
equal.  A model with other waiting times has, through its weight function `EventGameForm.weight`,
other weights `w'` along the map.  This file replaces the equality of the weights by a bound on
their difference.

**The error bound.**  Let `φ` commute with the closed dynamics of `G` and `G'`; both forms are well
formed and both policies are policies at the draws.  Let the contributions `cm`, `cm'` and the
continuation factors `κ`, `κ'` agree along the map, and let `R` be a bound on one move's worth
`cm' + κ' V'` in the model.  If the weight of the image of a real move from `x` differs from the
weight of the real move by at most `ε x` (`WeightGapAt`), then

`|V'(φ(x)) - V(x)| ≤ R * E_{plays of reality from x}[∑_m ε(m.src) ∏_{earlier n} w(n) κ(n)]`.

This is `linValue_weight_error_le_met`.  The sum is the `metSum` of the earlier file
`VersionsError.lean`: each state counts at most once for a move that leaves it, and what comes
after a move counts with the factor `w * κ` of that move.

**Scope.**  The error bound above is for a linear metric.  Capability and power-count
corollaries, and a sharp one-move example, are not proved in this file.  The
measurable-reality half of P13 is not treated here either; `K` always names the scalars.
-/

namespace SafeAgents

namespace InterpMap

variable {S S' : GameSig} {X X' K D : Type}

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the gap of the weights at a real state**: the weight of the image of a real move differs
from the weight of the real move by at most the number `ε` at the move's source state.

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures and the states of reality and of the model, the
  scalars and the laws of waiting times
* `φ`: the interpretation map
* `G`, `G'`: reality and the model
* `w`, `w'`: the weights of the moves of reality and of the model
* `ε`: the tolerance at each real state

The result is the proposition `|w' (φ.move m) - w m| ≤ ε m.src` for every move `m` of `G`. -/
def WeightGapAt (φ : InterpMap S S' X X') (G : EventGameForm S X K D)
    (w : Move S X → K) (w' : Move S' X' → K) (ε : X → K) : Prop :=
  ∀ m, G.IsMove m → |w' (φ.move m) - w m| ≤ ε m.src

/-- **the gap of the weights, one number for all states**: the weight of the image of every real
move differs from the weight of the real move by at most `ε`.

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures and the states of reality and of the model, the
  scalars and the laws of waiting times
* `φ`: the interpretation map
* `G`, `G'`: reality and the model
* `w`, `w'`: the weights of the moves of reality and of the model
* `ε`: the tolerance

The result is the proposition `|w' (φ.move m) - w m| ≤ ε` for every move `m` of `G`. -/
def WeightGap (φ : InterpMap S S' X X') (G : EventGameForm S X K D)
    (w : Move S X → K) (w' : Move S' X' → K) (ε : K) : Prop :=
  ∀ m, G.IsMove m → |w' (φ.move m) - w m| ≤ ε

omit [IsStrictOrderedRing K] in
/-- **a uniform gap is a gap at every state**: `WeightGap … ε` is `WeightGapAt … (fun _ => ε)`. -/
theorem weightGap_iff_weightGapAt_const (φ : InterpMap S S' X X') (G : EventGameForm S X K D)
    (w : Move S X → K) (w' : Move S' X' → K) (ε : K) :
    WeightGap φ G w w' ε ↔ WeightGapAt φ G w w' (fun _ => ε) :=
  Iff.rfl

omit [IsStrictOrderedRing K] in
/-- **a smaller gap is a gap**: monotonicity in the tolerance at every state. -/
theorem WeightGapAt.mono {φ : InterpMap S S' X X'} {G : EventGameForm S X K D}
    {w : Move S X → K} {w' : Move S' X' → K}
    {ε ε' : X → K} (h : WeightGapAt φ G w w' ε) (hle : ∀ x, ε x ≤ ε' x) :
    WeightGapAt φ G w w' ε' :=
  fun m hm => (h m hm).trans (hle m.src)

omit [IsStrictOrderedRing K] in
/-- **a smaller uniform gap is a gap**: monotonicity in one tolerance for all states. -/
theorem WeightGap.mono {φ : InterpMap S S' X X'} {G : EventGameForm S X K D}
    {w : Move S X → K} {w' : Move S' X' → K}
    {ε ε' : K} (h : WeightGap φ G w w' ε) (hle : ε ≤ ε') :
    WeightGap φ G w w' ε' :=
  fun m hm => (h m hm).trans hle

variable [WaitWF D]

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **the mean of a move-law in the model is the mean of the pulled-back integrand in reality**:
along an interpretation map that commutes with the closed dynamics, the law of the model's next
move is the image of the law of reality's next move.

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures and the states of reality and of the model, the
  scalars and the laws of waiting times
* `φ`: the interpretation map
* `G`, `σ`, `G'`, `σ'`: reality, its policy, the model and its policy
* `h`: the map commutes with the closed dynamics
* `x`: the state of reality
* `F`: the function of a move of the model

The result is the equation between the two means. -/
theorem expect_moveLaw_map {φ : InterpMap S S' X X'} {G : EventGameForm S X K D}
    {σ : StatePolicy S X K} {G' : EventGameForm S' X' K D} {σ' : StatePolicy S' X' K}
    (h : φ.Commutes G σ G' σ') (x : X) (F : Move S' X' → K) :
    (G'.moveLaw σ' (φ.st x)).expect F
      = (G.moveLaw σ x).expect (fun m => F (φ.move m)) := by
  rw [← FinDist.expect_toFinsupp, h.law x, Meas.expect_map, FinDist.expect_toFinsupp]

omit [WaitWF D] in
/-- **the met sum is not negative**: if the numbers and the factors of a play are not negative, so
is the weighted sum `metSum`.

* `S`, `X`, `K`: the signature, the states and the scalars
* `κ`: the factor of each move
* `ε`: the number at each state
* `hε`: the numbers are not negative
* `h`: the play
* `hκ`: the factors of its moves are not negative

The result is `0 ≤ metSum κ ε h`. -/
theorem metSum_nonneg {κ : Move S X → K} {ε : X → K} (hε : ∀ x, 0 ≤ ε x) :
    ∀ (h : List (Move S X)), (∀ m ∈ h, 0 ≤ κ m) → 0 ≤ metSum κ ε h
  | [], _ => by simp [metSum]
  | m :: h, hκ => by
    have h1 := hκ m List.mem_cons_self
    have h2 := metSum_nonneg hε h fun m' hm' => hκ m' (List.mem_cons_of_mem _ hm')
    rw [metSum]
    exact add_nonneg (hε m.src) (mul_nonneg h1 h2)

/-- **an error bound for a linear metric when only the waiting weights differ along the map**:
if the map commutes with the closed dynamics, the terminal values agree, the contributions and
continuation factors agree along the map, and the weights differ at each real move by at most
`ε` at its source state, then the difference of the two linear values is bounded by `R` times the
mean met sum of the `ε`s on the real play, where `R` bounds the worth of one model move
`cm' + κ' V'`.

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures and the states of reality and of the model, the
  scalars and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the arithmetic, the
  order and the laws of waiting times
* `φ`: the interpretation map
* `G`, `σ`, `G'`, `σ'`: reality, its policy, the model and its policy
* `h`: the map commutes with the closed dynamics
* `hG`, `hG'`: both forms are well formed
* `hσ`, `hσ'`: both policies are policies at the draws
* `w`, `cm`, `κ`, `cont`: the weight, contribution, continuation factor and end value of reality
* `w'`, `cm'`, `κ'`, `cont'`: the same data for the model
* `hends`: the ends that are terminal have the same value
* `hmove`: contributions and continuation factors agree along the map
* `hfac`: the weighted continuation factor `w * κ` of a real move is not negative
* `ε`, `hε`: the tolerance at each real state, and its nonnegativity
* `hgap`: the weights differ by at most `ε` at each real move (`WeightGapAt`)
* `R`, `hR`: the bound of one model move's worth, and its nonnegativity
* `hrange`: the worth `cm' + κ' V'` of every real move's image lies in `[-R, R]`
* `x`: the state of reality

The result is `|V'(φ(x)) - V(x)| ≤ R * E[metSum (w * κ) ε]` over the plays of reality from `x`. -/
theorem linValue_weight_error_le_met {φ : InterpMap S S' X X'} {G : EventGameForm S X K D}
    {σ : StatePolicy S X K} {G' : EventGameForm S' X' K D} {σ' : StatePolicy S' X' K}
    (h : φ.Commutes G σ G' σ') (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hG' : G'.WF)
    (hσ' : σ'.IsPolicyAtDraws G') {w cm κ : Move S X → K} {cont : X → K}
    {w' cm' κ' : Move S' X' → K} {cont' : X' → K}
    (hends : ∀ x, G.isTerminal x = true → cont' (φ.st x) = cont x)
    (hmove : ∀ m, G.IsMove m → cm' (φ.move m) = cm m ∧ κ' (φ.move m) = κ m)
    (hfac : ∀ m, G.IsMove m → 0 ≤ w m * κ m) {ε : X → K} (hε : ∀ x, 0 ≤ ε x)
    (hgap : WeightGapAt φ G w w' ε) {R : K} (hR : 0 ≤ R)
    (hrange : ∀ m, G.IsMove m → |cm' (φ.move m) + κ' (φ.move m) *
      G'.linValue w' σ' cm' κ' cont' (φ.move m).dst| ≤ R) (x : X) :
    |G'.linValue w' σ' cm' κ' cont' (φ.st x) - G.linValue w σ cm κ cont x|
      ≤ R * (G.pathLawFrom σ x).expect (metSum (fun m => w m * κ m) ε) := by
  rw [expect_metSum_eq_linValue hG hσ]
  set V' := G'.linValue w' σ' cm' κ' cont' with hV'
  set V := G.linValue w σ cm κ cont with hV
  set U := G.linValue (fun _ => 1) σ (fun m => ε m.src) (fun m => w m * κ m) (fun _ => 0) with hU
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases Bool.eq_false_or_eq_true (G.isTerminal x) with ht | ht
    · have ht' : G'.isTerminal (φ.st x) = true := (h.term x).trans ht
      have hU0 : U x = 0 := by
        rw [hU, G.linValue_of_terminal hG.rank_lt _ hσ.onMenu _ _ _ ht]
      rw [hV', hV, G'.linValue_of_terminal hG'.rank_lt _ hσ'.onMenu _ _ _ ht',
        G.linValue_of_terminal hG.rank_lt _ hσ.onMenu _ _ _ ht, hends x ht, sub_self, abs_zero,
        hU0, mul_zero]
    have ht' : G'.isTerminal (φ.st x) = false := (h.term x).trans ht
    have hμ := G.moveLaw_isProb hG hσ ht
    have hμ' := G'.moveLaw_isProb hG' hσ' ht'
    have e1 : V' (φ.st x) = (G'.moveLaw σ' (φ.st x)).expect fun m' =>
        w' m' * (cm' m' + κ' m' * V' m'.dst) :=
      G'.linValue_of_not_terminal hG'.rank_lt w' hσ'.onMenu cm' κ' cont' ht'
    have e2 : V x = (G.moveLaw σ x).expect fun m => w m * (cm m + κ m * V m.dst) :=
      G.linValue_of_not_terminal hG.rank_lt w hσ.onMenu cm κ cont ht
    have eU : U x = ε x + (G.moveLaw σ x).expect fun m => (w m * κ m) * U m.dst := by
      rw [hU, G.linValue_of_not_terminal hG.rank_lt _ hσ.onMenu _ _ _ ht, ← hU, add_comm,
        ← FinDist.expect_add_const hμ.2]
      refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
      obtain ⟨hsrc, -, -⟩ := G.moveLaw_charges hσ.onMenu ⟨p.2, hp, hp0⟩
      rw [hsrc, one_mul, add_comm]
    have e1' : V' (φ.st x) = (G.moveLaw σ x).expect fun m =>
        w' (φ.move m) * (cm' (φ.move m) + κ' (φ.move m) * V' (φ.move m).dst) := by
      rw [e1, expect_moveLaw_map h x]
    have hpoint : ∀ m, (G.moveLaw σ x).Charges m →
        |w' (φ.move m) * (cm' (φ.move m) + κ' (φ.move m) * V' (φ.move m).dst)
          - w m * (cm m + κ m * V m.dst)|
          ≤ R * (ε x + (w m * κ m) * U m.dst) := by
      intro m hm
      obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
      obtain ⟨hcm, hκ⟩ := hmove m hmv
      have hlt := hG.rank_lt m hmv
      rw [hsrc, hn] at hlt
      have hgapm : |w' (φ.move m) - w m| ≤ ε x := by
        have := hgap m hmv
        rwa [hsrc] at this
      have hB : |cm' (φ.move m) + κ' (φ.move m) * V' (φ.move m).dst| ≤ R := hrange m hmv
      have hΔ : |V' (φ.st m.dst) - V m.dst| ≤ R * U m.dst := ih _ hlt m.dst rfl
      have hid : cm' (φ.move m) + κ' (φ.move m) * V' (φ.move m).dst
          - (cm m + κ m * V m.dst) = κ m * (V' (φ.st m.dst) - V m.dst) := by
        rw [hcm, hκ]
        dsimp only [InterpMap.move, Move.map]
        ring
      have hsplit : w' (φ.move m) * (cm' (φ.move m) + κ' (φ.move m) * V' (φ.move m).dst)
          - w m * (cm m + κ m * V m.dst)
          = (w' (φ.move m) - w m) * (cm' (φ.move m) + κ' (φ.move m) * V' (φ.move m).dst)
            + (w m * κ m) * (V' (φ.st m.dst) - V m.dst) := by
        linear_combination (w m : K) * hid
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have h1 : |(w' (φ.move m) - w m) * (cm' (φ.move m) + κ' (φ.move m) * V' (φ.move m).dst)|
          ≤ ε x * R := by
        rw [abs_mul]
        exact mul_le_mul hgapm hB (abs_nonneg _) (hε x)
      have h2 : |(w m * κ m) * (V' (φ.st m.dst) - V m.dst)|
          ≤ (w m * κ m) * (R * U m.dst) := by
        rw [abs_mul, abs_of_nonneg (hfac m hmv)]
        exact mul_le_mul_of_nonneg_left hΔ (hfac m hmv)
      refine (add_le_add h1 h2).trans ?_
      ring_nf
      exact le_rfl
    have hstep := FinDist.abs_expect_sub_le_expect hμ.1 hpoint
    rw [e1', e2]
    refine hstep.trans ?_
    rw [FinDist.expect_const_mul, FinDist.expect_add_fun]
    have hconst : (G.moveLaw σ x).expect (fun _ : Move S X => ε x) = ε x := by
      have h0 : (G.moveLaw σ x).expect (fun _ : Move S X => (0 : K)) = 0 := by
        simp [FinDist.expect]
      have := FinDist.expect_add_const hμ.2 (fun _ : Move S X => (0 : K)) (ε x)
      rw [h0, zero_add] at this
      simpa using this
    rw [hconst, eU]

end InterpMap

end SafeAgents
