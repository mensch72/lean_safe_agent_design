import Trial.Analyst.VersionsError

/-!
# How far off a capability is, with a number for each state

The bound of `VersionsError.lean` for goal-attainment capabilities.  Reality and the model agree in
ends, waypoints and the weights of the moves, which are at most `q ≤ 1`
(`InterpMap.Comparable`); at the real state `x` the laws of the next move differ by at most `ε x`.

* `InterpMap.Comparable.gac_error_le_met`: the error is at most `q` times the mean sum of the
  numbers `ε x` met on the real play until the goal is reached, each counted with the weights of the
  moves before it.
* `InterpMap.Comparable.gac_error_le_met_sum`: so it is at most the mean sum of all numbers met on
  the real play.
* `expect_sum_met_le_rank`: if all numbers are at most `ε₀` and at most `n` events are to come, this
  sum is at most `n ε₀`.  With one number for all states the bound `errBound` of
  `InterpMap.Comparable.gac_error_le` is the smaller one.

`VersionsErrorModel.lean` has the same bound with the mean over the plays of the model.
-/

namespace SafeAgents

variable {S S' : GameSig} {X X' K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D]

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- Every move of a history is a move of the game form.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `h`: the history
* `x`: its start state
* `hh`: the hypothesis that it is a history from `x`
* `m`: the move
* `hm`: the hypothesis that `m` is one of its moves

The result is `G.IsMove m`. -/
theorem isMove_of_mem_history {G : EventGameForm S X K D} : ∀ {h : List (Move S X)} {x : X},
    (hh : G.IsHistory x h) → ∀ {m : Move S X}, (hm : m ∈ h) → G.IsMove m
  | [], _, _, _, hm => absurd hm (List.not_mem_nil)
  | _ :: _, _, hh, _, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hh.2.1
    · exact isMove_of_mem_history hh.2.2 hm

namespace InterpMap.Comparable

variable {φ : InterpMap S S' X X'} {G : EventGameForm S X K D}
  {σ : StatePolicy S X K} {w : Move S X → K} {G' : EventGameForm S' X' K D}
  {σ' : StatePolicy S' X' K} {w' : Move S' X' → K} {q : K}

/-- **The error of a capability is at most `q` times the mean sum of the numbers met on the real
play until the goal is reached.**

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures and the states of reality and of the model, the
  scalars and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `φ`: the interpretation map
* `G`, `σ`, `w`: reality, what everybody does there, and the weights of its moves
* `G'`, `σ'`, `w'`: the model, what it expects everybody to do, and the weights of its moves
* `q`: the bound of the weights
* `h`: the hypothesis that reality and the model can be compared
* `ε`: the number of each real state
* `hε`: the hypothesis that no number is negative
* `hnear`: the hypothesis that at each real state that is no end the law of the next move, read in
  the model, is `ε x`-near the law in the model
* `g`: the goal, a set of states of the model
* `cont`: what the ends of the model are worth
* `hcont`: the hypothesis that this lies between 0 and 1
* `x`: the state of reality

The result is a bound for the absolute value of the difference; in the sum, what comes after a move
counts with the weight of the move, and nothing counts after the goal. -/
theorem gac_error_le_met (h : φ.Comparable G σ w G' σ' w' q) {ε : X → K} (hε : ∀ x, 0 ≤ ε x)
    (hnear : ∀ x, G.isTerminal x = false →
      FinDist.Near (ε x) ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x)))
    (g : X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (x : X) :
    |G'.gac w' σ' g cont (φ.st x) - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x|
      ≤ q * (G.pathLawFrom σ x).expect
        (metSum (fun m => w m * if G.hit (g ∘ φ.st) m then 0 else 1) ε) := by
  have hhit : ∀ m, G'.hit g (φ.move m) = G.hit (g ∘ φ.st) m :=
    G.hit_map G' φ.E φ.A φ.st h.wp fun _ => rfl
  have hu1' : G'.UnitWeight w' :=
    fun m hm => ⟨(h.range' m hm).1, (h.range' m hm).2.trans h.q_le_one⟩
  -- the numbers that one move brings in the model lie between 0 and `q`
  have hstep : ∀ m, 0 ≤ w' m ∧ w' m ≤ q →
      0 ≤ w' m * ((if G'.hit g m then 1 else 0) + (if G'.hit g m then 0 else 1)
        * G'.gacBelow w' σ' g cont m.dst) ∧
      w' m * ((if G'.hit g m then 1 else 0) + (if G'.hit g m then 0 else 1)
        * G'.gacBelow w' σ' g cont m.dst) ≤ 0 + q := by
    intro m hm
    have h1 : 0 ≤ (if G'.hit g m then (1 : K) else 0) + (if G'.hit g m then 0 else 1)
          * G'.gacBelow w' σ' g cont m.dst ∧
        (if G'.hit g m then (1 : K) else 0) + (if G'.hit g m then 0 else 1)
          * G'.gacBelow w' σ' g cont m.dst ≤ 1 := by
      split_ifs
      · simp
      · simpa using G'.gacBelow_mem_unit h.wf' h.pol' hu1' g hcont _ m.dst (Nat.lt_succ_self _)
    rw [zero_add]
    exact ⟨mul_nonneg hm.1 h1.1, (mul_le_of_le_one_right hm.1 h1.2).trans hm.2⟩
  have hfac : ∀ m, G.IsMove m → 0 ≤ (w m * if G.hit (g ∘ φ.st) m then 0 else 1) ∧
      (w m * if G.hit (g ∘ φ.st) m then 0 else 1) ≤ 1 := by
    intro m hm
    have h1 := h.range m hm
    split_ifs
    · simp
    · rw [mul_one]
      exact ⟨h1.1, h1.2.trans h.q_le_one⟩
  have main := InterpMap.linValue_error_le_met φ h.wf h.pol h.wf' h.pol' (w := w)
    (cm := fun m => if G.hit (g ∘ φ.st) m then 1 else 0)
    (κ := fun m => if G.hit (g ∘ φ.st) m then 0 else 1) (cont := cont ∘ φ.st) (w' := w')
    (cm' := fun m => if G'.hit g m then 1 else 0) (κ' := fun m => if G'.hit g m then 0 else 1)
    (cont' := cont) h.term (fun _ _ => rfl)
    (fun m _ => ⟨h.weight m, by rw [hhit], by rw [hhit]⟩) (fun m hm => (hfac m hm).1) hnear
    (lo := fun _ => 0) h.q_nonneg
    (fun y hy m hm => hstep m (by
      rcases hm with hm | hm
      · obtain ⟨m₀, hm₀, rfl⟩ := FinDist.charges_map_iff.1 hm
        rw [h.weight]
        exact h.range _ (G.moveLaw_charges h.pol.onMenu hm₀).2.1
      · exact h.range' _ (G'.moveLaw_charges h.pol'.onMenu hm).2.1)) x
  unfold EventGameForm.gac
  rw [Function.comp_apply]
  split_ifs with hx
  · rw [sub_self, abs_zero]
    refine mul_nonneg h.q_nonneg ?_
    have h0 : (G.pathLawFrom σ x).expect (fun _ => (0 : K)) = 0 := by simp [FinDist.expect]
    refine h0.symm.le.trans
      (FinDist.expect_mono_charges (G.pathLaw_isProb h.wf σ h.pol _ x).1 fun l hl => ?_)
    exact (metSum_le_sum hε l fun m hm => hfac m (isMove_of_mem_history
      (G.pathLaw_sound h.pol.onMenu _ x l hl).1 hm)).1
  · exact main

/-- **The error of a capability is at most the mean sum of the numbers met on the real play.**

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures and the states of reality and of the model, the
  scalars and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `φ`: the interpretation map
* `G`, `σ`, `w`: reality, what everybody does there, and the weights of its moves
* `G'`, `σ'`, `w'`: the model, what it expects everybody to do, and the weights of its moves
* `q`: the bound of the weights
* `h`: the hypothesis that reality and the model can be compared
* `ε`: the number of each real state
* `hε`: the hypothesis that no number is negative
* `hnear`: the hypothesis that at each real state that is no end the law of the next move, read in
  the model, is `ε x`-near the law in the model
* `g`: the goal, a set of states of the model
* `cont`: what the ends of the model are worth
* `hcont`: the hypothesis that this lies between 0 and 1
* `x`: the state of reality

The result is a bound for the absolute value of the difference: the mean, over the plays of reality
from `x`, of the sum of `ε` over the states from which a move is made. -/
theorem gac_error_le_met_sum (h : φ.Comparable G σ w G' σ' w' q) {ε : X → K} (hε : ∀ x, 0 ≤ ε x)
    (hnear : ∀ x, G.isTerminal x = false →
      FinDist.Near (ε x) ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x)))
    (g : X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (x : X) :
    |G'.gac w' σ' g cont (φ.st x) - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x|
      ≤ (G.pathLawFrom σ x).expect fun l => (l.map fun m => ε m.src).sum := by
  refine (h.gac_error_le_met hε hnear g hcont x).trans ?_
  have hκ : ∀ l, (G.pathLawFrom σ x).Charges l →
      ∀ m ∈ l, 0 ≤ (w m * if G.hit (g ∘ φ.st) m then 0 else 1) ∧
        (w m * if G.hit (g ∘ φ.st) m then 0 else 1) ≤ 1 := by
    intro l hl m hm
    have h1 := h.range m (isMove_of_mem_history (G.pathLaw_sound h.pol.onMenu _ x l hl).1 hm)
    split_ifs
    · simp
    · rw [mul_one]
      exact ⟨h1.1, h1.2.trans h.q_le_one⟩
  rw [← FinDist.expect_const_mul]
  refine FinDist.expect_mono_charges (G.pathLaw_isProb h.wf σ h.pol _ x).1 fun l hl => ?_
  have h1 := metSum_le_sum hε l (hκ l hl)
  exact (mul_le_of_le_one_left h1.1 h.q_le_one).trans h1.2

end InterpMap.Comparable

/-- **With one bound for all states and at most `n` events to come** the mean sum of the numbers met
is at most `n` times this bound.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that it is well formed
* `σ`: what everybody does
* `hσ`: the hypothesis that `σ` is a policy at the draws
* `ε`: the number of each state
* `ε₀`: the bound
* `h0`: the hypothesis that it is not negative
* `h`: the hypothesis that each number is at most `ε₀`
* `x`: the start state

The result is the inequality; the number of events to come is at most the rank of `x`. -/
theorem expect_sum_met_le_rank {G : EventGameForm S X K D} (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) {ε : X → K} {ε₀ : K} (h0 : 0 ≤ ε₀) (h : ∀ x, ε x ≤ ε₀) (x : X) :
    ((G.pathLawFrom σ x).expect fun l => (l.map fun m => ε m.src).sum) ≤ G.rank x * ε₀ := by
  have hp := G.pathLaw_isProb hG σ hσ (G.rank x) x
  have h1 : (G.pathLawFrom σ x).expect (fun _ => (0 : K) + G.rank x * ε₀) = G.rank x * ε₀ :=
    (FinDist.expect_add_const hp.2 (fun _ => 0) _).trans (by simp [FinDist.expect])
  refine le_trans (FinDist.expect_mono_charges hp.1 fun l hl => ?_) h1.le
  have h2 : (l.map fun m => ε m.src).sum ≤ l.length * ε₀ := by
    clear hl
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      linarith [h m.src]
  have h3 : (l.length : K) ≤ G.rank x := Nat.cast_le.2
    (G.isHistory_length_le hG.rank_lt l x (G.pathLaw_sound hσ.onMenu _ x l hl).1)
  rw [zero_add]
  exact h2.trans (mul_le_mul_of_nonneg_right h3 h0)

end SafeAgents
