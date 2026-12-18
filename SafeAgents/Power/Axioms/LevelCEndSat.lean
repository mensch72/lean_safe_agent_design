import SafeAgents.Power.Axioms.LevelCEnd

/-!
# Level C read at the end of the event: the repaired set is met

With the next start state read at the end of the event (`TickSit.nextLawEnd`,
`TimedSit.nextLawEnd`, `SafeAgents/Power/Axioms/LevelCEnd.lean`), the axioms (C1c), (C2a), (C3-t),
and (C4-t) and (C5a) read on the steps `TickGACStepEnd` and `SMGACStepEnd`, are met together on
the Tick domain (`exists_axiomsC1cC2aC3tC4tC5aEnd_Tick`) and on the SemiMarkov domain with its
timed part (`exists_axiomsC1cC2aC3tC4tC5aEnd_SM`); with the old reading no object meets (C1c),
(C2a) and (C5a) (`not_axiomsC1cC2aC5aTick`, `not_axiomsC1cC2aC5aSM`).

The witness is `levelCEndGAC ω` at `ω = 1`: the capability of the record with the discount
weight `E[e^{−ω T}]` of the wait `T` of every move (`levelCEndWeight`), which on the timed domains
is the mean of `e^{−ω τ}` for the hitting time `τ` (capability in time with `f = id`), and 0 at
the landing states of the moves inside an event.  The axioms read the object at start states
only, and the steps read at the end of the event read it also at the terminal states where an
event is cut, which a move inside an event reaches: there the object is 0, as the hitting time of
such a history is `none`.  The paper's capability reads the goal at such a state, so it is 1
there when that state is in the goal, and then the steps of two situations with the same law and
duration can have different capabilities; this object avoids that.  (C4a) read at the end of the
event is not met: the capability is `e^{−ω d}` times the mean of the law, which reads the
duration `d`.

* Expectations of finite laws over ℝ, and the discount weight of a wait.
* The first hit along a history (`EventGameForm.firstHitWeight`): the capability below a state is
  its mean (`EventGameForm.levelCEnd_gacBelow_eq_expect`), it is the discount of the hitting time
  (`EventGameForm.levelCEnd_firstHitWeight_eq`), and the step through one event read at its end
  (`EventGameForm.levelCEnd_gacBelow_step`).
* The mean of a law on `[0, 1]` against the Lévy distance (as for the paper's capability on the
  Round domain), and the strict and continuous parts of (C5a) for a positive multiple of the mean.
* The object and its facts on a timed form; the axioms on the Tick domain and on the SemiMarkov
  domain.
* The witness has the forms of (M4) and (S4), `f (C(x)) = E a^τ` with `f = id` and `a = e^{−1}`
  (`levelCEndGAC_tickGACForm`, `levelCEndGAC_smGACForm`): it does not refute the first theorems
  of the level C read at the end of the event.
-/

namespace SafeAgents

/-! ### Expectations of finite laws over the real numbers -/

section Expect

variable {α : Type}

/-- For non-negative weights, an integrand that is not negative at the charged points has a
mean that is not negative.

* `α`: the points (implicit)
* `d`: the finite law (implicit)
* `hd`: its weights are not negative
* `f`: the integrand (implicit)
* `hf`: `f` is not negative at the points that `d` charges

The result is `0 ≤ d.expect f`. -/
theorem levelCEnd_expect_nonneg {d : FinDist ℝ α} (hd : d.NonNeg) {f : α → ℝ}
    (hf : ∀ a, d.Charges a → 0 ≤ f a) : 0 ≤ d.expect f := by
  unfold FinDist.expect
  refine List.sum_nonneg fun z hz => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  rw [smul_eq_mul]
  by_cases hp0 : p.2 = 0
  · simp [hp0]
  · exact mul_nonneg (hd p hp) (hf p.1 ⟨p.2, hp, hp0⟩)

/-- For non-negative weights and an integrand that is not negative at the charged points, the
mean is 0 exactly if the integrand is 0 at every charged point.

* `α`: the points (implicit)
* `d`: the finite law (implicit)
* `hd`: its weights are not negative
* `f`: the integrand (implicit)
* `hf`: `f` is not negative at the points that `d` charges

The result is `d.expect f = 0 ↔ ∀ a, d.Charges a → f a = 0`. -/
theorem levelCEnd_expect_eq_zero_iff {d : FinDist ℝ α} (hd : d.NonNeg) {f : α → ℝ}
    (hf : ∀ a, d.Charges a → 0 ≤ f a) : d.expect f = 0 ↔ ∀ a, d.Charges a → f a = 0 := by
  unfold FinDist.expect
  have hnn : ∀ z ∈ d.entries.map (fun p => p.2 • f p.1), (0 : ℝ) ≤ z := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    rw [smul_eq_mul]
    by_cases hp0 : p.2 = 0
    · simp [hp0]
    · exact mul_nonneg (hd p hp) (hf p.1 ⟨p.2, hp, hp0⟩)
  constructor
  · rintro h a ⟨w, hw, hw0⟩
    have h1 : w * f a = 0 := by
      simpa using List.all_zero_of_le_zero_le_of_sum_eq_zero hnn h
        (List.mem_map.2 ⟨(a, w), hw, rfl⟩)
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hw0
    · exact h2
  · intro h
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    by_cases hp0 : p.2 = 0
    · simp [hp0]
    · simp [h p.1 ⟨p.2, hp, hp0⟩]

/-- For non-negative weights and an integrand that is not negative at the charged points, the
mean is positive if the integrand is positive at one charged point.

* `α`: the points (implicit)
* `d`: the finite law (implicit)
* `hd`: its weights are not negative
* `f`: the integrand (implicit)
* `hf`: `f` is not negative at the points that `d` charges
* `a`: the point (implicit)
* `ha`: `d` charges `a`
* `hfa`: `f` is positive at `a`

The result is `0 < d.expect f`. -/
theorem levelCEnd_expect_pos {d : FinDist ℝ α} (hd : d.NonNeg) {f : α → ℝ}
    (hf : ∀ a, d.Charges a → 0 ≤ f a) {a : α} (ha : d.Charges a) (hfa : 0 < f a) :
    0 < d.expect f :=
  lt_of_le_of_ne (levelCEnd_expect_nonneg hd hf) fun h =>
    (ne_of_gt hfa) ((levelCEnd_expect_eq_zero_iff hd hf).1 h.symm a ha)

/-- The mean of the constant 1 under a probability is 1.

* `α`: the points (implicit)
* `d`: the finite law (implicit)
* `hd`: `d` is a probability

The result is `(d.expect fun _ => 1) = 1`. -/
theorem levelCEnd_expect_one {d : FinDist ℝ α} (hd : d.IsProb) : (d.expect fun _ => (1 : ℝ)) = 1 :=
  by rw [← FinDist.mass_eq_expect]; exact hd.2

/-- Under a probability, the mean of a constant is the constant.

* `α`: the points (implicit)
* `d`: the finite law (implicit)
* `hd`: `d` is a probability
* `c`: the constant

The result is `(d.expect fun _ => c) = c`. -/
theorem levelCEnd_expect_const {d : FinDist ℝ α} (hd : d.IsProb) (c : ℝ) :
    (d.expect fun _ => c) = c := by
  have h := FinDist.expect_const_mul d (fun _ => (1 : ℝ)) c
  simp only [mul_one] at h
  rw [h, levelCEnd_expect_one hd, mul_one]

/-- Under a probability, an integrand that is 1 at every charged point has the mean 1.

* `α`: the points (implicit)
* `d`: the finite law (implicit)
* `hd`: `d` is a probability
* `f`: the integrand (implicit)
* `hf`: `f` is 1 at the points that `d` charges

The result is `d.expect f = 1`. -/
theorem levelCEnd_expect_eq_one {d : FinDist ℝ α} (hd : d.IsProb) {f : α → ℝ}
    (hf : ∀ a, d.Charges a → f a = 1) : d.expect f = 1 := by
  rw [← levelCEnd_expect_one hd]
  exact FinDist.expect_congr _ _ _ fun p hp hp0 => hf p.1 ⟨p.2, hp, hp0⟩

/-- Under a probability, an integrand that is at most 1 at the charged points has a mean at most
1, and below 1 if it is below 1 at one charged point.

* `α`: the points (implicit)
* `d`: the finite law (implicit)
* `hd`: `d` is a probability
* `f`: the integrand (implicit)
* `hf`: `f` is at most 1 at the points that `d` charges

The result is `d.expect f ≤ 1`, and `d.expect f < 1` if some charged `a` has `f a < 1`. -/
theorem levelCEnd_expect_le_one {d : FinDist ℝ α} (hd : d.IsProb) {f : α → ℝ}
    (hf : ∀ a, d.Charges a → f a ≤ 1) :
    d.expect f ≤ 1 ∧ ((∃ a, d.Charges a ∧ f a < 1) → d.expect f < 1) := by
  have hsum : (d.expect fun b => (1 - f b) + f b) = (d.expect fun b => 1 - f b) + d.expect f :=
    FinDist.expect_add_fun _ _ _
  have h1 : (d.expect fun b => (1 - f b) + f b) = 1 := by
    simp only [sub_add_cancel]
    exact levelCEnd_expect_one hd
  have hf' : ∀ b, d.Charges b → 0 ≤ 1 - f b := fun b hb => sub_nonneg.2 (hf b hb)
  refine ⟨?_, fun ⟨a, ha, hfa⟩ => ?_⟩
  · have := levelCEnd_expect_nonneg hd.1 hf'
    linarith
  · have := levelCEnd_expect_pos hd.1 hf' ha (sub_pos.2 hfa)
    linarith

/-- A probability charges some point.

* `α`: the points (implicit)
* `d`: the finite law (implicit)
* `hd`: `d` is a probability

The result is `∃ a, d.Charges a`. -/
theorem levelCEnd_exists_charges {d : FinDist ℝ α} (hd : d.IsProb) : ∃ a, d.Charges a := by
  by_contra hne
  have hne : ∀ a, ¬ d.Charges a := not_exists.1 hne
  have h0 : d.mass = 0 := by
    unfold FinDist.mass
    refine List.sum_eq_zero fun w hw => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    by_contra h0
    exact hne p.1 ⟨p.2, hp, h0⟩
  rw [hd.2] at h0
  exact one_ne_zero h0

end Expect

/-! ### The discount weight of a wait -/

section Discount

/-- The discount weight of no wait is 1.

* `ω`: the rate
* `χ`: the factor of a fixed duration

The result is `WaitLaw.discount ω χ WaitLaw.none = 1`. -/
theorem levelCEnd_discount_none (ω : ℝ) (χ : ℝ → ℝ) : WaitLaw.discount ω χ WaitLaw.none = 1 := by
  simp [WaitLaw.discount, WaitLaw.weightOf, WaitLaw.none, FinDist.expect, FinDist.pure]

/-- The discount weight of a fixed wait `d` is `χ d`.

* `ω`: the rate
* `χ`: the factor of a fixed duration
* `d`: the duration

The result is `WaitLaw.discount ω χ (WaitLaw.fixed d) = χ d`. -/
theorem levelCEnd_discount_fixed (ω : ℝ) (χ : ℝ → ℝ) (d : ℝ) :
    WaitLaw.discount ω χ (WaitLaw.fixed d) = χ d := by
  simp [WaitLaw.discount, WaitLaw.weightOf, WaitLaw.fixed, FinDist.expect, FinDist.pure,
    WaitPiece.discount]

/-- For a rate that is not negative, the discount weight of a well-formed piece is positive.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`
* `p`: the piece (implicit)
* `hp`: the piece is well formed

The result is `0 < WaitPiece.discount ω (expFactor ω) p`. -/
theorem levelCEnd_pieceDiscount_pos {ω : ℝ} (hω : 0 ≤ ω) {p : WaitPiece ℝ} (hp : p.WF) :
    0 < WaitPiece.discount ω (expFactor ω) p := by
  cases p with
  | fixed d => exact expFactor_pos ω d
  | clock Λ =>
    have hΛ : 0 < Λ := hp
    exact div_pos hΛ (by linarith)
  | cut Λ d s =>
    obtain ⟨hΛ, hd, hs0, hs1⟩ := hp
    have he : expFactor ω d ≤ 1 := expFactor_le_one hω hd.le
    have hse : s * expFactor ω d < 1 := by
      calc s * expFactor ω d ≤ s * 1 := mul_le_mul_of_nonneg_left he hs0.le
        _ < 1 := by rw [mul_one]; exact hs1
    exact mul_pos (div_pos hΛ (by linarith)) (div_pos (by linarith) (by linarith))

/-- For a rate that is not negative, the discount weight of a well-formed law of a wait is
positive.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`
* `l`: the law of the wait (implicit)
* `hl`: the law is well formed

The result is `0 < WaitLaw.discount ω (expFactor ω) l`. -/
theorem levelCEnd_discount_pos {ω : ℝ} (hω : 0 ≤ ω) {l : WaitLaw ℝ} (hl : l.WF) :
    0 < WaitLaw.discount ω (expFactor ω) l := by
  have hprod : ∀ ps, l.Charges ps → 0 < (ps.map (WaitPiece.discount ω (expFactor ω))).prod :=
    fun ps hps => List.prod_pos fun z hz => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      exact levelCEnd_pieceDiscount_pos hω (hl.2 ps hps p hp)
  obtain ⟨ps, hps⟩ := levelCEnd_exists_charges hl.1
  exact levelCEnd_expect_pos hl.1.1 (fun ps hps => (hprod ps hps).le) hps (hprod ps hps)

end Discount

/-! ### The first hit along a history, with a weight per move -/

namespace EventGameForm

variable {S : GameSig} {X D : Type} (G : EventGameForm S X ℝ D)

/-- **the weight of the first hit along a history**: the product of the weights of the moves up
to the first move that hits the target `T` (a move that ends an event and lands in `T`), and 0 if
no move hits it.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `w`: the weight of each move
* `T`: the target

The result is a function of the history, a real number for each history. -/
noncomputable def firstHitWeight (w : Move S X → ℝ) (T : X → Bool) : List (Move S X) → ℝ
  | [] => 0
  | m :: rest => w m * (if G.hit T m then 1 else firstHitWeight w T rest)

/-- At a terminal state the law of one move charges nothing, so every mean under it is 0.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `w`: the weight of each move
* `σ`: the state policy
* `u`: the state (implicit)
* `hu`: `u` is terminal
* `f`: the integrand

The result is `(G.moveLawAt w σ u).expect f = 0`. -/
theorem levelCEnd_expect_moveLawAt_terminal (w : Move S X → ℝ) (σ : StatePolicy S X ℝ) {u : X}
    (hu : G.isTerminal u = true) (f : Move S X → ℝ) : (G.moveLawAt w σ u).expect f = 0 := by
  have h0 : (G.pre u).entries = [] := by simpa [isTerminal] using hu
  simp [moveLawAt, moveLaw, FinDist.reweight, FinDist.bind, FinDist.expect, h0]

/-- A state of rank 0 is terminal.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `u`: the state (implicit)
* `hu`: its rank is 0

The result is `G.isTerminal u = true`. -/
theorem levelCEnd_terminal_of_rank [WaitWF D] (hG : G.WF) {σ : StatePolicy S X ℝ}
    (hσ : σ.IsPolicyAtDraws G) {u : X} (hu : G.rank u = 0) : G.isTerminal u = true := by
  cases ht : G.isTerminal u
  · obtain ⟨m, hm, rfl⟩ := G.exists_move hG hσ ht
    have := hG.rank_lt m hm
    omega
  · rfl

/-- **the capability below the start state is the mean weight of the first hit** under the law of
the histories, for every fuel at least the rank.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of each move
* `T`: the target
* `n`: the fuel
* `u`: the state, of rank at most `n`

The result is: for every fuel `n` and state `u` of rank at most `n`,
`G.gacBelow w σ T (fun _ => 0) u = (G.pathLaw σ n u).expect (G.firstHitWeight w T)`. -/
theorem levelCEnd_gacBelow_eq_expect [WaitWF D] (hG : G.WF) {σ : StatePolicy S X ℝ}
    (hσ : σ.IsPolicyAtDraws G) (w : Move S X → ℝ) (T : X → Bool) :
    ∀ n u, G.rank u ≤ n →
      G.gacBelow w σ T (fun _ => 0) u = (G.pathLaw σ n u).expect (G.firstHitWeight w T) := by
  intro n
  induction n with
  | zero =>
    intro u hu
    have ht := G.levelCEnd_terminal_of_rank hG hσ (Nat.le_zero.1 hu)
    rw [G.gacBelow_eq hG.rank_lt w σ hσ.onMenu, G.levelCEnd_expect_moveLawAt_terminal w σ ht]
    simp [pathLaw, FinDist.expect, FinDist.pure, firstHitWeight]
  | succ n ih =>
    intro u hu
    rw [G.gacBelow_eq hG.rank_lt w σ hσ.onMenu]
    by_cases ht : G.isTerminal u = true
    · rw [G.levelCEnd_expect_moveLawAt_terminal w σ ht]
      simp [pathLaw, ht, FinDist.expect, FinDist.pure, firstHitWeight]
    · simp only [pathLaw, ht, ↓reduceIte, Bool.false_eq_true, zero_add, moveLawAt,
        FinDist.expect_reweight, FinDist.expect_bind, FinDist.expect_map]
      refine FinDist.expect_congr _ _ _ fun m hm hm0 => ?_
      obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ.onMenu ⟨m.2, hm, hm0⟩
      have hr : G.rank m.1.dst ≤ n := by
        have := hG.rank_lt _ hmv
        rw [hs] at this
        omega
      simp only [firstHitWeight, smul_eq_mul, FinDist.expect_const_mul]
      by_cases hh : G.hit T m.1 = true
      · simp only [hh, ↓reduceIte]
        rw [levelCEnd_expect_one (G.pathLaw_isProb hG σ hσ n m.1.dst)]
      · simp only [hh, ↓reduceIte, Bool.false_eq_true]
        rw [ih m.1.dst hr]

/-- Every move of a history is a move of the form.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `u`: the start state (implicit)
* `hist`: the history (implicit)

The result is: if `hist` is a history from `u`, then `∀ m ∈ hist, G.IsMove m`. -/
theorem levelCEnd_isMove_of_isHistory :
    ∀ {u : X} {hist : List (Move S X)}, G.IsHistory u hist → ∀ m ∈ hist, G.IsMove m
  | _, [], _ => fun m hm => absurd hm List.not_mem_nil
  | _, _ :: _, ⟨_, hmv, hrest⟩ => fun m hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hmv
    · exact levelCEnd_isMove_of_isHistory hrest m hm

/-- With weights in `[0, 1]` along the history, the weight of the first hit lies in `[0, 1]`.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `w`: the weight of each move
* `T`: the target
* `hist`: the history

The result is: if the weight of every move of `hist` lies in `[0, 1]`, then
`0 ≤ G.firstHitWeight w T hist ∧ G.firstHitWeight w T hist ≤ 1`. -/
theorem levelCEnd_firstHitWeight_mem (w : Move S X → ℝ) (T : X → Bool) :
    ∀ hist : List (Move S X), (∀ m ∈ hist, 0 ≤ w m ∧ w m ≤ 1) →
      0 ≤ G.firstHitWeight w T hist ∧ G.firstHitWeight w T hist ≤ 1
  | [], _ => by simp [firstHitWeight]
  | m :: rest, hw => by
    obtain ⟨h0, h1⟩ := hw m List.mem_cons_self
    have ih := levelCEnd_firstHitWeight_mem w T rest fun m' hm' =>
      hw m' (List.mem_cons_of_mem _ hm')
    simp only [firstHitWeight]
    split_ifs
    · simpa using ⟨h0, h1⟩
    · exact ⟨mul_nonneg h0 ih.1, by nlinarith [ih.1, ih.2]⟩

/-- With positive weights along the history, the weight of the first hit is not negative, and
positive exactly if some move of the history hits the target.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `w`: the weight of each move
* `T`: the target
* `hist`: the history

The result is: if the weight of every move of `hist` is positive, then
`0 ≤ G.firstHitWeight w T hist` and
`0 < G.firstHitWeight w T hist ↔ ∃ m ∈ hist, G.hit T m = true`. -/
theorem levelCEnd_firstHitWeight_pos_iff (w : Move S X → ℝ) (T : X → Bool) :
    ∀ hist : List (Move S X), (∀ m ∈ hist, 0 < w m) →
      0 ≤ G.firstHitWeight w T hist ∧
        (0 < G.firstHitWeight w T hist ↔ ∃ m ∈ hist, G.hit T m = true)
  | [], _ => by simp [firstHitWeight]
  | m :: rest, hw => by
    have hm := hw m List.mem_cons_self
    obtain ⟨ih0, ih⟩ := levelCEnd_firstHitWeight_pos_iff w T rest fun m' hm' =>
      hw m' (List.mem_cons_of_mem _ hm')
    simp only [firstHitWeight]
    by_cases hh : G.hit T m = true
    · simp [hh, hm.le, hm]
    · simp only [hh, ↓reduceIte, Bool.false_eq_true]
      exact ⟨mul_nonneg hm.le ih0, by rw [mul_pos_iff_of_pos_left hm, ih]; simp [hh]⟩

/-- Along a history, the time never falls below that of the start state, where no move lowers
it.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `T`: the time at the states
* `hT`: no move lowers the time
* `u`: the start state (implicit)
* `hist`: the history (implicit)

The result is: if `hist` is a history from `u`, then `T u ≤ T m.dst` for every move `m` of
`hist`. -/
theorem levelCEnd_time_le (T : X → ℝ) (hT : ∀ m, G.IsMove m → T m.src ≤ T m.dst) :
    ∀ {u : X} {hist : List (Move S X)}, G.IsHistory u hist → ∀ m ∈ hist, T u ≤ T m.dst
  | _, [], _ => fun m hm => absurd hm List.not_mem_nil
  | _, m' :: _, ⟨hs, hmv, hrest⟩ => fun m hm => by
    have h1 : T m'.src ≤ T m'.dst := hT m' hmv
    rw [hs] at h1
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h1
    · exact h1.trans (levelCEnd_time_le T hT hrest m hm)

/-- **the weight of the first hit is the discount of the hitting time**: with the weight
`e^{−ω (T m.dst − T m.src)}` at the moves that end an event and 1 at the moves inside an event,
which keep the time, the weight of the first hit along a history from `u` is `e^{−ω (T y − T u)}`
for the first landing state `y` in the target of a move that ends an event, and 0 if there is
none.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `ω`: the rate
* `T`: the time at the states
* `Tg`: the target
* `w`: the weight of each move
* `hw`: the weights of the moves, as above
* `hsub`: a move inside an event keeps the time
* `u`: the start state (implicit)
* `hist`: the history (implicit)

The result is: if `hist` is a history from `u`, then `G.firstHitWeight w Tg hist` is
`e^{−ω (T y − T u)}` for the first such `y`, else 0. -/
theorem levelCEnd_firstHitWeight_eq (ω : ℝ) (T : X → ℝ) (Tg : X → Bool) (w : Move S X → ℝ)
    (hw : ∀ m, G.IsMove m → w m = if G.wp m.e m.y then expFactor ω (T m.dst - T m.src) else 1)
    (hsub : ∀ m, G.IsMove m → G.wp m.e m.y = false → T m.dst = T m.src) :
    ∀ {u : X} {hist : List (Move S X)}, G.IsHistory u hist →
      G.firstHitWeight w Tg hist = ((((hist.filter fun m => G.wp m.e m.y).map Move.dst).find?
        Tg).map fun y => expFactor ω (T y - T u)).getD 0
  | _, [], _ => by simp [firstHitWeight]
  | _, m :: rest, ⟨hs, hmv, hrest⟩ => by
    have ih := levelCEnd_firstHitWeight_eq ω T Tg w hw hsub hrest
    subst hs
    rw [firstHitWeight, hw m hmv]
    by_cases hwp : G.wp m.e m.y = true
    · simp only [List.filter_cons, hwp, ↓reduceIte, List.map_cons]
      simp only [hit, hwp, Bool.true_and]
      by_cases hT : Tg m.dst = true
      · simp [hT]
      · rw [List.find?_cons_of_neg (by simpa using hT)]
        simp only [hT, Bool.false_eq_true, ↓reduceIte, ih]
        rcases (List.find? Tg (List.map Move.dst (List.filter (fun m => G.wp m.e m.y) rest)))
          with _ | y
        · simp
        · simp only [Option.map_some, Option.getD_some]
          rw [← expFactor_add]
          ring_nf
    · have hwp' : G.wp m.e m.y = false := by simpa using hwp
      simp only [List.filter_cons, hwp', Bool.false_eq_true, ↓reduceIte]
      rw [hsub m hmv hwp'] at ih
      simp [hit, hwp', ih]

/-- Where the first event of `m :: rest` ends: at the landing state of `m` if `m` ends an event,
else where the first event of `rest` from the landing state of `m` ends.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `u`: the start state
* `m`: the first move
* `rest`: the rest of the history

The result is
`G.eventEnd u (m :: rest) = if G.wp m.e m.y then m.dst else G.eventEnd m.dst rest`. -/
theorem levelCEnd_eventEnd_cons (u : X) (m : Move S X) (rest : List (Move S X)) :
    G.eventEnd u (m :: rest) = if G.wp m.e m.y then m.dst else G.eventEnd m.dst rest := by
  by_cases hwp : G.wp m.e m.y = true
  · simp [eventEnd, hwp]
  · simp [eventEnd, hwp, endState_cons]

/-- **the step of the capability through one event, read at the end of the event**: where the
weight of a move is the discount `e^{−ω (T m.dst − T m.src)}` of its time at the moves that end
an event and 1 inside an event, and `V` is the capability at the landing states of the moves that
end an event and 0 at the terminal states where an event is cut, the capability below a state `u`
of the event whose draws all end at the time `T u + d` is `e^{−ω d}` times the mean of `V` at the
state where the event ends.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `ω`: the rate
* `T`: the time at the states
* `τ`: the event times at the pre-event states
* `Tg`: the target
* `w`: the weight of each move
* `V`: the value at each state
* `d`: the duration of the event
* `hw`: the weights of the moves, as above
* `hsub`: a move inside an event keeps the time
* `hland`: a move that ends an event lands at the event time of its pre-event state
* `hkeep`: along a move inside an event the event time is kept by every draw at the landing
  state
* `hVwp`: at the landing state of a move that ends an event, `V` is the capability
* `hVsub`: at a terminal landing state of a move inside an event, `V` is 0
* `n`: the fuel
* `u`: the state, of rank at most `n`

The result is: for every fuel `n` and state `u` of rank at most `n`, with `V u = 0` if `u` is
terminal and with every draw at `u` ending at the time `T u + d`,
`G.gacBelow w σ Tg (fun _ => 0) u = e^{−ω d} · E[V (G.eventEnd u hist)]` under
`G.pathLaw σ n u`. -/
theorem levelCEnd_gacBelow_step [WaitWF D] (hG : G.WF) {σ : StatePolicy S X ℝ}
    (hσ : σ.IsPolicyAtDraws G) (ω : ℝ) (T τ : X → ℝ) (Tg : X → Bool) (w : Move S X → ℝ)
    (V : X → ℝ) (d : ℝ)
    (hw : ∀ m, G.IsMove m → w m = if G.wp m.e m.y then expFactor ω (T m.dst - T m.src) else 1)
    (hsub : ∀ m, G.IsMove m → G.wp m.e m.y = false → T m.dst = T m.src)
    (hland : ∀ m, G.IsMove m → G.wp m.e m.y = true → T m.dst = τ m.y)
    (hkeep : ∀ m, G.IsMove m → G.wp m.e m.y = false →
      ∀ p, (G.pre m.dst).Charges p → τ p.2 = τ m.y)
    (hVwp : ∀ m, G.IsMove m → G.wp m.e m.y = true → V m.dst = G.gac w σ Tg (fun _ => 0) m.dst)
    (hVsub : ∀ m, G.IsMove m → G.wp m.e m.y = false → G.isTerminal m.dst = true → V m.dst = 0) :
    ∀ n u, G.rank u ≤ n → (G.isTerminal u = true → V u = 0) →
      (∀ p, (G.pre u).Charges p → τ p.2 - T u = d) →
      G.gacBelow w σ Tg (fun _ => 0) u =
        expFactor ω d * (G.pathLaw σ n u).expect fun hist => V (G.eventEnd u hist) := by
  intro n
  induction n with
  | zero =>
    intro u hu hVu _
    have ht := G.levelCEnd_terminal_of_rank hG hσ (Nat.le_zero.1 hu)
    rw [G.gacBelow_eq hG.rank_lt w σ hσ.onMenu, G.levelCEnd_expect_moveLawAt_terminal w σ ht]
    simp [pathLaw, ht, hVu ht, FinDist.expect, FinDist.pure, eventEnd, endState]
  | succ n ih =>
    intro u hu hVu hdu
    rw [G.gacBelow_eq hG.rank_lt w σ hσ.onMenu]
    by_cases ht : G.isTerminal u = true
    · rw [G.levelCEnd_expect_moveLawAt_terminal w σ ht]
      simp [pathLaw, ht, hVu ht, FinDist.expect, FinDist.pure, eventEnd, endState]
    · simp only [pathLaw, ht, ↓reduceIte, Bool.false_eq_true, zero_add, moveLawAt,
        FinDist.expect_reweight, FinDist.expect_bind, FinDist.expect_map]
      rw [← FinDist.expect_const_mul]
      refine FinDist.expect_congr _ _ _ fun m hm hm0 => ?_
      obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ.onMenu ⟨m.2, hm, hm0⟩
      have hr : G.rank m.1.dst ≤ n := by
        have := hG.rank_lt _ hmv
        rw [hs] at this
        omega
      have hpre : (G.pre u).Charges (m.1.e, m.1.y) := hs ▸ hmv.1
      simp only [levelCEnd_eventEnd_cons, smul_eq_mul, hw m.1 hmv]
      by_cases hwp : G.wp m.1.e m.1.y = true
      · have hd : T m.1.dst - T m.1.src = d := by
          rw [hland _ hmv hwp, hs]
          exact hdu _ hpre
        simp only [hwp, ↓reduceIte, hd]
        rw [levelCEnd_expect_const (G.pathLaw_isProb hG σ hσ n m.1.dst), hVwp _ hmv hwp]
        simp [gac, hit, hwp]
      · have hwp' : G.wp m.1.e m.1.y = false := by simpa using hwp
        simp only [hwp', Bool.false_eq_true, ↓reduceIte, hit, Bool.false_and, one_mul]
        refine ih m.1.dst hr (hVsub _ hmv hwp') fun p hp => ?_
        rw [hkeep _ hmv hwp' p hp, hsub _ hmv hwp', hs]
        exact hdu _ hpre

/-- With weights in `[0, 1]` at the moves, the capability lies in `[0, 1]`.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of each move
* `Tg`: the target
* `hw`: the weight of every move lies in `[0, 1]`
* `u`: the state

The result is `0 ≤ G.gac w σ Tg (fun _ => 0) u ∧ G.gac w σ Tg (fun _ => 0) u ≤ 1`. -/
theorem levelCEnd_gac_mem [WaitWF D] (hG : G.WF) {σ : StatePolicy S X ℝ}
    (hσ : σ.IsPolicyAtDraws G) (w : Move S X → ℝ) (Tg : X → Bool)
    (hw : ∀ m, G.IsMove m → 0 ≤ w m ∧ w m ≤ 1) (u : X) :
    0 ≤ G.gac w σ Tg (fun _ => 0) u ∧ G.gac w σ Tg (fun _ => 0) u ≤ 1 := by
  unfold gac
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · rw [G.levelCEnd_gacBelow_eq_expect hG hσ w Tg _ u le_rfl]
    have hb : ∀ hist, (G.pathLaw σ (G.rank u) u).Charges hist →
        0 ≤ G.firstHitWeight w Tg hist ∧ G.firstHitWeight w Tg hist ≤ 1 := fun hist hc =>
      G.levelCEnd_firstHitWeight_mem w Tg hist fun m hm =>
        hw m (G.levelCEnd_isMove_of_isHistory (G.pathLaw_sound hσ.onMenu _ u hist hc).1 m hm)
    exact ⟨levelCEnd_expect_nonneg (G.pathLaw_isProb hG σ hσ _ u).1 fun hist hc => (hb hist hc).1,
      (levelCEnd_expect_le_one (G.pathLaw_isProb hG σ hσ _ u) fun hist hc => (hb hist hc).2).1⟩

/-- With positive weights at the moves, the capability is not negative, and positive exactly if
the state is in the target or some charged history hits it; this does not read the weights.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of each move
* `Tg`: the target
* `hw`: the weight of every move is positive
* `u`: the state

The result is `0 ≤ G.gac w σ Tg (fun _ => 0) u` and `0 < G.gac w σ Tg (fun _ => 0) u` if and
only if `Tg u = true` or some history charged by `G.pathLaw σ (G.rank u) u` hits `Tg`. -/
theorem levelCEnd_gac_pos_iff [WaitWF D] (hG : G.WF) {σ : StatePolicy S X ℝ}
    (hσ : σ.IsPolicyAtDraws G) (w : Move S X → ℝ) (Tg : X → Bool)
    (hw : ∀ m, G.IsMove m → 0 < w m) (u : X) :
    0 ≤ G.gac w σ Tg (fun _ => 0) u ∧ (0 < G.gac w σ Tg (fun _ => 0) u ↔
      Tg u = true ∨ ∃ hist, (G.pathLaw σ (G.rank u) u).Charges hist ∧
        ∃ m ∈ hist, G.hit Tg m = true) := by
  unfold gac
  split_ifs with hT
  · simp [hT]
  · rw [G.levelCEnd_gacBelow_eq_expect hG hσ w Tg _ u le_rfl]
    have hb : ∀ hist, (G.pathLaw σ (G.rank u) u).Charges hist →
        0 ≤ G.firstHitWeight w Tg hist ∧
          (0 < G.firstHitWeight w Tg hist ↔ ∃ m ∈ hist, G.hit Tg m = true) := fun hist hc =>
      G.levelCEnd_firstHitWeight_pos_iff w Tg hist fun m hm =>
        hw m (G.levelCEnd_isMove_of_isHistory (G.pathLaw_sound hσ.onMenu _ u hist hc).1 m hm)
    have hd := (G.pathLaw_isProb hG σ hσ (G.rank u) u).1
    have h0 := levelCEnd_expect_nonneg hd fun hist hc => (hb hist hc).1
    have hz := levelCEnd_expect_eq_zero_iff hd fun hist hc => (hb hist hc).1
    refine ⟨h0, ?_⟩
    simp only [hT, Bool.false_eq_true, false_or]
    constructor
    · intro hpos
      by_contra hno
      refine (ne_of_gt hpos) (hz.2 fun hist hc => ?_)
      refine le_antisymm (not_lt.1 fun hp => hno ⟨hist, hc, (hb hist hc).2.1 hp⟩) (hb hist hc).1
    · rintro ⟨hist, hc, hm⟩
      exact levelCEnd_expect_pos hd (fun hist hc => (hb hist hc).1) hc ((hb hist hc).2.2 hm)

/-- **the capability is the mean discount of the hitting time**: with the weights of
`levelCEnd_firstHitWeight_eq`, the capability at `u` is the mean, under the law of the histories,
of `e^{−ω (T y − T u)}` for the first start state `y` of the history in the target (`u` itself
included), and 0 if there is none.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times (implicit)
* `G`: the event game form over ℝ
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `ω`: the rate
* `T`: the time at the states
* `Tg`: the target
* `w`: the weight of each move
* `hw`: the weights of the moves, as in `levelCEnd_firstHitWeight_eq`
* `hsub`: a move inside an event keeps the time
* `u`: the state

The result is `G.gac w σ Tg (fun _ => 0) u` equal to the mean under `G.pathLaw σ (G.rank u) u`
of `((G.startSeq u hist).find? Tg).map (fun y => e^{−ω (T y − T u)})`, read as 0 for `none`. -/
theorem levelCEnd_gac_eq_expect_hit [WaitWF D] (hG : G.WF) {σ : StatePolicy S X ℝ}
    (hσ : σ.IsPolicyAtDraws G) (ω : ℝ) (T : X → ℝ) (Tg : X → Bool) (w : Move S X → ℝ)
    (hw : ∀ m, G.IsMove m → w m = if G.wp m.e m.y then expFactor ω (T m.dst - T m.src) else 1)
    (hsub : ∀ m, G.IsMove m → G.wp m.e m.y = false → T m.dst = T m.src) (u : X) :
    G.gac w σ Tg (fun _ => 0) u = (G.pathLaw σ (G.rank u) u).expect fun hist =>
      (((G.startSeq u hist).find? Tg).map fun y => expFactor ω (T y - T u)).getD 0 := by
  unfold gac
  split_ifs with hT
  · symm
    refine levelCEnd_expect_eq_one (G.pathLaw_isProb hG σ hσ _ u) fun hist _ => ?_
    simp [startSeq, hT, expFactor_zero]
  · rw [G.levelCEnd_gacBelow_eq_expect hG hσ w Tg _ u le_rfl]
    refine FinDist.expect_congr _ _ _ fun hist hh hh0 => ?_
    rw [G.levelCEnd_firstHitWeight_eq ω T Tg w hw hsub
      (G.pathLaw_sound hσ.onMenu _ u hist.1 ⟨hist.2, hh, hh0⟩).1]
    simp [startSeq, hT]

end EventGameForm

/-! ### The mean of a law on `[0, 1]` against the Lévy distance

As in the trial file of the paper's capability on the Round domain, restated here for the
library. -/

section Levy

/-- the mean of a law plus a point mass.
In a formula: `E_{μ + p δ_x}[y] = E_μ[y] + p x`.

* `μ`: the finite measure on ℝ
* `x`: the point of the added mass
* `p`: the weight of the added mass

The result is that equation. -/
theorem levelCEnd_expect_id_add_single (μ : Meas ℝ ℝ) (x p : ℝ) :
    Meas.expect (μ + Finsupp.single x p) (fun y => y) = Meas.expect μ (fun y => y) + p * x := by
  rw [Meas.expect_add]
  congr 1
  simp [Meas.expect, Finsupp.sum_single_index]

/-- a unit step is monotone.

* `y`: the point of the step

The result: `t ↦ 1[y ≤ t]` is monotone. -/
theorem levelCEnd_unitStep_monotone (y : ℝ) :
    Monotone fun t : ℝ => if y ≤ t then (1 : ℝ) else 0 := by
  intro t t' htt'
  dsimp only
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (h1.trans htt') h2
  · exact zero_le_one
  · exact le_refl _

/-- the integral of a unit step at `y` over `[a, b]`, for `a < y ≤ b`.

* `a`, `b`: the ends of the interval (implicit)
* `y`: the point of the step (implicit)
* `hay`, `hyb`: `a < y ≤ b`

The result is `∫_a^b 1[y ≤ t] dt = b − y`. -/
theorem levelCEnd_integral_unitStep {a b y : ℝ} (hay : a < y) (hyb : y ≤ b) :
    ∫ t in a..b, (if y ≤ t then (1 : ℝ) else 0) = b - y := by
  rw [intervalIntegral.integral_of_le (hay.le.trans hyb)]
  have hf : (fun t : ℝ => if y ≤ t then (1 : ℝ) else 0) =
      Set.indicator (Set.Ici y) fun _ => 1 := by
    funext t
    simp [Set.indicator_apply]
  have hs : Set.Ici y ∩ Set.Ioc a b = Set.Icc y b := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hay.trans_le h1, h3⟩
  rw [hf, MeasureTheory.integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one,
    MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply measurableSet_Ici, hs,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hyb)]

/-- the distribution function of a non-negative measure is monotone.

* `ℓ`: the finite measure on ℝ (implicit)
* `hℓ`: its weights are not negative

The result: `cdf ℓ`, `t ↦ ℓ((−∞, t])`, is monotone. -/
theorem levelCEnd_cdf_monotone {ℓ : Meas ℝ ℝ} (hℓ : Meas.NonNeg ℓ) : Monotone (cdf ℓ) := by
  intro t t' htt'
  simp only [cdf, Finsupp.sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (h1.trans htt') h2
  · exact (Meas.nonNeg_iff ℓ).1 hℓ x
  · exact le_refl _

/-- for a law of mass 1 on `[0, 1]` and a shift `|c| ≤ 1/2`, the integral of the shifted
distribution function over `[-1, 2]` is `2 + c` minus the mean.
In a formula: `∫_{−1}^{2} F_ℓ(t + c) dt = 2 + c − E_ℓ[x]`, with `F_ℓ = cdf ℓ`.

* `ℓ`: the finite measure on ℝ (implicit)
* `hm`: its mass is 1
* `hs`: its support lies in `[0, 1]`
* `c`: the shift (implicit)
* `hc0`, `hc1`: `−1/2 ≤ c ≤ 1/2`

The result is that equation. -/
theorem levelCEnd_integral_cdf_shift {ℓ : Meas ℝ ℝ} (hm : Meas.mass ℓ = 1)
    (hs : ∀ x ∈ ℓ.support, 0 ≤ x ∧ x ≤ 1) {c : ℝ} (hc0 : -(1 / 2) ≤ c) (hc1 : c ≤ 1 / 2) :
    ∫ t in (-1 : ℝ)..2, cdf ℓ (t + c) = 2 + c - Meas.expect ℓ (fun x => x) := by
  have hcdf : (fun t => cdf ℓ (t + c)) =
      fun t => ∑ x ∈ ℓ.support, ℓ x * (if x - c ≤ t then (1 : ℝ) else 0) := by
    funext t
    simp only [cdf, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ≤ t + c
    · have hx' : x - c ≤ t := by linarith
      simp [hx, hx']
    · have hx' : ¬ x - c ≤ t := fun h' => hx (by linarith)
      simp [hx, hx']
  rw [hcdf, intervalIntegral.integral_finsetSum fun x _ =>
    ((levelCEnd_unitStep_monotone _).intervalIntegrable).const_mul _]
  have hi : ∀ x ∈ ℓ.support,
      ∫ t in (-1 : ℝ)..2, ℓ x * (if x - c ≤ t then (1 : ℝ) else 0) = ℓ x * (2 - (x - c)) :=
    fun x hx => by
      rw [intervalIntegral.integral_const_mul,
        levelCEnd_integral_unitStep (by linarith [(hs x hx).1]) (by linarith [(hs x hx).2])]
  rw [Finset.sum_congr rfl hi]
  have hm' : ∑ x ∈ ℓ.support, ℓ x = 1 := hm
  have he : Meas.expect ℓ (fun x => x) = ∑ x ∈ ℓ.support, ℓ x * x := rfl
  calc ∑ x ∈ ℓ.support, ℓ x * (2 - (x - c))
        = (∑ x ∈ ℓ.support, ℓ x) * (2 + c) - ∑ x ∈ ℓ.support, ℓ x * x := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
    _ = 2 + c - Meas.expect ℓ (fun x => x) := by rw [hm', he, one_mul]

/-- **two laws on `[0, 1]` within `δ ≤ 1/2` in the Lévy distance have means within `4 δ`**.

* `ℓ`, `ℓ'`: the two finite measures on ℝ (implicit)
* `hℓ`, `hℓ'`: both are probabilities
* `hs`, `hs'`: their supports lie in `[0, 1]`
* `δ`: the Lévy distance bound (implicit)
* `hδ0`, `hδ1`: `0 ≤ δ ≤ 1/2`
* `hnear`: `ℓ` and `ℓ'` are within `δ` in the Lévy distance (`NearLaw δ ℓ ℓ'`)

The result is `|E_ℓ'[x] − E_ℓ[x]| ≤ 4 δ`. -/
theorem levelCEnd_abs_expect_sub_le {ℓ ℓ' : Meas ℝ ℝ} (hℓ : Meas.IsProb ℓ)
    (hℓ' : Meas.IsProb ℓ') (hs : ∀ x ∈ ℓ.support, 0 ≤ x ∧ x ≤ 1)
    (hs' : ∀ x ∈ ℓ'.support, 0 ≤ x ∧ x ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hnear : NearLaw δ ℓ ℓ') :
    |Meas.expect ℓ' (fun x => x) - Meas.expect ℓ (fun x => x)| ≤ 4 * δ := by
  have hmono := levelCEnd_cdf_monotone hℓ.1
  have hmono' := levelCEnd_cdf_monotone hℓ'.1
  have i0 := levelCEnd_integral_cdf_shift hℓ'.2 hs' (c := 0) (by norm_num) (by norm_num)
  have ip := levelCEnd_integral_cdf_shift hℓ.2 hs (c := δ) (by linarith) hδ1
  have im := levelCEnd_integral_cdf_shift hℓ.2 hs (c := -δ) (by linarith) (by linarith)
  simp only [add_zero] at i0
  simp only [← sub_eq_add_neg] at im
  have hip : IntervalIntegrable (fun t => cdf ℓ (t + δ)) MeasureTheory.volume (-1) 2 :=
    (hmono.comp (show Monotone fun t : ℝ => t + δ from fun a b hab => by
      show a + δ ≤ b + δ; linarith)).intervalIntegrable
  have him : IntervalIntegrable (fun t => cdf ℓ (t - δ)) MeasureTheory.volume (-1) 2 :=
    (hmono.comp (show Monotone fun t : ℝ => t - δ from fun a b hab => by
      show a - δ ≤ b - δ; linarith)).intervalIntegrable
  have hle1 : ∫ t in (-1 : ℝ)..2, cdf ℓ' t ≤ ∫ t in (-1 : ℝ)..2, (cdf ℓ (t + δ) + δ) :=
    intervalIntegral.integral_mono_on (by norm_num) hmono'.intervalIntegrable
      (hip.add intervalIntegrable_const) fun t _ => (hnear t).2
  have hle2 : ∫ t in (-1 : ℝ)..2, (cdf ℓ (t - δ) - δ) ≤ ∫ t in (-1 : ℝ)..2, cdf ℓ' t :=
    intervalIntegral.integral_mono_on (by norm_num) (him.sub intervalIntegrable_const)
      hmono'.intervalIntegrable fun t _ => (hnear t).1
  rw [intervalIntegral.integral_add hip intervalIntegrable_const, intervalIntegral.integral_const,
    ip, i0] at hle1
  rw [intervalIntegral.integral_sub him intervalIntegrable_const, intervalIntegral.integral_const,
    im, i0] at hle2
  simp only [smul_eq_mul] at hle1 hle2
  rw [abs_le]
  constructor <;> linarith

/-- **A dependence on a law that is a positive multiple of its mean is strictly increasing**
for one shift of mass upwards.

* `Step`: the realised pairs of a law and a value (implicit)
* `κ`: the factor (implicit)
* `hκ`: `0 < κ`
* `hS`: every realised value is `κ` times the mean of its law
* `ℓ`, `ℓ'`: the two laws
* `c`, `c'`: the two values

The result is: for realised `(ℓ, c)` and `(ℓ', c')` with `RaisesLaw ℓ ℓ'`, `c < c'`. -/
theorem levelCEnd_raises {Step : Meas ℝ ℝ → ℝ → Prop} {κ : ℝ} (hκ : 0 < κ)
    (hS : ∀ ℓ c, Step ℓ c → c = κ * Meas.expect ℓ (fun x => x)) :
    ∀ (ℓ ℓ' : Meas ℝ ℝ) (c c' : ℝ), Step ℓ c → Step ℓ' c' → RaisesLaw ℓ ℓ' → c < c' := by
  rintro ℓ ℓ' c c' hc hc' ⟨μ, p, x, y, hp, hxy, rfl, rfl⟩
  rw [hS _ _ hc, hS _ _ hc', levelCEnd_expect_id_add_single, levelCEnd_expect_id_add_single]
  have : p * x < p * y := mul_lt_mul_of_pos_left hxy hp
  exact mul_lt_mul_of_pos_left (by linarith) hκ

/-- **A dependence on a law that is a positive multiple of its mean is continuous for the Lévy
distance**, on probabilities on `[0, 1]`.

* `Step`: the realised pairs of a law and a value (implicit)
* `κ`: the factor (implicit)
* `hκ`: `0 < κ`
* `hS`: every realised value is `κ` times the mean of its law, a probability on `[0, 1]`
* `ℓ`: the law
* `c`: the value

The result is the continuous part of (C5a) for the realised pairs `Step` at `(ℓ, c)`. -/
theorem levelCEnd_cont {Step : Meas ℝ ℝ → ℝ → Prop} {κ : ℝ} (hκ : 0 < κ)
    (hS : ∀ ℓ c, Step ℓ c → c = κ * Meas.expect ℓ (fun x => x) ∧ Meas.IsProb ℓ ∧
      ∀ x ∈ ℓ.support, 0 ≤ x ∧ x ≤ 1) :
    ∀ (ℓ : Meas ℝ ℝ) (c : ℝ), Step ℓ c → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (ℓ' : Meas ℝ ℝ) (c' : ℝ), Step ℓ' c' → NearLaw δ ℓ ℓ' → |c' - c| < ε := by
  intro ℓ c hc ε hε
  obtain ⟨hcℓ, hℓ, hs⟩ := hS ℓ c hc
  have hδ : 0 < min (1 / 2 : ℝ) (ε / (8 * κ)) := lt_min (by norm_num) (by positivity)
  refine ⟨min (1 / 2) (ε / (8 * κ)), hδ, fun ℓ' c' hc' hnear => ?_⟩
  obtain ⟨hcℓ', hℓ', hs'⟩ := hS ℓ' c' hc'
  have hb := levelCEnd_abs_expect_sub_le hℓ hℓ' hs hs' hδ.le (min_le_left _ _) hnear
  rw [hcℓ, hcℓ', ← mul_sub, abs_mul, abs_of_pos hκ]
  calc κ * |Meas.expect ℓ' (fun x => x) - Meas.expect ℓ (fun x => x)|
        ≤ κ * (4 * (ε / (8 * κ))) :=
          mul_le_mul_of_nonneg_left (hb.trans (by
            have := min_le_right (1 / 2 : ℝ) (ε / (8 * κ))
            linarith)) hκ.le
    _ = ε / 2 := by field_simp; ring
    _ < ε := by linarith

end Levy

/-! ### The object: the capability read in time, 0 where an event is cut -/

section Object

variable {S : GameSig} {Γ X : Type}

/-- **the discount weight of a move at the rate `ω`**: `E[e^{−ω T}]` for the wait `T` of the
move, computed piece by piece (`WaitLaw.discount`, with the factor `e^{−ω d}` of a fixed
duration `d`).

* `S`, `X`: the signature and the states (implicit)
* `ω`: the rate
* `W`: the world model over ℝ
* `m`: the move

The result is a real number. -/
noncomputable def levelCEndWeight (ω : ℝ) (W : WorldModel S X ℝ) (m : Move S X) : ℝ :=
  WaitLaw.discount ω (expFactor ω) (W.hold m)

open Classical in
/-- **the capability read in time, 0 where a move inside an event lands**: at a state that is
the landing state of no move inside an event, the capability of the record (`HumanModel.cap`:
first-hit semantics, 0 at terminal states outside the goal) with the discount weight
`levelCEndWeight ω` of every move, which on the timed domains is `e^{−ω τ}` for the hitting time
`τ` (capability in time with `f = id`); at the landing state of a move inside an event, 0.  The
rule is the paper's family at the rate `ω` for the robot and the humans; no axiom here reads it.

* `ω`: the rate

The result is an object of the capability on the general layer over ℝ. -/
noncomputable def levelCEndGAC (ω : ℝ) : GACObject ℝ where
  rule := RuleFamily.paper (Discount.ofRate ω) (Discount.ofRate ω)
  val := fun {_ _ _ _} W H π h g x =>
    if ∃ m, W.IsMove m ∧ W.wp m.e m.y = false ∧ m.dst = x then 0
    else H.cap W.toEventGameForm (levelCEndWeight ω W) π h (fun _ _ => 0) g x

variable (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ)
  (h : S.M) (g : Γ)

/-- At a state where no move inside an event lands, the object is the capability for a listed
goal with the weight `levelCEndWeight ω`.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `ω`: the rate
* `Tg`: the target of the goal (implicit)
* `hmean`: the goal means the reach goal `Tg`
* `haims`: its one aim is itself
* `x`: the state (implicit)
* `hx`: no move inside an event lands at `x`

The result is `(levelCEndGAC ω).val W H π h g x = W.gac (levelCEndWeight ω W)
(H.aimed W.toEventGameForm π h g) Tg (fun _ => 0) x`. -/
theorem levelCEndGAC_val_eq (ω : ℝ) {Tg : X → Bool} (hmean : (H.goals h).meaning g = .reach Tg)
    (haims : (H.goals h).aims g = [g]) {x : X}
    (hx : ¬ ∃ m, W.IsMove m ∧ W.wp m.e m.y = false ∧ m.dst = x) :
    (levelCEndGAC ω).val W H π h g x =
      W.gac (levelCEndWeight ω W) (H.aimed W.toEventGameForm π h g) Tg (fun _ => 0) x := by
  simp only [levelCEndGAC, hx, ↓reduceIte, HumanModel.cap, hmean, haims,
    HumanModel.capability]

/-- At the landing state of a move inside an event, the object is 0.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `ω`: the rate
* `m`: the move (implicit)
* `hm`: `m` is a move
* `hwp`: it does not end an event

The result is `(levelCEndGAC ω).val W H π h g m.dst = 0`. -/
theorem levelCEndGAC_val_sub (ω : ℝ) {m : Move S X} (hm : W.IsMove m)
    (hwp : W.wp m.e m.y = false) : (levelCEndGAC ω).val W H π h g m.dst = 0 := by
  have hx : ∃ m', W.IsMove m' ∧ W.wp m'.e m'.y = false ∧ m'.dst = m.dst := ⟨m, hm, hwp, rfl⟩
  simp only [levelCEndGAC, hx, ↓reduceIte]

/-- At a start state, no move inside an event lands.

* `S`, `X`: the signature and the states (implicit)
* `W`: the world model over ℝ
* `start`: the start states (implicit)
* `hst`: the clause of the start states
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `¬ ∃ m, W.IsMove m ∧ W.wp m.e m.y = false ∧ m.dst = x`. -/
theorem levelCEnd_not_sub_of_start {start : X → Bool} (hst : W.toEventGameForm.StartStates start)
    {x : X} (hx : start x = true) : ¬ ∃ m, W.IsMove m ∧ W.wp m.e m.y = false ∧ m.dst = x := by
  rintro ⟨m, hm, hwp, rfl⟩
  rw [hst.sub_lands m hm hwp] at hx
  exact Bool.false_ne_true hx

/-- **(C2a) for the object, without time**: at a start state, for a listed goal under a policy,
the object is 0 exactly where the capability with the weight 1 is not positive, for a rate that
is not negative.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`
* `hWF`: the game form is well formed
* `start`: the start states (implicit)
* `hst`: the clause of the start states
* `Tg`: the target of the goal (implicit)
* `hmean`: the goal means the reach goal `Tg`
* `haims`: its one aim is itself
* `hσ`: the aimed policy is a policy at the draws
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `(levelCEndGAC ω).val W H π h g x = 0 ↔
¬ 0 < H.cap W.toEventGameForm (fun _ => 1) π h (fun _ _ => 0) g x`. -/
theorem levelCEndGAC_c2a {ω : ℝ} (hω : 0 ≤ ω) (hWF : W.toEventGameForm.WF) {start : X → Bool}
    (hst : W.toEventGameForm.StartStates start) {Tg : X → Bool}
    (hmean : (H.goals h).meaning g = .reach Tg) (haims : (H.goals h).aims g = [g])
    (hσ : (H.aimed W.toEventGameForm π h g).IsPolicyAtDraws W.toEventGameForm) {x : X}
    (hx : start x = true) :
    (levelCEndGAC ω).val W H π h g x = 0 ↔
      ¬ 0 < H.cap W.toEventGameForm (fun _ => 1) π h (fun _ _ => 0) g x := by
  rw [levelCEndGAC_val_eq W H π h g ω hmean haims (levelCEnd_not_sub_of_start W hst hx)]
  simp only [HumanModel.cap, hmean, haims, HumanModel.capability]
  have hw : ∀ m, W.IsMove m → 0 < levelCEndWeight ω W m := fun m hm =>
    levelCEnd_discount_pos hω (hWF.hold_wf m hm)
  obtain ⟨h0, hpos⟩ := W.levelCEnd_gac_pos_iff hWF hσ _ Tg hw x
  obtain ⟨-, hpos1⟩ := W.levelCEnd_gac_pos_iff hWF hσ (fun _ => 1) Tg (fun _ _ => one_pos) x
  rw [hpos1, ← hpos]
  exact ⟨fun h1 h2 => by rw [h1] at h2; exact lt_irrefl 0 h2,
    fun h1 => le_antisymm (not_lt.1 h1) h0⟩

end Object

/-! ### The object on a timed form -/

section Timed

variable {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ)
  (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ)

/-- On a timed form, the discount weight of a move is `e^{−ω (T m.dst − T m.src)}` if it ends an
event and 1 inside an event.

* `S`, `X`: the signature and the states (implicit)
* `W`: the world model over ℝ
* `ω`: the rate
* `T`: the time at the states (implicit)
* `htime`: a move that ends an event waits the fixed time from its source to its landing state
* `hsubh`: a move inside an event does not wait
* `m`: the move

The result is: for every move `m`, `levelCEndWeight ω W m` is
`if W.wp m.e m.y then expFactor ω (T m.dst - T m.src) else 1`. -/
theorem levelCEndWeight_eq (ω : ℝ) {T : X → ℝ}
    (htime : ∀ m, W.IsMove m → W.wp m.e m.y = true → W.hold m = WaitLaw.fixed (T m.dst - T m.src))
    (hsubh : ∀ m, W.IsMove m → W.wp m.e m.y = false → W.hold m = WaitLaw.none) :
    ∀ m, W.IsMove m → levelCEndWeight ω W m =
      if W.wp m.e m.y then expFactor ω (T m.dst - T m.src) else 1 := by
  intro m hm
  by_cases hwp : W.wp m.e m.y = true
  · simp only [levelCEndWeight, htime m hm hwp, hwp, ↓reduceIte, levelCEnd_discount_fixed]
  · have hwp' : W.wp m.e m.y = false := by simpa using hwp
    simp only [levelCEndWeight, hsubh m hm hwp', hwp', Bool.false_eq_true, ↓reduceIte,
      levelCEnd_discount_none]

/-- On a timed form, no move lowers the time.

* `S`, `X`: the signature and the states (implicit)
* `W`: the world model over ℝ
* `T`, `τ`: the time at the states and the event times (implicit)
* `hsubT`: a move inside an event keeps the time
* `hev`: the event times
* `m`: the move

The result is `∀ m, W.IsMove m → T m.src ≤ T m.dst`. -/
theorem levelCEnd_time_mono {T τ : X → ℝ}
    (hsubT : ∀ m, W.IsMove m → W.wp m.e m.y = false → T m.dst = T m.src)
    (hev : W.toEventGameForm.EventTimes T τ) : ∀ m, W.IsMove m → T m.src ≤ T m.dst := by
  intro m hm
  by_cases hwp : W.wp m.e m.y = true
  · rw [hev.land_time m hm hwp]
    exact hev.not_past m.src (m.e, m.y) hm.1
  · rw [hsubT m hm (by simpa using hwp)]

/-- **the object at a start state is the mean discount of the hitting time**, on a timed form,
for a listed goal under a policy.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `ω`: the rate
* `hWF`: the game form is well formed
* `start`: the start states (implicit)
* `hst`: the clause of the start states
* `T`: the time at the states (implicit)
* `htime`: a move that ends an event waits the fixed time from its source to its landing state
* `hsubh`: a move inside an event does not wait
* `hsubT`: a move inside an event keeps the time
* `Tg`: the target of the goal (implicit)
* `hmean`: the goal means the reach goal `Tg`
* `haims`: its one aim is itself
* `hσ`: the aimed policy is a policy at the draws
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `(levelCEndGAC ω).val W H π h g x` equal to the mean, under the law of the
histories from `x`, of `e^{−ω (T y − T x)}` for the first start state `y` in `Tg`, and 0 if there
is none. -/
theorem levelCEndGAC_hit (ω : ℝ) (hWF : W.toEventGameForm.WF) {start : X → Bool}
    (hst : W.toEventGameForm.StartStates start) {T : X → ℝ}
    (htime : ∀ m, W.IsMove m → W.wp m.e m.y = true → W.hold m = WaitLaw.fixed (T m.dst - T m.src))
    (hsubh : ∀ m, W.IsMove m → W.wp m.e m.y = false → W.hold m = WaitLaw.none)
    (hsubT : ∀ m, W.IsMove m → W.wp m.e m.y = false → T m.dst = T m.src) {Tg : X → Bool}
    (hmean : (H.goals h).meaning g = .reach Tg) (haims : (H.goals h).aims g = [g])
    (hσ : (H.aimed W.toEventGameForm π h g).IsPolicyAtDraws W.toEventGameForm) {x : X}
    (hx : start x = true) :
    (levelCEndGAC ω).val W H π h g x =
      (W.pathLawFrom (H.aimed W.toEventGameForm π h g) x).expect fun hist =>
        (((W.startSeq x hist).find? Tg).map fun y => expFactor ω (T y - T x)).getD 0 := by
  rw [levelCEndGAC_val_eq W H π h g ω hmean haims (levelCEnd_not_sub_of_start W hst hx)]
  exact W.levelCEnd_gac_eq_expect_hit hWF hσ ω T Tg _ (levelCEndWeight_eq W ω htime hsubh)
    hsubT x

/-- **the object lies in `[0, 1]`**, on a timed form, for a listed goal under a policy and a rate
that is not negative.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`
* `hWF`: the game form is well formed
* `T`, `τ`: the time at the states and the event times (implicit)
* `htime`: a move that ends an event waits the fixed time from its source to its landing state
* `hsubh`: a move inside an event does not wait
* `hsubT`: a move inside an event keeps the time
* `hev`: the event times
* `Tg`: the target of the goal (implicit)
* `hmean`: the goal means the reach goal `Tg`
* `haims`: its one aim is itself
* `hσ`: the aimed policy is a policy at the draws
* `u`: the state

The result is `0 ≤ (levelCEndGAC ω).val W H π h g u ∧ (levelCEndGAC ω).val W H π h g u ≤ 1`. -/
theorem levelCEndGAC_mem {ω : ℝ} (hω : 0 ≤ ω) (hWF : W.toEventGameForm.WF) {T τ : X → ℝ}
    (htime : ∀ m, W.IsMove m → W.wp m.e m.y = true → W.hold m = WaitLaw.fixed (T m.dst - T m.src))
    (hsubh : ∀ m, W.IsMove m → W.wp m.e m.y = false → W.hold m = WaitLaw.none)
    (hsubT : ∀ m, W.IsMove m → W.wp m.e m.y = false → T m.dst = T m.src)
    (hev : W.toEventGameForm.EventTimes T τ) {Tg : X → Bool}
    (hmean : (H.goals h).meaning g = .reach Tg) (haims : (H.goals h).aims g = [g])
    (hσ : (H.aimed W.toEventGameForm π h g).IsPolicyAtDraws W.toEventGameForm) (u : X) :
    0 ≤ (levelCEndGAC ω).val W H π h g u ∧ (levelCEndGAC ω).val W H π h g u ≤ 1 := by
  by_cases hu : ∃ m, W.IsMove m ∧ W.wp m.e m.y = false ∧ m.dst = u
  · obtain ⟨m, hm, hwp, rfl⟩ := hu
    rw [levelCEndGAC_val_sub W H π h g ω hm hwp]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [levelCEndGAC_val_eq W H π h g ω hmean haims hu]
    refine W.levelCEnd_gac_mem hWF hσ _ Tg (fun m hm => ?_) u
    rw [levelCEndWeight_eq W ω htime hsubh m hm]
    split_ifs
    · exact ⟨(expFactor_pos ω _).le,
        expFactor_le_one hω (sub_nonneg.2 (levelCEnd_time_mono W hsubT hev m hm))⟩
    · exact ⟨zero_le_one, le_rfl⟩

/-- **the step of the object through one event, read at the end of the event**, on a timed form:
at a start state outside the goal that is not terminal and whose draws all end at the time
`T x + d`, the object is `e^{−ω d}` times its mean at the state where the event ends.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `ω`: the rate
* `hWF`: the game form is well formed
* `start`: the start states (implicit)
* `hst`: the clause of the start states
* `T`, `τ`: the time at the states and the event times (implicit)
* `htime`: a move that ends an event waits the fixed time from its source to its landing state
* `hsubh`: a move inside an event does not wait
* `hsubT`: a move inside an event keeps the time
* `hev`: the event times
* `Tg`: the target of the goal (implicit)
* `hmean`: the goal means the reach goal `Tg`
* `haims`: its one aim is itself
* `hσ`: the aimed policy is a policy at the draws
* `x`: the state (implicit)
* `hx`: `x` is a start state
* `hTg`: `x` is outside the target
* `hnt`: `x` is not terminal
* `d`: the duration
* `hd`: every draw at `x` ends at the time `T x + d`

The result is `(levelCEndGAC ω).val W H π h g x = e^{−ω d} · E[(levelCEndGAC ω).val W H π h g
(W.eventEnd x hist)]` under the law of the histories from `x`. -/
theorem levelCEndGAC_step (ω : ℝ) (hWF : W.toEventGameForm.WF) {start : X → Bool}
    (hst : W.toEventGameForm.StartStates start) {T τ : X → ℝ}
    (htime : ∀ m, W.IsMove m → W.wp m.e m.y = true → W.hold m = WaitLaw.fixed (T m.dst - T m.src))
    (hsubh : ∀ m, W.IsMove m → W.wp m.e m.y = false → W.hold m = WaitLaw.none)
    (hsubT : ∀ m, W.IsMove m → W.wp m.e m.y = false → T m.dst = T m.src)
    (hev : W.toEventGameForm.EventTimes T τ) {Tg : X → Bool}
    (hmean : (H.goals h).meaning g = .reach Tg) (haims : (H.goals h).aims g = [g])
    (hσ : (H.aimed W.toEventGameForm π h g).IsPolicyAtDraws W.toEventGameForm) {x : X}
    (hx : start x = true) (hTg : Tg x = false) (hnt : W.isTerminal x = false) (d : ℝ)
    (hd : ∀ p, (W.pre x).Charges p → τ p.2 - T x = d) :
    (levelCEndGAC ω).val W H π h g x = expFactor ω d *
      (W.pathLawFrom (H.aimed W.toEventGameForm π h g) x).expect fun hist =>
        (levelCEndGAC ω).val W H π h g (W.eventEnd x hist) := by
  rw [levelCEndGAC_val_eq W H π h g ω hmean haims (levelCEnd_not_sub_of_start W hst hx)]
  simp only [EventGameForm.gac, hTg, Bool.false_eq_true, ↓reduceIte]
  refine W.levelCEnd_gacBelow_step hWF hσ ω T τ Tg _ _ d (levelCEndWeight_eq W ω htime hsubh)
    hsubT hev.land_time hev.keep (fun m hm hwp => ?_) (fun m hm hwp _ =>
      levelCEndGAC_val_sub W H π h g ω hm hwp) _ x le_rfl
    (fun ht => absurd ht (by simp [hnt])) hd
  exact levelCEndGAC_val_eq W H π h g ω hmean haims
    (levelCEnd_not_sub_of_start W hst (hst.wp_lands m hm hwp))

/-- The discount of a time that is not negative is at most 1, equal to 1 at the time 0 and below
1 at other times, for a positive rate; 0 for no time.

* `ω`: the rate (implicit)
* `hω`: `0 < ω`
* `o`: the time, or none (implicit)
* `ho`: the time is not negative

The result is: `φ o ≤ 1`, `φ o = 1` if `o = some 0`, and `φ o < 1` otherwise, for
`φ o = (o.map (expFactor ω)).getD 0`. -/
theorem levelCEnd_discount_time {ω : ℝ} (hω : 0 < ω) {o : Option ℝ}
    (ho : ∀ k, o = some k → 0 ≤ k) :
    (o.map (expFactor ω)).getD 0 ≤ 1 ∧ (o = some 0 → (o.map (expFactor ω)).getD 0 = 1) ∧
      (o ≠ some 0 → (o.map (expFactor ω)).getD 0 < 1) := by
  cases o with
  | none => simp
  | some k =>
    have hk := ho k rfl
    simp only [Option.map_some, Option.getD_some, ne_eq, Option.some.injEq]
    refine ⟨expFactor_le_one hω.le hk, fun h0 => by rw [h0, expFactor_zero], fun h0 => ?_⟩
    have hk' : 0 < k := lt_of_le_of_ne hk (Ne.symm h0)
    unfold expFactor
    exact Real.exp_lt_one_iff.2 (by nlinarith)

/-- On a timed form, the hitting time along a charged history is not negative.

* `S`, `X`: the signature and the states (implicit)
* `W`: the world model over ℝ
* `T`, `τ`: the time at the states and the event times (implicit)
* `hsubT`: a move inside an event keeps the time
* `hev`: the event times
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws
* `Tg`: the target
* `x`: the state
* `hist`: the history (implicit)
* `hc`: the law of the histories from `x` charges `hist`
* `k`: the time

The result is: if `((W.startSeq x hist).find? Tg).map (fun y => T y − T x) = some k`, then
`0 ≤ k`. -/
theorem levelCEnd_hitTime_nonneg {T τ : X → ℝ}
    (hsubT : ∀ m, W.IsMove m → W.wp m.e m.y = false → T m.dst = T m.src)
    (hev : W.toEventGameForm.EventTimes T τ) {σ : StatePolicy S X ℝ}
    (hσ : σ.IsPolicyAtDraws W.toEventGameForm) (Tg : X → Bool) (x : X)
    {hist : List (Move S X)} (hc : (W.pathLawFrom σ x).Charges hist) (k : ℝ) :
    ((W.startSeq x hist).find? Tg).map (fun y => T y - T x) = some k → 0 ≤ k := by
  intro hk
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hk
  have hmem := List.mem_of_find?_eq_some hy
  simp only [EventGameForm.startSeq, List.mem_cons, List.mem_map, List.mem_filter] at hmem
  rcases hmem with rfl | ⟨m, ⟨hm, -⟩, rfl⟩
  · simp
  · exact sub_nonneg.2 (W.levelCEnd_time_le T (levelCEnd_time_mono W hsubT hev)
      (W.pathLaw_sound hσ.onMenu _ x hist hc).1 m hm)

/-- **(C3-t) for the object**, on a timed form: at a start state, 1 where every charged history
hits the goal at the present time, below 1 where some does not, for a positive rate.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `ω`: the rate (implicit)
* `hω`: `0 < ω`
* `hWF`: the game form is well formed
* `start`: the start states (implicit)
* `hst`: the clause of the start states
* `T`, `τ`: the time at the states and the event times (implicit)
* `htime`: a move that ends an event waits the fixed time from its source to its landing state
* `hsubh`: a move inside an event does not wait
* `hsubT`: a move inside an event keeps the time
* `hev`: the event times
* `Tg`: the target of the goal (implicit)
* `hmean`: the goal means the reach goal `Tg`
* `haims`: its one aim is itself
* `hσ`: the aimed policy is a policy at the draws
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is: with `E hist = ((W.startSeq x hist).find? Tg).map (fun y => T y − T x)`, the
object at `x` is 1 if `E hist = some 0` for every charged history, and below 1 if some charged
history has `E hist ≠ some 0`. -/
theorem levelCEndGAC_c3t {ω : ℝ} (hω : 0 < ω) (hWF : W.toEventGameForm.WF) {start : X → Bool}
    (hst : W.toEventGameForm.StartStates start) {T τ : X → ℝ}
    (htime : ∀ m, W.IsMove m → W.wp m.e m.y = true → W.hold m = WaitLaw.fixed (T m.dst - T m.src))
    (hsubh : ∀ m, W.IsMove m → W.wp m.e m.y = false → W.hold m = WaitLaw.none)
    (hsubT : ∀ m, W.IsMove m → W.wp m.e m.y = false → T m.dst = T m.src)
    (hev : W.toEventGameForm.EventTimes T τ) {Tg : X → Bool}
    (hmean : (H.goals h).meaning g = .reach Tg) (haims : (H.goals h).aims g = [g])
    (hσ : (H.aimed W.toEventGameForm π h g).IsPolicyAtDraws W.toEventGameForm) {x : X}
    (hx : start x = true) :
    ((∀ hist, (W.pathLawFrom (H.aimed W.toEventGameForm π h g) x).Charges hist →
        ((W.startSeq x hist).find? Tg).map (fun y => T y - T x) = some 0) →
      (levelCEndGAC ω).val W H π h g x = 1) ∧
    ((∃ hist, (W.pathLawFrom (H.aimed W.toEventGameForm π h g) x).Charges hist ∧
        ((W.startSeq x hist).find? Tg).map (fun y => T y - T x) ≠ some 0) →
      (levelCEndGAC ω).val W H π h g x < 1) := by
  rw [levelCEndGAC_hit W H π h g ω hWF hst htime hsubh hsubT hmean haims hσ hx]
  have hP := W.pathLaw_isProb hWF _ hσ (W.rank x) x
  have hφ : ∀ hist, (W.pathLawFrom (H.aimed W.toEventGameForm π h g) x).Charges hist →
      let o := ((W.startSeq x hist).find? Tg).map (fun y => T y - T x)
      (((W.startSeq x hist).find? Tg).map fun y => expFactor ω (T y - T x)).getD 0 =
        (o.map (expFactor ω)).getD 0 ∧ ∀ k, o = some k → 0 ≤ k := by
    intro hist hc
    exact ⟨by simp [Option.map_map, Function.comp_def],
      levelCEnd_hitTime_nonneg W hsubT hev hσ Tg x hc⟩
  refine ⟨fun hall => levelCEnd_expect_eq_one hP fun hist hc => ?_, fun ⟨hist, hc, hne⟩ => ?_⟩
  · rw [(hφ hist hc).1]
    exact (levelCEnd_discount_time hω (hφ hist hc).2).2.1 (hall hist hc)
  · refine (levelCEnd_expect_le_one hP fun hist hc => ?_).2 ⟨hist, hc, ?_⟩
    · rw [(hφ hist hc).1]
      exact (levelCEnd_discount_time hω (hφ hist hc).2).1
    · rw [(hφ hist hc).1]
      exact (levelCEnd_discount_time hω (hφ hist hc).2).2.2 hne

end Timed

/-! ### The Tick domain -/

namespace TickSit

/-- In an admissible situation, a goal of a counted human is the listed reach goal of its target
with itself as its one aim, and the policy aimed at it is a policy at the draws.

* `σ`: the situation over ℝ (implicit)
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: a state, at which `h` is relevant

The result is the conjunction of the three facts. -/
theorem levelCEnd_goal {σ : TickSit ℝ} (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ} (hg : σ.IsGoal h g)
    (x : σ.X) :
    (σ.H.goals h).meaning g = .reach (σ.target h g) ∧ (σ.H.goals h).aims g = [g] ∧
      (σ.H.aimed σ.W.toEventGameForm σ.π h g).IsPolicyAtDraws σ.W.toEventGameForm := by
  obtain ⟨goals, target, volume, hL⟩ := hA.1.listed h hg.1
  have hm : (σ.H.goals h).meaning g = .reach (target g) := by rw [hL]; rfl
  have ha : (σ.H.goals h).aims g = [g] := by rw [hL]; rfl
  refine ⟨by simp only [TickSit.target, hm, Meaning.reachTarget], ha, ?_⟩
  exact HumanModel.aimed_isPolicy hA.1.dataWF.1 hA.2.1 (x := x)
    (by rw [hA.1.relevant_eq x]; exact hg.1) hg.2 (by rw [ha]; exact List.mem_singleton_self g)

/-- **the object at a start state is the mean discount of the hitting time**, in an admissible
situation of the Tick domain, for a goal of a counted human.

* `σ`: the situation over ℝ
* `ω`: the rate
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `σ.capv (levelCEndGAC ω) h g x = E[φ]` under `σ.hitTimeLaw h g x`, with
`φ (some k) = e^{−ω k}` and `φ none = 0`. -/
theorem levelCEnd_capv_hitTime (σ : TickSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {x : σ.X} (hx : σ.start x = true) :
    σ.capv (levelCEndGAC ω) h g x =
      (σ.hitTimeLaw h g x).expect fun o => (o.map fun k : ℤ => expFactor ω k).getD 0 := by
  obtain ⟨hm, ha, hσ⟩ := levelCEnd_goal hA hg x
  rw [capv, levelCEndGAC_hit σ.W σ.H σ.π h g ω hA.1.gameWF hA.1.starts (T := fun x => (σ.t x : ℝ))
    (fun m hm hwp => (hA.1.time m hm).1 hwp) hA.1.sub (fun m hm hwp => (hA.1.time m hm).2 hwp)
    hm ha hσ hx, hitTimeLaw, FinDist.expect_map]
  refine FinDist.expect_congr _ _ _ fun hist _ _ => ?_
  simp [EventGameForm.hitTime, Option.map_map, Function.comp_def]

/-- The hitting time in the real numbers is the image of the hitting time.

* `σ`: the situation over ℝ
* `h`: the human
* `g`: the goal
* `x`: the state
* `hist`: the history

The result is that `((σ.W.startSeq x hist).find? (σ.target h g)).map (fun y => t y − t x)`, in
the real numbers, is the image of `σ.W.hitTime σ.t (σ.target h g) x hist` under the cast. -/
theorem levelCEnd_hitTime_cast (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) :
    ((σ.W.startSeq x hist).find? (σ.target h g)).map (fun y => (σ.t y : ℝ) - (σ.t x : ℝ)) =
      (σ.W.hitTime σ.t (σ.target h g) x hist).map fun k : ℤ => (k : ℝ) := by
  simp [EventGameForm.hitTime, Option.map_map, Function.comp_def]

end TickSit

/-- **(C1c) on the Tick domain** for the object, at every rate: it reads the law of the hitting
time only.

* `ω`: the rate

The result is `AxiomC1cTick (levelCEndGAC ω)`. -/
theorem levelCEndGAC_axiomC1cTick (ω : ℝ) : AxiomC1cTick (levelCEndGAC ω) := by
  intro σ₁ h₁ g₁ x₁ σ₂ h₂ g₂ x₂ hA₁ hA₂ hg₁ hg₂ hs₁ hs₂ hL
  rw [σ₁.levelCEnd_capv_hitTime ω hA₁ hg₁ hs₁, σ₂.levelCEnd_capv_hitTime ω hA₂ hg₂ hs₂,
    ← FinDist.expect_toFinsupp, hL, FinDist.expect_toFinsupp]

/-- **(C2a) on the Tick domain** for the object, at a rate that is not negative.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`

The result is `AxiomC2aTick (levelCEndGAC ω)`. -/
theorem levelCEndGAC_axiomC2aTick {ω : ℝ} (hω : 0 ≤ ω) : AxiomC2aTick (levelCEndGAC ω) := by
  intro σ h g x hA hg hx
  obtain ⟨hm, ha, hσ⟩ := TickSit.levelCEnd_goal hA hg x
  exact levelCEndGAC_c2a σ.W σ.H σ.π h g hω hA.1.gameWF hA.1.starts hm ha hσ hx

/-- **(C3-t) on the Tick domain** for the object, at a positive rate.

* `ω`: the rate (implicit)
* `hω`: `0 < ω`

The result is `AxiomC3t (levelCEndGAC ω)`. -/
theorem levelCEndGAC_axiomC3t {ω : ℝ} (hω : 0 < ω) : AxiomC3t (levelCEndGAC ω) := by
  intro σ h g x hA hg hx
  obtain ⟨hm, ha, hσ⟩ := TickSit.levelCEnd_goal hA hg x
  have h3 := levelCEndGAC_c3t σ.W σ.H σ.π h g hω hA.1.gameWF hA.1.starts
    (T := fun x => (σ.t x : ℝ)) (fun m hm hwp => (hA.1.time m hm).1 hwp) hA.1.sub
    (fun m hm hwp => (hA.1.time m hm).2 hwp) hA.1.events hm ha hσ hx
  refine ⟨fun hN => h3.1 fun hist hc => ?_, fun hN => h3.2 ?_⟩
  · rw [σ.levelCEnd_hitTime_cast h g x hist,
      hN _ (FinDist.charges_map_iff.2 ⟨hist, hc, rfl⟩)]
    simp
  · obtain ⟨o, ho, hne⟩ : ∃ o, (σ.hitTimeLaw h g x).Charges o ∧ o ≠ some 0 := by
      by_contra hc
      exact hN fun o ho => by
        by_contra hne
        exact hc ⟨o, ho, hne⟩
    obtain ⟨hist, hc, rfl⟩ := FinDist.charges_map_iff.1 ho
    refine ⟨hist, hc, fun h0 => hne ?_⟩
    rw [σ.levelCEnd_hitTime_cast h g x hist] at h0
    obtain ⟨k, hk, hk0⟩ := Option.map_eq_some_iff.1 h0
    rw [hk, show k = 0 by exact_mod_cast hk0]

/-- **every realised step of the object read at the end of the event, on the Tick domain**, has
the capability `e^{−ω d}` times the mean of its law, a probability on `[0, 1]`, for a rate that
is not negative.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`
* `d`: the duration (implicit)
* `ℓ`: the law of the next capability (implicit)
* `c`: the capability (implicit)
* `hS`: the step `(d, ℓ, c)` is realised

The result is `c = e^{−ω d} E_ℓ[x]`, `ℓ` is a probability, and its support lies in `[0, 1]`. -/
theorem levelCEndGAC_tickStepEnd {ω : ℝ} (hω : 0 ≤ ω) {d : ℤ} {ℓ : Meas ℝ ℝ} {c : ℝ}
    (hS : TickGACStepEnd (levelCEndGAC ω) d ℓ c) :
    c = expFactor ω d * Meas.expect ℓ (fun x => x) ∧ Meas.IsProb ℓ ∧
      ∀ x ∈ ℓ.support, 0 ≤ x ∧ x ≤ 1 := by
  obtain ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, rfl, rfl⟩ := hS
  obtain ⟨hm, ha, hσ⟩ := TickSit.levelCEnd_goal hA hg x
  have hmem := levelCEndGAC_mem σ.W σ.H σ.π h g hω hA.1.gameWF (T := fun x => (σ.t x : ℝ))
    (fun m hm hwp => (hA.1.time m hm).1 hwp) hA.1.sub (fun m hm hwp => (hA.1.time m hm).2 hwp)
    hA.1.events hm ha hσ
  refine ⟨?_, ((((σ.W.pathLaw_isProb hA.1.gameWF _ hσ _ x).map _).map _).toFinsupp), ?_⟩
  · rw [TickSit.capv, levelCEndGAC_step σ.W σ.H σ.π h g ω hA.1.gameWF hA.1.starts
      (T := fun x => (σ.t x : ℝ)) (fun m hm hwp => (hA.1.time m hm).1 hwp) hA.1.sub
      (fun m hm hwp => (hA.1.time m hm).2 hwp) hA.1.events hm ha hσ hs hTg hnt d
      fun p hp => by exact_mod_cast hd p hp,
      valueLaw, FinDist.expect_toFinsupp, TickSit.nextLawEnd, FinDist.expect_map,
      FinDist.expect_map]
    rfl
  · intro v hv
    obtain ⟨y, -, rfl⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hv)
    exact hmem y

/-- **(C4-t) read at the end of the event, on the Tick domain**, for the object at a rate that
is not negative.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`

The result is `AxiomC4tEnd (levelCEndGAC ω)`. -/
theorem levelCEndGAC_axiomC4tEnd {ω : ℝ} (hω : 0 ≤ ω) : AxiomC4tEnd (levelCEndGAC ω) :=
  fun _ _ _ _ hc hc' =>
    (levelCEndGAC_tickStepEnd hω hc).1.trans (levelCEndGAC_tickStepEnd hω hc').1.symm

/-- **(C5a) read at the end of the event, on the Tick domain**, for the object at a rate that is
not negative.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`

The result is `AxiomC5aTickEnd (levelCEndGAC ω)`. -/
theorem levelCEndGAC_axiomC5aTickEnd {ω : ℝ} (hω : 0 ≤ ω) : AxiomC5aTickEnd (levelCEndGAC ω) :=
  fun d => ⟨levelCEnd_raises (expFactor_pos ω d) fun _ _ hc => (levelCEndGAC_tickStepEnd hω hc).1,
    levelCEnd_cont (expFactor_pos ω d) fun _ _ hc => levelCEndGAC_tickStepEnd hω hc⟩

/-- **The repaired set of level C on the Tick domain is met**: some capability object meets
(C1c), (C2a), (C3-t), and (C4-t) and (C5a) read at the end of the event; with the old reading
of the next start state no object meets (C1c), (C2a) and (C5a) (`not_axiomsC1cC2aC5aTick`).  The
witness is `levelCEndGAC 1`.

The result is `∃ C, AxiomC1cTick C ∧ AxiomC2aTick C ∧ AxiomC3t C ∧ AxiomC4tEnd C ∧
AxiomC5aTickEnd C`. -/
theorem exists_axiomsC1cC2aC3tC4tC5aEnd_Tick :
    ∃ C : GACObject ℝ, AxiomC1cTick C ∧ AxiomC2aTick C ∧ AxiomC3t C ∧ AxiomC4tEnd C ∧
      AxiomC5aTickEnd C :=
  ⟨levelCEndGAC 1, levelCEndGAC_axiomC1cTick 1, levelCEndGAC_axiomC2aTick zero_le_one,
    levelCEndGAC_axiomC3t one_pos, levelCEndGAC_axiomC4tEnd zero_le_one,
    levelCEndGAC_axiomC5aTickEnd zero_le_one⟩

/-! ### The SemiMarkov domain and its timed part -/

namespace SemiMarkovSit

/-- In an admissible situation of the SemiMarkov domain, with weak coverage at `wc`, a goal of a
counted human is the listed reach goal of its target with itself as its one aim, and the policy
aimed at it is a policy at the draws.

* `σ`: the situation over ℝ (implicit)
* `wc`: the states of weak coverage (implicit)
* `hA`: `σ` is admissible with weak coverage at `wc`
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: a state, at which `h` is relevant

The result is the conjunction of the three facts. -/
theorem levelCEnd_goal {σ : SemiMarkovSit ℝ} {wc : σ.X → Bool} (hA : σ.AdmAt wc) {h : σ.S.M}
    {g : σ.Γ} (hg : σ.IsGoal h g) (x : σ.X) :
    (σ.H.goals h).meaning g = .reach (σ.target h g) ∧ (σ.H.goals h).aims g = [g] ∧
      (σ.H.aimed σ.W.toEventGameForm σ.π h g).IsPolicyAtDraws σ.W.toEventGameForm := by
  obtain ⟨goals, target, volume, hL⟩ := hA.1.listed h hg.1
  have hm : (σ.H.goals h).meaning g = .reach (target g) := by rw [hL]; rfl
  have ha : (σ.H.goals h).aims g = [g] := by rw [hL]; rfl
  refine ⟨by simp only [SemiMarkovSit.target, hm, Meaning.reachTarget], ha, ?_⟩
  exact HumanModel.aimed_isPolicy hA.1.dataWF.1 hA.2.1 (x := x)
    (by rw [hA.1.relevant_eq x]; exact hg.1) hg.2 (by rw [ha]; exact List.mem_singleton_self g)

end SemiMarkovSit

namespace TimedSit

/-- **the object at a start state is the mean discount of the hitting time**, in an admissible
timed situation, for a goal of a counted human.

* `σ`: the timed situation over ℝ
* `ω`: the rate
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `σ.capv (levelCEndGAC ω) h g x = E[φ]` under `σ.hitTimeLaw h g x`, with
`φ (some k) = e^{−ω k}` and `φ none = 0`. -/
theorem levelCEnd_capv_hitTime (σ : TimedSit ℝ) (ω : ℝ) (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {x : σ.X} (hx : σ.start x = true) :
    σ.capv (levelCEndGAC ω) h g x =
      (σ.hitTimeLaw h g x).expect fun o => (o.map (expFactor ω)).getD 0 := by
  obtain ⟨hm, ha, hσ⟩ := SemiMarkovSit.levelCEnd_goal hA.1 hg x
  rw [SemiMarkovSit.capv, levelCEndGAC_hit σ.W σ.H σ.π h g ω hA.1.1.gameWF hA.1.1.starts
    (fun m hm hwp => (hA.2.time m hm).1 hwp) hA.1.1.sub (fun m hm hwp => (hA.2.time m hm).2 hwp)
    hm ha hσ hx, hitTimeLaw, FinDist.expect_map]
  refine FinDist.expect_congr _ _ _ fun hist _ _ => ?_
  simp [EventGameForm.hitTimeIn, Option.map_map, Function.comp_def]

end TimedSit

/-- **(C1c) on the timed part** for the object, at every rate: it reads the law of the hitting
time only.

* `ω`: the rate

The result is `AxiomC1cSM (levelCEndGAC ω)`. -/
theorem levelCEndGAC_axiomC1cSM (ω : ℝ) : AxiomC1cSM (levelCEndGAC ω) := by
  intro σ₁ h₁ g₁ x₁ σ₂ h₂ g₂ x₂ hA₁ hA₂ hg₁ hg₂ hs₁ hs₂ hL
  rw [σ₁.levelCEnd_capv_hitTime ω hA₁ hg₁ hs₁, σ₂.levelCEnd_capv_hitTime ω hA₂ hg₂ hs₂,
    ← FinDist.expect_toFinsupp, hL, FinDist.expect_toFinsupp]

/-- **(C2a) on the SemiMarkov domain** for the object, at a rate that is not negative; no time
is read.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`

The result is `AxiomC2aSM (levelCEndGAC ω)`. -/
theorem levelCEndGAC_axiomC2aSM {ω : ℝ} (hω : 0 ≤ ω) : AxiomC2aSM (levelCEndGAC ω) := by
  intro σ h g x hA hg hx
  obtain ⟨hm, ha, hσ⟩ := SemiMarkovSit.levelCEnd_goal hA hg x
  exact levelCEndGAC_c2a σ.W σ.H σ.π h g hω hA.1.gameWF hA.1.starts hm ha hσ hx

/-- **(C3-t) on the timed part** for the object, at a positive rate.

* `ω`: the rate (implicit)
* `hω`: `0 < ω`

The result is `AxiomC3tSM (levelCEndGAC ω)`. -/
theorem levelCEndGAC_axiomC3tSM {ω : ℝ} (hω : 0 < ω) : AxiomC3tSM (levelCEndGAC ω) := by
  intro σ h g x hA hg hx
  obtain ⟨hm, ha, hσ⟩ := SemiMarkovSit.levelCEnd_goal hA.1 hg x
  have h3 := levelCEndGAC_c3t σ.W σ.H σ.π h g hω hA.1.1.gameWF hA.1.1.starts
    (fun m hm hwp => (hA.2.time m hm).1 hwp) hA.1.1.sub (fun m hm hwp => (hA.2.time m hm).2 hwp)
    hA.2.events hm ha hσ hx
  refine ⟨fun hN => h3.1 fun hist hc => hN _ (FinDist.charges_map_iff.2 ⟨hist, hc, rfl⟩),
    fun hN => h3.2 ?_⟩
  obtain ⟨o, ho, hne⟩ : ∃ o, (σ.hitTimeLaw h g x).Charges o ∧ o ≠ some 0 := by
    by_contra hc
    exact hN fun o ho => by
      by_contra hne
      exact hc ⟨o, ho, hne⟩
  obtain ⟨hist, hc, rfl⟩ := FinDist.charges_map_iff.1 ho
  exact ⟨hist, hc, hne⟩

/-- **every realised step of the object read at the end of the event, on the timed part**, has
the capability `e^{−ω d}` times the mean of its law, a probability on `[0, 1]`, for a rate that
is not negative.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`
* `d`: the duration (implicit)
* `ℓ`: the law of the next capability (implicit)
* `c`: the capability (implicit)
* `hS`: the step `(d, ℓ, c)` is realised

The result is `c = e^{−ω d} E_ℓ[x]`, `ℓ` is a probability, and its support lies in `[0, 1]`. -/
theorem levelCEndGAC_smStepEnd {ω : ℝ} (hω : 0 ≤ ω) {d : ℝ} {ℓ : Meas ℝ ℝ} {c : ℝ}
    (hS : SMGACStepEnd (levelCEndGAC ω) d ℓ c) :
    c = expFactor ω d * Meas.expect ℓ (fun x => x) ∧ Meas.IsProb ℓ ∧
      ∀ x ∈ ℓ.support, 0 ≤ x ∧ x ≤ 1 := by
  obtain ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, rfl, rfl⟩ := hS
  obtain ⟨hm, ha, hσ⟩ := SemiMarkovSit.levelCEnd_goal hA.1 hg x
  have hmem := levelCEndGAC_mem σ.W σ.H σ.π h g hω hA.1.1.gameWF
    (fun m hm hwp => (hA.2.time m hm).1 hwp) hA.1.1.sub (fun m hm hwp => (hA.2.time m hm).2 hwp)
    hA.2.events hm ha hσ
  refine ⟨?_, ((((σ.W.pathLaw_isProb hA.1.1.gameWF _ hσ _ x).map _).map _).toFinsupp), ?_⟩
  · rw [SemiMarkovSit.capv, levelCEndGAC_step σ.W σ.H σ.π h g ω hA.1.1.gameWF hA.1.1.starts
      (fun m hm hwp => (hA.2.time m hm).1 hwp) hA.1.1.sub
      (fun m hm hwp => (hA.2.time m hm).2 hwp) hA.2.events hm ha hσ hs hTg hnt d hd,
      valueLaw, FinDist.expect_toFinsupp, TimedSit.nextLawEnd, FinDist.expect_map,
      FinDist.expect_map]
    rfl
  · intro v hv
    obtain ⟨y, -, rfl⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hv)
    exact hmem y

/-- **(C4-t) read at the end of the event, on the timed part**, for the object at a rate that is
not negative.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`

The result is `AxiomC4tSMEnd (levelCEndGAC ω)`. -/
theorem levelCEndGAC_axiomC4tSMEnd {ω : ℝ} (hω : 0 ≤ ω) : AxiomC4tSMEnd (levelCEndGAC ω) :=
  fun _ _ _ _ hc hc' =>
    (levelCEndGAC_smStepEnd hω hc).1.trans (levelCEndGAC_smStepEnd hω hc').1.symm

/-- **(C5a) read at the end of the event, on the timed part**, for the object at a rate that is
not negative.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`

The result is `AxiomC5aSMEnd (levelCEndGAC ω)`. -/
theorem levelCEndGAC_axiomC5aSMEnd {ω : ℝ} (hω : 0 ≤ ω) : AxiomC5aSMEnd (levelCEndGAC ω) :=
  fun d => ⟨levelCEnd_raises (expFactor_pos ω d) fun _ _ hc => (levelCEndGAC_smStepEnd hω hc).1,
    levelCEnd_cont (expFactor_pos ω d) fun _ _ hc => levelCEndGAC_smStepEnd hω hc⟩

/-- **The repaired set of level C on the SemiMarkov domain is met**: some capability object
meets (C1c), (C2a), (C3-t), and (C4-t) and (C5a) read at the end of the event; with the old
reading of the next start state no object meets (C1c), (C2a) and (C5a)
(`not_axiomsC1cC2aC5aSM`).  The witness is `levelCEndGAC 1`.

The result is `∃ C, AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧
AxiomC5aSMEnd C`. -/
theorem exists_axiomsC1cC2aC3tC4tC5aEnd_SM :
    ∃ C : GACObject ℝ, AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧
      AxiomC5aSMEnd C :=
  ⟨levelCEndGAC 1, levelCEndGAC_axiomC1cSM 1, levelCEndGAC_axiomC2aSM zero_le_one,
    levelCEndGAC_axiomC3tSM one_pos, levelCEndGAC_axiomC4tSMEnd zero_le_one,
    levelCEndGAC_axiomC5aSMEnd zero_le_one⟩

/-! ### The witness has the forms (M4) and (S4) -/

/-- **The witness has the form of (M4)** on the Tick domain: `levelCEndGAC 1` is `E a^τ` for the
hitting time `τ`, with `f = id` and `a = e^{−1}`, so it does not refute the first theorem of the
level C read at the end of the event.

It has no parameters; the result is `TickGACForm (levelCEndGAC 1)`. -/
theorem levelCEndGAC_tickGACForm : TickGACForm (levelCEndGAC 1) := by
  refine ⟨id, Real.exp (-1), continuousOn_id, strictMonoOn_id, rfl, rfl, Real.exp_pos _,
    Real.exp_lt_one_iff.2 (by norm_num), fun σ h g x hA hg hx => ?_⟩
  obtain ⟨hm, ha, hσ⟩ := TickSit.levelCEnd_goal hA hg x
  rw [id, σ.levelCEnd_capv_hitTime 1 hA hg hx]
  refine FinDist.expect_congr _ _ _ fun o ho ho0 => ?_
  obtain ⟨hist, hc, hhist⟩ := FinDist.charges_map_iff.1 (⟨o.2, ho, ho0⟩ :
    (σ.hitTimeLaw h g x).Charges o.1)
  rcases ho1 : o.1 with _ | k
  · rfl
  · have hk : 0 ≤ (k : ℝ) := levelCEnd_hitTime_nonneg σ.W (T := fun x => (σ.t x : ℝ))
      (fun m hm hwp => (hA.1.time m hm).2 hwp) hA.1.events hσ (σ.target h g) x hc k
      (by rw [σ.levelCEnd_hitTime_cast h g x hist, hhist, ho1]; rfl)
    have hk' : (0 : ℤ) ≤ k := by exact_mod_cast hk
    simp only [Option.map_some, Option.getD_some, expFactor, one_mul, ← Real.exp_nat_mul]
    congr 1
    rw [show ((k.toNat : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg hk']
    ring

/-- **The witness has the form of (S4)** on the timed part: `levelCEndGAC 1` is `E a^τ` for the
hitting time `τ`, with `f = id` and `a = e^{−1}`, so it does not refute the first theorem of the
level C read at the end of the event.

It has no parameters; the result is `SMGACForm (levelCEndGAC 1)`. -/
theorem levelCEndGAC_smGACForm : SMGACForm (levelCEndGAC 1) := by
  refine ⟨id, Real.exp (-1), continuousOn_id, strictMonoOn_id, rfl, rfl, Real.exp_pos _,
    Real.exp_lt_one_iff.2 (by norm_num), fun σ h g x hA hg hx => ?_⟩
  rw [id, σ.levelCEnd_capv_hitTime 1 hA hg hx]
  refine FinDist.expect_congr _ _ _ fun o _ _ => ?_
  rcases o.1 with _ | k
  · rfl
  · simp only [Option.map_some, Option.getD_some, expFactor, one_mul]
    rw [show (Real.exp (-1)).rpow k = Real.exp (-1) ^ k from rfl, ← Real.exp_mul]
    ring_nf

end SafeAgents
