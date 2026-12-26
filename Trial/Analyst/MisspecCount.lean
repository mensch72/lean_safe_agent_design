import Trial.Analyst.Misspec

/-!
# Trial: the misspecification bound with a horizon, with discounting, and for the power count

The forms of the bound `InterpMap.Comparable.gac_error_le` that the plan's task 8.2 asks for.

* `InterpMap.Comparable.gac_error_le_horizon`: at most `n q ε` with `n` events to go;
  `.gac_error_le_disc`: at most `q ε / (1 - q)` with discounting, whatever the horizon.
* `.gac_error_le_move`: the tolerance `ε = ε₁ + ε₂` from the numbers per state
  (`InterpMap.misPre`) and per state and move (`InterpMap.misLand`).
* `.gac_error_le_integrand`: the variant for the integrand at hand.  A tolerance `η` for one
  integrand only, the model's own value after one move, gives the bound `η ∑_{i<n} q^i`.
* `.capCount_error_le`, `.capCount_error_le_mul`: the power count of `N` goals with the exponent
  `ζ` is wrong by at most `N (1 - (1 - b)^ζ) ≤ N ζ b`, for the bound `b` of the capabilities.
-/

namespace SafeAgents

/-- two sums over a list whose terms differ by at most `c`

* `Γ`: the goal labels (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `h`: `∀ (i : Γ), |f i - g i| ≤ c`
* `K`: the scalars, a linearly ordered field; `Γ`: the labels
* `f`, `g`: the two families of terms
* `c`: the bound, with `h`: `|f i - g i| ≤ c` for every label
* `l`: the list of labels

The result is that the two sums differ by at most `l.length * c`. -/
theorem abs_sum_map_sub_le {K Γ : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {f g : Γ → K} {c : K} (h : ∀ i, |f i - g i| ≤ c) (l : List Γ) :
    |(l.map f).sum - (l.map g).sum| ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have e : ((i :: l).map f).sum - ((i :: l).map g).sum
        = (f i - g i) + ((l.map f).sum - (l.map g).sum) := by
      simp only [List.map_cons, List.sum_cons]
      ring
    rw [e, List.length_cons, Nat.cast_succ]
    linarith [abs_add_le (f i - g i) ((l.map f).sum - (l.map g).sum), h i]

namespace InterpMap.Comparable

variable {S S' : GameSig} {X X' K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D] {φ : InterpMap S S' X X'} {G : EventGameForm S X K D} {σ : StatePolicy S X K}
  {w : Move S X → K} {G' : EventGameForm S' X' K D} {σ' : StatePolicy S' X' K}
  {w' : Move S' X' → K} {q : K}

/-- **the bound with a horizon**: the error of a capability is at most `n q ε`, where `n` is the
rank of the state, a bound on the number of further events.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `φ`: the interpretation map (implicit)
* `G`: the game form (implicit)
* `σ`: the policy (implicit)
* `w`: a number for each move (implicit)
* `G'`: the second game form (implicit)
* `σ'`: the policy in the second game form (implicit)
* `w'`: a number for each move of the second game form (implicit)
* `q`: a number (implicit)
* `hε0`, `hε1`, `hcont`: `0 ≤ ε`; `ε ≤ 1`; `∀ (x : X'), 0 ≤ cont x ∧ cont x ≤ 1`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, states, scalars and laws of waiting times
* `h`: reality and the model can be compared (`Comparable`, with its parameters)
* `ε`: the tolerance per event, with `hε0`, `hε1`: it lies in `[0, 1]`
* `hnear`: at every state that is not terminal, the image of the law of one move is `ε`-near the
  model's
* `g`: the goal, a set of states of the model
* `cont`: the boundary values, with `hcont`: they lie in `[0, 1]`
* `x`: the state of reality

The result is a bound for the absolute value of the difference of the two capabilities. -/
theorem gac_error_le_horizon (h : φ.Comparable G σ w G' σ' w' q) {ε : K} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hnear : ∀ x, G.isTerminal x = false →
      FinDist.Near ε ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x)))
    (g : X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (x : X) :
    |G'.gac w' σ' g cont (φ.st x) - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x|
      ≤ G.rank x * (q * ε) :=
  (h.gac_error_le hε0 hε1 hnear g hcont x).trans
    (errBound_le_mul h.q_nonneg h.q_le_one hε0 hε1 _)

/-- **the bound with discounting**: if every event is discounted by at least the factor `q < 1`,
the error of a capability is at most `q ε / (1 - q)`, whatever the number of further events.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `φ`: the interpretation map (implicit)
* `G`: the game form (implicit)
* `σ`: the policy (implicit)
* `w`: a number for each move (implicit)
* `G'`: the second game form (implicit)
* `σ'`: the policy in the second game form (implicit)
* `w'`: a number for each move of the second game form (implicit)
* `q`: a number (implicit)
* `hε0`, `hε1`, `hcont`: `0 ≤ ε`; `ε ≤ 1`; `∀ (x : X'), 0 ≤ cont x ∧ cont x ≤ 1`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, states, scalars and laws of waiting times
* `h`: reality and the model can be compared (`Comparable`, with its parameters)
* `hq`: `q < 1`
* `ε`: the tolerance per event, with `hε0`, `hε1`: it lies in `[0, 1]`
* `hnear`: at every state that is not terminal, the image of the law of one move is `ε`-near the
  model's
* `g`: the goal, a set of states of the model
* `cont`: the boundary values, with `hcont`: they lie in `[0, 1]`
* `x`: the state of reality

The result is a bound for the absolute value of the difference of the two capabilities. -/
theorem gac_error_le_disc (h : φ.Comparable G σ w G' σ' w' q) (hq : q < 1) {ε : K}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hnear : ∀ x, G.isTerminal x = false →
      FinDist.Near ε ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x)))
    (g : X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (x : X) :
    |G'.gac w' σ' g cont (φ.st x) - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x|
      ≤ q * ε / (1 - q) :=
  (h.gac_error_le hε0 hε1 hnear g hcont x).trans (errBound_le_disc h.q_nonneg hq hε0 hε1 _)

/-- **the bound from the numbers per state and move**: if the draws are misspecified by at most
`ε₁` at every state and the landings by at most `ε₂` at every move that can occur, the error of a
capability is at most `errBound q (ε₁ + ε₂) n`, where `n` is the rank of the state.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `φ`: the interpretation map (implicit)
* `G`: the game form (implicit)
* `σ`: the policy (implicit)
* `w`: a number for each move (implicit)
* `G'`: the second game form (implicit)
* `σ'`: the policy in the second game form (implicit)
* `w'`: a number for each move of the second game form (implicit)
* `q`: a number (implicit)
* `h01`, `h02`, `hε1`, `hcont`: `0 ≤ ε₁`; `0 ≤ ε₂`; `ε₁ + ε₂ ≤ 1`; `∀ (x : X'), 0 ≤ cont x ∧ cont x
  ≤ 1`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, states, scalars and laws of waiting times
* `[DecidableEq X']`: the states of the model are compared
* `h`: reality and the model can be compared (`Comparable`, with its parameters)
* `hσ`: at the images, the believed policy denotes the image of the policy in force
* `hscope`: the model has a landing law of mass one at the image of every move that can occur
* `ε₁`, `ε₂`: the two tolerances, with `h01`, `h02`, `hε1`: non-negative, of sum at most one
* `h1`: `misPre` is at most `ε₁` at every state that is not terminal
* `h2`: `misLand` is at most `ε₂` at every draw and action charged
* `g`: the goal, a set of states of the model
* `cont`: the boundary values, with `hcont`: they lie in `[0, 1]`
* `x`: the state of reality

The result is a bound for the absolute value of the difference of the two capabilities. -/
theorem gac_error_le_move [DecidableEq X'] (h : φ.Comparable G σ w G' σ' w' q)
    (hσ : ∀ e y, (σ' (φ.E e) (φ.st y)).toFinsupp = Meas.map φ.A (σ e y).toFinsupp)
    (hscope : ∀ x p a, (G.pre x).Charges p → (σ p.1 p.2).Charges a →
      (G'.land (φ.E p.1) (φ.st p.2) (φ.A a)).mass = 1) {ε₁ ε₂ : K} (h01 : 0 ≤ ε₁)
    (h02 : 0 ≤ ε₂) (hε1 : ε₁ + ε₂ ≤ 1) (h1 : ∀ x, G.isTerminal x = false → φ.misPre G G' x ≤ ε₁)
    (h2 : ∀ x p a, (G.pre x).Charges p → (σ p.1 p.2).Charges a →
      φ.misLand G G' p.1 p.2 a ≤ ε₂)
    (g : X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (x : X) :
    |G'.gac w' σ' g cont (φ.st x) - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x|
      ≤ errBound q (ε₁ + ε₂) (G.rank x) := by
  refine h.gac_error_le (add_nonneg h01 h02) hε1 (fun x ht => ?_) g hcont x
  have hpre : (G.pre x).IsProb :=
    ⟨h.wf.pre_nonneg x, (h.wf.pre_mass x).resolve_left (by simp [ht])⟩
  refine h.near_moveLaw hσ ht (FinDist.near_of_tv ?_ (h1 x ht)) fun p a hp ha =>
    FinDist.near_of_tv ?_ (h2 x p a hp ha)
  · rw [(hpre.map _).2, (h.wf'.pre_mass _).resolve_left (by simp [h.term, ht])]
  · rw [((h.wf.land_prob x p hp a (h.pol.onMenu _ _ a ha)).map _).2, hscope x p a hp ha]

/-- **the variant for the integrand at hand**: let `η` bound, at every state that is not terminal,
the failure of the law of one move for one integrand only, the model's own value after the move.
Then the error of the capability is at most `η ∑_{i<n} q^i`, where `n` is the rank of the state.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `φ`: the interpretation map (implicit)
* `G`: the game form (implicit)
* `σ`: the policy (implicit)
* `w`: a number for each move (implicit)
* `G'`: the second game form (implicit)
* `σ'`: the policy in the second game form (implicit)
* `w'`: a number for each move of the second game form (implicit)
* `q`: a number (implicit)
* `hη`: `0 ≤ η`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, states, scalars and laws of waiting times
* `h`: reality and the model can be compared (`Comparable`, with its parameters)
* `g`: the goal, a set of states of the model
* `cont`: the boundary values, at the states of the model
* `η`: the tolerance for the integrand, with `hη`: `0 ≤ η`, and `hint`: it holds at every state
  that is not terminal
* `n`: a bound on the number of further events
* `x`: the state of reality, with `hx`: its rank is at most `n`

The result is a bound for the absolute value of the difference of the two capabilities. -/
theorem gac_error_le_integrand (h : φ.Comparable G σ w G' σ' w' q) (g : X' → Bool)
    (cont : X' → K) {η : K} (hη : 0 ≤ η) (hint : ∀ x, G.isTerminal x = false →
      |(G'.moveLaw σ' (φ.st x)).expect (fun m =>
          w' m * if G'.hit g m then 1 else G'.gacBelow w' σ' g cont m.dst)
        - (G.moveLaw σ x).expect (fun m => w' (φ.move m) *
          if G'.hit g (φ.move m) then 1 else G'.gacBelow w' σ' g cont (φ.st m.dst))| ≤ η)
    (n : ℕ) : ∀ x, G.rank x ≤ n →
      |G'.gac w' σ' g cont (φ.st x) - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x|
        ≤ η * ∑ i ∈ Finset.range n, q ^ i := by
  have hhit : ∀ m, G'.hit g (φ.move m) = G.hit (g ∘ φ.st) m :=
    G.hit_map G' φ.E φ.A φ.st h.wp fun _ => rfl
  have hs : ∀ n, 0 ≤ η * ∑ i ∈ Finset.range n, q ^ i := fun n =>
    mul_nonneg hη (Finset.sum_nonneg fun i _ => pow_nonneg h.q_nonneg i)
  have key : ∀ n x, G.rank x ≤ n → |G'.gacBelow w' σ' g cont (φ.st x)
      - G.gacBelow w σ (g ∘ φ.st) (cont ∘ φ.st) x| ≤ η * ∑ i ∈ Finset.range n, q ^ i := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rcases Bool.eq_false_or_eq_true (G.isTerminal x) with ht | ht
      · rw [G.gacBelow_of_terminal h.wf.rank_lt h.pol.onMenu _ _ _ ht,
          G'.gacBelow_of_terminal h.wf'.rank_lt h.pol'.onMenu _ _ _ ((h.term x).trans ht)]
        simp
      · obtain ⟨m, hm, rfl⟩ := G.exists_move h.wf h.pol ht
        have := h.wf.rank_lt m hm
        omega
    | succ n ih =>
      intro x hx
      rcases Bool.eq_false_or_eq_true (G.isTerminal x) with ht | ht
      · rw [G.gacBelow_of_terminal h.wf.rank_lt h.pol.onMenu _ _ _ ht,
          G'.gacBelow_of_terminal h.wf'.rank_lt h.pol'.onMenu _ _ _ ((h.term x).trans ht)]
        simpa using hs (n + 1)
      · rw [G.gacBelow_of_not_terminal h.wf.rank_lt h.pol.onMenu _ _ _ ht,
          G'.gacBelow_of_not_terminal h.wf'.rank_lt h.pol'.onMenu _ _ _ ((h.term x).trans ht)]
        have h2 := FinDist.abs_expect_sub_le (G.moveLaw_isProb h.wf h.pol ht)
          (f := fun m => w' (φ.move m) *
            if G'.hit g (φ.move m) then 1 else G'.gacBelow w' σ' g cont (φ.st m.dst))
          (g := fun m => w m * if G.hit (g ∘ φ.st) m then 1
            else G.gacBelow w σ (g ∘ φ.st) (cont ∘ φ.st) m.dst)
          (c := q * (η * ∑ i ∈ Finset.range n, q ^ i)) fun m hm => by
            obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges h.pol.onMenu hm
            have hlt := h.wf.rank_lt m hmv
            rw [h.weight, hhit, ← mul_sub, abs_mul, abs_of_nonneg (h.range m hmv).1]
            refine mul_le_mul (h.range m hmv).2 ?_ (abs_nonneg _) h.q_nonneg
            split_ifs
            · simpa using hs n
            · exact ih m.dst (by rw [hsrc] at hlt; omega)
        refine (abs_sub_le _ _ _).trans ((add_le_add (hint x ht) h2).trans (le_of_eq ?_))
        rw [geom_sum_succ]
        ring
  intro x hx
  unfold EventGameForm.gac
  rw [Function.comp_apply]
  split_ifs
  · simpa using hs n
  · exact key n x hx

section Count

variable {Γ : Type} {τ : Γ → StatePolicy S X K} {τ' : Γ → StatePolicy S' X' K}

/-- **a misspecification bound for the power count**: if for every goal the capability is wrong by
at most `b` (here `b = errBound q ε n`), the count of `N` goals with exponent `ζ` is wrong by at
most `N (1 - (1 - b)^ζ)`.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `φ`: the interpretation map (implicit)
* `G`: the game form (implicit)
* `w`: a number for each move (implicit)
* `G'`: the second game form (implicit)
* `w'`: a number for each move of the second game form (implicit)
* `q`: a number (implicit)
* `hε0`, `hε1`, `hcont`: `0 ≤ ε`; `ε ≤ 1`; `∀ (x : X'), 0 ≤ cont x ∧ cont x ≤ 1`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, states, scalars and laws of waiting times
* `Γ`: the goal labels
* `τ`, `τ'`: the policy for each goal label, in reality and in the model
* `h`: for every goal label reality and the model can be compared
* `ε`: the tolerance per event, with `hε0`, `hε1`: it lies in `[0, 1]`
* `hnear`: for every goal label and at every state that is not terminal, the image of the law of
  one move is `ε`-near the model's
* `tgt`: the target set of each goal label, in the model
* `cont`: the boundary values, with `hcont`: they lie in `[0, 1]`
* `ζ`: the exponent
* `gs`: the list of goal labels, of length `N`
* `x`: the state of reality, of rank `n`

The result is a bound for the absolute value of the difference of the two counts. -/
theorem capCount_error_le (h : ∀ i, φ.Comparable G (τ i) w G' (τ' i) w' q) {ε : K}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hnear : ∀ i x, G.isTerminal x = false →
      FinDist.Near ε ((G.moveLaw (τ i) x).map φ.move) (G'.moveLaw (τ' i) (φ.st x)))
    (tgt : Γ → X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (ζ : ℕ)
    (gs : List Γ) (x : X) :
    |G'.capCount w' τ' tgt cont ζ gs (φ.st x)
        - G.capCount w τ (fun i => tgt i ∘ φ.st) (cont ∘ φ.st) ζ gs x|
      ≤ gs.length * (1 - (1 - errBound q ε (G.rank x)) ^ ζ) := by
  refine abs_sum_map_sub_le (fun i => ?_) gs
  have hc := (h i).gac_error_le hε0 hε1 (hnear i) (tgt i) hcont x
  have hb := (errBound_mem (h i).q_nonneg (h i).q_le_one hε0 hε1 (G.rank x)).2
  have hu : ∀ m, G.IsMove m → 0 ≤ w m ∧ w m ≤ 1 := fun m hm =>
    ⟨((h i).range m hm).1, ((h i).range m hm).2.trans (h i).q_le_one⟩
  have hu' : ∀ m, G'.IsMove m → 0 ≤ w' m ∧ w' m ≤ 1 := fun m hm =>
    ⟨((h i).range' m hm).1, ((h i).range' m hm).2.trans (h i).q_le_one⟩
  have hv : 0 ≤ G.gac w (τ i) (tgt i ∘ φ.st) (cont ∘ φ.st) x
      ∧ G.gac w (τ i) (tgt i ∘ φ.st) (cont ∘ φ.st) x ≤ 1 := by
    unfold EventGameForm.gac
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact G.gacBelow_mem_unit (h i).wf (h i).pol hu _ (fun _ => hcont _) _ x (Nat.lt_succ_self _)
  have hv' : 0 ≤ G'.gac w' (τ' i) (tgt i) cont (φ.st x)
      ∧ G'.gac w' (τ' i) (tgt i) cont (φ.st x) ≤ 1 := by
    unfold EventGameForm.gac
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact G'.gacBelow_mem_unit (h i).wf' (h i).pol' hu' _ hcont _ _ (Nat.lt_succ_self _)
  have hc' := abs_le.1 hc
  rcases le_total (G.gac w (τ i) (tgt i ∘ φ.st) (cont ∘ φ.st) x)
    (G'.gac w' (τ' i) (tgt i) cont (φ.st x)) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hv.1 hle ζ))]
    exact pow_sub_pow_le_errBound hv.1 hle hv'.2 hc'.2 hb ζ
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hv'.1 hle ζ))]
    exact pow_sub_pow_le_errBound hv'.1 hle hv.2 (by linarith [hc'.1]) hb ζ

/-- **the same, linear in the exponent**: at most `N ζ b` with `b = errBound q ε n`.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `φ`: the interpretation map (implicit)
* `G`: the game form (implicit)
* `w`: a number for each move (implicit)
* `G'`: the second game form (implicit)
* `w'`: a number for each move of the second game form (implicit)
* `q`: a number (implicit)
* `S`, `S'`, `X`, `X'`, `K`, `D`, `Γ`, `τ`, `τ'`, `h`, `ε`, `hε0`, `hε1`, `hnear`, `tgt`, `cont`,
  `hcont`, `ζ`, `gs`, `x`: as in `capCount_error_le`

The result is a bound for the absolute value of the difference of the two counts. -/
theorem capCount_error_le_mul (h : ∀ i, φ.Comparable G (τ i) w G' (τ' i) w' q) {ε : K}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hnear : ∀ i x, G.isTerminal x = false →
      FinDist.Near ε ((G.moveLaw (τ i) x).map φ.move) (G'.moveLaw (τ' i) (φ.st x)))
    (tgt : Γ → X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (ζ : ℕ)
    (gs : List Γ) (x : X) :
    |G'.capCount w' τ' tgt cont ζ gs (φ.st x)
        - G.capCount w τ (fun i => tgt i ∘ φ.st) (cont ∘ φ.st) ζ gs x|
      ≤ gs.length * (ζ * errBound q ε (G.rank x)) := by
  refine (capCount_error_le h hε0 hε1 hnear tgt hcont ζ gs x).trans ?_
  rcases gs with _ | ⟨i, gs⟩
  · simp
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hb := (errBound_mem (h i).q_nonneg (h i).q_le_one hε0 hε1 (G.rank x)).2
  have := one_add_mul_le_pow (a := -errBound q ε (G.rank x)) (by linarith) ζ
  rw [← sub_eq_add_neg] at this
  linarith

end Count

end InterpMap.Comparable

end SafeAgents
