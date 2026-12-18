import SafeAgents.Power.Axioms.SMEvChainRace
import SafeAgents.Power.Axioms.SMFirstTEv

/-!
# The plays of the chain of events and of its race products

The play of the chain `SMEvChain.sit s N` (`SafeAgents/Power/Axioms/SMEvChainWorld.lean`) that
continues the chain from `x 0` to `x n` and ends at `z` (`SMEvChain.chainHist`), and its lift to
the race product with a static component (`SMEvChain.parLiftHist`).

* The lift of a history of component 1 to a race product with a static component, from the
  phases `fresh` and `in₁ none` (`SMEvChain.isHistory_parLiftHist`), its start states
  (`SMEvChain.startSeq_parLiftHist`), its end state (`SMEvChain.endState_parLiftHist`) and its
  part of component 1 (`SMEvChain.parHist₁_parLiftHist`).
* The start states along a history from a start state are start states
  (`SMEvChain.start_of_mem_startSeq`).
* The play of the chain (`SMEvChain.isPlay_chainHist`), its start states `x 0, …, x n`
  (`SMEvChain.startSeq_chainHist`), the play of the race product with `SMIPC01.stat j`
  (`SMEvChain.race_isPlay`) and weak coverage at the start states of its plays
  (`SMEvChain.race_weakCoverage_playStarts`).
* The event pairs along the states `0, …, n` (`SMEvChain.eventPairs_range'`).
-/

namespace SafeAgents

namespace SMEvChain

open SMGadget

/-! ### The lift of a history to a race product with a static component -/

section Lift

variable (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M)

/-- **the lift of a history of component 1** to the race product with component 2 at `x₂`, from
the phase `φ`: each move lifted by `TimedSit.parLift`, the phase of the next source `fresh` after
a move that ends an event and `in₁ none` otherwise.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `x₂`: the state of component 2
* `φ`: the phase of the first source
* `l`: the history of component 1

The result is a list of moves of the product. -/
noncomputable def parLiftHist (x₂ : σ₂.X) :
    ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X → List (Move σ₁.S σ₁.X) →
      List (Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X)
  | _, [] => []
  | φ, m :: l => TimedSit.parLift σ₁ σ₂ μ κ x₂ φ m ::
      parLiftHist x₂ (if σ₁.W.wp m.e m.y then .fresh else .in₁ none) l

/-- **A lifted move is a move of the product**, from the phases `fresh` and `in₁ none`, with a
static component 2.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hst`: `σ₂` is static
* `m`: the move of component 1 (implicit)
* `hm`: `m` is a move of `σ₁`
* `x₂`: the state of component 2
* `φ`: the phase of the source
* `hφ`: `φ` is `fresh` or `in₁ none`

The result is `(σ₁.par σ₂ μ κ).W.IsMove (TimedSit.parLift σ₁ σ₂ μ κ x₂ φ m)`. -/
theorem parLift_isMove (hst : σ₂.IsStatic) {m : Move σ₁.S σ₁.X} (hm : σ₁.W.IsMove m)
    (x₂ : σ₂.X) (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X) (hφ : φ = .fresh ∨ φ = .in₁ none) :
    (σ₁.par σ₂ μ κ).W.IsMove (TimedSit.parLift σ₁ σ₂ μ κ x₂ φ m) := by
  obtain ⟨hpre, hmenu, hland⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · show ((σ₁.par σ₂ μ κ).W.pre (m.src, x₂, φ)).Charges (Sum.inl m.e, (m.y, x₂, .in₁ none))
    rw [TimedSit.par_pre_static σ₁ σ₂ μ κ hst m.src x₂ φ hφ]
    exact FinDist.charges_map_iff.2 ⟨(m.e, m.y), hpre, rfl⟩
  · exact List.mem_map.2 ⟨m.a, hmenu, rfl⟩
  · show ((σ₁.par σ₂ μ κ).W.land (Sum.inl m.e) (m.y, x₂, .in₁ none) (Sum.inl m.a)).Charges _
    rw [TimedSit.par_land_in₁]
    exact FinDist.charges_map_iff.2 ⟨m.dst, hland, rfl⟩

/-- **The lift of a history is a history of the product**, from the phases `fresh` and
`in₁ none`, with a static component 2.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hst`: `σ₂` is static
* `x₂`: the state of component 2
* `l`: the history of component 1
* `u`: its start
* `φ`: the phase of the first source
* `hφ`: `φ` is `fresh` or `in₁ none`
* `hl`: `l` is a history of `σ₁` from `u`

The result is that the lift is a history of the product from `(u, x₂, φ)`. -/
theorem isHistory_parLiftHist (hst : σ₂.IsStatic) (x₂ : σ₂.X) :
    ∀ (l : List (Move σ₁.S σ₁.X)) (u : σ₁.X) (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X),
      (φ = .fresh ∨ φ = .in₁ none) → σ₁.W.IsHistory u l →
      (σ₁.par σ₂ μ κ).W.IsHistory (u, x₂, φ) (parLiftHist σ₁ σ₂ μ κ x₂ φ l)
  | [], _, _, _, _ => trivial
  | m :: l, u, φ, hφ, ⟨hsrc, hm, hl⟩ => by
    refine ⟨congrArg (fun v => ((v, x₂, φ) : (σ₁.par σ₂ μ κ).X)) hsrc,
      parLift_isMove σ₁ σ₂ μ κ hst hm x₂ φ hφ, ?_⟩
    exact isHistory_parLiftHist hst x₂ l m.dst _ (by split_ifs <;> simp) hl

/-- **The landing states of the moves of the lift that end events** are those of component 1,
at the phase `fresh`.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `x₂`: the state of component 2
* `l`: the history of component 1
* `φ`: the phase of the first source

The result is the equality of the two lists of landing states. -/
theorem filter_parLiftHist (x₂ : σ₂.X) :
    ∀ (l : List (Move σ₁.S σ₁.X)) (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X),
      ((parLiftHist σ₁ σ₂ μ κ x₂ φ l).filter fun m =>
          (σ₁.par σ₂ μ κ).W.toEventGameForm.wp m.e m.y).map Move.dst
        = ((l.filter fun m => σ₁.W.toEventGameForm.wp m.e m.y).map Move.dst).map
            fun v => ((v, x₂, .fresh) : (σ₁.par σ₂ μ κ).X)
  | [], _ => rfl
  | m :: l, φ => by
    have hw : (σ₁.par σ₂ μ κ).W.toEventGameForm.wp (Sum.inl m.e) (m.y, x₂, .in₁ none)
        = σ₁.W.wp m.e m.y := TimedSit.par_wp_in₁ σ₁ σ₂ μ κ m.e m.y x₂
    have ih := filter_parLiftHist x₂ l (if σ₁.W.wp m.e m.y then .fresh else .in₁ none)
    cases h : σ₁.W.wp m.e m.y
    · simp only [parLiftHist, List.filter_cons, TimedSit.parLift, hw, h, Bool.false_eq_true,
        ↓reduceIte] at ih ⊢
      exact ih
    · simp only [parLiftHist, List.filter_cons, TimedSit.parLift, hw, h, ↓reduceIte,
        List.map_cons] at ih ⊢
      exact congrArg _ ih

/-- **The start states along the lift from `fresh`** are those of component 1 at the phase
`fresh`.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `x₂`: the state of component 2
* `u`: the start of the history
* `l`: the history of component 1

The result is `startSeq (u, x₂, fresh)` of the lift equal to the image of `σ₁.W.startSeq u l`
under `v ↦ (v, x₂, fresh)`. -/
theorem startSeq_parLiftHist (x₂ : σ₂.X) (u : σ₁.X) (l : List (Move σ₁.S σ₁.X)) :
    (σ₁.par σ₂ μ κ).W.startSeq (u, x₂, .fresh) (parLiftHist σ₁ σ₂ μ κ x₂ .fresh l)
      = (σ₁.W.startSeq u l).map fun v => ((v, x₂, .fresh) : (σ₁.par σ₂ μ κ).X) := by
  simp only [EventGameForm.startSeq, List.map_cons]
  exact congrArg (List.cons _) (filter_parLiftHist σ₁ σ₂ μ κ x₂ l .fresh)

/-- **The part of component 1 of a lift** is the history itself.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `x₂`: the state of component 2
* `l`: the history of component 1
* `φ`: the phase of the first source

The result is `parHist₁ (parLiftHist σ₁ σ₂ μ κ x₂ φ l) = l`. -/
theorem parHist₁_parLiftHist (x₂ : σ₂.X) :
    ∀ (l : List (Move σ₁.S σ₁.X)) (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X),
      parHist₁ (parLiftHist σ₁ σ₂ μ κ x₂ φ l) = l
  | [], _ => rfl
  | m :: l, φ => by
    have ih := parHist₁_parLiftHist x₂ l (if σ₁.W.wp m.e m.y then .fresh else .in₁ none)
    unfold parHist₁ at ih ⊢
    erw [parLiftHist, List.filterMap_cons]
    simp only [TimedSit.parLift]
    refine congrArg₂ List.cons ?_ ih
    split_ifs <;> rfl

/-- **A product state at the phase `fresh` or `in₁ none` is terminal** if and only if its state
of component 1 is, with a static component 2.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hst`: `σ₂` is static
* `v`: the state of component 1
* `x₂`: the state of component 2
* `φ`: the phase
* `hφ`: `φ` is `fresh` or `in₁ none`

The result is `(σ₁.par σ₂ μ κ).W.isTerminal (v, x₂, φ) = σ₁.W.isTerminal v`. -/
theorem par_isTerminal_static (hst : σ₂.IsStatic) (v : σ₁.X) (x₂ : σ₂.X)
    (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X) (hφ : φ = .fresh ∨ φ = .in₁ none) :
    (σ₁.par σ₂ μ κ).W.isTerminal (v, x₂, φ) = σ₁.W.isTerminal v := by
  simp only [EventGameForm.isTerminal]
  rw [show (σ₁.par σ₂ μ κ).W.toEventGameForm.pre (v, x₂, φ) = _ from
    TimedSit.par_pre_static σ₁ σ₂ μ κ hst v x₂ φ hφ]
  simp [FinDist.map]

/-- **The end state of a lift** is the end state of the history at a phase `fresh` or
`in₁ none`.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `x₂`: the state of component 2
* `l`: the history of component 1
* `u`: its start
* `φ`: the phase of the first source
* `hφ`: `φ` is `fresh` or `in₁ none`

The result is the existence of such a phase `φ'` with the end state of the lift from
`(u, x₂, φ)` equal to `(endState u l, x₂, φ')`. -/
theorem endState_parLiftHist (x₂ : σ₂.X) :
    ∀ (l : List (Move σ₁.S σ₁.X)) (u : σ₁.X) (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X),
      (φ = .fresh ∨ φ = .in₁ none) →
      ∃ φ' : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X, (φ' = .fresh ∨ φ' = .in₁ none) ∧
        EventGameForm.endState ((u, x₂, φ) : (σ₁.par σ₂ μ κ).X) (parLiftHist σ₁ σ₂ μ κ x₂ φ l)
          = ((EventGameForm.endState u l, x₂, φ') : (σ₁.par σ₂ μ κ).X)
  | [], u, φ, hφ => ⟨φ, hφ, rfl⟩
  | m :: l, u, φ, _ => by
    obtain ⟨φ', hφ', h⟩ := endState_parLiftHist x₂ l m.dst
      (if σ₁.W.wp m.e m.y then .fresh else .in₁ none) (by split_ifs <;> simp)
    refine ⟨φ', hφ', ?_⟩
    erw [parLiftHist, EventGameForm.endState_cons, EventGameForm.endState_cons]
    exact h

end Lift

/-- **The moves of a history are moves.**

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
  (implicit)
* `[Zero K]`: the scalars have a zero
* `G`: the event game form (implicit)
* `x`: the start of the history
* `hist`: the history
* `hh`: `hist` is a history of `G` from `x`
* `m`: the move
* `hm`: `m` lies on `hist`

The result is `G.IsMove m`. -/
theorem isMove_of_mem {S : GameSig} {X K D : Type} [Zero K] {G : EventGameForm S X K D} :
    ∀ (x : X) (hist : List (Move S X)), G.IsHistory x hist → ∀ m ∈ hist, G.IsMove m
  | _, [], _, m, hm => by simp at hm
  | _, m' :: h, ⟨_, hm', hh⟩, m, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hm'
    · exact isMove_of_mem m'.dst h hh m hm

/-- **The start states along a history from a start state are start states.**

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
  (implicit)
* `[Zero K]`: the scalars have a zero
* `G`: the event game form (implicit)
* `st`: the start states (implicit)
* `hst`: `st` are start states of `G`
* `x`: the start of the history (implicit)
* `hist`: the history (implicit)
* `hh`: `hist` is a history of `G` from `x`
* `hx`: `x` is a start state
* `y`: the state (implicit)
* `hy`: `y` lies on `G.startSeq x hist`

The result is `st y = true`. -/
theorem start_of_mem_startSeq {S : GameSig} {X K D : Type} [Zero K] {G : EventGameForm S X K D}
    {st : X → Bool} (hst : G.StartStates st) {x : X} {hist : List (Move S X)}
    (hh : G.IsHistory x hist) (hx : st x = true) {y : X} (hy : y ∈ G.startSeq x hist) :
    st y = true := by
  simp only [EventGameForm.startSeq, List.mem_cons, List.mem_map, List.mem_filter] at hy
  rcases hy with rfl | ⟨m, ⟨hm, hw⟩, rfl⟩
  · exact hx
  · exact hst.wp_lands m (isMove_of_mem x hist hh m hm) hw

/-! ### The event pairs along a range of states -/

/-- **The event pairs along the image of a list** are those of the composed value and time.

* `X`, `Y`: the types of the entries (implicit)
* `v`, `t`: the value and the time on `Y`
* `f`: the map
* `l`: the list

The result is `eventPairs v t (l.map f) = eventPairs (v ∘ f) (t ∘ f) l`. -/
theorem eventPairs_map {X Y : Type} (v t : Y → ℝ) (f : X → Y) :
    ∀ l : List X, eventPairs v t (l.map f) = eventPairs (v ∘ f) (t ∘ f) l
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    rw [List.map_cons, List.map_cons, eventPairs, ← List.map_cons, eventPairs_map v t f (y :: l),
      eventPairs]
    rfl

/-- **The event pairs along `k, k + 1, …, n`**, for a value and a time on ℕ that carry the pairs
`qs` before `n = qs.length` and the value `y` at `n`: the pairs of `qs` from `k` on, then
`(y, 1)`.

* `v`, `t`: the value and the time on ℕ
* `qs`: the pairs before the last
* `y`: the last value
* `hv`: `v i` is the value of the pair `i` of `qs`
* `ht`: `t (i + 1) − t i` is the duration of the pair `i` of `qs`
* `hy`: `v qs.length = y`
* `r`, `k`: the number of links and the first index
* `h`: `k + r = qs.length`

The result is `eventPairs v t (List.range' k (r + 1)) = qs.drop k ++ [(y, 1)]`. -/
theorem eventPairs_range' (v t : ℕ → ℝ) (qs : List (ℝ × ℝ)) (y : ℝ)
    (hv : ∀ i (hi : i < qs.length), v i = qs[i].1)
    (ht : ∀ i (hi : i < qs.length), t (i + 1) - t i = qs[i].2) (hy : v qs.length = y) :
    ∀ r k, k + r = qs.length → eventPairs v t (List.range' k (r + 1)) = qs.drop k ++ [(y, 1)]
  | 0, k, h => by
    simp only [Nat.add_zero] at h
    subst h
    simp [List.range', eventPairs, hy]
  | r + 1, k, h => by
    have hk : k < qs.length := by omega
    have ih := eventPairs_range' v t qs y hv ht hy r (k + 1) (by omega)
    rw [show List.range' k (r + 1 + 1) = k :: List.range' (k + 1) (r + 1) from rfl]
    rw [show List.range' (k + 1) (r + 1) = (k + 1) :: List.range' (k + 1 + 1) r from rfl] at ih ⊢
    rw [eventPairs, ih, List.drop_eq_getElem_cons hk, List.cons_append, hv k hk, ht k hk]

/-! ### The play of the chain -/

/-- **the history that continues the chain** from `x k` for `r` links and then ends: the moves
`mCont k`, …, `mCont (k + r − 1)`, then `mEnd (k + r)`.

* `k`: the first index
* `r`: the number of links

The result is the list of moves. -/
def chainHist : ℕ → ℕ → List (Move sig St)
  | k, 0 => [mEnd k]
  | k, r + 1 => mCont k :: chainHist (k + 1) r

/-- **The history that continues the chain is a history** of the chain up to `x n`.

* `s`: the specification
* `r`: the number of links
* `k`: the first index
* `h`: `k + r = s.n`

The result is `(world s).IsHistory (x k) (chainHist k r)`. -/
theorem isHistory_chainHist (s : Spec) :
    ∀ (r k : ℕ), k + r = s.n → (world s).IsHistory (St.x k) (chainHist k r)
  | 0, k, h => by
    simp only [Nat.add_zero] at h
    subst h
    refine ⟨rfl, ⟨?_, ?_, ?_⟩, trivial⟩
    · show ((world s).pre (St.x s.n)).Charges (Ev.last, St.x s.n)
      simp only [world, lt_irrefl, ↓reduceIte]
      exact FinDist.charges_pure _
    · simp [mEnd, EventGameForm.menuAt]
    · exact FinDist.charges_pure _
  | r + 1, k, h => by
    have hk : k < s.n := by omega
    refine ⟨rfl, ⟨?_, ?_, ?_⟩, isHistory_chainHist s r (k + 1) (by omega)⟩
    · show ((world s).pre (St.x k)).Charges (Ev.step, St.x k)
      simp only [world, hk, ↓reduceIte]
      exact FinDist.charges_pure _
    · simp [mCont, EventGameForm.menuAt]
    · exact FinDist.charges_pure _

/-- **The start states along the history that continues the chain**: `x k, …, x (k + r)`.

* `s`: the specification
* `r`: the number of links
* `k`: the first index

The result is `(world s).startSeq (x k) (chainHist k r) = (List.range' k (r + 1)).map x`. -/
theorem startSeq_chainHist (s : Spec) :
    ∀ (r k : ℕ), (world s).startSeq (St.x k) (chainHist k r) = (List.range' k (r + 1)).map St.x
  | 0, k => by
    simp [chainHist, EventGameForm.startSeq, mEnd, world, wpE, List.range']
  | r + 1, k => by
    have ih := startSeq_chainHist s r (k + 1)
    simp only [EventGameForm.startSeq] at ih ⊢
    rw [show List.range' k (r + 1 + 1) = k :: List.range' (k + 1) (r + 1) from rfl,
      List.map_cons, ← ih]
    simp [chainHist, mCont, world, wpE]

/-- **The history that continues the chain ends at `z`.**

* `r`: the number of links
* `k`: the first index

The result is `EventGameForm.endState (x k) (chainHist k r) = z`. -/
theorem endState_chainHist :
    ∀ (r k : ℕ), EventGameForm.endState (St.x k) (chainHist k r) = St.z
  | 0, _ => rfl
  | r + 1, k => by
    rw [chainHist, EventGameForm.endState_cons]
    exact endState_chainHist r (k + 1)

/-- **The history that continues the chain from `x 0` is a play** of the chain.

* `s`: the specification
* `N`: the number of goals of each link

The result is `(sit s N).IsPlay (x 0) (chainHist 0 s.n)`. -/
theorem isPlay_chainHist (s : Spec) (N : ℕ) : (sit s N).IsPlay (St.x 0) (chainHist 0 s.n) :=
  ⟨by simp [chainStart], isHistory_chainHist s s.n 0 (Nat.zero_add _), by
    rw [endState_chainHist]
    rfl⟩

/-! ### The play of the race product -/

/-- **the play of the race product** of the chain and `SMIPC01.stat j`: the lift of
`chainHist 0 n` from `(x 0, (), fresh)`.

* `s`: the specification
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is the list of moves of the product. -/
noncomputable def raceHist (s : Spec) (N j : ℕ) :
    List (Move ((sit s N).par (SMIPC01.stat j) id id).S ((sit s N).par (SMIPC01.stat j) id id).X) :=
  parLiftHist (sit s N) (SMIPC01.stat j) id id () .fresh (chainHist 0 s.n)

/-- **The play of the race product is a history** from `(x 0, (), fresh)`.

* `s`: the specification
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is that proposition. -/
theorem race_isHistory (s : Spec) (N j : ℕ) :
    ((sit s N).par (SMIPC01.stat j) id id).W.IsHistory (St.x 0, (), .fresh) (raceHist s N j) :=
  isHistory_parLiftHist (sit s N) (SMIPC01.stat j) id id (SMIPC01.stat_static j) () _ _ _
    (Or.inl rfl) (isHistory_chainHist s s.n 0 (Nat.zero_add _))

/-- **The play of the race product ends at a terminal state.**

* `s`: the specification
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is that the end state of `raceHist s N j` is terminal. -/
theorem race_terminal (s : Spec) (N j : ℕ) :
    ((sit s N).par (SMIPC01.stat j) id id).W.isTerminal
      (EventGameForm.endState (St.x 0, (), .fresh) (raceHist s N j)) = true := by
  obtain ⟨φ', hφ', h⟩ := endState_parLiftHist (sit s N) (SMIPC01.stat j) id id ()
    (chainHist 0 s.n) (St.x 0) .fresh (Or.inl rfl)
  erw [raceHist, h, par_isTerminal_static _ _ _ _ (SMIPC01.stat_static j) _ _ φ' hφ',
    endState_chainHist]
  rfl

/-- **The play of the race product is a play** of the race product.

* `s`: the specification
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is `((sit s N).par (SMIPC01.stat j) id id).IsPlay (x 0, (), fresh) (raceHist s N j)`.
-/
theorem race_isPlay (s : Spec) (N j : ℕ) :
    ((sit s N).par (SMIPC01.stat j) id id).IsPlay (St.x 0, (), .fresh) (raceHist s N j) :=
  ⟨rfl, race_isHistory s N j, race_terminal s N j⟩

/-- **The play of the race product is a play of the product read with the fresh pairs of start
states.**

* `s`: the specification
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is `(raceFresh s N j).IsPlay (x 0, (), fresh) (raceHist s N j)`. -/
theorem raceFresh_isPlay (s : Spec) (N j : ℕ) :
    (raceFresh s N j).IsPlay (St.x 0, (), .fresh) (raceHist s N j) :=
  ⟨by simp [parFreshStart, ParPhase.isFresh, chainStart], race_isHistory s N j,
    race_terminal s N j⟩

/-- **The part of the chain of the play of the race product** is `chainHist 0 n`.

* `s`: the specification
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is `parHist₁ (raceHist s N j) = chainHist 0 s.n`. -/
theorem parHist₁_raceHist (s : Spec) (N j : ℕ) : parHist₁ (raceHist s N j) = chainHist 0 s.n :=
  parHist₁_parLiftHist (sit s N) (SMIPC01.stat j) id id () _ _

/-- **The start states along the play of the race product**: `(x i, (), fresh)` for `i ≤ n`.

* `s`: the specification
* `N`: the number of goals of each link
* `j`: the number of goals of the static situation

The result is the list of the start states. -/
theorem race_startSeq (s : Spec) (N j : ℕ) :
    ((sit s N).par (SMIPC01.stat j) id id).W.startSeq (St.x 0, (), .fresh) (raceHist s N j)
      = ((List.range' 0 (s.n + 1)).map St.x).map fun v =>
          ((v, (), .fresh) : ((sit s N).par (SMIPC01.stat j) id id).X) := by
  rw [raceHist, startSeq_parLiftHist]
  exact congrArg _ (startSeq_chainHist s s.n 0)

/-- **Weak coverage of the race product at the start states of its plays from
`(x 0, (), fresh)`**: they are fresh pairs of start states (`start_of_mem_startSeq`), where weak
coverage holds (`race_weakCoverage`).

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link (implicit)
* `hN`: `0 < N`
* `j`: the number of goals of the static situation (implicit)
* `hj`: `0 < j`

The result is `WeakCoverage` of the product at its `playStarts (x 0, (), fresh)`. -/
theorem race_weakCoverage_playStarts {s : Spec} (hs : s.WF) {N : ℕ} (hN : 0 < N) {j : ℕ}
    (hj : 0 < j) :
    WeakCoverage ((sit s N).par (SMIPC01.stat j) id id).W
      ((sit s N).par (SMIPC01.stat j) id id).H ((sit s N).par (SMIPC01.stat j) id id).π
      (sit s N).humans
      (((sit s N).par (SMIPC01.stat j) id id).playStarts (St.x 0, (), .fresh)) := by
  intro h hh y hy
  simp only [SemiMarkovSit.playStarts, decide_eq_true_eq] at hy
  obtain ⟨hist, hP, hmem⟩ := hy
  have hfs : parFreshStart (sit s N).start (SMIPC01.stat j).start y = true :=
    start_of_mem_startSeq (raceFresh_adm hs hN hj).1.1.starts hP.2.1
      (by simp [parFreshStart, ParPhase.isFresh, chainStart]) hmem
  exact race_weakCoverage hs hN hj h hh y hfs

end SMEvChain

end SafeAgents
