import SafeAgents.Resp.Unfold

/-!
# The closed model of the unfolding, with ambiguity resolved per history (task 4.1)

The tree of `SafeAgents/Resp/Unfold.lean` resolves ambiguity per history, as the responsibility
library does (question B6), and the core's path law reads a state policy.  This file gives the
model side of the correctness of the unfolding for that notion:

* `pathLawH`: the path law of a policy that may read the moves made so far; for a policy that
  does not read them it is the core's `pathLaw` (`pathLawH_const`);
* `HistRes`, `pointAt`, `closeStep`: a resolution of ambiguity per history, and the state policy
  that closes the model at one history: the opened players by a pure profile on the labels, the
  ambiguity agent by the resolution, the closed players by their profile;
* `closedLike`: the probability of an outcome set (a set of histories) in the closed model;
  `closedLike_zero`, `closedLike_terminal`, `closedLike_succ`: its recursion, and
  `closedLike_const`: for a resolution per state it is the mass under the core's `pathLaw`.

The tree side and the comparison are in `SafeAgents/Resp/UnfoldLike.lean`.
-/

namespace SafeAgents.Resp

section Closed

variable {S : GameSig} {X K : Type}

/-- **The path law of a policy that reads the history**, with fuel `n`: as the core's `pathLaw`,
but the state policy of each move is `τ h'` for the list `h'` of the moves made since the start
(question B6: the tree resolves ambiguity per history).
Mathematically the law of the histories from `x` in which the move after `h'` is drawn with
`moveLaw (τ h')`; it stops at terminal states and when the fuel is used up.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the arithmetic of the weights
* `G`: the game form

Its three unnamed arguments are the fuel `n`, the policy `τ` (from the moves made so far to a
state policy) and the start state `x`; the result is a weighted list of histories from `x`. -/
def pathLawH [Semiring K] (G : EventGameForm S X K) :
    ℕ → (List (Move S X) → StatePolicy S X K) → X → FinDist K (List (Move S X))
  | 0, _, _ => FinDist.pure []
  | n + 1, τ, x =>
      if G.isTerminal x then FinDist.pure []
      else (G.moveLaw (τ []) x).bind fun m =>
        (pathLawH G n (fun h' => τ (m :: h')) m.dst).map (m :: ·)

/-- for a policy that does not read the history, `pathLawH` is the core's path law.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the arithmetic of the weights
* `G`: the game form
* `σ`: the state policy
* `n`: the fuel
* `x`: the state

With the fuel `n` and the start state `x` (the unnamed arguments), the result is
`pathLawH G n (fun _ => σ) x = G.pathLaw σ n x`. -/
theorem pathLawH_const [Semiring K] (G : EventGameForm S X K) (σ : StatePolicy S X K) :
    ∀ (n : ℕ) (x : X), pathLawH G n (fun _ => σ) x = G.pathLaw σ n x
  | 0, _ => rfl
  | n + 1, x => by
      simp only [pathLawH, EventGameForm.pathLaw, pathLawH_const G σ n]

/-- **a resolution of ambiguity per history** (question B6): after the moves `h'` made since the
start, at the draw `(e, y)`, the ambiguity agent takes the action at the position `ρ h' e y` of
its menu (positions beyond the menu count as its last position, see `pointAt`).

* `S`: the signature
* `X`: the states

The result is the type `List (Move S X) → S.E → X → ℕ`. -/
abbrev HistRes (S : GameSig) (X : Type) : Type := List (Move S X) → S.E → X → ℕ

/-- the point mass at the entry at position `i` of a list, the position cut off at the last
one; the empty weighted list for the empty list.

* `K`: the scalars
* `[One K]`: the weight 1
* `α`: the type of the entries
* `l`: the list
* `i`: the position

The result is `δ_{l[min i (|l| − 1)]}`, or the empty weighted list if `l` is empty. -/
def pointAt [One K] {α : Type} (l : List α) (i : ℕ) : FinDist K α :=
  match l[min i (l.length - 1)]? with
  | some a => FinDist.pure a
  | none => ⟨[]⟩

/-- the point mass of `pointAt` at a position of the list.

* `K`, `α`: the scalars and the type of the entries
* `[One K]`: the weight 1
* `l`: the list
* `i`: the position
* `hi`: the hypothesis `i < l.length`

The result is `pointAt l i = pure l[i]`. -/
theorem pointAt_of_lt [One K] {α : Type} {l : List α} {i : ℕ} (hi : i < l.length) :
    (pointAt l i : FinDist K α) = FinDist.pure l[i] := by
  have h : min i (l.length - 1) = i := by omega
  simp only [pointAt, h, List.getElem?_eq_getElem hi]

/-- the position that `pointAt` reads is a position of a list that is not empty.

* `α`: the type of the entries
* `l`: the list
* `i`: the position
* `hl`: the hypothesis `l ≠ []`

The result is `min i (l.length - 1) < l.length`. -/
theorem min_lt_length {α : Type} {l : List α} (i : ℕ) (hl : l ≠ []) :
    min i (l.length - 1) < l.length := by
  have := List.length_pos_iff.2 hl
  omega

/-- **The state policy that closes the model at one history** (task 4.1), mirroring the cases
of `unfold`: the ambiguity agent takes the action at the position `k e y` of its menu; chance
and an opened player at a forced move take the first action; an opened player at a decision
move with the label `l` takes the action at the position `σ l`; a closed player follows `π`.
Mathematically a point mass in every case but the last.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[One K]`: the weight 1 of the point masses
* `G`: the game form
* `opened`: the opened movers
* `π`: the profile, read for the closed players only
* `occ`: the list of the labels of the tree's signature
* `σ`: the pure profile of the opened movers, on the tree's signature `treeSig S occ`
* `k`: the resolution of ambiguity at this history, a position in the menu for every draw

The result is a state policy; at a decision move whose label is not in `occ` it is the empty
weighted list. -/
def closeStep [One K] (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (occ : List S.Label) (σ : Responsibility.Profile (treeSig S occ)) (k : S.E → X → ℕ) :
    StatePolicy S X K := fun e y =>
  match S.kind (S.owner e) with
  | .ambiguity => pointAt (G.menuAt e y) (k e y)
  | .chance => pointAt (G.menuAt e y) 0
  | .player =>
      if G.isDecision opened e y then
        if hl : G.label e y ∈ occ then pointAt (G.menuAt e y) (Fin.val (σ ⟨G.label e y, hl⟩))
        else ⟨[]⟩
      else if opened (S.owner e) then pointAt (G.menuAt e y) 0
      else π e (G.infoAt e y)

variable [Field K]

/-- **The probability of an outcome set in the closed model**, ambiguity resolved per history
by `ρ`: the mass that the path law `pathLawH` with fuel `n` from `x` gives to the continuations
`h'` with `h ++ h' ∈ ε`, where `h` is the history before `x`.
Mathematically `P^{σ,π,ρ}_x[h ++ H ∈ ε]`.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`: the arithmetic of the probabilities
* `G`: the game form
* `opened`: the opened movers
* `π`: the profile of the closed players
* `occ`: the list of the labels of the tree's signature
* `σ`: the pure profile of the opened movers
* `ε`: the outcome set, a set of histories
* `[DecidablePred ε]`: the decision of `ε`
* `ρ`: the resolution of ambiguity, read at the moves made since `h`
* `n`: the fuel
* `h`: the history before `x`
* `x`: the state from which the model runs

The result is an element of `K`. -/
def closedLike (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (occ : List S.Label) (σ : Responsibility.Profile (treeSig S occ))
    (ε : List (Move S X) → Prop) [DecidablePred ε] (ρ : HistRes S X) (n : ℕ)
    (h : List (Move S X)) (x : X) : K :=
  (pathLawH G n (fun h' => closeStep G opened π occ σ (ρ h')) x).expect fun h' =>
    if ε (h ++ h') then 1 else 0

variable (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
  (occ : List S.Label) (σ : Responsibility.Profile (treeSig S occ))
  (ε : List (Move S X) → Prop) [DecidablePred ε]

/-- without fuel the closed model stops: the probability of `ε` is its indicator at `h`.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`, `σ`, `ε`: as in `closedLike`
* `ρ`: the resolution of ambiguity
* `h`, `x`: the history and the state
* `[Field K]`: the arithmetic and the order of the weights, and equality tests
* `[DecidablePred ε]`: the decision of the outcome set

The result is `closedLike … ρ 0 h x = if ε h then 1 else 0`. -/
theorem closedLike_zero (ρ : HistRes S X) (h : List (Move S X)) (x : X) :
    closedLike G opened π occ σ ε ρ 0 h x = if ε h then 1 else 0 := by
  simp [closedLike, pathLawH]

/-- at a terminal state the closed model stops: the probability of `ε` is its indicator at `h`.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`, `σ`, `ε`: as in `closedLike`
* `ρ`: the resolution of ambiguity
* `n`: the fuel
* `h`, `x`: the history and the state
* `ht`: the hypothesis that `x` is terminal
* `[Field K]`: the arithmetic and the order of the weights, and equality tests
* `[DecidablePred ε]`: the decision of the outcome set

The result is `closedLike … ρ (n + 1) h x = if ε h then 1 else 0`. -/
theorem closedLike_terminal (ρ : HistRes S X) (n : ℕ) (h : List (Move S X)) {x : X}
    (ht : G.isTerminal x = true) :
    closedLike G opened π occ σ ε ρ (n + 1) h x = if ε h then 1 else 0 := by
  simp [closedLike, pathLawH, ht]

/-- **the recursion of the closed model** at a state that is not terminal: the draw, the action
of the closing policy at the present history, the landing state, and then the closed model
after the move, with the resolution read after that move.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`, `σ`, `ε`: as in `closedLike`
* `ρ`: the resolution of ambiguity
* `n`: the fuel
* `h`, `x`: the history and the state
* `ht`: the hypothesis that `x` is not terminal
* `[Field K]`: the arithmetic and the order of the weights, and equality tests
* `[DecidablePred ε]`: the decision of the outcome set

The result is `closedLike … ρ (n + 1) h x = ∑_{(e,y)} R(x; e, y) ∑_a c(a | e, y)
∑_{x'} L_e(y, a; x') · closedLike … (ρ after m) n (h ++ [m]) x'` for the move
`m = ⟨x, e, y, a, x'⟩` and the closing policy `c = closeStep … (ρ [])`, written with `expect`. -/
theorem closedLike_succ (ρ : HistRes S X) (n : ℕ) (h : List (Move S X)) {x : X}
    (ht : ¬ G.isTerminal x = true) :
    closedLike G opened π occ σ ε ρ (n + 1) h x =
      (G.pre x).expect fun p =>
        (closeStep G opened π occ σ (ρ []) p.1 p.2).expect fun a =>
          (G.land p.1 p.2 a).expect fun x' =>
            closedLike G opened π occ σ ε (fun h' => ρ (⟨x, p.1, p.2, a, x'⟩ :: h')) n
              (h ++ [⟨x, p.1, p.2, a, x'⟩]) x' := by
  simp only [closedLike, pathLawH, (Bool.not_eq_true _).mp ht, Bool.false_eq_true, ↓reduceIte,
    EventGameForm.moveLaw, FinDist.expect_bind,
    FinDist.expect_map, List.append_assoc, List.cons_append, List.nil_append]

/-- **for a resolution per state the closed model is the core's**: if `ρ` does not read the
history, the probability of `ε` is the mass of `ε` under the core's path law of the state policy
`closeStep … k`.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`, `σ`, `ε`: as in `closedLike`
* `k`: the resolution of ambiguity per draw, a position in the menu
* `n`: the fuel
* `h`, `x`: the history and the state
* `[Field K]`: the arithmetic and the order of the weights, and equality tests
* `[DecidablePred ε]`: the decision of the outcome set

The result is `closedLike … (fun _ => k) n h x = (G.pathLaw (closeStep … k) n x).expect
(the indicator of h ++ · ∈ ε)`. -/
theorem closedLike_const (k : S.E → X → ℕ) (n : ℕ) (h : List (Move S X)) (x : X) :
    closedLike G opened π occ σ ε (fun _ => k) n h x =
      (G.pathLaw (closeStep G opened π occ σ k) n x).expect fun h' =>
        if ε (h ++ h') then 1 else 0 := by
  simp only [closedLike, pathLawH_const]

end Closed

end SafeAgents.Resp
