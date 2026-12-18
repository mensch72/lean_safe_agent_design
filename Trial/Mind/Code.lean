import Trial.Mind.Belief

/-!
# Trial: model codes (plan task 2.6)

The specification is `notes/mind.md`, Sections 1.2 and 3.  A code is a value of a type with
decidable equality; a meaning map turns it into the single-level model it means (L6; Section
5.11, extension point A).  Learning updates are candidates (ruling 46): the file states what holds
of each (exactness against the filter, finiteness of the reachable codes), never which one is
preferred.  The file changes nothing in the core and nothing in the other trial files.

* **Codes.**  `CodeSpec` (a meaning map into single-level forms), `CodeSpec.ofFamily`;
  `CodePack` (a meaning map into forms with varying state types lives in `Type 1`, the code type
  in `Type`) and `PackSpec`.
* **Counts.**  `coinUpd`, `countUpd` (through what the label shows), `laplace`, `gridWeights`,
  `gridPosterior`, `gridPredictive`.
* **Finiteness** (task 5.4).  `countsUpTo` with `mem_countsUpTo` and `countsUpTo_length`
  (`(N + 1)(N + 2)/2` counts), `countUpd_mem` (the counts of every record of length at most `N`
  lie in the list); `reachableCodes` and `code_mem_reachableCodes` (every code that a following
  component takes at a move of `r` is in the list), all proved.
* **The order on codes** (HX-4).  `NestedSpec` with `Local`, `value`, `value_eq`, `value_unique`
  (from the core's `rankFix`), `SelfReferent` and `not_local_of_selfReferent`, proved.
* **The meaning of counts.**  `betModel` (the AI player's one-toss model), `betScore`, `betValue`;
  `laplaceCode` and `gridCode`; `packCode`.
* **Counts against the exact filter.**  `coinModel` (`r` sees only the last toss); the statement
  for task 5.4, `gridPosterior_eq_filter`, is in `Open.lean` (moved at the review, so that this
  file has no `sorry`) and is checked on an instance here by the kernel
  (`Ex.grid_eq_filter_here`).
* **Examples over ℚ**, by the kernel: `Ex.laplace_ne_gridPredictive`, the number of counts,
  `Ex.levelK` (level-k reasoning as nested codes, levels 0 to 3) and a self-referent evaluation.
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

/-! ### Codes and meaning maps -/

/-- **a code spec**: the meaning map from codes into the models they mean, over the AI player's
own signature `S₀` and state type `X₀`, fixed in advance -/
structure CodeSpec (S₀ : GameSig) (X₀ K C : Type) where
  /-- the model that a code means -/
  meaning : C → EventGameForm S₀ X₀ K

/-- the code spec of a parametric family: a code names a parameter -/
def CodeSpec.ofFamily {S₀ : GameSig} {X₀ K C Θ : Type} (family : Θ → EventGameForm S₀ X₀ K)
    (param : C → Θ) : CodeSpec S₀ X₀ K C :=
  ⟨fun c => family (param c)⟩

/-- **a meaning map into models with varying state types** lives in `Type 1`, while the code type
(and so the state type of a model that stores codes) stays in `Type` (Checkpoint 5) -/
def CodePack (S₀ : GameSig) (K : Type) : Type 1 := Σ X₀ : Type, EventGameForm S₀ X₀ K

/-- a code spec into packed models -/
structure PackSpec (S₀ : GameSig) (K C : Type) where
  /-- the packed model that a code means -/
  meaning : C → CodePack S₀ K

/-! ### Learning updates: counts -/

/-- the update of counts (heads, tails) by one observation (`none`: nothing observed) -/
def coinUpd (c : ℕ × ℕ) : Option Bool → ℕ × ℕ
  | some true => (c.1 + 1, c.2)
  | some false => (c.1, c.2 + 1)
  | none => c

/-- the update of counts by an entry of the record, through what the label shows -/
def countUpd (obs : S.Label → Option Bool) (c : ℕ × ℕ) (q : S.Label × S.A) : ℕ × ℕ :=
  coinUpd c (obs q.1)

/-- **Laplace's rule** with pseudo-counts `α`, `β`: the predictive probability of heads -/
def laplace [Semiring K] [Inv K] (α β : K) (c : ℕ × ℕ) : K :=
  ((c.1 : K) + α) * ((c.1 : K) + c.2 + α + β)⁻¹

/-- the unnormalised posterior weights of finitely many hypotheses (probability of heads, prior
weight) after the counts `c` -/
def gridWeights [Ring K] (hyps : List (K × K)) (c : ℕ × ℕ) : List K :=
  hyps.map fun h => h.2 * h.1 ^ c.1 * (1 - h.1) ^ c.2

/-- **the posterior over finitely many hypotheses** after the counts `c` -/
def gridPosterior [Ring K] [Inv K] (hyps : List (K × K)) (c : ℕ × ℕ) : List K :=
  (gridWeights hyps c).map fun w => w * (gridWeights hyps c).sum⁻¹

/-- the predictive probability of heads under the grid posterior -/
def gridPredictive [Ring K] [Inv K] (hyps : List (K × K)) (c : ℕ × ℕ) : K :=
  ((gridPosterior hyps c).zip hyps).foldr (fun q acc => q.1 * q.2.1 + acc) 0

/-! ### Finiteness of the reachable codes -/

/-- the counts with sum at most `N` -/
def countsUpTo (N : ℕ) : List (ℕ × ℕ) :=
  (List.range (N + 1)).flatMap fun n => (List.range (n + 1)).map fun h => (h, n - h)

theorem mem_countsUpTo (N : ℕ) (c : ℕ × ℕ) : c ∈ countsUpTo N ↔ c.1 + c.2 ≤ N := by
  obtain ⟨h, t⟩ := c
  simp only [countsUpTo, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨n, hn, h', hh', rfl, rfl⟩
    omega
  · intro hc
    exact ⟨h + t, by omega, h, by omega, rfl, by omega⟩

/-- **the number of counts**: `(N + 1)(N + 2)/2`, against up to `2ᴺ` records -/
theorem countsUpTo_length (N : ℕ) : 2 * (countsUpTo N).length = (N + 1) * (N + 2) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have : countsUpTo (N + 1) =
        countsUpTo N ++ (List.range (N + 2)).map fun h => (h, N + 1 - h) := by
      simp only [countsUpTo]
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.range_succ (n := N + 1)]
    rw [this, List.length_append, List.length_map, List.length_range]
    rw [Nat.mul_add, ih]
    ring

/-- the counts after a list of observations: their sum grows by at most one per entry -/
theorem coinUpd_foldl_sum (obs : List (Option Bool)) :
    ∀ c : ℕ × ℕ, (obs.foldl coinUpd c).1 + (obs.foldl coinUpd c).2 ≤ c.1 + c.2 + obs.length := by
  induction obs with
  | nil => intro c; simp
  | cons o t ih =>
    intro c
    have h1 := ih (coinUpd c o)
    have h2 : (coinUpd c o).1 + (coinUpd c o).2 ≤ c.1 + c.2 + 1 := by
      cases o with
      | none => simp [coinUpd]
      | some b => cases b <;> simp [coinUpd] <;> omega
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- **the counts of every record of length at most `N` lie in `countsUpTo N`** -/
theorem countUpd_mem (obs : S.Label → Option Bool) (rec : Record S) (N : ℕ)
    (hN : rec.length ≤ N) : rec.foldl (countUpd obs) (0, 0) ∈ countsUpTo N := by
  rw [mem_countsUpTo]
  have : rec.foldl (countUpd obs) (0, 0) = (rec.map fun q => obs q.1).foldl coinUpd (0, 0) := by
    rw [List.foldl_map]
    rfl
  rw [this]
  have := coinUpd_foldl_sum (rec.map fun q => obs q.1) (0, 0)
  simp only [List.length_map] at this
  omega

namespace EventGameForm

/-- **the codes reached at `r`'s moves from `x₀`**: the folds of the update over the records of
`ownPoints` -/
def reachableCodes [Zero K] [DecidableEq K] (G : EventGameForm S X K D) (r : S.M) (x₀ : X)
    {C : Type} (init : C) (upd : C → S.Label × S.A → C) : List C :=
  (G.ownPoints r x₀).map fun p => p.1.foldl upd init

/-- every code that a following component takes at a move of `r` reached from `x₀` is in the
list -/
theorem code_mem_reachableCodes [Zero K] [DecidableEq K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) {r : S.M} {C : Type} {comp : X → C} {upd : C → S.Label × S.A → C}
    (hc : G.ComponentFollows r comp upd) {x₀ : X} {h : List (Move S X)} {m : Move S X}
    (hh : G.IsHistory x₀ (h ++ [m])) (hm : S.owner m.e = r) :
    comp m.y ∈ G.reachableCodes r x₀ (comp x₀) upd := by
  rw [hc.eq_foldl_at hh]
  exact List.mem_map.2 ⟨_, G.mem_ownPoints r hG hh hm, rfl⟩

end EventGameForm

/-! ### The order on codes that evaluations of inner models assume (task 5.4; HX-4) -/

/-- **an evaluation of nested codes**: a depth, and the value of a code given the values of the
codes its model refers to -/
structure NestedSpec (C β : Type) where
  /-- the depth of a code -/
  depth : C → ℕ
  /-- the value of a code, given the values of codes -/
  eval : C → (C → β) → β

namespace NestedSpec

variable {C β : Type} (N : NestedSpec C β)

/-- the evaluation reads values only at codes of lower depth -/
def Local : Prop := RankLocal N.depth N.eval

/-- the value, by recursion on the depth (the core's `rankFix`) -/
def value (bot : C → β) : C → β := rankFix N.depth N.eval bot

/-- the defining equation -/
theorem value_eq (h : N.Local) (bot : C → β) (c : C) : N.value bot c = N.eval c (N.value bot) :=
  rankFix_eq h bot c

/-- uniqueness -/
theorem value_unique (h : N.Local) (bot : C → β) (v : C → β) (hv : ∀ c, v c = N.eval c v) :
    v = N.value bot :=
  rankFix_unique h bot v hv

/-- **a self-referent code**: its evaluation reads the value at the code itself -/
def SelfReferent (c : C) : Prop :=
  ∃ v v' : C → β, (∀ c', c' ≠ c → v c' = v' c') ∧ N.eval c v ≠ N.eval c v'

/-- a self-referent code has no depth under which the evaluation is local (fixed points are a
separate construction) -/
theorem not_local_of_selfReferent {c : C} (h : N.SelfReferent c) : ¬ N.Local := by
  intro hl
  obtain ⟨v, v', hvv, hne⟩ := h
  exact hne (hl c v v' fun c' hc' => hvv c' fun he => by subst he; exact lt_irrefl _ hc')

end NestedSpec

/-! ### The bet model: the meaning of a code of counts -/

namespace Mind

open EventGameForm

/-- the actions of the code's model and of the embedded toy (one action type, L3) -/
inductive Act | heads | tails | pass | go | allow | forbid
  deriving DecidableEq

namespace Bet

inductive Mv | nature | r
  deriving DecidableEq

inductive Ev | bet | toss
  deriving DecidableEq

/-- the signature of the bet model: states are what the movers see -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := Fin 7
  A := Act
  kind := fun
    | .nature => .chance
    | .r => .player
  owner := fun
    | .bet => .r
    | .toss => .nature
  menu := fun
    | .bet, _ => [.heads, .tails, .pass]
    | .toss, _ => [.go]

end Bet

/-- **the AI player's one-toss model** with probability `q` of heads: it bets heads, tails or
passes (state 0), then a toss decides (states 1 to 3); 4 is a win, 5 a loss, 6 neither -/
def betModel [Ring K] (q : K) : EventGameForm Bet.sig (Fin 7) K where
  info _ x := x
  pre x := if x = 0 then ⟨[((.bet, 0), 1)]⟩ else if x.val ≤ 3 then ⟨[((.toss, x), 1)]⟩
    else ⟨[]⟩
  land e x a := match e with
    | .bet => ⟨[(match a with | .heads => 1 | .tails => 2 | _ => 3, 1)]⟩
    | .toss => if x = 1 then ⟨[(4, q), (5, 1 - q)]⟩ else if x = 2 then ⟨[(4, 1 - q), (5, q)]⟩
        else ⟨[(6, 1)]⟩
  hold _ := WaitLaw.none
  wp _ _ := false
  rank x := if x = 0 then 2 else if x.val ≤ 3 then 1 else 0

/-- the score of a move of the bet model: +1 for a win, -1 for a loss -/
def betScore [Ring K] (m : Move Bet.sig (Fin 7)) : K :=
  if m.dst = 4 then 1 else if m.dst = 5 then -1 else 0

/-- the policy of the bet model's chance mover, and of `r` given its bet -/
def betPol [Ring K] (a : Act) : StatePolicy Bet.sig (Fin 7) K := fun e _ => match e with
  | .bet => FinDist.pure a
  | .toss => FinDist.pure .go

/-- the expected score of the bet `a` in the model with probability `q` of heads -/
def betValue [Ring K] (q : K) (a : Act) : K :=
  (Staged.linear (betModel q) (betPol a) betScore (fun _ => 1) (fun _ => 0)).value 0 0

/-- **the code spec of Laplace's rule**: counts mean the bet model with the Laplace predictive -/
def laplaceCode [Field K] (α β : K) : CodeSpec Bet.sig (Fin 7) K (ℕ × ℕ) :=
  CodeSpec.ofFamily betModel (laplace α β)

/-- **the code spec of a finite set of hypotheses**: counts mean the bet model with the grid
predictive -/
def gridCode [Field K] (hyps : List (K × K)) : CodeSpec Bet.sig (Fin 7) K (ℕ × ℕ) :=
  CodeSpec.ofFamily betModel (gridPredictive hyps)

/-- a code spec into packed models: the universe test -/
def packCode : PackSpec Bet.sig ℚ Bool :=
  ⟨fun b => ⟨Fin 7, betModel (if b then 3 / 4 else 1 / 2)⟩⟩

/-- the expected score of a bet is `2q - 1` for heads, `1 - 2q` for tails, `0` for passing -/
example : betValue (3 / 4 : ℚ) .heads = 1 / 2 ∧ betValue (3 / 4 : ℚ) .tails = -1 / 2 ∧
    betValue (3 / 4 : ℚ) .pass = 0 := by
  decide +kernel

/-! ### The coin model: counts against the exact filter -/

namespace Coin

inductive Mv | nature | r
  deriving DecidableEq

inductive Ev | draw | toss | look
  deriving DecidableEq

/-- `r` sees the last toss and the round, nothing else -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := Option Bool × ℕ
  A := Act
  kind := fun
    | .nature => .chance
    | .r => .player
  owner := fun
    | .look => .r
    | _ => .nature
  menu := fun _ _ => [.go]

/-- states: `none` before the draw; `some (i, k, b)`: hypothesis `i`, `k` tosses, and the last
toss `b` until `r` has looked -/
abbrev St : Type := Option (ℕ × ℕ × Option Bool)

/-- what `r`'s label shows -/
def obs (l : sig.Label) : Option Bool := if l.1 = .look then l.2.1 else none

/-- the hypothesis of a state -/
def hypOf : St → ℕ
  | some (i, _, _) => i
  | none => 0

end Coin

/-- **the coin model**: chance draws the hypothesis `i` with its prior weight, then `N` tosses
with probability `pᵢ` of heads; `r` looks after each toss and sees only that toss -/
def coinModel [Ring K] (hyps : List (K × K)) (N : ℕ) : EventGameForm Coin.sig Coin.St K where
  info := fun
    | .r, some (_, k, b) => (b, k)
    | _, _ => (none, 0)
  pre := fun
    | none => ⟨[((.draw, none), 1)]⟩
    | some (i, k, none) => if k < N then ⟨[((.toss, some (i, k, none)), 1)]⟩ else ⟨[]⟩
    | some (i, k, some b) => ⟨[((.look, some (i, k, some b)), 1)]⟩
  land e x _ := match e, x with
    | .draw, _ =>
      ⟨(List.range hyps.length).map fun i => (some (i, 0, none), (hyps.getD i (0, 0)).2)⟩
    | .toss, some (i, k, _) =>
      ⟨[(some (i, k + 1, some true), (hyps.getD i (0, 0)).1),
        (some (i, k + 1, some false), 1 - (hyps.getD i (0, 0)).1)]⟩
    | .look, some (i, k, _) => ⟨[(some (i, k, none), 1)]⟩
    | _, _ => ⟨[]⟩
  hold _ := WaitLaw.none
  wp _ _ := false
  rank := fun
    | none => 2 * N + 2
    | some (_, k, none) => 2 * (N - k)
    | some (_, k, some _) => 2 * (N - k) + 1

/-- the coin model's only policy -/
def coinPol [Semiring K] : StatePolicy Coin.sig Coin.St K := fun _ _ => FinDist.pure .go

/-! ### Examples over ℚ, by the kernel -/

namespace Ex

/-- two hypotheses: fair and biased, prior 1/2 each -/
def hyps : List (ℚ × ℚ) := [(1 / 2, 1 / 2), (3 / 4, 1 / 2)]

/-- **the statement `gridPosterior_eq_filter` on an instance**: after heads, tails, heads the
filter gives 8/17 to the fair coin and 9/17 to the biased one, as the grid posterior of the counts
(2, 1) does (an instance checked by the kernel, not a proof) -/
theorem grid_eq_filter_here :
    (coinModel hyps 3).bayesFilter coinPol .r none
        [((.look, (some true, 1)), .go), ((.look, (some false, 2)), .go)] (.look, (some true, 3))
        (some (0, 3, some true)) = 8 / 17 ∧
      (coinModel hyps 3).bayesFilter coinPol .r none
        [((.look, (some true, 1)), .go), ((.look, (some false, 2)), .go)] (.look, (some true, 3))
        (some (1, 3, some true)) = 9 / 17 ∧
      gridPosterior hyps (2, 1) = [8 / 17, 9 / 17] := by
  rw [EventGameForm.bayesFilter_apply, EventGameForm.bayesFilter_apply]
  decide +kernel

/-- **the Laplace predictive is not the grid predictive**: before any toss, 1/2 against 5/8 -/
theorem laplace_ne_gridPredictive : laplace (1 : ℚ) 1 (0, 0) ≠ gridPredictive hyps (0, 0) := by
  decide +kernel

/-- the number of counts after at most 20 observations: 231, against `2²⁰` sequences -/
example : (countsUpTo 20).length = 231 := by decide +kernel

/-- **level-k reasoning as nested codes**: in a 2 × 2 anti-coordination game, level 0 plays 0 and
level `k + 1` best-responds to level `k`; the depth is the level -/
def levelK : NestedSpec ℕ (Fin 2) where
  depth := id
  eval k v := match k with
    | 0 => 0
    | k + 1 => if v k = 0 then 1 else 0

theorem levelK_local : levelK.Local := by
  intro k v v' h
  cases k with
  | zero => rfl
  | succ k =>
    have hk : v k = v' k := h k (by simp [levelK])
    simp only [levelK, hk]

/-- the levels 0 to 3 play 0, 1, 0, 1 -/
example : (List.range 4).map (levelK.value fun _ => 0) = [0, 1, 0, 1] := by decide +kernel

/-- a self-referent evaluation is not local -/
example : ¬ (⟨fun _ => 0, fun c v => v c⟩ : NestedSpec Bool Bool).Local :=
  NestedSpec.not_local_of_selfReferent _
    (c := true) ⟨fun _ => true, fun c => !c, fun c hc => by simp_all, by simp⟩

end Ex

end Mind

end SafeAgents
