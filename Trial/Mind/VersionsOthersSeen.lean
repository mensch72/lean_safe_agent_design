import SafeAgents.Mind.InferenceRealInfo
import SafeAgents.Mind.Belief

/-!
# What the agent perceives of the moves of others counts, too

In the library the predicted cost of an action reads what the agent perceives of its own move.  Here
it reads the list of all that the agent perceives from its move on until its next one, also of the
moves of others (`costWithOthers`).

This needs no new theory: it is the present cost in another model, where all moves up to the agent's
next one are merged into one move, and the state records what was perceived since the agent's last
move (`efeCost_merged`).  The merged model is a proper one if the first model is: its plays end
(`merged_rankLaw`).  So all results on the present cost hold for this version, too, with lists of
perceptions in the place of single ones.
-/

namespace SafeAgents

namespace Mind

namespace OthersSeen

variable {S : GameSig} {X K D Ω : Type}

/-- The states of the merged model: a state, the agent's move that is due there (the kind of event
and the state just before it), or nothing if the play has ended, and the list of what the agent has
perceived since its last move.

* `S`, `X`, `Ω`: the signature, the states and what is perceived of one move -/
abbrev Due (S : GameSig) (X Ω : Type) : Type := X × Option (S.E × X) × List Ω

/-- The state just before the move that is due.

* `S`, `X`, `Ω`: the signature, the states and what is perceived of one move
* `s`: a state of the merged model

The result is this state; if the play has ended, the state at the end. -/
def before (s : Due S X Ω) : X :=
  match s.2.1 with
  | some p => p.2
  | none => s.1

/-- **The moves of others until the agent's next move is due.**

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and
  what is perceived of one move
* `[Semiring K]`: the arithmetic
* `G`, `see`, `r`: the model; what the agent perceives of each move, its own or another's; the agent
* `σ`: the behaviour of all, of which only that of the others is used
* `l`: what the agent has perceived so far

The arguments after the agent are a bound on the number of moves, the present state and this list.
The result is the law of the state of the merged model that is reached. -/
def upToNext [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (r : S.M) : ℕ → X → List Ω → FinDist K (Due S X Ω)
  | 0, x, l => FinDist.pure (x, none, l)
  | n + 1, x, l =>
    if (G.pre x).entries.isEmpty then FinDist.pure (x, none, l)
    else (G.pre x).bind fun p =>
      if S.owner p.1 = r then FinDist.pure (x, some p, l)
      else (σ p.1 p.2).bind fun a => (G.land p.1 p.2 a).bind fun x' =>
        upToNext G σ see r n x' (l ++ [see p.1 p.2 a x'])

/-- All that the agent perceives from its move on until its next one.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and
  what is perceived of one move
* `[Semiring K]`: the arithmetic
* `G`, `σ`, `see`, `r`, `n`: the model; the behaviour of all; what the agent perceives of each move,
  its own or another's; the agent; a bound on the number of moves of others between two of its own
* `e`, `y`, `a`: its move: the kind of event, the state just before it, and the action

The result is the law of the list; its first element is what it perceives of its own move. -/
def heard [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (r : S.M) (n : ℕ) (e : S.E) (y : X) (a : S.A) : FinDist K (List Ω) :=
  (G.land e y a).bind fun x' => (upToNext G σ see r n x' [see e y a x']).map fun s => s.2.2

/-- **The cost of an action if what is perceived of the moves of others counts, too**: the risk of
the predicted list of perceptions, plus its mean entropy where the state before the move is known.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and
  what is perceived of one move
* `[Ring K]`: the arithmetic
* `G`, `σ`, `see`, `r`, `n`: the model; the behaviour of all; what the agent perceives of each move,
  its own or another's; the agent; a bound on the number of moves of others between two of its own
* `lg`: the logarithm
* `pref`: the weights that say which lists of perceptions the agent prefers
* `e`, `d`, `a`: the kind of event, the belief about the state just before it, and the action

The result is a number. -/
noncomputable def costWithOthers [Ring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (r : S.M) (n : ℕ) (lg : K → K) (pref : List Ω → K) (e : S.E)
    (d : FinDist K X) (a : S.A) : K :=
  riskWith lg pref (d.bind fun y => heard G σ see r n e y a).toFinsupp
    + d.expect fun y => entWith lg (heard G σ see r n e y a).toFinsupp

open Classical in
/-- **The merged model**: a move is the agent's move with all moves of others after it, until its
next one is due.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and
  what is perceived of one move
* `[Semiring K]`: the arithmetic
* `G`, `σ`, `see`, `r`, `n`: the model; the behaviour of all; what the agent perceives of each move,
  its own or another's; the agent; a bound on the number of moves of others between two of its own
* `hold`: the waiting time of each merged move; no cost here reads it

The result is the model. -/
noncomputable def merged [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (r : S.M) (n : ℕ) (hold : Move S (Due S X Ω) → D) :
    EventGameForm S (Due S X Ω) K D where
  info i s := G.info i (before s)
  pre s := match s.2.1 with
    | some p => if (G.pre s.1).Charges p then FinDist.pure (p.1, s) else FinDist.zero
    | none => FinDist.zero
  land e s a := (G.land e (before s) a).bind fun x' =>
    upToNext G σ see r n x' [see e (before s) a x']
  hold := hold
  wp e s := G.wp e (before s)
  rank s := match s.2.1 with
    | some _ => G.rank s.1 + 1
    | none => 0

/-- What the agent perceives of a merged move: the list that the state after it records.

* `S`, `X`, `Ω`: the signature, the states and what is perceived of one move

The result is this statement. -/
def seeAll : Sensor S (Due S X Ω) (List Ω) := fun _ _ _ s => s.2.2

/-- **The cost with the moves of others is the present cost in the merged model.**

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and
  what is perceived of one move
* `[Ring K]`: the arithmetic
* `G`, `σ`, `see`, `r`, `n`, `lg`, `pref`: the model, the behaviour of all, what the agent perceives
  of each move, its own or another’s, the agent, a bound on the number of moves of others between
  two of its own, the logarithm and the weights that say which lists of perceptions the agent
  prefers
* `hold`: the waiting times of the merged moves
* `e`, `b`, `a`: the kind of event, a belief about the state of the merged model, and the action

The result is the equation. -/
theorem efeCost_merged [Ring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (r : S.M) (n : ℕ) (hold : Move S (Due S X Ω) → D) (lg : K → K)
    (pref : List Ω → K) (e : S.E) (b : FinDist K (Due S X Ω)) (a : S.A) :
    efeCostAt (merged G σ see r n hold) seeAll lg pref e b a
      = costWithOthers G σ see r n lg pref e (b.map before) a := by
  have h : ∀ s, ownObs (merged G σ see r n hold) seeAll e s a
      = heard G σ see r n e (before s) a := fun s => FD.map_bind _ _ _
  rw [costWithOthers, FinDist.expect_map, FD.bind_map, efeCostAt]
  simp only [h]
  rfl

/-- The moves of others do not lead back to states of a higher rank.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and
  what is perceived of one move
* `[Semiring K]`: the arithmetic
* `G`, `σ`, `see`, `r`, `n`: the model, the behaviour of all, what the agent perceives of each move,
  its own or another's, the agent and a bound on the number of moves of others between two of its
  own
* `hG`: the hypothesis that each move of the first model leads to a lower rank
* `hσ`: the hypothesis that the behaviour keeps to the menus
* `x`, `l`, `s`: the present state, what was perceived so far, and a state that can be reached
* `hs`: the hypothesis that it can be reached

The result is the inequality between the ranks. -/
theorem rank_upToNext [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (see : Sensor S X Ω) (r : S.M) (n : ℕ) (x : X)
    (l : List Ω) (s : Due S X Ω) (hs : (upToNext G σ see r n x l).Charges s) :
    G.rank s.1 ≤ G.rank x := by
  induction n generalizing x l with
  | zero => rw [(FinDist.Charges.of_pure hs : s = _)]
  | succ n ih =>
    rw [upToNext] at hs
    split_ifs at hs with h0
    · rw [(FinDist.Charges.of_pure hs : s = _)]
    · obtain ⟨p, hp, hs⟩ := FinDist.Charges.of_bind hs
      split_ifs at hs with hr
      · rw [(FinDist.Charges.of_pure hs : s = _)]
      · obtain ⟨a, ha, hs⟩ := FinDist.Charges.of_bind hs
        obtain ⟨x', hx', hs⟩ := FinDist.Charges.of_bind hs
        exact (ih x' _ hs).trans (hG ⟨x, p.1, p.2, a, x'⟩ ⟨hp, hσ p.1 p.2 a ha, hx'⟩).le

/-- **The merged model is a proper model**: each of its moves leads to a lower rank.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and
  what is perceived of one move
* `[Semiring K]`: the arithmetic
* `G`, `σ`, `see`, `r`, `n`: the model, the behaviour of all, what the agent perceives of each move,
  its own or another’s, the agent and a bound on the number of moves of others between two of its
  own
* `hG`: the hypothesis that this holds for the first model
* `hσ`: the hypothesis that the behaviour keeps to the menus
* `hold`: the waiting times of the merged moves

The result is this fact. -/
theorem merged_rankLaw [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (see : Sensor S X Ω) (r : S.M) (n : ℕ)
    (hold : Move S (Due S X Ω) → D) : (merged G σ see r n hold).RankLaw := by
  rintro ⟨⟨x, o, l⟩, e, y, a, ⟨x₂, o₂, l₂⟩⟩ ⟨h1, h2, h3⟩
  cases o with
  | none => obtain ⟨w, hw, -⟩ := h1; exact absurd hw (by simp [merged, FinDist.zero])
  | some p =>
    simp only [merged] at h1
    split_ifs at h1 with hc
    · have h4 := FinDist.Charges.of_pure h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      cases o₂ with
      | none => exact Nat.succ_pos _
      | some q =>
        obtain ⟨x', hx', hs⟩ := FinDist.Charges.of_bind h3
        exact Nat.succ_lt_succ ((rank_upToNext G hG σ hσ see r n x' _ _ hs).trans_lt
          (hG ⟨x, p.1, p.2, a, x'⟩ ⟨hc, h2, hx'⟩))
    · obtain ⟨w, hw, -⟩ := h1; exact absurd hw (by simp [FinDist.zero])

end OthersSeen

end Mind

end SafeAgents
