import Trial.Aspiration.VersionsSureRule

/-!
# Which aspirations can be met in every single play

This file is about aspirations that are met by the total of every possible play, not only by the
mean value.  `VersionsSure.lean` has the backward recursion `SetSpec.sure`, which asks each branch
of chance to stay inside.

* `mem_sure_iff_exists_policy`: **some policy that knows all that has happened makes every possible
  play end with a total inside the set exactly if the recursion keeps this set**.
* `mem_sure_iff_exists_pure_policy`: lots do not help here; policies without lots reach the same
  sets.
* `mem_sure_iff_sureRule`: one rule serves every start and every aspiration that can be met in
  every play.  It remembers its present aspiration and the last state, and it hands each branch the
  old aspiration less what the move brought (`SetSpec.sureRule`).
* `AspRule.allPlaysIn_iff_handed`: for every rule, all plays have their totals in the set exactly
  if each play ends in a state whose value lies in the aspiration handed on to there.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V Λ : Type} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {G : EventGameForm S X K D}

/-! ### One rule for every start and every aspiration -/

/-- **The rule that hands each branch the old aspiration less what the move brought.**  Its label is
the last state together with the present aspiration.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars
  and of the vectors
* `G`: the event game form
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `contV`: the value of a terminal state

The result is a rule with the labels `X × Set V`: the draw writes the state from which the move
came, the landing writes the landing state and the new aspiration. -/
noncomputable def SetSpec.sureRule (P : SetSpec G V) (contV : X → V) :
    AspRule S X K V (X × Set V) where
  mean := Prod.snd
  pol ℓ := P.surePol contV ℓ.1 ℓ.2
  updDraw ℓ x _ _ := (x, ℓ.2)
  updLand ℓ e y a x' := (x', P.less ⟨ℓ.1, e, y, a, x'⟩ ℓ.2)

section Rule

variable [IsStrictOrderedRing K] [WaitWF D]

/-- The rule meets in every play each aspiration that the recursion keeps.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic of the scalars and of the vectors
* `G`: the event game form
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `hσ`: the hypothesis that the policy of the others is a policy at the draws
* `contV`: the value of a terminal state
* `x`: the start state
* `x₁`: the state in the label at the start; the rule does not read it
* `ℰ`: the aspiration at the start
* `h`: the hypothesis that the recursion keeps `ℰ` at `x`

The result is that every play of the rule from `x` with the aspiration `ℰ` has its total in `ℰ`. -/
theorem sureRule_allPlaysIn (hG : G.WF) (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G)
    (contV : X → V) {x : X} (x₁ : X) {ℰ : Set V} (h : ℰ ∈ P.sure contV x) :
    (P.sureRule contV).AllPlaysIn P contV (x, (x₁, ℰ)) ℰ := by
  refine (P.sureRule contV).allPlaysIn_mean hG
    (fun ℓ => (surePol_pureOn P contV ℓ.1 ℓ.2).1.atDraws) P hσ contV
    (fun x ℓ => ℓ.2 ∈ P.sure contV x) (fun x ℓ hx => ⟨?_, fun p _ a _ x' _ => subset_rfl⟩)
    (fun x ℓ hx p hp a ha x' hx' => ?_) x (x₁, ℰ) h
  · exact ((mem_sure_iff P contV hG.rank_lt hσ.onMenu x _).1 hx).1
  · have hs := ((mem_sure_iff P contV hG.rank_lt hσ.onMenu x _).1 hx).2 p hp
    simp only [AspRule.policy, SetSpec.sureRule] at ha ⊢
    split_ifs at ha with hf
    · exact surePol_spec P contV (hs.1 hf) ha hx'
    · exact hs.2 (by simpa using hf) a ha x' hx'

/-- **One rule for every start and every aspiration**: the recursion keeps `ℰ` at `x` exactly if
every play of `P.sureRule contV` from `x` with the aspiration `ℰ` has its total in `ℰ`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic of the scalars and of the vectors
* `G`: the event game form
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `hσ`: the hypothesis that the policy of the others is a policy at the draws
* `contV`: the value of a terminal state
* `x`: the start state
* `x₁`: the state in the label at the start; the rule does not read it
* `ℰ`: the aspiration at the start

The result is the equivalence. -/
theorem mem_sure_iff_sureRule (hG : G.WF) (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G)
    (contV : X → V) (x x₁ : X) (ℰ : Set V) :
    ℰ ∈ P.sure contV x ↔ (P.sureRule contV).AllPlaysIn P contV (x, (x₁, ℰ)) ℰ :=
  ⟨sureRule_allPlaysIn hG P hσ contV x₁,
    fun h => h.mem_sure hG (fun ℓ => (surePol_pureOn P contV ℓ.1 ℓ.2).1.atDraws) hσ⟩

end Rule

/-! ### Policies that know all that has happened -/

/-- **The aspiration handed on along a play**: after each move the old one less what the move
brought.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars
  and of the vectors
* `G`: the event game form
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `ℰ`: the aspiration at the start
* `h`: the moves made so far

The result is a set of values, the aspiration for what is still to come. -/
def SetSpec.handed (P : SetSpec G V) (ℰ : Set V) (h : List (Move S X)) : Set V :=
  h.foldl (fun ℰ m => P.less m ℰ) ℰ

section History

variable [IsStrictOrderedRing K] [WaitWF D]

/-- **A policy without lots for each aspiration that the recursion keeps.**

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic of the scalars and of the vectors
* `G`: the event game form
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `hσ`: the hypothesis that the policy of the others is a policy at the draws
* `contV`: the value of a terminal state
* `x₀`: the start state
* `ℰ`: the aspiration
* `h`: the hypothesis that the recursion keeps `ℰ` at `x₀`

The result is a policy that knows all moves so far and draws no lots, such that every possible play
from `x₀` has its total in `ℰ`. -/
theorem exists_pure_policy_of_mem_sure (hG : G.WF) (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G)
    (contV : X → V) (x₀ : X) {ℰ : Set V} (h : ℰ ∈ P.sure contV x₀) :
    ∃ pol : List (Move S X) → StatePolicy S X K, (∀ t, PureOn G (pol t)) ∧
      (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).AllPlaysIn P contV (x₀, []) ℰ := by
  refine ⟨fun t => P.surePol contV (endState x₀ t) (P.handed ℰ t),
    fun t => surePol_pureOn P contV _ _, ?_⟩
  have key := (AspRule.ofHistory x₀ (P.handed ℰ)
      fun t => P.surePol contV (endState x₀ t) (P.handed ℰ t)).allPlaysIn_mean hG
    (fun t => (surePol_pureOn P contV _ _).1.atDraws) P hσ contV
    (fun x t => endState x₀ t = x ∧ P.handed ℰ t ∈ P.sure contV x)
    (fun x t hx => ⟨?_, fun p _ a _ x' _ => ?_⟩) (fun x t hx p hp a ha x' hx' => ?_) x₀ [] ⟨rfl, h⟩
  · exact key
  · exact ((mem_sure_iff P contV hG.rank_lt hσ.onMenu x _).1 hx.2).1
  · simp only [AspRule.ofHistory, SetSpec.handed, List.foldl_append, List.foldl_cons,
      List.foldl_nil, hx.1]
    exact subset_rfl
  · have hs := ((mem_sure_iff P contV hG.rank_lt hσ.onMenu x _).1 hx.2).2 p hp
    refine ⟨endState_append_singleton _ _ _, ?_⟩
    simp only [AspRule.ofHistory, SetSpec.handed, List.foldl_append, List.foldl_cons,
      List.foldl_nil, hx.1]
    simp only [AspRule.policy, AspRule.ofHistory, hx.1] at ha
    split_ifs at ha with hf
    · exact surePol_spec P contV (hs.1 hf) ha hx'
    · exact hs.2 (by simpa using hf) a ha x' hx'

/-- **Aspirations met in every single play**: some policy that knows all that has happened makes
every possible play from `x₀` end with a total inside `ℰ` exactly if the backward recursion that
asks each branch of chance to stay inside keeps `ℰ` at `x₀`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic of the scalars and of the vectors
* `G`: the event game form
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `hσ`: the hypothesis that the policy of the others is a policy at the draws
* `contV`: the value of a terminal state
* `x₀`: the start state
* `ℰ`: the aspiration, any set of values

The result is the equivalence. -/
theorem mem_sure_iff_exists_policy (hG : G.WF) (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G)
    (contV : X → V) (x₀ : X) (ℰ : Set V) :
    ℰ ∈ P.sure contV x₀ ↔
      ∃ pol : List (Move S X) → StatePolicy S X K, (∀ t, (pol t).IsPolicyAtDraws G) ∧
        (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).AllPlaysIn P contV (x₀, []) ℰ := by
  constructor
  · intro h
    obtain ⟨pol, hp, ha⟩ := exists_pure_policy_of_mem_sure hG P hσ contV x₀ h
    exact ⟨pol, fun t => (hp t).1.atDraws, ha⟩
  · rintro ⟨pol, hp, ha⟩
    exact ha.mem_sure hG hp hσ

/-- **Lots do not help**: policies without lots meet in every play the same aspirations.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic of the scalars and of the vectors
* `G`: the event game form
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `hσ`: the hypothesis that the policy of the others is a policy at the draws
* `contV`: the value of a terminal state
* `x₀`: the start state
* `ℰ`: the aspiration, any set of values

The result is the equivalence, as in `mem_sure_iff_exists_policy`, with policies that take one
action for sure wherever they choose. -/
theorem mem_sure_iff_exists_pure_policy (hG : G.WF) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (x₀ : X) (ℰ : Set V) :
    ℰ ∈ P.sure contV x₀ ↔
      ∃ pol : List (Move S X) → StatePolicy S X K, (∀ t, PureOn G (pol t)) ∧
        (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).AllPlaysIn P contV (x₀, []) ℰ :=
  ⟨exists_pure_policy_of_mem_sure hG P hσ contV x₀,
    fun ⟨_, hp, ha⟩ => ha.mem_sure hG (fun t => (hp t).1.atDraws) hσ⟩

/-- **Meeting an aspiration in every play is handing it on to every branch**: for every rule, all
plays have their totals in `ℰ` exactly if each play ends in a state whose value lies in the
aspiration that is handed on to there, each time the old one less what the move brought.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `Λ`: the labels, the memory of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic of the scalars and of the vectors
* `G`: the event game form
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `r`: the rule of the free movers
* `hr`: the hypothesis that the rule is a policy at the draws, for every label
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `hσ`: the hypothesis that the policy of the others is a policy at the draws
* `contV`: the value of a terminal state
* `z`: the start state with the label at the start
* `ℰ`: the aspiration at the start

The result is the equivalence. -/
theorem AspRule.allPlaysIn_iff_handed (hG : G.WF) (r : AspRule S X K V Λ)
    (hr : ∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (z : X × Λ) (ℰ : Set V) :
    r.AllPlaysIn P contV z ℰ ↔
      ∀ h, ((r.form G).pathLawFrom (r.policy P.free P.σ) z).Charges h →
        contV (endState z h).1 ∈ P.handed ℰ (h.map Move.forget) := by
  have hterm : ∀ z : X × Λ, (r.form G).isTerminal z = G.isTerminal z.1 := fun z =>
    G.augment_isTerminal _ _ z
  have key : ∀ (h : List (Move S (X × Λ))) (z : X × Λ) (ℰ : Set V),
      (r.form G).isTerminal (endState z h) = true →
      (playTotal (r.form G) (fun m => P.cm m.forget) (fun m => P.κ m.forget)
          (fun z => contV z.1) z h ∈ ℰ ↔
        contV (endState z h).1 ∈ P.handed ℰ (h.map Move.forget)) := by
    intro h
    induction h with
    | nil =>
      intro z ℰ ht
      have ht' : (r.form G).isTerminal z = true := by simpa [endState] using ht
      simp [playTotal, SetSpec.handed, endState, ht']
    | cons m t ih =>
      intro z ℰ ht
      rw [endState_cons] at ht ⊢
      exact ih m.dst (P.less m.forget ℰ) ht
  refine forall₂_congr fun h hh => key h z ℰ ?_
  exact (((r.form G).charges_pathLawFrom_iff (Mind.augment_wf G _ _ hG)
    (policy_atDraws r hr P.free hσ) z h).1 hh).2.1

end History

end Aspiration

end SafeAgents
