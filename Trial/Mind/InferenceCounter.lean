import Trial.Mind.Inference

/-!
# Trial: a fixed procedure whose sophisticated value is not its linear value (plan task 2.7)

The claim `SophFixedEqLinear` (the statement `sophFixed_eq_linear` of plan task 2.7, verbatim) is
false: `not_sophFixedEqLinear`.  The hypothesis that every memory is the belief given the memory
reads a memory as a measure, where entries of one state with the weights 1 and −1 cancel; the
hypothesis that the rule believes only successors reads the list, where they do not.  Such
entries let one memory occur at two times of different plays, and the horizon that is left at the
later time is too short for the states of the earlier time.

* The counter-model `Phantom`: the chain 3 → 2 → 1 → 0, a sensor that shows the agent its own
  action (`false` or `true`, 1/2 each), the start state 2 and the cost 1 of every move.
* `Phantom.rule_succ`, `Phantom.rule_isBeliefAt`: the two hypotheses hold.
* `Phantom.values`: the linear value is 2, the sophisticated value at the horizon 2 (the rank of
  the start) is 7/4, and at the horizon 3 it is 2.

The repairs are in `Trial/Mind/InferenceFixed.lean`: every state that the start memory lists has a
rank at most the horizon (`sophFixed_eq_linear_of_rank_le`); or the second hypothesis reads the
measure as the first does (`sophFixed_eq_linear_of_support`); or the start memory is non-negative
(`sophFixed_eq_linear_of_nonNeg`).  Here the start memory lists the state 3, of rank one above the
horizon, so the bound of the first repair cannot be raised by one (`Phantom.rank_le_succ`).
-/

namespace SafeAgents
namespace Mind

open EventGameForm

/-- **claim (false, `not_sophFixedEqLinear`): the sophisticated value of a fixed procedure is its
linear value**, for every rule whose memories are beliefs given the memory (`IsBeliefAt`) and that
believes only successors at `(G, σ, see)`, at a horizon at least the rank of the start.

It has no parameters; the result is the proposition, closed over the signature, the model, the
ordered field of weights, the module of values, the rule, the cost, the procedure, the start state
and memory and the horizon.  Its repairs are `sophFixed_eq_linear_of_rank_le`,
`sophFixed_eq_linear_of_support` and `sophFixed_eq_linear_of_nonNeg`. -/
def SophFixedEqLinear : Prop :=
  ∀ {S : GameSig} {X K D Ω : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq (FinDist K X)] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A) (_hG : G.WF) (_hσ : σ.IsPolicyAtDraws G)
    (_hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (_hU : ∀ b ω x', (U G σ see b ω).Charges x' → ∃ x, b.Charges x ∧ G.Succ x x')
    (x₀ : X) (b₀ : FinDist K X)
    (_hbel : IsBeliefAt (withMind G see (U G σ see)) (mindPolicy G r pol σ) (x₀, b₀) Prod.snd
      Prod.fst id)
    (n : ℕ) (_hn : G.rank x₀ ≤ n),
    fixedValue G σ see U r cost pol (x₀, b₀) = sophFixed G σ see U r cost pol n b₀

namespace Phantom

/-- the signature: one mover, the agent, with one event type, one information state and the
actions `false` and `true`.  It has no parameters; the result is the signature. -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Bool
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [false, true]

/-- **the chain** 3 → 2 → 1 → 0: every action leads to the next lower state; 0 is terminal.
It has no parameters; the result is a form on `Fin 4` over `sig`, weights in `ℚ`. -/
def game : EventGameForm sig (Fin 4) ℚ where
  info := fun _ _ => ()
  pre x := if x = 0 then ⟨[]⟩ else FinDist.pure ((), x)
  land _ y _ := FinDist.pure ⟨y.val - 1, by omega⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank x := x.val

/-- the form is well formed, by the checker.  It has no parameters; the result is `game.WF`. -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- the sensor shows the action.  It has no parameters; the result is a sensor with the readings
`Bool`. -/
def see : Sensor sig (Fin 4) Bool := fun _ _ a _ => a

/-- 1/2 on each action.  It has no parameters; the result is a weighted list of actions. -/
def fair : FinDist ℚ Bool := ⟨[(false, 1 / 2), (true, 1 / 2)]⟩

/-- the self-model: 1/2 on each action.  It has no parameters; the result is a state policy. -/
def unif : StatePolicy sig (Fin 4) ℚ := fun _ _ => fair

/-- the procedure: 1/2 on each action, for every memory.  It has no parameters; the result is a
procedure. -/
def proc : FinDist ℚ (Fin 4) → sig.E → sig.B → FinDist ℚ sig.A := fun _ _ _ => fair

/-- the cost 1 of every move.  It has no parameters; the result is a cost. -/
def cost : FinDist ℚ (Fin 4) → sig.E → sig.B → sig.A → ℚ := fun _ _ _ _ => 1

/-- equality of memories, by their lists.  It has no parameters; the result is an instance of
`DecidableEq (FinDist ℚ (Fin 4))`. -/
instance decEqFinDist : DecidableEq (FinDist ℚ (Fin 4)) := fun a b =>
  decidable_of_iff (a.entries = b.entries) FinDist.ext_iff.symm

/-- **the start memory**: as a measure the point mass at 2; its list has cancelling entries of the
states 3 and 1.  It has no parameters; the result is a weighted list of states. -/
def b₀ : FinDist ℚ (Fin 4) := ⟨[(2, 1), (3, 1), (3, -1), (1, 1), (1, -1)]⟩

/-- **the memory that occurs at two times**: after the reading `true` (the state is 1) and after
two moves that begin with `false` (the state is 0).  It has no parameters; the result is a
weighted list of states. -/
def bTwice : FinDist ℚ (Fin 4) := ⟨[(1, 1 / 2), (0, 1 / 2)]⟩

/-- the memory after the reading `false`: as a measure the point mass at 1; its list has
cancelling entries of the state 2.  It has no parameters; the result is a weighted list. -/
def bFalse : FinDist ℚ (Fin 4) := ⟨[(1, 1), (2, 1), (2, -1)]⟩

/-- the memory after `bTwice`: the point mass at 0.  It has no parameters; the result is a
weighted list of states. -/
def bEnd : FinDist ℚ (Fin 4) := ⟨[(0, 1)]⟩

/-- **the updating rule**: `b₀` goes to `bTwice` after `true` and to `bFalse` after `false`,
`bFalse` to `bTwice`, `bTwice` to `bEnd`, every other memory to the zero list.  It has no
parameters; the result is an updating rule. -/
def rule : UpdateRule sig (Fin 4) ℚ (WaitLaw ℚ) Bool := fun _ _ _ b ω =>
  if b = b₀ then (if ω then bTwice else bFalse) else if b = bFalse then bTwice
    else if b = bTwice then bEnd else ⟨[]⟩

/-- the memories that occur, and the zero list.  It has no parameters; the result is a list of
memories. -/
def mems : List (FinDist ℚ (Fin 4)) := [b₀, bTwice, bFalse, bEnd, ⟨[]⟩]

/-- the self-model is a policy at the draws.  It has no parameters; the result is
`unif.IsPolicyAtDraws game`. -/
theorem unif_isPolicy : unif.IsPolicyAtDraws game :=
  ⟨fun _ _ a _ => show a ∈ [false, true] by cases a <;> decide, fun _ _ _ _ =>
    (FinDist.isProbB_iff fair).1 (by decide +kernel)⟩

/-- the procedure is a policy for every memory.

* `μ`: the memory

The result is `Profile.IsPolicy (proc μ)`. -/
theorem proc_isPolicy (μ : FinDist ℚ (Fin 4)) : Profile.IsPolicy (S := sig) (proc μ) :=
  ⟨fun _ _ a _ => show a ∈ [false, true] by cases a <;> decide, fun _ _ _ =>
    (FinDist.isProbB_iff fair).1 (by decide +kernel)⟩

/-- **the rule believes only successors**, read on the lists.

* `b`: the memory
* `ω`: the reading
* `x'`: the state
* `h`: the updated memory charges `x'`

The result is a state charged by `b` with a move to `x'`. -/
theorem rule_succ (b : FinDist ℚ (Fin 4)) (ω : Bool) (x' : Fin 4)
    (h : (rule game unif see b ω).Charges x') : ∃ x, b.Charges x ∧ game.Succ x x' := by
  simp only [← mem_succStates]
  unfold rule at h
  split_ifs at h with h1 h2 h3 h4
  · subst h1; revert x'; decide +kernel
  · subst h1; revert x'; decide +kernel
  · subst h3; revert x'; decide +kernel
  · subst h4; revert x'; decide +kernel
  · obtain ⟨w, hw, -⟩ := h
    exact absurd hw (List.not_mem_nil)

/-- the memories that occur are closed under the rule.

* `b`: the memory
* `hb`: `b` is in the list
* `ω`: the reading

The result is that the updated memory is in the list. -/
theorem rule_mem (b : FinDist ℚ (Fin 4)) (hb : b ∈ mems) (ω : Bool) :
    rule game unif see b ω ∈ mems := by
  revert ω
  have : ∀ b ∈ mems, ∀ ω, rule game unif see b ω ∈ mems := by decide +kernel
  exact this b hb

/-- **every memory is the belief given the memory**, read on the measures.  It has no parameters;
the result is `IsBeliefAt` on the form with a mind from `(2, b₀)`. -/
theorem rule_isBeliefAt :
    IsBeliefAt (withMind game see (rule game unif see)) (mindPolicy game () proc unif)
      (2, b₀) Prod.snd Prod.fst id := by
  have hR := withMind_rankLaw game see (rule game unif see) game_wf.rank_lt
  have hM := (mindPolicy_isPolicyAtDraws game see (rule game unif see) () proc unif
    proc_isPolicy unif_isPolicy).onMenu
  intro μ
  unfold IsPosteriorOf
  intro x
  rw [mass_map_fibre, map_fibre_apply, linearCombination_occ, linearCombination_occ,
    ← linList_eq _ hR _ hM _ 3 (2, b₀) (by decide +kernel),
    ← linList_eq _ hR _ hM _ 3 (2, b₀) (by decide +kernel), id, FinDist.toFinsupp_apply]
  by_cases h : μ ∈ mems
  · revert x
    have : ∀ μ ∈ mems, ∀ x : Fin 4, μ.weight x
        * ((if ((2, b₀) : Fin 4 × FinDist ℚ (Fin 4)).2 = μ then (1 : ℚ) else 0)
          + linList (withMind game see (rule game unif see)) (mindPolicy game () proc unif)
              (fun m => if m.dst.2 = μ then 1 else 0) 3 (2, b₀))
        = (if ((2, b₀) : Fin 4 × FinDist ℚ (Fin 4)).2 = μ
              ∧ ((2, b₀) : Fin 4 × FinDist ℚ (Fin 4)).1 = x then (1 : ℚ) else 0)
          + linList (withMind game see (rule game unif see)) (mindPolicy game () proc unif)
              (fun m => if m.dst.2 = μ ∧ m.dst.1 = x then 1 else 0) 3 (2, b₀) := by
      decide +kernel
    exact this μ h
  · have hP : ∀ m, (withMind game see (rule game unif see)).IsMove m →
        m.src.2 ∈ mems → m.dst.2 ∈ mems := fun m hm hs => by
      obtain ⟨h1, h2⟩ := withMind_memoryOf game see (rule game unif see) m hm
      rw [h2, h1]
      exact rule_mem _ hs _
    have hne : ∀ b ∈ mems, b ≠ μ := fun b hb he => h (he ▸ hb)
    have h0 : (b₀ : FinDist ℚ (Fin 4)) ∈ mems := by decide +kernel
    rw [linList_congr _ _ hM (fun z => z.2 ∈ mems) hP
        (fun m => if m.dst.2 = μ then (1 : ℚ) else 0) (fun _ => 0)
        (fun m hm hs => by simp [hne _ (hP m hm hs)]) 3 _ h0,
      linList_congr _ _ hM (fun z => z.2 ∈ mems) hP
        (fun m => if m.dst.2 = μ ∧ m.dst.1 = x then (1 : ℚ) else 0) (fun _ => 0)
        (fun m hm hs => by simp [hne _ (hP m hm hs)]) 3 _ h0, linList_zero]
    simp [hne _ h0]

/-- **the values**: the linear value is 2, the sophisticated value 7/4 at the horizon 2 (the rank
of the start) and 2 at the horizon 3.  It has no parameters; the result is the conjunction of the
three equations. -/
theorem values :
    fixedValue game unif see rule () cost proc (2, b₀) = 2
      ∧ sophFixed game unif see rule () cost proc 2 b₀ = 7 / 4
      ∧ sophFixed game unif see rule () cost proc 3 b₀ = 2 := by
  rw [fixedValue_eq_linList game unif see _ () cost proc game_wf.rank_lt proc_isPolicy
    unif_isPolicy 3 _ (by decide +kernel)]
  decide +kernel

/-- every state that the start memory lists has a rank at most one above the horizon 2: the bound of
`sophFixed_eq_linear_of_rank_le` cannot be raised by one.

* `x`: the state
* `h`: `b₀` charges `x`

The result is `game.rank x ≤ 2 + 1`. -/
theorem rank_le_succ (x : Fin 4) (h : b₀.Charges x) : game.rank x ≤ 2 + 1 := by
  revert x
  decide +kernel

end Phantom

/-- **the claim is false**, by the counter-model `Phantom` at the horizon 2, the rank of the start.
It has no parameters; the result is `¬ SophFixedEqLinear`. -/
theorem not_sophFixedEqLinear : ¬ SophFixedEqLinear := by
  intro h
  have h1 := h Phantom.game Phantom.unif Phantom.see Phantom.rule () Phantom.cost Phantom.proc
    Phantom.game_wf Phantom.unif_isPolicy Phantom.proc_isPolicy Phantom.rule_succ 2 Phantom.b₀
    Phantom.rule_isBeliefAt 2 le_rfl
  rw [Phantom.values.1, Phantom.values.2.1] at h1
  norm_num at h1

end Mind
end SafeAgents
