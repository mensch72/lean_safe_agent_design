import SafeAgents.Aspiration.RuleGuarantee
import SafeAgents.Mind.Belief

/-!
# Aspirations that are met in every single play: the recursion

`Aspiration.guarantee` speaks of the mean: some policy brings the mean value of the play into the
aspiration, and good luck in one branch of chance may make up for bad luck in another one.  This
file and the three that build on it are about another version: **the total of every possible play**
is to lie in the aspiration.

* `playTotal` is the total of one play; `linear_value_eq_expect_playTotal`: the value of a policy is
  the mean of the totals of its plays, so both versions speak of the same quantity.
* `SetSpec.sure` is a backward recursion.  For each state it gives the set of the aspirations that
  can be kept.  It asks every branch of chance, not only their mean, to stay inside: each branch
  gets the old aspiration less what the move brought (`SetSpec.less`).
* `AspRule.AllPlaysIn`: every possible play of a rule has its total in a set;
  `AspRule.allPlaysIn_iff` splits this condition into the first move and the rest.

That the recursion says exactly which aspirations can be met in every play is proved in
`VersionsSurePolicy.lean`; `VersionsSureMean.lean` compares this version with the mean.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V Λ : Type}

/-! ### The total of one play -/

section Total

variable [Field K] [AddCommGroup V] [Module K V]

/-- **The total of a play**: each move brings `cm` and multiplies what comes after it by `κ`; a
terminal state at the end adds its value `contV`.  For the play `m₁, m₂, …` the total is
`cm m₁ + κ m₁ • (cm m₂ + κ m₂ • (…))`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars and of the vectors
* `G`: the event game form
* `cm`: what each move brings
* `κ`: the factor of each move
* `contV`: the value of a terminal state

Applied to the start state and the list of the moves (the unnamed arguments) the result is a vector
of values. -/
def playTotal (G : EventGameForm S X K D) (cm : Move S X → V) (κ : Move S X → K) (contV : X → V) :
    X → List (Move S X) → V
  | x, [] => if G.isTerminal x then contV x else 0
  | _, m :: h => cm m + κ m • playTotal G cm κ contV m.dst h

/-- The mean of `c + k • f` under a law of mass 1.

* `K`: the scalars
* `V`: the vectors of values
* `[Field K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars and of the vectors
* `α`: the outcomes
* `d`: the law
* `hd`: the hypothesis that its mass is 1
* `c`: the constant
* `k`: the factor
* `f`: the vector of each outcome

The result is `c + k • (mean of f)`. -/
theorem expect_const_add_smul {α : Type} (d : FinDist K α) (hd : d.mass = 1) (c : V) (k : K)
    (f : α → V) : (d.expect fun a => c + k • f a) = c + k • d.expect f := by
  have h1 : (d.expect fun _ => c) = d.mass • c := by
    simp only [FinDist.expect, FinDist.mass, List.sum_smul, List.map_map]
    rfl
  have h2 : (d.expect fun a => k • f a) = k • d.expect f := by
    simp only [FinDist.expect, List.smul_sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun q _ => by
      simp only [Function.comp_apply, smul_smul, mul_comm])
  rw [FinDist.expect_add_fun, h1, h2, hd, one_smul]

/-- **The value of a policy is the mean of the totals of its plays.**

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars and of the vectors
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are ordered
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `σ`: the policy
* `hσ`: the hypothesis that `σ` is a policy at the draws
* `cm`: what each move brings
* `κ`: the factor of each move
* `contV`: the value of a terminal state
* `x`: the start state

The result is the equation of the value at `x`, computed backwards, with the mean of `playTotal`
under the law of the plays from `x`. -/
theorem linear_value_eq_expect_playTotal [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G)
    (cm : Move S X → V) (κ : Move S X → K) (contV : X → V) (x : X) :
    (Staged.linear G σ cm κ contV).value 0 x
      = (G.pathLawFrom σ x).expect (playTotal G cm κ contV x) := by
  have key : ∀ (n : ℕ) (x : X), G.rank x ≤ n → (Staged.linear G σ cm κ contV).value 0 x
      = (G.pathLaw σ n x).expect (playTotal G cm κ contV x) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have ht : G.isTerminal x = true := by
        by_contra hnt
        obtain ⟨m, hm, rfl⟩ := G.exists_move hG hσ (by simpa using hnt)
        have := hG.rank_lt m hm
        omega
      have hnil : (G.pre x).entries = [] := by simpa [isTerminal] using ht
      rw [Staged.value_eq hG.rank_lt (Staged.linear_local G σ hσ.onMenu cm κ contV)]
      simp [Staged.step, Staged.linear, pathLaw, playTotal, ht, FinDist.expect, hnil,
        FinDist.pure]
    | succ n ih =>
      intro x hx
      rw [Staged.value_eq hG.rank_lt (Staged.linear_local G σ hσ.onMenu cm κ contV)]
      by_cases ht : G.isTerminal x = true
      · have hnil : (G.pre x).entries = [] := by simpa [isTerminal] using ht
        simp [Staged.step, Staged.linear, pathLaw, playTotal, ht, FinDist.expect, hnil,
          FinDist.pure]
      · have hstep : (Staged.linear G σ cm κ contV).step x ((Staged.linear G σ cm κ contV).value 0)
            = (G.moveLaw σ x).expect fun m =>
                cm m + κ m • (Staged.linear G σ cm κ contV).value 0 m.dst := by
          simp only [Staged.step, Staged.linear, (Bool.not_eq_true _).mp ht, Bool.false_eq_true,
            ↓reduceIte, zero_add, moveLaw, FinDist.expect_bind, FinDist.expect_map]
        rw [hstep]
        simp only [pathLaw, (Bool.not_eq_true _).mp ht, Bool.false_eq_true, ↓reduceIte,
          FinDist.expect_bind, FinDist.expect_map]
        refine FinDist.expect_congr _ _ _ fun m hm hm0 => ?_
        obtain ⟨h1, h2, -⟩ := G.moveLaw_charges hσ.onMenu ⟨m.2, hm, hm0⟩
        have hr := hG.rank_lt _ h2
        rw [h1] at hr
        rw [ih m.1.dst (by omega)]
        exact (expect_const_add_smul _ (G.pathLaw_isProb hG σ hσ n m.1.dst).2 _ _ _).symm
  exact key _ x le_rfl

end Total

/-! ### The backward recursion that asks every branch of chance -/

section Sure

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] {G : EventGameForm S X K D}

/-- **The old aspiration less what a move brought**: the values that may still come after the move
`m` such that the total lies in `ℰ`.  For the factor 1 this is `ℰ` shifted by `−cm m`; if a move
brings nothing and its factor is 1, it is `ℰ` itself (`less_of_nothing`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars
  and of the vectors
* `G`: the event game form
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `m`: the move
* `ℰ`: the old aspiration

The result is the set `{v | cm m + κ m • v ∈ ℰ}`. -/
def SetSpec.less (P : SetSpec G V) (m : Move S X) (ℰ : Set V) : Set V :=
  {v | P.cm m + P.κ m • v ∈ ℰ}

/-- If a move brings nothing and its factor is 1, each branch gets the old aspiration itself.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars
  and of the vectors
* `G`: the event game form
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `m`: the move
* `ℰ`: the old aspiration
* `h0`: the hypothesis that the move brings nothing
* `h1`: the hypothesis that its factor is 1

The result is `P.less m ℰ = ℰ`. -/
theorem less_of_nothing (P : SetSpec G V) {m : Move S X} (ℰ : Set V) (h0 : P.cm m = 0)
    (h1 : P.κ m = 1) : P.less m ℰ = ℰ := by
  ext v
  simp [SetSpec.less, h0, h1]

/-- **The recursion for aspirations met in every play.**  Its values are sets of aspirations.  An
aspiration `ℰ` is kept at a terminal state if the value of this state lies in `ℰ`; at the draw if it
is kept for every kind of event that may come; at a move of a free mover if it is kept for some
action of the menu; at a move of another mover if it is kept for every action that this mover may
take; and at the landing if every state in which the move may land keeps the old aspiration less
what the move brought.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars
  and of the vectors
* `G`: the event game form
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `contV`: the value of a terminal state

The result is a staged recursion whose values at all three stages are sets of aspirations. -/
def SetSpec.sureStages (P : SetSpec G V) (contV : X → V) :
    Staged G (Set (Set V)) (Set (Set V)) (Set (Set V)) where
  draw x q := {ℰ | (G.isTerminal x = true → contV x ∈ ℰ) ∧
    ∀ p, (G.pre x).Charges p → ℰ ∈ q p.1 p.2}
  act _ e y q := {ℰ | (P.free (S.owner e) = true → ∃ a ∈ G.menuAt e y, ℰ ∈ q a) ∧
    (P.free (S.owner e) = false → ∀ a, (P.σ e y).Charges a → ℰ ∈ q a)}
  land x e y a v := {ℰ | ∀ x', (G.land e y a).Charges x' → P.less ⟨x, e, y, a, x'⟩ ℰ ∈ v x'}

/-- **The aspirations that the recursion keeps**, for each state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars
  and of the vectors
* `G`: the event game form
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `contV`: the value of a terminal state

Applied to a state (the unnamed argument) the result is a set of aspirations, computed by backward
induction on the rank. -/
def SetSpec.sure (P : SetSpec G V) (contV : X → V) : X → Set (Set V) :=
  (P.sureStages contV).value fun _ => ∅

/-- **The recursion, written out**: `ℰ` is kept at `x` exactly if the value of `x` lies in `ℰ` where
`x` is terminal, and for each kind of event that may come from `x` some action of a free mover, or
every action that another mover may take, leads only to states that keep the old aspiration less
what the move brought.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars
  and of the vectors
* `G`: the event game form
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `contV`: the value of a terminal state
* `hG`: the hypothesis that every move lowers the rank
* `hσ`: the hypothesis that the others choose from their menus
* `x`: the state
* `ℰ`: the aspiration

The result is the equivalence. -/
theorem mem_sure_iff (P : SetSpec G V) (contV : X → V) (hG : G.RankLaw) (hσ : P.σ.OnMenu G)
    (x : X) (ℰ : Set V) :
    ℰ ∈ P.sure contV x ↔ (G.isTerminal x = true → contV x ∈ ℰ) ∧
      ∀ p, (G.pre x).Charges p →
        (P.free (S.owner p.1) = true → ∃ a ∈ G.menuAt p.1 p.2, ∀ x',
          (G.land p.1 p.2 a).Charges x' → P.less ⟨x, p.1, p.2, a, x'⟩ ℰ ∈ P.sure contV x') ∧
        (P.free (S.owner p.1) = false → ∀ a, (P.σ p.1 p.2).Charges a → ∀ x',
          (G.land p.1 p.2 a).Charges x' → P.less ⟨x, p.1, p.2, a, x'⟩ ℰ ∈ P.sure contV x') := by
  have hloc : (P.sureStages contV).Local :=
    { draw := fun x q q' h => by
        ext ℰ
        simp only [SetSpec.sureStages, Set.mem_ofPred_eq]
        exact and_congr_right fun _ => forall₂_congr fun p hp => by rw [h p hp]
      act := fun x e y q q' h => by
        ext ℰ
        simp only [SetSpec.sureStages, Set.mem_ofPred_eq]
        refine and_congr (forall_congr' fun _ => exists_congr fun a => and_congr_right fun ha => ?_)
          (forall_congr' fun _ => forall₂_congr fun a ha => ?_)
        · rw [h a ha]
        · rw [h a (hσ e y a ha)]
      land := fun x e y a v v' h => by
        ext ℰ
        simp only [SetSpec.sureStages, Set.mem_ofPred_eq]
        exact forall₂_congr fun x' hx' => by rw [h x' hx'] }
  have h := Staged.value_eq hG hloc (fun _ => ∅) x
  exact Set.ext_iff.1 h ℰ

/-! ### Rules whose every play ends inside the aspiration -/

/-- **Every possible play has its total in `ℰ`**: whatever chance and the other movers do, as long
as it has a positive probability, what the play brings in total lies in `ℰ`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `Λ`: the labels, the memory of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars
  and of the vectors
* `G`: the event game form
* `r`: the rule of the free movers, with its memory
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `contV`: the value of a terminal state
* `z`: the start state with the label at the start
* `ℰ`: the set

The result is a proposition about the plays that the law of the plays of the rule charges. -/
def AspRule.AllPlaysIn (r : AspRule S X K V Λ) (P : SetSpec G V) (contV : X → V) (z : X × Λ)
    (ℰ : Set V) : Prop :=
  ∀ h, ((r.form G).pathLawFrom (r.policy P.free P.σ) z).Charges h →
    playTotal (r.form G) (fun m => P.cm m.forget) (fun m => P.κ m.forget) (fun z => contV z.1) z h
      ∈ ℰ

variable [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] in
/-- The policy of a rule on the form with the memory is a policy at the draws.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `Λ`: the labels, the memory of the rule
* `[Field K]`, `[LinearOrder K]`: the ordered field of the scalars
* `G`: the event game form
* `r`: the rule of the free movers
* `hr`: the hypothesis that the rule is a policy at the draws, for every label
* `free`: the free movers
* `σ`: the policy of the others
* `hσ`: the hypothesis that `σ` is a policy at the draws

The result is `(r.policy free σ).IsPolicyAtDraws (r.form G)`. -/
theorem policy_atDraws (r : AspRule S X K V Λ)
    (hr : ∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G) (free : S.M → Bool)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) :
    (r.policy free σ).IsPolicyAtDraws (r.form G) where
  onMenu := r.policy_onMenu σ free (fun ℓ e y a ha => (hr ℓ).onMenu e y a ha) hσ.onMenu
  prob := by
    rintro ⟨x, ℓ⟩ p hp hne
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    simp only [AspRule.policy]
    split_ifs
    · exact (hr _).prob x q hq hne
    · exact hσ.prob x q hq hne

/-- **One step**: every play from `(x, ℓ)` has its total in `ℰ` exactly if the value of `x` lies in
`ℰ` where `x` is terminal, and after each possible move every play has its total in the old set less
what the move brought.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `Λ`: the labels, the memory of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic of the scalars and of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `r`: the rule of the free movers
* `hr`: the hypothesis that the rule is a policy at the draws, for every label
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `hσ`: the hypothesis that the policy of the others is a policy at the draws
* `contV`: the value of a terminal state
* `x`: the state
* `ℓ`: the label
* `ℰ`: the set

The result is the equivalence. -/
theorem AspRule.allPlaysIn_iff [WaitWF D] (hG : G.WF) (r : AspRule S X K V Λ)
    (hr : ∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (x : X) (ℓ : Λ) (ℰ : Set V) :
    r.AllPlaysIn P contV (x, ℓ) ℰ ↔ (G.isTerminal x = true → contV x ∈ ℰ) ∧
      ∀ p, (G.pre x).Charges p →
        ∀ a, (r.policy P.free P.σ p.1 (p.2, r.updDraw ℓ x p.1 p.2)).Charges a →
          ∀ x', (G.land p.1 p.2 a).Charges x' →
            r.AllPlaysIn P contV (x', r.updLand (r.updDraw ℓ x p.1 p.2) p.1 p.2 a x')
              (P.less ⟨x, p.1, p.2, a, x'⟩ ℰ) := by
  have hF : (r.form G).WF := Mind.augment_wf G _ _ hG
  have hπ := policy_atDraws r hr P.free hσ
  have hterm : ∀ z : X × Λ, (r.form G).isTerminal z = G.isTerminal z.1 := fun z =>
    G.augment_isTerminal _ _ z
  constructor
  · intro h
    refine ⟨fun ht => ?_, fun p hp a ha x' hx' t ht => ?_⟩
    · have := h [] (((r.form G).charges_pathLawFrom_iff hF hπ (x, ℓ) []).2
        ⟨trivial, by simpa [endState, hterm] using ht, by simp⟩)
      simpa [playTotal, hterm, ht] using this
    · obtain ⟨h1, h2, h3⟩ := ((r.form G).charges_pathLawFrom_iff hF hπ _ t).1 ht
      have hon : a ∈ G.menuAt p.1 p.2 := hπ.onMenu _ _ a ha
      let m : Move S (X × Λ) := ⟨(x, ℓ), p.1, (p.2, r.updDraw ℓ x p.1 p.2), a,
        (x', r.updLand (r.updDraw ℓ x p.1 p.2) p.1 p.2 a x')⟩
      have hm : (r.form G).IsMove m :=
        (G.augment_isMove r.updDraw r.updLand m).2 ⟨⟨hp, hon, hx'⟩, rfl, rfl⟩
      exact h (m :: t) (((r.form G).charges_pathLawFrom_iff hF hπ (x, ℓ) (m :: t)).2
        ⟨⟨rfl, hm, h1⟩, by rw [endState_cons]; exact h2, by
          intro m' hm'
          rcases List.mem_cons.1 hm' with rfl | hm'
          · exact ha
          · exact h3 m' hm'⟩)
  · rintro ⟨h0, h1⟩ h hh
    obtain ⟨g1, g2, g3⟩ := ((r.form G).charges_pathLawFrom_iff hF hπ (x, ℓ) h).1 hh
    cases h with
    | nil =>
      have ht : G.isTerminal x = true := by simpa [endState, hterm] using g2
      simpa [playTotal, hterm, ht] using h0 ht
    | cons m t =>
      obtain ⟨hs, hm, ht⟩ := g1
      obtain ⟨⟨x₁, ℓ₁⟩, e, ⟨y, ℓy⟩, a, ⟨x', ℓ'⟩⟩ := m
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      obtain ⟨⟨hp, -, hx'⟩, hy, hd⟩ := (G.augment_isMove r.updDraw r.updLand _).1 hm
      simp only at hy hd
      subst hy hd
      have ha := g3 _ List.mem_cons_self
      refine h1 (e, y) hp a ha x' hx' t (((r.form G).charges_pathLawFrom_iff hF hπ _ t).2
        ⟨ht, by rwa [endState_cons] at g2, fun m' hm' => g3 m' (List.mem_cons_of_mem _ hm')⟩)

end Sure

end Aspiration

end SafeAgents
