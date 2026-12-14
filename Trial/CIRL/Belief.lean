import Trial.CIRL.Utility

/-!
# Trial: the AI player's belief about the label, the belief form and route A (plan task 2.4)

The specification is `notes/assistance-games.md`, Sections 2, 3.3, 4, 5 and 6.3, with the answers
of ruling 86 (Section 10 there).  Nothing here changes the core or another trial file.

* **Decidable equality of weighted lists**, by the entries (`finDistDecEq`; finding 2: the core
  states none).
* **The two candidate updating rules** (ruling 86 (b)).  The posterior rule `cirlStep` (likelihood
  `lik`, then normalise; the conditional probability of Section 2: `IsUtilBelief`,
  `cirlStep_exact`, statement, task 5.3), and the tilted rule `tiltStep` (likelihood, weight of
  the wait and stopping factor: `tilt`; Section 3.3).
* **The belief form** (Section 4.2).  `beliefForm` (the world, a memory and the source of the last
  move), `beliefPolicy` (the rule at the own moves, the predictive law elsewhere), `memPolicy`,
  `beliefValue` (the tilted contribution `tiltReward`, factor `tiltFactor` and final value
  `tiltFinal`), `memValue`; `beliefForm_wf`, `beliefPolicy_onMenu`, `memPolicy_onMenu`.
* **The carriers** (Section 4.3).  C0 `histFilter`, C1a `tiltFilter`, C1b `jointFilter`, C2
  `measFilter`, and the posterior's own carrier `postFilter`; `IsTilted`, `RespectsMeaning`,
  `ReadsMeaning`; `histFilter_isTilted`, `tiltFilter_isTilted`, `measFilter_isTilted`,
  `respectsMeaning_of_isTilted`; `memValue_congr`, `beliefValue_congr` (the congruence lemmas
  of L1); `beliefValue_eq_mean` (the reduction).
* **Route A** (Section 5.2).  `UtilMeaning.pullMem`, `DrawKeeps`, `clampTo`, `tiltMemRule`,
  `otherTilt`, `routeAValue`; `tiltMemRule_onMenu`, `routeA_eq_routeM`.

Departures from Section 6.3, found while writing (rule 37): the predictive law and the final value
of the belief form read the *normalised* meaning, so that the reduction holds at every state and
not only where the meaning has mass 1; `jointFilter` is not `IsTilted` for every memory and move,
nor `RespectsMeaning` (its meaning forgets the world component that its update reads; kernel
counterexamples in `Trial/CIRL/Kitchen.lean`); `tiltMemRule` clamps the written belief onto the
listed beliefs `mems`, since `MemRule.OnMenu` asks legality at every memory.
-/

namespace SafeAgents
namespace CIRL

open EventGameForm

variable {S : GameSig} {X K D Γ Mem : Type}

/-! ### Decidable equality of weighted lists (finding 2) -/

/-- two weighted lists are equal if their entries are: decidable where points and weights have
decidable equality (the core states no instance) -/
instance finDistDecEq {α : Type} [DecidableEq α] [DecidableEq K] : DecidableEq (FinDist K α) :=
  fun d d' => decidable_of_iff (d.entries = d'.entries) FinDist.ext_iff.symm

/-- expectations read a weighted list through its denotation -/
theorem expect_eq_of_toFinsupp [Semiring K] {α V : Type} [AddCommMonoid V] [Module K V]
    {d d' : FinDist K α} (h : d.toFinsupp = d'.toFinsupp) (f : α → V) :
    d.expect f = d'.expect f := by
  rw [← FinDist.expect_toFinsupp, h, FinDist.expect_toFinsupp]

/-! ### Section 2: the posterior rule -/

/-- **the belief about the label given the memory** (the conditional probability of Section 2, in
product form) -/
abbrev IsUtilBelief [Semiring K] [DecidableEq Mem] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (x₀ : X) (mem : X → Mem) (labelOf : X → Γ)
    (bel : Mem → FinDist K Γ) : Prop :=
  Mind.IsBeliefAt G σ x₀ mem labelOf bel

/-- **the likelihood of a move given the label**: the weight of its action under the behaviour
given `θ` at the moves of others than the AI player's own movers; 1 at its own moves -/
def lik [Semiring K] (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (m : Move S X) (θ : Γ) :
    K :=
  if own (S.owner m.e) then 1 else (σ θ m.e m.y).weight m.a

/-- **the posterior rule** (the CIRL update): reweight by the likelihood, then normalise -/
def cirlStep [Field K] (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b : FinDist K Γ)
    (m : Move S X) : FinDist K Γ :=
  Mind.normalise (b.reweight (lik own σ m))

/-- the AI player's sensor on the form with the label: the world move, not the label (the source
is read as the pre-event state) -/
def worldSensor : Mind.Sensor S (X × Γ) (Move S X) := fun e y a x' => ⟨y.1, e, y.1, a, x'.1⟩

/-- the form with the label and the memory written by the posterior rule -/
def cirlForm [Field K] (G : EventGameForm S X K D) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) : EventGameForm S ((X × Γ) × FinDist K Γ) K D :=
  Mind.withMind (withLabel G Γ) worldSensor (cirlStep own σ)

/-- statement (task 5.3): **the posterior rule is exact**.  On the form with the label and the
memory written by `cirlStep` from the prior, under the behaviour of the label of the state, the
memory is a posterior of the label: of the image of the occupation measure restricted to the
states with that memory, mixed over the prior.  The own movers behave alike under every label. -/
theorem cirlStep_exact [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    [DecidableEq Γ] [WaitWF D] (G : EventGameForm S X K D) (hG : G.WF) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).IsPolicyAtDraws G)
    (hown : ∀ θ θ' e y, own (S.owner e) = true → σ θ e y = σ θ' e y) (prior : FinDist K Γ)
    (hprior : prior.IsProb) (x₀ : X) (μ : FinDist K Γ) :
    Mind.IsPosteriorOf μ.toFinsupp
      (Meas.map (fun z => z.1.2) (Mind.fibre Prod.snd
        (prior.expect fun θ => Mind.occ (cirlForm G own σ) (fun e z => σ z.1.2 e z.1.1)
          ((x₀, θ), prior)) μ)) := by
  sorry

/-! ### Section 3.3: the tilted rule -/

/-- **the tilt of a move given a label**: likelihood, weight of the wait, stopping factor -/
def tilt [Semiring K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (m : Move S X) (θ : Γ) : K :=
  lik own σ m θ * (𝒰.meaning θ).disc (G.hold m) * (𝒰.meaning θ).factor m

/-- **the tilted rule**: reweight by the tilt, then normalise -/
def tiltStep [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (b : FinDist K Γ) (m : Move S X) : FinDist K Γ :=
  Mind.normalise (b.reweight (tilt G 𝒰 own σ m))

/-- c̄ of Section 3.3: the mean reward of a move, weighted by the likelihood and the weight of the
wait, per unit of likelihood -/
def tiltReward [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b : FinDist K Γ) (m : Move S X) : K :=
  (b.expect fun θ => lik own σ m θ * (𝒰.meaning θ).disc (G.hold m) * (𝒰.meaning θ).reward m) /
    b.expect (lik own σ m)

/-- κ̄ of Section 3.3: the mean tilt of a move per unit of likelihood -/
def tiltFactor [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b : FinDist K Γ) (m : Move S X) : K :=
  b.expect (tilt G 𝒰 own σ m) / b.expect (lik own σ m)

/-- the final value of Section 3.3: the mean of the final values -/
def tiltFinal [Semiring K] (𝒰 : UtilFamily S X K D Γ) (b : FinDist K Γ) (x : X) : K :=
  b.expect fun θ => (𝒰.meaning θ).final x

/-- the tilted rule reads the belief through its denotation -/
theorem tiltStep_congr [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) {b b' : FinDist K Γ}
    (h : b.toFinsupp = b'.toFinsupp) (m : Move S X) :
    (tiltStep G 𝒰 own σ b m).toFinsupp = (tiltStep G 𝒰 own σ b' m).toFinsupp := by
  unfold tiltStep
  apply Mind.normalise_congr
  rw [FinDist.toFinsupp_reweight, FinDist.toFinsupp_reweight, h]

/-! ### Section 4.2: the belief form -/

/-- **the belief form**: the world with a memory and the source of the last move; the source is
recorded at the draw, the memory updated by the whole move at the landing; no label -/
def beliefForm (G : EventGameForm S X K D) (F : Mind.Filter (Move S X) Mem K Γ) :
    EventGameForm S (X × (Mem × X)) K D :=
  G.augment (fun μs x _ _ => (μs.1, x))
    (fun μs e y a x' => (F.upd μs.1 ⟨μs.2, e, y, a, x'⟩, μs.2))

theorem beliefForm_wf [Semiring K] [PartialOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (F : Mind.Filter (Move S X) Mem K Γ) (hG : G.WF) : (beliefForm G F).WF :=
  Mind.augment_wf G _ _ hG

/-- **the policy of the belief form**: the AI player's rule on its memory at its own moves, and
the predictive law, the mean over the normalised meaning of the memory of the behaviour given
each label, elsewhere -/
def beliefPolicy [Field K] (G : EventGameForm S X K D) (own : S.M → Bool)
    (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K)
    (rule : Mem → S.E → S.B → FinDist K S.A) : StatePolicy S (X × (Mem × X)) K :=
  fun e z => if own (S.owner e) then rule z.2.1 e (G.infoAt e z.1)
    else (Mind.normalise (F.bel z.2.1)).bind fun θ => σ θ e z.1

/-- the policy of the label `θ` on the belief form: the rule at the own moves, σ θ elsewhere -/
def memPolicy (G : EventGameForm S X K D) (own : S.M → Bool) (σ : Γ → StatePolicy S X K)
    (rule : Mem → S.E → S.B → FinDist K S.A) (θ : Γ) : StatePolicy S (X × (Mem × X)) K :=
  fun e z => if own (S.owner e) then rule z.2.1 e (G.infoAt e z.1) else σ θ e z.1

/-- the rule charges only menu actions -/
def RuleOnMenu [Zero K] (rule : Mem → S.E → S.B → FinDist K S.A) : Prop :=
  ∀ μ e b a, (rule μ e b).Charges a → a ∈ S.menu e b

theorem beliefPolicy_onMenu [Field K] (G : EventGameForm S X K D) (own : S.M → Bool)
    (F : Mind.Filter (Move S X) Mem K Γ) {σ : Γ → StatePolicy S X K} (hσ : ∀ θ, (σ θ).OnMenu G)
    {rule : Mem → S.E → S.B → FinDist K S.A} (hr : RuleOnMenu rule) :
    (beliefPolicy G own F σ rule).OnMenu (beliefForm G F) := by
  intro e z a ha
  show a ∈ G.menuAt e z.1
  unfold beliefPolicy at ha
  split_ifs at ha
  · exact hr _ _ _ a ha
  · obtain ⟨θ, -, hθ⟩ := FinDist.Charges.of_bind ha
    exact hσ θ e z.1 a hθ

theorem memPolicy_onMenu [Zero K] (G : EventGameForm S X K D) (own : S.M → Bool)
    (F : Mind.Filter (Move S X) Mem K Γ) {σ : Γ → StatePolicy S X K} (hσ : ∀ θ, (σ θ).OnMenu G)
    {rule : Mem → S.E → S.B → FinDist K S.A} (hr : RuleOnMenu rule) (θ : Γ) :
    (memPolicy G own σ rule θ).OnMenu (beliefForm G F) := by
  intro e z a ha
  show a ∈ G.menuAt e z.1
  unfold memPolicy at ha
  split_ifs at ha
  · exact hr _ _ _ a ha
  · exact hσ θ e z.1 a ha

/-- **the value of the belief form**: the linear metric with weight 1, the policy of the belief
form, and the tilted contribution, factor and final value at the normalised meaning of the
memory at the source of each move -/
noncomputable def beliefValue [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K)
    (rule : Mem → S.E → S.B → FinDist K S.A) : X × (Mem × X) → K :=
  (beliefForm G F).linValue (fun _ => 1) (beliefPolicy G own F σ rule)
    (fun m => tiltReward G 𝒰 own σ (Mind.normalise (F.bel m.src.2.1)) m.forget)
    (fun m => tiltFactor G 𝒰 own σ (Mind.normalise (F.bel m.src.2.1)) m.forget)
    (fun z => tiltFinal 𝒰 (Mind.normalise (F.bel z.2.1)) z.1)

/-- **the value of the label `θ` on the belief form**: `θ`'s meaning, pulled back, under the
rule at the own moves and σ θ elsewhere -/
noncomputable def memValue [Semiring K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K)
    (rule : Mem → S.E → S.B → FinDist K S.A) (θ : Γ) : X × (Mem × X) → K :=
  utilValue (beliefForm G F) (𝒰.meaning θ).pull (memPolicy G own σ rule θ)

/-! ### Section 4.3: the carriers -/

/-- **a filter follows the tilted rule**, at the level of denotations -/
def IsTilted [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (F : Mind.Filter (Move S X) Mem K Γ) : Prop :=
  ∀ μ m, (F.bel (F.upd μ m)).toFinsupp = (tiltStep G 𝒰 own σ (F.bel μ) m).toFinsupp

/-- the update gives memories with equal meanings for memories with equal meanings -/
def RespectsMeaning [Semiring K] (F : Mind.Filter (Move S X) Mem K Γ) : Prop :=
  ∀ μ μ' m, (F.bel μ).toFinsupp = (F.bel μ').toFinsupp →
    (F.bel (F.upd μ m)).toFinsupp = (F.bel (F.upd μ' m)).toFinsupp

/-- the rule reads a memory only through its meaning -/
def ReadsMeaning [Semiring K] (F : Mind.Filter (Move S X) Mem K Γ)
    (rule : Mem → S.E → S.B → FinDist K S.A) : Prop :=
  ∀ μ μ', (F.bel μ).toFinsupp = (F.bel μ').toFinsupp → rule μ = rule μ'

/-- a filter that follows the tilted rule respects meanings -/
theorem respectsMeaning_of_isTilted [Field K] {G : EventGameForm S X K D}
    {𝒰 : UtilFamily S X K D Γ} {own : S.M → Bool} {σ : Γ → StatePolicy S X K}
    {F : Mind.Filter (Move S X) Mem K Γ} (hF : IsTilted G 𝒰 own σ F) : RespectsMeaning F := by
  intro μ μ' m h
  rw [hF, hF]
  exact tiltStep_congr G 𝒰 own σ h m

/-- **C0**: the history as the memory, with the tilted rule folded from `b₀` as its meaning -/
def histFilter [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b₀ : FinDist K Γ) :
    Mind.Filter (Move S X) (List (Move S X)) K Γ where
  bel h := h.foldl (tiltStep G 𝒰 own σ) b₀
  upd h m := h ++ [m]

/-- **C1a**: the tilted belief itself, in the shape of the prior -/
def tiltFilter [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) :
    Mind.Filter (Move S X) (FinDist K Γ) K Γ where
  bel := id
  upd := tiltStep G 𝒰 own σ

/-- the carrier of the posterior rule: the posterior itself, in the shape of the prior -/
def postFilter [Field K] (own : S.M → Bool) (σ : Γ → StatePolicy S X K) :
    Mind.Filter (Move S X) (FinDist K Γ) K Γ where
  bel := id
  upd := cirlStep own σ

/-- the behaviour with the own movers' action replaced by the observed action `a` (the own
action as an input, as `Mind.bayesStepFree`) -/
def ownAs [One K] (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (a : S.A) :
    Γ → StatePolicy S X K :=
  fun θ e y => if own (S.owner e) then FinDist.pure a else σ θ e y

/-- the forward step of a joint belief on the form with the label: bind with the law of one move
under the behaviour of the label (the own action as an input), every move weighted by its
label's weight of the wait and stopping factor, keep the moves that are the observed one, map to
the landing state, merge equal points -/
def jointStep [Field K] [DecidableEq K] [DecidableEq X] [DecidableEq Γ]
    (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (j : FinDist K (X × Γ)) (m : Move S X) : FinDist K (X × Γ) :=
  (((j.bind fun z => (withLabel G Γ).moveLawAt
      (fun m' => (𝒰.meaning m'.src.2).disc ((withLabel G Γ).hold m') *
        (𝒰.meaning m'.src.2).factor m'.forget)
      (byLabel (ownAs own σ m.a)) z).filter fun m' => decide (m'.forget = m)).map
    Move.dst).normal

/-- **C1b**: a joint belief on the world and the label, with its image on the labels,
normalised, as its meaning -/
def jointFilter [Field K] [DecidableEq K] [DecidableEq X] [DecidableEq Γ]
    (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) : Mind.Filter (Move S X) (FinDist K (X × Γ)) K Γ where
  bel j := Mind.normalise (j.map Prod.snd)
  upd := jointStep G 𝒰 own σ

/-- the tilted rule on the reference layer -/
noncomputable def measStep [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b : Meas K Γ) (m : Move S X) : Meas K Γ :=
  (Meas.mass (Meas.reweight (tilt G 𝒰 own σ m) b))⁻¹ • Meas.reweight (tilt G 𝒰 own σ m) b

/-- the support of a measure listed with its weights (noncomputable: `Finset.toList`) -/
noncomputable def measList [Semiring K] (b : Meas K Γ) : FinDist K Γ :=
  ⟨b.support.toList.map fun θ => (θ, b θ)⟩

theorem measList_toFinsupp [Semiring K] (b : Meas K Γ) : (measList b).toFinsupp = b := by
  classical
  unfold measList FinDist.toFinsupp FinDist.expect
  rw [List.map_map]
  conv_rhs => rw [← Finsupp.sum_single b]
  rw [Finsupp.sum, ← Finset.sum_map_toList]
  congr 1
  refine List.map_congr_left fun θ _ => ?_
  simp [Finsupp.smul_single]

/-- **C2**: the reference layer, a measure as the memory, its support listed as its meaning -/
noncomputable def measFilter [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) :
    Mind.Filter (Move S X) (Meas K Γ) K Γ where
  bel := measList
  upd := measStep G 𝒰 own σ

theorem tiltFilter_isTilted [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) : IsTilted G 𝒰 own σ (tiltFilter G 𝒰 own σ) :=
  fun _ _ => rfl

theorem histFilter_isTilted [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) (b₀ : FinDist K Γ) :
    IsTilted G 𝒰 own σ (histFilter G 𝒰 own σ b₀) := by
  intro h m
  simp [histFilter, List.foldl_append]

theorem measFilter_isTilted [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X K) : IsTilted G 𝒰 own σ (measFilter G 𝒰 own σ) := by
  intro b m
  simp only [measFilter, tiltStep]
  rw [measList_toFinsupp, Mind.normalise_toFinsupp, ← FinDist.mass_toFinsupp,
    FinDist.toFinsupp_reweight, measList_toFinsupp, measStep]

/-! ### The congruence lemmas of L1 (Section 4.5, F2) -/

/-- **the value of a label on the belief form reads the memory only through its meaning**, for a
rule that reads the meaning and an update that respects it (induction on the rank) -/
theorem memValue_congr [Field K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) (F : Mind.Filter (Move S X) Mem K Γ)
    (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).OnMenu G)
    (rule : Mem → S.E → S.B → FinDist K S.A) (hr : RuleOnMenu rule) (hF : RespectsMeaning F)
    (hread : ReadsMeaning F rule) (θ : Γ) :
    ∀ x μ μ' s s', (F.bel μ).toFinsupp = (F.bel μ').toFinsupp →
      memValue G 𝒰 own F σ rule θ (x, (μ, s)) = memValue G 𝒰 own F σ rule θ (x, (μ', s')) := by
  set T := Staged.linear (beliefForm G F) (memPolicy G own σ rule θ)
    (fun m => (beliefForm G F).weight ((𝒰.meaning θ).pull).disc m • ((𝒰.meaning θ).pull).reward m)
    (fun m => (beliefForm G F).weight ((𝒰.meaning θ).pull).disc m * ((𝒰.meaning θ).pull).factor m)
    ((𝒰.meaning θ).pull).final with hT
  have hv : memValue G 𝒰 own F σ rule θ = T.value 0 := (Staged.linear_value _ _ _ _ _ _).symm
  have hon := memPolicy_onMenu G own F hσ hr θ
  have hloc : T.Local := Staged.linear_local _ _ hon _ _ _
  have hrk : (beliefForm G F).RankLaw := G.augment_rankLaw _ _ hG
  intro x
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  intro μ μ' s s' hμ
  rw [hv, Staged.value_eq hrk hloc 0 (x, (μ, s)), Staged.value_eq hrk hloc 0 (x, (μ', s'))]
  set V := T.value 0 with hV
  simp only [hT, Staged.step, Staged.linear, beliefForm, augment_isTerminal]
  simp only [EventGameForm.augment, FinDist.expect_map]
  congr 1
  refine FinDist.expect_congr _ _ _ fun p hp hw => ?_
  have hpol : memPolicy G own σ rule θ p.1.1 (p.1.2, (μ, x))
      = memPolicy G own σ rule θ p.1.1 (p.1.2, (μ', x)) := by
    simp only [memPolicy, hread μ μ' hμ]
  rw [hpol]
  refine FinDist.expect_congr _ _ _ fun a ha hwa => ?_
  refine FinDist.expect_congr _ _ _ fun x' hx' hwx' => ?_
  have hmove : G.IsMove ⟨x, p.1.1, p.1.2, a.1, x'.1⟩ :=
    ⟨⟨p.2, hp, hw⟩, hon _ _ a.1 ⟨a.2, ha, hwa⟩, ⟨x'.2, hx', hwx'⟩⟩
  have hlt : G.rank x'.1 < n := hn ▸ hG _ hmove
  have := ih (G.rank x'.1) hlt x'.1 rfl (F.upd μ ⟨x, p.1.1, p.1.2, a.1, x'.1⟩)
    (F.upd μ' ⟨x, p.1.1, p.1.2, a.1, x'.1⟩) x x (hF μ μ' _ hμ)
  rw [hv] at this
  simp only [Move.forget, EventGameForm.weight, UtilMeaning.pull, this]

/-- **the value of the belief form reads the memory only through its meaning**, for a rule that
reads the meaning and an update that respects it (induction on the rank) -/
theorem beliefValue_congr [Field K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) (F : Mind.Filter (Move S X) Mem K Γ)
    (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).OnMenu G)
    (rule : Mem → S.E → S.B → FinDist K S.A) (hr : RuleOnMenu rule) (hF : RespectsMeaning F)
    (hread : ReadsMeaning F rule) :
    ∀ x μ μ' s s', (F.bel μ).toFinsupp = (F.bel μ').toFinsupp →
      beliefValue G 𝒰 own F σ rule (x, (μ, s)) = beliefValue G 𝒰 own F σ rule (x, (μ', s')) := by
  set T := Staged.linear (beliefForm G F) (beliefPolicy G own F σ rule)
    (fun m => (1 : K) • tiltReward G 𝒰 own σ (Mind.normalise (F.bel m.src.2.1)) m.forget)
    (fun m => (1 : K) * tiltFactor G 𝒰 own σ (Mind.normalise (F.bel m.src.2.1)) m.forget)
    (fun z => tiltFinal 𝒰 (Mind.normalise (F.bel z.2.1)) z.1) with hT
  have hv : beliefValue G 𝒰 own F σ rule = T.value 0 := (Staged.linear_value _ _ _ _ _ _).symm
  have hon := beliefPolicy_onMenu G own F hσ hr
  have hloc : T.Local := Staged.linear_local _ _ hon _ _ _
  have hrk : (beliefForm G F).RankLaw := G.augment_rankLaw _ _ hG
  have hN : ∀ μ μ' : Mem, (F.bel μ).toFinsupp = (F.bel μ').toFinsupp →
      (Mind.normalise (F.bel μ)).toFinsupp = (Mind.normalise (F.bel μ')).toFinsupp :=
    fun μ μ' h => Mind.normalise_congr h
  intro x
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  intro μ μ' s s' hμ
  rw [hv, Staged.value_eq hrk hloc 0 (x, (μ, s)), Staged.value_eq hrk hloc 0 (x, (μ', s'))]
  set V := T.value 0 with hV
  simp only [hT, Staged.step, Staged.linear, beliefForm, augment_isTerminal]
  simp only [EventGameForm.augment, FinDist.expect_map]
  congr 1
  · unfold tiltFinal
    rw [expect_eq_of_toFinsupp (hN μ μ' hμ)]
  refine FinDist.expect_congr _ _ _ fun p hp hw => ?_
  -- the landing values agree at every action of the menu
  have hland : ∀ a ∈ G.menuAt p.1.1 p.1.2,
      ((G.land p.1.1 p.1.2 a).expect fun x' =>
        (1 : K) • tiltReward G 𝒰 own σ (Mind.normalise (F.bel μ)) ⟨x, p.1.1, p.1.2, a, x'⟩ +
          ((1 : K) * tiltFactor G 𝒰 own σ (Mind.normalise (F.bel μ)) ⟨x, p.1.1, p.1.2, a, x'⟩) •
            V (x', (F.upd μ ⟨x, p.1.1, p.1.2, a, x'⟩, x)))
      = ((G.land p.1.1 p.1.2 a).expect fun x' =>
        (1 : K) • tiltReward G 𝒰 own σ (Mind.normalise (F.bel μ')) ⟨x, p.1.1, p.1.2, a, x'⟩ +
          ((1 : K) * tiltFactor G 𝒰 own σ (Mind.normalise (F.bel μ')) ⟨x, p.1.1, p.1.2, a, x'⟩) •
            V (x', (F.upd μ' ⟨x, p.1.1, p.1.2, a, x'⟩, x))) := by
    intro a ha
    refine FinDist.expect_congr _ _ _ fun x' hx' hwx' => ?_
    have hmove : G.IsMove ⟨x, p.1.1, p.1.2, a, x'.1⟩ := ⟨⟨p.2, hp, hw⟩, ha, ⟨x'.2, hx', hwx'⟩⟩
    have hlt : G.rank x'.1 < n := hn ▸ hG _ hmove
    have := ih (G.rank x'.1) hlt x'.1 rfl (F.upd μ ⟨x, p.1.1, p.1.2, a, x'.1⟩)
      (F.upd μ' ⟨x, p.1.1, p.1.2, a, x'.1⟩) x x (hF μ μ' _ hμ)
    rw [hv] at this
    rw [this]
    unfold tiltReward tiltFactor
    rw [expect_eq_of_toFinsupp (hN μ μ' hμ), expect_eq_of_toFinsupp (hN μ μ' hμ),
      expect_eq_of_toFinsupp (hN μ μ' hμ)]
  simp only [Move.forget]
  -- the policies have the same denotation
  have hpol : (beliefPolicy G own F σ rule p.1.1 (p.1.2, (μ, x))).toFinsupp
      = (beliefPolicy G own F σ rule p.1.1 (p.1.2, (μ', x))).toFinsupp := by
    unfold beliefPolicy
    split_ifs
    · simp only [hread μ μ' hμ]
    · rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_bind]
      exact congrArg (fun j => Meas.bind j _) (hN μ μ' hμ)
  refine (FinDist.expect_congr _ _ _ fun a ha hwa => ?_).trans (expect_eq_of_toFinsupp hpol _)
  exact hland a.1 (hon p.1.1 (p.1.2, (μ, x)) a.1 ⟨a.2, ha, hwa⟩)

/-- **the reduction** (Section 4.2): if the filter follows the tilted rule, the value of the
belief form at a state is the mean of the values of the labels over the normalised meaning of
its memory, for non-negative data; at the start, with the prior as the first meaning, this is
the value of the assistance game for the rule -/
theorem beliefValue_eq_mean [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : EventGameForm S X K D) (hG : G.RankLaw) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).OnMenu G)
    (hσn : ∀ θ e y, (σ θ e y).NonNeg) (rule : Mem → S.E → S.B → FinDist K S.A)
    (hr : RuleOnMenu rule) (hpre : ∀ x, (G.pre x).NonNeg) (hland : ∀ e y a, (G.land e y a).NonNeg)
    (hdisc : ∀ θ m, 0 ≤ (𝒰.meaning θ).disc (G.hold m))
    (hfac : ∀ θ m, 0 ≤ (𝒰.meaning θ).factor m) (hF : IsTilted G 𝒰 own σ F)
    (z : X × (Mem × X)) (hz : (F.bel z.2.1).NonNeg) :
    beliefValue G 𝒰 own F σ rule z
      = (Mind.normalise (F.bel z.2.1)).expect fun θ => memValue G 𝒰 own F σ rule θ z := by
  sorry

/-! ### Section 5.2: route A, the rule writes the belief with its action -/

/-- a meaning pulled back to the form that writes memory, along `Move.forgetMem` -/
def UtilMeaning.pullMem {who : S.M → Bool} [DecidableEq Mem] {mems : List Mem} {μ₀ : Mem}
    (u : UtilMeaning S X K D) : UtilMeaning (S.withMemoryFor who Mem mems μ₀) (X × Mem) K D where
  reward m := u.reward m.forgetMem
  factor m := u.factor m.forgetMem
  final z := u.final z.1
  disc := u.disc

/-- **draws keep the state**: every charged draw has the pre-event state of its source -/
def DrawKeeps [Zero K] (G : EventGameForm S X K D) : Prop :=
  ∀ x p, (G.pre x).Charges p → p.2 = x

/-- the belief written, kept if it is listed, else the listed `μ₀` -/
def clampTo {α : Type} [DecidableEq α] (mems : List α) (μ₀ b : α) : α :=
  if b ∈ mems then b else μ₀

theorem clampTo_mem {α : Type} [DecidableEq α] {mems : List α} {μ₀ : α} (h₀ : μ₀ ∈ mems)
    (b : α) : clampTo mems μ₀ b ∈ mems := by
  unfold clampTo; split_ifs with h
  · exact h
  · exact h₀

/-- the update of the written belief after the moves of others: the tilted rule on the move read
from its pre-event state (the source is not seen: route A sees the pre-event state) -/
def otherTilt [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) : FinDist K Γ → S.E → X → S.A → X → FinDist K Γ :=
  fun μ e y a x' => tiltStep G 𝒰 own σ μ ⟨y, e, y, a, x'⟩

/-- **route A**: the rule that writes, with its action, the tilted belief after its move; the
landing of an own move is read from `land1` (exact where it is a function of the pre-event state
and the action) -/
def tiltMemRule [Field K] [DecidableEq K] [DecidableEq Γ] (G : EventGameForm S X K D)
    (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) (σ : Γ → StatePolicy S X K)
    (land1 : S.E → X → S.A → X) (mems : List (FinDist K Γ)) (μ₀ : FinDist K Γ)
    (rule : FinDist K Γ → S.E → S.B → FinDist K S.A) : Aspiration.MemRule S X K (FinDist K Γ) where
  pol μ e y := (rule μ e (G.infoAt e y)).map fun a =>
    (a, clampTo mems μ₀ (tiltStep G 𝒰 own σ μ ⟨y, e, y, a, land1 e y a⟩))

theorem tiltMemRule_onMenu [Field K] [DecidableEq K] [DecidableEq Γ] (G : EventGameForm S X K D)
    (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) (σ : Γ → StatePolicy S X K)
    (land1 : S.E → X → S.A → X) {mems : List (FinDist K Γ)} {μ₀ : FinDist K Γ}
    (h₀ : μ₀ ∈ mems) {rule : FinDist K Γ → S.E → S.B → FinDist K S.A}
    (hr : ∀ μ e b a, (rule μ e b).Charges a → a ∈ S.menu e b) :
    (tiltMemRule G 𝒰 own σ land1 mems μ₀ rule).OnMenu mems G := by
  intro μ e y a ha
  obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 ha
  exact ⟨hr _ _ _ b hb, clampTo_mem h₀ _⟩

/-- **the value of a label on route A**: `θ`'s meaning, pulled back along `Move.forgetMem`, on
the form whose own moves write the belief and whose other moves update it by `otherTilt` -/
noncomputable def routeAValue [Field K] [DecidableEq K] [DecidableEq Γ]
    (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (σ : Γ → StatePolicy S X K) (land1 : S.E → X → S.A → X) (mems : List (FinDist K Γ))
    (μ₀ : FinDist K Γ) (rule : FinDist K Γ → S.E → S.B → FinDist K S.A) (θ : Γ) :
    X × FinDist K Γ → K :=
  utilValue (G.writeMem own mems μ₀ (otherTilt G 𝒰 own σ))
    (UtilMeaning.pullMem (who := own) (mems := mems) (μ₀ := μ₀) (𝒰.meaning θ))
    ((tiltMemRule G 𝒰 own σ land1 mems μ₀ rule).policy own mems μ₀ (σ θ))

/-- **the two routes agree** (route A and route M with C1a): under `DrawKeeps`, where the own
moves land by `land1`, at every state of an invariant along which the written belief is listed,
the value of a label on route A is its value on the belief form with the tilted belief -/
theorem routeA_eq_routeM [Field K] [DecidableEq K] [DecidableEq Γ] (G : EventGameForm S X K D)
    (hG : G.RankLaw) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool) (σ : Γ → StatePolicy S X K)
    (hσ : ∀ θ, (σ θ).OnMenu G) (land1 : S.E → X → S.A → X) (mems : List (FinDist K Γ))
    (μ₀ : FinDist K Γ) (h₀ : μ₀ ∈ mems) (rule : FinDist K Γ → S.E → S.B → FinDist K S.A)
    (hr : ∀ μ e b a, (rule μ e b).Charges a → a ∈ S.menu e b) (hkeep : DrawKeeps G)
    (hl1 : ∀ e y a x', own (S.owner e) = true → (G.land e y a).Charges x' → x' = land1 e y a)
    (Inv : X → FinDist K Γ → Prop)
    (hinv : ∀ x μ, Inv x μ → ∀ m, G.IsMove m → m.src = x →
      Inv m.dst (tiltStep G 𝒰 own σ μ m) ∧
        (own (S.owner m.e) = true → tiltStep G 𝒰 own σ μ m ∈ mems))
    (θ : Γ) (x : X) (μ : FinDist K Γ) (s : X) (hx : Inv x μ) :
    routeAValue G 𝒰 own σ land1 mems μ₀ rule θ (x, μ)
      = memValue G 𝒰 own (tiltFilter G 𝒰 own σ) σ (fun μ e b => rule μ e b) θ (x, (μ, s)) := by
  set u := UtilMeaning.pullMem (who := own) (mems := mems) (μ₀ := μ₀) (𝒰.meaning θ) with hu
  set GA := G.writeMem own mems μ₀ (otherTilt G 𝒰 own σ) with hGA
  set πA := (tiltMemRule G 𝒰 own σ land1 mems μ₀ rule).policy own mems μ₀ (σ θ) with hπA
  set TA := Staged.linear GA πA (fun m => GA.weight u.disc m • u.reward m)
    (fun m => GA.weight u.disc m * u.factor m) u.final with hTA
  set F := tiltFilter G 𝒰 own σ with hF
  set u' := (𝒰.meaning θ).pull (Mem := FinDist K Γ × X) with hu'
  set TM := Staged.linear (beliefForm G F) (memPolicy G own σ (fun μ e b => rule μ e b) θ)
    (fun m => (beliefForm G F).weight u'.disc m • u'.reward m)
    (fun m => (beliefForm G F).weight u'.disc m * u'.factor m) u'.final with hTM
  have hvA : routeAValue G 𝒰 own σ land1 mems μ₀ rule θ = TA.value 0 :=
    (Staged.linear_value _ _ _ _ _ _).symm
  have hvM : memValue G 𝒰 own F σ (fun μ e b => rule μ e b) θ = TM.value 0 :=
    (Staged.linear_value _ _ _ _ _ _).symm
  have hmr := tiltMemRule_onMenu G 𝒰 own σ land1 h₀ (rule := rule) hr
  have honA : πA.OnMenu GA := Aspiration.MemRule.policy_onMenu _ own mems μ₀ G _ (σ θ) hmr (hσ θ)
  have honM := memPolicy_onMenu G own F hσ (rule := fun μ e b => rule μ e b) hr θ
  have hlocA : TA.Local := Staged.linear_local _ _ honA _ _ _
  have hlocM : TM.Local := Staged.linear_local _ _ honM _ _ _
  have hrkA : GA.RankLaw := G.writeMem_rankLaw own mems μ₀ _ hG
  have hrkM : (beliefForm G F).RankLaw := G.augment_rankLaw _ _ hG
  rw [hvA, hvM]
  induction hn : G.rank x using Nat.strong_induction_on generalizing x μ s with
  | _ n ih =>
  rw [Staged.value_eq hrkA hlocA 0 (x, μ), Staged.value_eq hrkM hlocM 0 (x, (μ, s))]
  set VA := TA.value 0 with hVA
  set VM := TM.value 0 with hVM
  have htA : GA.isTerminal (x, μ) = G.isTerminal x := by
    simp [EventGameForm.isTerminal, hGA, EventGameForm.writeMem, FinDist.map]
  simp only [hTA, hTM, Staged.step, Staged.linear, beliefForm, augment_isTerminal, htA]
  simp only [hGA, EventGameForm.writeMem, EventGameForm.augment, FinDist.expect_map]
  congr 1
  refine FinDist.expect_congr _ _ _ fun p hp hw => ?_
  obtain ⟨⟨e, y⟩, w⟩ := p
  have hpc : (G.pre x).Charges (e, y) := ⟨w, hp, hw⟩
  obtain rfl : y = x := hkeep x (e, y) hpc
  dsimp only
  by_cases ho : own (S.owner e) = true
  · simp only [hπA, Aspiration.MemRule.policy, ho, ↓reduceIte, tiltMemRule, memPolicy,
      FinDist.expect_map]
    refine FinDist.expect_congr _ _ _ fun a ha hwa => ?_
    refine FinDist.expect_congr _ _ _ fun x' hx' hwx' => ?_
    have hmove : G.IsMove ⟨y, e, y, a.1, x'.1⟩ :=
      ⟨hpc, hr _ _ _ a.1 ⟨a.2, ha, hwa⟩, ⟨x'.2, hx', hwx'⟩⟩
    obtain ⟨hI, hmem⟩ := hinv y μ hx _ hmove rfl
    have hx1 : x'.1 = land1 e y a.1 := hl1 e y a.1 x'.1 ho ⟨x'.2, hx', hwx'⟩
    have hc : clampTo mems μ₀ (tiltStep G 𝒰 own σ μ ⟨y, e, y, a.1, land1 e y a.1⟩)
        = tiltStep G 𝒰 own σ μ ⟨y, e, y, a.1, x'.1⟩ := by
      rw [← hx1]; exact ite_eq_left_of_eq_true _ _ (eq_true (hmem ho))
    have hlt : G.rank x'.1 < n := hn ▸ hG _ hmove
    have := ih (G.rank x'.1) hlt x'.1 _ y hI rfl
    simp only [hc, this, hF, tiltFilter, EventGameForm.weight, Move.forgetMem, Move.forget, hu,
      hu', UtilMeaning.pullMem, UtilMeaning.pull]
  · simp only [hπA, Aspiration.MemRule.policy, ho, Bool.false_eq_true, ↓reduceIte, memPolicy,
      FinDist.expect_map]
    refine FinDist.expect_congr _ _ _ fun a ha hwa => ?_
    refine FinDist.expect_congr _ _ _ fun x' hx' hwx' => ?_
    have hmove : G.IsMove ⟨y, e, y, a.1, x'.1⟩ :=
      ⟨hpc, hσ θ _ _ a.1 ⟨a.2, ha, hwa⟩, ⟨x'.2, hx', hwx'⟩⟩
    obtain ⟨hI, -⟩ := hinv y μ hx _ hmove rfl
    have hlt : G.rank x'.1 < n := hn ▸ hG _ hmove
    have := ih (G.rank x'.1) hlt x'.1 _ y hI rfl
    simp only [this, hF, tiltFilter, otherTilt, EventGameForm.weight, Move.forgetMem, Move.forget,
      hu, hu', UtilMeaning.pullMem, UtilMeaning.pull]

end CIRL
end SafeAgents
