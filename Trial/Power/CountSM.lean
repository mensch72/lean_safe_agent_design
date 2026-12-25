import SafeAgents.Models.Domains.SemiMarkovModel
import SafeAgents.Power.Axioms.CountDuration
import SafeAgents.Power.Axioms.CountGraph
import SafeAgents.Power.Axioms.OnRound

/-!
# Trial: step G3 of the bridge on SemiMarkov models with durations: the statements (wave 12)

Step G3 of `notes/phase-a-g-semimarkov.md`, Section 5.3, was proved on the rule of a state only
(`SafeAgents/Power/Axioms/CountDuration.lean`). Here it is stated on models; the characterisation
is in `Trial/Power/CountSMFirst.lean`. The definitions below carry meaning and are for review
(plan rule 37).

* **The count on the SemiMarkov domain as a type** (`SMCountObject`, as `RoundCountObject`), and
  the restriction of the count of the general layer to it (`CountObject.onSemiMarkov`; the note's
  Section 7, point 1, default (a)).
* **The models with durations** (`SemiMarkovModel.ofDur M d`): a model `M` of the Round domain in
  which the round from the state `s` takes the fixed time `d s`. With `d = 1` it is
  `SemiMarkovModel.ofRound M` (`ofDur_one`); with `d ≥ 0` it meets the laws of the SemiMarkov
  domain (`ofDur_wf`).
* **The domains** of pairs `(M, d)` (`DurDomain`): 𝒟₃ (`durDagDomain`: `M` in 𝒟₁, `d ≥ 0`), and
  its part in which every terminal state has the wait 1 (`durDagDomainT`). The second domain is
  stated because the game form never runs the wait of a terminal state: there a count reads no
  wait that the model does not use, and a terminal state counts as on the Round domain.
* **The axioms**, in the reading on realised data of G0 to G2 (`CountRecD`: the wait, the pairs
  of the successors and the count of some state of some model): REC with the wait (`AxiomCN1D`),
  the split of a wait (`AxiomG3SplitSM`), (R0) (`AxiomG3ZeroSM`), N2 at unit waits
  (`AxiomG3UnitSM`), the compatibility with G1 (`AxiomG3CompatSM`: on the models of the Round
  domain the count is a count of G1), and the shape `c(d) + δ(d) Σ q^ζ V(c)` (`G3ShapeWith`).

**Status**: definitions for review; the two lemmas on `ofDur`, `durDagDomainT_sub` and
`countRecD_mono` are proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set

/-! ### The count on SemiMarkov models -/

/-- **The trajectory count as an abstract object on the models of the SemiMarkov domain as a
type**: `val M πr h s` stands for the count `V_h(s)` in the model `M` under the robot's policy
`πr`. It is `RoundCountObject` with `SemiMarkovModel` in place of `RoundModel`, so that the
count may read the waits.

* `K`: the scalars, the type of the values

The result is the type of such objects. -/
structure SMCountObject (K : Type) where
  /-- the value, for every model: `val M πr h s`, with `M` the model, `πr` the robot's policy,
  `h` the human, `s` the state; the result is `V_h(s)` -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SemiMarkovModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → K

/-- **the restriction of the count of the general layer to the SemiMarkov domain as a type**: in
a model `M` under the robot's policy `πr`, the count of `h` at `s` is that of the object at
`round s` in the world model, the record and the profile of `M` (as `IPObject.onRound`; decidable
equality of the states and actions chosen classically).

* `K`: the scalars (implicit)
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws of the record
* `C`: the count of the general layer

The result is a count on the SemiMarkov domain as a type (classical, not computable). -/
noncomputable def CountObject.onSemiMarkov {K : Type} [Field K] [DecidableEq K]
    (C : CountObject K) : SMCountObject K where
  val := fun {_n St Ar Ah _Γ} M πr h s =>
    haveI := Classical.decEq St; haveI := Classical.decEq Ar; haveI := Classical.decEq Ah
    C.val M.toWorld M.toHumanModel (M.toRoundModel.roundProfile πr) (RoundMover.human h)
      (RoundState.round s)

namespace SemiMarkovModel

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **A model with durations**: the model `M` of the Round domain in which the round from the
state `s` takes the fixed time `d s`, as a model of the SemiMarkov domain (as `ofRound`, which
is the case `d = 1`, and `ofTick`). The wait is read at the state at which the round began, so
it does not depend on the actions or on the landing: this is the "duration per event" of the
note's Section 5.3. A terminal state has a wait too, which the game form never runs.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model of the Round domain
* `d`: the duration of the round from each state

The result is a model of the SemiMarkov domain over ℝ. -/
noncomputable def ofDur (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ) :
    SemiMarkovModel n St Ar Ah Γ ℝ :=
  { M with wait := fun y _ => WaitLaw.fixed (d y.base) }

/-- a model with durations at least 0 of a model of the Round domain meets the laws of the
SemiMarkov domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `ofDur` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of `M`
* `d`: the durations (implicit)
* `hd`: `0 ≤ d s` for every `s`

The result is `(ofDur M d).WF`. -/
theorem ofDur_wf {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {d : St → ℝ} (hd : ∀ s, 0 ≤ d s) :
    (ofDur M d).WF :=
  ⟨hM.form, hM.goals_nodup, hM.cond_joint, hM.joint_joint, fun _ _ => WaitLaw.fixed_wf (hd _)⟩

/-- with every duration 1 the model with durations is the image of the Round model.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `ofDur` (implicit)
* `M`: the model

The result is `ofDur M (fun _ => 1) = ofRound M`. -/
theorem ofDur_one (M : RoundModel n St Ar Ah Γ ℝ) : ofDur M (fun _ => 1) = ofRound M := rfl

end SemiMarkovModel

/-! ### The domains -/

/-- **A domain of models with durations**: a class of pairs of a model of the type `RoundModel`
over ℝ and a duration of the round from each state; the pair stands for the model
`SemiMarkovModel.ofDur M d`. The binders are strict-implicit, as in `RoundDomain`.

It has no parameters; the result is the type of such predicates. -/
abbrev DurDomain : Type 1 :=
  ∀ ⦃n : ℕ⦄ ⦃St Ar Ah Γ : Type⦄, RoundModel n St Ar Ah Γ ℝ → (St → ℝ) → Prop

/-- **The domain 𝒟₃ of step G3** (the note's Section 5.3, with unit weights): the models of 𝒟₁
(`RoundModel.SingletonDag`: acyclic graphs, singleton goals, Assumption T) with a duration at
least 0 of the round from every state, a terminal state included.

It has no parameters; the result is a domain of models with durations. -/
def durDagDomain : DurDomain := fun _ _ _ _ _ M d => M.SingletonDag ∧ ∀ s, 0 ≤ d s

/-- **The part of 𝒟₃ in which every terminal state has the wait 1**, as on the Round domain. The
game form runs no round from a terminal state, so on this domain a count reads no wait that the
model does not use; a terminal state then counts as a state of the Round domain does.

It has no parameters; the result is a domain of models with durations. -/
def durDagDomainT : DurDomain := fun _ _ _ _ _ M d =>
  M.SingletonDag ∧ (∀ s, 0 ≤ d s) ∧ ∀ s, M.terminal s = true → d s = 1

/-- the domain with terminal waits 1 is a part of 𝒟₃.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `d`: the durations (implicit)
* `h`: `durDagDomainT M d`

The result is `durDagDomain M d`. -/
theorem durDagDomainT_sub {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {d : St → ℝ} (h : durDagDomainT M d) : durDagDomain M d := ⟨h.1, h.2.1⟩

/-! ### The axioms of G3 on models -/

/-- **The pairs of the successors in a model with durations**: the multiset of the pairs
`(q_h(s, c), V_h(c))` over the successors `c` of `s`, the count read in
`SemiMarkovModel.ofDur M d` (as `childPairs`).

* `V`: the count
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model of the Round domain
* `d`: the durations
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is a multiset of pairs of reals. -/
noncomputable def durPairs (V : SMCountObject ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    Multiset (ℝ × ℝ) :=
  (M.children s).val.map fun c =>
    (M.aimProb πr h s c, V.val (SemiMarkovModel.ofDur M d) πr h c)

/-- **The count against the wait and the pairs of the successors, as far as the domain realises
it**: in some model with durations of `𝒟`, under some policy of the robot, some human has at
some state the wait `w`, the multiset `m` of the pairs of the successors and the count `v`
(`CountRecAt` with the wait).

* `V`: the count
* `𝒟`: the domain
* `w`: the wait of the round from the state
* `m`: the multiset of pairs `(q, V(c))`
* `v`: the count at the state

The result is that proposition (the relation `R(w, m) = v` of REC with durations). -/
def CountRecD (V : SMCountObject ℝ) (𝒟 : DurDomain) (w : ℝ) (m : Multiset (ℝ × ℝ)) (v : ℝ) :
    Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), 𝒟 M d ∧ IsPolicy M.robotMenu πr ∧ d s = w ∧
      durPairs V M d πr h s = m ∧ V.val (SemiMarkovModel.ofDur M d) πr h s = v

/-- **REC with durations**: the count at a state is a function of its wait and of the multiset
of the pairs of its successors, one function for all models ((CN1) with the wait added).

* `V`: the count
* `𝒟`: the domain

The result is that proposition. -/
def AxiomCN1D (V : SMCountObject ℝ) (𝒟 : DurDomain) : Prop :=
  ∀ (w : ℝ) (m : Multiset (ℝ × ℝ)) (v v' : ℝ), CountRecD V 𝒟 w m v → CountRecD V 𝒟 w m v' →
    v = v'

/-- **Axiom (a) of G3 on models, the split of a wait**: a state with the wait `d₁ + d₂` and the
pairs `m` has the count of a state with the wait `d₁` whose only successor, reached surely, has
the count of a state with the wait `d₂` and the pairs `m` (the copy), as far as the domain
realises the three (`AxiomG3Split` read on models, in the reading on realised data of
`AxiomG2Split`).

* `V`: the count
* `𝒟`: the domain

The result is that proposition. -/
def AxiomG3SplitSM (V : SMCountObject ℝ) (𝒟 : DurDomain) : Prop :=
  ∀ (d₁ d₂ : ℝ) (m : Multiset (ℝ × ℝ)) (v x v' : ℝ), CountRecD V 𝒟 (d₁ + d₂) m v →
    CountRecD V 𝒟 d₂ m x → CountRecD V 𝒟 d₁ ((1, x) ::ₘ 0) v' → v = v'

/-- **Axiom (c) of G3 on models, (R0)**: a state with the wait 0 whose only successor, of count
`x`, is reached surely, has the count `x`: an inserted event of duration 0 changes nothing
(`AxiomG3Zero` read on models).

* `V`: the count
* `𝒟`: the domain

The result is that proposition. -/
def AxiomG3ZeroSM (V : SMCountObject ℝ) (𝒟 : DurDomain) : Prop :=
  ∀ x v : ℝ, CountRecD V 𝒟 0 ((1, x) ::ₘ 0) v → v = x

/-- **Axiom (b) of G3 on models with the parameters of N2**: on the models of the Round domain
(every wait 1) of 𝒟₁ the count is N2 with the discount `a` and the exponent `ζ`.

* `V`: the count
* `a`: the discount per step
* `ζ`: the exponent

The result is that proposition. -/
def AxiomG3UnitSM (V : SMCountObject ℝ) (a ζ : ℝ) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St), Adm singletonDagDomain M πr →
    V.val (SemiMarkovModel.ofRound M) πr h s = (n2Count a ζ).val M πr h s

/-- **The compatibility axiom of G3** (the note's Section 5: on the previous domain the new
count is the previous one): on the models of the Round domain, where every wait is 1, the count
is a count of G1, one that meets (CN0) to (CN6) on 𝒟₁ (as `AxiomG2Compat`). By
`firstTheoremCountGraphN2` it is then N2 there, which is (b).

* `V`: the count

The result is that proposition. -/
def AxiomG3CompatSM (V : SMCountObject ℝ) : Prop :=
  ∃ V₁ : RoundCountObject ℝ, (AxiomCN0 V₁ singletonDagDomain ∧ AxiomCN1 V₁ singletonDagDomain ∧
    AxiomCN2 V₁ singletonDagDomain ∧ AxiomCN3 V₁ singletonDagDomain ∧
    AxiomCN4 V₁ singletonDagDomain ∧ AxiomCN5 V₁ singletonDagDomain ∧
    AxiomCN6 V₁ singletonDagDomain) ∧
    ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (s : St), Adm singletonDagDomain M πr →
      V.val (SemiMarkovModel.ofRound M) πr h s = V₁.val M πr h s

/-- **The shape of G3 with `c`, `δ`, `ζ`** (the note's Section 5.3: REC, unit weights): every
realised state with the wait `w` and the pairs `m` has the count
`c(w) + δ(w) Σ q^ζ x` over the pairs `(q, x)` of `m` (`durRule`).

* `V`: the count
* `𝒟`: the domain
* `c`: the count of the state's own goal, by the wait
* `δ`: the discount of the successors, by the wait
* `ζ`: the exponent

The result is that proposition. -/
def G3ShapeWith (V : SMCountObject ℝ) (𝒟 : DurDomain) (c δ : ℝ → ℝ) (ζ : ℝ) : Prop :=
  ∀ (w : ℝ) (m : Multiset (ℝ × ℝ)) (v : ℝ), CountRecD V 𝒟 w m v → v = durRule c δ ζ w m

/-- a realisation in a part of a domain is one in the domain.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `hsub`: every pair of `𝒟` is one of `𝒟'`
* `w`, `m`, `v`: the wait, the pairs and the count (implicit)
* `hr`: `CountRecD V 𝒟 w m v`

The result is `CountRecD V 𝒟' w m v`. -/
theorem countRecD_mono {V : SMCountObject ℝ} {𝒟 𝒟' : DurDomain}
    (hsub : ∀ {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {d : St → ℝ},
      𝒟 M d → 𝒟' M d) {w : ℝ} {m : Multiset (ℝ × ℝ)} {v : ℝ} (hr : CountRecD V 𝒟 w m v) :
    CountRecD V 𝒟' w m v := by
  obtain ⟨n, St, Ar, Ah, Γ, M, d, πr, h, s, hD, hπ, hw, hm, hv⟩ := hr
  exact ⟨n, St, Ar, Ah, Γ, M, d, πr, h, s, hsub hD, hπ, hw, hm, hv⟩

end SafeAgents
