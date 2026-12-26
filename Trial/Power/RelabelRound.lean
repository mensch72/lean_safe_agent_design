import SafeAgents.Models.Domains.RoundCopy
import SafeAgents.Power.Axioms.FirstTheorems
import SafeAgents.Power.Axioms.Realise
import SafeAgents.Power.Axioms.P
import SafeAgents.Power.Axioms.T
import SafeAgents.Power.Axioms.L

/-!
# Trial: Relabelling on models in rounds: capability, individual power, present power

The Round domain as a type (`RoundModel`).  A relabelling renames the states, the robot's
actions, the humans' actions and the goal labels by bijections; the humans themselves (`Fin n`)
keep their numbers.  `M.RelabelledAlong f ar ah γ M'` says that `M'` is `M` with the names
changed (a relation, ruling 107).

* `RoundModel.RelabelledAlong`: the relation; `stepLaw_eq`: the step law is carried.
* `RoundRelabelPair`: two admissible situations of a domain, the second the first relabelled.
* Candidate axioms on the abstract objects of the Round domain (definitions, not axioms of
  Lean): `RoundAxiomRelabelC`, `RoundAxiomRelabelI`, `RoundAxiomRelabelP`, `RoundAxiomRelabelT`,
  `RoundAxiomRelabelL`.
* Verdicts, proved:
  * level C: the form of the first theorem forces it, `roundAxiomRelabelC_of_gacForm`
    (induction on the rank), on every domain inside the Round domain;
  * level I: it follows from level C and neutrality (I1a), `roundAxiomRelabelI_of_axiomI1a`;
    so every form `IPSumForm` has it, `roundAxiomRelabelI_of_ipSumForm`;
  * level P: it follows from level I and anonymity (P1a), `roundAxiomRelabelP_of_axiomP1a`.
  The levels T and L are in `Trial/Power/RelabelRoundTL.lean`.

## Choices to revisit (for review)

* **The humans are not permuted.**  A permutation of `Fin n` would also permute the entries of
  the joint actions; anonymity (P1) speaks of it at level P.
* **Entry by entry**, with the rank carried, and menus and lists of goals carried as lists, as
  on the general layer (`Trial/Power/Relabel.lean`).
* **The axioms speak of admissible situations of a domain on both sides**, of listed goals
  (level C), of lists of counted humans without repetitions that are not empty (levels P, T, L)
  and of plays (level T): the situations of which the forms of the levels speak.
-/

namespace SafeAgents

variable {n : ℕ} {St St' Ar Ar' Ah Ah' Γ Γ' : Type}

/-! ### The relation -/

/-- **a model of the Round domain relabelled along bijections** of the states `f`, of the
robot's actions `ar`, of the humans' actions `ah` and of the goal labels `γ`: every datum of
`M'` at the images is the image of the datum of `M`.  Weighted lists are carried entry by
entry, menus and the lists of goals as lists; a joint action of the humans is renamed entry by
entry; the humans keep their numbers.

* `n`: the number of humans
* `St`, `St'`: the states
* `Ar`, `Ar'`: the robot's actions
* `Ah`, `Ah'`: the humans' actions
* `Γ`, `Γ'`: the goal labels
* `K`: the scalars
* `f`, `ar`, `ah`, `γ`: the bijections of the states, the robot's actions, the humans' actions
  and the goal labels
* `M`: the first model
* `M'`: the second model

The result is a proposition, the conjunction of the ten fields. -/
structure RoundModel.RelabelledAlong {K : Type} (f : St ≃ St') (ar : Ar ≃ Ar') (ah : Ah ≃ Ah')
    (γ : Γ ≃ Γ') (M : RoundModel n St Ar Ah Γ K) (M' : RoundModel n St' Ar' Ah' Γ' K) :
    Prop where
  /-- the image of a state is terminal iff the state is

  * `s`: the state -/
  terminal : ∀ s, M'.terminal (f s) = M.terminal s
  /-- the robot's menu at the image of a state is its menu at the state, renamed

  * `s`: the state -/
  robotMenu : ∀ s, M'.robotMenu (f s) = (M.robotMenu s).map ar
  /-- the menu of a human at the image of a state is its menu at the state, renamed

  * `h`: the human
  * `s`: the state -/
  humanMenu : ∀ h s, M'.humanMenu h (f s) = (M.humanMenu h s).map ah
  /-- the transition law at the images is the transition law, renamed entry by entry

  * `s`: the state
  * `a`: the robot's action
  * `as`: the humans' joint action -/
  trans : ∀ s a as, M'.trans (f s) (ar a) (as.map ah) = (M.trans s a as).map f
  /-- the rank of the image of a state is the rank of the state

  * `s`: the state -/
  rank : ∀ s, M'.rank (f s) = M.rank s
  /-- the goals of a human are its goals, renamed, in their order

  * `h`: the human -/
  goals : ∀ h, M'.goals h = (M.goals h).map γ
  /-- the image of a goal holds at the image of a state iff the goal holds at the state

  * `g`: the goal label
  * `s`: the state -/
  target : ∀ g s, M'.target (γ g) (f s) = M.target g s
  /-- the believed joint law under the image of a goal is the believed joint law, renamed

  * `h`: the human
  * `g`: the goal label
  * `s`: the state -/
  cond : ∀ h g s, M'.cond h (γ g) (f s) = (M.cond h g s).map (List.map ah)
  /-- the believed joint law without a goal is carried

  * `s`: the state -/
  joint : ∀ s, M'.joint (f s) = (M.joint s).map (List.map ah)
  /-- the weights of the states are carried -/
  weight : M'.weight = M.weight.map f

/-- **the step law is carried**: for relabelled models, a robot's policy that is carried and a
joint law of the humans that is carried, the step law at the image of a state is the image of
the step law, entry by entry.

* `hM`, `hπ`, `hν`: `RoundModel.RelabelledAlong f ar ah γ M M'`; `∀ (s : St), πr' (f s) =
  FinDist.map (⇑ar) (πr s)`; `∀ (s : St), ν' (f s) = FinDist.map (List.map ⇑ah) (ν s)`
* `n`, `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the number of humans, the states, the
  actions and the goal labels
* `K`, `[Mul K]`: the scalars, with a multiplication
* `f`, `ar`, `ah`, `γ`: the bijections
* `M`, `M'`: the two models, with `hM`: `M'` is `M` relabelled
* `πr`, `πr'`: the robot's two policies, with `hπ`: `πr' (f s) = (πr s).map ar`
* `ν`, `ν'`: the two joint laws of the humans, with `hν`: `ν' (f s) = (ν s).map (List.map ah)`
* `s`: the state

The result is `M'.stepLaw πr' ν' (f s) = (M.stepLaw πr ν s).map f`. -/
theorem RoundModel.RelabelledAlong.stepLaw_eq {K : Type} [Mul K] {f : St ≃ St'} {ar : Ar ≃ Ar'}
    {ah : Ah ≃ Ah'} {γ : Γ ≃ Γ'} {M : RoundModel n St Ar Ah Γ K}
    {M' : RoundModel n St' Ar' Ah' Γ' K} (hM : M.RelabelledAlong f ar ah γ M')
    {πr : St → FinDist K Ar} {πr' : St' → FinDist K Ar'} (hπ : ∀ s, πr' (f s) = (πr s).map ar)
    {ν : St → FinDist K (List Ah)} {ν' : St' → FinDist K (List Ah')}
    (hν : ∀ s, ν' (f s) = (ν s).map (List.map ah)) (s : St) :
    M'.stepLaw πr' ν' (f s) = (M.stepLaw πr ν s).map f := by
  simp only [RoundForm.stepLaw, hπ s, hν s, FinDist.bind_map', FinDist.map_bind', hM.trans]

variable {K : Type} [Field K] [LinearOrder K]

/-- **a relabelled pair of admissible situations**: the model `M'` is `M` relabelled, the
robot's policy `πr'` is `πr` with the actions renamed, and both situations are admissible in the
domain `𝒟`.

* `n`, `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the number of humans, the states, the
  actions and the goal labels
* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `𝒟`: the domain
* `f`, `ar`, `ah`, `γ`: the bijections of the states, the robot's actions, the humans' actions
  and the goal labels
* `M`, `M'`: the two models
* `πr`, `πr'`: the robot's two policies

The result is a proposition, the conjunction of the four fields. -/
structure RoundRelabelPair (𝒟 : RoundDomain K) (f : St ≃ St') (ar : Ar ≃ Ar') (ah : Ah ≃ Ah')
    (γ : Γ ≃ Γ') (M : RoundModel n St Ar Ah Γ K) (M' : RoundModel n St' Ar' Ah' Γ' K)
    (πr : St → FinDist K Ar) (πr' : St' → FinDist K Ar') : Prop where
  /-- the second model is the first, relabelled -/
  model : M.RelabelledAlong f ar ah γ M'
  /-- the robot's policy at the image of a state is its policy at the state, renamed

  * `s`: the state -/
  policy : ∀ s, πr' (f s) = (πr s).map ar
  /-- the first situation is admissible -/
  adm : Adm 𝒟 M πr
  /-- the second situation is admissible -/
  adm' : Adm 𝒟 M' πr'

/-! ### The candidate axioms -/

/-- **candidate axiom: GAC is invariant under relabelling** (level C, Round domain): on every
relabelled pair of admissible situations, the capability of a human for the image of a listed
goal at the image of a state is its capability for the goal at the state.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `C`: the GAC object of the Round domain
* `𝒟`: the domain

The result is a proposition. -/
def RoundAxiomRelabelC (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St St' Ar Ar' Ah Ah' Γ Γ' : Type} (f : St ≃ St') (ar : Ar ≃ Ar') (ah : Ah ≃ Ah')
    (γ : Γ ≃ Γ') (M : RoundModel n St Ar Ah Γ K) (M' : RoundModel n St' Ar' Ah' Γ' K)
    (πr : St → FinDist K Ar) (πr' : St' → FinDist K Ar'),
    RoundRelabelPair 𝒟 f ar ah γ M M' πr πr' → ∀ (h : Fin n) (g : Γ) (s : St), g ∈ M.goals h →
    C.val M' πr' h (γ g) (f s) = C.val M πr h g s

/-- **candidate axiom: individual power is invariant under relabelling** (level I, Round
domain): on every relabelled pair of admissible situations, the individual power of a human at
the image of a state is its individual power at the state.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `I`: the individual power object of the Round domain
* `𝒟`: the domain

The result is a proposition. -/
def RoundAxiomRelabelI (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St St' Ar Ar' Ah Ah' Γ Γ' : Type} (f : St ≃ St') (ar : Ar ≃ Ar') (ah : Ah ≃ Ah')
    (γ : Γ ≃ Γ') (M : RoundModel n St Ar Ah Γ K) (M' : RoundModel n St' Ar' Ah' Γ' K)
    (πr : St → FinDist K Ar) (πr' : St' → FinDist K Ar'),
    RoundRelabelPair 𝒟 f ar ah γ M M' πr πr' → ∀ (h : Fin n) (s : St),
    I.val M' πr' h (f s) = I.val M πr h s

/-- **candidate axiom: present aggregate power is invariant under relabelling** (level P, Round
domain): on every relabelled pair of admissible situations, for every list of counted humans
without repetitions that is not empty, the aggregate at the image of a state is the aggregate at
the state.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `P`: the present aggregate power object of the Round domain
* `𝒟`: the domain

The result is a proposition. -/
def RoundAxiomRelabelP (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St St' Ar Ar' Ah Ah' Γ Γ' : Type} (f : St ≃ St') (ar : Ar ≃ Ar') (ah : Ah ≃ Ah')
    (γ : Γ ≃ Γ') (M : RoundModel n St Ar Ah Γ K) (M' : RoundModel n St' Ar' Ah' Γ' K)
    (πr : St → FinDist K Ar) (πr' : St' → FinDist K Ar'),
    RoundRelabelPair 𝒟 f ar ah γ M M' πr πr' → ∀ (who : List (Fin n)) (s : St), who.Nodup →
    who ≠ [] → P.val M' πr' who (f s) = P.val M πr who s

/-- **candidate axiom: trajectory-specific power is invariant under relabelling** (level T,
Round domain): on every relabelled pair of admissible situations, for every list of counted
humans without repetitions that is not empty and every play, the value at the image of the play
is the value at the play.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `T`: the trajectory-specific power object of the Round domain
* `𝒟`: the domain

The result is a proposition. -/
def RoundAxiomRelabelT (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St St' Ar Ar' Ah Ah' Γ Γ' : Type} (f : St ≃ St') (ar : Ar ≃ Ar') (ah : Ah ≃ Ah')
    (γ : Γ ≃ Γ') (M : RoundModel n St Ar Ah Γ K) (M' : RoundModel n St' Ar' Ah' Γ' K)
    (πr : St → FinDist K Ar) (πr' : St' → FinDist K Ar'),
    RoundRelabelPair 𝒟 f ar ah γ M M' πr πr' → ∀ (who : List (Fin n)) (s : St)
    (rest : List St), who.Nodup → who ≠ [] → M.IsPlay s rest →
    T.val M' πr' who (f s) (rest.map f) = T.val M πr who s rest

/-- **candidate axiom: long-term power is invariant under relabelling** (level L, Round
domain): on every relabelled pair of admissible situations, for every list of counted humans
without repetitions that is not empty, the value at the image of a state is the value at the
state.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `L`: the long-term power object of the Round domain
* `𝒟`: the domain

The result is a proposition. -/
def RoundAxiomRelabelL (L : RoundLPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St St' Ar Ar' Ah Ah' Γ Γ' : Type} (f : St ≃ St') (ar : Ar ≃ Ar') (ah : Ah ≃ Ah')
    (γ : Γ ≃ Γ') (M : RoundModel n St Ar Ah Γ K) (M' : RoundModel n St' Ar' Ah' Γ' K)
    (πr : St → FinDist K Ar) (πr' : St' → FinDist K Ar'),
    RoundRelabelPair 𝒟 f ar ah γ M M' πr πr' → ∀ (who : List (Fin n)) (s : St), who.Nodup →
    who ≠ [] → L.val M' πr' who (f s) = L.val M πr who s

/-! ### Verdicts -/

/-- **the form of the first theorem forces invariance under relabelling at level C**: a GAC
object of the form `C = F (E f(C'))` below the goal (`GACForm`) on a domain inside the Round
domain has equal values on relabelled pairs of admissible situations.  By induction on the rank.

* `C`: the GAC object of the Round domain over ℝ
* `𝒟`: the domain
* `hsub`: every model of `𝒟` satisfies the laws of the Round domain
* `hC`: `C` has the form of the first theorem on `𝒟`

The result is `RoundAxiomRelabelC C 𝒟`. -/
theorem roundAxiomRelabelC_of_gacForm {C : RoundGACObject ℝ} {𝒟 : RoundDomain ℝ}
    (hsub : SubDomain 𝒟 (roundDomain ℝ)) (hC : GACForm C 𝒟) : RoundAxiomRelabelC C 𝒟 := by
  obtain ⟨φ, Φ, -, -, -, -, -, -, hform⟩ := hC
  intro n St St' Ar Ar' Ah Ah' Γ Γ' f ar ah γ M M' πr πr' hp h g s hg
  obtain ⟨hD, hπr⟩ := hp.adm
  have hWF : M.WF := hsub M hD
  have hg' : γ g ∈ M'.goals h := by
    rw [hp.model.goals h]
    exact List.mem_map.2 ⟨g, hg, rfl⟩
  have key : ∀ k s, M.rank s < k → C.val M' πr' h (γ g) (f s) = C.val M πr h g s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      exact absurd hs (Nat.not_lt_zero _)
    | succ k ih =>
      intro s hs
      rw [hform M' πr' h (γ g) (f s) hp.adm' hg', hform M πr h g s hp.adm hg,
        hp.model.target, hp.model.terminal]
      cases ht : M.target g s with
      | true => simp only [↓reduceIte]
      | false =>
        cases hterm : M.terminal s with
        | true => simp only [Bool.false_eq_true, ↓reduceIte]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hp.model.stepLaw_eq hp.policy (ν := M.cond h g) (ν' := M'.cond h (γ g))
            (hp.model.cond h g) s, FinDist.expect_map]
          refine congrArg Φ (FinDist.expect_congr _ _ _ fun p hp' hp0 => ?_)
          have hlt := RoundModel.stepLaw_rank_lt hWF hπr (hWF.cond_joint h g hg) hterm
            (y := p.1) ⟨p.2, hp', hp0⟩
          exact congrArg φ (ih p.1 (by omega))
  exact key _ s (Nat.lt_succ_self _)

/-- **neutrality carries invariance under relabelling from level C to level I**: if GAC is
invariant under relabelling and individual power depends on the realised multiset of the
capabilities only (I1a), individual power is invariant under relabelling.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `C`: the GAC object
* `I`: the individual power object
* `𝒟`: the domain
* `hC`: `C` is invariant under relabelling on `𝒟`
* `hI`: (I1a) for `C`, `I` on `𝒟`

The result is `RoundAxiomRelabelI I 𝒟`. -/
theorem roundAxiomRelabelI_of_axiomI1a {C : RoundGACObject K} {I : RoundIPObject K}
    {𝒟 : RoundDomain K} (hC : RoundAxiomRelabelC C 𝒟) (hI : AxiomI1a C I 𝒟) :
    RoundAxiomRelabelI I 𝒟 := by
  intro n St St' Ar Ar' Ah Ah' Γ Γ' f ar ah γ M M' πr πr' hp h s
  refine hI (capProfile C M πr h s) _ _
    ⟨n, St', Ar', Ah', Γ', M', πr', h, f s, hp.adm', ?_, rfl⟩
    ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hp.adm, rfl, rfl⟩
  unfold capProfile
  rw [hp.model.goals h, List.map_map]
  exact congrArg (fun l : List K => (l : Multiset K))
    (List.map_congr_left fun g hg => hC f ar ah γ M M' πr πr' hp h g s hg)

/-- **every sum form of individual power is invariant under relabelling**, given that GAC is:
if `I = F (∑_g f (C^g))` on the domain (`IPSumForm`) and `C` is invariant under relabelling, so
is `I`.

* `C`: the GAC object over ℝ
* `I`: the individual power object over ℝ
* `𝒟`: the domain
* `φ`, `Φ`: the inner and the outer function of the form
* `hI`: `I` has the sum form with `φ` and `Φ` on `𝒟`
* `hC`: `C` is invariant under relabelling on `𝒟`

The result is `RoundAxiomRelabelI I 𝒟`. -/
theorem roundAxiomRelabelI_of_ipSumForm {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}
    {𝒟 : RoundDomain ℝ} {φ Φ : ℝ → ℝ} (hI : IPSumForm C I 𝒟 φ Φ)
    (hC : RoundAxiomRelabelC C 𝒟) : RoundAxiomRelabelI I 𝒟 := by
  intro n St St' Ar Ar' Ah Ah' Γ Γ' f ar ah γ M M' πr πr' hp h s
  rw [hI M' πr' h (f s) hp.adm', hI M πr h s hp.adm, hp.model.goals h, List.map_map]
  exact congrArg (fun l : List ℝ => Φ l.sum)
    (List.map_congr_left fun g hg => congrArg φ (hC f ar ah γ M M' πr πr' hp h g s hg))

/-- **anonymity carries invariance under relabelling from level I to level P**: if individual
power is invariant under relabelling and the aggregate depends on the realised multiset of the
individual powers only (P1a), the aggregate is invariant under relabelling.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `I`: the individual power object
* `P`: the present aggregate power object
* `𝒟`: the domain
* `hI`: `I` is invariant under relabelling on `𝒟`
* `hP`: (P1a) for `I`, `P` on `𝒟`

The result is `RoundAxiomRelabelP P 𝒟`. -/
theorem roundAxiomRelabelP_of_axiomP1a {I : RoundIPObject K} {P : RoundPPObject K}
    {𝒟 : RoundDomain K} (hI : RoundAxiomRelabelI I 𝒟) (hP : AxiomP1a I P 𝒟) :
    RoundAxiomRelabelP P 𝒟 := by
  intro n St St' Ar Ar' Ah Ah' Γ Γ' f ar ah γ M M' πr πr' hp who s hnd hne
  refine hP (ipProfile I M πr who s) _ _
    ⟨n, St', Ar', Ah', Γ', M', πr', who, f s, hp.adm', hnd, hne, ?_, rfl⟩
    ⟨n, St, Ar, Ah, Γ, M, πr, who, s, hp.adm, hnd, hne, rfl, rfl⟩
  unfold ipProfile
  exact congrArg (fun l : List K => (l : Multiset K))
    (List.map_congr_left fun h _ => hI f ar ah γ M M' πr πr' hp h s)

end SafeAgents
