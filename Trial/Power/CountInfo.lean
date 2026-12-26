import Trial.Power.CountSMReadings
import Trial.Power.CountSMUnique

/-!
# Trial: The count under partial observation, with world states as the events of a goal

Step G4 of `notes/phase-a-g-semimarkov.md`, Section 5.4: information maps are added to the models
with durations of step G3, and the policies read information states. The definitions carry meaning
and are for review (plan rule 37); the claims are proved.

* **Models with information states** (`InfoModel`): a model of the SemiMarkov domain with a map
  `b_h` from the states to the information states of each human and one for the robot; the law
  `InfoModel.ReadsInfo`: menus and believed behaviour depend on the state only through the
  information states. `InfoModel.ofDur M d b bR`: the model with durations of step G3 with
  information maps; `InfoModel.ofFull M d`: with full information.
* **The count as an abstract object** (`InfoCountObject`), the admissible situations (`InfoAdm`),
  and the **compatibility axiom** of G4, `AxiomG4Full V V₃`: with full information the count is the
  count `V₃` of step G3.
* **The reading with world states as waypoints**: the goals are the singletons of the world states,
  as in G0 to G3. REC on the world successors (`AxiomRecWorld`), and (C1) at unit waits
  (`AxiomC1World`: the count depends only on the multiset of depth and probability of the goals).
* **What they force** (`infoCount_eq_of_rec`, `infoCount_eq_of_c1`): each of the two, with the
  compatibility, gives that the count of a model with information maps is the count of the same
  model with full information, so the maps matter only through the policy that reads them.
  `FirstTheoremCountInfo` (`firstTheoremCountInfo`): with the axioms of G3 for `V₃` the count is
  D-t, with the aim probabilities of the policy on information states: "the form is unchanged".
* **They can be met together** (`forgetInfo_axioms`): the count of G3 that ignores the maps.

The reading with observed states as waypoints is in `Trial/Power/CountInfoObs.lean`.

**Status**: every claim here is proved in Lean, with the standard axioms only; the definitions
are for review.
-/

namespace SafeAgents

open Set

/-! ### Models with information states -/

/-- **A model with information states** (step G4): a model of the SemiMarkov domain with the
information map `b_h` of every human and that of the robot. In the Round and SemiMarkov domains
as types every player observes the state; here a player observes its information state only, and
the law `InfoModel.ReadsInfo` asks that the behaviour respects this.

* `n`: the number of humans
* `St`: the world states
* `Ar`, `Ah`: the robot's and the humans' actions
* `Γ`: the goal labels
* `O`: the information states, one type for all players
* `K`: the scalars

The result is the type of such models. -/
structure InfoModel (n : ℕ) (St Ar Ah Γ O K : Type) extends SemiMarkovModel n St Ar Ah Γ K where
  /-- `b_h(x)`: the information state of the human `h` at the world state `x` -/
  info : Fin n → St → O
  /-- the information state of the robot at each world state -/
  infoR : St → O

namespace InfoModel

variable {n : ℕ} {St Ar Ah Γ O : Type}

/-- **Menus and believed behaviour read information states only**: at two states that are not
terminal, a player with the same information state has the same menu, and the believed joint law
of the humans, under every listed goal and without a goal, is the same if every human has the same
information state (the joint law may be correlated, as the core's `InfoPolicy`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`: as in `InfoModel` (implicit)
* `M`: the model

The result is a proposition, the conjunction of the fields. -/
structure ReadsInfo (M : InfoModel n St Ar Ah Γ O ℝ) : Prop where
  /-- the robot's menu reads its information state -/
  robotMenu_info : ∀ s s', M.terminal s = false → M.terminal s' = false →
    M.infoR s = M.infoR s' → M.robotMenu s = M.robotMenu s'
  /-- the menu of a human reads its information state -/
  humanMenu_info : ∀ h s s', M.terminal s = false → M.terminal s' = false →
    M.info h s = M.info h s' → M.humanMenu h s = M.humanMenu h s'
  /-- the believed behaviour under a listed goal reads the humans' information states:
  `π_h(b_h(x), g)` -/
  cond_info : ∀ h, ∀ g ∈ M.goals h, ∀ s s', M.terminal s = false → M.terminal s' = false →
    (∀ i, M.info i s = M.info i s') → M.cond h g s = M.cond h g s'
  /-- so does the believed behaviour when no goal is conditioned on -/
  joint_info : ∀ s s', M.terminal s = false → M.terminal s' = false →
    (∀ i, M.info i s = M.info i s') → M.joint s = M.joint s'

/-- **The robot's policy reads its information state only**.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`: as in `InfoModel` (implicit)
* `M`: the model
* `πr`: the robot's policy

The result is a proposition. -/
def PolicyReads (M : InfoModel n St Ar Ah Γ O ℝ) (πr : St → FinDist ℝ Ar) : Prop :=
  ∀ s s', M.terminal s = false → M.terminal s' = false → M.infoR s = M.infoR s' → πr s = πr s'

/-- **The model with durations and information maps**: the model `SemiMarkovModel.ofDur M d` of
step G3 with the maps `b` and `bR`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`: as in `InfoModel` (implicit)
* `M`: the model of the Round domain
* `d`: the duration of the round from each state
* `b`: the information map of each human
* `bR`: the information map of the robot

The result is a model with information states. -/
noncomputable def ofDur (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ) (b : Fin n → St → O)
    (bR : St → O) : InfoModel n St Ar Ah Γ O ℝ :=
  { SemiMarkovModel.ofDur M d with info := b, infoR := bR }

/-- **Full information**: every player observes the world state.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `InfoModel` (implicit)
* `M`: the model of the Round domain
* `d`: the duration of the round from each state

The result is `ofDur M d` with the identity as every information map. -/
noncomputable abbrev ofFull (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ) :
    InfoModel n St Ar Ah Γ St ℝ :=
  ofDur M d (fun _ s => s) fun s => s

/-- with full information the law `ReadsInfo` holds in every model.

* `[NeZero n]`: it is not 0
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `InfoModel` (implicit)
* `M`: the model of the Round domain
* `d`: the durations

The result is `(ofFull M d).ReadsInfo`, for at least one human or none. -/
theorem ofFull_readsInfo [NeZero n] (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ) :
    (ofFull M d).ReadsInfo where
  robotMenu_info := by rintro s _ - - rfl; rfl
  humanMenu_info := by rintro h s _ - - rfl; rfl
  cond_info := by
    intro h g _ s s' _ _ hs
    obtain rfl : s = s' := hs ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    rfl
  joint_info := by
    intro s s' _ _ hs
    obtain rfl : s = s' := hs ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    rfl

end InfoModel

/-! ### The count and the compatibility axiom -/

/-- **A count on models with information states, as an abstract object**: a function of the model
(which contains the information maps), the robot's policy, the human and the world state.

* `K`: the scalars

The result is the type of such counts. -/
structure InfoCountObject (K : Type) where
  /-- the count of the human at the world state -/
  val : ∀ {n : ℕ} {St Ar Ah Γ O : Type},
    InfoModel n St Ar Ah Γ O K → (St → FinDist K Ar) → Fin n → St → K

/-- **An admissible situation of step G4 with world states as waypoints**: a model with durations
of the domain of G3 (acyclic, goals the singletons of the world states, Assumption T, durations at
least 0, terminal waits 1) with information maps that the menus and the believed behaviour read,
and a policy of the robot on its menus that reads its information state. Assumption T is asked of
the policy on information states: while the human aims at a goal, the probability of the next step
towards it is that under the aim at the next waypoint.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`: as in `InfoModel` (implicit)
* `M`: the model of the Round domain
* `d`: the durations
* `b`, `bR`: the information maps of the humans and of the robot
* `πr`: the robot's policy

The result is a proposition, the conjunction of the fields. -/
structure InfoAdm {n : ℕ} {St Ar Ah Γ O : Type} (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ)
    (b : Fin n → St → O) (bR : St → O) (πr : St → FinDist ℝ Ar) : Prop where
  /-- the model with durations lies in the domain of G3 -/
  dom : durDagDomainT M d
  /-- menus and believed behaviour read information states -/
  reads : (InfoModel.ofDur M d b bR).ReadsInfo
  /-- the robot's policy is one on its menus -/
  policy : IsPolicy M.robotMenu πr
  /-- the robot's policy reads its information state -/
  policy_reads : (InfoModel.ofDur M d b bR).PolicyReads πr

/-- an admissible situation stays admissible with full information.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`: as in `InfoModel` (implicit)
* `M`, `d`, `b`, `bR`, `πr`: as in `InfoAdm` (implicit)
* `hA`: the situation is admissible
* `h`: a human (its existence makes the state readable from the information states)

The result is `InfoAdm M d (fun _ s => s) (fun s => s) πr`. -/
theorem InfoAdm.full {n : ℕ} {St Ar Ah Γ O : Type} {M : RoundModel n St Ar Ah Γ ℝ} {d : St → ℝ}
    {b : Fin n → St → O} {bR : St → O} {πr : St → FinDist ℝ Ar} (hA : InfoAdm M d b bR πr)
    (h : Fin n) : InfoAdm M d (fun _ s => s) (fun s => s) πr :=
  haveI : NeZero n := ⟨fun hn => (hn ▸ h).elim0⟩
  ⟨hA.dom, InfoModel.ofFull_readsInfo M d, hA.policy, by rintro s _ - - rfl; rfl⟩

/-- **The compatibility axiom of step G4**: with full information the count is the count `V₃` of
step G3, on the models with durations of the domain of G3.

* `V`: the count on models with information states
* `V₃`: the count of step G3

The result is that proposition. -/
def AxiomG4Full (V : InfoCountObject ℝ) (V₃ : SMCountObject ℝ) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), durDagDomainT M d → IsPolicy M.robotMenu πr →
    V.val (InfoModel.ofFull M d) πr h s = V₃.val (SemiMarkovModel.ofDur M d) πr h s

/-! ### World states as waypoints: REC and (C1) -/

/-- **REC on the world successors, as far as the situations realise it**: some admissible
situation has at some state the wait `w`, the multiset `m` of the pairs `(q_h(s, c), V(c))` over
the world successors `c`, and the count `v`. The aim probability `q_h(s, c)` is that of the step to
`c` under the policy that reads `b_h(s)`.

* `V`: the count
* `w`: the wait of the state
* `m`: the pairs of the successors
* `v`: the count at the state

The result is that proposition. -/
def InfoRecAt (V : InfoCountObject ℝ) (w : ℝ) (m : Multiset (ℝ × ℝ)) (v : ℝ) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ O : Type) (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ)
    (b : Fin n → St → O) (bR : St → O) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St),
    InfoAdm M d b bR πr ∧ d s = w ∧
      ((M.children s).val.map fun c =>
        (M.aimProb πr h s c, V.val (InfoModel.ofDur M d b bR) πr h c)) = m ∧
      V.val (InfoModel.ofDur M d b bR) πr h s = v

/-- **Axiom REC with world states as waypoints**: the count is a function of the wait and of the
pairs `(q_h(s, c), V(c))` of the world successors, one function for all situations; it does not
read the information maps otherwise.

* `V`: the count

The result is that proposition. -/
def AxiomRecWorld (V : InfoCountObject ℝ) : Prop :=
  ∀ (w : ℝ) (m : Multiset (ℝ × ℝ)) (v v' : ℝ), InfoRecAt V w m v → InfoRecAt V w m v' → v = v'

/-- **The count against the goals, world states as waypoints, at unit waits, as far as the
situations realise it**: some admissible situation with unit waits has at some state the multiset
`m` of the pairs (depth, probability) of the goals reached with a probability other than 0, the
goals being the paths of world states (`RoundModel.depthProbs`), and the count `v`.

* `V`: the count
* `m`: the pairs of the goals
* `v`: the count at the state

The result is that proposition. -/
def InfoGoalsAt (V : InfoCountObject ℝ) (m : Multiset (ℕ × ℝ)) (v : ℝ) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ O : Type) (M : RoundModel n St Ar Ah Γ ℝ) (b : Fin n → St → O)
    (bR : St → O) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St),
    InfoAdm M (fun _ => 1) b bR πr ∧ ((M.depthProbs πr h s).filter fun kp => kp.2 ≠ 0) = m ∧
      V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s = v

/-- **(C1) with world states as waypoints, at unit waits**: the count depends only on the multiset
of the pairs (depth, probability) of the goals reached with a probability other than 0, the goals
being the paths of world states (the axiom (CN5) of G0, which comes from (C1) and (I1)).

* `V`: the count

The result is that proposition. -/
def AxiomC1World (V : InfoCountObject ℝ) : Prop :=
  ∀ (m : Multiset (ℕ × ℝ)) (v v' : ℝ), InfoGoalsAt V m v → InfoGoalsAt V m v' → v = v'

/-- **REC and the compatibility force the count of the same model with full information**: by
induction on the rank the successors have the same counts with the maps `b`, `bR` as with full
information, the pairs of the state agree, and REC gives the state.

* `V`: the count (implicit)
* `V₃`: the count of G3 (implicit)
* `hF`: `AxiomG4Full V V₃`
* `hR`: `AxiomRecWorld V`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`: as in `InfoModel` (implicit)
* `M`, `d`, `b`, `bR`, `πr`: the situation (implicit)
* `hA`: it is admissible
* `h`: the human
* `s`: the state

The result is `V.val (ofDur M d b bR) πr h s = V₃.val (SemiMarkovModel.ofDur M d) πr h s`. -/
theorem infoCount_eq_of_rec {V : InfoCountObject ℝ} {V₃ : SMCountObject ℝ}
    (hF : AxiomG4Full V V₃) (hR : AxiomRecWorld V) {n : ℕ} {St Ar Ah Γ O : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {d : St → ℝ} {b : Fin n → St → O} {bR : St → O}
    {πr : St → FinDist ℝ Ar} (hA : InfoAdm M d b bR πr) (h : Fin n) (s : St) :
    V.val (InfoModel.ofDur M d b bR) πr h s = V₃.val (SemiMarkovModel.ofDur M d) πr h s := by
  have hM : M.toRoundForm.WF := hA.dom.1.1.form
  suffices key : ∀ (k : ℕ) (s : St), M.rank s < k →
      V.val (InfoModel.ofDur M d b bR) πr h s = V.val (InfoModel.ofFull M d) πr h s from
    (key _ s (Nat.lt_succ_self _)).trans (hF M d πr h s hA.dom hA.policy)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    refine hR (d s) _ _ _ ⟨n, St, Ar, Ah, Γ, O, M, d, b, bR, πr, h, s, hA, rfl, rfl, rfl⟩
      ⟨n, St, Ar, Ah, Γ, St, M, d, fun _ s => s, fun s => s, πr, h, s, hA.full h, rfl, ?_, rfl⟩
    refine Multiset.map_congr rfl fun c hc => ?_
    have := RoundModel.rank_lt_of_isChild hM (RoundModel.mem_children.1 hc)
    exact congrArg (Prod.mk (M.aimProb πr h s c)) (ih c (by omega)).symm

/-- **(C1) and the compatibility force the count of the same model with full information**, at
unit waits: the goals of the state are the same.

* `V`: the count (implicit)
* `V₃`: the count of G3 (implicit)
* `hF`: `AxiomG4Full V V₃`
* `hC`: `AxiomC1World V`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`: as in `InfoModel` (implicit)
* `M`, `b`, `bR`, `πr`: the situation (implicit)
* `hA`: it is admissible, with unit waits
* `h`: the human
* `s`: the state

The result is `V.val (ofDur M 1 b bR) πr h s = V₃.val (SemiMarkovModel.ofRound M) πr h s`. -/
theorem infoCount_eq_of_c1 {V : InfoCountObject ℝ} {V₃ : SMCountObject ℝ}
    (hF : AxiomG4Full V V₃) (hC : AxiomC1World V) {n : ℕ} {St Ar Ah Γ O : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {b : Fin n → St → O} {bR : St → O} {πr : St → FinDist ℝ Ar}
    (hA : InfoAdm M (fun _ => 1) b bR πr) (h : Fin n) (s : St) :
    V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s =
      V₃.val (SemiMarkovModel.ofRound M) πr h s :=
  (hC _ _ _ ⟨n, St, Ar, Ah, Γ, O, M, b, bR, πr, h, s, hA, rfl, rfl⟩
    ⟨n, St, Ar, Ah, Γ, St, M, fun _ s => s, fun s => s, πr, h, s, hA.full h, rfl, rfl⟩).trans
    (hF M (fun _ => 1) πr h s hA.dom hA.policy)

/-! ### The characterisation: the form is unchanged -/

/-- **The count of G4 with world states as waypoints is D-t** (step G4, the note's Section 5.4,
"the form is unchanged"): let `V` be a count on models with information states that meets REC on
the world successors and is, with full information, a count `V₃` of step G3: compatible with G1,
with the shape `c(d) + δ(d) Σ q^ζ V(c)`, `δ > 0` monotone or antitone, and with the split of a
wait. Then `ζ > 0` and for some `a > 0`, in every admissible situation, `V` is D-t of the model for
`a ≠ 1`, and `V(s) = d(s) + Σ q^ζ V(c)` for `a = 1` and `c` monotone. The aim probabilities `q` are
those of the policy that reads the information states; the maps do not enter otherwise.

**Status**: proved in Lean (`firstTheoremCountInfo`).

The result is the proposition. -/
def FirstTheoremCountInfo : Prop :=
  ∀ (V : InfoCountObject ℝ) (V₃ : SMCountObject ℝ) (c δ : ℝ → ℝ) (ζ : ℝ),
    AxiomRecWorld V → AxiomG4Full V V₃ → AxiomG3CompatSM V₃ → (∀ d, 0 ≤ d → 0 < δ d) →
    (MonotoneOn δ (Ici 0) ∨ AntitoneOn δ (Ici 0)) → G3ShapeWith V₃ durDagDomainT c δ ζ →
    AxiomG3SplitSM V₃ durDagDomainT →
    ∃ a : ℝ, 0 < a ∧ 0 < ζ ∧
      (a ≠ 1 → ∀ {n : ℕ} {St Ar Ah Γ O : Type} (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ)
        (b : Fin n → St → O) (bR : St → O) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St),
        InfoAdm M d b bR πr → V.val (InfoModel.ofDur M d b bR) πr h s =
          (dtCount a ζ).val (SemiMarkovModel.ofDur M d) πr h s) ∧
      (a = 1 → MonotoneOn c (Ici 0) → ∀ {n : ℕ} {St Ar Ah Γ O : Type}
        (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ) (b : Fin n → St → O) (bR : St → O)
        (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St),
        InfoAdm M d b bR πr → V.val (InfoModel.ofDur M d b bR) πr h s =
          (dtCountOne ζ).val (SemiMarkovModel.ofDur M d) πr h s)

/-- `FirstTheoremCountInfo` holds: `infoCount_eq_of_rec` gives `V₃`, and `firstTheoremCountSMFull`
gives D-t.

The result is `FirstTheoremCountInfo`. -/
theorem firstTheoremCountInfo : FirstTheoremCountInfo := by
  intro V V₃ c δ ζ hR hF hC hpos hmono hSh hSp
  obtain ⟨a, ha, hζ, -, h1, h2⟩ := firstTheoremCountSMFull V₃ c δ ζ hC hpos hmono hSh hSp
  refine ⟨a, ha, hζ, fun ha1 => ?_, fun ha1 hcm => ?_⟩
  · intro n St Ar Ah Γ O M d b bR πr h s hA
    exact (infoCount_eq_of_rec hF hR hA h s).trans (h1 ha1 M d πr h s hA.dom hA.policy)
  · intro n St Ar Ah Γ O M d b bR πr h s hA
    exact (infoCount_eq_of_rec hF hR hA h s).trans (h2 ha1 hcm M d πr h s hA.dom hA.policy)

/-! ### The axioms can be met together -/

/-- **The count of G3 that ignores the information maps**: `V₃` of the model with durations.

* `V₃`: the count of step G3

The result is a count on models with information states. -/
def forgetInfo (V₃ : SMCountObject ℝ) : InfoCountObject ℝ where
  val M πr h s := V₃.val M.toSemiMarkovModel πr h s

/-- D-t is N2 at unit waits, for `0 < a ≠ 1` and `ζ > 0` (`durShapeCount_unit`).

* `a`, `ζ`: the discount per unit of time and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a ≠ 1`
* `hζ`: `0 < ζ`

The result is `AxiomG3UnitSM (dtCount a ζ) a ζ`. -/
theorem dtCount_unit {a ζ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hζ : 0 < ζ) :
    AxiomG3UnitSM (dtCount a ζ) a ζ := by
  refine durShapeCount_unit (c := fun d => (1 - a ^ (ζ * d)) / (1 - a ^ ζ))
    (δ := fun d => a ^ (ζ * d)) ha.le ?_ ?_
  · show (1 - a ^ (ζ * 1)) / (1 - a ^ ζ) = 1
    rw [mul_one]
    exact div_self (sub_ne_zero.2 (Ne.symm (rpow_ne_one_of ha ha1 hζ.ne')))
  · show a ^ (ζ * 1) = a ^ ζ
    rw [mul_one]

/-- **D-t that ignores the maps meets the axioms of G4 with world states as waypoints**, for
`0 < a ≠ 1` and `ζ > 0`: the compatibility, REC and (C1); so the hypotheses of
`FirstTheoremCountInfo` are met together (`dtCount_axioms`).

* `a`, `ζ`: the discount per unit of time and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a ≠ 1`
* `hζ`: `0 < ζ`

The result is the conjunction of the three statements. -/
theorem forgetInfo_axioms {a ζ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hζ : 0 < ζ) :
    AxiomG4Full (forgetInfo (dtCount a ζ)) (dtCount a ζ) ∧
      AxiomRecWorld (forgetInfo (dtCount a ζ)) ∧ AxiomC1World (forgetInfo (dtCount a ζ)) := by
  refine ⟨fun _ _ _ _ _ _ _ => rfl, ?_, ?_⟩
  · rintro w m v v' ⟨n, St, Ar, Ah, Γ, O, M, d, b, bR, πr, h, s, hA, hw, hm, hv⟩
      ⟨n', St', Ar', Ah', Γ', O', M', d', b', bR', πr', h', s', hA', hw', hm', hv'⟩
    exact axiomCN1D_of_shape (durShapeCount_shape _ _ ζ) w m v v'
      ⟨n, St, Ar, Ah, Γ, M, d, πr, h, s, durDagDomainT_sub hA.dom, hA.policy, hw, hm, hv⟩
      ⟨n', St', Ar', Ah', Γ', M', d', πr', h', s', durDagDomainT_sub hA'.dom, hA'.policy, hw',
        hm', hv'⟩
  · rintro m v v' ⟨n, St, Ar, Ah, Γ, O, M, b, bR, πr, h, s, hA, hm, rfl⟩
      ⟨n', St', Ar', Ah', Γ', O', M', b', bR', πr', h', s', hA', hm', rfl⟩
    have a₁ : Adm singletonDagDomain M πr := ⟨hA.dom.1, hA.policy⟩
    have a₂ : Adm singletonDagDomain M' πr' := ⟨hA'.dom.1, hA'.policy⟩
    refine (dtCount_unit ha ha1 hζ M πr h s a₁).trans
      (Eq.trans ?_ (dtCount_unit ha ha1 hζ M' πr' h' s' a₂).symm)
    exact (n2Count_axioms ha hζ singletonDagDomain_sub).2.2.2.2.2.1 m _ _
      ⟨n, St, Ar, Ah, Γ, M, πr, h, s, a₁, hm, rfl⟩
      ⟨n', St', Ar', Ah', Γ', M', πr', h', s', a₂, hm', rfl⟩

end SafeAgents
