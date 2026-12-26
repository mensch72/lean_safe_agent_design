import SafeAgents.Power.CountKindThm

/-!
# A count that reads the kinds of the events and how long they take: definitions

In `SafeAgents/Power/CountKind.lean` a count may read of what kind each event is, for example an
own event or an event of others. In `SafeAgents/Power/CountSM.lean` it may read how long each event
takes. Here it may read both (`KindTimeCountObject`), and the axioms of the two files are put
together.

* **One event at a time** (`AxiomRecKindTime`): the count at a state follows from the kind and the
  duration of its event and from the chances and counts one event later.
* **What is read of a goal** (`ReadsOnly f`): a goal is a path of events. Of each path one can read
  the kinds and durations of its events in their order, the kind and duration of the event that
  begins where the path ends, and its probability (`KindGoal`). If two states have goals with the
  same data `f`, they have the same count.
* **The shape for one kind** (`AxiomDurShape`): the count is `c(d) + δ(d) Σ q^ζ V(c)`, `d` the
  duration, with a positive and monotone discount `δ`.
* **The counts** (`kindShapeCount c δ ζ`): this shape with functions and an exponent for each kind.
  With one exponent for all kinds the count is a sum over the goals (`kindShape_eq_goals`).

The theorems on which counts the axioms leave are in `VersionsKindTimeRate.lean` and
`VersionsKindTimeEvent.lean`.
-/

namespace SafeAgents

open Set

variable {n : ℕ} {St Ar Ah Γ κ : Type}

/-! ### The counts and their axioms -/

/-- **A count that reads the kinds of the events and how long they take**: a function of the model
with durations, of the kind of the event that begins at each state, of the robot's policy, the human
and the state (`KindCountObject` with durations, `SMCountObject` with kinds).

* `κ`: the kinds

The result is the type of such counts. -/
structure KindTimeCountObject (κ : Type) where
  /-- the count of the human at the state, for the labelling of the states with kinds -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type}, SemiMarkovModel n St Ar Ah Γ ℝ → (St → κ) →
    (St → FinDist ℝ Ar) → Fin n → St → ℝ

/-- the count on the models all of whose events are of the kind `k`: a count that reads durations
and no kinds.

* `κ`: the kinds (implicit)
* `V`: the count
* `k`: the kind

The result is a count on models with durations. -/
def KindTimeCountObject.pure (V : KindTimeCountObject κ) (k : κ) : SMCountObject ℝ where
  val M πr h s := V.val M (fun _ => k) πr h s

/-- the count on the models in which every event takes the time 1: a count that reads kinds and no
durations.

* `κ`: the kinds (implicit)
* `V`: the count

The result is a count that reads kinds. -/
def KindTimeCountObject.unit (V : KindTimeCountObject κ) : KindCountObject κ where
  val M lab πr h s := V.val (SemiMarkovModel.ofRound M) lab πr h s

/-- **The shape of a count with durations**: for some functions `c`, `δ` of the duration and some
exponent `ζ` every state whose event takes the time `d` has the count `c(d) + δ(d) Σ q^ζ V(c)`; the
discount `δ` is positive and never falls or never rises, and `c` never falls. Terminal states have
the duration 1. These are the hypotheses of `FirstTheoremCountSMFull` on the shape.

* `V`: the count

The result is that proposition. -/
def AxiomDurShape (V : SMCountObject ℝ) : Prop :=
  ∃ (c δ : ℝ → ℝ) (ζ : ℝ), (∀ d, 0 ≤ d → 0 < δ d) ∧
    (MonotoneOn δ (Ici 0) ∨ AntitoneOn δ (Ici 0)) ∧ MonotoneOn c (Ici 0) ∧
    G3ShapeWith V durDagDomainT c δ ζ

/-- **The count against the kind, the duration and the pairs of the successors**: in some model with
durations, with some labelling, a state has an event of the kind `k` that takes the time `w`, the
pairs `m` of its successors and the count `v` (`KindRecAt` with the duration, `CountRecD` with the
kind).

* `κ`: the kinds (implicit)
* `V`: the count
* `k`: the kind of the event
* `w`: how long it takes
* `m`: the pairs `(q(s, c), V(c))` of the successors
* `v`: the count at the state

The result is that proposition. -/
def KindTimeRecAt (V : KindTimeCountObject κ) (k : κ) (w : ℝ) (m : Multiset (ℝ × ℝ)) (v : ℝ) :
    Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ) (lab : St → κ)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), durDagDomainT M d ∧ IsPolicy M.robotMenu πr ∧
      lab s = k ∧ d s = w ∧
      ((M.children s).val.map fun x =>
        (M.aimProb πr h s x, V.val (SemiMarkovModel.ofDur M d) lab πr h x)) = m ∧
      V.val (SemiMarkovModel.ofDur M d) lab πr h s = v

/-- **One event at a time, with a rule for each kind**: the count at a state is a function of the
kind and the duration of its event and of the pairs of its successors, one function for all models
and labellings (`AxiomRecKind` with the duration).

* `κ`: the kinds (implicit)
* `V`: the count

The result is that proposition. -/
def AxiomRecKindTime (V : KindTimeCountObject κ) : Prop :=
  ∀ (k : κ) (w : ℝ) (m : Multiset (ℝ × ℝ)) (v v' : ℝ), KindTimeRecAt V k w m v →
    KindTimeRecAt V k w m v' → v = v'

/-! ### What there is to read of a goal -/

/-- **What there is to read of a goal**, that is of a path of events: the kinds and durations of the
events on the way, in their order; the kind and the duration of the event that begins where the path
ends; and the probability of the path, the product of the aim probabilities.

* `κ`: the kinds

The result is the type of these data. -/
abbrev KindGoal (κ : Type) : Type := List (κ × ℝ) × (κ × ℝ) × ℝ

/-- **The goals below a state with their data**, with some steps of fuel; the rank of the state is
enough fuel (`RoundModel.kindGoals` with durations).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `κ`: the humans, states, actions, goal labels and kinds (implicit)
* `M`: the model
* `d`: the duration of the event that begins at each state
* `lab`: its kind
* `πr`: the robot's policy
* `h`: the human
* the fuel and the state

The result is a multiset of data of goals. -/
noncomputable def RoundModel.kindTimeGoals (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ)
    (lab : St → κ) (πr : St → FinDist ℝ Ar) (h : Fin n) : ℕ → St → Multiset (KindGoal κ)
  | 0, s => ([], (lab s, d s), 1) ::ₘ 0
  | k + 1, s => ([], (lab s, d s), 1) ::ₘ (M.children s).val.bind fun x =>
      (RoundModel.kindTimeGoals M d lab πr h k x).map fun g =>
        ((lab s, d s) :: g.1, g.2.1, M.aimProb πr h s x * g.2.2)

/-- **Of a goal the count reads only `f`**: two states, of any two models with durations, whose
goals have the same data `f` equally often have the same count. The more `f` keeps, the weaker is
the axiom. With `f = id` the count may read the kinds and the durations of the events in their order
(`AxiomC1Kind` with durations).

* `κ`: the kinds (implicit)
* `β`: the type of what is read (implicit)
* `f`: what is read of a goal
* `V`: the count

The result is that proposition. -/
def ReadsOnly {β : Type} (f : KindGoal κ → β) (V : KindTimeCountObject κ) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} {n' : ℕ} {St' Ar' Ah' Γ' : Type} (M : RoundModel n St Ar Ah Γ ℝ)
    (M' : RoundModel n' St' Ar' Ah' Γ' ℝ) (d : St → ℝ) (d' : St' → ℝ) (lab : St → κ)
    (lab' : St' → κ) (πr : St → FinDist ℝ Ar) (πr' : St' → FinDist ℝ Ar') (h : Fin n)
    (h' : Fin n') (s : St) (s' : St'), durDagDomainT M d → durDagDomainT M' d' →
    IsPolicy M.robotMenu πr → IsPolicy M'.robotMenu πr' →
    (M.kindTimeGoals d lab πr h (M.rank s) s).map f =
      (M'.kindTimeGoals d' lab' πr' h' (M'.rank s') s').map f →
    V.val (SemiMarkovModel.ofDur M d) lab πr h s =
      V.val (SemiMarkovModel.ofDur M' d') lab' πr' h' s'

/-- a count that reads less of a goal reads no more than what determines it.

* `κ`: the kinds (implicit)
* `β`, `β'`: the types of what is read (implicit)
* `f`: what is read (implicit)
* `φ`: a function of what is read
* `V`: the count (implicit)
* `hV`: of a goal the count reads only `φ (f g)`

The result is that of a goal the count reads only `f`. -/
theorem ReadsOnly.of_comp {β β' : Type} {f : KindGoal κ → β} (φ : β → β')
    {V : KindTimeCountObject κ} (hV : ReadsOnly (φ ∘ f) V) : ReadsOnly f V := by
  intro n St Ar Ah Γ n' St' Ar' Ah' Γ' M M' d d' lab lab' πr πr' h h' s s' hD hD' hπ hπ' e
  refine hV M M' d d' lab lab' πr πr' h h' s s' hD hD' hπ hπ' ?_
  rw [← Multiset.map_map, e, Multiset.map_map]

/-! ### The counts -/

/-- **The count with the shape `c(d) + δ(d) Σ q^ζ V(c)`, with `c`, `δ` and `ζ` for each kind**: at a
state whose event is of the kind `k` and takes the time `d`,
`V(s) = c_k(d) + δ_k(d) Σ_c q(s, c)^(ζ_k) V(c)`.

* `κ`: the kinds (implicit)
* `c`: what the state's own goal counts, for each kind and duration
* `δ`: the discount of what comes after the event, for each kind and duration
* `ζ`: the exponent for each kind

The result is a count that reads kinds and durations. -/
noncomputable def kindShapeCount (c δ : κ → ℝ → ℝ) (ζ : κ → ℝ) : KindTimeCountObject κ where
  val M lab πr h s := M.toRoundModel.stateVal πr h
    (fun x => durRule (c (lab x)) (δ (lab x)) (ζ (lab x)) (M.durAt x)) s

/-- in a model with durations the count with a shape for each kind is the value of its rule.

* `κ`: the kinds (implicit)
* `c`, `δ`, `ζ`: the shape for each kind
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model
* `d`: the durations
* `lab`: the kinds
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is that equality. -/
theorem kindShapeCount_ofDur (c δ : κ → ℝ → ℝ) (ζ : κ → ℝ) (M : RoundModel n St Ar Ah Γ ℝ)
    (d : St → ℝ) (lab : St → κ) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (kindShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) lab πr h s =
      M.stateVal πr h (fun x => durRule (c (lab x)) (δ (lab x)) (ζ (lab x)) (d x)) s := by
  show M.stateVal πr h (fun x => durRule (c (lab x)) (δ (lab x)) (ζ (lab x))
    ((SemiMarkovModel.ofDur M d).durAt x)) s = _
  rw [SemiMarkovModel.durAt_ofDur]

/-- **The recursion** of the count with a shape for each kind.

* `κ`: the kinds (implicit)
* `c`, `δ`, `ζ`: the shape for each kind
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `d`: the durations
* `lab`: the kinds
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is the count at `s` as the rule of its kind and duration at the pairs of its
successors. -/
theorem kindShapeCount_rec (c δ : κ → ℝ → ℝ) (ζ : κ → ℝ) {M : RoundModel n St Ar Ah Γ ℝ}
    (hM : M.toRoundForm.WF) (d : St → ℝ) (lab : St → κ) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (s : St) :
    (kindShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) lab πr h s =
      durRule (c (lab s)) (δ (lab s)) (ζ (lab s)) (d s) ((M.children s).val.map fun x =>
        (M.aimProb πr h s x,
          (kindShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) lab πr h x)) := by
  rw [kindShapeCount_ofDur, RoundModel.stateVal_eq hM]
  simp only [kindShapeCount_ofDur]

/-- on the models with events of the kind `k` only the count is the one with the shape of `k`.

* `κ`: the kinds (implicit)
* `c`, `δ`, `ζ`: the shape for each kind
* `k`: the kind

The result is `(kindShapeCount c δ ζ).pure k = durShapeCount (c k) (δ k) (ζ k)`. -/
theorem kindShapeCount_pure (c δ : κ → ℝ → ℝ) (ζ : κ → ℝ) (k : κ) :
    (kindShapeCount c δ ζ).pure k = durShapeCount (c k) (δ k) (ζ k) := rfl

/-- two shapes that agree at all durations at least 0 give the same count.

* `κ`: the kinds (implicit)
* `c`, `δ`, `c'`, `δ'`: the functions of the two shapes (implicit)
* `ζ`: the exponents
* `hc`: `c k d = c' k d` for `d ≥ 0`
* `hδ`: `δ k d = δ' k d` for `d ≥ 0`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model
* `d`: the durations (implicit)
* `hd`: they are at least 0
* `lab`: the kinds
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is the equality of the two counts at `s`. -/
theorem kindShapeCount_congr {c δ c' δ' : κ → ℝ → ℝ} (ζ : κ → ℝ)
    (hc : ∀ k d, 0 ≤ d → c k d = c' k d) (hδ : ∀ k d, 0 ≤ d → δ k d = δ' k d)
    (M : RoundModel n St Ar Ah Γ ℝ) {d : St → ℝ} (hd : ∀ s, 0 ≤ d s) (lab : St → κ)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (kindShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) lab πr h s =
      (kindShapeCount c' δ' ζ).val (SemiMarkovModel.ofDur M d) lab πr h s := by
  rw [kindShapeCount_ofDur, kindShapeCount_ofDur]
  congr 1
  funext x m
  simp only [durRule, hc _ _ (hd x), hδ _ _ (hd x)]

/-- the count with a shape for each kind meets the axiom of one event at a time.

* `κ`: the kinds (implicit)
* `c`, `δ`, `ζ`: the shape for each kind

The result is `AxiomRecKindTime (kindShapeCount c δ ζ)`. -/
theorem kindShapeCount_axiomRec (c δ : κ → ℝ → ℝ) (ζ : κ → ℝ) :
    AxiomRecKindTime (kindShapeCount c δ ζ) := by
  rintro k w m v v' ⟨n, St, Ar, Ah, Γ, M, d, lab, πr, h, s, hD, -, hk, hw, hm, hv⟩
    ⟨n', St', Ar', Ah', Γ', M', d', lab', πr', h', s', hD', -, hk', hw', hm', hv'⟩
  rw [← hv, ← hv', kindShapeCount_rec c δ ζ hD.1.1.form, kindShapeCount_rec c δ ζ hD'.1.1.form, hm,
    hm', hk, hk', hw, hw']

/-! ### With one exponent the count is a sum over the goals -/

/-- the probabilities of the goals are at least 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `κ`: as in `RoundModel.kindTimeGoals` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of `M`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `d`, `lab`: the durations and the kinds
* `h`: the human
* `k`, `s`: the fuel and the state
* `g`: the goal

The result is `0 ≤ g.2.2` for every goal `g`. -/
theorem kindTimeGoals_nonneg {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (d : St → ℝ) (lab : St → κ) (h : Fin n) :
    ∀ (k : ℕ) (s : St), ∀ g ∈ M.kindTimeGoals d lab πr h k s, 0 ≤ g.2.2 := by
  intro k
  induction k with
  | zero =>
    intro s g hg
    obtain rfl := Multiset.mem_singleton.1 hg
    exact zero_le_one
  | succ k ih =>
    intro s g hg
    rcases Multiset.mem_cons.1 hg with rfl | hg
    · exact zero_le_one
    · obtain ⟨x, hx, hg⟩ := Multiset.mem_bind.1 hg
      obtain ⟨g', hg', rfl⟩ := Multiset.mem_map.1 hg
      exact mul_nonneg (RoundModel.aimProb_nonneg hM hπ (RoundModel.mem_children.1 hx))
        (ih x g' hg')

/-- what a goal counts beside its probability: the product of the discounts of the events on the way
times the own count of the event that begins at the goal.

* `κ`: the kinds (implicit)
* `c`, `δ`: the shape for each kind
* `g`: the goal

The result is a real number. -/
noncomputable def goalWeight (c δ : κ → ℝ → ℝ) (g : KindGoal κ) : ℝ :=
  (g.1.map fun e => δ e.1 e.2).prod * c g.2.1.1 g.2.1.2

/-- **With one exponent for all kinds the count is a sum over the goals**: a goal of probability `p`
counts `p^ζ`, times the discounts of the events on the way, times the own count of the event that
begins there.

* `κ`: the kinds (implicit)
* `c`, `δ`: the functions of the shape for each kind
* `ζ`: the exponent
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of `M`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `d`, `lab`: the durations and the kinds
* `h`: the human
* `k`, `s`: the fuel, at least the rank, and the state

The result is that equality. -/
theorem kindShape_eq_goals (c δ : κ → ℝ → ℝ) (ζ : ℝ) {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF)
    {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) (d : St → ℝ) (lab : St → κ)
    (h : Fin n) :
    ∀ (k : ℕ) (s : St), M.rank s ≤ k →
      (kindShapeCount c δ fun _ => ζ).val (SemiMarkovModel.ofDur M d) lab πr h s =
        ((M.kindTimeGoals d lab πr h k s).map fun g => goalWeight c δ g * g.2.2 ^ ζ).sum := by
  intro k
  induction k with
  | zero =>
    intro s hs
    rw [kindShapeCount_rec c δ _ hM.form,
      RoundModel.children_eq_empty_of_rank hM.form (Nat.le_zero.1 hs)]
    simp [durRule, RoundModel.kindTimeGoals, goalWeight]
  | succ k ih =>
    intro s hs
    rw [kindShapeCount_rec c δ _ hM.form, durRule, Multiset.map_map, RoundModel.kindTimeGoals,
      Multiset.map_cons, Multiset.sum_cons, Multiset.map_bind, Multiset.sum_bind,
      ← Multiset.sum_map_mul_left]
    congr 1
    · simp [goalWeight]
    · refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
      have hcc := RoundModel.mem_children.1 hx
      have := RoundModel.rank_lt_of_isChild hM.form hcc
      have hq := RoundModel.aimProb_nonneg (h := h) hM hπ hcc
      simp only [Function.comp_apply]
      rw [ih x (by omega), Multiset.map_map, ← Multiset.sum_map_mul_left,
        ← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun g hg => ?_)
      simp only [Function.comp_apply, goalWeight, List.map_cons, List.prod_cons]
      rw [Real.mul_rpow hq (kindTimeGoals_nonneg hM hπ d lab h k x g hg)]
      ring

/-- **With one exponent the count reads of a goal only what gives its weight**: if the weight of a
goal follows from `f` together with its probability, the count reads only `f` and the probability.

* `κ`: the kinds (implicit)
* `β`: the type of what is read (implicit)
* `c`, `δ`: the functions of the shape for each kind (implicit)
* `ζ`: the exponent
* `f`: what is read of a goal (implicit)
* `W`: the count of a goal from what is read
* `hW`: `goalWeight c δ g * p^ζ = W (f g)` for every goal `g` of the probability `p`

The result is `ReadsOnly f (kindShapeCount c δ fun _ => ζ)`. -/
theorem kindShapeCount_readsOnly {β : Type} {c δ : κ → ℝ → ℝ} (ζ : ℝ) {f : KindGoal κ → β}
    (W : β → ℝ) (hW : ∀ g : KindGoal κ, goalWeight c δ g * g.2.2 ^ ζ = W (f g)) :
    ReadsOnly f (kindShapeCount c δ fun _ => ζ) := by
  intro n St Ar Ah Γ n' St' Ar' Ah' Γ' M M' d d' lab lab' πr πr' h h' s s' hD hD' hπ hπ' e
  rw [kindShape_eq_goals c δ ζ hD.1.1 hπ d lab h _ s le_rfl,
    kindShape_eq_goals c δ ζ hD'.1.1 hπ' d' lab' h' _ s' le_rfl]
  have key : ∀ m : Multiset (KindGoal κ),
      (m.map fun g => goalWeight c δ g * g.2.2 ^ ζ) = (m.map f).map W := fun m => by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun g _ => hW g
  rw [key, key, e]

end SafeAgents
