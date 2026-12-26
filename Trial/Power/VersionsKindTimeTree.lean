import Trial.Power.VersionsKindTime

/-!
# A count that reads kinds and durations: a tree with two branches

A small tree on which the axioms of `Trial/Power/VersionsKindTime.lean` are tested in
`Trial/Power/VersionsKindTimeTests.lean`. After a first event the course goes one of two ways; on
each way two further events follow. The chance of every event, the duration of the second and of the
third event on each way, and the kinds of the first, the second and the third event are free. Shown
are the count at the root for a count with a shape for each kind (`branch_value`), and the data of
all goals of the root (`branch_goals`). Beside them stand two ways to read less of a goal than all
its data: the time spent in events of each kind (`arrivalByKind`) and the time of arrival
(`arrivalTime`).
-/

namespace SafeAgents

open Set

variable {κ : Type}

/-! ### What is read of the way to a goal -/

/-- **The way to a goal by kind**: the kinds of the events on the way in their order, the time spent
in events of each kind, and the probability. How the time of one kind is spread over its events is
not kept, nor the event that begins at the goal.

* `κ`: the kinds (implicit)
* `g`: the goal

The result is the triple of these data. -/
noncomputable def arrivalByKind (g : KindGoal κ) : List κ × (κ →₀ ℝ) × ℝ :=
  (g.1.map Prod.fst, (g.1.map fun e => Finsupp.single e.1 e.2).sum, g.2.2)

/-- **The time of arrival at a goal**: the kinds of the events on the way in their order, the whole
time until the goal is reached, and the probability.

* `κ`: the kinds (implicit)
* `g`: the goal

The result is the triple of these data. -/
noncomputable def arrivalTime (g : KindGoal κ) : List κ × ℝ × ℝ :=
  (g.1.map Prod.fst, (g.1.map Prod.snd).sum, g.2.2)

/-! ### The tree -/

/-- the tree with two branches: below the root `0` the states `1` and `2`; below `1` the states `3`
and `4`, below `2` the states `5` and `6`; below `3` the states `7` and `8`, below `5` the states
`9` and `10`. The states `4`, `6`, `8`, `10` only give every state a sibling, so that every chance
is possible; they get the chance 0.

It has no parameters; the result is the tree. -/
def branchTree : FinTree (Fin 11) where
  all := List.finRange 11
  all_nodup := List.nodup_finRange 11
  mem_all := List.mem_finRange
  par := ![none, some 0, some 0, some 1, some 1, some 2, some 2, some 3, some 3, some 5, some 5]
  rank := ![3, 2, 2, 1, 0, 1, 0, 0, 0, 0, 0]
  rank_lt := by decide

/-- the chances of the states of the tree with two branches.

* `p`: the chances of the three events on the first way
* `r`: those on the second way

The result is the chance of each state. -/
def branchProb (p r : Fin 3 → ℝ) : Fin 11 → ℝ :=
  ![0, p 0, r 0, p 1, 0, r 1, 0, p 2, 0, r 2, 0]

/-- the model of the tree with two branches.

* `p`: the chances of the three events on the first way
* `r`: those on the second way

The result is a model with one human. -/
noncomputable def branchModel (p r : Fin 3 → ℝ) :
    RoundModel 1 (Fin 11) Unit (TreeAct (Fin 11)) (Fin 11) ℝ :=
  branchTree.treeModel (branchProb p r)

/-- the durations on the tree with two branches: the first event takes the time 1.

* `x`, `y`: the durations of the second and the third event on the first way
* `x'`, `y'`: those on the second way

The result is the duration of the event that begins at each state. -/
def branchDur (x y x' y' : ℝ) : Fin 11 → ℝ := ![1, x, x', y, 1, y', 1, 1, 1, 1, 1]

/-- the kinds on the tree with two branches.

* `κ`: the kinds (implicit)
* `k₀`, `k₁`, `k₂`: the kinds of the first, the second and the third event

The result is the kind of the event that begins at each state. -/
def branchLab (k₀ k₁ k₂ : κ) : Fin 11 → κ := ![k₀, k₁, k₁, k₂, k₂, k₂, k₂, k₂, k₂, k₂, k₂]

/-- with one kind of events the kinds on the tree are constant.

* `κ`: the kinds (implicit)
* `k`: the kind

The result is `branchLab k k k = fun _ => k`. -/
theorem branchLab_same (k : κ) : branchLab k k k = fun _ => k := by
  funext s
  fin_cases s <;> rfl

/-- the tree with two branches lies in the domain, for chances in `[0, 1]` and durations at least 0,
and `unitPolicy` is a policy of the robot.

* `p`, `r`: the chances (implicit)
* `hp`, `hr`: they lie in `[0, 1]`
* `x`, `y`, `x'`, `y'`: the durations (implicit)
* `hx`, `hy`, `hx'`, `hy'`: they are at least 0

The result is the conjunction of the two statements. -/
theorem branch_adm {p r : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hy' : 0 ≤ y') :
    durDagDomainT (branchModel p r) (branchDur x y x' y') ∧
      IsPolicy (branchModel p r).robotMenu (unitPolicy (K := ℝ)) := by
  have hq : ∀ v, 0 ≤ branchProb p r v ∧ branchProb p r v ≤ 1 := by
    intro v
    fin_cases v <;> simp [branchProb, hp, hr]
  refine ⟨⟨singletonTreeDomain_sub_dag _ (FinTree.treeModel_singletonTree hq), ?_, ?_⟩,
    unitPolicy_isPolicy _ fun _ => rfl⟩
  · intro s
    fin_cases s <;> simp [branchDur, hx, hy, hx', hy']
  · intro s hs
    have hs' : (branchTree.kids s).isEmpty = true := hs
    revert hs'
    fin_cases s <;> first | (intro h; exact absurd h (by decide)) | (intro _; rfl)

/-- the successors of a state of the tree with their chances.

* `β`: the type of what is paired with the chance (implicit)
* `p`, `r`: the chances
* `g`: a function on the states
* `s`: the state

The result is the multiset of the pairs (chance, `g` of the successor). -/
theorem branch_pairs {β : Type} (p r : Fin 3 → ℝ) (g : Fin 11 → β) (s : Fin 11) :
    (((branchModel p r).children s).val.map fun c =>
        ((branchModel p r).aimProb unitPolicy 0 s c, g c)) =
      (((branchTree.kids s).map fun c => (branchProb p r c, g c) : List (ℝ × β)) :
        Multiset (ℝ × β)) := by
  have hsib : ∀ c x : Fin 11, branchTree.par c = some x →
      ∃ v, branchTree.par v = some x ∧ v ≠ c := by decide
  rw [branchModel, FinTree.treeModel_children_val, Multiset.map_coe]
  refine congrArg _ (List.map_congr_left fun c hc => ?_)
  rw [FinTree.treeModel_aimProb_of_sibling (unitPolicy_isPolicy _ fun _ => rfl) 0
    (FinTree.mem_kids.1 hc) (hsib c s (FinTree.mem_kids.1 hc))]

/-- the children of the states of the tree.

It has no parameters; the result is the list of the children of each state. -/
theorem branch_kids : branchTree.kids 0 = [1, 2] ∧ branchTree.kids 1 = [3, 4] ∧
    branchTree.kids 2 = [5, 6] ∧ branchTree.kids 3 = [7, 8] ∧ branchTree.kids 4 = [] ∧
    branchTree.kids 5 = [9, 10] ∧ branchTree.kids 6 = [] ∧ branchTree.kids 7 = [] ∧
    branchTree.kids 8 = [] ∧ branchTree.kids 9 = [] ∧ branchTree.kids 10 = [] := by decide

/-! ### The count at the root -/

/-- what one way counts, seen from the first event: the second event with its own count and
discount, and then the third.

* `κ`: the kinds (implicit)
* `c`, `δ`, `ζ`: the shape for each kind
* `k₁`, `k₂`: the kinds of the second and the third event
* `x`, `y`: their durations
* `p₁`, `p₂`: the chances of the third event and of the goal after it

The result is a real number. -/
noncomputable def branchPart (c δ : κ → ℝ → ℝ) (ζ : κ → ℝ) (k₁ k₂ : κ) (x y p₁ p₂ : ℝ) : ℝ :=
  c k₁ x + δ k₁ x * (p₁ ^ ζ k₁ * (c k₂ y + δ k₂ y * p₂ ^ ζ k₂))

/-- **The count at the root** of the tree with two branches, for a count with a shape for each kind
whose own count at the duration 1 is 1.

* `κ`: the kinds (implicit)
* `c`, `δ`, `ζ`: the shape for each kind (implicit)
* `hc1`: `c k 1 = 1` for every kind
* `hζ`: `0 < ζ k` for every kind
* `k₀`, `k₁`, `k₂`: the kinds of the three events
* `p`, `r`: the chances (implicit)
* `hp`, `hr`: they lie in `[0, 1]`
* `x`, `y`, `x'`, `y'`: the durations (implicit)
* `hx`, `hy`, `hx'`, `hy'`: they are at least 0

The result is the value of the count. -/
theorem branch_value {c δ : κ → ℝ → ℝ} {ζ : κ → ℝ} (hc1 : ∀ k, c k 1 = 1) (hζ : ∀ k, 0 < ζ k)
    (k₀ k₁ k₂ : κ) {p r : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x')
    (hy' : 0 ≤ y') :
    (kindShapeCount c δ ζ).val (SemiMarkovModel.ofDur (branchModel p r) (branchDur x y x' y'))
        (branchLab k₀ k₁ k₂) unitPolicy 0 0 =
      1 + δ k₀ 1 * (p 0 ^ ζ k₀ * branchPart c δ ζ k₁ k₂ x y (p 1) (p 2) +
        r 0 ^ ζ k₀ * branchPart c δ ζ k₁ k₂ x' y' (r 1) (r 2)) := by
  have hM := (branch_adm hp hr hx hy hx' hy').1.1.1.form
  set V : Fin 11 → ℝ := (kindShapeCount c δ ζ).val
    (SemiMarkovModel.ofDur (branchModel p r) (branchDur x y x' y')) (branchLab k₀ k₁ k₂)
    unitPolicy 0 with hV
  have key : ∀ s, V s = durRule (c (branchLab k₀ k₁ k₂ s)) (δ (branchLab k₀ k₁ k₂ s))
      (ζ (branchLab k₀ k₁ k₂ s)) (branchDur x y x' y' s)
        (((branchTree.kids s).map fun u => (branchProb p r u, V u) : List (ℝ × ℝ)) :
          Multiset (ℝ × ℝ)) := by
    intro s
    rw [← branch_pairs p r V s]
    exact kindShapeCount_rec c δ ζ hM _ _ _ _ s
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := branch_kids
  have z : ∀ k, (0 : ℝ) ^ ζ k = 0 := fun k => Real.zero_rpow (hζ k).ne'
  have v7 : V 7 = 1 := by rw [key, h7]; simp [durRule, branchLab, branchDur, hc1]
  have v9 : V 9 = 1 := by rw [key, h9]; simp [durRule, branchLab, branchDur, hc1]
  have v3 : V 3 = c k₂ y + δ k₂ y * p 2 ^ ζ k₂ := by
    rw [key, h3]
    simp [durRule, branchLab, branchDur, branchProb, z, v7]
  have v5 : V 5 = c k₂ y' + δ k₂ y' * r 2 ^ ζ k₂ := by
    rw [key, h5]
    simp [durRule, branchLab, branchDur, branchProb, z, v9]
  have v1 : V 1 = branchPart c δ ζ k₁ k₂ x y (p 1) (p 2) := by
    rw [key, h1]
    simp [durRule, branchLab, branchDur, branchProb, z, v3, branchPart]
  have v2 : V 2 = branchPart c δ ζ k₁ k₂ x' y' (r 1) (r 2) := by
    rw [key, h2]
    simp [durRule, branchLab, branchDur, branchProb, z, v5, branchPart]
  rw [key, h0]
  simp [durRule, branchLab, branchDur, branchProb, v1, v2, hc1]

/-! ### The goals of the root -/

/-- the goals on one way, seen from the root: the one after the first event, the two after the
second and the two after the third.

* `κ`: the kinds (implicit)
* `k₀`, `k₁`, `k₂`: the kinds of the three events
* `x`, `y`: the durations of the second and the third event
* `p`: the chances

The result is the multiset of the data of these goals. -/
def branchGoals (k₀ k₁ k₂ : κ) (x y : ℝ) (p : Fin 3 → ℝ) : Multiset (KindGoal κ) :=
  ([(k₀, 1)], (k₁, x), p 0) ::ₘ ([(k₀, 1), (k₁, x)], (k₂, y), p 0 * p 1) ::ₘ
    ([(k₀, 1), (k₁, x), (k₂, y)], (k₂, 1), p 0 * (p 1 * p 2)) ::ₘ
      ([(k₀, 1), (k₁, x), (k₂, y)], (k₂, 1), 0) ::ₘ ([(k₀, 1), (k₁, x)], (k₂, 1), 0) ::ₘ 0

/-- **The goals of the root** of the tree with two branches: the root and the goals on the two ways.

* `κ`: the kinds (implicit)
* `k₀`, `k₁`, `k₂`: the kinds of the three events
* `p`, `r`: the chances
* `x`, `y`, `x'`, `y'`: the durations

The result is the equality of the two multisets. -/
theorem branch_goals (k₀ k₁ k₂ : κ) (p r : Fin 3 → ℝ) (x y x' y' : ℝ) :
    (branchModel p r).kindTimeGoals (branchDur x y x' y') (branchLab k₀ k₁ k₂) unitPolicy 0
        ((branchModel p r).rank 0) 0 =
      ([], (k₀, 1), 1) ::ₘ (branchGoals k₀ k₁ k₂ x y p + branchGoals k₀ k₁ k₂ x' y' r) := by
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Fin 11 → Multiset (KindGoal κ),
      G = (branchModel p r).kindTimeGoals (branchDur x y x' y') (branchLab k₀ k₁ k₂) unitPolicy
        0 := ⟨_, rfl⟩
  have key : ∀ (m : ℕ) (s : Fin 11), G (m + 1) s =
      ([], (branchLab k₀ k₁ k₂ s, branchDur x y x' y' s), 1) ::ₘ
        (((branchTree.kids s).map fun u => (branchProb p r u, u) : List (ℝ × Fin 11)) :
          Multiset (ℝ × Fin 11)).bind fun q => (G m q.2).map fun g =>
            ((branchLab k₀ k₁ k₂ s, branchDur x y x' y' s) :: g.1, g.2.1, q.1 * g.2.2) := by
    intro m s
    rw [← branch_pairs p r (fun u => u) s, Multiset.bind_map, hG]
    rfl
  have key₂ : ∀ (m : ℕ) (s a b : Fin 11), branchTree.kids s = [a, b] → G (m + 1) s =
      ([], (branchLab k₀ k₁ k₂ s, branchDur x y x' y' s), 1) ::ₘ
        (((G m a).map fun g => ((branchLab k₀ k₁ k₂ s, branchDur x y x' y' s) :: g.1, g.2.1,
          branchProb p r a * g.2.2)) +
        (G m b).map fun g => ((branchLab k₀ k₁ k₂ s, branchDur x y x' y' s) :: g.1, g.2.1,
          branchProb p r b * g.2.2)) := by
    intro m s a b h
    rw [key, h]
    simp [← Multiset.cons_coe]
  have key₀ : ∀ (m : ℕ) (s : Fin 11), branchTree.kids s = [] → G (m + 1) s =
      ([], (branchLab k₀ k₁ k₂ s, branchDur x y x' y' s), 1) ::ₘ 0 := by
    intro m s h
    rw [key, h]
    simp
  have z : ∀ s, G 0 s = ([], (branchLab k₀ k₁ k₂ s, branchDur x y x' y' s), 1) ::ₘ 0 := fun s => by
    rw [hG]
    rfl
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := branch_kids
  have hr : (branchModel p r).rank 0 = 3 := rfl
  have g3 : G 1 3 = ([], (k₂, y), 1) ::ₘ ([(k₂, y)], (k₂, 1), p 2) ::ₘ
      ([(k₂, y)], (k₂, 1), 0) ::ₘ 0 := by
    rw [key₂ 0 3 7 8 h3, z, z]
    simp [branchLab, branchDur, branchProb]
  have g4 : G 1 4 = ([], (k₂, 1), 1) ::ₘ 0 := (key₀ 0 4 h4).trans rfl
  have g5 : G 1 5 = ([], (k₂, y'), 1) ::ₘ ([(k₂, y')], (k₂, 1), r 2) ::ₘ
      ([(k₂, y')], (k₂, 1), 0) ::ₘ 0 := by
    rw [key₂ 0 5 9 10 h5, z, z]
    simp [branchLab, branchDur, branchProb]
  have g6 : G 1 6 = ([], (k₂, 1), 1) ::ₘ 0 := (key₀ 0 6 h6).trans rfl
  have g1 : G 2 1 = ([], (k₁, x), 1) ::ₘ ([(k₁, x)], (k₂, y), p 1) ::ₘ
      ([(k₁, x), (k₂, y)], (k₂, 1), p 1 * p 2) ::ₘ ([(k₁, x), (k₂, y)], (k₂, 1), 0) ::ₘ
        ([(k₁, x)], (k₂, 1), 0) ::ₘ 0 := by
    rw [key₂ 1 1 3 4 h1, g3, g4]
    simp [branchLab, branchDur, branchProb]
  have g2 : G 2 2 = ([], (k₁, x'), 1) ::ₘ ([(k₁, x')], (k₂, y'), r 1) ::ₘ
      ([(k₁, x'), (k₂, y')], (k₂, 1), r 1 * r 2) ::ₘ ([(k₁, x'), (k₂, y')], (k₂, 1), 0) ::ₘ
        ([(k₁, x')], (k₂, 1), 0) ::ₘ 0 := by
    rw [key₂ 1 2 5 6 h2, g5, g6]
    simp [branchLab, branchDur, branchProb]
  rw [hr, ← hG, key₂ 2 0 1 2 h0, g1, g2]
  simp [branchLab, branchDur, branchProb, branchGoals]

end SafeAgents
