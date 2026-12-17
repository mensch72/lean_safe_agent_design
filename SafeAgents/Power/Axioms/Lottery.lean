import SafeAgents.Power.Axioms.Chain
import SafeAgents.Power.Axioms.Findings

/-!
# The lottery model: X9

Step X9 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.4): realised laws
for the level L. A root branches, with given probabilities, to chains of X7, so that every finite
lottery on the values of `T` that the chains realise is the law of `T` at the root.

* **The model** `lotteryModel n m L vss js kr ps qOf` (states `LotSt n m`, actions `LotAct n m`,
  goal labels `LotGoal n m`): at the root the human 0 picks one of `m` branches (`pick i`) or
  quits; the branch `i` is a copy of `chainModel n L (vss i) js qOf` (X7), its states tagged with
  `br i`; quitting at the root leads to the terminal state `out`. The human `h` has the goal
  `rall` of the root and `out`, `kr h` goals of the root, and the goals of each chain, tagged.
  Under every goal all humans quit at the root; under the law without a goal the human 0 picks
  the branch `i` with probability `ps i` and the others quit. With `lotteryModel_wf`,
  `lotteryModel_adm`.
* **Capabilities**: `GACSim.lotteryBranch` (in the branch `i`, a goal of its chain has the
  capability that it has in the chain model), `lotteryModel_cap_off` (0 for the other goals,
  by (C2a)), `lotteryModel_cap_root_one` and `lotteryModel_cap_root_br` (at the root 1 for
  `rall` and the root goals, by (C3), 0 for the goals of the branches, by (C2a)). None of them
  reads `ps`: only the law without a goal does.
* **Individual powers** (a sum form of `I`): `lotteryModel_ip_br` (those of the chain in a
  branch) and `lotteryModel_ip_root` (`F (1 + kr h)` at the root).
* **The law at the root**: `lotteryModel_isPlay_root` (the play `lotteryPlay` of each branch is
  possible) and `lotteryModel_valueLaw_root` (the law of any function of the trajectories at the
  root is `∑_i ps i δ` of its values on these plays).
* **X9** `lottery_realised`: where `I` has the form `λ ld ∑_g φ(C^g)`, `P` is a function `G` of
  the profile and `T` a function `Φ` of the sequence of `P` (`TPOfSeq`), the law of `T` at the
  root is `∑_i ps i δ_{Φ(s_i)}`, `s_i` the sequence of `P` along the branch `i`
  (`lotterySeq`), with the individual powers of each branch set by X7 (`chain_realised`).

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`). The use for `FirstTheoremLRound` is in
`SafeAgents/Power/Axioms/FirstL.lean`.

**Choices made here.** The root has one robot action; the branch is drawn by the human 0's pick
under the law without a goal, so the probabilities `ps` enter that law only, and the
capabilities, hence the individual powers, do not depend on them (as in the note's Section 5.6).
At the root every capability is 0 or 1, so the individual powers there are `λ ld (1 + kr h)`.
-/

namespace SafeAgents

/-! ### The lottery model -/

/-- the states of the lottery model: the root, the terminal state `out` that the root leads to
when no branch is picked, and the states of the branches, each a copy of the chain model.

* `n`: one less than the number of humans (the humans are `Fin (n + 1)`)
* `m`: the number of branches

The result is the type of these states; its constructors are below. -/
inductive LotSt (n m : ℕ) : Type
  /-- the root, where a branch is drawn -/
  | root
  /-- the terminal state outside the branches -/
  | out
  /-- the state `x` of the chain of the branch `i`

  * `i`: the branch
  * `x`: the state of the chain model -/
  | br (i : Fin m) (x : ChainSt n)
  deriving DecidableEq

/-- the actions of a human in the lottery model: quit at the root, pick a branch at the root, or
an action of the chain model in a branch.

* `n`: one less than the number of humans
* `m`: the number of branches

The result is the type of these actions; its constructors are below. -/
inductive LotAct (n m : ℕ) : Type
  /-- quit at the root, to `out` -/
  | quit
  /-- pick the branch `i` at the root

  * `i`: the branch -/
  | pick (i : Fin m)
  /-- the action `a` of the chain model, in a branch

  * `a`: the action of the chain model -/
  | ch (a : ChainAct n)
  deriving DecidableEq

/-- the goal labels of the lottery model: the goal `{root, out}`, the root goals `{root}`, and the
goals of the chain of each branch.

* `n`: one less than the number of humans
* `m`: the number of branches

The result is the type of these labels; its constructors are below. -/
inductive LotGoal (n m : ℕ) : Type
  /-- the goal `{root, out}` -/
  | rall
  /-- a root goal `{root}`

  * `k`: the number of the root goal -/
  | rgoal (k : ℕ)
  /-- the goal `g` of the chain of the branch `i`, on the states of that branch

  * `i`: the branch
  * `g`: the goal label of the chain model -/
  | br (i : Fin m) (g : ChainGoal n)
  deriving DecidableEq

/-- the action of the chain model that an action of the lottery model stands for in a branch:
`ch a` stands for `a`, the root actions for `quit`.

* `n`: one less than the number of humans (implicit)
* `m`: the number of branches (implicit)
* `a`: the action of the lottery model

The result is that action of the chain model. -/
def lotUnch {n m : ℕ} : LotAct n m → ChainAct n
  | .ch a => a
  | _ => .quit

/-- the menu of every human at the root: quit, or pick one of the `m` branches.

* `n`: one less than the number of humans
* `m`: the number of branches

The result is the list `quit :: [pick 0, …, pick (m − 1)]`. -/
def lotRootMenu (n m : ℕ) : List (LotAct n m) := .quit :: (List.finRange m).map .pick

/-- **The lottery model** (step X9 of `notes/phase-a-ptl-findings.md`, Section 7; its
Section 6.4): a root that branches to `m` chains. The branch `i` is a copy of the chain model
`chainModel n L (vss i) js qOf` (X7), its states, menus, transitions, goals and believed
behaviours tagged `br i`. At the root every human has the menu `lotRootMenu`; `pick i` leads to
the node 0 of the branch `i`, `quit` to `out`. The human `h` has the goal `rall = {root, out}`,
the `kr h` root goals `{root}` and the goals of every branch. Under every goal all humans quit
at the root; in the branch `j`, under a goal of that branch the believed behaviour is that of
the chain model, under any other goal all humans go on. The law that is not conditioned has the
human 0 pick the branch `i` with probability `ps i` at the root (the others quit, which is not
read), and all humans go on in the branches. Only this law reads `ps`.

* `n`: one less than the number of humans
* `m`: the number of branches
* `L`: the length of every chain
* `vss`: the data of the chain of each branch (the capabilities to be realised at each node for
  each human)
* `js`: the number of final goals of each human, in every chain
* `kr`: the number of root goals of each human
* `ps`: the probability of each branch
* `qOf`: the probability chosen for each value, as in R2

The result is a model of the Round domain over ℝ with `n + 1` humans. -/
noncomputable def lotteryModel (n m L : ℕ) (vss : Fin m → ℕ → Fin (n + 1) → List ℝ)
    (js kr : Fin (n + 1) → ℕ) (ps : Fin m → ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    RoundModel (n + 1) (LotSt n m) Unit (LotAct n m) (LotGoal n m) ℝ where
  terminal := fun
    | .root => false
    | .out => true
    | .br i x => (chainModel n L (vss i) js qOf).terminal x
  robotMenu := fun _ => [()]
  humanMenu := fun h x =>
    match x with
    | .br i y => ((chainModel n L (vss i) js qOf).humanMenu h y).map .ch
    | _ => lotRootMenu n m
  trans := fun x _ as =>
    match x, as with
    | .root, .pick i :: _ => FinDist.pure (.br i (.node 0))
    | .root, _ => FinDist.pure .out
    | .out, _ => FinDist.zero
    | .br i y, as => ((chainModel n L (vss i) js qOf).trans y () (as.map lotUnch)).map (.br i)
  rank := fun
    | .root => L + 1
    | .out => 0
    | .br i y => (chainModel n L (vss i) js qOf).rank y
  goals := fun h => .rall :: ((List.range (kr h)).map .rgoal ++
    (List.finRange m).flatMap fun i => ((chainModel n L (vss i) js qOf).goals h).map (.br i))
  target := fun g x =>
    match g, x with
    | .rall, .root => true
    | .rall, .out => true
    | .rgoal _, .root => true
    | .br i g, .br j y => decide (i = j) && (chainModel n L (vss i) js qOf).target g y
    | _, _ => false
  cond := fun _ g x =>
    match g, x with
    | .br i g, .br j y =>
      if i = j then FinDist.pure ((chainAct0 g y :: List.replicate n .go).map .ch)
      else FinDist.pure (List.replicate (n + 1) (.ch .go))
    | _, .br _ _ => FinDist.pure (List.replicate (n + 1) (.ch .go))
    | _, _ => FinDist.pure (List.replicate (n + 1) .quit)
  joint := fun x =>
    match x with
    | .root => ⟨(List.finRange m).map fun i => (.pick i :: List.replicate n .quit, ps i)⟩
    | .br _ _ => FinDist.pure (List.replicate (n + 1) (.ch .go))
    | .out => FinDist.pure (List.replicate (n + 1) .quit)
  weight := countingWeight [.root]

section Laws

variable {n m L : ℕ} {vss : Fin m → ℕ → Fin (n + 1) → List ℝ} {js kr : Fin (n + 1) → ℕ}
  {ps : Fin m → ℝ} {qOf : ℝ → Set.Icc (0 : ℝ) 1}

/-- the goal labels of a human of the lottery model.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `h`: the human
* `g`: the goal label

The result is that `g` is a goal of `h` exactly when it is `rall`, a root goal `rgoal k` with
`k < kr h`, or `br i g'` for a goal `g'` of `h` in the chain of the branch `i`. -/
theorem lotteryModel_mem_goals (h : Fin (n + 1)) (g : LotGoal n m) :
    g ∈ (lotteryModel n m L vss js kr ps qOf).goals h ↔ g = .rall ∨ (∃ k < kr h, g = .rgoal k) ∨
      ∃ i g', g' ∈ (chainModel n L (vss i) js qOf).goals h ∧ g = .br i g' := by
  simp only [lotteryModel, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro (h0 | ⟨k, hk, rfl⟩ | ⟨i, g', hg', rfl⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, g', hg', rfl⟩)
  · rintro (h0 | ⟨k, hk, rfl⟩ | ⟨i, g', hg', rfl⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨k, hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, g', hg', rfl⟩)

/-- the goal labels of a human of the lottery model have no repetitions.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `h`: the human

The result is `((lotteryModel n m L vss js kr ps qOf).goals h).Nodup`. -/
theorem lotteryModel_goals_nodup (h : Fin (n + 1)) :
    ((lotteryModel n m L vss js kr ps qOf).goals h).Nodup := by
  have hr : ((List.range (kr h)).map (LotGoal.rgoal (n := n) (m := m))).Nodup :=
    (List.nodup_range).map fun _ _ e => LotGoal.rgoal.inj e
  have hb : ((List.finRange m).flatMap fun i =>
      ((chainModel n L (vss i) js qOf).goals h).map (LotGoal.br i)).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => (chainModel_goals_nodup h).map fun _ _ e =>
      (LotGoal.br.inj e).2, ?_⟩
    refine (List.nodup_finRange _).pairwise_of_forall_ne fun i _ j _ hne => ?_
    simp only [List.disjoint_left, List.mem_map, not_exists, not_and]
    rintro _ ⟨g, -, rfl⟩ g' - e
    exact hne (LotGoal.br.inj e).1.symm
  refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨hr, hb, ?_⟩⟩
  · simp
  · simp only [List.mem_map, List.mem_range, List.mem_flatMap, List.mem_finRange, true_and]
    rintro _ ⟨k, -, rfl⟩ _ ⟨i, g, -, rfl⟩ ⟨⟩

/-- the menu of a human of the lottery model has no repetitions.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `h`: the human
* `x`: the state

The result is `((lotteryModel n m L vss js kr ps qOf).humanMenu h x).Nodup`. -/
theorem lotteryModel_menu_nodup (h : Fin (n + 1)) (x : LotSt n m) :
    ((lotteryModel n m L vss js kr ps qOf).humanMenu h x).Nodup := by
  rcases x with _ | _ | ⟨i, y⟩
  · exact List.nodup_cons.2 ⟨by simp, (List.nodup_finRange _).map fun _ _ e => LotAct.pick.inj e⟩
  · exact List.nodup_cons.2 ⟨by simp, (List.nodup_finRange _).map fun _ _ e => LotAct.pick.inj e⟩
  · exact (chainModel_menu_nodup h y).map fun _ _ e => LotAct.ch.inj e

/-- a joint action of the lottery model in a branch stands for a joint action of the chain
model.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `i`: the branch (implicit)
* `y`: the state of the chain (implicit)
* `as`: the joint action (implicit)
* `ha`: `as` is a joint action of the lottery model at `br i y`

The result is that `as.map lotUnch` is a joint action of the chain of the branch `i` at `y`. -/
theorem lotteryModel_jointAction_br {i : Fin m} {y : ChainSt n} {as : List (LotAct n m)}
    (ha : (lotteryModel n m L vss js kr ps qOf).JointAction (.br i y) as) :
    (chainModel n L (vss i) js qOf).JointAction y (as.map lotUnch) := by
  obtain ⟨hl, -, hmem⟩ := ha
  refine ⟨by rw [List.length_map, hl], by rw [List.length_map, hl], fun h a hb' => ?_⟩
  rw [List.getElem?_map] at hb'
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hb'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (hmem h b hb)
  exact hc

/-- a joint action of the chain model, tagged, is a joint action of the lottery model in the
branch.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `i`: the branch (implicit)
* `y`: the state of the chain (implicit)
* `as`: the joint action of the chain model (implicit)
* `ha`: `as` is a joint action of the chain of the branch `i` at `y`

The result is that `as.map LotAct.ch` is a joint action of the lottery model at `br i y`. -/
theorem lotteryModel_jointAction_of_chain {i : Fin m} {y : ChainSt n} {as : List (ChainAct n)}
    (ha : (chainModel n L (vss i) js qOf).JointAction y as) :
    (lotteryModel n m L vss js kr ps qOf).JointAction (.br i y) (as.map .ch) := by
  obtain ⟨hl, -, hmem⟩ := ha
  refine ⟨by rw [List.length_map, hl], by rw [List.length_map, hl], fun h a hb' => ?_⟩
  rw [List.getElem?_map] at hb'
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hb'
  exact List.mem_map.2 ⟨b, hmem h b hb, rfl⟩

/-- the believed behaviour under a goal of the branch `i`, in the branch `i`: that of the chain
model, tagged.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `h`: the human
* `i`: the branch
* `g`: the goal label of the chain model
* `y`: the state of the chain

The result is `cond h (br i g) (br i y) = pure ((chainAct0 g y :: replicate n go).map ch)`. -/
theorem lotteryModel_cond_same (h : Fin (n + 1)) (i : Fin m) (g : ChainGoal n) (y : ChainSt n) :
    (lotteryModel n m L vss js kr ps qOf).cond h (.br i g) (.br i y) =
      FinDist.pure ((chainAct0 g y :: List.replicate n .go).map .ch) := by
  simp [lotteryModel]

/-- the believed behaviour under a goal of the branch `i`, in another branch `j`: all humans go
on.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `h`: the human
* `i`, `j`: the two branches (implicit)
* `hij`: `i ≠ j`
* `g`: the goal label of the chain model
* `y`: the state of the chain of the branch `j`

The result is `cond h (br i g) (br j y) = pure (replicate (n + 1) (ch go))`. -/
theorem lotteryModel_cond_ne (h : Fin (n + 1)) {i j : Fin m} (hij : i ≠ j) (g : ChainGoal n)
    (y : ChainSt n) :
    (lotteryModel n m L vss js kr ps qOf).cond h (.br i g) (.br j y) =
      FinDist.pure (List.replicate (n + 1) (.ch .go)) := by
  simp [lotteryModel, hij]

/-- `lotUnch` undoes `LotAct.ch` on lists.

* `n`, `m`: the data of the types (implicit)
* `as`: the list of actions of the chain model

The result is `(as.map LotAct.ch).map lotUnch = as`. -/
theorem lotUnch_map_ch (as : List (ChainAct n)) :
    (as.map (LotAct.ch (m := m))).map lotUnch = as := by
  simp [List.map_map, Function.comp_def, lotUnch]

end Laws

/-- **The lottery model lies in the Round domain** when the probabilities of the branches are a
probability law.

* `n`: one less than the number of humans
* `m`: the number of branches
* `L`: the length of every chain
* `vss`: the data of the chain of each branch
* `js`: the number of final goals of each human
* `kr`: the number of root goals of each human
* `ps`: the probability of each branch
* `qOf`: the probability chosen for each value
* `hps`: every `ps i` is non-negative
* `hsum`: `∑_i ps i = 1`

The result is that `lotteryModel n m L vss js kr ps qOf` satisfies the laws of the Round
domain. -/
theorem lotteryModel_wf (n m L : ℕ) (vss : Fin m → ℕ → Fin (n + 1) → List ℝ)
    (js kr : Fin (n + 1) → ℕ) (ps : Fin m → ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1)
    (hps : ∀ i, 0 ≤ ps i) (hsum : ∑ i, ps i = 1) :
    (lotteryModel n m L vss js kr ps qOf).WF := by
  have hpure : ∀ (x : LotSt n m) (as : List (LotAct n m)), as.length = n + 1 →
      (∀ a ∈ as, ∀ h', a ∈ (lotteryModel n m L vss js kr ps qOf).humanMenu h' x) →
      (FinDist.pure as : FinDist ℝ _).IsProb ∧
        ∀ as', (FinDist.pure as : FinDist ℝ _).Charges as' →
          (lotteryModel n m L vss js kr ps qOf).JointAction x as' := by
    intro x as hl hmem
    refine ⟨FinDist.isProb_pure _, fun as' has' => ?_⟩
    obtain rfl := FinDist.Charges.of_pure has'
    exact ⟨hl, hl.le, fun h' a ha => hmem a (List.mem_of_getElem? ha) h'⟩
  have hquit : ∀ h', LotAct.quit ∈ (lotteryModel n m L vss js kr ps qOf).humanMenu h' .root :=
    fun _ => List.mem_cons_self
  have hgo : ∀ h' i y,
      LotAct.ch .go ∈ (lotteryModel n m L vss js kr ps qOf).humanMenu h' (.br i y) :=
    fun _ _ _ => List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
  refine ⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩, ?_, ?_, ?_⟩,
    fun h => lotteryModel_goals_nodup h, ?_, ?_, ?_⟩
  · intro x hx h
    refine ⟨?_, lotteryModel_menu_nodup h x⟩
    rcases x with _ | _ | ⟨i, y⟩
    · exact List.cons_ne_nil _ _
    · exact List.cons_ne_nil _ _
    · simp [lotteryModel, chainModel]
  · rintro (_ | _ | ⟨i, y⟩) hx ar har as has
    · rcases as with _ | ⟨a, as⟩
      · exact FinDist.isProb_pure _
      · rcases a with _ | j | a <;> exact FinDist.isProb_pure _
    · exact absurd hx (by simp [lotteryModel])
    · exact ((chainModel_wf n L (vss i) js qOf).form.trans_prob y hx () (List.mem_singleton.2 rfl)
        _ (lotteryModel_jointAction_br has)).map _
  · rintro (_ | _ | ⟨i, y⟩) hx ar har as has z hz
    · rcases as with _ | ⟨a, as⟩
      · obtain rfl := FinDist.Charges.of_pure hz
        simp [lotteryModel]
      · rcases a with _ | j | a
        · obtain rfl := FinDist.Charges.of_pure hz
          simp [lotteryModel]
        · obtain rfl := FinDist.Charges.of_pure hz
          simp [lotteryModel, chainModel]
        · obtain rfl := FinDist.Charges.of_pure hz
          simp [lotteryModel]
    · exact absurd hx (by simp [lotteryModel])
    · obtain ⟨y', hy', rfl⟩ := FinDist.charges_map_iff.1 hz
      exact (chainModel_wf n L (vss i) js qOf).form.rank_lt y hx () (List.mem_singleton.2 rfl)
        _ (lotteryModel_jointAction_br has) y' hy'
  · intro h g hg x hx
    rcases x with _ | _ | ⟨j, y⟩
    · rcases g with _ | k | ⟨i, g'⟩ <;>
        exact hpure _ _ (by simp) fun a ha h' => by rw [List.eq_of_mem_replicate ha]; exact hquit h'
    · exact absurd hx (by simp [lotteryModel])
    · rcases g with _ | k | ⟨i, g'⟩
      · exact hpure _ _ (by simp) fun a ha h' => by
          rw [List.eq_of_mem_replicate ha]; exact hgo h' j y
      · exact hpure _ _ (by simp) fun a ha h' => by
          rw [List.eq_of_mem_replicate ha]; exact hgo h' j y
      · by_cases hij : i = j
        · subst hij
          rw [lotteryModel_cond_same]
          obtain ⟨i', g'', hg'', e⟩ :=
            ((lotteryModel_mem_goals h _).1 hg).resolve_left (by simp) |>.resolve_left (by simp)
          obtain ⟨rfl, rfl⟩ := LotGoal.br.inj e
          refine hpure _ _ (by simp) fun a ha h' => ?_
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
          refine List.mem_map.2 ⟨b, ?_, rfl⟩
          rcases List.mem_cons.1 hb with rfl | hb
          · exact chainAct0_mem_menu hg'' h' y
          · rw [List.eq_of_mem_replicate hb]
            exact List.mem_cons_self
        · rw [lotteryModel_cond_ne h hij]
          exact hpure _ _ (by simp) fun a ha h' => by
            rw [List.eq_of_mem_replicate ha]; exact hgo h' j y
  · rintro (_ | _ | ⟨j, y⟩) hx
    · refine ⟨⟨fun e he => ?_, ?_⟩, fun as has => ?_⟩
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
        exact hps i
      · simp only [FinDist.mass, lotteryModel, List.map_map, Function.comp_def]
        rw [← hsum, ← List.sum_ofFn]
        simp [List.ofFn_eq_map]
      · obtain ⟨w, hw, -⟩ := has
        obtain ⟨i, -, e⟩ := List.mem_map.1 hw
        obtain ⟨rfl, -⟩ := Prod.mk.inj e
        refine ⟨by simp, by simp, fun h' a ha => ?_⟩
        rcases List.mem_cons.1 (List.mem_of_getElem? ha) with rfl | ha'
        · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)
        · rw [List.eq_of_mem_replicate ha']
          exact hquit h'
    · exact absurd hx (by simp [lotteryModel])
    · exact hpure _ _ (by simp) fun a ha h' => by rw [List.eq_of_mem_replicate ha]; exact hgo h' j y
  · intro h x
    rcases x with _ | _ | ⟨i, y⟩
    · exact ⟨.rall, List.mem_cons_self, rfl⟩
    · exact ⟨.rall, List.mem_cons_self, rfl⟩
    · obtain ⟨g, hg, ht⟩ := (chainModel_wf n L (vss i) js qOf).coverage h y
      exact ⟨.br i g, (lotteryModel_mem_goals h _).2 (Or.inr (Or.inr ⟨i, g, hg, rfl⟩)),
        by simp [lotteryModel, ht]⟩

/-- the lottery model with its robot's policy is an admissible pair of the Round domain.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model
* `hps`: every `ps i` is non-negative
* `hsum`: `∑_i ps i = 1`

The result is `Adm (roundDomain ℝ) (lotteryModel n m L vss js kr ps qOf) unitPolicy`. -/
theorem lotteryModel_adm (n m L : ℕ) (vss : Fin m → ℕ → Fin (n + 1) → List ℝ)
    (js kr : Fin (n + 1) → ℕ) (ps : Fin m → ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1)
    (hps : ∀ i, 0 ≤ ps i) (hsum : ∑ i, ps i = 1) :
    Adm (roundDomain ℝ) (lotteryModel n m L vss js kr ps qOf) unitPolicy :=
  ⟨lotteryModel_wf n m L vss js kr ps qOf hps hsum, unitPolicy_isPolicy _ fun _ => rfl⟩

section Steps

variable {n m L : ℕ} {vss : Fin m → ℕ → Fin (n + 1) → List ℝ} {js kr : Fin (n + 1) → ℕ}
  {ps : Fin m → ℝ} {qOf : ℝ → Set.Icc (0 : ℝ) 1}

/-- a branch is closed: every step from a state of the branch `i` leads to a state of it.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `π`: the robot's policy
* `ν`: the joint law of the humans
* `i`: the branch (implicit)
* `y`: the state of the chain (implicit)
* `z`: the next state (implicit)
* `hz`: the step law at `br i y` charges `z`

The result is `∃ y', z = br i y'`. -/
theorem lotteryModel_stepLaw_br (π : LotSt n m → FinDist ℝ Unit)
    (ν : LotSt n m → FinDist ℝ (List (LotAct n m))) {i : Fin m} {y : ChainSt n}
    {z : LotSt n m} (hz : ((lotteryModel n m L vss js kr ps qOf).stepLaw π ν (.br i y)).Charges z) :
    ∃ y', z = .br i y' := by
  obtain ⟨ar, -, hz⟩ := FinDist.Charges.of_bind hz
  obtain ⟨as, -, hz⟩ := FinDist.Charges.of_bind hz
  obtain ⟨y', -, rfl⟩ := FinDist.charges_map_iff.1 hz
  exact ⟨y', rfl⟩

end Steps

/-! ### Capabilities -/

section Cap

variable {C : RoundGACObject ℝ} {n m L : ℕ} {vss : Fin m → ℕ → Fin (n + 1) → List ℝ}
  {js kr : Fin (n + 1) → ℕ} {ps : Fin m → ℝ} {qOf : ℝ → Set.Icc (0 : ℝ) 1}

/-- **`GACSim`, the branch against its chain**: a goal of the chain of the branch `i` has, at the
states of that branch, the capability that it has in the chain model.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `hps`: every `ps i` is non-negative
* `hsum`: `∑_i ps i = 1`
* `h`: the human
* `i`: the branch
* `g`: the goal label of the chain model (implicit)
* `hg`: `g` is a goal of `h` in the chain of the branch `i`
* `y`: the state of the chain

The result is `C.val (lotteryModel …) unitPolicy h (br i g) (br i y) =
C.val (chainModel n L (vss i) js qOf) unitPolicy h g y`. -/
theorem GACSim.lotteryBranch (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (hps : ∀ i, 0 ≤ ps i) (hsum : ∑ i, ps i = 1)
    (h : Fin (n + 1)) (i : Fin m) {g : ChainGoal n}
    (hg : g ∈ (chainModel n L (vss i) js qOf).goals h) (y : ChainSt n) :
    C.val (lotteryModel n m L vss js kr ps qOf) unitPolicy h (.br i g) (.br i y) =
      C.val (chainModel n L (vss i) js qOf) unitPolicy h g y := by
  refine GACSim h2 h3 h4 (chainModel_adm n L (vss i) js qOf)
    (lotteryModel_adm n m L vss js kr ps qOf hps hsum) hg
    ((lotteryModel_mem_goals h _).2 (Or.inr (Or.inr ⟨i, g, hg, rfl⟩))) (fun _ => True)
    (LotSt.br i) (fun _ _ => rfl) (fun x _ => by simp [lotteryModel]) (fun x _ _ _ => ?_)
    (fun _ _ _ _ _ _ => trivial) y trivial
  refine (RoundForm.stepLaw_pure_toFinsupp (lotteryModel n m L vss js kr ps qOf).toRoundForm ()
    _ _ (.br i x) (lotteryModel_cond_same h i g x)).trans ?_
  have e := RoundForm.stepLaw_pure_toFinsupp (chainModel n L (vss i) js qOf).toRoundForm ()
    ((chainModel n L (vss i) js qOf).cond h g) _ x rfl
  erw [e]
  show (((chainModel n L (vss i) js qOf).trans x ()
      (((chainAct0 g x :: List.replicate n .go).map LotAct.ch).map lotUnch)).map
        (LotSt.br i)).toFinsupp = _
  rw [lotUnch_map_ch, FinDist.toFinsupp_map]

/-- **a goal of another part has the capability 0 in the branch `i`** ((C2a)): the branch `i` is
closed (`lotteryModel_stepLaw_br`) and misses the targets of `rall`, of the root goals and of
the goals of the other branches.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `hps`: every `ps i` is non-negative
* `hsum`: `∑_i ps i = 1`
* `h`: the human (implicit)
* `g`: the goal label (implicit)
* `hg`: `g` is a goal of `h`
* `i`: the branch
* `hgi`: `g` is no goal of the branch `i`
* `y`: the state of the chain

The result is `C.val (lotteryModel …) unitPolicy h g (br i y) = 0`. -/
theorem lotteryModel_cap_off (h2 : AxiomC2a C (roundDomain ℝ)) (hps : ∀ i, 0 ≤ ps i)
    (hsum : ∑ i, ps i = 1) {h : Fin (n + 1)} {g : LotGoal n m}
    (hg : g ∈ (lotteryModel n m L vss js kr ps qOf).goals h) (i : Fin m)
    (hgi : ∀ g', g ≠ .br i g') (y : ChainSt n) :
    C.val (lotteryModel n m L vss js kr ps qOf) unitPolicy h g (.br i y) = 0 := by
  refine (h2 _ _ h g _ (lotteryModel_adm n m L vss js kr ps qOf hps hsum) hg).2 fun hpos => ?_
  rw [RoundForm.reachProb_eq_zero_of_invariant _ _ _ _ (fun x : LotSt n m => ∃ y', x = .br i y')
    ?_ ?_ ⟨y, rfl⟩] at hpos
  · exact lt_irrefl _ hpos
  · rintro _ ⟨y', rfl⟩
    rcases g with _ | k | ⟨j, g'⟩
    · rfl
    · rfl
    · have hji : j ≠ i := fun e => hgi g' (by rw [e])
      simp [lotteryModel, hji]
  · rintro _ ⟨y', rfl⟩ _ z hz
    exact lotteryModel_stepLaw_br _ _ hz

/-- **at the root, the goal `rall` and the root goals have the capability 1** ((C3)).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h3`: (C3) for `C` on the Round domain
* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `hps`: every `ps i` is non-negative
* `hsum`: `∑_i ps i = 1`
* `h`: the human (implicit)
* `g`: the goal label (implicit)
* `hg`: `g` is a goal of `h`
* `ht`: `g` contains the root

The result is `C.val (lotteryModel …) unitPolicy h g root = 1`. -/
theorem lotteryModel_cap_root_one (h3 : AxiomC3 C (roundDomain ℝ)) (hps : ∀ i, 0 ≤ ps i)
    (hsum : ∑ i, ps i = 1) {h : Fin (n + 1)} {g : LotGoal n m}
    (hg : g ∈ (lotteryModel n m L vss js kr ps qOf).goals h)
    (ht : (lotteryModel n m L vss js kr ps qOf).target g .root = true) :
    C.val (lotteryModel n m L vss js kr ps qOf) unitPolicy h g .root = 1 :=
  gac_target h3 (lotteryModel_adm n m L vss js kr ps qOf hps hsum) hg ht

/-- **at the root, a goal of a branch has the capability 0** ((C2a)): under every goal all humans
quit at the root, to `out`, which lies in no branch.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `hps`: every `ps i` is non-negative
* `hsum`: `∑_i ps i = 1`
* `h`: the human (implicit)
* `i`: the branch (implicit)
* `g`: the goal label of the chain model (implicit)
* `hg`: `br i g` is a goal of `h`

The result is `C.val (lotteryModel …) unitPolicy h (br i g) root = 0`. -/
theorem lotteryModel_cap_root_br (h2 : AxiomC2a C (roundDomain ℝ)) (hps : ∀ i, 0 ≤ ps i)
    (hsum : ∑ i, ps i = 1) {h : Fin (n + 1)} {i : Fin m} {g : ChainGoal n}
    (hg : .br i g ∈ (lotteryModel n m L vss js kr ps qOf).goals h) :
    C.val (lotteryModel n m L vss js kr ps qOf) unitPolicy h (.br i g) .root = 0 := by
  refine (h2 _ _ h _ _ (lotteryModel_adm n m L vss js kr ps qOf hps hsum) hg).2 fun hpos => ?_
  rw [RoundForm.reachProb_eq_zero_of_invariant _ _ _ _ (fun x : LotSt n m => x = .root ∨ x = .out)
    ?_ ?_ (Or.inl rfl)] at hpos
  · exact lt_irrefl _ hpos
  · rintro _ (rfl | rfl) <;> rfl
  · rintro _ (rfl | rfl) hx z hz
    · right
      obtain ⟨ar, -, hz⟩ := FinDist.Charges.of_bind hz
      obtain ⟨as, has, hz⟩ := FinDist.Charges.of_bind hz
      obtain rfl := FinDist.Charges.of_pure has
      exact FinDist.Charges.of_pure hz
    · exact absurd hx (by simp [lotteryModel])

end Cap

/-! ### Individual powers -/

section IP

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {n m L : ℕ}
  {vss : Fin m → ℕ → Fin (n + 1) → List ℝ} {js kr : Fin (n + 1) → ℕ} {ps : Fin m → ℝ}
  {qOf : ℝ → Set.Icc (0 : ℝ) 1}

/-- the sum of a flat map over the branches is the sum of the part of the branch `i` when the
other parts have only zeros.

* `m`: the number of branches (implicit)
* `i`: the branch
* `f`: the lists of the branches
* `hf`: the entries of the lists of the other branches are 0

The result is `((List.finRange m).flatMap f).sum = (f i).sum`. -/
private theorem lottery_sum_flatMap {m : ℕ} (i : Fin m) (f : Fin m → List ℝ)
    (hf : ∀ j ≠ i, ∀ x ∈ f j, x = 0) : ((List.finRange m).flatMap f).sum = (f i).sum := by
  rw [List.flatMap_def, List.sum_flatten, List.map_map, ← Fin.sum_univ_def]
  exact Finset.sum_eq_single i (fun j _ hj => List.sum_eq_zero (hf j hj)) (by simp)

/-- **the individual powers in a branch are those of its chain** (a sum form of `I`): at
`br i y` only the goals of the chain of the branch `i` have capabilities other than 0, and
these are the capabilities in the chain model (`GACSim.lotteryBranch`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual-power object (level I) (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `hps`: every `ps i` is non-negative
* `hsum`: `∑_i ps i = 1`
* `f`: the inner function of the sum form (implicit)
* `F`: the outer function of the sum form (implicit)
* `hf0`: `f 0 = 0`
* `hform`: `I` has the sum form with `f` and `F` on the Round domain
* `h`: the human
* `i`: the branch
* `y`: the state of the chain

The result is `I.val (lotteryModel …) unitPolicy h (br i y) =
I.val (chainModel n L (vss i) js qOf) unitPolicy h y`. -/
theorem lotteryModel_ip_br (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (hps : ∀ i, 0 ≤ ps i) (hsum : ∑ i, ps i = 1)
    {f F : ℝ → ℝ} (hf0 : f 0 = 0) (hform : IPSumForm C I (roundDomain ℝ) f F) (h : Fin (n + 1))
    (i : Fin m) (y : ChainSt n) :
    I.val (lotteryModel n m L vss js kr ps qOf) unitPolicy h (.br i y) =
      I.val (chainModel n L (vss i) js qOf) unitPolicy h y := by
  rw [hform _ _ h _ (lotteryModel_adm n m L vss js kr ps qOf hps hsum),
    hform _ _ h _ (chainModel_adm n L (vss i) js qOf)]
  congr 1
  have hoff : ∀ g ∈ (lotteryModel n m L vss js kr ps qOf).goals h, (∀ g', g ≠ .br i g') →
      f (C.val (lotteryModel n m L vss js kr ps qOf) unitPolicy h g (.br i y)) = 0 :=
    fun g hg hgi => by rw [lotteryModel_cap_off h2 hps hsum hg i hgi y, hf0]
  have hgoals : (lotteryModel n m L vss js kr ps qOf).goals h = .rall ::
      ((List.range (kr h)).map .rgoal ++ (List.finRange m).flatMap fun j =>
        ((chainModel n L (vss j) js qOf).goals h).map (.br j)) := rfl
  have hmem := fun g => (lotteryModel_mem_goals (n := n) (m := m) (L := L) (vss := vss) (js := js)
    (kr := kr) (ps := ps) (qOf := qOf) h g).2
  rw [hgoals, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_flatMap,
    hoff _ (hmem _ (Or.inl rfl)) (fun _ => nofun), zero_add,
    List.sum_eq_zero (l := List.map _ (List.map _ _)) ?_, zero_add, lottery_sum_flatMap i]
  · rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
    exact congrArg f (GACSim.lotteryBranch h2 h3 h4 hps hsum h i hg y)
  · intro j hj x hx
    simp only [List.map_map, List.mem_map, Function.comp] at hx
    obtain ⟨g', hg', rfl⟩ := hx
    exact hoff _ (hmem _ (Or.inr (Or.inr ⟨j, g', hg', rfl⟩))) fun g'' e => hj (LotGoal.br.inj e).1
  · intro x hx
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact hoff _ (hmem _ (Or.inr (Or.inl ⟨k, hk, rfl⟩))) fun _ => nofun

/-- **the individual powers at the root** (a sum form of `I`): there `rall` and the `kr h` root
goals of the human `h` have the capability 1 and the goals of the branches the capability 0.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual-power object (level I) (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `hps`: every `ps i` is non-negative
* `hsum`: `∑_i ps i = 1`
* `f`: the inner function of the sum form (implicit)
* `F`: the outer function of the sum form (implicit)
* `hf0`: `f 0 = 0`
* `hf1`: `f 1 = 1`
* `hform`: `I` has the sum form with `f` and `F` on the Round domain
* `h`: the human

The result is `I.val (lotteryModel …) unitPolicy h root = F (1 + kr h)`. -/
theorem lotteryModel_ip_root (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (hps : ∀ i, 0 ≤ ps i) (hsum : ∑ i, ps i = 1) {f F : ℝ → ℝ} (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) f F) (h : Fin (n + 1)) :
    I.val (lotteryModel n m L vss js kr ps qOf) unitPolicy h .root = F (1 + kr h) := by
  rw [hform _ _ h _ (lotteryModel_adm n m L vss js kr ps qOf hps hsum)]
  have hgoals : (lotteryModel n m L vss js kr ps qOf).goals h = .rall ::
      ((List.range (kr h)).map .rgoal ++ (List.finRange m).flatMap fun j =>
        ((chainModel n L (vss j) js qOf).goals h).map (.br j)) := rfl
  have hmem := fun g => (lotteryModel_mem_goals (n := n) (m := m) (L := L) (vss := vss) (js := js)
    (kr := kr) (ps := ps) (qOf := qOf) h g).2
  have hone : ∀ g ∈ (lotteryModel n m L vss js kr ps qOf).goals h,
      (lotteryModel n m L vss js kr ps qOf).target g .root = true →
      f (C.val (lotteryModel n m L vss js kr ps qOf) unitPolicy h g .root) = 1 :=
    fun g hg ht => by rw [lotteryModel_cap_root_one h3 hps hsum hg ht, hf1]
  rw [hgoals, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_flatMap,
    hone _ (hmem _ (Or.inl rfl)) rfl, List.sum_eq_zero (l := List.flatMap _ _) ?_, add_zero,
    List.map_map]
  · congr 1
    simp only [Function.comp_def]
    rw [List.map_congr_left (g := fun _ => (1 : ℝ)) fun k hk =>
      hone _ (hmem _ (Or.inr (Or.inl ⟨k, List.mem_range.1 hk, rfl⟩))) rfl]
    simp
  · intro x hx
    obtain ⟨j, -, hx⟩ := List.mem_flatMap.1 hx
    simp only [List.mem_map] at hx
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := hx
    rw [lotteryModel_cap_root_br h2 hps hsum (hmem _ (Or.inr (Or.inr ⟨j, g', hg', rfl⟩))), hf0]

end IP

/-! ### The plays from the root and the law of `T` there -/

/-- **the play of the branch `i`** from the root: the play of the chain of X7 from its node 0 to
its last node `L`, in the branch `i`.

* `n`: one less than the number of humans
* `m`: the number of branches
* `L`: the length of the chains
* `i`: the branch

The result is the list `br i (node 0), br i (node 1), …, br i (node L)`. -/
def lotteryPlay (n m L : ℕ) (i : Fin m) : List (LotSt n m) :=
  .br i (.node 0) :: ((List.range L).map fun u => ChainSt.node (n := n) (u + 1)).map (.br i)

section Plays

variable {n m L : ℕ} {vss : Fin m → ℕ → Fin (n + 1) → List ℝ} {js kr : Fin (n + 1) → ℕ}
  {ps : Fin m → ℝ} {qOf : ℝ → Set.Icc (0 : ℝ) 1}

/-- the step in a branch under the law without a goal: every human goes on, from the node `u`
to the node `u + 1`.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `i`: the branch
* `u`: the node

The result is `(lotteryModel …).trans (br i (node u)) () (replicate (n + 1) (ch go)) =
(pure (node (u + 1))).map (br i)`. -/
private theorem lottery_trans_go (i : Fin m) (u : ℕ) :
    (lotteryModel n m L vss js kr ps qOf).trans (.br i (.node u)) ()
      (List.replicate (n + 1) (.ch .go)) =
      (FinDist.pure (ChainSt.node (n := n) (u + 1))).map (LotSt.br i) := by
  show ((chainModel n L (vss i) js qOf).trans (.node u) ()
    ((List.replicate (n + 1) (LotAct.ch (m := m) ChainAct.go)).map lotUnch)).map (LotSt.br i) = _
  rw [List.map_replicate]
  rfl

/-- **the law of the trajectories from a node of a branch, under the law without a goal**: the
play along the chain of the branch has probability 1.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `i`: the branch
* `k`: the number of steps to the last node
* `u`: the start node
* `hk`: `u + k = L`

The result is the equation of the denotation of the law of the trajectories from `br i (node u)`,
cut after `k` steps, with the point mass on the play of the chain tagged with `br i`. -/
theorem lotteryModel_restLawAux_br (i : Fin m) (k u : ℕ) (hk : u + k = L) :
    ((lotteryModel n m L vss js kr ps qOf).restLawAux unitPolicy
      (lotteryModel n m L vss js kr ps qOf).joint k (.br i (.node u))).toFinsupp =
      Meas.pure (((List.range k).map fun v => ChainSt.node (n := n) (u + v + 1)).map (.br i)) := by
  induction k generalizing u with
  | zero =>
    simp only [RoundForm.restLawAux, List.range_zero, List.map_nil]
    exact FinDist.toFinsupp_pure _
  | succ k ih =>
    have hterm : (lotteryModel n m L vss js kr ps qOf).terminal (.br i (.node u)) = false := by
      simp only [lotteryModel, chainModel, decide_eq_false_iff_not]
      omega
    have hstep : ((lotteryModel n m L vss js kr ps qOf).stepLaw unitPolicy
        (lotteryModel n m L vss js kr ps qOf).joint (.br i (.node u))).toFinsupp =
        Meas.pure (.br i (.node (u + 1))) := by
      refine (RoundForm.stepLaw_pure_toFinsupp (lotteryModel n m L vss js kr ps qOf).toRoundForm ()
        (lotteryModel n m L vss js kr ps qOf).joint (List.replicate (n + 1) (.ch .go))
        (.br i (.node u)) rfl).trans ?_
      erw [lottery_trans_go, FinDist.toFinsupp_map, FinDist.toFinsupp_pure]
      rw [Meas.map, Meas.pure, Finsupp.mapDomain_single]
      rfl
    simp only [RoundForm.restLawAux, hterm, Bool.false_eq_true, ↓reduceIte]
    rw [FinDist.toFinsupp_bind, hstep, Meas.pure_bind, FinDist.toFinsupp_map, ih (u + 1) (by omega),
      Meas.map, Meas.pure, Finsupp.mapDomain_single, chain_path_succ]
    rfl

/-- **the play of a branch is a possible trajectory** from its node `u` on.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `i`: the branch
* `k`: the number of steps to the last node
* `u`: the start node
* `hk`: `u + k = L`

The result is `(lotteryModel …).IsPlay (br i (node u))` of the play of the chain from `u` tagged
with `br i`. -/
theorem lotteryModel_isPlay_br (i : Fin m) (k u : ℕ) (hk : u + k = L) :
    (lotteryModel n m L vss js kr ps qOf).IsPlay (.br i (.node u))
      (((List.range k).map fun v => ChainSt.node (n := n) (u + v + 1)).map (.br i)) := by
  induction k generalizing u with
  | zero =>
    simp only [List.range_zero, List.map_nil, RoundForm.IsPlay, lotteryModel, chainModel]
    simp only [decide_eq_true_eq]
    omega
  | succ k ih =>
    rw [chain_path_succ, List.map_cons]
    refine ⟨by simp only [lotteryModel, chainModel, decide_eq_false_iff_not]; omega,
      ⟨(), List.mem_singleton.2 rfl, List.replicate (n + 1) (.ch .go), ?_, ?_⟩,
      ih (u + 1) (by omega)⟩
    · have := lotteryModel_jointAction_of_chain (m := m) (L := L) (vss := vss) (js := js)
        (kr := kr) (ps := ps) (qOf := qOf) (i := i)
        (chainModel_jointAction_go n L (vss i) js qOf (.node u))
      rwa [List.map_replicate] at this
    · rw [lottery_trans_go]
      exact FinDist.charges_map_iff.2 ⟨_, FinDist.charges_pure _, rfl⟩

/-- **the play of the branch `i` is a possible trajectory from the root**: the human 0 picks `i`,
the others quit, and the chain of the branch `i` is played to its last node.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `i`: the branch

The result is `(lotteryModel …).IsPlay root (lotteryPlay n m L i)`. -/
theorem lotteryModel_isPlay_root (i : Fin m) :
    (lotteryModel n m L vss js kr ps qOf).IsPlay .root (lotteryPlay n m L i) := by
  have hp := lotteryModel_isPlay_br (m := m) (vss := vss) (js := js) (kr := kr) (ps := ps)
    (qOf := qOf) i L 0 (Nat.zero_add L)
  simp only [Nat.zero_add] at hp
  refine ⟨rfl, ⟨(), List.mem_singleton.2 rfl, .pick i :: List.replicate n .quit,
    ⟨by simp, by simp, fun h a ha => ?_⟩, FinDist.charges_pure _⟩, hp⟩
  show a ∈ lotRootMenu n m
  rcases h with ⟨_ | h, hh⟩
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  · simp only [List.getElem?_cons_succ] at ha
    rw [List.eq_of_mem_replicate (List.mem_of_getElem? ha)]
    exact List.mem_cons_self

/-- **the law of the trajectories from the root**, under the law without a goal, in the values
of a function of the trajectories: the branch `i` is taken with probability `ps i`, and its play
then has probability 1.

* `n`, `m`, `L`, `vss`, `js`, `kr`, `ps`, `qOf`: the data of the lottery model (implicit)
* `v`: the function of the trajectories (for instance `T` at the root)

The result is `valueLaw ((lotteryModel …).restLaw unitPolicy (lotteryModel …).joint root) v =
∑ i, single (v (lotteryPlay n m L i)) (ps i)`. -/
theorem lotteryModel_valueLaw_root (v : List (LotSt n m) → ℝ) :
    valueLaw ((lotteryModel n m L vss js kr ps qOf).restLaw unitPolicy
      (lotteryModel n m L vss js kr ps qOf).joint .root) v =
      ∑ i, Finsupp.single (v (lotteryPlay n m L i)) (ps i) := by
  have hbr : ∀ i : Fin m, ∀ g : List (LotSt n m) → Meas ℝ ℝ,
      ((lotteryModel n m L vss js kr ps qOf).restLawAux unitPolicy
        (lotteryModel n m L vss js kr ps qOf).joint L (.br i (.node 0))).expect g =
        g (((List.range L).map fun u => ChainSt.node (n := n) (u + 1)).map (.br i)) := by
    intro i g
    rw [← FinDist.expect_toFinsupp, lotteryModel_restLawAux_br i L 0 (Nat.zero_add L),
      Meas.expect_pure]
    simp only [Nat.zero_add]
  rw [valueLaw, FinDist.toFinsupp, FinDist.expect_map, RoundForm.restLaw,
    show (lotteryModel n m L vss js kr ps qOf).rank .root = L + 1 from rfl]
  simp only [RoundForm.restLawAux, show (lotteryModel n m L vss js kr ps qOf).terminal .root = false
    from rfl, Bool.false_eq_true, ↓reduceIte]
  have hjoint : ∀ F : List (LotAct n m) → Meas ℝ ℝ,
      ((lotteryModel n m L vss js kr ps qOf).joint .root).expect F =
        ∑ i, ps i • F (.pick i :: List.replicate n .quit) := by
    intro F
    rw [Fin.sum_univ_def]
    show (((List.finRange m).map fun i => (LotAct.pick i :: List.replicate n .quit, ps i)).map
      fun p => p.2 • F p.1).sum = _
    rw [List.map_map]
    rfl
  rw [FinDist.expect_bind, RoundForm.stepLaw, unitPolicy, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_bind, hjoint]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ps i • (FinDist.pure (LotSt.br i (.node 0))).expect _ = _
  rw [FinDist.expect_pure, FinDist.expect_map, hbr, Finsupp.smul_single_one]
  rfl

end Plays

/-! ### X9: every finite lottery on realised values of `T` is the law of `T` at a root -/

/-- **the individual power of the human `h` at the node `u` of a branch**, as `lottery_realised`
sets it: `xs u h` at the nodes `u < L`, and `λ ld (1 + js h)` at the last node.

* `lam`: the factor `λ` of the form of individual power
* `n`: one less than the number of humans
* `L`: the length of the chains
* `xs`: the individual powers to be realised at the nodes `u < L` of the branch
* `js`: the number of final goals of each human
* `u`: the node
* `h`: the human

The result is that individual power. -/
noncomputable def lotteryIP (lam : ℝ) (n L : ℕ) (xs : ℕ → Fin (n + 1) → ℝ) (js : Fin (n + 1) → ℕ)
    (u : ℕ) (h : Fin (n + 1)) : ℝ :=
  if u < L then xs u h else lam * Real.logb 2 (1 + (js h : ℝ))

/-- **the sequence of present aggregate power along the play of a branch from the root**, where
present aggregate power is `G` of the profile of individual powers of all humans: at the root
the profile `λ ld (1 + kr h)`, then the profiles `lotteryIP` at the nodes `0, …, L`.

* `G`: present aggregate power as a function of the profile
* `lam`: the factor `λ` of the form of individual power
* `n`: one less than the number of humans
* `L`: the length of the chains
* `xs`: the individual powers to be realised at the nodes `u < L` of the branch
* `js`: the number of final goals of each human
* `kr`: the number of root goals of each human

The result is the list of the `L + 2` values of present aggregate power along the play. -/
noncomputable def lotterySeq (G : Multiset ℝ → ℝ) (lam : ℝ) (n L : ℕ) (xs : ℕ → Fin (n + 1) → ℝ)
    (js kr : Fin (n + 1) → ℕ) : List ℝ :=
  G ((List.finRange (n + 1)).map fun h => lam * Real.logb 2 (1 + (kr h : ℝ)) : List ℝ) ::
    (List.range (L + 1)).map fun u =>
      G ((List.finRange (n + 1)).map fun h => lotteryIP lam n L xs js u h : List ℝ)

section Realised

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}

/-- **X9: the lottery model realises every finite lottery on the values of `T` that the chains of
X7 realise** (step X9 of `notes/phase-a-ptl-findings.md`, Section 7; its Section 6.4): where
individual power has the form `λ ld ∑_g φ(C^g)` (`IPSumForm`), present aggregate power is a
function `G` of the profile of individual powers (on realised pairs) and `T` a function `Φ` of
the sequence of present aggregate power (`TPOfSeq`), for every number of branches `m`, every
family `xs i u h ≥ 0` of individual powers on the nodes `u < L` of the branches, every `js`,
`kr` and every probability vector `ps`, there are lists of capabilities for which the lottery
model is admissible, the individual powers are `λ ld (1 + kr h)` at the root and `lotteryIP` on
the branches, the play of each branch is realised with the value of `T` that `Φ` gives on
`lotterySeq`, and the law of `T` at the root (all humans counted) is the lottery that gives
these values the probabilities `ps i`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the form of individual power (implicit)
* `φ`: the generator of that form (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hform`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `G`: present aggregate power as a function of the profile (implicit)
* `hP`: on realised pairs (`PPAt`), present aggregate power is `G` of the profile
* `Φ`: `T` as a function of the sequence of present aggregate power (implicit)
* `hT`: `TPOfSeq P T (roundDomain ℝ) Φ`
* `n`: one less than the number of humans
* `m`: the number of branches
* `L`: the length of the chains
* `xs`: the individual powers to be realised on the nodes `u < L` of each branch
* `hxs`: `xs i u h ≥ 0` for every branch `i`, node `u < L` and human `h`
* `js`: the number of final goals of each human
* `kr`: the number of root goals of each human
* `ps`: the probability of each branch
* `hps`: every `ps i` is non-negative
* `hsum`: `∑_i ps i = 1`

The result is the existence of lists `vss` of capabilities for which, with
`M = lotteryModel n m L vss js kr ps (gacInv C)` and all humans counted: `M` with `unitPolicy`
is admissible; `I_h(root) = λ ld (1 + kr h)` and `I_h(br i (node u)) = lotteryIP … u h` for
`u ≤ L`; for every branch `i`, `TPAt` holds for `lotterySeq G lam n L (xs i) js kr` and the value
of `T` on `lotteryPlay n m L i`, which is `Φ` of that sequence; and the law of `T` at the root is
`∑_i ps i δ_{Φ (lotterySeq G lam n L (xs i) js kr)}`. -/
theorem lottery_realised (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ} {φ : ℝ → ℝ}
    (hlam : 0 < lam) (hφc : ContinuousOn φ (Set.Icc 0 1)) (hφm : StrictMonoOn φ (Set.Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    {G : Multiset ℝ → ℝ} (hP : ∀ ms v, PPAt I P (roundDomain ℝ) ms v → v = G ms)
    {Φ : List ℝ → ℝ} (hT : TPOfSeq P T (roundDomain ℝ) Φ) (n m L : ℕ)
    (xs : Fin m → ℕ → Fin (n + 1) → ℝ) (hxs : ∀ i, ∀ u < L, ∀ h, 0 ≤ xs i u h)
    (js kr : Fin (n + 1) → ℕ) (ps : Fin m → ℝ) (hps : ∀ i, 0 ≤ ps i) (hsum : ∑ i, ps i = 1) :
    ∃ vss : Fin m → ℕ → Fin (n + 1) → List ℝ,
      Adm (roundDomain ℝ) (lotteryModel n m L vss js kr ps (gacInv C)) unitPolicy ∧
      (∀ h, I.val (lotteryModel n m L vss js kr ps (gacInv C)) unitPolicy h .root =
        lam * Real.logb 2 (1 + (kr h : ℝ))) ∧
      (∀ i, ∀ u ≤ L, ∀ h, I.val (lotteryModel n m L vss js kr ps (gacInv C)) unitPolicy h
        (.br i (.node u)) = lotteryIP lam n L (xs i) js u h) ∧
      (∀ i, TPAt P T (roundDomain ℝ) (lotterySeq G lam n L (xs i) js kr)
        (T.val (lotteryModel n m L vss js kr ps (gacInv C)) unitPolicy (List.finRange (n + 1))
          .root (lotteryPlay n m L i))) ∧
      valueLaw ((lotteryModel n m L vss js kr ps (gacInv C)).restLaw unitPolicy
          (lotteryModel n m L vss js kr ps (gacInv C)).joint .root)
        (T.val (lotteryModel n m L vss js kr ps (gacInv C)) unitPolicy (List.finRange (n + 1))
          .root) =
        ∑ i, Finsupp.single (Φ (lotterySeq G lam n L (xs i) js kr)) (ps i) := by
  choose vss _hvs _hadm _hplay _hlaw hipu hipL using fun i =>
    chain_realised h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hform n L (xs i) (hxs i) js
  have hadm := lotteryModel_adm n m L vss js kr ps (gacInv C) hps hsum
  have hne : List.finRange (n + 1) ≠ [] := List.ne_nil_of_mem (List.mem_finRange 0)
  have hroot : ∀ h, I.val (lotteryModel n m L vss js kr ps (gacInv C)) unitPolicy h .root =
      lam * Real.logb 2 (1 + (kr h : ℝ)) :=
    lotteryModel_ip_root (F := fun y => lam * Real.logb 2 y) h2 h3 hps hsum hφ0 hφ1 hform
  have hbr : ∀ i, ∀ u ≤ L, ∀ h, I.val (lotteryModel n m L vss js kr ps (gacInv C)) unitPolicy h
      (.br i (.node u)) = lotteryIP lam n L (xs i) js u h := by
    intro i u hu h
    rw [lotteryModel_ip_br (F := fun y => lam * Real.logb 2 y) h2 h3 h4 hps hsum hφ0 hform,
      lotteryIP]
    split_ifs with hlt
    · exact hipu i u hlt h
    · obtain rfl : u = L := le_antisymm hu (not_lt.1 hlt)
      exact hipL i h
  have hPx : ∀ x, P.val (lotteryModel n m L vss js kr ps (gacInv C)) unitPolicy
      (List.finRange (n + 1)) x = G (ipProfile I (lotteryModel n m L vss js kr ps (gacInv C))
        unitPolicy (List.finRange (n + 1)) x) := fun x =>
    hP _ _ ⟨_, _, _, _, _, _, _, _, x, hadm, List.nodup_finRange _, hne, rfl, rfl⟩
  have hseq : ∀ i, ppSeq P (lotteryModel n m L vss js kr ps (gacInv C)) unitPolicy
      (List.finRange (n + 1)) .root (lotteryPlay n m L i) = lotterySeq G lam n L (xs i) js kr := by
    intro i
    rw [ppSeq, lotteryPlay, lotterySeq, List.range_succ_eq_map, List.map_cons, List.map_cons,
      List.map_cons, List.map_map, List.map_map, hPx, ipProfile, List.map_congr_left fun h _ =>
        hroot h, hPx, ipProfile, List.map_congr_left fun h _ => hbr i 0 (Nat.zero_le L) h]
    congr 2
    rw [List.map_map]
    refine List.map_congr_left fun u hu => ?_
    simp only [Function.comp, hPx, ipProfile, Nat.succ_eq_add_one]
    rw [List.map_congr_left fun h _ => hbr i (u + 1) (List.mem_range.1 hu) h]
  have htp : ∀ i, TPAt P T (roundDomain ℝ) (lotterySeq G lam n L (xs i) js kr)
      (T.val (lotteryModel n m L vss js kr ps (gacInv C)) unitPolicy (List.finRange (n + 1))
        .root (lotteryPlay n m L i)) := fun i =>
    ⟨_, _, _, _, _, _, _, _, _, _, hadm, List.nodup_finRange _, hne,
      lotteryModel_isPlay_root i, hseq i, rfl⟩
  refine ⟨vss, hadm, hroot, hbr, htp, ?_⟩
  rw [lotteryModel_valueLaw_root]
  exact Finset.sum_congr rfl fun i _ => by rw [← hT _ _ (htp i)]

end Realised

end SafeAgents
