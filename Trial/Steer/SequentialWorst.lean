import SafeAgents.Steer.SequentialProp3

/-!
# The worst-path product on the image of the note's model (task 4.5 (B))

`notes/steerability.md`, Section 3; the objects are those of `SafeAgents/Steer/Sequential.lean`.
Proved as stated there: `worstPath_toGame`, the stage operator `worstPathStaged` on the image has
at a round state the value `worstPath`.  The image takes the minimum first over the robot's
actions and then over the successors; the recursion of the model takes it once, over the support
of σ̃.  The two agree because no value exceeds 1, the value of an empty minimum (`minD_nested`),
and because the supports agree where `prevCap s c ≠ 0` (`mem_support_sigTilde`); where
`prevCap s c = 0` both products are 0, so no positivity hypothesis is needed.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

/-- a nested minimum is the minimum over the union, where no value exceeds the default.

* `K`: the values
* `α`: the indices of the inner lists
* `β`: the points
* `[LinearOrder K]`: the order of the values
* `d`: the value of an empty minimum
* `f`: the values of the points
* `hf`: the hypothesis that no value exceeds `d`
* `L`: the indices
* `J`: the inner list of each index
* `U`: the union
* `h`: the hypothesis that `U` has the points of the lists `J a`, `a ∈ L`

The result is `minD d (L.map (minD d ((J ·).map f))) = minD d (U.map f)`. -/
theorem minD_nested {K α β : Type} [LinearOrder K] (d : K) (f : β → K) (hf : ∀ b, f b ≤ d)
    (L : List α) (J : α → List β) (U : List β) (h : ∀ b, b ∈ U ↔ ∃ a ∈ L, b ∈ J a) :
    minD d (L.map fun a => minD d ((J a).map f)) = minD d (U.map f) := by
  have hle : ∀ l : List β, minD d (l.map f) ≤ d := fun l => by
    by_cases hl : l = []
    · subst hl
      exact le_rfl
    · obtain ⟨b, -, hb⟩ := List.mem_map.1 (minD_mem d (l.map f) (by simpa using hl))
      rw [← hb]
      exact hf b
  refine le_antisymm (le_minD_of_forall _ _ _ (fun _ => ?_) fun x hx => ?_)
    (le_minD_of_forall _ _ _ (fun _ => hle U) fun x hx => ?_)
  · by_cases hL : L = []
    · subst hL
      exact le_rfl
    · obtain ⟨a, -, ha⟩ := List.mem_map.1
        (minD_mem d (L.map fun a => minD d ((J a).map f)) (by simpa using hL))
      rw [← ha]
      exact hle (J a)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, ha, hba⟩ := (h b).1 hb
    exact (minD_le_of_mem d _ (List.mem_map_of_mem (f := fun a => minD d ((J a).map f)) ha)).trans
      (minD_le_of_mem d _ (List.mem_map_of_mem hba))
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine le_minD_of_forall _ _ _ (fun _ => hle U) fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact minD_le_of_mem d _ (List.mem_map_of_mem ((h b).2 ⟨a, ha, hb⟩))

namespace LayeredModel

variable {K C St Ah Ar : Type} [DecidableEq St] [DecidableEq Ah] [DecidableEq Ar]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq C]

omit [DecidableEq St] [DecidableEq Ah] [DecidableEq Ar] in
/-- the support of the conditioned law σ̃, where the optimal avoidance probability is not 0.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `s`: the state
* `c`: the cell
* `hq`: the hypothesis that the optimal probability of avoiding `c` is not 0
* `s'`: the successor

The result: `s'` is in the support of `sigTilde greedy s c` if and only if some action of the
robot of positive probability leads to `s'` with positive probability and `c` can be avoided at
`s'`. -/
theorem mem_support_sigTilde (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    {s : St} {c : C} (hq : M.prevCap s c ≠ 0) (s' : St) :
    s' ∈ (M.sigTilde greedy s c).support ↔ ∃ ar ∈ (M.pol s).support,
      s' ∈ (M.joint s (greedy s c) ar).support.filter fun s' => decide (0 < M.avoid s' c) := by
  have ha : 0 < M.avoid s' c ↔ M.avoid s' c ≠ 0 :=
    ⟨fun h => h.ne', fun h => lt_of_le_of_ne (avoid_bounds M hM s' c).1 (Ne.symm h)⟩
  simp only [List.mem_filter, FinDist.mem_support_iff, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨ar, har, hs'⟩ := FinDist.Charges.of_bind (FinDist.charges_reweight h)
    refine ⟨ar, har, hs', ha.2 fun h0 => ?_⟩
    obtain ⟨w, hw, hne⟩ := h
    obtain ⟨p, -, hp⟩ := FinDist.mem_entries_reweight.1 hw
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact hne (by rw [h0, zero_div, mul_zero])
  · rintro ⟨ar, har, hs', hpos⟩
    obtain ⟨w, hw, hne⟩ := FinDist.charges_bind har hs'
    exact ⟨w * (M.avoid s' c / M.prevCap s c),
      FinDist.mem_entries_reweight.2 ⟨(s', w), hw, rfl⟩,
      mul_ne_zero hne (div_ne_zero (ha.1 hpos) hq)⟩

/-- agreement with `worstPath` at round states.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `bot`: the starting values of the recursion
* `s`: the state of the model

The result is `(M.worstPathStaged greedy).value bot (.round s) none = M.worstPath greedy s`. -/
theorem worstPath_toGame (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (bot : StepState St Ah → Option C → K) (s : St) :
    (M.worstPathStaged greedy).value bot (.round s) none = M.worstPath greedy s := by
  obtain ⟨V, hVdef⟩ : ∃ V, V = (M.worstPathStaged greedy).value bot := ⟨_, rfl⟩
  have hV : ∀ x, V x = (M.worstPathStaged greedy).step x V := fun x => by
    rw [hVdef]
    exact Staged.value_eq (toGame_wf M hM).rank_lt (worstPathStaged_local M hM greedy hgr) bot x
  rw [← hVdef]
  -- one step of the stage operator at a round state and at an intermediate state
  have hzero : ∀ s, M.T s = 0 → V (.round s) none = 1 := fun s hT => by
    rw [hV (.round s)]
    simp only [Staged.step, worstPathStaged, hT, ite_true]
  have hpos : ∀ s, M.T s ≠ 0 → V (.round s) none = minD 1 (M.cells.map fun c =>
      M.prevCap s c * V (.mid s (greedy s c)) (some c)) := fun s hT => by
    rw [hV (.round s)]
    simp only [Staged.step, worstPathStaged, hT, ite_false]
  have hmid : ∀ s ah c, M.valid s ah = true → V (.mid s ah) (some c) =
      minD 1 ((M.pol s).support.map fun ar => minD 1 (((M.joint s ah ar).support.filter fun s' =>
        decide (0 < M.avoid s' c)).map fun s' => V (.round s') none)) := fun s ah c hv => by
    rw [hV (.mid s ah)]
    simp only [Staged.step, worstPathStaged, hv, ite_true]
  have key : ∀ n s, M.T s = n → V (.round s) none = M.worstPath greedy s := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hn
      rw [worstPath_eq M hM greedy hgr s, worstStep]
      by_cases hT : M.T s = 0
      · rw [hzero s hT, ite_eq_left hT]
      have hs := Nat.pos_of_ne_zero hT
      rw [hpos s hT, ite_eq_right hT]
      congr 1
      refine List.map_congr_left fun c _ => ?_
      have ha := (hgr s hs c).1
      by_cases hq : M.prevCap s c = 0
      · rw [hq, zero_mul, zero_mul]
      congr 1
      rw [hmid s _ c ((valid_iff M s _).2 ⟨hs, ha⟩),
        ← minD_nested 1 (M.worstPath greedy) (fun s' => (worstPath_bounds M hM greedy hgr s').2)
          (M.pol s).support (fun ar => (M.joint s (greedy s c) ar).support.filter fun s' =>
            decide (0 < M.avoid s' c)) _ (mem_support_sigTilde M hM greedy hq)]
      congr 1
      refine List.map_congr_left fun ar _ => ?_
      congr 1
      refine List.map_congr_left fun s' hs' => ?_
      have h1 := (FinDist.mem_support_iff _ _).1 (List.mem_of_mem_filter hs')
      have h2 := hM.joint_T s hs _ ha ar s' h1
      exact ih (M.T s') (by omega) s' rfl
  exact key _ s rfl

end LayeredModel

end Steerability

end SafeAgents
