import Trial.Rules.VersionsCopies

/-!
# The rule in which copies share one probability

In the rules of this project the ratio of the probabilities of any two actions is fixed. If this is
asked only of actions with different data, another version becomes possible: actions with the same
data count as one, and share its probability equally (`shareRule`).

* **`shareRule`**: each datum that is present gets a probability in proportion to a weight, and the
  actions with this datum share it. On a menu without copies this is Luce's rule
  (`shareRule_eq_luce`).
* It reads neither names nor places, gives every action a chance (`shareRule_axiomD2`,
  `shareRule_axiomD3`), a copy takes nothing from the actions with other data
  (`shareRule_copyFree`), and the ratio of the probabilities is fixed in menus without copies
  (`shareRule_ratio`, `RatioOfDifferent`).
* So it cannot be continuous in the data (`copies_excl`). It is continuous wherever no two actions
  have the same data (`shareRule_continuous`), and jumps where one becomes a copy of another one.
* The rules of this project are continuous and have fixed ratios, so in them copies count
  (`severalRule_not_copyFree`). Fixed ratios between different actions go with either property;
  only the two others exclude each other.
* **`lastRule_both`**: the rule that takes the last action of the list for sure has both of them. So
  `copies_excl` needs its demand that names do not matter or that every action keeps a chance.

`Trial/Rules/VersionsCopiesForm.lean` shows that no other rule has the first four properties.
-/

namespace SafeAgents

variable {V A : Type}

/-- **Fixed ratios between different actions**: the ratio of the probabilities of two actions is the
same in every two menus that contain both and in which no two actions have the same datum. The ratio
is multiplied out, as in (D4).

* `V`, `A`: the data and the actions (implicit)
* `D`: the admissible data
* `R`: the rule

The result is that proposition. -/
def RatioOfDifferent (D : Set V) (R : DataRule V A) : Prop :=
  ∀ l l' x, IsMenu D l x → IsMenu D l' x → (l.map x).Nodup → (l'.map x).Nodup →
    ∀ a b, a ∈ l → b ∈ l → a ∈ l' → b ∈ l' →
      actProb R l x a * actProb R l' x b = actProb R l x b * actProb R l' x a

/-- Fixed ratios in all menus are fixed ratios between different actions.

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `h`: the admissible data, and a rule that obeys the choice axiom (D4)

The result is `RatioOfDifferent`. -/
theorem AxiomD4.ratioOfDifferent {D : Set V} {R : DataRule V A} (h : AxiomD4 D R) :
    RatioOfDifferent D R := fun l l' x hl hl' _ _ => h l l' x hl hl'

/-! ### The rule -/

section

open Classical

/-- **The sum of the weights of the data that are present**, each counted once.

* `V`, `A`: the data and the actions (implicit)
* `v`: the weight of a datum
* `l`: the available actions
* `x`: the datum of each action

The result is a real number. -/
noncomputable def dataSum (v : V → ℝ) (l : List A) (x : A → V) : ℝ := ∑ y ∈ (l.map x).toFinset, v y

/-- **The rule in which copies share one probability.** Each datum that is present gets a
probability in proportion to its weight, and the actions with this datum share it equally.

* `V`, `A`: the data and the actions (implicit)
* `v`: the weight of a datum
* the last two arguments: the available actions, and the datum of each action

The result is the rule. -/
noncomputable def shareRule (v : V → ℝ) : DataRule V A := fun l x =>
  FinDist.ofFn l fun a => v (x a) / ((l.map x).count (x a) * dataSum v l x)

/-- The probability of an available action.

* `V`, `A`: the data and the actions (implicit)
* `v`: the weight
* `l`, `hl`: a list that names no action twice
* `x`: the data
* `a`, `ha`: an action of the list

The result is an equation: the weight of its datum, divided by the number of the actions with this
datum and by the sum of the weights of the data present. -/
theorem actProb_shareRule (v : V → ℝ) {l : List A} (hl : l.Nodup) (x : A → V) {a : A}
    (ha : a ∈ l) :
    actProb (shareRule v) l x a = v (x a) / ((l.map x).count (x a) * dataSum v l x) :=
  FinDist.toFinsupp_ofFn hl _ ha

/-- The sum of the weights is positive.

* `V`, `A`: the data and the actions (implicit)
* `D`: the admissible data
* `v`, `hv`: the weight, positive on the admissible data
* `l`, `x`, `hm`: a menu with admissible data

The result is an inequality. -/
theorem dataSum_pos {D : Set V} {v : V → ℝ} (hv : ∀ y ∈ D, 0 < v y) {l : List A} {x : A → V}
    (hm : IsMenu D l x) : 0 < dataSum v l x := by
  refine Finset.sum_pos (fun y hy => ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
    exact hv _ (hm.mem a ha)
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hm.ne_nil
    exact ⟨x a, List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩)⟩

/-- Every available action has a positive probability.

* `V`, `A`: the data and the actions (implicit)
* `D`: the admissible data
* `v`, `hv`: the weight, positive on the admissible data

The result is (D3). -/
theorem shareRule_axiomD3 {D : Set V} {v : V → ℝ} (hv : ∀ y ∈ D, 0 < v y) :
    AxiomD3 D (shareRule v : DataRule V A) := fun l x hm a ha => by
  rw [actProb_shareRule v hm.nodup x ha]
  refine div_pos (hv _ (hm.mem a ha)) (mul_pos ?_ (dataSum_pos hv hm))
  exact_mod_cast List.count_pos_iff.2 (List.mem_map.2 ⟨a, ha, rfl⟩)

/-- **The rule obeys the laws of a rule on the admissible data.**

* `V`, `A`: the data and the actions (implicit)
* `D`: the admissible data
* `v`, `hv`: the weight, positive on the admissible data

The result is `IsRuleOn`. -/
theorem shareRule_isRuleOn {D : Set V} {v : V → ℝ} (hv : ∀ y ∈ D, 0 < v y) :
    DataRule.IsRuleOn D (shareRule v : DataRule V A) where
  onList l x a _ h := by
    obtain ⟨w, hw, -⟩ := h
    obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hw
    exact (Prod.mk.inj hbe).1 ▸ hb
  reads l x x' _ h := by
    have hs : l.map x = l.map x' := List.map_congr_left h
    exact congrArg FinDist.mk (List.map_congr_left fun a ha => by
      simp only [dataSum, h a ha, hs])
  prob l x hm := by
    have hT := dataSum_pos hv hm
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
      exact div_nonneg (hv _ (hm.mem a ha)).le (mul_nonneg (Nat.cast_nonneg _) hT.le)
    · have e : (shareRule v l x : FinDist ℝ A).mass =
          ((l.map x).map fun y => v y / ((l.map x).count y * dataSum v l x)).sum := by
        rw [List.map_map]
        exact congrArg List.sum (List.map_map ..)
      rw [e, Finset.sum_list_map_count]
      have h : ∀ y ∈ (l.map x).toFinset, (l.map x).count y •
          (v y / ((l.map x).count y * dataSum v l x)) = v y / dataSum v l x := fun y hy => by
        have h0 : ((l.map x).count y : ℝ) ≠ 0 := by
          exact_mod_cast (List.count_pos_iff.2 (List.mem_toFinset.1 hy)).ne'
        rw [nsmul_eq_mul]
        field_simp
      rw [Finset.sum_congr rfl h, ← Finset.sum_div]
      exact div_self hT.ne'

/-- **Neither names nor places matter.**

* `V`, `A`: the data and the actions (implicit)
* `D`: the admissible data
* `v`: the weight

The result is (D2). -/
theorem shareRule_axiomD2 (D : Set V) (v : V → ℝ) : AxiomD2 D (shareRule v : DataRule V A) := by
  intro σ l l' x x' hm hm' hp hx a ha
  have h : (l'.map x').Perm (l.map x) := by
    refine (hp.map x').trans ?_
    rw [List.map_map, show l.map (x' ∘ σ) = l.map x from List.map_congr_left hx]
  have ha' : σ a ∈ l' := hp.mem_iff.2 (List.mem_map.2 ⟨a, ha, rfl⟩)
  rw [actProb_shareRule v hm'.nodup x' ha', actProb_shareRule v hm.nodup x ha, hx a ha,
    h.count_eq]
  unfold dataSum
  rw [List.toFinset_eq_of_perm _ _ h]

/-- **A copy takes nothing from the actions with other data.**

* `V`, `A`: the data and the actions (implicit)
* `D`: the admissible data
* `v`: the weight

The result is `CopyFree`. -/
theorem shareRule_copyFree (D : Set V) (v : V → ℝ) : CopyFree D (shareRule v : DataRule V A) := by
  intro l x a z hm ha hz hxz b hb hab
  have hl : (z :: l).Nodup := List.nodup_cons.2 ⟨hz, hm.nodup⟩
  rw [actProb_shareRule v hl x (List.mem_cons_of_mem _ hb), actProb_shareRule v hm.nodup x hb]
  have h1 : ((z :: l).map x).count (x b) = (l.map x).count (x b) := by
    rw [List.map_cons, List.count_cons_of_ne fun h => hab (h.symm.trans hxz)]
  have h2 : dataSum v (z :: l) x = dataSum v l x := by
    unfold dataSum
    rw [List.map_cons, List.toFinset_cons, Finset.insert_eq_of_mem]
    rw [hxz]
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩)
  rw [h1, h2]

/-- **On a menu without copies this is Luce's rule.**

* `V`, `A`: the data and the actions (implicit)
* `v`: the weight
* `l`, `hl`: a list that names no action twice
* `x`, `hx`: the data; no two actions of the list have the same
* `a`, `ha`: an action of the list

The result is an equation. -/
theorem shareRule_eq_luce (v : V → ℝ) {l : List A} (hl : l.Nodup) {x : A → V}
    (hx : (l.map x).Nodup) {a : A} (ha : a ∈ l) :
    actProb (shareRule v) l x a = actProb (luceRule v) l x a := by
  rw [actProb_shareRule v hl x ha, actProb_luceRule v hl x ha,
    List.count_eq_one_of_mem hx (List.mem_map.2 ⟨a, ha, rfl⟩), Nat.cast_one, one_mul]
  unfold dataSum
  rw [List.sum_toFinset _ hx, List.map_map]
  rfl

end

/-- **The ratios between different actions are fixed.**

* `V`, `A`: the data and the actions (implicit)
* `D`: the admissible data
* `v`: the weight

The result is `RatioOfDifferent`. -/
theorem shareRule_ratio (D : Set V) (v : V → ℝ) :
    RatioOfDifferent D (shareRule v : DataRule V A) := by
  intro l l' x hm hm' hx hx' a b ha hb ha' hb'
  rw [shareRule_eq_luce v hm.nodup hx ha, shareRule_eq_luce v hm.nodup hx hb,
    shareRule_eq_luce v hm'.nodup hx' ha', shareRule_eq_luce v hm'.nodup hx' hb']
  exact luceRule_axiomD4 D v l l' x hm hm' a b ha hb ha' hb'

/-! ### Where it is continuous -/

/-- **The rule is continuous wherever no two actions have the same data.** So it jumps only where
one action becomes a copy of another one.

* `V`, `A`: the data and the actions (implicit)
* `[TopologicalSpace V]`, `[T2Space V]`: it makes sense to say that data are near to each other, and
  different data have different neighbourhoods
* `D`: the admissible data
* `v`, `hv`, `hc`: the weight, positive and continuous on the admissible data
* `l`, `x`, `hm`: a menu with admissible data
* `hx`: no two actions of the menu have the same datum
* `a`, `ha`: an action of the menu

The result is that the probability of `a` is continuous at these data, among admissible data. -/
theorem shareRule_continuous [TopologicalSpace V] [T2Space V] {D : Set V} {v : V → ℝ}
    (hv : ∀ y ∈ D, 0 < v y) (hc : ContinuousOn v D) {l : List A} {x : A → V} (hm : IsMenu D l x)
    (hx : (l.map x).Nodup) {a : A} (ha : a ∈ l) :
    ContinuousWithinAt (fun x : A → V => actProb (shareRule v) l x a) {x | ∀ b ∈ l, x b ∈ D} x := by
  have h1 := luceRule_contData (A := A) hv hc l hm.ne_nil hm.nodup a ha x hm.mem
  have h2 : ∀ᶠ x' in nhds x, ∀ b ∈ l, ∀ c ∈ l, b ≠ c → x' b ≠ x' c := by
    have hf : {b | b ∈ l}.Finite := l.finite_toSet
    refine (Filter.eventually_all_finite hf).2 fun b hb =>
      (Filter.eventually_all_finite hf).2 fun c hc' => ?_
    by_cases hbc : b = c
    · exact Filter.Eventually.of_forall fun _ h => absurd hbc h
    · have h3 : x b ≠ x c := fun h => hbc (List.inj_on_of_nodup_map hx hb hc' h)
      have h4 : IsOpen {y : A → V | y b ≠ y c} :=
        isOpen_ne_fun (continuous_apply b) (continuous_apply c)
      exact (h4.eventually_mem h3).mono fun _ h _ => h
  refine h1.congr_of_eventuallyEq ?_ (shareRule_eq_luce v hm.nodup hx ha)
  refine nhdsWithin_le_nhds (h2.mono fun x' h => ?_)
  refine shareRule_eq_luce v hm.nodup (List.Nodup.map_on (fun b hb c hc' e => ?_) hm.nodup) ha
  by_contra hbc
  exact h b hb c hc' hbc e

/-! ### A rule with both properties -/

/-- **The rule that takes the last action of the list for sure.**

* `V`, `A`: the data and the actions (implicit)
* the arguments: the available actions, and their data, which are not read

The result is the rule; on the empty list it gives nothing. -/
noncomputable def lastRule : DataRule V A := fun l _ => ⟨(l.getLast?.toList).map fun a => (a, 1)⟩

/-- **A rule in which a copy takes nothing from any other action, and which is continuous.** It
reads the places of the actions, and gives most of them no chance.

* `V`, `A`: the data and the actions (implicit)
* `[TopologicalSpace V]`: as in `ContData`
* `D`: the admissible data

The result is `CopyFreeAll` and `ContData` for the rule that takes the last action of the list. -/
theorem lastRule_both [TopologicalSpace V] (D : Set V) :
    CopyFreeAll D (lastRule : DataRule V A) ∧ ContData D (lastRule : DataRule V A) := by
  refine ⟨fun l x a z hm _ _ _ b _ _ => ?_, fun l _ _ a _ => ?_⟩
  swap
  · show ContinuousOn (fun _ : A → V =>
      (⟨(l.getLast?.toList).map fun a => (a, 1)⟩ : FinDist ℝ A).toFinsupp a) _
    exact continuousOn_const
  have h : (z :: l).getLast? = l.getLast? := by
    cases l with
    | nil => exact absurd rfl hm.ne_nil
    | cons c l => exact List.getLast?_cons_cons ..
  unfold actProb lastRule
  rw [h]

end SafeAgents
