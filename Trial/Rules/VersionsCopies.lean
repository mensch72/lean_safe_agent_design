import SafeAgents.Power.DecisionForms
import SafeAgents.Rules.ConstrainedAxioms
import SafeAgents.Rules.SeveralForm

/-!
# A copy of an action takes nothing from the others

In the rules of this project the ratio of the probabilities of two actions does not change if other
actions are added. So if an action is listed twice, under two names, the two get more probability
together than the one had, and the other actions get less. Another version asks that a copy takes
nothing from the others. Then the two copies share one probability, and the ratio to a third action
changes. This file says what this version excludes.

* **`CopyFree`**: if a copy of an action is added, every action with other data keeps its
  probability. **`ContData`**: the probabilities depend continuously on the data.
* **`copies_excl`**: with at least three actions these two exclude each other, if every action keeps
  a chance, or if the names of the actions do not matter. The reason lies at a menu of three equal
  actions: there a copy would have to get the probability 0 (`copy_gets_nothing`). Nothing needs to
  be asked about ratios.
* **`severalRule_not_copyFree`**: so the rule with several limits is not of this kind, whatever its
  numbers are, as it is continuous (`luceRule_contData`).
* **`CopyFreeAll`** asks that also further copies keep their probability. No rule with one of the
  two properties does this, continuous or not (`copiesAll_excl`). The axiom (K14) of
  `SafeAgents/Rules/ConstrainedAxioms.lean` is of this kind (`axiomK14_excl`).

The rule in which copies share one probability is in `Trial/Rules/VersionsCopiesShare.lean`.
-/

namespace SafeAgents

variable {V A : Type}

/-! ### The properties -/

/-- **A copy of an action takes nothing from the actions with other data.** If the menu gets a
further action `z` with the datum of an available action `a`, then every available action with
another datum keeps its probability.

* `V`, `A`: the data and the actions (implicit)
* `D`: the admissible data
* `R`: the rule

The result is that proposition. -/
def CopyFree (D : Set V) (R : DataRule V A) : Prop :=
  ∀ l x a z, IsMenu D l x → a ∈ l → z ∉ l → x z = x a → ∀ b ∈ l, x b ≠ x a →
    actProb R (z :: l) x b = actProb R l x b

/-- **A copy of an action takes nothing from any other action**, not even from further copies.

* `V`, `A`: the data and the actions (implicit)
* `D`: the admissible data
* `R`: the rule

The result is that proposition: every available action except `a` keeps its probability. -/
def CopyFreeAll (D : Set V) (R : DataRule V A) : Prop :=
  ∀ l x a z, IsMenu D l x → a ∈ l → z ∉ l → x z = x a → ∀ b ∈ l, b ≠ a →
    actProb R (z :: l) x b = actProb R l x b

/-- **The probabilities depend continuously on the data**, for a fixed list of actions.

* `V`, `A`: the data and the actions (implicit)
* `[TopologicalSpace V]`: it makes sense to say that data are near to each other
* `D`: the admissible data
* `R`: the rule

The result is a proposition on every list that is not empty and names no action twice. -/
def ContData [TopologicalSpace V] (D : Set V) (R : DataRule V A) : Prop :=
  ∀ l : List A, l ≠ [] → l.Nodup → ∀ a ∈ l,
    ContinuousOn (fun x : A → V => actProb R l x a) {x | ∀ b ∈ l, x b ∈ D}

/-! ### Three equal actions -/

/-- **At a menu of equal actions, each of the others keeps its probability**, if a copy takes
nothing from actions with other data and the probabilities are continuous: the data of an action can
be changed a little, so that it is no copy any more.

* `V`, `A`: the data and the actions (implicit)
* `[TopologicalSpace V]`: as in `ContData`
* `D`, `R`, `hf`, `hc`: the admissible data, the rule and the two properties
* `x₀`, `h0`, `hx`: an admissible datum with others as near to it as one likes
* `l`, `hl`: a menu that names no action twice
* `a`, `b`, `ha`, `hb`, `hab`: two different actions of the menu
* `z`, `hz`: an action that is not in it

The result: if all actions have the datum `x₀`, then `b` keeps its probability when `z` is added. -/
theorem copy_limit [TopologicalSpace V] {D : Set V} {R : DataRule V A} (hf : CopyFree D R)
    (hc : ContData D R) {x₀ : V} (h0 : x₀ ∈ D) (hx : x₀ ∈ closure (D \ {x₀})) {l : List A}
    (hl : l.Nodup) {a b z : A} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (hz : z ∉ l) :
    actProb R (z :: l) (fun _ => x₀) b = actProb R l (fun _ => x₀) b := by
  classical
  have hzb : z ≠ b := fun e => hz (e ▸ hb)
  -- the action `b` gets the datum `t`, all others keep `x₀`
  let X : V → A → V := fun t => Function.update (fun _ => x₀) b t
  have hX : Continuous X := continuous_const.update b continuous_id
  have hD : ∀ t ∈ D, ∀ c, X t c ∈ D := fun t ht c => by
    by_cases h : c = b
    · rw [h]
      show Function.update (fun _ : A => x₀) b t b ∈ D
      rwa [Function.update_self]
    · show Function.update (fun _ : A => x₀) b t c ∈ D
      rwa [Function.update_of_ne h]
  have hl' : (z :: l).Nodup := List.nodup_cons.2 ⟨hz, hl⟩
  have c1 : ContinuousOn (fun t => actProb R (z :: l) (X t) b) D :=
    (hc _ (List.cons_ne_nil _ _) hl' b (List.mem_cons_of_mem _ hb)).comp hX.continuousOn
      fun t ht c _ => hD t ht c
  have c2 : ContinuousOn (fun t => actProb R l (X t) b) D :=
    (hc _ (List.ne_nil_of_mem hb) hl b hb).comp hX.continuousOn fun t ht c _ => hD t ht c
  have e : Set.EqOn (fun t => actProb R (z :: l) (X t) b) (fun t => actProb R l (X t) b)
      (D \ {x₀}) := fun t ht => by
    have e1 : X t b = t := Function.update_self _ _ _
    have e2 : ∀ c, c ≠ b → X t c = x₀ := fun c h => Function.update_of_ne h _ _
    refine hf l (X t) a z ⟨List.ne_nil_of_mem hb, hl, fun c _ => hD t ht.1 c⟩ ha hz ?_ b hb ?_
    · rw [e2 z hzb, e2 a hab]
    · rw [e1, e2 a hab]
      exact ht.2
  have h := e.of_subset_closure c1 c2 Set.sdiff_subset (fun t ht => by
    by_cases h : t = x₀
    · rw [h]
      exact hx
    · exact subset_closure ⟨ht, h⟩) h0
  have e0 : X x₀ = fun _ => x₀ := Function.update_eq_self b _
  simpa only [e0] using h

/-- If both others keep their probability, a third action gets nothing.

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `hR`: the admissible data and a rule on them
* `x₀`, `h0`: an admissible datum
* `a`, `b`, `z`, `hab`, `haz`, `hbz`: three different actions
* `ha`, `hb`: both `a` and `b` keep their probability if `z` is added, where all three have the
  datum `x₀`

The result is that `z` has the probability 0 there. -/
theorem third_gets_nothing {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D) {x₀ : V} (h0 : x₀ ∈ D)
    {a b z : A} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (ha : actProb R [z, a, b] (fun _ => x₀) a = actProb R [a, b] (fun _ => x₀) a)
    (hb : actProb R [z, a, b] (fun _ => x₀) b = actProb R [a, b] (fun _ => x₀) b) :
    actProb R [z, a, b] (fun _ => x₀) z = 0 := by
  have h2 := hR.sum_actProb (l := [a, b]) (x := fun _ => x₀)
    ⟨List.cons_ne_nil _ _, by simp [hab], fun _ _ => h0⟩
  have h3 := hR.sum_actProb (l := [z, a, b]) (x := fun _ => x₀)
    ⟨List.cons_ne_nil _ _, by simp [hab, haz.symm, hbz.symm], fun _ _ => h0⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2 h3
  linarith

/-- **A copy would have to get nothing**: where three actions have the same datum, the third one has
the probability 0, if a copy takes nothing from actions with other data and the probabilities are
continuous.

* `V`, `A`: the data and the actions (implicit)
* `[TopologicalSpace V]`: as in `ContData`
* `D`, `R`, `hR`, `hf`, `hc`: the admissible data, a rule on them and the two properties
* `x₀`, `h0`, `hx`: an admissible datum with others as near to it as one likes
* `a`, `b`, `z`, `hab`, `haz`, `hbz`: three different actions

The result is an equation. -/
theorem copy_gets_nothing [TopologicalSpace V] {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D)
    (hf : CopyFree D R) (hc : ContData D R) {x₀ : V} (h0 : x₀ ∈ D) (hx : x₀ ∈ closure (D \ {x₀}))
    {a b z : A} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    actProb R [z, a, b] (fun _ => x₀) z = 0 := by
  have hl : [a, b].Nodup := by simp [hab]
  have hz : z ∉ [a, b] := by simp [haz.symm, hbz.symm]
  exact third_gets_nothing hR h0 hab haz hbz
    (copy_limit hf hc h0 hx hl (by simp : b ∈ [a, b]) (by simp) hab.symm hz)
    (copy_limit hf hc h0 hx hl (by simp : a ∈ [a, b]) (by simp) hab hz)

/-- **Where the names do not matter, copies are equally probable.**

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `h2`: the admissible data, and a rule for which names and places do not matter
* `l`, `x`, `hl`: a menu with admissible data
* `c`, `d`, `hc`, `hd`, `hcd`: two actions of the menu with the same datum

The result is an equation. -/
theorem equal_of_copy {D : Set V} {R : DataRule V A} (h2 : AxiomD2 D R) {l : List A} {x : A → V}
    (hl : IsMenu D l x) {c d : A} (hc : c ∈ l) (hd : d ∈ l) (hcd : x c = x d) :
    actProb R l x d = actProb R l x c := by
  classical
  -- exchanging the two names changes neither the menu nor the data
  have hs : ∀ y, (Equiv.swap c d y ∈ l ↔ y ∈ l) ∧ x (Equiv.swap c d y) = x y := fun y => by
    by_cases h1 : y = c
    · rw [h1, Equiv.swap_apply_left]
      exact ⟨iff_of_true hd hc, hcd.symm⟩
    · by_cases h3 : y = d
      · rw [h3, Equiv.swap_apply_right]
        exact ⟨iff_of_true hc hd, hcd⟩
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h3]
        exact ⟨Iff.rfl, rfl⟩
  have hp : l.Perm (l.map (Equiv.swap c d)) := by
    refine (List.perm_ext_iff_of_nodup hl.nodup
      (hl.nodup.map (Equiv.swap c d).injective)).2 fun y => ?_
    rw [List.mem_map]
    exact ⟨fun hy => ⟨Equiv.swap c d y, (hs y).1.2 hy, Equiv.swap_apply_self c d y⟩, by
      rintro ⟨w, hw, rfl⟩
      exact (hs w).1.2 hw⟩
  have h := h2 (Equiv.swap c d) l l x x hl hl hp (fun y _ => (hs y).2) c hc
  rwa [Equiv.swap_apply_left] at h

/-- A third equal action has a positive probability, if every action keeps a chance or if names do
not matter.

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `hR`: the admissible data and a rule on them
* `h`: every available action has a positive probability, or names and places do not matter
* `x₀`, `h0`: an admissible datum
* `a`, `b`, `z`, `hab`, `haz`, `hbz`: three different actions

The result is that `z` does not have the probability 0 where all three have the datum `x₀`. -/
theorem third_gets_something {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D)
    (h : AxiomD3 D R ∨ AxiomD2 D R) {x₀ : V} (h0 : x₀ ∈ D) {a b z : A} (hab : a ≠ b) (haz : a ≠ z)
    (hbz : b ≠ z) : actProb R [z, a, b] (fun _ => x₀) z ≠ 0 := by
  have hm : IsMenu D [z, a, b] fun _ => x₀ :=
    ⟨List.cons_ne_nil _ _, by simp [hab, haz.symm, hbz.symm], fun _ _ => h0⟩
  rcases h with h | h
  · exact (h _ _ hm z List.mem_cons_self).ne'
  · intro h1
    have h3 := hR.sum_actProb hm
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h3
    rw [equal_of_copy h hm (by simp : z ∈ [z, a, b]) (by simp : a ∈ [z, a, b]) rfl,
      equal_of_copy h hm (by simp : z ∈ [z, a, b]) (by simp : b ∈ [z, a, b]) rfl, h1] at h3
    norm_num at h3

/-! ### What excludes what -/

/-- **‘A copy takes nothing from the others’ and continuity exclude each other**, with at least
three actions, if every available action keeps a chance or if the names of the actions do not
matter.

* `V`, `A`: the data and the actions (implicit)
* `[TopologicalSpace V]`: as in `ContData`
* `D`, `R`, `hR`: the admissible data and a rule on them
* `hA`: there are three different actions
* `x₀`, `h0`, `hx`: an admissible datum with others as near to it as one likes
* `h`: every available action has a positive probability, or names and places do not matter

The result is that the rule does not have both properties. -/
theorem copies_excl [TopologicalSpace V] {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D)
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {x₀ : V} (h0 : x₀ ∈ D)
    (hx : x₀ ∈ closure (D \ {x₀})) (h : AxiomD3 D R ∨ AxiomD2 D R) :
    ¬ (CopyFree D R ∧ ContData D R) := by
  rintro ⟨hf, hc⟩
  obtain ⟨a, b, z, hab, haz, hbz⟩ := hA
  exact third_gets_something hR h h0 hab haz hbz (copy_gets_nothing hR hf hc h0 hx hab haz hbz)

/-- **No rule keeps the probability of further copies**, continuous or not, if there are three
actions and every available one keeps a chance, or names do not matter.

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `hR`: the admissible data and a rule on them
* `hA`: there are three different actions
* `x₀`, `h0`: an admissible datum
* `h`: every available action has a positive probability, or names and places do not matter

The result is that `CopyFreeAll` fails: at a menu of three equal actions each of them would have to
get what it had without the third one. -/
theorem copiesAll_excl {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D)
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {x₀ : V} (h0 : x₀ ∈ D)
    (h : AxiomD3 D R ∨ AxiomD2 D R) : ¬ CopyFreeAll D R := by
  intro hf
  obtain ⟨a, b, z, hab, haz, hbz⟩ := hA
  have hm : IsMenu D [a, b] fun _ => x₀ :=
    ⟨List.cons_ne_nil _ _, by simp [hab], fun _ _ => h0⟩
  have hz : z ∉ [a, b] := by simp [haz.symm, hbz.symm]
  exact third_gets_something hR h h0 hab haz hbz (third_gets_nothing hR h0 hab haz hbz
    (hf _ _ b z hm (by simp) hz rfl a (by simp) hab)
    (hf _ _ a z hm (by simp) hz rfl b (by simp) hab.symm))

/-! ### The rule with several limits -/

/-- **A Luce rule with a continuous weight is continuous in the data.**

* `V`, `A`: the data and the actions (implicit)
* `[TopologicalSpace V]`: as in `ContData`
* `D`: the admissible data
* `v`, `hv`, `hc`: the weight of a datum; it is positive and continuous on the admissible data

The result is `ContData` for the rule. -/
theorem luceRule_contData [TopologicalSpace V] {D : Set V} {v : V → ℝ} (hv : ∀ y ∈ D, 0 < v y)
    (hc : ContinuousOn v D) : ContData D (luceRule v : DataRule V A) := by
  intro l h0 hl a ha
  let S : Set (A → V) := {x | ∀ b ∈ l, x b ∈ D}
  have h1 : ∀ b ∈ l, ContinuousOn (fun x : A → V => v (x b)) S := fun b hb =>
    hc.comp (continuous_apply b).continuousOn fun x hx => hx b hb
  have h2 : ∀ m : List A, (∀ b ∈ m, b ∈ l) →
      ContinuousOn (fun x : A → V => (m.map fun b => v (x b)).sum) S := fun m => by
    induction m with
    | nil => exact fun _ => continuousOn_const
    | cons b m ih =>
      intro hm
      simp only [List.map_cons, List.sum_cons]
      exact (h1 b (hm b List.mem_cons_self)).add
        (ih fun c hc' => hm c (List.mem_cons_of_mem _ hc'))
  have h3 : ContinuousOn (fun x : A → V => v (x a) / (l.map fun b => v (x b)).sum) S :=
    (h1 a ha).div (h2 l fun _ h => h) fun x hx =>
      (sum_map_pos_of_pos h0 fun b hb => hv _ (hx b hb)).ne'
  exact h3.congr fun x _ => actProb_luceRule v hl x ha

namespace Constrained

/-- **The rule with several limits does not let copies count for nothing**, whatever its numbers
are: with three actions, a copy of an action takes probability from others at some menu.

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`: finitely many constraints
* `t`: the targets
* `α`, `b`, `c`: the numbers of the rule, of any sign
* `hA`: there are three different actions

The result is that `CopyFree` fails. -/
theorem severalRule_not_copyFree {I : Type} [Fintype I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ)
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) :
    ¬ CopyFree Set.univ (severalRule t α b c : DataRule (ManyData I) A) := by
  have hpos : ∀ y ∈ (Set.univ : Set (ManyData I)), 0 < severalWeight t α b c y := fun _ _ =>
    Real.exp_pos _
  have hcont : Continuous (severalWeight t α b c) := by
    unfold severalWeight
    fun_prop
  have : (nhdsWithin (0 : ManyData I) {(0 : ManyData I)}ᶜ).NeBot :=
    Module.punctured_nhds_neBot ℝ (ManyData I) 0
  intro h
  refine copies_excl (luceRule_isRuleOn hpos) hA (x₀ := (0 : ManyData I)) (Set.mem_univ _) ?_
    (Or.inl fun l x hm a ha => ?_) ⟨h, luceRule_contData hpos hcont.continuousOn⟩
  · rw [← Set.compl_eq_univ_sdiff, closure_compl_singleton]
    exact Set.mem_univ _
  · rw [actProb_luceRule _ hm.nodup x ha]
    exact div_pos (Real.exp_pos _)
      (sum_map_pos_of_pos hm.ne_nil fun b _ => hpos _ (Set.mem_univ _))

/-- **(K14) holds for no rule that gives every available action a chance**, if there are three
actions. The axiom also speaks of further copies: where three actions have the same data, each of
them would have to keep what it had without the third one.

* `A`: the actions (implicit)
* `T`: a rule at a choice point
* `h1`: at every choice point the rule allows at least one law
* `hp`: whatever it allows is a law on the menu that gives every available action a chance
* `hA`: there are three different actions

The result is that (K14) fails. -/
theorem axiomK14_excl {T : RuleAt A} (h1 : AxiomK1 T)
    (hp : ∀ c : ChoicePoint A, c.Ok → ∀ r p, T c r p →
      p ∈ lawsOn c.menu ∧ ∀ a ∈ c.menu, 0 < p a)
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) : ¬ AxiomK14 T := by
  intro h
  obtain ⟨a, b, z, hab, haz, hbz⟩ := hA
  let c : ChoicePoint A :=
    { menu := [a, b], after := fun _ => 0, assist := fun _ => 0, present := fun _ => 0, level := 0 }
  have hc : c.Ok := ⟨List.cons_ne_nil _ _, by simp [c, hab], continuousOn_const⟩
  have hc' : ({ c with menu := z :: c.menu } : ChoicePoint A).Ok :=
    ⟨List.cons_ne_nil _ _, by simp [c, hab, haz.symm, hbz.symm], continuousOn_const⟩
  have hz : z ∉ c.menu := by simp [c, haz.symm, hbz.symm]
  obtain ⟨r, p, hT⟩ := h1 c hc
  obtain ⟨r', p', hT'⟩ := h1 _ hc'
  have ha := h c hc b (by simp [c]) z hz hc' rfl rfl (fun _ _ _ _ => rfl) r p r' p' hT hT' a
    (by simp [c]) hab
  have hb := h c hc a (by simp [c]) z hz hc' rfl rfl (fun _ _ _ _ => rfl) r p r' p' hT hT' b
    (by simp [c]) hab.symm
  have s2 : p a + (p b + 0) = 1 := (hp c hc r p hT).1.2.2
  have s3 : p' z + (p' a + (p' b + 0)) = 1 := (hp _ hc' r' p' hT').1.2.2
  have h0 := (hp _ hc' r' p' hT').2 z List.mem_cons_self
  linarith

end Constrained

end SafeAgents
