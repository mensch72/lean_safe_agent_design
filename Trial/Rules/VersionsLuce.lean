import SafeAgents.Power.DecisionForms

/-!
# Rules that may leave an action out: the best class present, with weights inside it

A decision rule reads a menu of actions with one datum for each, for example its value, and gives
each action a probability. Luce's theorem (`luceForm_iff`) says which rules read neither names nor
places, obey the choice axiom, and give every available action a positive probability: those in
which the probabilities are in proportion to weights of the data. Here the last demand is dropped.

* **`bestClassRule`**: the data are sorted into classes, one above the other (`ClassOrder`). Only
  actions of the best class present are taken, with probabilities in proportion to weights.
* **`bestClassRule_isRuleOn`**: every order of classes with positive weights gives a rule in this
  way.
* **`bestClassRule_pos`**: exactly the actions of the best class present keep a chance.
* **`bestClassRule_axiomD2`**, **`bestClassRule_axiomD4`**: such a rule reads neither names nor
  places, and it obeys the choice axiom.

With at least three actions there are no other rules with these two properties
(`Trial/Rules/VersionsLuceForm.lean`).

Definitions: `ClassOrder`, `topOf`, `bestClassRule`.
-/

namespace SafeAgents

variable {V A : Type}

/-! ### The form -/

/-- **An order of classes of data**: any two data can be compared, and the comparison is transitive.
Two data of which each is at least as good as the other are in one class.

* `V`: the data (implicit)
* `D`: the admissible data
* `up`: `up x y` says that the class of `x` is at least as good as that of `y`

The result is a proposition on the admissible data. -/
structure ClassOrder (D : Set V) (up : V → V → Prop) : Prop where
  /-- any two data can be compared

  * `x`, `y`: two admissible data -/
  total : ∀ x ∈ D, ∀ y ∈ D, up x y ∨ up y x
  /-- the comparison is transitive

  * `x`, `y`, `z`: three admissible data -/
  trans : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, up x y → up y z → up x z

/-- **The available actions of the best class present.**

* `V`, `A`: the data and the actions (implicit)
* `up`: the order of the classes
* `l`: the available actions
* `x`: the datum of each action

The result is a part of the menu. -/
noncomputable def topOf (up : V → V → Prop) (l : List A) (x : A → V) : List A := by
  classical exact l.filter fun a => ∀ b ∈ l, up (x a) (x b)

/-- **The rule that uses only the best class present, with Luce weights inside it.**

* `V`, `A`: the data and the actions (implicit)
* `up`: the order of the classes
* `v`: the weight of each datum

The result is the rule: an action of the best class present gets its weight divided by the sum of
the weights of that class, and every other action gets 0. -/
noncomputable def bestClassRule (up : V → V → Prop) (v : V → ℝ) : DataRule V A := fun l x =>
  luceRule v (topOf up l x) x

/-- Membership in the best class, written out.

* `V`, `A`: the data and the actions (implicit)
* `up`, `l`, `x`, `a`: the order, the menu with its data, and the action (implicit)

The result is an equivalence. -/
theorem mem_topOf {up : V → V → Prop} {l : List A} {x : A → V} {a : A} :
    a ∈ topOf up l x ↔ a ∈ l ∧ ∀ b ∈ l, up (x a) (x b) := by
  classical
  simp [topOf]

/-- The best class names no action twice.

* `V`, `A`: the data and the actions (implicit)
* `up`, `x`: the order and the data
* `l`, `hl`: the menu, which names no action twice (the first implicit)

The result is that this part of the menu names no action twice. -/
theorem topOf_nodup (up : V → V → Prop) (x : A → V) {l : List A} (hl : l.Nodup) :
    (topOf up l x).Nodup := by
  classical
  exact hl.filter _

/-- An action that is not on the list has the probability 0 under a Luce rule.

* `V`, `A`: the data and the actions (implicit)
* `v`, `l`, `x`: the weights, and a list of actions with data
* `a`, `ha`: an action that is not on the list (the first implicit)

The result is an equation. -/
theorem actProb_luceRule_out (v : V → ℝ) (l : List A) (x : A → V) {a : A} (ha : a ∉ l) :
    actProb (luceRule v) l x a = 0 := by
  classical
  show (luceRule v l x).toFinsupp a = 0
  rw [FinDist.toFinsupp_apply]
  exact FinDist.weight_eq_zero_of_not_charges _ a fun h => ha (luceRule_charges h)

/-- The ratio of two probabilities under a Luce rule is the same on two lists, multiplied out.

* `V`, `A`: the data and the actions (implicit)
* `v`, `x`: the weights and the data
* `l`, `l'`, `hl`, `hl'`: two lists that name no action twice (the first two implicit)
* `a`, `b`, `ha`, `hb`, `ha'`, `hb'`: two actions of both lists (the first two implicit)

The result is an equation. -/
theorem luceRule_ratio (v : V → ℝ) (x : A → V) {l l' : List A} (hl : l.Nodup) (hl' : l'.Nodup)
    {a b : A} (ha : a ∈ l) (hb : b ∈ l) (ha' : a ∈ l') (hb' : b ∈ l') :
    actProb (luceRule v) l x a * actProb (luceRule v) l' x b =
      actProb (luceRule v) l x b * actProb (luceRule v) l' x a := by
  rw [actProb_luceRule v hl x ha, actProb_luceRule v hl x hb, actProb_luceRule v hl' x ha',
    actProb_luceRule v hl' x hb']
  ring

/-- **On a menu that is not empty some action is of the best class present.**

* `V`, `A`: the data and the actions (implicit)
* `D`, `up`, `h`: the admissible data, and an order of classes (the first two implicit)
* `x`: the datum of each action
* `l`, `hl`, `hx`: the menu, not empty, with admissible data (the first implicit)

The result is an action of the menu that is at least as good as each of them. -/
theorem exists_top {D : Set V} {up : V → V → Prop} (h : ClassOrder D up) (x : A → V) {l : List A}
    (hl : l ≠ []) (hx : ∀ a ∈ l, x a ∈ D) : ∃ a ∈ l, ∀ b ∈ l, up (x a) (x b) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons c l ih =>
    have hc : x c ∈ D := hx c (by simp)
    have refl : up (x c) (x c) := (h.total _ hc _ hc).elim id id
    rcases eq_or_ne l [] with rfl | hne
    · exact ⟨c, by simp, fun b hb => by rwa [List.mem_singleton.1 hb]⟩
    · obtain ⟨a, ha, hab⟩ := ih hne fun a ha => hx a (List.mem_cons_of_mem _ ha)
      have haD := hx a (List.mem_cons_of_mem _ ha)
      rcases h.total _ haD _ hc with h1 | h1
      · refine ⟨a, List.mem_cons_of_mem _ ha, fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h1
        · exact hab b hb
      · refine ⟨c, by simp, fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact refl
        · exact h.trans _ hc _ haD _ (hx b hb) h1 (hab b hb')

/-- The best class present is not empty.

* `V`, `A`: the data and the actions (implicit)
* `D`, `up`, `h`: the admissible data, and an order of classes (the first two implicit)
* `l`, `x`, `hm`: a menu with admissible data (the first two implicit)

The result is that the list is not empty. -/
theorem topOf_ne_nil {D : Set V} {up : V → V → Prop} (h : ClassOrder D up) {l : List A}
    {x : A → V} (hm : IsMenu D l x) : topOf up l x ≠ [] := by
  obtain ⟨a, ha, hab⟩ := exists_top h x hm.ne_nil hm.mem
  exact List.ne_nil_of_mem (mem_topOf.2 ⟨ha, hab⟩)

/-- The best class present, with its data, is itself a menu.

* `V`, `A`: the data and the actions (implicit)
* `D`, `up`, `h`: the admissible data, and an order of classes (the first two implicit)
* `l`, `x`, `hm`: a menu with admissible data (the first two implicit)

The result is `IsMenu`. -/
theorem topOf_isMenu {D : Set V} {up : V → V → Prop} (h : ClassOrder D up) {l : List A}
    {x : A → V} (hm : IsMenu D l x) : IsMenu D (topOf up l x) x :=
  ⟨topOf_ne_nil h hm, topOf_nodup up x hm.nodup, fun a ha => hm.mem a (mem_topOf.1 ha).1⟩

/-- **Exactly the actions of the best class present keep a chance.**

* `V`, `A`: the data and the actions (implicit)
* `D`, `up`, `h`: the admissible data, and an order of classes (the first two implicit)
* `v`, `hv`: the weights, positive on the admissible data (the first implicit)
* `l`, `x`, `hm`: a menu with admissible data (the first two implicit)
* `a`, `ha`: an action of the menu (the first implicit)

The result is an equivalence. -/
theorem bestClassRule_pos {D : Set V} {up : V → V → Prop} (h : ClassOrder D up) {v : V → ℝ}
    (hv : ∀ y ∈ D, 0 < v y) {l : List A} {x : A → V} (hm : IsMenu D l x) {a : A} (ha : a ∈ l) :
    0 < actProb (bestClassRule up v) l x a ↔ ∀ b ∈ l, up (x a) (x b) := by
  constructor
  · intro h0
    by_contra hne
    exact h0.ne' (actProb_luceRule_out v _ x fun h1 => hne (mem_topOf.1 h1).2)
  · exact fun h1 => luceRule_axiomD3 hv _ x (topOf_isMenu h hm) a (mem_topOf.2 ⟨ha, h1⟩)

/-- **Every order of classes with positive weights gives a rule.**

* `V`, `A`: the data and the actions (`A` explicit)
* `D`, `up`, `h`: the admissible data, and an order of classes (the first two implicit)
* `v`, `hv`: the weights, positive on the admissible data (the first implicit)

The result is that the laws of a rule hold on the admissible data. -/
theorem bestClassRule_isRuleOn {D : Set V} {up : V → V → Prop} (h : ClassOrder D up) {v : V → ℝ}
    (hv : ∀ y ∈ D, 0 < v y) : DataRule.IsRuleOn D (bestClassRule up v : DataRule V A) where
  onList _ _ _ _ hc := (mem_topOf.1 (luceRule_charges hc)).1
  reads l x x' _ hx := by
    classical
    have e : topOf up l x = topOf up l x' := List.filter_congr fun a ha => by
      simp only [decide_eq_decide]
      exact forall₂_congr fun b hb => by rw [hx a ha, hx b hb]
    show luceRule v (topOf up l x) x = luceRule v (topOf up l x') x'
    rw [e]
    exact luceRule_reads v fun a ha => hx a (mem_topOf.1 ha).1
  prob _ _ hm := luceRule_isProb (topOf_ne_nil h hm) fun a ha =>
    hv _ (hm.mem a (mem_topOf.1 ha).1)

/-! ### These rules meet the two demands -/

/-- **Such a rule reads neither names nor places.**

* `V`, `A`: the data and the actions (`A` explicit)
* `D`, `up`, `h`: the admissible data, and an order of classes (the first two implicit)
* `v`: the weights

The result is `AxiomD2`. -/
theorem bestClassRule_axiomD2 {D : Set V} {up : V → V → Prop} (h : ClassOrder D up) (v : V → ℝ) :
    AxiomD2 D (bestClassRule up v : DataRule V A) := by
  classical
  intro σ l l' x x' hm hm' hp hx a ha
  have hin : ∀ b, b ∈ l' ↔ ∃ c ∈ l, σ c = b := fun b => hp.mem_iff.trans List.mem_map
  have top : ∀ c ∈ l, σ c ∈ topOf up l' x' ↔ c ∈ topOf up l x := fun c hc => by
    rw [mem_topOf, mem_topOf]
    constructor
    · exact fun h1 => ⟨hc, fun b hb => by
        rw [← hx c hc, ← hx b hb]
        exact h1.2 _ ((hin _).2 ⟨b, hb, rfl⟩)⟩
    · refine fun h1 => ⟨(hin _).2 ⟨c, hc, rfl⟩, fun b hb => ?_⟩
      obtain ⟨d, hd, rfl⟩ := (hin b).1 hb
      rw [hx c hc, hx d hd]
      exact h1.2 d hd
  by_cases hat : a ∈ topOf up l x
  · refine luceRule_axiomD2 D v σ _ _ x x' (topOf_isMenu h hm) (topOf_isMenu h hm') ?_
      (fun c hc => hx c (mem_topOf.1 hc).1) a hat
    have e : (l.map σ).filter (fun b => ∀ c ∈ l', up (x' b) (x' c)) = (topOf up l x).map σ := by
      rw [List.filter_map]
      refine congrArg (List.map σ) (List.filter_congr fun c hc => ?_)
      have h1 := top c hc
      rw [mem_topOf, mem_topOf] at h1
      simp only [Function.comp, decide_eq_decide]
      exact ⟨fun h2 => (h1.1 ⟨(hin _).2 ⟨c, hc, rfl⟩, h2⟩).2, fun h2 => (h1.2 ⟨hc, h2⟩).2⟩
    exact (hp.filter _).trans (List.Perm.of_eq e)
  · exact (actProb_luceRule_out v _ x' fun h1 => hat ((top a ha).1 h1)).trans
      (actProb_luceRule_out v _ x hat).symm

/-- **Such a rule obeys the choice axiom**: the ratio of the probabilities of two actions is the
same in every menu that contains both, multiplied out.

* `V`, `A`: the data and the actions (`A` explicit)
* `D`, `up`, `h`: the admissible data, and an order of classes (the first two implicit)
* `v`: the weights

The result is `AxiomD4`. -/
theorem bestClassRule_axiomD4 {D : Set V} {up : V → V → Prop} (h : ClassOrder D up) (v : V → ℝ) :
    AxiomD4 D (bestClassRule up v : DataRule V A) := by
  intro l l' x hm hm' a b ha hb ha' hb'
  -- an action below another one of the menu has the probability 0
  have low : ∀ {l : List A} {a b : A}, b ∈ l → ¬ up (x a) (x b) →
      actProb (bestClassRule up v) l x a = 0 := fun hb hn =>
    actProb_luceRule_out v _ x fun h1 => hn ((mem_topOf.1 h1).2 _ hb)
  by_cases hab : up (x a) (x b)
  · by_cases hba : up (x b) (x a)
    · -- one class: both are of the best class present, or neither is
      have both : ∀ {l : List A}, IsMenu D l x → a ∈ l → b ∈ l →
          (a ∈ topOf up l x ↔ b ∈ topOf up l x) := fun hm ha hb => by
        rw [mem_topOf, mem_topOf]
        have hD := hm.mem
        exact ⟨fun h1 => ⟨hb, fun c hc =>
            h.trans _ (hD b hb) _ (hD a ha) _ (hD c hc) hba (h1.2 c hc)⟩,
          fun h1 => ⟨ha, fun c hc =>
            h.trans _ (hD a ha) _ (hD b hb) _ (hD c hc) hab (h1.2 c hc)⟩⟩
      by_cases h1 : a ∈ topOf up l x
      · by_cases h2 : a ∈ topOf up l' x
        · exact luceRule_ratio v x (topOf_nodup up x hm.nodup) (topOf_nodup up x hm'.nodup) h1
            ((both hm ha hb).1 h1) h2 ((both hm' ha' hb').1 h2)
        · have e1 : actProb (bestClassRule up v) l' x a = 0 := actProb_luceRule_out v _ x h2
          have e2 : actProb (bestClassRule up v) l' x b = 0 :=
            actProb_luceRule_out v _ x fun h3 => h2 ((both hm' ha' hb').2 h3)
          rw [e1, e2, mul_zero, mul_zero]
      · have e1 : actProb (bestClassRule up v) l x a = 0 := actProb_luceRule_out v _ x h1
        have e2 : actProb (bestClassRule up v) l x b = 0 :=
          actProb_luceRule_out v _ x fun h3 => h1 ((both hm ha hb).2 h3)
        rw [e1, e2, zero_mul, zero_mul]
    · rw [low ha hba, low ha' hba, mul_zero, zero_mul]
  · rw [low hb hab, low hb' hab, mul_zero, zero_mul]

end SafeAgents
