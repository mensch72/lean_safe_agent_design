import Trial.Rules.VersionsLuce

/-!
# Luce's theorem without the demand that every action keeps a chance

A decision rule reads a menu of actions with one datum for each, for example its value, and gives
each action a probability. Luce's theorem (`luceForm_iff`) says which rules read neither names nor
places, obey the choice axiom, and give every available action a positive probability: those in
which the probabilities are in proportion to weights of the data. Here the last demand is dropped.

* **`bestClass_iff`**: with at least three actions, the rules that read neither names nor places
  (`AxiomD2`) and obey the choice axiom (`AxiomD4`) are exactly those that use only the best class
  of data present, with Luce weights inside it (`bestClassRule`, `Trial/Rules/VersionsLuce.lean`).
* **`bestClass_pair`**: the classes are determined by the rule: a datum is in a class at least as
  good as that of another one if and only if it keeps a chance against it in a menu of two.
* **`bestClass_positive`**: every available action keeps a chance if and only if there is one class.

**The idea.** Let `duel x y` be the probability of the datum `x` against `y` in a menu of two. A
menu of three actions shows that "`x` keeps a chance against `y`" is transitive, and that inside a
class the odds of `x` against `y` are the odds of `x` against a fixed member of the class, divided
by those of `y`. The odds against the fixed member are the weights.

Definition: `duel`.
-/

namespace SafeAgents

variable {V A : Type}

/-! ### Menus of two and of three -/

/-- **The probability of a datum against another one** in the menu of two given actions.

* `V`, `A`: the data and the actions (implicit)
* `R`: the rule
* `e`, `f`: the two actions
* `x`, `y`: the datum of the first and of the second one

The result is the probability of the first one. -/
noncomputable def duel (R : DataRule V A) (e f : A) (x y : V) : ℝ := by
  classical exact actProb R [e, f] (fun c => if c = e then x else y) e

/-- Three data are those of three different actions.

* `V`, `A`: the data and the actions (implicit)
* `hA`: there are three different actions
* `D`: the admissible data (implicit)
* `x`, `y`, `z`, `hx`, `hy`, `hz`: three admissible data (the first three implicit)

The result is three actions with these data, which form a menu. -/
theorem exists_three (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {D : Set V} {x y z : V} (hx : x ∈ D)
    (hy : y ∈ D) (hz : z ∈ D) : ∃ (a b c : A) (X : A → V), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ X a = x ∧
      X b = y ∧ X c = z ∧ IsMenu D [a, b, c] X := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hA
  obtain ⟨X, ea, eb, ec⟩ : ∃ X : A → V, X a = x ∧ X b = y ∧ X c = z :=
    ⟨fun e => if e = a then x else if e = b then y else z, by simp, by simp [hab.symm],
      by simp [hac.symm, hbc.symm]⟩
  exact ⟨a, b, c, X, hab, hac, hbc, ea, eb, ec, by simp, by simp [hab, hac, hbc],
    by simp [ea, eb, ec, hx, hy, hz]⟩

section

variable {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D) (h2 : AxiomD2 D R) {e f : A}
  (hef : e ≠ f)

include h2 hef

/-- **In every menu of two the probabilities are those of the duel.**

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `h2`: the admissible data, and a rule that reads neither names nor places (the first two
  implicit)
* `e`, `f`, `hef`: the two actions of the duel, different (the first two implicit)
* `a`, `b`, `hab`: two different actions (the first two implicit)
* `X`, `ha`, `hb`: their data, admissible (the first implicit)

The result is a pair of equations. -/
theorem duel_eq {a b : A} (hab : a ≠ b) {X : A → V} (ha : X a ∈ D) (hb : X b ∈ D) :
    actProb R [a, b] X a = duel R e f (X a) (X b) ∧
      actProb R [a, b] X b = duel R e f (X b) (X a) := by
  classical
  have key : ∀ {a b : A}, a ≠ b → X a ∈ D → X b ∈ D →
      actProb R [a, b] X a = duel R e f (X a) (X b) := fun {a b} hab ha hb =>
    (h2.pair hef hab (x := fun c => if c = e then X a else X b) (x' := X) (by simpa using ha)
      (by simpa [hef.symm] using hb) (by simp) (by simp [hef.symm])).1
  refine ⟨key hab ha hb, ?_⟩
  rw [← key hab.symm hb ha]
  exact (h2 id [a, b] [b, a] X X (isMenu_pair hab ha hb) (isMenu_pair hab.symm hb ha)
    (by simpa using List.Perm.swap a b []) (fun _ _ => rfl) b (by simp)).symm

include hR

/-- The probabilities of a duel add up to 1.

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `hR`, `h2`: the admissible data, and a rule that reads neither names nor places (the
  first two implicit)
* `e`, `f`, `hef`: the two actions of the duel, different (the first two implicit)
* `x`, `y`, `hx`, `hy`: two admissible data (the first two implicit)

The result is an equation and two inequalities. -/
theorem duel_sum {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    duel R e f x y + duel R e f y x = 1 ∧ 0 ≤ duel R e f x y ∧ 0 ≤ duel R e f y x := by
  classical
  obtain ⟨X, ee, ef⟩ : ∃ X : A → V, X e = x ∧ X f = y :=
    ⟨fun c => if c = e then x else y, by simp, by simp [hef.symm]⟩
  have hm : IsMenu D [e, f] X := isMenu_pair hef (by rwa [ee]) (by rwa [ef])
  obtain ⟨h1, h1'⟩ := duel_eq h2 hef hef (X := X) (by rwa [ee]) (by rwa [ef])
  have hs := hR.sum_actProb hm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
  rw [ee, ef] at h1 h1'
  rw [← h1, ← h1']
  exact ⟨hs, hR.actProb_nonneg hm e, hR.actProb_nonneg hm f⟩

omit hR in
/-- **In every menu the probabilities of two actions stand to each other as in a duel.**

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `h2`: the admissible data, and a rule that reads neither names nor places (the first two
  implicit)
* `e`, `f`, `hef`: the two actions of the duel, different (the first two implicit)
* `h4`: the rule obeys the choice axiom
* `l`, `X`, `hm`: a menu with admissible data (the first two implicit)
* `a`, `b`, `ha`, `hb`, `hab`: two different actions of the menu (the first two implicit)

The result is an equation. -/
theorem duel_ratio (h4 : AxiomD4 D R) {l : List A} {X : A → V} (hm : IsMenu D l X) {a b : A}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    actProb R l X a * duel R e f (X b) (X a) = actProb R l X b * duel R e f (X a) (X b) := by
  have hp := isMenu_pair hab (hm.mem a ha) (hm.mem b hb)
  obtain ⟨h1, h1'⟩ := duel_eq h2 hef hab (hm.mem a ha) (hm.mem b hb)
  rw [← h1, ← h1']
  exact h4 l [a, b] X hm hp a b ha hb (by simp) (by simp)

/-- **What keeps a chance against something that keeps a chance against a third keeps a chance
against the third.**

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `hR`, `h2`: the admissible data, and a rule that reads neither names nor places (the
  first two implicit)
* `e`, `f`, `hef`: the two actions of the duel, different (the first two implicit)
* `hA`, `h4`: there are three different actions; the rule obeys the choice axiom
* `x`, `y`, `z`, `hx`, `hy`, `hz`: three admissible data (the first three implicit)
* `hxy`, `hyz`: the two chances are positive

The result is an inequality. -/
theorem duel_trans (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (h4 : AxiomD4 D R) {x y z : V}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hxy : 0 < duel R e f x y) (hyz : 0 < duel R e f y z) :
    0 < duel R e f x z := by
  obtain ⟨a, b, c, X, hab, hac, hbc, rfl, rfl, rfl, hm⟩ := exists_three hA hx hy hz
  obtain ⟨s1, n1, -⟩ := duel_sum hR h2 hef hx hz
  refine n1.lt_of_ne fun h0 => ?_
  rw [← h0, zero_add] at s1
  have r1 := duel_ratio h2 hef h4 hm (a := a) (b := c) (by simp) (by simp) hac
  have r2 := duel_ratio h2 hef h4 hm (a := a) (b := b) (by simp) (by simp) hab
  have r3 := duel_ratio h2 hef h4 hm (a := b) (b := c) (by simp) (by simp) hbc
  rw [← h0, s1, mul_one, mul_zero] at r1
  rw [r1, zero_mul] at r2
  have e2 := (mul_eq_zero.1 r2.symm).resolve_right hxy.ne'
  rw [e2, zero_mul] at r3
  have e3 := (mul_eq_zero.1 r3.symm).resolve_right hyz.ne'
  have hs := hR.sum_actProb hm
  simp [r1, e2, e3] at hs

/-- **Inside a class the odds against a third member are weights.**

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `hR`, `h2`: the admissible data, and a rule that reads neither names nor places (the
  first two implicit)
* `e`, `f`, `hef`: the two actions of the duel, different (the first two implicit)
* `hA`, `h4`: there are three different actions; the rule obeys the choice axiom
* `x`, `y`, `z`, `hx`, `hy`, `hz`: three admissible data (the first three implicit)
* `hxz`, `hzx`, `hyz`, `hzy`, `hxy`, `hyx`: each keeps a chance against each other one

The result is an equation: the odds of `x` against `y` are the odds of `x` against `z` divided by
those of `y` against `z`. -/
theorem duel_odds (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (h4 : AxiomD4 D R) {x y z : V}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hzx : 0 < duel R e f z x) (hyz : 0 < duel R e f y z)
    (hzy : 0 < duel R e f z y) (hxz : 0 < duel R e f x z) :
    duel R e f x y * (duel R e f y z / duel R e f z y) =
      duel R e f y x * (duel R e f x z / duel R e f z x) := by
  obtain ⟨a, b, c, X, hab, hac, hbc, rfl, rfl, rfl, hm⟩ := exists_three hA hx hy hz
  have r1 := duel_ratio h2 hef h4 hm (a := a) (b := c) (by simp) (by simp) hac
  have r2 := duel_ratio h2 hef h4 hm (a := a) (b := b) (by simp) (by simp) hab
  have r3 := duel_ratio h2 hef h4 hm (a := b) (b := c) (by simp) (by simp) hbc
  -- the third action has a positive probability
  have hc : actProb R [a, b, c] X c ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at r1 r3
    have e1 := (mul_eq_zero.1 r1).resolve_right hzx.ne'
    have e2 := (mul_eq_zero.1 r3).resolve_right hzy.ne'
    have hs := hR.sum_actProb hm
    simp [h0, e1, e2] at hs
  have q1 : duel R e f (X a) (X c) / duel R e f (X c) (X a) =
      actProb R [a, b, c] X a / actProb R [a, b, c] X c :=
    (div_eq_div_iff hzx.ne' hc).2 (by linarith)
  have q2 : duel R e f (X b) (X c) / duel R e f (X c) (X b) =
      actProb R [a, b, c] X b / actProb R [a, b, c] X c :=
    (div_eq_div_iff hzy.ne' hc).2 (by linarith)
  rw [q1, q2, ← mul_div_assoc, ← mul_div_assoc]
  exact congrArg (· / _) (by linarith)

end

/-! ### The theorem -/

/-- A sum over the part of a list outside of which the numbers are 0.

* `A`: the points (implicit)
* `q`, `[DecidablePred q]`: which points belong to the part (the first implicit)
* `p`: the numbers (implicit)
* `l`, `h`: the list; the numbers are 0 outside of the part (the first implicit)

The result is an equation. -/
theorem sum_part {q : A → Prop} [DecidablePred q] {p : A → ℝ} {l : List A}
    (h : ∀ a ∈ l, ¬ q a → p a = 0) : ((l.filter fun a => q a).map p).sum = (l.map p).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases ha : q a
    · rw [List.filter_cons_of_pos (by simpa using ha), List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, ih']
    · rw [List.filter_cons_of_neg (by simpa using ha), List.map_cons, List.sum_cons, ih',
        h a (by simp) ha, zero_add]

/-- **The two axioms give the form**, for at least three actions.

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `hR`: the admissible data, and a rule (the first two implicit)
* `hA`: there are three different actions
* `h2`, `h4`: the rule reads neither names nor places, and it obeys the choice axiom

The result is an order of classes and positive weights that give the rule. -/
theorem bestClass_of_axioms {D : Set V} {R : DataRule V A}
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (hR : R.IsRuleOn D) (h2 : AxiomD2 D R)
    (h4 : AxiomD4 D R) : ∃ (up : V → V → Prop) (v : V → ℝ), ClassOrder D up ∧
      (∀ y ∈ D, 0 < v y) ∧ SameOn D R (bestClassRule up v) := by
  classical
  obtain ⟨e, f, -, hef, -, -⟩ := id hA
  obtain ⟨up, hup⟩ : ∃ up : V → V → Prop, ∀ x y, up x y ↔ 0 < duel R e f x y :=
    ⟨fun x y => 0 < duel R e f x y, fun _ _ => Iff.rfl⟩
  have ho : ClassOrder D up :=
    { total := fun x hx y hy => by
        obtain ⟨h1, h3, h5⟩ := duel_sum hR h2 hef hx hy
        rw [hup, hup]
        by_contra hne
        push Not at hne
        linarith [hne.1, hne.2]
      trans := fun x hx y hy z hz h1 h3 => (hup _ _).2
        (duel_trans hR h2 hef hA h4 hx hy hz ((hup _ _).1 h1) ((hup _ _).1 h3)) }
  -- a fixed member of each class
  obtain ⟨c, hc, hcc⟩ : ∃ c : V → V, (∀ x ∈ D, c x ∈ D ∧ up x (c x) ∧ up (c x) x) ∧
      ∀ x ∈ D, ∀ y ∈ D, up x y → up y x → c x = c y := by
    let cl : V → Set V := fun x => {y | y ∈ D ∧ up x y ∧ up y x}
    have hne : ∀ x ∈ D, (cl x).Nonempty := fun x hx =>
      have := (ho.total x hx x hx).elim id id
      ⟨x, hx, this, this⟩
    let g : Set V → V → V := fun s x => if h : s.Nonempty then h.some else x
    have hg : ∀ x ∈ D, ∀ d, g (cl x) d ∈ cl x := fun x hx d => by
      show (if h : (cl x).Nonempty then h.some else d) ∈ cl x
      rw [dite_eq_left (hne x hx)]
      exact (hne x hx).some_mem
    have hgd : ∀ x ∈ D, ∀ d d', g (cl x) d = g (cl x) d' := fun x hx d d' => by
      show (if h : (cl x).Nonempty then h.some else d) = if h : (cl x).Nonempty then h.some else d'
      rw [dite_eq_left (hne x hx), dite_eq_left (hne x hx)]
    refine ⟨fun x => g (cl x) x, fun x hx => hg x hx x, fun x hx y hy h1 h3 => ?_⟩
    have hs : cl x = cl y := Set.ext fun z =>
      ⟨fun h => ⟨h.1, ho.trans _ hy _ hx _ h.1 h3 h.2.1, ho.trans _ h.1 _ hx _ hy h.2.2 h1⟩,
        fun h => ⟨h.1, ho.trans _ hx _ hy _ h.1 h1 h.2.1, ho.trans _ h.1 _ hy _ hx h.2.2 h3⟩⟩
    show g (cl x) x = g (cl y) y
    rw [hs]
    exact hgd y hy x y
  refine ⟨up, fun x => duel R e f x (c x) / duel R e f (c x) x, ho, fun y hy =>
    div_pos ((hup _ _).1 (hc y hy).2.1) ((hup _ _).1 (hc y hy).2.2), fun l X hm a ha => ?_⟩
  -- an action below another one of the menu has the probability 0
  have low : ∀ b ∈ l, ¬ (∀ d ∈ l, up (X b) (X d)) → actProb R l X b = 0 := fun b hb hn => by
    push Not at hn
    obtain ⟨d, hd, hbd⟩ := hn
    obtain ⟨s1, n1, -⟩ := duel_sum hR h2 hef (hm.mem b hb) (hm.mem d hd)
    have h0 : duel R e f (X b) (X d) = 0 := le_antisymm (not_lt.1 fun h => hbd ((hup _ _).2 h)) n1
    have hne : b ≠ d := fun h => by
      rw [h] at hbd
      exact hbd ((ho.total _ (hm.mem d hd) _ (hm.mem d hd)).elim id id)
    have r := duel_ratio h2 hef h4 hm hb hd hne
    rw [h0, zero_add] at s1
    rwa [h0, s1, mul_one, mul_zero] at r
  by_cases hat : a ∈ topOf up l X
  · show _ = actProb (luceRule _) (topOf up l X) X a
    rw [actProb_luceRule _ (topOf_nodup up X hm.nodup) X hat]
    refine eq_div_sum_of_ratio (p := actProb R l X)
      (w := fun b => duel R e f (X b) (c (X b)) / duel R e f (c (X b)) (X b)) (fun b hb => ?_)
      ((sum_part low).trans (hR.sum_actProb hm)) (fun b hb d hd => ?_) hat
    · have := hc _ (hm.mem b (mem_topOf.1 hb).1)
      exact div_pos ((hup _ _).1 this.2.1) ((hup _ _).1 this.2.2)
    · by_cases hbd : b = d
      · rw [hbd]
      · have hbl := (mem_topOf.1 hb).1
        have hdl := (mem_topOf.1 hd).1
        have hbD := hm.mem b hbl
        have hdD := hm.mem d hdl
        have h1 := (mem_topOf.1 hb).2 d hdl
        have h3 := (mem_topOf.1 hd).2 b hbl
        have r := duel_ratio h2 hef h4 hm hbl hdl hbd
        obtain ⟨cD, c1, c3⟩ := hc _ hbD
        rw [← hcc _ hbD _ hdD h1 h3]
        have o := duel_odds hR h2 hef hA h4 hbD hdD cD ((hup _ _).1 c3)
          ((hup _ _).1 (ho.trans _ hdD _ hbD _ cD h3 c1))
          ((hup _ _).1 (ho.trans _ cD _ hbD _ hdD c3 h1)) ((hup _ _).1 c1)
        refine mul_right_cancel₀ ((hup _ _).1 h1).ne' ?_
        calc _ = actProb R l X b * (duel R e f (X b) (X d) *
              (duel R e f (X d) (c (X b)) / duel R e f (c (X b)) (X d))) := by ring
          _ = _ := by rw [o, ← mul_assoc, r]; ring
  · rw [low a ha fun h => hat (mem_topOf.2 ⟨ha, h⟩)]
    exact (actProb_luceRule_out _ _ X hat).symm

/-- **Luce's theorem without the demand that every action keeps a chance**: with at least three
actions, the rules that read neither names nor places and obey the choice axiom are exactly those
that use only the best class of data present, with Luce weights inside it.

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `hR`: the admissible data, and a rule (the first two implicit)
* `hA`: there are three different actions

The result is an equivalence. -/
theorem bestClass_iff {D : Set V} {R : DataRule V A} (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    (hR : R.IsRuleOn D) : (AxiomD2 D R ∧ AxiomD4 D R) ↔
      ∃ (up : V → V → Prop) (v : V → ℝ), ClassOrder D up ∧ (∀ y ∈ D, 0 < v y) ∧
        SameOn D R (bestClassRule up v) :=
  ⟨fun h => bestClass_of_axioms hA hR h.1 h.2, fun ⟨_, v, ho, _, hs⟩ =>
    ⟨hs.symm.axiomD2 (bestClassRule_axiomD2 ho v), hs.symm.axiomD4 (bestClassRule_axiomD4 ho v)⟩⟩

/-- **The classes are determined by the rule**: a datum is in a class at least as good as that of
another one if and only if it keeps a chance against it in a menu of two.

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`: the admissible data, and a rule (implicit)
* `up`, `v`, `ho`, `hv`, `hs`: an order of classes and positive weights that give the rule (the
  first two implicit)
* `a`, `b`, `hab`: two different actions (the first two implicit)
* `X`, `ha`, `hb`: their data, admissible (the first implicit)

The result is an equivalence. -/
theorem bestClass_pair {D : Set V} {R : DataRule V A} {up : V → V → Prop} {v : V → ℝ}
    (ho : ClassOrder D up) (hv : ∀ y ∈ D, 0 < v y) (hs : SameOn D R (bestClassRule up v)) {a b : A}
    (hab : a ≠ b) {X : A → V} (ha : X a ∈ D) (hb : X b ∈ D) :
    0 < actProb R [a, b] X a ↔ up (X a) (X b) := by
  have hm := isMenu_pair hab ha hb
  rw [hs _ X hm a (by simp), bestClassRule_pos ho hv hm (by simp)]
  refine ⟨fun h => h b (by simp), fun h c hc => ?_⟩
  rcases List.mem_pair.1 hc with rfl | rfl
  · exact (ho.total _ ha _ ha).elim id id
  · exact h

/-- **Every available action keeps a chance if and only if all data are in one class.**

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`: the admissible data, and a rule (implicit)
* `up`, `v`, `ho`, `hv`, `hs`: an order of classes and positive weights that give the rule (the
  first two implicit)
* `a`, `b`, `hab`: two different actions (the first two implicit)

The result is an equivalence. With `bestClass_iff` it gives back Luce's theorem. -/
theorem bestClass_positive {D : Set V} {R : DataRule V A} {up : V → V → Prop} {v : V → ℝ}
    (ho : ClassOrder D up) (hv : ∀ y ∈ D, 0 < v y) (hs : SameOn D R (bestClassRule up v)) {a b : A}
    (hab : a ≠ b) : AxiomD3 D R ↔ ∀ x ∈ D, ∀ y ∈ D, up x y := by
  classical
  constructor
  · intro h3 x hx y hy
    obtain ⟨X, rfl, rfl⟩ : ∃ X : A → V, X a = x ∧ X b = y :=
      ⟨fun c => if c = a then x else y, by simp, by simp [hab.symm]⟩
    exact (bestClass_pair ho hv hs hab hx hy).1 (h3 _ X (isMenu_pair hab hx hy) a (by simp))
  · intro h l X hm a ha
    rw [hs l X hm a ha, bestClassRule_pos ho hv hm ha]
    exact fun b hb => h _ (hm.mem a ha) _ (hm.mem b hb)

end SafeAgents
