import Trial.Power.DecisionNamesForms
import Trial.Rules.VersionsLuceForm

/-!
# The rules on laws of long-term power, if actions may have probability 0

`certRule_iff` (`Trial/Power/CertEquivRule.lean`) says which rules read each law of long-term power
through a certainty equivalent and give every action at hand a positive probability, under Luce's
axiom, a common shift, and order: `π(a) ∝ 2^(β m_λ(a))` with `β ≥ 0`. Here the demand of a positive
probability is dropped.

* **`certRule_closed_iff`**: with at least three actions there is one further kind of rule: take an
  action with the greatest certainty equivalent, with equal chances among the best ones
  (`greatestRule`).
* **`sureForm_closed_iff`**: the same for rules that read a number for each action.
* **`leastRule_same`**: on costs the rule that takes a least cost, with equal chances, is the case
  of `bestClass_iff` (`Trial/Rules/VersionsLuceForm.lean`) in which every cost is a class of its own.

**The idea.** By `bestClass_iff` the data are ordered in classes, and only the best class that is
present is used. A value is in a class at least as good as every lower one. If some value `x` shares
its class with a higher one, `x + d`, then by the common shift every value `x + n d` does, so there
is one class only, and every action keeps a chance.

New definition: `greatestRule`.
-/

namespace SafeAgents

open Set

variable {A : Type}

/-- **Take an action with the greatest value, with equal chances among the best ones.**

* `A`: the actions (implicit)

The result is a rule on numbers. -/
noncomputable def greatestRule : DataRule ℝ A := bestClassRule (fun x y => y ≤ x) fun _ => 1

/-- Greater values form better classes.

The result is that this is an order of classes on all numbers. -/
theorem classOrder_ge : ClassOrder univ fun x y : ℝ => y ≤ x :=
  ⟨fun x _ y _ => le_total y x, fun _ _ _ _ _ _ h h' => h'.trans h⟩

/-- Where every value is a class of its own, the weights do not matter.

* `V`, `A`: the data and the actions (implicit)
* `up`: the order of the classes (implicit)
* `hup`: two data in the same class are equal
* `v`, `hv`: the weights (implicit); they are not 0
* `l`, `hl`, `x`: a menu that lists no action twice, and the data (implicit)
* `a`: an action

The result: the probability of `a` is the one with equal weights. -/
theorem bestClass_single {V : Type} {up : V → V → Prop} (hup : ∀ x y, up x y → up y x → x = y)
    {v : V → ℝ} (hv : ∀ y, v y ≠ 0) {l : List A} (hl : l.Nodup) {x : A → V} (a : A) :
    actProb (bestClassRule up v) l x a = actProb (bestClassRule up fun _ => 1) l x a := by
  by_cases ha : a ∈ topOf up l x
  · have e : (topOf up l x).map (fun b => v (x b)) = (topOf up l x).map fun _ => v (x a) * 1 :=
      List.map_congr_left fun b hb => by
        rw [hup (x b) (x a) ((mem_topOf.1 hb).2 a (mem_topOf.1 ha).1)
          ((mem_topOf.1 ha).2 b (mem_topOf.1 hb).1), mul_one]
    show actProb (luceRule v) (topOf up l x) x a = actProb (luceRule fun _ => 1) (topOf up l x) x a
    rw [actProb_luceRule _ (topOf_nodup up x hl) _ ha,
      actProb_luceRule _ (topOf_nodup up x hl) _ ha, e, List.sum_map_mul_left, ← div_div,
      div_self (hv _)]
  · show actProb (luceRule v) (topOf up l x) x a = actProb (luceRule fun _ => 1) (topOf up l x) x a
    rw [actProb_luceRule_out _ _ _ ha, actProb_luceRule_out _ _ _ ha]

/-- **The least cost, with equal chances, is a rule of the best class**: every cost is a class of
its own, and lower costs are better.

* `A`: the actions (implicit)

The result is that the two rules agree on costs. -/
theorem leastRule_same : SameOn costs (leastRule uniformTie : DecisionRule ℝ A)
    (bestClassRule (fun x y => x ≤ y) fun _ => 1) := by
  intro l c _ a _
  have e : leastOf l c = topOf (fun x y => x ≤ y) l c := by
    classical
    refine List.filter_congr fun b _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, decide_eq_true_eq]
  show actProb (leastRule uniformTie) l c a = actProb (luceRule fun _ => 1) (topOf _ l c) c a
  rw [← e]
  show (uniformTie (leastOf l c) : FinDist ℝ A).toFinsupp a =
    (FinDist.ofFn (leastOf l c) fun _ => 1 / ((leastOf l c).map fun _ => (1 : ℝ)).sum).toFinsupp a
  have h : ((leastOf l c).map fun _ => (1 : ℝ)).sum = (leastOf l c).length := by simp
  rw [h]
  rfl

/-- **The rules on numbers, if actions may have probability 0.** With at least three actions, Luce's
axiom, a common shift that changes nothing, and that a greater value never has the lower probability,
hold exactly for `∝ 2^(β x)` with some `β ≥ 0`, and for the rule that takes a greatest value, with
equal chances.

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `R`, `hR`: the rule, with its laws (`R` implicit)

The result is the equivalence. -/
theorem sureForm_closed_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {R : DataRule ℝ A}
    (hR : R.IsRuleOn univ) :
    (AxiomD4 univ R ∧ (∀ t : ℝ, InvariantUnder univ (fun x => x + t) R) ∧
        AxiomD6 univ (fun x => -x) R) ↔
      (∃ β : ℝ, 0 ≤ β ∧ SameOn univ R (luceRule fun x => (2 : ℝ) ^ (β * x))) ∨
        SameOn univ R greatestRule := by
  constructor
  · rintro ⟨h4, h5, h6⟩
    have h2 := names_of_order hA hR h4 h6
    obtain ⟨up, v, ho, hv, hs⟩ := (bestClass_iff hA hR).1 ⟨h2, h4⟩
    obtain ⟨a, b, -, hab, -, -⟩ := id hA
    have hT : ∀ x : ℝ, x ∈ (univ : Set ℝ) := fun _ => trivial
    obtain ⟨X, hXa, hXb⟩ : ∃ X : ℝ → ℝ → A → ℝ, (∀ x y, X x y a = x) ∧ ∀ x y, X x y b = y := by
      classical
      exact ⟨fun x y e => if e = a then x else y, fun _ _ => ite_eq_left rfl,
        fun _ _ => ite_eq_right hab.symm⟩
    have hm : ∀ x y, IsMenu univ [a, b] (X x y) := fun x y => isMenu_pair hab trivial trivial
    have key : ∀ x y, 0 < actProb R [a, b] (X x y) a ↔ up x y := fun x y => by
      have h := bestClass_pair ho hv hs hab (X := X x y) trivial trivial
      rwa [hXa, hXb] at h
    -- a value is in a class at least as good as every lower one
    have mono : ∀ x y, y ≤ x → up x y := fun x y hxy => by
      refine (key x y).1 ?_
      have h := h6 [a, b] (X x y) (hm x y) a (by simp) b (by simp)
        (by show -(X x y a) ≤ -(X x y b); rw [hXa, hXb]; exact neg_le_neg hxy)
      have hsum := hR.sum_actProb (hm x y)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
      linarith
    have shift : ∀ x y t, up x y → up (x + t) (y + t) := fun x y t h => by
      have e := h5 t [a, b] (X x y) (hm x y) (isMenu_pair hab trivial trivial) a (by simp)
      have h' := bestClass_pair ho hv hs hab (X := fun c => X x y c + t) trivial trivial
      rw [hXa, hXb] at h'
      exact h'.1 (e.symm ▸ (key x y).2 h)
    by_cases hc : ∃ x y, x < y ∧ up x y
    · -- one step upwards inside a class gives all steps
      obtain ⟨x, y, hxy, hup⟩ := hc
      have hstep : ∀ z, up z (z + (y - x)) := fun z => by
        have h := shift x y (z - x) hup
        rwa [add_sub_cancel, show y + (z - x) = z + (y - x) by ring] at h
      have hsteps : ∀ (n : ℕ) z, up z (z + n * (y - x)) := fun n => by
        induction n with
        | zero => exact fun z => mono _ _ (by simp)
        | succ n ih => exact fun z => ho.trans _ (hT _) _ (hT _) _ (hT _) (ih z) (by
            have h := hstep (z + n * (y - x))
            rwa [show z + n * (y - x) + (y - x) = z + ((n + 1 : ℕ) : ℝ) * (y - x) by
              push_cast; ring] at h)
      have h3 : AxiomD3 univ R := (bestClass_positive ho hv hs hab).2 fun z _ w _ => by
        obtain ⟨n, hn⟩ := exists_nat_ge ((w - z) / (y - x))
        rw [div_le_iff₀ (sub_pos.2 hxy)] at hn
        exact ho.trans _ (hT _) _ (hT _) _ (hT _) (hsteps n z) (mono _ _ (by linarith))
      exact Or.inl ((sureForm_iff hA hR).1 ⟨h2, h3, h4, h5, h6⟩)
    · -- every value is a class of its own
      have hge : ∀ x y, up x y ↔ y ≤ x := fun x y =>
        ⟨fun h => not_lt.1 fun hxy => hc ⟨x, y, hxy, h⟩, mono x y⟩
      obtain rfl : up = fun x y => y ≤ x := funext fun x => funext fun y => propext (hge x y)
      exact Or.inr (hs.trans fun l x hm a _ => bestClass_single
        (fun _ _ h h' => le_antisymm h' h) (fun y => (hv y (hT y)).ne') hm.nodup a)
  · rintro (h | h)
    · obtain ⟨-, -, h4, h5, h6⟩ := (sureForm_iff hA hR).2 h
      exact ⟨h4, h5, h6⟩
    · have htop : ∀ (l : List A) (x : A → ℝ) (t : ℝ),
          topOf (fun x y => y ≤ x) l (fun b => x b + t) =
            topOf (fun x y => y ≤ x) l x := fun l x t => by
        classical
        exact List.filter_congr fun b _ => by simp
      refine ⟨h.symm.axiomD4 (bestClassRule_axiomD4 classOrder_ge _), fun t =>
        h.symm.invariantUnder fun l x hm _ a ha => ?_,
        h.symm.axiomD6 fun l x hm a ha b hb hab => ?_⟩
      · show actProb (luceRule fun _ : ℝ => 1) (topOf (fun x y => y ≤ x) l fun b => x b + t)
            (fun b => x b + t) a =
          actProb (luceRule fun _ : ℝ => 1) (topOf (fun x y => y ≤ x) l x) x a
        rw [htop]
        rfl
      · show actProb (luceRule fun _ : ℝ => 1) (topOf (fun x y => y ≤ x) l x) x b ≤
          actProb (luceRule fun _ : ℝ => 1) (topOf (fun x y => y ≤ x) l x) x a
        by_cases hb' : b ∈ topOf (fun x y : ℝ => y ≤ x) l x
        · have ha' : a ∈ topOf (fun x y : ℝ => y ≤ x) l x := mem_topOf.2 ⟨ha, fun c hc =>
            ((mem_topOf.1 hb').2 c hc).trans (neg_le_neg_iff.1 hab)⟩
          rw [actProb_luceRule _ (topOf_nodup _ x hm.nodup) _ hb',
            actProb_luceRule _ (topOf_nodup _ x hm.nodup) _ ha']
        · rw [actProb_luceRule_out _ _ _ hb']
          exact (bestClassRule_isRuleOn classOrder_ge fun _ _ => one_pos).actProb_nonneg hm a

/-- **The rules that read each law through a certainty equivalent, if actions may have probability
0.** With at least three actions there is one further kind of rule: take an action with the greatest
certainty equivalent, with equal chances among the best ones.

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `R`, `hR`: the rule on laws, with its laws (`R` implicit)

The result is the equivalence of the axioms (certainty equivalent; at sure values Luce's axiom, a
common shift, order) with one of the two forms. -/
theorem certRule_closed_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {R : DataRule (FinDist ℝ ℝ) A} (hR : R.IsRuleOn succLaws) :
    (AxiomD1Cert R ∧ AxiomD4 univ (onSure R) ∧
      (∀ t : ℝ, InvariantUnder univ (fun x => x + t) (onSure R)) ∧
      AxiomD6 univ (fun x => -x) (onSure R)) ↔
      (∃ lam β : ℝ, 0 ≤ β ∧ SameOn succLaws R (certRule lam β)) ∨
        ∃ lam : ℝ, SameOn succLaws R fun l d =>
          greatestRule l fun a => certEquiv lam (d a).toFinsupp := by
  have hR' := onSure_isRuleOn hR
  have hu : ∀ {l : List A} {d : A → FinDist ℝ ℝ}, IsMenu succLaws l d → ∀ x : A → ℝ,
      IsMenu univ l x := fun hm x => ⟨hm.ne_nil, hm.nodup, fun _ _ => trivial⟩
  constructor
  · rintro ⟨⟨m, hm, h1⟩, h4, h5, h6⟩
    obtain ⟨lam, hlam⟩ := (certEquiv_iff m).1 hm
    have h1' : AxiomD1 succLaws (fun d => certEquiv lam d.toFinsupp) R :=
      fun l d d' hd hd' e => h1 l d d' hd hd' fun b hb =>
        (hlam _ (FinDist.IsProb.toFinsupp (hd.mem b hb))).trans ((e b hb).trans
          (hlam _ (FinDist.IsProb.toFinsupp (hd'.mem b hb))).symm)
    rcases (sureForm_closed_iff hA hR').1 ⟨h4, h5, h6⟩ with ⟨β, hβ, h⟩ | h
    · exact Or.inl ⟨lam, β, hβ, fun l d hd a ha =>
        (actProb_eq_onSure h1' hd ha).trans (h l _ (hu hd _) a ha)⟩
    · exact Or.inr ⟨lam, fun l d hd a ha =>
        (actProb_eq_onSure h1' hd ha).trans (h l _ (hu hd _) a ha)⟩
  · rintro (h | ⟨lam, h⟩)
    · obtain ⟨h1, -, h4, h5, h6⟩ := (certRule_iff_four hA hR).2 h
      exact ⟨h1, h4, h5, h6⟩
    · refine ⟨⟨certEquiv lam, certEquiv_isCertEquiv lam, (axiomD1_iff_factor _ _ _).2
        ⟨greatestRule, fun l y y' hy => ?_, h⟩⟩, (sureForm_closed_iff hA hR').2 (Or.inr
          fun l x hm a ha => ?_)⟩
      · have e : topOf (fun x y : ℝ => y ≤ x) l y = topOf (fun x y => y ≤ x) l y' := by
          classical
          refine List.filter_congr fun b hb => ?_
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨fun hq c hc => by rw [← hy b hb, ← hy c hc]; exact hq c hc,
            fun hq c hc => by rw [hy b hb, hy c hc]; exact hq c hc⟩
        show luceRule (fun _ => 1) (topOf _ l y) y = luceRule (fun _ => 1) (topOf _ l y') y'
        rw [e]
        exact luceRule_reads _ fun b hb => hy b (mem_topOf.1 hb).1
      · refine (h l _ ⟨hm.ne_nil, hm.nodup, fun _ _ => FinDist.isProb_pure _⟩ a ha).trans ?_
        show actProb greatestRule l
          (fun b => certEquiv lam (FinDist.pure (x b) : FinDist ℝ ℝ).toFinsupp) a = _
        simp only [certEquiv_toFinsupp_pure]

end SafeAgents
