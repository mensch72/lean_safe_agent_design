import Trial.Power.DecisionVerdicts
import Trial.Rules.ConstrainedForm

/-!
# The characterisation of the form as an equivalence, and which axioms it needs (trial)

`FormAxiom` lists the axioms at a given reference `t` of `Trial/Rules/ConstrainedForm.lean`.

* **`shortfallForm`**: with at least three actions a rule meets all of them exactly if it is `π(a) ∝
  exp(α q a − b max(0, t − ℓ a) + c max(0, ℓ a − t))` with `α, b, c ≥ 0`. The claim is stated as the
  closed proposition `ShortfallFormClaim`.
* **`form_independent`**: for each axiom but (D2) there is a rule that breaks this one and meets all
  others:

| broken axiom | the rule |
|---|---|
| (D3) positive probabilities | equal shares for the actions with the most assistance value |
| (D4) Luce | `∝ exp(n q a)` with `n` the number of available actions |
| (K8) Pareto monotone | `∝ exp(−q a)` |
| (K15) shift of assistance | `∝ 1 + exp(q a)` |
| (K16) shift below the target | `∝ 1/(1 + max(0, t − ℓ a))` |
| (K17) shift above the target | `∝ 1 + max(0, ℓ a − t)` |

* For (D2), that names do not matter, there is no such rule: it follows from the others
  (`names_of_rest` in `Trial/Rules/ConstrainedFormNames.lean`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions are
for review (plan rule 37).
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-- **The axioms at a given reference** that together force the form. -/
inductive FormAxiom : Type
  /-- (D2): neither the names nor the order of the actions matter -/
  | names
  /-- (D3): every available action has a positive probability -/
  | positive
  /-- (D4): Luce's axiom -/
  | luce
  /-- (K8) at a given reference: Pareto monotone -/
  | pareto
  /-- (K15): a common summand of the assistance values changes nothing -/
  | assistance
  /-- (K16): below the target only differences of levels count -/
  | below
  /-- (K17): above the target only differences of levels count -/
  | above

/-- **What an axiom of the list says** of a rule at the reference `t`.

* `A`: the actions
* `t`: the reference, the target of the shortfall
* `R`: the rule at this reference
* the last argument: the axiom

The result is a proposition. -/
def FormAxiom.Holds (t : ℝ) (R : DataRule (ℝ × ℝ) A) : FormAxiom → Prop
  | .names => AxiomD2 Set.univ R
  | .positive => AxiomD3 Set.univ R
  | .luce => AxiomD4 Set.univ R
  | .pareto => ParetoMono R
  | .assistance => AxiomK15 R
  | .below => AxiomK16 t R
  | .above => AxiomK17 t R

/-- **The claim**: for every type with three different actions, every reference `t` and every rule
on all pairs `(ℓ, q)`, the axioms of the list hold exactly if the rule is the exponential one with
separate terms for assistance, shortfall and surplus. It has no parameters; the result is a closed
proposition. -/
def ShortfallFormClaim : Prop :=
  ∀ (A : Type) (t : ℝ) (R : DataRule (ℝ × ℝ) A), (∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) →
    R.IsRuleOn Set.univ → ((∀ X : FormAxiom, X.Holds t R) ↔
      ∃ α b c : ℝ, 0 ≤ α ∧ 0 ≤ b ∧ 0 ≤ c ∧ SameOn Set.univ R (kinkRule t α b c))

/-- **The axioms force the form, and the form meets them.** The result is `ShortfallFormClaim`. -/
theorem shortfallForm : ShortfallFormClaim := by
  intro A t R hA hR
  constructor
  · intro h
    exact kinkForm_of_axioms hA hR (h .names) (h .positive) (h .luce) (h .pareto) (h .assistance)
      (h .below) (h .above)
  · rintro ⟨α, b, c, hα, hb, hc, hs⟩
    obtain ⟨h3, h4, h8, h15, h16, h17⟩ := kinkRule_axioms (A := A) t hα hb hc
    have hs' := hs.symm
    intro X
    cases X with
    | names => exact hs'.axiomD2 (luceRule_axiomD2 _ _)
    | positive => exact hs'.axiomD3 h3
    | luce => exact hs'.axiomD4 h4
    | pareto =>
      intro l x hm a ha b hb h1 h2
      rw [hs l x hm a ha, hs l x hm b hb]
      exact h8 l x hm a ha b hb h1 h2
    | assistance => exact fun k => hs'.invariantUnder (h15 k)
    | below => exact fun k => (sameOn_mono (Set.subset_univ _) hs').invariantUnder (h16 k)
    | above => exact fun k => (sameOn_mono (Set.subset_univ _) hs').invariantUnder (h17 k)

/-! ### Rules that break one axiom -/

/-- A Luce rule whose weight is monotone in the levels and in the assistance values is Pareto
monotone.

* `A`: the actions
* `v`: the weight
* `hv`: it is positive
* `h`: it is monotone

The result is `ParetoMono`. -/
theorem luce_pareto {v : ℝ × ℝ → ℝ} (hv : ∀ y, 0 < v y)
    (h : ∀ y z : ℝ × ℝ, z.1 ≤ y.1 → z.2 ≤ y.2 → v z ≤ v y) :
    ParetoMono (luceRule v : DataRule (ℝ × ℝ) A) := fun l x hm a ha b hb h1 h2 => by
  rw [actProb_luceRule _ hm.nodup _ ha, actProb_luceRule _ hm.nodup _ hb]
  exact div_le_div_of_nonneg_right (h _ _ h1 h2) (List.sum_nonneg fun z hz => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hz
    exact (hv _).le)

/-- **The rule for the most assistance value**: equal shares for the actions of greatest assistance
value, and nothing for the others.

* `A`: the actions

The result is a rule that reads pairs of reals. -/
noncomputable def mostAssist : DataRule (ℝ × ℝ) A := fun l x =>
  leastRule uniformTie l fun a => Real.exp (-(x a).2)

/-- **The weight `exp(m q)`** of a datum `(ℓ, q)`.

* `m`: the sharpness, a natural number
* `y`: the datum

The result is a positive number. -/
noncomputable def sharpWeight (m : ℕ) (y : ℝ × ℝ) : ℝ := Real.exp (m * y.2)

/-- **The rule whose sharpness is the number of available actions**: `π(a) ∝ exp(n q a)`.

* `A`: the actions

The result is a rule that reads pairs of reals. -/
noncomputable def countSharp : DataRule (ℝ × ℝ) A := fun l x =>
  luceRule (sharpWeight l.length) l x

/-- `mostAssist` breaks (D3) only.

* `A`: the actions
* `hA`: there are two different actions
* `t`: the reference

The result: it obeys the laws of a rule, breaks (D3) and meets the other axioms of the list. -/
theorem mostAssist_verdict (hA : ∃ a b : A, a ≠ b) (t : ℝ) :
    (mostAssist : DataRule (ℝ × ℝ) A).IsRuleOn Set.univ ∧
    ¬ FormAxiom.positive.Holds t (mostAssist : DataRule (ℝ × ℝ) A) ∧
    ∀ X : FormAxiom, X ≠ .positive → X.Holds t (mostAssist : DataRule (ℝ × ℝ) A) := by
  have hr : DecisionRule.IsRule (leastRule uniformTie : DecisionRule ℝ A) :=
    leastRule_isRule uniformTie_isTie
  have hm' : ∀ {l : List A} {x : A → ℝ × ℝ}, IsMenu Set.univ l x →
      IsMenu costs l fun a => Real.exp (-(x a).2) := fun h =>
    ⟨h.ne_nil, h.nodup, fun a _ => Real.exp_pos _⟩
  refine ⟨⟨fun l x a _ h => hr.onList l _ a h, fun l x x' _ h => hr.reads l _ _ fun a ha => by
    rw [h a ha], fun l x h => hr.prob l _ h.ne_nil⟩, fun h => leastRule_not_axiomD3 hA ?_, ?_⟩
  · intro l c hm a ha
    have h1 : 0 < actProb (leastRule uniformTie : DecisionRule ℝ A) l
        (fun a => Real.exp (-(-Real.log (c a)))) a :=
      h l (fun a => (0, -Real.log (c a))) ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩ a ha
    have e : (leastRule uniformTie : DecisionRule ℝ A) l
        (fun a => Real.exp (-(-Real.log (c a)))) = leastRule uniformTie l c :=
      hr.reads l _ _ fun b hb => by rw [neg_neg, Real.exp_log (hm.mem b hb)]
    rw [actProb, e] at h1
    exact h1
  · intro X hX
    cases X with
    | names => exact fun σ l l' x x' hm hm1 hp hd a ha =>
        leastRule_axiomD2 σ l l' _ _ (hm' hm) (hm' hm1) hp (fun b hb => by rw [hd b hb]) a ha
    | positive => exact absurd rfl hX
    | luce => exact fun l l' x hm hm1 a b h1 h2 h3 h4 =>
        leastRule_axiomD4 l l' _ (hm' hm) (hm' hm1) a b h1 h2 h3 h4
    | pareto => exact fun l x hm a ha b hb _ h =>
        leastRule_axiomD6 l _ (hm' hm) a ha b hb (Real.exp_le_exp.2 (neg_le_neg h))
    | assistance =>
      intro k l x hm hm1 a ha
      have h := leastRule_axiomD57.1 (Real.exp (-k)) (Real.exp_pos _) l
        (fun a => Real.exp (-(x a).2)) (hm' hm)
        ⟨hm.ne_nil, hm.nodup, fun _ _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)⟩ a ha
      have e : (fun b => Real.exp (-k) * Real.exp (-(x b).2)) =
          fun b => Real.exp (-((x b).2 + k)) := funext fun b => by
        rw [← Real.exp_add]
        ring_nf
      rw [e] at h
      exact h
    | below => exact fun k l x _ _ a _ => rfl
    | above => exact fun k l x _ _ a _ => rfl

/-- The weights `sharpWeight m` are positive.

* `m`, `y`: the sharpness and the datum

The result is `0 < sharpWeight m y`. -/
theorem sharpWeight_pos (m : ℕ) (y : ℝ × ℝ) : 0 < sharpWeight m y := Real.exp_pos _

/-- The probabilities of `countSharp` at a menu are those of a Luce rule. (Stated by itself, since
the two rules agree at one menu only, not as functions.)

* `A`: the actions
* `l`, `x`, `a`: the menu, its data and an action

The result is that equation. -/
theorem countSharp_prob (l : List A) (x : A → ℝ × ℝ) (a : A) :
    actProb countSharp l x a = actProb (luceRule (sharpWeight l.length)) l x a := by
  show (countSharp l x).toFinsupp a = (luceRule (sharpWeight l.length) l x).toFinsupp a
  rfl

/-- `countSharp` breaks (D4).

* `A`: the actions
* `hA`: there are three different actions

The result is that (D4) does not hold. -/
theorem countSharp_not_luce (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) :
    ¬ AxiomD4 Set.univ (countSharp : DataRule (ℝ × ℝ) A) := by
  classical
  intro h
  obtain ⟨a, b, z, hab, haz, hbz⟩ := hA
  obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab ((0, 1) : ℝ × ℝ) (0, 0)
  have hn2 : [a, b].Nodup := by simp [hab]
  have hn3 : [a, b, z].Nodup := by simp [hab, haz, hbz]
  have ha2 : a ∈ [a, b] := by simp
  have hb2 : b ∈ [a, b] := by simp
  have ha3 : a ∈ [a, b, z] := by simp
  have hb3 : b ∈ [a, b, z] := by simp
  have h1 := h [a, b] [a, b, z] x ⟨List.cons_ne_nil _ _, hn2, fun _ _ => Set.mem_univ _⟩
    ⟨List.cons_ne_nil _ _, hn3, fun _ _ => Set.mem_univ _⟩ a b ha2 hb2 ha3 hb3
  have hS : ∀ (m : ℕ) (l : List A), l ≠ [] → (l.map fun w => sharpWeight m (x w)).sum ≠ 0 :=
    fun m l hl => (sum_exp_pos hl fun w => (m : ℝ) * (x w).2).ne'
  simp only [countSharp_prob] at h1
  rw [actProb_luceRule _ hn2 _ ha2, actProb_luceRule _ hn2 _ hb2, actProb_luceRule _ hn3 _ ha3,
    actProb_luceRule _ hn3 _ hb3, div_mul_div_comm, div_mul_div_comm,
    div_left_inj₀ (mul_ne_zero (hS _ _ (List.cons_ne_nil _ _)) (hS _ _ (List.cons_ne_nil _ _))),
    hxa, hxb, sharpWeight, sharpWeight, sharpWeight, sharpWeight, ← Real.exp_add,
    ← Real.exp_add] at h1
  have h2 := Real.exp_injective h1
  norm_num at h2

/-- `countSharp` breaks (D4) only.

* `A`: the actions
* `hA`: there are three different actions
* `t`: the reference

The result: it obeys the laws of a rule, breaks (D4) and meets the other axioms of the list. -/
theorem countSharp_verdict (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (t : ℝ) :
    (countSharp : DataRule (ℝ × ℝ) A).IsRuleOn Set.univ ∧
    ¬ FormAxiom.luce.Holds t (countSharp : DataRule (ℝ × ℝ) A) ∧
    ∀ X : FormAxiom, X ≠ .luce → X.Holds t (countSharp : DataRule (ℝ × ℝ) A) := by
  have hR := fun m : ℕ => luceRule_isRuleOn (A := A) (D := Set.univ)
    (v := sharpWeight m) fun y _ => sharpWeight_pos m y
  refine ⟨⟨fun l => (hR l.length).onList l, fun l => (hR l.length).reads l,
    fun l => (hR l.length).prob l⟩, countSharp_not_luce hA, fun X hX => ?_⟩
  cases X with
  | names =>
    intro σ l l' x x' hm hm1 hp hd a ha
    have e : l'.length = l.length := by rw [hp.length_eq, List.length_map]
    rw [countSharp_prob, countSharp_prob, e]
    exact luceRule_axiomD2 Set.univ _ σ l l' x x' hm hm1 hp hd a ha
  | positive =>
    intro l x hm a ha
    rw [countSharp_prob]
    exact luceRule_axiomD3 (D := Set.univ) (fun y _ => sharpWeight_pos l.length y) l x hm a ha
  | luce => exact absurd rfl hX
  | pareto =>
    intro l x hm a ha b hb h1 h2
    rw [countSharp_prob, countSharp_prob]
    exact luce_pareto (sharpWeight_pos l.length) (fun _ _ _ h => Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))) l x hm a ha b hb h1 h2
  | assistance =>
    intro k l x hm hm' a ha
    have h : InvariantUnder Set.univ (fun y : ℝ × ℝ => (y.1, y.2 + k))
        (luceRule (sharpWeight l.length) : DataRule (ℝ × ℝ) A) :=
      luceRule_invariant_of_mul (k := Real.exp (l.length * k)) (Real.exp_pos _).ne'
        fun y _ _ => by
          rw [sharpWeight, sharpWeight, ← Real.exp_add]
          ring_nf
    rw [countSharp_prob, countSharp_prob]
    exact h l x hm hm' a ha
  | below =>
    intro k l x hm hm' a ha
    have h : InvariantUnder {y : ℝ × ℝ | y.1 ≤ t} (fun y : ℝ × ℝ => (y.1 + k, y.2))
        (luceRule (sharpWeight l.length) : DataRule (ℝ × ℝ) A) :=
      luceRule_invariant_of_mul one_ne_zero fun y _ _ => by rw [one_mul, sharpWeight, sharpWeight]
    rw [countSharp_prob, countSharp_prob]
    exact h l x hm hm' a ha
  | above =>
    intro k l x hm hm' a ha
    have h : InvariantUnder {y : ℝ × ℝ | t ≤ y.1} (fun y : ℝ × ℝ => (y.1 + k, y.2))
        (luceRule (sharpWeight l.length) : DataRule (ℝ × ℝ) A) :=
      luceRule_invariant_of_mul one_ne_zero fun y _ _ => by rw [one_mul, sharpWeight, sharpWeight]
    rw [countSharp_prob, countSharp_prob]
    exact h l x hm hm' a ha

/-- **Four Luce rules that break one axiom each**: `exp(−q)` breaks (K8), `1 + exp(q)` breaks (K15),
`1/(1 + max(0, t − ℓ))` breaks (K16) and `1 + max(0, ℓ − t)` breaks (K17). For each weight the list
says which axiom fails, and that all others hold.

* `A`: the actions
* `hA`: there are two different actions
* `t`: the reference
* `X`: one of the four axioms (K8), (K15), (K16), (K17)
* `hX`: that hypothesis

The result is a positive weight whose Luce rule breaks `X` and meets the other axioms of the list.
-/
theorem luce_breaks_one (hA : ∃ a b : A, a ≠ b) (t : ℝ) (X : FormAxiom)
    (hX : X = .pareto ∨ X = .assistance ∨ X = .below ∨ X = .above) :
    ∃ v : ℝ × ℝ → ℝ, (∀ y, 0 < v y) ∧ ¬ X.Holds t (luceRule v : DataRule (ℝ × ℝ) A) ∧
      ∀ Y : FormAxiom, Y ≠ X → Y.Holds t (luceRule v : DataRule (ℝ × ℝ) A) := by
  -- the axioms that hold for every positive weight, and the rest as hypotheses
  have key : ∀ (v : ℝ × ℝ → ℝ), (∀ y, 0 < v y) → ∀ X : FormAxiom,
      (X ≠ .pareto → ParetoMono (luceRule v : DataRule (ℝ × ℝ) A)) →
      (X ≠ .assistance → AxiomK15 (luceRule v : DataRule (ℝ × ℝ) A)) →
      (X ≠ .below → AxiomK16 t (luceRule v : DataRule (ℝ × ℝ) A)) →
      (X ≠ .above → AxiomK17 t (luceRule v : DataRule (ℝ × ℝ) A)) →
      ∀ Y : FormAxiom, Y ≠ X → Y.Holds t (luceRule v : DataRule (ℝ × ℝ) A) := by
    intro v hv X h1 h2 h3 h4 Y hY
    cases Y with
    | names => exact luceRule_axiomD2 _ _
    | positive => exact luceRule_axiomD3 fun y _ => hv y
    | luce => exact luceRule_axiomD4 _ _
    | pareto => exact h1 hY.symm
    | assistance => exact h2 hY.symm
    | below => exact h3 hY.symm
    | above => exact h4 hY.symm
  have hone : ∀ {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → ℝ} {T : ℝ × ℝ → ℝ × ℝ},
      (∀ y ∈ D, T y ∈ D → v (T y) = v y) → InvariantUnder D T (luceRule v : DataRule (ℝ × ℝ) A) :=
    fun h => luceRule_invariant_of_mul one_ne_zero fun y hy hy' =>
      (h y hy hy').trans (one_mul _).symm
  rcases hX with rfl | rfl | rfl | rfl
  · refine ⟨fun y => Real.exp (-y.2), fun _ => Real.exp_pos _, fun h => ?_,
      key _ (fun _ => Real.exp_pos _) _ (fun h => absurd rfl h) (fun _ k => ?_)
        (fun _ k => hone fun _ _ _ => rfl) fun _ k => hone fun _ _ _ => rfl⟩
    · obtain ⟨a, b, hab⟩ := hA
      obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab ((0, 1) : ℝ × ℝ) (0, 0)
      have h' := h [a, b] x (isMenu_pair hab (Set.mem_univ _) (Set.mem_univ _)) a
        List.mem_cons_self b (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        (by rw [hxa, hxb]) (by rw [hxa, hxb]; exact zero_le_one)
      rw [(actProb_luceRule_pair _ hab x).1, (actProb_luceRule_pair _ hab x).2, hxa, hxb,
        div_le_div_iff_of_pos_right (add_pos (Real.exp_pos _) (Real.exp_pos _)),
        Real.exp_le_exp] at h'
      norm_num at h'
    · refine luceRule_invariant_of_mul (k := Real.exp (-k)) (Real.exp_pos _).ne' fun y _ _ => ?_
      rw [← Real.exp_add]
      ring_nf
  · have hv : ∀ y : ℝ × ℝ, 0 < 1 + Real.exp y.2 := fun y => add_pos one_pos (Real.exp_pos _)
    refine ⟨fun y => 1 + Real.exp y.2, hv, fun h => ?_, key _ hv _
      (fun _ => luce_pareto hv fun _ _ _ h => add_le_add_right (Real.exp_le_exp.2 h) 1)
        (fun h => absurd rfl h) (fun _ k => hone fun _ _ _ => rfl) fun _ k => hone fun _ _ _ => rfl⟩
    have h' := luceRule_ratio_of_invariant hA (D := Set.univ) (fun y _ => hv y)
      (h (Real.log 2)) (y := (0, 0)) (z := (0, Real.log 2)) (Set.mem_univ _) (Set.mem_univ _)
      (Set.mem_univ _) (Set.mem_univ _)
    simp only [zero_add, Real.exp_add, Real.exp_log two_pos, Real.exp_zero] at h'
    norm_num at h'
  · have hv : ∀ y : ℝ × ℝ, 0 < (1 + max 0 (t - y.1))⁻¹ := fun y =>
      inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _))
    refine ⟨fun y => (1 + max 0 (t - y.1))⁻¹, hv, fun h => ?_, key _ hv _
      (fun _ => luce_pareto hv fun y z h _ => inv_anti₀ (add_pos_of_pos_of_nonneg one_pos
        (le_max_left _ _)) (add_le_add_right (max_le_max_left 0 (sub_le_sub_left h t)) 1))
        (fun _ k => hone fun _ _ _ => rfl) (fun h => absurd rfl h)
        fun _ k => hone fun y hy hy' => ?_⟩
    · have h' := luceRule_ratio_of_invariant hA (D := {y : ℝ × ℝ | y.1 ≤ t}) (fun y _ => hv y)
        (h (-1)) (y := (t, 0)) (z := (t - 1, 0)) (le_refl t) (show t - 1 ≤ t by linarith)
        (show t + -1 ≤ t by linarith) (show t - 1 + -1 ≤ t by linarith)
      have e1 : t - (t + -1) = 1 := by ring
      have e2 : t - (t - 1) = 1 := by ring
      have e3 : t - (t - 1 + -1) = 2 := by ring
      simp only [e1, e2, e3, sub_self, max_self] at h'
      norm_num at h'
    · have h1 : t ≤ y.1 := hy
      have h2 : t ≤ y.1 + k := hy'
      show (1 + max 0 (t - (y.1 + k)))⁻¹ = (1 + max 0 (t - y.1))⁻¹
      rw [max_eq_left (by linarith : t - (y.1 + k) ≤ 0), max_eq_left (by linarith : t - y.1 ≤ 0)]
  · have hv : ∀ y : ℝ × ℝ, 0 < 1 + max 0 (y.1 - t) := fun y =>
      add_pos_of_pos_of_nonneg one_pos (le_max_left _ _)
    refine ⟨fun y => 1 + max 0 (y.1 - t), hv, fun h => ?_, key _ hv _
      (fun _ => luce_pareto hv fun y z h _ =>
        add_le_add_right (max_le_max_left 0 (sub_le_sub_right h t)) 1)
        (fun _ k => hone fun _ _ _ => rfl) (fun _ k => hone fun y hy hy' => ?_)
        fun h => absurd rfl h⟩
    · have h' := luceRule_ratio_of_invariant hA (D := {y : ℝ × ℝ | t ≤ y.1}) (fun y _ => hv y)
        (h 1) (y := (t, 0)) (z := (t + 1, 0)) (le_refl t) (show t ≤ t + 1 by linarith)
        (show t ≤ t + 1 by linarith) (show t ≤ t + 1 + 1 by linarith)
      have e1 : t + 1 - t = 1 := by ring
      have e3 : t + 1 + 1 - t = 2 := by ring
      simp only [e1, e3, sub_self, max_self] at h'
      norm_num at h'
    · have h1 : y.1 ≤ t := hy
      have h2 : y.1 + k ≤ t := hy'
      show 1 + max 0 (y.1 + k - t) = 1 + max 0 (y.1 - t)
      rw [max_eq_left (by linarith : y.1 + k - t ≤ 0), max_eq_left (by linarith : y.1 - t ≤ 0)]

/-- **Each axiom of the list but (D2) is needed**: some rule breaks it and meets all others.

* `A`: the actions
* `hA`: there are three different actions
* `t`: the reference
* `X`: an axiom of the list other than (D2)
* `hX`: that hypothesis

The result is that rule. -/
theorem form_independent (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (t : ℝ) (X : FormAxiom)
    (hX : X ≠ .names) : ∃ R : DataRule (ℝ × ℝ) A, R.IsRuleOn Set.univ ∧ ¬ X.Holds t R ∧
      ∀ Y : FormAxiom, Y ≠ X → Y.Holds t R := by
  have hA2 : ∃ a b : A, a ≠ b := let ⟨a, b, _, h, _⟩ := hA; ⟨a, b, h⟩
  have hL : ∀ X : FormAxiom, X = .pareto ∨ X = .assistance ∨ X = .below ∨ X = .above →
      ∃ R : DataRule (ℝ × ℝ) A, R.IsRuleOn Set.univ ∧ ¬ X.Holds t R ∧
        ∀ Y : FormAxiom, Y ≠ X → Y.Holds t R := fun X h => by
    obtain ⟨v, hv, h1, h2⟩ := luce_breaks_one hA2 t X h
    exact ⟨_, luceRule_isRuleOn fun y _ => hv y, h1, h2⟩
  cases X with
  | names => exact absurd rfl hX
  | positive => exact ⟨_, mostAssist_verdict hA2 t⟩
  | luce => exact ⟨_, countSharp_verdict hA t⟩
  | pareto => exact hL _ (Or.inl rfl)
  | assistance => exact hL _ (Or.inr (Or.inl rfl))
  | below => exact hL _ (Or.inr (Or.inr (Or.inl rfl)))
  | above => exact hL _ (Or.inr (Or.inr (Or.inr rfl)))

end SafeAgents.Constrained
