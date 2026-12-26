import SafeAgents.Power.Axioms.CountWeightedAx
import Trial.Power.CountKind

/-!
# Trial: events of different kinds, 3: (C1) forces one exponent for all kinds (wave 12)

`Trial/Power/CountKind.lean` shows that a count that treats every kind of event alone as step G1
does and meets REC with a rule for each kind has a discount `a_k` and an exponent `ζ_k` for each
kind. Here (C1) is added, read on the labelled sequences: a goal is a path, and of a path the count
may read only the kinds of its events in their order and its probability.

* **The labelled sequences** (`RoundModel.kindGoals`) and (C1) on them (`AxiomC1Kind`).
* **A sum over the sequences** (`kindCount_eq_goals`): with one exponent `ζ` the count is the sum of
  `(a_{k₁} ⋯ a_{k_m} p)^ζ` over the goals with the kinds `k₁ … k_m` and the probability `p`.
* **One exponent** (`kind_one_exponent`): (C1) on trees forces `ζ_k = ζ_l`. Two trees with the kinds
  `k`, then `l` have the same goals; the goal of probability ½ has its risk in the second event in
  one tree and in the first event in the other, so `(½)^(ζ_l) = (½)^(ζ_k)`.

The characterisation and its converse are in `Trial/Power/CountKindThm.lean`.

**Status**: every claim is proved in Lean, with the standard axioms only; the definitions are for
review.
-/

namespace SafeAgents

variable {n : ℕ} {St Ar Ah Γ κ : Type}

/-! ### The labelled sequences and (C1) -/

/-- **The goals below a state as labelled sequences**, with `k` steps of fuel: for every path from
the state (the goal is the sequence of its events) the pair of the kinds of its events in their
order and of its probability, the product of the aim probabilities; the state itself is the pair of
the empty sequence and 1. The rank of the state is enough fuel.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `κ`: the humans, states, actions, goal labels and kinds (implicit)
* `M`: the model
* `lab`: the kind of the round from each state
* `πr`: the robot's policy
* `h`: the human
* the fuel and the state

The result is a multiset of pairs of a list of kinds and a real number. -/
noncomputable def RoundModel.kindGoals (M : RoundModel n St Ar Ah Γ ℝ) (lab : St → κ)
    (πr : St → FinDist ℝ Ar) (h : Fin n) : ℕ → St → Multiset (List κ × ℝ)
  | 0, _ => ([], 1) ::ₘ 0
  | k + 1, s => ([], 1) ::ₘ (M.children s).val.bind fun c =>
      (RoundModel.kindGoals M lab πr h k c).map fun g => (lab s :: g.1, M.aimProb πr h s c * g.2)

/-- **(C1) on the labelled sequences**: two states of admissible models of `𝒟` whose goals have the
same labelled sequences with the same probabilities have the same count. The count may read when
which kind of event happens on the way to a goal, and how probable the goal is, but not how the
probability is spread over the events ((C1c) with labels in place of the time).

* `κ`: the kinds (implicit)
* `V`: the count
* `𝒟`: the domain

The result is that proposition. -/
def AxiomC1Kind (V : KindCountObject κ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} {n' : ℕ} {St' Ar' Ah' Γ' : Type} (M : RoundModel n St Ar Ah Γ ℝ)
    (M' : RoundModel n' St' Ar' Ah' Γ' ℝ) (lab : St → κ) (lab' : St' → κ) (πr : St → FinDist ℝ Ar)
    (πr' : St' → FinDist ℝ Ar') (h : Fin n) (h' : Fin n') (s : St) (s' : St'), Adm 𝒟 M πr →
    Adm 𝒟 M' πr' →
    M.kindGoals lab πr h (M.rank s) s = M'.kindGoals lab' πr' h' (M'.rank s') s' →
    V.val M lab πr h s = V.val M' lab' πr' h' s'

/-- the probabilities of the goals are at least 0.

* `k`: a natural number
* `s`: a state
* `g`: an element of `List κ × ℝ`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `κ`: as in `RoundModel.kindGoals` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of `M`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `lab`: the kinds
* `h`: the human
* the fuel, the state and the goal

The result is `0 ≤ g.2` for every `g` of `M.kindGoals lab πr h k s`. -/
theorem kindGoals_nonneg {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (lab : St → κ) (h : Fin n) :
    ∀ (k : ℕ) (s : St), ∀ g ∈ M.kindGoals lab πr h k s, 0 ≤ g.2 := by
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
    · obtain ⟨c, hc, hg⟩ := Multiset.mem_bind.1 hg
      obtain ⟨g', hg', rfl⟩ := Multiset.mem_map.1 hg
      exact mul_nonneg (RoundModel.aimProb_nonneg hM hπ (RoundModel.mem_children.1 hc))
        (ih c g' hg')

/-- **The count with one exponent is a sum over the labelled sequences**: a goal with the kinds
`k₁ … k_m` on the way and the probability `p` counts `(a_{k₁} ⋯ a_{k_m})^ζ p^ζ`.

* `k`: a natural number
* `s`: a state
* `n`, `St`, `Ar`, `Ah`, `Γ`, `κ`: as in `RoundModel.kindGoals` (implicit)
* `a`: the discounts (implicit)
* `ha`: `0 ≤ a k` for every kind
* `ζ`: the exponent
* `M`: the model (implicit)
* `hM`: the laws of `M`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `lab`: the kinds
* `h`: the human
* the fuel, at least the rank, and the state

The result is that equality. -/
theorem kindCount_eq_goals {a : κ → ℝ} (ha : ∀ k, 0 ≤ a k) (ζ : ℝ)
    {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (lab : St → κ) (h : Fin n) :
    ∀ (k : ℕ) (s : St), M.rank s ≤ k →
      (kindCount a fun _ => ζ).val M lab πr h s =
        ((M.kindGoals lab πr h k s).map fun g =>
          (g.1.map fun x => a x ^ ζ).prod * g.2 ^ ζ).sum := by
  intro k
  induction k with
  | zero =>
    intro s hs
    rw [kindCount_rec a _ hM.form, RoundModel.children_eq_empty_of_rank hM.form (Nat.le_zero.1 hs)]
    simp [n2Rule, RoundModel.kindGoals]
  | succ k ih =>
    intro s hs
    rw [kindCount_rec a _ hM.form, n2Rule, Multiset.map_map, RoundModel.kindGoals,
      Multiset.map_cons, Multiset.sum_cons, Multiset.map_bind, Multiset.sum_bind]
    congr 1
    · simp
    · refine congrArg Multiset.sum (Multiset.map_congr rfl fun c hc => ?_)
      have hcc := RoundModel.mem_children.1 hc
      have := RoundModel.rank_lt_of_isChild hM.form hcc
      have hq := RoundModel.aimProb_nonneg (h := h) hM hπ hcc
      simp only [Function.comp_apply]
      rw [ih c (by omega), Multiset.map_map, ← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun g hg => ?_)
      simp only [Function.comp_apply, List.map_cons, List.prod_cons]
      rw [Real.mul_rpow (ha _) hq, Real.mul_rpow hq (kindGoals_nonneg hM hπ lab h k c g hg)]
      ring

/-! ### The two trees -/

/-- the kinds on a tree with two levels of events: `k` at the root, `l` below it.

* `κ`: the kinds (implicit)
* `k`, `l`: the two kinds
* the state

The result is the kind. -/
def kindLab (k l : κ) : Option (Bool × Option Bool) → κ
  | none => k
  | some _ => l

/-- the aim probabilities at the root of the two trees: 1 at one child, ½ at the other.

* the child

The result is a real number. -/
noncomputable def kindRootProb : Bool → ℝ
  | false => 1
  | true => 1 / 2

/-- the aim probabilities at the leaves of the first tree: ½ at a leaf below the sure child, so the
risk is in the second event.

* the child and the leaf

The result is a real number. -/
noncomputable def kindLeafLate : Bool → Bool → ℝ
  | false, true => 1 / 2
  | _, _ => 0

/-- the aim probabilities at the leaves of the second tree: 1 at a leaf below the child of
probability ½, so the risk is in the first event.

* the child and the leaf

The result is a real number. -/
noncomputable def kindLeafEarly : Bool → Bool → ℝ
  | true, true => 1
  | _, _ => 0

/-- the successors with their aim probabilities, at the root, at a child and at a leaf of a tree
with two levels.

* `q`, `r`: the aim probabilities at the children and at the leaves

The result is the conjunction of the three multisets of pairs (aim probability, successor). -/
theorem twoBool_pairs (q : Bool → ℝ) (r : Bool → Bool → ℝ) :
    (((twoModel Bool Bool q r).children none).val.map fun c =>
        ((twoModel Bool Bool q r).aimProb unitPolicy 0 none c, c)) =
      (q true, some (true, none)) ::ₘ (q false, some (false, none)) ::ₘ 0 ∧
    (∀ i, (((twoModel Bool Bool q r).children (some (i, none))).val.map fun c =>
        ((twoModel Bool Bool q r).aimProb unitPolicy 0 (some (i, none)) c, c)) =
      (r i true, some (i, some true)) ::ₘ (r i false, some (i, some false)) ::ₘ 0) ∧
    ∀ i j, (((twoModel Bool Bool q r).children (some (i, some j))).val.map fun c =>
      ((twoModel Bool Bool q r).aimProb unitPolicy 0 (some (i, some j)) c, c)) = 0 := by
  have hu : (Finset.univ : Finset Bool).val = true ::ₘ false ::ₘ 0 := rfl
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · rw [twoModel_children_val, twoTree_kids_root, hu]
    simp only [Multiset.map_cons, Multiset.map_zero, twoModel_aimProb_root]
  · rw [twoModel_children_val, twoTree_kids_child, hu]
    simp only [Multiset.map_cons, Multiset.map_zero, twoModel_aimProb_child]
  · rw [twoModel_children_val, twoTree_kids_leaf]
    rfl

/-- the count with a rule for each kind at the root of a tree with two levels.

* `κ`: the kinds (implicit)
* `a`, `ζ`: the discounts and the exponents
* `k`, `l`: the kinds of the two levels
* `q`, `r`: the aim probabilities (implicit)
* `hq`, `hr`: they lie in `[0, 1]`

The result is the value of the count. -/
theorem kindCount_twoBool (a ζ : κ → ℝ) (k l : κ) {q : Bool → ℝ} {r : Bool → Bool → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) :
    (kindCount a ζ).val (twoModel Bool Bool q r) (kindLab k l) unitPolicy 0 none =
      1 + ((a k * q true) ^ ζ k * (1 + ((a l * r true true) ^ ζ l + (a l * r true false) ^ ζ l)) +
        (a k * q false) ^ ζ k *
          (1 + ((a l * r false true) ^ ζ l + (a l * r false false) ^ ζ l))) := by
  have hM : (twoModel Bool Bool q r).toRoundForm.WF := (twoModel_adm hq hr).1.1.form
  obtain ⟨h0, h1, h2⟩ := twoBool_pairs q r
  have key : ∀ s, (kindCount a ζ).val (twoModel Bool Bool q r) (kindLab k l) unitPolicy 0 s =
      n2Rule (a (kindLab k l s)) (ζ (kindLab k l s))
        ((((twoModel Bool Bool q r).children s).val.map fun c =>
          ((twoModel Bool Bool q r).aimProb unitPolicy 0 s c, c)).map fun p =>
          (p.1, (kindCount a ζ).val (twoModel Bool Bool q r) (kindLab k l) unitPolicy 0 p.2)) := by
    intro s
    rw [Multiset.map_map]
    exact kindCount_rec a ζ hM _ _ _ s
  have hleaf : ∀ i j, (kindCount a ζ).val (twoModel Bool Bool q r) (kindLab k l) unitPolicy 0
      (some (i, some j)) = 1 := by
    intro i j
    rw [key, h2]
    simp [n2Rule]
  have hchild : ∀ i, (kindCount a ζ).val (twoModel Bool Bool q r) (kindLab k l) unitPolicy 0
      (some (i, none)) = 1 + ((a l * r i true) ^ ζ l + (a l * r i false) ^ ζ l) := by
    intro i
    rw [key, h1]
    simp [n2Rule, hleaf, kindLab]
  rw [key, h0]
  simp [n2Rule, hchild, kindLab]

/-- the two trees have the same labelled goals at the root: the goals of probability ½ after two
events differ only in the place of the risk.

* `κ`: the kinds (implicit)
* `k`, `l`: the kinds of the two levels

The result is the equality of the two multisets. -/
theorem kindGoals_twoBool (k l : κ) :
    (twoModel Bool Bool kindRootProb kindLeafLate).kindGoals (kindLab k l) unitPolicy 0 2 none =
      (twoModel Bool Bool kindRootProb kindLeafEarly).kindGoals (kindLab k l) unitPolicy 0 2
        none := by
  have key : ∀ (r : Bool → Bool → ℝ) (m : ℕ) (s : Option (Bool × Option Bool)),
      (twoModel Bool Bool kindRootProb r).kindGoals (kindLab k l) unitPolicy 0 (m + 1) s =
        ([], 1) ::ₘ (((twoModel Bool Bool kindRootProb r).children s).val.map fun c =>
          ((twoModel Bool Bool kindRootProb r).aimProb unitPolicy 0 s c, c)).bind fun p =>
            ((twoModel Bool Bool kindRootProb r).kindGoals (kindLab k l) unitPolicy 0 m p.2).map
              fun g => (kindLab k l s :: g.1, p.1 * g.2) := by
    intro r m s
    rw [Multiset.bind_map]
    rfl
  have hchild : ∀ (r : Bool → Bool → ℝ) (i : Bool),
      (twoModel Bool Bool kindRootProb r).kindGoals (kindLab k l) unitPolicy 0 1 (some (i, none)) =
        ([], 1) ::ₘ ([l], r i true) ::ₘ ([l], r i false) ::ₘ 0 := by
    intro r i
    refine (key r 0 (some (i, none))).trans ?_
    rw [(twoBool_pairs kindRootProb r).2.1 i]
    simp [RoundModel.kindGoals, kindLab]
  have hroot : ∀ r : Bool → Bool → ℝ,
      (twoModel Bool Bool kindRootProb r).kindGoals (kindLab k l) unitPolicy 0 2 none =
        ([], 1) ::ₘ ([k], 1 / 2) ::ₘ ([k, l], 1 / 2 * r true true) ::ₘ
          ([k, l], 1 / 2 * r true false) ::ₘ ([k], 1) ::ₘ ([k, l], r false true) ::ₘ
            ([k, l], r false false) ::ₘ 0 := by
    intro r
    rw [key r 1, (twoBool_pairs kindRootProb r).1]
    simp only [Multiset.cons_bind, Multiset.zero_bind, hchild, kindLab, kindRootProb,
      Multiset.map_cons, Multiset.map_zero, Multiset.cons_add, Multiset.zero_add, add_zero, mul_one,
      one_mul]
  rw [hroot, hroot]
  simp only [kindLeafLate, kindLeafEarly, mul_zero, mul_one, ← Multiset.singleton_add]
  abel

/-! ### One exponent -/

/-- **(C1) on the labelled sequences forces one exponent** (on trees): in the count with a rule for
each kind all exponents agree.

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `a`, `ζ`: the discounts and the exponents (implicit)
* `ha`, `hζ`: they are positive
* `hV`: `V` is the count with these rules on 𝒟₁
* `hC`: `AxiomC1Kind V 𝒟₀`
* `k`, `l`: two kinds

The result is `ζ k = ζ l`. -/
theorem kind_one_exponent {V : KindCountObject κ} {a ζ : κ → ℝ} (ha : ∀ k, 0 < a k)
    (hζ : ∀ k, 0 < ζ k)
    (hV : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (lab : St → κ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm singletonDagDomain M πr →
      V.val M lab πr h s = (kindCount a ζ).val M lab πr h s)
    (hC : AxiomC1Kind V singletonTreeDomain) (k l : κ) : ζ k = ζ l := by
  have hq : ∀ i, 0 ≤ kindRootProb i ∧ kindRootProb i ≤ 1 := by
    rintro (_ | _) <;> norm_num [kindRootProb]
  have h₁ : ∀ i j, 0 ≤ kindLeafLate i j ∧ kindLeafLate i j ≤ 1 := by
    rintro (_ | _) (_ | _) <;> norm_num [kindLeafLate]
  have h₂ : ∀ i j, 0 ≤ kindLeafEarly i j ∧ kindLeafEarly i j ≤ 1 := by
    rintro (_ | _) (_ | _) <;> norm_num [kindLeafEarly]
  have A₁ := twoModel_adm hq h₁
  have A₂ := twoModel_adm hq h₂
  have e := hC _ _ (kindLab k l) (kindLab k l) _ _ 0 0 none none A₁ A₂ (kindGoals_twoBool k l)
  rw [hV _ _ _ _ _ ⟨singletonTreeDomain_sub_dag _ A₁.1, A₁.2⟩,
    hV _ _ _ _ _ ⟨singletonTreeDomain_sub_dag _ A₂.1, A₂.2⟩, kindCount_twoBool a ζ k l hq h₁,
    kindCount_twoBool a ζ k l hq h₂] at e
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [kindRootProb, kindLeafLate, kindLeafEarly, mul_zero, mul_one,
    Real.zero_rpow (hζ l).ne', Real.mul_rpow (ha k).le h2, Real.mul_rpow (ha l).le h2] at e
  have hk := (Real.rpow_pos_of_pos (ha k) (ζ k)).ne'
  have hl := (Real.rpow_pos_of_pos (ha l) (ζ l)).ne'
  have e' : a k ^ ζ k * a l ^ ζ l * ((1 / 2 : ℝ) ^ ζ k - (1 / 2) ^ ζ l) = 0 := by
    linear_combination -e
  exact half_rpow_injective (sub_eq_zero.1 ((mul_eq_zero.1 e').resolve_left (mul_ne_zero hk hl)))

end SafeAgents
