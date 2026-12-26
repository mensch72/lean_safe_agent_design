import Trial.Power.CountSMReadings
import Trial.Power.VersionsKindTime

/-!
# A count that reads kinds and durations: the rule of one kind, read on all models

The axioms that the two theorems on such counts share (`KindTimeBase`): with events of one kind only
the count is a count with durations, and one event at a time there is a rule for each kind. If the
count is known on the models with events of one kind only, and if the count at a state follows
from the kind and the duration of its event and from the chances and counts one event later, then it
is known on all models with events of any kinds (`kindShape_of_rec`). For the pairs of a state with
an event of the kind `k` are also those of a state in a model with events of the kind `k` only
(`kindTimeRec_pure`): a tree in which each successor has the duration 0 and enough goals below it to
have any given count. This needs that the own count at the duration 0 is the same for all kinds and
the least that there is. Axioms are read on the models of the domain only, so two counts that agree
there (`SameCount`) meet the same axioms.
-/

namespace SafeAgents

open Set

variable {n : ℕ} {St Ar Ah Γ κ : Type}

/-! ### The shared axioms, and counts that agree on the domain -/

/-- **What the two lists of axioms on a count with kinds and durations share**: with events of one
kind only the count is a count with durations, that is, it is a count of step G1 where every event
takes the time 1, and it has the shape `c(d) + δ(d) Σ q^ζ V(c)`; and the count at a state follows
from the kind and the duration of its event and from the pairs of its successors.

* `κ`: the kinds (implicit)
* `V`: the count

The result is that proposition. -/
structure KindTimeBase (V : KindTimeCountObject κ) : Prop where
  /-- for each kind alone, at unit durations: a count that meets (CN0) to (CN6) -/
  unit : ∀ k, AxiomG3CompatSM (V.pure k)
  /-- for each kind alone: the shape with a positive and monotone discount -/
  shape : ∀ k, AxiomDurShape (V.pure k)
  /-- one event at a time, with a rule for each kind -/
  oneEvent : AxiomRecKindTime V

/-- **Two counts agree on the domain**: on the acyclic graphs with singleton goals, with durations
at least 0 and the duration 1 at terminal states, with every labelling.

* `κ`: the kinds (implicit)
* `V`, `W`: the counts

The result is that proposition. -/
def SameCount (V W : KindTimeCountObject κ) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ) (lab : St → κ)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), durDagDomainT M d → IsPolicy M.robotMenu πr →
    V.val (SemiMarkovModel.ofDur M d) lab πr h s = W.val (SemiMarkovModel.ofDur M d) lab πr h s

namespace SameCount

variable {V W : KindTimeCountObject κ}

/-- agreement is symmetric.

* `κ`: the kinds (implicit)
* `V`, `W`: the counts (implicit)
* `e`: they agree on the domain

The result is `SameCount W V`. -/
theorem symm (e : SameCount V W) : SameCount W V := fun M d lab πr h s hD hπ =>
  (e M d lab πr h s hD hπ).symm

/-- what occurs for one count with events of one kind occurs for the other.

* `κ`: the kinds (implicit)
* `V`, `W`: the counts (implicit)
* `e`: they agree on the domain
* `k`: the kind (implicit)
* `w`, `m`, `v`: the duration, the pairs and the count (implicit)
* `r`: they occur for `V`

The result is that they occur for `W`. -/
theorem countRecD (e : SameCount V W) {k : κ} {w : ℝ} {m : Multiset (ℝ × ℝ)} {v : ℝ}
    (r : CountRecD (V.pure k) durDagDomainT w m v) : CountRecD (W.pure k) durDagDomainT w m v := by
  obtain ⟨n, St, Ar, Ah, Γ, M, d, πr, h, s, hD, hπ, hw, hm, hv⟩ := r
  refine ⟨n, St, Ar, Ah, Γ, M, d, πr, h, s, hD, hπ, hw, ?_, ?_⟩
  · rw [← hm]
    exact Multiset.map_congr rfl fun x _ =>
      congrArg (Prod.mk _) (e M d (fun _ => k) πr h x hD hπ).symm
  · rw [← hv]
    exact (e M d (fun _ => k) πr h s hD hπ).symm

/-- the shared axioms carry over to a count that agrees on the domain.

* `κ`: the kinds (implicit)
* `V`, `W`: the counts (implicit)
* `e`: they agree on the domain
* `hW`: `W` meets the shared axioms

The result is `KindTimeBase V`. -/
theorem base (e : SameCount V W) (hW : KindTimeBase W) : KindTimeBase V where
  unit k := by
    obtain ⟨V₁, h₁, h⟩ := hW.unit k
    exact ⟨V₁, h₁, fun M πr h' s hA => (e M (fun _ => 1) (fun _ => k) πr h' s
      ⟨hA.1, fun _ => zero_le_one, fun _ _ => rfl⟩ hA.2).trans (h M πr h' s hA)⟩
  shape k := by
    obtain ⟨c, δ, ζ, hδ, hm, hc, hS⟩ := hW.shape k
    exact ⟨c, δ, ζ, hδ, hm, hc, fun w m v r => hS w m v (e.countRecD r)⟩
  oneEvent := by
    have key : ∀ {k w m v}, KindTimeRecAt V k w m v → KindTimeRecAt W k w m v := by
      rintro k w m v ⟨n, St, Ar, Ah, Γ, M, d, lab, πr, h, s, hD, hπ, hk, hw, hm, hv⟩
      refine ⟨n, St, Ar, Ah, Γ, M, d, lab, πr, h, s, hD, hπ, hk, hw, ?_, ?_⟩
      · rw [← hm]
        exact Multiset.map_congr rfl fun x _ =>
          congrArg (Prod.mk _) (e M d lab πr h x hD hπ).symm
      · rw [← hv]
        exact (e M d lab πr h s hD hπ).symm
    exact fun k w m v v' r r' => hW.oneEvent k w m v v' (key r) (key r')

/-- what is read of a goal carries over to a count that agrees on the domain.

* `κ`: the kinds (implicit)
* `V`, `W`: the counts (implicit)
* `e`: they agree on the domain
* `β`: the type of what is read (implicit)
* `f`: what is read of a goal (implicit)
* `hW`: of a goal `W` reads only `f`

The result is `ReadsOnly f V`. -/
theorem readsOnly (e : SameCount V W) {β : Type} {f : KindGoal κ → β} (hW : ReadsOnly f W) :
    ReadsOnly f V := by
  intro n St Ar Ah Γ n' St' Ar' Ah' Γ' M M' d d' lab lab' πr πr' h h' s s' hD hD' hπ hπ' hg
  rw [e M d lab πr h s hD hπ, e M' d' lab' πr' h' s' hD' hπ']
  exact hW M M' d d' lab lab' πr πr' h h' s s' hD hD' hπ hπ' hg

end SameCount

/-- a count with a shape for each kind has, with events of one kind only, the shape of this kind.

* `κ`: the kinds (implicit)
* `c`, `δ`, `ζ`: the shape for each kind
* `k`: the kind

The result is that shape on the domain. -/
theorem kindShapeCount_shape (c δ : κ → ℝ → ℝ) (ζ : κ → ℝ) (k : κ) :
    G3ShapeWith ((kindShapeCount c δ ζ).pure k) durDagDomainT (c k) (δ k) (ζ k) :=
  g3ShapeWith_of_sub (fun hD => durDagDomainT_sub hD) (durShapeCount_shape (c k) (δ k) (ζ k))

/-- **The functions of a shape are determined by the count**: two shapes of one count, with own
count and discount different from 0 at the duration 1, agree at all durations at least 0.

* `V`: the count (implicit)
* `c`, `δ`, `ζ`, `c'`, `δ'`, `ζ'`: the two shapes (implicit)
* `hS`, `hS'`: `V` has both
* `hc1`: `c 1 ≠ 0`
* `hδ1`: `δ 1 ≠ 0`
* `x`: the duration (implicit)
* `hx`: `0 ≤ x`

The result is that the two shapes agree at `x`. -/
theorem durShape_unique {V : SMCountObject ℝ} {c δ c' δ' : ℝ → ℝ} {ζ ζ' : ℝ}
    (hS : G3ShapeWith V durDagDomainT c δ ζ) (hS' : G3ShapeWith V durDagDomainT c' δ' ζ')
    (hc1 : c 1 ≠ 0) (hδ1 : δ 1 ≠ 0) {x : ℝ} (hx : 0 ≤ x) : c x = c' x ∧ δ x = δ' x := by
  obtain ⟨-, d1, d2, d3⟩ := dur4_val 0 x 1
  have hd : ∀ i, 0 ≤ dur4 0 x 1 i := dur4_nonneg le_rfl hx zero_le_one
  obtain ⟨e3, e2, e1, -⟩ := chain4_vals hS hd d3
  obtain ⟨f3, f2, f1, -⟩ := chain4_vals hS' hd d3
  obtain ⟨-, -, d2', d3'⟩ := dur4_val 0 0 x
  have hd' : ∀ i, 0 ≤ dur4 0 0 x i := dur4_nonneg le_rfl le_rfl hx
  obtain ⟨g3, g2, -, -⟩ := chain4_vals hS hd' d3'
  obtain ⟨i3, i2, -, -⟩ := chain4_vals hS' hd' d3'
  rw [d1, e2, d2, e3] at e1
  rw [d1, f2, d2, f3] at f1
  rw [e3, d2] at e2
  rw [f3, d2] at f2
  rw [d2', g3] at g2
  rw [d2', i3] at i2
  have hc : c 1 = c' 1 := e3.symm.trans f3
  have h2 := e2.symm.trans f2
  have h1 := e1.symm.trans f1
  have h0 := g2.symm.trans i2
  rw [← hc] at h2 h1 h0
  have hδ : δ 1 = δ' 1 := mul_right_cancel₀ hc1 (add_left_cancel h2)
  rw [← hδ] at h1
  have hx' : (δ x - δ' x) * (δ 1 * c 1) = 0 := by linear_combination h1 - h0
  have hδx : δ x = δ' x :=
    sub_eq_zero.1 ((mul_eq_zero.1 hx').resolve_right (mul_ne_zero hδ1 hc1))
  refine ⟨?_, hδx⟩
  rw [hδx] at h0
  exact add_right_cancel h0

/-! ### The rule of one kind on all models -/

/-- the count with a shape for each kind is at least the least own count.

* `κ`: the kinds (implicit)
* `c`, `δ`, `ζ`: the shape for each kind (implicit)
* `b`: the least own count (implicit)
* `hb`: `0 ≤ b`
* `hcb`: `b ≤ c k d` for `d ≥ 0`
* `hδ`: `0 < δ k d` for `d ≥ 0`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `d`: the durations (implicit)
* `πr`: the robot's policy (implicit)
* `hD`: the model with these durations lies in the domain
* `hπ`: `πr` is a policy on the robot's menus
* `lab`: the kinds
* `h`: the human
* `s`: the state

The result is that `b` is at most the count at `s`. -/
theorem le_kindShapeCount {c δ : κ → ℝ → ℝ} {ζ : κ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hcb : ∀ k d, 0 ≤ d → b ≤ c k d) (hδ : ∀ k d, 0 ≤ d → 0 < δ k d)
    {M : RoundModel n St Ar Ah Γ ℝ} {d : St → ℝ} {πr : St → FinDist ℝ Ar}
    (hD : durDagDomainT M d) (hπ : IsPolicy M.robotMenu πr) (lab : St → κ) (h : Fin n) (s : St) :
    b ≤ (kindShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) lab πr h s := by
  suffices ∀ k s, M.rank s < k →
      b ≤ (kindShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) lab πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    rw [kindShapeCount_rec c δ ζ hD.1.1.form, durRule, Multiset.map_map]
    refine (hcb _ _ (hD.2.1 s)).trans (le_add_of_nonneg_right
      (mul_nonneg (hδ _ _ (hD.2.1 s)).le (Multiset.sum_nonneg fun y hy => ?_)))
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have hcc := RoundModel.mem_children.1 hx
    have := RoundModel.rank_lt_of_isChild hD.1.1.form hcc
    exact mul_nonneg (Real.rpow_nonneg (RoundModel.aimProb_nonneg hD.1.1 hπ hcc) _)
      (hb.trans (ih x (by omega)))

/-- **The pairs of any state occur with events of one kind only**: for a state `s`, a kind `k` and a
duration `w`, let every successor of `s` be given a value of at least `b`. Then some state with an
event of the kind `k` and the duration `w`, in a model with events of this kind only, has the same
pairs of chances and values, and its count is that of the shape of `k`. If `s` has no successor, `w`
has to be 1.

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `c`, `δ`, `ζ`: the shape for each kind (implicit)
* `b`: the own count at the duration 0 (implicit)
* `k`: the kind
* `hc0`: `c k 0 = b`
* `hc1`: `c k 1 = 1`
* `hδ`: `0 < δ k 0`
* `hζ`: `0 < ζ k`
* `hS`: with events of the kind `k` only `V` has this shape
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hM`: `M` is a model on an acyclic graph with singleton goals
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human
* `s`: the state
* `w`: the duration (implicit)
* `hw`: `0 ≤ w`
* `hw1`: `w = 1` if `s` is terminal
* `g`: the values
* `hg`: `b ≤ g x` for every state `x`

The result is that these pairs occur, with the count of the shape. -/
theorem kindTimeRec_pure {V : KindTimeCountObject κ} {c δ : κ → ℝ → ℝ} {ζ : κ → ℝ} {b : ℝ} (k : κ)
    (hc0 : c k 0 = b) (hc1 : c k 1 = 1) (hδ : 0 < δ k 0) (hζ : 0 < ζ k)
    (hS : G3ShapeWith (V.pure k) durDagDomainT (c k) (δ k) (ζ k)) {M : RoundModel n St Ar Ah Γ ℝ}
    {πr : St → FinDist ℝ Ar} (hM : M.SingletonDag) (hπ : IsPolicy M.robotMenu πr) (h : Fin n)
    (s : St) {w : ℝ} (hw : 0 ≤ w) (hw1 : M.terminal s = true → w = 1) (g : St → ℝ)
    (hg : ∀ x, b ≤ g x) :
    KindTimeRecAt V k w ((M.children s).val.map fun x => (M.aimProb πr h s x, g x))
      (durRule (c k) (δ k) (ζ k) w
        ((M.children s).val.map fun x => (M.aimProb πr h s x, g x))) := by
  classical
  -- how many goals below each successor, and their chances
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ x ∈ M.children s, (g x - b) / δ k 0)
  have ht0 : ∀ x, 0 ≤ (g x - b) / δ k 0 := fun x => div_nonneg (sub_nonneg.2 (hg x)) hδ.le
  have hN2 : (0 : ℝ) < N + 2 := by positivity
  have ht1 : ∀ x ∈ M.children s, (g x - b) / δ k 0 ≤ N + 2 := fun x hx =>
    (Finset.single_le_sum (f := fun x => (g x - b) / δ k 0) (fun y _ => ht0 y) hx).trans
      (hN.trans (by linarith))
  let ι : Type := M.children s
  let J : Type := Fin (N + 2)
  let q : ι → ℝ := fun x => M.aimProb πr h s x
  let r : ι → J → ℝ := fun x _ => ((g x - b) / δ k 0 / (N + 2)) ^ (1 / ζ k)
  have hchild : ∀ x : ι, M.IsChild s x := fun x => RoundModel.mem_children.1 x.2
  have hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1 := fun x =>
    ⟨RoundModel.aimProb_nonneg hM.1 hπ (hchild x), RoundModel.aimProb_le_one hM.1 hπ (hchild x).1⟩
  have hr : ∀ x j, 0 ≤ r x j ∧ r x j ≤ 1 := fun x j =>
    ⟨Real.rpow_nonneg (div_nonneg (ht0 x) hN2.le) _, Real.rpow_le_one (div_nonneg (ht0 x) hN2.le)
      ((div_le_one hN2).2 (ht1 x x.2)) (by positivity)⟩
  have hrζ : ∀ x j, r x j ^ ζ k = (g x - b) / δ k 0 / (N + 2) := fun x j => by
    show (((g x - b) / δ k 0 / (N + 2)) ^ (1 / ζ k)) ^ ζ k = _
    rw [← Real.rpow_mul (div_nonneg (ht0 x) hN2.le), one_div_mul_cancel hζ.ne', Real.rpow_one]
  have : Nontrivial J := inferInstanceAs (Nontrivial (Fin (N + 2)))
  let d' : Option (ι × Option J) → ℝ := fun x =>
    match x with
    | none => w
    | some (_, none) => 0
    | some (_, some _) => 1
  obtain ⟨hA, hπ'⟩ := twoModel_adm hq hr
  have hD : durDagDomainT (twoModel ι J q r) d' := by
    refine ⟨singletonTreeDomain_sub_dag _ hA, ?_, ?_⟩
    · rintro (_ | ⟨x, _ | j⟩)
      · exact hw
      · exact le_rfl
      · exact zero_le_one
    · rintro (_ | ⟨x, _ | j⟩) hx
      · refine hw1 ?_
        by_contra hs
        obtain ⟨x, hx'⟩ := RoundModel.exists_isChild hM.1 hπ (Bool.eq_false_iff.2 hs)
        have hk : (twoTree ι J).kids none = [] := List.isEmpty_iff.1 hx
        have := twoTree_kids_root (ι := ι) (κ := J)
        rw [hk] at this
        have hx₀ : (⟨x, RoundModel.mem_children.2 hx'⟩ : ι) ∈ (Finset.univ : Finset ι) :=
          Finset.mem_univ _
        have h2 : some ((⟨x, RoundModel.mem_children.2 hx'⟩ : ι), (none : Option J)) ∈
            (Finset.univ : Finset ι).val.map fun i => some (i, (none : Option J)) :=
          Multiset.mem_map_of_mem _ hx₀
        rw [← this] at h2
        exact Multiset.notMem_zero _ h2
      · exfalso
        have hk : (twoTree ι J).kids (some (x, none)) = [] := List.isEmpty_iff.1 hx
        have := twoTree_kids_child (ι := ι) (κ := J) x
        rw [hk] at this
        have h2 : some (x, some (0 : Fin (N + 2))) ∈
            (Finset.univ : Finset J).val.map fun j => some (x, some j) :=
          Multiset.mem_map_of_mem _ (Finset.mem_univ (0 : Fin (N + 2)))
        rw [← this] at h2
        exact Multiset.notMem_zero _ h2
      · rfl
  -- the counts on this tree
  set E : Option (ι × Option J) → ℝ := fun x =>
    (V.pure k).val (SemiMarkovModel.ofDur (twoModel ι J q r) d') unitPolicy 0 x with hE
  have key : ∀ x, E x = durRule (c k) (δ k) (ζ k) (d' x)
      (((twoModel ι J q r).children x).val.map fun y =>
        ((twoModel ι J q r).aimProb unitPolicy 0 x y, E y)) := fun x =>
    hS _ _ _ ⟨1, _, _, _, _, twoModel ι J q r, d', unitPolicy, 0, x, hD, hπ', rfl, rfl, rfl⟩
  have eleaf : ∀ x j, E (some (x, some j)) = 1 := fun x j => by
    rw [key, twoModel_children_val, twoTree_kids_leaf]
    simp [durRule, d', hc1]
  have echild : ∀ x, E (some (x, none)) = g x := fun x => by
    rw [key, twoModel_children_val, twoTree_kids_child, Multiset.map_map]
    simp only [durRule, Function.comp_def, twoModel_aimProb_child, eleaf, Multiset.map_map, hrζ,
      mul_one, Multiset.map_const', Multiset.sum_replicate, Finset.card_val, Finset.card_univ]
    show c k 0 + δ k 0 * (Fintype.card (Fin (N + 2)) • ((g x - b) / δ k 0 / (N + 2))) = g x
    rw [hc0, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have haim : ∀ x : ι, (twoModel ι J q r).aimProb unitPolicy 0 none (some (x, none)) =
      M.aimProb πr h s x := fun x => by
    rcases subsingleton_or_nontrivial ι with hι | hι
    · rw [twoModel_aimProb_root_one]
      refine (RoundModel.aimProb_only hM.1 hM.2.1 hπ (hchild x) fun y hy => ?_).symm
      exact congrArg Subtype.val
        (Subsingleton.elim (⟨y, RoundModel.mem_children.2 hy⟩ : ι) x)
    · exact twoModel_aimProb_root x
  have hpairs : (((twoModel ι J q r).children none).val.map fun y =>
      ((twoModel ι J q r).aimProb unitPolicy 0 none y, E y)) =
      (M.children s).val.map fun x => (M.aimProb πr h s x, g x) := by
    rw [twoModel_children_val, twoTree_kids_root, Multiset.map_map]
    simp only [Function.comp_def, haim, echild]
    show (Finset.univ : Finset (M.children s)).val.map
      (fun x => (M.aimProb πr h s x.1, g x.1)) = _
    rw [Finset.univ_eq_attach, Finset.attach_val]
    exact Multiset.attach_map_val' (M.children s).val fun x => (M.aimProb πr h s x, g x)
  refine ⟨1, _, _, _, _, twoModel ι J q r, d', fun _ => k, unitPolicy, 0, none, hD, hπ', rfl, rfl,
    hpairs, ?_⟩
  rw [← hpairs]
  exact key none

/-- **The rule of one kind gives the count on all models**: let `V` have the shape `c k`, `δ k`,
`ζ k` on the models with events of the kind `k` only, for each `k`, and let the count at a state
follow from the kind and the duration of its event and from the pairs of its successors. If the own
count at the duration 0 is the same for all kinds, at least 0, and the least own count, `V` is the
count with this shape for each kind on every model of the domain, with every labelling.

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `c`, `δ`, `ζ`: the shape for each kind (implicit)
* `b`: the own count at the duration 0 (implicit)
* `hb`: `0 ≤ b`
* `hc0`: `c k 0 = b` for every kind
* `hcb`: `b ≤ c k d` for `d ≥ 0`
* `hc1`: `c k 1 = 1` for every kind
* `hδ`: `0 < δ k d` for `d ≥ 0`
* `hζ`: `0 < ζ k` for every kind
* `hS`: with events of the kind `k` only `V` has the shape of `k`
* `hR`: one event at a time, with a rule for each kind
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `d`: the durations (implicit)
* `πr`: the robot's policy (implicit)
* `hD`: the model with these durations lies in the domain
* `hπ`: `πr` is a policy on the robot's menus
* `lab`: the kinds
* `h`: the human
* `s`: the state

The result is the equality of the two counts at `s`. -/
theorem kindShape_of_rec {V : KindTimeCountObject κ} {c δ : κ → ℝ → ℝ} {ζ : κ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hc0 : ∀ k, c k 0 = b) (hcb : ∀ k d, 0 ≤ d → b ≤ c k d) (hc1 : ∀ k, c k 1 = 1)
    (hδ : ∀ k d, 0 ≤ d → 0 < δ k d) (hζ : ∀ k, 0 < ζ k)
    (hS : ∀ k, G3ShapeWith (V.pure k) durDagDomainT (c k) (δ k) (ζ k)) (hR : AxiomRecKindTime V)
    {M : RoundModel n St Ar Ah Γ ℝ} {d : St → ℝ} {πr : St → FinDist ℝ Ar}
    (hD : durDagDomainT M d) (hπ : IsPolicy M.robotMenu πr) (lab : St → κ) (h : Fin n) (s : St) :
    V.val (SemiMarkovModel.ofDur M d) lab πr h s =
      (kindShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) lab πr h s := by
  suffices ∀ k s, M.rank s < k → V.val (SemiMarkovModel.ofDur M d) lab πr h s =
      (kindShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) lab πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    have hreal := kindTimeRec_pure (V := V) (lab s) (hc0 _) (hc1 _) (hδ _ 0 le_rfl) (hζ _)
      (hS (lab s)) hD.1 hπ h s (hD.2.1 s) (hD.2.2 s)
      (fun x => (kindShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) lab πr h x)
      (fun x => le_kindShapeCount hb hcb hδ hD hπ lab h x)
    rw [kindShapeCount_rec c δ ζ hD.1.1.form]
    refine hR (lab s) (d s) _ _ _ ⟨n, St, Ar, Ah, Γ, M, d, lab, πr, h, s, hD, hπ, rfl, rfl, ?_, rfl⟩
      hreal
    refine Multiset.map_congr rfl fun x hx => ?_
    have := RoundModel.rank_lt_of_isChild hD.1.1.form (RoundModel.mem_children.1 hx)
    rw [ih x (by omega)]

end SafeAgents
