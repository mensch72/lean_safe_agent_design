import SafeAgents.Power.Axioms.CountSMFold
import Trial.Power.CountInfoB4

/-!
# Trial: events of different kinds, 2: a rule for each kind of event (wave 12)

Question B4 for events of different kinds within one model (step (g) of
`notes/phase-a-g-semimarkov.md`, Section 5): may a count treat events by their kind, for example by
who decides, and leave some kinds out? A kind is a label on the round that starts at a state, given
to the count as an argument (as the choice of events in `Trial/Power/CountInfoB4.lean`).

* **Counts that read kinds** (`KindCountObject`), with two axioms: each kind alone is counted as in
  step G1 (`AxiomKindPure`: on the models all of whose events are of one kind the count meets (CN0)
  to (CN6)), and REC with a rule for each kind (`AxiomRecKind`: the count at a state is a function
  of its kind and of the pairs of its successors).
* **The form** (`kindCount a ζ`, `firstTheoremCountKindRule`): the two axioms hold together only for
  `V(s) = 1 + Σ_c (a_k q(s, c))^(ζ_k) V(c)`, `k` the kind of the round from `s`: every event of
  every kind is a goal and counts 1. No kind can be left out; a kind has a discount and an exponent.
* **One rule**: with one rule for all kinds the label has no effect (`eventCount_eq_of_rec`).

That (C1) makes the exponents agree and leaves the discounts free is in
`Trial/Power/CountKindExp.lean` and `Trial/Power/CountKindThm.lean`.

**Status**: every claim is proved in Lean, with the standard axioms only; the definitions are for
review.
-/

namespace SafeAgents

variable {n : ℕ} {St Ar Ah Γ κ : Type}

/-! ### Counts that read the kinds of the events -/

/-- **A count that reads the kinds of the events**: a function of the model, of the kind of the
round that starts at each state (who decides in it, which sub-round it is), of the robot's policy,
the human and the state. The kinds may depend on the human whose count it is, as "own event" does,
since the labelling is an argument. The kind at a terminal state is never used.

* `κ`: the kinds

The result is the type of such counts. -/
structure KindCountObject (κ : Type) where
  /-- the count of the human at the state, for the labelling of the states with kinds -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type}, RoundModel n St Ar Ah Γ ℝ → (St → κ) →
    (St → FinDist ℝ Ar) → Fin n → St → ℝ

/-- the count on the models all of whose events are of the kind `k`.

* `κ`: the kinds (implicit)
* `V`: the count
* `k`: the kind

The result is a count on the Round domain. -/
def KindCountObject.pure (V : KindCountObject κ) (k : κ) : RoundCountObject ℝ where
  val M πr h s := V.val M (fun _ => k) πr h s

/-- **Every kind alone is counted as in step G1**: on the models all of whose events are of one kind
the count meets (CN0) to (CN6) on 𝒟₁, for each kind. The axioms of G1 do not ask who decides in a
round, so they hold for the models with events of one kind too.

* `κ`: the kinds (implicit)
* `V`: the count

The result is that proposition. -/
def AxiomKindPure (V : KindCountObject κ) : Prop :=
  ∀ k, AxiomCN0 (V.pure k) singletonDagDomain ∧ AxiomCN1 (V.pure k) singletonDagDomain ∧
    AxiomCN2 (V.pure k) singletonDagDomain ∧ AxiomCN3 (V.pure k) singletonDagDomain ∧
    AxiomCN4 (V.pure k) singletonDagDomain ∧ AxiomCN5 (V.pure k) singletonDagDomain ∧
    AxiomCN6 (V.pure k) singletonDagDomain

/-- **The count against the kind and the pairs of the successors, as far as the situations realise
it**: some admissible model of 𝒟₁ with some labelling has a state of the kind `k` with the pairs `m`
of its successors and the count `v`.

* `κ`: the kinds (implicit)
* `V`: the count
* `k`: the kind of the round from the state
* `m`: the pairs `(q(s, c), V(c))` of the successors
* `v`: the count at the state

The result is that proposition. -/
def KindRecAt (V : KindCountObject κ) (k : κ) (m : Multiset (ℝ × ℝ)) (v : ℝ) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ ℝ) (lab : St → κ)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm singletonDagDomain M πr ∧ lab s = k ∧
      ((M.children s).val.map fun c => (M.aimProb πr h s c, V.val M lab πr h c)) = m ∧
      V.val M lab πr h s = v

/-- **REC with a rule for each kind**: the count at a state is a function of the kind of its round
and of the pairs of its successors, one function per kind for all models and labellings.

* `κ`: the kinds (implicit)
* `V`: the count

The result is that proposition. -/
def AxiomRecKind (V : KindCountObject κ) : Prop :=
  ∀ (k : κ) (m : Multiset (ℝ × ℝ)) (v v' : ℝ), KindRecAt V k m v → KindRecAt V k m v' → v = v'

/-- **The count with the rule of N2 for each kind**: at a state whose round is of the kind `k`,
`V(s) = 1 + Σ_c (a_k q(s, c))^(ζ_k) V(c)`.

* `κ`: the kinds (implicit)
* `a`, `ζ`: the discount and the exponent of each kind

The result is a count that reads the kinds. -/
noncomputable def kindCount (a ζ : κ → ℝ) : KindCountObject κ where
  val M lab πr h s := M.stateVal πr h (fun x => n2Rule (a (lab x)) (ζ (lab x))) s

/-! ### The form -/

/-- the recursion of the count with a rule for each kind.

* `κ`: the kinds (implicit)
* `a`, `ζ`: the discounts and the exponents
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `lab`: the kinds
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is the value at `s` as the rule of the kind of `s` at the pairs of its successors. -/
theorem kindCount_rec (a ζ : κ → ℝ) {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (lab : St → κ) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (kindCount a ζ).val M lab πr h s = n2Rule (a (lab s)) (ζ (lab s))
      ((M.children s).val.map fun c =>
        (M.aimProb πr h s c, (kindCount a ζ).val M lab πr h c)) :=
  RoundModel.stateVal_eq hM πr h _ s

/-- with events of one kind the count with a rule for each kind is N2 with the discount and the
exponent of this kind.

* `κ`: the kinds (implicit)
* `a`, `ζ`: the discounts and the exponents
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `k`: the kind
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is `(kindCount a ζ).val M (fun _ => k) πr h s = (n2Count (a k) (ζ k)).val M πr h s`. -/
theorem kindCount_pure (a ζ : κ → ℝ) {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (k : κ) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (kindCount a ζ).val M (fun _ => k) πr h s = (n2Count (a k) (ζ k)).val M πr h s :=
  (RoundModel.stateVal_unique hM πr h _ (fun s => (n2Count (a k) (ζ k)).val M πr h s)
    (fun s => n2Count_val (a k) (ζ k) hM πr h s) s).symm

/-- the count with a rule for each kind is at least 1, for discounts at least 0.

* `κ`: the kinds (implicit)
* `a`: the discounts (implicit)
* `ζ`: the exponents
* `ha`: `0 ≤ a k` for every kind
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of `M`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `lab`: the kinds
* `h`: the human
* `s`: the state

The result is `1 ≤ (kindCount a ζ).val M lab πr h s`. -/
theorem one_le_kindCount {a : κ → ℝ} (ζ : κ → ℝ) (ha : ∀ k, 0 ≤ a k)
    {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (lab : St → κ) (h : Fin n) (s : St) :
    1 ≤ (kindCount a ζ).val M lab πr h s := by
  suffices ∀ k s, M.rank s < k → 1 ≤ (kindCount a ζ).val M lab πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    rw [kindCount_rec a ζ hM.form, n2Rule, Multiset.map_map]
    refine le_add_of_nonneg_right (Multiset.sum_nonneg fun y hy => ?_)
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hy
    have hcc := RoundModel.mem_children.1 hc
    have := RoundModel.rank_lt_of_isChild hM.form hcc
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (ha _)
      (RoundModel.aimProb_nonneg (h := h) hM hπ hcc)) _) (zero_le_one.trans (ih c (by omega)))

/-- **The pairs of a state with any values at least 1 are those of a state of a tree**, for N2: the
pairs `(q(s, c), g c)` of the successors of a state of an acyclic graph are realised on 𝒟₀
(`n2Count_pairs_on_tree` with a function `g` in place of the count).

* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: they are admissible for 𝒟₁
* `h`: the human
* `s`: the state
* `g`: the values
* `hg`: `1 ≤ g c` for every successor `c`

The result is that the pairs are realised, with some count. -/
theorem kindPairs_on_tree {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) {M : RoundModel n St Ar Ah Γ ℝ}
    {πr : St → FinDist ℝ Ar} (hA : Adm singletonDagDomain M πr) (h : Fin n) (s : St) (g : St → ℝ)
    (hg : ∀ c, 1 ≤ g c) :
    ∃ v, CountRecAt (n2Count a ζ) singletonTreeDomain
      ((M.children s).val.map fun c => (M.aimProb πr h s c, g c)) v := by
  obtain ⟨r0, r1, r2, r3, r4, -, -⟩ := n2Count_axioms ha hζ singletonTreeDomain_sub
  have hM : M.WF := hA.1.1
  by_cases hleaf : ∀ c, ¬ M.IsChild s c
  · have hch : M.children s = ∅ := Finset.eq_empty_of_forall_notMem fun c hc =>
      hleaf c (RoundModel.mem_children.1 hc)
    rw [hch]
    exact n2Count_treeLeaf ha hζ
  push Not at hleaf
  obtain ⟨c₀, hc₀⟩ := hleaf
  refine countReal_gen r0 r2 r3 r4.1 r4.2 r1 _ ?_ ?_
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp
    have hcc := RoundModel.mem_children.1 hc
    exact ⟨RoundModel.aimProb_nonneg hM hA.2 hcc, RoundModel.aimProb_le_one hM hA.2 hcc.1, hg c⟩
  · by_cases honly : ∀ c, M.IsChild s c → c = c₀
    · right
      have hset : M.children s = {c₀} := Finset.eq_singleton_iff_unique_mem.2
        ⟨RoundModel.mem_children.2 hc₀, fun c hc => honly c (RoundModel.mem_children.1 hc)⟩
      refine ⟨_, hg c₀, ?_⟩
      rw [hset, Finset.singleton_val, Multiset.map_singleton,
        RoundModel.aimProb_only hM hA.1.2.1 hA.2 (h := h) hc₀ honly]
      rfl
    · left
      push Not at honly
      obtain ⟨c₁, hc₁, hne⟩ := honly
      rw [Multiset.card_map, Finset.card_val]
      exact Finset.one_lt_card.2 ⟨c₁, RoundModel.mem_children.2 hc₁, c₀,
        RoundModel.mem_children.2 hc₀, hne⟩

/-- **REC with a rule for each kind gives the form**: a count that is N2 with `a k, ζ k > 0` on the
models with events of the kind `k` only, for each `k`, and meets REC with a rule for each kind, is
`kindCount a ζ` on every model of 𝒟₁ with every labelling: the rule of a kind is read off from the
models with events of this kind only.

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `a`, `ζ`: the discounts and the exponents (implicit)
* `ha`, `hζ`: they are positive
* `hP`: `V` is N2 with `a k`, `ζ k` on the models with events of the kind `k` only
* `hR`: `AxiomRecKind V`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: they are admissible for 𝒟₁
* `lab`: the kinds
* `h`: the human
* `s`: the state

The result is `V.val M lab πr h s = (kindCount a ζ).val M lab πr h s`. -/
theorem kindCount_of_rec {V : KindCountObject κ} {a ζ : κ → ℝ} (ha : ∀ k, 0 < a k)
    (hζ : ∀ k, 0 < ζ k)
    (hP : ∀ (k : κ) {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm singletonDagDomain M πr →
      (V.pure k).val M πr h s = (n2Count (a k) (ζ k)).val M πr h s)
    (hR : AxiomRecKind V) {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
    (hA : Adm singletonDagDomain M πr) (lab : St → κ) (h : Fin n) (s : St) :
    V.val M lab πr h s = (kindCount a ζ).val M lab πr h s := by
  suffices ∀ k s, M.rank s < k → V.val M lab πr h s = (kindCount a ζ).val M lab πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    obtain ⟨v, n', St', Ar', Ah', Γ', M', πr', h', s', hA', hm', hv'⟩ :=
      kindPairs_on_tree (ha (lab s)) (hζ (lab s)) hA h s
        (fun c => (kindCount a ζ).val M lab πr h c)
        fun c => one_le_kindCount ζ (fun k => (ha k).le) hA.1.1 hA.2 lab h c
    have hA₁ : Adm singletonDagDomain M' πr' := ⟨singletonTreeDomain_sub_dag M' hA'.1, hA'.2⟩
    have hrule : (kindCount a ζ).val M lab πr h s = v := by
      rw [kindCount_rec a ζ hA.1.1.form, ← hm', ← hv', n2Count_val _ _ hA₁.1.1.form]
    rw [hrule]
    refine hR (lab s) _ _ _ ⟨n, St, Ar, Ah, Γ, M, lab, πr, h, s, hA, rfl, rfl, rfl⟩
      ⟨n', St', Ar', Ah', Γ', M', fun _ => lab s, πr', h', s', hA₁, rfl, ?_,
        (hP (lab s) M' πr' h' s' hA₁).trans hv'⟩
    have e₁ : ((M.children s).val.map fun c => (M.aimProb πr h s c, V.val M lab πr h c)) =
        (M.children s).val.map fun c =>
          (M.aimProb πr h s c, (kindCount a ζ).val M lab πr h c) := by
      refine Multiset.map_congr rfl fun c hc => ?_
      have := RoundModel.rank_lt_of_isChild hA.1.1.form (RoundModel.mem_children.1 hc)
      rw [ih c (by omega)]
    rw [e₁, ← hm']
    exact Multiset.map_congr rfl fun c _ =>
      congrArg (Prod.mk _) (hP (lab s) M' πr' h' c hA₁)

/-- **The form of a count that reads kinds** (question B4 for kinds of events): if every kind alone
is counted as in step G1 and REC holds with a rule for each kind, then on every model of 𝒟₁ with
every labelling `V(s) = 1 + Σ_c (a_k q(s, c))^(ζ_k) V(c)`, `k` the kind of the round from `s`. So
every event of every kind is a goal with the weight 1; leaving a kind out breaks one of the two.

**Status**: proved in Lean (`firstTheoremCountKindRule`).

The result is the proposition. -/
def FirstTheoremCountKindRule : Prop :=
  ∀ (κ : Type) (V : KindCountObject κ), AxiomKindPure V → AxiomRecKind V →
    ∃ a ζ : κ → ℝ, (∀ k, 0 < a k) ∧ (∀ k, 0 < ζ k) ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (lab : St → κ)
        (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm singletonDagDomain M πr →
        V.val M lab πr h s = (kindCount a ζ).val M lab πr h s

/-- `FirstTheoremCountKindRule` holds: G1 gives N2 with `a_k`, `ζ_k` for each kind alone
(`firstTheoremCountGraphN2`), and REC carries the rules to all labellings (`kindCount_of_rec`).

The result is `FirstTheoremCountKindRule`. -/
theorem firstTheoremCountKindRule : FirstTheoremCountKindRule := by
  intro κ V hP hR
  have H := fun k => firstTheoremCountGraphN2 (V.pure k) (hP k).1 (hP k).2.1 (hP k).2.2.1
    (hP k).2.2.2.1 (hP k).2.2.2.2.1 (hP k).2.2.2.2.2.1 (hP k).2.2.2.2.2.2
  choose a ζ ha hζ hV using H
  exact ⟨a, ζ, ha, hζ, fun M lab πr h s hA =>
    kindCount_of_rec ha hζ (fun k _ _ _ _ _ M πr h s hA => hV k M πr h s hA) hR hA lab h s⟩

end SafeAgents
