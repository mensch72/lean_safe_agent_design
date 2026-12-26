import SafeAgents.Power.Axioms.CountTreeTwo
import SafeAgents.Power.Axioms.LemmaMD

/-!
# The form of the count on 𝒟₀: `V_θ`, and N2 under homogeneity

Step J5 of `notes/phase-a-g-semimarkov.md`, Section 6: the theorem of the note's Section 4.3 on
the domain `singletonTreeDomain`, in the readings of `SafeAgents/Power/Axioms/CountTree.lean`.

* **The realised rule**: `countR V m`, the count that the domain realises with the pairs `m`
  (unique under (CN1), `countR_eq`), and the term of a successor `countG V q x`, the count of
  `{(q, x), (0, 1)}` less 1.
* **Decomposition** (`countR_decomp`): with (CN2) and (CN3), the realised count of a multiset of
  at least two pairs is `1 + ∑ countG`, wherever the multisets used are realised; a lone pair has
  `q = 1` (`countRecAt_single`) and the count `1 + countG V 1 x` (`countR_single`); the term
  vanishes at `q = 0` (`countG_zero`).
* **Realisation** in two-level tree models (`SafeAgents/Power/Axioms/CountTreeTwo.lean`): every
  multiset of pairs with leaves as successors (`countReal_fan`), and then every multiset of pairs
  `(q, x)` with `q ∈ [0, 1]`, `x ≥ 1` (`countReal_gen`).
* **The form** (`countG_form`): `countG V q x = (a q)^ζ (θ + x − 1)`; the proof follows the note:
  the merge of two sets of leaves gives the additive equation (`countG_affine`), the exchange of
  a leaf between two children gives the multiplicative one, and Lemma M (`lemmaM`) the powers.
* `FirstTheoremCountTree` (`firstTheoremCountTree`) and `FirstTheoremCountTreeN2`
  (`firstTheoremCountTreeN2`), moved verbatim from `Trial/Power/CountTree.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the domain 𝒟₀ of the bridge G0 (`singletonTreeDomain`). -/
local notation "𝒟₀" => singletonTreeDomain

open Classical in
/-- **The realised count of a multiset of pairs**: a count that `V` takes at a state of a model
of 𝒟₀ whose successors have the pairs `m` (chosen), and 0 if there is none.  Under (CN1) it is
the only one (`countR_eq`).

* `V`: the count
* `m`: the multiset of the pairs `(q, V(c))`

The result is a real. -/
noncomputable def countR (V : RoundCountObject ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  if h : ∃ v, CountRecAt V 𝒟₀ m v then h.choose else 0

/-- **The term of a successor**: the realised count of `{(q, x), (0, 1)}` less 1, the term
`G(q, x)` of the note's Section 4.3.

* `V`: the count
* `q`: the aim probability of the successor
* `x`: its count

The result is `countR V {(q, x), (0, 1)} - 1`. -/
noncomputable def countG (V : RoundCountObject ℝ) (q x : ℝ) : ℝ :=
  countR V ((q, x) ::ₘ (0, 1) ::ₘ 0) - 1

/-- **Pairs in a range**: every pair `(q, x)` of `m` has `q ∈ [0, 1]` and `x ∈ S`.

* `S`: the range of the counts
* `m`: the multiset of pairs

The result is a proposition. -/
def PairsIn (S : Set ℝ) (m : Multiset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ m, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 ∈ S

/-- **The realisable multisets with counts in a range**: every multiset of pairs in `[0, 1] × S`
with at least two pairs, or a lone pair `(1, x)`, is realised by `V` on 𝒟₀.

* `V`: the count
* `S`: the range of the counts

The result is a proposition. -/
def CountRealOn (V : RoundCountObject ℝ) (S : Set ℝ) : Prop :=
  ∀ m, PairsIn S m → (2 ≤ Multiset.card m ∨ ∃ x ∈ S, m = (1, x) ::ₘ 0) →
    ∃ v, CountRecAt V 𝒟₀ m v

section Decomp

variable {V : RoundCountObject ℝ}

/-- the realised count of a realised multiset is realised.

* `V`: the count (implicit)
* `m`: the multiset (implicit)
* `h`: some count is realised with `m`

The result is `CountRecAt V 𝒟₀ m (countR V m)`. -/
theorem countR_spec {m : Multiset (ℝ × ℝ)} (h : ∃ v, CountRecAt V 𝒟₀ m v) :
    CountRecAt V 𝒟₀ m (countR V m) := by
  classical
  unfold countR
  split
  · next h' => exact h'.choose_spec
  · contradiction

/-- under (CN1) the realised count is the count of every realisation.

* `V`: the count (implicit)
* `h1`: `AxiomCN1 V 𝒟₀`
* `m`: the multiset (implicit)
* `v`: the count (implicit)
* `h`: `CountRecAt V 𝒟₀ m v`

The result is `countR V m = v`. -/
theorem countR_eq (h1 : AxiomCN1 V 𝒟₀) {m : Multiset (ℝ × ℝ)} {v : ℝ}
    (h : CountRecAt V 𝒟₀ m v) : countR V m = v :=
  h1 m _ _ (countR_spec ⟨v, h⟩) h

/-- `PairsIn` of a pair added to a multiset.

* `S`: the range (implicit)
* `p`: the pair (implicit)
* `m`: the multiset (implicit)
* `hp`: `0 ≤ p.1 ≤ 1` and `p.2 ∈ S`
* `hm`: `PairsIn S m`

The result is `PairsIn S (p ::ₘ m)`. -/
theorem PairsIn.cons {S : Set ℝ} {p : ℝ × ℝ} {m : Multiset (ℝ × ℝ)}
    (hp : 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 ∈ S) (hm : PairsIn S m) : PairsIn S (p ::ₘ m) := by
  intro p' hp'
  rcases Multiset.mem_cons.1 hp' with rfl | hp'
  · exact hp
  · exact hm p' hp'

/-- `PairsIn` of the empty multiset.

* `S`: the range

The result is `PairsIn S 0`. -/
theorem pairsIn_zero (S : Set ℝ) : PairsIn S 0 := fun _ hp => absurd hp (Multiset.notMem_zero _)

/-- `PairsIn` of the rest of a multiset.

* `S`: the range (implicit)
* `p`: the pair (implicit)
* `m`: the multiset (implicit)
* `h`: `PairsIn S (p ::ₘ m)`

The result is `PairsIn S m ∧ (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 ∈ S)`. -/
theorem PairsIn.of_cons {S : Set ℝ} {p : ℝ × ℝ} {m : Multiset (ℝ × ℝ)}
    (h : PairsIn S (p ::ₘ m)) : PairsIn S m ∧ (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 ∈ S) :=
  ⟨fun p' hp' => h p' (Multiset.mem_cons_of_mem hp'), h p (Multiset.mem_cons_self _ _)⟩

/-- **a lone successor has the aim probability 1** in 𝒟₀: a realised multiset of one pair
`(q, x)` has `q = 1`.

* `V`: the count (implicit)
* `q`, `x`, `v`: the pair and the count (implicit)
* `h`: `CountRecAt V 𝒟₀ {(q, x)} v`

The result is `q = 1`. -/
theorem countRecAt_single {q x v : ℝ} (h : CountRecAt V 𝒟₀ ((q, x) ::ₘ 0) v) : q = 1 := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, h', s, hA, hm, -⟩ := h
  have hT : M.SingletonTree := hA.1
  unfold childPairs at hm
  obtain ⟨c, hc⟩ : ∃ c, (M.children s).val = c ::ₘ 0 := by
    have := congrArg Multiset.card hm
    rw [Multiset.card_map] at this
    exact Multiset.card_eq_one.1 (this.trans (by simp))
  rw [hc, Multiset.map_cons, Multiset.map_zero] at hm
  have hq := (Prod.mk.inj ((Multiset.cons_inj_left 0).1 hm)).1
  have hcc : M.IsChild s c := RoundModel.mem_children.1 (by rw [← Finset.mem_val, hc]; simp)
  rw [← hq]
  refine RoundModel.aimProb_only hT.1 hT.2.1 hA.2 hcc fun c' hc' => ?_
  have := RoundModel.mem_children.2 hc'
  rw [← Finset.mem_val, hc] at this
  simpa using this

/-- under (CN0) the empty multiset has the realised count 1.

* `V`: the count (implicit)
* `h0`: `AxiomCN0 V 𝒟₀`
* `v`: the count (implicit)
* `h`: `CountRecAt V 𝒟₀ 0 v`

The result is `v = 1`. -/
theorem countRecAt_zero (h0 : AxiomCN0 V 𝒟₀) {v : ℝ} (h : CountRecAt V 𝒟₀ 0 v) : v = 1 := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, h', s, hA, hm, rfl⟩ := h
  apply h0 M πr h' s hA
  intro c hc
  unfold childPairs at hm
  have hz : (M.children s).val = 0 := Multiset.map_eq_zero.1 hm
  have hmem := RoundModel.mem_children.2 hc
  rw [← Finset.mem_val, hz] at hmem
  exact Multiset.notMem_zero _ hmem

variable (h2 : AxiomCN2 V 𝒟₀) (h3 : AxiomCN3 V 𝒟₀) {S : Set ℝ} (hS : (1 : ℝ) ∈ S)
  (hR : CountRealOn V S)
include h2 h3 hS hR

/-- **The decomposition of the realised count** (the note's Section 4.3, first step): with
(CN2) and (CN3), the realised count of a multiset of at least two pairs in `[0, 1] × S` is
`1 + ∑ G(q, x)`, where the multisets used are realised.

* `V`: the count (implicit)
* `h2`: `AxiomCN2 V 𝒟₀`
* `h3`: `AxiomCN3 V 𝒟₀`
* `S`: the range of the counts (implicit)
* `hS`: `1 ∈ S`
* `hR`: `CountRealOn V S`
* `m`: the multiset
* `hm`: `PairsIn S m`
* `hc`: `2 ≤ card m`

The result is `countR V m = 1 + ∑_{(q, x) ∈ m} countG V q x`. -/
theorem countR_decomp (m : Multiset (ℝ × ℝ)) (hm : PairsIn S m) (hc : 2 ≤ Multiset.card m) :
    countR V m = 1 + (m.map fun p => countG V p.1 p.2).sum := by
  have z : (0 : ℝ) ≤ ((0 : ℝ), (1 : ℝ)).1 ∧ ((0 : ℝ), (1 : ℝ)).1 ≤ 1 ∧ ((0 : ℝ), (1 : ℝ)).2 ∈ S :=
    ⟨le_rfl, zero_le_one, hS⟩
  have hrec : ∀ m', PairsIn S m' → 2 ≤ Multiset.card m' → CountRecAt V 𝒟₀ m' (countR V m') :=
    fun m' h₁ h₂ => countR_spec (hR m' h₁ (Or.inl h₂))
  induction m using Multiset.induction_on with
  | empty => simp at hc
  | cons p m ih =>
    obtain ⟨hm', hp⟩ := hm.of_cons
    rcases Nat.lt_or_ge (Multiset.card m) 2 with hlt | hge
    · have h1 : Multiset.card m = 1 := by rw [Multiset.card_cons] at hc; omega
      obtain ⟨p', rfl⟩ := Multiset.card_eq_one.1 h1
      rw [← Multiset.cons_zero]
      have hp' := (hm'.of_cons).2
      have hm₁ : PairsIn S (p ::ₘ (0, 1) ::ₘ 0) := (pairsIn_zero S).cons z |>.cons hp
      have hm₂ : PairsIn S (p' ::ₘ (0, 1) ::ₘ 0) := (pairsIn_zero S).cons z |>.cons hp'
      have hB : (p ::ₘ (0, 1) ::ₘ 0) + (p' ::ₘ (0, 1) ::ₘ 0) =
          (0, 1) ::ₘ (0, 1) ::ₘ p ::ₘ p' ::ₘ 0 := by
        simp only [Multiset.cons_add, Multiset.zero_add]
        rw [Multiset.cons_swap p (0, 1), Multiset.cons_swap p' (0, 1),
          Multiset.cons_swap p (0, 1)]
      have hP2 : PairsIn S (p ::ₘ p' ::ₘ 0) := (pairsIn_zero S).cons hp' |>.cons hp
      have hP3 : PairsIn S ((0, 1) ::ₘ p ::ₘ p' ::ₘ 0) := hP2.cons z
      have hP4 : PairsIn S ((0, 1) ::ₘ (0, 1) ::ₘ p ::ₘ p' ::ₘ 0) := hP3.cons z
      have e3a := h3 _ _ _ _ (hrec _ hP3 (by simp)) (hrec _ hP2 (by simp))
      have e3b := h3 _ _ _ _ (hrec _ hP4 (by simp)) (hrec _ hP3 (by simp))
      have e2 := h2 _ _ _ _ _ (hrec _ hm₁ (by simp)) (hrec _ hm₂ (by simp))
        (by rw [hB]; exact hrec _ hP4 (by simp))
      simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
        countG, Prod.mk.eta]
      linarith
    · have hP1 : PairsIn S (p ::ₘ (0, 1) ::ₘ 0) := (pairsIn_zero S).cons z |>.cons hp
      have hA : (p ::ₘ (0, 1) ::ₘ 0) + m = (0, 1) ::ₘ p ::ₘ m := by
        rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add, Multiset.cons_swap]
      have hPA : PairsIn S ((0, 1) ::ₘ p ::ₘ m) := (hm'.cons hp).cons z
      have hPm : PairsIn S (p ::ₘ m) := hm'.cons hp
      have e2 := h2 _ m _ _ _ (hrec _ hP1 (by simp)) (hrec _ hm' hge)
        (by rw [hA]; exact hrec _ hPA (by simp only [Multiset.card_cons]; omega))
      have e3 := h3 _ _ _ _ (hrec _ hPA (by simp only [Multiset.card_cons]; omega))
        (hrec _ hPm (by simp only [Multiset.card_cons]; omega))
      rw [Multiset.map_cons, Multiset.sum_cons, ← add_assoc, add_comm 1, add_assoc, ← ih hm' hge]
      simp only [countG, Prod.mk.eta]
      linarith

omit h2 in
/-- **a lone pair** `(1, x)` has the realised count `1 + G(1, x)`.

* `V`: the count (implicit)
* `h3`: `AxiomCN3 V 𝒟₀`
* `S`: the range of the counts (implicit)
* `hS`: `1 ∈ S`
* `hR`: `CountRealOn V S`
* `x`: the count of the successor (implicit)
* `hx`: `x ∈ S`

The result is `countR V {(1, x)} = 1 + countG V 1 x`. -/
theorem countR_single {x : ℝ} (hx : x ∈ S) : countR V ((1, x) ::ₘ 0) = 1 + countG V 1 x := by
  have z : (0 : ℝ) ≤ ((0 : ℝ), (1 : ℝ)).1 ∧ ((0 : ℝ), (1 : ℝ)).1 ≤ 1 ∧ ((0 : ℝ), (1 : ℝ)).2 ∈ S :=
    ⟨le_rfl, zero_le_one, hS⟩
  have hp : (0 : ℝ) ≤ ((1 : ℝ), x).1 ∧ ((1 : ℝ), x).1 ≤ 1 ∧ ((1 : ℝ), x).2 ∈ S :=
    ⟨zero_le_one, le_rfl, hx⟩
  have hP1 : PairsIn S ((1, x) ::ₘ 0) := (pairsIn_zero S).cons hp
  have hP2 : PairsIn S ((0, 1) ::ₘ (1, x) ::ₘ 0) := hP1.cons z
  have e3 := h3 _ _ _ _ (countR_spec (hR _ hP2 (Or.inl (by simp))))
    (countR_spec (hR _ hP1 (Or.inr ⟨x, hx, rfl⟩)))
  rw [countG, Multiset.cons_swap, e3]
  ring

/-- **the term vanishes at the aim probability 0** (from (CN3)).

* `V`: the count (implicit)
* `h2`: `AxiomCN2 V 𝒟₀`
* `h3`: `AxiomCN3 V 𝒟₀`
* `S`: the range of the counts (implicit)
* `hS`: `1 ∈ S`
* `hR`: `CountRealOn V S`
* `x`: the count of the successor (implicit)
* `hx`: `x ∈ S`

The result is `countG V 0 x = 0`. -/
theorem countG_zero {x : ℝ} (hx : x ∈ S) : countG V 0 x = 0 := by
  have hp0 : (0 : ℝ) ≤ ((0 : ℝ), x).1 ∧ ((0 : ℝ), x).1 ≤ 1 ∧ ((0 : ℝ), x).2 ∈ S :=
    ⟨le_rfl, zero_le_one, hx⟩
  have hp1 : (0 : ℝ) ≤ ((1 : ℝ), (1 : ℝ)).1 ∧ ((1 : ℝ), (1 : ℝ)).1 ≤ 1 ∧
      ((1 : ℝ), (1 : ℝ)).2 ∈ S := ⟨zero_le_one, le_rfl, hS⟩
  have hP1 : PairsIn S ((1, 1) ::ₘ 0) := (pairsIn_zero S).cons hp1
  have hP2 : PairsIn S ((0, x) ::ₘ (1, 1) ::ₘ 0) := hP1.cons hp0
  have hd := countR_decomp h2 h3 hS hR _ hP2 (by simp)
  have e3 := h3 _ _ _ _ (countR_spec (hR _ hP2 (Or.inl (by simp))))
    (countR_spec (hR _ hP1 (Or.inr ⟨1, hS, rfl⟩)))
  rw [countR_single h3 hS hR hS] at e3
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero] at hd
  linarith

end Decomp

section Realise

variable {V : RoundCountObject ℝ}

/-- under (CN0) a leaf of a two-level tree model has the count 1.

* `V`: the count (implicit)
* `ι`, `κ`: the children of the root and the leaves below each child (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `h0`: `AxiomCN0 V 𝒟₀`
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `hq`: `0 ≤ q i ≤ 1` for every `i`
* `hr`: `0 ≤ r i j ≤ 1` for every `i`, `j`
* `i`, `j`: the leaf

The result is `V.val (twoModel ι κ q r) unitPolicy 0 (some (i, some j)) = 1`. -/
theorem twoModel_val_leaf {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (h0 : AxiomCN0 V 𝒟₀) {q : ι → ℝ} {r : ι → κ → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) (i : ι) (j : κ) :
    V.val (twoModel ι κ q r) unitPolicy 0 (some (i, some j)) = 1 :=
  h0 _ unitPolicy 0 _ (twoModel_adm hq hr) fun c hc => by
    have := FinTree.treeModel_isChild.1 hc
    rcases c with _ | ⟨i', _ | j'⟩ <;> simp [twoTree, twoPar] at this

/-- the pairs at a state of a model are realised with its count.

* `V`: the count (implicit)
* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: `(M, πr)` is admissible in 𝒟₀
* `h`: the human
* `s`: the state

The result is `CountRecAt V 𝒟₀ (childPairs V M πr h s) (V.val M πr h s)`. -/
theorem countRecAt_self {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {πr : St → FinDist ℝ Ar} (hA : Adm 𝒟₀ M πr) (h : Fin n) (s : St) :
    CountRecAt V 𝒟₀ (childPairs V M πr h s) (V.val M πr h s) :=
  ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, rfl, rfl⟩

/-- **every multiset of pairs with leaves as successors is realised**, under (CN0): at the child
of a two-level tree model with one child.

* `V`: the count (implicit)
* `h0`: `AxiomCN0 V 𝒟₀`

The result is `CountRealOn V {1}`. -/
theorem countReal_fan (h0 : AxiomCN0 V 𝒟₀) : CountRealOn V {1} := by
  intro m hm hc
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  change PairsIn {1} (l : Multiset (ℝ × ℝ)) at hm
  change 2 ≤ Multiset.card (l : Multiset (ℝ × ℝ)) ∨
    ∃ x ∈ ({1} : Set ℝ), (l : Multiset (ℝ × ℝ)) = (1, x) ::ₘ 0 at hc
  change ∃ v, CountRecAt V 𝒟₀ (l : Multiset (ℝ × ℝ)) v
  have hmem : ∀ j : Fin l.length, l.get j ∈ (l : Multiset (ℝ × ℝ)) :=
    fun j => Multiset.mem_coe.2 (List.get_mem l j)
  have hq : ∀ _ : Unit, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hr : ∀ (_ : Unit) (j : Fin l.length), 0 ≤ (l.get j).1 ∧ (l.get j).1 ≤ 1 :=
    fun _ j => ⟨(hm _ (hmem j)).1, (hm _ (hmem j)).2.1⟩
  refine ⟨_, 1, _, _, _, _, twoModel Unit (Fin l.length) (fun _ => 1) (fun _ j => (l.get j).1),
    unitPolicy, 0, some ((), none), twoModel_adm hq hr, ?_, rfl⟩
  have hl := twoModel_val_leaf (V := V) h0 hq hr
  have key : ∀ (a : Fin l.length → ℝ), (∀ j, (a j, (1 : ℝ)) = l.get j) →
      ((Finset.univ : Finset (Fin l.length)).val.map fun j => (a j, (1 : ℝ))) =
        (l : Multiset (ℝ × ℝ)) := by
    intro a ha
    conv_rhs => rw [← List.ofFn_get l, ← Fin.univ_val_map]
    exact Multiset.map_congr rfl fun j _ => ha j
  rcases hc with hc | ⟨x, hx, hl1⟩
  · have : Nontrivial (Fin l.length) := Fin.nontrivial_iff_two_le.2 (by simpa using hc)
    rw [twoModel_childPairs_child]
    simp only [hl]
    refine key _ fun j => ?_
    have := (hm _ (hmem j)).2.2
    exact Prod.ext rfl (Set.mem_singleton_iff.1 this).symm
  · have hlen : l.length = 1 := by simpa using congrArg Multiset.card hl1
    have : Subsingleton (Fin l.length) := Fin.subsingleton_iff_le_one.2 hlen.le
    rw [twoModel_childPairs_child_one]
    simp only [hl]
    refine key _ fun j => ?_
    have := hmem j
    rw [hl1, Multiset.cons_zero, Multiset.mem_singleton] at this
    rw [this, Set.mem_singleton_iff.1 hx]

variable (h0 : AxiomCN0 V 𝒟₀) (h2 : AxiomCN2 V 𝒟₀) (h3 : AxiomCN3 V 𝒟₀)
include h0 h2 h3

/-- the term of a leaf vanishes at the aim probability 0: `μ(0) = 0`.

* `V`: the count (implicit)
* `h0`: `AxiomCN0 V 𝒟₀`
* `h2`: `AxiomCN2 V 𝒟₀`
* `h3`: `AxiomCN3 V 𝒟₀`

The result is `countG V 0 1 = 0`. -/
theorem countMu_zero : countG V 0 1 = 0 :=
  countG_zero h2 h3 rfl (countReal_fan h0) rfl

/-- **the value of a set of leaves**: the realised count of the pairs `(r j, 1)` over at least
two leaves is `1 + ∑ μ(r j)`, `μ = countG V · 1`.

* `V`: the count (implicit)
* `h0`: `AxiomCN0 V 𝒟₀`
* `h2`: `AxiomCN2 V 𝒟₀`
* `h3`: `AxiomCN3 V 𝒟₀`
* `κ`: the leaves (implicit)
* `[Fintype κ]`: they are finite
* `[Nontrivial κ]`: at least two
* `r`: their aim probabilities (implicit)
* `hr`: `0 ≤ r j ≤ 1` for every `j`

The result is `countR V (univ.map fun j => (r j, 1)) = 1 + ∑ j, countG V (r j) 1`. -/
theorem countR_fan {κ : Type} [Fintype κ] [Nontrivial κ] {r : κ → ℝ}
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 1) :
    countR V ((Finset.univ : Finset κ).val.map fun j => (r j, (1 : ℝ))) =
      1 + ∑ j, countG V (r j) 1 := by
  rw [countR_decomp h2 h3 rfl (countReal_fan h0) _ ?_ ?_, Multiset.map_map, Finset.sum_map_val]
  · rfl
  · intro p hp
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hp
    exact ⟨(hr j).1, (hr j).2, rfl⟩
  · rw [Multiset.card_map, Finset.card_val, Finset.card_univ]
    exact Fintype.one_lt_card

/-- **the count at a child of a two-level tree model** whose leaves have siblings, under (CN0) to
(CN3): `1 + ∑_j μ(r i j)`.

* `V`: the count (implicit)
* `h0`: `AxiomCN0 V 𝒟₀`
* `h2`: `AxiomCN2 V 𝒟₀`
* `h3`: `AxiomCN3 V 𝒟₀`
* `h1`: `AxiomCN1 V 𝒟₀`
* `ι`, `κ`: the children of the root and the leaves below each child (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Nontrivial κ]`: every child has at least two leaves
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `hq`: `0 ≤ q i ≤ 1` for every `i`
* `hr`: `0 ≤ r i j ≤ 1` for every `i`, `j`
* `i`: the child

The result is `V.val (twoModel ι κ q r) unitPolicy 0 (some (i, none)) =
1 + ∑ j, countG V (r i j) 1`. -/
theorem twoModel_val_child (h1 : AxiomCN1 V 𝒟₀) {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nontrivial κ] {q : ι → ℝ} {r : ι → κ → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) (i : ι) :
    V.val (twoModel ι κ q r) unitPolicy 0 (some (i, none)) = 1 + ∑ j, countG V (r i j) 1 := by
  rw [← countR_eq h1 (countRecAt_self (twoModel_adm hq hr) 0 (some (i, none))),
    twoModel_childPairs_child]
  simp only [twoModel_val_leaf h0 hq hr]
  exact countR_fan h0 h2 h3 (hr i)

variable (h4m : AxiomCN4Mono V 𝒟₀) (h4c : AxiomCN4Cont V 𝒟₀)

omit h2 h3 in
include h4m in
/-- `μ = countG V · 1` is strictly increasing on `[0, 1]` (from (CN4)).

* `V`: the count (implicit)
* `h0`: `AxiomCN0 V 𝒟₀`
* `h4m`: `AxiomCN4Mono V 𝒟₀`

The result is `StrictMonoOn (fun q => countG V q 1) (Set.Icc 0 1)`. -/
theorem countMu_strictMonoOn : StrictMonoOn (fun q => countG V q 1) (Set.Icc 0 1) := by
  intro q hq q' hq' hlt
  have hR := countReal_fan h0
  have z : (0 : ℝ) ≤ ((0 : ℝ), (1 : ℝ)).1 ∧ ((0 : ℝ), (1 : ℝ)).1 ≤ 1 ∧
      ((0 : ℝ), (1 : ℝ)).2 ∈ ({1} : Set ℝ) := ⟨le_rfl, zero_le_one, rfl⟩
  have e := h4m ((0, 1) ::ₘ 0) q 1 q' 1 _ _
    (countR_spec (hR _ (((pairsIn_zero _).cons z).cons ⟨hq.1, hq.2, rfl⟩) (Or.inl (by simp))))
    (countR_spec (hR _ (((pairsIn_zero _).cons z).cons ⟨hq'.1, hq'.2, rfl⟩) (Or.inl (by simp))))
    (Or.inl ⟨hlt, rfl⟩)
  simp only [countG]
  linarith

omit h2 h3 in
include h4c in
/-- `μ = countG V · 1` is continuous on `[0, 1]` (from (CN4)).

* `V`: the count (implicit)
* `h0`: `AxiomCN0 V 𝒟₀`
* `h4c`: `AxiomCN4Cont V 𝒟₀`

The result is `ContinuousOn (fun q => countG V q 1) (Set.Icc 0 1)`. -/
theorem countMu_continuousOn : ContinuousOn (fun q => countG V q 1) (Set.Icc 0 1) := by
  have hR := countReal_fan h0
  have z : (0 : ℝ) ≤ ((0 : ℝ), (1 : ℝ)).1 ∧ ((0 : ℝ), (1 : ℝ)).1 ≤ 1 ∧
      ((0 : ℝ), (1 : ℝ)).2 ∈ ({1} : Set ℝ) := ⟨le_rfl, zero_le_one, rfl⟩
  have hrec : ∀ q ∈ Set.Icc (0 : ℝ) 1, CountRecAt V 𝒟₀ ((q, 1) ::ₘ (0, 1) ::ₘ 0)
      (countR V ((q, 1) ::ₘ (0, 1) ::ₘ 0)) := fun q hq =>
    countR_spec (hR _ (((pairsIn_zero _).cons z).cons ⟨hq.1, hq.2, rfl⟩) (Or.inl (by simp)))
  rw [Metric.continuousOn_iff]
  intro q hq ε hε
  obtain ⟨δ, hδ, hball⟩ := h4c ((0, 1) ::ₘ 0) q 1 _ (hrec q hq) ε hε
  refine ⟨δ, hδ, fun q' hq' hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have := hball q' 1 _ (hrec q' hq') hd (by simpa using hδ)
  simp only [countG]
  convert this using 2
  ring

include h4m in
/-- `μ(q) ≥ 0` on `[0, 1]`.

* `V`: the count (implicit)
* `h0`: `AxiomCN0 V 𝒟₀`
* `h2`: `AxiomCN2 V 𝒟₀`
* `h3`: `AxiomCN3 V 𝒟₀`
* `h4m`: `AxiomCN4Mono V 𝒟₀`
* `q`: the aim probability (implicit)
* `hq`: `q ∈ [0, 1]`

The result is `0 ≤ countG V q 1`. -/
theorem countMu_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ countG V q 1 := by
  rw [← countMu_zero h0 h2 h3]
  exact (countMu_strictMonoOn h0 h4m).monotoneOn ⟨le_rfl, zero_le_one⟩ hq hq.1

include h4m in
/-- `μ(1) > 0`.

* `V`: the count (implicit)
* `h0`: `AxiomCN0 V 𝒟₀`
* `h2`: `AxiomCN2 V 𝒟₀`
* `h3`: `AxiomCN3 V 𝒟₀`
* `h4m`: `AxiomCN4Mono V 𝒟₀`

The result is `0 < countG V 1 1`. -/
theorem countMu_one_pos : 0 < countG V 1 1 := by
  have := countMu_strictMonoOn h0 h4m ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_lt_one
  simpa [countMu_zero h0 h2 h3] using this

include h4m h4c in
/-- **every multiset of pairs `(q, x)` with `q ∈ [0, 1]`, `x ≥ 1` is realised**, under (CN0) to
(CN4): at the root of a two-level tree model whose children carry sets of leaves with the counts
`x` (the values `1 + L μ(ρ)` fill `[1, ∞)`).

* `V`: the count (implicit)
* `h0`: `AxiomCN0 V 𝒟₀`
* `h2`: `AxiomCN2 V 𝒟₀`
* `h3`: `AxiomCN3 V 𝒟₀`
* `h4m`: `AxiomCN4Mono V 𝒟₀`
* `h4c`: `AxiomCN4Cont V 𝒟₀`
* `h1`: `AxiomCN1 V 𝒟₀`

The result is `CountRealOn V (Set.Ici 1)`. -/
theorem countReal_gen (h1 : AxiomCN1 V 𝒟₀) : CountRealOn V (Set.Ici 1) := by
  intro m hm hc
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  change PairsIn (Set.Ici 1) (l : Multiset (ℝ × ℝ)) at hm
  change 2 ≤ Multiset.card (l : Multiset (ℝ × ℝ)) ∨
    ∃ x ∈ Set.Ici (1 : ℝ), (l : Multiset (ℝ × ℝ)) = (1, x) ::ₘ 0 at hc
  change ∃ v, CountRecAt V 𝒟₀ (l : Multiset (ℝ × ℝ)) v
  have hmem : ∀ i : Fin l.length, l.get i ∈ (l : Multiset (ℝ × ℝ)) :=
    fun i => Multiset.mem_coe.2 (List.get_mem l i)
  have hμ1 := countMu_one_pos h0 h2 h3 h4m
  set sx : ℝ := (l.map fun p => p.2 - 1).sum with hsx
  set N : ℕ := ⌈sx / countG V 1 1⌉₊
  set L : ℕ := N + 2
  have hL : (0 : ℝ) < L := by positivity
  have hle : ∀ i : Fin l.length, (l.get i).2 - 1 ≤ L * countG V 1 1 := by
    intro i
    have h₁ : (l.get i).2 - 1 ≤ sx :=
      List.single_le_sum (fun y hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        exact sub_nonneg.2 (hm p (Multiset.mem_coe.2 hp)).2.2) _
        (List.mem_map_of_mem (List.get_mem l i))
    have h₂ : sx ≤ N * countG V 1 1 := (div_le_iff₀ hμ1).1 (Nat.le_ceil _)
    have h₃ : (N : ℝ) * countG V 1 1 ≤ L * countG V 1 1 :=
      mul_le_mul_of_nonneg_right (by simp [L]) hμ1.le
    linarith
  have hρ : ∀ i : Fin l.length, ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
      countG V ρ 1 = ((l.get i).2 - 1) / L := by
    intro i
    have hy : ((l.get i).2 - 1) / L ∈ Set.Icc (countG V 0 1) (countG V 1 1) := by
      rw [countMu_zero h0 h2 h3]
      exact ⟨div_nonneg (sub_nonneg.2 (hm _ (hmem i)).2.2) hL.le,
        (div_le_iff₀ hL).2 (by linarith [hle i])⟩
    obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc zero_le_one
      (countMu_continuousOn h0 h4c) hy
    exact ⟨ρ, hρ, e⟩
  choose ρ hρI hρe using hρ
  have : Nontrivial (Fin L) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hq : ∀ i : Fin l.length, 0 ≤ (l.get i).1 ∧ (l.get i).1 ≤ 1 :=
    fun i => ⟨(hm _ (hmem i)).1, (hm _ (hmem i)).2.1⟩
  have hr : ∀ (i : Fin l.length) (_ : Fin L), 0 ≤ ρ i ∧ ρ i ≤ 1 := fun i _ => hρI i
  have hval : ∀ i, V.val (twoModel (Fin l.length) (Fin L) (fun i => (l.get i).1)
      (fun i _ => ρ i)) unitPolicy 0 (some (i, none)) = (l.get i).2 := by
    intro i
    rw [twoModel_val_child h0 h2 h3 h1 hq hr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hρe]
    field_simp
    ring
  refine ⟨_, 1, _, _, _, _, twoModel (Fin l.length) (Fin L) (fun i => (l.get i).1)
    (fun i _ => ρ i), unitPolicy, 0, none, twoModel_adm hq hr, ?_, rfl⟩
  have key : ∀ (a : Fin l.length → ℝ × ℝ), (∀ i, a i = l.get i) →
      ((Finset.univ : Finset (Fin l.length)).val.map a) = (l : Multiset (ℝ × ℝ)) := by
    intro a ha
    conv_rhs => rw [← List.ofFn_get l, ← Fin.univ_val_map]
    exact Multiset.map_congr rfl fun j _ => ha j
  rcases hc with hc | ⟨x, hx, hl1⟩
  · have : Nontrivial (Fin l.length) := Fin.nontrivial_iff_two_le.2 (by simpa using hc)
    rw [twoModel_childPairs_root]
    exact key _ fun i => by rw [hval]
  · have hlen : l.length = 1 := by simpa using congrArg Multiset.card hl1
    have : Subsingleton (Fin l.length) := Fin.subsingleton_iff_le_one.2 hlen.le
    rw [twoModel_childPairs_root_one]
    refine key _ fun i => ?_
    rw [hval]
    have := hmem i
    rw [hl1, Multiset.cons_zero, Multiset.mem_singleton] at this
    rw [this]

end Realise

/-! ### Sums over finite types as multisets -/

/-- the bind over all elements of a finite type is the sum.

* `ι`, `β`: the types (implicit)
* `[Fintype ι]`: `ι` is finite
* `f`: the multisets

The result is `univ.val.bind f = ∑ i, f i`. -/
theorem univ_bind_eq_sum {ι β : Type} [Fintype ι] (f : ι → Multiset β) :
    (Finset.univ : Finset ι).val.bind f = ∑ i, f i := rfl

/-- the image of all elements of a finite type is the sum of the singletons.

* `ι`, `β`: the types (implicit)
* `[Fintype ι]`: `ι` is finite
* `f`: the map

The result is `univ.val.map f = ∑ i, {f i}`. -/
theorem univ_map_eq_sum {ι β : Type} [Fintype ι] (f : ι → β) :
    (Finset.univ : Finset ι).val.map f = ∑ i, ({f i} : Multiset β) := by
  rw [← Multiset.sum_map_singleton ((Finset.univ : Finset ι).val.map f), Multiset.map_map]
  rfl

section Form

variable {V : RoundCountObject ℝ} (h0 : AxiomCN0 V 𝒟₀) (h1 : AxiomCN1 V 𝒟₀)
  (h2 : AxiomCN2 V 𝒟₀) (h3 : AxiomCN3 V 𝒟₀) (h4m : AxiomCN4Mono V 𝒟₀)
  (h4c : AxiomCN4Cont V 𝒟₀)
include h0 h1 h2 h3 h4m h4c

/-- **the count at the root of a two-level tree model** with at least two children and at
least two leaves below each, under (CN0) to (CN4): `1 + ∑_i G(q i, 1 + ∑_j μ(r i j))`.

* `h0`, `h1`, `h2`, `h3`: `AxiomCN0 V singletonTreeDomain`; `AxiomCN1 V singletonTreeDomain`;
  `AxiomCN2 V singletonTreeDomain`; `AxiomCN3 V singletonTreeDomain`
* `V`: the count (implicit)
* `h0` to `h3`: `AxiomCN0` to `AxiomCN3` for `V` on 𝒟₀
* `h4m`, `h4c`: the two parts of `AxiomCN4 V 𝒟₀`
* `ι`, `κ`: the children of the root and the leaves below each child (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Nontrivial ι]`, `[Nontrivial κ]`: at least two of each
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `hq`: `0 ≤ q i ≤ 1` for every `i`
* `hr`: `0 ≤ r i j ≤ 1` for every `i`, `j`

The result is `V.val (twoModel ι κ q r) unitPolicy 0 none =
1 + ∑ i, countG V (q i) (1 + ∑ j, countG V (r i j) 1)`. -/
theorem twoModel_val_root {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nontrivial ι] [Nontrivial κ] {q : ι → ℝ} {r : ι → κ → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) :
    V.val (twoModel ι κ q r) unitPolicy 0 none =
      1 + ∑ i, countG V (q i) (1 + ∑ j, countG V (r i j) 1) := by
  rw [← countR_eq h1 (countRecAt_self (twoModel_adm hq hr) 0 none), twoModel_childPairs_root]
  simp only [twoModel_val_child h0 h2 h3 h1 hq hr]
  rw [countR_decomp h2 h3 (Set.mem_Ici.2 le_rfl) (countReal_gen h0 h2 h3 h4m h4c h1) _ ?_ ?_,
    Multiset.map_map, Finset.sum_map_val]
  · rfl
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    refine ⟨(hq i).1, (hq i).2, ?_⟩
    show (1 : ℝ) ≤ 1 + ∑ j, countG V (r i j) 1
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      countMu_nonneg h0 h2 h3 h4m (q := r i j) ⟨(hr i j).1, (hr i j).2⟩
    linarith
  · rw [Multiset.card_map, Finset.card_val, Finset.card_univ]
    exact Fintype.one_lt_card

omit h1 h4m in
/-- **a value of the fan**: a value `t ∈ [0, L μ(1)]` is `L μ(ρ)` for some `ρ ∈ [0, 1]`.

* `V`: the count (implicit)
* `h0`, `h2`, `h3`: `AxiomCN0`, `AxiomCN2`, `AxiomCN3` for `V` on 𝒟₀
* `h4c`: `AxiomCN4Cont V 𝒟₀`
* `t`: the value (implicit)
* `L`: the number of leaves (implicit)
* `hL`: `0 < L`
* `ht`: `0 ≤ t`
* `htL`: `t ≤ L μ(1)`

The result is `∃ ρ ∈ [0, 1], L * countG V ρ 1 = t`. -/
theorem countMu_rep {t : ℝ} {L : ℕ} (hL : 0 < L) (ht : 0 ≤ t) (htL : t ≤ L * countG V 1 1) :
    ∃ ρ ∈ Set.Icc (0 : ℝ) 1, L * countG V ρ 1 = t := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hy : t / L ∈ Set.Icc (countG V 0 1) (countG V 1 1) := by
    rw [countMu_zero h0 h2 h3]
    exact ⟨div_nonneg ht hL'.le, (div_le_iff₀ hL').2 (by linarith)⟩
  obtain ⟨ρ, hρ, e⟩ := intermediate_value_Icc zero_le_one (countMu_continuousOn h0 h4c) hy
  refine ⟨ρ, hρ, ?_⟩
  have e' : countG V ρ 1 = t / L := e
  rw [e']
  field_simp

omit h1 in
/-- **two values of fans with the same number of leaves**: for `t, u ≥ 0` there are `L ≥ 2` and
`ρ, σ ∈ [0, 1]` with `L μ(ρ) = t` and `L μ(σ) = u`.

* `V`: the count (implicit)
* `h0`, `h2`, `h3`: `AxiomCN0`, `AxiomCN2`, `AxiomCN3` for `V` on 𝒟₀
* `h4m`, `h4c`: the two parts of `AxiomCN4 V 𝒟₀`
* `t`, `u`: the values (implicit)
* `ht`: `0 ≤ t`
* `hu`: `0 ≤ u`

The result is that existence. -/
theorem countMu_rep₂ {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∃ L : ℕ, 2 ≤ L ∧ ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∃ σ ∈ Set.Icc (0 : ℝ) 1,
      L * countG V ρ 1 = t ∧ L * countG V σ 1 = u := by
  have hμ1 := countMu_one_pos h0 h2 h3 h4m
  set L : ℕ := ⌈(t + u) / countG V 1 1⌉₊ + 2 with hLdef
  have hle : t + u ≤ L * countG V 1 1 := by
    have h₂ : t + u ≤ ⌈(t + u) / countG V 1 1⌉₊ * countG V 1 1 :=
      (div_le_iff₀ hμ1).1 (Nat.le_ceil _)
    have h₃ : (⌈(t + u) / countG V 1 1⌉₊ : ℝ) * countG V 1 1 ≤ L * countG V 1 1 :=
      mul_le_mul_of_nonneg_right (by simp [L]) hμ1.le
    linarith
  obtain ⟨ρ, hρ, e₁⟩ := countMu_rep h0 h2 h3 h4c (L := L) (by omega) ht (by linarith)
  obtain ⟨σ, hσ, e₂⟩ := countMu_rep h0 h2 h3 h4c (L := L) (by omega) hu (by linarith)
  exact ⟨L, by omega, ρ, hρ, σ, hσ, e₁, e₂⟩

/-- **the merge of two sets of leaves** (the note's Section 4.3, the additive step), under (CN0)
to (CN5): the two models with two children of aim probability `q`, whose sets of leaves have
the values `t`, `u` or `t + u`, `0`, have the same goals, so
`G(q, 1 + t) + G(q, 1 + u) = G(q, 1 + (t + u)) + G(q, 1)`.

* `h0`, `h1`, `h2`, `h3`: `AxiomCN0 V singletonTreeDomain`; `AxiomCN1 V singletonTreeDomain`;
  `AxiomCN2 V singletonTreeDomain`; `AxiomCN3 V singletonTreeDomain`
* `V`: the count (implicit)
* `h0` to `h3`: `AxiomCN0` to `AxiomCN3` for `V` on 𝒟₀
* `h4m`, `h4c`: the two parts of `AxiomCN4 V 𝒟₀`
* `h5`: `AxiomCN5 V 𝒟₀`
* `q`, `t`, `u`: the aim probability and the two values (implicit)
* `hq`: `q ∈ [0, 1]`
* `ht`: `0 ≤ t`
* `hu`: `0 ≤ u`

The result is that equation. -/
theorem countG_merge (h5 : AxiomCN5 V 𝒟₀) {q t u : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    countG V q (1 + t) + countG V q (1 + u) = countG V q (1 + (t + u)) + countG V q 1 := by
  obtain ⟨L, hL, ρ, hρ, σ, hσ, e₁, e₂⟩ := countMu_rep₂ h0 h2 h3 h4m h4c ht hu
  have : Nontrivial (Fin L) := Fin.nontrivial_iff_two_le.2 hL
  set rA : Bool → Bool × Fin L → ℝ :=
    fun i bj => if i then (if bj.1 then σ else 0) else (if bj.1 then 0 else ρ) with hrA_def
  set rB : Bool → Bool × Fin L → ℝ :=
    fun i bj => if i then 0 else (if bj.1 then σ else ρ) with hrB_def
  have hq' : ∀ _ : Bool, 0 ≤ q ∧ q ≤ 1 := fun _ => hq
  have hrA : ∀ i bj, 0 ≤ rA i bj ∧ rA i bj ≤ 1 := by
    rintro (_ | _) ⟨(_ | _), j⟩ <;> simp [rA, hρ.1, hρ.2, hσ.1, hσ.2]
  have hrB : ∀ i bj, 0 ≤ rB i bj ∧ rB i bj ≤ 1 := by
    rintro (_ | _) ⟨(_ | _), j⟩ <;> simp [rB, hρ.1, hρ.2, hσ.1, hσ.2]
  have hs : ∀ a b : ℝ, ∑ bj : Bool × Fin L, countG V (if bj.1 then a else b) 1 =
      L * countG V a 1 + L * countG V b 1 := by
    intro a b
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have sAt : ∑ bj, countG V (rA true bj) 1 = u := by
    simp only [rA, ite_true]
    rw [hs, countMu_zero h0 h2 h3, mul_zero, add_zero, e₂]
  have sAf : ∑ bj, countG V (rA false bj) 1 = t := by
    simp only [rA, Bool.false_eq_true, ite_false]
    rw [hs, countMu_zero h0 h2 h3, mul_zero, zero_add, e₁]
  have sBt : ∑ bj, countG V (rB true bj) 1 = 0 := by
    simp only [rB, ite_true, countMu_zero h0 h2 h3, Finset.sum_const_zero]
  have sBf : ∑ bj, countG V (rB false bj) 1 = u + t := by
    simp only [rB, Bool.false_eq_true, ite_false]
    rw [hs, e₁, e₂]
  have hD : (twoModel Bool (Bool × Fin L) (fun _ => q) rA).depthProbs unitPolicy 0 none =
      (twoModel Bool (Bool × Fin L) (fun _ => q) rB).depthProbs unitPolicy 0 none := by
    rw [twoModel_depthProbs_root hq' hrA, twoModel_depthProbs_root hq' hrB]
    congr 1
    simp only [univ_bind_eq_sum, univ_map_eq_sum, Fintype.sum_bool, Fintype.sum_prod_type, rA,
      rB, ite_true, Bool.false_eq_true, ite_false, mul_zero, ← Multiset.singleton_add]
    abel
  have e5 := h5 _ _ _ ⟨_, _, _, _, _, _, unitPolicy, 0, none, twoModel_adm hq' hrA, rfl, rfl⟩
    ⟨_, _, _, _, _, _, unitPolicy, 0, none, twoModel_adm hq' hrB, by rw [hD], rfl⟩
  rw [twoModel_val_root h0 h1 h2 h3 h4m h4c hq' hrA,
    twoModel_val_root h0 h1 h2 h3 h4m h4c hq' hrB] at e5
  simp only [Fintype.sum_bool] at e5
  rw [sAt, sAf, sBt, sBf, add_zero] at e5
  rw [add_comm t u]
  linarith

/-- **the term is strictly increasing in the count** of the successor, for a positive aim
probability (from (CN4)).

* `V`: the count (implicit)
* `h0`: `AxiomCN0 V 𝒟₀`
* `h1`: `AxiomCN1 V 𝒟₀`
* `h2`: `AxiomCN2 V 𝒟₀`
* `h3`: `AxiomCN3 V 𝒟₀`
* `h4m`, `h4c`: the two parts of `AxiomCN4 V 𝒟₀`
* `q`: the aim probability (implicit)
* `hq`: `q ∈ (0, 1]`
* `x`, `x'`: the counts (implicit)
* `hx`: `1 ≤ x`
* `hlt`: `x < x'`

The result is `countG V q x < countG V q x'`. -/
theorem countG_strictMono {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) {x x' : ℝ} (hx : 1 ≤ x)
    (hlt : x < x') : countG V q x < countG V q x' := by
  have hR := countReal_gen h0 h2 h3 h4m h4c h1
  have z : (0 : ℝ) ≤ ((0 : ℝ), (1 : ℝ)).1 ∧ ((0 : ℝ), (1 : ℝ)).1 ≤ 1 ∧
      ((0 : ℝ), (1 : ℝ)).2 ∈ Set.Ici (1 : ℝ) := ⟨le_rfl, zero_le_one, Set.mem_Ici.2 le_rfl⟩
  have hx' : x' ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.2 (hx.trans hlt.le)
  have e := h4m ((0, 1) ::ₘ 0) q x q x' _ _
    (countR_spec (hR _ (((pairsIn_zero _).cons z).cons ⟨hq.1.le, hq.2, hx⟩)
      (Or.inl (by simp))))
    (countR_spec (hR _ (((pairsIn_zero _).cons z).cons ⟨hq.1.le, hq.2, hx'⟩)
      (Or.inl (by simp))))
    (Or.inr ⟨hq.1, rfl, hlt⟩)
  simp only [countG]
  linarith

/-- **the term is affine in the count** (the note's Section 4.3, from the merge and the linear
solutions of the additive equation): `G(q, x) = G(q, 1) + (G(q, 2) − G(q, 1)) (x − 1)`.

* `h0`, `h1`, `h2`, `h3`: `AxiomCN0 V singletonTreeDomain`; `AxiomCN1 V singletonTreeDomain`;
  `AxiomCN2 V singletonTreeDomain`; `AxiomCN3 V singletonTreeDomain`
* `V`: the count (implicit)
* `h0` to `h3`: `AxiomCN0` to `AxiomCN3` for `V` on 𝒟₀
* `h4m`, `h4c`: the two parts of `AxiomCN4 V 𝒟₀`
* `h5`: `AxiomCN5 V 𝒟₀`
* `q`, `x`: the aim probability and the count (implicit)
* `hq`: `q ∈ [0, 1]`
* `hx`: `1 ≤ x`

The result is that equation. -/
theorem countG_affine (h5 : AxiomCN5 V 𝒟₀) {q x : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hx : 1 ≤ x) :
    countG V q x = countG V q 1 + (countG V q 2 - countG V q 1) * (x - 1) := by
  set H : ℝ → ℝ := fun t => countG V q (1 + t) - countG V q 1 with hH
  have hadd : ∀ t, 0 ≤ t → ∀ u, 0 ≤ u → H (t + u) = H t + H u := by
    intro t ht u hu
    have := countG_merge h0 h1 h2 h3 h4m h4c h5 hq ht hu
    simp only [hH]
    linarith
  have hmono : MonotoneOn H (Set.Ici 0) := by
    intro t ht u hu htu
    simp only [hH]
    rcases hq.1.lt_or_eq with hq0 | hq0
    · rcases htu.lt_or_eq with hlt | heq
      · have := countG_strictMono h0 h1 h2 h3 h4m h4c ⟨hq0, hq.2⟩
          (by linarith [Set.mem_Ici.1 ht] : (1 : ℝ) ≤ 1 + t) (by linarith : 1 + t < 1 + u)
        linarith
      · rw [heq]
    · subst hq0
      have hR := countReal_gen h0 h2 h3 h4m h4c h1
      have hz : ∀ y : ℝ, 1 ≤ y → countG V 0 y = 0 :=
        fun y hy => countG_zero h2 h3 (Set.mem_Ici.2 le_rfl) hR (Set.mem_Ici.2 hy)
      rw [hz (1 + t) (by linarith [Set.mem_Ici.1 ht]), hz (1 + u) (by linarith [Set.mem_Ici.1 hu])]
  have hlin := additive_monotoneOn_linear hmono hadd (x - 1) (by linarith)
  simp only [hH, add_sub_cancel, one_add_one_eq_two] at hlin
  linarith

/-- **the exchange of a leaf between two children** (the note's Section 4.3, the multiplicative
step), under (CN0) to (CN5): the leaf of aim probability `p` below the child of aim probability
1, or the leaf of aim probability `p / q` below the child of aim probability `q`, give the same
goals, so `κ(1) μ(p) = κ(q) μ(p / q)` with `κ(q) = G(q, 2) − G(q, 1)` and `μ = G(·, 1)`.

* `h0`, `h1`, `h2`, `h3`: `AxiomCN0 V singletonTreeDomain`; `AxiomCN1 V singletonTreeDomain`;
  `AxiomCN2 V singletonTreeDomain`; `AxiomCN3 V singletonTreeDomain`
* `V`: the count (implicit)
* `h0` to `h3`: `AxiomCN0` to `AxiomCN3` for `V` on 𝒟₀
* `h4m`, `h4c`: the two parts of `AxiomCN4 V 𝒟₀`
* `h5`: `AxiomCN5 V 𝒟₀`
* `p`, `q`: the aim probabilities (implicit)
* `hp`: `0 ≤ p`
* `hpq`: `p ≤ q`
* `hq`: `q ≤ 1`
* `hq0`: `0 < q`

The result is that equation. -/
theorem countG_exchange (h5 : AxiomCN5 V 𝒟₀) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hq0 : 0 < q) :
    (countG V 1 2 - countG V 1 1) * countG V p 1 =
      (countG V q 2 - countG V q 1) * countG V (p / q) 1 := by
  set qv : Bool → ℝ := fun i => if i then 1 else q with hqv_def
  set rA : Bool → Bool → ℝ := fun i j => if i then (if j then p else 0) else 0 with hrA_def
  set rB : Bool → Bool → ℝ := fun i j => if i then 0 else (if j then p / q else 0) with hrB_def
  have hpq' : p / q ≤ 1 := (div_le_one hq0).2 hpq
  have hpq0 : 0 ≤ p / q := div_nonneg hp hq0.le
  have hqv : ∀ i, 0 ≤ qv i ∧ qv i ≤ 1 := by
    rintro (_ | _) <;> simp [qv, hq0.le, hq]
  have hrA : ∀ i j, 0 ≤ rA i j ∧ rA i j ≤ 1 := by
    rintro (_ | _) (_ | _) <;> simp [rA, hp, hpq.trans hq]
  have hrB : ∀ i j, 0 ≤ rB i j ∧ rB i j ≤ 1 := by
    rintro (_ | _) (_ | _) <;> simp [rB, hpq0, hpq']
  have hqp : q * (p / q) = p := by field_simp
  have hD : (twoModel Bool Bool qv rA).depthProbs unitPolicy 0 none =
      (twoModel Bool Bool qv rB).depthProbs unitPolicy 0 none := by
    rw [twoModel_depthProbs_root hqv hrA, twoModel_depthProbs_root hqv hrB]
    congr 1
    simp only [univ_bind_eq_sum, univ_map_eq_sum, Fintype.sum_bool, qv, rA, rB, ite_true,
      Bool.false_eq_true, ite_false, mul_zero, one_mul, hqp, ← Multiset.singleton_add]
    abel
  have e5 := h5 _ _ _ ⟨_, _, _, _, _, _, unitPolicy, 0, none, twoModel_adm hqv hrA, rfl, rfl⟩
    ⟨_, _, _, _, _, _, unitPolicy, 0, none, twoModel_adm hqv hrB, by rw [hD], rfl⟩
  rw [twoModel_val_root h0 h1 h2 h3 h4m h4c hqv hrA,
    twoModel_val_root h0 h1 h2 h3 h4m h4c hqv hrB] at e5
  simp only [Fintype.sum_bool, qv, rA, rB, ite_true, Bool.false_eq_true, ite_false,
    countMu_zero h0 h2 h3, add_zero] at e5
  have a1 := countG_affine h0 h1 h2 h3 h4m h4c h5 (q := 1) ⟨zero_le_one, le_rfl⟩
    (le_add_of_nonneg_right (countMu_nonneg h0 h2 h3 h4m ⟨hp, hpq.trans hq⟩))
  have a2 := countG_affine h0 h1 h2 h3 h4m h4c h5 (q := q) ⟨hq0.le, hq⟩
    (le_add_of_nonneg_right (countMu_nonneg h0 h2 h3 h4m ⟨hpq0, hpq'⟩))
  linear_combination e5 - a1 + a2

/-- **the form of the term** (the note's Section 4.3): under (CN0) to (CN5) there are `a > 0`,
`ζ > 0`, `θ > 0` with `G(q, x) = (a q)^ζ (θ + x − 1)` for `q ∈ [0, 1]`, `x ≥ 1`; Lemma M
(`lemmaM`) gives `μ(t) = μ(1) t^ζ` from the exchange, and `κ(q) = κ(1) q^ζ`.

* `h0`, `h1`, `h2`, `h3`: `AxiomCN0 V singletonTreeDomain`; `AxiomCN1 V singletonTreeDomain`;
  `AxiomCN2 V singletonTreeDomain`; `AxiomCN3 V singletonTreeDomain`
* `V`: the count (implicit)
* `h0` to `h3`: `AxiomCN0` to `AxiomCN3` for `V` on 𝒟₀
* `h4m`, `h4c`: the two parts of `AxiomCN4 V 𝒟₀`
* `h5`: `AxiomCN5 V 𝒟₀`

The result is that existence. -/
theorem countG_form (h5 : AxiomCN5 V 𝒟₀) :
    ∃ a ζ θ : ℝ, 0 < a ∧ 0 < ζ ∧ 0 < θ ∧ ∀ q x : ℝ, q ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ x →
      countG V q x = (a * q) ^ ζ * (θ + x - 1) := by
  have hR := countReal_gen h0 h2 h3 h4m h4c h1
  have hμ1 : 0 < countG V 1 1 := countMu_one_pos h0 h2 h3 h4m
  have hκ1 : 0 < countG V 1 2 - countG V 1 1 := by
    have := countG_strictMono h0 h1 h2 h3 h4m h4c (q := 1) ⟨zero_lt_one, le_rfl⟩ le_rfl
      one_lt_two
    linarith
  have hex : ∀ q ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (countG V 1 2 - countG V 1 1) * countG V (q * t) 1 =
        (countG V q 2 - countG V q 1) * countG V t 1 := by
    intro q hq t ht
    have := countG_exchange h0 h1 h2 h3 h4m h4c h5 (p := q * t) (q := q)
      (mul_nonneg hq.1.le ht.1) (mul_le_of_le_one_right hq.1.le ht.2) hq.2 hq.1
    rwa [mul_div_cancel_left₀ t hq.1.ne'] at this
  have hκq : ∀ q ∈ Set.Ioc (0 : ℝ) 1, countG V q 2 - countG V q 1 =
      (countG V 1 2 - countG V 1 1) * countG V q 1 / countG V 1 1 := by
    intro q hq
    have := hex q hq 1 ⟨zero_le_one, le_rfl⟩
    rw [mul_one] at this
    rw [this]
    field_simp
  have hmul : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      countG V (q * t) 1 * countG V 1 1 = countG V (q * 1) 1 * countG V t 1 := by
    intro q hq t ht
    rw [mul_one]
    rcases hq.1.lt_or_eq with hq0 | hq0
    · have e := hex q ⟨hq0, hq.2⟩ t ht
      rw [hκq q ⟨hq0, hq.2⟩] at e
      apply mul_left_cancel₀ hκ1.ne'
      rw [← mul_assoc, e]
      field_simp
    · subst hq0
      simp [countMu_zero h0 h2 h3]
  obtain ⟨ζ, hζ, hpow⟩ := lemmaM (H := fun q => countG V q 1) (b := 1) zero_lt_one
    (countMu_continuousOn h0 h4c) (countMu_strictMonoOn h0 h4m) (countMu_zero h0 h2 h3) hmul
  have hμq : ∀ q ∈ Set.Icc (0 : ℝ) 1, countG V q 1 = countG V 1 1 * q ^ ζ := by
    intro q hq
    have := hpow q hq
    simp only [div_one] at this
    exact this
  have hκq' : ∀ q ∈ Set.Icc (0 : ℝ) 1, countG V q 2 - countG V q 1 =
      (countG V 1 2 - countG V 1 1) * q ^ ζ := by
    intro q hq
    rcases hq.1.lt_or_eq with hq0 | hq0
    · rw [hκq q ⟨hq0, hq.2⟩, hμq q hq]
      field_simp
    · subst hq0
      rw [countG_zero h2 h3 (Set.mem_Ici.2 le_rfl) hR (Set.mem_Ici.2 one_le_two),
        countG_zero h2 h3 (Set.mem_Ici.2 le_rfl) hR (Set.mem_Ici.2 le_rfl),
        Real.zero_rpow hζ.ne']
      ring
  refine ⟨(countG V 1 2 - countG V 1 1) ^ ζ⁻¹, ζ, countG V 1 1 / (countG V 1 2 - countG V 1 1),
    Real.rpow_pos_of_pos hκ1 _, hζ, div_pos hμ1 hκ1, fun q x hq hx => ?_⟩
  rw [countG_affine h0 h1 h2 h3 h4m h4c h5 hq hx, hκq' q hq, hμq q hq,
    Real.mul_rpow (Real.rpow_pos_of_pos hκ1 _).le hq.1, Real.rpow_inv_rpow hκ1.le hζ.ne']
  field_simp
  ring

/-- **the rule of a realised multiset** of pairs in `[0, 1] × [1, ∞)`, under (CN0) to (CN4):
its count is `1 + ∑ G(q, x)` (empty: (CN0); a lone pair: `q = 1`; else the decomposition).

* `h0`, `h1`, `h2`, `h3`: `AxiomCN0 V singletonTreeDomain`; `AxiomCN1 V singletonTreeDomain`;
  `AxiomCN2 V singletonTreeDomain`; `AxiomCN3 V singletonTreeDomain`
* `V`: the count (implicit)
* `h0` to `h3`: `AxiomCN0` to `AxiomCN3` for `V` on 𝒟₀
* `h4m`, `h4c`: the two parts of `AxiomCN4 V 𝒟₀`
* `m`: the multiset (implicit)
* `v`: the count (implicit)
* `hm`: `PairsIn (Set.Ici 1) m`
* `h`: `CountRecAt V 𝒟₀ m v`

The result is `v = 1 + ∑_{(q, x) ∈ m} countG V q x`. -/
theorem countRecAt_rule {m : Multiset (ℝ × ℝ)} {v : ℝ} (hm : PairsIn (Set.Ici 1) m)
    (h : CountRecAt V 𝒟₀ m v) : v = 1 + (m.map fun p => countG V p.1 p.2).sum := by
  have hR := countReal_gen h0 h2 h3 h4m h4c h1
  rcases Nat.lt_or_ge (Multiset.card m) 2 with hc | hc
  · rcases Nat.lt_succ_iff.1 hc |>.lt_or_eq with hc0 | hc1
    · have hm0 : m = 0 := Multiset.card_eq_zero.1 (by omega)
      subst hm0
      rw [countRecAt_zero h0 h]
      simp
    · obtain ⟨p, rfl⟩ := Multiset.card_eq_one.1 hc1
      obtain ⟨q, x⟩ := p
      have hx := (hm _ (Multiset.mem_singleton_self _)).2.2
      rw [← Multiset.cons_zero] at h ⊢
      have hq1 := countRecAt_single h
      subst hq1
      rw [← countR_eq h1 h, countR_single h3 (Set.mem_Ici.2 le_rfl) hR hx]
      simp
  · rw [← countR_eq h1 h, countR_decomp h2 h3 (Set.mem_Ici.2 le_rfl) hR m hm hc]

end Form

/-! ### The theorems -/

/-- **Theorem (form of the count)** (the note's Section 4.3): a count that meets (CN0) to (CN5)
on `singletonTreeDomain` is `V_θ = 1 + θ (Ñ − 1)` (`n2CountTheta a ζ θ`) on its admissible pairs,
for some `a > 0`, `ζ > 0`, `θ > 0`.

**Status**: proved in Lean (`firstTheoremCountTree`).

The result is the proposition. -/
def FirstTheoremCountTree : Prop :=
  ∀ V : RoundCountObject ℝ, AxiomCN0 V singletonTreeDomain → AxiomCN1 V singletonTreeDomain →
    AxiomCN2 V singletonTreeDomain → AxiomCN3 V singletonTreeDomain →
    AxiomCN4 V singletonTreeDomain → AxiomCN5 V singletonTreeDomain →
    ∃ a ζ θ : ℝ, 0 < a ∧ 0 < ζ ∧ 0 < θ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (h : Fin n) (s : St), Adm singletonTreeDomain M πr →
        V.val M πr h s = (n2CountTheta a ζ θ).val M πr h s

/-- `FirstTheoremCountTree` holds: with `countG_form` the realised rule (`countRecAt_rule`) is
the local rule of `V_θ` (`n2CountTheta_localRule`), and the two counts agree by induction on the
rank.

The result is `FirstTheoremCountTree`. -/
theorem firstTheoremCountTree : FirstTheoremCountTree := by
  intro V h0 h1 h2 h3 h4 h5
  obtain ⟨h4m, h4c⟩ := h4
  obtain ⟨a, ζ, θ, ha, hζ, hθ, hG⟩ := countG_form h0 h1 h2 h3 h4m h4c h5
  refine ⟨a, ζ, θ, ha, hζ, hθ, ?_⟩
  intro n St Ar Ah Γ M πr h s hA
  have hW : M.WF := hA.1.1
  have hπ : IsPolicy M.robotMenu πr := hA.2
  have hloc := n2CountTheta_localRule ζ ha.le hθ.le singletonTreeDomain_sub
  suffices H : ∀ k s, M.rank s = k → V.val M πr h s = (n2CountTheta a ζ θ).val M πr h s from
    H _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hs
    have hpairs : childPairs V M πr h s = childPairs (n2CountTheta a ζ θ) M πr h s := by
      unfold childPairs
      refine Multiset.map_congr rfl fun c hc => ?_
      have hcc := RoundModel.mem_children.1 hc
      rw [ih _ (by rw [← hs]; exact RoundModel.rank_lt_of_isChild hW.form hcc) c rfl]
    obtain ⟨hWm, hWv⟩ := hloc _ _ (countRecAt_self (V := n2CountTheta a ζ θ) hA h s)
    have hP : PairsIn (Set.Ici 1) (childPairs (n2CountTheta a ζ θ) M πr h s) := by
      intro p hp
      refine ⟨(hWm p hp).1, ?_, (hWm p hp).2⟩
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp
      exact RoundModel.aimProb_le_one hW hπ (RoundModel.mem_children.1 hc).1
    have hV := countRecAt_rule h0 h1 h2 h3 h4m h4c (by rw [hpairs]; exact hP)
      (countRecAt_self (V := V) hA h s)
    rw [hV, hWv, hpairs]
    congr 2
    exact Multiset.map_congr rfl fun p hp =>
      hG p.1 p.2 ⟨(hP p hp).1, (hP p hp).2.1⟩ (hP p hp).2.2

/-- a count equal to another on the admissible pairs of a domain has its realised counts.

* `V`, `W`: the two counts (implicit)
* `𝒟`: the domain (implicit)
* `hVW`: `V` and `W` agree at every state of every admissible pair of `𝒟`
* `m`: the multiset of pairs (implicit)
* `v`: the count (implicit)
* `hv`: `CountRecAt V 𝒟 m v`

The result is `CountRecAt W 𝒟 m v`. -/
theorem countRecAt_of_eq {V W : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ}
    (hVW : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm 𝒟 M πr →
        V.val M πr h s = W.val M πr h s)
    {m : Multiset (ℝ × ℝ)} {v : ℝ} (hv : CountRecAt V 𝒟 m v) : CountRecAt W 𝒟 m v := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, rfl, rfl⟩ := hv
  refine ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, ?_, (hVW M πr h s hA).symm⟩
  unfold childPairs
  exact Multiset.map_congr rfl fun c _ => by rw [hVW M πr h c hA]

/-- (CN6) passes to a count equal on the admissible pairs of the domain.

* `V`, `W`: the two counts (implicit)
* `𝒟`: the domain (implicit)
* `hVW`: `V` and `W` agree at every state of every admissible pair of `𝒟`
* `h6`: `AxiomCN6 V 𝒟`

The result is `AxiomCN6 W 𝒟`. -/
theorem axiomCN6_of_eq {V W : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ}
    (hVW : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm 𝒟 M πr →
        V.val M πr h s = W.val M πr h s)
    (h6 : AxiomCN6 V 𝒟) : AxiomCN6 W 𝒟 := by
  intro m q x x' w v v' hw hv hv'
  have hWV : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm 𝒟 M πr →
        W.val M πr h s = V.val M πr h s := fun M πr h s hA => (hVW M πr h s hA).symm
  exact h6 m q x x' w v v' (countRecAt_of_eq hWV hw) (countRecAt_of_eq hWV hv)
    (countRecAt_of_eq hWV hv')

/-- **Theorem (N2)** (the note's Section 4.3): a count that meets (CN0) to (CN6) on
`singletonTreeDomain` is N2 (`n2Count a ζ`) on its admissible pairs, for some `a > 0`, `ζ > 0`.
Conversely `n2Count a ζ` meets (CN0) to (CN6) (`n2Count_axioms`).

**Status**: proved in Lean (`firstTheoremCountTreeN2`).

The result is the proposition. -/
def FirstTheoremCountTreeN2 : Prop :=
  ∀ V : RoundCountObject ℝ, AxiomCN0 V singletonTreeDomain → AxiomCN1 V singletonTreeDomain →
    AxiomCN2 V singletonTreeDomain → AxiomCN3 V singletonTreeDomain →
    AxiomCN4 V singletonTreeDomain → AxiomCN5 V singletonTreeDomain →
    AxiomCN6 V singletonTreeDomain →
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (h : Fin n) (s : St), Adm singletonTreeDomain M πr →
        V.val M πr h s = (n2Count a ζ).val M πr h s

/-- `FirstTheoremCountTreeN2` holds: by `firstTheoremCountTree` the count is `V_θ` on the
admissible pairs, so `V_θ` meets (CN6) (`axiomCN6_of_eq`), which gives `θ = 1`
(`countThetaFailsCN6`); and `V_1` is N2.

The result is `FirstTheoremCountTreeN2`. -/
theorem firstTheoremCountTreeN2 : FirstTheoremCountTreeN2 := by
  intro V h0 h1 h2 h3 h4 h5 h6
  obtain ⟨a, ζ, θ, ha, hζ, hθ, hV⟩ := firstTheoremCountTree V h0 h1 h2 h3 h4 h5
  have hθ1 : θ = 1 := by
    by_contra hne
    exact countThetaFailsCN6 a ζ θ ha hζ hθ hne (axiomCN6_of_eq hV h6)
  subst hθ1
  refine ⟨a, ζ, ha, hζ, fun M πr h s hA => ?_⟩
  rw [hV M πr h s hA]
  simp only [n2CountTheta]
  ring

end SafeAgents
