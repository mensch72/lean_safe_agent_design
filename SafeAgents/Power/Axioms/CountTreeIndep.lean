import SafeAgents.Power.Axioms.CountTreeGAC

/-!
# Independence of the homogeneity axiom, and B4 at one chance event

Step (g) of plan task 3.8 (`notes/phase-a-g-semimarkov.md`, Sections 4.5 and 5.1).

* `countThetaFailsCN6`: for `θ ≠ 1` the count `V_θ = 1 + θ (Ñ − 1)` (`n2CountTheta`), which meets
  (CN0) to (CN5) (`n2CountTheta_axioms`), fails (CN6) on `singletonTreeDomain`; the witness is the
  chain `0 → 1 → 2` (`chainTree`).
* `chanceEventRecorded` (B4 at one chance event): after a chance event whose branches are leaves,
  the count of the recorded sequences, with the branches merged that record the same sequence
  (`skipCountAt`), does not depend on which branches are merged for all such events exactly
  if `ζ = 1`. The pairs `(q, V)` of the branches do not see the merging, so for `ζ ≠ 1` REC
  forces every chance event into the sequence (the note's cases A and B: `ℓ = id` and `ℓ`
  constant on two branches of probability `½`).
* `treeModel_childPairs`: the pairs of a tree model are read on the children of the tree.
* `axiomCN1_of_CN2`: in the readings on realised multisets, (CN0) and (CN2) give (CN1) where the
  empty multiset is realised; so a count that fails (CN1) fails (CN2) in this reading.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the chain `0 → 1 → 2` on `Fin 3`.

The result is a `FinTree (Fin 3)`. -/
def chainTree : FinTree (Fin 3) where
  all := [0, 1, 2]
  all_nodup := by decide
  mem_all := by decide
  par v := if v = 0 then none else if v = 1 then some 0 else some 1
  rank v := if v = 0 then 2 else if v = 1 then 1 else 0
  rank_lt := by decide

/-- the pairs `(q_c, V(c))` of a tree model are read on the children of the tree.

* `St`: the states (implicit)
* `[DecidableEq St]`: equality of states is decidable
* `V`: the count
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `πr`: the robot's policy
* `h`: the human
* `x`: the state

The result is `childPairs V (T.treeModel q) πr h x = (T.kids x : Multiset St).map fun c =>
((T.treeModel q).aimProb πr h x c, V.val (T.treeModel q) πr h c)`. -/
theorem treeModel_childPairs {St : Type} [DecidableEq St] (V : RoundCountObject ℝ)
    {T : FinTree St} {q : St → ℝ} (πr : St → FinDist ℝ Unit) (h : Fin 1) (x : St) :
    childPairs V (T.treeModel q) πr h x = (T.kids x : Multiset St).map fun c =>
      ((T.treeModel q).aimProb πr h x c, V.val (T.treeModel q) πr h c) := by
  unfold childPairs
  rw [FinTree.treeModel_children_val]

/-- **the count `V_θ` with `θ ≠ 1` fails (CN6)** on `singletonTreeDomain` (the note's
Section 4.5), while it meets (CN0) to (CN5) there (`n2CountTheta_axioms`).

The result is the proposition: for all `a > 0`, `ζ > 0`, `θ > 0` with `θ ≠ 1`,
`¬ AxiomCN6 (n2CountTheta a ζ θ) singletonTreeDomain`. -/
def CountThetaFailsCN6 : Prop :=
  ∀ a ζ θ : ℝ, 0 < a → 0 < ζ → 0 < θ → θ ≠ 1 →
    ¬ AxiomCN6 (n2CountTheta a ζ θ) singletonTreeDomain

/-- `CountThetaFailsCN6` holds: on the chain `0 → 1 → 2` with the aim probabilities 1, (CN6)
at the empty multiset and the pairs `(1, V(2))`, `(1, V(1))` asks `a^(2ζ) θ (θ − 1) = 0`.

The result is `CountThetaFailsCN6`. -/
theorem countThetaFailsCN6 : CountThetaFailsCN6 := by
  intro a ζ θ ha hζ hθ hθ1 h6
  set V := n2CountTheta a ζ θ
  set M := chainTree.treeModel fun _ => (1 : ℝ)
  have hq : ∀ v : Fin 3, 0 ≤ (fun _ => (1 : ℝ)) v ∧ (fun _ => (1 : ℝ)) v ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hπ : IsPolicy M.robotMenu (unitPolicy (K := ℝ)) := unitPolicy_isPolicy _ fun _ => rfl
  have hA : Adm singletonTreeDomain M unitPolicy := ⟨FinTree.treeModel_singletonTree hq, hπ⟩
  have hrec : ∀ x, CountRecAt V singletonTreeDomain (childPairs V M unitPolicy 0 x)
      (V.val M unitPolicy 0 x) :=
    fun x => ⟨1, Fin 3, Unit, TreeAct (Fin 3), Fin 3, M, unitPolicy, 0, x, hA, rfl, rfl⟩
  have hL := n2CountTheta_localRule ζ ha.le hθ.le singletonTreeDomain_sub
  have h2 : childPairs V M unitPolicy 0 2 = 0 := by
    rw [treeModel_childPairs]
    rfl
  have h1 : childPairs V M unitPolicy 0 1 = (1, V.val M unitPolicy 0 2) ::ₘ 0 := by
    rw [treeModel_childPairs, show (chainTree.kids 1 : Multiset (Fin 3)) = 2 ::ₘ 0 from rfl,
      Multiset.map_cons, Multiset.map_zero,
      FinTree.treeModel_aimProb_of_only hπ 0 (rfl : chainTree.par 2 = some 1) (by decide)]
  have h0 : childPairs V M unitPolicy 0 0 = (1, V.val M unitPolicy 0 1) ::ₘ 0 := by
    rw [treeModel_childPairs, show (chainTree.kids 0 : Multiset (Fin 3)) = 1 ::ₘ 0 from rfl,
      Multiset.map_cons, Multiset.map_zero,
      FinTree.treeModel_aimProb_of_only hπ 0 (rfl : chainTree.par 1 = some 0) (by decide)]
  have r2 := hrec 2
  have r1 := hrec 1
  have r0 := hrec 0
  rw [h2] at r2
  rw [h1] at r1
  rw [h0] at r0
  have hw := (hL _ _ r2).2
  have hv := (hL _ _ r1).2
  have hv' := (hL _ _ r0).2
  simp only [Multiset.map_zero, Multiset.sum_zero, add_zero, Multiset.map_cons,
    Multiset.sum_cons, mul_one] at hw hv hv'
  have key := h6 0 1 _ _ _ _ _ r2 r1 r0
  rw [hv', hv, hw] at key
  have hA0 : 0 < a ^ ζ := Real.rpow_pos_of_pos ha ζ
  have hz : a ^ ζ * a ^ ζ * θ * (θ - 1) = 0 := by linear_combination key
  rcases mul_eq_zero.1 hz with h | h
  · exact absurd h (by positivity)
  · exact hθ1 (by linarith)

/-- **in the readings on realised multisets, (CN0) and (CN2) give (CN1)** where the domain
realises the empty multiset: (CN2) with `m₂ = ∅` compares every two realisations of `m₁`. So the
note's claim that a count can fail (CN1) and meet (CN2) (Section 4.5) needs a reading of (CN2) on
the children of one model.

* `V`: the count (implicit)
* `𝒟`: the domain (implicit)
* `h0`: `AxiomCN0 V 𝒟`
* `h2`: `AxiomCN2 V 𝒟`
* `hleaf`: the empty multiset is realised with some count `w`

The result is `AxiomCN1 V 𝒟`. -/
theorem axiomCN1_of_CN2 {V : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ} (h0 : AxiomCN0 V 𝒟)
    (h2 : AxiomCN2 V 𝒟) (hleaf : ∃ w, CountRecAt V 𝒟 0 w) : AxiomCN1 V 𝒟 := by
  intro m v v' hv hv'
  obtain ⟨w, hw⟩ := hleaf
  have hw1 : w = 1 := by
    obtain ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, hm, rfl⟩ := hw
    apply h0 M πr h s hA
    intro c hc
    unfold childPairs at hm
    have hz : (M.children s).val = 0 := Multiset.map_eq_zero.1 hm
    have hmem := RoundModel.mem_children.2 hc
    rw [← Finset.mem_val, hz] at hmem
    simp at hmem
  have := h2 m 0 v w v' hv hw (by rw [add_zero]; exact hv')
  rw [hw1] at this
  linarith

/-- **the count after a chance event that the sequences may skip**: the chance event has the
branches `i : Fin k`, leaves of probability `r i`, and branch `i` records the sequence `ℓ i`;
the branches that record one sequence merge into one goal, so
`V = 1 + ∑_j (a ∑_{ℓ i = j} r i)^ζ`. With `ℓ` injective every branch is recorded.

* `k`: the number of branches (implicit)
* `a`: the discount of one step
* `ζ`: the exponent
* `r`: the probabilities of the branches
* `ℓ`: the sequence that each branch records

The result is `1 + ∑ j ∈ univ.image ℓ, (a * ∑ i with ℓ i = j, r i) ^ ζ`. -/
noncomputable def skipCountAt {k : ℕ} (a ζ : ℝ) (r : Fin k → ℝ) (ℓ : Fin k → Fin k) : ℝ :=
  1 + ∑ j ∈ Finset.univ.image ℓ, (a * ∑ i ∈ Finset.univ.filter (fun i => ℓ i = j), r i) ^ ζ

/-- **B4 at one chance event** (the note's Section 5.1): the count of the recorded sequences
after a chance event with leaves as branches is the same for every merging of the branches,
for all such events, exactly if `ζ = 1`. The pairs `(r i, V = 1)` of the branches do not depend
on the merging, so REC holds at such events for every reading of which events are recorded
exactly if `ζ = 1`; for `ζ ≠ 1` REC forces every chance event into the sequence.

The result is the proposition: for all `a > 0` and `ζ > 0`, every `skipCountAt a ζ r ℓ` with
`r ≥ 0` equals `skipCountAt a ζ r ℓ'` iff `ζ = 1`. -/
def ChanceEventRecorded : Prop :=
  ∀ a ζ : ℝ, 0 < a → 0 < ζ →
    ((∀ (k : ℕ) (r : Fin k → ℝ) (ℓ ℓ' : Fin k → Fin k), (∀ i, 0 ≤ r i) →
      skipCountAt a ζ r ℓ = skipCountAt a ζ r ℓ') ↔ ζ = 1)

/-- at `ζ = 1` the count after a chance event does not depend on the merging.

* `k`: the number of branches (implicit)
* `a`: the discount
* `r`: the probabilities
* `ℓ`: the sequences

The result is `skipCountAt a 1 r ℓ = 1 + a * ∑ i, r i`. -/
theorem skipCountAt_one {k : ℕ} (a : ℝ) (r : Fin k → ℝ) (ℓ : Fin k → Fin k) :
    skipCountAt a 1 r ℓ = 1 + a * ∑ i, r i := by
  unfold skipCountAt
  simp only [Real.rpow_one, ← Finset.mul_sum]
  rw [Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem ℓ (Finset.mem_univ i))]

/-- `ChanceEventRecorded` holds: at `ζ = 1` by `skipCountAt_one`; for `ζ ≠ 1` two branches of
probability `½`, recorded apart (`2 (a/2)^ζ`) or merged (`a^ζ`), differ.

The result is `ChanceEventRecorded`. -/
theorem chanceEventRecorded : ChanceEventRecorded := by
  intro a ζ ha hζ
  constructor
  · intro hall
    have key := hall 2 (fun _ => 1 / 2) id (fun _ => 0) (fun _ => by norm_num)
    unfold skipCountAt at key
    have himg : (Finset.univ.image fun _ : Fin 2 => (0 : Fin 2)) = {0} :=
      Finset.image_const Finset.univ_nonempty _
    rw [himg, Finset.image_id] at key
    simp only [id, Finset.filter_eq', Finset.mem_univ, ite_true, Finset.sum_singleton,
      Fin.sum_univ_two] at key
    have hsum : (∑ i ∈ Finset.univ.filter (fun _ : Fin 2 => True), (1 / 2 : ℝ)) = 1 := by
      simp
    rw [hsum, mul_one] at key
    have h2 : (a * (1 / 2)) ^ ζ = a ^ ζ * (1 / 2) ^ ζ :=
      Real.mul_rpow ha.le (by norm_num)
    rw [h2] at key
    have hA0 : 0 < a ^ ζ := Real.rpow_pos_of_pos ha ζ
    have hhalf : (1 / 2 : ℝ) ^ ζ = 1 / 2 := by
      have : a ^ ζ * (2 * (1 / 2 : ℝ) ^ ζ - 1) = 0 := by linear_combination key
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hA0.ne'
      · linarith
    have hlog := congrArg Real.log hhalf
    rw [Real.log_rpow (by norm_num)] at hlog
    have hne : Real.log (1 / 2 : ℝ) ≠ 0 := by
      rw [one_div, Real.log_inv]
      exact neg_ne_zero.2 (Real.log_pos (by norm_num)).ne'
    have := mul_right_cancel₀ hne (hlog.trans (one_mul _).symm)
    exact this
  · rintro rfl k r ℓ ℓ' _
    rw [skipCountAt_one, skipCountAt_one]

end SafeAgents
