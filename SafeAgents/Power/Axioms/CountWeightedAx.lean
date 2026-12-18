import SafeAgents.Power.Axioms.CountWeighted

/-!
# Step G2 from count axioms

A variant of step G2 (the note's Section 5.2, ruling 112) in which the shape of G2
(`AxiomG2Shape`) is replaced by count axioms read on 𝒟₂.

* **The axioms read on 𝒟₂.** (CN0) is read as it stands (`AxiomCN0 V weightedDagDomain`). (CN1)
  to (CN4) and (CN6) read on the pairs `(q, V(c))` would forbid the masses to enter, which N2-w
  needs; they are read on the triples `(Ψ(c), q_c, V(c))` (`AxiomCW1` to `AxiomCW4`, `AxiomCW6`).
  (CN5) read on all of 𝒟₂ fails for N2-w when `ζ ≠ 1` (`not_n2WeightCount_cn5`); it is read on
  the models with equal masses `p₀` (`eqMassDomain`).
* **The gap.** `FirstTheoremCountWeightedAx`: the compatibility axiom, the split axiom and these
  axioms give N2-w on 𝒟₂. It is false (`not_firstTheoremCountWeightedAx`): the count
  `n2WeightPlusCount`, N2-w with the extra term `max(q − w(c), 0) V(c)` (`w = Ψ/p₀`), meets
  every hypothesis and is not N2-w. The axioms fix the term of a successor only where
  `q ≤ w(c)`: equal masses `p₀` give it at `w = 1`, and the split keeps the ratio `q/w`.
* **What closes the gap.** The shape of G2 (`firstTheoremCountWeighted`, proved). In count terms,
  the compatibility at every mass, `AxiomG2CompatAll` (with equal masses `p`, for every
  `p ∈ (0, 1]`, the count is a count of G1): N2-w meets it (`n2WeightCount_compatAll`),
  `n2WeightPlusCount` does not (`not_n2WeightPlusCount_compatAll`). The claim with it,
  `FirstTheoremCountWeightedAll`, is proved (`firstTheoremCountWeightedAll`,
  `CountWeightedAll.lean`; (CW4) and (CW6) are not used there).
* **The root term scaled by `w(s)^(1−ζ)`** (`scaledWeightCount`, beside `RootWeightSplit`): with
  equal masses `p₀` it is N2 (`scaledWeightCount_unit`), but for `ζ ≠ 1` its count depends on
  the mass of the state itself, so it is not REC on the triples (`not_scaledWeightCount_cw1`).

**Status**: every theorem is proved in Lean, with the standard axioms only;
`FirstTheoremCountWeightedAx` is false, `FirstTheoremCountWeightedAll` is proved in
`CountWeightedAll.lean`.
-/

namespace SafeAgents

/-! ### The domain of equal masses -/

/-- **the models of 𝒟₂ with equal masses `p`**.

* `p`: the mass

The result is a domain. -/
def eqMassDomain (p : ℝ) : RoundDomain ℝ :=
  fun _ _ _ _ _ M => weightedDagDomain M ∧ ∀ t, M.mass t = p

/-- the models of 𝒟₂ with equal masses lie in the Round domain.

* `p`: the mass

The result is `SubDomain (eqMassDomain p) (roundDomain ℝ)`. -/
theorem eqMassDomain_sub (p : ℝ) : SubDomain (eqMassDomain p) (roundDomain ℝ) :=
  fun _ _ _ _ _ M hM => singletonDagDomain_sub M (weightedDagDomain_sub M hM.1)

/-! ### The axioms read on the triples -/

/-- **Axiom (CW1), REC on the triples**: on 𝒟₂ the count at `s` is a function of the multiset of
the triples `(Ψ(c), q_c, V(c))` of its successors.

* `V`: the count

The result is that proposition. -/
def AxiomCW1 (V : RoundCountObject ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ × ℝ)) (v v' : ℝ), CountRecW V weightedDagDomain m v →
    CountRecW V weightedDagDomain m v' → v = v'

/-- **Axiom (CW2)**: `V(s) − 1` is additive over disjoint sets of successors, on the triples.

* `V`: the count

The result is that proposition. -/
def AxiomCW2 (V : RoundCountObject ℝ) : Prop :=
  ∀ (m₁ m₂ : Multiset (ℝ × ℝ × ℝ)) (v₁ v₂ v : ℝ), CountRecW V weightedDagDomain m₁ v₁ →
    CountRecW V weightedDagDomain m₂ v₂ → CountRecW V weightedDagDomain (m₁ + m₂) v →
    v - 1 = (v₁ - 1) + (v₂ - 1)

/-- **Axiom (CW3)**: a successor with the aim probability 0 changes nothing, whatever its mass.

* `V`: the count

The result is that proposition. -/
def AxiomCW3 (V : RoundCountObject ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ × ℝ)) (p x v v' : ℝ),
    CountRecW V weightedDagDomain ((p, 0, x) ::ₘ m) v → CountRecW V weightedDagDomain m v' →
    v = v'

/-- **the monotone part of Axiom (CW4)**: at a fixed mass, the count is strictly increasing in
the aim probability of a successor and, where that is positive, in the successor's count.

* `V`: the count

The result is that proposition. -/
def AxiomCW4Mono (V : RoundCountObject ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ × ℝ)) (p q x q' x' v v' : ℝ),
    CountRecW V weightedDagDomain ((p, q, x) ::ₘ m) v →
    CountRecW V weightedDagDomain ((p, q', x') ::ₘ m) v' →
    (q < q' ∧ x = x') ∨ (0 < q ∧ q = q' ∧ x < x') → v < v'

/-- **the continuous part of Axiom (CW4)**: the count is continuous in the aim probability and
the count of one successor while its mass and the other triples stay.

* `V`: the count

The result is that proposition. -/
def AxiomCW4Cont (V : RoundCountObject ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ × ℝ)) (p q x v : ℝ), CountRecW V weightedDagDomain ((p, q, x) ::ₘ m) v →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q' x' v' : ℝ,
      CountRecW V weightedDagDomain ((p, q', x') ::ₘ m) v' → |q' - q| < δ → |x' - x| < δ →
      |v' - v| < ε

/-- **Axiom (CW4)**: `AxiomCW4Mono` and `AxiomCW4Cont`.

* `V`: the count

The result is that conjunction. -/
def AxiomCW4 (V : RoundCountObject ℝ) : Prop :=
  AxiomCW4Mono V ∧ AxiomCW4Cont V

/-- **Axiom (CW6), homogeneity on the triples**: the term that a successor adds is proportional
to its count.

* `V`: the count

The result is that proposition. -/
def AxiomCW6 (V : RoundCountObject ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ × ℝ)) (p q x x' w v v' : ℝ), CountRecW V weightedDagDomain m w →
    CountRecW V weightedDagDomain ((p, q, x) ::ₘ m) v →
    CountRecW V weightedDagDomain ((p, q, x') ::ₘ m) v' → (v - w) * x' = (v' - w) * x

/-! ### Counts with a local rule on the triples -/

/-- **A local rule on the triples**: on 𝒟₂, at every realised state the triples of the successors
have positive masses, aim probabilities at least 0 and counts at least 1, and the count is
`1 + Σ G(Ψ(c), q_c, V(c))`.

* `V`: the count
* `G`: the term of a successor

The result is a proposition. -/
def CountLocalRuleW (V : RoundCountObject ℝ) (G : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ × ℝ)) (v : ℝ), CountRecW V weightedDagDomain m v →
    (∀ t ∈ m, 0 < t.1 ∧ 0 ≤ t.2.1 ∧ 1 ≤ t.2.2) ∧
      v = 1 + (m.map fun t => G t.1 t.2.1 t.2.2).sum

section LocalRule

variable {V : RoundCountObject ℝ} {G : ℝ → ℝ → ℝ → ℝ}

/-- a count with a local rule on the triples meets (CN0) on 𝒟₂.

* `V`: the count (implicit)
* `G`: the term (implicit)
* `hV`: the local rule

The result is `AxiomCN0 V weightedDagDomain`. -/
theorem axiomCN0_of_localRuleW (hV : CountLocalRuleW V G) : AxiomCN0 V weightedDagDomain := by
  intro n St Ar Ah Γ M πr h s hA hs
  have hc : M.children s = ∅ := Finset.eq_empty_of_forall_notMem fun c hc =>
    hs c (RoundModel.mem_children.1 hc)
  have hm : childTriples V M πr h s = 0 := by simp [childTriples, hc]
  simpa using (hV 0 _ ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, hm, rfl⟩).2

/-- a count with a local rule on the triples meets (CW1).

* `V`: the count (implicit)
* `G`: the term (implicit)
* `hV`: the local rule

The result is `AxiomCW1 V`. -/
theorem axiomCW1_of_localRuleW (hV : CountLocalRuleW V G) : AxiomCW1 V := fun m _ _ h₁ h₂ =>
  (hV m _ h₁).2.trans (hV m _ h₂).2.symm

/-- a count with a local rule on the triples meets (CW2).

* `V`: the count (implicit)
* `G`: the term (implicit)
* `hV`: the local rule

The result is `AxiomCW2 V`. -/
theorem axiomCW2_of_localRuleW (hV : CountLocalRuleW V G) : AxiomCW2 V := by
  intro m₁ m₂ v₁ v₂ v h₁ h₂ h
  rw [(hV _ _ h₁).2, (hV _ _ h₂).2, (hV _ _ h).2, Multiset.map_add, Multiset.sum_add]
  ring

/-- a count with a local rule on the triples whose term vanishes at the aim probability 0 meets
(CW3).

* `V`: the count (implicit)
* `G`: the term (implicit)
* `hV`: the local rule
* `hG`: `G p 0 x = 0` for `p > 0`

The result is `AxiomCW3 V`. -/
theorem axiomCW3_of_localRuleW (hV : CountLocalRuleW V G) (hG : ∀ p x, 0 < p → G p 0 x = 0) :
    AxiomCW3 V := by
  intro m p x v v' h₁ h₂
  have hp := ((hV _ _ h₁).1 (p, 0, x) (Multiset.mem_cons_self _ _)).1
  rw [(hV _ _ h₁).2, (hV _ _ h₂).2, Multiset.map_cons, Multiset.sum_cons, hG p x hp, zero_add]

/-- a count with a local rule on the triples whose term is continuous and strictly increasing on
the realised triples meets (CW4).

* `V`: the count (implicit)
* `G`: the term (implicit)
* `hV`: the local rule
* `hc`: at every mass `p > 0`, `G p` is continuous as a function of the pair `(q, x)`
* `hq`: `G` is strictly increasing in `q ≥ 0` at every mass `p > 0` and count `x ≥ 1`
* `hx`: `G` is strictly increasing in `x ≥ 1` at every mass `p > 0` and `q > 0`

The result is `AxiomCW4 V`. -/
theorem axiomCW4_of_localRuleW (hV : CountLocalRuleW V G)
    (hc : ∀ p, 0 < p → Continuous fun u : ℝ × ℝ => G p u.1 u.2)
    (hq : ∀ p q q' x, 0 < p → 0 ≤ q → q < q' → 1 ≤ x → G p q x < G p q' x)
    (hx : ∀ p q x x', 0 < p → 0 < q → 1 ≤ x → x < x' → G p q x < G p q x') : AxiomCW4 V := by
  refine ⟨fun m p q x q' x' v v' h₁ h₂ hlt => ?_, fun m p q x v h₁ ε hε => ?_⟩
  · obtain ⟨hp₁, rfl⟩ := hV _ _ h₁
    obtain ⟨-, rfl⟩ := hV _ _ h₂
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hm := hp₁ (p, q, x) (Multiset.mem_cons_self _ _)
    rcases hlt with ⟨hlt, rfl⟩ | ⟨hq0, rfl, hlt⟩
    · linarith [hq p q q' x hm.1 hm.2.1 hlt hm.2.2]
    · linarith [hx p q x x' hm.1 hq0 hm.2.2 hlt]
  · have hp := ((hV _ _ h₁).1 (p, q, x) (Multiset.mem_cons_self _ _)).1
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.1 ((hc p hp).continuousAt (x := (q, x))) ε hε
    refine ⟨δ, hδ, fun q' x' v' h₂ hq' hx' => ?_⟩
    rw [(hV _ _ h₁).2, (hV _ _ h₂).2]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hd : dist (q', x') (q, x) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hq' hx'
    have := hball hd
    rw [Real.dist_eq] at this
    convert this using 2
    ring

/-- a count with a local rule on the triples whose term is proportional to the successor's count
meets (CW6).

* `V`: the count (implicit)
* `G`: the term (implicit)
* `hV`: the local rule
* `hG`: `G p q x * x' = G p q x' * x`

The result is `AxiomCW6 V`. -/
theorem axiomCW6_of_localRuleW (hV : CountLocalRuleW V G)
    (hG : ∀ p q x x', G p q x * x' = G p q x' * x) : AxiomCW6 V := by
  intro m p q x x' w v v' h₀ h₁ h₂
  rw [(hV _ _ h₀).2, (hV _ _ h₁).2, (hV _ _ h₂).2]
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have := hG p q x x'
  linarith

/-- a count with a local rule on the triples whose term splits as the masses do meets
`AxiomG2Split`.

* `V`: the count (implicit)
* `G`: the term (implicit)
* `hV`: the local rule
* `hG`: `G(p₁ + p₂, q, x) = G(p₁, q p₁/(p₁ + p₂), x) + G(p₂, q p₂/(p₁ + p₂), x)` for
  `p₁, p₂ > 0`, `p₁ + p₂ ≤ 1` and `q ∈ (0, 1]`

The result is `AxiomG2Split V`. -/
theorem axiomG2Split_of_localRuleW (hV : CountLocalRuleW V G)
    (hG : ∀ p₁ p₂ q x, 0 < p₁ → 0 < p₂ → p₁ + p₂ ≤ 1 → 0 < q → q ≤ 1 →
      G (p₁ + p₂) q x = G p₁ (q * p₁ / (p₁ + p₂)) x + G p₂ (q * p₂ / (p₁ + p₂)) x) :
    AxiomG2Split V := by
  intro m p₁ p₂ q x v v' hp₁ hp₂ hp hq0 hq1 h₁ h₂
  rw [(hV _ _ h₁).2, (hV _ _ h₂).2]
  simp only [Multiset.map_cons, Multiset.sum_cons]
  rw [hG p₁ p₂ q x hp₁ hp₂ hp hq0 hq1]
  ring

end LocalRule

/-- a realisation of the (depth, probability) of the goals by one count is one by another that
agrees with it on the domain.

* `V`, `W`: the two counts (implicit)
* `𝒟`: the domain (implicit)
* `hVW`: `V` and `W` agree on the admissible pairs of `𝒟`
* `m`: the multiset of (depth, probability) (implicit)
* `v`: the count (implicit)
* `hr`: the realisation by `V`

The result is `CountGoalsAt W 𝒟 m v`. -/
theorem countGoalsAt_congr {V W : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ}
    (hVW : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm 𝒟 M πr →
      V.val M πr h s = W.val M πr h s)
    {m : Multiset (ℕ × ℝ)} {v : ℝ} (hr : CountGoalsAt V 𝒟 m v) : CountGoalsAt W 𝒟 m v := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, hm, hv⟩ := hr
  exact ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, hm, by rw [← hVW M πr h s hA, hv]⟩

/-! ### Counts by a fold with masses -/

/-- **the count of a fold with masses**: `V(s) = 1 + Σ_c G(Ψ(c), q_c, V(c))`, by the fold with
the fuel `rank + 1`.

* `G`: the term of a successor

The result is a count. -/
noncomputable def wFoldCount (G : ℝ → ℝ → ℝ → ℝ) : RoundCountObject ℝ where
  val M πr h s := M.wFold πr h G (M.rank s + 1) s

/-- **the recursion of a fold with masses**, in a model with the laws of the form.

* `G`: the term of a successor
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is the equation at `s`. -/
theorem wFoldCount_eq (G : ℝ → ℝ → ℝ → ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (s : St) :
    (wFoldCount G).val M πr h s = 1 + ∑ c ∈ M.children s,
      G (M.mass c) (M.aimProb πr h s c) ((wFoldCount G).val M πr h c) := by
  show M.wFold πr h G (M.rank s + 1) s = _
  simp only [RoundModel.wFold]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun c hc => ?_)
  have hr := RoundModel.rank_lt_of_isChild hM (RoundModel.mem_children.1 hc)
  have := RoundModel.wFold_add hM πr h G (M.rank c + 1) c (Nat.lt_succ_self _)
    (M.rank s - (M.rank c + 1))
  rw [show M.rank c + 1 + (M.rank s - (M.rank c + 1)) = M.rank s by omega] at this
  show _ = G _ _ (M.wFold πr h G (M.rank c + 1) c)
  rw [this]

/-- **a fold with a factor is at least 1** on 𝒟₂: with `G(p, q, x) = g(p, q) x` and `g ≥ 0` for
`p > 0`, `q ≥ 0`.

* `g`: the factor of a successor (implicit)
* `hg`: `g p q ≥ 0` for `p > 0` and `q ≥ 0`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: `M` and `πr` are admissible in 𝒟₂
* `h`: the human
* `s`: the state

The result is `1 ≤ (wFoldCount fun p q x => g p q * x).val M πr h s`. -/
theorem wFoldCount_one_le {g : ℝ → ℝ → ℝ} (hg : ∀ p q, 0 < p → 0 ≤ q → 0 ≤ g p q) {n : ℕ}
    {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
    (hA : Adm weightedDagDomain M πr) (h : Fin n) (s : St) :
    1 ≤ (wFoldCount fun p q x => g p q * x).val M πr h s := by
  have hM : M.WF := hA.1.1.1
  suffices ∀ k s, M.rank s < k → 1 ≤ (wFoldCount fun p q x => g p q * x).val M πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    rw [wFoldCount_eq _ hM.form]
    have : 0 ≤ ∑ c ∈ M.children s, g (M.mass c) (M.aimProb πr h s c) *
        (wFoldCount fun p q x => g p q * x).val M πr h c := by
      refine Finset.sum_nonneg fun c hc => ?_
      have hcc := RoundModel.mem_children.1 hc
      have hr := RoundModel.rank_lt_of_isChild hM.form hcc
      exact mul_nonneg (hg _ _ (hA.1.2 c).1 (RoundModel.aimProb_nonneg hM hA.2 hcc))
        (by linarith [ih c (by omega)])
    linarith

/-- **a fold with a factor has a local rule on the triples**.

* `g`: the factor of a successor (implicit)
* `hg`: `g p q ≥ 0` for `p > 0` and `q ≥ 0`

The result is the local rule with the term `g(p, q) x`. -/
theorem wFoldCount_localRuleW {g : ℝ → ℝ → ℝ} (hg : ∀ p q, 0 < p → 0 ≤ q → 0 ≤ g p q) :
    CountLocalRuleW (wFoldCount fun p q x => g p q * x) fun p q x => g p q * x := by
  rintro m v ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, rfl, rfl⟩
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ht
    have hcc := RoundModel.mem_children.1 (Finset.mem_def.2 hc)
    exact ⟨(hA.1.2 c).1, RoundModel.aimProb_nonneg hA.1.1.1 hA.2 hcc,
      wFoldCount_one_le hg hA h c⟩
  · rw [wFoldCount_eq _ hA.1.1.1.form, childTriples, Multiset.map_map,
      Finset.sum_eq_multiset_sum]
    rfl

/-- **the axioms read on 𝒟₂ for a fold with a factor**: (CN0) on 𝒟₂, (CW1) to (CW4) and (CW6),
for a factor `g ≥ 0` that vanishes at `q = 0`, is continuous and strictly increasing in `q ≥ 0`
and positive at `q > 0`, at every mass `p > 0`.

* `g`: the factor of a successor (implicit)
* `hg`: `g p q ≥ 0` for `p > 0` and `q ≥ 0`
* `hg0`: `g p 0 = 0` for `p > 0`
* `hgc`: `g p` is continuous for `p > 0`
* `hgm`: `g p` is strictly increasing on `[0, ∞)` for `p > 0`
* `hgp`: `g p q > 0` for `p > 0` and `q > 0`

The result is the conjunction of the six axioms. -/
theorem wFoldCount_axiomsW {g : ℝ → ℝ → ℝ} (hg : ∀ p q, 0 < p → 0 ≤ q → 0 ≤ g p q)
    (hg0 : ∀ p, 0 < p → g p 0 = 0) (hgc : ∀ p, 0 < p → Continuous (g p))
    (hgm : ∀ p q q', 0 < p → 0 ≤ q → q < q' → g p q < g p q')
    (hgp : ∀ p q, 0 < p → 0 < q → 0 < g p q) :
    AxiomCN0 (wFoldCount fun p q x => g p q * x) weightedDagDomain ∧
      AxiomCW1 (wFoldCount fun p q x => g p q * x) ∧
      AxiomCW2 (wFoldCount fun p q x => g p q * x) ∧
      AxiomCW3 (wFoldCount fun p q x => g p q * x) ∧
      AxiomCW4 (wFoldCount fun p q x => g p q * x) ∧
      AxiomCW6 (wFoldCount fun p q x => g p q * x) := by
  have hV := wFoldCount_localRuleW hg
  refine ⟨axiomCN0_of_localRuleW hV, axiomCW1_of_localRuleW hV, axiomCW2_of_localRuleW hV,
    axiomCW3_of_localRuleW hV fun p x hp => by rw [hg0 p hp, zero_mul],
    axiomCW4_of_localRuleW hV (fun p hp => ((hgc p hp).comp continuous_fst).mul continuous_snd)
      (fun p q q' x hp hq hlt hx => mul_lt_mul_of_pos_right (hgm p q q' hp hq hlt)
        (by linarith))
      (fun p q x x' hp hq _ hlt => mul_lt_mul_of_pos_left hlt (hgp p q hp hq)),
    axiomCW6_of_localRuleW hV fun p q x x' => by ring⟩

/-! ### N2-w and the count with the extra term -/

/-- N2-w is the fold with the factor `(p/p₀)^(1−ζ) (a q)^ζ`.

* `a`, `ζ`, `p₀`: as in `n2WeightCount`

The result is that equation of counts. -/
theorem n2WeightCount_eq_wFold (a ζ p₀ : ℝ) :
    n2WeightCount a ζ p₀ = wFoldCount fun p q x => ((p / p₀) ^ (1 - ζ) * (a * q) ^ ζ) * x :=
  rfl

/-- **The count with the extra term** (the counter-object): N2-w with the extra term
`max(q − Ψ(c)/p₀, 0) V(c)` for each successor, which is 0 where `q ≤ w(c)`.

* `a`, `ζ`, `p₀`: as in `n2WeightCount`

The result is a count. -/
noncomputable def n2WeightPlusCount (a ζ p₀ : ℝ) : RoundCountObject ℝ :=
  wFoldCount fun p q x => ((p / p₀) ^ (1 - ζ) * (a * q) ^ ζ + max (q - p / p₀) 0) * x

/-- the factor of N2-w meets the conditions of `wFoldCount_axiomsW`, for `a, ζ, p₀ > 0`.

* `a`, `ζ`, `p₀`: as in `n2WeightCount` (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `h0`: `0 < p₀`

The result is the five conditions. -/
theorem n2WeightFactor_conds {a ζ p₀ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (h0 : 0 < p₀) :
    (∀ p q, 0 < p → 0 ≤ q → 0 ≤ (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ) ∧
      (∀ p, 0 < p → (p / p₀) ^ (1 - ζ) * (a * 0) ^ ζ = 0) ∧
      (∀ p, 0 < p → Continuous fun q => (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ) ∧
      (∀ p q q', 0 < p → 0 ≤ q → q < q' →
        (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ < (p / p₀) ^ (1 - ζ) * (a * q') ^ ζ) ∧
      (∀ p q, 0 < p → 0 < q → 0 < (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ) := by
  refine ⟨fun p q hp hq => by positivity, fun p _ => by simp [Real.zero_rpow hζ.ne'],
    fun p _ => continuous_const.mul ((Real.continuous_rpow_const hζ.le).comp
      (continuous_const.mul continuous_id)),
    fun p q q' hp hq hlt => mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (by positivity) (mul_lt_mul_of_pos_left hlt ha) hζ) (by positivity),
    fun p q hp hq => by positivity⟩

/-- the factor of the count with the extra term meets the conditions of `wFoldCount_axiomsW`,
for `a, ζ, p₀ > 0`.

* `a`, `ζ`, `p₀`: as in `n2WeightCount` (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `h0`: `0 < p₀`

The result is the five conditions. -/
theorem n2WeightPlusFactor_conds {a ζ p₀ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (h0 : 0 < p₀) :
    (∀ p q, 0 < p → 0 ≤ q → 0 ≤ (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ + max (q - p / p₀) 0) ∧
      (∀ p, 0 < p → (p / p₀) ^ (1 - ζ) * (a * 0) ^ ζ + max (0 - p / p₀) 0 = 0) ∧
      (∀ p, 0 < p → Continuous fun q => (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ + max (q - p / p₀) 0) ∧
      (∀ p q q', 0 < p → 0 ≤ q → q < q' →
        (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ + max (q - p / p₀) 0 <
          (p / p₀) ^ (1 - ζ) * (a * q') ^ ζ + max (q' - p / p₀) 0) ∧
      (∀ p q, 0 < p → 0 < q → 0 < (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ + max (q - p / p₀) 0) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := n2WeightFactor_conds ha hζ h0
  refine ⟨fun p q hp hq => add_nonneg (c1 p q hp hq) (le_max_right _ _), fun p hp => ?_,
    fun p hp => (c3 p hp).add ((continuous_id.sub continuous_const).max continuous_const),
    fun p q q' hp hq hlt => add_lt_add_of_lt_of_le (c4 p q q' hp hq hlt)
      (max_le_max (by linarith) le_rfl),
    fun p q hp hq => add_pos_of_pos_of_nonneg (c5 p q hp hq) (le_max_right _ _)⟩
  rw [c2 p hp, zero_add, max_eq_right (by have := div_pos hp h0; linarith)]

/-- **N2-w meets the axioms read on 𝒟₂**: (CN0) on 𝒟₂, (CW1) to (CW4) and (CW6), for
`a, ζ, p₀ > 0`.

* `a`, `ζ`, `p₀`: as in `n2WeightCount` (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `h0`: `0 < p₀`

The result is the conjunction of the six axioms. -/
theorem n2WeightCount_axiomsW {a ζ p₀ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (h0 : 0 < p₀) :
    AxiomCN0 (n2WeightCount a ζ p₀) weightedDagDomain ∧ AxiomCW1 (n2WeightCount a ζ p₀) ∧
      AxiomCW2 (n2WeightCount a ζ p₀) ∧ AxiomCW3 (n2WeightCount a ζ p₀) ∧
      AxiomCW4 (n2WeightCount a ζ p₀) ∧ AxiomCW6 (n2WeightCount a ζ p₀) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := n2WeightFactor_conds ha hζ h0
  exact wFoldCount_axiomsW c1 c2 c3 c4 c5

/-- **The count with the extra term meets the axioms read on 𝒟₂**: (CN0) on 𝒟₂, (CW1) to (CW4)
and (CW6), for `a, ζ, p₀ > 0`.

* `a`, `ζ`, `p₀`: as in `n2WeightPlusCount` (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `h0`: `0 < p₀`

The result is the conjunction of the six axioms. -/
theorem n2WeightPlusCount_axiomsW {a ζ p₀ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (h0 : 0 < p₀) :
    AxiomCN0 (n2WeightPlusCount a ζ p₀) weightedDagDomain ∧ AxiomCW1 (n2WeightPlusCount a ζ p₀) ∧
      AxiomCW2 (n2WeightPlusCount a ζ p₀) ∧ AxiomCW3 (n2WeightPlusCount a ζ p₀) ∧
      AxiomCW4 (n2WeightPlusCount a ζ p₀) ∧ AxiomCW6 (n2WeightPlusCount a ζ p₀) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := n2WeightPlusFactor_conds ha hζ h0
  exact wFoldCount_axiomsW c1 c2 c3 c4 c5

/-- **the count with the extra term with equal masses `p₀` is N2**: there `q ≤ 1 = w(c)`, so the
extra term is 0.

* `a`, `ζ`, `p₀`: as in `n2WeightPlusCount` (implicit)
* `h0`: `p₀ ≠ 0`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: `M` and `πr` are admissible in 𝒟₂
* `hm`: every mass is `p₀`
* `h`: the human
* `s`: the state

The result is `(n2WeightPlusCount a ζ p₀).val M πr h s = (n2Count a ζ).val M πr h s`. -/
theorem n2WeightPlusCount_unit {a ζ p₀ : ℝ} (h0 : p₀ ≠ 0) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} (hA : Adm weightedDagDomain M πr)
    (hm : ∀ t, M.mass t = p₀) (h : Fin n) (s : St) :
    (n2WeightPlusCount a ζ p₀).val M πr h s = (n2Count a ζ).val M πr h s := by
  have hM : M.WF := hA.1.1.1
  suffices ∀ k s, M.rank s < k →
      (n2WeightPlusCount a ζ p₀).val M πr h s = (n2Count a ζ).val M πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    rw [n2WeightPlusCount, wFoldCount_eq _ hM.form, n2Count_eq_sum a ζ hM.form]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun c hc => ?_)
    have hcc := RoundModel.mem_children.1 hc
    have hr := RoundModel.rank_lt_of_isChild hM.form hcc
    have hq1 := RoundModel.aimProb_le_one hM hA.2 (h := h) (c := c) hcc.1
    rw [← n2WeightPlusCount, ih c (by omega), hm c, div_self h0, Real.one_rpow, one_mul,
      max_eq_right (by linarith), add_zero]

/-- **the count with the extra term meets the compatibility axiom of G2**, with `V₁ = n2Count a ζ`,
for `a, ζ, p₀ > 0`.

* `a`, `ζ`, `p₀`: as in `n2WeightPlusCount` (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `h0`: `0 < p₀`

The result is `AxiomG2Compat (n2WeightPlusCount a ζ p₀) p₀`. -/
theorem n2WeightPlusCount_compat {a ζ p₀ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (h0 : 0 < p₀) :
    AxiomG2Compat (n2WeightPlusCount a ζ p₀) p₀ :=
  ⟨n2Count a ζ, n2Count_axioms ha hζ singletonDagDomain_sub,
    fun _ _ h s hA hm => n2WeightPlusCount_unit h0.ne' hA hm h s⟩

/-- **the count with the extra term meets the split axiom of G2**: with `w_i = p_i/p₀` and
`q_i = q p_i/p`, `q_i − w_i = (p_i/p)(q − w)`, so the extra term splits as the masses do, and the
term of N2-w splits by (W2) (`weightTheorem_necessity`); for `a, ζ, p₀ > 0`.

* `a`, `ζ`, `p₀`: as in `n2WeightPlusCount` (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `h0`: `0 < p₀`

The result is `AxiomG2Split (n2WeightPlusCount a ζ p₀)`. -/
theorem n2WeightPlusCount_split {a ζ p₀ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (h0 : 0 < p₀) :
    AxiomG2Split (n2WeightPlusCount a ζ p₀) := by
  obtain ⟨c1, -, -, -, -⟩ := n2WeightPlusFactor_conds ha hζ h0
  refine axiomG2Split_of_localRuleW (wFoldCount_localRuleW c1) ?_
  intro p₁ p₂ q x hp₁ hp₂ hp hq0 hq1
  have hW := (axiomW2_iff_binary ζ _).1 (weightTheorem_necessity ζ p₀ h0).2.2 p₁ p₂ q hp₁ hp₂
    hp hq0 hq1
  have hp0 : 0 < p₁ + p₂ := by linarith
  have hm : ∀ pi, 0 < pi → max (q * pi / (p₁ + p₂) - pi / p₀) 0 =
      pi / (p₁ + p₂) * max (q - (p₁ + p₂) / p₀) 0 := by
    intro pi hpi
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    congr 1
    field_simp
  rw [hm p₁ hp₁, hm p₂ hp₂, Real.mul_rpow ha.le hq0.le, Real.mul_rpow ha.le (by positivity),
    Real.mul_rpow ha.le (by positivity)]
  have hsum : p₁ / (p₁ + p₂) + p₂ / (p₁ + p₂) = 1 := by field_simp
  linear_combination a ^ ζ * x * hW - max (q - (p₁ + p₂) / p₀) 0 * x * hsum

/-- **(CN5) on the models with equal masses** for a count that is N2 there, for `a, ζ > 0`.

* `V`: the count (implicit)
* `a`, `ζ`: the discount and the exponent (implicit)
* `p₀`: the mass (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `hV`: `V` is `n2Count a ζ` on the models of 𝒟₂ with equal masses `p₀`

The result is `AxiomCN5 V (eqMassDomain p₀)`. -/
theorem axiomCN5_eqMass_of_n2 {V : RoundCountObject ℝ} {a ζ p₀ : ℝ} (ha : 0 < a) (hζ : 0 < ζ)
    (hV : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm (eqMassDomain p₀) M πr →
      V.val M πr h s = (n2Count a ζ).val M πr h s) :
    AxiomCN5 V (eqMassDomain p₀) := fun m v v' r r' =>
  (n2Count_axioms ha hζ (eqMassDomain_sub p₀)).2.2.2.2.2.1 m v v' (countGoalsAt_congr hV r)
    (countGoalsAt_congr hV r')

/-! ### The claim and the counter-object -/

/-- **G2 from count axioms** (the note's Section 5.2, ruling 112): the compatibility axiom with
`p₀ ∈ (0, 1]`, the split axiom, (CN0) on 𝒟₂, (CW1) to (CW4), (CN5) on the models with equal
masses `p₀` and (CW6) give N2-w on 𝒟₂ for some `a, ζ > 0`.

**Status**: false (`not_firstTheoremCountWeightedAx`).

The result is the proposition. -/
def FirstTheoremCountWeightedAx : Prop :=
  ∀ (V : RoundCountObject ℝ) (p₀ : ℝ), 0 < p₀ → p₀ ≤ 1 → AxiomG2Compat V p₀ →
    AxiomG2Split V → AxiomCN0 V weightedDagDomain → AxiomCW1 V → AxiomCW2 V → AxiomCW3 V →
    AxiomCW4 V → AxiomCN5 V (eqMassDomain p₀) → AxiomCW6 V →
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (h : Fin n) (s : St), Adm weightedDagDomain M πr →
        V.val M πr h s = (n2WeightCount a ζ p₀).val M πr h s

/-- `(1/2)^x = (1/2)^y` gives `x = y`.

* `x`, `y`: the exponents (implicit)
* `h`: `(1/2)^x = (1/2)^y`

The result is `x = y`. -/
theorem half_rpow_injective {x y : ℝ} (h : ((1 : ℝ) / 2) ^ x = (1 / 2) ^ y) : x = y := by
  have h4 := congrArg Real.log h
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at h4
  exact mul_right_cancel₀ (Real.log_neg (by norm_num) (by norm_num)).ne h4

/-- **the count with the extra term is not N2-w**, for any `a′ > 0` and `ζ′`, when
`a > 0` and `p₀ ∈ (0, 1]`: on the cherry with equal masses `p₀` both are N2, so
`(a t)^ζ = (a′ t)^ζ′` for `t ∈ [0, 1]`, hence `ζ′ = ζ` and `a′^ζ = a^ζ`; on the chain
`0 → 1` with the mass `p₀/2` at the child, reached surely, they differ by `max(1 − ½, 0) = ½`.

* `a`, `ζ`, `p₀`: as in `n2WeightPlusCount` (implicit)
* `ha`: `0 < a`
* `h0`: `0 < p₀`
* `h1`: `p₀ ≤ 1`

The result is that no `a′ > 0`, `ζ′` make the count N2-w on 𝒟₂. -/
theorem n2WeightPlusCount_ne {a ζ p₀ : ℝ} (ha : 0 < a) (h0 : 0 < p₀)
    (h1 : p₀ ≤ 1) :
    ¬ ∃ a' ζ' : ℝ, 0 < a' ∧ ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm weightedDagDomain M πr →
      (n2WeightPlusCount a ζ p₀).val M πr h s = (n2WeightCount a' ζ' p₀).val M πr h s := by
  rintro ⟨a', ζ', ha', hV⟩
  have hcmp : ∀ t, 0 ≤ t → t ≤ 1 → (a * t) ^ ζ = (a' * t) ^ ζ' := by
    intro t ht0 ht1
    have hA := FinTree.weightedModel_adm (T := cherryTree) (q := fun _ => t) (Ψ := fun _ => p₀)
      (fun _ => ⟨ht0, ht1⟩) (fun _ => ⟨h0, h1⟩)
    obtain ⟨e, -, -⟩ := cherryTree_weighted_val (V := n2WeightPlusCount a ζ p₀)
      (fun p q x => ((p / p₀) ^ (1 - ζ) * (a * q) ^ ζ + max (q - p / p₀) 0) * x)
      fun x => wFoldCount_eq _ hA.1.1.1.form _ _ x
    obtain ⟨f, -, -⟩ := cherryTree_weighted_val (V := n2WeightCount a' ζ' p₀)
      (fun p q x => (p / p₀) ^ (1 - ζ') * (a' * q) ^ ζ' * x)
      fun x => n2WeightCount_eq a' ζ' p₀ hA.1.1.1.form _ _ x
    rw [hV _ _ _ 0 hA] at e
    simp only [div_self h0.ne', Real.one_rpow, one_mul, mul_one] at e f
    rw [max_eq_right (by linarith : t - 1 ≤ 0)] at e
    linarith
  have e1 : a ^ ζ = a' ^ ζ' := by simpa using hcmp 1 zero_le_one le_rfl
  have hapos : 0 < a ^ ζ := Real.rpow_pos_of_pos ha ζ
  have hζζ : ζ = ζ' := by
    have e2 := hcmp (1 / 2) (by norm_num) (by norm_num)
    rw [Real.mul_rpow ha.le (by norm_num), Real.mul_rpow ha'.le (by norm_num), ← e1] at e2
    exact half_rpow_injective (mul_left_cancel₀ hapos.ne' e2)
  -- the chain `0 → 1` with the masses `1, p₀/2`
  have hΨ : ∀ v : Fin 2,
      0 < (![1, p₀ / 2] : Fin 2 → ℝ) v ∧ (![1, p₀ / 2] : Fin 2 → ℝ) v ≤ 1 := by
    intro v
    fin_cases v
    · exact ⟨one_pos, le_rfl⟩
    · exact ⟨by simp; linarith, by simp; linarith⟩
  have hA := FinTree.weightedModel_adm (T := stepTree) (q := fun _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) hΨ
  obtain ⟨e, -⟩ := stepTree_weighted_val (V := n2WeightPlusCount a ζ p₀)
    (fun p q x => ((p / p₀) ^ (1 - ζ) * (a * q) ^ ζ + max (q - p / p₀) 0) * x)
    fun x => wFoldCount_eq _ hA.1.1.1.form _ _ x
  obtain ⟨f, -⟩ := stepTree_weighted_val (V := n2WeightCount a' ζ' p₀)
    (fun p q x => (p / p₀) ^ (1 - ζ') * (a' * q) ^ ζ' * x)
    fun x => n2WeightCount_eq a' ζ' p₀ hA.1.1.1.form _ _ x
  rw [hV _ _ _ 0 hA] at e
  have hw : p₀ / 2 / p₀ = 1 / 2 := by field_simp
  have e' : (n2WeightCount a' ζ' p₀).val (stepTree.weightedModel (fun _ => 1) ![1, p₀ / 2])
      unitPolicy 0 0 = 1 + ((p₀ / 2 / p₀) ^ (1 - ζ) * (a * 1) ^ ζ +
        max (1 - p₀ / 2 / p₀) 0) * 1 := e
  have f' : (n2WeightCount a' ζ' p₀).val (stepTree.weightedModel (fun _ => 1) ![1, p₀ / 2])
      unitPolicy 0 0 = 1 + (p₀ / 2 / p₀) ^ (1 - ζ') * (a' * 1) ^ ζ' * 1 := f
  have e1' : a' ^ ζ = a ^ ζ := by rw [e1, hζζ]
  have key := e'.symm.trans f'
  rw [hw, ← hζζ] at key
  simp only [mul_one] at key
  rw [e1'] at key
  have hmx : max ((1 : ℝ) - 1 / 2) 0 = 1 / 2 := by norm_num
  rw [hmx] at key
  linarith

/-- **`FirstTheoremCountWeightedAx` is false**: the count with the extra term, at `a = ζ = p₀ = 1`,
meets every hypothesis (`n2WeightPlusCount_compat`, `n2WeightPlusCount_split`,
`n2WeightPlusCount_axiomsW`, `axiomCN5_eqMass_of_n2`) and is not N2-w (`n2WeightPlusCount_ne`).

The result is `¬ FirstTheoremCountWeightedAx`. -/
theorem not_firstTheoremCountWeightedAx : ¬ FirstTheoremCountWeightedAx := by
  intro hT
  obtain ⟨c0, c1, c2, c3, c4, c6⟩ := n2WeightPlusCount_axiomsW (a := 1) (ζ := 1) (p₀ := 1)
    one_pos one_pos one_pos
  obtain ⟨a', ζ', ha', -, hV⟩ := hT (n2WeightPlusCount 1 1 1) 1 one_pos le_rfl
    (n2WeightPlusCount_compat one_pos one_pos one_pos)
    (n2WeightPlusCount_split one_pos one_pos one_pos) c0 c1 c2 c3 c4
    (axiomCN5_eqMass_of_n2 one_pos one_pos fun _ _ h s hA =>
      n2WeightPlusCount_unit one_ne_zero ⟨hA.1.1, hA.2⟩ hA.1.2 h s) c6
  exact n2WeightPlusCount_ne one_pos one_pos le_rfl ⟨a', ζ', ha', hV⟩

/-! ### What closes the gap -/

/-- **The compatibility at every mass**: for every `p ∈ (0, 1]`, with equal masses `p` the count
is a count of G1 (`AxiomG2Compat V p`).

* `V`: the count

The result is that proposition. -/
def AxiomG2CompatAll (V : RoundCountObject ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 → AxiomG2Compat V p

/-- **N2-w meets the compatibility at every mass**: with equal masses `p` it is N2 with the
discount `a (p/p₀)^((1−ζ)/ζ)`, for `a, ζ, p₀ > 0`.

* `a`, `ζ`, `p₀`: as in `n2WeightCount` (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `h0`: `0 < p₀`

The result is `AxiomG2CompatAll (n2WeightCount a ζ p₀)`. -/
theorem n2WeightCount_compatAll {a ζ p₀ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (h0 : 0 < p₀) :
    AxiomG2CompatAll (n2WeightCount a ζ p₀) := by
  intro p hp _
  refine ⟨n2Count (a * (p / p₀) ^ ((1 - ζ) / ζ)) ζ,
    n2Count_axioms (by positivity) hζ singletonDagDomain_sub, fun M πr h s hA hm => ?_⟩
  have hM : M.WF := hA.1.1.1
  suffices ∀ k s, M.rank s < k → (n2WeightCount a ζ p₀).val M πr h s =
      (n2Count (a * (p / p₀) ^ ((1 - ζ) / ζ)) ζ).val M πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    rw [n2WeightCount_eq a ζ p₀ hM.form, n2Count_eq_sum _ ζ hM.form]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun c hc => ?_)
    have hcc := RoundModel.mem_children.1 hc
    have hr := RoundModel.rank_lt_of_isChild hM.form hcc
    have hq0 := RoundModel.aimProb_nonneg hM hA.2 (h := h) hcc
    rw [ih c (by omega), hm c]
    congr 1
    have hw : 0 ≤ p / p₀ := by positivity
    rw [Real.mul_rpow (x := a * (p / p₀) ^ ((1 - ζ) / ζ)) (by positivity) hq0,
      Real.mul_rpow (x := a) (y := (p / p₀) ^ ((1 - ζ) / ζ)) ha.le (by positivity),
      ← Real.rpow_mul hw, div_mul_cancel₀ _ hζ.ne',
      Real.mul_rpow ha.le hq0]
    ring

/-- **The count with the extra term fails the compatibility at every mass**, for `a, ζ > 0` and
`p₀ ∈ (0, 1]`: with equal masses `p₀/2` it would be N2 with some `a₁`, `ζ₁`
(`firstTheoremCountGraphN2`); on the cherry with the aim probabilities `t` this gives
`(½)^(1−ζ) (a t)^ζ + max(t − ½, 0) = (a₁ t)^ζ₁`, which `t = ¼, ½` make a power of `t` and
`t = 1` contradicts.

* `a`, `ζ`, `p₀`: as in `n2WeightPlusCount` (implicit)
* `ha`: `0 < a`
* `h0`: `0 < p₀`
* `h1`: `p₀ ≤ 1`

The result is `¬ AxiomG2CompatAll (n2WeightPlusCount a ζ p₀)`. -/
theorem not_n2WeightPlusCount_compatAll {a ζ p₀ : ℝ} (ha : 0 < a) (h0 : 0 < p₀)
    (h1 : p₀ ≤ 1) : ¬ AxiomG2CompatAll (n2WeightPlusCount a ζ p₀) := by
  intro hC
  obtain ⟨V₁, ⟨c0, c1, c2, c3, c4, c5, c6⟩, hC1⟩ := hC (p₀ / 2) (by positivity) (by linarith)
  obtain ⟨a₁, ζ₁, ha₁, -, hV₁⟩ := firstTheoremCountGraphN2 V₁ c0 c1 c2 c3 c4 c5 c6
  have hw : p₀ / 2 / p₀ = 1 / 2 := by field_simp
  have hcmp : ∀ t, 0 ≤ t → t ≤ 1 →
      (1 / 2) ^ (1 - ζ) * (a * t) ^ ζ + max (t - 1 / 2) 0 = (a₁ * t) ^ ζ₁ := by
    intro t ht0 ht1
    have hA := FinTree.weightedModel_adm (T := cherryTree) (q := fun _ => t)
      (Ψ := fun _ => p₀ / 2) (fun _ => ⟨ht0, ht1⟩) (fun _ => ⟨by positivity, by linarith⟩)
    have hN : ∀ x, (n2WeightPlusCount a ζ p₀).val
        (cherryTree.weightedModel (fun _ => t) fun _ => p₀ / 2) unitPolicy 0 x =
        (n2Count a₁ ζ₁).val (cherryTree.weightedModel (fun _ => t) fun _ => p₀ / 2)
          unitPolicy 0 x :=
      fun x => (hC1 _ _ _ x hA (FinTree.weightedModel_mass _ _ _)).trans
        (hV₁ _ _ _ x ⟨weightedDagDomain_sub _ hA.1, hA.2⟩)
    obtain ⟨e, -, -⟩ := cherryTree_weighted_val (V := n2WeightPlusCount a ζ p₀)
      (fun p q x => ((p / p₀) ^ (1 - ζ) * (a * q) ^ ζ + max (q - p / p₀) 0) * x)
      fun x => wFoldCount_eq _ hA.1.1.1.form _ _ x
    obtain ⟨f, -, -⟩ := cherryTree_weighted_val (V := n2Count a₁ ζ₁)
      (fun _ q x => (a₁ * q) ^ ζ₁ * x) fun x => n2Count_eq_sum a₁ ζ₁ hA.1.1.1.form _ _ x
    rw [hN] at e
    simp only [mul_one] at e f
    rw [hw] at e
    linarith
  have e1 := hcmp 1 zero_le_one le_rfl
  have e2 := hcmp (1 / 2) (by norm_num) (by norm_num)
  have e4 := hcmp (1 / 4) (by norm_num) (by norm_num)
  rw [show max ((1 : ℝ) - 1 / 2) 0 = 1 / 2 by norm_num, mul_one, mul_one] at e1
  rw [show max ((1 : ℝ) / 2 - 1 / 2) 0 = 0 by norm_num, add_zero, Real.mul_rpow ha.le
    (by norm_num), Real.mul_rpow ha₁.le (by norm_num)] at e2
  rw [show max ((1 : ℝ) / 4 - 1 / 2) 0 = 0 by norm_num, add_zero,
    show (1 : ℝ) / 4 = 1 / 2 * (1 / 2) by norm_num, Real.mul_rpow ha.le (by norm_num),
    Real.mul_rpow ha₁.le (by norm_num), Real.mul_rpow (by norm_num) (by norm_num),
    Real.mul_rpow (x := (1 : ℝ) / 2) (by norm_num) (by norm_num)] at e4
  have hX : 0 < ((1 : ℝ) / 2) ^ ζ := by positivity
  have hY : 0 < ((1 : ℝ) / 2) ^ ζ₁ := by positivity
  have hA₁ : 0 < a₁ ^ ζ₁ := by positivity
  have h3 : a₁ ^ ζ₁ * ((1 : ℝ) / 2) ^ ζ₁ * (((1 : ℝ) / 2) ^ ζ - (1 / 2) ^ ζ₁) = 0 := by
    linear_combination e4 - ((1 : ℝ) / 2) ^ ζ * e2
  have hXY : ((1 : ℝ) / 2) ^ ζ = (1 / 2) ^ ζ₁ := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (by positivity)
    · linarith
  rw [hXY] at e2
  have h4 : (1 / 2) ^ (1 - ζ) * a ^ ζ = a₁ ^ ζ₁ :=
    mul_right_cancel₀ hY.ne' (by linear_combination e2)
  linarith

/-- **G2 from count axioms with the compatibility at every mass** (the note's Section 5.2,
ruling 112): `AxiomG2CompatAll`, the split axiom, (CN0) on 𝒟₂, (CW1) to (CW4) and (CW6) give
N2-w on 𝒟₂ for some `a, ζ > 0`. N2-w meets the hypotheses (`n2WeightCount_compatAll`,
`n2WeightCount_split`, `n2WeightCount_axiomsW`) and the count with the extra term fails the
first (`not_n2WeightPlusCount_compatAll`).

**Status**: proved (`firstTheoremCountWeightedAll`,
`SafeAgents/Power/Axioms/CountWeightedAll.lean`); (CW4) and (CW6) are not used
(`countWeighted_of_compatAll`).

The result is the proposition. -/
def FirstTheoremCountWeightedAll : Prop :=
  ∀ (V : RoundCountObject ℝ) (p₀ : ℝ), 0 < p₀ → p₀ ≤ 1 → AxiomG2CompatAll V →
    AxiomG2Split V → AxiomCN0 V weightedDagDomain → AxiomCW1 V → AxiomCW2 V → AxiomCW3 V →
    AxiomCW4 V → AxiomCW6 V →
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (h : Fin n) (s : St), Adm weightedDagDomain M πr →
        V.val M πr h s = (n2WeightCount a ζ p₀).val M πr h s

/-! ### (CN5) on all of 𝒟₂, and the root term scaled -/

/-- `(1/p₀)^(1−ζ) ≠ (½/p₀)^(1−ζ)` for `p₀ > 0` and `ζ ≠ 1`.

* `ζ`, `p₀`: the exponent and the precision (implicit)
* `h0`: `0 < p₀`
* `hζ`: `ζ ≠ 1`

The result is that inequality. -/
theorem inv_rpow_ne_half {ζ p₀ : ℝ} (h0 : 0 < p₀) (hζ : ζ ≠ 1) :
    (1 / p₀) ^ (1 - ζ) ≠ (1 / 2 / p₀) ^ (1 - ζ) := by
  intro h
  rw [show (1 : ℝ) / 2 / p₀ = 1 / 2 * (1 / p₀) by ring,
    Real.mul_rpow (by norm_num) (by positivity)] at h
  have hpos : 0 < (1 / p₀) ^ (1 - ζ) := by positivity
  have h2 : ((1 : ℝ) / 2) ^ (1 - ζ) = 1 :=
    mul_right_cancel₀ hpos.ne' (h.symm.trans (one_mul _).symm)
  have := half_rpow_injective (h2.trans (Real.rpow_zero _).symm)
  exact hζ (by linarith)

/-- **N2-w fails (CN5) read on all of 𝒟₂**, for `a > 0`, `ζ ≠ 1` and `p₀ > 0`: the chains
`0 → 1` with the masses `1, 1` and `1, ½` have the same goals with the same depths and
probabilities, and N2-w is `1 + (Ψ(1)/p₀)^(1−ζ) a^ζ` at their roots.

* `a`, `ζ`, `p₀`: as in `n2WeightCount` (implicit)
* `ha`: `0 < a`
* `hζ`: `ζ ≠ 1`
* `h0`: `0 < p₀`

The result is `¬ AxiomCN5 (n2WeightCount a ζ p₀) weightedDagDomain`. -/
theorem not_n2WeightCount_cn5 {a ζ p₀ : ℝ} (ha : 0 < a) (hζ : ζ ≠ 1) (h0 : 0 < p₀) :
    ¬ AxiomCN5 (n2WeightCount a ζ p₀) weightedDagDomain := by
  intro h5
  have hq : ∀ v : Fin 2, 0 ≤ (fun _ => (1 : ℝ)) v ∧ (fun _ => (1 : ℝ)) v ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hΨ₁ : ∀ v : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) v ∧ (![1, 1] : Fin 2 → ℝ) v ≤ 1 := by
    intro v
    fin_cases v <;> exact ⟨by norm_num, by norm_num⟩
  have hΨ₂ : ∀ v : Fin 2, 0 < (![1, 1 / 2] : Fin 2 → ℝ) v ∧ (![1, 1 / 2] : Fin 2 → ℝ) v ≤ 1 := by
    intro v
    fin_cases v <;> exact ⟨by norm_num, by norm_num⟩
  have hA₁ := FinTree.weightedModel_adm (T := stepTree) hq hΨ₁
  have hA₂ := FinTree.weightedModel_adm (T := stepTree) hq hΨ₂
  obtain ⟨e₁, -⟩ := stepTree_weighted_val (V := n2WeightCount a ζ p₀)
    (fun p q x => (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ * x)
    fun x => n2WeightCount_eq a ζ p₀ hA₁.1.1.1.form _ _ x
  obtain ⟨e₂, -⟩ := stepTree_weighted_val (V := n2WeightCount a ζ p₀)
    (fun p q x => (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ * x)
    fun x => n2WeightCount_eq a ζ p₀ hA₂.1.1.1.form _ _ x
  have hv := h5 _ _ _ ⟨1, Fin 2, Unit, TreeAct (Fin 2), Fin 2, _, unitPolicy, 0, 0, hA₁, rfl, rfl⟩
    ⟨1, Fin 2, Unit, TreeAct (Fin 2), Fin 2, _, unitPolicy, 0, 0, hA₂, rfl, rfl⟩
  have e₁' : (n2WeightCount a ζ p₀).val (stepTree.weightedModel (fun _ => 1) ![1, 1])
      unitPolicy 0 0 = 1 + (1 / p₀) ^ (1 - ζ) * (a * 1) ^ ζ * 1 := e₁
  have e₂' : (n2WeightCount a ζ p₀).val (stepTree.weightedModel (fun _ => 1) ![1, 1 / 2])
      unitPolicy 0 0 = 1 + (1 / 2 / p₀) ^ (1 - ζ) * (a * 1) ^ ζ * 1 := e₂
  rw [e₁', e₂', mul_one, mul_one] at hv
  have hapos : 0 < a ^ ζ := Real.rpow_pos_of_pos ha ζ
  exact inv_rpow_ne_half h0 hζ (mul_right_cancel₀ hapos.ne' (by linarith))

/-- **The root term scaled by the weight** (the note's Section 5.2, the second reading of the
[open] point, beside `RootWeightSplit`): `V(s) = w(s)^(1−ζ) Ñ(s)` with `Ñ` N2-w and
`w = Ψ/p₀`, so every goal `{t}` carries the weights of all the states on the path from `s` to `t`,
`s` included.

* `a`, `ζ`, `p₀`: as in `n2WeightCount`

The result is a count. -/
noncomputable def scaledWeightCount (a ζ p₀ : ℝ) : RoundCountObject ℝ where
  val M πr h s := (M.mass s / p₀) ^ (1 - ζ) * (n2WeightCount a ζ p₀).val M πr h s

/-- **the scaled root term with equal masses `p₀` is N2**.

* `a`, `ζ`: the discount and the exponent
* `p₀`: the precision (implicit)
* `h0`: `p₀ ≠ 0`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `hm`: every mass is `p₀`
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is `(scaledWeightCount a ζ p₀).val M πr h s = (n2Count a ζ).val M πr h s`. -/
theorem scaledWeightCount_unit (a ζ : ℝ) {p₀ : ℝ} (h0 : p₀ ≠ 0) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF) (hm : ∀ t, M.mass t = p₀)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (scaledWeightCount a ζ p₀).val M πr h s = (n2Count a ζ).val M πr h s := by
  show (M.mass s / p₀) ^ (1 - ζ) * _ = _
  rw [hm s, div_self h0, Real.one_rpow, one_mul, n2WeightCount_unit a ζ h0 hM hm]

/-- **the scaled root term meets the compatibility axiom of G2**, for `a, ζ, p₀ > 0`.

* `a`, `ζ`, `p₀`: as in `scaledWeightCount` (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `h0`: `0 < p₀`

The result is `AxiomG2Compat (scaledWeightCount a ζ p₀) p₀`. -/
theorem scaledWeightCount_compat {a ζ p₀ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (h0 : 0 < p₀) :
    AxiomG2Compat (scaledWeightCount a ζ p₀) p₀ :=
  ⟨n2Count a ζ, n2Count_axioms ha hζ singletonDagDomain_sub,
    fun _ πr h s hA hm => scaledWeightCount_unit a ζ h0.ne' hA.1.1.1.form hm πr h s⟩

/-- **The scaled root term is not REC on the triples**, for `a > 0`, `ζ ≠ 1` and `p₀ > 0`: the
chains `0 → 1` with the masses `1, 1` and `½, 1` have the same triple `(1, 1, (1/p₀)^(1−ζ))` at
the root, and the counts `(Ψ(0)/p₀)^(1−ζ) (1 + (1/p₀)^(1−ζ) a^ζ)` differ.

* `a`, `ζ`, `p₀`: as in `scaledWeightCount` (implicit)
* `ha`: `0 < a`
* `hζ`: `ζ ≠ 1`
* `h0`: `0 < p₀`

The result is `¬ AxiomCW1 (scaledWeightCount a ζ p₀)`. -/
theorem not_scaledWeightCount_cw1 {a ζ p₀ : ℝ} (ha : 0 < a) (hζ : ζ ≠ 1) (h0 : 0 < p₀) :
    ¬ AxiomCW1 (scaledWeightCount a ζ p₀) := by
  intro h1
  have hq : ∀ v : Fin 2, 0 ≤ (fun _ => (1 : ℝ)) v ∧ (fun _ => (1 : ℝ)) v ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hπ : IsPolicy (stepTree.treeModel fun _ => 1).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  have hΨ₁ : ∀ v : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) v ∧ (![1, 1] : Fin 2 → ℝ) v ≤ 1 := by
    intro v
    fin_cases v <;> exact ⟨by norm_num, by norm_num⟩
  have hΨ₂ : ∀ v : Fin 2, 0 < (![1 / 2, 1] : Fin 2 → ℝ) v ∧ (![1 / 2, 1] : Fin 2 → ℝ) v ≤ 1 := by
    intro v
    fin_cases v <;> exact ⟨by norm_num, by norm_num⟩
  have hA₁ := FinTree.weightedModel_adm (T := stepTree) hq hΨ₁
  have hA₂ := FinTree.weightedModel_adm (T := stepTree) hq hΨ₂
  obtain ⟨e₁, l₁⟩ := stepTree_weighted_val (V := n2WeightCount a ζ p₀)
    (fun p q x => (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ * x)
    fun x => n2WeightCount_eq a ζ p₀ hA₁.1.1.1.form _ _ x
  obtain ⟨e₂, l₂⟩ := stepTree_weighted_val (V := n2WeightCount a ζ p₀)
    (fun p q x => (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ * x)
    fun x => n2WeightCount_eq a ζ p₀ hA₂.1.1.1.form _ _ x
  have ht : ∀ Ψ : Fin 2 → ℝ, Ψ 1 = 1 →
      (n2WeightCount a ζ p₀).val (stepTree.weightedModel (fun _ => 1) Ψ) unitPolicy 0 1 = 1 →
      childTriples (scaledWeightCount a ζ p₀) (stepTree.weightedModel (fun _ => 1) Ψ)
        unitPolicy 0 0 = (1, 1, (1 / p₀) ^ (1 - ζ)) ::ₘ 0 := by
    intro Ψ hΨ hl
    rw [FinTree.weightedModel_childTriples, show stepTree.kids 0 = [1] by decide, List.map_cons,
      List.map_nil, FinTree.treeModel_aimProb_of_only hπ 0
        (show stepTree.par 1 = some 0 from rfl) (by decide)]
    show (([(Ψ 1, (1 : ℝ), ((stepTree.weightedModel (fun _ => 1) Ψ).mass 1 / p₀) ^ (1 - ζ) *
      (n2WeightCount a ζ p₀).val (stepTree.weightedModel (fun _ => 1) Ψ) unitPolicy 0 1)] :
        List (ℝ × ℝ × ℝ)) : Multiset (ℝ × ℝ × ℝ)) = _
    rw [FinTree.weightedModel_mass, hΨ, hl, mul_one]
    rfl
  have hv := h1 _ _ _ ⟨1, Fin 2, Unit, TreeAct (Fin 2), Fin 2, _, unitPolicy, 0, 0, hA₁,
    ht _ rfl l₁, rfl⟩ ⟨1, Fin 2, Unit, TreeAct (Fin 2), Fin 2, _, unitPolicy, 0, 0, hA₂,
    ht _ rfl l₂, rfl⟩
  have v₁ : (scaledWeightCount a ζ p₀).val (stepTree.weightedModel (fun _ => 1) ![1, 1])
      unitPolicy 0 0 = (1 / p₀) ^ (1 - ζ) * (1 + (1 / p₀) ^ (1 - ζ) * (a * 1) ^ ζ * 1) := by
    show ((stepTree.weightedModel (fun _ => 1) ![1, 1]).mass 0 / p₀) ^ (1 - ζ) * _ = _
    rw [FinTree.weightedModel_mass, e₁]
    rfl
  have v₂ : (scaledWeightCount a ζ p₀).val (stepTree.weightedModel (fun _ => 1) ![1 / 2, 1])
      unitPolicy 0 0 = (1 / 2 / p₀) ^ (1 - ζ) * (1 + (1 / p₀) ^ (1 - ζ) * (a * 1) ^ ζ * 1) := by
    show ((stepTree.weightedModel (fun _ => 1) ![1 / 2, 1]).mass 0 / p₀) ^ (1 - ζ) * _ = _
    rw [FinTree.weightedModel_mass, e₂]
    rfl
  rw [v₁, v₂] at hv
  have hN : 0 < 1 + (1 / p₀) ^ (1 - ζ) * (a * 1) ^ ζ * 1 := by positivity
  exact inv_rpow_ne_half h0 hζ (mul_right_cancel₀ hN.ne' hv)

end SafeAgents
