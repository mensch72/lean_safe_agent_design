import SafeAgents.Power.Axioms.CountTreeFirst
import SafeAgents.Power.Axioms.CountTreeIndep

/-!
# Step G1 of the bridge: acyclic graphs

Step J8 of `notes/phase-a-g-semimarkov.md`, Section 6: the step G1 of the note's Section 5.1.

* **The domain 𝒟₁** (`singletonDagDomain`): the models of 𝒟₀ without the condition that the
  graph be a forest (`RoundModel.SingletonDag`): models of the Round domain, whose graph is
  acyclic by the rank, with singleton goals and Assumption T. It contains 𝒟₀
  (`singletonTreeDomain_sub_dag`).
* **Compatibility with the unfolding.** The unfolding of the future of a state of a graph is a
  tree whose root has the same pairs `(q, V(c))` as the state, since the unfolding of a child is
  the tree of its own future. In the readings on realised multisets this is (CN1) on 𝒟₁: the
  count at a state of a graph is that of every model of 𝒟₀ (or of 𝒟₁) with the same pairs.
* The axioms on 𝒟₁ give those on 𝒟₀ (`AxiomCN0.restrict` to `AxiomCN6.restrict`).
* `FirstTheoremCountGraph` (`firstTheoremCountGraph`): (CN0) to (CN5) on 𝒟₁ give `V = V_θ` on
  𝒟₁ (`n2CountTheta`), so `V(s) = 1 + Σ_{s′} (a q(s, s′))^ζ (θ + V(s′) − 1)` summed over the
  successors of the graph; `FirstTheoremCountGraphN2` (`firstTheoremCountGraphN2`): with (CN6),
  N2 on graphs, `V(s) = 1 + a^ζ Σ_{s′} q(s, s′)^ζ V(s′)` (`n2Count`). `n2CountTheta` meets
  (CN0) to (CN5) on 𝒟₁ (`n2CountTheta_axioms`), so the theorem is not empty.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **A model of the domain 𝒟₁ of step G1** (the note's Section 5.1): a model of the Round
domain (`WF`, so its graph is acyclic by the rank) whose goals are the singletons of all states
(`SingletonGoals`) and which meets Assumption T for every human under every policy of the robot;
unlike `SingletonTree`, a state may have several predecessors.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model

The result is a proposition. -/
def SingletonDag (M : RoundModel n St Ar Ah Γ ℝ) : Prop :=
  M.WF ∧ M.SingletonGoals ∧
    ∀ πr : St → FinDist ℝ Ar, IsPolicy M.robotMenu πr → ∀ h, M.AssumptionT πr h

end RoundModel

/-- **The domain 𝒟₁ of step G1**: the models of the Round domain over ℝ with acyclic graphs,
singleton goals and Assumption T (`RoundModel.SingletonDag`).

It has no parameters; the result is a domain. -/
def singletonDagDomain : RoundDomain ℝ := fun _ _ _ _ _ M => M.SingletonDag

/-- the domain 𝒟₁ of step G1 (`singletonDagDomain`). -/
local notation "𝒟₁" => singletonDagDomain

/-- the domain 𝒟₀ of the bridge G0 (`singletonTreeDomain`). -/
local notation "𝒟₀" => singletonTreeDomain

/-- 𝒟₀ is a part of 𝒟₁: a tree is an acyclic graph.

It has no parameters; the result is `SubDomain singletonTreeDomain singletonDagDomain`. -/
theorem singletonTreeDomain_sub_dag : SubDomain 𝒟₀ 𝒟₁ :=
  fun _ _ _ _ _ _ hM => ⟨hM.1, hM.2.1, hM.2.2.2⟩

/-- 𝒟₁ is a part of the Round domain.

It has no parameters; the result is `SubDomain singletonDagDomain (roundDomain ℝ)`. -/
theorem singletonDagDomain_sub : SubDomain 𝒟₁ (roundDomain ℝ) :=
  fun _ _ _ _ _ _ hM => hM.1

section Restrict

variable {V : RoundCountObject ℝ} {𝒟 𝒟' : RoundDomain ℝ}

/-- a realisation of the pairs in a part of a domain is one in the domain.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `hsub`: `SubDomain 𝒟 𝒟'`
* `m`, `v`: the pairs and the count (implicit)
* `hr`: `CountRecAt V 𝒟 m v`

The result is `CountRecAt V 𝒟' m v`. -/
theorem countRecAt_mono (hsub : SubDomain 𝒟 𝒟') {m : Multiset (ℝ × ℝ)} {v : ℝ}
    (hr : CountRecAt V 𝒟 m v) : CountRecAt V 𝒟' m v := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, hm, hv⟩ := hr
  exact ⟨n, St, Ar, Ah, Γ, M, πr, h, s, ⟨hsub M hA.1, hA.2⟩, hm, hv⟩

/-- a realisation of the goals in a part of a domain is one in the domain.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `hsub`: `SubDomain 𝒟 𝒟'`
* `m`, `v`: the goals and the count (implicit)
* `hr`: `CountGoalsAt V 𝒟 m v`

The result is `CountGoalsAt V 𝒟' m v`. -/
theorem countGoalsAt_mono (hsub : SubDomain 𝒟 𝒟') {m : Multiset (ℕ × ℝ)} {v : ℝ}
    (hr : CountGoalsAt V 𝒟 m v) : CountGoalsAt V 𝒟' m v := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, hm, hv⟩ := hr
  exact ⟨n, St, Ar, Ah, Γ, M, πr, h, s, ⟨hsub M hA.1, hA.2⟩, hm, hv⟩

/-- a realisation of the pairs by one count is one by another that agrees with it on the
domain.

* `V`, `W`: the two counts (implicit)
* `𝒟`: the domain (implicit)
* `hVW`: `W` is `V` at every admissible pair of `𝒟`
* `m`, `v`: the pairs and the count (implicit)
* `hr`: `CountRecAt V 𝒟 m v`

The result is `CountRecAt W 𝒟 m v`. -/
theorem countRecAt_congr {W : RoundCountObject ℝ}
    (hVW : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm 𝒟 M πr →
      V.val M πr h s = W.val M πr h s)
    {m : Multiset (ℝ × ℝ)} {v : ℝ} (hr : CountRecAt V 𝒟 m v) : CountRecAt W 𝒟 m v := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, hm, hv⟩ := hr
  refine ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, ?_, by rw [← hVW M πr h s hA, hv]⟩
  rw [← hm]
  unfold childPairs
  exact Multiset.map_congr rfl fun c _ => by rw [hVW M πr h c hA]

/-- (CN0) on a domain gives (CN0) on a part.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `h`: `AxiomCN0 V 𝒟'`
* `hsub`: `SubDomain 𝒟 𝒟'`

The result is `AxiomCN0 V 𝒟`. -/
theorem AxiomCN0.restrict (h : AxiomCN0 V 𝒟') (hsub : SubDomain 𝒟 𝒟') : AxiomCN0 V 𝒟 :=
  fun M πr hh s hA hs => h M πr hh s ⟨hsub M hA.1, hA.2⟩ hs

/-- (CN1) on a domain gives (CN1) on a part.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `h`: `AxiomCN1 V 𝒟'`
* `hsub`: `SubDomain 𝒟 𝒟'`

The result is `AxiomCN1 V 𝒟`. -/
theorem AxiomCN1.restrict (h : AxiomCN1 V 𝒟') (hsub : SubDomain 𝒟 𝒟') : AxiomCN1 V 𝒟 :=
  fun m v v' h₁ h₂ => h m v v' (countRecAt_mono hsub h₁) (countRecAt_mono hsub h₂)

/-- (CN2) on a domain gives (CN2) on a part.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `h`: `AxiomCN2 V 𝒟'`
* `hsub`: `SubDomain 𝒟 𝒟'`

The result is `AxiomCN2 V 𝒟`. -/
theorem AxiomCN2.restrict (h : AxiomCN2 V 𝒟') (hsub : SubDomain 𝒟 𝒟') : AxiomCN2 V 𝒟 :=
  fun m₁ m₂ v₁ v₂ v h₁ h₂ h₃ => h m₁ m₂ v₁ v₂ v (countRecAt_mono hsub h₁)
    (countRecAt_mono hsub h₂) (countRecAt_mono hsub h₃)

/-- (CN3) on a domain gives (CN3) on a part.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `h`: `AxiomCN3 V 𝒟'`
* `hsub`: `SubDomain 𝒟 𝒟'`

The result is `AxiomCN3 V 𝒟`. -/
theorem AxiomCN3.restrict (h : AxiomCN3 V 𝒟') (hsub : SubDomain 𝒟 𝒟') : AxiomCN3 V 𝒟 :=
  fun m x v v' h₁ h₂ => h m x v v' (countRecAt_mono hsub h₁) (countRecAt_mono hsub h₂)

/-- (CN4) on a domain gives (CN4) on a part.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `h`: `AxiomCN4 V 𝒟'`
* `hsub`: `SubDomain 𝒟 𝒟'`

The result is `AxiomCN4 V 𝒟`. -/
theorem AxiomCN4.restrict (h : AxiomCN4 V 𝒟') (hsub : SubDomain 𝒟 𝒟') : AxiomCN4 V 𝒟 := by
  refine ⟨fun m q x q' x' v v' h₁ h₂ hlt => h.1 m q x q' x' v v' (countRecAt_mono hsub h₁)
    (countRecAt_mono hsub h₂) hlt, fun m q x v h₁ ε hε => ?_⟩
  obtain ⟨δ, hδ, hδ'⟩ := h.2 m q x v (countRecAt_mono hsub h₁) ε hε
  exact ⟨δ, hδ, fun q' x' v' h₂ => hδ' q' x' v' (countRecAt_mono hsub h₂)⟩

/-- (CN5) on a domain gives (CN5) on a part.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `h`: `AxiomCN5 V 𝒟'`
* `hsub`: `SubDomain 𝒟 𝒟'`

The result is `AxiomCN5 V 𝒟`. -/
theorem AxiomCN5.restrict (h : AxiomCN5 V 𝒟') (hsub : SubDomain 𝒟 𝒟') : AxiomCN5 V 𝒟 :=
  fun m v v' h₁ h₂ => h m v v' (countGoalsAt_mono hsub h₁) (countGoalsAt_mono hsub h₂)

/-- (CN6) on a domain gives (CN6) on a part.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `h`: `AxiomCN6 V 𝒟'`
* `hsub`: `SubDomain 𝒟 𝒟'`

The result is `AxiomCN6 V 𝒟`. -/
theorem AxiomCN6.restrict (h : AxiomCN6 V 𝒟') (hsub : SubDomain 𝒟 𝒟') : AxiomCN6 V 𝒟 :=
  fun m q x x' w v v' h₀ h₁ h₂ => h m q x x' w v v' (countRecAt_mono hsub h₀)
    (countRecAt_mono hsub h₁) (countRecAt_mono hsub h₂)

end Restrict

/-- **The first theorem of the count on acyclic graphs** (step G1, the note's Section 5.1): a
count that meets (CN0) to (CN5) on 𝒟₁, where (CN1) is the compatibility with the unfolding, is
`V_θ` there for some `a, ζ, θ > 0`: it is summed over the successors of the graph.

**Status**: proved in Lean (`firstTheoremCountGraph`).

The result is the proposition. -/
def FirstTheoremCountGraph : Prop :=
  ∀ V : RoundCountObject ℝ, AxiomCN0 V singletonDagDomain → AxiomCN1 V singletonDagDomain →
    AxiomCN2 V singletonDagDomain → AxiomCN3 V singletonDagDomain →
    AxiomCN4 V singletonDagDomain → AxiomCN5 V singletonDagDomain →
    ∃ a ζ θ : ℝ, 0 < a ∧ 0 < ζ ∧ 0 < θ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (h : Fin n) (s : St), Adm singletonDagDomain M πr →
        V.val M πr h s = (n2CountTheta a ζ θ).val M πr h s

/-- `FirstTheoremCountGraph` holds: on 𝒟₀ the count is `V_θ` (`firstTheoremCountTree`); at a
state of a graph, by induction on the rank, the pairs are those of `V_θ`, every such multiset is
realised on 𝒟₀ (`countReal_gen`; a lone successor has the aim probability 1,
`RoundModel.aimProb_only`), and (CN1) on 𝒟₁ gives the count there, which is the local rule of
`V_θ` (`n2CountTheta_localRule`).

The result is `FirstTheoremCountGraph`. -/
theorem firstTheoremCountGraph : FirstTheoremCountGraph := by
  intro V h0 h1 h2 h3 h4 h5
  have s₀ := singletonTreeDomain_sub_dag
  have r0 : AxiomCN0 V 𝒟₀ := h0.restrict s₀
  have r1 : AxiomCN1 V 𝒟₀ := h1.restrict s₀
  have r2 : AxiomCN2 V 𝒟₀ := h2.restrict s₀
  have r3 : AxiomCN3 V 𝒟₀ := h3.restrict s₀
  have r4 : AxiomCN4 V 𝒟₀ := h4.restrict s₀
  obtain ⟨a, ζ, θ, ha, hζ, hθ, hV0⟩ :=
    firstTheoremCountTree V r0 r1 r2 r3 r4 (h5.restrict s₀)
  refine ⟨a, ζ, θ, ha, hζ, hθ, ?_⟩
  have hR := n2CountTheta_localRule ζ ha.le hθ.le singletonDagDomain_sub
  have hR0 := n2CountTheta_localRule ζ ha.le hθ.le singletonTreeDomain_sub
  have hreal := countReal_gen r0 r2 r3 r4.1 r4.2 r1
  intro n St Ar Ah Γ M πr h s hA
  have hM : M.WF := hA.1.1
  suffices ∀ k s, M.rank s < k → V.val M πr h s = (n2CountTheta a ζ θ).val M πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    have hch : ∀ c ∈ M.children s, V.val M πr h c = (n2CountTheta a ζ θ).val M πr h c :=
      fun c hc => ih c (by
        have := RoundModel.rank_lt_of_isChild hM.form (RoundModel.mem_children.1 hc)
        omega)
    have hm : childPairs V M πr h s = childPairs (n2CountTheta a ζ θ) M πr h s := by
      unfold childPairs
      exact Multiset.map_congr rfl fun c hc => by rw [hch c hc]
    have eθ := (hR _ _ ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, rfl, rfl⟩).2
    by_cases hleaf : ∀ c, ¬ M.IsChild s c
    · rw [h0 M πr h s hA hleaf,
        (n2CountTheta_axioms ha hζ hθ singletonDagDomain_sub).1 M πr h s hA hleaf]
    push Not at hleaf
    obtain ⟨c₀, hc₀⟩ := hleaf
    have hpairs : PairsIn (Set.Ici 1) (childPairs V M πr h s) := by
      intro p hp
      unfold childPairs at hp
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp
      have hcc := RoundModel.mem_children.1 hc
      refine ⟨RoundModel.aimProb_nonneg hM hA.2 hcc, RoundModel.aimProb_le_one hM hA.2 hcc.1, ?_⟩
      rw [Set.mem_Ici, hch c hc]
      have := one_le_n2Count ζ ha.le hM hA.2 h c
      simp only [n2CountTheta]
      nlinarith
    have hcard : 2 ≤ Multiset.card (childPairs V M πr h s) ∨
        ∃ x ∈ Set.Ici (1 : ℝ), childPairs V M πr h s = (1, x) ::ₘ 0 := by
      by_cases honly : ∀ c, M.IsChild s c → c = c₀
      · right
        have hset : M.children s = {c₀} := Finset.eq_singleton_iff_unique_mem.2
          ⟨RoundModel.mem_children.2 hc₀, fun c hc => honly c (RoundModel.mem_children.1 hc)⟩
        have h1q := RoundModel.aimProb_only hM hA.1.2.1 hA.2 (h := h) hc₀ honly
        refine ⟨V.val M πr h c₀, ?_, ?_⟩
        · have := (hpairs (M.aimProb πr h s c₀, V.val M πr h c₀) (by
            unfold childPairs
            exact Multiset.mem_map.2 ⟨c₀, Finset.mem_def.1 (RoundModel.mem_children.2 hc₀),
              rfl⟩)).2.2
          exact this
        · unfold childPairs
          rw [hset, Finset.singleton_val, Multiset.map_singleton, h1q]
          rfl
      · left
        push Not at honly
        obtain ⟨c₁, hc₁, hne⟩ := honly
        unfold childPairs
        rw [Multiset.card_map, Finset.card_val]
        exact Finset.one_lt_card.2 ⟨c₁, RoundModel.mem_children.2 hc₁, c₀,
          RoundModel.mem_children.2 hc₀, hne⟩
    obtain ⟨v, hv⟩ := hreal _ hpairs hcard
    have e1 := h1 _ _ _ ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, rfl, rfl⟩ (countRecAt_mono s₀ hv)
    obtain ⟨n', St', Ar', Ah', Γ', M', πr', h', s', hA', hm', rfl⟩ := hv
    have hm'' : childPairs (n2CountTheta a ζ θ) M' πr' h' s' = childPairs V M πr h s := by
      rw [← hm']
      unfold childPairs
      exact Multiset.map_congr rfl fun c _ => by rw [hV0 M' πr' h' c hA']
    have eθ' := (hR0 _ _ ⟨n', St', Ar', Ah', Γ', M', πr', h', s', hA', rfl, rfl⟩).2
    rw [e1, hV0 M' πr' h' s' hA', eθ', hm'', hm, ← eθ]

/-- **N2 on acyclic graphs** (step G1, the note's Section 5.1): a count that meets (CN0) to
(CN6) on 𝒟₁ is N2 there for some `a, ζ > 0`, `V(s) = 1 + a^ζ Σ_{s′} q(s, s′)^ζ V(s′)` summed
over the successors of the graph.

**Status**: proved in Lean (`firstTheoremCountGraphN2`).

The result is the proposition. -/
def FirstTheoremCountGraphN2 : Prop :=
  ∀ V : RoundCountObject ℝ, AxiomCN0 V singletonDagDomain → AxiomCN1 V singletonDagDomain →
    AxiomCN2 V singletonDagDomain → AxiomCN3 V singletonDagDomain →
    AxiomCN4 V singletonDagDomain → AxiomCN5 V singletonDagDomain →
    AxiomCN6 V singletonDagDomain →
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (h : Fin n) (s : St), Adm singletonDagDomain M πr →
        V.val M πr h s = (n2Count a ζ).val M πr h s

/-- `FirstTheoremCountGraphN2` holds: by `firstTheoremCountGraph` the count is `V_θ` on 𝒟₁, so
`V_θ` meets (CN6) on 𝒟₀ (`countRecAt_congr`), hence `θ = 1` (`countThetaFailsCN6`), and `V_1`
is `n2Count`.

The result is `FirstTheoremCountGraphN2`. -/
theorem firstTheoremCountGraphN2 : FirstTheoremCountGraphN2 := by
  intro V h0 h1 h2 h3 h4 h5 h6
  have s₀ := singletonTreeDomain_sub_dag
  obtain ⟨a, ζ, θ, ha, hζ, hθ, hV⟩ := firstTheoremCountGraph V h0 h1 h2 h3 h4 h5
  have hθ1 : θ = 1 := by
    by_contra hne
    apply countThetaFailsCN6 a ζ θ ha hζ hθ hne
    have h6' : AxiomCN6 V 𝒟₀ := h6.restrict s₀
    have hc : ∀ {m : Multiset (ℝ × ℝ)} {v : ℝ}, CountRecAt (n2CountTheta a ζ θ) 𝒟₀ m v →
        CountRecAt V 𝒟₀ m v :=
      countRecAt_congr fun M πr h s hA => (hV M πr h s ⟨s₀ M hA.1, hA.2⟩).symm
    exact fun m q x x' w v v' r₀ r₁ r₂ => h6' m q x x' w v v' (hc r₀) (hc r₁) (hc r₂)
  refine ⟨a, ζ, ha, hζ, fun M πr h s hA => ?_⟩
  rw [hV M πr h s hA, hθ1]
  simp [n2CountTheta]

end SafeAgents
