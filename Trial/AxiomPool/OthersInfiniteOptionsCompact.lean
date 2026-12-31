import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Trial.AxiomPool.OthersReadings

/-!
# Infinite option sets for the readings of Section 7.3

The finite definitions in `Trial/AxiomPool/OthersReadings.lean` take maxima and minima over
finite lists of options. Here we extend the two pure readings, `sureShown` (the person chooses
first, the others see the choice) and `sureSeeing` (the others choose first, the person sees the
choice), to arbitrary topological option spaces. Compactness and joint continuity replace
finiteness: the extrema are attained. The finite definitions agree with the infinite ones on
finite discrete spaces, and the infinite values are stable under uniform perturbations of the
payoff table.
-/

namespace SafeAgents.Others.InfiniteOptions

open Set

section Basic

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]


/-- The finite `sureShown` value on two finite grids `F` and `G`. It is `0` if either grid is
empty, so that the definition needs no nonemptiness typeclass; on nonempty grids it is the
ordinary finite `sureShown` of the restricted table. -/
noncomputable def gridShown {A B : Type} (F : Finset A) (G : Finset B) (M : A → B → ℝ) : ℝ := by
  classical
  exact if hF : F.Nonempty then
    if hG : G.Nonempty then
      letI : Nonempty {a // a ∈ F} := ⟨⟨hF.choose, hF.choose_spec⟩⟩
      letI : Nonempty {b // b ∈ G} := ⟨⟨hG.choose, hG.choose_spec⟩⟩
      SafeAgents.Others.sureShown
        (fun (a : {a // a ∈ F}) (b : {b // b ∈ G}) => M a.1 b.1)
    else 0
  else 0

/-- **The infinite `sureShown` reading**: the person chooses an option `a`, then the others see
it and choose `b`; the person receives the worst chance over `b`, then takes the best `a`. -/
noncomputable def sureShownInf (M : A → B → ℝ) : ℝ :=
  sSup (Set.range fun a => sInf (Set.range fun b => M a b))

/-- **The infinite `sureSeeing` reading**: the others choose `b`, then the person sees it and
chooses `a`; the person receives the best chance over `a`, then faces the worst `b`. -/
noncomputable def sureSeeingInf (M : A → B → ℝ) : ℝ :=
  sInf (Set.range fun b => sSup (Set.range fun a => M a b))

/-- On compact option spaces and a jointly continuous table, `sureShownInf` is attained by a pure
own option, and every own option has a best reply of the others that bounds it from above. -/
theorem sureShownInf_spec [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
    {M : A → B → ℝ} (hM : Continuous (Function.uncurry M)) :
    (∃ a : A, ∀ b : B, sureShownInf M ≤ M a b) ∧
      ∀ a : A, ∃ b : B, M a b ≤ sureShownInf M := by
  let m : A → ℝ := fun a => sInf ((fun b => M a b) '' Set.univ)
  have hm : Continuous m := by
    simpa [m] using (isCompact_univ (X := B)).continuous_sInf (f := M) hM
  obtain ⟨a₀, -, ha₀⟩ :=
    (isCompact_univ (X := A)).exists_isMaxOn (Set.univ_nonempty) hm.continuousOn
  have ha₀' : ∀ a : A, m a ≤ m a₀ := fun a => ha₀ (mem_univ a)
  have hsup : sureShownInf M = m a₀ := by
    have hgreat : IsGreatest (m '' Set.univ) (m a₀) :=
      ⟨mem_image_of_mem m (mem_univ a₀), by
        rintro y ⟨a, -, rfl⟩
        exact ha₀' a⟩
    simpa [sureShownInf, m, Set.image_univ] using hgreat.csSup_eq
  constructor
  · refine ⟨a₀, fun b => ?_⟩
    rw [hsup]
    have hbdd : BddBelow ((fun b => M a₀ b) '' Set.univ) :=
      (isCompact_univ (X := B)).bddBelow_image <|
        (hM.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact csInf_le hbdd (mem_image_of_mem (fun b => M a₀ b) (mem_univ b))
  · intro a
    have hcont : Continuous (fun b : B => M a b) :=
      hM.comp (continuous_const.prodMk continuous_id)
    obtain ⟨b, -, hb⟩ :=
      (isCompact_univ (X := B)).exists_isMinOn (Set.univ_nonempty) hcont.continuousOn
    have hb' : ∀ b' : B, M a b ≤ M a b' := fun b' => hb (mem_univ b')
    have hbdd : BddBelow ((fun b' => M a b') '' Set.univ) :=
      (isCompact_univ (X := B)).bddBelow_image hcont.continuousOn
    have hmin : m a = M a b := by
      have hleast : IsLeast ((fun b' => M a b') '' Set.univ) (M a b) :=
        ⟨mem_image_of_mem (fun b' => M a b') (mem_univ b), by
          rintro y ⟨b', -, rfl⟩
          exact hb' b'⟩
      exact hleast.csInf_eq
    have hma : m a ≤ sureShownInf M := by simpa [hsup] using ha₀' a
    exact ⟨b, (hmin.symm ▸ hma)⟩

/-- On compact option spaces and a jointly continuous table, `sureSeeingInf` is attained by a
pure option of the others, and every such option can be met by an own option from below. -/
theorem sureSeeingInf_spec [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
    {M : A → B → ℝ} (hM : Continuous (Function.uncurry M)) :
    (∃ b : B, ∀ a : A, M a b ≤ sureSeeingInf M) ∧
      ∀ b : B, ∃ a : A, sureSeeingInf M ≤ M a b := by
  let n : B → ℝ := fun b => sSup ((fun a => M a b) '' Set.univ)
  have hswap : Continuous (Function.uncurry (fun b a => M a b)) :=
    hM.comp continuous_swap
  have hn : Continuous n := by
    simpa [n] using (isCompact_univ (X := A)).continuous_sSup
      (f := fun b a => M a b) hswap
  obtain ⟨b₀, -, hb₀⟩ :=
    (isCompact_univ (X := B)).exists_isMinOn (Set.univ_nonempty) hn.continuousOn
  have hb₀' : ∀ b : B, n b₀ ≤ n b := fun b => hb₀ (mem_univ b)
  have hinf : sureSeeingInf M = n b₀ := by
    have hleast : IsLeast (n '' Set.univ) (n b₀) :=
      ⟨mem_image_of_mem n (mem_univ b₀), by
        rintro y ⟨b, -, rfl⟩
        exact hb₀' b⟩
    simpa [sureSeeingInf, n, Set.image_univ] using hleast.csInf_eq
  constructor
  · refine ⟨b₀, fun a => ?_⟩
    rw [hinf]
    have hbdd : BddAbove ((fun a' => M a' b₀) '' Set.univ) :=
      (isCompact_univ (X := A)).bddAbove_image <|
        (hM.comp (continuous_id.prodMk continuous_const)).continuousOn
    exact le_csSup hbdd (mem_image_of_mem (fun a' => M a' b₀) (mem_univ a))
  · intro b
    have hcont : Continuous (fun a : A => M a b) :=
      hM.comp (continuous_id.prodMk continuous_const)
    obtain ⟨a, -, ha⟩ :=
      (isCompact_univ (X := A)).exists_isMaxOn (Set.univ_nonempty) hcont.continuousOn
    have ha' : ∀ a' : A, M a' b ≤ M a b := fun a' => ha (mem_univ a')
    have hbdd : BddBelow (n '' Set.univ) :=
      (isCompact_univ (X := B)).bddBelow_image hn.continuousOn
    have hle : n b₀ ≤ n b := hb₀' b
    have hmax : n b = M a b := by
      have hgreat : IsGreatest ((fun a' => M a' b) '' Set.univ) (M a b) :=
        ⟨mem_image_of_mem (fun a' => M a' b) (mem_univ a), by
          rintro y ⟨a', -, rfl⟩
          exact ha' a'⟩
      exact hgreat.csSup_eq
    exact ⟨a, hinf ▸ hmax ▸ hle⟩

/-- The infinite pure maximin is never above the pure minimax. -/
theorem sureShownInf_le_sureSeeingInf [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
    {M : A → B → ℝ} (hM : Continuous (Function.uncurry M)) :
    sureShownInf M ≤ sureSeeingInf M := by
  obtain ⟨⟨a, ha⟩, -⟩ := sureShownInf_spec hM
  obtain ⟨⟨b, hb⟩, -⟩ := sureSeeingInf_spec hM
  exact (ha b).trans (hb a)

/-- Uniform perturbations of the payoff table perturb `sureShownInf` by at most the same
amount. -/
theorem abs_sureShownInf_sub_le [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
    {M N : A → B → ℝ} {ε : ℝ}
    (hM : Continuous (Function.uncurry M)) (hN : Continuous (Function.uncurry N))
    (hε : ∀ a b, |M a b - N a b| ≤ ε) :
    |sureShownInf M - sureShownInf N| ≤ ε := by
  have hNM : ∀ a b, M a b ≤ N a b + ε := fun a b => by
    have := (abs_le.mp (hε a b)).2
    linarith
  have hMN : ∀ a b, N a b ≤ M a b + ε := fun a b => by
    have := (abs_le.mp (hε a b)).1
    linarith
  obtain ⟨⟨aM, haM⟩, -⟩ := sureShownInf_spec hM
  obtain ⟨⟨aN, haN⟩, -⟩ := sureShownInf_spec hN
  have h1 : sureShownInf M - ε ≤ sureShownInf N := by
    obtain ⟨b, hb⟩ := (sureShownInf_spec hN).2 aM
    have hb' : sureShownInf M - ε ≤ N aM b := by
      have := haM b
      have e := hNM aM b
      linarith
    exact hb'.trans hb
  have h2 : sureShownInf N - ε ≤ sureShownInf M := by
    obtain ⟨b, hb⟩ := (sureShownInf_spec hM).2 aN
    have hb' : sureShownInf N - ε ≤ M aN b := by
      have := haN b
      have e := hMN aN b
      linarith
    exact hb'.trans hb
  rw [abs_le]
  constructor <;> linarith

/-- Uniform perturbations of the payoff table perturb `sureSeeingInf` by at most the same
amount. -/
theorem abs_sureSeeingInf_sub_le [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
    {M N : A → B → ℝ} {ε : ℝ}
    (hM : Continuous (Function.uncurry M)) (hN : Continuous (Function.uncurry N))
    (hε : ∀ a b, |M a b - N a b| ≤ ε) :
    |sureSeeingInf M - sureSeeingInf N| ≤ ε := by
  have hNM : ∀ a b, M a b ≤ N a b + ε := fun a b => by
    have := (abs_le.mp (hε a b)).2
    linarith
  have hMN : ∀ a b, N a b ≤ M a b + ε := fun a b => by
    have := (abs_le.mp (hε a b)).1
    linarith
  obtain ⟨⟨bM, hbM⟩, -⟩ := sureSeeingInf_spec hM
  obtain ⟨⟨bN, hbN⟩, -⟩ := sureSeeingInf_spec hN
  have h1 : sureSeeingInf N ≤ sureSeeingInf M + ε := by
    obtain ⟨a, ha⟩ := (sureSeeingInf_spec hN).2 bM
    have hM_upper : M a bM ≤ sureSeeingInf M := hbM a
    have hpoint : N a bM ≤ M a bM + ε := hMN a bM
    linarith
  have h2 : sureSeeingInf M ≤ sureSeeingInf N + ε := by
    obtain ⟨a, ha⟩ := (sureSeeingInf_spec hM).2 bN
    have hN_upper : N a bN ≤ sureSeeingInf N := hbN a
    have hpoint : M a bN ≤ N a bN + ε := hNM a bN
    linarith
  rw [abs_le]
  constructor <;> linarith

omit [TopologicalSpace A] [TopologicalSpace B] in
/-- A value with the two `sureShown` properties is unique. -/
private theorem shown_value_unique {M : A → B → ℝ} {v w : ℝ}
    (hv1 : ∃ a : A, ∀ b : B, v ≤ M a b) (hv2 : ∀ a : A, ∃ b : B, M a b ≤ v)
    (hw1 : ∃ a : A, ∀ b : B, w ≤ M a b) (hw2 : ∀ a : A, ∃ b : B, M a b ≤ w) :
    v = w := by
  obtain ⟨a, ha⟩ := hv1
  obtain ⟨b, hb⟩ := hw2 a
  have hvw : v ≤ w := (ha b).trans hb
  obtain ⟨a', ha'⟩ := hw1
  obtain ⟨b', hb'⟩ := hv2 a'
  have hwv : w ≤ v := (ha' b').trans hb'
  exact le_antisymm hvw hwv

omit [TopologicalSpace A] [TopologicalSpace B] in
/-- A value with the two `sureSeeing` properties is unique. -/
private theorem seeing_value_unique {M : A → B → ℝ} {v w : ℝ}
    (hv1 : ∃ b : B, ∀ a : A, M a b ≤ v) (hv2 : ∀ b : B, ∃ a : A, v ≤ M a b)
    (hw1 : ∃ b : B, ∀ a : A, M a b ≤ w) (hw2 : ∀ b : B, ∃ a : A, w ≤ M a b) :
    v = w := by
  obtain ⟨b, hb⟩ := hw1
  obtain ⟨a, ha⟩ := hv2 b
  have hvw : v ≤ w := ha.trans (hb a)
  obtain ⟨b', hb'⟩ := hv1
  obtain ⟨a', ha'⟩ := hw2 b'
  have hwv : w ≤ v := ha'.trans (hb' a')
  exact le_antisymm hvw hwv

/-- On finite discrete option spaces the infinite `sureShownInf` agrees with the original
finite `sureShown`. -/
theorem sureShownInf_eq_finite {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B]
    (M : A → B → ℝ) :
    sureShownInf M = SafeAgents.Others.sureShown M := by
  have hM : Continuous (Function.uncurry M) := continuous_of_discreteTopology
  have hspec := sureShownInf_spec (A := A) (B := B) (M := M) hM
  have hfin := SafeAgents.Others.sureShown_spec (A := A) (B := B) M
  exact shown_value_unique hspec.1 hspec.2 hfin.1 hfin.2

/-- On finite discrete option spaces the infinite `sureSeeingInf` agrees with the original
finite `sureSeeing`. -/
theorem sureSeeingInf_eq_finite {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B]
    (M : A → B → ℝ) :
    sureSeeingInf M = SafeAgents.Others.sureSeeing M := by
  have hM : Continuous (Function.uncurry M) := continuous_of_discreteTopology
  have hspec := sureSeeingInf_spec (A := A) (B := B) (M := M) hM
  have hfin := SafeAgents.Others.sureSeeing_spec (A := A) (B := B) M
  exact seeing_value_unique hspec.1 hspec.2 hfin.1 hfin.2

/-- **Finite approximation of the infinite `sureShown` value.** On compact metric option spaces
and for a jointly continuous table, every positive accuracy `ε` is met by evaluating the
ordinary finite `sureShown` on finite `δ`-nets of both option spaces. -/
theorem exists_finite_approx_sureShownInf
    {A B : Type} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
    [Nonempty A] [Nonempty B]
    {M : A → B → ℝ} (hM : Continuous (Function.uncurry M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset A) (G : Finset B), F.Nonempty ∧ G.Nonempty ∧
      |sureShownInf M - gridShown F G M| ≤ ε := by
  have huc : UniformContinuous (Function.uncurry M) :=
    CompactSpace.uniformContinuous_of_continuous hM
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨tA, -, hfinA, hcovA⟩ :=
    Metric.finite_approx_of_totallyBounded (isCompact_univ (X := A)).totallyBounded δ hδpos
  obtain ⟨tB, -, hfinB, hcovB⟩ :=
    Metric.finite_approx_of_totallyBounded (isCompact_univ (X := B)).totallyBounded δ hδpos
  let F : Finset A := hfinA.toFinset
  let G : Finset B := hfinB.toFinset
  have hcovA' : ∀ a : A, ∃ a0 ∈ F, dist a a0 < δ := by
    intro a
    have ha : a ∈ ⋃ y ∈ tA, Metric.ball y δ := hcovA (mem_univ a)
    rcases Set.mem_iUnion₂.mp ha with ⟨a0, ha0t, ha0ball⟩
    exact ⟨a0, hfinA.mem_toFinset.mpr ha0t, by simpa [Metric.mem_ball] using ha0ball⟩
  have hcovB' : ∀ b : B, ∃ b0 ∈ G, dist b b0 < δ := by
    intro b
    have hb : b ∈ ⋃ y ∈ tB, Metric.ball y δ := hcovB (mem_univ b)
    rcases Set.mem_iUnion₂.mp hb with ⟨b0, hb0t, hb0ball⟩
    exact ⟨b0, hfinB.mem_toFinset.mpr hb0t, by simpa [Metric.mem_ball] using hb0ball⟩
  have hFne : F.Nonempty := by
    obtain ⟨a0, ha0, -⟩ := hcovA' (Classical.arbitrary A)
    exact ⟨a0, ha0⟩
  have hGne : G.Nonempty := by
    obtain ⟨b0, hb0, -⟩ := hcovB' (Classical.arbitrary B)
    exact ⟨b0, hb0⟩
  have hAne : Nonempty {a // a ∈ F} := ⟨⟨hFne.choose, hFne.choose_spec⟩⟩
  have hBne : Nonempty {b // b ∈ G} := ⟨⟨hGne.choose, hGne.choose_spec⟩⟩
  let Mres : {a // a ∈ F} → {b // b ∈ G} → ℝ := fun a b => M a.1 b.1
  let w : ℝ := SafeAgents.Others.sureShown Mres
  let v : ℝ := sureShownInf M
  change ∃ F G, F.Nonempty ∧ G.Nonempty ∧ |v - gridShown F G M| ≤ ε
  refine ⟨F, G, hFne, hGne, ?_⟩
  have hvspec := sureShownInf_spec (A := A) (B := B) (M := M) hM
  have hwspec := SafeAgents.Others.sureShown_spec (A := {a // a ∈ F})
    (B := {b // b ∈ G}) Mres
  have hv1 : v ≤ w + ε := by
    obtain ⟨aM, haM⟩ := hvspec.1
    obtain ⟨aF, haFmem, haFdist⟩ := hcovA' aM
    let aFsub : {a // a ∈ F} := ⟨aF, haFmem⟩
    obtain ⟨bGsub, hbG⟩ := hwspec.2 aFsub
    have hpair : dist (aM, bGsub.1) (aF, bGsub.1) < δ := by
      rw [Prod.dist_eq]
      simpa [dist_comm] using max_lt haFdist hδpos
    have hclose := hδ hpair
    have hclose' : |M aM bGsub.1 - M aF bGsub.1| < ε / 2 := by
      simpa [Real.dist_eq, Function.uncurry] using hclose
    have hMle : M aM bGsub.1 ≤ M aF bGsub.1 + ε / 2 := by
      linarith [(abs_lt.mp hclose').2]
    have h1 : v ≤ M aM bGsub.1 := haM bGsub.1
    have h2 : M aF bGsub.1 = Mres aFsub bGsub := rfl
    have h3 : Mres aFsub bGsub ≤ w := by simpa [w, Mres] using hbG
    linarith
  have hv2 : w ≤ v + ε := by
    have hbound : w ≤ v + ε / 2 := by
      apply SafeAgents.Others.sureShown_le (M := Mres) (v := v + ε / 2)
      intro aF
      obtain ⟨bStar, hbStar⟩ := hvspec.2 aF.1
      obtain ⟨bG, hbGmem, hbGdist⟩ := hcovB' bStar
      let bGsub : {b // b ∈ G} := ⟨bG, hbGmem⟩
      refine ⟨bGsub, ?_⟩
      have hpair : dist (aF.1, bStar) (aF.1, bG) < δ := by
        rw [Prod.dist_eq]
        simpa [dist_comm] using max_lt hδpos hbGdist
      have hclose := hδ hpair
      have hclose' : |M aF.1 bStar - M aF.1 bG| < ε / 2 := by
        simpa [Real.dist_eq, Function.uncurry] using hclose
      have hMle : M aF.1 bG ≤ M aF.1 bStar + ε / 2 := by
        have hsymm : |M aF.1 bG - M aF.1 bStar| < ε / 2 := by
          rw [abs_sub_comm]
          exact hclose'
        linarith [(abs_lt.mp hsymm).2]
      have hbG' : Mres aF bGsub = M aF.1 bG := rfl
      linarith
    linarith
  have hgrid : gridShown F G M = w := by
    simp [gridShown, hFne, hGne, w, Mres]
  rw [hgrid, abs_le]
  constructor <;> linarith

end Basic

end SafeAgents.Others.InfiniteOptions
