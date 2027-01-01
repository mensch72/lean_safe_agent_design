import Trial.AxiomPool.OthersEnergyPotential
import Trial.AxiomPool.OthersHistoryEnergy
import Trial.AxiomPool.OthersPathPotential
import Trial.AxiomPool.OthersFixedReachable

/-!
# Energy potentials against history-dependent opponents

The energy potentials in `OthersEnergyPotential` are exactly one-sided
mean-payoff certificates at zero mean (and at a strictly negative mean for the
strict Min potential).  The finite-prefix telescoping theorems for arbitrary
`Play`s therefore give energy guarantees against history-dependent opponents,
not merely against memoryless strategy profiles.
-/

namespace SafeAgents.Others.EnergyPotentialHistory

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.EnergyPotential
open SafeAgents.Others.FixedReachable

variable {S A : Type*}

/-- A play follows a fixed memoryless Min function; Max actions are
unrestricted and may depend on the whole preceding history. -/
def FollowsMemorylessMin (G : Arena S A) {s : S} (p : Play G s) (τ : S → A) : Prop :=
  ∀ n, G.owner (p.state n) = .min → p.action n = τ (p.state n)

/-- A fixed memoryless Min strategy exhausts every initial credit on every
play following it: for each credit some finite prefix has negative energy. -/
def HistoryExhausts (G : Arena S A) (τ : S → A) (s : S) : Prop :=
  ∀ p : Play G s, FollowsMemorylessMin G p τ →
    ∀ c : ℝ, ∃ n : ℕ, c + p.rewardSum n < 0

/-- A zero-mean Max lower certificate is exactly an energy Max potential,
with the certificate strategy supplying the existential Max choices. -/
theorem maxPotential_iff_exists_maxLowerCertificate_zero [Fintype S] [Fintype A]
    (G : Arena S A) (V : S → ℝ) :
    MaxPotential G V ↔ ∃ σ : Strategy G, MaxLowerCertificate G 0 V σ := by
  classical
  constructor
  · intro hV
    let P : S → A → Prop := fun s a =>
      V s ≤ G.reward s a + V (G.step s a)
    have hex : ∀ s, G.owner s = .max → ∃ a, G.valid s a ∧ P s a :=
      fun s hs => (hV s).1 hs
    have hall : ∀ s, G.owner s = .min → ∀ a, G.valid s a → P s a :=
      fun s hs a ha => (hV s).2 hs a ha
    let σ : S → A := EnergyPotential.maxStrategy G P hex
    have hσ : ValidStrategy G σ := EnergyPotential.maxStrategy_valid G P hex
    let σ' : Strategy G := ⟨σ, hσ⟩
    refine ⟨σ', ?_⟩
    constructor
    · intro s hs
      have h := EnergyPotential.maxStrategy_step G P hex hall σ hσ s
      change P s (profile G σ σ s) at h
      rw [profile_same] at h
      change 0 + V s - V (G.step s (σ s)) ≤ G.reward s (σ s)
      dsimp [P] at h
      linarith
    · intro s a hs ha
      have h := hall s hs a ha
      change 0 + V s - V (G.step s a) ≤ G.reward s a
      dsimp [P] at h
      linarith
  · rintro ⟨σ, hσ⟩ s
    constructor
    · intro hs
      refine ⟨σ.choose s, σ.valid s, ?_⟩
      have h := hσ.1 s hs
      change 0 + V s - V (G.step s (σ.choose s)) ≤
        G.reward s (σ.choose s) at h
      linarith
    · intro hs a ha
      have h := hσ.2 s a hs ha
      change 0 + V s - V (G.step s a) ≤ G.reward s a at h
      linarith

/-- A strict Min energy potential with drop `ε` is exactly a Min upper
certificate at mean `-ε`, together with positivity of `ε`. -/
theorem strictMinPotential_iff_exists_minUpperCertificate_neg
    [Fintype S] [Fintype A] (G : Arena S A) (V : S → ℝ) (ε : ℝ) :
    StrictMinPotential G V ε ↔
      0 < ε ∧ ∃ τ : Strategy G, MinUpperCertificate G (-ε) V τ := by
  classical
  constructor
  · intro hV
    refine ⟨hV.1, ?_⟩
    let P : S → A → Prop := fun s a =>
      G.reward s a + V (G.step s a) ≤ V s - ε
    have hex : ∀ s, G.owner s = .min → ∃ a, G.valid s a ∧ P s a :=
      fun s hs => (hV.2 s).1 hs
    have hall : ∀ s, G.owner s = .max → ∀ a, G.valid s a → P s a :=
      fun s hs a ha => (hV.2 s).2 hs a ha
    let τ : S → A := EnergyPotential.minStrategy G P hex
    have hτ : ValidStrategy G τ := EnergyPotential.minStrategy_valid G P hex
    let τ' : Strategy G := ⟨τ, hτ⟩
    refine ⟨τ', ?_⟩
    constructor
    · intro s hs
      have h := EnergyPotential.minStrategy_step G P hex hall τ hτ s
      change P s (profile G τ τ s) at h
      rw [profile_same] at h
      change G.reward s (τ s) ≤ -ε + V s - V (G.step s (τ s))
      dsimp [P] at h
      linarith
    · intro s a hs ha
      have h := hall s hs a ha
      change G.reward s a ≤ -ε + V s - V (G.step s a)
      dsimp [P] at h
      linarith
  · rintro ⟨hε, τ, hτ⟩
    refine ⟨hε, fun s => ?_⟩
    constructor
    · intro hs
      refine ⟨τ.choose s, τ.valid s, ?_⟩
      have h := hτ.1 s hs
      change G.reward s (τ.choose s) ≤
        -ε + V s - V (G.step s (τ.choose s)) at h
      linarith
    · intro hs a ha
      have h := hτ.2 s a hs ha
      change G.reward s a ≤ -ε + V s - V (G.step s a) at h
      linarith

/-- **A Max energy potential gives one memoryless strategy that is safe from
every start state against arbitrary history-dependent Min plays.**  At `s` the
credit is `M - V s`, where `M` is any upper bound for the potential. -/
theorem exists_global_historySafe_of_maxPotential [Fintype S] [Fintype A]
    (G : Arena S A) (V : S → ℝ) (hV : MaxPotential G V) :
    ∃ σ : S → A, MaxValid G σ ∧
      ∀ s : S, ∃ c : ℝ, 0 ≤ c ∧ HistorySafe G σ s c := by
  classical
  obtain ⟨σ, hσ⟩ := (maxPotential_iff_exists_maxLowerCertificate_zero G V).mp hV
  obtain ⟨M, hM⟩ := Finite.exists_le (fun t => V t)
  refine ⟨σ.choose, ?_, ?_⟩
  · intro t _ht
    exact σ.valid t
  · intro s
    refine ⟨M - V s, sub_nonneg.mpr (hM s), ?_⟩
    intro p hp n
    have hp' : FollowsMax G p σ := by
      intro k hk
      exact hp k hk
    have htel := rewardSum_lower_of_maxCertificate p hσ hp' n
    have hbound := hM (p.state n)
    simp only [mul_zero, zero_add] at htel
    linarith

/-- A Max lower certificate at a nonnegative mean is also an energy Max
potential; the nonnegative mean term can only improve the energy inequality. -/
theorem maxPotential_of_maxLowerCertificate_of_nonneg
    (G : Arena S A) {μ : ℝ} {V : S → ℝ} {σ : Strategy G}
    (hμ : 0 ≤ μ) (hσ : MaxLowerCertificate G μ V σ) : MaxPotential G V := by
  intro s
  constructor
  · intro hs
    refine ⟨σ.choose s, σ.valid s, ?_⟩
    have h := hσ.1 s hs
    linarith
  · intro hs a ha
    have h := hσ.2 s a hs ha
    linarith

/-- A Min upper certificate at a strictly negative mean `μ` is a strict Min
energy potential with uniform drop `-μ`. -/
theorem strictMinPotential_of_minUpperCertificate_of_neg
    (G : Arena S A) {μ : ℝ} {V : S → ℝ} {τ : Strategy G}
    (hμ : μ < 0) (hτ : MinUpperCertificate G μ V τ) :
    StrictMinPotential G V (-μ) := by
  refine ⟨neg_pos.mpr hμ, fun s => ?_⟩
  constructor
  · intro hs
    refine ⟨τ.choose s, τ.valid s, ?_⟩
    have h := hτ.1 s hs
    linarith
  · intro hs a ha
    have h := hτ.2 s a hs ha
    linarith

/-- **A nonnegative-mean Max lower certificate gives energy safety against
arbitrary history-dependent Min plays, preserving the certified strategy.** -/
theorem exists_credit_historySafe_of_maxLowerCertificate_of_nonneg [Fintype S]
    (G : Arena S A) {μ : ℝ} {V : S → ℝ} {σ : Strategy G}
    (hμ : 0 ≤ μ) (hσ : MaxLowerCertificate G μ V σ) (s : S) :
    ∃ c : ℝ, 0 ≤ c ∧ HistorySafe G σ.choose s c := by
  classical
  obtain ⟨M, hM⟩ := Finite.exists_le (fun t => V t)
  refine ⟨M - V s, sub_nonneg.mpr (hM s), ?_⟩
  intro p hp n
  have htel := rewardSum_lower_of_maxCertificate p hσ hp n
  have hbound := hM (p.state n)
  have hnonneg : 0 ≤ (n : ℝ) * μ := mul_nonneg (Nat.cast_nonneg n) hμ
  linarith

/-- **Max energy potentials suffice against arbitrary history-dependent Min
plays.**  This is the start-state specialization of the global theorem. -/
theorem exists_credit_historySafe_of_maxPotential [Fintype S] [Fintype A]
    (G : Arena S A) (V : S → ℝ) (hV : MaxPotential G V) (s : S) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ σ : S → A, MaxValid G σ ∧ HistorySafe G σ s c := by
  obtain ⟨σ, hσ, hsafe⟩ := exists_global_historySafe_of_maxPotential G V hV
  obtain ⟨c, hc, h⟩ := hsafe s
  exact ⟨c, hc, σ, hσ, h⟩

/-- **A negative-mean Min upper certificate exhausts every credit against
arbitrary history-dependent Max plays, preserving the certified strategy.** -/
theorem historyExhausts_of_minUpperCertificate_of_neg [Fintype S]
    (G : Arena S A) {μ : ℝ} {V : S → ℝ} {τ : Strategy G}
    (hμ : μ < 0) (hτ : MinUpperCertificate G μ V τ) (s : S) :
    HistoryExhausts G τ.choose s := by
  classical
  obtain ⟨C, hC⟩ := Finite.exists_le (fun t => -V t)
  intro p hp c
  obtain ⟨n, hn⟩ := exists_nat_gt ((c + V s + C) / (-μ))
  refine ⟨n, ?_⟩
  have htel := rewardSum_upper_of_minCertificate p hτ hp n
  have hbound : -V (p.state n) ≤ C := hC (p.state n)
  have hn' : c + V s + C < (n : ℝ) * (-μ) :=
    (div_lt_iff₀ (neg_pos.mpr hμ)).mp hn
  linarith

/-- **A strict Min energy potential gives memoryless credit exhaustion against
arbitrary history-dependent Max plays.**  No restriction is placed on Max's
actions away from the fixed Min strategy. -/
theorem exists_memorylessMin_historyExhausts_of_strictMinPotential [Fintype S] [Fintype A]
    (G : Arena S A) (V : S → ℝ) {ε : ℝ} (hV : StrictMinPotential G V ε) (s : S) :
    ∃ τ : S → A, MinValid G τ ∧ HistoryExhausts G τ s := by
  classical
  obtain ⟨τ, hτ⟩ := (strictMinPotential_iff_exists_minUpperCertificate_neg G V ε).mp hV |>.2
  obtain ⟨C, hC⟩ := Finite.exists_le (fun t => -V t)
  refine ⟨τ.choose, ?_, ?_⟩
  · intro t _ht
    exact τ.valid t
  · intro p hp c
    have hp' : FollowsMin G p τ := by
      intro k hk
      exact hp k hk
    obtain ⟨n, hn⟩ := exists_nat_gt ((c + V s + C) / ε)
    refine ⟨n, ?_⟩
    have htel := rewardSum_upper_of_minCertificate p hτ hp' n
    have hbound : -V (p.state n) ≤ C := hC (p.state n)
    have hn' : c + V s + C < (n : ℝ) * ε := (div_lt_iff₀ hV.1).mp hn
    linarith

/-! ## Potentials constructed from finite-path lower bounds -/

/-- The infimum of all finite-path weights from `s` in the graph obtained by
fixing `σ` at Max states.  Unlike a mean-payoff shifted potential, this is an
energy potential directly. -/
noncomputable def energyLowerPotential (G : Arena S A) (σ : S → A) (s : S) : ℝ :=
  sInf (PathPotential.pathValues G σ s)

theorem energyLowerPotential_le_pathWeight (G : Arena S A) (σ : S → A)
    {s : S} (hb : BddBelow (PathPotential.pathValues G σ s))
    {l : List (S × A)} (hl : ValidPath G σ s l) :
    energyLowerPotential G σ s ≤ pathWeight G s l := by
  unfold energyLowerPotential
  exact csInf_le hb ⟨l, hl, rfl⟩

theorem le_energyLowerPotential (G : Arena S A) (σ : S → A)
    {s : S} {x : ℝ}
    (hx : ∀ y ∈ PathPotential.pathValues G σ s, x ≤ y) :
    x ≤ energyLowerPotential G σ s := by
  unfold energyLowerPotential
  exact le_csInf (PathPotential.pathValues_nonempty G σ s) hx

/-- Every compatible edge satisfies the energy-potential Bellman inequality
for the infimum finite-path potential. -/
theorem energyLowerPotential_edge (G : Arena S A) (σ : S → A)
    (hb : ∀ s, BddBelow (PathPotential.pathValues G σ s))
    {s : S} {a : A} (ha : G.valid s a)
    (hσa : G.owner s = .max → a = σ s) :
    energyLowerPotential G σ s ≤
      G.reward s a + energyLowerPotential G σ (G.step s a) := by
  have hlow : energyLowerPotential G σ s - G.reward s a ≤
      energyLowerPotential G σ (G.step s a) := by
    apply le_energyLowerPotential
    intro y hy
    obtain ⟨l, hl, rfl⟩ := hy
    have hcons : ValidPath G σ s ((s, a) :: l) := by
      rw [validPath_cons]
      exact ⟨rfl, ha, hσa, hl⟩
    have hle := energyLowerPotential_le_pathWeight G σ (hb s) hcons
    rw [pathWeight_cons] at hle
    linarith
  linarith

/-- Bounded-below finite-path totals make their infimum a Max energy
potential, with `σ` supplying the Max choices. -/
theorem maxPotential_energyLowerPotential_of_bddBelow (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (hb : ∀ s, BddBelow (PathPotential.pathValues G σ s)) :
    MaxPotential G (energyLowerPotential G σ) := by
  intro s
  constructor
  · intro hs
    refine ⟨σ s, hσ s hs, ?_⟩
    exact energyLowerPotential_edge G σ hb (hσ s hs) (fun _ => rfl)
  · intro hs a ha
    apply energyLowerPotential_edge G σ hb ha
    intro hmax
    simp [hs] at hmax

/-- If one memoryless Max strategy is history-safe from every state, the
infimum finite-path construction produces a Max energy potential. -/
theorem exists_maxPotential_of_global_historySafe [Fintype S] [Fintype A]
    (G : Arena S A) (σ : S → A) (hσ : MaxValid G σ)
    (hsafe : ∀ s : S, ∃ c : ℝ, 0 ≤ c ∧ HistorySafe G σ s c) :
    ∃ V : S → ℝ, MaxPotential G V := by
  have hclosed : ∀ s, AllReachableClosedWalksNonNeg G σ s := by
    intro s
    obtain ⟨c, hc, h⟩ := hsafe s
    exact (exists_credit_historySafe_iff G σ hσ s).mp ⟨c, hc, h⟩
  refine ⟨energyLowerPotential G σ, ?_⟩
  exact maxPotential_energyLowerPotential_of_bddBelow G σ hσ
    (PathPotential.bddBelow_pathValues_of_closedWalks G σ hclosed)

/-- **Global exact certificate characterization.**  A Max energy potential
exists exactly when one memoryless Max strategy has a nonnegative safe credit
from every state against arbitrary history-dependent Min plays. -/
theorem exists_maxPotential_iff_exists_global_historySafe [Fintype S] [Fintype A]
    (G : Arena S A) :
    (∃ V : S → ℝ, MaxPotential G V) ↔
      ∃ σ : S → A, MaxValid G σ ∧
        ∀ s : S, ∃ c : ℝ, 0 ≤ c ∧ HistorySafe G σ s c := by
  constructor
  · rintro ⟨V, hV⟩
    exact exists_global_historySafe_of_maxPotential G V hV
  · rintro ⟨σ, hσ, hsafe⟩
    exact exists_maxPotential_of_global_historySafe G σ hσ hsafe

/-! ## Potentials on a fixed-strategy reachable region -/

/-- Reachable closed walks in the fixed-Max restriction forget to reachable
closed walks in the original arena, with the same weight. -/
theorem allReachableClosedWalksNonNeg_fixedMaxReachableArena
    (G : Arena S A) {σ : S → A} (hσ : MaxValid G σ) {s : S}
    (hclosed : AllReachableClosedWalksNonNeg G σ s) :
    ∀ t : {t // FixedMaxReachable G σ s t},
      AllReachableClosedWalksNonNeg
        (fixedMaxReachableArena G σ hσ s) (fun u => σ u.1) t := by
  classical
  let H := fixedMaxReachableArena G σ hσ s
  let σH : {t // FixedMaxReachable G σ s t} → A := fun u => σ u.1
  change ∀ t : {t // FixedMaxReachable G σ s t},
    AllReachableClosedWalksNonNeg H σH t
  have howner : ∀ t, H.owner t = G.owner t.1 := by
    intro t
    exact fixedMaxReachableArena_owner G σ hσ s t
  have hvalid : ∀ t a, H.valid t a → G.valid t.1 a := by
    intro t a ha
    exact ha.1
  have hstep : ∀ t a, H.valid t a → (H.step t a).1 = G.step t.1 a := by
    intro t a ha
    exact congrArg Subtype.val (fixedMaxReachableArena_step_of_valid G σ hσ s ha)
  have hreward : ∀ t a, H.valid t a → H.reward t a = G.reward t.1 a := by
    intro t a _ha
    exact fixedMaxReachableArena_reward G σ hσ s t a
  intro t u c hc
  obtain ⟨p, hp, hp_end, hc_valid, hc_ne, hc_closed⟩ := hc
  have hp' : ValidPath G σ t.1 (underlyingEdges p) :=
    validPath_underlyingEdges_of_congr H G σ howner hvalid hstep hp
  have hp_end' : endState G t.1 (underlyingEdges p) = u.1 := by
    rw [endState_underlyingEdges_of_congr H G σ hstep hp, hp_end]
  have hc_valid' : ValidPath G σ u.1 (underlyingEdges c) :=
    validPath_underlyingEdges_of_congr H G σ howner hvalid hstep hc_valid
  have hc_closed' : endState G u.1 (underlyingEdges c) = u.1 := by
    rw [endState_underlyingEdges_of_congr H G σ hstep hc_valid, hc_closed]
  have hc_ne' : underlyingEdges c ≠ [] := by
    intro h
    exact hc_ne (List.map_eq_nil_iff.mp h)
  obtain ⟨q, hq, hq_end⟩ := exists_validPath_of_fixedMaxReachable G σ t.2
  have hpre : ValidPath G σ s (q ++ underlyingEdges p) := by
    rw [validPath_append]
    refine ⟨hq, ?_⟩
    rw [hq_end]
    exact hp'
  have hreach : ReachableClosedWalk G σ s u.1 (underlyingEdges c) := by
    refine ⟨q ++ underlyingEdges p, hpre, ?_, hc_valid', hc_ne', hc_closed'⟩
    rw [endState_append, hq_end, hp_end']
  have hnonneg := hclosed u.1 (underlyingEdges c) hreach
  have hw := pathWeight_underlyingEdges_of_congr H G σ hreward hstep hc_valid
  rw [hw] at hnonneg
  exact hnonneg

/-- **Local winning-region potential.**  History safety from `s` for a fixed
memoryless Max strategy produces a Max energy potential on precisely the
states reachable when that strategy is followed. -/
theorem exists_maxPotential_fixedMaxReachableArena_of_historySafe
    [Fintype S] [Fintype A] (G : Arena S A) {σ : S → A} (hσ : MaxValid G σ)
    {s : S} {c : ℝ} (hsafe : HistorySafe G σ s c) :
    ∃ V : {t // FixedMaxReachable G σ s t} → ℝ,
      MaxPotential (fixedMaxReachableArena G σ hσ s) V := by
  classical
  letI : Fintype {t // FixedMaxReachable G σ s t} := Subtype.fintype _
  have hclosed : AllReachableClosedWalksNonNeg G σ s :=
    allReachableClosedWalksNonNeg_of_pathSafe G σ
      (pathSafe_of_historySafe G σ hσ hsafe)
  have hclosedH := allReachableClosedWalksNonNeg_fixedMaxReachableArena G hσ hclosed
  let H := fixedMaxReachableArena G σ hσ s
  let σH : {t // FixedMaxReachable G σ s t} → A := fun u => σ u.1
  have hσH : MaxValid H σH := maxValid_fixedMaxReachableArena G hσ s
  have hb : ∀ t, BddBelow (PathPotential.pathValues H σH t) :=
    PathPotential.bddBelow_pathValues_of_closedWalks H σH hclosedH
  refine ⟨energyLowerPotential H σH, ?_⟩
  exact maxPotential_energyLowerPotential_of_bddBelow H σH hσH hb

end SafeAgents.Others.EnergyPotentialHistory
