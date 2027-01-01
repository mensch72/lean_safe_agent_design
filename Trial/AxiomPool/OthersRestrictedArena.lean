import Trial.AxiomPool.OthersMemorylessMeanPayoff

/-!
# Mean-payoff certificates on an explicitly restricted arena

For a predicate `D` on states, `m8RestrictArena` keeps exactly those valid
edges whose successor remains in `D`.  Invalid edges are given an arbitrary
total successor, as required by `Arena`.  Every original play confined to `D`
transports to a play of this restricted arena with the same rewards and Cesàro
averages.  Consequently the existing potential-certificate theorems apply on
`D`, with no silent extension of the certificate inequalities outside `D`.
-/

namespace SafeAgents.Others.RestrictedArena

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.PotentialMeanPayoff

variable {S A : Type*}

/-- The restriction of `G` to valid edges that stay in `D`.  The hypothesis
`hD` says that every state in `D` has at least one such edge, so the restricted
arena again has no dead ends.  The successor on an invalid edge is irrelevant
and is chosen to be the current state when the original successor leaves `D`. -/
noncomputable def m8RestrictArena (G : Arena S A) (D : S → Prop)
    (hD : ∀ s, D s → ∃ a, G.valid s a ∧ D (G.step s a)) :
    Arena {s // D s} A := by
  classical
  exact
    { owner := fun s => G.owner s.1
      valid := fun s a => G.valid s.1 a ∧ D (G.step s.1 a)
      step := fun s a =>
        if h : D (G.step s.1 a) then ⟨G.step s.1 a, h⟩ else s
      reward := fun s a => G.reward s.1 a
      exists_valid := fun s => by
        obtain ⟨a, ha, haD⟩ := hD s.1 s.2
        exact ⟨a, ha, haD⟩ }

variable {G : Arena S A} {D : S → Prop}
variable {hD : ∀ s, D s → ∃ a, G.valid s a ∧ D (G.step s a)}
variable {s : S}

@[simp] theorem m8RestrictArena_owner (s : {s // D s}) :
    (m8RestrictArena G D hD).owner s = G.owner s.1 := by
  classical
  rfl

@[simp] theorem m8RestrictArena_valid (s : {s // D s}) (a : A) :
    (m8RestrictArena G D hD).valid s a ↔
      G.valid s.1 a ∧ D (G.step s.1 a) := by
  classical
  rfl

@[simp] theorem m8RestrictArena_reward (s : {s // D s}) (a : A) :
    (m8RestrictArena G D hD).reward s a = G.reward s.1 a := by
  classical
  rfl

/-- On a valid restricted edge, the restricted successor is the original
successor, viewed as a subtype element. -/
theorem m8RestrictArena_step_of_valid {s : {s // D s}} {a : A}
    (ha : (m8RestrictArena G D hD).valid s a) :
    (m8RestrictArena G D hD).step s a = ⟨G.step s.1 a, ha.2⟩ := by
  classical
  simp [m8RestrictArena, ha.2]

/-- Restrict an original play all of whose states lie in `D`. -/
def m8RestrictPlay {s : S} (hs : D s) (p : Play G s)
    (hpD : ∀ n, D (p.state n)) :
    Play (m8RestrictArena G D hD) ⟨s, hs⟩ where
  state n := ⟨p.state n, hpD n⟩
  action n := p.action n
  state_zero := by
    apply Subtype.ext
    exact p.state_zero
  valid n := by
    change G.valid (p.state n) (p.action n) ∧
      D (G.step (p.state n) (p.action n))
    refine ⟨p.valid n, ?_⟩
    rw [← p.state_succ n]
    exact hpD (n + 1)
  state_succ n := by
    have hstepD : D (G.step (p.state n) (p.action n)) := by
      rw [← p.state_succ n]
      exact hpD (n + 1)
    apply Subtype.ext
    simp [m8RestrictArena, hstepD, p.state_succ]

@[simp] theorem m8RestrictPlay_state {s : S} (hs : D s) (p : Play G s)
    (hpD : ∀ n, D (p.state n)) (n : ℕ) :
    (m8RestrictPlay (G := G) (D := D) (hD := hD) hs p hpD).state n = ⟨p.state n, hpD n⟩ := rfl

@[simp] theorem m8RestrictPlay_action {s : S} (hs : D s) (p : Play G s)
    (hpD : ∀ n, D (p.state n)) (n : ℕ) :
    (m8RestrictPlay (G := G) (D := D) (hD := hD) hs p hpD).action n = p.action n := rfl

@[simp] theorem m8RestrictPlay_rewardAt {s : S} (hs : D s) (p : Play G s)
    (hpD : ∀ n, D (p.state n)) (n : ℕ) :
    (m8RestrictPlay (G := G) (D := D) (hD := hD) hs p hpD).rewardAt n = p.rewardAt n := by
  classical
  simp [Play.rewardAt, m8RestrictPlay, m8RestrictArena]

@[simp] theorem m8RestrictPlay_rewardSum {s : S} (hs : D s) (p : Play G s)
    (hpD : ∀ n, D (p.state n)) (n : ℕ) :
    (m8RestrictPlay (G := G) (D := D) (hD := hD) hs p hpD).rewardSum n = p.rewardSum n := by
  classical
  simp [Play.rewardSum]

@[simp] theorem m8RestrictPlay_cesaro {s : S} (hs : D s) (p : Play G s)
    (hpD : ∀ n, D (p.state n)) (n : ℕ) :
    (m8RestrictPlay (G := G) (D := D) (hD := hD) hs p hpD).cesaro n = p.cesaro n := by
  classical
  simp [Play.cesaro]

/-- A follow hypothesis for the Max component of a strategy on the restricted
arena, expressed directly on an original play confined to `D`. -/
def m8FollowsMaxOn (p : Play G s) (hpD : ∀ n, D (p.state n))
    (σ : Strategy (m8RestrictArena G D hD)) : Prop :=
  ∀ n, G.owner (p.state n) = .max →
    p.action n = σ.choose ⟨p.state n, hpD n⟩

/-- The dual follow hypothesis for the Min component on `D`. -/
def m8FollowsMinOn (p : Play G s) (hpD : ∀ n, D (p.state n))
    (τ : Strategy (m8RestrictArena G D hD)) : Prop :=
  ∀ n, G.owner (p.state n) = .min →
    p.action n = τ.choose ⟨p.state n, hpD n⟩

theorem followsMax_m8RestrictPlay {s : S} (hs : D s) (p : Play G s)
    (hpD : ∀ n, D (p.state n)) (σ : Strategy (m8RestrictArena G D hD))
    (hp : m8FollowsMaxOn p hpD σ) :
    FollowsMax (m8RestrictArena G D hD) (m8RestrictPlay (G := G) (D := D) (hD := hD) hs p hpD) σ := by
  intro n hn
  exact hp n hn

theorem followsMin_m8RestrictPlay {s : S} (hs : D s) (p : Play G s)
    (hpD : ∀ n, D (p.state n)) (τ : Strategy (m8RestrictArena G D hD))
    (hp : m8FollowsMinOn p hpD τ) :
    FollowsMin (m8RestrictArena G D hD) (m8RestrictPlay (G := G) (D := D) (hD := hD) hs p hpD) τ := by
  intro n hn
  exact hp n hn

/-- A Max lower certificate on the restricted arena gives the same lower
Cesàro-liminf guarantee for every original play confined to `D`. -/
theorem liminf_cesaro_ge_of_restricted_maxCertificate [Fintype S] [Fintype A]
    {s : S} (hs : D s) (p : Play G s) (hpD : ∀ n, D (p.state n))
    {μ : ℝ} {V : {s // D s} → ℝ} {σ : Strategy (m8RestrictArena G D hD)}
    (hV : MaxLowerCertificate (m8RestrictArena G D hD) μ V σ)
    (hp : m8FollowsMaxOn p hpD σ) :
    μ ≤ liminf (fun n => p.cesaro n) atTop := by
  classical
  letI : Fintype {s // D s} := Subtype.fintype D
  have h := liminf_cesaro_ge_of_maxCertificate
    (m8RestrictPlay (G := G) (D := D) (hD := hD) hs p hpD) hV (followsMax_m8RestrictPlay (G := G) (D := D) (hD := hD) hs p hpD σ hp)
  simpa only [m8RestrictPlay_cesaro] using h

/-- A Min upper certificate on the restricted arena gives the same upper
Cesàro-limsup guarantee for every original play confined to `D`. -/
theorem limsup_cesaro_le_of_restricted_minCertificate [Fintype S] [Fintype A]
    {s : S} (hs : D s) (p : Play G s) (hpD : ∀ n, D (p.state n))
    {μ : ℝ} {W : {s // D s} → ℝ} {τ : Strategy (m8RestrictArena G D hD)}
    (hW : MinUpperCertificate (m8RestrictArena G D hD) μ W τ)
    (hp : m8FollowsMinOn p hpD τ) :
    limsup (fun n => p.cesaro n) atTop ≤ μ := by
  classical
  letI : Fintype {s // D s} := Subtype.fintype D
  have h := limsup_cesaro_le_of_minCertificate
    (m8RestrictPlay (G := G) (D := D) (hD := hD) hs p hpD) hW (followsMin_m8RestrictPlay (G := G) (D := D) (hD := hD) hs p hpD τ hp)
  simpa only [m8RestrictPlay_cesaro] using h

/-- Transport the existing matching-potential determinacy theorem from the
restricted arena to all original plays confined to `D`.  This is the precise
domain statement: certificate inequalities are required only on valid edges
whose source and successor are in `D`, and the conclusion is for plays whose
entire state sequence is in `D`. -/
theorem meanPayoff_determinacy_of_restricted_potentials [Fintype S] [Fintype A]
    {s : S} (hs : D s) {μ : ℝ} {V W : {s // D s} → ℝ}
    {σ τ : Strategy (m8RestrictArena G D hD)}
    (hσ : MaxLowerCertificate (m8RestrictArena G D hD) μ V σ)
    (hτ : MinUpperCertificate (m8RestrictArena G D hD) μ W τ) :
    (∀ p : Play G s, ∀ hpD : ∀ n, D (p.state n),
      m8FollowsMaxOn p hpD σ → μ ≤ liminf (fun n => p.cesaro n) atTop) ∧
    (∀ p : Play G s, ∀ hpD : ∀ n, D (p.state n),
      m8FollowsMinOn p hpD τ → limsup (fun n => p.cesaro n) atTop ≤ μ) := by
  constructor
  · intro p hpD hp
    exact liminf_cesaro_ge_of_restricted_maxCertificate hs p hpD hσ hp
  · intro p hpD hp
    exact limsup_cesaro_le_of_restricted_minCertificate hs p hpD hτ hp

/-- Matching certificates on the restricted arena determine both Cesàro limits
of every original play confined to `D` and following both components. -/
theorem liminf_eq_and_limsup_eq_of_restricted_certificates [Fintype S] [Fintype A]
    {s : S} (hs : D s) {μ : ℝ} {V W : {s // D s} → ℝ}
    {σ τ : Strategy (m8RestrictArena G D hD)}
    (hσ : MaxLowerCertificate (m8RestrictArena G D hD) μ V σ)
    (hτ : MinUpperCertificate (m8RestrictArena G D hD) μ W τ)
    (p : Play G s) (hpD : ∀ n, D (p.state n))
    (hpσ : m8FollowsMaxOn p hpD σ) (hpτ : m8FollowsMinOn p hpD τ) :
    liminf (fun n => p.cesaro n) atTop = μ ∧
      limsup (fun n => p.cesaro n) atTop = μ := by
  have hlow := liminf_cesaro_ge_of_restricted_maxCertificate hs p hpD hσ hpσ
  have hupp := limsup_cesaro_le_of_restricted_minCertificate hs p hpD hτ hpτ
  obtain ⟨C, hC⟩ := exists_abs_cesaro_le G p
  have hle : liminf (fun n => p.cesaro n) atTop ≤
      limsup (fun n => p.cesaro n) atTop := by
    apply Filter.liminf_le_limsup
    · refine Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x1 ≤ x2) ⟨C, ?_⟩
      intro n
      exact (abs_le.mp (hC n)).2
    · refine Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x2 ≤ x1) ⟨-C, ?_⟩
      intro n
      exact (abs_le.mp (hC n)).1
  exact ⟨le_antisymm (hle.trans hupp) hlow, le_antisymm hupp (hlow.trans hle)⟩

/-- The restricted determinacy theorem specialized to the max-min value of the
restricted arena itself.  If a restriction is known to preserve the original
value, rewriting with that separate equality gives the original-value form. -/
theorem meanPayoff_determinacy_of_restricted_potentials_at_maxMinValue
    [Fintype S] [Fintype A] [Fintype {s // D s}] {s : S} (hs : D s)
    {V W : {s // D s} → ℝ} {σ τ : Strategy (m8RestrictArena G D hD)}
    (hσ : MaxLowerCertificate (m8RestrictArena G D hD)
      (maxMinValue (m8RestrictArena G D hD) ⟨s, hs⟩) V σ)
    (hτ : MinUpperCertificate (m8RestrictArena G D hD)
      (maxMinValue (m8RestrictArena G D hD) ⟨s, hs⟩) W τ) :
    (∀ p : Play G s, ∀ hpD : ∀ n, D (p.state n),
      m8FollowsMaxOn p hpD σ →
        maxMinValue (m8RestrictArena G D hD) ⟨s, hs⟩ ≤
          liminf (fun n => p.cesaro n) atTop) ∧
    (∀ p : Play G s, ∀ hpD : ∀ n, D (p.state n),
      m8FollowsMinOn p hpD τ →
        limsup (fun n => p.cesaro n) atTop ≤
          maxMinValue (m8RestrictArena G D hD) ⟨s, hs⟩) :=
  meanPayoff_determinacy_of_restricted_potentials hs hσ hτ

end SafeAgents.Others.RestrictedArena
