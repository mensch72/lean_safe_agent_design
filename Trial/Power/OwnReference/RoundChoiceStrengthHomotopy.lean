import Trial.Power.OwnReference.CandidatePolicyHomotopy
import Trial.Power.OwnReference.ParContinuity
import Trial.Power.Axioms.TwoRatesChoice
import Trial.Power.OwnReference.RoundChoiceLimits

/-!
# Reference and strength homotopies for the reduced two-round choice

This file extends `Trial/Power/OwnReference/CandidatePolicyHomotopy.lean` from a
fixed-score Boltzmann policy to the candidate policy `roundSoftPolicy` of the
reduced two-round stock choice.  Two continuous parameters are treated:

* the reference `r`, through `P.law c r`; and
* a common scale `t ≥ 0` of the three score strengths `β_A`, `β_L`, `β_P`,
  through `Par.withStrengthScale`.

Both give connected (indeed path-connected) policy graphs over intervals, and
the strength scale has exact endpoints at `t = 0` (uniform on the menu) and
`t → ∞` (the strict maximiser of the unscaled net score), together with
monotonicity of the maximiser's probability in `t`.
-/

open Filter Set Topology
open SafeAgents.Constrained
open scoped Classical

/-! ### Scaling the three score strengths -/

namespace SafeAgents.Constrained

variable {A : Type}

/-- Multiply the three score strengths `β_A`, `β_L`, `β_P` of a rule by a
common scale `t`, leaving the soft-maximum sharpness `β` and the shape numbers
of the weight and penalty unchanged. -/
def Par.withStrengthScale (P : Par) (t : ℝ) : Par :=
  { P with
    betaA := t * P.betaA
    betaL := t * P.betaL
    betaP := t * P.betaP }

@[simp] theorem Par.withStrengthScale_betaA (P : Par) (t : ℝ) :
    (P.withStrengthScale t).betaA = t * P.betaA := rfl
@[simp] theorem Par.withStrengthScale_betaL (P : Par) (t : ℝ) :
    (P.withStrengthScale t).betaL = t * P.betaL := rfl
@[simp] theorem Par.withStrengthScale_betaP (P : Par) (t : ℝ) :
    (P.withStrengthScale t).betaP = t * P.betaP := rfl
@[simp] theorem Par.withStrengthScale_beta (P : Par) (t : ℝ) :
    (P.withStrengthScale t).beta = P.beta := rfl

/-- Scaling the three score strengths scales every net score by the common
factor `t`. -/
theorem Par.withStrengthScale_net (P : Par) (t r : ℝ) (c : ChoicePoint A) (a : A) :
    (P.withStrengthScale t).net c r a = t * P.net c r a := by
  rw [Par.net_eq, Par.net_eq]
  simp only [Par.withStrengthScale, Par.weight, Par.penalty]
  ring

/-- At `t = 1` the scaled rule is the original rule. -/
@[simp] theorem Par.withStrengthScale_one (P : Par) : P.withStrengthScale 1 = P := by
  cases P
  simp [Par.withStrengthScale]

/-- At `t = 0` every net score vanishes. -/
@[simp] theorem Par.withStrengthScale_zero_net (P : Par) (r : ℝ) (c : ChoicePoint A)
    (a : A) : (P.withStrengthScale 0).net c r a = 0 := by
  rw [Par.withStrengthScale_net]
  simp

/-- The scaled law is the Boltzmann law of the unscaled net scores with
strength `t`. -/
theorem Par.withStrengthScale_law_eq_boltz {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (r t : ℝ) :
    (P.withStrengthScale t).law c r =
      fun a => (boltz c.menu (fun b => t * P.net c r b)).toFinsupp a := by
  funext a
  have hβ' : 0 < (P.withStrengthScale t).beta := by rw [Par.withStrengthScale_beta]; exact hβ
  rw [show (P.withStrengthScale t).law c r a =
      (boltz c.menu (fun b => (P.withStrengthScale t).net c r b)).toFinsupp a from
    congrFun (SafeAgents.Constrained.ParHomotopy.law_eq_boltz hβ' c r) a]
  simp only [Par.withStrengthScale_net]

end SafeAgents.Constrained

namespace SafeAgents.CandidatePolicyHomotopy.RoundChoiceHomotopy

open SafeAgents.CandidatePolicyHomotopy
open SafeAgents.TwoRates

variable {A : Type}

/-! ### Reference homotopy at a fixed rule -/

/-- The policy curve of a fixed rule and choice point as a function of the
reference. -/
noncomputable def roundRefPolicy (P : Par) (c : ChoicePoint A) (r : ℝ) : A → ℝ :=
  P.law c r

/-- The graph of a reference policy curve over a set of references. -/
noncomputable def roundRefGraph (P : Par) (c : ChoicePoint A) (s : Set ℝ) :
    Set (ℝ × (A → ℝ)) :=
  strengthGraph (roundRefPolicy P c) s

/-- A reference policy curve is continuous when the least margin is positive. -/
theorem continuous_roundRefPolicy {P : Par} (hβ : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Continuous (roundRefPolicy P c) :=
  SafeAgents.Constrained.ParHomotopy.continuous_law_ref_of_floor_pos hβ hfloor c hl hn

/-- Over any preconnected set of references the reference graph is connected:
the connected component through any point is the whole graph. -/
theorem connectedComponentIn_roundRefGraph {P : Par} (hβ : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) {s : Set ℝ}
    (hs : IsPreconnected s) {r : ℝ} (hr : r ∈ s) :
    connectedComponentIn (roundRefGraph P c s) (r, roundRefPolicy P c r) =
      roundRefGraph P c s :=
  connectedComponentIn_strengthGraph hs (continuous_roundRefPolicy hβ hfloor c hl hn) hr

/-- The reference graph over a preconnected set of references projects onto the
whole set. -/
theorem fst_connectedComponentIn_roundRefGraph {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup)
    {s : Set ℝ} (hs : IsPreconnected s) {r : ℝ} (hr : r ∈ s) :
    Prod.fst '' connectedComponentIn (roundRefGraph P c s) (r, roundRefPolicy P c r) = s := by
  rw [connectedComponentIn_roundRefGraph hβ hfloor c hl hn hs hr]
  exact fst_strengthGraph (roundRefPolicy P c) s

/-- The graph of the reference policy over a connected interval is path
connected. -/
theorem isPathConnected_roundRefGraph_Icc {P : Par} (hβ : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    IsPathConnected (roundRefGraph P c (Icc r₁ r₂)) := by
  have hs : IsPathConnected (Icc r₁ r₂ : Set ℝ) :=
    (convex_Icc r₁ r₂).isPathConnected (Set.nonempty_Icc.mpr hr)
  exact isPathConnected_strengthGraph hs (continuous_roundRefPolicy hβ hfloor c hl hn)

/-- At the soft-maximum reference the reference policy is `roundSoftPolicy`. -/
theorem roundRefPolicy_softMax (P : Par) (c : ChoicePoint A) :
    roundRefPolicy P c (softMax P.beta c.menu c.after) = roundSoftPolicy P c := rfl

/-- The soft-maximum reference point lies on the reference graph over any set
containing its reference. -/
theorem mem_roundRefGraph_softMax (P : Par) (c : ChoicePoint A) {s : Set ℝ}
    (hs : softMax P.beta c.menu c.after ∈ s) :
    (softMax P.beta c.menu c.after, roundSoftPolicy P c) ∈ roundRefGraph P c s := by
  refine ⟨softMax P.beta c.menu c.after, hs, ?_⟩
  simp [roundRefPolicy_softMax]

/-! ### Strength-scale homotopy of `roundSoftPolicy` -/

/-- The `roundSoftPolicy` family with the three score strengths scaled by `t`. -/
noncomputable def roundSoftScalePolicy (P : Par) (c : ChoicePoint A) (t : ℝ) : A → ℝ :=
  roundSoftPolicy (P.withStrengthScale t) c

/-- The graph of the scaled `roundSoftPolicy` family over a set of scales. -/
noncomputable def roundSoftScaleGraph (P : Par) (c : ChoicePoint A) (s : Set ℝ) :
    Set (ℝ × (A → ℝ)) :=
  strengthGraph (roundSoftScalePolicy P c) s

/-- **Exact reduction of the scaled soft policy to a fixed-score Boltzmann
policy**: the soft-maximum reference is unchanged because `P.beta` is fixed, and
all three score strengths scale the net score linearly. -/
theorem roundSoftScalePolicy_eq_softmaxPolicy {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (t : ℝ) :
    roundSoftScalePolicy P c t =
      softmaxPolicy c.menu (fun a => P.net c (softMax P.beta c.menu c.after) a) t := by
  funext a
  unfold roundSoftScalePolicy roundSoftPolicy softmaxPolicy
  rw [Par.withStrengthScale_beta]
  rw [Par.withStrengthScale_law_eq_boltz hβ c (softMax P.beta c.menu c.after) t]

/-- The scaled soft policy is continuous in the strength scale. -/
theorem continuous_roundSoftScalePolicy {P : Par} (hβ : 0 < P.beta) (c : ChoicePoint A)
    (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Continuous (roundSoftScalePolicy P c) := by
  have heq : roundSoftScalePolicy P c =
      fun t => softmaxPolicy c.menu (fun a => P.net c (softMax P.beta c.menu c.after) a) t := by
    funext t
    exact roundSoftScalePolicy_eq_softmaxPolicy hβ c t
  rw [heq]
  exact continuous_softmaxPolicy hl hn _

/-- At scale zero the scaled soft policy is uniform on the menu and zero outside
it. -/
theorem roundSoftScalePolicy_zero {P : Par} (hβ : 0 < P.beta) (c : ChoicePoint A)
    (hn : c.menu.Nodup) :
    roundSoftScalePolicy P c 0 =
      fun a => if a ∈ c.menu then 1 / (c.menu.length : ℝ) else 0 := by
  funext a
  rw [roundSoftScalePolicy_eq_softmaxPolicy hβ c 0]
  exact congrFun (softmaxPolicy_zero hn (fun a => P.net c (softMax P.beta c.menu c.after) a)) a

/-- At scale one the scaled soft policy is the original `roundSoftPolicy`. -/
@[simp] theorem roundSoftScalePolicy_one (P : Par) (c : ChoicePoint A) :
    roundSoftScalePolicy P c 1 = roundSoftPolicy P c := by
  unfold roundSoftScalePolicy
  rw [Par.withStrengthScale_one]

/-- **Infinite-strength endpoint**: if an available action strictly maximises
the unscaled net score at the soft-maximum reference, then under unbounded
strength scaling the policy tends to the point mass on that action. -/
theorem tendsto_roundSoftScalePolicy_atTop_of_strict {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} (hn : c.menu.Nodup) {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hstrict : ∀ b ∈ c.menu, b ≠ a₀ →
      P.net c (softMax P.beta c.menu c.after) b <
        P.net c (softMax P.beta c.menu c.after) a₀) :
    Tendsto (roundSoftScalePolicy P c) atTop
      (𝓝 (fun a => if a = a₀ then 1 else 0)) := by
  have heq : roundSoftScalePolicy P c =
      softmaxPolicy c.menu (fun a => P.net c (softMax P.beta c.menu c.after) a) := by
    funext t
    exact roundSoftScalePolicy_eq_softmaxPolicy hβ c t
  rw [heq]
  exact tendsto_softmaxPolicy_atTop_of_strict hn _ ha₀ hstrict

/-! ### Connectivity and projections of the strength-scale graph -/

/-- The scaled soft-policy graph over `[0, ∞)` is connected. -/
theorem isConnected_roundSoftScaleGraph_Ici {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    IsConnected (roundSoftScaleGraph P c (Ici 0)) :=
  isConnected_strengthGraph isConnected_Ici
    (continuous_roundSoftScalePolicy hβ c hl hn)

/-- The scaled soft-policy graph over `[0, ∞)` is path connected. -/
theorem isPathConnected_roundSoftScaleGraph_Ici {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    IsPathConnected (roundSoftScaleGraph P c (Ici 0)) :=
  isPathConnected_strengthGraph
    ((convex_Ici (0 : ℝ)).isPathConnected nonempty_Ici)
    (continuous_roundSoftScalePolicy hβ c hl hn)

/-- The component of the scaled soft-policy graph through the zero-strength
uniform policy projects onto all of `[0, ∞)`. -/
theorem fst_connectedComponentIn_roundSoftScaleGraph_Ici {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Prod.fst '' connectedComponentIn (roundSoftScaleGraph P c (Ici 0))
      (0, roundSoftScalePolicy P c 0) = Ici 0 :=
  fst_connectedComponentIn_strengthGraph (π := roundSoftScalePolicy P c) (s := Ici (0 : ℝ))
    isPreconnected_Ici (continuous_roundSoftScalePolicy hβ c hl hn)
    (show (0 : ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl)

/-- The component of the scaled soft-policy graph over `[0, 1]` through the
zero-strength uniform policy is the whole graph and projects onto `[0, 1]`;
in particular it contains the original policy at scale one. -/
theorem fst_connectedComponentIn_roundSoftScaleGraph_Icc {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Prod.fst '' connectedComponentIn (roundSoftScaleGraph P c (Icc 0 1))
      (0, roundSoftScalePolicy P c 0) = Icc 0 1 :=
  fst_connectedComponentIn_strengthGraph (π := roundSoftScalePolicy P c) (s := Icc (0 : ℝ) 1)
    isPreconnected_Icc (continuous_roundSoftScalePolicy hβ c hl hn)
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)


/-- The component of the `[0,1]` graph through `(0, uniform)` contains `(1,
roundSoftPolicy P c)`, so the uniform law and the original soft policy are
joined by a continuous strength path. -/
theorem mem_connectedComponentIn_roundSoftScaleGraph_Icc_one {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    (1, roundSoftPolicy P c) ∈ connectedComponentIn (roundSoftScaleGraph P c (Icc 0 1))
      (0, roundSoftScalePolicy P c 0) := by
  change (1, roundSoftPolicy P c) ∈ connectedComponentIn
    (strengthGraph (roundSoftScalePolicy P c) (Icc (0 : ℝ) 1))
    (0, roundSoftScalePolicy P c 0)
  rw [connectedComponentIn_strengthGraph (π := roundSoftScalePolicy P c)
    (s := Icc (0 : ℝ) 1) isPreconnected_Icc
    (continuous_roundSoftScalePolicy hβ c hl hn)
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  simp [roundSoftScalePolicy]

/-- The scaled soft-policy graph over `[0, 1]` is path connected. -/
theorem isPathConnected_roundSoftScaleGraph_Icc {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    IsPathConnected (roundSoftScaleGraph P c (Icc 0 1)) :=
  isPathConnected_strengthGraph
    ((convex_Icc (0 : ℝ) 1).isPathConnected (Set.nonempty_Icc.mpr zero_le_one))
    (continuous_roundSoftScalePolicy hβ c hl hn)

/-! ### Monotonicity of the best action along the strength scale -/

/-- The Graph of the scaled policy restricted to a single action. -/
theorem roundSoftScalePolicy_apply_eq_softmaxPolicy {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (a : A) (t : ℝ) :
    roundSoftScalePolicy P c t a =
      (boltz c.menu (fun b =>
        t * P.net c (softMax P.beta c.menu c.after) b)).toFinsupp a := by
  rw [roundSoftScalePolicy_eq_softmaxPolicy hβ c t]
  rfl

/-- **Monotonicity in strength**: the scaled probability of an action that
maximises the unscaled net score at the soft-maximum reference is nondecreasing
in the strength scale. -/
theorem roundSoftScalePolicy_monotone_of_max {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} (hl : c.menu ≠ []) (hn : c.menu.Nodup) {a : A}
    (ha : a ∈ c.menu)
    (hmax : ∀ b ∈ c.menu,
      P.net c (softMax P.beta c.menu c.after) b ≤
        P.net c (softMax P.beta c.menu c.after) a) :
    Monotone fun t => roundSoftScalePolicy P c t a := by
  intro t₁ t₂ h
  dsimp only
  rw [roundSoftScalePolicy_apply_eq_softmaxPolicy hβ c a t₁,
    roundSoftScalePolicy_apply_eq_softmaxPolicy hβ c a t₂]
  exact SafeAgents.SoftmaxHomotopy.apply_smul_monotone hl hn
    (fun b => P.net c (softMax P.beta c.menu c.after) b) ha hmax h

/-- **Strict monotonicity in strength**: if some available action has strictly
smaller unscaled net score, the probability of a maximiser increases strictly
with the strength scale. -/
theorem roundSoftScalePolicy_strictMono_of_max {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} (hl : c.menu ≠ []) (hn : c.menu.Nodup) {a : A}
    (ha : a ∈ c.menu)
    (hmax : ∀ b ∈ c.menu,
      P.net c (softMax P.beta c.menu c.after) b ≤
        P.net c (softMax P.beta c.menu c.after) a)
    (hex : ∃ b ∈ c.menu,
      P.net c (softMax P.beta c.menu c.after) b <
        P.net c (softMax P.beta c.menu c.after) a) :
    StrictMono fun t => roundSoftScalePolicy P c t a := by
  intro t₁ t₂ h
  dsimp only
  rw [roundSoftScalePolicy_apply_eq_softmaxPolicy hβ c a t₁,
    roundSoftScalePolicy_apply_eq_softmaxPolicy hβ c a t₂]
  exact SafeAgents.SoftmaxHomotopy.apply_smul_strictMono hl hn
    (fun b => P.net c (softMax P.beta c.menu c.after) b) ha hmax hex h

/-! ### Strict maximisers at the reduced two-round choice -/

/-- At the soft-maximum reference with equal assistance, if `use` has smaller
continuation power than `hold`, then `hold` has strictly greater net score than
`use`. -/
theorem roundChoice_net_hold_gt_use {P : Par} (hP : P.Ok) {a g θ R x q : ℝ}
    (hlt : (roundChoice a g θ R x q q).after .use <
      (roundChoice a g θ R x q q).after .hold) :
    P.net (roundChoice a g θ R x q q)
        (softMax P.beta (roundChoice a g θ R x q q).menu
          (roundChoice a g θ R x q q).after) .use <
      P.net (roundChoice a g θ R x q q)
        (softMax P.beta (roundChoice a g θ R x q q).menu
          (roundChoice a g θ R x q q).after) .hold := by
  set c := roundChoice a g θ R x q q with hc
  set r := softMax P.beta c.menu c.after with hr
  have hnd : c.menu.Nodup := by simp [c, roundChoice]
  have hh : .hold ∈ c.menu := by simp [c, roundChoice]
  have hu : .use ∈ c.menu := by simp [c, roundChoice]
  have hle_h : c.after .hold ≤ r := le_softMax hP.beta_pos c.after hh
  have hle_u : c.after .use ≤ r := le_softMax hP.beta_pos c.after hu
  have hsub := net_sub_of_assist_eq (P := P) (c := c) (r := r)
    (x := .hold) (y := .use) rfl hle_h hle_u
  have hcoef : 0 < P.penalty r + (1 - P.weight r) * P.betaP := by
    have h1 : 0 < P.penalty r := par_penalty_pos hP r
    have h2 : 0 ≤ 1 - P.weight r := by linarith [(par_weight_bounds P r).2]
    have h3 : 0 ≤ P.betaP := hP.betaP_pos.le
    nlinarith
  have hpos : 0 < P.net c r .hold - P.net c r .use := by
    rw [hsub]
    exact mul_pos hcoef (sub_pos.2 hlt)
  linarith

/-- At the soft-maximum reference with equal assistance, if `hold` has smaller
continuation power than `use`, then `use` has strictly greater net score than
`hold`. -/
theorem roundChoice_net_use_gt_hold {P : Par} (hP : P.Ok) {a g θ R x q : ℝ}
    (hlt : (roundChoice a g θ R x q q).after .hold <
      (roundChoice a g θ R x q q).after .use) :
    P.net (roundChoice a g θ R x q q)
        (softMax P.beta (roundChoice a g θ R x q q).menu
          (roundChoice a g θ R x q q).after) .hold <
      P.net (roundChoice a g θ R x q q)
        (softMax P.beta (roundChoice a g θ R x q q).menu
          (roundChoice a g θ R x q q).after) .use := by
  set c := roundChoice a g θ R x q q with hc
  set r := softMax P.beta c.menu c.after with hr
  have hnd : c.menu.Nodup := by simp [c, roundChoice]
  have hh : .hold ∈ c.menu := by simp [c, roundChoice]
  have hu : .use ∈ c.menu := by simp [c, roundChoice]
  have hle_h : c.after .hold ≤ r := le_softMax hP.beta_pos c.after hh
  have hle_u : c.after .use ≤ r := le_softMax hP.beta_pos c.after hu
  have hsub := net_sub_of_assist_eq (P := P) (c := c) (r := r)
    (x := .use) (y := .hold) rfl hle_u hle_h
  have hcoef : 0 < P.penalty r + (1 - P.weight r) * P.betaP := by
    have h1 : 0 < P.penalty r := par_penalty_pos hP r
    have h2 : 0 ≤ 1 - P.weight r := by linarith [(par_weight_bounds P r).2]
    have h3 : 0 ≤ P.betaP := hP.betaP_pos.le
    nlinarith
  have hpos : 0 < P.net c r .use - P.net c r .hold := by
    rw [hsub]
    exact mul_pos hcoef (sub_pos.2 hlt)
  linarith

/-- `hold` is the strict net-score maximiser when `use` has smaller after
power. -/
theorem roundChoice_strictMax_hold {P : Par} (hP : P.Ok) {a g θ R x q : ℝ}
    (hlt : (roundChoice a g θ R x q q).after .use <
      (roundChoice a g θ R x q q).after .hold) :
    ∀ b ∈ (roundChoice a g θ R x q q).menu, b ≠ .hold →
      P.net (roundChoice a g θ R x q q)
          (softMax P.beta (roundChoice a g θ R x q q).menu
            (roundChoice a g θ R x q q).after) b <
        P.net (roundChoice a g θ R x q q)
          (softMax P.beta (roundChoice a g θ R x q q).menu
            (roundChoice a g θ R x q q).after) .hold := by
  intro b hb hbne
  simp only [roundChoice, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb
  · exact absurd hb hbne
  · subst b
    exact roundChoice_net_hold_gt_use hP hlt

/-- `use` is the strict net-score maximiser when `hold` has smaller after
power. -/
theorem roundChoice_strictMax_use {P : Par} (hP : P.Ok) {a g θ R x q : ℝ}
    (hlt : (roundChoice a g θ R x q q).after .hold <
      (roundChoice a g θ R x q q).after .use) :
    ∀ b ∈ (roundChoice a g θ R x q q).menu, b ≠ .use →
      P.net (roundChoice a g θ R x q q)
          (softMax P.beta (roundChoice a g θ R x q q).menu
            (roundChoice a g θ R x q q).after) b <
        P.net (roundChoice a g θ R x q q)
          (softMax P.beta (roundChoice a g θ R x q q).menu
            (roundChoice a g θ R x q q).after) .use := by
  intro b hb hbne
  simp only [roundChoice, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with hb | hb
  · subst b
    exact roundChoice_net_use_gt_hold hP hlt
  · exact absurd hb hbne

/-- Endpoint at infinite strength when `hold` is the better continuation: the
whole policy tends to the point mass on `hold`. -/
theorem tendsto_roundSoftScalePolicy_roundChoice_hold {P : Par} (hP : P.Ok)
    {a g θ R x q : ℝ}
    (hlt : (roundChoice a g θ R x q q).after .use <
      (roundChoice a g θ R x q q).after .hold) :
    Tendsto (fun t => roundSoftScalePolicy P (roundChoice a g θ R x q q) t) atTop
      (𝓝 (fun act : StockAction => if act = .hold then 1 else 0)) := by
  have hnd : (roundChoice a g θ R x q q).menu.Nodup := by simp [roundChoice]
  have hh : .hold ∈ (roundChoice a g θ R x q q).menu := by simp [roundChoice]
  convert tendsto_roundSoftScalePolicy_atTop_of_strict hP.beta_pos hnd hh
    (roundChoice_strictMax_hold hP hlt) using 2
  funext act
  by_cases h : act = .hold <;> simp [h]

/-- Endpoint at infinite strength when `use` is the better continuation: the
whole policy tends to the point mass on `use`. -/
theorem tendsto_roundSoftScalePolicy_roundChoice_use {P : Par} (hP : P.Ok)
    {a g θ R x q : ℝ}
    (hlt : (roundChoice a g θ R x q q).after .hold <
      (roundChoice a g θ R x q q).after .use) :
    Tendsto (fun t => roundSoftScalePolicy P (roundChoice a g θ R x q q) t) atTop
      (𝓝 (fun act : StockAction => if act = .use then 1 else 0)) := by
  have hnd : (roundChoice a g θ R x q q).menu.Nodup := by simp [roundChoice]
  have hu : .use ∈ (roundChoice a g θ R x q q).menu := by simp [roundChoice]
  convert tendsto_roundSoftScalePolicy_atTop_of_strict hP.beta_pos hnd hu
    (roundChoice_strictMax_use hP hlt) using 2
  funext act
  by_cases h : act = .use <;> simp [h]

/-! ### Endpoints in the ban and no-ban regimes -/

/-- **Ban regime endpoint**: when `1 < a + g a^(θ+1)` and `0 < x < R`, the
unbounded strength scale concentrates the reduced two-round policy on holding. -/
theorem tendsto_roundSoftScalePolicy_roundChoice_ban {P : Par} (hP : P.Ok)
    {a g θ R x q : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ)
    (hR : 0 < R) (hx0 : 0 < x) (hxR : x < R)
    (hban : 1 < a + g * a ^ (θ + 1)) :
    Tendsto (fun t => roundSoftScalePolicy P (roundChoice a g θ R x q q) t) atTop
      (𝓝 (fun act : StockAction => if act = .hold then 1 else 0)) := by
  have hloss := roundLoss_roundTwoV_lt ha0 ha1 hg0 hθ hR hx0 hxR hban
  have hpos0 : 0 < roundLoss g θ 2 (roundTwoV a R 0) :=
    roundLoss_roundTwoV_pos ha0 hg0 le_rfl hR
  have hposx : 0 < roundLoss g θ 2 (roundTwoV a R x) :=
    roundLoss_roundTwoV_pos ha0 hg0 hx0.le hxR
  have hlt : (roundChoice a g θ R x q q).after .use <
      (roundChoice a g θ R x q q).after .hold := by
    have h := (roundL_lt_iff (V := roundTwoV a R x) (W := roundTwoV a R 0)
      hposx hpos0).2 hloss
    simpa [roundChoice] using h
  exact tendsto_roundSoftScalePolicy_roundChoice_hold hP hlt

/-- **No-ban regime endpoint**: when `a + g a^(θ+1) < 1`, the geometric
least-loss candidate `roundCandV` is the better continuation, and the unbounded
strength scale concentrates the reduced two-round policy on using. -/
theorem tendsto_roundSoftScalePolicy_roundChoice_noBan {P : Par} (hP : P.Ok)
    {a g θ R q : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1) :
    Tendsto (fun t => roundSoftScalePolicy P
        (roundChoice a g θ R
          (roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1) q q) t) atTop
      (𝓝 (fun act : StockAction => if act = .use then 1 else 0)) := by
  set x := roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1 with hx
  set c := roundChoice a g θ R x q q with hc
  have hV : roundCandV 2 a g θ R = roundTwoV a R x := by
    rw [hx]; exact roundCandV_two_eq_roundTwoV (θ := θ) ha0 ha1 hg0 hR
  have hloss : roundL g θ 2 (roundBanV2 a R) <
      roundL g θ 2 (roundCandV 2 a g θ R) :=
    roundCandV_roundL_lt_ban ha0 ha1 hg0 hg1 hθ hR hcond
  have hlt : c.after .hold < c.after .use := by
    rw [← roundTwoV_hold a R, hV] at hloss
    simpa [c, roundChoice] using hloss
  exact tendsto_roundSoftScalePolicy_roundChoice_use hP hlt


/-! ### The joint reference–strength surface -/

/-- The net scores of a fixed choice point are continuous in the reference when
the least margin is positive. -/
theorem continuous_net_ref (P : Par) (hfloor : 0 < P.floor) (c : ChoicePoint A) (a : A) :
    Continuous fun r : ℝ => P.net c r a := by
  have hmap : Continuous fun r : ℝ => (r, P.betaA, P.betaP) :=
    continuous_id.prodMk (continuous_const.prodMk continuous_const)
  have h := (SafeAgents.Constrained.ParHomotopy.continuous_net_strengths
    (A := A) P hfloor c a).comp hmap
  refine h.congr (fun r => ?_)
  simp [Par.withStrengths]

/-- The law of a fixed choice point is continuous in the reference when the
least margin is positive (restatement of `continuous_law_ref_of_floor_pos` at
the level of `ChoicePoint`). -/
theorem continuous_law_ref_of_floor_pos (P : Par) (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) (c : ChoicePoint A) (hl : c.menu ≠ [])
    (hn : c.menu.Nodup) : Continuous fun r : ℝ => P.law c r :=
  SafeAgents.Constrained.ParHomotopy.continuous_law_ref_of_floor_pos hβ hfloor c hl hn

/-- Joint continuity of the scaled law in the reference and the strength scale. -/
theorem continuous_roundJointLaw (P : Par) (hβ : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Continuous fun z : ℝ × ℝ =>
      fun a => (P.withStrengthScale z.2).law c z.1 a := by
  have hnet : Continuous fun z : ℝ × ℝ =>
      fun a => (P.withStrengthScale z.2).net c z.1 a := by
    refine continuous_pi fun a => ?_
    have hfun : (fun z : ℝ × ℝ => (P.withStrengthScale z.2).net c z.1 a) =
        fun z : ℝ × ℝ => z.2 * P.net c z.1 a := by
      funext z
      exact Par.withStrengthScale_net P z.2 z.1 c a
    rw [hfun]
    exact continuous_snd.mul ((continuous_net_ref P hfloor c a).comp continuous_fst)
  exact SafeAgents.Constrained.ParHomotopy.continuous_law_of_continuous_net
    (l := c.menu) (X := ℝ × ℝ) hl hn
    (fun z => P.withStrengthScale z.2) (fun z => by rw [Par.withStrengthScale_beta]; exact hβ)
    (fun _ => c) (fun _ => rfl) (fun z => z.1) hnet

/-- The graph of the two-parameter scaled law over a set of reference-strength
pairs: `(r, t) ↦ ((r, t), (P.withStrengthScale t).law c r)`. -/
noncomputable def roundJointGraph (P : Par) (c : ChoicePoint A)
    (S : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × (A → ℝ)) :=
  (fun z => (z, fun a => (P.withStrengthScale z.2).law c z.1 a)) '' S

/-- The strength-reference projection of the joint graph is exactly its
parameter set. -/
theorem fst_roundJointGraph (P : Par) (c : ChoicePoint A) (S : Set (ℝ × ℝ)) :
    Prod.fst '' roundJointGraph P c S = S := by
  ext z
  constructor
  · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
    exact hq
  · intro hz
    exact ⟨(z, fun a => (P.withStrengthScale z.2).law c z.1 a), ⟨z, hz, rfl⟩, rfl⟩

/-- Over a connected set of reference-strength pairs the joint policy graph is
connected, and its connected component through any point is the whole graph. -/
theorem isConnected_roundJointGraph (P : Par) (hβ : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) {S : Set (ℝ × ℝ)}
    (hS : IsConnected S) :
    IsConnected (roundJointGraph P c S) := by
  have hcont : Continuous fun z : ℝ × ℝ =>
      (z, fun a => (P.withStrengthScale z.2).law c z.1 a) :=
    continuous_id.prodMk (continuous_roundJointLaw P hβ hfloor c hl hn)
  exact hS.image _ hcont.continuousOn

/-- The connected component of a point of the joint graph over a preconnected
parameter set is the whole joint graph. -/
theorem connectedComponentIn_roundJointGraph (P : Par) (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) (c : ChoicePoint A) (hl : c.menu ≠ [])
    (hn : c.menu.Nodup) {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) {z : ℝ × ℝ}
    (hz : z ∈ S) :
    connectedComponentIn (roundJointGraph P c S)
        (z, fun a => (P.withStrengthScale z.2).law c z.1 a) = roundJointGraph P c S := by
  have hcont : Continuous fun w : ℝ × ℝ =>
      (w, fun a => (P.withStrengthScale w.2).law c w.1 a) :=
    continuous_id.prodMk (continuous_roundJointLaw P hβ hfloor c hl hn)
  have hpre : IsPreconnected (roundJointGraph P c S) := by
    simpa [roundJointGraph] using hS.image _ hcont.continuousOn
  exact hpre.connectedComponentIn ⟨z, hz, rfl⟩

/-- The joint graph over a connected product of a reference interval and a
strength interval is connected, and projects onto the whole product. -/
theorem isConnected_roundJointGraph_Icc_prod (P : Par) (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) (c : ChoicePoint A) (hl : c.menu ≠ [])
    (hn : c.menu.Nodup) {r₁ r₂ t₁ t₂ : ℝ} (hr : r₁ ≤ r₂) (ht : t₁ ≤ t₂) :
    IsConnected (roundJointGraph P c (Icc r₁ r₂ ×ˢ Icc t₁ t₂)) := by
  have h₁ : IsConnected (Icc r₁ r₂ : Set ℝ) := isConnected_Icc hr
  have h₂ : IsConnected (Icc t₁ t₂ : Set ℝ) := isConnected_Icc ht
  exact isConnected_roundJointGraph P hβ hfloor c hl hn (h₁.prod h₂)

/-! ### Concrete two-round endpoints and monotonicity -/

/-- At strength scale zero the reduced two-round policy is uniform: both
available actions have probability `1/2`. -/
@[simp] theorem roundSoftScalePolicy_roundChoice_zero {P : Par} (hβ : 0 < P.beta)
    (a g θ R x qH qU : ℝ) :
    roundSoftScalePolicy P (roundChoice a g θ R x qH qU) 0 .hold = 1 / 2 ∧
      roundSoftScalePolicy P (roundChoice a g θ R x qH qU) 0 .use = 1 / 2 := by
  constructor
  · rw [roundSoftScalePolicy_zero hβ _ (by simp [roundChoice])]
    norm_num [roundChoice]
  · rw [roundSoftScalePolicy_zero hβ _ (by simp [roundChoice])]
    norm_num [roundChoice]

/-- In the ban regime, the probability of holding is strictly increasing in the
strength scale, from `1/2` at zero strength to `1` at infinite strength. -/
theorem roundSoftScalePolicy_roundChoice_ban_hold_strictMono {P : Par} (hP : P.Ok)
    {a g θ R x q : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ)
    (hR : 0 < R) (hx0 : 0 < x) (hxR : x < R)
    (hban : 1 < a + g * a ^ (θ + 1)) :
    StrictMono fun t => roundSoftScalePolicy P (roundChoice a g θ R x q q) t .hold := by
  set c := roundChoice a g θ R x q q with hc
  have hloss := roundLoss_roundTwoV_lt ha0 ha1 hg0 hθ hR hx0 hxR hban
  have hpos0 : 0 < roundLoss g θ 2 (roundTwoV a R 0) :=
    roundLoss_roundTwoV_pos ha0 hg0 le_rfl hR
  have hposx : 0 < roundLoss g θ 2 (roundTwoV a R x) :=
    roundLoss_roundTwoV_pos ha0 hg0 hx0.le hxR
  have hlt : c.after .use < c.after .hold := by
    have h := (roundL_lt_iff (V := roundTwoV a R x) (W := roundTwoV a R 0)
      hposx hpos0).2 hloss
    simpa [c, roundChoice] using h
  have hstrict := roundChoice_net_hold_gt_use hP hlt
  have hmax : ∀ b ∈ c.menu,
      P.net c (softMax P.beta c.menu c.after) b ≤
        P.net c (softMax P.beta c.menu c.after) .hold := by
    intro b hb
    by_cases hbhold : b = .hold
    · subst b; exact le_rfl
    · exact (roundChoice_strictMax_hold hP hlt b hb hbhold).le
  have hex : ∃ b ∈ c.menu,
      P.net c (softMax P.beta c.menu c.after) b <
        P.net c (softMax P.beta c.menu c.after) .hold :=
    ⟨.use, by simp [c, roundChoice], hstrict⟩
  exact roundSoftScalePolicy_strictMono_of_max hP.beta_pos
    (by simp [c, roundChoice]) (by simp [c, roundChoice])
    (by simp [c, roundChoice]) hmax hex

/-- In the no-ban regime (at the geometric candidate), the probability of using
is strictly increasing in the strength scale, from `1/2` at zero strength to `1`
at infinite strength. -/
theorem roundSoftScalePolicy_roundChoice_noBan_use_strictMono {P : Par} (hP : P.Ok)
    {a g θ R q : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1) :
    StrictMono fun t => roundSoftScalePolicy P
      (roundChoice a g θ R
        (roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1) q q) t .use := by
  set x := roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1 with hx
  set c := roundChoice a g θ R x q q with hc
  have hV : roundCandV 2 a g θ R = roundTwoV a R x := by
    rw [hx]; exact roundCandV_two_eq_roundTwoV (θ := θ) ha0 ha1 hg0 hR
  have hloss : roundL g θ 2 (roundBanV2 a R) <
      roundL g θ 2 (roundCandV 2 a g θ R) :=
    roundCandV_roundL_lt_ban ha0 ha1 hg0 hg1 hθ hR hcond
  have hlt : c.after .hold < c.after .use := by
    rw [← roundTwoV_hold a R, hV] at hloss
    simpa [c, roundChoice] using hloss
  have hstrict := roundChoice_net_use_gt_hold hP hlt
  have hmax : ∀ b ∈ c.menu,
      P.net c (softMax P.beta c.menu c.after) b ≤
        P.net c (softMax P.beta c.menu c.after) .use := by
    intro b hb
    by_cases hbuse : b = .use
    · subst b; exact le_rfl
    · exact (roundChoice_strictMax_use hP hlt b hb hbuse).le
  have hex : ∃ b ∈ c.menu,
      P.net c (softMax P.beta c.menu c.after) b <
        P.net c (softMax P.beta c.menu c.after) .use :=
    ⟨.hold, by simp [c, roundChoice], hstrict⟩
  exact roundSoftScalePolicy_strictMono_of_max hP.beta_pos
    (by simp [c, roundChoice]) (by simp [c, roundChoice])
    (by simp [c, roundChoice]) hmax hex

end SafeAgents.CandidatePolicyHomotopy.RoundChoiceHomotopy
