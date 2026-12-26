import Trial.Power.PolicyModelRoundSwitchLevels

/-!
# Level L: the change is not on the path (trial; plan task 3.6, rulings 63 (b) and 74 (c))

The levels C, I and P of the switching basis are the values that the Round domain computes on the
model with the flag (`Trial/Power/PolicyModelRoundSwitchLevels.lean`).  For level L this reading is
**false**, already for `ρ = 1`: the aggregate of the switching basis follows the planned policy on
the model without the flag, while on `RoundModel.withSwitch M p` the change is on the path too.

* `AggregateOnFlaggedModel`, `not_aggregateOnFlaggedModel`: the claim for the recursion, with any
  per-state term, over ℚ, and its negation.
* `LevelLOnFlaggedModel`, `not_levelLOnFlaggedModel`: the claim for the paper's L with `ρ = 1`,
  and its negation.
* `twoRoundModel_values`: the numbers of the example.  The aggregate is 8/3; the sum on the model
  with the flag is 13/6; with the terms before the change along the law `RoundModel.switchLaw`
  (the library's switching basis of L, `RoundLBasis.switching`) it is 29/12.
* `AggregateGivesRhoTwo`, `not_aggregateGivesRhoTwo`: the claim that the square of the aggregate
  gives L for `ρ = 2`, and its negation.  The levels C, I, P and T do not contain `ρ`.
* `RoundModel.two_rpow_paperLP_withSwitch`: what the paper's L is on the model with the flag.

The true statement is `RoundModel.switchingValue_eq_paperL`: the aggregate is `2^(−L)` for the
planned basis of L.  The example: one human, two goals, two rounds, `p = 1/2`; the planned policy
never reaches the second goal, the alternative does.  Its per-state term is the paper's `2^(−η P)`
for `ζ = ξ = η = 1` (`RoundModel.two_rpow_paperPPOf_one`).
-/

namespace SafeAgents

open EventGameForm

/-! ### The claims -/

/-- The claim that **the aggregate of the switching basis is the long-term cost on the model with
the flag**, under the switching behaviour, where the cost of a state with a flag is the per-state
term at the components with this flag.  Every model of the Round domain over ℚ, every probability
of the change, all discount factors that are not negative, every per-state term and all pairs of
policies are allowed.

The result is a proposition; `not_aggregateOnFlaggedModel` refutes it. -/
def AggregateOnFlaggedModel : Prop :=
  ∀ (n : ℕ) (St Ar Ah Γ : Type) [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
    (M : RoundModel n St Ar Ah Γ ℚ) (p γh γr : ℚ) (F : St → (Fin n × Γ → ℚ) → ℚ)
    (πr α : St → FinDist ℚ Ar), M.WF → 0 ≤ p → p ≤ 1 → 0 ≤ γh → 0 ≤ γr →
    IsPolicy M.robotMenu πr → IsPolicy M.robotMenu α → ∀ s,
    let V := M.switchingValue p γh γr F (fun _ => M.robotPlays πr) (fun _ => M.robotPlays α)
      (M.robotPlays πr)
    (V (.round s)).2 = (M.withSwitch p).longCost (RoundModel.switchPolicy πr α)
      (M.withSwitch p).joint γr (fun z => F z.1 fun i => (V (.round z.1)).1 (z.2, i)) (s, false)

/-- The claim that **the paper's L with `ρ = 1`, computed on the model with the flag** under the
switching behaviour, is the aggregate of the switching basis: the reading of level L that is right
for the levels C, I and P.  Every model of the Round domain over ℝ, every probability of the
change, all discount factors that are not negative, all parameters of the levels I, P and T, every
non-empty list of counted humans and all pairs of policies are allowed.

The result is a proposition; `not_levelLOnFlaggedModel` refutes it. -/
def LevelLOnFlaggedModel : Prop :=
  ∀ (n : ℕ) (St Ar Ah Γ : Type) [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
    (M : RoundModel n St Ar Ah Γ ℝ) (p γh γr ζ ξ η : ℝ) (who : List (Fin n))
    (πr α : St → FinDist ℝ Ar), M.WF → 0 ≤ p → p ≤ 1 → 0 ≤ γh → 0 ≤ γr → who.Nodup → who ≠ [] →
    IsPolicy M.robotMenu πr → IsPolicy M.robotMenu α → ∀ s,
    (M.switchingValue p γh γr (fun _ c => (2 : ℝ) ^ (-(η * M.paperPPOf ζ ξ who c)))
      (fun _ => M.robotPlays πr) (fun _ => M.robotPlays α) (M.robotPlays πr) (.round s)).2
      = (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val (M.withSwitch p)
          (RoundModel.switchPolicy πr α) who (s, false)))

/-! ### The example -/

/-- The example: one human with two goals and four states.  The state 0 leads to 1; at 1 the
robot's action `false` leads to 2 and `true` to 3; 2 and 3 are terminal.  The first goal holds
everywhere, the second one only at 3.

* `K`: the scalars
* `[Zero K]`, `[One K]`: the two weights

The result is a model of the Round domain with two rounds. -/
def twoRoundModel (K : Type) [Zero K] [One K] : RoundModel 1 (Fin 4) Bool Unit Bool K where
  terminal s := decide (2 ≤ s)
  robotMenu _ := [false, true]
  humanMenu _ _ := [()]
  trans s a _ := FinDist.pure (if s = 0 then 1 else if a then 3 else 2)
  rank s := 3 - s
  goals _ := [false, true]
  target g s := !g || decide (s = 3)
  cond _ _ _ := FinDist.pure [()]
  joint _ := FinDist.pure [()]
  weight := FinDist.pure 0

/-- the example obeys the laws of the Round domain

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is `(twoRoundModel K).WF`. -/
theorem twoRoundModel_wf (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (twoRoundModel K).WF where
  form :=
    { robotMenu_ok := fun _ _ => ⟨List.cons_ne_nil _ _, by simp [twoRoundModel]⟩
      humanMenu_ok := fun _ _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩
      trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
      rank_lt := fun s hs a _ _ _ s' h => by
        have key : ∀ (s : Fin 4) (a : Bool), decide (2 ≤ s) = false →
            3 - ((if s = 0 then 1 else if a then 3 else 2 : Fin 4) : ℕ) < 3 - (s : ℕ) := by decide
        rw [FinDist.Charges.of_pure h]
        exact key s a hs }
  goals_nodup _ := by simp [twoRoundModel]
  cond_joint _ _ _ _ _ := ⟨FinDist.isProb_pure _, fun as h => by
    rw [FinDist.Charges.of_pure h]
    exact ⟨rfl, le_rfl, fun _ _ _ => List.mem_singleton.2 rfl⟩⟩
  joint_joint _ _ := ⟨FinDist.isProb_pure _, fun as h => by
    rw [FinDist.Charges.of_pure h]
    exact ⟨rfl, le_rfl, fun _ _ _ => List.mem_singleton.2 rfl⟩⟩
  coverage _ _ := ⟨false, List.mem_cons_self, rfl⟩

/-- a constant choice is a policy of the example

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as in `twoRoundModel_wf`
* `a`: the action that the robot takes at every state

The result is that this policy is on the robot's menu. -/
theorem twoRoundModel_isPolicy (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : Bool) : IsPolicy (twoRoundModel K).robotMenu fun _ => (FinDist.pure a : FinDist K Bool) :=
  fun _ =>
  ⟨fun b hb => by rw [FinDist.Charges.of_pure hb]; cases a <;> simp [twoRoundModel],
    fun _ => FinDist.isProb_pure _⟩

/-- **The numbers of the example**, for `p = 1/2`, no discounting and the per-state term
`1 / (C^false + C^true)`, which is the paper's for `ζ = ξ = η = 1`: the aggregate of the switching
basis is 8/3, the sum on the model with the flag is 13/6, and the sum of the terms before the change
along the library's law of the trajectories under switching is 29/12.

The result is the conjunction of the three equations. -/
theorem twoRoundModel_values :
    let M := twoRoundModel ℚ
    let F := fun (_ : Fin 4) (c : Fin 1 × Bool → ℚ) => (c (0, false) + c (0, true))⁻¹
    let πr := fun _ : Fin 4 => (FinDist.pure false : FinDist ℚ Bool)
    let α := fun _ : Fin 4 => (FinDist.pure true : FinDist ℚ Bool)
    let V := M.switchingValue (1 / 2) 1 1 F (fun _ => M.robotPlays πr) (fun _ => M.robotPlays α)
      (M.robotPlays πr)
    (V (.round 0)).2 = 8 / 3 ∧
      (M.withSwitch (1 / 2)).longCost (RoundModel.switchPolicy πr α) (M.withSwitch (1 / 2)).joint 1
        (fun z => F z.1 fun i => (V (.round z.1)).1 (z.2, i)) (0, false) = 13 / 6 ∧
      ((M.switchLaw (1 / 2) πr α 0).expect fun rest => discSum 1 ((0 :: rest).map fun s =>
        F s fun i => (V (.round s)).1 (false, i))) = 29 / 12 := by
  decide +kernel

/-- **The aggregate of the switching basis is not the sum on the model with the flag**: on
`twoRoundModel ℚ` they are 8/3 and 13/6.

The result is the negation of `AggregateOnFlaggedModel`. -/
theorem not_aggregateOnFlaggedModel : ¬ AggregateOnFlaggedModel := fun h => by
  have h' := h 1 (Fin 4) Bool Unit Bool (twoRoundModel ℚ) (1 / 2) 1 1
    (fun _ c => (c (0, false) + c (0, true))⁻¹) (fun _ => .pure false) (fun _ => .pure true)
    (twoRoundModel_wf ℚ) (by norm_num) (by norm_num) zero_le_one zero_le_one
    (twoRoundModel_isPolicy ℚ false) (twoRoundModel_isPolicy ℚ true) 0
  exact absurd (twoRoundModel_values.1.symm.trans (h'.trans twoRoundModel_values.2.1))
    (by norm_num)

/-! ### The exponent 2 -/

/-- The claim that **the square of the aggregate gives level L for `ρ = 2`**: it is
`E (∑_u γr^u c(s_u))^2` (`RoundModel.longCostPow` with the exponent 2), which is `2^(−L)` for the
paper's `L = −ld E 2^(−2 T)`.  The costs `c` and the path law are those of
`RoundModel.switchingValue_eq_longCost`.  Every model of the Round domain over ℚ, every probability
of the change, all discount factors that are not negative, every per-state term and all pairs of
policies are allowed.

The result is a proposition; `not_aggregateGivesRhoTwo` refutes it. -/
def AggregateGivesRhoTwo : Prop :=
  ∀ (n : ℕ) (St Ar Ah Γ : Type) [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
    (M : RoundModel n St Ar Ah Γ ℚ) (p γh γr : ℚ) (F : St → (Fin n × Γ → ℚ) → ℚ)
    (πr α : St → FinDist ℚ Ar), M.WF → 0 ≤ p → p ≤ 1 → 0 ≤ γh → 0 ≤ γr →
    IsPolicy M.robotMenu πr → IsPolicy M.robotMenu α → ∀ s,
    let V := M.switchingValue p γh γr F (fun _ => M.robotPlays πr) (fun _ => M.robotPlays α)
      (M.robotPlays πr)
    (V (.round s)).2 ^ 2
      = M.longCostPow πr M.joint γr (fun s => F s fun i => (V (.round s)).1 (false, i)) 2 s

/-- **For `ρ = 2` the square of the aggregate does not give level L**: on `twoRoundModel ℚ`, where
the planned policy takes each action with probability 1/2, the two sides differ by 1/16, the
variance of the sum of the costs along the trajectory.

The result is the negation of `AggregateGivesRhoTwo`. -/
theorem not_aggregateGivesRhoTwo : ¬ AggregateGivesRhoTwo := fun h => by
  have hu := uniformTie_isTie (K := ℚ) (A := Bool)
  have h' := h 1 (Fin 4) Bool Unit Bool (twoRoundModel ℚ) (1 / 2) 1 1
    (fun _ c => (c (0, false) + c (0, true))⁻¹) (fun _ => uniformTie [false, true])
    (fun _ => .pure true) (twoRoundModel_wf ℚ) (by norm_num) (by norm_num) zero_le_one zero_le_one
    (fun _ => ⟨hu.onList _, hu.prob _⟩) (twoRoundModel_isPolicy ℚ true) 0
  revert h'
  decide +kernel

/-! ### The paper's L -/

section Paper

variable {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
  {M : RoundModel n St Ar Ah Γ ℝ} {p γh γr ζ ξ η : ℝ} {who : List (Fin n)}
  {F : St → (Fin n × Γ → ℝ) → ℝ}
  {path : PolicyModel M.sig (RoundState St Ar Ah) ℝ ((Fin n × Γ → ℝ) × ℝ)}
  {V : RoundState St Ar Ah → (Bool × (Fin n × Γ) → ℝ) × ℝ} {πr α : St → FinDist ℝ Ar}

/-- **The paper's L with `ρ = 1` on the model with the flag** is the long-term cost there, with the
per-state term at the components with the flag of the state.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `γ`: a number (implicit)
* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `p`, `γh`, `F`: as in `RoundModel.switchingValue`, over ℝ
* `hM`, `hp0`, `hp1`: the laws of the model; the probability of the change is between 0 and 1
* `πr`, `α`, `hr`, `hα`: the planned policy and the alternative, policies on the robot's menu
* `path`, `hp`: the policy model for the path law, with its laws
* `V`, `hV`: the value of the switching basis
* `γr`, `hγr`: the robot's discount factor in L, which is not negative
* `ζ`, `ξ`, `η`: the parameters of the levels I, P and T
* `who`, `hwho`, `hne`: the counted humans, a list without repetitions that is not empty
* `z`: the state and whether the change has happened

The result is the equation for `2^(−L)`. -/
theorem RoundModel.two_rpow_paperLP_withSwitch {γ : ℝ} (hM : M.WF) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : IsPolicy M.robotMenu πr) (hα : IsPolicy M.robotMenu α) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γ F (fun _ => M.robotPlays πr) (fun _ => M.robotPlays α) path)
    (hγr : 0 ≤ γr) (hwho : who.Nodup) (hne : who ≠ []) (z : St × Bool) :
    (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val (M.withSwitch p) (RoundModel.switchPolicy πr α) who z))
      = (M.withSwitch p).longCost (RoundModel.switchPolicy πr α) (M.withSwitch p).joint γr
        (fun z => (2 : ℝ) ^ (-(η * M.paperPPOf ζ ξ who fun i => (V (.round z.1)).1 (z.2, i)))) z
    := by
  have h := RoundModel.lpBellman_two_rpow_eq (𝒟 := roundDomain ℝ) (fun _ _ _ _ _ _ h => h) hγr
    (one_mul 1) (one_mul 1) (paperT_tpOfSeq (paperPP γh ζ ξ) γr η _)
    (paperL_lpOfLaw (paperTP γh ζ ξ γr η) 1 _)
    ⟨RoundModel.withSwitch_wf hM hp0 hp1, RoundModel.switchPolicy_isPolicy hr hα p⟩ hwho hne z
  rw [one_mul] at h
  refine h.trans (congrArg (fun c => (M.withSwitch p).longCost (RoundModel.switchPolicy πr α)
    (M.withSwitch p).joint γr c z) (funext fun z => ?_))
  rw [(RoundModel.switchingValue_eq_paperPP hM hp0 hp1 hr hα hp hV ζ ξ z).2 who]

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- The paper's per-state term for one human and `ζ = ξ = η = 1` is one over the sum of the
capabilities.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`: as in `RoundModel.paperIPOf`
* `h`: the human
* `c`, `hc`: the capabilities, with a positive sum over the listed goals of `h`

The result is that equation. -/
theorem RoundModel.two_rpow_paperPPOf_one (M : RoundModel n St Ar Ah Γ ℝ) (h : Fin n)
    {c : Fin n × Γ → ℝ} (hc : 0 < ((M.goals h).map fun g => c (h, g)).sum) :
    (2 : ℝ) ^ (-(1 * M.paperPPOf 1 1 [h] c)) = (((M.goals h).map fun g => c (h, g)).sum)⁻¹ := by
  have h1 : M.paperIPOf 1 h c = Real.logb 2 ((M.goals h).map fun g => c (h, g)).sum := by
    simp [RoundModel.paperIPOf]
  have h2 : M.paperPPOf 1 1 [h] c = Real.logb 2 ((M.goals h).map fun g => c (h, g)).sum := by
    simp [RoundModel.paperPPOf, h1]
  rw [h2, one_mul, Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hc]

end Paper

/-- **The paper's L with `ρ = 1`, computed on the model with the flag, is not the aggregate of the
switching basis**: on `twoRoundModel ℝ`, with one counted human, `ζ = ξ = η = 1`, `p = 1/2` and no
discounting, `2^(−L)` is 13/6 there and the aggregate is 8/3.

The result is the negation of `LevelLOnFlaggedModel`. -/
theorem not_levelLOnFlaggedModel : ¬ LevelLOnFlaggedModel := fun hclaim => by
  have hM := twoRoundModel_wf ℝ
  have hr := twoRoundModel_isPolicy ℝ false
  have hα := twoRoundModel_isPolicy ℝ true
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hpath := (twoRoundModel ℝ).robotPlays_isModel hr (V := (Fin 1 × Bool → ℝ) × ℝ)
  have h := hclaim 1 (Fin 4) Bool Unit Bool (twoRoundModel ℝ) (1 / 2) 1 1 1 1 1 [0]
    (fun _ => .pure false) (fun _ => .pure true) hM hp0 hp1 zero_le_one zero_le_one
    (List.nodup_singleton _) (List.cons_ne_nil _ _) hr hα 0
  generalize hV : (twoRoundModel ℝ).switchingValue (1 / 2) 1 1
    (fun _ c => (2 : ℝ) ^ (-(1 * (twoRoundModel ℝ).paperPPOf 1 1 [0] c)))
    (fun _ => (twoRoundModel ℝ).robotPlays fun _ => .pure false)
    (fun _ => (twoRoundModel ℝ).robotPlays fun _ => .pure true)
    ((twoRoundModel ℝ).robotPlays fun _ => .pure false) = V at h
  replace hV := hV.symm
  rw [RoundModel.two_rpow_paperLP_withSwitch hM hp0 hp1 hr hα hpath hV zero_le_one
    (List.nodup_singleton _) (List.cons_ne_nil _ _)] at h
  -- the mean at the next state, without and with the flag
  have hP : ∀ f : Fin 4 → ℝ, ∀ s, ((twoRoundModel ℝ).stepLaw (fun _ => .pure false)
      (twoRoundModel ℝ).joint s).expect f = f (if s = 0 then 1 else 2) := fun f s => by
    show ((FinDist.pure false : FinDist ℝ Bool).bind fun ar => (FinDist.pure [()]).bind fun as =>
      (twoRoundModel ℝ).trans s ar as).expect f = _
    rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_bind, FinDist.expect_pure]
    exact (FinDist.expect_pure _ _).trans (by simp)
  have hS : ∀ ν : Fin 4 × Bool → FinDist ℝ (List Unit), (∀ z, ν z = .pure [()]) →
      ∀ (f : Fin 4 × Bool → ℝ) s b, (((twoRoundModel ℝ).withSwitch (1 / 2)).stepLaw
        (RoundModel.switchPolicy (fun _ => .pure false) fun _ => .pure true) ν (s, b)).expect f
          = if b then f (if s = 0 then 1 else 3, true) else
            1 / 2 * f (if s = 0 then 1 else 2, true)
              + (1 - 1 / 2) * f (if s = 0 then 1 else 2, false) := fun ν hν f s b => by
    rw [RoundModel.withSwitch_stepLaw_expect, hν]
    cases b <;> simp [RoundModel.switchPolicy, twoRoundModel, FinDist.expect_pure]
  have hSc := hS (((twoRoundModel ℝ).withSwitch (1 / 2)).cond 0 true) fun _ => rfl
  have hSj := hS ((twoRoundModel ℝ).withSwitch (1 / 2)).joint fun _ => rfl
  -- the capabilities, from the terminal states backwards
  have hstep : ∀ g (z : Fin 4 × Bool), (V (.round z.1)).1 (z.2, (0, g)) = _ := fun g z =>
    RoundModel.switchingValue_cap_step hM hr (fun _ => hα) hpath hV
      (h := 0) (g := g) (by cases g <;> simp [twoRoundModel]) z
  have c : ∀ s b, (V (.round s)).1 (b, (0, false)) = 1 := fun s b =>
    (hstep false (s, b)).trans (by simp [twoRoundModel])
  have c2 : ∀ b, (V (.round 2)).1 (b, (0, true)) = 0 := fun b =>
    (hstep true (2, b)).trans (by simp [twoRoundModel])
  have c3 : ∀ b, (V (.round 3)).1 (b, (0, true)) = 1 := fun b =>
    (hstep true (3, b)).trans (by simp [twoRoundModel])
  have c1 : ∀ b, (V (.round 1)).1 (b, (0, true)) = if b then 1 else 0 := fun b =>
    (hstep true (1, b)).trans (by
      rw [hSc]
      cases b <;> simp [twoRoundModel, c2, c3])
  have c0 : (V (.round 0)).1 (false, (0, true)) = 1 / 2 := (hstep true (0, false)).trans (by
    rw [hSc]
    simp [twoRoundModel, c1])
  -- the per-state terms
  have hF : ∀ s b x, (V (.round s)).1 (b, (0, true)) = x → 0 ≤ x →
      (2 : ℝ) ^ (-(1 * (twoRoundModel ℝ).paperPPOf 1 1 [0] fun i => (V (.round s)).1 (b, i)))
        = (1 + x)⁻¹ := fun s b x hx h0 => by
    have hsum : (((twoRoundModel ℝ).goals 0).map fun g => (V (.round s)).1 (b, (0, g))).sum
        = 1 + x := by simp [twoRoundModel, c, hx]
    rw [RoundModel.two_rpow_paperPPOf_one _ 0 (c := fun i => (V (.round s)).1 (b, i))
      (by rw [hsum]; positivity), hsum]
  -- the aggregate of the switching basis
  have hA := RoundModel.switchingValue_agg_step hM (fun _ => hpath)
    (fun _ => (twoRoundModel ℝ).robotPlays_isModel hα) hr hV
  have a2 : (V (.round 2)).2 = 1 := by
    rw [hA 2, hF 2 false 0 (c2 _) le_rfl]; simp [twoRoundModel]
  have a1 : (V (.round 1)).2 = 2 := by
    rw [hA 1, hF 1 false 0 (c1 _) le_rfl, hP]; simp [twoRoundModel, a2]; norm_num
  have a0 : (V (.round 0)).2 = 8 / 3 := by
    rw [hA 0, hF 0 false _ c0 (by norm_num), hP]; simp [twoRoundModel, a1]; norm_num
  -- the sum on the model with the flag
  have hwf := RoundModel.withSwitch_wf hM hp0 hp1
  have hW := RoundModel.longCost_eq hwf (RoundModel.switchPolicy_isPolicy hr hα (1 / 2))
    hwf.joint_joint 1 fun z => (2 : ℝ) ^ (-(1 * (twoRoundModel ℝ).paperPPOf 1 1 [0]
      fun i => (V (.round z.1)).1 (z.2, i)))
  generalize ((twoRoundModel ℝ).withSwitch (1 / 2)).longCost _ _ _ _ = W at h hW
  have w2 : ∀ b, W (2, b) = 1 := fun b => by
    rw [hW, hF 2 b 0 (c2 _) le_rfl]; simp [twoRoundModel, RoundModel.withSwitch]
  have w3 : ∀ b, W (3, b) = 1 / 2 := fun b => by
    rw [hW, hF 3 b 1 (c3 _) zero_le_one]; simp [twoRoundModel, RoundModel.withSwitch]; norm_num
  have w1 : W (1, false) = 2 ∧ W (1, true) = 1 := by
    constructor
    · rw [hW, hF 1 false 0 (c1 _) le_rfl, hSj]
      simp [twoRoundModel, RoundModel.withSwitch, w2]; norm_num
    · rw [hW, hF 1 true 1 (c1 _) zero_le_one, hSj]
      simp [twoRoundModel, RoundModel.withSwitch, w3]; norm_num
  have w0 : W (0, false) = 13 / 6 := by
    rw [hW, hF 0 false _ c0 (by norm_num), hSj]
    simp [twoRoundModel, RoundModel.withSwitch, w1.1, w1.2]; norm_num
  rw [a0, w0] at h
  norm_num at h

end SafeAgents
