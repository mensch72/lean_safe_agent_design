import SafeAgents.Power.Axioms.TForms

/-!
# The Bellman equation of long-term power for `ρ = 1` (Round domain)

Task 3.2 of the plan (Phase B), second half.  The EMPO paper's long-term power is
`L(s) = −ld E (∑_u γ_r^u 2^(−η P(s_u)))^ρ` (its equation (4)); for `ρ = 1` the paper states the
recursion (7), `−2^(−L(s)) = −2^(−η P(s)) + 1[s ∉ 𝒮^⊤] γ_r E(−2^(−L(s')))`.

The recursion is proved here for the **positive sum** itself: the expected discounted sum
`E ∑_u γ^u c(s_u)` of a cost `c` of the states along the trajectory, over every ordered
commutative semiring (`RoundModel.lpBellman_restLaw`).  No logarithm and no power occurs, and the
equation has the shape `V = c + k V` of the linear core (`linSolve_eq`); that the sum is the
solution `linSolve` is not shown in this file.

The paper's form is the corollary over `ℝ`, for objects `P`, `T`, `L` of the third forms of
Propositions 5 and 6 (`TPOfSeq`, `LPOfLaw`) with scale factors `lamT` and `lamL` (ruling 70):
if `ρ · lamT = 1`, which is the exponent `1` on the sum, and `κ · lamL = 1`, then `2^(−κ L(s))`
is the positive sum of the costs `2^(−η P)` (`RoundModel.lpBellman_two_rpow_eq`) and satisfies
the recursion (`RoundModel.lpBellman_paper_form`; with the paper's signs
`RoundModel.lpBellman_paper_signed`).  The paper's scale is `lamT = lamL = ρ = κ = 1`; the
rescaled scale of `notes/normalisation.md` is `lamT = lamL = 1/η` with `ρ = κ = η`.

The note is `notes/phase-b-ip-lp.md`.
-/

namespace SafeAgents

/-! ### Devices on expectations and on powers of two -/

/-- **Under a probability, the expectation of a constant is the constant.**

* `K`: the scalars (implicit)
* `α`: the outcomes (implicit)
* `[CommSemiring K]`, `[LE K]`: the arithmetic of the weights and the order of `IsProb`
* `d`: the finite law (implicit)
* `hd`: `d` is a probability
* `c`: the constant

The result is `(d.expect fun _ => c) = c`. -/
theorem lpBellman_expect_const {K α : Type} [CommSemiring K] [LE K] {d : FinDist K α}
    (hd : d.IsProb) (c : K) : (d.expect fun _ => c) = c := by
  have h := FinDist.expect_const_mul d (fun _ => (1 : K)) c
  simp only [mul_one] at h
  rw [h, ← FinDist.mass_eq_expect, hd.2, mul_one]

/-- A weighted sum of positive values with weights that are not negative is not negative, and it
is positive if the total weight is.

* `α`: the outcomes (implicit)
* `f`: the values (implicit)
* `hf`: every value is positive
* `l`: the list of outcomes with their weights
* `hl`: no weight is negative

The result is `0 ≤ ∑ w • f a`, and `0 < ∑ w → 0 < ∑ w • f a`, the sums over the pairs `(a, w)` of
`l`. -/
theorem lpBellman_sum_pos {α : Type} {f : α → ℝ} (hf : ∀ a, 0 < f a) (l : List (α × ℝ))
    (hl : ∀ p ∈ l, 0 ≤ p.2) :
    0 ≤ (l.map fun p => p.2 • f p.1).sum ∧
      (0 < (l.map Prod.snd).sum → 0 < (l.map fun p => p.2 • f p.1).sum) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have ih := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hp : 0 ≤ p.2 := hl p (List.mem_cons_self ..)
    have hpf : 0 ≤ p.2 • f p.1 := by rw [smul_eq_mul]; exact mul_nonneg hp (hf p.1).le
    simp only [List.map_cons, List.sum_cons]
    refine ⟨add_nonneg hpf ih.1, fun hm => ?_⟩
    rcases hp.eq_or_lt with h0 | h0
    · rw [← h0, zero_add] at hm
      rw [← h0, zero_smul, zero_add]
      exact ih.2 hm
    · have hpos : 0 < p.2 • f p.1 := by rw [smul_eq_mul]; exact mul_pos h0 (hf p.1)
      exact add_pos_of_pos_of_nonneg hpos ih.1

/-- **Under a probability, the expectation of a positive function is positive.**

* `α`: the outcomes (implicit)
* `d`: the finite law (implicit)
* `hd`: `d` is a probability
* `f`: the function (implicit)
* `hf`: every value of `f` is positive

The result is `0 < d.expect f`. -/
theorem lpBellman_expect_pos {α : Type} {d : FinDist ℝ α} (hd : d.IsProb) {f : α → ℝ}
    (hf : ∀ a, 0 < f a) : 0 < d.expect f := by
  have hm : 0 < d.mass := by rw [hd.2]; exact one_pos
  exact (lpBellman_sum_pos hf d.entries hd.1).2 hm

/-- **A power of two undoes a scaled binary logarithm**: `2^(−a · (−b · ld D)) = D` for
`a · b = 1` and `D > 0`.

* `a`: the factor in the exponent (implicit)
* `b`: the scale factor of the logarithm (implicit)
* `D`: the positive quantity (implicit)
* `hab`: `a * b = 1`
* `hD`: `0 < D`

The result is `2 ^ (-(a * -(b * Real.logb 2 D))) = D`. -/
theorem lpBellman_two_rpow_logb {a b D : ℝ} (hab : a * b = 1) (hD : 0 < D) :
    (2 : ℝ) ^ (-(a * -(b * Real.logb 2 D))) = D := by
  have h : -(a * -(b * Real.logb 2 D)) = Real.logb 2 D := by
    have h' : -(a * -(b * Real.logb 2 D)) = a * b * Real.logb 2 D := by ring
    rw [h', hab, one_mul]
  rw [h, Real.rpow_logb two_pos (by norm_num) hD]

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-! ### The positive sum -/

section PositiveSum

variable [CommSemiring K] [PartialOrder K] [IsOrderedRing K] [Nontrivial K]
  {M : RoundModel n St Ar Ah Γ K} {π : St → FinDist K Ar} {ν : St → FinDist K (List Ah)}

/-- **The Bellman equation of the positive sum.**  The expected discounted sum
`W(s) = E ∑_u γ^u c(s_u)` of the costs of the states of the trajectory from `s` (`s₀ = s`, the
later states drawn from `M.restLaw π ν s`) satisfies
`W(s) = c(s) + 1[s not terminal] γ E_{s'} W(s')`, the next state `s'` drawn from
`M.stepLaw π ν s`.  With `c = 2^(−η P)` this is the EMPO paper's recursion (7) for
`W = 2^(−L)` at `ρ = 1`, without signs and logarithms.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[CommSemiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered commutative semiring
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `γ`: the discount factor
* `c`: the cost of each state
* `s`: the start state

The result is that equation, with `0` in place of the second term at a terminal state. -/
theorem lpBellman_restLaw (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) (γ : K) (c : St → K) (s : St) :
    ((M.restLaw π ν s).expect fun rest => discSum γ ((s :: rest).map c)) =
      c s + (if M.terminal s then 0 else
        γ * (M.stepLaw π ν s).expect fun s' =>
          (M.restLaw π ν s').expect fun rest => discSum γ ((s' :: rest).map c)) := by
  cases hs : M.terminal s
  · rw [trajExpect_restLaw_step hM hπ hν hs]
    simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte]
    have hin : ∀ y, ((M.restLaw π ν y).expect fun rest =>
        discSum γ (c s :: c y :: rest.map c)) =
        c s + γ * ((M.restLaw π ν y).expect fun rest => discSum γ (c y :: rest.map c)) := by
      intro y
      simp only [discSum_cons γ (c s)]
      rw [FinDist.expect_add_fun, lpBellman_expect_const (trajRestLaw_isProb hM hπ hν y),
        FinDist.expect_const_mul]
    simp only [hin]
    rw [FinDist.expect_add_fun, lpBellman_expect_const (stepLaw_isProb hM hπ hν hs),
      FinDist.expect_const_mul]
  · rw [trajRestLaw_terminal hs]
    simp [discSum_singleton]

/-- A list of later states charged by the law of the trajectories is a possible trajectory.

* `[CommSemiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[Nontrivial K]`: `K` is a
  commutative semiring; `K` is ordered; sums and products in `K` respect the order; `K` has at least
  two elements
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `lpBellman_restLaw` (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `s`: the start state (implicit)
* `rest`: the list of later states (implicit)
* `hc`: `M.restLaw π ν s` charges `rest`

The result is `M.IsPlay s rest`. -/
theorem lpBellman_isPlay_of_charges (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) {s : St} {rest : List St}
    (hc : (M.restLaw π ν s).Charges rest) : M.IsPlay s rest :=
  restLawAux_isPlay hM hπ hν _ s rest le_rfl hc

end PositiveSum

/-! ### The paper's form -/

section PaperForm

variable {𝒟 : RoundDomain ℝ} {P : RoundPPObject ℝ} {T : RoundTPObject ℝ} {L : RoundLPObject ℝ}
  {lamT lamL γ η ρ κ : ℝ} {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
  {who : List (Fin n)}

/-- **`2^(−κ L)` is the positive sum of the costs `2^(−η P)`**, for trajectory-specific power of
the third form of Proposition 5 with the scale factor `lamT`, and long-term power of the third
form of Proposition 6 with the scale factor `lamL`, when `ρ · lamT = 1` (the sum enters the
expectation with the exponent `1`) and `κ · lamL = 1`.

* `𝒟`: the domain (implicit)
* `P`, `T`, `L`: present aggregate, trajectory-specific and long-term power (implicit)
* `lamT`, `lamL`: the scale factors of `T` and `L` (implicit)
* `γ`: the robot's discount factor (implicit)
* `η`: the exponent on `P` (implicit)
* `ρ`: the exponent on `T` (implicit)
* `κ`: the factor that undoes the scale of `L` (implicit)
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `who`: the list of counted humans (implicit)
* `h𝒟`: `𝒟` is a part of the Round domain
* `hγ`: `0 ≤ γ`
* `hρ`: `ρ * lamT = 1`
* `hκ`: `κ * lamL = 1`
* `hT`: `T = −lamT · ld ∑_u γ^u 2^(−η P(s_u))` on realised pairs
* `hL`: `L = −lamL · ld E 2^(−ρ T)` on realised pairs
* `hadm`: `(M, πr)` is admissible
* `hwho`: `who` has no repetitions
* `hne`: `who` is not empty
* `s`: the state

The result is `2^(−κ L(s)) = E ∑_u γ^u 2^(−η P(s_u))`, the expectation under
`M.restLaw πr M.joint s`. -/
theorem lpBellman_two_rpow_eq (h𝒟 : SubDomain 𝒟 (roundDomain ℝ)) (hγ : 0 ≤ γ)
    (hρ : ρ * lamT = 1) (hκ : κ * lamL = 1)
    (hT : TPOfSeq P T 𝒟 fun xs =>
      -(lamT * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))))
    (hL : LPOfLaw T L 𝒟 fun ℓ =>
      -(lamL * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))))
    (hadm : Adm 𝒟 M πr) (hwho : who.Nodup) (hne : who ≠ []) (s : St) :
    (2 : ℝ) ^ (-(κ * L.val M πr who s)) =
      (M.restLaw πr M.joint s).expect fun rest =>
        discSum γ ((s :: rest).map fun s' => (2 : ℝ) ^ (-(η * P.val M πr who s'))) := by
  have hM : M.WF := h𝒟 M hadm.1
  have hpos : ∀ rest : List St, 0 < discSum γ ((s :: rest).map fun s' =>
      (2 : ℝ) ^ (-(η * P.val M πr who s'))) := fun rest => by
    rw [List.map_cons, discSum_cons]
    refine add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos two_pos _)
      (mul_nonneg hγ (discSum_nonneg hγ fun x hx => ?_))
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact (Real.rpow_pos_of_pos two_pos _).le
  have hTval : ∀ p ∈ (M.restLaw πr M.joint s).entries, p.2 ≠ 0 →
      (2 : ℝ) ^ (-(ρ * T.val M πr who s p.1)) = discSum γ ((s :: p.1).map fun s' =>
        (2 : ℝ) ^ (-(η * P.val M πr who s'))) := by
    intro p hp hp0
    have hplay : M.IsPlay s p.1 :=
      lpBellman_isPlay_of_charges hM hadm.2 hM.joint_joint ⟨p.2, hp, hp0⟩
    have hv : T.val M πr who s p.1 = -(lamT * Real.logb 2 (discSum γ
        ((ppSeq P M πr who s p.1).map fun x => (2 : ℝ) ^ (-(η * x))))) :=
      hT _ _ ⟨n, St, Ar, Ah, Γ, M, πr, who, s, p.1, hadm, hwho, hne, hplay, rfl, rfl⟩
    have hmap : ((ppSeq P M πr who s p.1).map fun x => (2 : ℝ) ^ (-(η * x))) =
        (s :: p.1).map fun s' => (2 : ℝ) ^ (-(η * P.val M πr who s')) := by
      simp only [ppSeq, List.map_map, Function.comp_def]
    rw [hmap] at hv
    rw [hv]
    exact lpBellman_two_rpow_logb hρ (hpos p.1)
  have hLval : L.val M πr who s = -(lamL * Real.logb 2
      ((valueLaw (M.restLaw πr M.joint s) fun rest => T.val M πr who s rest).sum
        fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) :=
    hL _ _ ⟨n, St, Ar, Ah, Γ, M, πr, who, s, hadm, hwho, hne, rfl, rfl⟩
  have hsum : ((valueLaw (M.restLaw πr M.joint s) fun rest => T.val M πr who s rest).sum
      fun x w => w * (2 : ℝ) ^ (-(ρ * x))) =
      (M.restLaw πr M.joint s).expect fun rest => (2 : ℝ) ^ (-(ρ * T.val M πr who s rest)) := by
    have h := FinDist.expect_toFinsupp ((M.restLaw πr M.joint s).map fun rest =>
      T.val M πr who s rest) fun x => (2 : ℝ) ^ (-(ρ * x))
    rw [FinDist.expect_map] at h
    exact h
  have hE : ((M.restLaw πr M.joint s).expect fun rest =>
      (2 : ℝ) ^ (-(ρ * T.val M πr who s rest))) =
      (M.restLaw πr M.joint s).expect fun rest =>
        discSum γ ((s :: rest).map fun s' => (2 : ℝ) ^ (-(η * P.val M πr who s'))) :=
    FinDist.expect_congr _ _ _ hTval
  rw [hsum, hE] at hLval
  rw [hLval]
  exact lpBellman_two_rpow_logb hκ
    (lpBellman_expect_pos (trajRestLaw_isProb hM hadm.2 hM.joint_joint s) hpos)

/-- **The Bellman equation of long-term power for the exponent `1`, in the positive form**: the
EMPO paper's recursion (7) for `2^(−κ L)`, on the paper's scale (`lamT = lamL = ρ = κ = 1`) and
on rescaled scales (ruling 70; `lamT = lamL = 1/η`, `ρ = κ = η`).

* `𝒟`, `P`, `T`, `L`, `lamT`, `lamL`, `γ`, `η`, `ρ`, `κ`, `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `πr`,
  `who`: as in `lpBellman_two_rpow_eq` (implicit)
* `h𝒟`: `𝒟` is a part of the Round domain
* `hγ`: `0 ≤ γ`
* `hρ`: `ρ * lamT = 1`
* `hκ`: `κ * lamL = 1`
* `hT`: `T = −lamT · ld ∑_u γ^u 2^(−η P(s_u))` on realised pairs
* `hL`: `L = −lamL · ld E 2^(−ρ T)` on realised pairs
* `hadm`: `(M, πr)` is admissible
* `hwho`: `who` has no repetitions
* `hne`: `who` is not empty
* `s`: the state

The result is `2^(−κ L(s)) = 2^(−η P(s)) + 1[s not terminal] γ E_{s'} 2^(−κ L(s'))`, the next
state `s'` drawn from `M.stepLaw πr M.joint s`. -/
theorem lpBellman_paper_form (h𝒟 : SubDomain 𝒟 (roundDomain ℝ)) (hγ : 0 ≤ γ)
    (hρ : ρ * lamT = 1) (hκ : κ * lamL = 1)
    (hT : TPOfSeq P T 𝒟 fun xs =>
      -(lamT * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))))
    (hL : LPOfLaw T L 𝒟 fun ℓ =>
      -(lamL * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))))
    (hadm : Adm 𝒟 M πr) (hwho : who.Nodup) (hne : who ≠ []) (s : St) :
    (2 : ℝ) ^ (-(κ * L.val M πr who s)) =
      (2 : ℝ) ^ (-(η * P.val M πr who s)) + (if M.terminal s then 0 else
        γ * (M.stepLaw πr M.joint s).expect fun s' =>
          (2 : ℝ) ^ (-(κ * L.val M πr who s'))) := by
  have hM : M.WF := h𝒟 M hadm.1
  have hW := fun s' => lpBellman_two_rpow_eq h𝒟 hγ hρ hκ hT hL hadm hwho hne s'
  simp only [hW]
  exact lpBellman_restLaw hM hadm.2 hM.joint_joint γ
    (fun s' => (2 : ℝ) ^ (-(η * P.val M πr who s'))) s

/-- **The Bellman equation of long-term power for the exponent `1`, with the paper's signs**
(equation (7) of the EMPO paper): the negative of `lpBellman_paper_form`.

* `𝒟`, `P`, `T`, `L`, `lamT`, `lamL`, `γ`, `η`, `ρ`, `κ`, `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `πr`,
  `who`: as in `lpBellman_two_rpow_eq` (implicit)
* `h𝒟`: `𝒟` is a part of the Round domain
* `hγ`: `0 ≤ γ`
* `hρ`: `ρ * lamT = 1`
* `hκ`: `κ * lamL = 1`
* `hT`: `T = −lamT · ld ∑_u γ^u 2^(−η P(s_u))` on realised pairs
* `hL`: `L = −lamL · ld E 2^(−ρ T)` on realised pairs
* `hadm`: `(M, πr)` is admissible
* `hwho`: `who` has no repetitions
* `hne`: `who` is not empty
* `s`: the state

The result is `−2^(−κ L(s)) = −2^(−η P(s)) + 1[s not terminal] γ E_{s'} (−2^(−κ L(s')))`. -/
theorem lpBellman_paper_signed (h𝒟 : SubDomain 𝒟 (roundDomain ℝ)) (hγ : 0 ≤ γ)
    (hρ : ρ * lamT = 1) (hκ : κ * lamL = 1)
    (hT : TPOfSeq P T 𝒟 fun xs =>
      -(lamT * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))))
    (hL : LPOfLaw T L 𝒟 fun ℓ =>
      -(lamL * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))))
    (hadm : Adm 𝒟 M πr) (hwho : who.Nodup) (hne : who ≠ []) (s : St) :
    -((2 : ℝ) ^ (-(κ * L.val M πr who s))) =
      -((2 : ℝ) ^ (-(η * P.val M πr who s))) + (if M.terminal s then 0 else
        γ * (M.stepLaw πr M.joint s).expect fun s' =>
          -((2 : ℝ) ^ (-(κ * L.val M πr who s')))) := by
  have h := lpBellman_paper_form h𝒟 hγ hρ hκ hT hL hadm hwho hne s
  have hneg : ((M.stepLaw πr M.joint s).expect fun s' =>
      -((2 : ℝ) ^ (-(κ * L.val M πr who s')))) =
      -((M.stepLaw πr M.joint s).expect fun s' => (2 : ℝ) ^ (-(κ * L.val M πr who s'))) := by
    have h' := FinDist.expect_const_mul (M.stepLaw πr M.joint s)
      (fun s' => (2 : ℝ) ^ (-(κ * L.val M πr who s'))) (-1)
    simp only [neg_one_mul] at h'
    exact h'
  rw [hneg, h]
  split_ifs <;> ring

end PaperForm

end RoundModel

end SafeAgents
