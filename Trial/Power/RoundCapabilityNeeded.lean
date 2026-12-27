import Trial.Power.RoundCapability

/-!
# Each of the axioms on capability in rounds is needed

For each axiom of `RoundCapability.lean` this file has a capability that meets all others but not
this one. Some of them are given by a rule for one step.

* `recCap`: the capability that a rule `Φ` for one step gives: 1 in the goal, 0 at an end outside
  it, and else `Φ` of the law of the next capability. `StepRule` says what `Φ` has to meet so that
  (C2a) and (C3) hold.
* `reach_needed`, (C2a): the capability is 1 in the goal and 0 elsewhere.
* `goal_needed`, (C3): the capability is the chance to reach the goal, however late.
* `independence_needed`, (C6a): the capability is `(a + b)/2 − min(a, b)/8`, where `a` is the chance
  that the next state is in the goal and `b` is the mean of the next capability outside the goal
  (`mixedRule`).
* `fail_needed`, (CF): the capability is the square of the mean of `√C(s′)/2`.
* `risk_needed`, (CR): the capability is the mean of `min(2 C(s′)², C(s′))/2`.
* `delay_needed`, (CD): the last round before the goal costs the factor 1/2 and each earlier round
  the factor 1/4 (`lagCap`). `RoundCapabilityDelay.lean` shows which capabilities are left without
  (CD).

By `sureStep_iff_delays` the last two also show that (CDs) is needed.
-/

namespace SafeAgents

section Rec

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- The capability that a rule for one step gives, if at most a given number of rounds is counted: 1
in the goal, 0 at an end outside it, and else `Φ` of the law of the next capability.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `Φ`: the rule for one step: a number for each law of the next capability
* `M`: the model
* `π`: the robot's policy
* `h`: the human
* `g`: the goal

The result is a number for each number of rounds and each state. With no round left it is 1 in the
goal and 0 elsewhere. -/
noncomputable def recVal (Φ : Meas ℝ ℝ → ℝ) (M : RoundModel n St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar)
    (h : Fin n) (g : Γ) : ℕ → St → ℝ
  | 0, s => if M.target g s then 1 else 0
  | k + 1, s => if M.target g s then 1 else if M.terminal s then 0 else
      Φ (valueLaw (M.stepLaw π (M.cond h g) s) (recVal Φ M π h g k))

/-- **The capability that a rule for one step gives**: 1 in the goal, 0 at an end outside it, and
else `Φ` of the law of the next capability (`recCap_step`).

* `Φ`: the rule for one step: a number for each law of the next capability

The result is a capability on the models in rounds. -/
noncomputable def recCap (Φ : Meas ℝ ℝ → ℝ) : RoundGACObject ℝ :=
  ⟨fun M π h g s => recVal Φ M π h g (M.rank s) s⟩

/-- The law of a number depends only on its values at the points that have a chance.

* `α`: the points (implicit)
* `d`: the law of the point (implicit)
* `v`, `v'`, `hv`: two numbers for each point, equal where there is a chance

The result is the equation. -/
theorem valueLaw_congr {α : Type} {d : FinDist ℝ α} {v v' : α → ℝ}
    (hv : ∀ a, d.Charges a → v a = v' a) : valueLaw d v = valueLaw d v' := by
  rw [valueLaw, valueLaw, FinDist.toFinsupp_map, FinDist.toFinsupp_map]
  exact Finsupp.mapDomain_congr fun a ha => hv a (FinDist.charges_of_mem_support ha)

variable {Φ : Meas ℝ ℝ → ℝ} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} {h : Fin n}
  {g : Γ}

/-- In the goal the number is 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `Φ`: the rule for one step (implicit)
* `M`, `π`, `h`, `g`: the model, the robot's policy, the human and the goal
* `s`, `hs`: the state, which is in the goal
* `k`: the number of rounds that are counted

The result is the equation. -/
theorem recVal_target {s : St} (hs : M.target g s = true) (k : ℕ) : recVal Φ M π h g k s = 1 := by
  cases k <;> simp [recVal, hs]

/-- At an end outside the goal the number is 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `Φ`: the rule for one step (implicit)
* `M`, `π`, `h`, `g`: the model, the robot's policy, the human and the goal
* `s`, `hs`, `ht`: the state, an end outside the goal
* `k`: the number of rounds that are counted

The result is the equation. -/
theorem recVal_terminal {s : St} (hs : M.target g s = false) (ht : M.terminal s = true) (k : ℕ) :
    recVal Φ M π h g k s = 0 := by
  cases k <;> simp [recVal, hs, ht]

/-- At a state that is not an end at least one round is left, and one less at each possible next
state.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `M`, `π`, `hM`: the model and the robot's policy, an admissible pair
* `h`, `g`, `hg`: the human and one of their goals
* `s`, `ht`: the state, which is not an end

The result: there is such a number of rounds. -/
theorem rank_succ (hM : Adm (roundDomain ℝ) M π) (hg : g ∈ M.goals h) {s : St}
    (ht : M.terminal s = false) : ∃ r, M.rank s = r + 1 ∧
      ∀ y, (M.stepLaw π (M.cond h g) s).Charges y → M.rank y ≤ r := by
  have hP := RoundModel.stepLaw_isProb hM.1 hM.2 (hM.1.cond_joint h g hg) ht
  obtain ⟨y, hy⟩ := FinDist.exists_charges_of_isProb hP
  have hlt := fun y hy => RoundModel.stepLaw_rank_lt (y := y) hM.1 hM.2
    (hM.1.cond_joint h g hg) ht hy
  have h0 := hlt y hy
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (n := M.rank s) (by omega)
  exact ⟨r, hr, fun y hy => by have := hlt y hy; omega⟩

/-- To count more rounds than are left changes nothing.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `Φ`: the rule for one step (implicit)
* `M`, `π`, `hM`: the model and the robot's policy, an admissible pair
* `h`, `g`, `hg`: the human and one of their goals
* `k`: the number of rounds that are counted
* `s`: the state

The result is the equation, if at most `k` rounds are left at `s`. -/
theorem recVal_eq (hM : Adm (roundDomain ℝ) M π) (hg : g ∈ M.goals h) :
    ∀ k s, M.rank s ≤ k → recVal Φ M π h g k s = recVal Φ M π h g (M.rank s) s := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hs
  cases hta : M.target g s
  · cases hte : M.terminal s
    · obtain ⟨r, hr, hy⟩ := rank_succ hM hg hte
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) (by omega)
      rw [hr]
      simp only [recVal, hta, hte, Bool.false_eq_true, ite_false]
      refine congrArg Φ (valueLaw_congr fun y hc => ?_)
      have := hy y hc
      rw [ih k' (by omega) y (by omega), ih r (by omega) y this]
    · rw [recVal_terminal hta hte, recVal_terminal hta hte]
  · rw [recVal_target hta, recVal_target hta]

/-- In the goal the capability is 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `Φ`: the rule for one step (implicit)
* `M`, `π`, `h`, `g`: the model, the robot's policy, the human and the goal
* `s`, `hs`: the state, which is in the goal

The result is the equation. -/
theorem recCap_target {s : St} (hs : M.target g s = true) : (recCap Φ).val M π h g s = 1 :=
  recVal_target hs _

/-- At an end outside the goal the capability is 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `Φ`: the rule for one step (implicit)
* `M`, `π`, `h`, `g`: the model, the robot's policy, the human and the goal
* `s`, `hs`, `ht`: the state, an end outside the goal

The result is the equation. -/
theorem recCap_terminal {s : St} (hs : M.target g s = false) (ht : M.terminal s = true) :
    (recCap Φ).val M π h g s = 0 :=
  recVal_terminal hs ht _

/-- **Elsewhere the capability is `Φ` of the law of the next capability.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `Φ`: the rule for one step (implicit)
* `M`, `π`, `hM`: the model and the robot's policy, an admissible pair
* `h`, `g`, `hg`: the human and one of their goals
* `s`, `hs`, `ht`: the state, outside the goal and not an end

The result is the equation. -/
theorem recCap_step (hM : Adm (roundDomain ℝ) M π) (hg : g ∈ M.goals h) {s : St}
    (hs : M.target g s = false) (ht : M.terminal s = false) :
    (recCap Φ).val M π h g s =
      Φ (valueLaw (M.stepLaw π (M.cond h g) s) ((recCap Φ).val M π h g)) := by
  obtain ⟨r, hr, hy⟩ := rank_succ hM hg ht
  change recVal Φ M π h g (M.rank s) s = _
  rw [hr]
  simp only [recVal, hs, ht, Bool.false_eq_true, ite_false]
  exact congrArg Φ (valueLaw_congr fun y hc => recVal_eq hM hg r y (hy y hc))

end Rec

/-- What a rule for one step has to meet: for each law on the numbers between 0 and 1 it gives a
number that is not negative and below 1, and 0 only if the next capability is 0 for sure.

* `Φ`: the rule for one step

The result is that proposition. -/
def StepRule (Φ : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ ℓ : Meas ℝ ℝ, Meas.IsProb ℓ → (∀ v ∈ ℓ.support, 0 ≤ v ∧ v ≤ 1) →
    0 ≤ Φ ℓ ∧ Φ ℓ < 1 ∧ (Φ ℓ = 0 ↔ ∀ v ∈ ℓ.support, v = 0)

section Rule

variable {Φ : Meas ℝ ℝ → ℝ}

/-- The capability lies between 0 and 1, and it is 0 exactly where the EMPO paper's capability is 0.

* `Φ`, `hΦ`: the rule for one step
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `M`, `π`, `hM`: the model and the robot's policy, an admissible pair
* `h`, `g`, `hg`: the human and one of their goals
* `s`: the state

The result is the conjunction, by induction over the number of rounds that are left. -/
theorem StepRule.mem (hΦ : StepRule Φ) {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {π : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M π) {h : Fin n} {g : Γ}
    (hg : g ∈ M.goals h) (s : St) :
    (0 ≤ (recCap Φ).val M π h g s ∧ (recCap Φ).val M π h g s ≤ 1) ∧
      ((recCap Φ).val M π h g s = 0 ↔ (paperC (1 / 2)).val M π h g s = 0) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  suffices H : ∀ k s, M.rank s = k →
      (0 ≤ (recCap Φ).val M π h g s ∧ (recCap Φ).val M π h g s ≤ 1) ∧
        ((recCap Φ).val M π h g s = 0 ↔ (paperC (1 / 2)).val M π h g s = 0) from H _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk
  cases hta : M.target g s
  · cases hte : M.terminal s
    · have hP := RoundModel.stepLaw_isProb hM.1 hM.2 (hM.1.cond_joint h g hg) hte
      have hnext := fun y (hy : (M.stepLaw π (M.cond h g) s).Charges y) =>
        ih _ (hk ▸ RoundModel.stepLaw_rank_lt hM.1 hM.2 (hM.1.cond_joint h g hg) hte hy) y rfl
      have hs := hΦ (valueLaw (M.stepLaw π (M.cond h g) s) ((recCap Φ).val M π h g))
        (valueLaw_isProb hM hg hte _) (fun v hv => by
          obtain ⟨y, hy, rfl⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hv)
          exact (hnext y hy).1)
      rw [recCap_step hM hg hta hte]
      refine ⟨⟨hs.1, hs.2.1.le⟩, hs.2.2.trans ?_⟩
      rw [paperC_step hM hg hte hta, mul_eq_zero_iff_left hhalf.ne',
        FinDist.expect_eq_zero_iff hP.1 fun a => paperC_nonneg hM hg hhalf.le a]
      constructor
      · intro H p hp hp0
        refine (hnext p.1 ⟨p.2, hp, hp0⟩).2.1 (H _
          ((FinDist.mem_support_toFinsupp_iff _ (hP.map _).1 _).2
            (FinDist.charges_map_iff.2 ⟨p.1, ⟨p.2, hp, hp0⟩, rfl⟩)))
      · intro H v hv
        obtain ⟨y, ⟨w, hw, hw0⟩, rfl⟩ :=
          FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hv)
        exact (hnext y ⟨w, hw, hw0⟩).2.2 (H (y, w) hw hw0)
    · rw [recCap_terminal hta hte, paperC_terminal hte hta]
      exact ⟨⟨le_rfl, zero_le_one⟩, Iff.rfl⟩
  · rw [recCap_target hta, paperC_target hM hg hta]
    exact ⟨⟨zero_le_one, le_rfl⟩, Iff.rfl⟩

/-- What a step of this capability looks like.

* `Φ`, `hΦ`: the rule for one step
* `ℓ`, `c`, `hc`: the law of the next capability and the capability, in some model

The result: `c = Φ ℓ`, and `ℓ` is a law on the numbers between 0 and 1. -/
theorem StepRule.gacStep (hΦ : StepRule Φ) {ℓ : Meas ℝ ℝ} {c : ℝ}
    (hc : GACStep (recCap Φ) (roundDomain ℝ) ℓ c) :
    c = Φ ℓ ∧ Meas.IsProb ℓ ∧ ∀ v ∈ ℓ.support, 0 ≤ v ∧ v ≤ 1 := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, rfl, rfl⟩ := hc
  refine ⟨recCap_step hM hg hta hte, valueLaw_isProb hM hg hte _, fun v hv => ?_⟩
  obtain ⟨y, -, rfl⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hv)
  exact (hΦ.mem hM hg y).1

/-- The capability is 0 exactly if the goal cannot be reached.

* `Φ`, `hΦ`: the rule for one step

The result is the axiom. -/
theorem StepRule.axiomC2a (hΦ : StepRule Φ) : AxiomC2a (recCap Φ) (roundDomain ℝ) :=
  fun M π h g s hM hg => (hΦ.mem hM hg s).2.trans
    (paperC_axiomC2a (by norm_num : (0 : ℝ) < 1 / 2) M π h g s hM hg)

/-- The capability is 1 in the goal and below 1 elsewhere.

* `Φ`, `hΦ`: the rule for one step

The result is the axiom. -/
theorem StepRule.axiomC3 (hΦ : StepRule Φ) : AxiomC3 (recCap Φ) (roundDomain ℝ) := by
  intro n St Ar Ah Γ M π h g s hM hg
  refine ⟨fun hta => recCap_target hta, fun hta => ?_⟩
  cases hte : M.terminal s
  · exact ((hΦ.gacStep ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, rfl, rfl⟩).1).trans_lt
      (hΦ _ (valueLaw_isProb hM hg hte _) (hΦ.gacStep
        ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, rfl, rfl⟩).2.2).2.1
  · rw [recCap_terminal hta hte]
    exact zero_lt_one

end Rule

/-- The mean over a single weight.

* `x`: the point
* `p`: its weight
* `ψ`: the function

The result is `p · ψ x`. -/
theorem Meas.expect_single' (x p : ℝ) (ψ : ℝ → ℝ) :
    Meas.expect (Finsupp.single x p : Meas ℝ ℝ) ψ = p * ψ x := by
  simp [Meas.expect, Finsupp.sum_single_index]

section Mean

/-- A function of the next capability with values from 0 on and below 1 that is 0 only at 0.

* `ψ`: the function

The result is that proposition. -/
def SmallWorth (ψ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ ψ x ∧ ψ x < 1 ∧ (ψ x = 0 ↔ x = 0)

variable {ψ F : ℝ → ℝ}

/-- The same holds for its mean.

* `ψ`, `hψ`: the function
* `ℓ`, `hℓ`, `hs`: a law on the numbers between 0 and 1

The result: the mean is not negative and below 1, and it is 0 only if the number is 0 for sure. -/
theorem SmallWorth.expect (hψ : SmallWorth ψ) {ℓ : Meas ℝ ℝ} (hℓ : Meas.IsProb ℓ)
    (hs : ∀ v ∈ ℓ.support, 0 ≤ v ∧ v ≤ 1) :
    0 ≤ Meas.expect ℓ ψ ∧ Meas.expect ℓ ψ < 1 ∧
      (Meas.expect ℓ ψ = 0 ↔ ∀ v ∈ ℓ.support, v = 0) := by
  have hw := (Meas.nonNeg_iff ℓ).1 hℓ.1
  have e : Meas.expect ℓ ψ = ∑ v ∈ ℓ.support, ℓ v * ψ v := rfl
  have hn : ∀ v ∈ ℓ.support, 0 ≤ ℓ v * ψ v := fun v hv =>
    mul_nonneg (hw v) (hψ v (hs v hv).1 (hs v hv).2).1
  rw [e]
  refine ⟨Finset.sum_nonneg hn, ?_, ?_⟩
  · have h1 : ∑ v ∈ ℓ.support, ℓ v = 1 := hℓ.2
    have hne : ℓ.support.Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty.1 hcon, Finset.sum_empty] at h1
      exact zero_ne_one h1
    calc ∑ v ∈ ℓ.support, ℓ v * ψ v < ∑ v ∈ ℓ.support, ℓ v * 1 :=
          Finset.sum_lt_sum_of_nonempty hne fun v hv =>
            mul_lt_mul_of_pos_left (hψ v (hs v hv).1 (hs v hv).2).2.1
              (lt_of_le_of_ne (hw v) (Finsupp.mem_support_iff.1 hv).symm)
      _ = 1 := by simp only [mul_one, h1]
  · rw [Finset.sum_eq_zero_iff_of_nonneg hn]
    refine forall₂_congr fun v hv => ?_
    rw [mul_eq_zero_iff_left (Finsupp.mem_support_iff.1 hv)]
    exact (hψ v (hs v hv).1 (hs v hv).2).2.2

/-- A growing function of such a mean is a rule for one step.

* `ψ`, `hψ`: the function whose mean is taken
* `F`, `hF0`, `hF`, `hF1`: the outer function: 0 at 0, strictly growing, and at most 1 at 1

The result is `StepRule`. -/
theorem SmallWorth.stepRule (hψ : SmallWorth ψ) (hF0 : F 0 = 0)
    (hF : StrictMonoOn F (Set.Ici 0)) (hF1 : F 1 ≤ 1) :
    StepRule fun ℓ => F (Meas.expect ℓ ψ) := by
  intro ℓ hℓ hs
  obtain ⟨h0, h1, h2⟩ := hψ.expect hℓ hs
  refine ⟨?_, ?_, ?_⟩
  · rw [← hF0]
    exact hF.monotoneOn Set.self_mem_Ici h0 h0
  · exact (hF h0 (zero_le_one : (0 : ℝ) ≤ 1) h1).trans_le hF1
  · have h := hF.injOn.eq_iff h0 (Set.self_mem_Ici (a := (0 : ℝ)))
    rw [hF0] at h
    exact h.trans h2

/-- A growing function of a mean meets (C6a).

* `ψ`, `hψ`: the function whose mean is taken
* `F`, `hF0`, `hF`, `hF1`: the outer function: 0 at 0, strictly growing, and at most 1 at 1

The result is the axiom. -/
theorem SmallWorth.axiomC6a (hψ : SmallWorth ψ) (hF0 : F 0 = 0)
    (hF : StrictMonoOn F (Set.Ici 0)) (hF1 : F 1 ≤ 1) :
    AxiomC6a (recCap fun ℓ => F (Meas.expect ℓ ψ)) (roundDomain ℝ) := by
  have hΦ := hψ.stepRule hF0 hF hF1
  have key : ∀ {ℓ ℓ' : Meas ℝ ℝ} {c c' : ℝ},
      GACStep (recCap fun ℓ => F (Meas.expect ℓ ψ)) (roundDomain ℝ) ℓ c →
      GACStep (recCap fun ℓ => F (Meas.expect ℓ ψ)) (roundDomain ℝ) ℓ' c' →
      (c < c' ↔ Meas.expect ℓ ψ < Meas.expect ℓ' ψ) := fun h h' => by
    obtain ⟨e, hp, hs⟩ := hΦ.gacStep h
    obtain ⟨e', hp', hs'⟩ := hΦ.gacStep h'
    rw [e, e']
    exact hF.lt_iff_lt (hψ.expect hp hs).1 (hψ.expect hp' hs').1
  intro μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' _ h₁ h₂ h₁' h₂'
  rw [key h₁ h₂, key h₁' h₂']
  simp only [Meas.expect_add, add_lt_add_iff_right]

end Mean

/-- The capability meets (CF) if its rule does.

* `Φ`, `hΦ`: the rule for one step
* `hh`: the rule gives `p` times as much for a law that is mixed with failure

The result is the axiom. -/
theorem StepRule.axiomCF {Φ : Meas ℝ ℝ → ℝ} (hΦ : StepRule Φ)
    (hh : ∀ (ℓ : Meas ℝ ℝ) (p : ℝ), 0 ≤ p → p ≤ 1 →
      Φ (p • ℓ + Finsupp.single 0 (1 - p)) = p * Φ ℓ) :
    AxiomCF (recCap Φ) (roundDomain ℝ) := by
  intro ℓ p c c' hp0 hp1 hc hc'
  rw [(hΦ.gacStep hc).1, (hΦ.gacStep hc').1, hh ℓ p hp0 hp1]

/-- Each law that fits is realised, and the capability there is `Φ ℓ`.

* `Φ`, `hΦ`: the rule for one step
* `hF`: the capability meets (CF)
* `ℓ`, `hℓ`, `hm`: the law; it fits, and its weights add up to 1

The result is `GACStep`. -/
theorem StepRule.exists_step {Φ : Meas ℝ ℝ → ℝ} (hΦ : StepRule Φ)
    (hF : AxiomCF (recCap Φ) (roundDomain ℝ)) {ℓ : Meas ℝ ℝ} (hℓ : Fits (recCap Φ) ℓ)
    (hm : Meas.mass ℓ = 1) : GACStep (recCap Φ) (roundDomain ℝ) ℓ (Φ ℓ) := by
  have h := RoundCap.step ⟨hΦ.axiomC2a, hΦ.axiomC3, hF⟩ hℓ hm
  rwa [(hΦ.gacStep h).1] at h

/-- **(C2a) is needed**: the capability that is 1 in the goal and 0 elsewhere meets all other
axioms.

The result: there is such a capability. -/
theorem reach_needed : ∃ C : RoundGACObject ℝ, ¬ AxiomC2a C (roundDomain ℝ) ∧
    AxiomC3 C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧ AxiomCF C (roundDomain ℝ) ∧
    AxiomCR C (roundDomain ℝ) ∧ AxiomCD C (roundDomain ℝ) ∧ AxiomCDs C (roundDomain ℝ) := by
  have h3 : AxiomC3 (paperC 0) (roundDomain ℝ) := paperC_axiomC3 le_rfl zero_lt_one
  have hF := paperC_axiomCF (γ := 0) le_rfl zero_le_one
  refine ⟨paperC 0, fun h2 => ?_, h3, ?_, hF, paperC_axiomCR le_rfl zero_le_one,
    paperC_axiomCD le_rfl zero_le_one, paperC_axiomCDs le_rfl zero_le_one⟩
  · have H : RoundCap (paperC 0) := ⟨h2, h3, hF⟩
    refine H.gap_ne_zero ?_
    have h := (paperC_gacStep (γ := 0) le_rfl zero_le_one
      (gacCurve_gacStep h2 h3 zero_le_one le_rfl)).1
    rwa [zero_mul] at h
  · intro μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' _ h₁ h₂ h₁' h₂'
    have hz : ∀ {ℓ : Meas ℝ ℝ} {c : ℝ}, GACStep (paperC 0) (roundDomain ℝ) ℓ c → c = 0 :=
      fun h => by rw [(paperC_gacStep le_rfl zero_le_one h).1, zero_mul]
    rw [hz h₁, hz h₂, hz h₁', hz h₂']

/-- **(C3) is needed**: the chance to reach the goal, however late, meets all other axioms.

The result: there is such a capability. -/
theorem goal_needed : ∃ C : RoundGACObject ℝ, AxiomC2a C (roundDomain ℝ) ∧
    ¬ AxiomC3 C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧ AxiomCF C (roundDomain ℝ) ∧
    AxiomCR C (roundDomain ℝ) ∧ AxiomCD C (roundDomain ℝ) ∧ AxiomCDs C (roundDomain ℝ) := by
  have h2 : AxiomC2a (paperC 1) (roundDomain ℝ) := paperC_axiomC2a zero_lt_one
  refine ⟨paperC 1, h2, fun h3 => ?_, paperC_axiomC6a zero_lt_one le_rfl,
    paperC_axiomCF zero_le_one le_rfl, paperC_axiomCR zero_le_one le_rfl,
    paperC_axiomCD zero_le_one le_rfl, paperC_axiomCDs zero_le_one le_rfl⟩
  have h := gacCurve_gacStep h2 h3 zero_le_one le_rfl
  rw [show successLaw 1 = Finsupp.single (1 : ℝ) (1 : ℝ) by simp [successLaw]] at h
  have e := paperC_sure zero_le_one le_rfl h
  have := gacCurve_lt_one h3 zero_le_one le_rfl
  rw [e] at this
  norm_num at this

/-- **(CF) is needed**: the square of the mean of `√C(s′)/2` meets all other axioms.

The result: there is such a capability. -/
theorem fail_needed : ∃ C : RoundGACObject ℝ, AxiomC2a C (roundDomain ℝ) ∧
    AxiomC3 C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧ ¬ AxiomCF C (roundDomain ℝ) ∧
    AxiomCR C (roundDomain ℝ) ∧ AxiomCD C (roundDomain ℝ) ∧ AxiomCDs C (roundDomain ℝ) := by
  set ψ : ℝ → ℝ := fun x => √x / 2 with hψd
  have hψ : SmallWorth ψ := fun x h0 h1 => by
    have hs : √x ≤ 1 := Real.sqrt_le_one.2 h1
    refine ⟨by positivity, by rw [hψd]; linarith, ?_⟩
    rw [hψd]
    constructor
    · intro h
      have : √x = 0 := by linarith
      exact (Real.sqrt_eq_zero h0).1 this
    · rintro rfl
      simp
  have hF : StrictMonoOn (fun u : ℝ => u ^ 2) (Set.Ici 0) :=
    fun a ha b _ hab => pow_lt_pow_left₀ hab ha two_ne_zero
  have hΦ := hψ.stepRule (F := fun u => u ^ 2) (by norm_num) hF (by norm_num)
  have hmix : ∀ {x p c : ℝ}, 0 ≤ x → GACStep (recCap fun ℓ => (fun u : ℝ => u ^ 2)
      (Meas.expect ℓ ψ)) (roundDomain ℝ) (Finsupp.single x p + Finsupp.single 0 (1 - p)) c →
      c = p ^ 2 * x / 4 := fun {x p c} hx hc => by
    rw [(hΦ.gacStep hc).1]
    simp only [Meas.expect_add, Meas.expect_single', hψd, Real.sqrt_zero]
    have := Real.sq_sqrt hx
    linear_combination p ^ 2 / 4 * this
  have hsure : ∀ {x c : ℝ}, 0 ≤ x → GACStep (recCap fun ℓ => (fun u : ℝ => u ^ 2)
      (Meas.expect ℓ ψ)) (roundDomain ℝ) (Finsupp.single x 1) c → c = x / 4 :=
    fun {x c} hx hc => by
      have h := hmix (p := 1) (c := c) hx (by simpa using hc)
      rw [h]
      ring
  have hpt : ∀ {x p c : ℝ}, 0 < p → GACStep (recCap fun ℓ => (fun u : ℝ => u ^ 2)
      (Meas.expect ℓ ψ)) (roundDomain ℝ) (Finsupp.single x p) c → 0 ≤ x := fun {x p c} hp hc =>
    ((hΦ.gacStep hc).2.2 x (by
      rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact hp.ne')).1
  refine ⟨recCap fun ℓ => (fun u : ℝ => u ^ 2) (Meas.expect ℓ ψ), hΦ.axiomC2a, hΦ.axiomC3,
    hψ.axiomC6a (by norm_num) hF (by norm_num), fun h => ?_, ?_, ?_, ⟨1 / 4, ?_⟩⟩
  · have h1 := gacCurve_gacStep hΦ.axiomC2a hΦ.axiomC3 zero_le_one le_rfl
    have h2 := gacCurve_gacStep hΦ.axiomC2a hΦ.axiomC3 (q := 1 / 2) (by norm_num) (by norm_num)
    have e := h _ (1 / 2) _ _ (by norm_num) (by norm_num) h1 (by
      rw [show (1 / 2 : ℝ) • successLaw 1 + Finsupp.single (0 : ℝ) (1 - 1 / 2 : ℝ) =
        successLaw (1 / 2) by simp [successLaw]]
      exact h2)
    rw [hmix zero_le_one h2, hmix zero_le_one h1] at e
    norm_num at e
  · intro x p y z c c' hp0 hp1 hy hc hz hc'
    have hx := hpt one_pos hz
    rw [hsure (hpt one_pos hc) hc, hmix hx hy, hmix (by rw [hsure hx hz]; positivity) hc',
      hsure hx hz]
    ring
  · intro a b ha hb
    rw [hsure (hpt one_pos hb) hb, hsure zero_le_one ha]
    norm_num
  · intro x c hc
    rw [hsure (hpt one_pos hc) hc]
    ring

/-- The mean of such a function is a rule for one step, and the capability meets (C6a) and (CF).

* `ψ`, `hψ`: the function

The result is the conjunction. -/
theorem SmallWorth.linear {ψ : ℝ → ℝ} (hψ : SmallWorth ψ) :
    StepRule (fun ℓ => Meas.expect ℓ ψ) ∧
      AxiomC6a (recCap fun ℓ => Meas.expect ℓ ψ) (roundDomain ℝ) ∧
      AxiomCF (recCap fun ℓ => Meas.expect ℓ ψ) (roundDomain ℝ) := by
  have hF : StrictMonoOn (id : ℝ → ℝ) (Set.Ici 0) := strictMonoOn_id
  have hΦ := hψ.stepRule (F := id) rfl hF le_rfl
  refine ⟨hΦ, hψ.axiomC6a (F := id) rfl hF le_rfl, StepRule.axiomCF hΦ fun ℓ p _ _ => ?_⟩
  have h0 : ψ 0 = 0 := (hψ 0 le_rfl zero_le_one).2.2.2 rfl
  simp only [Meas.expect_add, Meas.expect_smul, Meas.expect_single', h0, mul_zero, add_zero,
    smul_eq_mul]

section Lag

/-- What a sure step before a state with the capability `x` is worth if the round before the goal
costs the factor `γ` and each earlier round the factor `β`: `γ` if `x = 1`, that is if the state is
in the goal, and else `β x`.

* `γ`: the factor of the round before the goal
* `β`: the factor of each earlier round
* `x`: the capability after the step

The result is a number. -/
noncomputable def lagWorth (γ β x : ℝ) : ℝ := if x = 1 then γ else β * x

/-- One step before the goal it is `γ`.

* `γ`, `β`: the two factors

The result is the equation. -/
theorem lagWorth_one (γ β : ℝ) : lagWorth γ β 1 = γ := ite_eq_left rfl

/-- Outside the goal it is `β` times the capability.

* `γ`, `β`: the two factors
* `x`, `hx`: the capability after the step; it is not 1

The result is the equation. -/
theorem lagWorth_of_ne (γ β : ℝ) {x : ℝ} (hx : x ≠ 1) : lagWorth γ β x = β * x := ite_eq_right hx

/-- **Capability with two factors for delay**: 1 in the goal, 0 at an end outside it, and else `γ`
times the chance that the next state is in the goal plus `β` times the mean of the next capability
outside the goal. A goal that is reached for sure after `k` rounds has the capability `γ β^(k − 1)`.

* `γ`: the factor of the round before the goal
* `β`: the factor of each earlier round

The result is the capability. For `β = γ` it is `C(s) = γ E C(s′)`. -/
noncomputable def lagCap (γ β : ℝ) : RoundGACObject ℝ :=
  recCap fun ℓ => Meas.expect ℓ (lagWorth γ β)

variable {γ β : ℝ}

/-- The worth of a sure step is a function that rules for one step can use.

* `γ`, `h0`, `h1`: what the round before the goal costs: a factor between 0 and 1
* `β`, `hb`, `hb1`: what each earlier round costs: a factor above 0 and at most 1

The result is `SmallWorth`. -/
theorem lagWorth_small (h0 : 0 < γ) (h1 : γ < 1) (hb : 0 < β) (hb1 : β ≤ 1) :
    SmallWorth (lagWorth γ β) := fun x x0 x1 => by
  by_cases hx : x = 1
  · rw [hx, lagWorth_one]
    exact ⟨h0.le, h1, by simp [h0.ne']⟩
  · rw [lagWorth_of_ne γ β hx]
    exact ⟨mul_nonneg hb.le x0, (mul_le_of_le_one_left x0 hb1).trans_lt (lt_of_le_of_ne x1 hx),
      mul_eq_zero_iff_left hb.ne'⟩

/-- The capability before a risk: with the chance `p` a state with the capability `x`, else failure.

* `γ`, `h0`, `h1`: what the round before the goal costs: a factor between 0 and 1
* `β`, `hb`, `hb1`: what each earlier round costs: a factor above 0 and at most 1
* `x`, `p`: the capability after the risk and the chance to get there
* `c`, `hc`: a capability that belongs to this law

The result is its value. -/
theorem lagCap_mix (h0 : 0 < γ) (h1 : γ < 1) (hb : 0 < β) (hb1 : β ≤ 1) {x p c : ℝ}
    (hc : GACStep (lagCap γ β) (roundDomain ℝ) (Finsupp.single x p + Finsupp.single 0 (1 - p)) c) :
    c = p * lagWorth γ β x := by
  rw [((lagWorth_small h0 h1 hb hb1).linear.1.gacStep hc).1]
  simp only [Meas.expect_add, Meas.expect_single', lagWorth_of_ne γ β zero_ne_one, mul_zero,
    add_zero]

/-- The capability before a sure step.

* `γ`, `h0`, `h1`: what the round before the goal costs: a factor between 0 and 1
* `β`, `hb`, `hb1`: what each earlier round costs: a factor above 0 and at most 1
* `x`: the capability after the step (implicit)
* `c`, `hc`: a capability that belongs to this law

The result is its value. -/
theorem lagCap_sure (h0 : 0 < γ) (h1 : γ < 1) (hb : 0 < β) (hb1 : β ≤ 1) {x c : ℝ}
    (hc : GACStep (lagCap γ β) (roundDomain ℝ) (Finsupp.single x 1) c) : c = lagWorth γ β x := by
  rw [((lagWorth_small h0 h1 hb hb1).linear.1.gacStep hc).1, Meas.expect_single', one_mul]

/-- A capability at a state outside the goal is below 1, by (C3).

* `C`, `h3`: the capability; it meets (C3)
* `ℓ`, `c`, `hc`: a law of the next capability and the capability that belongs to it

The result is the inequality. -/
theorem GACStep.lt_one {C : RoundGACObject ℝ} (h3 : AxiomC3 C (roundDomain ℝ)) {ℓ : Meas ℝ ℝ}
    {c : ℝ} (hc : GACStep C (roundDomain ℝ) ℓ c) : c < 1 := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, -, -, rfl⟩ := hc
  exact (h3 M π h g s hM hg).2 hta

/-- It makes no difference whether a risk comes before or after a sure step: (CR) holds.

* `γ`, `h0`, `h1`: what the round before the goal costs: a factor between 0 and 1
* `β`, `hb`, `hb1`: what each earlier round costs: a factor above 0 and at most 1

The result is the axiom. -/
theorem lagCap_axiomCR (h0 : 0 < γ) (h1 : γ < 1) (hb : 0 < β) (hb1 : β ≤ 1) :
    AxiomCR (lagCap γ β) (roundDomain ℝ) := by
  intro x p y z c c' _ _ hy hc hz hc'
  have h3 : AxiomC3 (lagCap γ β) (roundDomain ℝ) :=
    (lagWorth_small h0 h1 hb hb1).linear.1.axiomC3
  rw [lagCap_sure h0 h1 hb hb1 hc, lagCap_mix h0 h1 hb hb1 hc',
    lagWorth_of_ne γ β (GACStep.lt_one h3 hy).ne, lagWorth_of_ne γ β (GACStep.lt_one h3 hz).ne,
    lagCap_mix h0 h1 hb hb1 hy, lagCap_sure h0 h1 hb hb1 hz]
  ring

/-- **The second round of delay costs the same factor as the first only if the two factors are
equal.**

* `γ`, `h0`, `h1`: what the round before the goal costs: a factor between 0 and 1
* `β`, `hb`, `hb1`: what each earlier round costs: a factor above 0 and at most 1

The result: (CD) holds if and only if `β = γ`. -/
theorem lagCap_axiomCD_iff (h0 : 0 < γ) (h1 : γ < 1) (hb : 0 < β) (hb1 : β ≤ 1) :
    AxiomCD (lagCap γ β) (roundDomain ℝ) ↔ β = γ := by
  obtain ⟨hΦ, -, hF⟩ := (lagWorth_small h0 h1 hb hb1).linear
  constructor
  · intro h
    have H : RoundCap (lagCap γ β) := ⟨hΦ.axiomC2a, hΦ.axiomC3, hF⟩
    have s1 := H.step (Fits.single one_mem_stepValues zero_le_one) (Meas.mass_single' 1 1)
    have e1 := lagCap_sure h0 h1 hb hb1 s1
    rw [H.lawVal_one] at e1 s1
    have s2 := H.step (Fits.single gap_mem_stepValues zero_le_one) (Meas.mass_single' _ 1)
    have e2 := h _ _ s1 s2
    rw [lagCap_sure h0 h1 hb hb1 s2, e1, lagWorth_one, lagWorth_of_ne γ β h1.ne] at e2
    exact mul_right_cancel₀ h0.ne' e2
  · rintro rfl a b ha hb'
    rw [lagCap_sure h0 h1 hb hb1 hb', lagCap_sure h0 h1 hb hb1 ha, lagWorth_one,
      lagWorth_of_ne _ _ h1.ne]

end Lag

/-- **(CD) is needed**: if the last round before the goal costs the factor 1/2 and each earlier
round the factor 1/4, all axioms but (CD) hold.

The result: there is such a capability. -/
theorem delay_needed : ∃ C : RoundGACObject ℝ, AxiomC2a C (roundDomain ℝ) ∧
    AxiomC3 C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧ AxiomCF C (roundDomain ℝ) ∧
    AxiomCR C (roundDomain ℝ) ∧ ¬ AxiomCD C (roundDomain ℝ) := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hb : (0 : ℝ) < 1 / 4 := by norm_num
  have hb1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  obtain ⟨hΦ, h6, hF⟩ := (lagWorth_small h0 h1 hb hb1).linear
  exact ⟨lagCap (1 / 2) (1 / 4), hΦ.axiomC2a, hΦ.axiomC3, h6, hF, lagCap_axiomCR h0 h1 hb hb1,
    fun h => by
      have := (lagCap_axiomCD_iff h0 h1 hb hb1).1 h
      norm_num at this⟩

/-- **(CR) is needed**: the mean of `min(2 C(s′)², C(s′))/2` meets all axioms but (CR). Two sure
steps cost 1/4, but a sure step to a state with the capability 1/4 costs more than the factor 1/2.

The result: there is such a capability. -/
theorem risk_needed : ∃ C : RoundGACObject ℝ, AxiomC2a C (roundDomain ℝ) ∧
    AxiomC3 C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧ AxiomCF C (roundDomain ℝ) ∧
    ¬ AxiomCR C (roundDomain ℝ) ∧ AxiomCD C (roundDomain ℝ) := by
  set ψ : ℝ → ℝ := fun x => min (2 * x ^ 2) x / 2 with hψd
  have hψ : SmallWorth ψ := fun x h0 h1 => by
    rw [hψd]
    refine ⟨div_nonneg (le_min (by positivity) h0) zero_le_two, ?_, ?_⟩
    · have := min_le_right (2 * x ^ 2) x
      simp only
      linarith
    · constructor
      · intro h
        by_contra hx
        have hx0 : 0 < x := lt_of_le_of_ne h0 (Ne.symm hx)
        have : 0 < min (2 * x ^ 2) x := lt_min (by positivity) hx0
        simp only at h
        linarith
      · rintro rfl
        simp
  obtain ⟨hΦ, h6, hF⟩ := hψ.linear
  have hsure : ∀ {x c : ℝ}, GACStep (recCap fun ℓ => Meas.expect ℓ ψ) (roundDomain ℝ)
      (Finsupp.single x 1) c → c = ψ x := fun {x c} hc => by
    rw [(hΦ.gacStep hc).1]
    simp only [Meas.expect_single', one_mul]
  have hψ1 : ψ 1 = 1 / 2 := by rw [hψd]; norm_num
  have hψh : ψ (1 / 2) = 1 / 4 := by rw [hψd]; norm_num
  have hψq : ψ (1 / 4) = 1 / 16 := by rw [hψd]; norm_num
  have H : RoundCap (recCap fun ℓ => Meas.expect ℓ ψ) := ⟨hΦ.axiomC2a, hΦ.axiomC3, hF⟩
  have hγ : gacGap (recCap fun ℓ => Meas.expect ℓ ψ) = 1 / 2 := by
    have h1 := H.step (Fits.single one_mem_stepValues zero_le_one) (Meas.mass_single' 1 1)
    have e1 := hsure h1
    rwa [H.lawVal_one, hψ1] at e1
  refine ⟨recCap fun ℓ => Meas.expect ℓ ψ, hΦ.axiomC2a, hΦ.axiomC3, h6, hF, fun h => ?_, ?_⟩
  · have hh : (1 / 2 : ℝ) ∈ stepValues (recCap fun ℓ => Meas.expect ℓ ψ) :=
      Or.inr ⟨1, Set.right_mem_Icc.2 zero_le_one, by rw [hγ]; norm_num⟩
    have hq : (1 / 4 : ℝ) ∈ stepValues (recCap fun ℓ => Meas.expect ℓ ψ) :=
      Or.inr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by rw [hγ]; norm_num⟩
    have hst : ∀ {x : ℝ}, x ∈ stepValues (recCap fun ℓ => Meas.expect ℓ ψ) →
        GACStep (recCap fun ℓ => Meas.expect ℓ ψ) (roundDomain ℝ) (Finsupp.single x 1) (ψ x) :=
      fun {x} hx => by
        have h := H.step (Fits.single hx zero_le_one) (Meas.mass_single' x 1)
        rwa [hsure h] at h
    have hmix : ∀ {x : ℝ}, x ∈ stepValues (recCap fun ℓ => Meas.expect ℓ ψ) →
        GACStep (recCap fun ℓ => Meas.expect ℓ ψ) (roundDomain ℝ)
          (Finsupp.single x (1 / 2) + Finsupp.single 0 (1 - 1 / 2)) (1 / 2 * ψ x) :=
      fun {x} hx => by
        have h := H.step ((Fits.single hx (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
          (Fits.single zero_mem_stepValues (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)))
          (by rw [Meas.mass_add', Meas.mass_single', Meas.mass_single']; norm_num)
        rwa [H.scale_single hx (by norm_num) (by norm_num), hsure (H.step
          (Fits.single hx zero_le_one) (Meas.mass_single' x 1))] at h
    have a := hmix one_mem_stepValues
    rw [hψ1, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at a
    have b := hst one_mem_stepValues
    rw [hψ1] at b
    have := h 1 (1 / 2) _ _ _ _ (by norm_num) (by norm_num) a (hst hq) b (hmix hh)
    rw [hψq, hψh] at this
    norm_num at this
  · intro a b ha hb
    have ea := hsure ha
    rw [hψ1] at ea
    rw [ea] at hb ⊢
    rw [hsure hb, hψh]
    norm_num

section Mixed

open Classical in
/-- The rule `(a + b)/2 − min(a, b)/8`, where `a` is the chance that the next state is in the goal
and `b` is the mean of the next capability outside the goal.

* `ℓ`: the law of the next capability

The result is a number. -/
noncomputable def mixedRule (ℓ : Meas ℝ ℝ) : ℝ :=
  Meas.expect ℓ (fun x => x / 2) -
    min (Meas.expect ℓ fun x => if x = 1 then 1 else 0)
      (Meas.expect ℓ fun x => if x = 1 then 0 else x) / 8

/-- This is a rule for one step.

The result is `StepRule`. -/
theorem mixedRule_stepRule : StepRule mixedRule := by
  classical
  intro ℓ hℓ hs
  have hψ : SmallWorth fun x => x / 2 := fun x h0 h1 =>
    ⟨by positivity, by linarith, by constructor <;> intro h <;> linarith⟩
  obtain ⟨h0, h1, h2⟩ := hψ.expect hℓ hs
  have hw := (Meas.nonNeg_iff ℓ).1 hℓ.1
  set a := Meas.expect ℓ fun x => if x = 1 then (1 : ℝ) else 0 with ha
  set b := Meas.expect ℓ fun x => if x = 1 then (0 : ℝ) else x with hb
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun v _ => mul_nonneg (hw v) (by
    by_cases h : v = 1 <;> simp [h])
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun v hv => mul_nonneg (hw v) (by
    by_cases h : v = 1
    · simp [h]
    · simpa [h] using (hs v hv).1)
  have hab : a + b = 2 * Meas.expect ℓ fun x => x / 2 := by
    rw [ha, hb]
    simp only [Meas.expect, Finsupp.sum, smul_eq_mul]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rw [h]
      ring
    · ring
  have hm0 : 0 ≤ min a b := le_min ha0 hb0
  have hm1 : min a b ≤ Meas.expect ℓ fun x => x / 2 := by
    have h3 := min_le_left a b
    have h4 := min_le_right a b
    linarith
  unfold mixedRule
  rw [← ha, ← hb]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← h2]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- If the next capability is `x` with the chance `p` and 0 otherwise, the rule gives `p x/2`, as if
there were no second term.

* `x`, `hx`: the number
* `p`, `hp`: its chance

The result is the equation. -/
theorem mixedRule_mix {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    mixedRule (Finsupp.single x p + Finsupp.single 0 (1 - p)) = p * x / 2 := by
  unfold mixedRule
  simp only [Meas.expect_add, Meas.expect_single', zero_ne_one, ite_false, mul_zero, add_zero,
    zero_div]
  by_cases h : x = 1
  · rw [h]
    simp only [ite_true, mul_zero, mul_one, min_eq_right hp, zero_div, sub_zero]
    ring
  · simp only [h, ite_false, mul_zero]
    rw [min_eq_left (mul_nonneg hp hx)]
    ring

/-- The capability with this rule meets (CF).

The result is the axiom. -/
theorem mixedRule_axiomCF : AxiomCF (recCap mixedRule) (roundDomain ℝ) :=
  mixedRule_stepRule.axiomCF fun ℓ p hp _ => by
    unfold mixedRule
    simp only [Meas.expect_add, Meas.expect_smul, Meas.expect_single', zero_ne_one, ite_false,
      mul_zero, add_zero, zero_div, smul_eq_mul]
    rw [← mul_min_of_nonneg _ _ hp]
    ring

/-- **(C6a) is needed**: the capability with the rule `mixedRule` meets all other axioms. A sure
half chance of a state with the capability 1/2 is as good as a chance of 1/4 for the goal if the
rest is failure, but less good if the rest is the goal.

The result: there is such a capability. -/
theorem independence_needed : ∃ C : RoundGACObject ℝ, AxiomC2a C (roundDomain ℝ) ∧
    AxiomC3 C (roundDomain ℝ) ∧ ¬ AxiomC6a C (roundDomain ℝ) ∧ AxiomCF C (roundDomain ℝ) ∧
    AxiomCR C (roundDomain ℝ) ∧ AxiomCD C (roundDomain ℝ) ∧ AxiomCDs C (roundDomain ℝ) := by
  classical
  have hΦ := mixedRule_stepRule
  have hF := mixedRule_axiomCF
  have hsupp : ∀ {x c : ℝ}, GACStep (recCap mixedRule) (roundDomain ℝ) (Finsupp.single x 1) c →
      0 ≤ x := fun {x c} hc => ((hΦ.gacStep hc).2.2 x (by simp)).1
  have hsure : ∀ {x c : ℝ}, GACStep (recCap mixedRule) (roundDomain ℝ) (Finsupp.single x 1) c →
      c = x / 2 := fun {x c} hc => by
    have h := mixedRule_mix (hsupp hc) zero_le_one
    rw [sub_self, Finsupp.single_zero, add_zero, one_mul] at h
    rw [(hΦ.gacStep hc).1, h]
  have hmix : ∀ {x p c : ℝ}, 0 ≤ x → 0 ≤ p → GACStep (recCap mixedRule) (roundDomain ℝ)
      (Finsupp.single x p + Finsupp.single 0 (1 - p)) c → c = p * x / 2 := fun {x p c} hx hp hc =>
    by rw [(hΦ.gacStep hc).1, mixedRule_mix hx hp]
  have H : RoundCap (recCap mixedRule) := ⟨hΦ.axiomC2a, hΦ.axiomC3, hF⟩
  have hγ : gacGap (recCap mixedRule) = 1 / 2 := by
    have h1 := H.step (Fits.single one_mem_stepValues zero_le_one) (Meas.mass_single' 1 1)
    have e1 := hsure h1
    rwa [H.lawVal_one] at e1
  refine ⟨recCap mixedRule, hΦ.axiomC2a, hΦ.axiomC3, fun h => ?_, hF, ?_, ?_, ⟨1 / 2, ?_⟩⟩
  · have f1 : ∀ {w : ℝ}, 0 ≤ w → Fits (recCap mixedRule) (Finsupp.single 1 w) := fun h =>
      Fits.single one_mem_stepValues h
    have f0 : ∀ {w : ℝ}, 0 ≤ w → Fits (recCap mixedRule) (Finsupp.single 0 w) := fun h =>
      Fits.single zero_mem_stepValues h
    have fh : ∀ {w : ℝ}, 0 ≤ w → Fits (recCap mixedRule) (Finsupp.single (1 / 2) w) := fun h =>
      Fits.single (Or.inr ⟨1, Set.right_mem_Icc.2 zero_le_one, by rw [hγ]; norm_num⟩) h
    have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hq : (0 : ℝ) ≤ 1 / 4 := by norm_num
    have a₁ := hΦ.exists_step hF ((fh hh).add (f0 hh))
      (by simp only [Meas.mass_add', Meas.mass_single']; norm_num)
    have a₂ := hΦ.exists_step hF (((f1 hq).add (f0 hq)).add (f0 hh))
      (by simp only [Meas.mass_add', Meas.mass_single']; norm_num)
    have a₁' := hΦ.exists_step hF ((fh hh).add (f1 hh))
      (by simp only [Meas.mass_add', Meas.mass_single']; norm_num)
    have a₂' := hΦ.exists_step hF (((f1 hq).add (f0 hq)).add (f1 hh))
      (by simp only [Meas.mass_add', Meas.mass_single']; norm_num)
    have key := (h _ _ (1 / 2) 0 1 _ _ _ _ (by norm_num) a₁ a₂ a₁' a₂').2 (by
      unfold mixedRule
      simp only [Meas.expect_add, Meas.expect_single']
      norm_num)
    unfold mixedRule at key
    simp only [Meas.expect_add, Meas.expect_single'] at key
    norm_num at key
  · intro x p y z c c' hp0 hp1 hy hc hz hc'
    have hx := hsupp hz
    rw [hsure hc, hmix hx hp0 hy, hmix (by rw [hsure hz]; positivity) hp0 hc', hsure hz]
    ring
  · intro a b ha hb
    rw [hsure hb, hsure ha]
    norm_num
  · intro x c hc
    rw [hsure hc]
    ring

end Mixed

end SafeAgents
