import Trial.Power.Axioms.Paper
import SafeAgents.Power.Axioms.Realise

/-!
# Trial: the EMPO paper's capability satisfies (C1a) to (C6a) on the Round domain

Step T5 of `notes/phase-a-gac-ip.md`, Section 9: `PaperCSatisfies`, moved here from
`Trial/Power/Axioms/Findings.lean` with its statement unchanged (plan rule 37), and proved. It
stays in the trial with the paper's formulas (`Trial/Power/Axioms/Paper.lean`), which enter the
library in Phase B (`notes/phase-a-move.md`).

* The law of the trajectories, one step at a time (`RoundModel.expect_restLaw_step`): a cut of
  the law at or beyond the rank of the state denotes the law itself.
* `paperC` is the expectation of `hitValue` (`γ_h^τ`, or 0) over the trajectories: 1 in the goal
  (`paperC_target`), 0 at a terminal state outside it (`paperC_terminal`), and
  `C(s) = γ_h E C(s′)` elsewhere (`paperC_step`), with values in `[0, 1]`.
* A realised law `ℓ` of the next capability is a probability on `[0, 1]`, and the capability is
  `γ_h E_ℓ x` (`paperC_gacStep`). From this, (C4a), the monotone part of (C5a) and (C6a); (C1a)
  from the definition, (C2a) from `γ_h > 0`, (C3) from `γ_h < 1`.
* The continuous part of (C5a): two laws on `[0, 1]` within `δ ≤ 1/2` in the Lévy distance have
  means within `4 δ` (`abs_expect_sub_le_of_nearLaw`), by integrating the distribution functions
  over `[-1, 2]`, where the integral of the distribution function shifted by `c` is `2 + c`
  minus the mean (`integral_cdf_shift`).
* For step T6 (Section 6 of the note, step 1): the capabilities at the new state `inr 0` of the
  delay gadget (`paperC_gadget_zero_old`, `paperC_gadget_zero_new`) and the profile there
  (`capProfile_paperC_gadget`): the profile at `s₀` scaled by `γ_h (p + γ_h q)`, together with
  `1`, `γ_h q` and `γ_h (1 − p − q)`.
-/

namespace SafeAgents

/-! ### Weighted lists over the real numbers -/

namespace FinDist

variable {α : Type}

/-- a probability charges some point.

* `α`: the points
* `d`: the weighted list over ℝ
* `hd`: `d` is a probability (weights `≥ 0`, total mass 1)

The result: some point `a` is charged by `d` (an entry with a weight other than 0). -/
theorem exists_charges_of_isProb {d : FinDist ℝ α} (hd : d.IsProb) : ∃ a, d.Charges a := by
  by_contra hne
  have hne : ∀ a, ¬ d.Charges a := not_exists.1 hne
  have h0 : d.mass = 0 := by
    unfold FinDist.mass
    refine List.sum_eq_zero fun w hw => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    by_contra h0
    exact hne p.1 ⟨p.2, hp, h0⟩
  rw [hd.2] at h0
  exact one_ne_zero h0

/-- for non-negative weights and a non-negative integrand, the expectation is 0 exactly if the
integrand is 0 at the charged points.

* `α`: the points
* `d`: the weighted list over ℝ
* `hd`: the weights of `d` are not negative
* `f`: the integrand
* `hf`: `f` is not negative

The result: `E_d[f] = 0` if and only if `f` is 0 at the point of every entry of `d` with a weight
other than 0. -/
theorem expect_eq_zero_iff {d : FinDist ℝ α} (hd : d.NonNeg) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    d.expect f = 0 ↔ ∀ p ∈ d.entries, p.2 ≠ 0 → f p.1 = 0 := by
  unfold FinDist.expect
  have hnn : ∀ x ∈ d.entries.map (fun p => p.2 • f p.1), (0 : ℝ) ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (hd p hp) (hf p.1)
  constructor
  · intro h p hp hp0
    rcases mul_eq_zero.1 (List.all_zero_of_le_zero_le_of_sum_eq_zero hnn h
      (List.mem_map.2 ⟨p, hp, rfl⟩)) with h1 | h1
    · exact absurd h1 hp0
    · exact h1
  · intro h
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    by_cases hp0 : p.2 = 0
    · simp [hp0]
    · simp [h p hp hp0]

/-- the expectation under a probability of an integrand bounded above.

* `α`: the points
* `d`: the weighted list over ℝ
* `hd`: `d` is a probability
* `f`: the integrand
* `b`: the bound
* `hf`: `f a ≤ b` for every `a`

The result is `E_d[f] ≤ b`. -/
theorem expect_le_of_isProb {d : FinDist ℝ α} (hd : d.IsProb) {f : α → ℝ} {b : ℝ}
    (hf : ∀ a, f a ≤ b) : d.expect f ≤ b := by
  rw [← expect_toFinsupp]
  calc Meas.expect d.toFinsupp f ≤ Meas.expect d.toFinsupp fun _ => b :=
        Meas.expect_mono hd.1.toFinsupp fun a _ => hf a
    _ = b := by rw [expect_const, mass_toFinsupp, hd.2, one_mul]

/-- the expectation under a probability of an integrand bounded below.

* `α`: the points
* `d`: the weighted list over ℝ
* `hd`: `d` is a probability
* `f`: the integrand
* `b`: the bound
* `hf`: `b ≤ f a` for every `a`

The result is `b ≤ E_d[f]`. -/
theorem le_expect_of_isProb {d : FinDist ℝ α} (hd : d.IsProb) {f : α → ℝ} {b : ℝ}
    (hf : ∀ a, b ≤ f a) : b ≤ d.expect f := by
  rw [← expect_toFinsupp]
  calc b = Meas.expect d.toFinsupp fun _ => b := by
        rw [expect_const, mass_toFinsupp, hd.2, one_mul]
    _ ≤ Meas.expect d.toFinsupp f := Meas.expect_mono hd.1.toFinsupp fun a _ => hf a

end FinDist

/-! ### The law of the trajectories in a model of the Round domain -/

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
  {ν : St → FinDist ℝ (List Ah)}

/-- a state that is not terminal has a positive rank.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `hM`: the laws of `M` (`M.WF`)
* `hπ`: `π` is a policy on the robot's menu
* `hν`: `ν` is a joint law of the form (`IsJoint`)
* `s`: the state
* `hs`: `s` is not terminal

The result is `0 < M.rank s`. -/
theorem rank_pos (hM : M.WF) (hπ : IsPolicy M.robotMenu π) (hν : M.toRoundForm.IsJoint ν)
    {s : St} (hs : M.terminal s = false) : 0 < M.rank s := by
  obtain ⟨y, hy⟩ := FinDist.exists_charges_of_isProb (stepLaw_isProb hM hπ hν hs)
  exact Nat.zero_lt_of_lt (stepLaw_rank_lt hM hπ hν hs hy)

/-- the law of the trajectories, cut after any number of steps, is a probability.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `hM`: the laws of `M` (`M.WF`)
* `hπ`: `π` is a policy on the robot's menu
* `hν`: `ν` is a joint law of the form (`IsJoint`)
* `k`: the cut, the number of steps after which the law is cut off
* `s`: the start state

The result: for every cut `k` and start state `s`, `M.restLawAux π ν k s` is a probability. -/
theorem restLawAux_isProb (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) : ∀ k s, (M.restLawAux π ν k s).IsProb
  | 0, _ => FinDist.isProb_pure _
  | k + 1, s => by
    cases hs : M.terminal s
    · simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte]
      exact FinDist.IsProb.bind (stepLaw_isProb hM hπ hν hs) fun p _ _ =>
        (restLawAux_isProb hM hπ hν k p.1).map _
    · simp only [RoundForm.restLawAux, hs, ↓reduceIte]
      exact FinDist.isProb_pure _

/-- the law of the trajectories is a probability.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `hM`: the laws of `M` (`M.WF`)
* `hπ`: `π` is a policy on the robot's menu
* `hν`: `ν` is a joint law of the form (`IsJoint`)
* `s`: the start state

The result: `M.restLaw π ν s` is a probability. -/
theorem restLaw_isProb (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) (s : St) : (M.restLaw π ν s).IsProb :=
  restLawAux_isProb hM hπ hν _ s

/-- one more step of the cut changes nothing once the cut reaches the rank.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `hM`: the laws of `M` (`M.WF`)
* `hπ`: `π` is a policy on the robot's menu
* `hν`: `ν` is a joint law of the form (`IsJoint`)
* `k`: the cut, the number of steps after which the law is cut off
* `s`: the start state; the unnamed hypothesis after it is `M.rank s ≤ k`

The result: for every `k ≥ M.rank s`, the cuts after `k + 1` and after `k` steps from `s` have
the same denotation. -/
theorem restLawAux_succ (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) :
    ∀ k s, M.rank s ≤ k →
      (M.restLawAux π ν (k + 1) s).toFinsupp = (M.restLawAux π ν k s).toFinsupp := by
  intro k
  induction k with
  | zero =>
    intro s hk
    cases hs : M.terminal s
    · exact absurd (rank_pos hM hπ hν hs) (by omega)
    · rw [RoundForm.restLawAux_terminal _ _ _ _ hs, RoundForm.restLawAux_terminal _ _ _ _ hs]
  | succ k ih =>
    intro s hk
    cases hs : M.terminal s
    · simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte]
      refine FinDist.toFinsupp_bind_congr _ fun y hy => ?_
      have hy' := stepLaw_rank_lt hM hπ hν hs hy
      rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map]
      exact congrArg _ (ih y (by omega))
    · rw [RoundForm.restLawAux_terminal _ _ _ _ hs, RoundForm.restLawAux_terminal _ _ _ _ hs]

/-- a cut at or beyond the rank denotes the law of the trajectories.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `hM`: the laws of `M` (`M.WF`)
* `hπ`: `π` is a policy on the robot's menu
* `hν`: `ν` is a joint law of the form (`IsJoint`)
* `k`: the cut, the number of steps after which the law is cut off
* `s`: the start state; the unnamed hypothesis after it is `M.rank s ≤ k`

The result: for every `k ≥ M.rank s`, the cut after `k` steps from `s` and `M.restLaw π ν s` have
the same denotation. -/
theorem restLawAux_eq_restLaw (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) :
    ∀ k s, M.rank s ≤ k → (M.restLawAux π ν k s).toFinsupp = (M.restLaw π ν s).toFinsupp := by
  intro k
  induction k with
  | zero =>
    intro s hk
    have : M.rank s = 0 := by omega
    rw [RoundForm.restLaw, this]
  | succ k ih =>
    intro s hk
    rcases Nat.le_succ_iff.1 hk with hk | hk
    · rw [restLawAux_succ hM hπ hν k s hk, ih s hk]
    · rw [RoundForm.restLaw, hk]

/-- **the law of the trajectories, one step at a time**: at a state that is not terminal, an
expectation over the trajectories is the expectation over the next state of the expectation over
the trajectories from there.
In a formula: `E_{rest ∼ R(s)}[F(rest)] = E_{y ∼ T(s)} E_{rest ∼ R(y)}[F(y :: rest)]`, with `R`
the law of the trajectories (`restLaw`) and `T` the law of the next state (`stepLaw`).

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `hM`: the laws of `M` (`M.WF`)
* `hπ`: `π` is a policy on the robot's menu
* `hν`: `ν` is a joint law of the form (`IsJoint`)
* `s`: the state
* `hs`: `s` is not terminal
* `F`: the integrand, a function of the list of the later states

The result is that equation. -/
theorem expect_restLaw_step (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) {s : St} (hs : M.terminal s = false) (F : List St → ℝ) :
    (M.restLaw π ν s).expect F =
      (M.stepLaw π ν s).expect fun y => (M.restLaw π ν y).expect fun rest => F (y :: rest) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt (rank_pos hM hπ hν hs)
  rw [RoundForm.restLaw, hr, zero_add]
  simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  have hy := stepLaw_rank_lt hM hπ hν hs ⟨p.2, hp, hp0⟩
  rw [FinDist.expect_map, ← FinDist.expect_toFinsupp,
    restLawAux_eq_restLaw hM hπ hν r p.1 (by omega), FinDist.expect_toFinsupp]

end RoundModel

/-! ### The EMPO paper's capability -/

/-- the value of a trajectory for the EMPO paper's capability: `γ^u` for the first index `u` at
which the trajectory is in the set `t`, and 0 if it never is.
In a formula: `hitValue γ t l = γ^u` with `u` the least index of `l` in `t`, else 0.

* `St`: the states
* `γ`: the discount factor
* `t`: the set of states, as an indicator
* `l`: the trajectory, a list of states

The result is a real number. -/
noncomputable def hitValue {St : Type} (γ : ℝ) (t : St → Bool) (l : List St) : ℝ :=
  (l.findIdx? t).elim 0 fun u => γ ^ u

section HitValue

variable {St : Type} {γ : ℝ} {t : St → Bool}

/-- **the empty trajectory has the value 0**.

* `St`: the states
* `γ`: the discount factor
* `t`: the set of states, as an indicator

The result is `hitValue γ t [] = 0`. -/
theorem hitValue_nil : hitValue γ t [] = 0 := rfl

/-- **a trajectory that starts in `t` has the value 1**.

* `St`: the states
* `γ`: the discount factor
* `t`: the set of states, as an indicator
* `a`: the first state
* `ha`: `a` lies in `t`
* `l`: the rest of the trajectory

The result is `hitValue γ t (a :: l) = 1`. -/
theorem hitValue_cons_of_true {a : St} (ha : t a = true) (l : List St) :
    hitValue γ t (a :: l) = 1 := by
  simp [hitValue, List.findIdx?_cons, ha]

/-- **a trajectory that starts outside `t` has `γ` times the value of its rest**.

* `St`: the states
* `γ`: the discount factor
* `t`: the set of states, as an indicator
* `a`: the first state
* `ha`: `a` does not lie in `t`
* `l`: the rest of the trajectory

The result is `hitValue γ t (a :: l) = γ * hitValue γ t l`. -/
theorem hitValue_cons_of_false {a : St} (ha : t a = false) (l : List St) :
    hitValue γ t (a :: l) = γ * hitValue γ t l := by
  simp only [hitValue, List.findIdx?_cons, ha, Bool.false_eq_true, ↓reduceIte]
  cases l.findIdx? t with
  | none => simp
  | some u => simp [pow_succ']

/-- **the value of a trajectory is not negative** for `γ ≥ 0`.

* `St`: the states
* `γ`: the discount factor
* `t`: the set of states, as an indicator
* `hγ0`: `0 ≤ γ`
* `l`: the trajectory, a list of states

The result: `0 ≤ hitValue γ t l` for every trajectory `l`. -/
theorem hitValue_nonneg (hγ0 : 0 ≤ γ) : ∀ l : List St, 0 ≤ hitValue γ t l
  | [] => le_refl _
  | a :: l => by
    cases ha : t a
    · rw [hitValue_cons_of_false ha]; exact mul_nonneg hγ0 (hitValue_nonneg hγ0 l)
    · rw [hitValue_cons_of_true ha]; exact zero_le_one

/-- **the value of a trajectory is at most 1** for `0 ≤ γ ≤ 1`.

* `St`: the states
* `γ`: the discount factor
* `t`: the set of states, as an indicator
* `hγ0`, `hγ1`: `0 ≤ γ ≤ 1`
* `l`: the trajectory, a list of states

The result: `hitValue γ t l ≤ 1` for every trajectory `l`. -/
theorem hitValue_le_one (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : ∀ l : List St, hitValue γ t l ≤ 1
  | [] => zero_le_one
  | a :: l => by
    cases ha : t a
    · rw [hitValue_cons_of_false ha]
      exact (mul_le_mul hγ1 (hitValue_le_one hγ0 hγ1 l) (hitValue_nonneg hγ0 l)
        zero_le_one).trans_eq (one_mul 1)
    · rw [hitValue_cons_of_true ha]

/-- for `γ > 0` the value of a trajectory is 0 exactly if the trajectory never visits `t`.

* `St`: the states
* `γ`: the discount factor
* `t`: the set of states, as an indicator
* `hγ`: `0 < γ`
* `l`: the trajectory, a list of states

The result: for every trajectory `l`, `hitValue γ t l = 0` if and only if no state of `l` lies in
`t`. -/
theorem hitValue_eq_zero_iff (hγ : 0 < γ) :
    ∀ l : List St, hitValue γ t l = 0 ↔ l.any t = false
  | [] => by simp [hitValue_nil]
  | a :: l => by
    cases ha : t a
    · rw [hitValue_cons_of_false ha, mul_eq_zero, hitValue_eq_zero_iff hγ l]
      simp [ha, hγ.ne']
    · rw [hitValue_cons_of_true ha]
      simp [ha]

end HitValue

section PaperC

variable {γ : ℝ} {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
  {π : St → FinDist ℝ Ar} {h : Fin n} {g : Γ}

/-- the EMPO paper's capability is the expectation of `hitValue` over the trajectories.

* `γ`: the human's discount factor `γ_h`
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `h`: the human
* `g`: the goal label
* `s`: the state

The result is `C_h^g(s) = E_{rest}[hitValue γ (target g) (s :: rest)]`, the expectation under
`M.restLaw π (M.cond h g) s`. -/
theorem paperC_val (s : St) :
    (paperC γ).val M π h g s =
      (M.restLaw π (M.cond h g) s).expect fun rest => hitValue γ (M.target g) (s :: rest) :=
  rfl

/-- **in the goal the EMPO paper's capability is 1**.

* `γ`: the human's discount factor `γ_h`
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `h`: the human
* `g`: the goal label
* `hM`: `(M, π)` is an admissible pair of the Round domain (`Adm`)
* `hg`: `g` is a goal of `h` in `M`
* `s`: the state
* `hs`: `s` lies in the goal

The result is `C_h^g(s) = 1`. -/
theorem paperC_target (hM : Adm (roundDomain ℝ) M π) (hg : g ∈ M.goals h) {s : St}
    (hs : M.target g s = true) : (paperC γ).val M π h g s = 1 := by
  rw [paperC_val]
  simp only [hitValue_cons_of_true hs]
  rw [← FinDist.mass_eq_expect]
  exact (RoundModel.restLaw_isProb hM.1 hM.2 (hM.1.cond_joint h g hg) s).2

/-- **at a terminal state outside the goal the EMPO paper's capability is 0**.

* `γ`: the human's discount factor `γ_h`
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `h`: the human
* `g`: the goal label
* `s`: the state
* `hs`: `s` is terminal
* `ht`: `s` does not lie in the goal

The result is `C_h^g(s) = 0`. -/
theorem paperC_terminal {s : St} (hs : M.terminal s = true) (ht : M.target g s = false) :
    (paperC γ).val M π h g s = 0 := by
  rw [paperC_val, RoundForm.restLaw, RoundForm.restLawAux_terminal _ _ _ _ hs,
    FinDist.expect_pure, hitValue_cons_of_false ht, hitValue_nil, mul_zero]

/-- **the recursion of the EMPO paper's capability**: outside the goal and the terminal states,
`C(s) = γ_h E C(s′)`, the expectation over the next state.

* `γ`: the human's discount factor `γ_h`
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `h`: the human
* `g`: the goal label
* `hM`: `(M, π)` is an admissible pair of the Round domain (`Adm`)
* `hg`: `g` is a goal of `h` in `M`
* `s`: the state
* `hs`: `s` is not terminal
* `ht`: `s` does not lie in the goal

The result is `C_h^g(s) = γ E_{s' ∼ T(s)}[C_h^g(s')]`, with `T` the law of the next state under
`π` and `M.cond h g`. -/
theorem paperC_step (hM : Adm (roundDomain ℝ) M π) (hg : g ∈ M.goals h) {s : St}
    (hs : M.terminal s = false) (ht : M.target g s = false) :
    (paperC γ).val M π h g s =
      γ * (M.stepLaw π (M.cond h g) s).expect ((paperC γ).val M π h g) := by
  rw [paperC_val, RoundModel.expect_restLaw_step hM.1 hM.2 (hM.1.cond_joint h g hg) hs]
  simp only [hitValue_cons_of_false ht, FinDist.expect_const_mul]
  rfl

/-- the EMPO paper's capability is non-negative for `γ_h ≥ 0`.

* `γ`: the human's discount factor `γ_h`
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `h`: the human
* `g`: the goal label
* `hM`: `(M, π)` is an admissible pair of the Round domain (`Adm`)
* `hg`: `g` is a goal of `h` in `M`
* `hγ0`: `0 ≤ γ`
* `s`: the state

The result is `0 ≤ C_h^g(s)`. -/
theorem paperC_nonneg (hM : Adm (roundDomain ℝ) M π) (hg : g ∈ M.goals h) (hγ0 : 0 ≤ γ)
    (s : St) : 0 ≤ (paperC γ).val M π h g s :=
  FinDist.le_expect_of_isProb (RoundModel.restLaw_isProb hM.1 hM.2 (hM.1.cond_joint h g hg) s)
    fun _ => hitValue_nonneg hγ0 _

/-- the EMPO paper's capability is at most 1 for `0 ≤ γ_h ≤ 1`.

* `γ`: the human's discount factor `γ_h`
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `h`: the human
* `g`: the goal label
* `hM`: `(M, π)` is an admissible pair of the Round domain (`Adm`)
* `hg`: `g` is a goal of `h` in `M`
* `hγ0`, `hγ1`: `0 ≤ γ ≤ 1`
* `s`: the state

The result is `C_h^g(s) ≤ 1`. -/
theorem paperC_le_one (hM : Adm (roundDomain ℝ) M π) (hg : g ∈ M.goals h) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (s : St) : (paperC γ).val M π h g s ≤ 1 :=
  FinDist.expect_le_of_isProb (RoundModel.restLaw_isProb hM.1 hM.2 (hM.1.cond_joint h g hg) s)
    fun _ => hitValue_le_one hγ0 hγ1 _

end PaperC

/-- **the realised laws of the EMPO paper's capability**: a realised law `ℓ` with the capability
`c` is a probability on `[0, 1]`, and `c = γ_h E_ℓ x`.

* `γ`: the human's discount factor
* `hγ0`, `hγ1`: `0 ≤ γ ≤ 1`
* `ℓ`: the law of the capability at the next state, a finite measure on ℝ
* `c`: the capability at the state
* `hℓ`: the pair `(ℓ, c)` is realised (`GACStep (paperC γ) (roundDomain ℝ) ℓ c`)

The result: `c = γ E_ℓ[x]`, `ℓ` is a probability, and its support lies in `[0, 1]`. -/
theorem paperC_gacStep {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {ℓ : Meas ℝ ℝ} {c : ℝ}
    (hℓ : GACStep (paperC γ) (roundDomain ℝ) ℓ c) :
    c = γ * Meas.expect ℓ (fun x => x) ∧ Meas.IsProb ℓ ∧ ∀ x ∈ ℓ.support, 0 ≤ x ∧ x ≤ 1 := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, rfl, rfl⟩ := hℓ
  refine ⟨?_, ((RoundModel.stepLaw_isProb hM.1 hM.2 (hM.1.cond_joint h g hg) hte).map
    _).toFinsupp, fun x hx => ?_⟩
  · rw [paperC_step hM hg hte hta, valueLaw, FinDist.toFinsupp_map, Meas.expect_map,
      FinDist.expect_toFinsupp]
  · obtain ⟨y, -, rfl⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hx)
    exact ⟨paperC_nonneg hM hg hγ0 y, paperC_le_one hM hg hγ0 hγ1 y⟩

/-! ### The mean of a law on `[0, 1]` against the Lévy distance -/

section Levy

/-- the mean of a law plus a point mass.
In a formula: `E_{μ + p δ_x}[y] = E_μ[y] + p x`.

* `μ`: the finite measure on ℝ
* `x`: the point of the added mass
* `p`: the weight of the added mass

The result is that equation. -/
theorem Meas.expect_id_add_single (μ : Meas ℝ ℝ) (x p : ℝ) :
    Meas.expect (μ + Finsupp.single x p) (fun y => y) = Meas.expect μ (fun y => y) + p * x := by
  rw [Meas.expect_add]
  congr 1
  simp [Meas.expect, Finsupp.sum_single_index]

/-- a unit step is monotone.

* `y`: the point of the step

The result: `t ↦ 1[y ≤ t]` is monotone. -/
theorem unitStep_monotone (y : ℝ) : Monotone fun t : ℝ => if y ≤ t then (1 : ℝ) else 0 := by
  intro t t' htt'
  dsimp only
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (h1.trans htt') h2
  · exact zero_le_one
  · exact le_refl _

/-- the integral of a unit step at `y` over `[a, b]`, for `a < y ≤ b`.

* `a`, `b`: the ends of the interval
* `y`: the point of the step
* `hay`, `hyb`: `a < y ≤ b`

The result is `∫_a^b 1[y ≤ t] dt = b − y`. -/
theorem integral_unitStep {a b y : ℝ} (hay : a < y) (hyb : y ≤ b) :
    ∫ t in a..b, (if y ≤ t then (1 : ℝ) else 0) = b - y := by
  rw [intervalIntegral.integral_of_le (hay.le.trans hyb)]
  have hf : (fun t : ℝ => if y ≤ t then (1 : ℝ) else 0) =
      Set.indicator (Set.Ici y) fun _ => 1 := by
    funext t
    simp [Set.indicator_apply]
  have hs : Set.Ici y ∩ Set.Ioc a b = Set.Icc y b := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hay.trans_le h1, h3⟩
  rw [hf, MeasureTheory.integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one,
    MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply measurableSet_Ici, hs,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hyb)]

/-- the distribution function of a non-negative measure is monotone.

* `ℓ`: the finite measure on ℝ
* `hℓ`: its weights are not negative

The result: `cdf ℓ`, `t ↦ ℓ((−∞, t])`, is monotone. -/
theorem cdf_monotone {ℓ : Meas ℝ ℝ} (hℓ : Meas.NonNeg ℓ) : Monotone (cdf ℓ) := by
  intro t t' htt'
  simp only [cdf, Finsupp.sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (h1.trans htt') h2
  · exact (Meas.nonNeg_iff ℓ).1 hℓ x
  · exact le_refl _

/-- for a law of mass 1 on `[0, 1]` and a shift `|c| ≤ 1/2`, the integral of the shifted
distribution function over `[-1, 2]` is `2 + c` minus the mean.
In a formula: `∫_{−1}^{2} F_ℓ(t + c) dt = 2 + c − E_ℓ[x]`, with `F_ℓ = cdf ℓ`.

* `ℓ`: the finite measure on ℝ
* `hm`: its mass is 1
* `hs`: its support lies in `[0, 1]`
* `c`: the shift
* `hc0`, `hc1`: `−1/2 ≤ c ≤ 1/2`

The result is that equation. -/
theorem integral_cdf_shift {ℓ : Meas ℝ ℝ} (hm : Meas.mass ℓ = 1)
    (hs : ∀ x ∈ ℓ.support, 0 ≤ x ∧ x ≤ 1) {c : ℝ} (hc0 : -(1 / 2) ≤ c) (hc1 : c ≤ 1 / 2) :
    ∫ t in (-1 : ℝ)..2, cdf ℓ (t + c) = 2 + c - Meas.expect ℓ (fun x => x) := by
  have hcdf : (fun t => cdf ℓ (t + c)) =
      fun t => ∑ x ∈ ℓ.support, ℓ x * (if x - c ≤ t then (1 : ℝ) else 0) := by
    funext t
    simp only [cdf, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ≤ t + c
    · have hx' : x - c ≤ t := by linarith
      simp [hx, hx']
    · have hx' : ¬ x - c ≤ t := fun h' => hx (by linarith)
      simp [hx, hx']
  rw [hcdf, intervalIntegral.integral_finsetSum fun x _ =>
    ((unitStep_monotone _).intervalIntegrable).const_mul _]
  have hi : ∀ x ∈ ℓ.support,
      ∫ t in (-1 : ℝ)..2, ℓ x * (if x - c ≤ t then (1 : ℝ) else 0) = ℓ x * (2 - (x - c)) :=
    fun x hx => by
      rw [intervalIntegral.integral_const_mul,
        integral_unitStep (by linarith [(hs x hx).1]) (by linarith [(hs x hx).2])]
  rw [Finset.sum_congr rfl hi]
  have hm' : ∑ x ∈ ℓ.support, ℓ x = 1 := hm
  have he : Meas.expect ℓ (fun x => x) = ∑ x ∈ ℓ.support, ℓ x * x := rfl
  calc ∑ x ∈ ℓ.support, ℓ x * (2 - (x - c))
        = (∑ x ∈ ℓ.support, ℓ x) * (2 + c) - ∑ x ∈ ℓ.support, ℓ x * x := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
    _ = 2 + c - Meas.expect ℓ (fun x => x) := by rw [hm', he, one_mul]

/-- **two laws on `[0, 1]` within `δ ≤ 1/2` in the Lévy distance have means within `4 δ`**.

* `ℓ`, `ℓ'`: the two finite measures on ℝ
* `hℓ`, `hℓ'`: both are probabilities
* `hs`, `hs'`: their supports lie in `[0, 1]`
* `δ`: the Lévy distance bound
* `hδ0`, `hδ1`: `0 ≤ δ ≤ 1/2`
* `hnear`: `ℓ` and `ℓ'` are within `δ` in the Lévy distance (`NearLaw δ ℓ ℓ'`)

The result is `|E_ℓ'[x] − E_ℓ[x]| ≤ 4 δ`. -/
theorem abs_expect_sub_le_of_nearLaw {ℓ ℓ' : Meas ℝ ℝ} (hℓ : Meas.IsProb ℓ)
    (hℓ' : Meas.IsProb ℓ') (hs : ∀ x ∈ ℓ.support, 0 ≤ x ∧ x ≤ 1)
    (hs' : ∀ x ∈ ℓ'.support, 0 ≤ x ∧ x ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hnear : NearLaw δ ℓ ℓ') :
    |Meas.expect ℓ' (fun x => x) - Meas.expect ℓ (fun x => x)| ≤ 4 * δ := by
  have hmono := cdf_monotone hℓ.1
  have hmono' := cdf_monotone hℓ'.1
  have i0 := integral_cdf_shift hℓ'.2 hs' (c := 0) (by norm_num) (by norm_num)
  have ip := integral_cdf_shift hℓ.2 hs (c := δ) (by linarith) hδ1
  have im := integral_cdf_shift hℓ.2 hs (c := -δ) (by linarith) (by linarith)
  simp only [add_zero] at i0
  simp only [← sub_eq_add_neg] at im
  have hip : IntervalIntegrable (fun t => cdf ℓ (t + δ)) MeasureTheory.volume (-1) 2 :=
    (hmono.comp (show Monotone fun t : ℝ => t + δ from fun a b hab => by
      show a + δ ≤ b + δ; linarith)).intervalIntegrable
  have him : IntervalIntegrable (fun t => cdf ℓ (t - δ)) MeasureTheory.volume (-1) 2 :=
    (hmono.comp (show Monotone fun t : ℝ => t - δ from fun a b hab => by
      show a - δ ≤ b - δ; linarith)).intervalIntegrable
  have hle1 : ∫ t in (-1 : ℝ)..2, cdf ℓ' t ≤ ∫ t in (-1 : ℝ)..2, (cdf ℓ (t + δ) + δ) :=
    intervalIntegral.integral_mono_on (by norm_num) hmono'.intervalIntegrable
      (hip.add intervalIntegrable_const) fun t _ => (hnear t).2
  have hle2 : ∫ t in (-1 : ℝ)..2, (cdf ℓ (t - δ) - δ) ≤ ∫ t in (-1 : ℝ)..2, cdf ℓ' t :=
    intervalIntegral.integral_mono_on (by norm_num) (him.sub intervalIntegrable_const)
      hmono'.intervalIntegrable fun t _ => (hnear t).1
  rw [intervalIntegral.integral_add hip intervalIntegrable_const, intervalIntegral.integral_const,
    ip, i0] at hle1
  rw [intervalIntegral.integral_sub him intervalIntegrable_const, intervalIntegral.integral_const,
    im, i0] at hle2
  simp only [smul_eq_mul] at hle1 hle2
  rw [abs_le]
  constructor <;> linarith

end Levy

/-! ### The axioms -/

section Axioms

variable {γ : ℝ}

/-- **(C1a)**: the EMPO paper's capability reads the law of the trajectories and the goal's set
of states only.

* `γ`: the human's discount factor (any real number)

The result is `AxiomC1a (paperC γ) (roundDomain ℝ)`. -/
theorem paperC_axiomC1a (γ : ℝ) : AxiomC1a (paperC γ) (roundDomain ℝ) := by
  intro n₁ n₂ St Ar₁ Ah₁ Γ₁ Ar₂ Ah₂ Γ₂ M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s _ _ _ _ ht hr
  rw [paperC_val, paperC_val, ← FinDist.expect_toFinsupp, hr, ht, FinDist.expect_toFinsupp]

/-- **(C2a)** for `γ_h > 0`: the capability is 0 exactly if the goal is reached with
probability 0.

* `γ`: the human's discount factor
* `hγ`: `0 < γ`

The result is `AxiomC2a (paperC γ) (roundDomain ℝ)`. -/
theorem paperC_axiomC2a (hγ : 0 < γ) : AxiomC2a (paperC γ) (roundDomain ℝ) := by
  intro n St Ar Ah Γ M π h g s hM hg
  have hd := RoundModel.restLaw_isProb hM.1 hM.2 (hM.1.cond_joint h g hg) s
  have hind : ∀ rest : List St, (0 : ℝ) ≤ if (s :: rest).any (M.target g) then 1 else 0 :=
    fun rest => by split_ifs <;> norm_num
  have hr0 : 0 ≤ M.reachProb π (M.cond h g) (M.target g) s :=
    FinDist.le_expect_of_isProb hd hind
  have key : (paperC γ).val M π h g s = 0 ↔ M.reachProb π (M.cond h g) (M.target g) s = 0 := by
    rw [paperC_val, RoundForm.reachProb,
      FinDist.expect_eq_zero_iff hd.1 fun _ => hitValue_nonneg hγ.le _,
      FinDist.expect_eq_zero_iff hd.1 hind]
    refine forall₂_congr fun p _ => imp_congr_right fun _ => ?_
    rw [hitValue_eq_zero_iff hγ]
    cases (s :: p.1).any (M.target g) <;> simp
  rw [key]
  exact ⟨fun h0 => by rw [h0]; exact lt_irrefl 0, fun h0 => le_antisymm (not_lt.1 h0) hr0⟩

/-- **(C3)** for `0 ≤ γ_h < 1`: 1 in the goal, at most `γ_h` outside it.

* `γ`: the human's discount factor
* `hγ0`, `hγ1`: `0 ≤ γ < 1`

The result is `AxiomC3 (paperC γ) (roundDomain ℝ)`. -/
theorem paperC_axiomC3 (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : AxiomC3 (paperC γ) (roundDomain ℝ) := by
  intro n St Ar Ah Γ M π h g s hM hg
  refine ⟨paperC_target hM hg, fun ht => ?_⟩
  cases hs : M.terminal s
  · rw [paperC_step hM hg hs ht]
    have hle : (M.stepLaw π (M.cond h g) s).expect ((paperC γ).val M π h g) ≤ 1 :=
      FinDist.expect_le_of_isProb
        (RoundModel.stepLaw_isProb hM.1 hM.2 (hM.1.cond_joint h g hg) hs)
        fun y => paperC_le_one hM hg hγ0 hγ1.le y
    calc γ * _ ≤ γ * 1 := mul_le_mul_of_nonneg_left hle hγ0
      _ < 1 := by rw [mul_one]; exact hγ1
  · rw [paperC_terminal hs ht]
    exact zero_lt_one

/-- **(C4a)** for `0 ≤ γ_h ≤ 1`: the capability is `γ_h` times the mean of the realised law.

* `γ`: the human's discount factor
* `hγ0`, `hγ1`: `0 ≤ γ ≤ 1`

The result is `AxiomC4a (paperC γ) (roundDomain ℝ)`. -/
theorem paperC_axiomC4a (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : AxiomC4a (paperC γ) (roundDomain ℝ) :=
  fun _ _ _ hc hc' => (paperC_gacStep hγ0 hγ1 hc).1.trans (paperC_gacStep hγ0 hγ1 hc').1.symm

/-- the monotone part of (C5a) for `0 < γ_h ≤ 1`.

* `γ`: the human's discount factor
* `hγ0`, `hγ1`: `0 < γ ≤ 1`

The result is `GACRaises (paperC γ) (roundDomain ℝ)`. -/
theorem paperC_gacRaises (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : GACRaises (paperC γ) (roundDomain ℝ) := by
  rintro ℓ ℓ' c c' hc hc' ⟨μ, p, x, y, hp, hxy, rfl, rfl⟩
  rw [(paperC_gacStep hγ0.le hγ1 hc).1, (paperC_gacStep hγ0.le hγ1 hc').1,
    Meas.expect_id_add_single, Meas.expect_id_add_single]
  have : p * x < p * y := mul_lt_mul_of_pos_left hxy hp
  exact mul_lt_mul_of_pos_left (by linarith) hγ0

/-- the continuous part of (C5a) for `0 < γ_h ≤ 1`: within `δ = min (1/2) (ε/8)` in the Lévy
distance the means differ by at most `ε/2`.

* `γ`: the human's discount factor
* `hγ0`, `hγ1`: `0 < γ ≤ 1`

The result is `GACContLaw (paperC γ) (roundDomain ℝ)`. -/
theorem paperC_gacContLaw (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    GACContLaw (paperC γ) (roundDomain ℝ) := by
  intro ℓ c hc ε hε
  obtain ⟨hcℓ, hℓ, hs⟩ := paperC_gacStep hγ0.le hγ1 hc
  have hδ : 0 < min (1 / 2 : ℝ) (ε / 8) := lt_min (by norm_num) (by positivity)
  refine ⟨min (1 / 2) (ε / 8), hδ, fun ℓ' c' hc' hnear => ?_⟩
  obtain ⟨hcℓ', hℓ', hs'⟩ := paperC_gacStep hγ0.le hγ1 hc'
  have hb := abs_expect_sub_le_of_nearLaw hℓ hℓ' hs hs' hδ.le (min_le_left _ _) hnear
  rw [hcℓ, hcℓ', ← mul_sub, abs_mul, abs_of_pos hγ0]
  calc γ * |Meas.expect ℓ' (fun x => x) - Meas.expect ℓ (fun x => x)|
        ≤ 1 * (4 * min (1 / 2) (ε / 8)) := mul_le_mul hγ1 hb (abs_nonneg _) zero_le_one
    _ ≤ 4 * (ε / 8) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    _ < ε := by linarith

/-- **(C5a)** for `0 < γ_h ≤ 1`.

* `γ`: the human's discount factor
* `hγ0`, `hγ1`: `0 < γ ≤ 1`

The result is `AxiomC5a (paperC γ) (roundDomain ℝ)`. -/
theorem paperC_axiomC5a (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : AxiomC5a (paperC γ) (roundDomain ℝ) :=
  ⟨paperC_gacRaises hγ0 hγ1, paperC_gacContLaw hγ0 hγ1⟩

/-- **(C6a)** for `0 < γ_h ≤ 1`: the capability is affine in the realised law.

* `γ`: the human's discount factor
* `hγ0`, `hγ1`: `0 < γ ≤ 1`

The result is `AxiomC6a (paperC γ) (roundDomain ℝ)`. -/
theorem paperC_axiomC6a (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : AxiomC6a (paperC γ) (roundDomain ℝ) := by
  intro μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' _ h₁ h₂ h₁' h₂'
  rw [(paperC_gacStep hγ0.le hγ1 h₁).1, (paperC_gacStep hγ0.le hγ1 h₂).1,
    (paperC_gacStep hγ0.le hγ1 h₁').1, (paperC_gacStep hγ0.le hγ1 h₂').1]
  simp only [Meas.expect_id_add_single]
  rw [mul_lt_mul_iff_of_pos_left hγ0, mul_lt_mul_iff_of_pos_left hγ0, add_lt_add_iff_right,
    add_lt_add_iff_right]

end Axioms

/-! ### The theorem -/

/-- **The EMPO paper's capability satisfies (C1a), (C2a), (C3), (C4a), (C5a) and (C6a)** for
`γ_h ∈ (0, 1)`: outside the goal and the terminal states `C(s) = γ_h E C(s′)` (`paperC_step`),
so the capability of a realised law `ℓ` is `γ_h` times its mean (`paperC_gacStep`).

* `γh`: the human's discount factor; the unnamed hypotheses after it are `0 < γh` and `γh < 1`

The result is, for every `γh ∈ (0, 1)`, that `paperC γh` meets (C1a), (C2a), (C3), (C4a), (C5a)
and (C6a) on the Round domain over ℝ. -/
theorem PaperCSatisfies :
    ∀ γh : ℝ, 0 < γh → γh < 1 →
      AxiomC1a (paperC γh) (roundDomain ℝ) ∧ AxiomC2a (paperC γh) (roundDomain ℝ) ∧
      AxiomC3 (paperC γh) (roundDomain ℝ) ∧ AxiomC4a (paperC γh) (roundDomain ℝ) ∧
      AxiomC5a (paperC γh) (roundDomain ℝ) ∧ AxiomC6a (paperC γh) (roundDomain ℝ) :=
  fun γh hγ0 hγ1 => ⟨paperC_axiomC1a γh, paperC_axiomC2a hγ0, paperC_axiomC3 hγ0.le hγ1,
    paperC_axiomC4a hγ0.le hγ1.le, paperC_axiomC5a hγ0 hγ1.le, paperC_axiomC6a hγ0 hγ1.le⟩

/-! ### The EMPO paper's capability on the delay gadget

Step 1 of Section 6 of `notes/phase-a-gac-ip.md`: the capabilities at the new state `inr 0` of
`gadget M s₀ p q ar ah`. -/

section Gadget

variable {γ : ℝ} {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
  {π : St → FinDist ℝ Ar} {s₀ : St} {p q : ℝ} {ar : Ar} {ah : Ah} {h : Fin n}

/-- the model with a gadget and its robot's policy are an admissible pair of the Round domain.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `p`, `q`: the probabilities of the gadget (to `s₀` at once, and through `inr 1`)
* `hM`: `(M, π)` is an admissible pair of the Round domain (`Adm`)
* `s₀`: the old state before which the gadget delays
* `hp`, `hq`, `hpq`: `p ≥ 0`, `q ≥ 0`, `p + q ≤ 1`
* `ar`, `ah`: the robot's and each human's single action at the new states

The result: `(M.gadget s₀ p q ar ah, gadgetPolicy π ar)` is admissible (`Adm`). -/
theorem gadget_adm (hM : Adm (roundDomain ℝ) M π) (s₀ : St) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (ar : Ar) (ah : Ah) :
    Adm (roundDomain ℝ) (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) :=
  ⟨M.gadget_wf hM.1 s₀ hp hq hpq ar ah, gadgetPolicy_isPolicy hM.2 s₀ p q ar ah⟩

/-- the step law at the new state `inr 0` of the gadget, as an expectation.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `s₀`: the old state before which the gadget delays
* `p`, `q`: the probabilities of the gadget
* `ar`, `ah`: the single actions at the new states
* `h`: the human whose believed behaviour is read
* `g'`: the goal label of the gadget model (old `inl g` or new `inr j`)
* `F`: the integrand, a function of the states of the gadget model

The result is `E[F] = p F(inl s₀) + q F(inr 1) + (1 − p − q) F(inr 2)`. -/
theorem gadget_expect_stepLaw_zero (g' : Γ ⊕ Fin 3) (F : St ⊕ Fin 3 → ℝ) :
    ((M.gadget s₀ p q ar ah).stepLaw (RoundModel.gadgetPolicy π ar)
      ((M.gadget s₀ p q ar ah).cond h g') (.inr 0)).expect F =
      p * F (.inl s₀) + q * F (.inr 1) + (1 - p - q) * F (.inr 2) := by
  cases g' <;>
  · simp only [RoundForm.stepLaw, RoundModel.gadgetPolicy, RoundModel.gadget,
      FinDist.expect_bind, FinDist.expect_pure]
    simp [FinDist.expect, add_assoc]

/-- the step law at the new state `inr 1` of the gadget, as an expectation.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `s₀`: the old state before which the gadget delays
* `p`, `q`: the probabilities of the gadget
* `ar`, `ah`: the single actions at the new states
* `h`: the human whose believed behaviour is read
* `g'`: the goal label of the gadget model (old `inl g` or new `inr j`)
* `F`: the integrand, a function of the states of the gadget model

The result is `E[F] = F(inl s₀)`. -/
theorem gadget_expect_stepLaw_one (g' : Γ ⊕ Fin 3) (F : St ⊕ Fin 3 → ℝ) :
    ((M.gadget s₀ p q ar ah).stepLaw (RoundModel.gadgetPolicy π ar)
      ((M.gadget s₀ p q ar ah).cond h g') (.inr 1)).expect F = F (.inl s₀) := by
  cases g' <;> simp [RoundForm.stepLaw, RoundModel.gadgetPolicy, RoundModel.gadget,
    FinDist.expect_bind]

/-- **the old goals keep their capabilities at the old states of the gadget** (`GACSim.gadget`
with `PaperCSatisfies`).

* `γ`: the human's discount factor
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `p`, `q`: the probabilities of the gadget (to `s₀` at once, and through `inr 1`)
* `h`: the human
* `hγ0`, `hγ1`: `0 < γ < 1`
* `hM`: `(M, π)` is an admissible pair of the Round domain (`Adm`)
* `s₀`: the old state before which the gadget delays
* `hp`, `hq`, `hpq`: `p ≥ 0`, `q ≥ 0`, `p + q ≤ 1`
* `ar`, `ah`: the robot's and each human's single action at the new states
* `g`: an old goal label
* `hg`: `g` is a goal of `h` in `M`
* `x`: an old state

The result: the capability of `inl g` at `inl x` in the gadget model is `C_h^g(x)` in `M`. -/
theorem paperC_gadget_old (hγ0 : 0 < γ) (hγ1 : γ < 1) (hM : Adm (roundDomain ℝ) M π)
    (s₀ : St) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (ar : Ar) (ah : Ah) {g : Γ}
    (hg : g ∈ M.goals h) (x : St) :
    (paperC γ).val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inl g) (.inl x) =
      (paperC γ).val M π h g x :=
  GACSim.gadget (paperC_axiomC2a hγ0) (paperC_axiomC3 hγ0.le hγ1)
    (paperC_axiomC4a hγ0.le hγ1.le) hM s₀ hp hq hpq ar ah hg x

/-- **the new goals have the capability 0 at the old states of the gadget**: no old state leads to
a new one ((C2a)).

* `γ`: the human's discount factor
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `p`, `q`: the probabilities of the gadget (to `s₀` at once, and through `inr 1`)
* `h`: the human
* `hγ0`: `0 < γ`
* `hM`: `(M, π)` is an admissible pair of the Round domain (`Adm`)
* `s₀`: the old state before which the gadget delays
* `hp`, `hq`, `hpq`: `p ≥ 0`, `q ≥ 0`, `p + q ≤ 1`
* `ar`, `ah`: the robot's and each human's single action at the new states
* `j`: the new goal `inr j`
* `x`: an old state

The result: the capability of `inr j` at `inl x` in the gadget model is 0. -/
theorem paperC_gadget_new_old (hγ0 : 0 < γ) (hM : Adm (roundDomain ℝ) M π) (s₀ : St)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (ar : Ar) (ah : Ah) (j : Fin 3) (x : St) :
    (paperC γ).val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inr j) (.inl x) =
      0 := by
  have hA := gadget_adm hM s₀ hp hq hpq ar ah
  have hg : (Sum.inr j : Γ ⊕ Fin 3) ∈ (M.gadget s₀ p q ar ah).goals h :=
    List.mem_append_right _ (by fin_cases j <;> simp)
  refine (paperC_axiomC2a hγ0 _ _ h (.inr j) (.inl x) hA hg).2 ?_
  rw [RoundForm.reachProb_eq_zero_of_invariant _ _ _ _ (fun y => ∃ s, y = Sum.inl s)
    (fun y hy => ?_) (fun y hy _ z hz => ?_) ⟨x, rfl⟩]
  · exact lt_irrefl 0
  · obtain ⟨s, rfl⟩ := hy
    rfl
  · obtain ⟨s, rfl⟩ := hy
    obtain ⟨a, -, hz₁⟩ := FinDist.Charges.of_bind hz
    obtain ⟨as, -, hz₂⟩ := FinDist.Charges.of_bind hz₁
    obtain ⟨s', -, rfl⟩ := FinDist.charges_map_iff.1 hz₂
    exact ⟨s', rfl⟩

/-- an old goal at the new state `inr 1` of the gadget: `γ_h C(s₀)`.

* `γ`: the human's discount factor
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `p`, `q`: the probabilities of the gadget (to `s₀` at once, and through `inr 1`)
* `h`: the human
* `hγ0`, `hγ1`: `0 < γ < 1`
* `hM`: `(M, π)` is an admissible pair of the Round domain (`Adm`)
* `s₀`: the old state before which the gadget delays
* `hp`, `hq`, `hpq`: `p ≥ 0`, `q ≥ 0`, `p + q ≤ 1`
* `ar`, `ah`: the robot's and each human's single action at the new states
* `g`: an old goal label
* `hg`: `g` is a goal of `h` in `M`

The result: the capability of `inl g` at `inr 1` is `γ C_h^g(s₀)`. -/
theorem paperC_gadget_one_old (hγ0 : 0 < γ) (hγ1 : γ < 1) (hM : Adm (roundDomain ℝ) M π)
    (s₀ : St) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (ar : Ar) (ah : Ah) {g : Γ}
    (hg : g ∈ M.goals h) :
    (paperC γ).val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inl g) (.inr 1) =
      γ * (paperC γ).val M π h g s₀ := by
  have hA := gadget_adm hM s₀ hp hq hpq ar ah
  have hg' : (Sum.inl g : Γ ⊕ Fin 3) ∈ (M.gadget s₀ p q ar ah).goals h :=
    List.mem_append_left _ (List.mem_map_of_mem hg)
  rw [paperC_step hA hg' rfl rfl, gadget_expect_stepLaw_one,
    paperC_gadget_old hγ0 hγ1 hM s₀ hp hq hpq ar ah hg]

/-- **an old goal at the new state `inr 0` of the gadget**: `γ_h (p + γ_h q) C(s₀)`.

* `γ`: the human's discount factor
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `p`, `q`: the probabilities of the gadget (to `s₀` at once, and through `inr 1`)
* `h`: the human
* `hγ0`, `hγ1`: `0 < γ < 1`
* `hM`: `(M, π)` is an admissible pair of the Round domain (`Adm`)
* `s₀`: the old state before which the gadget delays
* `hp`, `hq`, `hpq`: `p ≥ 0`, `q ≥ 0`, `p + q ≤ 1`
* `ar`, `ah`: the robot's and each human's single action at the new states
* `g`: an old goal label
* `hg`: `g` is a goal of `h` in `M`

The result: the capability of `inl g` at `inr 0` is `γ (p + γ q) C_h^g(s₀)`. -/
theorem paperC_gadget_zero_old (hγ0 : 0 < γ) (hγ1 : γ < 1) (hM : Adm (roundDomain ℝ) M π)
    (s₀ : St) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (ar : Ar) (ah : Ah) {g : Γ}
    (hg : g ∈ M.goals h) :
    (paperC γ).val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inl g) (.inr 0) =
      γ * (p + γ * q) * (paperC γ).val M π h g s₀ := by
  have hA := gadget_adm hM s₀ hp hq hpq ar ah
  have hg' : (Sum.inl g : Γ ⊕ Fin 3) ∈ (M.gadget s₀ p q ar ah).goals h :=
    List.mem_append_left _ (List.mem_map_of_mem hg)
  have h2 : (paperC γ).val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inl g)
      (.inr 2) = 0 := paperC_terminal rfl rfl
  rw [paperC_step hA hg' rfl rfl, gadget_expect_stepLaw_zero,
    paperC_gadget_old hγ0 hγ1 hM s₀ hp hq hpq ar ah hg,
    paperC_gadget_one_old hγ0 hγ1 hM s₀ hp hq hpq ar ah hg, h2]
  ring

/-- **the new goals at the new state `inr 0` of the gadget**: `1`, `γ_h q` and
`γ_h (1 − p − q)`.

* `γ`: the human's discount factor
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `p`, `q`: the probabilities of the gadget (to `s₀` at once, and through `inr 1`)
* `h`: the human
* `hγ0`: `0 < γ`
* `hM`: `(M, π)` is an admissible pair of the Round domain (`Adm`)
* `s₀`: the old state before which the gadget delays
* `hp`, `hq`, `hpq`: `p ≥ 0`, `q ≥ 0`, `p + q ≤ 1`
* `ar`, `ah`: the robot's and each human's single action at the new states

The result: at `inr 0` the capabilities of `inr 0`, `inr 1` and `inr 2` are `1`, `γ q` and
`γ (1 − p − q)`. -/
theorem paperC_gadget_zero_new (hγ0 : 0 < γ) (hM : Adm (roundDomain ℝ) M π) (s₀ : St)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (ar : Ar) (ah : Ah) :
    (paperC γ).val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inr 0) (.inr 0) =
      1 ∧
    (paperC γ).val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inr 1) (.inr 0) =
      γ * q ∧
    (paperC γ).val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inr 2) (.inr 0) =
      γ * (1 - p - q) := by
  have hA := gadget_adm hM s₀ hp hq hpq ar ah
  have hg : ∀ j : Fin 3, (Sum.inr j : Γ ⊕ Fin 3) ∈ (M.gadget s₀ p q ar ah).goals h :=
    fun j => List.mem_append_right _ (by fin_cases j <;> simp)
  have hold := paperC_gadget_new_old (γ := γ) (h := h) hγ0 hM s₀ hp hq hpq ar ah
  refine ⟨paperC_target hA (hg 0) rfl, ?_, ?_⟩
  · have h11 : (paperC γ).val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inr 1)
        (.inr 1) = 1 := paperC_target hA (hg 1) rfl
    have h12 : (paperC γ).val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inr 1)
        (.inr 2) = 0 := paperC_terminal rfl rfl
    rw [paperC_step hA (hg 1) rfl rfl, gadget_expect_stepLaw_zero, hold, h11, h12]
    ring
  · have h21 : (paperC γ).val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inr 2)
        (.inr 1) = 0 := by
      rw [paperC_step hA (hg 2) rfl rfl, gadget_expect_stepLaw_one, hold, mul_zero]
    have h22 : (paperC γ).val (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inr 2)
        (.inr 2) = 1 := paperC_target hA (hg 2) rfl
    rw [paperC_step hA (hg 2) rfl rfl, gadget_expect_stepLaw_zero, hold, h21, h22]
    ring

/-- **the profile at the new state `inr 0` of the gadget** (step 1 of Section 6 of the note):
the profile at `s₀` scaled by `γ_h (p + γ_h q)`, together with `1`, `γ_h q` and
`γ_h (1 − p − q)`.

* `γ`: the human's discount factor
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `p`, `q`: the probabilities of the gadget (to `s₀` at once, and through `inr 1`)
* `hγ0`, `hγ1`: `0 < γ < 1`
* `hM`: `(M, π)` is an admissible pair of the Round domain (`Adm`)
* `s₀`: the old state before which the gadget delays
* `hp`, `hq`, `hpq`: `p ≥ 0`, `q ≥ 0`, `p + q ≤ 1`
* `ar`, `ah`: the robot's and each human's single action at the new states
* `h`: the human

The result: the profile of capabilities of `h` at `inr 0` (`capProfile`) is the profile at `s₀`
scaled by `γ (p + γ q)`, plus the entries `1`, `γ q` and `γ (1 − p − q)`. -/
theorem capProfile_paperC_gadget (hγ0 : 0 < γ) (hγ1 : γ < 1) (hM : Adm (roundDomain ℝ) M π)
    (s₀ : St) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (ar : Ar) (ah : Ah) (h : Fin n) :
    capProfile (paperC γ) (M.gadget s₀ p q ar ah) (RoundModel.gadgetPolicy π ar) h (.inr 0) =
      (capProfile (paperC γ) M π h s₀).map (fun x => γ * (p + γ * q) * x) +
        (1 ::ₘ γ * q ::ₘ γ * (1 - p - q) ::ₘ 0) := by
  obtain ⟨h0, h1, h2⟩ := paperC_gadget_zero_new (h := h) hγ0 hM s₀ hp hq hpq ar ah
  have hold : ((M.goals h).map fun g => (paperC γ).val (M.gadget s₀ p q ar ah)
      (RoundModel.gadgetPolicy π ar) h (.inl g) (.inr 0)) =
      ((M.goals h).map fun g => (paperC γ).val M π h g s₀).map
        (fun x => γ * (p + γ * q) * x) := by
    rw [List.map_map]
    exact List.map_congr_left fun g hg => paperC_gadget_zero_old hγ0 hγ1 hM s₀ hp hq hpq ar ah hg
  have hgoals : (M.gadget s₀ p q ar ah).goals h =
      (M.goals h).map Sum.inl ++ [.inr 0, .inr 1, .inr 2] := rfl
  rw [capProfile, capProfile, hgoals, List.map_append, List.map_map, Multiset.map_coe,
    ← Multiset.coe_add]
  congr 1
  · exact congrArg _ hold
  · simp only [List.map_cons, List.map_nil, h0, h1, h2]
    rfl

end Gadget

end SafeAgents
