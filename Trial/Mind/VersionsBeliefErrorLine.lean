import Trial.Mind.VersionsBeliefError

/-!
# No constant times the distance bounds the error of a wrong belief

The bound on the error of the predicted cost at a wrong belief has a part `-t * log t` in the
distance `t` of the belief from the right one.  A bound by a constant times the distance would be
simpler, but it is wrong (`not_LinearBound`): if the agent sees the state, is sure of one state, and
should give another state the chance `ε`, then the distance is `2 * ε`, and the error is more than
`-ε * log ε`.

It becomes true if under both beliefs everything that can be perceived has at least a chance `s`:
then the error is at most a constant times the distance (`cost_sub_le_linear`), but the constant
grows with `-log s`.
-/

namespace SafeAgents

namespace Mind

namespace BeliefError

open EventGameForm

/-- The claim that, for each model, sensor and action, the error of the predicted cost is at most a
constant times the distance of the two beliefs. -/
def LinearBound : Prop :=
  ∀ (S : GameSig) (X Ω : Type) [Finite Ω] (G : EventGameForm S X ℝ (WaitLaw ℝ)) (see : Sensor S X Ω)
    (pref : Ω → ℝ) (e : S.E) (a : S.A), (∀ ω, 0 < pref ω) → (∀ y, (ownObs G see e y a).IsProb) →
      ∃ C : ℝ, ∀ d d' : FinDist ℝ X, d.IsProb → d'.IsProb →
        |efeCostAt G see Real.log pref e d a - efeCostAt G see Real.log pref e d' a|
          ≤ C * apart d.toFinsupp d'.toFinsupp

namespace Seen

/-- One agent with one kind of move and one action. -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind _ := .player
  owner _ := ()
  menu _ _ := [()]

/-- Two states; nothing happens to them. -/
noncomputable def world : EventGameForm sig Bool ℝ where
  info _ _ := ()
  pre x := FinDist.pure ((), x)
  land _ y _ := FinDist.pure y
  hold _ := WaitLaw.fixed 1
  wp _ _ := true
  rank _ := 0

/-- The agent sees the state. -/
def see : Sensor sig Bool Bool := fun _ y _ _ => y

/-- What is perceived is the state.

* `y`: the state

The result is the law of what is perceived. -/
theorem obs_eq (y : Bool) : ownObs world see () y () = FinDist.pure y := by
  simp [ownObs, world, FinDist.map, FinDist.pure, see]

/-- The belief that gives the second state the chance `ε`.

* `ε`: the chance

The result is the belief. -/
def nearly (ε : ℝ) : FinDist ℝ Bool := ⟨[(true, 1 - ε), (false, ε)]⟩

/-- The predicted cost at a belief, if both states are preferred alike.

* `d`, `hd`: the belief, and the hypothesis that it is a probability

The result is log 2 minus the entropy of the belief. -/
theorem cost_eq (d : FinDist ℝ Bool) (hd : d.IsProb) :
    efeCostAt world see Real.log (fun _ => 1 / 2) () d ()
      = Real.log 2 - (Real.negMulLog (d.toFinsupp true) + Real.negMulLog (d.toFinsupp false)) := by
  have h1 : ∀ y : Bool, (ownObs world see () y ()).toFinsupp = Meas.pure y := fun y => by
    rw [obs_eq]; exact FinDist.expect_pure _ _
  have h2 : ∀ y : Bool, alone (fun _ : Bool => 1 / 2) (Meas.pure y : Meas ℝ Bool) = Real.log 2 :=
    fun y => by
      rw [alone, Meas.expect_pure, one_div, Real.log_inv, entropy_eq_sum, Fintype.sum_bool]
      cases y <;> simp [Meas.pure]
  have h3 : (Meas.expect d.toFinsupp fun _ => Real.log 2) = Real.log 2 := by
    have h : ∑ y ∈ d.toFinsupp.support, d.toFinsupp y = 1 := hd.toFinsupp.2
    rw [Meas.expect, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.sum_mul, h, one_mul]
  rw [cost_eq_alone]
  simp only [h1, h2, h3]
  rw [Meas.bind_pure, entropy_eq_sum, Fintype.sum_bool]

/-- The nearly sure belief is a probability.

* `ε`, `h0`, `h1`: the chance, and the hypotheses that it is between 0 and 1

The result is this fact. -/
theorem nearly_isProb {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : (nearly ε).IsProb := by
  constructor
  · intro p hp
    simp only [nearly, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact sub_nonneg.2 h1
    · exact h0
  · simp [nearly, FinDist.mass]

/-- The weights of the nearly sure belief.

* `ε`: the chance of the second state

The result is `1 - ε` and `ε`. -/
theorem nearly_apply (ε : ℝ) :
    (nearly ε).toFinsupp true = 1 - ε ∧ (nearly ε).toFinsupp false = ε := by
  constructor <;> simp [nearly, FinDist.toFinsupp, FinDist.expect]

end Seen

/-- **The error of a wrong belief is not always at most a constant times its distance from the right
one.** The result is the refutation of `LinearBound`. -/
theorem not_LinearBound : ¬ LinearBound := by
  intro h
  obtain ⟨C, hC⟩ := h Seen.sig Bool Bool Seen.world Seen.see (fun _ => 1 / 2) () ()
    (fun _ => by norm_num) fun y => by rw [Seen.obs_eq]; exact FinDist.isProb_pure y
  set ε := Real.exp (-(2 * |C| + 1)) with hε
  have h0 : 0 < ε := Real.exp_pos _
  have h1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by have := abs_nonneg C; linarith)
  have hlog : Real.negMulLog ε = ε * (2 * |C| + 1) := by
    rw [Real.negMulLog, hε, Real.log_exp]; ring
  obtain ⟨a1, a2⟩ := Seen.nearly_apply ε
  obtain ⟨b1, b2⟩ := Seen.nearly_apply 0
  have key := hC (Seen.nearly ε) (Seen.nearly 0) (Seen.nearly_isProb h0.le h1)
    (Seen.nearly_isProb le_rfl zero_le_one)
  rw [Seen.cost_eq _ (Seen.nearly_isProb h0.le h1),
    Seen.cost_eq _ (Seen.nearly_isProb le_rfl zero_le_one), a1, a2, b1, b2, apart_eq_sum,
    Fintype.sum_bool, a1, a2, b1, b2, sub_zero, Real.negMulLog_one, Real.negMulLog_zero,
    hlog] at key
  have h2 : 0 ≤ Real.negMulLog (1 - ε) := Real.negMulLog_nonneg (by linarith) (by linarith)
  have h3 : ε * (2 * |C| + 1) ≤ |Real.log 2 - (Real.negMulLog (1 - ε) + ε * (2 * |C| + 1))
      - (Real.log 2 - (0 + 0))| := by
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have h4 : |1 - ε - 1| + |ε - 0| = 2 * ε := by
    rw [sub_zero, abs_of_pos h0, show 1 - ε - 1 = -ε by ring, abs_neg, abs_of_pos h0]; ring
  rw [h4] at key
  have h5 : C * (2 * ε) ≤ |C| * (2 * ε) := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  nlinarith

/-! ### A condition under which a constant is enough -/

/-- The function `-t * log t` between a positive number and 1.

* `p`, `hp`: the positive number
* `s`, `t`: two points (implicit)
* `hs`, `hs1`: `s` lies between `p` and 1
* `ht`, `ht1`: `t` lies between `p` and 1

The result: the values differ by at most `1 - log p` times the distance. -/
theorem abs_negMulLog_sub_le_line {p s t : ℝ} (hp : 0 < p) (hs : p ≤ s) (hs1 : s ≤ 1) (ht : p ≤ t)
    (ht1 : t ≤ 1) :
    |Real.negMulLog s - Real.negMulLog t| ≤ (1 - Real.log p) * |s - t| := by
  have key : ∀ a b : ℝ, p ≤ a → a ≤ 1 → p ≤ b → b ≤ 1 →
      Real.negMulLog b - Real.negMulLog a ≤ (1 - Real.log p) * |a - b| := by
    intro a b ha ha1 hb hb1
    have ha0 := hp.trans_le ha
    have h1 := negMulLog_le_tangent (hp.le.trans hb) ha0
    have h2 : Real.log a ≤ 0 := Real.log_nonpos ha0.le ha1
    have h3 : Real.log p ≤ Real.log a := Real.log_le_log hp ha
    have h4 : Real.negMulLog b - Real.negMulLog a ≤ (a - b) * (1 + Real.log a) := by
      simp only [Real.negMulLog] at h1 ⊢; linarith
    refine h4.trans ?_
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h)]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h3)]
    · rw [abs_of_nonneg (sub_nonneg.2 h), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 h)
  rw [abs_le]
  constructor
  · have h := key s t hs hs1 ht ht1
    linarith
  · have h := key t s ht ht1 hs hs1
    rwa [abs_sub_comm t s] at h

/-- **If nothing that can be perceived is unlikely, a constant times the distance is enough.**

* `S`, `X`, `D`, `Ω`: the signature, the states, the laws of waiting times and what is perceived
* `[Fintype Ω]`: only finitely many things can be perceived
* `G`, `see`, `pref`, `B`: the model, what the agent perceives of its moves, the weights that say
  what the agent prefers to perceive and a bound on the logarithms of the preferences
* `e`, `a`: the kind of event and the action
* `d`, `d'`, `hd`, `hd'`: the two beliefs, and the hypotheses that they are probabilities
* `hB`: the hypothesis that the logarithms of the preferences are at most `B` in absolute value
* `hκ`: the hypothesis that what is perceived has a probability in every state that one of the
  beliefs charges
* `s`, `hs`: a positive chance
* `hq`: the hypothesis that everything that can be perceived under one of the beliefs has at least
  this chance under both

The result is the inequality; the constant is `B + log m + 1 - log s`, with `m` things that can be
perceived. -/
theorem cost_sub_le_linear {S : GameSig} {X D Ω : Type} [Fintype Ω] (G : EventGameForm S X ℝ D)
    (see : Sensor S X Ω) (pref : Ω → ℝ) {B : ℝ} (hB : ∀ ω, |Real.log (pref ω)| ≤ B) (e : S.E)
    (a : S.A) {d d' : FinDist ℝ X} (hd : d.IsProb) (hd' : d'.IsProb)
    (hκ : ∀ y, d.toFinsupp y ≠ 0 ∨ d'.toFinsupp y ≠ 0 → (ownObs G see e y a).IsProb)
    {s : ℝ} (hs : 0 < s)
    (hq : ∀ ω, (d.bind fun y => ownObs G see e y a).toFinsupp ω ≠ 0 ∨
      (d'.bind fun y => ownObs G see e y a).toFinsupp ω ≠ 0 →
        s ≤ (d.bind fun y => ownObs G see e y a).toFinsupp ω ∧
          s ≤ (d'.bind fun y => ownObs G see e y a).toFinsupp ω) :
    |efeCostAt G see Real.log pref e d a - efeCostAt G see Real.log pref e d' a|
      ≤ (B + Real.log (Fintype.card Ω) + (1 - Real.log s))
        * apart d.toFinsupp d'.toFinsupp := by
  simp only [FinDist.toFinsupp_bind] at hq
  set q := d.toFinsupp.bind fun y => (ownObs G see e y a).toFinsupp with hqd
  set q' := d'.toFinsupp.bind fun y => (ownObs G see e y a).toFinsupp with hqd'
  have hp : Meas.IsProb q := Meas.IsProb.bind hd.toFinsupp fun y hy =>
    (hκ y (Or.inl (Finsupp.mem_support_iff.1 hy))).toFinsupp
  have hp' : Meas.IsProb q' := Meas.IsProb.bind hd'.toFinsupp fun y hy =>
    (hκ y (Or.inr (Finsupp.mem_support_iff.1 hy))).toFinsupp
  have h1 := weights_of_isProb hp
  have h1' := (weights_of_isProb hp').1
  have hs1 : s ≤ 1 := by
    obtain ⟨ω, -, hω⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.2.trans_ne one_ne_zero)
    exact (hq ω (Or.inl hω)).1.trans (h1.1 ω)
  have hc : 0 ≤ 1 - Real.log s := by linarith [Real.log_nonpos hs.le hs1]
  have hent : |entWith Real.log q - entWith Real.log q'|
      ≤ (1 - Real.log s) * apart d.toFinsupp d'.toFinsupp := by
    rw [entropy_eq_sum, entropy_eq_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (apart_bind_le _ _ _ fun y hy => (hκ y hy).toFinsupp) hc))
    rw [apart_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : q ω ≠ 0 ∨ q' ω ≠ 0
    · exact abs_negMulLog_sub_le_line hs (hq ω h).1 (h1.1 ω) (hq ω h).2 (h1' ω)
    · push Not at h
      rw [h.1, h.2]; simp
  refine (cost_sub_le_entropy G see pref hB e a d d' hκ).trans ?_
  rw [add_mul (B + Real.log (Fintype.card Ω)) (1 - Real.log s)]
  exact add_le_add_right hent _

end BeliefError

end Mind

end SafeAgents
