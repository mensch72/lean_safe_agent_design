import Trial.Power.OwnReference.CandidatePolicyHomotopy

/-!
# Negative-infinite-strength limits of finite Boltzmann and constrained laws

The positive-strength limits are in `ParLimits.lean`.  Negating both the strength
and the slope turns maximisers into minimisers and gives the matching limits at
`−∞`, including the residual-score tie breaking.
-/

namespace SafeAgents.Constrained.ParHomotopy

open Filter Topology
open SafeAgents.Constrained

variable {A : Type}

/-- **Limit of a finite Boltzmann law with an affine strength at `−∞`.**  If `a₀`
minimises `α` on the menu `l`, then the law of `t * α b + d b` converges, action by
action, to the law of the residual scores `d` restricted to the minimisers of `α`.
-/
theorem tendsto_boltz_affine_atBot {l : List A} (hn : l.Nodup) (α d : A → ℝ)
    {a₀ : A} (ha₀ : a₀ ∈ l) (hmin : ∀ b ∈ l, α a₀ ≤ α b) (a : A) :
    Tendsto (fun t : ℝ => (boltz l (fun b => t * α b + d b)).toFinsupp a) atBot
      (nhds ((boltz (l.filter fun b => α b = α a₀) d).toFinsupp a)) := by
  have hmax : ∀ b ∈ l, -α b ≤ -α a₀ := fun b hb => neg_le_neg (hmin b hb)
  have h := tendsto_boltz_affine_atTop hn (fun b => -α b) d ha₀ hmax a
  have hcomp := h.comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, neg_mul, mul_neg, neg_neg, neg_inj] using hcomp

/-- **Unique minimiser:** with a strict minimiser `a`, the affine Boltzmann law puts
probability tending to one on `a` as the strength tends to `−∞`. -/
theorem tendsto_boltz_affine_atBot_of_strict {l : List A} (hn : l.Nodup) (α d : A → ℝ)
    {a : A} (ha : a ∈ l) (hstrict : ∀ b ∈ l, b ≠ a → α a < α b) :
    Tendsto (fun t : ℝ => (boltz l (fun b => t * α b + d b)).toFinsupp a) atBot
      (nhds 1) := by
  have hstrict' : ∀ b ∈ l, b ≠ a → -α b < -α a :=
    fun b hb hba => neg_lt_neg (hstrict b hb hba)
  have h := tendsto_boltz_affine_atTop_of_strict hn (fun b => -α b) d ha hstrict'
  have hcomp := h.comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, neg_mul, mul_neg, neg_neg] using hcomp

/-- **As `β_A → −∞`**, at a reference above `crit`, the family concentrates on the
minimisers of the assistance value `q`, with ties broken by the residual score
`−B(r) max(0, r − ℓ) + (1 − w(r)) β_P ℓ`. -/
theorem tendsto_law_betaA_atBot {P : Par} (hP : P.Ok) (c : ChoicePoint A)
    (hc : c.menu.Nodup) (r : ℝ) (hr : P.crit < r)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu) (hmin : ∀ b ∈ c.menu, c.assist a₀ ≤ c.assist b) (a : A) :
    Tendsto (fun t : ℝ => ({ P with betaA := t }).law c r a) atBot
      (nhds ((boltz (c.menu.filter fun b => c.assist b = c.assist a₀)
        (fun b => -P.penalty r * max 0 (r - c.after b) +
          (1 - P.weight r) * P.betaP * c.after b)).toFinsupp a)) := by
  have hw : 0 < P.weight r := weight_pos P hP hr
  set d : A → ℝ := fun b => -P.penalty r * max 0 (r - c.after b) +
      (1 - P.weight r) * P.betaP * c.after b with hddef
  have haff := tendsto_boltz_affine_atBot (l := c.menu) hc c.assist d ha₀ hmin a
  have hcomp := haff.comp (Tendsto.atBot_mul_const hw tendsto_id)
  refine hcomp.congr fun t => ?_
  have hlaw := congrFun (law_withBetaA_eq_boltz P hP.beta_pos c r t) a
  rw [hlaw]
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a) ?_
  funext b
  rw [hddef]
  simp only [id_eq]
  ring_nf

/-- **Unique minimiser of assistance:** if `q a₀` is strictly smaller than `q b` for
all other available actions, then as `β_A → −∞` the probability of `a₀` tends to one
when `r > crit`. -/
theorem tendsto_law_betaA_atBot_of_strict {P : Par} (hP : P.Ok) (c : ChoicePoint A)
    (hc : c.menu.Nodup) (r : ℝ) (hr : P.crit < r)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hstrict : ∀ b ∈ c.menu, b ≠ a₀ → c.assist a₀ < c.assist b) :
    Tendsto (fun t : ℝ => ({ P with betaA := t }).law c r a₀) atBot (nhds 1) := by
  have hw : 0 < P.weight r := weight_pos P hP hr
  set d : A → ℝ := fun b => -P.penalty r * max 0 (r - c.after b) +
      (1 - P.weight r) * P.betaP * c.after b with hddef
  have haff := tendsto_boltz_affine_atBot_of_strict (l := c.menu) hc c.assist d ha₀ hstrict
  have hcomp := haff.comp (Tendsto.atBot_mul_const hw tendsto_id)
  refine hcomp.congr fun t => ?_
  have hlaw := congrFun (law_withBetaA_eq_boltz P hP.beta_pos c r t) a₀
  rw [hlaw]
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a₀) ?_
  funext b
  rw [hddef]
  simp only [id_eq]
  ring_nf

/-- **As `β_P → −∞`**, below `crit + band` the family concentrates on the minimisers
of the long-term power `ℓ`, with ties broken by the residual score
`w(r) β_A q − B(r) max(0, r − ℓ)`. -/
theorem tendsto_law_betaP_atBot {P : Par} (hP : P.Ok) (c : ChoicePoint A)
    (hc : c.menu.Nodup) (r : ℝ) (hr : r < P.crit + P.band)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu) (hmin : ∀ b ∈ c.menu, c.after a₀ ≤ c.after b) (a : A) :
    Tendsto (fun t : ℝ => ({ P with betaP := t }).law c r a) atBot
      (nhds ((boltz (c.menu.filter fun b => c.after b = c.after a₀)
        (fun b => P.weight r * P.betaA * c.assist b -
          P.penalty r * max 0 (r - c.after b))).toFinsupp a)) := by
  have hw : 0 < 1 - P.weight r := by
    have := weight_lt_one P hP hr
    linarith
  set d : A → ℝ := fun b => P.weight r * P.betaA * c.assist b -
      P.penalty r * max 0 (r - c.after b) with hddef
  have haff := tendsto_boltz_affine_atBot (l := c.menu) hc c.after d ha₀ hmin a
  have hcomp := haff.comp (Tendsto.atBot_mul_const hw tendsto_id)
  refine hcomp.congr fun t => ?_
  have hlaw := congrFun (law_withBetaP_eq_boltz P hP.beta_pos c r t) a
  rw [hlaw]
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a) ?_
  funext b
  rw [hddef]
  simp only [id_eq]
  ring_nf

/-- **Unique minimiser of long-term power:** if `ℓ a₀` is strictly smaller than `ℓ b`
for all other available actions, then as `β_P → −∞` the probability of `a₀` tends to
one when `r < crit + band`. -/
theorem tendsto_law_betaP_atBot_of_strict {P : Par} (hP : P.Ok) (c : ChoicePoint A)
    (hc : c.menu.Nodup) (r : ℝ) (hr : r < P.crit + P.band)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hstrict : ∀ b ∈ c.menu, b ≠ a₀ → c.after a₀ < c.after b) :
    Tendsto (fun t : ℝ => ({ P with betaP := t }).law c r a₀) atBot (nhds 1) := by
  have hw : 0 < 1 - P.weight r := by
    have := weight_lt_one P hP hr
    linarith
  set d : A → ℝ := fun b => P.weight r * P.betaA * c.assist b -
      P.penalty r * max 0 (r - c.after b) with hddef
  have haff := tendsto_boltz_affine_atBot_of_strict (l := c.menu) hc c.after d ha₀ hstrict
  have hcomp := haff.comp (Tendsto.atBot_mul_const hw tendsto_id)
  refine hcomp.congr fun t => ?_
  have hlaw := congrFun (law_withBetaP_eq_boltz P hP.beta_pos c r t) a₀
  rw [hlaw]
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a₀) ?_
  funext b
  rw [hddef]
  simp only [id_eq]
  ring_nf

end SafeAgents.Constrained.ParHomotopy

namespace SafeAgents.CandidatePolicyHomotopy

open Filter Topology
open SafeAgents.Constrained
open scoped Classical

/-- At negative infinite strength, a strict minimiser attracts the whole finite
Boltzmann policy: the limit in the product topology is its point mass. -/
theorem tendsto_softmaxPolicy_atBot_of_strict {A : Type} {l : List A}
    (hn : l.Nodup) (q : A → ℝ) {a₀ : A} (ha₀ : a₀ ∈ l)
    (hstrict : ∀ b ∈ l, b ≠ a₀ → q a₀ < q b) :
    Tendsto (softmaxPolicy l q) atBot
      (nhds (fun a => if a = a₀ then 1 else 0)) := by
  classical
  rw [tendsto_pi_nhds]
  intro a
  by_cases ha : a = a₀
  · subst a
    simp only
    have h := SafeAgents.Constrained.ParHomotopy.tendsto_boltz_affine_atBot_of_strict
      (l := l) hn q (fun _ => 0) ha₀ hstrict
    simpa [softmaxPolicy] using h
  · have hmin : ∀ b ∈ l, q a₀ ≤ q b := by
      intro b hb
      by_cases hba : b = a₀
      · subst b
        exact le_rfl
      · exact (hstrict b hb hba).le
    have h := SafeAgents.Constrained.ParHomotopy.tendsto_boltz_affine_atBot
      (l := l) hn q (fun _ => 0) ha₀ hmin a
    have hnot : a ∉ l.filter (fun b => q b = q a₀) := by
      intro hmem
      rw [List.mem_filter] at hmem
      have hlt : q a₀ < q a := hstrict a hmem.1 ha
      have heq : q a = q a₀ := by simpa using hmem.2
      linarith
    rw [boltz_apply_out _ hnot] at h
    simpa [softmaxPolicy, ha] using h

end SafeAgents.CandidatePolicyHomotopy
