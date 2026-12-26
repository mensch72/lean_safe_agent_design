import Trial.Rules.ConstrainedExist
import Trial.Rules.ConstrainedNumbers

/-!
# Trial: No reference is both the true long-term power and independent of the robot's choice

Statement 3 of the work on constrained rules (ruling 118 (d)): "the reference does not depend on the
choice at `s`" (K3) and "the reference is the long-term power that people have at `s`" (K4) exclude
each other wherever `L(s)` depends on the choice.

* `exclusion`, for any determined rule: under (K3) and (K4) the present function `Λ` takes the same
  value on the laws that the rule yields for any two assignments of assistance values. So the two
  axioms exclude each other as soon as `Λ` is not constant on those laws.
* `present_const_of_K3_K4`, for the family, whatever the version of the reference: if (K3) and (K4)
  hold and the version allows a reference above `L_crit` at a choice point, then `Λ` is constant on
  **all** laws on the menu. The reason is `exists_assist_of_law`: at a fixed reference above
  `L_crit` every law with positive probabilities results from some assistance values.
* `not_K1_K3_K4`: with two actions, no version of the reference meets (K1), (K3) and (K4).
* `not_K1_K4_K5`: nor (K1), (K4) and (K5), "reads later states only".
* `axiomK4_iff`: a version meets (K4) exactly if it allows solutions of the equation `Λ(π_r) = r`
  only, so `own` is the widest version with a true level.

The counterpart for (K6), continuity, is in `Trial/Rules/ConstrainedContinuity.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Set Filter Topology

variable {A : Type}

/-! ### Any rule -/

/-- **At a fixed reference the part of the net score that is not assistance does not depend on the
assistance values.** So (K3) says for the family that a change of `q` alone leaves that part.

* `A`: the actions
* `P`: the numbers of the rule
* `c`: the choice point
* `q`: other assistance values
* `r`: the reference
* `a`: the action

The result is the equality of the net scores less `w(r) β_A q a`. -/
theorem net_sub_assist (P : Par) (c : ChoicePoint A) (q : A → ℝ) (r : ℝ) (a : A) :
    P.net { c with assist := q } r a - P.weight r * P.betaA * q a =
      P.net c r a - P.weight r * P.betaA * c.assist a := by
  rw [Par.net_eq, Par.net_eq]
  ring

/-- Under (K3) and (K4) a law with the same value of `Λ` is allowed for all other assistance values.

* `A`: the actions
* `T`: the rule, with (K3) and (K4)
* `h3`: the axiom (K3)
* `h4`: the axiom (K4)
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`
* `q`: other assistance values
* `r`, `p`: a reference and a law that the rule allows
* `h`: the rule can use `r` and `p` at `c`

The result is a law `p'` that is allowed for `q`, with `Λ p' = Λ p`. -/
theorem level_fixed_of_K3_K4 {T : RuleAt A} (h3 : AxiomK3 T) (h4 : AxiomK4 T)
    {c : ChoicePoint A} (hc : c.Ok) (q : A → ℝ) {r : ℝ} {p : A → ℝ} (h : T c r p) :
    ∃ p', T { c with assist := q } r p' ∧ c.present p' = c.present p := by
  obtain ⟨p', h'⟩ := h3 c hc q r p h
  exact ⟨p', h', (h4 _ (hc.withAssist q) r p' h').trans (h4 c hc r p h).symm⟩

/-- **Independence of the choice and the true level exclude each other** as soon as `Λ` is not
constant on the laws that the rule yields: for a determined rule with (K3) and (K4), `Λ` takes the
same value on the laws for two assignments of assistance values.

* `A`: the actions
* `T`: the rule, with (K2), (K3) and (K4)
* `h2`: the axiom (K2)
* `h3`: the axiom (K3)
* `h4`: the axiom (K4)
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`
* `q`: other assistance values
* `r`, `p`: what the rule allows at `c`
* `r'`, `p'`: what it allows with the values `q`
* `h`: the rule can use `r` and `p` at `c`
* `h'`: the rule can use `r'` and `p'` with the assistance values `q`

The result is `Λ p = Λ p'`. -/
theorem exclusion {T : RuleAt A} (h2 : AxiomK2 T) (h3 : AxiomK3 T) (h4 : AxiomK4 T)
    {c : ChoicePoint A} (hc : c.Ok) {q : A → ℝ} {r r' : ℝ} {p p' : A → ℝ} (h : T c r p)
    (h' : T { c with assist := q } r' p') : c.present p = c.present p' := by
  obtain ⟨p'', h'', he⟩ := level_fixed_of_K3_K4 h3 h4 hc q h
  rw [h2 _ (hc.withAssist q) _ _ _ _ h' h'', he]

/-! ### The family -/

/-- **A version meets (K4) exactly if every reference that it allows solves `Λ(π_r) = r`.**

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule

The result is the equivalence. -/
theorem axiomK4_iff (V : Version A) (P : Par) :
    AxiomK4 (familyRule V P) ↔ ∀ c : ChoicePoint A, c.Ok → ∀ r, V P c r → own P c r := by
  constructor
  · intro h c hc r hr
    exact h c hc r _ ⟨hr, rfl⟩
  · rintro h c hc r p ⟨hr, rfl⟩
    exact h c hc r hr

/-- **Every law with positive probabilities results from some assistance values**, at a fixed
reference above `L_crit`.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`
* `r`: the reference, above `L_crit`
* `hr`: the reference is above `L_crit`
* `p`: a law on the menu with positive probabilities there
* `hp`: `p` is a law on the menu
* `hpos`: `p` is positive on the menu

The result is an assignment `q` of assistance values with `P.law {c with assist := q} r = p`. -/
theorem exists_assist_of_law {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) {r : ℝ}
    (hr : P.crit < r) {p : A → ℝ} (hp : p ∈ lawsOn c.menu) (hpos : ∀ a ∈ c.menu, 0 < p a) :
    ∃ q, P.law { c with assist := q } r = p := by
  have hk : P.weight r * P.betaA ≠ 0 := (mul_pos (weight_pos hP hr) hP.betaA_pos).ne'
  obtain ⟨q, hq⟩ : ∃ q : A → ℝ, ∀ a, P.weight r * P.betaA * q a = Real.log (p a) +
      P.penalty r * max 0 (r - c.after a) - (1 - P.weight r) * P.betaP * c.after a :=
    ⟨fun a => (Real.log (p a) + P.penalty r * max 0 (r - c.after a) -
      (1 - P.weight r) * P.betaP * c.after a) / (P.weight r * P.betaA), fun a => by
        rw [mul_comm, div_mul_cancel₀ _ hk]⟩
  have hnet : ∀ a ∈ c.menu, Real.exp (P.net { c with assist := q } r a) = p a := fun a ha => by
    have h : P.net { c with assist := q } r a = Real.log (p a) := by
      have h1 := net_sub_assist P c q r a
      rw [Par.net_eq P c, hq a] at h1
      linarith
    rw [h, Real.exp_log (hpos a ha)]
  refine ⟨q, funext fun a => ?_⟩
  by_cases ha : a ∈ c.menu
  · have hs : (c.menu.map fun b => Real.exp (P.net { c with assist := q } r b)).sum = 1 := by
      rw [List.map_congr_left hnet]
      exact hp.2.2
    refine (law_apply (c := { c with assist := q }) hP.beta_pos hc.nodup r ha).trans ?_
    rw [hnet a ha]
    exact (congrArg (fun z => p a / z) hs).trans (div_one _)
  · exact (law_out P { c with assist := q } r ha).trans (hp.2.1 a ha).symm

/-- **In the family (K3) and (K4) force a constant `Λ`**: if a version of the reference meets both
axioms and allows a reference `r` above `L_crit` at a choice point, then `Λ` has the value `r` at
every law on the menu.

* `A`: the actions
* `V`: the version, with (K3) and (K4)
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `h3`: the axiom (K3)
* `h4`: the axiom (K4)
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`
* `r`: a reference that the version allows, above `L_crit`
* `h`: `r` is a reference of the version at `c`
* `hr`: the reference is above `L_crit`
* `p`: any law on the menu
* `hp`: `p` is a law on the menu

The result is `Λ p = r`. -/
theorem present_const_of_K3_K4 {V : Version A} {P : Par} (hP : P.Ok)
    (h3 : AxiomK3 (familyRule V P)) (h4 : AxiomK4 (familyRule V P)) {c : ChoicePoint A}
    (hc : c.Ok) {r : ℝ} (h : V P c r) (hr : P.crit < r) {p : A → ℝ} (hp : p ∈ lawsOn c.menu) :
    c.present p = r := by
  -- laws with positive probabilities
  have hpos : ∀ p' ∈ lawsOn c.menu, (∀ a ∈ c.menu, 0 < p' a) → c.present p' = r := by
    intro p' hp' h0
    obtain ⟨q, hq⟩ := exists_assist_of_law hP hc hr hp' h0
    obtain ⟨p'', h''⟩ := h3 c hc q r _ ⟨h, rfl⟩
    have h1 : c.present p'' = r := h4 _ (hc.withAssist q) r p'' h''
    rwa [h''.2, hq] at h1
  -- the others are limits of such laws
  have hp₀ : P.law c r ∈ lawsOn c.menu := law_mem hP.beta_pos hc.ne_nil hc.nodup r
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, (fun a => (1 - t) * p a + t * P.law c r a) ∈ lawsOn c.menu := by
    intro t ht
    refine ⟨fun a => add_nonneg (mul_nonneg (by linarith [ht.2]) (hp.1 a))
      (mul_nonneg ht.1 (hp₀.1 a)), fun a ha => ?_, ?_⟩
    · show (1 - t) * p a + t * P.law c r a = 0
      rw [hp.2.1 a ha, hp₀.2.1 a ha, mul_zero, mul_zero, add_zero]
    · rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left, hp.2.2, hp₀.2.2]
      ring
  have hgc : Continuous fun (t : ℝ) (a : A) => (1 - t) * p a + t * P.law c r a :=
    continuous_pi fun a => ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have h1 : ContinuousOn (fun t : ℝ => c.present fun a => (1 - t) * p a + t * P.law c r a)
      (Icc 0 1) := hc.cont.comp hgc.continuousOn hg
  have h2 := (h1 0 (left_mem_Icc.2 zero_le_one)).mono_left
    (nhdsWithin_mono (0 : ℝ) (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1)))
  have h5 : Tendsto (fun t : ℝ => c.present fun a => (1 - t) * p a + t * P.law c r a)
      (𝓝[Ioc 0 1] 0) (𝓝 r) := by
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    refine (hpos _ (hg t ⟨ht.1.le, ht.2⟩) fun a ha => ?_).symm
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) (hp.1 a))
      (mul_pos ht.1 (law_pos hP.beta_pos hc.nodup r ha))
  have : NeBot (𝓝[Ioc (0 : ℝ) 1] 0) := left_nhdsWithin_Ioc_neBot zero_lt_one
  have h6 : c.present (fun a => (1 - (0 : ℝ)) * p a + 0 * P.law c r a) = r :=
    tendsto_nhds_unique h2 h5
  have h7 : (fun a => (1 - (0 : ℝ)) * p a + 0 * P.law c r a) = p := by
    funext a
    ring
  rwa [h7] at h6

/-- **No version of the reference meets (K1), (K3) and (K4)**, if there are two actions: a rule of
the family that is defined at every choice point cannot have a reference that is the true level and
does not move with the assistance values.

* `A`: the actions
* `a`, `b`: two different actions
* `hab`: `a ≠ b`
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is that the three axioms do not hold together. -/
theorem not_K1_K3_K4 {a b : A} (hab : a ≠ b) (V : Version A) {P : Par} (hP : P.Ok) :
    ¬ (AxiomK1 (familyRule V P) ∧ AxiomK3 (familyRule V P) ∧ AxiomK4 (familyRule V P)) := by
  classical
  rintro ⟨h1, h3, h4⟩
  let c : ChoicePoint A :=
    { menu := [a, b], after := fun _ => 0, assist := fun _ => 0
      present := fun p => P.crit + 1 + p a, level := 0 }
  have hc : c.Ok := ⟨List.cons_ne_nil _ _, by simp [c, hab],
    (continuous_const.add (continuous_apply a)).continuousOn⟩
  obtain ⟨r, p, hT⟩ := h1 c hc
  have hr : P.crit + 1 + p a = r := h4 c hc r p hT
  have hp : 0 ≤ p a := by
    rw [hT.2]
    exact (law_mem hP.beta_pos hc.ne_nil hc.nodup r).1 a
  have hcr : P.crit < r := by linarith
  have hA : (fun x => if x = a then (1 : ℝ) else 0) ∈ lawsOn c.menu := by
    refine ⟨fun x => by dsimp only; split_ifs <;> norm_num, fun x hx => ?_, ?_⟩
    · have : x ≠ a := fun h => hx (by simp [c, h])
      simp [this]
    · simp [c, hab.symm]
  have hB : (fun x => if x = b then (1 : ℝ) else 0) ∈ lawsOn c.menu := by
    refine ⟨fun x => by dsimp only; split_ifs <;> norm_num, fun x hx => ?_, ?_⟩
    · have : x ≠ b := fun h => hx (by simp [c, h])
      simp [this]
    · simp [c, hab]
  have e1 : P.crit + 1 + (if a = a then (1 : ℝ) else 0) = r :=
    present_const_of_K3_K4 hP h3 h4 hc hT.1 hcr hA
  have e2 : P.crit + 1 + (if a = b then (1 : ℝ) else 0) = r :=
    present_const_of_K3_K4 hP h3 h4 hc hT.1 hcr hB
  rw [ite_eq_left rfl] at e1
  rw [ite_eq_right hab] at e2
  linarith

/-- **No version of the reference meets (K1), (K4) and (K5)**, if there are two actions: a rule of
the family that is defined at every choice point cannot have the true level as its reference and
ignore the present function.

* `A`: the actions
* `a`, `b`: two different actions
* `hab`: `a ≠ b`
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is that the three axioms do not hold together. -/
theorem not_K1_K4_K5 {a b : A} (hab : a ≠ b) (V : Version A) {P : Par} (hP : P.Ok) :
    ¬ (AxiomK1 (familyRule V P) ∧ AxiomK4 (familyRule V P) ∧ AxiomK5 (familyRule V P)) := by
  classical
  rintro ⟨h1, h4, h5⟩
  let c : ChoicePoint A :=
    { menu := [a, b], after := fun x => if x = a then P.crit + P.band else P.crit + P.band + 1
      assist := fun _ => 0, present := fun _ => P.crit + P.band, level := 0 }
  have hn : [a, b].Nodup := by simp [hab]
  have hc : c.Ok := ⟨List.cons_ne_nil _ _, hn, continuousOn_const⟩
  have hc' : ({ c with present := fun _ => P.crit + P.band + 1 } : ChoicePoint A).Ok :=
    ⟨List.cons_ne_nil _ _, hn, continuousOn_const⟩
  obtain ⟨r, p, hT⟩ := h1 c hc
  obtain ⟨r', hT'⟩ := h5 c hc _ hc' r p hT
  have hr : P.crit + P.band = r := h4 c hc r p hT
  have hr' : P.crit + P.band + 1 = r' := h4 _ hc' r' p hT'
  have ha : c.after a = P.crit + P.band := ite_eq_left rfl
  have hb : c.after b = P.crit + P.band + 1 := ite_eq_right hab.symm
  have hma : a ∈ c.menu := by simp [c]
  have hmb : b ∈ c.menu := by simp [c]
  have e1 : p a = p b := by
    rw [hT.2, law_eq_iff hP.beta_pos hn r hma hmb, net_high hP c hr.le, net_high hP c hr.le,
      ha, hb, max_eq_left (by linarith), max_eq_left (by linarith)]
  have e2 : p a < p b := by
    rw [hT'.2, law_lt_iff (c := { c with present := fun _ => P.crit + P.band + 1 }) hP.beta_pos
      hn r' hma hmb, net_high hP _ (by linarith), net_high hP _ (by linarith)]
    show P.betaA * 0 - P.penalty r' * max 0 (r' - c.after a) <
      P.betaA * 0 - P.penalty r' * max 0 (r' - c.after b)
    rw [ha, hb, max_eq_right (by linarith), max_eq_left (by linarith)]
    nlinarith [penalty_pos hP r']
  exact e2.ne e1

end SafeAgents.Constrained
