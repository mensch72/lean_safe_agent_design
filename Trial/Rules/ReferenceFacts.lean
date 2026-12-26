import Trial.Rules.ConstrainedVerdictsFamily

/-!
# Trial: Lemmas on the versions of the reference: names, common shifts, continuity

What the verdicts by version (`Trial/Rules/ConstrainedVerdictsYes.lean`,
`Trial/Rules/ConstrainedVerdictsNo.lean`) need to know of the references of
`Trial/Rules/ReferenceVersions.lean`.

* `powerChoice_eq_law`: the soft choice for long-term power alone is itself a law of the family, so
  that its continuity, positivity and behaviour under other names follow from those of the family.
* `softMean_eq`: the soft mean is the soft maximum less `(log n)/β`. `softMean_add`,
  `softMax_rename`, `softMean_rename`, `continuous_softMax`, `continuous_softMean`.
* `lt_softMax`: with two actions the soft maximum lies strictly above **every** level after an
  action. `softMean_le`: the soft mean is at most a common upper bound of the levels, and
  `lt_softMean`: it lies above a common lower bound that some action exceeds.
* `own_shift`, `own_rename`: the solutions of `Λ(π_r) = r` shift with the levels and do not read
  names.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### The soft choice for long-term power -/

/-- **The soft choice for long-term power alone is a law of the family**, for other data: with equal
levels after the actions and the assistance values `β_P ℓ a / β_A`, at the reference `L_crit + h`.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point

The result is the equality of the two families of probabilities. -/
theorem powerChoice_eq_law {P : Par} (hP : P.Ok) (c : ChoicePoint A) :
    powerChoice P c = P.law { c with after := fun _ => 0
                                     assist := fun a => P.betaP / P.betaA * c.after a }
      (P.crit + P.band) := by
  have hn : ∀ a ∈ c.menu, P.betaP * c.after a =
      P.net { c with after := fun _ => 0
                     assist := fun a => P.betaP / P.betaA * c.after a } (P.crit + P.band) a +
        P.penalty (P.crit + P.band) * max 0 (P.crit + P.band - 0) := fun a _ => by
    rw [net_high hP _ le_rfl, sub_add_cancel]
    show _ = P.betaA * (P.betaP / P.betaA * c.after a)
    rw [← mul_assoc, mul_div_cancel₀ _ hP.betaA_pos.ne']
  funext a
  have h := congrArg (fun d : FinDist ℝ A => d.toFinsupp a) (boltz_shift _ hn)
  refine h.trans ?_
  exact (congrArg (fun d : FinDist ℝ A => d.toFinsupp a)
    (rule_eq_uncapped P hP.beta_pos (P.crit + P.band) c.menu
      fun a => ((0 : ℝ), P.betaP / P.betaA * c.after a))).symm

/-- The soft choice for long-term power is a law on the menu.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`

The result is `powerChoice P c ∈ lawsOn c.menu`. -/
theorem powerChoice_mem {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) :
    powerChoice P c ∈ lawsOn c.menu := by
  rw [powerChoice_eq_law hP c]
  exact law_mem (c := { c with after := fun _ => 0
                               assist := fun a => P.betaP / P.betaA * c.after a })
    hP.beta_pos hc.ne_nil hc.nodup _

/-- **The first of two actions under the soft choice for long-term power** has the probability
`1/(1 + e^(β_P (ℓ b − ℓ a)))`.

* `A`: the actions
* `P`: the numbers of the rule
* `c`: the choice point, with the menu `[a, b]`
* `a`, `b`: two different actions
* `hab`: `a ≠ b`
* `hm`: the menu is `[a, b]`

The result is that formula. -/
theorem powerChoice_two (P : Par) {c : ChoicePoint A} {a b : A} (hab : a ≠ b)
    (hm : c.menu = [a, b]) :
    powerChoice P c a = Real.sigmoid (P.betaP * c.after a - P.betaP * c.after b) := by
  have hn : [a, b].Nodup := by simp [hab]
  show (boltz c.menu fun b => P.betaP * c.after b).toFinsupp a = _
  rw [hm, boltz_apply hn _ List.mem_cons_self, Real.sigmoid_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [neg_sub, Real.exp_sub]
  have h := Real.exp_pos (P.betaP * c.after a)
  field_simp

/-- The soft choice for long-term power does not change under a shift of the levels.

* `A`: the actions
* `P`: the numbers of the rule
* `c`: the choice point
* `δ`: the shift

The result is the equality of the two families of probabilities. -/
theorem powerChoice_shift (P : Par) (c : ChoicePoint A) (δ : ℝ) :
    powerChoice (P.shift δ) (c.shift δ) = powerChoice P c := by
  have hn : ∀ a ∈ c.menu, P.betaP * (c.after a + δ) = P.betaP * c.after a + P.betaP * δ :=
    fun a _ => mul_add _ _ _
  funext a
  exact congrArg (fun d : FinDist ℝ A => d.toFinsupp a) (boltz_shift _ hn)

/-- Under other names each action keeps its probability under the soft choice for long-term power.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`
* `σ`: the new names
* `l`: the menu in the new names, in any order
* `hl`: `l` is the renamed menu, up to its order

The result is the equality of the two families of probabilities. -/
theorem powerChoice_rename {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) (σ : A ≃ A)
    {l : List A} (hl : l.Perm (c.menu.map σ)) :
    powerChoice P (c.rename σ l) = fun a => powerChoice P c (σ.symm a) := by
  rw [powerChoice_eq_law hP, powerChoice_eq_law hP c]
  exact law_rename (c := { c with after := fun _ => 0
                                  assist := fun a => P.betaP / P.betaA * c.after a })
    hP.beta_pos hc.nodup σ hl _

/-- The soft choice for long-term power is continuous in the levels after the actions.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`

The result is the continuity in the pair `(ℓ, q)`. -/
theorem continuous_powerChoice {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) :
    Continuous fun x : (A → ℝ) × (A → ℝ) =>
      powerChoice P { c with after := x.1, assist := x.2 } := by
  have h0 : ∀ a, Continuous fun x : (A → ℝ) × (A → ℝ) => P.betaP / P.betaA * x.1 a := fun a =>
    continuous_const.mul ((continuous_apply a).comp continuous_fst)
  have h1 : Continuous fun x : (A → ℝ) × (A → ℝ) =>
      ((((fun _ => 0 : A → ℝ), fun a => P.betaP / P.betaA * x.1 a), P.crit + P.band) :
        ((A → ℝ) × (A → ℝ)) × ℝ) :=
    (continuous_const.prodMk (continuous_pi h0)).prodMk continuous_const
  have h2 := (continuous_law hP c hc.ne_nil hc.nodup).comp h1
  refine h2.congr fun x => ?_
  exact (powerChoice_eq_law hP { c with after := x.1, assist := x.2 }).symm

/-! ### Soft maximum and soft mean -/

/-- **The soft mean is the soft maximum less `(log n)/β`.**

* `A`: the actions
* `β`: the exponent
* `l`: the menu, not empty
* `hl`: the list is not empty
* `ℓ`: the levels

The result is that equation. -/
theorem softMean_eq (β : ℝ) {l : List A} (hl : l ≠ []) (ℓ : A → ℝ) :
    softMean β l ℓ = softMax β l ℓ - Real.log l.length / β := by
  have h : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hl (List.length_eq_zero_iff.1 h)
  rw [softMean, softMax, Real.log_div (sum_exp_pos hl _).ne' h]
  ring

/-- The soft mean shifts with the levels.

* `A`: the actions
* `β`: the exponent, not zero
* `hβ`: `β ≠ 0`
* `l`: the menu, not empty
* `hl`: the list is not empty
* `ℓ`: the levels
* `δ`: the shift

The result is `M(ℓ + δ) = M(ℓ) + δ`. -/
theorem softMean_add {β : ℝ} (hβ : β ≠ 0) {l : List A} (hl : l ≠ []) (ℓ : A → ℝ) (δ : ℝ) :
    softMean β l (fun b => ℓ b + δ) = softMean β l ℓ + δ := by
  rw [softMean_eq β hl, softMean_eq β hl, softMax_add hβ hl]
  ring

/-- The soft maximum does not read the names or the order of the actions.

* `A`: the actions
* `β`: the exponent
* `m`: the menu
* `l`: the menu in the new names, in any order
* `ℓ`: the levels
* `σ`: the new names
* `hl`: `l` is the renamed list `m`, up to its order

The result is the equality of the two soft maxima. -/
theorem softMax_rename (β : ℝ) {m l : List A} (ℓ : A → ℝ) (σ : A ≃ A) (hl : l.Perm (m.map σ)) :
    softMax β l (fun a => ℓ (σ.symm a)) = softMax β m ℓ := by
  have h : (l.map fun a => Real.exp (β * ℓ (σ.symm a))).sum =
      (m.map fun b => Real.exp (β * ℓ b)).sum := by
    rw [(hl.map _).sum_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
    show Real.exp (β * ℓ (σ.symm (σ b))) = _
    rw [σ.symm_apply_apply]
  exact congrArg (fun z => 1 / β * Real.log z) h

/-- The soft mean does not read the names or the order of the actions.

* `A`: the actions
* `β`: the exponent
* `m`: the menu, not empty
* `l`: the menu in the new names, in any order
* `hm`: the list is not empty
* `ℓ`: the levels
* `σ`: the new names
* `hl`: `l` is the renamed list `m`, up to its order

The result is the equality of the two soft means. -/
theorem softMean_rename (β : ℝ) {m l : List A} (hm : m ≠ []) (ℓ : A → ℝ) (σ : A ≃ A)
    (hl : l.Perm (m.map σ)) : softMean β l (fun a => ℓ (σ.symm a)) = softMean β m ℓ := by
  have h1 : l.length = m.length := by rw [hl.length_eq, List.length_map]
  have h2 : l ≠ [] := fun h => hm (List.length_eq_zero_iff.1 (by rw [← h1, h, List.length_nil]))
  rw [softMean_eq β h2, softMean_eq β hm, softMax_rename β ℓ σ hl, h1]

/-- The soft maximum is continuous in the levels.

* `A`: the actions
* `β`: the exponent
* `l`: the menu, not empty
* `hl`: the list is not empty

The result is the continuity. -/
theorem continuous_softMax (β : ℝ) {l : List A} (hl : l ≠ []) : Continuous (softMax β l) :=
  continuous_const.mul ((continuous_list_sum l fun b _ =>
    (continuous_const.mul (continuous_apply b)).rexp).log fun _ => (sum_exp_pos hl _).ne')

/-- The soft mean is continuous in the levels.

* `A`: the actions
* `β`: the exponent
* `l`: the menu, not empty
* `hl`: the list is not empty

The result is the continuity. -/
theorem continuous_softMean (β : ℝ) {l : List A} (hl : l ≠ []) : Continuous (softMean β l) :=
  ((continuous_softMax β hl).sub continuous_const).congr fun ℓ => (softMean_eq β hl ℓ).symm

/-- **With two actions the soft maximum lies strictly above every level after an action.**

* `A`: the actions
* `β`: the exponent, positive
* `hβ`: `0 < β`
* `l`: the menu
* `ℓ`: the levels
* `a`, `b`: two different actions of the menu
* `hab`: `a ≠ b`
* `ha`: `a` is on the list
* `hb`: `b` is on the list

The result is `ℓ a < S`. -/
theorem lt_softMax {β : ℝ} (hβ : 0 < β) {l : List A} (ℓ : A → ℝ) {a b : A} (hab : a ≠ b)
    (ha : a ∈ l) (hb : b ∈ l) : ℓ a < softMax β l ℓ := by
  classical
  have h0 : ∀ x ∈ (l.erase a).map fun b => Real.exp (β * ℓ b), 0 ≤ x := fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact (Real.exp_pos _).le
  have h1 : Real.exp (β * ℓ b) ≤ ((l.erase a).map fun b => Real.exp (β * ℓ b)).sum :=
    List.single_le_sum h0 _ (List.mem_map.2 ⟨b, (List.mem_erase_of_ne hab.symm).2 hb, rfl⟩)
  have h2 : (l.map fun b => Real.exp (β * ℓ b)).sum =
      Real.exp (β * ℓ a) + ((l.erase a).map fun b => Real.exp (β * ℓ b)).sum := by
    rw [((List.perm_cons_erase ha).map _).sum_eq, List.map_cons, List.sum_cons]
  have h3 : β * ℓ a < Real.log (l.map fun b => Real.exp (β * ℓ b)).sum := by
    have ha' := Real.exp_pos (β * ℓ a)
    have hb' := Real.exp_pos (β * ℓ b)
    rw [Real.lt_log_iff_exp_lt (by linarith), h2]
    linarith
  rw [softMax, one_div, ← div_eq_inv_mul, lt_div_iff₀ hβ]
  linarith

/-- **The soft mean is at most a common upper bound of the levels.**

* `A`: the actions
* `β`: the exponent, positive
* `hβ`: `0 < β`
* `l`: the menu, not empty
* `hl`: the list is not empty
* `ℓ`: the levels
* `M`: an upper bound of the levels on the menu
* `h`: `M` is at least every level on the list

The result is `softMean β l ℓ ≤ M`. -/
theorem softMean_le {β : ℝ} (hβ : 0 < β) {l : List A} (hl : l ≠ []) {ℓ : A → ℝ} {M : ℝ}
    (h : ∀ a ∈ l, ℓ a ≤ M) : softMean β l ℓ ≤ M := by
  have hn : (0 : ℝ) < l.length := Nat.cast_pos.2 (List.length_pos_iff.2 hl)
  have h1 : (l.map fun b => Real.exp (β * ℓ b)).sum ≤ (l.map fun _ => Real.exp (β * M)).sum :=
    List.sum_le_sum fun a ha => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h a ha) hβ.le)
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at h1
  have h2 : Real.log ((l.map fun b => Real.exp (β * ℓ b)).sum / l.length) ≤ β * M := by
    rw [Real.log_le_iff_le_exp (div_pos (sum_exp_pos hl _) hn), div_le_iff₀ hn]
    linarith
  rw [softMean, one_div, ← div_eq_inv_mul, div_le_iff₀ hβ]
  linarith

/-- **The soft mean lies above a common lower bound of the levels that some action exceeds.**

* `A`: the actions
* `β`: the exponent, positive
* `hβ`: `0 < β`
* `l`: the menu
* `ℓ`: the levels
* `m`: a lower bound of the levels on the menu
* `h`: `m` is at most every level on the list
* `b`: an action of the menu with `m < ℓ b`
* `hb`: `b` is on the list
* `h'`: `m < ℓ b`

The result is `m < softMean β l ℓ`. -/
theorem lt_softMean {β : ℝ} (hβ : 0 < β) {l : List A} {ℓ : A → ℝ} {m : ℝ}
    (h : ∀ a ∈ l, m ≤ ℓ a) {b : A} (hb : b ∈ l) (h' : m < ℓ b) : m < softMean β l ℓ := by
  have hl : l ≠ [] := List.ne_nil_of_mem hb
  have hn : (0 : ℝ) < l.length := Nat.cast_pos.2 (List.length_pos_iff.2 hl)
  have h1 : (l.map fun _ => Real.exp (β * m)).sum < (l.map fun b => Real.exp (β * ℓ b)).sum :=
    List.sum_lt_sum _ _
      (fun a ha => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h a ha) hβ.le))
      ⟨b, hb, Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left h' hβ)⟩
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at h1
  have h2 : β * m < Real.log ((l.map fun b => Real.exp (β * ℓ b)).sum / l.length) := by
    rw [Real.lt_log_iff_exp_lt (div_pos (sum_exp_pos hl _) hn), lt_div_iff₀ hn]
    linarith
  rw [softMean, one_div, ← div_eq_inv_mul, lt_div_iff₀ hβ]
  linarith

/-! ### The solutions of the equation -/

/-- **The solutions shift with the levels.**

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point
* `δ`: the shift
* `r`: a reference

The result is that `r + δ` is a solution after the shift exactly if `r` is one before it. -/
theorem own_shift {P : Par} (hP : 0 < P.beta) (c : ChoicePoint A) (δ r : ℝ) :
    own (P.shift δ) (c.shift δ) (r + δ) ↔ own P c r := by
  show (c.shift δ).present ((P.shift δ).law (c.shift δ) (r + δ)) = r + δ ↔
    c.present (P.law c r) = r
  rw [law_shift hP]
  show c.present (P.law c r) + δ = r + δ ↔ _
  exact add_left_inj δ

/-- **The solutions do not read the names or the order of the actions.**

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`
* `σ`: the new names
* `l`: the menu in the new names, in any order
* `hl`: `l` is the renamed menu, up to its order
* `r`: a reference

The result is that `r` is a solution with the new names exactly if it is one with the old ones. -/
theorem own_rename {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} (hc : c.Ok) (σ : A ≃ A)
    {l : List A} (hl : l.Perm (c.menu.map σ)) (r : ℝ) :
    own P (c.rename σ l) r ↔ own P c r := by
  show c.present (fun a => P.law (c.rename σ l) r (σ a)) = r ↔ c.present (P.law c r) = r
  rw [law_rename hP hc.nodup σ hl]
  simp only [σ.symm_apply_apply]

/-- At and below `L_crit` a solution stays one for all other assistance values.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `q`: other assistance values
* `r`: a reference, at most `L_crit`
* `h`: the reference is at most `L_crit`

The result is the equivalence. -/
theorem own_assist {P : Par} (hP : P.Ok) (c : ChoicePoint A) (q : A → ℝ) {r : ℝ}
    (h : r ≤ P.crit) : own P { c with assist := q } r ↔ own P c r := by
  show c.present (P.law { c with assist := q } r) = r ↔ c.present (P.law c r) = r
  rw [law_low hP c h q]

end SafeAgents.Constrained
