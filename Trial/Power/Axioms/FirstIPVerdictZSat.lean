import SafeAgents.Power.Axioms.FirstIPRelWait
import Trial.Power.Axioms.FirstIPVerdictZMain

/-!
# Trial: Formula (2) for individual power meets the axioms that single it out on general models

`FirstTheoremIPZRel` and `FirstTheoremIPZRelRec` hold emptily, so the repair is tested for this:
on `coverageExactDomain`, formula (2) for relevant humans gives (I7-Zf), (I7-Sf) and (I6-Dr)
(`i7zGenFaithful_of_paperForm`, `i7sGenFaithful_of_paperForm`, `i6dGenRel_of_paperForm`), and the
EMPO paper's individual power itself (`genPaperIP`) has the separable form and formula (2).  So the
hypotheses of both parts are met (`firstTheoremIPZFaithful_nonempty`), and for an individual power
of the separable form each of the two sets of axioms is equivalent to formula (2)
(`paperForm_iff`).
-/

namespace SafeAgents

open Set

/-! ### Sums of powers -/

/-- The sum over the pairs of two lists of the powers of products is the product of the sums of the
powers.

* `α`, `β`: the entries (implicit)
* `ζ`: the exponent
* `l₁`, `l₂`: the two lists
* `c`: the summand on the pairs (implicit)
* `u`, `v`: the two factors (implicit)
* `hc`: `c (a, b) = u a * v b` on the entries
* `hu`, `hv`: the factors are not negative on the entries

The result is `∑_{(a, b)} c(a, b)^ζ = (∑_a u(a)^ζ) (∑_b v(b)^ζ)`. -/
theorem sum_rpow_product {α β : Type} (ζ : ℝ) (l₁ : List α) (l₂ : List β) {c : α × β → ℝ}
    {u : α → ℝ} {v : β → ℝ} (hc : ∀ a ∈ l₁, ∀ b ∈ l₂, c (a, b) = u a * v b)
    (hu : ∀ a ∈ l₁, 0 ≤ u a) (hv : ∀ b ∈ l₂, 0 ≤ v b) :
    ((l₁.product l₂).map fun g => c g ^ ζ).sum
      = (l₁.map fun a => u a ^ ζ).sum * (l₂.map fun b => v b ^ ζ).sum := by
  rw [sum_map_product, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  rw [hc a ha b hb, Real.mul_rpow (hu a ha) (hv b hb)]

/-- The sum over a list without repetitions of the indicator of one entry is 1.

* `α`: the entries (implicit)
* `[DecidableEq α]`: entries are compared
* `l`: the list (implicit)
* `hl`: it has no repetitions
* `a`: the entry (implicit)
* `ha`: `a ∈ l`

The result is `∑_{b ∈ l} 1[b = a] = 1`. -/
theorem sum_indicator {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l) :
    (l.map fun b => if b = a then (1 : ℝ) else 0).sum = 1 := by
  rw [← List.sum_toFinset _ hl]
  simp [ha]

/-! ### Formula (2) gives the axioms -/

section Axioms

variable {dr : Discount ℝ} {ω : ℝ} {I : IPObject ℝ}

/-- **Formula (2) for relevant humans gives (I7-Zf)** on `coverageExactDomain`: the capability of a
pair of goals is the product of the capabilities, so the sums of the powers multiply.

* `dr`: the discount of the robot (implicit)
* `ω`: the rate of the humans (implicit)
* `hω`: `0 ≤ ω`
* `I`: the individual power (implicit)
* `hI`: formula (2) for relevant humans

The result is (I7-Zf) for `I`. -/
theorem i7zGenFaithful_of_paperForm (hω : 0 ≤ ω)
    (hI : IPPaperFormGenRel (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
      coverageExactDomain 0) : AxiomI7ZGenFaithful I coverageExactDomain := by
  obtain ⟨lam, ζ, -, -, hI⟩ := hI
  intro S₁ S₂ Γ₁ Γ₂ X₁ X₂ _ _ W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ h x₁ r h₁ h₂ hμ hm hf ht₁ ht₂ hτ₁
    hτ₂ hr hx hx₁ hh₁ hh₂ hP
  obtain ⟨gl₁, hn₁, hgl₁⟩ := h₁.1.1.2.2.1 h
  obtain ⟨gl₂, hn₂, hgl₂⟩ := h₂.1.1.2.2.1 (μ h)
  have hw₁ := h₁.2.unitWeight h₁.1.1.1.form hω
  have hw₂ := h₂.2.unitWeight h₂.1.1.1.form hω
  have hs₁ := one_le_sum_paperGAC dr hw₁ h₁.1.1 h₁.1.2 hh₁ hgl₁ ζ
  have hs₂ := one_le_sum_paperGAC dr hw₂ h₂.1.1 h₂.1.2 hh₂ hgl₂ ζ
  refine (hI (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) h
    (x₁, r, .fresh) (gl₁.product gl₂) hP (List.mem_filter.2 ⟨hh₁, decide_eq_true hh₂⟩)
    (hn₁.product hn₂) fun g =>
      (and_congr (hgl₁ g.1) (hgl₂ g.2)).trans List.pair_mem_product.symm).trans ?_
  rw [hI W₁ H₁ π₁ h x₁ gl₁ h₁ hh₁ hn₁ hgl₁, hI W₂ H₂ π₂ (μ h) r gl₂ h₂ hh₂ hn₂ hgl₂, ← mul_add,
    ← Real.logb_mul (by linarith) (by linarith)]
  refine congrArg (fun S => lam * Real.logb 2 S) (sum_rpow_product ζ gl₁ gl₂
    (fun a ha b hb => ?_) (fun a ha => ?_) fun b hb => ?_)
  · exact paperGAC_par_decided dr ω hμ hm hf.own hf.sub₁ hf.ends₂ ht₁ ht₂ hτ₁ hτ₂ h₁.1.1 h₁.1.2
      h₂.1.1 h₂.1.2 hr hx hx₁ hh₁ hh₂ ((hgl₁ a).2 ha) ((hgl₂ b).2 hb)
  · exact (paperGAC_mem_Icc dr hw₁ h₁.1.1 h₁.1.2 hh₁ ((hgl₁ a).2 ha) x₁).1
  · exact (paperGAC_mem_Icc dr hw₂ h₂.1.1 h₂.1.2 hh₂ ((hgl₂ b).2 hb) r).1

/-- **Formula (2) for relevant humans gives (I7-Sf)** on `coverageExactDomain`.

* `dr`: the discount of the robot (implicit)
* `ω`: the rate of the humans (implicit)
* `hω`: `0 ≤ ω`
* `I`: the individual power (implicit)
* `hI`: formula (2) for relevant humans

The result is (I7-Sf) for `I`. -/
theorem i7sGenFaithful_of_paperForm (hω : 0 ≤ ω)
    (hI : IPPaperFormGenRel (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
      coverageExactDomain 0) : AxiomI7SGenFaithful I coverageExactDomain := by
  obtain ⟨lam, ζ, -, -, hI⟩ := hI
  intro S₁ S₂ Γ₁ Γ₂ X₁ X₂ _ _ W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ h x₁ x₂ h₁ h₂ hμ hm hf ht₁ ht₂
    hτ₁ hτ₂ hst hx hh₁ hh₂ hP
  obtain ⟨gl₁, hn₁, hgl₁⟩ := h₁.1.1.2.2.1 h
  obtain ⟨gl₂, hn₂, hgl₂⟩ := h₂.1.1.2.2.1 (μ h)
  have hw₁ := h₁.2.unitWeight h₁.1.1.1.form hω
  have hw₂ := h₂.2.unitWeight h₂.1.1.1.form hω
  have hs₁ := one_le_sum_paperGAC dr hw₁ h₁.1.1 h₁.1.2 hh₁ hgl₁ ζ
  have hs₂ := one_le_sum_paperGAC dr hw₂ h₂.1.1 h₂.1.2 hh₂ hgl₂ ζ
  refine (hI (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) h
    (x₁, x₂, .fresh) (gl₁.product gl₂) hP (List.mem_filter.2 ⟨hh₁, decide_eq_true hh₂⟩)
    (hn₁.product hn₂) fun g =>
      (and_congr (hgl₁ g.1) (hgl₂ g.2)).trans List.pair_mem_product.symm).trans ?_
  rw [hI W₁ H₁ π₁ h x₁ gl₁ h₁ hh₁ hn₁ hgl₁, hI W₂ H₂ π₂ (μ h) x₂ gl₂ h₂ hh₂ hn₂ hgl₂, ← mul_add,
    ← Real.logb_mul (by linarith) (by linarith)]
  refine congrArg (fun S => lam * Real.logb 2 S) (sum_rpow_product ζ gl₁ gl₂
    (fun a ha b hb => ?_) (fun a ha => ?_) fun b hb => ?_)
  · exact paperGAC_par_static dr ω hf.own hf.sub₁ ht₁ hτ₁ h₁.1.1 h₁.1.2 h₂.1.1 h₂.1.2 (hst x₂) hx
      hh₁ hh₂ ((hgl₁ a).2 ha) ((hgl₂ b).2 hb)
  · exact (paperGAC_mem_Icc dr hw₁ h₁.1.1 h₁.1.2 hh₁ ((hgl₁ a).2 ha) x₁).1
  · exact (paperGAC_mem_Icc dr hw₂ h₂.1.1 h₂.1.2 hh₂ ((hgl₂ b).2 hb) x₂).1

/-- **At a sure wait the sum of the powers is `1 + e^(−ω d ζ)` times the sum after it**, for a
waiting state in a goal of its own: that goal has the capability 1 before and 0 after the wait, the
others are discounted.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `[DecidableEq X]`: states are compared, for the goal of the waiting state
* `W`, `H`, `π`: the triple (implicit)
* `dr`: the discount of the robot
* `ω`: the rate of the humans (implicit)
* `hω`: `0 ≤ ω`
* `ζ`: the exponent (implicit)
* `hζ`: `0 < ζ`
* `hD`: the triple lies in `coverageExactDomain`
* `h`: the human (implicit)
* `x₁`, `x₂`, `d`: the waiting state, the state after it and the duration (implicit)
* `hh`: `h` is relevant at `x₁`
* `hw`: `x₁` waits the time `d` and then moves to `x₂`
* `ho`: `x₁` lies in a goal of its own of `h`
* `gl`: the list of the goals of `h` (implicit)
* `hn`, `hgl`: it has no repetitions and lists the goals

The result is `∑_g C(x₁)^ζ = 1 + (e^(−ω d))^ζ ∑_g C(x₂)^ζ`. -/
theorem sum_rpow_wait {S : GameSig} {Γ X : Type} [DecidableEq X] {W : WorldModel S X ℝ}
    {H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ} {π : Profile S ℝ} (dr : Discount ℝ) {ω : ℝ}
    (hω : 0 ≤ ω) {ζ : ℝ} (hζ : 0 < ζ) (hD : coverageExactDomain W H π) {h : S.M} {x₁ x₂ : X} {d : ℝ}
    (hh : h ∈ H.relevant x₁) (hw : W.toEventGameForm.WaitsThen x₁ x₂ d) (ho : H.OwnGoalAt h x₁)
    {gl : List Γ} (hn : gl.Nodup) (hgl : ∀ g, (H.goals h).carrier g ↔ g ∈ gl) :
    (gl.map fun g =>
        (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x₁ ^ ζ).sum
      = 1 + expFactor ω d ^ ζ * (gl.map fun g =>
        (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x₂ ^ ζ).sum := by
  classical
  obtain ⟨g₀, hg₀, hm₀, hother⟩ := ho
  have hu := hD.2.unitWeight hD.1.1.1.form hω
  -- there is a move from `x₁` to `x₂`, so the rank falls
  have hrank : W.rank x₂ < W.rank x₁ := by
    have hσ := HumanModel.aimed_isPolicy hD.1.2 hD.1.1.2.1 hh (g := g₀) hg₀
      (by rw [(hD.1.1.2.2.2.1 h g₀ hg₀).2]; exact List.mem_singleton.2 rfl : g₀ ∈ _)
    have hP := W.toEventGameForm.moveLaw_isProb hD.1.1.1.form hσ hw.not_terminal
    have hne : ∃ p ∈ (W.toEventGameForm.moveLaw (H.aimed W.toEventGameForm π h g₀) x₁).entries,
        p.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 := hP.2
      rw [FinDist.mass, List.sum_eq_zero fun y hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        exact hall p hp] at h0
      exact zero_ne_one h0
    obtain ⟨p, hp, hp0⟩ := hne
    obtain ⟨hs, hmv, -⟩ := W.toEventGameForm.moveLaw_charges hσ.onMenu ⟨p.2, hp, hp0⟩
    have := hD.1.1.1.form.rank_lt p.1 hmv
    rwa [(hw.lands p.1 hmv hs).1, hs] at this
  rw [← sum_indicator hn ((hgl g₀).1 hg₀), ← List.sum_map_mul_left, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  have hgc := (hgl g).2 hg
  by_cases hgg : g = g₀
  · subst hgg
    have h1 : (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x₁ = 1 := by
      rw [paperGAC_eq_gac dr _ W H π h g hm₀ (hD.1.1.2.2.2.1 h g hgc).2]
      simp [EventGameForm.gac]
    have h2 : (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x₂ = 0 :=
      paperGAC_past dr ω hD.1.1 hD.1.2 hh hgc hm₀ fun y hy => decide_eq_false fun hyx => by
        subst hyx
        exact absurd (hy.trans_lt hrank) (lt_irrefl _)
    rw [h1, h2, Real.one_rpow, Real.zero_rpow hζ.ne', mul_zero, add_zero, ite_eq_left rfl]
  · obtain ⟨tg, hm, hx⟩ := hother g hgc hgg
    rw [paperGAC_wait dr ω hD.1.1 hD.1.2 hh hgc hm hw hx, Real.mul_rpow (expFactor_pos _ _).le
      (paperGAC_mem_Icc dr hu hD.1.1 hD.1.2 hh hgc x₂).1, ite_eq_right hgg, zero_add]

/-- **Formula (2) for relevant humans gives (I6-Dr)** on `coverageExactDomain`: a sure wait takes
the sum of the powers `S` to `1 + e^(−ω d ζ) S`, which keeps the order.

* `dr`: the discount of the robot (implicit)
* `ω`: the rate of the humans (implicit)
* `hω`: `0 ≤ ω`
* `I`: the individual power (implicit)
* `hI`: formula (2) for relevant humans

The result is (I6-Dr) for `I`. -/
theorem i6dGenRel_of_paperForm (hω : 0 ≤ ω)
    (hI : IPPaperFormGenRel (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
      coverageExactDomain 0) : AxiomI6DGenRel I coverageExactDomain := by
  obtain ⟨lam, ζ, hlam, hζ, hI⟩ := hI
  intro S Γ X _ W H π h x₁ x₂ S' Γ' X' _ W' H' π' h' x₁' x₂' d hD hD' hh₁ hh₂ hh₁' hh₂' _ hw hw' ho
    ho' hlt
  obtain ⟨gl, hn, hgl⟩ := hD.1.1.2.2.1 h
  obtain ⟨gl', hn', hgl'⟩ := hD'.1.1.2.2.1 h'
  have hs := one_le_sum_paperGAC dr (hD.2.unitWeight hD.1.1.1.form hω) hD.1.1 hD.1.2 hh₂ hgl ζ
  have hs' := one_le_sum_paperGAC dr (hD'.2.unitWeight hD'.1.1.1.form hω) hD'.1.1 hD'.1.2 hh₂' hgl'
    ζ
  have hc : 0 < expFactor ω d ^ ζ := Real.rpow_pos_of_pos (expFactor_pos _ _) _
  rw [hI W H π h x₂ gl hD hh₂ hn hgl, hI W' H' π' h' x₂' gl' hD' hh₂' hn' hgl'] at hlt
  rw [hI W H π h x₁ gl hD hh₁ hn hgl, hI W' H' π' h' x₁' gl' hD' hh₁' hn' hgl',
    sum_rpow_wait dr hω hζ hD hh₁ hw ho hn hgl, sum_rpow_wait dr hω hζ hD' hh₁' hw' ho' hn' hgl']
  have h1 := (Real.logb_lt_logb_iff one_lt_two (by linarith) (by linarith)).1
    (lt_of_mul_lt_mul_left hlt hlam.le)
  refine mul_lt_mul_of_pos_left ((Real.logb_lt_logb_iff one_lt_two ?_ ?_).2 ?_) hlam
  · have := mul_pos hc (zero_lt_one.trans_le hs)
    linarith
  · have := mul_pos hc (zero_lt_one.trans_le hs')
    linarith
  · have := mul_lt_mul_of_pos_left h1 hc
    linarith

end Axioms

/-! ### The EMPO paper's individual power, and the equivalence -/

/-- **The EMPO paper's individual power (formula (2)) on the general layer**:
`I_h(x) = λ log₂ ∑_g C_h^g(x)^ζ` over the goals of `h` (a finite sum where they are finitely many).
It serves as the example that meets the hypotheses of `FirstTheoremIPZFaithful`.

* `C`: the goal-attainment capability on the general layer (level C)
* `lam`, `ζ`: the factor `λ` and the exponent

The result is an individual power object over ℝ, with the rule of `C`. -/
noncomputable def genPaperIP (C : GACObject ℝ) (lam ζ : ℝ) : IPObject ℝ where
  rule := C.rule
  val := fun {_ _ _ _} W H π h x =>
    lam * Real.logb 2 (∑ᶠ g ∈ {g | (H.goals h).carrier g}, C.val W H π h g x ^ ζ)

/-- The paper's individual power has the sum form with `f x = x^ζ` and `F y = λ log₂ y`, on every
domain.

* `C`: the capability
* `lam`, `ζ`: the factor and the exponent
* `𝒟`: the domain

The result is `IPSumFormGen` for `genPaperIP C lam ζ`. -/
theorem genPaperIP_sumForm (C : GACObject ℝ) (lam ζ : ℝ) (𝒟 : GenDomain ℝ) :
    IPSumFormGen C (genPaperIP C lam ζ) 𝒟 (fun x => x ^ ζ) fun y => lam * Real.logb 2 y := by
  classical
  intro S Γ X W H π h x gl _ hn hgl
  have hs : {g | (H.goals h).carrier g} = (gl.toFinset : Set Γ) := by
    ext g
    simp [hgl g]
  show lam * Real.logb 2 (∑ᶠ g ∈ {g | (H.goals h).carrier g}, C.val W H π h g x ^ ζ) = _
  rw [hs, finsum_mem_coe_finset, List.sum_toFinset _ hn]

/-- **The paper's individual power has the separable form**, on every domain, for `λ, ζ > 0`.

* `C`: the capability
* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`, `hζ`: they are positive
* `𝒟`: the domain

The result is `IPSeparableGen` for `genPaperIP C lam ζ`. -/
theorem genPaperIP_separable (C : GACObject ℝ) {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ)
    (𝒟 : GenDomain ℝ) : IPSeparableGen C (genPaperIP C lam ζ) 𝒟 := by
  refine ⟨fun x => x ^ ζ, fun y => lam * Real.logb 2 y,
    (Real.continuous_rpow_const hζ.le).continuousOn,
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos hζ).mono fun x hx => hx.1,
    Real.zero_rpow hζ.ne', ?_, fun x hx y hy hxy => ?_, genPaperIP_sumForm C lam ζ 𝒟⟩
  · exact continuousOn_const.mul (Real.continuousOn_logb.mono fun x hx => (ne_of_gt hx : x ≠ 0))
  · exact mul_lt_mul_of_pos_left (Real.strictMonoOn_logb one_lt_two hx hy hxy) hlam

/-- **The hypotheses of both parts of `FirstTheoremIPZFaithful` are met** [proved]: for `ω ≥ 0`, any
robot discount and `λ, ζ > 0`, the paper's individual power has the separable form and meets
(I7-Zf), (I7-Sf) and (I6-Dr) on `coverageExactDomain`.  So `firstTheoremIPZFaithful` does not hold
emptily.

* `dr`: the discount of the robot
* `ω`: the rate of the humans (implicit)
* `hω`: `0 ≤ ω`
* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`, `hζ`: they are positive

The result is the conjunction of the separable form and the three axioms. -/
theorem firstTheoremIPZFaithful_nonempty (dr : Discount ℝ) {ω : ℝ} (hω : 0 ≤ ω) {lam ζ : ℝ}
    (hlam : 0 < lam) (hζ : 0 < ζ) :
    let C := paperGAC (RuleFamily.paper dr (Discount.ofRate ω))
    IPSeparableGen C (genPaperIP C lam ζ) coverageExactDomain ∧
      AxiomI7ZGenFaithful (genPaperIP C lam ζ) coverageExactDomain ∧
      AxiomI7SGenFaithful (genPaperIP C lam ζ) coverageExactDomain ∧
      AxiomI6DGenRel (genPaperIP C lam ζ) coverageExactDomain := by
  intro C
  have hI : IPPaperFormGenRel C (genPaperIP C lam ζ) coverageExactDomain 0 :=
    ⟨lam, ζ, hlam, hζ, fun W H π h x gl hD _ hn hgl =>
      genPaperIP_sumForm C lam ζ coverageExactDomain W H π h x gl hD hn hgl⟩
  exact ⟨genPaperIP_separable C hlam hζ _, i7zGenFaithful_of_paperForm hω hI,
    i7sGenFaithful_of_paperForm hω hI, i6dGenRel_of_paperForm hω hI⟩

/-- **For an individual power of the separable form each set of axioms is equivalent to formula
(2)** for relevant humans, on `coverageExactDomain` [proved]: (I7-Zf) alone, and (I7-Sf) with
(I6-Dr).

* `dr`: the discount of the robot
* `ω`: the rate of the humans (implicit)
* `hω`: `0 < ω`
* `I`: the individual power (implicit)
* `hs`: the separable form of `I` for the paper's capability on `coverageExactDomain`

The result is the conjunction of the two equivalences. -/
theorem paperForm_iff (dr : Discount ℝ) {ω : ℝ} (hω : 0 < ω) {I : IPObject ℝ}
    (hs : IPSeparableGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
      coverageExactDomain) :
    (AxiomI7ZGenFaithful I coverageExactDomain ↔
      IPPaperFormGenRel (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
        coverageExactDomain 0) ∧
    (AxiomI7SGenFaithful I coverageExactDomain ∧ AxiomI6DGenRel I coverageExactDomain ↔
      IPPaperFormGenRel (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
        coverageExactDomain 0) :=
  ⟨⟨(firstTheoremIPZFaithful I ω dr hω).1 hs, i7zGenFaithful_of_paperForm hω.le⟩,
    ⟨fun h => (firstTheoremIPZFaithful I ω dr hω).2 hs h.1 h.2, fun h =>
      ⟨i7sGenFaithful_of_paperForm hω.le h, i6dGenRel_of_paperForm hω.le h⟩⟩⟩

end SafeAgents
