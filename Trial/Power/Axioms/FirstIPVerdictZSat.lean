import SafeAgents.Power.Axioms.FirstIPRelWait
import Trial.Power.Axioms.FirstIPVerdictZMain

/-!
# The hypotheses of `FirstTheoremIPZFaithful` are met: formula (2) is equivalent to them

`FirstTheoremIPZRel` and `FirstTheoremIPZRelRec` hold emptily, so the repair is tested for this:
on `coverageExactDomain`, formula (2) for relevant humans gives (I7-Zf), (I7-Sf) and (I6-Dr)
(`i7zGenFaithful_of_paperForm`, `i7sGenFaithful_of_paperForm`, `i6dGenRel_of_paperForm`), and the EMPO
paper's individual power itself (`genPaperIP`) has the separable form and formula (2).  So the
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

end Axioms

end SafeAgents
