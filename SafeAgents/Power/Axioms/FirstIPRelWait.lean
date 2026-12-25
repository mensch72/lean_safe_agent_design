import SafeAgents.Power.Axioms.FirstIPRelCap

/-!
# The paper's capability at a sure wait

For members of `coverageDomain` whose record satisfies its laws, and a human that is relevant
somewhere:

* `paperGAC_wait`: if `x₁` waits the time `d` under nobody's influence and then moves to `x₂` for
  sure (`EventGameForm.WaitsThen`), a goal that does not contain `x₁` has the capability
  `e^(−ω d) · C(x₂)` at `x₁`;
* `paperGAC_past`: a goal that contains no state of rank at most that of `x` has the capability 0
  at `x`; in particular a goal `{x₁}` at every state reached from `x₁`.
-/

namespace SafeAgents

variable {S : GameSig} {Γ X : Type} {W : WorldModel S X ℝ}
  {H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ} {π : Profile S ℝ}

/-- **The capability at a sure wait is the discounted capability after it**, for a goal that does
not contain the waiting state.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `W`, `H`, `π`: the triple (implicit)
* `dr`, `ω`: the discount of the robot and the rate of the humans
* `hD`, `hH`: the triple lies in `coverageDomain`, with the laws of the record
* `h`, `x₀`: the human, relevant at the state `x₀` (implicit)
* `hh`: `h ∈ H.relevant x₀`
* `g`, `tg`: a goal of `h` and its target states (implicit)
* `hg`, `hm`: `g` is a goal of `h`, and means reaching `tg`
* `x₁`, `x₂`, `d`: the waiting state, the state after it and the duration (implicit)
* `hw`: `x₁` waits the time `d` and then moves to `x₂`
* `hx`: `x₁` is not in `tg`

The result is `C(x₁) = e^(−ω d) C(x₂)`. -/
theorem paperGAC_wait (dr : Discount ℝ) (ω : ℝ) (hD : coverageDomain W H π)
    (hH : H.WF W.toEventGameForm GoalSet.toGoalFamily) {h : S.M} {x₀ : X}
    (hh : h ∈ H.relevant x₀) {g : Γ} {tg : X → Bool} (hg : (H.goals h).carrier g)
    (hm : (H.goals h).meaning g = Meaning.reach tg) {x₁ x₂ : X} {d : ℝ}
    (hw : W.toEventGameForm.WaitsThen x₁ x₂ d) (hx : tg x₁ = false) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x₁
      = expFactor ω d * (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x₂ := by
  have ha := (hD.2.2.2.1 h g hg).2
  have hσ := HumanModel.aimed_isPolicy hH hD.2.1 hh (g := g) hg
    (by rw [ha]; exact List.mem_singleton.2 rfl : g ∈ _)
  have hR := hD.1.form.rank_lt
  rw [paperGAC_eq_gac dr _ W H π h g hm ha]
  set σ := H.aimed W.toEventGameForm π h g with hσdef
  set w := W.toEventGameForm.weight (Discount.ofRate ω).weight with hwdef
  have hgac : ∀ x, W.toEventGameForm.gac w σ tg (fun _ => 0) x
      = if tg x then 1 else W.toEventGameForm.gacBelow w σ tg (fun _ => 0) x := fun _ => rfl
  rw [hgac x₁, hx, ite_eq_right Bool.false_ne_true,
    EventGameForm.gacBelow_eq _ hR w σ hσ.onMenu tg _ x₁, hw.not_terminal,
    ite_eq_right Bool.false_ne_true, zero_add, EventGameForm.moveLawAt,
    FinDist.expect_reweight, FinDist.expect_congr _ _ (fun _ => expFactor ω d *
      W.toEventGameForm.gac w σ tg (fun _ => 0) x₂) fun p hp hne => ?_]
  · have hP := W.toEventGameForm.moveLaw_isProb hD.1.form hσ hw.not_terminal
    have hmass := hP.2
    simp only [FinDist.expect, FinDist.mass, smul_eq_mul] at hmass ⊢
    rw [List.sum_map_mul_right, hmass, one_mul]
  · obtain ⟨hs, hmv, -⟩ := W.toEventGameForm.moveLaw_charges hσ.onMenu ⟨p.2, hp, hne⟩
    obtain ⟨h1, h2, h3⟩ := hw.lands p.1 hmv hs
    have hwt : w p.1 = expFactor ω d := by
      rw [hwdef]
      show (Discount.ofRate ω).weight (W.hold p.1) = _
      rw [h3]
      exact WaitLaw.discount_fixed _ _ _
    have hhit : W.toEventGameForm.hit tg p.1 = tg x₂ := by
      show (W.wp p.1.e p.1.y && tg p.1.dst) = _
      rw [h2, h1, Bool.true_and]
    rw [hwt, hhit, h1, hgac x₂, smul_eq_mul]

/-- **A goal that contains no state of rank at most that of `x` has the capability 0 at `x`**: every
move lowers the rank.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `W`, `H`, `π`: the triple (implicit)
* `dr`, `ω`: the discount of the robot and the rate of the humans
* `hD`, `hH`: the triple lies in `coverageDomain`, with the laws of the record
* `h`, `x₀`: the human, relevant at the state `x₀` (implicit)
* `hh`: `h ∈ H.relevant x₀`
* `g`, `tg`: a goal of `h` and its target states (implicit)
* `hg`, `hm`: `g` is a goal of `h`, and means reaching `tg`
* `x`: the state (implicit)
* `hx`: no state of rank at most `W.rank x` is in `tg`

The result is `C(x) = 0`. -/
theorem paperGAC_past (dr : Discount ℝ) (ω : ℝ) (hD : coverageDomain W H π)
    (hH : H.WF W.toEventGameForm GoalSet.toGoalFamily) {h : S.M} {x₀ : X}
    (hh : h ∈ H.relevant x₀) {g : Γ} {tg : X → Bool} (hg : (H.goals h).carrier g)
    (hm : (H.goals h).meaning g = Meaning.reach tg) {x : X}
    (hx : ∀ y, W.rank y ≤ W.rank x → tg y = false) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x = 0 := by
  have ha := (hD.2.2.2.1 h g hg).2
  have hσ := HumanModel.aimed_isPolicy hH hD.2.1 hh (g := g) hg
    (by rw [ha]; exact List.mem_singleton.2 rfl : g ∈ _)
  have hR := hD.1.form.rank_lt
  rw [paperGAC_eq_gac dr _ W H π h g hm ha]
  set σ := H.aimed W.toEventGameForm π h g with hσdef
  set w := W.toEventGameForm.weight (Discount.ofRate ω).weight with hwdef
  have hB : ∀ n, ∀ z, W.rank z = n → W.rank z ≤ W.rank x →
      W.toEventGameForm.gacBelow w σ tg (fun _ => 0) z = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z hz hzx
      rw [EventGameForm.gacBelow_eq _ hR w σ hσ.onMenu tg _ z, EventGameForm.moveLawAt,
        FinDist.expect_reweight, FinDist.expect_congr _ _ (fun _ => (0 : ℝ)) fun p hp hne => ?_]
      · simp [FinDist.expect]
      · obtain ⟨hs, hmv, -⟩ := W.toEventGameForm.moveLaw_charges hσ.onMenu ⟨p.2, hp, hne⟩
        have hlt : W.rank p.1.dst < W.rank z := hs ▸ hR p.1 hmv
        have hhit : W.toEventGameForm.hit tg p.1 = false := by
          show (W.wp p.1.e p.1.y && tg p.1.dst) = _
          rw [hx _ (hlt.le.trans hzx), Bool.and_false]
        rw [hhit, ite_eq_right Bool.false_ne_true, ih _ (hz ▸ hlt) _ rfl (hlt.le.trans hzx),
          smul_zero]
  show (if tg x then 1 else W.toEventGameForm.gacBelow w σ tg (fun _ => 0) x) = 0
  rw [hx x le_rfl, ite_eq_right Bool.false_ne_true, hB _ x rfl le_rfl]

end SafeAgents
