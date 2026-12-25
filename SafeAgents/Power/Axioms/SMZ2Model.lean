import SafeAgents.Power.Axioms.ParDecidedCap
import SafeAgents.Power.Axioms.SMFirstIPPowClaim
import SafeAgents.Power.Axioms.SMSuffI

/-!
# The powers `λ ld ∑ C^ζ` at the pairs where the capabilities multiply

The object of formula (2) for any factor `λ` and any exponent `ζ`, over the capability in time
`levelCEndGAC ω`, on the SemiMarkov domain (wave 12, task S3TC).

* `selCPaper_capv_parSM`, `levelCEnd_capv_parSM`: the capabilities multiply at a pair with a
  component decided at once, along a matching, with a waypoint at the end of every play and the
  goals of the second component kept (PE2).
* `powIP_add`: there the powers add, for every `λ` and every `ζ`; so (I7-Z), asked at these pairs
  only, says nothing of the sign of `λ`.

The sum form and (I5a) for this object are in `SafeAgents/Power/Axioms/SMZ2Forms.lean`.
-/

namespace SafeAgents

open Set

/-! ### The capabilities multiply at the pair -/

/-- **The capabilities multiply at a pair with a component decided at once** (PE2), for the
capability in time `selCPaper ω`, on the timed part of the SemiMarkov domain (as
`selCPaper_capv_par`).

* `σ₁`, `σ₂`: the two timed situations (implicit)
* `μ`, `κ`: the matching of the movers and its way back (implicit)
* `ω`: the rate of discount
* `hA₁`, `hA₂`: the two situations are admissible
* `hP`: their race product is admissible (`ParAdm`)
* `hμ`: `μ`, `κ` are a matching of the movers
* `hm`: the owner of every event of the second component is matched back to itself
* `hh`: the counted humans of the second are the images of those of the first
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
* `h`: the human (implicit)
* `hmem`: it is a counted human of the first component
* `x₁`, `r`: the pair of start states (implicit)
* `d`: the duration of the event of the first component (implicit)
* `hD`: the second component is decided at once at `r`, and the first takes the time `d > 0`
* `g₁`, `g₂`: the goals (implicit)
* `hg₁`, `hg₂`: they are goals of `h` and of `μ h`
* `hk`: if `g₂` holds at `r`, it holds after every move from `r`

The result is that the capability of `(g₁, g₂)` at `(x₁, r, fresh)` is the product of the
capability of `g₁` at `x₁` and that of `g₂` at `r`. -/
theorem selCPaper_capv_parSM {σ₁ σ₂ : TimedSit ℝ} {μ : σ₁.S.M → σ₂.S.M} {κ : σ₂.S.M → σ₁.S.M}
    (ω : ℝ) (hA₁ : σ₁.Adm) (hA₂ : σ₂.Adm) (hP : σ₁.ParAdm σ₂ μ κ)
    (hμ : GameSig.IsMatching σ₁.S σ₂.S μ κ) (hm : σ₂.W.toEventGameForm.ParMatched μ κ)
    (hh : σ₂.humans = σ₁.humans.map μ) (hwe₁ : σ₁.W.toEventGameForm.WaypointBeforeEnd)
    (hwe₂ : σ₂.W.toEventGameForm.WaypointBeforeEnd) {h : σ₁.S.M} (hmem : h ∈ σ₁.humans)
    {x₁ : σ₁.X} {r : σ₂.X} {d : ℝ} (hD : DecidedPairSM σ₁ σ₂ x₁ r d) {g₁ : σ₁.Γ} {g₂ : σ₂.Γ}
    (hg₁ : (σ₁.H.goals h).carrier g₁) (hg₂ : (σ₂.H.goals (μ h)).carrier g₂)
    (hk : σ₂.target (μ h) g₂ r = true →
      ∀ m, σ₂.W.IsMove m → m.src = r → σ₂.target (μ h) g₂ m.dst = true) :
    (σ₁.par σ₂ μ κ).capv (selCPaper ω) h (g₁, g₂) (x₁, r, .fresh) =
      σ₁.capv (selCPaper ω) h g₁ x₁ * σ₂.capv (selCPaper ω) (μ h) g₂ r := by
  obtain ⟨hd, -, -, hx, hd₁, hd₂, hnt, hl⟩ := hD
  have hr : μ σ₁.r = σ₂.r := by
    have h1 : (σ₁.H.own σ₁.r && σ₂.H.own (μ σ₁.r)) = true := (hP.1.1.robot σ₁.r).2 rfl
    exact (hA₂.1.1.robot _).1 (by simpa using (Bool.and_eq_true_iff.1 h1).2)
  have hmem₂ : μ h ∈ σ₂.humans := hh ▸ List.mem_map_of_mem hmem
  exact parA_decided_cap_of_carrier' hA₁.1.1 hA₁.2 hA₂.1.1 hA₂.2 hμ hm hr hh.symm hwe₁ hwe₂
    hA₁.1.2.1 hA₂.1.2.1 (fun w => WaitLaw.discount ω (expFactor ω) w)
    (by rw [levelCEnd_discount_fixed]; simp [expFactor]) hmem g₁ g₂
    (SemiMarkovSit.levelCEnd_goal hA₂.1 ⟨hmem₂, hg₂⟩ r).1 hd ⟨by simp, hnt, hl, hk⟩
    (fun p hp => by have := hd₂ p hp; linarith) hx (fun p hp => by have := hd₁ p hp; linarith)
    hg₁ hg₂

/-- **The capabilities multiply at a pair with a component decided at once** (PE2), for the
capability `levelCEndGAC ω` (`selCPaper_capv_parSM`; the two objects agree at start states).

* `σ₁`, `σ₂`: the two timed situations (implicit)
* `μ`, `κ`: the matching of the movers and its way back (implicit)
* `ω`: the rate of discount
* `hA₁`, `hA₂`: the two situations are admissible
* `hP`: their race product is admissible (`ParAdm`)
* `hμ`: `μ`, `κ` are a matching of the movers
* `hm`: the owner of every event of the second component is matched back to itself
* `hh`: the counted humans of the second are the images of those of the first
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
* `h`: the human (implicit)
* `hmem`: it is a counted human of the first component
* `x₁`, `r`: the pair of start states (implicit)
* `d`: the duration of the event of the first component (implicit)
* `hD`: the second component is decided at once at `r`, and the first takes the time `d > 0`
* `g₁`, `g₂`: the goals (implicit)
* `hg₁`, `hg₂`: they are goals of `h` and of `μ h`
* `hk`: if `g₂` holds at `r`, it holds after every move from `r`

The result is the equation. -/
theorem levelCEnd_capv_parSM {σ₁ σ₂ : TimedSit ℝ} {μ : σ₁.S.M → σ₂.S.M} {κ : σ₂.S.M → σ₁.S.M}
    (ω : ℝ) (hA₁ : σ₁.Adm) (hA₂ : σ₂.Adm) (hP : σ₁.ParAdm σ₂ μ κ)
    (hμ : GameSig.IsMatching σ₁.S σ₂.S μ κ) (hm : σ₂.W.toEventGameForm.ParMatched μ κ)
    (hh : σ₂.humans = σ₁.humans.map μ) (hwe₁ : σ₁.W.toEventGameForm.WaypointBeforeEnd)
    (hwe₂ : σ₂.W.toEventGameForm.WaypointBeforeEnd) {h : σ₁.S.M} (hmem : h ∈ σ₁.humans)
    {x₁ : σ₁.X} {r : σ₂.X} {d : ℝ} (hD : DecidedPairSM σ₁ σ₂ x₁ r d) {g₁ : σ₁.Γ} {g₂ : σ₂.Γ}
    (hg₁ : (σ₁.H.goals h).carrier g₁) (hg₂ : (σ₂.H.goals (μ h)).carrier g₂)
    (hk : σ₂.target (μ h) g₂ r = true →
      ∀ m, σ₂.W.IsMove m → m.src = r → σ₂.target (μ h) g₂ m.dst = true) :
    (σ₁.par σ₂ μ κ).capv (levelCEndGAC ω) h (g₁, g₂) (x₁, r, .fresh) =
      σ₁.capv (levelCEndGAC ω) h g₁ x₁ * σ₂.capv (levelCEndGAC ω) (μ h) g₂ r := by
  have e : ∀ {σ : TimedSit ℝ} {wc : σ.X → Bool}, σ.AdmAt wc → ∀ (j : σ.S.M) (g : σ.Γ) {x : σ.X},
      σ.start x = true → σ.capv (selCPaper ω) j g x = σ.capv (levelCEndGAC ω) j g x :=
    fun {σ} _ hA j g x hx => selCPaper_val_eq_levelCEnd ω σ.W σ.H σ.π j g
      (levelCEnd_not_sub_of_start σ.W hA.1.1.starts hx)
  have h1 := selCPaper_capv_parSM ω hA₁ hA₂ hP hμ hm hh hwe₁ hwe₂ hmem hD hg₁ hg₂ hk
  rw [e hA₁ h g₁ hD.2.1, e hA₂ (μ h) g₂ hD.2.2.1] at h1
  exact (e hP h (g₁, g₂) (x := (x₁, r, .fresh)) rfl).symm.trans h1

namespace Z2Gadget

/-! ### The object -/

/-- **The power `I = λ ld ∑ C^ζ`** (formula (2) for any factor and exponent), the sum over the
goal set of the human; the rule of the capability object.

* `C`: the capability object over ℝ
* `lam`: the factor `λ`
* `ζ`: the exponent

The result is an individual power object. -/
noncomputable def powIP (C : GACObject ℝ) (lam ζ : ℝ) : IPObject ℝ where
  rule := C.rule
  val := fun {_ _ _ _} W H π h x =>
    lam * Real.logb 2 (∑ᶠ g ∈ {g | (H.goals h).carrier g}, (C.val W H π h g x) ^ ζ)

open Classical in
/-- **The value of the object for listed goals**: `λ ld` of the sum over the set of the goals.

* `σ`: the situation of the SemiMarkov domain
* `C`: the capability object
* `lam`, `ζ`: the factor and the exponent
* `h`: the human (implicit)
* `goals`, `tg`, `vol`: the listed goals of `h`, their targets and volumes (implicit)
* `hL`: these are the goals of `h`
* `x`: the state

The result is the equation. -/
theorem ipv_powIP (σ : SemiMarkovSit ℝ) (C : GACObject ℝ) (lam ζ : ℝ) {h : σ.S.M}
    {goals : List σ.Γ} {tg : σ.Γ → σ.X → Bool} {vol : σ.Γ → ℝ}
    (hL : σ.H.goals h = GoalSet.listed goals tg vol) (x : σ.X) :
    σ.ipv (powIP C lam ζ) h x =
      lam * Real.logb 2 (∑ g ∈ goals.toFinset, (σ.capv C h g x) ^ ζ) := by
  show lam * Real.logb 2 (∑ᶠ g ∈ {g | (σ.H.goals h).carrier g},
    (C.val σ.W σ.H σ.π h g x) ^ ζ) = _
  rw [hL]
  exact congrArg _ (congrArg _ (finsum_mem_listed goals _))

open Classical in
/-- **The sum of the powers is positive** at a start state of an admissible situation, by weak
coverage.

* `ω`: the rate of discount (implicit)
* `hω`: it is not negative
* `ζ`: the exponent
* `σ`: the situation (implicit)
* `hA`: it is admissible
* `h`: the human (implicit)
* `hh`: it is counted
* `goals`, `tg`, `vol`: the listed goals of `h`, their targets and volumes (implicit)
* `hL`: these are the goals of `h`
* `x`: the state (implicit)
* `hx`: it is a start state

The result is the strict inequality. -/
theorem pow_sum_pos {ω : ℝ} (hω : 0 ≤ ω) (ζ : ℝ) {σ : SemiMarkovSit ℝ} (hA : σ.Adm) {h : σ.S.M}
    (hh : h ∈ σ.humans) {goals : List σ.Γ} {tg : σ.Γ → σ.X → Bool} {vol : σ.Γ → ℝ}
    (hL : σ.H.goals h = GoalSet.listed goals tg vol) {x : σ.X} (hx : σ.start x = true) :
    0 < ∑ g ∈ goals.toFinset, (σ.capv (levelCEndGAC ω) h g x) ^ ζ := by
  have hcar : ∀ g, (σ.H.goals h).carrier g ↔ g ∈ goals := fun g => by rw [hL]; exact Iff.rfl
  obtain ⟨g, hg, hpos⟩ := levelCEnd_capv_pos_of_cover hω hA hh hx
  exact (Real.rpow_pos_of_pos hpos ζ).trans_le (Finset.single_le_sum
    (f := fun g => (σ.capv (levelCEndGAC ω) h g x) ^ ζ)
    (fun g' hg' => Real.rpow_nonneg (levelCEnd_capv_nonneg hω hA
      ⟨hh, (hcar g').2 (List.mem_toFinset.1 hg')⟩ hx) ζ) (List.mem_toFinset.2 ((hcar g).1 hg)))

/-- **The powers add at a pair with a component decided at once**, for every factor and exponent:
the capabilities multiply (`levelCEnd_capv_parSM`), the sum over the pairs is the product of the
two sums, and both are positive.

* `ω`: the rate of discount (implicit)
* `hω`: it is not negative
* `lam`, `ζ`: the factor and the exponent
* `σ₁`, `σ₂`: the two timed situations (implicit)
* `μ`, `κ`: the matching of the movers and its way back (implicit)
* `hA₁`, `hA₂`: the two situations are admissible
* `hP`: their race product is admissible (`ParAdm`)
* `hμ`: `μ`, `κ` are a matching of the movers
* `hm`: the owner of every event of the second component is matched back to itself
* `hh`: the counted humans of the second are the images of those of the first
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
* `h`: the human (implicit)
* `hmem`: it is a counted human of the first component
* `x₁`, `r`: the pair of start states (implicit)
* `d`: the duration of the event of the first component (implicit)
* `hD`: the second component is decided at once at `r`, and the first takes the time `d > 0`
* `hk`: every goal of `μ h` that holds at `r` holds after every move from `r`

The result is the equation. -/
theorem powIP_add {ω : ℝ} (hω : 0 ≤ ω) (lam ζ : ℝ) {σ₁ σ₂ : TimedSit ℝ} {μ : σ₁.S.M → σ₂.S.M}
    {κ : σ₂.S.M → σ₁.S.M} (hA₁ : σ₁.Adm) (hA₂ : σ₂.Adm) (hP : σ₁.ParAdm σ₂ μ κ)
    (hμ : GameSig.IsMatching σ₁.S σ₂.S μ κ) (hm : σ₂.W.toEventGameForm.ParMatched μ κ)
    (hh : σ₂.humans = σ₁.humans.map μ) (hwe₁ : σ₁.W.toEventGameForm.WaypointBeforeEnd)
    (hwe₂ : σ₂.W.toEventGameForm.WaypointBeforeEnd) {h : σ₁.S.M} (hmem : h ∈ σ₁.humans)
    {x₁ : σ₁.X} {r : σ₂.X} {d : ℝ} (hD : DecidedPairSM σ₁ σ₂ x₁ r d)
    (hk : ∀ g, (σ₂.H.goals (μ h)).carrier g → σ₂.target (μ h) g r = true →
      ∀ m, σ₂.W.IsMove m → m.src = r → σ₂.target (μ h) g m.dst = true) :
    (σ₁.par σ₂ μ κ).ipv (powIP (levelCEndGAC ω) lam ζ) h (x₁, r, .fresh) =
      σ₁.ipv (powIP (levelCEndGAC ω) lam ζ) h x₁ +
        σ₂.ipv (powIP (levelCEndGAC ω) lam ζ) (μ h) r := by
  classical
  have hmem₂ : μ h ∈ σ₂.humans := hh ▸ List.mem_map_of_mem hmem
  obtain ⟨goals₁, tg₁, vol₁, hL₁⟩ := hA₁.1.1.listed h hmem
  obtain ⟨goals₂, tg₂, vol₂, hL₂⟩ := hA₂.1.1.listed (μ h) hmem₂
  have hc₁ : ∀ g, (σ₁.H.goals h).carrier g ↔ g ∈ goals₁ := fun g => by rw [hL₁]; exact Iff.rfl
  have hc₂ : ∀ g, (σ₂.H.goals (μ h)).carrier g ↔ g ∈ goals₂ := fun g => by
    rw [hL₂]; exact Iff.rfl
  rw [ipv_powIP σ₁.toSemiMarkovSit _ lam ζ hL₁, ipv_powIP σ₂.toSemiMarkovSit _ lam ζ hL₂,
    ← mul_add, ← Real.logb_mul (pow_sum_pos hω ζ hA₁.1 hmem hL₁ hD.2.1).ne'
      (pow_sum_pos hω ζ hA₂.1 hmem₂ hL₂ hD.2.2.1).ne', Finset.sum_mul_sum]
  show lam * Real.logb 2 (∑ᶠ g ∈ {g : σ₁.Γ × σ₂.Γ | (σ₁.H.goals h).carrier g.1 ∧
    (σ₂.H.goals (μ h)).carrier g.2},
      ((σ₁.par σ₂ μ κ).capv (levelCEndGAC ω) h g (x₁, r, .fresh)) ^ ζ) = _
  simp only [hc₁, hc₂]
  rw [finsum_mem_pairs]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun g₁ hg₁ => Finset.sum_congr rfl
    fun g₂ hg₂ => ?_))
  have m₁ := (hc₁ g₁).2 (List.mem_toFinset.1 hg₁)
  have m₂ := (hc₂ g₂).2 (List.mem_toFinset.1 hg₂)
  rw [levelCEnd_capv_parSM ω hA₁ hA₂ hP hμ hm hh hwe₁ hwe₂ hmem hD m₁ m₂ (hk g₂ m₂),
    Real.mul_rpow (levelCEnd_capv_nonneg hω hA₁.1 ⟨hmem, m₁⟩ hD.2.1)
      (levelCEnd_capv_nonneg hω hA₂.1 ⟨hmem₂, m₂⟩ hD.2.2.1)]

end Z2Gadget

end SafeAgents
