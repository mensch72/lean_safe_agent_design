import SafeAgents.Power.Axioms.SMExistsTEv
import SafeAgents.Power.Axioms.SMEvChainPlay
import SafeAgents.Power.Axioms.SMSuffP

/-!
# The compositions with a static component for the object of the level T per event

(T8-S) and (T8-SC) per event for `smEvTP P λ γ η` with the aggregate
`P = smWLogSumPP (smLdSumIP (levelCEndGAC ω) λ_I) κ ξ` of `exists_axiomsPSum`.

* **The plays of the product are lifts** (`TimedSit.par_history_static`,
  `TimedSit.par_isPlay_static`): with a static component, every history of the race product from
  `(u, x₂, fresh)` or `(u, x₂, in₁ none)` is the lift `parLiftHist` of a history of the first
  component.
* **The aggregate along a lift** (`TimedSit.ppv_par_staticLe`): at every start state `(v, x₂,
  fresh)` of the lift the time of `x₂` is not after that of `v`, and the capability and the
  individual power add as at the pair of start states (`TimedSit.par_capv_staticLe`,
  `TimedSit.ipv_par_staticLe`, the statements of `TimedSit.par_capv_static` and
  `smLdSumIP_axiomI7S` with `t₂ x₂ ≤ t₁ v` in place of the equality), so P is moved by `κ ξ c`.
* **T along a lift** (`TimedSit.tpv_par_lift`): every value of P along the play is moved by
  `κ ξ c`, so T is moved by `λ η κ ξ c`; this gives (T8-S) and (T8-SC)
  (`smEvTP_axiomT8S`, `smEvTP_axiomT8SC`). Weak coverage at the start states of the plays of the
  product is not used: the admissibility of the first component covers its start states.
-/

namespace SafeAgents

namespace TimedSit

variable (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M)

/-! ### The histories of the product are lifts -/

/-- **Every history of the product from the phases `fresh` and `in₁ none` is a lift**, with a
static component 2.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hst`: `σ₂` is static
* `x₂`: the state of component 2
* `hist`: the history of the product
* `u`: the state of component 1 at its start
* `φ`: the phase at its start
* `hφ`: `φ` is `fresh` or `in₁ none`
* `hh`: `hist` is a history of the product from `(u, x₂, φ)`

The result is a history `l` of `σ₁` from `u` with `hist = parLiftHist x₂ φ l`. -/
theorem par_history_static (hst : σ₂.IsStatic) (x₂ : σ₂.X) :
    ∀ (hist : List (Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X)) (u : σ₁.X)
      (φ : ParPhase σ₁.S.E σ₁.X σ₂.S.E σ₂.X), (φ = .fresh ∨ φ = .in₁ none) →
      (σ₁.par σ₂ μ κ).W.IsHistory (u, x₂, φ) hist →
      ∃ l, σ₁.W.IsHistory u l ∧ hist = SMEvChain.parLiftHist σ₁ σ₂ μ κ x₂ φ l
  | [], _, _, _, _ => ⟨[], trivial, rfl⟩
  | ⟨src, e, y, a, dst⟩ :: hist, u, φ, hφ, ⟨hsrc, ⟨hpre, hmenu, hland⟩, hh⟩ => by
    subst hsrc
    have hpre' : ((σ₁.par σ₂ μ κ).W.pre (u, x₂, φ)).Charges (e, y) := hpre
    rw [par_pre_static σ₁ σ₂ μ κ hst u x₂ φ hφ, FinDist.charges_map_iff] at hpre'
    obtain ⟨p, hp, hpe⟩ := hpre'
    cases hpe
    change a ∈ (σ₁.W.menuAt p.1 p.2).map (β := (σ₁.par σ₂ μ κ).S.A) Sum.inl at hmenu
    obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.1 hmenu
    have hland' : ((σ₁.par σ₂ μ κ).W.land (Sum.inl p.1) (p.2, x₂, .in₁ none)
        (Sum.inl a₁)).Charges dst := hland
    rw [par_land_in₁] at hland'
    obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 hland'
    obtain ⟨l, hl, rfl⟩ := par_history_static hst x₂ hist x'
      (if σ₁.W.wp p.1 p.2 then .fresh else .in₁ none) (by split_ifs <;> simp) hh
    exact ⟨⟨u, p.1, p.2, a₁, x'⟩ :: l, ⟨rfl, ⟨hp, ha₁, hx'⟩, hl⟩, rfl⟩

/-- **Every play of the product from `(x₁, x₂, fresh)` is the lift of a play of component 1**,
with a static component 2.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hst`: `σ₂` is static
* `x₁`, `x₂`: the states (implicit)
* `hs₁`: `x₁` is a start state of `σ₁`
* `hist`: the play of the product (implicit)
* `hp`: `hist` is a play of the product from `(x₁, x₂, fresh)`

The result is a play `l` of `σ₁` from `x₁` with `hist = parLiftHist x₂ fresh l`. -/
theorem par_isPlay_static (hst : σ₂.IsStatic) {x₁ : σ₁.X} {x₂ : σ₂.X}
    (hs₁ : σ₁.start x₁ = true) {hist : List (Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X)}
    (hp : (σ₁.par σ₂ μ κ).IsPlay (x₁, x₂, .fresh) hist) :
    ∃ l, σ₁.IsPlay x₁ l ∧ hist = SMEvChain.parLiftHist σ₁ σ₂ μ κ x₂ .fresh l := by
  obtain ⟨l, hl, rfl⟩ := par_history_static σ₁ σ₂ μ κ hst x₂ hist x₁ .fresh (Or.inl rfl) hp.2.1
  refine ⟨l, ⟨hs₁, hl, ?_⟩, rfl⟩
  obtain ⟨φ', hφ', he⟩ := SMEvChain.endState_parLiftHist σ₁ σ₂ μ κ x₂ l x₁ .fresh (Or.inl rfl)
  have ht := hp.2.2
  erw [he, SMEvChain.par_isTerminal_static σ₁ σ₂ μ κ hst _ x₂ φ' hφ'] at ht
  exact ht

/-! ### The capability, the power and the aggregate at a later state -/

end TimedSit

/-- **a composition with a static component at a later state**: as `StaticPairSM`, with the time
of `x₂` not after that of `v` in place of the equality of the times.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `v`: the state of the first
* `x₂`: the start state of the second

The result is the proposition that `(v, x₂, fresh)` is a state of such a composition. -/
def StaticPairLeSM (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (v : σ₁.X)
    (x₂ : σ₂.X) : Prop :=
  σ₁.Adm ∧ σ₂.Adm ∧ σ₁.ParAdm σ₂ μ κ ∧ σ₂.IsStatic ∧ σ₁.start v = true ∧
    σ₂.start x₂ = true ∧ σ₂.t x₂ ≤ σ₁.t v ∧ σ₂.humans = σ₁.humans.map μ

/-- **A composition with a static component is one at a later state.**

* `σ₁`, `σ₂`: the two timed situations over ℝ (implicit)
* `μ`, `κ`: the matching of movers and its way back (implicit)
* `x₁`, `x₂`: the start states (implicit)
* `hP`: `StaticPairSM σ₁ σ₂ μ κ x₁ x₂`

The result is `StaticPairLeSM σ₁ σ₂ μ κ x₁ x₂`. -/
theorem StaticPairSM.le {σ₁ σ₂ : TimedSit ℝ} {μ : σ₁.S.M → σ₂.S.M} {κ : σ₂.S.M → σ₁.S.M}
    {x₁ : σ₁.X} {x₂ : σ₂.X} (hP : StaticPairSM σ₁ σ₂ μ κ x₁ x₂) :
    StaticPairLeSM σ₁ σ₂ μ κ x₁ x₂ :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1.ge,
    hP.2.2.2.2.2.2.2⟩

namespace TimedSit

variable (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M)

/-- **the object for a pair of goals at a later state** (`par_capv_static` with
`StaticPairLeSM`): at `(v, x₂, fresh)`, `levelCEndGAC ω` for the pair `(g₁, g₂)` is the object
for `g₁` at `v` in `σ₁` if `g₂` holds at `x₂`, and 0 otherwise.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `ω`: the rate
* `v`, `x₂`: the states (implicit)
* `hP`: `StaticPairLeSM σ₁ σ₂ μ κ v x₂`
* `h`: the counted human (implicit)
* `hh`: `h` is counted in `σ₁`
* `gs₁`, `tg₁`, `vol₁`: the listed goals of `h` in `σ₁`, their targets and volumes (implicit)
* `hL₁`: the goal set of `h` in `σ₁` is that list
* `gs₂`, `tg₂`, `vol₂`: the listed goals of `μ h` in `σ₂` (implicit)
* `hL₂`: the goal set of `μ h` in `σ₂` is that list
* `g₁`: a goal of `h` in `σ₁` (implicit)
* `hg₁`: `g₁` is listed
* `g₂`: a goal of `μ h` in `σ₂` (implicit)
* `hg₂`: `g₂` is listed

The result is `C^{(g₁, g₂)}(v, x₂, fresh) = if g₂ holds at x₂ then C^{g₁}(v) else 0`. -/
theorem par_capv_staticLe (ω : ℝ) {v : σ₁.X} {x₂ : σ₂.X} (hP : StaticPairLeSM σ₁ σ₂ μ κ v x₂)
    {h : σ₁.S.M} (hh : h ∈ σ₁.humans) {gs₁ : List σ₁.Γ} {tg₁ : σ₁.Γ → σ₁.X → Bool}
    {vol₁ : σ₁.Γ → ℝ} (hL₁ : σ₁.H.goals h = GoalSet.listed gs₁ tg₁ vol₁) {gs₂ : List σ₂.Γ}
    {tg₂ : σ₂.Γ → σ₂.X → Bool} {vol₂ : σ₂.Γ → ℝ}
    (hL₂ : σ₂.H.goals (μ h) = GoalSet.listed gs₂ tg₂ vol₂) {g₁ : σ₁.Γ} (hg₁ : g₁ ∈ gs₁)
    {g₂ : σ₂.Γ} (hg₂ : g₂ ∈ gs₂) :
    (σ₁.par σ₂ μ κ).capv (levelCEndGAC ω) h (g₁, g₂) (v, x₂, .fresh)
      = if tg₂ g₂ x₂ then σ₁.capv (levelCEndGAC ω) h g₁ v else 0 := by
  have hown : ∀ i, (σ₁.H.own i && σ₂.H.own (μ i)) = σ₁.H.own i := fun i =>
    Bool.eq_iff_iff.2 ((hP.2.2.1.1.1.robot i).trans (hP.1.1.1.robot i).symm)
  obtain ⟨hA₁, -, hPA, hst, hs₁, -, ht, -⟩ := hP
  have hSM := hPA.1.1
  have hL : (σ₁.par σ₂ μ κ).H.goals h
      = (GoalSet.listed gs₁ tg₁ vol₁).par (GoalSet.listed gs₂ tg₂ vol₂) := by
    change (σ₁.H.goals h).par (σ₂.H.goals (μ h)) = _
    rw [hL₁, hL₂]
  have hmean : ((σ₁.par σ₂ μ κ).H.goals h).meaning (g₁, g₂)
      = .reach (fun x => tg₁ g₁ x.1 && tg₂ g₂ x.2.1) := by
    rw [hL]
    rfl
  have haims : ((σ₁.par σ₂ μ κ).H.goals h).aims (g₁, g₂) = [(g₁, g₂)] := by
    rw [hL]
    rfl
  have hgoal' : (σ₁.par σ₂ μ κ).IsGoal h (g₁, g₂) := ⟨hh, by rw [hL]; exact ⟨hg₁, hg₂⟩⟩
  have hgoal₁ : σ₁.IsGoal h g₁ := ⟨hh, by rw [hL₁]; exact hg₁⟩
  obtain ⟨-, -, hσ'⟩ := SemiMarkovSit.levelCEnd_goal hPA.1 hgoal' (v, x₂, .fresh)
  obtain ⟨-, -, hσ₁⟩ := SemiMarkovSit.levelCEnd_goal hA₁.1 hgoal₁ v
  have hmean₁ : (σ₁.H.goals h).meaning g₁ = .reach (tg₁ g₁) := by
    rw [hL₁]
    rfl
  have haims₁ : (σ₁.H.goals h).aims g₁ = [g₁] := by
    rw [hL₁]
    rfl
  unfold SemiMarkovSit.capv
  rw [levelCEndGAC_val_eq _ _ _ _ _ ω hmean haims
      (levelCEnd_not_sub_of_start _ hSM.starts (x := (v, x₂, .fresh)) rfl),
    levelCEndGAC_val_eq _ _ _ _ _ ω hmean₁ haims₁
      (levelCEnd_not_sub_of_start _ hA₁.1.1.starts hs₁)]
  have hpol : ∀ e y, (σ₁.par σ₂ μ κ).H.aimed (σ₁.par σ₂ μ κ).W.toEventGameForm
      (σ₁.par σ₂ μ κ).π h (g₁, g₂) (Sum.inl e) (y, x₂, .in₁ none)
        = (σ₁.H.aimed σ₁.W.toEventGameForm σ₁.π h g₁ e y).map
          (β := (σ₁.par σ₂ μ κ).S.A) Sum.inl := fun e y =>
    par_closeWith_inl σ₁ σ₂ μ κ hown (σ₁.H.cond h g₁) (σ₂.H.cond (μ h) g₂) e (y, x₂, .in₁ none)
  split_ifs with h2
  · exact par_gac_static σ₁ σ₂ μ κ hA₁ hst hSM.gameWF.rank_lt ω _ hσ'.onMenu _ hσ₁.onMenu x₂
      hpol _ (tg₁ g₁) (fun v φ => by simp [h2]) v ht .fresh (Or.inl rfl)
  · rw [par_gac_static σ₁ σ₂ μ κ hA₁ hst hSM.gameWF.rank_lt ω _ hσ'.onMenu _ hσ₁.onMenu x₂
      hpol _ (fun _ => false) (fun v φ => by simp [h2]) v ht .fresh (Or.inl rfl)]
    exact EventGameForm.gac_false_eq_zero _ hA₁.1.1.gameWF.rank_lt _ _ hσ₁.onMenu _ v le_rfl

/-- **the individual power at a later state of a composition with a static component adds**
(`smLdSumIP_axiomI7S` with `StaticPairLeSM`), for `smLdSumIP (levelCEndGAC ω) λ`.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `ω`, `lam`: the rate and the factor `λ` (implicit)
* `hω`: `0 ≤ ω`
* `v`, `x₂`: the states (implicit)
* `hP`: `StaticPairLeSM σ₁ σ₂ μ κ v x₂`
* `h`: the counted human (implicit)
* `hh`: `h` is counted in `σ₁`

The result is `I_h(v, x₂, fresh) = I_h(v) + I_{μ h}(x₂)`. -/
theorem ipv_par_staticLe {ω lam : ℝ} (hω : 0 ≤ ω) {v : σ₁.X} {x₂ : σ₂.X}
    (hP : StaticPairLeSM σ₁ σ₂ μ κ v x₂) {h : σ₁.S.M} (hh : h ∈ σ₁.humans) :
    (σ₁.par σ₂ μ κ).ipv (smLdSumIP (levelCEndGAC ω) lam) h (v, x₂, .fresh)
      = σ₁.ipv (smLdSumIP (levelCEndGAC ω) lam) h v
        + σ₂.ipv (smLdSumIP (levelCEndGAC ω) lam) (μ h) x₂ := by
  classical
  have hμ : μ h ∈ σ₂.humans := by
    rw [hP.2.2.2.2.2.2.2]
    exact List.mem_map_of_mem hh
  obtain ⟨gs₁, tg₁, vol₁, hL₁⟩ := hP.1.1.1.listed h hh
  obtain ⟨gs₂, tg₂, vol₂, hL₂⟩ := hP.2.1.1.1.listed (μ h) hμ
  have hL : (σ₁.par σ₂ μ κ).H.goals h
      = (GoalSet.listed gs₁ tg₁ vol₁).par (GoalSet.listed gs₂ tg₂ vol₂) := by
    change (σ₁.H.goals h).par (σ₂.H.goals (μ h)) = _
    rw [hL₁, hL₂]
  have hprod : (σ₁.par σ₂ μ κ).ipv (smLdSumIP (levelCEndGAC ω) lam) h (v, x₂, .fresh)
      = lam * Real.logb 2 ((∑ g₁ ∈ gs₁.toFinset, σ₁.capv (levelCEndGAC ω) h g₁ v) *
          ∑ g₂ ∈ gs₂.toFinset, if tg₂ g₂ x₂ then (1 : ℝ) else 0) := by
    show lam * Real.logb 2 (∑ᶠ p ∈ {p | ((σ₁.par σ₂ μ κ).H.goals h).carrier p},
      (σ₁.par σ₂ μ κ).capv (levelCEndGAC ω) h p (v, x₂, .fresh)) = _
    rw [hL]
    show lam * Real.logb 2 (∑ᶠ p ∈ {p : σ₁.Γ × σ₂.Γ | p.1 ∈ gs₁ ∧ p.2 ∈ gs₂},
      (σ₁.par σ₂ μ κ).capv (levelCEndGAC ω) h p (v, x₂, .fresh)) = _
    rw [finsum_mem_pairs, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₂ hg₂ => ?_
    rw [par_capv_staticLe σ₁ σ₂ μ κ ω hP hh hL₁ hL₂ (List.mem_toFinset.1 hg₁)
      (List.mem_toFinset.1 hg₂)]
    split_ifs <;> simp
  have hstat : σ₂.ipv (smLdSumIP (levelCEndGAC ω) lam) (μ h) x₂
      = lam * Real.logb 2 (∑ g₂ ∈ gs₂.toFinset, if tg₂ g₂ x₂ then (1 : ℝ) else 0) := by
    rw [σ₂.ipv_smLdSumIP _ _ hL₂]
    congr 2
    refine Finset.sum_congr rfl fun g₂ hg₂ => ?_
    exact levelCEnd_capv_static hP.2.1 hP.2.2.2.1
      ⟨hμ, by rw [hL₂]; exact List.mem_toFinset.1 hg₂⟩ hL₂ hP.2.2.2.2.2.1
  obtain ⟨-, hS₁⟩ := levelCEnd_sum_capv_pos (σ := σ₁.toSemiMarkovSit) hω hP.1.1 hh hL₁
    hP.2.2.2.2.1
  obtain ⟨-, hS₂⟩ := levelCEnd_sum_capv_pos (σ := σ₂.toSemiMarkovSit) hω hP.2.1.1 hμ hL₂
    hP.2.2.2.2.2.1
  rw [Finset.sum_congr rfl fun g₂ hg₂ => levelCEnd_capv_static hP.2.1 hP.2.2.2.1
    ⟨hμ, by rw [hL₂]; exact List.mem_toFinset.1 hg₂⟩ hL₂ hP.2.2.2.2.2.1] at hS₂
  rw [hprod, hstat, σ₁.ipv_smLdSumIP _ _ hL₁, Real.logb_mul hS₁.ne' hS₂.ne']
  ring

/-- **the aggregate at a later state of a composition with a static component**
(`smWLogSumPP_par_static` with `StaticPairLeSM`), unit weights in `σ₁`: if every counted human
has the power `c` at `x₂` in `σ₂`, the aggregate at `(v, x₂, fresh)` is that at `v` plus `κ ξ c`.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κm`: the matching of movers and its way back
* `ω`, `lam`, `κ`, `ξ`: the parameters of the objects (implicit)
* `hω`: `0 ≤ ω`
* `v`, `x₂`: the states (implicit)
* `hP`: `StaticPairLeSM σ₁ σ₂ μ κm v x₂`
* `hU`: `σ₁` has unit weights
* `hne`: `σ₁` has counted humans
* `c`: the power at `x₂`
* `hc`: every counted human `h` of `σ₁` has the power `c` as `μ h` at `x₂` in `σ₂`

The result is `P(v, x₂, fresh) − P(v) = κ ξ c`. -/
theorem ppv_par_staticLe (μ : σ₁.S.M → σ₂.S.M) (κm : σ₂.S.M → σ₁.S.M) {ω lam κ ξ : ℝ}
    (hω : 0 ≤ ω) {v : σ₁.X} {x₂ : σ₂.X} (hP : StaticPairLeSM σ₁ σ₂ μ κm v x₂) (hU : σ₁.Unit)
    (hne : σ₁.humans ≠ []) (c : ℝ)
    (hc : ∀ h ∈ σ₁.humans, σ₂.ipv (smLdSumIP (levelCEndGAC ω) lam) (μ h) x₂ = c) :
    (σ₁.par σ₂ μ κm).ppv (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ) (v, x₂, .fresh)
      - σ₁.ppv (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ) v = κ * ξ * c := by
  have hrel' : (σ₁.par σ₂ μ κm).H.relevant (v, x₂, .fresh) = σ₁.humans :=
    hP.2.2.1.1.1.relevant_eq _
  have hrel₁ : σ₁.H.relevant v = σ₁.humans := hP.1.1.1.relevant_eq v
  have hw : ∀ h ∈ σ₁.humans, σ₁.H.weight h = 1 := fun h hh => hU v h (hrel₁ ▸ hh)
  rw [SemiMarkovSit.ppv_smWLogSumPP (σ₁.par σ₂ μ κm).toSemiMarkovSit
    (smLdSumIP (levelCEndGAC ω) lam) κ ξ (v, x₂, .fresh),
    SemiMarkovSit.ppv_smWLogSumPP, hrel', hrel₁]
  have e₁ : (σ₁.humans.map fun h => σ₁.H.weight h *
      (2 : ℝ) ^ (-(ξ * σ₁.ipv (smLdSumIP (levelCEndGAC ω) lam) h v)))
      = σ₁.humans.map fun h => (2 : ℝ) ^ (-(ξ * σ₁.ipv (smLdSumIP (levelCEndGAC ω) lam) h v)) :=
    List.map_congr_left fun h hh => by rw [hw h hh, one_mul]
  have e' : (σ₁.humans.map fun h => (σ₁.par σ₂ μ κm).H.weight h *
      (2 : ℝ) ^ (-(ξ * (σ₁.par σ₂ μ κm).ipv (smLdSumIP (levelCEndGAC ω) lam) h (v, x₂, .fresh))))
      = σ₁.humans.map fun h => (2 : ℝ) ^ (-(ξ * c)) *
        (2 : ℝ) ^ (-(ξ * σ₁.ipv (smLdSumIP (levelCEndGAC ω) lam) h v)) := by
    refine List.map_congr_left fun h hh => ?_
    have hw' : (σ₁.par σ₂ μ κm).H.weight h = 1 := hw h hh
    rw [hw', one_mul, ipv_par_staticLe σ₁ σ₂ μ κm hω hP hh, hc h hh, ← Real.rpow_add two_pos]
    ring_nf
  rw [e₁, e', List.sum_map_mul_left, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne'
    (firstP_exp_sum_pos ξ _ hne).ne', Real.logb_rpow two_pos (by norm_num)]
  ring

/-! ### T along a lift -/

/-- **The time does not fall from the start of a history to its start states**.

* `σ`: the timed situation over ℝ
* `hT`: `σ` is timed with fixed waits
* `x`: the start
* `hist`: the history
* `hh`: `hist` is a history from `x`
* `v`: a state (implicit)
* `hv`: `v` lies on `σ.W.startSeq x hist`

The result is `σ.t x ≤ σ.t v`. -/
theorem time_le_of_mem_startSeq (σ : TimedSit ℝ)
    (hT : σ.W.toEventGameForm.Timed WaitLaw.fixed σ.t σ.τ) :
    ∀ (x : σ.X) (hist : List (Move σ.S σ.X)), σ.W.IsHistory x hist →
      ∀ v : σ.X, v ∈ σ.W.startSeq x hist → σ.t x ≤ σ.t v
  | x, [], _, v, hv => by
    simp only [EventGameForm.startSeq, List.filter_nil, List.map_nil, List.mem_singleton] at hv
    rw [hv]
  | x, m :: l, ⟨hsrc, hm, hl⟩, v, hv => by
    have hle : σ.t x ≤ σ.t m.dst := by
      rw [← hsrc]
      by_cases hw : σ.W.wp m.e m.y = true
      · exact hT.time_le hm hw
      · exact ((hT.time m hm).2 (by simpa using hw)).ge
    have ih := time_le_of_mem_startSeq σ hT m.dst l hl
    simp only [EventGameForm.startSeq, List.mem_cons] at hv ih
    rcases hv with rfl | hv
    · exact le_rfl
    · simp only [List.filter_cons] at hv
      split_ifs at hv
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact hle
        · exact hle.trans (ih _ (Or.inr hv))
      · exact hle.trans (ih _ (Or.inr hv))

end TimedSit

/-- **Event pairs of shifted values**: if `f = g + c` and `t' = t` on the list, the event pairs
of `f` and `t'` are those of `g` and `t` with every value shifted by `c`.

* `X`: the states (implicit)
* `f`, `g`, `t`, `t'`: the values and the times
* `c`: the shift
* `l`: the list of states
* `hf`: `f v = g v + c` on `l`
* `ht`: `t' v = t v` on `l`

The result is `eventPairs f t' l = (eventPairs g t l).map (shift by c)`. -/
theorem eventPairs_shift {X : Type} (f g t t' : X → ℝ) (c : ℝ) :
    ∀ l : List X, (∀ v ∈ l, f v = g v + c) → (∀ v ∈ l, t' v = t v) →
      eventPairs f t' l = (eventPairs g t l).map fun p => (p.1 + c, p.2)
  | [], _, _ => rfl
  | [x], hf, _ => by simp [eventPairs, hf x (List.mem_singleton_self x)]
  | x :: y :: l, hf, ht => by
    rw [eventPairs, eventPairs, List.map_cons,
      eventPairs_shift f g t t' c (y :: l) (fun v hv => hf v (List.mem_cons_of_mem _ hv))
        fun v hv => ht v (List.mem_cons_of_mem _ hv),
      hf x List.mem_cons_self, ht x List.mem_cons_self,
      ht y (List.mem_cons_of_mem _ List.mem_cons_self)]

/-- **shifting every value by `δ` adds `λ η δ` to the form**, on a list with a positive sum.

* `lam`, `γ`, `η`: the parameters of the form
* `δ`: the shift
* `ps`: the pairs (implicit)
* `hp`: `0 < smEvE γ η ps`

The result is `smThirdΦ λ γ η (ps shifted by δ) = smThirdΦ λ γ η ps + λ η δ`. -/
theorem smThirdΦ_shift (lam γ η δ : ℝ) {ps : List (ℝ × ℝ)} (hp : 0 < smEvE γ η ps) :
    smThirdΦ lam γ η (ps.map fun p => (p.1 + δ, p.2)) = smThirdΦ lam γ η ps + lam * η * δ := by
  unfold smThirdΦ
  rw [smEvE_shift, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hp.ne',
    Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **the value of the form at one pair of duration 1** is `λ η y`.

* `lam`, `γ`, `η`: the parameters of the form
* `hγ1`: `γ ≠ 1`
* `y`: the value

The result is `smThirdΦ λ γ η [(y, 1)] = λ η y`. -/
theorem smThirdΦ_single (lam γ η : ℝ) (hγ1 : γ ≠ 1) (y : ℝ) :
    smThirdΦ lam γ η [(y, 1)] = lam * η * y := by
  unfold smThirdΦ
  rw [smEvE_cons, Real.rpow_one, div_self (sub_ne_zero.2 (Ne.symm hγ1)),
    show smEvE γ η [] = 0 from rfl, mul_zero, add_zero, one_mul,
    Real.logb_rpow two_pos (by norm_num)]
  ring

namespace TimedSit

/-- **T along the lift of a history in a composition with a static component**: every value of
the aggregate along the lift is moved by `κ ξ c` (`ppv_par_staticLe`), the times are those of
component 1, so T is moved by `λ η κ ξ c`.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κm`: the matching of movers and its way back
* `ω`, `lamI`, `κ`, `ξ`: the parameters of the aggregate (implicit)
* `lam`, `γ`, `η`: the parameters of the form
* `hω`: `0 ≤ ω`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `x₁`, `x₂`: the states (implicit)
* `hP`: `StaticPairLeSM σ₁ σ₂ μ κm x₁ x₂`
* `hU`: `σ₁` has unit weights
* `hne`: `σ₁` has counted humans
* `c`: the power at `x₂`
* `hc`: every counted human `h` of `σ₁` has the power `c` as `μ h` at `x₂` in `σ₂`
* `l`: the history of component 1 (implicit)
* `hl`: `l` is a history of `σ₁` from `x₁`

The result is T of the lift from `(x₁, x₂, fresh)` equal to T of `l` from `x₁` plus
`λ η κ ξ c`. -/
theorem tpv_par_lift (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κm : σ₂.S.M → σ₁.S.M)
    {ω lamI κ ξ : ℝ} (lam γ η : ℝ) (hω : 0 ≤ ω) (hγ : 0 < γ) (hγ1 : γ < 1) {x₁ : σ₁.X}
    {x₂ : σ₂.X} (hP : StaticPairLeSM σ₁ σ₂ μ κm x₁ x₂) (hU : σ₁.Unit) (hne : σ₁.humans ≠ [])
    (c : ℝ) (hc : ∀ h ∈ σ₁.humans, σ₂.ipv (smLdSumIP (levelCEndGAC ω) lamI) (μ h) x₂ = c)
    {l : List (Move σ₁.S σ₁.X)} (hl : σ₁.W.IsHistory x₁ l) :
    (σ₁.par σ₂ μ κm).tpv (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lam γ η)
        (x₁, x₂, .fresh) (SMEvChain.parLiftHist σ₁ σ₂ μ κm x₂ .fresh l)
      = σ₁.tpv (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lam γ η) x₁ l
        + lam * η * (κ * ξ * c) := by
  have hA₁ := hP.1
  rw [tpv_smEvTP _ lam γ η _ hP.2.2.1.2
      (SMEvChain.isHistory_parLiftHist σ₁ σ₂ μ κm hP.2.2.2.1 x₂ l x₁ .fresh (Or.inl rfl) hl),
    tpv_smEvTP _ lam γ η _ hA₁.2 hl]
  have hmem : ∀ v ∈ σ₁.W.startSeq x₁ l, StaticPairLeSM σ₁ σ₂ μ κm v x₂ := fun v hv =>
    ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1,
      SMEvChain.start_of_mem_startSeq hA₁.1.1.starts hl hP.2.2.2.2.1 hv, hP.2.2.2.2.2.1,
      hP.2.2.2.2.2.2.1.trans (time_le_of_mem_startSeq σ₁ hA₁.2 x₁ l hl v hv),
      hP.2.2.2.2.2.2.2⟩
  have hE : eventPairs ((σ₁.par σ₂ μ κm).ppv (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ))
      (σ₁.par σ₂ μ κm).t ((σ₁.par σ₂ μ κm).W.startSeq (x₁, x₂, .fresh)
        (SMEvChain.parLiftHist σ₁ σ₂ μ κm x₂ .fresh l))
      = (eventPairs (σ₁.ppv (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ)) σ₁.t
          (σ₁.W.startSeq x₁ l)).map fun p => (p.1 + κ * ξ * c, p.2) :=
    (congrArg (eventPairs _ _) (SMEvChain.startSeq_parLiftHist σ₁ σ₂ μ κm x₂ x₁ l)).trans
      ((SMEvChain.eventPairs_map _ _ _ _).trans (eventPairs_shift _ _ _ _ _ _
        (fun v hv => by
          have := ppv_par_staticLe σ₁ σ₂ μ κm (κ := κ) (ξ := ξ) hω (hmem v hv) hU hne c hc
          exact eq_add_of_sub_eq' this)
        (fun v hv => by
          show max (σ₁.t v) (σ₂.t x₂) = σ₁.t v
          exact max_eq_left (hmem v hv).2.2.2.2.2.2.1)))
  rw [hE]
  exact smThirdΦ_shift lam γ η _ (smEvE_pos hγ hγ1 (evValid_eventPairs _ _ _
    (by simp [EventGameForm.startSeq]) (startSeq_timeMono hA₁.2 x₁ l hl)))

end TimedSit

/-! ### (T8-S) and (T8-SC) -/

section Compositions

variable {ω lamI κ ξ lam γ η : ℝ}

/-- **T of the empty history at a state of a static situation** is `λ η P(x₂)`.

* `ω`, `lamI`, `κ`, `ξ`, `lam`, `γ`, `η`: the parameters of the objects (implicit)
* `hγ1`: `γ < 1`
* `σ`: the timed situation over ℝ
* `hA`: `σ` is admissible
* `x`: the state

The result is `σ.tpv (smEvTP P λ γ η) x [] = λ η σ.ppv P x`. -/
theorem TimedSit.tpv_smEvTP_nil (hγ1 : γ < 1) (σ : TimedSit ℝ) (hA : σ.Adm) (x : σ.X) :
    σ.tpv (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lam γ η) x []
      = lam * η * σ.ppv (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) x := by
  rw [σ.tpv_smEvTP _ lam γ η hA.2 (x := x) (hist := []) trivial]
  exact smThirdΦ_single lam γ η hγ1.ne _

/-- **(T8-S) per event** for the object with the aggregate of `exists_axiomsPSum`: the play of
the product is the lift of a play of the first component (`TimedSit.par_isPlay_static`), and T
is moved by `λ η κ ξ I_{μ h}(x₂) = λ η P(x₂) = T(x₂, [])` (`TimedSit.tpv_par_lift`).

* `ω`, `lamI`, `κ`, `ξ`, `lam`, `γ`, `η`: the parameters of the objects (implicit)
* `hω`: `0 ≤ ω`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`

The result is `AxiomT8SEv (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) λ_I) κ ξ) λ γ η)`. -/
theorem smEvTP_axiomT8S (hω : 0 ≤ ω) (hγ : 0 < γ) (hγ1 : γ < 1) :
    AxiomT8SEv (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lam γ η) := by
  intro σ₁ σ₂ μ κm h x₁ x₂ hist hP hU₁ hU₂ hh _ hp
  obtain ⟨l, hl, rfl⟩ := σ₁.par_isPlay_static σ₂ μ κm hP.2.2.2.1 hP.2.2.2.2.1 hp
  rw [SMEvChain.parHist₁_parLiftHist,
    TimedSit.tpv_par_lift σ₁ σ₂ μ κm lam γ η hω hγ hγ1 hP.le hU₁ (by rw [hh]; simp)
      (σ₂.ipv (smLdSumIP (levelCEndGAC ω) lamI) (μ h) x₂)
      (fun h' hh' => by rw [hh, List.mem_singleton] at hh'; rw [hh']) hl.2.1,
    TimedSit.tpv_smEvTP_nil hγ1 σ₂ hP.2.1 x₂]
  have hrel₂ : σ₂.H.relevant x₂ = [μ h] := by
    rw [hP.2.1.1.1.relevant_eq x₂, hP.2.2.2.2.2.2.2, hh]
    rfl
  have hw₂ : σ₂.H.weight (μ h) = 1 :=
    hU₂ x₂ (μ h) (by rw [hrel₂]; exact List.mem_singleton_self _)
  rw [SemiMarkovSit.ppv_smWLogSumPP σ₂.toSemiMarkovSit, hrel₂]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw₂, one_mul]
  rw [firstP_negLogb_exp]

/-- **(T8-SC) per event** for the object with the aggregate of `exists_axiomsPSum`: in both
compositions every counted human has the power `λ_I ld k` at the static state
(`smLdSumIP_static_count`), so T is moved by `λ η κ ξ λ_I ld k` in both
(`TimedSit.tpv_par_lift`).

* `ω`, `lamI`, `κ`, `ξ`, `lam`, `γ`, `η`: the parameters of the objects (implicit)
* `hω`: `0 ≤ ω`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`

The result is `AxiomT8SCEv (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) λ_I) κ ξ) λ γ η)`. -/
theorem smEvTP_axiomT8SC (hω : 0 ≤ ω) (hγ : 0 < γ) (hγ1 : γ < 1) :
    AxiomT8SCEv (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lam γ η) := by
  intro σ₁ σ₂ μ κm x₁ x₂ hist σ₁' σ₂' μ' κm' x₁' x₂' hist' k hP hU₁ _ hne _ hp hP' hU₁' _ hne'
    _ hp' _ hk hk'
  obtain ⟨l, hl, rfl⟩ := σ₁.par_isPlay_static σ₂ μ κm hP.2.2.2.1 hP.2.2.2.2.1 hp
  obtain ⟨l', hl', rfl⟩ := σ₁'.par_isPlay_static σ₂' μ' κm' hP'.2.2.2.1 hP'.2.2.2.2.1 hp'
  rw [SMEvChain.parHist₁_parLiftHist, SMEvChain.parHist₁_parLiftHist,
    TimedSit.tpv_par_lift σ₁ σ₂ μ κm lam γ η hω hγ hγ1 hP.le hU₁ hne (lamI * Real.logb 2 k)
      (fun h hh => smLdSumIP_static_count hP.2.1 hP.2.2.2.1 hP.2.2.2.2.2.1 hk
        (by rw [hP.2.2.2.2.2.2.2]; exact List.mem_map_of_mem hh)) hl.2.1,
    TimedSit.tpv_par_lift σ₁' σ₂' μ' κm' lam γ η hω hγ hγ1 hP'.le hU₁' hne'
      (lamI * Real.logb 2 k)
      (fun h hh => smLdSumIP_static_count hP'.2.1 hP'.2.2.2.1 hP'.2.2.2.2.2.1 hk'
        (by rw [hP'.2.2.2.2.2.2.2]; exact List.mem_map_of_mem hh)) hl'.2.1]
  ring

end Compositions

end SafeAgents
