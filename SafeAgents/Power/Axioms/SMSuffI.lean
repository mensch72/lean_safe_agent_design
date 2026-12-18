import SafeAgents.Power.Axioms.FirstP
import SafeAgents.Power.Axioms.SMSuffStatic

/-!
# An object of level I that meets the hypotheses on the SemiMarkov domain

The object `smLdSumIP C lam`: `λ ld` of the sum of the capabilities of the goals of `h`
(`notes/phase-a-g-semimarkov.md`, Sections 3.3 and 6). With the object of level C
`levelCEndGAC ω`, `ω ≥ 0`, and `λ > 0`, it meets (I1a), (I2a), (I3a), (I4b) and (I7-S) on the
SemiMarkov domain, and it has the logarithmic form `SMIPLogForm` with `φ = id`.

* The sums over listed goals (`finsum_mem_listed`) and the value (`SemiMarkovSit.ipv_smLdSumIP`).
* The capabilities at start states are not negative, and some goal of every counted human has a
  positive one (weak coverage and (C2a)); in a static situation they are 0 or 1
  (`levelCEnd_capv_static`).
* The realised profiles (`smLdSumIP_ipAt`) and the readings (`smLdSumIP_axiomsI`).
* (I7-S): the sum over pairs of goals is the product of the sums (`TimedSit.par_capv_static`), and
  `ld` turns it into a sum (`smLdSumIP_axiomI7S`).
-/

namespace SafeAgents

open Set

/-! ### The object -/

/-- **the logarithm of the summed capabilities**: `I_h(x) = λ ld Σ_g C_h^g(x)`, the sum over the
goals of `h` (a finite sum where they are finitely many, 0 otherwise). The rule is that of `C`.

* `C`: the capability object (level C) over ℝ
* `lam`: the factor `λ`

The result is an individual power object over ℝ. -/
noncomputable def smLdSumIP (C : GACObject ℝ) (lam : ℝ) : IPObject ℝ where
  rule := C.rule
  val := fun {_ _ _ _} W H π h x =>
    lam * Real.logb 2 (∑ᶠ g ∈ {g | (H.goals h).carrier g}, C.val W H π h g x)

open Classical

/-- the sum over the members of a list is the sum over its set of entries.

* `α`: the type of the entries (implicit); its equality is decided classically
* `l`: the list
* `f`: the summand

The result is `∑ᶠ a ∈ {a | a ∈ l}, f a = ∑ a ∈ l.toFinset, f a`. -/
theorem finsum_mem_listed {α : Type} (l : List α) (f : α → ℝ) :
    ∑ᶠ a ∈ {a | a ∈ l}, f a = ∑ a ∈ l.toFinset, f a := by
  rw [show {a | a ∈ l} = ((l.toFinset : Finset α) : Set α) by ext; simp,
    finsum_mem_coe_finset]

/-- the sum over the pairs of members of two lists is the double sum over their sets of entries.

* `α`, `β`: the types of the entries (implicit); their equality is decided classically
* `l₁`, `l₂`: the two lists
* `f`: the summand

The result is `∑ᶠ p ∈ {p | p.1 ∈ l₁ ∧ p.2 ∈ l₂}, f p = Σ_{a ∈ l₁} Σ_{b ∈ l₂} f (a, b)`, over the
sets of entries. -/
theorem finsum_mem_pairs {α β : Type} (l₁ : List α) (l₂ : List β) (f : α × β → ℝ) :
    ∑ᶠ p ∈ {p : α × β | p.1 ∈ l₁ ∧ p.2 ∈ l₂}, f p
      = ∑ a ∈ l₁.toFinset, ∑ b ∈ l₂.toFinset, f (a, b) := by
  rw [show {p : α × β | p.1 ∈ l₁ ∧ p.2 ∈ l₂}
      = ((l₁.toFinset ×ˢ l₂.toFinset : Finset (α × β)) : Set (α × β)) by ext p; simp,
    finsum_mem_coe_finset, Finset.sum_product]

/-- **the value of the object for listed goals**: `λ ld` of the sum over the set of the listed
goals.

* `σ`: the situation of the SemiMarkov domain over ℝ
* `C`: the capability object over ℝ
* `lam`: the factor `λ`
* `h`: the human (implicit)
* `goals`, `tg`, `vol`: the listed goals of `h`, their targets and volumes (implicit)
* `hL`: the goal set of `h` is that list
* `x`: the state

The result is `σ.ipv (smLdSumIP C lam) h x = λ ld Σ_{g ∈ goals.toFinset} C_h^g(x)`. -/
theorem SemiMarkovSit.ipv_smLdSumIP (σ : SemiMarkovSit ℝ) (C : GACObject ℝ) (lam : ℝ)
    {h : σ.S.M} {goals : List σ.Γ} {tg : σ.Γ → σ.X → Bool} {vol : σ.Γ → ℝ}
    (hL : σ.H.goals h = GoalSet.listed goals tg vol) (x : σ.X) :
    σ.ipv (smLdSumIP C lam) h x
      = lam * Real.logb 2 (∑ g ∈ goals.toFinset, σ.capv C h g x) := by
  show lam * Real.logb 2 (∑ᶠ g ∈ {g | (σ.H.goals h).carrier g}, C.val σ.W σ.H σ.π h g x) = _
  rw [hL]
  exact congrArg _ (congrArg _ (finsum_mem_listed goals _))

/-! ### The capabilities at start states -/

/-- **the object `levelCEndGAC ω` at a start state is not negative**, for a goal of a counted
human, `ω ≥ 0`.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`
* `σ`: the situation (implicit)
* `wc`: the states of weak coverage (implicit)
* `hA`: `σ` is admissible with weak coverage at `wc`
* `h`, `g`: the human and the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `0 ≤ σ.capv (levelCEndGAC ω) h g x`. -/
theorem levelCEnd_capv_nonneg {ω : ℝ} (hω : 0 ≤ ω) {σ : SemiMarkovSit ℝ} {wc : σ.X → Bool}
    (hA : σ.AdmAt wc) {h : σ.S.M} {g : σ.Γ} (hg : σ.IsGoal h g) {x : σ.X}
    (hx : σ.start x = true) : 0 ≤ σ.capv (levelCEndGAC ω) h g x := by
  obtain ⟨hm, ha, hσ⟩ := SemiMarkovSit.levelCEnd_goal hA hg x
  unfold SemiMarkovSit.capv
  rw [levelCEndGAC_val_eq _ _ _ _ _ ω hm ha (levelCEnd_not_sub_of_start _ hA.1.starts hx)]
  exact (σ.W.levelCEnd_gac_pos_iff hA.1.gameWF hσ _ _
    (fun m hm => levelCEnd_discount_pos hω (hA.1.gameWF.hold_wf m hm)) x).1

/-- **some goal of a counted human has a positive capability at a start state**, by weak
coverage and (C2a), `ω ≥ 0`.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`
* `σ`: the situation (implicit)
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `hh`: `h` is counted
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is a goal `g` of `h` with `0 < σ.capv (levelCEndGAC ω) h g x`. -/
theorem levelCEnd_capv_pos_of_cover {ω : ℝ} (hω : 0 ≤ ω) {σ : SemiMarkovSit ℝ} (hA : σ.Adm)
    {h : σ.S.M} (hh : h ∈ σ.humans) {x : σ.X} (hx : σ.start x = true) :
    ∃ g, (σ.H.goals h).carrier g ∧ 0 < σ.capv (levelCEndGAC ω) h g x := by
  obtain ⟨g, hg, hpos⟩ := hA.2.2 h hh x hx
  refine ⟨g, hg, lt_of_le_of_ne (levelCEnd_capv_nonneg hω hA ⟨hh, hg⟩ hx) (Ne.symm ?_)⟩
  intro h0
  exact ((levelCEndGAC_axiomC2aSM hω) σ h g x hA ⟨hh, hg⟩ hx).1 h0 hpos

/-- **the sum of the capabilities of the listed goals of a counted human at a start state is
positive**, `ω ≥ 0`.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`
* `σ`: the situation (implicit)
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `hh`: `h` is counted
* `goals`, `tg`, `vol`: the listed goals of `h` (implicit)
* `hL`: the goal set of `h` is that list
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `0 < Σ_{g ∈ goals.toFinset} σ.capv (levelCEndGAC ω) h g x`, every summand not
negative. -/
theorem levelCEnd_sum_capv_pos {ω : ℝ} (hω : 0 ≤ ω) {σ : SemiMarkovSit ℝ} (hA : σ.Adm)
    {h : σ.S.M} (hh : h ∈ σ.humans) {goals : List σ.Γ} {tg : σ.Γ → σ.X → Bool}
    {vol : σ.Γ → ℝ} (hL : σ.H.goals h = GoalSet.listed goals tg vol) {x : σ.X}
    (hx : σ.start x = true) :
    (∀ g ∈ goals.toFinset, 0 ≤ σ.capv (levelCEndGAC ω) h g x) ∧
      0 < ∑ g ∈ goals.toFinset, σ.capv (levelCEndGAC ω) h g x := by
  have hnn : ∀ g ∈ goals.toFinset, 0 ≤ σ.capv (levelCEndGAC ω) h g x := fun g hg =>
    levelCEnd_capv_nonneg hω hA ⟨hh, by rw [hL]; exact List.mem_toFinset.1 hg⟩ hx
  obtain ⟨g, hg, hpos⟩ := levelCEnd_capv_pos_of_cover hω hA hh hx
  rw [hL] at hg
  exact ⟨hnn, lt_of_lt_of_le hpos (Finset.single_le_sum hnn (List.mem_toFinset.2 hg))⟩

/-- **the object in a static situation is 1 on the goals that hold and 0 on the others**, at a
start state, for a listed goal of a counted human.

* `ω`: the rate (implicit)
* `σ`: the timed situation (implicit)
* `hA`: `σ` is admissible
* `hst`: `σ` is static
* `h`, `g`: the human and the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `goals`, `tg`, `vol`: the listed goals of `h` (implicit)
* `hL`: the goal set of `h` is that list
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `σ.capv (levelCEndGAC ω) h g x = if tg g x then 1 else 0`. -/
theorem levelCEnd_capv_static {ω : ℝ} {σ : TimedSit ℝ} (hA : σ.Adm) (hst : σ.IsStatic)
    {h : σ.S.M} {g : σ.Γ} (hg : σ.IsGoal h g) {goals : List σ.Γ} {tg : σ.Γ → σ.X → Bool}
    {vol : σ.Γ → ℝ} (hL : σ.H.goals h = GoalSet.listed goals tg vol) {x : σ.X}
    (hx : σ.start x = true) :
    σ.capv (levelCEndGAC ω) h g x = if tg g x then 1 else 0 := by
  obtain ⟨-, ha, hσ⟩ := SemiMarkovSit.levelCEnd_goal hA.1 hg x
  have hm : (σ.H.goals h).meaning g = .reach (tg g) := by
    rw [hL]
    rfl
  unfold SemiMarkovSit.capv
  rw [levelCEndGAC_val_eq _ _ _ _ _ ω hm ha (levelCEnd_not_sub_of_start _ hA.1.1.starts hx)]
  unfold EventGameForm.gac
  split_ifs with ht
  · rfl
  · rw [EventGameForm.gacBelow_eq _ hA.1.1.gameWF.rank_lt _ _ hσ.onMenu,
      σ.W.toEventGameForm.levelCEnd_expect_moveLawAt_terminal _ _ (hst x)]
    simp

/-! ### The realised profiles and the readings -/

/-- **the realised profiles of the object**: the sum is positive, the entries are not negative,
and the power is `λ ld` of the sum.

* `ω`, `lam`: the rate and the factor `λ` (implicit)
* `hω`: `0 ≤ ω`
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hmv`: `m` is realised with the power `v` (`SMIPAt`)

The result is `0 < Σ m`, `∀ c ∈ m, 0 ≤ c` and `v = λ ld Σ m`. -/
theorem smLdSumIP_ipAt {ω lam : ℝ} (hω : 0 ≤ ω) {m : Multiset ℝ} {v : ℝ}
    (hmv : SMIPAt (levelCEndGAC ω) (smLdSumIP (levelCEndGAC ω) lam) m v) :
    0 < m.sum ∧ (∀ c ∈ m, 0 ≤ c) ∧ v = lam * Real.logb 2 m.sum := by
  obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hnd, hx, rfl, rfl⟩ := hmv
  obtain ⟨hnn, hpos⟩ := levelCEnd_sum_capv_pos hω hA hh hL hx
  rw [List.sum_toFinset _ hnd] at hpos
  rw [Multiset.sum_coe, σ.ipv_smLdSumIP _ _ hL, List.sum_toFinset _ hnd]
  refine ⟨hpos, fun c hc => ?_, rfl⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hc)
  exact hnn g (List.mem_toFinset.2 hg)

/-- **the object meets (I1a), (I2a), (I3a) and (I4b) and has the logarithmic form** on the
SemiMarkov domain, with `levelCEndGAC ω`, `ω ≥ 0`, and `λ > 0`.

(I1a), (I4b) and the form: the power is `λ ld` of the sum of the profile, which an entry 0 does
not change. (I2a): the sums of realised profiles are positive and `ld` is strictly increasing and
continuous there; nearby profiles have nearby sums (`firstP_sum_cont`). (I3a): the common entry
adds the same to both sums.

* `ω`, `lam`: the rate and the factor `λ` (implicit)
* `hω`: `0 ≤ ω`
* `hlam`: `0 < λ`

The result is the conjunction of (I1a), (I2a), (I3a), (I4b) and `SMIPLogForm` for
`levelCEndGAC ω` and `smLdSumIP (levelCEndGAC ω) λ`. -/
theorem smLdSumIP_axiomsI {ω lam : ℝ} (hω : 0 ≤ ω) (hlam : 0 < lam) :
    AxiomI1aSM (levelCEndGAC ω) (smLdSumIP (levelCEndGAC ω) lam) ∧
      AxiomI2aSM (levelCEndGAC ω) (smLdSumIP (levelCEndGAC ω) lam) ∧
      AxiomI3aSM (levelCEndGAC ω) (smLdSumIP (levelCEndGAC ω) lam) ∧
      AxiomI4bSM (levelCEndGAC ω) (smLdSumIP (levelCEndGAC ω) lam) ∧
      SMIPLogForm (levelCEndGAC ω) (smLdSumIP (levelCEndGAC ω) lam) := by
  have hreal := fun {m : Multiset ℝ} {v : ℝ} => smLdSumIP_ipAt (lam := lam) hω (m := m) (v := v)
  have hmono : StrictMonoOn (fun y : ℝ => lam * Real.logb 2 y) (Ioi 0) := fun a ha b _ hab =>
    mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two ha hab) hlam
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  -- (I1a)
  · intro m v v' h₁ h₂
    rw [(hreal h₁).2.2, (hreal h₂).2.2]
  -- (I2a), monotone part
  · intro r x y v w hv hw hxy
    obtain ⟨hS, -, rfl⟩ := hreal hv
    obtain ⟨-, -, rfl⟩ := hreal hw
    rw [Multiset.sum_cons] at hS ⊢
    rw [Multiset.sum_cons]
    exact hmono (mem_Ioi.2 hS) (mem_Ioi.2 (by linarith)) (by linarith)
  -- (I2a), continuous part
  · intro m v hmv ε hε
    obtain ⟨hS, -, rfl⟩ := hreal hmv
    obtain ⟨η, hη, hlog⟩ := Metric.continuousAt_iff.1
      (continuousAt_const.mul (Real.continuousAt_logb (b := 2) hS.ne')) ε hε
    obtain ⟨δ, hδ, hnear⟩ := firstP_sum_cont (g := id) (S := univ) continuousOn_id
      (m := m) (fun _ _ => mem_univ _) hη
    refine ⟨δ, hδ, fun m' v' hm'v' hn => ?_⟩
    obtain ⟨-, -, rfl⟩ := hreal hm'v'
    have h1 := hnear m' hn fun _ _ => mem_univ _
    rw [Multiset.map_id, Multiset.map_id] at h1
    have := hlog (by rw [Real.dist_eq]; exact h1)
    rwa [Real.dist_eq] at this
  -- (I3a)
  · intro r₁ r₂ z z' v₁ v₂ v₁' v₂' _ h₁ h₂ h₁' h₂'
    obtain ⟨hS₁, -, rfl⟩ := hreal h₁
    obtain ⟨hS₂, -, rfl⟩ := hreal h₂
    obtain ⟨hS₁', -, rfl⟩ := hreal h₁'
    obtain ⟨hS₂', -, rfl⟩ := hreal h₂'
    rw [Multiset.sum_cons] at hS₁ hS₂ hS₁' hS₂' ⊢
    rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons,
      hmono.lt_iff_lt (mem_Ioi.2 hS₁) (mem_Ioi.2 hS₂),
      hmono.lt_iff_lt (mem_Ioi.2 hS₁') (mem_Ioi.2 hS₂')]
    constructor <;> intro h <;> linarith
  -- (I4b)
  · intro m v v' h₁ h₂
    rw [(hreal h₁).2.2, (hreal h₂).2.2, Multiset.sum_cons, zero_add]
  -- the logarithmic form
  · refine ⟨lam, id, hlam, strictMono_id.strictMonoOn _, rfl, continuousOn_id, rfl,
      continuousOn_const.mul (Real.continuousOn_logb.mono fun y hy => ne_of_gt hy), hmono,
      fun m v hmv => ?_⟩
    rw [Multiset.map_id]
    exact (hreal hmv).2.2

/-! ### (I7-S) -/

/-- **(I7-S) for the object**: in a composition with a static component, the sum over the pairs
of goals at `(x₁, x₂, fresh)` is the sum of component 1 at `x₁` times the number `k` of the
goals of `μ h` that hold at `x₂` (`TimedSit.par_capv_static`), which is also the sum of
component 2 at `x₂` (`levelCEnd_capv_static`); both are positive, and `ld` of a product is the
sum of the `ld`s.

* `ω`, `lam`: the rate and the factor `λ` (implicit)
* `hω`: `0 ≤ ω`

The result is `AxiomI7SSM (smLdSumIP (levelCEndGAC ω) λ)`. -/
theorem smLdSumIP_axiomI7S {ω lam : ℝ} (hω : 0 ≤ ω) :
    AxiomI7SSM (smLdSumIP (levelCEndGAC ω) lam) := by
  intro σ₁ σ₂ μ κ h x₁ x₂ hP hh
  have hμ : μ h ∈ σ₂.humans := by
    rw [hP.2.2.2.2.2.2.2]
    exact List.mem_map_of_mem hh
  obtain ⟨gs₁, tg₁, vol₁, hL₁⟩ := hP.1.1.1.listed h hh
  obtain ⟨gs₂, tg₂, vol₂, hL₂⟩ := hP.2.1.1.1.listed (μ h) hμ
  have hL : (σ₁.par σ₂ μ κ).H.goals h
      = (GoalSet.listed gs₁ tg₁ vol₁).par (GoalSet.listed gs₂ tg₂ vol₂) := by
    change (σ₁.H.goals h).par (σ₂.H.goals (μ h)) = _
    rw [hL₁, hL₂]
  -- the product side
  have hprod : (σ₁.par σ₂ μ κ).ipv (smLdSumIP (levelCEndGAC ω) lam) h (x₁, x₂, .fresh)
      = lam * Real.logb 2 ((∑ g₁ ∈ gs₁.toFinset, σ₁.capv (levelCEndGAC ω) h g₁ x₁) *
          ∑ g₂ ∈ gs₂.toFinset, if tg₂ g₂ x₂ then (1 : ℝ) else 0) := by
    show lam * Real.logb 2 (∑ᶠ p ∈ {p | ((σ₁.par σ₂ μ κ).H.goals h).carrier p},
      (σ₁.par σ₂ μ κ).capv (levelCEndGAC ω) h p (x₁, x₂, .fresh)) = _
    rw [hL]
    show lam * Real.logb 2 (∑ᶠ p ∈ {p : σ₁.Γ × σ₂.Γ | p.1 ∈ gs₁ ∧ p.2 ∈ gs₂},
      (σ₁.par σ₂ μ κ).capv (levelCEndGAC ω) h p (x₁, x₂, .fresh)) = _
    rw [finsum_mem_pairs, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₂ hg₂ => ?_
    rw [TimedSit.par_capv_static σ₁ σ₂ μ κ ω hP hh hL₁ hL₂ (List.mem_toFinset.1 hg₁)
      (List.mem_toFinset.1 hg₂)]
    split_ifs <;> simp
  -- the static side
  have hstat : σ₂.ipv (smLdSumIP (levelCEndGAC ω) lam) (μ h) x₂
      = lam * Real.logb 2 (∑ g₂ ∈ gs₂.toFinset, if tg₂ g₂ x₂ then (1 : ℝ) else 0) := by
    rw [σ₂.ipv_smLdSumIP _ _ hL₂]
    congr 2
    refine Finset.sum_congr rfl fun g₂ hg₂ => ?_
    exact levelCEnd_capv_static hP.2.1 hP.2.2.2.1
      ⟨hμ, by rw [hL₂]; exact List.mem_toFinset.1 hg₂⟩ hL₂ hP.2.2.2.2.2.1
  -- positivity
  obtain ⟨-, hS₁⟩ := levelCEnd_sum_capv_pos (σ := σ₁.toSemiMarkovSit) hω hP.1.1 hh hL₁
    hP.2.2.2.2.1
  obtain ⟨-, hS₂⟩ := levelCEnd_sum_capv_pos (σ := σ₂.toSemiMarkovSit) hω hP.2.1.1 hμ hL₂
    hP.2.2.2.2.2.1
  rw [Finset.sum_congr rfl fun g₂ hg₂ => levelCEnd_capv_static hP.2.1 hP.2.2.2.1
    ⟨hμ, by rw [hL₂]; exact List.mem_toFinset.1 hg₂⟩ hL₂ hP.2.2.2.2.2.1] at hS₂
  rw [hprod, hstat, σ₁.ipv_smLdSumIP _ _ hL₁, Real.logb_mul hS₁.ne' hS₂.ne']
  ring

end SafeAgents
