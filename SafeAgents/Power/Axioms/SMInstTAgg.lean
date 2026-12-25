import SafeAgents.Power.Axioms.SMInstTObj
import SafeAgents.Power.Axioms.SMExistsL

/-!
# Level T, instant reading: the aggregate at the end of a play

`notes/phase-a-g-semimarkov.md`, Section 3.6. A lemma file for the counter-model of
`SafeAgents/Power/Axioms/SMInstTBend.lean`.

* `basePP`: the aggregate of `exists_axiomsLEvAll`; `innerPP basePP` is this aggregate changed at
  the states inside events, which no axiom of the level P reads.
* `ppv_basePP_one`, `ppv_basePP_static`: its values with one counted human and in a static
  situation.
* `innerPP_par_end`: with one counted human `innerPP basePP` is additive at the end of a play of a
  composition with a static component, and not negative there; also if the play ends inside an
  event.
-/

namespace SafeAgents

namespace SMInstT

/-! ### The end state of a history -/

/-- **The last move of a history** lands at its end state.

* `S`, `X`: the signature and the states (implicit)
* `W`: the world model over ℝ (implicit)
* `hist`: the history
* `x`: its start
* `hh`: `hist` is a history of `W` from `x`

The result is that `hist` is empty or some move of `W` lands at `endState x hist`. -/
theorem exists_last_move {S : GameSig} {X : Type} {W : WorldModel S X ℝ} :
    ∀ (hist : List (Move S X)) (x : X), W.IsHistory x hist →
      hist = [] ∨ ∃ m, W.IsMove m ∧ m.dst = EventGameForm.endState x hist
  | [], _, _ => Or.inl rfl
  | m :: l, x, ⟨_, hm, hl⟩ => by
    rw [EventGameForm.endState_cons]
    rcases exists_last_move l m.dst hl with rfl | h
    · exact Or.inr ⟨m, hm, rfl⟩
    · exact Or.inr h

/-- **A history that ends inside an event** ends with a move that does not end its event.

* `σ`: the situation over ℝ (implicit)
* `hs`: the start states of `σ`
* `x`: the start of the history (implicit)
* `hx`: `x` is a start state
* `hist`: the history (implicit)
* `hh`: `hist` is a history from `x`
* `hy`: its end state is not a start state

The result is a move that does not end its event and lands at `endState x hist`. -/
theorem sub_of_endState {σ : SemiMarkovSit ℝ} (hs : σ.W.toEventGameForm.StartStates σ.start)
    {x : σ.X} (hx : σ.start x = true) {hist : List (Move σ.S σ.X)} (hh : σ.W.IsHistory x hist)
    (hy : σ.start (EventGameForm.endState x hist) = false) :
    ∃ m, σ.W.IsMove m ∧ σ.W.wp m.e m.y = false ∧ m.dst = EventGameForm.endState x hist := by
  rcases exists_last_move hist x hh with rfl | ⟨m, hm, he⟩
  · exact absurd (hx.symm.trans hy) Bool.false_ne_true.symm
  · refine ⟨m, hm, ?_, he⟩
    cases hw : σ.W.wp m.e m.y
    · rfl
    · have h := hs.wp_lands m hm hw
      rw [he, hy] at h
      exact absurd h Bool.false_ne_true

/-- **The time does not fall from the start of a history to its end.**

* `σ`: the timed situation over ℝ
* `hT`: `σ` is timed with fixed waits
* `x`: the start (implicit)
* `hist`: the history (implicit)
* `hh`: `hist` is a history from `x`

The result is `σ.t x ≤ σ.t (endState x hist)`. -/
theorem time_le_endState (σ : TimedSit ℝ)
    (hT : σ.W.toEventGameForm.Timed WaitLaw.fixed σ.t σ.τ) {x : σ.X} {hist : List (Move σ.S σ.X)}
    (hh : σ.W.IsHistory x hist) : σ.t x ≤ σ.t (EventGameForm.endState x hist) := by
  obtain ⟨a, w, ha, hw⟩ := σ.time_endState hT x hist hh
  rw [hw]
  exact σ.time_le_of_mem_startSeq hT x hist hh w (by rw [ha]; simp)

/-! ### The goals of a counted human -/

/-- **A counted human has finitely many goals.**

* `σ`: the situation over ℝ (implicit)
* `wc`: the states of weak coverage (implicit)
* `hA`: `σ` is admissible with weak coverage at `wc`
* `h`: the human (implicit)
* `hh`: `h` is counted

The result is that the goals of `h` form a finite set. -/
theorem goals_finite {σ : SemiMarkovSit ℝ} {wc : σ.X → Bool} (hA : σ.AdmAt wc) {h : σ.S.M}
    (hh : h ∈ σ.humans) : {g | (σ.H.goals h).carrier g}.Finite := by
  obtain ⟨goals, tg, vol, hL⟩ := hA.1.listed h hh
  refine (List.finite_toSet goals).subset fun g hg => ?_
  have hg' : (σ.H.goals h).carrier g := hg
  rw [hL] at hg'
  exact hg'

/-- **A goal with a positive capability at the start of a history is linked with its end.**

* `σ`: the situation over ℝ (implicit)
* `wc`: the states of weak coverage (implicit)
* `hA`: `σ` is admissible with weak coverage at `wc`
* `h`: the human (implicit)
* `hh`: `h` is counted
* `g`: the goal (implicit)
* `hg`: `g` is a goal of `h`
* `x`: the start (implicit)
* `hpos`: the capability of `g` with the weight 1 is positive at `x`
* `hist`: the history (implicit)
* `hl`: `hist` is a history from `x`

The result is `g ∈ linkedGoals σ.W σ.H h (endState x hist)`. -/
theorem mem_linkedGoals_endState {σ : SemiMarkovSit ℝ} {wc : σ.X → Bool} (hA : σ.AdmAt wc)
    {h : σ.S.M} (hh : h ∈ σ.humans) {g : σ.Γ} (hg : (σ.H.goals h).carrier g) {x : σ.X}
    (hpos : 0 < σ.H.cap σ.W.toEventGameForm (fun _ => 1) σ.π h (fun _ _ => 0) g x)
    {hist : List (Move σ.S σ.X)} (hl : σ.W.IsHistory x hist) :
    g ∈ linkedGoals σ.W σ.H h (EventGameForm.endState x hist) := by
  obtain ⟨goals, tg, vol, hL⟩ := hA.1.listed h hh
  rw [HumanModel.cap_listed hL g] at hpos
  obtain ⟨v, hv, ht⟩ := exists_linked_of_gac_pos hA.1.gameWF
    (SemiMarkovSit.levelCEnd_goal hA ⟨hh, hg⟩ x).2.2 (tg g) hpos
  refine ⟨hg, v, Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (linked_endState hist x hl)) hv, ?_⟩
  rw [hL]
  exact ht

/-- **`ld` of the size of a finite set with an element is not negative.**

* `α`: the type of the elements (implicit)
* `s`: the set (implicit)
* `a`: the element (implicit)
* `ha`: `a ∈ s`
* `hs`: `s` is finite

The result is `s.ncard ≠ 0` as a real number and `0 ≤ ld s.ncard`. -/
theorem logb_ncard {α : Type} {s : Set α} {a : α} (ha : a ∈ s) (hs : s.Finite) :
    (s.ncard : ℝ) ≠ 0 ∧ 0 ≤ Real.logb 2 (s.ncard : ℝ) := by
  have h : s.ncard ≠ 0 := Set.ncard_ne_zero_of_mem ha hs
  refine ⟨Nat.cast_ne_zero.2 h, Real.logb_nonneg one_lt_two ?_⟩
  exact_mod_cast Nat.one_le_iff_ne_zero.2 h

/-! ### The aggregate -/

/-- **the aggregate of the counter-model at the start states**: that of `exists_axiomsLEvAll`,
`P = −ld Σ_h 2^(−I_h)` with `I_h = ld Σ_g C_h^g` and the capability `levelCEndGAC 1`.

It has no parameters; the result is an aggregate object over ℝ. -/
noncomputable abbrev basePP : PPObject ℝ := smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1

/-- **With one counted human of the weight 1 the aggregate is the individual power.**

* `σ`: the situation over ℝ (implicit)
* `h`: the human (implicit)
* `x`: the state (implicit)
* `hr`: `h` is the one human that counts at `x`
* `hw`: the weight of `h` is 1

The result is `σ.ppv basePP x = I_h(x)`. -/
theorem ppv_basePP_one {σ : SemiMarkovSit ℝ} {h : σ.S.M} {x : σ.X} (hr : σ.H.relevant x = [h])
    (hw : σ.H.weight h = 1) :
    σ.ppv basePP x = σ.ipv (smLdSumIP (levelCEndGAC 1) 1) h x := by
  rw [SemiMarkovSit.ppv_smWLogSumPP, hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw, one_mul]
  rw [Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **In a static situation with one counted human the aggregate** is `ld` of the number of the
goals that hold.

* `σ`: the timed situation over ℝ (implicit)
* `hA`: `σ` is admissible
* `hU`: `σ` has unit weights
* `hst`: `σ` is static
* `h`: the human (implicit)
* `hh`: `h` is the one counted human
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `σ.ppv basePP x = ld #{g | g is a goal of h that holds at x}`. -/
theorem ppv_basePP_static {σ : TimedSit ℝ} (hA : σ.Adm) (hU : σ.Unit) (hst : σ.IsStatic)
    {h : σ.S.M} (hh : σ.humans = [h]) {x : σ.X} (hx : σ.start x = true) :
    σ.ppv basePP x = Real.logb 2
      (({g | (σ.H.goals h).carrier g ∧ σ.target h g x = true} : Set σ.Γ).ncard : ℝ) := by
  classical
  have hh' : h ∈ σ.humans := by rw [hh]; exact List.mem_singleton_self _
  have hrel : σ.H.relevant x = [h] := by rw [hA.1.1.relevant_eq x, hh]
  have hw : σ.H.weight h = 1 := hU x h (by rw [hrel]; exact List.mem_singleton_self _)
  obtain ⟨goals, tg, vol, hL⟩ := hA.1.1.listed h hh'
  have e1 : ∀ g ∈ goals.toFinset,
      σ.capv (levelCEndGAC 1) h g x = if tg g x = true then 1 else 0 := fun g hg =>
    levelCEnd_capv_static hA hst ⟨hh', by rw [hL]; exact List.mem_toFinset.1 hg⟩ hL hx
  have e2 : ({g | (σ.H.goals h).carrier g ∧ σ.target h g x = true} : Set σ.Γ)
      = ((goals.toFinset.filter fun g => tg g x = true : Finset σ.Γ) : Set σ.Γ) := by
    ext g
    simp only [SemiMarkovSit.target, hL, Finset.coe_filter, List.mem_toFinset, Set.mem_ofPred_eq]
    rfl
  rw [ppv_basePP_one hrel hw, SemiMarkovSit.ipv_smLdSumIP _ _ _ hL x, Finset.sum_congr rfl e1,
    Finset.sum_boole, e2, Set.ncard_coe_finset, one_mul]

/-- **The changed aggregate at the end of a play of a composition with a static component**, with
one counted human: it is the sum of its values at the end of the play of component 1 and at the
state of component 2, and neither is negative.

* `σ₁`, `σ₂`: the two timed situations over ℝ (implicit)
* `μ`, `κm`: the matching of movers and its way back (implicit)
* `h`: the human (implicit)
* `x₁`, `x₂`: the start states (implicit)
* `hP`: `StaticPairSM σ₁ σ₂ μ κm x₁ x₂`
* `hU₁`, `hU₂`: unit weights
* `hh`: `h` is the one counted human of `σ₁`
* `l`: the play of component 1 (implicit)
* `hl`: `l` is a play of `σ₁` from `x₁`

The result is the two inequalities and the equation, the play of the product being the lift of
`l`. -/
theorem innerPP_par_end {σ₁ σ₂ : TimedSit ℝ} {μ : σ₁.S.M → σ₂.S.M} {κm : σ₂.S.M → σ₁.S.M}
    {h : σ₁.S.M} {x₁ : σ₁.X} {x₂ : σ₂.X} (hP : StaticPairSM σ₁ σ₂ μ κm x₁ x₂) (hU₁ : σ₁.Unit)
    (hU₂ : σ₂.Unit) (hh : σ₁.humans = [h]) {l : List (Move σ₁.S σ₁.X)} (hl : σ₁.IsPlay x₁ l) :
    0 ≤ σ₁.ppv (innerPP basePP) (EventGameForm.endState x₁ l) ∧
      0 ≤ σ₂.ppv (innerPP basePP) x₂ ∧
      (σ₁.par σ₂ μ κm).ppv (innerPP basePP)
          (EventGameForm.endState ((x₁, x₂, .fresh) : (σ₁.par σ₂ μ κm).X)
            (SMEvChain.parLiftHist σ₁ σ₂ μ κm x₂ .fresh l))
        = σ₁.ppv (innerPP basePP) (EventGameForm.endState x₁ l)
          + σ₂.ppv (innerPP basePP) x₂ := by
  obtain ⟨hA₁, hA₂, hA, hst, hs₁, hs₂, ht, hhs⟩ := hP
  have hS₁ := hA₁.1.1.starts
  have hh₁ : h ∈ σ₁.humans := by rw [hh]; exact List.mem_singleton_self _
  have hh₂ : σ₂.humans = [μ h] := by rw [hhs, hh]; rfl
  have hh₂' : μ h ∈ σ₂.humans := by rw [hh₂]; exact List.mem_singleton_self _
  have hrel₁ : ∀ y, σ₁.H.relevant y = [h] := fun y => by rw [hA₁.1.1.relevant_eq y, hh]
  have hrel₂ : σ₂.H.relevant x₂ = [μ h] := by rw [hA₂.1.1.relevant_eq x₂, hh₂]
  have hw₂ : σ₂.H.weight (μ h) = 1 :=
    hU₂ x₂ (μ h) (by rw [hrel₂]; exact List.mem_singleton_self _)
  -- the end state of the lift
  have hend : EventGameForm.endState ((x₁, x₂, .fresh) : (σ₁.par σ₂ μ κm).X)
      (SMEvChain.parLiftHist σ₁ σ₂ μ κm x₂ .fresh l)
      = ((EventGameForm.endState x₁ l, x₂, phaseOf σ₁ σ₂ (EventGameForm.endState x₁ l)) :
        (σ₁.par σ₂ μ κm).X) := by
    have hφ : phaseOf σ₁ σ₂ x₁ = .fresh := ite_eq_left hs₁
    have e := endState_lift σ₁ σ₂ μ κm hS₁ x₂ l x₁ hl.2.1
    rw [hφ] at e
    exact e
  -- component 2
  obtain ⟨g₂, hg₂, hpos₂⟩ := hA₂.1.2.2 (μ h) hh₂' x₂ hs₂
  have ht₂ : σ₂.target (μ h) g₂ x₂ = true :=
    SemiMarkovSit.target_of_cap_pos_terminal hA₂.1 hh₂' hg₂ (hst x₂) hpos₂
  have hv₂ : σ₂.ppv (innerPP basePP) x₂ = Real.logb 2
      (({g | (σ₂.H.goals (μ h)).carrier g ∧ σ₂.target (μ h) g x₂ = true} : Set σ₂.Γ).ncard : ℝ) :=
    (ppv_innerPP_of_start basePP σ₂.toSemiMarkovSit hA₂.1.1.starts hs₂).trans
      (ppv_basePP_static hA₂ hU₂ hst hh₂ hs₂)
  obtain ⟨hB0, hB⟩ := logb_ncard (s := {g | (σ₂.H.goals (μ h)).carrier g ∧
      σ₂.target (μ h) g x₂ = true}) (a := g₂) ⟨hg₂, ht₂⟩
    ((goals_finite hA₂.1 hh₂').subset fun _ hg => hg.1)
  suffices H : 0 ≤ σ₁.ppv (innerPP basePP) (EventGameForm.endState x₁ l) ∧
      0 ≤ σ₂.ppv (innerPP basePP) x₂ ∧
      (σ₁.par σ₂ μ κm).ppv (innerPP basePP)
          (EventGameForm.endState x₁ l, x₂, phaseOf σ₁ σ₂ (EventGameForm.endState x₁ l))
        = σ₁.ppv (innerPP basePP) (EventGameForm.endState x₁ l)
          + σ₂.ppv (innerPP basePP) x₂ from
    ⟨H.1, H.2.1, (congrArg ((σ₁.par σ₂ μ κm).ppv (innerPP basePP)) hend).trans H.2.2⟩
  cases hc : σ₁.start (EventGameForm.endState x₁ l)
  · -- the play ends inside an event
    have hφ : phaseOf σ₁ σ₂ (EventGameForm.endState x₁ l) = .in₁ none :=
      ite_eq_right (by rw [hc]; exact Bool.false_ne_true)
    obtain ⟨g₁, hg₁, hpos₁⟩ := hA₁.1.2.2 h hh₁ x₁ hs₁
    obtain ⟨hL0, hL⟩ := logb_ncard (mem_linkedGoals_endState hA₁.1 hh₁ hg₁ hpos₁ hl.2.1)
      ((goals_finite hA₁.1 hh₁).subset fun _ hg => hg.1)
    have e₁ := ppv_innerPP_of_sub basePP σ₁.toSemiMarkovSit
      (sub_of_endState hS₁ hs₁ hl.2.1 hc) (hrel₁ _)
    have hh' : (σ₁.par σ₂ μ κm).W.IsHistory (x₁, x₂, .fresh)
        (SMEvChain.parLiftHist σ₁ σ₂ μ κm x₂ .fresh l) :=
      SMEvChain.isHistory_parLiftHist σ₁ σ₂ μ κm hst x₂ l x₁ .fresh (Or.inl rfl) hl.2.1
    obtain ⟨m, hm, hmw, hmd⟩ := sub_of_endState (σ := (σ₁.par σ₂ μ κm).toSemiMarkovSit)
      hA.1.1.starts (x := (x₁, x₂, .fresh)) rfl hh'
      ((congrArg (σ₁.par σ₂ μ κm).start hend).trans (by rw [hφ]; rfl))
    have e := ppv_innerPP_of_sub basePP (σ₁.par σ₂ μ κm).toSemiMarkovSit
      ⟨m, hm, hmw, hmd.trans hend⟩ (h := h) ((hA.1.1.relevant_eq _).trans hh)
    have eL := linkedGoals_par σ₁ σ₂ μ κm hst hS₁ h (EventGameForm.endState x₁ l) x₂
    refine ⟨by rw [e₁]; exact hL, by rw [hv₂]; exact hB, ?_⟩
    rw [e₁, hv₂, ← Real.logb_mul hL0 hB0, ← Nat.cast_mul, ← Set.ncard_prod]
    exact e.trans (congrArg (fun s : Set (σ₁.par σ₂ μ κm).Γ => Real.logb 2 (s.ncard : ℝ)) eL)
  · -- the play ends at a start state
    have hφ : phaseOf σ₁ σ₂ (EventGameForm.endState x₁ l) = .fresh := ite_eq_left hc
    obtain ⟨g₁, hg₁, hpos₁⟩ := hA₁.1.2.2 h hh₁ (EventGameForm.endState x₁ l) hc
    have ht₁ : σ₁.target h g₁ (EventGameForm.endState x₁ l) = true :=
      SemiMarkovSit.target_of_cap_pos_terminal hA₁.1 hh₁ hg₁ hl.2.2 hpos₁
    have e₁ := ppv_innerPP_of_start basePP σ₁.toSemiMarkovSit hS₁ hc
    have hle : StaticPairLeSM σ₁ σ₂ μ κm (EventGameForm.endState x₁ l) x₂ :=
      ⟨hA₁, hA₂, hA, hst, hc, hs₂, ht.ge.trans (time_le_endState σ₁ hA₁.2 hl.2.1), hhs⟩
    have e₂ := TimedSit.ppv_par_staticLe σ₁ σ₂ μ κm (lam := 1) (κ := 1) (ξ := 1) zero_le_one hle
      hU₁ (by rw [hh]; exact List.cons_ne_nil _ _)
      (σ₂.ipv (smLdSumIP (levelCEndGAC 1) 1) (μ h) x₂)
      fun h' hh' => by rw [hh, List.mem_singleton] at hh'; rw [hh']
    have e₃ : σ₂.ppv (innerPP basePP) x₂ = σ₂.ipv (smLdSumIP (levelCEndGAC 1) 1) (μ h) x₂ :=
      (ppv_innerPP_of_start basePP σ₂.toSemiMarkovSit hA₂.1.1.starts hs₂).trans
        (ppv_basePP_one hrel₂ hw₂)
    have e := ppv_innerPP_of_start basePP (σ₁.par σ₂ μ κm).toSemiMarkovSit hA.1.1.starts
      (x := (EventGameForm.endState x₁ l, x₂, .fresh)) rfl
    refine ⟨?_, by rw [hv₂]; exact hB, ?_⟩
    · rw [e₁]
      exact SemiMarkovSit.ppv_nonneg_of_target zero_le_one zero_le_one zero_le_one zero_le_one
        hA₁.1 hU₁ hh hc hg₁ ht₁
    · rw [hφ, e₁, e₃]
      refine e.trans ?_
      rw [one_mul, one_mul, sub_eq_iff_eq_add'] at e₂
      exact e₂

end SMInstT

end SafeAgents
