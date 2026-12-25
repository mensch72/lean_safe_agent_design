import Trial.Rules.ReferenceFacts

/-!
# Which axioms each version of the reference meets (trial)

Statement 4 of the work on constrained rules, second part: for each version of the reference one
theorem that lists the axioms of `Trial/Rules/ConstrainedAxioms.lean` that the rule meets, for every
type of actions and for all numbers with the signs of `Par.Ok`. The axioms that a version fails are
in `Trial/Rules/ConstrainedVerdictsNo.lean` and `Trial/Rules/ConstrainedContinuity.lean`.

| axiom | own | greatest | least | power only | soft max | soft mean | level |
|---|---|---|---|---|---|---|---|
| (K1) defined | yes | yes | yes | yes | yes | yes | yes |
| (K2) determined | no | yes | yes | yes | yes | yes | yes |
| (K3) independent of the choice at `s` | no | no | no | yes | yes | yes | yes |
| (K4) true level | yes | yes | yes | no | no | no | no |
| (K5) reads later states only | no | no | no | no | yes | yes | yes |
| (K6) continuous | no | no | no | yes | yes | yes | yes |
| (K7) only assistance counts, `used` | yes | yes | yes | yes | yes* | yes* | yes |
| (K7) only assistance counts, `actual` | yes | yes | yes | no | no | no | no |
| (K8) Pareto monotone | yes | yes | yes | yes | yes | yes | yes |
| (K9) crisis priority, `used` | yes | no | yes | yes | yes | yes | yes |
| (K9) crisis priority, `actual` | yes | no | yes | no | no | no | no |
| (K10) bounded exchange rate, `used` | yes | yes | yes | yes | yes | yes | yes |
| (K10) bounded exchange rate, `actual` | yes | yes | yes | no | no | no | no |
| (K11) shift invariance | yes | yes | yes | yes | yes | yes | yes |
| (K12) relabelling | yes | yes | yes | yes | yes | yes | yes |
| (K13) Luce's axiom across menus | no | no | no | no | no | no | yes |
| (K14) copies | no | no | no | no | no | no | no |

`*`: **emptily or almost so.** With two or more actions every level after an action lies below the
soft maximum, so the case that (K7) speaks of never occurs (`softMaxRef_K7_empty`); for the soft
mean it occurs only if all levels after the actions are equal (`softMeanRef_K7_only`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### Versions that are given by a function -/

/-- (K1) holds for a version that is given by a function of the choice point.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `ρ`: the function
* `hV`: the version has exactly the reference `ρ c`

The result is `AxiomK1 (familyRule V P)`. -/
theorem fun_K1 {V : Version A} {P : Par} {ρ : ChoicePoint A → ℝ}
    (hV : ∀ c r, V P c r ↔ r = ρ c) : AxiomK1 (familyRule V P) := fun c _ =>
  ⟨ρ c, _, (hV c _).2 rfl, rfl⟩

/-- (K2) holds for a version that is given by a function of the choice point.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `ρ`: the function
* `hV`: the version has exactly the reference `ρ c`

The result is `AxiomK2 (familyRule V P)`. -/
theorem fun_K2 {V : Version A} {P : Par} {ρ : ChoicePoint A → ℝ}
    (hV : ∀ c r, V P c r ↔ r = ρ c) : AxiomK2 (familyRule V P) := by
  rintro c hc r p r' p' ⟨hr, rfl⟩ ⟨hr', rfl⟩
  rw [(hV c r).1 hr, (hV c r').1 hr']

/-- (K3) holds for a version that is given by a function that does not read the assistance values.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `ρ`: the function, which does not read the assistance values
* `hV`: the version has exactly the reference `ρ c`
* `h`: `ρ` does not read the assistance values

The result is `AxiomK3 (familyRule V P)`. -/
theorem fun_K3 {V : Version A} {P : Par} {ρ : ChoicePoint A → ℝ}
    (hV : ∀ c r, V P c r ↔ r = ρ c) (h : ∀ c q, ρ { c with assist := q } = ρ c) :
    AxiomK3 (familyRule V P) := by
  rintro c hc q r p ⟨hr, -⟩
  exact ⟨_, (hV _ _).2 (((hV c r).1 hr).trans (h c q).symm), rfl⟩

/-- (K5) holds for a version that is given by a function that does not read `Λ`.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `ρ`: the function, which does not read the present function
* `hV`: the version has exactly the reference `ρ c`
* `h`: `ρ` does not read the present function

The result is `AxiomK5 (familyRule V P)`. -/
theorem fun_K5 {V : Version A} {P : Par} {ρ : ChoicePoint A → ℝ}
    (hV : ∀ c r, V P c r ↔ r = ρ c) (h : ∀ c Λ, ρ { c with present := Λ } = ρ c) :
    AxiomK5 (familyRule V P) := by
  rintro c hc Λ hc' r p ⟨hr, rfl⟩
  exact ⟨r, (hV _ _).2 (((hV c r).1 hr).trans (h c Λ).symm), rfl⟩

/-- (K9) holds in the reading `used` for a version that is given by a function that does not read
the assistance values.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `ρ`: the function, which does not read the assistance values
* `hV`: the version has exactly the reference `ρ c`
* `h`: `ρ` does not read the assistance values

The result is `AxiomK9 P.crit .used (familyRule V P)`. -/
theorem fun_K9 {V : Version A} {P : Par} (hP : P.Ok) {ρ : ChoicePoint A → ℝ}
    (hV : ∀ c r, V P c r ↔ r = ρ c) (h : ∀ c q, ρ { c with assist := q } = ρ c) :
    AxiomK9 P.crit .used (familyRule V P) :=
  family_K9_used hP fun c _ r _ hr q => (hV _ _).2 (((hV c r).1 hr).trans (h c q).symm)

/-! ### The solutions of `Λ(π_r) = r` -/

/-- **Own**: the rule that may use every solution of `Λ(π_r) = r` meets (K1), (K4), (K7) to (K10) in
both readings, (K11) and (K12).

* `A`: the robot's actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem own_meets {P : Par} (hP : P.Ok) :
    AxiomK1 (familyRule (A := A) own P) ∧ AxiomK4 (familyRule (A := A) own P) ∧
    (∀ k, AxiomK7 P k (familyRule (A := A) own P)) ∧ AxiomK8 (familyRule (A := A) own P) ∧
    (∀ k, AxiomK9 P.crit k (familyRule (A := A) own P)) ∧
    (∀ k, AxiomK10 P.crit k (familyRule (A := A) own P)) ∧
    AxiomK11 (familyRule (A := A) own) ∧ AxiomK12 (familyRule (A := A) own P) := by
  have h4 : AxiomK4 (familyRule (A := A) own P) := (axiomK4_iff own P).2 fun _ _ _ h => h
  have h9 : AxiomK9 P.crit .used (familyRule (A := A) own P) :=
    family_K9_used hP fun c _ r hcr hr q => (own_assist hP c q hcr).2 hr
  refine ⟨fun c hc => ?_, h4, ?_, family_K8 _ hP, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := own_exists hP hc
    exact ⟨r, _, hr, rfl⟩
  · rintro (_ | _)
    exacts [family_K7_used _ hP, (K7_actual_iff h4 P).2 (family_K7_used _ hP)]
  · rintro (_ | _)
    exacts [h9, (K9_actual_iff h4 _).2 h9]
  · rintro (_ | _)
    exacts [family_K10_used _ hP, (K10_actual_iff h4 _).2 (family_K10_used _ hP)]
  · exact family_K11 fun P hP c _ δ r hr => (own_shift hP.beta_pos c δ r).2 hr
  · exact family_K12 hP fun c hc σ l hl r hr => (own_rename hP.beta_pos hc σ hl r).2 hr

/-- **Own, greatest solution**: this rule meets (K1), (K2), (K4), (K7), (K8), (K10), (K11) and
(K12), where (K7) and (K10) hold in both readings.

* `A`: the robot's actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem ownGreatest_meets {P : Par} (hP : P.Ok) :
    AxiomK1 (familyRule (A := A) ownGreatest P) ∧ AxiomK2 (familyRule (A := A) ownGreatest P) ∧
    AxiomK4 (familyRule (A := A) ownGreatest P) ∧
    (∀ k, AxiomK7 P k (familyRule (A := A) ownGreatest P)) ∧
    AxiomK8 (familyRule (A := A) ownGreatest P) ∧
    (∀ k, AxiomK10 P.crit k (familyRule (A := A) ownGreatest P)) ∧
    AxiomK11 (familyRule (A := A) ownGreatest) ∧
    AxiomK12 (familyRule (A := A) ownGreatest P) := by
  have h4 : AxiomK4 (familyRule (A := A) ownGreatest P) :=
    (axiomK4_iff ownGreatest P).2 fun _ _ _ h => h.1
  refine ⟨fun c hc => ?_, ?_, h4, ?_, family_K8 _ hP, ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := ownGreatest_exists hP hc
    exact ⟨r, _, hr, rfl⟩
  · rintro c hc r p r' p' ⟨hr, rfl⟩ ⟨hr', rfl⟩
    rw [hr.unique hr']
  · rintro (_ | _)
    exacts [family_K7_used _ hP, (K7_actual_iff h4 P).2 (family_K7_used _ hP)]
  · rintro (_ | _)
    exacts [family_K10_used _ hP, (K10_actual_iff h4 _).2 (family_K10_used _ hP)]
  · refine family_K11 fun P hP c _ δ r hr => ⟨(own_shift hP.beta_pos c δ r).2 hr.1, fun x hx => ?_⟩
    have h : own P c (x - δ) :=
      (own_shift hP.beta_pos c δ (x - δ)).1 (by rw [sub_add_cancel]; exact hx)
    exact sub_le_iff_le_add.1 (hr.2 h)
  · exact family_K12 hP fun c hc σ l hl r hr => ⟨(own_rename hP.beta_pos hc σ hl r).2 hr.1,
      fun x hx => hr.2 ((own_rename hP.beta_pos hc σ hl x).1 hx)⟩

/-- **Own, least solution**: this rule meets (K1), (K2), (K4) and (K7) to (K12), where (K7), (K9)
and (K10) hold in both readings.

* `A`: the robot's actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem ownLeast_meets {P : Par} (hP : P.Ok) :
    AxiomK1 (familyRule (A := A) ownLeast P) ∧ AxiomK2 (familyRule (A := A) ownLeast P) ∧
    AxiomK4 (familyRule (A := A) ownLeast P) ∧
    (∀ k, AxiomK7 P k (familyRule (A := A) ownLeast P)) ∧
    AxiomK8 (familyRule (A := A) ownLeast P) ∧
    (∀ k, AxiomK9 P.crit k (familyRule (A := A) ownLeast P)) ∧
    (∀ k, AxiomK10 P.crit k (familyRule (A := A) ownLeast P)) ∧
    AxiomK11 (familyRule (A := A) ownLeast) ∧ AxiomK12 (familyRule (A := A) ownLeast P) := by
  have h4 : AxiomK4 (familyRule (A := A) ownLeast P) :=
    (axiomK4_iff ownLeast P).2 fun _ _ _ h => h.1
  have h9 : AxiomK9 P.crit .used (familyRule (A := A) ownLeast P) := by
    refine family_K9_used hP fun c _ r hcr hr q =>
      ⟨(own_assist hP c q hcr).2 hr.1, fun x hx => ?_⟩
    by_contra hlt
    have hxr : x ≤ r := (not_le.1 hlt).le
    exact hlt (hr.2 ((own_assist hP c q (hxr.trans hcr)).1 hx))
  refine ⟨fun c hc => ?_, ?_, h4, ?_, family_K8 _ hP, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := ownLeast_exists hP hc
    exact ⟨r, _, hr, rfl⟩
  · rintro c hc r p r' p' ⟨hr, rfl⟩ ⟨hr', rfl⟩
    rw [hr.unique hr']
  · rintro (_ | _)
    exacts [family_K7_used _ hP, (K7_actual_iff h4 P).2 (family_K7_used _ hP)]
  · rintro (_ | _)
    exacts [h9, (K9_actual_iff h4 _).2 h9]
  · rintro (_ | _)
    exacts [family_K10_used _ hP, (K10_actual_iff h4 _).2 (family_K10_used _ hP)]
  · refine family_K11 fun P hP c _ δ r hr => ⟨(own_shift hP.beta_pos c δ r).2 hr.1, fun x hx => ?_⟩
    have h : own P c (x - δ) :=
      (own_shift hP.beta_pos c δ (x - δ)).1 (by rw [sub_add_cancel]; exact hx)
    exact le_sub_iff_add_le.1 (hr.2 h)
  · exact family_K12 hP fun c hc σ l hl r hr => ⟨(own_rename hP.beta_pos hc σ hl r).2 hr.1,
      fun x hx => hr.2 ((own_rename hP.beta_pos hc σ hl x).1 hx)⟩

/-! ### References that are given by a function -/

/-- **Power only**: this rule meets (K1), (K2), (K3), (K6), (K8), (K11), (K12), and (K7), (K9),
(K10) in the reading `used`.

* `A`: the robot's actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem powerOnly_meets {P : Par} (hP : P.Ok) :
    AxiomK1 (familyRule (A := A) powerOnly P) ∧ AxiomK2 (familyRule (A := A) powerOnly P) ∧
    AxiomK3 (familyRule (A := A) powerOnly P) ∧ AxiomK6 (familyRule (A := A) powerOnly P) ∧
    AxiomK7 P .used (familyRule (A := A) powerOnly P) ∧
    AxiomK8 (familyRule (A := A) powerOnly P) ∧
    AxiomK9 P.crit .used (familyRule (A := A) powerOnly P) ∧
    AxiomK10 P.crit .used (familyRule (A := A) powerOnly P) ∧
    AxiomK11 (familyRule (A := A) powerOnly) ∧ AxiomK12 (familyRule (A := A) powerOnly P) := by
  have hV : ∀ (c : ChoicePoint A) r, powerOnly P c r ↔ r = c.present (powerChoice P c) :=
    fun _ _ => Iff.rfl
  refine ⟨fun_K1 hV, fun_K2 hV, fun_K3 hV fun _ _ => rfl, ?_, family_K7_used _ hP,
    family_K8 _ hP, fun_K9 hP hV fun _ _ => rfl, family_K10_used _ hP, ?_, ?_⟩
  · refine family_K6 hP fun c hc => ⟨fun x =>
      c.present (powerChoice P { c with after := x.1, assist := x.2 }), ?_, fun _ => rfl⟩
    have hm : ∀ x : (A → ℝ) × (A → ℝ),
        powerChoice P { c with after := x.1, assist := x.2 } ∈ lawsOn c.menu := fun x =>
      powerChoice_mem (c := { c with after := x.1, assist := x.2 }) hP (hc.withData x.1 x.2)
    exact hc.cont.comp_continuous (continuous_powerChoice hP hc) hm
  · refine family_K11 fun P _ c _ δ r hr => ?_
    show r + δ = c.present (powerChoice (P.shift δ) (c.shift δ)) + δ
    rw [powerChoice_shift, ← (hr : r = c.present (powerChoice P c))]
  · refine family_K12 hP fun c hc σ l hl r hr => ?_
    show r = c.present fun a => powerChoice P (c.rename σ l) (σ a)
    rw [powerChoice_rename hP hc σ hl]
    simp only [σ.symm_apply_apply]
    exact hr

/-- **Soft maximum**: this rule meets (K1), (K2), (K3), (K5), (K6), (K8), (K11), (K12), and (K7),
(K9), (K10) in the reading `used`; (K7) emptily with two or more actions (`softMaxRef_K7_empty`).

* `A`: the robot's actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem softMaxRef_meets {P : Par} (hP : P.Ok) :
    AxiomK1 (familyRule (A := A) softMaxRef P) ∧ AxiomK2 (familyRule (A := A) softMaxRef P) ∧
    AxiomK3 (familyRule (A := A) softMaxRef P) ∧ AxiomK5 (familyRule (A := A) softMaxRef P) ∧
    AxiomK6 (familyRule (A := A) softMaxRef P) ∧
    AxiomK7 P .used (familyRule (A := A) softMaxRef P) ∧
    AxiomK8 (familyRule (A := A) softMaxRef P) ∧
    AxiomK9 P.crit .used (familyRule (A := A) softMaxRef P) ∧
    AxiomK10 P.crit .used (familyRule (A := A) softMaxRef P) ∧
    AxiomK11 (familyRule (A := A) softMaxRef) ∧ AxiomK12 (familyRule (A := A) softMaxRef P) := by
  have hV : ∀ (c : ChoicePoint A) r, softMaxRef P c r ↔ r = softMax P.beta c.menu c.after :=
    fun _ _ => Iff.rfl
  refine ⟨fun_K1 hV, fun_K2 hV, fun_K3 hV fun _ _ => rfl, fun_K5 hV fun _ _ => rfl, ?_,
    family_K7_used _ hP, family_K8 _ hP, fun_K9 hP hV fun _ _ => rfl, family_K10_used _ hP, ?_, ?_⟩
  · exact family_K6 hP fun c hc => ⟨fun x => softMax P.beta c.menu x.1,
      (continuous_softMax _ hc.ne_nil).comp continuous_fst, fun _ => rfl⟩
  · refine family_K11 fun P hP c hc δ r hr => ?_
    show r + δ = softMax P.beta c.menu fun a => c.after a + δ
    rw [softMax_add hP.beta_pos.ne' hc.ne_nil, ← (hr : r = softMax P.beta c.menu c.after)]
  · exact family_K12 hP fun c hc σ l hl r hr =>
      (hr : r = softMax P.beta c.menu c.after).trans (softMax_rename _ _ σ hl).symm

/-- **Soft mean**: this rule meets (K1), (K2), (K3), (K5), (K6), (K8), (K11), (K12), and (K7), (K9),
(K10) in the reading `used`; (K7) speaks only of menus with equal levels (`softMeanRef_K7_only`).

* `A`: the robot's actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem softMeanRef_meets {P : Par} (hP : P.Ok) :
    AxiomK1 (familyRule (A := A) softMeanRef P) ∧ AxiomK2 (familyRule (A := A) softMeanRef P) ∧
    AxiomK3 (familyRule (A := A) softMeanRef P) ∧ AxiomK5 (familyRule (A := A) softMeanRef P) ∧
    AxiomK6 (familyRule (A := A) softMeanRef P) ∧
    AxiomK7 P .used (familyRule (A := A) softMeanRef P) ∧
    AxiomK8 (familyRule (A := A) softMeanRef P) ∧
    AxiomK9 P.crit .used (familyRule (A := A) softMeanRef P) ∧
    AxiomK10 P.crit .used (familyRule (A := A) softMeanRef P) ∧
    AxiomK11 (familyRule (A := A) softMeanRef) ∧ AxiomK12 (familyRule (A := A) softMeanRef P) := by
  have hV : ∀ (c : ChoicePoint A) r, softMeanRef P c r ↔ r = softMean P.beta c.menu c.after :=
    fun _ _ => Iff.rfl
  refine ⟨fun_K1 hV, fun_K2 hV, fun_K3 hV fun _ _ => rfl, fun_K5 hV fun _ _ => rfl, ?_,
    family_K7_used _ hP, family_K8 _ hP, fun_K9 hP hV fun _ _ => rfl, family_K10_used _ hP, ?_, ?_⟩
  · exact family_K6 hP fun c hc => ⟨fun x => softMean P.beta c.menu x.1,
      (continuous_softMean _ hc.ne_nil).comp continuous_fst, fun _ => rfl⟩
  · refine family_K11 fun P hP c hc δ r hr => ?_
    show r + δ = softMean P.beta c.menu fun a => c.after a + δ
    rw [softMean_add hP.beta_pos.ne' hc.ne_nil, ← (hr : r = softMean P.beta c.menu c.after)]
  · exact family_K12 hP fun c hc σ l hl r hr =>
      (hr : r = softMean P.beta c.menu c.after).trans (softMean_rename _ hc.ne_nil _ σ hl).symm

/-- **Level**: the rule whose reference is a component of the state meets (K1), (K2), (K3), (K5),
(K6), (K8), (K11), (K12), (K13), and (K7), (K9), (K10) in the reading `used`.

* `A`: the robot's actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem stateLevel_meets {P : Par} (hP : P.Ok) :
    AxiomK1 (familyRule (A := A) stateLevel P) ∧ AxiomK2 (familyRule (A := A) stateLevel P) ∧
    AxiomK3 (familyRule (A := A) stateLevel P) ∧ AxiomK5 (familyRule (A := A) stateLevel P) ∧
    AxiomK6 (familyRule (A := A) stateLevel P) ∧
    AxiomK7 P .used (familyRule (A := A) stateLevel P) ∧
    AxiomK8 (familyRule (A := A) stateLevel P) ∧
    AxiomK9 P.crit .used (familyRule (A := A) stateLevel P) ∧
    AxiomK10 P.crit .used (familyRule (A := A) stateLevel P) ∧
    AxiomK11 (familyRule (A := A) stateLevel) ∧ AxiomK12 (familyRule (A := A) stateLevel P) ∧
    AxiomK13 (familyRule (A := A) stateLevel P) := by
  have hV : ∀ (c : ChoicePoint A) r, stateLevel P c r ↔ r = c.level := fun _ _ => Iff.rfl
  refine ⟨fun_K1 hV, fun_K2 hV, fun_K3 hV fun _ _ => rfl, fun_K5 hV fun _ _ => rfl, ?_,
    family_K7_used _ hP, family_K8 _ hP, fun_K9 hP hV fun _ _ => rfl, family_K10_used _ hP, ?_, ?_,
    ?_⟩
  · exact family_K6 hP fun c _ => ⟨fun _ => c.level, continuous_const, fun _ => rfl⟩
  · exact family_K11 fun P _ c _ δ r hr => congrArg (· + δ) (hr : r = c.level)
  · exact family_K12 hP fun c _ σ l _ r hr => hr
  · exact family_K13 hP fun c _ l _ r r' hr hr' =>
      (hr : r = c.level).trans (hr' : r' = c.level).symm

/-! ### Where (K7) says little -/

/-- **With two or more actions (K7) is empty for the soft maximum** in the reading `used`: every
level after an action lies below the reference, so that "no action falls below it" never holds.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point, with two different actions `a`, `b` in its menu
* `a`: an action
* `b`: another action
* `hab`: `a ≠ b`
* `ha`: `a` is on the menu
* `hb`: `b` is on the menu
* `r`: the reference
* `hr`: `r` is the soft maximum of the levels after the actions

The result is that not every level after an action is at least `r`. -/
theorem softMaxRef_K7_empty {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (ha : a ∈ c.menu) (hb : b ∈ c.menu) {r : ℝ} (hr : softMaxRef P c r) :
    ¬ ∀ x ∈ c.menu, r ≤ c.after x := fun h =>
  absurd (h a ha) (not_le.2 ((lt_softMax hP c.after hab ha hb).trans_eq
    (hr : r = softMax P.beta c.menu c.after).symm))

/-- **For the soft mean (K7) speaks only of menus with equal levels**, in the reading `used`: if no
level after an action lies below the reference, then all of them are equal to it.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point
* `r`: the reference, which no level after an action falls below
* `hr`: `r` is the soft mean of the levels after the actions
* `h`: no action of the menu brings a decline
* `a`: an action

The result is `ℓ a = r` for every action of the menu. -/
theorem softMeanRef_K7_only {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} {r : ℝ}
    (hr : softMeanRef P c r) (h : ∀ a ∈ c.menu, r ≤ c.after a) : ∀ a ∈ c.menu, c.after a = r := by
  intro a ha
  by_contra hne
  exact absurd (lt_softMean hP h ha (lt_of_le_of_ne (h a ha) (Ne.symm hne)))
    (not_lt.2 (hr : r = softMean P.beta c.menu c.after).ge)

end SafeAgents.Constrained
