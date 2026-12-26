import Trial.Rules.RefAxiomsFollow
import Trial.Rules.RefAxiomsOwn
import Trial.Rules.ReferenceWholeVersions

/-!
# Verdicts on references: the own versions and power only (trial)

Which axioms of `Trial/Rules/RefAxioms.lean` (and (R21), (R22), (R25) of the files that follow) the
versions of the reference meet that read the present function `Λ`. The numbers of the rule are any
with `Par.Ok`; the type of the actions has three different ones.

* **`true_excludes`**: every true reference, (R19), that allows some number everywhere fails (R3),
  a shift at fixed numbers of the rule, (R15), (R18), (R20) and the thirteen axioms of
  `follows_excludes`.
* **`own_verdicts`**, **`ownGreatest_verdicts`**, **`ownLeast_verdicts`**, **`powerOnly_verdicts`**:
  what each meets and what it fails. For `own` that it fails (R1) and (R25) is shown for `Fin 3`,
  from a choice point with two solutions.

Under (R3) the numbers of the rule stay, the critical level among them. If it is shifted as well,
the own versions shift too (`own_shift` of `Trial/Rules/ReferenceFacts.lean`).

The other versions: `Trial/Rules/RefAxiomsVerdicts.lean`.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### True references -/

/-- **A true reference does not shift with the levels** while the numbers of the rule stay: (R19)
and (R3) exclude each other, for two different actions. Far below the critical level the assistance
values do not count, far above it they do.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ
* `P`: the numbers of the rule (implicit)
* `hP`: their signs
* `R`: the reference (implicit)
* `h1`: some number is allowed at every choice point
* `h19`: (R19)

The result is that (R3) fails. -/
theorem not_true_shift {a b : A} (hab : a ≠ b) {P : Par} (hP : P.Ok) {R : Ref A}
    (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r) (h19 : RefTrue P R) : ¬ RefShift R := by
  classical
  intro h3
  obtain ⟨q, hqa, hqb⟩ : ∃ q : A → ℝ, q a = 1 ∧ q b = 0 :=
    ⟨fun u => if u = a then 1 else 0, ite_eq_left rfl, ite_eq_right hab.symm⟩
  have hn : [a, b].Nodup := by simp [hab]
  let c : ChoicePoint A := ⟨[a, b], fun _ => 0, q, fun p => p a, 0⟩
  have hc : c.Ok := ⟨List.cons_ne_nil _ _, hn, (continuous_apply a).continuousOn⟩
  have ha : a ∈ c.menu := by simp [c]
  have hb : b ∈ c.menu := by simp [c]
  obtain ⟨r, hr⟩ := h1 c hc
  -- the law at the shifted choice point
  have key : ∀ δ : ℝ, P.law (c.shift δ) (r + δ) a = r ∧
      P.law (c.shift δ) (r + δ) a + P.law (c.shift δ) (r + δ) b = 1 ∧ 0 ≤ r ∧ r ≤ 1 := by
    intro δ
    have e : P.law (c.shift δ) (r + δ) a + δ = r + δ := h19 _ (hc.shift δ) _ (h3 c hc δ r hr)
    have hm := law_mem hP.beta_pos (hc.shift δ).ne_nil (hc.shift δ).nodup (r + δ)
    have hs : P.law (c.shift δ) (r + δ) a + (P.law (c.shift δ) (r + δ) b + 0) = 1 := hm.2.2
    have e1 : P.law (c.shift δ) (r + δ) a = r := add_right_cancel e
    refine ⟨e1, by linarith, e1 ▸ hm.1 a, ?_⟩
    have := hm.1 b
    linarith
  have hnet : ∀ (δ : ℝ) (x : A), P.net (c.shift δ) (r + δ) x = P.weight (r + δ) * P.betaA * q x -
      P.penalty (r + δ) * max 0 (r + δ - (0 + δ)) +
        (1 - P.weight (r + δ)) * P.betaP * (0 + δ) := fun δ x => rfl
  -- far below the critical level the two actions are equally likely
  obtain ⟨k1, k2, k3, k4⟩ := key (P.crit - 1)
  have hw : P.weight (r + (P.crit - 1)) = 0 := weight_low hP (by linarith)
  have e1 := (law_eq_iff hP.beta_pos (hc.shift (P.crit - 1)).nodup (r + (P.crit - 1)) ha hb).2
    (by rw [hnet, hnet, hw]; ring)
  -- far above it the action that helps is more likely
  obtain ⟨m1, m2, -, -⟩ := key (P.crit + P.band)
  have hw' : P.weight (r + (P.crit + P.band)) = 1 := weight_high hP (by linarith)
  have e2 := (law_lt_iff hP.beta_pos (hc.shift (P.crit + P.band)).nodup
    (r + (P.crit + P.band)) hb ha).2 (by
      rw [hnet, hnet, hw', hqa, hqb]
      linarith [hP.betaA_pos])
  linarith

/-- **A reference that is the present level under an imagined choice does not read the assistance
values.**

* `A`: the actions
* `R`: the reference (implicit)
* `h`: (R20) for some rule

The result is (R15). -/
theorem refImagined_noAssist {R : Ref A} (h : ∃ K, RefImagined K R) : RefNoAssist R := by
  obtain ⟨K, -, hK⟩ := h
  exact fun c hc q r hr => (hK _ (hc.withAssist q) r).2 ((hK c hc r).1 hr)

/-- **A reference that is the present level under an imagined choice is calm.**

* `A`: the actions
* `R`: the reference (implicit)
* `h`: (R20) for some rule

The result is (R12). -/
theorem refImagined_calm {R : Ref A} (h : ∃ K, RefImagined K R) : RefCalm R := by
  obtain ⟨K, hK, hR⟩ := h
  intro c hc x hx r hr
  have hm : IsMenu Set.univ c.menu c.after := ⟨hc.ne_nil, hc.nodup, fun _ _ => Set.mem_univ _⟩
  rw [(hR c hc r).1 hr]
  exact hx _ ⟨fun a => hK.actProb_nonneg hm a, fun a ha => actProb_out hK hc.ne_nil hc.nodup _ ha,
    hK.sum_actProb hm⟩

/-- **What a true reference cannot meet**, for three different actions: (R3), (R15), (R18), (R20),
and (R4), (R5), (R5′), (R6), (R7), (R8), (R8′), (R9), (R10), (R13), (R14), (R16), (R21) fail.

* `A`: the actions
* `hA`: there are three different actions
* `P`: the numbers of the rule (implicit)
* `hP`: their signs
* `R`: the reference (implicit)
* `h1`: some number is allowed at every choice point
* `h19`: (R19)

The result is the conjunction of the negations, in this order. -/
theorem true_excludes (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {P : Par} (hP : P.Ok) {R : Ref A}
    (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r) (h19 : RefTrue P R) :
    (¬ RefShift R ∧ ¬ RefNoAssist R ∧ ¬ RefCont R ∧ ¬ ∃ K, RefImagined K R) ∧
    ¬ RefLevels R ∧ ¬ RefMono R ∧ ¬ RefStrict R ∧ ¬ RefTwoSteps R ∧ ¬ RefGroups R ∧ ¬ RefMore R ∧
      ¬ RefMoreStrict R ∧ ¬ RefCopies R ∧ ¬ RefMenuFree R ∧ ¬ RefReached R ∧ ¬ RefBest R ∧
      ¬ RefNoPresent R ∧ ¬ RefAboveMean R := by
  have hA' := hA
  obtain ⟨a, b, -, hab, -, -⟩ := hA'
  have h15 := not_true_noAssist hab hP h1 h19
  exact ⟨⟨not_true_shift hab hP h1 h19, h15, not_true_cont hab hP h19,
    fun h => h15 (refImagined_noAssist h)⟩, follows_excludes hA (refTrue_follows hP h19) h1⟩

/-! ### The own versions -/

/-- **Verdicts on `own`**: it is true, calm, agrees, is local, does not read the level set earlier,
and names do not matter; it fails the axioms of `true_excludes`; for three actions it allows several
numbers and so fails (R1) and (R25).

* `P`: the numbers of the rule (implicit)
* `hP`: their signs

The result is the conjunction. -/
theorem own_verdicts {P : Par} (hP : P.Ok) :
    (RefNames (own (A := Fin 3) P) ∧ RefAgree (own (A := Fin 3) P) ∧
      RefCalm (own (A := Fin 3) P) ∧ RefNoLevel (own (A := Fin 3) P) ∧
      RefTrue P (own (A := Fin 3) P) ∧ RefLocal (own (A := Fin 3) P)) ∧
    (¬ RefOne (own (A := Fin 3) P) ∧ ¬ RefPresentUp (own (A := Fin 3) P)) ∧
    (¬ RefShift (own (A := Fin 3) P) ∧ ¬ RefNoAssist (own (A := Fin 3) P) ∧
      ¬ RefCont (own (A := Fin 3) P) ∧ ¬ ∃ K, RefImagined K (own (A := Fin 3) P)) ∧
    ¬ RefLevels (own (A := Fin 3) P) ∧ ¬ RefMono (own (A := Fin 3) P) ∧
      ¬ RefStrict (own (A := Fin 3) P) ∧ ¬ RefTwoSteps (own (A := Fin 3) P) ∧
      ¬ RefGroups (own (A := Fin 3) P) ∧ ¬ RefMore (own (A := Fin 3) P) ∧
      ¬ RefMoreStrict (own (A := Fin 3) P) ∧ ¬ RefCopies (own (A := Fin 3) P) ∧
      ¬ RefMenuFree (own (A := Fin 3) P) ∧ ¬ RefReached (own (A := Fin 3) P) ∧
      ¬ RefBest (own (A := Fin 3) P) ∧ ¬ RefNoPresent (own (A := Fin 3) P) ∧
      ¬ RefAboveMean (own (A := Fin 3) P) := by
  have h19 : RefTrue P (own (A := Fin 3) P) := fun _ _ _ h => h
  have h12 := refTrue_calm hP h19
  obtain ⟨c, hc, x, y, hx, hy, hxy⟩ := own_two_solutions hP
  refine ⟨⟨fun c hc σ l hl r hr => (own_rename hP.beta_pos hc σ hl r).2 hr, refCalm_agree h12, h12,
    fun _ _ _ _ h => h, h19, fun c c' hc _ hs r hr => (own_same hP hc hs r).2 hr⟩,
    ⟨fun h1 => hxy (by rw [(h1 c hc).unique hx hy]), fun h => hxy ?_⟩,
    true_excludes ⟨0, 1, 2, by decide, by decide, by decide⟩ hP (fun c hc => own_exists hP hc) h19⟩
  have h' := h c hc c.present hc fun _ _ => le_rfl
  rw [le_antisymm (h' x y hx hy) (h' y x hy hx)]

/-- **Verdicts on `ownGreatest`**, for three different actions.

* `A`: the actions
* `hA`: there are three different actions
* `P`: the numbers of the rule (implicit)
* `hP`: their signs

The result is the conjunction. -/
theorem ownGreatest_verdicts (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {P : Par} (hP : P.Ok) :
    (RefOne (ownGreatest (A := A) P) ∧ RefNames (ownGreatest (A := A) P) ∧
      RefAgree (ownGreatest (A := A) P) ∧ RefCalm (ownGreatest (A := A) P) ∧
      RefNoLevel (ownGreatest (A := A) P) ∧ RefTrue P (ownGreatest (A := A) P) ∧
      RefLocal (ownGreatest (A := A) P) ∧ RefPresentUp (ownGreatest (A := A) P)) ∧
    (¬ RefShift (ownGreatest (A := A) P) ∧ ¬ RefNoAssist (ownGreatest (A := A) P) ∧
      ¬ RefCont (ownGreatest (A := A) P) ∧ ¬ ∃ K, RefImagined K (ownGreatest (A := A) P)) ∧
    ¬ RefLevels (ownGreatest (A := A) P) ∧ ¬ RefMono (ownGreatest (A := A) P) ∧
      ¬ RefStrict (ownGreatest (A := A) P) ∧ ¬ RefTwoSteps (ownGreatest (A := A) P) ∧
      ¬ RefGroups (ownGreatest (A := A) P) ∧ ¬ RefMore (ownGreatest (A := A) P) ∧
      ¬ RefMoreStrict (ownGreatest (A := A) P) ∧ ¬ RefCopies (ownGreatest (A := A) P) ∧
      ¬ RefMenuFree (ownGreatest (A := A) P) ∧ ¬ RefReached (ownGreatest (A := A) P) ∧
      ¬ RefBest (ownGreatest (A := A) P) ∧ ¬ RefNoPresent (ownGreatest (A := A) P) ∧
      ¬ RefAboveMean (ownGreatest (A := A) P) := by
  have h19 : RefTrue P (ownGreatest (A := A) P) := fun _ _ _ h => h.1
  have h12 := refTrue_calm hP h19
  refine ⟨⟨((ownGreatest_iff hP _).2 fun _ _ _ => Iff.rfl).1, fun c hc σ l hl r hr => ?_,
    refCalm_agree h12, h12, fun _ _ _ _ h => h, h19, fun c c' hc _ hs r hr => ?_,
    ownGreatest_presentUp hP⟩, true_excludes hA hP (fun c hc => ownGreatest_exists hP hc) h19⟩
  · show IsGreatest {x | own P (c.rename σ l) x} r
    rw [show {x | own P (c.rename σ l) x} = {x | own P c x} from
      Set.ext fun x => own_rename hP.beta_pos hc σ hl x]
    exact hr
  · show IsGreatest {x | own P c' x} r
    rw [show {x | own P c' x} = {x | own P c x} from Set.ext fun x => own_same hP hc hs x]
    exact hr

/-- **Verdicts on `ownLeast`**, for three different actions.

* `A`: the actions
* `hA`: there are three different actions
* `P`: the numbers of the rule (implicit)
* `hP`: their signs

The result is the conjunction. -/
theorem ownLeast_verdicts (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {P : Par} (hP : P.Ok) :
    (RefOne (ownLeast (A := A) P) ∧ RefNames (ownLeast (A := A) P) ∧
      RefAgree (ownLeast (A := A) P) ∧ RefCalm (ownLeast (A := A) P) ∧
      RefNoLevel (ownLeast (A := A) P) ∧ RefTrue P (ownLeast (A := A) P) ∧
      RefLocal (ownLeast (A := A) P) ∧ RefPresentUp (ownLeast (A := A) P)) ∧
    (¬ RefShift (ownLeast (A := A) P) ∧ ¬ RefNoAssist (ownLeast (A := A) P) ∧
      ¬ RefCont (ownLeast (A := A) P) ∧ ¬ ∃ K, RefImagined K (ownLeast (A := A) P)) ∧
    ¬ RefLevels (ownLeast (A := A) P) ∧ ¬ RefMono (ownLeast (A := A) P) ∧
      ¬ RefStrict (ownLeast (A := A) P) ∧ ¬ RefTwoSteps (ownLeast (A := A) P) ∧
      ¬ RefGroups (ownLeast (A := A) P) ∧ ¬ RefMore (ownLeast (A := A) P) ∧
      ¬ RefMoreStrict (ownLeast (A := A) P) ∧ ¬ RefCopies (ownLeast (A := A) P) ∧
      ¬ RefMenuFree (ownLeast (A := A) P) ∧ ¬ RefReached (ownLeast (A := A) P) ∧
      ¬ RefBest (ownLeast (A := A) P) ∧ ¬ RefNoPresent (ownLeast (A := A) P) ∧
      ¬ RefAboveMean (ownLeast (A := A) P) := by
  have h19 : RefTrue P (ownLeast (A := A) P) := fun _ _ _ h => h.1
  have h12 := refTrue_calm hP h19
  refine ⟨⟨((ownLeast_iff hP _).2 fun _ _ _ => Iff.rfl).1, fun c hc σ l hl r hr => ?_,
    refCalm_agree h12, h12, fun _ _ _ _ h => h, h19, fun c c' hc _ hs r hr => ?_,
    ownLeast_presentUp hP⟩, true_excludes hA hP (fun c hc => ownLeast_exists hP hc) h19⟩
  · show IsLeast {x | own P (c.rename σ l) x} r
    rw [show {x | own P (c.rename σ l) x} = {x | own P c x} from
      Set.ext fun x => own_rename hP.beta_pos hc σ hl x]
    exact hr
  · show IsLeast {x | own P c' x} r
    rw [show {x | own P c' x} = {x | own P c x} from Set.ext fun x => own_same hP hc hs x]
    exact hr

/-! ### Power only -/

/-- `powerOnly` is continuous in the levels, (R18).

* `A`: the actions
* `P`: the numbers of the rule (implicit)
* `hP`: their signs

The result is `RefCont`. -/
theorem powerOnly_cont {P : Par} (hP : P.Ok) : RefCont (powerOnly (A := A) P) := by
  intro c hc
  have hm : ∀ x : (A → ℝ) × (A → ℝ),
      powerChoice P { c with after := x.1, assist := x.2 } ∈ lawsOn c.menu := fun x =>
    powerChoice_mem (c := { c with after := x.1, assist := x.2 }) hP (hc.withData x.1 x.2)
  refine ⟨fun x => c.present (powerChoice P { c with after := x.1, assist := x.2 }), ?_, ?_⟩
  · exact hc.cont.comp_continuous (continuous_powerChoice hP hc) hm
  · intro x
    show c.present (powerChoice P { c with after := x.1, assist := x.2 }) = c.present _
    rfl

/-- **Verdicts on `powerOnly`**, for three different actions.

* `A`: the actions
* `hA`: there are three different actions
* `P`: the numbers of the rule (implicit)
* `hP`: their signs

The result is the conjunction. -/
theorem powerOnly_verdicts (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {P : Par} (hP : P.Ok) :
    (RefOne (powerOnly (A := A) P) ∧ RefNames (powerOnly (A := A) P) ∧
      RefShift (powerOnly (A := A) P) ∧ RefAgree (powerOnly (A := A) P) ∧
      RefCalm (powerOnly (A := A) P) ∧ RefNoAssist (powerOnly (A := A) P) ∧
      RefNoLevel (powerOnly (A := A) P) ∧ RefCont (powerOnly (A := A) P) ∧
      (∃ K, RefImagined K (powerOnly (A := A) P)) ∧ RefLocal (powerOnly (A := A) P) ∧
      RefPresentUp (powerOnly (A := A) P)) ∧
    ¬ RefTrue P (powerOnly (A := A) P) ∧
    ¬ RefLevels (powerOnly (A := A) P) ∧ ¬ RefMono (powerOnly (A := A) P) ∧
      ¬ RefStrict (powerOnly (A := A) P) ∧ ¬ RefTwoSteps (powerOnly (A := A) P) ∧
      ¬ RefGroups (powerOnly (A := A) P) ∧ ¬ RefMore (powerOnly (A := A) P) ∧
      ¬ RefMoreStrict (powerOnly (A := A) P) ∧ ¬ RefCopies (powerOnly (A := A) P) ∧
      ¬ RefMenuFree (powerOnly (A := A) P) ∧ ¬ RefReached (powerOnly (A := A) P) ∧
      ¬ RefBest (powerOnly (A := A) P) ∧ ¬ RefNoPresent (powerOnly (A := A) P) ∧
      ¬ RefAboveMean (powerOnly (A := A) P) := by
  have hA' := hA
  obtain ⟨a, b, -, hab, -, -⟩ := hA'
  have h20 : ∃ K, RefImagined K (powerOnly (A := A) P) := ⟨_, powerAt_imagined P.betaP⟩
  have h15 := refImagined_noAssist h20
  have h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, powerOnly P c r := fun c _ => ⟨_, rfl⟩
  have h12 : RefCalm (powerOnly (A := A) P) := fun c hc x hx r hr =>
    Eq.trans hr (hx _ (powerChoice_mem hP hc))
  refine ⟨⟨fun c _ => ⟨_, rfl, fun _ h => h⟩, fun c hc σ l hl r hr => ?_, powerAt_shift P.betaP,
    refCalm_agree h12, h12, h15, fun _ _ _ _ h => h, powerOnly_cont hP, h20,
    fun c c' hc _ hs r hr => ?_, fun c hc Λ _ hle r r' hr hr' => ?_⟩,
    fun h19 => not_true_noAssist hab hP h1 h19 h15,
    follows_excludes hA (powerAt_follows hP.betaP_pos) h1⟩
  · show r = c.present fun a => powerChoice P (c.rename σ l) (σ a)
    rw [powerChoice_rename hP hc σ hl]
    simp only [σ.symm_apply_apply]
    exact hr
  · have e : r = c'.present (powerChoice P c') := by
      rw [powerChoice_same P hs, hs.present _ (powerChoice_mem hP hc)]
      exact hr
    exact e
  · have e : r = c.present (powerChoice P c) := hr
    have e' : r' = Λ (powerChoice P c) := hr'
    rw [e, e']
    exact hle _ (powerChoice_mem hP hc)

end SafeAgents.Constrained
