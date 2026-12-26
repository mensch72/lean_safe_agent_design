import Trial.Rules.RefAxiomsGroupsIndep
import Trial.Rules.RefAxiomsLevel
import Trial.Rules.ConstrainedContinuity

/-!
# Which axioms on a reference exclude each other (trial)

Axioms of `Trial/Rules/RefAxioms.lean`. First what follows from what:

* `refLevels_reads`: (R4), levels only, gives (R15), (R16), (R17) and (R22);
* `refTrue_calm`, `refCalm_agree`: (R19), true, gives (R12), calm, and this gives (R11), agreement.

Then the exclusions, for references that allow some number at every choice point:

| these exclude each other | Lean |
|---|---|
| (R12) calm and (R16) not reading `Λ`; so (R19) true and (R4) levels only | `not_calm_noPresent` |
| (R19) true and (R15) not reading the assistance values | `not_true_noAssist` |
| (R19) true and (R18) continuous | `not_true_cont` |
| (R8′) a further action raises it, and (R11) agreement | `not_moreStrict_agree` |
| (R8′) and (R9) an action that is there twice changes nothing | `not_moreStrict_copies` |
| (R10) not depending on the menu, (R11) and (R4) levels only | `not_menuFree_levels` |
| (R6), (R7), (R5′) with (R1) to (R4) | `not_twoSteps_groups` |

and `refTwoSteps_agree_iff`: (R1) to (R6) with (R11) leave the best or the worst action, so that a
soft reference cannot both count a group as one action and agree; `refReached_best_iff`: (R1),
(R13) and (R14), the best action reaches it and no action exceeds it, leave the best action.

**Status**: proved with the standard axioms only; no `sorry`; no new definition. Quoted for the own
version: `not_K1_K3_K4` and `not_K4_K6`, exclusions of axioms on the rule.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### What follows from what -/

/-- (R4) gives (R15), (R16), (R17) and (R22).

* `A`: the actions
* `R`: the reference (implicit)
* `h`: (R4)

The result is the conjunction. -/
theorem refLevels_reads {R : Ref A} (h : RefLevels R) :
    RefNoAssist R ∧ RefNoPresent R ∧ RefNoLevel R ∧ RefLocal R :=
  ⟨fun c hc q r hr => h c _ hc (hc.withAssist q) rfl (fun _ _ => rfl) r hr,
    fun c hc _ hc' r hr => h c _ hc hc' rfl (fun _ _ => rfl) r hr,
    fun c hc v r hr => h c { c with level := v } hc ⟨hc.ne_nil, hc.nodup, hc.cont⟩ rfl
      (fun _ _ => rfl) r hr,
    fun c c' hc hc' hs r hr => h c c' hc hc' hs.menu hs.after r hr⟩

/-- (R19) gives (R12): a true reference is the present level where this level is one number.

* `A`: the actions
* `P`: the numbers of the rule (implicit)
* `hP`: their signs
* `R`: the reference (implicit)
* `h`: (R19)

The result is (R12). -/
theorem refTrue_calm {P : Par} (hP : P.Ok) {R : Ref A} (h : RefTrue P R) : RefCalm R :=
  fun c hc _ hx r hr => (h c hc r hr).symm.trans (hx _ (law_mem hP.beta_pos hc.ne_nil hc.nodup r))

/-- (R12) gives (R11).

* `A`: the actions
* `R`: the reference (implicit)
* `h`: (R12)

The result is (R11). -/
theorem refCalm_agree {R : Ref A} (h : RefCalm R) : RefAgree R :=
  fun c hc x _ hx _ r hr => h c hc x hx r hr

/-! ### What the reference reads -/

/-- **A calm reference reads `Λ`**: (R12) and (R16) exclude each other.

* `A`: the actions
* `a`: an action
* `R`: the reference (implicit)
* `h1`: some number is allowed at every choice point
* `h12`: (R12)

The result is that (R16) fails. -/
theorem not_calm_noPresent (a : A) {R : Ref A} (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r)
    (h12 : RefCalm R) : ¬ RefNoPresent R := fun h16 => by
  have hc := plainPoint_ok (List.cons_ne_nil a []) (by simp) fun _ => (0 : ℝ)
  have hc' : ({ plainPoint [a] (fun _ => 0) with present := fun _ => 1 } : ChoicePoint A).Ok :=
    ⟨hc.ne_nil, hc.nodup, continuousOn_const⟩
  obtain ⟨r, hr⟩ := h1 _ hc
  exact zero_ne_one ((h12 _ hc (0 : ℝ) (fun _ _ => rfl) r hr).symm.trans
    (h12 _ hc' (1 : ℝ) (fun _ _ => rfl) r (h16 _ hc _ hc' r hr)))

/-- **A true reference reads the assistance values**: (R19) and (R15) exclude each other, for two
different actions. (The own version makes the reference depend on what the robot is about to do.)

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ
* `P`: the numbers of the rule (implicit)
* `hP`: their signs
* `R`: the reference (implicit)
* `h1`: some number is allowed at every choice point
* `h19`: (R19)

The result is that (R15) fails. -/
theorem not_true_noAssist {a b : A} (hab : a ≠ b) {P : Par} (hP : P.Ok) {R : Ref A}
    (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r) (h19 : RefTrue P R) : ¬ RefNoAssist R :=
  fun h15 => not_K1_K3_K4 hab (fun _ => R) hP
    ⟨fun c hc => (h1 c hc).imp fun r hr => ⟨P.law c r, hr, rfl⟩,
      fun c hc q r _ hr => ⟨_, h15 c hc q r hr.1, rfl⟩,
      (axiomK4_iff (fun _ => R) P).2 fun c hc r hr => h19 c hc r hr⟩

/-- **A true reference jumps**: (R19) and (R18) exclude each other, for two different actions.

* `A`, `a`, `b`, `hab`, `P`, `hP`, `R`, `h19`: as in `not_true_noAssist`

The result is that (R18) fails. -/
theorem not_true_cont {a b : A} (hab : a ≠ b) {P : Par} (hP : P.Ok) {R : Ref A}
    (h19 : RefTrue P R) : ¬ RefCont R := fun h18 =>
  not_K4_K6 hab (fun _ => R) hP
    ⟨(axiomK4_iff (fun _ => R) P).2 fun c hc r hr => h19 c hc r hr,
      family_K6 (V := fun _ => R) hP h18⟩

/-! ### Further actions, copies, the menu -/

/-- **(R8′) and (R11) exclude each other**, for two different actions: where all levels are the same
number, a further action cannot raise a reference that is this number.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ
* `R`: the reference (implicit)
* `h1`: some number is allowed at every choice point
* `h11`: (R11)

The result is that (R8′) fails. -/
theorem not_moreStrict_agree {a b : A} (hab : a ≠ b) {R : Ref A}
    (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r) (h11 : RefAgree R) : ¬ RefMoreStrict R :=
  fun h8 => by
  have hc := plainPoint_ok (List.cons_ne_nil b []) (by simp) fun _ => (0 : ℝ)
  have hc' := plainPair_ok hab fun _ => (0 : ℝ)
  obtain ⟨r, hr⟩ := h1 _ hc
  obtain ⟨r', hr'⟩ := h1 _ hc'
  have e := h8 _ hc a (by simp [plainPoint, hab]) hc' r r' hr hr'
  rw [h11 _ hc 0 (fun _ _ => rfl) (fun _ _ => rfl) rfl r hr,
    h11 _ hc' 0 (fun _ _ => rfl) (fun _ _ => rfl) rfl r' hr'] at e
  exact lt_irrefl _ e

/-- **(R8′) and (R9) exclude each other**, for two different actions.

* `A`, `a`, `b`, `hab`, `R`, `h1`: as in `not_moreStrict_agree`
* `h9`: (R9)

The result is that (R8′) fails. -/
theorem not_moreStrict_copies {a b : A} (hab : a ≠ b) {R : Ref A}
    (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r) (h9 : RefCopies R) : ¬ RefMoreStrict R :=
  fun h8 => by
  have hc := plainPoint_ok (List.cons_ne_nil b []) (by simp) fun _ => (0 : ℝ)
  have hc' := plainPair_ok hab fun _ => (0 : ℝ)
  have ha : a ∉ (plainPoint [b] fun _ => (0 : ℝ)).menu := by simp [plainPoint, hab]
  obtain ⟨r, hr⟩ := h1 _ hc
  obtain ⟨r', hr'⟩ := h1 _ hc'
  exact (h8 _ hc a ha hc' r r' hr hr').ne' (h9 _ hc b List.mem_cons_self a ha hc' rfl rfl
    (fun _ _ _ _ => rfl) r r' hr hr')

/-- **(R4), (R10) and (R11) exclude each other**, for two different actions: a reference that reads
the levels after the available actions only depends on which actions these are.

* `A`, `a`, `b`, `hab`, `R`, `h1`, `h11`: as in `not_moreStrict_agree`
* `h4`: (R4)

The result is that (R10) fails. -/
theorem not_menuFree_levels {a b : A} (hab : a ≠ b) {R : Ref A}
    (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r) (h4 : RefLevels R) (h11 : RefAgree R) :
    ¬ RefMenuFree R := fun h10 => by
  classical
  obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 0 ∧ ℓ b = 1 :=
    ⟨fun u => if u = a then 0 else 1, ite_eq_left rfl, ite_eq_right hab.symm⟩
  have key : ∀ (d : A) (x : ℝ), ℓ d = x → ∀ r, R (plainPoint [d] ℓ) r → r = x := by
    intro d x hx r hr
    have hc := plainPoint_ok (List.cons_ne_nil d []) (by simp) ℓ
    have hc' : (⟨[d], ℓ, fun _ => 0, fun _ => x, x⟩ : ChoicePoint A).Ok :=
      ⟨hc.ne_nil, hc.nodup, continuousOn_const⟩
    exact h11 _ hc' x (fun u hu => by rw [List.mem_singleton.1 hu]; exact hx) (fun _ _ => rfl) rfl r
      (h4 _ _ hc hc' rfl (fun _ _ => rfl) r hr)
  have hc := plainPoint_ok (List.cons_ne_nil a []) (by simp) ℓ
  obtain ⟨r, hr⟩ := h1 _ hc
  exact zero_ne_one ((key a 0 ha r hr).symm.trans (key b 1 hb r (h10 _ hc [b]
    (plainPoint_ok (List.cons_ne_nil b []) (by simp) ℓ) r hr)))

/-! ### The two readings of a choice in two steps -/

/-- **(R6) with (R1) to (R5) and (R11)** leaves the level after the best or after the worst action,
for three different actions: no soft maximum agrees.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the reference

The result is the equivalence. -/
theorem refTwoSteps_agree_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (R : Ref A) :
    (RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefMono R ∧ RefTwoSteps R ∧ RefAgree R) ↔
      SameRef R bestRef ∨ SameRef R worstRef := by
  have hA' := hA
  obtain ⟨a, b, z, hab, -, -⟩ := hA'
  constructor
  · rintro ⟨h1, h4, h2, h3, h5, h6, h11⟩
    rcases (refTwoSteps_iff hA R).1 ⟨h1, h4, h2, h3, h5, h6⟩ with ⟨β, hβ, h⟩ | h
    · have hc := plainPair_ok hab fun _ => (0 : ℝ)
      have e := h11 _ hc 0 (fun _ _ => rfl) (fun _ _ => rfl) rfl _ ((h _ hc _).2 rfl)
      have e2 : softMax β (plainPoint [a, b] fun _ => (0 : ℝ)).menu
          (plainPoint [a, b] fun _ => (0 : ℝ)).after = 0 + Real.log 2 / β := softMax_two hβ a b 0
      rw [e2, zero_add] at e
      exact absurd e (div_ne_zero (Real.log_pos one_lt_two).ne' hβ)
    · exact h
  · have key : ∀ c : ChoicePoint A, c.Ok → ∀ x, (∀ u ∈ c.menu, c.after u = x) → ∀ r,
        (∃ u ∈ c.menu, c.after u = r) → r = x := by
      rintro c - x hx r ⟨u, hu, e⟩
      rw [← e, hx u hu]
    rintro (h | h)
    · obtain ⟨h1, h4, h2, h3, h5, h6⟩ := (refTwoSteps_iff hA R).2 (Or.inr (Or.inl h))
      exact ⟨h1, h4, h2, h3, h5, h6, fun c hc x hx _ _ r hr => key c hc x hx r ((h c hc r).1 hr).1⟩
    · obtain ⟨h1, h4, h2, h3, h5, h6⟩ := (refTwoSteps_iff hA R).2 (Or.inr (Or.inr h))
      exact ⟨h1, h4, h2, h3, h5, h6, fun c hc x hx _ _ r hr => key c hc x hx r ((h c hc r).1 hr).1⟩

/-- **The two readings of a choice in two steps exclude each other**: at least three actions; no
reference meets (R1), (R2), (R3), (R4), (R5′) and both (R6) and (R7).

* `A`: the actions
* `hA`: there are three different actions
* `R`: the reference

The result is the negation of the conjunction. -/
theorem not_twoSteps_groups (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (R : Ref A) :
    ¬ (RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefStrict R ∧ RefTwoSteps R ∧
      RefGroups R) := by
  have hA' := hA
  obtain ⟨a, b, z, hab, haz, hbz⟩ := hA'
  rintro ⟨h1, h4, h2, h3, h5, h6, h7⟩
  -- it agrees, so that it is the best or the worst action, which is not strictly monotone
  obtain ⟨β, h, -⟩ := (refGroups_iff hA R).1 ⟨h1, h4, h2, h3, h5, h7⟩
  have h11 : RefAgree R := fun c hc x hx _ _ r hr => by
    have e : r = expMean β c.menu c.after := (h c hc r).1 hr
    refine e.trans (Eq.symm ((expMean_iff β hc.ne_nil _ _).2 ?_))
    rw [List.map_congr_left fun u hu => by rw [hx u hu], List.map_const', List.sum_replicate,
      nsmul_eq_mul]
  classical
  have hs : ∀ ℓ ℓ' : A → ℝ, (∀ u ∈ [a, b], ℓ u ≤ ℓ' u) → (∃ u ∈ [a, b], ℓ u < ℓ' u) →
      ∀ r r', R (plainPoint [a, b] ℓ) r → R (plainPoint [a, b] ℓ') r' → r < r' :=
    fun ℓ ℓ' => h5 _ (plainPair_ok hab ℓ) ℓ'
  obtain ⟨f, hf, hf'⟩ : ∃ f : ℝ → A → ℝ, (∀ x, f x a = 0) ∧ ∀ x, f x b = x :=
    ⟨fun x t => if t = a then 0 else x, fun x => ite_eq_left rfl, fun x => ite_eq_right hab.symm⟩
  have hup : ∀ x y : ℝ, x < y → (∀ u ∈ [a, b], f x u ≤ f y u) ∧ ∃ u ∈ [a, b], f x u < f y u :=
    fun x y hxy => ⟨fun u hu => by
      rcases List.mem_pair.1 hu with rfl | rfl
      · exact ((hf x).trans (hf y).symm).le
      · rw [hf', hf']
        exact hxy.le, b, by simp, by rwa [hf', hf']⟩
  rcases (refTwoSteps_agree_iff hA R).1
    ⟨h1, h4, h2, h3, refMono_of_strict h1 h4 h5, h6, h11⟩ with h | h
  · -- the best action: raise the worse one
    have hv : ∀ x : ℝ, x ≤ 0 → R (plainPoint [a, b] (f x)) 0 := fun x hx =>
      (h _ (plainPair_ok hab _) 0).2 ⟨⟨a, by simp [plainPoint], hf x⟩, fun u hu => by
        rcases List.mem_pair.1 hu with rfl | rfl
        · exact (hf x).le
        · exact (hf' x).le.trans hx⟩
    obtain ⟨i, j⟩ := hup (-2) (-1) (by norm_num)
    exact lt_irrefl _ (hs _ _ i j 0 0 (hv _ (by norm_num)) (hv _ (by norm_num)))
  · have hv : ∀ x : ℝ, 0 ≤ x → R (plainPoint [a, b] (f x)) 0 := fun x hx =>
      (h _ (plainPair_ok hab _) 0).2 ⟨⟨a, by simp [plainPoint], hf x⟩, fun u hu => by
        rcases List.mem_pair.1 hu with rfl | rfl
        · exact (hf x).ge
        · exact hx.trans (hf' x).ge⟩
    obtain ⟨i, j⟩ := hup 1 2 (by norm_num)
    exact lt_irrefl _ (hs _ _ i j 0 0 (hv _ (by norm_num)) (hv _ (by norm_num)))

/-- **(R13) and (R14) with (R1)** leave the level after the best action.

* `A`: the actions
* `R`: the reference

The result is the equivalence. -/
theorem refReached_best_iff (R : Ref A) :
    (RefOne R ∧ RefReached R ∧ RefBest R) ↔ SameRef R bestRef := by
  constructor
  · rintro ⟨h1, h13, h14⟩ c hc r
    have key : ∀ r, R c r → bestRef c r := fun r hr => by
      obtain ⟨a, ha, h⟩ := h13 c hc r hr
      exact ⟨⟨a, ha, le_antisymm (h14 c hc r hr a ha) h⟩, h14 c hc r hr⟩
    refine ⟨key r, fun h => ?_⟩
    obtain ⟨r', hr', -⟩ := h1 c hc
    rw [(bestRef_axioms.1 c hc).unique h (key r' hr')]
    exact hr'
  · intro h
    refine ⟨h.symm.refOne bestRef_axioms.1, fun c hc r hr => ?_, fun c hc r hr => ?_⟩
    · obtain ⟨⟨a, ha, e⟩, -⟩ := (h c hc r).1 hr
      exact ⟨a, ha, e.ge⟩
    · exact ((h c hc r).1 hr).2

end SafeAgents.Constrained
