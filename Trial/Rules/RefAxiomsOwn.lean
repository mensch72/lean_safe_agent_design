import Trial.Rules.RefAxiomsMap
import Trial.Rules.ConstrainedCounter

/-!
# The own versions of the reference, characterised (trial)

The own version of the reference solves `Λ(π_r) = r`: the reference is the long-term power that
people have at `s` under the law `π_r` that results from it, (R19). Three more axioms speak of the
number and of that level:

* (R23) `RefKept`: the level that results is at least the reference; the rule **keeps** it;
* (R24) `RefHighest`: no higher number is kept in this sense;
* (R24′) `RefLowest`: at no lower number the level that results stays at or below that number;
* (R25) `RefPresentUp`: if `Λ` is at least as high under every law on the menu, the reference does
  not fall.

Theorems, for numbers of the rule with `Par.Ok`:

* **`own_iff`**: `own` is the weakest true reference: it is true, and it allows whatever a true
  reference allows.
* **`ownGreatest_iff`**: a reference meets (R1), (R23) and (R24) if and only if it is `ownGreatest`:
  the highest number that the rule keeps when it uses it is a solution.
* **`ownLeast_iff`**: the mirror image, with the lowest number that the level does not exceed.
* `ownGreatest_presentUp`, `ownLeast_presentUp`: both meet (R25).
* `true_not_enough`: (R1), (R19), (R2) and (R25) do not single out one of the two: a reference that
  is the greatest solution where the level set earlier is at least 0, and else the least one.

**Status**: proved with the standard axioms only; no `sorry`. New definitions, for review:
`RefKept`, `RefHighest`, `RefLowest`, `RefPresentUp`.
-/

namespace SafeAgents.Constrained

open Set Function

variable {A : Type}

/-! ### The axioms -/

/-- **(R23) Kept**: the long-term power that people have at `s` under the law that results from the
reference is at least the reference.

* `A`: the actions
* `P`: the numbers of the rule
* `R`: the reference

The result is that proposition. -/
def RefKept (P : Par) (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ r, R c r → r ≤ c.present (P.law c r)

/-- **(R24) The highest one**: a number that is higher than the reference is not kept: if the rule
used it, the long-term power at `s` would be below it.

* `A`: the actions
* `P`: the numbers of the rule
* `R`: the reference

The result is that proposition. -/
def RefHighest (P : Par) (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ r, R c r → ∀ x, x ≤ c.present (P.law c x) → x ≤ r

/-- **(R24′) The lowest one**: a number that is lower than the reference is exceeded: if the rule
used it, the long-term power at `s` would be above it.

* `A`: the actions
* `P`: the numbers of the rule
* `R`: the reference

The result is that proposition. -/
def RefLowest (P : Par) (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ r, R c r → ∀ x, c.present (P.law c x) ≤ x → r ≤ x

/-- **(R25) Monotone in the present function**: if the long-term power at `s` is at least as high
under every law on the menu, and nothing else changes, the reference does not fall.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefPresentUp (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ Λ, ({ c with present := Λ } : ChoicePoint A).Ok →
    (∀ p ∈ lawsOn c.menu, c.present p ≤ Λ p) →
    ∀ r r', R c r → R { c with present := Λ } r' → r ≤ r'

/-! ### Solutions above and below a number -/

/-- **Above every number that is kept there is a solution.**

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of the numbers
* `c`: the choice point
* `hc`: the laws of the choice point
* `x`: the number (implicit)
* `hx`: it is kept

The result is a solution `r ≥ x` of `Λ(π_r) = r`. -/
theorem own_above {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) {x : ℝ}
    (hx : x ≤ c.present (P.law c x)) : ∃ r, own P c r ∧ x ≤ r := by
  obtain ⟨m, M, h⟩ := present_bounded hc
  have hb := fun r => h _ (law_mem hP.beta_pos hc.ne_nil hc.nodup r)
  obtain ⟨r, hr, hr'⟩ := exists_mem_Icc_isFixedPt (a := x) (b := M)
    (continuous_present_law hP hc).continuousOn (hx.trans (hb x).2) hx (hb M).2
  exact ⟨r, hr', hr.1⟩

/-- **Below every number that is not exceeded there is a solution.**

* `A`, `P`, `hP`, `c`, `hc`: as in `own_above`
* `x`: the number (implicit)
* `hx`: it is not exceeded

The result is a solution `r ≤ x` of `Λ(π_r) = r`. -/
theorem own_below {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) {x : ℝ}
    (hx : c.present (P.law c x) ≤ x) : ∃ r, own P c r ∧ r ≤ x := by
  obtain ⟨m, M, h⟩ := present_bounded hc
  have hb := fun r => h _ (law_mem hP.beta_pos hc.ne_nil hc.nodup r)
  obtain ⟨r, hr, hr'⟩ := exists_mem_Icc_isFixedPt (a := m) (b := x)
    (continuous_present_law hP hc).continuousOn ((hb x).1.trans hx) (hb m).1 hx
  exact ⟨r, hr', hr.2⟩

/-- **The greatest solution is the greatest number that is kept.**

* `A`, `P`, `hP`, `c`, `hc`: as in `own_above`
* `r`: the reference

The result is the equivalence. -/
theorem ownGreatest_eq {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) (r : ℝ) :
    ownGreatest P c r ↔ IsGreatest {x | x ≤ c.present (P.law c x)} r := by
  constructor
  · intro h
    refine ⟨(show c.present (P.law c r) = r from h.1).ge, fun x hx => ?_⟩
    obtain ⟨r', hr', hle⟩ := own_above hP hc hx
    exact hle.trans (h.2 hr')
  · intro h
    obtain ⟨r', hr', hle⟩ := own_above hP hc h.1
    have h1 : r' ≤ r := h.2 (show c.present (P.law c r') = r' from hr').ge
    refine ⟨le_antisymm hle h1 ▸ hr', fun x hx => h.2 (show c.present (P.law c x) = x from hx).ge⟩

/-- **The least solution is the least number that is not exceeded.**

* `A`, `P`, `hP`, `c`, `hc`: as in `own_above`
* `r`: the reference

The result is the equivalence. -/
theorem ownLeast_eq {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) (r : ℝ) :
    ownLeast P c r ↔ IsLeast {x | c.present (P.law c x) ≤ x} r := by
  constructor
  · intro h
    refine ⟨(show c.present (P.law c r) = r from h.1).le, fun x hx => ?_⟩
    obtain ⟨r', hr', hle⟩ := own_below hP hc hx
    exact (h.2 hr').trans hle
  · intro h
    obtain ⟨r', hr', hle⟩ := own_below hP hc h.1
    have h1 : r ≤ r' := h.2 (show c.present (P.law c r') = r' from hr').le
    refine ⟨le_antisymm hle h1 ▸ hr', fun x hx => h.2 (show c.present (P.law c x) = x from hx).le⟩

/-! ### The characterisations -/

/-- **`own` is the weakest true reference.**

* `A`: the actions
* `P`: the numbers of the rule
* `R`: the reference

The result: `R` is `own P` if and only if it is true and allows whatever a true reference allows. -/
theorem own_iff (P : Par) (R : Ref A) :
    SameRef R (own P) ↔ RefTrue P R ∧ ∀ R' : Ref A, RefTrue P R' →
      ∀ c : ChoicePoint A, c.Ok → ∀ r, R' c r → R c r :=
  ⟨fun h => ⟨fun c hc r hr => (h c hc r).1 hr, fun _ h' c hc r hr => (h c hc r).2 (h' c hc r hr)⟩,
    fun h c hc r => ⟨fun hr => h.1 c hc r hr, fun hr => h.2 (own P) (fun _ _ _ h => h) c hc r hr⟩⟩

/-- **The greatest solution, characterised**: a reference meets (R1), (R23) and (R24) if and only if
it is `ownGreatest`.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of the numbers
* `R`: the reference

The result is the equivalence. -/
theorem ownGreatest_iff {P : Par} (hP : P.Ok) (R : Ref A) :
    (RefOne R ∧ RefKept P R ∧ RefHighest P R) ↔ SameRef R (ownGreatest P) := by
  constructor
  · rintro ⟨h1, h23, h24⟩ c hc r
    refine ⟨fun hr => (ownGreatest_eq hP hc r).2 ⟨h23 c hc r hr, h24 c hc r hr⟩, fun hr => ?_⟩
    obtain ⟨r', hr', -⟩ := h1 c hc
    rw [((ownGreatest_eq hP hc r).1 hr).unique ⟨h23 c hc r' hr', h24 c hc r' hr'⟩]
    exact hr'
  · intro h
    refine ⟨h.symm.refOne fun c hc => ?_, fun c hc r hr => ?_, fun c hc r hr => ?_⟩
    · obtain ⟨r, hr⟩ := ownGreatest_exists hP hc
      exact ⟨r, hr, fun r' hr' => IsGreatest.unique hr' hr⟩
    · exact ((ownGreatest_eq hP hc r).1 ((h c hc r).1 hr)).1
    · exact ((ownGreatest_eq hP hc r).1 ((h c hc r).1 hr)).2

/-- **The least solution, characterised**: a reference meets (R1), (R24′) and the mirror image of
(R23), the level that results does not exceed it, if and only if it is `ownLeast`.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of the numbers
* `R`: the reference

The result is the equivalence. -/
theorem ownLeast_iff {P : Par} (hP : P.Ok) (R : Ref A) :
    (RefOne R ∧ (∀ c : ChoicePoint A, c.Ok → ∀ r, R c r → c.present (P.law c r) ≤ r) ∧
      RefLowest P R) ↔ SameRef R (ownLeast P) := by
  constructor
  · rintro ⟨h1, h23, h24⟩ c hc r
    refine ⟨fun hr => (ownLeast_eq hP hc r).2 ⟨h23 c hc r hr, h24 c hc r hr⟩, fun hr => ?_⟩
    obtain ⟨r', hr', -⟩ := h1 c hc
    rw [((ownLeast_eq hP hc r).1 hr).unique ⟨h23 c hc r' hr', h24 c hc r' hr'⟩]
    exact hr'
  · intro h
    refine ⟨h.symm.refOne fun c hc => ?_, fun c hc r hr => ?_, fun c hc r hr => ?_⟩
    · obtain ⟨r, hr⟩ := ownLeast_exists hP hc
      exact ⟨r, hr, fun r' hr' => IsLeast.unique hr' hr⟩
    · exact ((ownLeast_eq hP hc r).1 ((h c hc r).1 hr)).1
    · exact ((ownLeast_eq hP hc r).1 ((h c hc r).1 hr)).2

/-! ### Monotone in the present function -/

/-- **The greatest solution rises if `Λ` rises.**

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of the numbers

The result is (R25). -/
theorem ownGreatest_presentUp {P : Par} (hP : P.Ok) : RefPresentUp (ownGreatest (A := A) P) := by
  intro c hc Λ hc' hle r r' hr hr'
  refine ((ownGreatest_eq hP hc' r').1 hr').2 ?_
  exact ((ownGreatest_eq hP hc r).1 hr).1.trans
    (hle _ (law_mem hP.beta_pos hc.ne_nil hc.nodup r))

/-- **The least solution rises if `Λ` rises.**

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of the numbers

The result is (R25). -/
theorem ownLeast_presentUp {P : Par} (hP : P.Ok) : RefPresentUp (ownLeast (A := A) P) := by
  intro c hc Λ hc' hle r r' hr hr'
  refine ((ownLeast_eq hP hc r).1 hr).2 ?_
  exact (hle _ (law_mem hP.beta_pos hc.ne_nil hc.nodup r')).trans
    ((ownLeast_eq hP hc' r').1 hr').1

/-- **The axioms (R1), (R19), (R2) and (R25) do not single out one solution**: the reference that is
the greatest solution where the level set earlier is at least 0, and else the least one, meets them;
it is neither the greatest nor the least solution. (It reads the level that was set earlier. The
greatest solution on menus with an even number of actions, the least one on the others, does not and
meets the four axioms too [by hand].)

* `P`: the numbers of the rule
* `hP`: the signs of the numbers

The result is such a reference, for three actions. -/
theorem true_not_enough {P : Par} (hP : P.Ok) : ∃ R : Ref (Fin 3), RefOne R ∧ RefTrue P R ∧
    RefNames R ∧ RefPresentUp R ∧ ¬ SameRef R (ownGreatest P) ∧ ¬ SameRef R (ownLeast P) := by
  refine ⟨fun c r => (0 ≤ c.level → ownGreatest P c r) ∧ (¬ 0 ≤ c.level → ownLeast P c r),
    fun c hc => ?_, fun c hc r hr => ?_, fun c hc σ l hl r hr => ?_,
    fun c hc Λ hc' hle r r' hr hr' => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases h0 : 0 ≤ c.level
    · obtain ⟨r, hr⟩ := ownGreatest_exists hP hc
      exact ⟨r, ⟨fun _ => hr, fun h => absurd h0 h⟩, fun r' hr' =>
        IsGreatest.unique (hr'.1 h0) hr⟩
    · obtain ⟨r, hr⟩ := ownLeast_exists hP hc
      exact ⟨r, ⟨fun h => absurd h h0, fun _ => hr⟩, fun r' hr' => IsLeast.unique (hr'.2 h0) hr⟩
  · by_cases h0 : 0 ≤ c.level
    · exact (hr.1 h0).1
    · exact (hr.2 h0).1
  · have hs : {x | own P (c.rename σ l) x} = {x | own P c x} :=
      Set.ext fun x => own_rename hP.beta_pos hc σ hl x
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · show IsGreatest {x | own P (c.rename σ l) x} r
      rw [hs]
      exact hr.1 h0
    · show IsLeast {x | own P (c.rename σ l) x} r
      rw [hs]
      exact hr.2 h0
  · by_cases h0 : 0 ≤ c.level
    · exact ownGreatest_presentUp hP c hc Λ hc' hle r r' (hr.1 h0) (hr'.1 h0)
    · exact ownLeast_presentUp hP c hc Λ hc' hle r r' (hr.2 h0) (hr'.2 h0)
  · -- a choice point with two solutions, where the level set earlier is -1
    obtain ⟨c, hc, x, y, hx, hy, hxy⟩ := own_two_solutions hP
    have hc' : ({ c with level := -1 } : ChoicePoint (Fin 3)).Ok := ⟨hc.ne_nil, hc.nodup, hc.cont⟩
    obtain ⟨r, hr⟩ := ownLeast_exists hP hc'
    have h0 : ¬ (0 : ℝ) ≤ -1 := by norm_num
    have hr' := (h _ hc' r).1 ⟨fun h => absurd h h0, fun _ => hr⟩
    have e : ∀ z, own P c z → z = r := fun z hz => le_antisymm (hr'.2 hz) (hr.2 hz)
    exact hxy (by rw [e x hx, e y hy])
  · obtain ⟨c, hc, x, y, hx, hy, hxy⟩ := own_two_solutions hP
    have hc' : ({ c with level := 0 } : ChoicePoint (Fin 3)).Ok := ⟨hc.ne_nil, hc.nodup, hc.cont⟩
    obtain ⟨r, hr⟩ := ownGreatest_exists hP hc'
    have hr' := (h _ hc' r).1 ⟨fun _ => hr, fun h => absurd le_rfl h⟩
    have e : ∀ z, own P c z → z = r := fun z hz => le_antisymm (hr.2 hz) (hr'.2 hz)
    exact hxy (by rw [e x hx, e y hy])

end SafeAgents.Constrained
