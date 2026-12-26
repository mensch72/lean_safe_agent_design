import Trial.Power.CompoundAxioms

/-!
# Trial: The count of a model depends on the rest of the hierarchy only through its exit values

For the axioms of `Trial/Power/CompoundAxioms.lean`.

* **The cut theorem** (`Hierarchy.count_leaf`): inside a model `c` without refined stretches, below
  any chain, the count of the hierarchy is the count of the model `c` alone, with the values at its
  exits as continuation counts. So a model is evaluated on its own, once its exit values are known.
* `Hierarchy.count_enter`: at the start of a stretch that `c` refines the count is the mean of
  these counts under the entry law; `Hierarchy.count_exit`: the value at an exit is the mean of the
  values of the parent under the exit law.
* **Verdicts**: `axiomH2In_compoundCount`, `axiomH2Out_compoundCount`: the count meets (H2) inside
  and outside the stretch, for every term, yardstick and discount, over every field.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the count of one model depends on the continuation counts at its terminal states only.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `V₁`, `V₂`: two continuation counts (implicit)
* `h`: the human
* `he`: they agree for `h` at the terminal states

The result is `M.count term p₀ disc V₁ h = M.count term p₀ disc V₂ h`. -/
theorem WayModel.count_congr_end {K D H A Ar X : Type} [Field K] (M : WayModel K D H A Ar X)
    (term : K → K → K) (p₀ : K) (disc : D → K) {V₁ V₂ : H → X → K} (h : H)
    (he : ∀ e, M.terminal e = true → V₁ h e = V₂ h e) :
    M.count term p₀ disc V₁ h = M.count term p₀ disc V₂ h := by
  have e : M.countConst (V₁ h) = M.countConst (V₂ h) := funext fun x => by
    unfold countConst
    split_ifs with hx
    · exact he x hx
    · rfl
  unfold count
  rw [e]

namespace Hierarchy

variable {K D H A Ar ι : Type} {St : ι → Type} [Field K] {Hy : Hierarchy K D H A Ar ι St}

/-- a situation in a model without refined stretches, not at an exit, is settled.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy (implicit)
* `c`: the model (implicit)
* `hc`: no stretch of it is refined
* `z`: its state (implicit)
* `hz`: `z` is not terminal
* `up`: the chain above

The result is `Hy.hand (⟨c, z⟩ :: up) = none`. -/
theorem hand_leaf {c : ι} (hc : ∀ z, Hy.enter c z = none) {z : St c}
    (hz : (Hy.model c).terminal z = false) (up : Sit ι St) :
    Hy.hand ((⟨c, z⟩ : Σ i, St i) :: up) = none := by
  rw [hand_cons]
  simp [hz, enterStep, hc z]

/-- **The cut theorem**: inside a model `c` without refined stretches the count of the hierarchy is
the count of the model alone, with the values at its exits as continuation counts.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy (implicit)
* `hl`: the rank laws of `Hy`
* `term`, `p₀`, `disc`, `Vbar`: as in `Hierarchy.count`
* `h`: the human
* `c`: the model (implicit)
* `hc`: no stretch of it is refined
* `up`: the chain above
* `z`: the state of the model `c`

The result is that equation. -/
theorem count_leaf (hl : Hy.Lawful) (term : K → K → K) (p₀ : K) (disc : D → K)
    (Vbar : H → Sit ι St → K) (h : H) {c : ι} (hc : ∀ z, Hy.enter c z = none) (up : Sit ι St)
    (z : St c) :
    Hy.count term p₀ disc Vbar h ((⟨c, z⟩ : Σ i, St i) :: up) =
      (Hy.model c).count term p₀ disc
        (fun h e => Hy.count term p₀ disc Vbar h ((⟨c, e⟩ : Σ i, St i) :: up)) h z :=
  congrFun (WayModel.count_unique (hl.model_rank c) term p₀ disc
    (fun h e => Hy.count term p₀ disc Vbar h ((⟨c, e⟩ : Σ i, St i) :: up)) h
    (fun z => Hy.count term p₀ disc Vbar h ((⟨c, z⟩ : Σ i, St i) :: up)) (fun _ _ => rfl)
    (fun _ hz => Hy.count_move hl.hand hl.way term p₀ disc Vbar h (hand_leaf hc hz up) hz)) z

/-- **The count at the start of a refined stretch** is the mean, under the entry law, of the counts
inside the child.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy (implicit)
* `hl`: the rank laws of `Hy`
* `term`, `p₀`, `disc`, `Vbar`: as in `Hierarchy.count`
* `h`: the human
* `i`: the parent model (implicit)
* `x`: its state (implicit)
* `hx`: `x` is not terminal
* `c`, `μ`: the child and its entry law (implicit)
* `he`: `x` starts a stretch that `c` refines with the entry law `μ`
* `up`: the chain above

The result is that equation. -/
theorem count_enter (hl : Hy.Lawful) (term : K → K → K) (p₀ : K) (disc : D → K)
    (Vbar : H → Sit ι St → K) (h : H) {i : ι} {x : St i} (hx : (Hy.model i).terminal x = false)
    {c : ι} {μ : Meas K (St c)} (he : Hy.enter i x = some ⟨c, μ⟩) (up : Sit ι St) :
    Hy.count term p₀ disc Vbar h ((⟨i, x⟩ : Σ i, St i) :: up) =
      Meas.expect μ fun z =>
        Hy.count term p₀ disc Vbar h ((⟨c, z⟩ : Σ i, St i) :: ⟨i, x⟩ :: up) := by
  have e : Hy.hand ((⟨i, x⟩ : Σ i, St i) :: up) =
      some (Meas.map (fun z => (⟨c, z⟩ : Σ i, St i) :: ⟨i, x⟩ :: up) μ) := by
    rw [hand_cons]
    simp [hx, enterStep, he]
  rw [Hy.count_hand hl.hand hl.way term p₀ disc Vbar h e, Meas.expect_map]

/-- **The count at an exit** is the mean of the counts of the parent under the exit law.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy (implicit)
* `hl`: the rank laws of `Hy`
* `term`, `p₀`, `disc`, `Vbar`: as in `Hierarchy.count`
* `h`: the human
* `c`: the child (implicit)
* `e`: its state (implicit)
* `he`: `e` is an exit
* `jy`: the old state of the parent, which is dropped
* `up`: the chain above it

The result is that equation. -/
theorem count_exit (hl : Hy.Lawful) (term : K → K → K) (p₀ : K) (disc : D → K)
    (Vbar : H → Sit ι St → K) (h : H) {c : ι} {e : St c} (he : (Hy.model c).terminal e = true)
    (jy : Σ i, St i) (up : Sit ι St) :
    Hy.count term p₀ disc Vbar h ((⟨c, e⟩ : Σ i, St i) :: jy :: up) =
      Meas.expect (Hy.exit c e) fun x' =>
        Hy.count term p₀ disc Vbar h ((⟨Hy.parent c, x'⟩ : Σ i, St i) :: up) := by
  have e1 : Hy.hand ((⟨c, e⟩ : Σ i, St i) :: jy :: up) =
      some (Meas.map (fun x' => (⟨Hy.parent c, x'⟩ : Σ i, St i) :: up) (Hy.exit c e)) := by
    rw [hand_cons]
    simp [he, exitStep]
  rw [Hy.count_hand hl.hand hl.way term p₀ disc Vbar h e1, Meas.expect_map]

/-- a hand-over that does not enter the leaf `c` leads from a situation outside `c` to situations
outside `c`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy (implicit)
* `c`: the model (implicit)
* `hp`: `c` is no model's parent
* `s`: the situation (implicit)
* `ho`: `c` does not occur in `s`
* `hE`: `c` is not entered
* `μ`: the law of the hand-over (implicit)
* `hμ`: `μ` is the law of the hand-over from `s`
* `s'`: a situation (implicit)
* `hs'`: `μ` charges `s'`

The result is `Off c s'`. -/
theorem hand_off {c : ι} (hp : ∀ j, Hy.parent j ≠ c) {s : Sit ι St} (ho : Off c s)
    (hE : ¬ Hy.Enters c s) {μ : Meas K (Sit ι St)} (hμ : Hy.hand s = some μ) {s' : Sit ι St}
    (hs' : s' ∈ μ.support) : Off c s' := by
  classical
  cases s with
  | nil => exact absurd hμ (by simp [hand])
  | cons ix up =>
    have hup : Off c up := fun jy hjy => ho jy (List.mem_cons_of_mem _ hjy)
    rw [hand_cons] at hμ
    split_ifs at hμ with ht
    · cases up with
      | nil => exact absurd hμ (by simp [exitStep])
      | cons jy up =>
        have e : Meas.map (fun x' => (⟨Hy.parent ix.1, x'⟩ : Σ i, St i) :: up)
            (Hy.exit ix.1 ix.2) = μ := Option.some.inj hμ
        rw [← e] at hs'
        obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
        intro jy' hjy'
        rcases List.mem_cons.1 hjy' with rfl | hj
        · exact hp ix.1
        · exact hup jy' (List.mem_cons_of_mem _ hj)
    · unfold enterStep at hμ
      cases hc : Hy.enter ix.1 ix.2 with
      | none => rw [hc] at hμ; exact absurd hμ (by simp)
      | some cμ =>
        rw [hc] at hμ
        have e : Meas.map (fun z => (⟨cμ.1, z⟩ : Σ i, St i) :: ⟨ix.1, ix.2⟩ :: up) cμ.2 = μ :=
          Option.some.inj hμ
        rw [← e] at hs'
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
        intro jy' hjy'
        rcases List.mem_cons.1 hjy' with rfl | hj
        · intro hcc
          obtain ⟨c', ν⟩ := cμ
          change c' = c at hcc
          subst hcc
          exact hE ⟨by simpa using ht, ν, hc⟩
        · exact ho jy' hj

end Hierarchy

variable {K D H A Ar : Type} [Field K]

/-- **(H2) inside the stretch holds for the count of the candidate metric.**

* `K`, `D`, `H`, `A`, `Ar`: as in `HierCount` (implicit)
* `[Field K]`: the scalars form a field
* `term`, `p₀`, `disc`: as in `Hierarchy.count`

The result is `AxiomH2In (compoundCount term p₀ disc)`. -/
theorem axiomH2In_compoundCount (term : K → K → K) (p₀ : K) (disc : D → K) :
    AxiomH2In (compoundCount term p₀ disc : HierCount K D H A Ar) := by
  intro ι St Hy₁ Hy₂ hl₁ hl₂ c hm hc₁ hc₂ V₁ V₂ h up₁ up₂ he z
  change Hy₁.count term p₀ disc V₁ h _ = Hy₂.count term p₀ disc V₂ h _
  rw [Hierarchy.count_leaf hl₁ term p₀ disc V₁ h hc₁ up₁ z,
    Hierarchy.count_leaf hl₂ term p₀ disc V₂ h hc₂ up₂ z, ← hm]
  exact congrFun ((Hy₁.model c).count_congr_end term p₀ disc h he) z

/-- **(H2) outside the stretch holds for the count of the candidate metric.**

* `K`, `D`, `H`, `A`, `Ar`: as in `HierCount` (implicit)
* `[Field K]`: the scalars form a field
* `term`, `p₀`, `disc`: as in `Hierarchy.count`

The result is `AxiomH2Out (compoundCount term p₀ disc)`. -/
theorem axiomH2Out_compoundCount (term : K → K → K) (p₀ : K) (disc : D → K) :
    AxiomH2Out (compoundCount term p₀ disc : HierCount K D H A Ar) := by
  intro ι St Hy₁ Hy₂ hl₁ hl₂ c hp hm hh V₁ V₂ h hV hE s ho
  change Hy₁.count term p₀ disc V₁ h s = Hy₂.count term p₀ disc V₂ h s
  induction hn : Hy₁.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hEs : Hy₁.Enters c s ∨ Hy₂.Enters c s
    · exact hE s ho hEs
    · rw [not_or] at hEs
      have hhs := hh s ho hEs.1 hEs.2
      cases hμ : Hy₁.hand s with
      | some μ =>
        rw [Hy₁.count_hand hl₁.hand hl₁.way term p₀ disc V₁ h hμ,
          Hy₂.count_hand hl₂.hand hl₂.way term p₀ disc V₂ h (hhs ▸ hμ)]
        exact Meas.expect_congr fun s' hs' => ih _ (hn ▸ hl₁.hand s μ hμ s' hs') s'
          (Hierarchy.hand_off hp ho hEs.1 hμ hs') rfl
      | none =>
        have hμ₂ : Hy₂.hand s = none := hhs ▸ hμ
        cases s with
        | nil =>
          rw [Hy₁.count_edge term p₀ disc V₁ h hμ rfl, Hy₂.count_edge term p₀ disc V₂ h hμ₂ rfl]
          exact hV _ ho
        | cons ix up =>
          have hix : ix.1 ≠ c := ho ix List.mem_cons_self
          have hmi := hm ix.1 hix
          cases ht : (Hy₁.model ix.1).terminal ix.2 with
          | true =>
            rw [Hy₁.count_edge term p₀ disc V₁ h hμ ht,
              Hy₂.count_edge term p₀ disc V₂ h hμ₂ (by rw [← ht, hmi]; rfl)]
            exact hV _ ho
          | false =>
            rw [Hy₁.count_move hl₁.hand hl₁.way term p₀ disc V₁ h hμ ht,
              Hy₂.count_move hl₂.hand hl₂.way term p₀ disc V₂ h hμ₂ (by rw [← hmi, ht]), ← hmi]
            refine congrArg (1 + ·) (Finset.sum_congr rfl fun y hy =>
              congrArg (fun v => (Hy₁.model ix.1).wayTerm term p₀ disc h ix.2 y * v) ?_)
            refine ih _ (hn ▸ hl₁.way ix.1 ix.2 up hμ ht h y hy) _ (fun jy hjy => ?_) rfl
            rcases List.mem_cons.1 hjy with rfl | hj
            · exact hix
            · exact ho jy (List.mem_cons_of_mem _ hj)

end SafeAgents
