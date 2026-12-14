import Trial.Aspiration.Rule
import Trial.Models.Inputs

/-!
# Trial: the AI player's memory and its updating rules (plan task 2.5)

The specification is `notes/mind.md`, Sections 1.1 and 2.  Nothing here changes the core or
another trial file.  The updating rule is a parameter of the AI player, as the decision rule is;
the Bayes filter is one candidate rule (`bayes`), studied together with other candidates against
candidate axioms.

* **Sensors and views.**  `Sensor`, `Sensor.ofMove`, `view`, `ownSensor`, `SeesOwnPlay`.
* **The occupation measure** (L14).  `occ` through `linValue` with values in `Meas K X`; its
  defining equation `occ_eq`; `occ_eq_pathLaw` (statement, task 5.2).
* **The Bayes candidate in forward form.**  `bayesStep`, `fwd`, `fwdNormal` with
  `fwdNormal_toFinsupp`; `viewMass`; `fwd_eq_viewMass` (statement, task 5.2).
* **The posterior in product form** (L9 (c)).  `IsPosteriorOf`, `normalise`,
  `normalise_isPosteriorOf`, `normalise_isProb`, `normalise_zero`, `normalise_fold`.
* **The memory as a state component** (L2).  `MemoryOf`, `RecordsView`, `MemTicks`, `fibre`,
  `IsBeliefAt`, `fibre_mass_le_one`, `fwd_eq_fibre` (statement, task 5.2), `withMind`,
  `augment_wf`, `mindPolicy`, `ReadsMind`; `Filter`, `Filter.IsBayes`, `Filter.history`,
  `Filter.exact` (statement, task 5.2); `reachableBeliefs`.
* **The own policy** (question C19).  `bayesStepFree`, `fwdFree`, `fwdFree_update`, `WithinMem`,
  `fwd_factor` (statement, task 5.2), `posterior_update`; the example `Forgetful`.
* **Updating rules.**  `UpdateRule`, `UpdateRule.run`, `Filter.Implements`; candidates `bayes`,
  `noUpdate`, `predictOnly`, `resetAt`, `partialBayes`; candidate axioms `AgreesAtPositive`,
  `ProductForm`, `StaysProb`, `OrderIndependent`, `PathConsistent`, `Filter.Ticks`; which
  candidates satisfy which (proofs, and counterexamples on `Forgetful` by the kernel).
* **Route I.**  `GameSig.withInfo`, `augmentInfo`, `augmentInfo_isMove`, `augmentInfo_rankLaw`,
  `augmentInfo_step`, `perfectRecall_of_recordsView`.
* **Hypotheses ϑ.**  `HypFixed`, `withRoot`, `withRoot_wf`, `pathLawFrom_withRoot`,
  `fwd_withRoot`; the example `Coin`, by the kernel.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω Mem Y : Type}

/-! ### Small facts on weighted lists (list level) -/

namespace FD

variable {α β γ : Type}

theorem map_map (f : α → β) (g : β → γ) (d : FinDist K α) :
    (d.map f).map g = d.map (g ∘ f) := by
  simp [FinDist.map, List.map_map, Function.comp_def]

theorem bind_map [Mul K] (f : α → β) (d : FinDist K α) (k : β → FinDist K γ) :
    (d.map f).bind k = d.bind (k ∘ f) := by
  simp [FinDist.map, FinDist.bind, List.flatMap_map]

theorem map_bind [Mul K] (d : FinDist K α) (k : α → FinDist K β) (f : β → γ) :
    (d.bind k).map f = d.bind fun a => (k a).map f := by
  simp [FinDist.map, FinDist.bind, List.map_flatMap, List.map_map, Function.comp_def]

theorem filter_bind [Mul K] (d : FinDist K α) (k : α → FinDist K β) (p : β → Bool) :
    (d.bind k).filter p = d.bind fun a => (k a).filter p := by
  simp [FinDist.filter, FinDist.bind, List.filter_flatMap, List.filter_map, Function.comp_def]

theorem filter_map (f : α → β) (d : FinDist K α) (p : β → Bool) :
    (d.map f).filter p = (d.filter (p ∘ f)).map f := by
  simp [FinDist.filter, FinDist.map, List.filter_map, Function.comp_def]

theorem bind_congr [Mul K] (d : FinDist K α) {k k' : α → FinDist K β} (h : ∀ a, k a = k' a) :
    d.bind k = d.bind k' := by
  rw [funext h]

theorem mass_map [AddMonoid K] (f : α → β) (d : FinDist K α) : (d.map f).mass = d.mass := by
  simp [FinDist.mass, FinDist.map, List.map_map, Function.comp_def]

theorem nonNeg_map [Zero K] [LE K] (f : α → β) {d : FinDist K α} (h : d.NonNeg) :
    (d.map f).NonNeg := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact h q hq

theorem nonNeg_filter [Zero K] [LE K] (p : α → Bool) {d : FinDist K α} (h : d.NonNeg) :
    (d.filter p).NonNeg := fun q hq => h q (List.mem_filter.1 hq).1

theorem nonNeg_bind [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    {k : α → FinDist K β} (hd : d.NonNeg) (hk : ∀ a, (k a).NonNeg) : (d.bind k).NonNeg := by
  intro q hq
  obtain ⟨p, hp, r, hr, rfl⟩ := FinDist.mem_entries_bind.1 hq
  exact mul_nonneg (hd p hp) (hk p.1 r hr)

theorem mass_reweight_const [NonUnitalNonAssocSemiring K] (c : K) (d : FinDist K α) :
    (d.reweight fun _ => c).mass = d.mass * c := by
  simp [FinDist.mass, FinDist.reweight, List.map_map, Function.comp_def, List.sum_map_mul_right]

theorem weight_reweight_const [DecidableEq α] [NonUnitalNonAssocSemiring K] (c : K)
    (d : FinDist K α) (a : α) : (d.reweight fun _ => c).weight a = d.weight a * c := by
  simp [FinDist.weight, FinDist.reweight, List.filter_map, Function.comp_def, List.map_map,
    List.sum_map_mul_right]

/-- a non-negative list of mass zero has only weights zero -/
theorem weight_zero_of_mass_zero [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {d : FinDist K α} (hd : d.NonNeg) (hm : d.mass = 0) : ∀ p ∈ d.entries, p.2 = 0 := by
  intro p hp
  refine List.all_zero_of_le_zero_le_of_sum_eq_zero (l := d.entries.map Prod.snd) ?_ hm
    (List.mem_map.2 ⟨p, hp, rfl⟩)
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact hd q hq

theorem mass_nonneg [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K] {d : FinDist K α}
    (hd : d.NonNeg) : 0 ≤ d.mass := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact hd q hq

/-- reweighting by the constant `1` changes nothing -/
theorem reweight_one [MulOneClass K] (d : FinDist K α) : (d.reweight fun _ => (1 : K)) = d := by
  obtain ⟨l⟩ := d
  simp [FinDist.reweight]

theorem pure_bind [MulOneClass K] (a : α) (k : α → FinDist K β) :
    (FinDist.pure a : FinDist K α).bind k = k a := by
  cases h : k a with
  | mk l => simp [FinDist.pure, FinDist.bind, h]

theorem bind_zero [Mul K] (d : FinDist K α) :
    (d.bind fun _ => (FinDist.zero : FinDist K β)) = FinDist.zero := by
  simp [FinDist.bind, FinDist.zero]

end FD

/-! ### Sensors and views (Section 2.1) -/

/-- **a sensor**: what is perceived of a complete move, read from the event type, the pre-event
state, the action and the landing state (the arguments of the landing update of `augment`) -/
abbrev Sensor (S : GameSig) (X Ω : Type) : Type := S.E → X → S.A → X → Ω

/-- the reading of a recorded move -/
def Sensor.ofMove (see : Sensor S X Ω) (m : Move S X) : Ω := see m.e m.y m.a m.dst

/-- a sensor read through a map of states (for a form whose states carry more) -/
def Sensor.comap {X' : Type} (see : Sensor S X Ω) (f : X' → X) : Sensor S X' Ω :=
  fun e y a x' => see e (f y) a (f x')

/-- the view of a history: the list of its readings, of the length of the history -/
def view (see : Sensor S X Ω) (h : List (Move S X)) : List Ω := h.map see.ofMove

/-- the sensor that the core alone gives to mover `r`: its label and action at its own moves
(`none` elsewhere), and its information state at the landing -/
def ownSensor (G : EventGameForm S X K D) (r : S.M) :
    Sensor S X (Option (S.Label × S.A) × S.B) :=
  fun e y a x' => (if S.owner e = r then some (G.label e y, a) else none, G.info r x')

/-- **the sensor shows `r` its own play**: `dec` returns `r`'s label and action from the reading
of every move of `r`, and `none` from the reading of every other move (moves are read as the
quadruples a sensor reads) -/
def SeesOwnPlay (G : EventGameForm S X K D) (r : S.M) (see : Sensor S X Ω)
    (dec : Ω → Option (S.Label × S.A)) : Prop :=
  ∀ e y a x', dec (see e y a x') = if S.owner e = r then some (G.label e y, a) else none

theorem seesOwnPlay_ownSensor (G : EventGameForm S X K D) (r : S.M) :
    SeesOwnPlay G r (ownSensor G r) Prod.fst := fun _ _ _ _ => rfl

/-! ### The occupation measure (L14) -/

/-- **the occupation measure** from `x` in `Meas K X`: the point mass at `x` plus the linear
metric with weight 1, contribution the point mass at the landing state, factor 1 and
continuation 0 -/
noncomputable def occ [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (x : X) :
    Meas K X :=
  Meas.pure x + G.linValue (fun _ => 1) σ (fun m => Meas.pure m.dst) (fun _ => 1) (fun _ => 0) x

/-- **the defining equation of the occupation measure** -/
theorem occ_eq [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (hG : G.RankLaw) (hσ : σ.OnMenu G) (x : X) :
    occ G σ x = Meas.pure x + (G.moveLaw σ x).expect fun m => occ G σ m.dst := by
  unfold occ
  rw [G.linValue_eq hG _ σ hσ]
  simp [moveLawAt, FD.reweight_one]

/-- the states along a history from `x₀`: the start state and every landing state -/
def visits (x₀ : X) (c : List (Move S X)) : List X := x₀ :: c.map Move.dst

/-- statement (task 5.2): the occupation measure at `x` is the mass of the complete histories
from `x₀` that pass through `x` (by the rank law, at most once) -/
theorem occ_eq_pathLaw [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D] [DecidableEq X]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (x₀ x : X) :
    occ G σ x₀ x = ((G.pathLawFrom σ x₀).filter fun c => decide (x ∈ visits x₀ c)).mass := by
  sorry

/-! ### The filter in forward form (Section 2.2) -/

section Forward

variable [Semiring K] [DecidableEq Ω]

/-- **one step of the filter** in forward form: bind with the law of one move, keep the moves
whose reading is `ω`, map to the landing state; no division -/
def bayesStep (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (b : FinDist K X) (ω : Ω) : FinDist K X :=
  ((b.bind (G.moveLaw σ)).filter fun m => decide (see.ofMove m = ω)).map Move.dst

/-- the filter along a list of readings -/
def fwd (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (b₀ : FinDist K X) (o : List Ω) : FinDist K X :=
  o.foldl (bayesStep G σ see) b₀

/-- the computing form: equal points merged after every step (L1) -/
def fwdNormal [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (b₀ : FinDist K X) (o : List Ω) :
    FinDist K X :=
  o.foldl (fun b ω => (bayesStep G σ see b ω).normal) b₀

variable (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)

theorem fwd_cons (b : FinDist K X) (ω : Ω) (o : List Ω) :
    fwd G σ see b (ω :: o) = fwd G σ see (bayesStep G σ see b ω) o := rfl

theorem fwd_append (b : FinDist K X) (o o' : List Ω) :
    fwd G σ see b (o ++ o') = fwd G σ see (fwd G σ see b o) o' := by
  simp [fwd, List.foldl_append]

/-- one step of the filter reads its argument only through its denotation -/
theorem bayesStep_congr {b b' : FinDist K X} (h : b.toFinsupp = b'.toFinsupp) (ω : Ω) :
    (bayesStep G σ see b ω).toFinsupp = (bayesStep G σ see b' ω).toFinsupp := by
  simp only [bayesStep, FinDist.toFinsupp_map, FinDist.toFinsupp_filter, FinDist.toFinsupp_bind, h]

theorem fwd_congr {b b' : FinDist K X} (h : b.toFinsupp = b'.toFinsupp) (o : List Ω) :
    (fwd G σ see b o).toFinsupp = (fwd G σ see b' o).toFinsupp := by
  induction o generalizing b b' with
  | nil => exact h
  | cons ω o ih => exact ih (bayesStep_congr G σ see h ω)

/-- **the computing form denotes the filter** -/
theorem fwdNormal_toFinsupp [DecidableEq K] [DecidableEq X] (b₀ : FinDist K X) (o : List Ω) :
    (fwdNormal G σ see b₀ o).toFinsupp = (fwd G σ see b₀ o).toFinsupp := by
  induction o generalizing b₀ with
  | nil => rfl
  | cons ω o ih =>
    show (fwdNormal G σ see (bayesStep G σ see b₀ ω).normal o).toFinsupp = _
    rw [ih, fwd_cons]
    exact fwd_congr G σ see (FinDist.toFinsupp_normal _) o

/-- the mass under the path law from `x₀` of the complete histories `c` of length at least
`|o|` whose first `|o|` moves have the view `o` and end at `x` -/
def viewMass [DecidableEq X] (x₀ : X) (o : List Ω) (x : X) : K :=
  ((G.pathLawFrom σ x₀).filter fun c =>
    decide (o.length ≤ c.length ∧ view see (c.take o.length) = o ∧
      EventGameForm.endState x₀ (c.take o.length) = x)).mass

end Forward

/-- **the filter theorem, forward form** (statement, task 5.2) -/
theorem fwd_eq_viewMass [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    [DecidableEq Ω] [DecidableEq X] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (x₀ : X) (o : List Ω) (x : X) :
    (fwd G σ see (FinDist.pure x₀) o).toFinsupp x = viewMass G σ see x₀ o x := by
  sorry

/-! ### The posterior in product form (Section 2.3; L9) -/

/-- **`b` is a posterior of `j`**: `b x · mass j = j x` for every `x` (product form; no
division) -/
def IsPosteriorOf [Semiring K] (b j : Meas K X) : Prop := ∀ x, b x * Meas.mass j = j x

/-- Boolean checker for `IsPosteriorOf` on two weighted lists, at their listed points -/
def isPosteriorOfB [Semiring K] [DecidableEq K] [DecidableEq X] (b j : FinDist K X) : Bool :=
  (b.points ++ j.points).all fun x => decide (b.weight x * j.mass = j.weight x)

/-- agreement of the checker with the proposition -/
theorem isPosteriorOf_of_B [Semiring K] [DecidableEq K] [DecidableEq X] {b j : FinDist K X}
    (h : isPosteriorOfB b j = true) : IsPosteriorOf b.toFinsupp j.toFinsupp := by
  intro x
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp]
  by_cases hx : x ∈ b.points ++ j.points
  · exact of_decide_eq_true (List.all_eq_true.1 h x hx)
  · rw [List.mem_append, not_or] at hx
    rw [FinDist.weight_eq_zero_of_not_mem_points b x hx.1,
      FinDist.weight_eq_zero_of_not_mem_points j x hx.2, zero_mul]

/-- the normalisation, over a division ring -/
def normalise [DivisionRing K] (d : FinDist K X) : FinDist K X := d.reweight fun _ => d.mass⁻¹

section Normalise

variable [Field K]

theorem normalise_weight [DecidableEq X] (d : FinDist K X) (x : X) :
    (normalise d).weight x = d.weight x * d.mass⁻¹ :=
  FD.weight_reweight_const _ d x

theorem normalise_mass (d : FinDist K X) : (normalise d).mass = d.mass * d.mass⁻¹ :=
  FD.mass_reweight_const _ d

/-- **at mass zero the normalisation denotes the zero measure** (the inverse of 0 is 0) -/
theorem normalise_zero (d : FinDist K X) (h : d.mass = 0) : (normalise d).toFinsupp = 0 := by
  classical
  ext x
  rw [FinDist.toFinsupp_apply, normalise_weight, h, inv_zero, mul_zero]
  rfl

/-- reweighting by a non-zero constant does not change the normalisation -/
theorem normalise_reweight_const (d : FinDist K X) {c : K} (hc : c ≠ 0) :
    normalise (d.reweight fun _ => c) = normalise d := by
  unfold normalise
  rw [FD.mass_reweight_const]
  obtain ⟨l⟩ := d
  simp only [FinDist.reweight, List.map_map, Function.comp_def, FinDist.mk.injEq]
  apply List.map_congr_left
  intro p _
  simp only [Prod.mk.injEq, true_and]
  rw [mul_inv, mul_assoc]
  congr 1
  rw [mul_left_comm, mul_inv_cancel₀ hc, mul_one]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- a non-negative list of mass zero is its own normalisation -/
theorem normalise_of_mass_zero {d : FinDist K X} (hd : d.NonNeg) (h : d.mass = 0) :
    normalise d = d := by
  have hw := FD.weight_zero_of_mass_zero hd h
  obtain ⟨l⟩ := d
  simp only [normalise, FinDist.reweight, FinDist.mk.injEq]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro p hp
  exact Prod.ext rfl (by simp [hw p hp])

/-- **the normalisation is a posterior** of every non-negative list, also at mass zero -/
theorem normalise_isPosteriorOf {d : FinDist K X} (hd : d.NonNeg) :
    IsPosteriorOf (normalise d).toFinsupp d.toFinsupp := by
  classical
  intro x
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp,
    normalise_weight]
  by_cases h : d.mass = 0
  · have : d.weight x = 0 := by
      unfold FinDist.weight
      apply List.sum_eq_zero
      intro w hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
      exact FD.weight_zero_of_mass_zero hd h p (List.mem_filter.1 hp).1
    simp [this]
  · rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- **the normalisation is a probability iff the mass is not zero**, for non-negative data -/
theorem normalise_isProb {d : FinDist K X} (hd : d.NonNeg) :
    (normalise d).IsProb ↔ d.mass ≠ 0 := by
  have hnn : (normalise d).NonNeg := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact mul_nonneg (hd q hq) (inv_nonneg.2 (FD.mass_nonneg hd))
  constructor
  · rintro ⟨-, h⟩ h0
    rw [normalise_mass, h0, zero_mul] at h
    exact zero_ne_one h
  · intro h
    exact ⟨hnn, by rw [normalise_mass, mul_inv_cancel₀ h]⟩

end Normalise

/-! ### Normalising after every step (Section 2.3) -/

section Fold

variable [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
  (see : Sensor S X Ω)

/-- one step of the filter commutes with reweighting by a constant -/
theorem bayesStep_reweight_const [CommSemiring K] (b : FinDist K X) (c : K) (ω : Ω) :
    bayesStep G σ see (b.reweight fun _ => c) ω = (bayesStep G σ see b ω).reweight fun _ => c := by
  obtain ⟨l⟩ := b
  simp only [bayesStep, FinDist.bind, FinDist.reweight, FinDist.filter, FinDist.map,
    FinDist.mk.injEq, List.flatMap_map, List.filter_flatMap, List.map_flatMap, List.filter_map,
    List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro p _
  apply List.map_congr_left
  intro q _
  simp [mul_right_comm]

/-- the filter normalised after every step, the start belief included -/
def fwdPost [Field K] (b₀ : FinDist K X) (o : List Ω) : FinDist K X :=
  o.foldl (fun b ω => normalise (bayesStep G σ see b ω)) (normalise b₀)

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the law of one move is non-negative for a well-formed form and a policy at the
draws -/
theorem moveLaw_nonNeg [WaitWF D] (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (x : X) :
    (G.moveLaw σ x).NonNeg :=
  (G.moveLaw_isSubProb hG hσ x).1

theorem bayesStep_nonNeg (hm : ∀ x, (G.moveLaw σ x).NonNeg) {b : FinDist K X} (hb : b.NonNeg)
    (ω : Ω) : (bayesStep G σ see b ω).NonNeg :=
  FD.nonNeg_map _ (FD.nonNeg_filter _ (FD.nonNeg_bind hb hm))

theorem normalise_bayesStep_normalise {b : FinDist K X} (hb : b.NonNeg) (ω : Ω) :
    normalise (bayesStep G σ see (normalise b) ω) = normalise (bayesStep G σ see b ω) := by
  by_cases h : b.mass = 0
  · rw [normalise_of_mass_zero hb h]
  · have hn : normalise b = b.reweight fun _ => b.mass⁻¹ := rfl
    rw [hn, bayesStep_reweight_const, normalise_reweight_const _ (inv_ne_zero h)]

/-- normalising after every step and normalising once at the end give the same list -/
theorem fwdPost_eq (hm : ∀ x, (G.moveLaw σ x).NonNeg) {b₀ : FinDist K X} (hb : b₀.NonNeg)
    (o : List Ω) : fwdPost G σ see b₀ o = normalise (fwd G σ see b₀ o) := by
  induction o generalizing b₀ with
  | nil => rfl
  | cons ω o ih =>
    show o.foldl _ (normalise (bayesStep G σ see (normalise b₀) ω)) = _
    rw [normalise_bayesStep_normalise G σ see hb]
    exact ih (bayesStep_nonNeg G σ see hm hb ω)

/-- **normalising after every step and normalising once at the end give the same
denotation**, for non-negative data -/
theorem normalise_fold [WaitWF D] (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {b₀ : FinDist K X}
    (hb : b₀.NonNeg) (o : List Ω) :
    (fwdPost G σ see b₀ o).toFinsupp = (normalise (fwd G σ see b₀ o)).toFinsupp := by
  rw [fwdPost_eq G σ see (moveLaw_nonNeg G σ hG hσ) hb]

end Fold

theorem fwd_nonNeg [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq Ω]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (hm : ∀ x, (G.moveLaw σ x).NonNeg) {b : FinDist K X} (hb : b.NonNeg) (o : List Ω) :
    (fwd G σ see b o).NonNeg := by
  induction o generalizing b with
  | nil => exact hb
  | cons ω o ih => exact ih (bayesStep_nonNeg G σ see hm hb ω)

/-- a posterior of a list is a posterior of the list reweighted by a constant -/
theorem isPosteriorOf_reweight_const [CommSemiring K] {b : Meas K X} {d : FinDist K X}
    (h : IsPosteriorOf b d.toFinsupp) (c : K) :
    IsPosteriorOf b (d.reweight fun _ => c).toFinsupp := by
  classical
  intro x
  have hx := h x
  rw [FinDist.toFinsupp_apply, FinDist.mass_toFinsupp] at hx ⊢
  rw [FD.weight_reweight_const, FD.mass_reweight_const, ← mul_assoc, hx]

/-! ### The belief at a decision -/

/-- the belief at a decision: `b` bound with the pre-event kernel, restricted to the draws of
the event type `e` whose owner's information state is `β`; a measure on pre-event states -/
def pendingBelief [Semiring K] (G : EventGameForm S X K D) (b : FinDist K X) (e : S.E)
    (β : S.B) : FinDist K X :=
  ((b.bind G.pre).filter fun p => decide (p.1 = e ∧ G.infoAt p.1 p.2 = β)).map Prod.snd

/-! ### The memory as a state component (Section 2.4; L2) -/

/-- **`mem` is a memory written by perception**: every move keeps the memory at the draw and
lands with `upd` applied to the memory and the reading -/
def MemoryOf [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (mem : X → Mem)
    (upd : Mem → Ω → Mem) : Prop :=
  ∀ m, G.IsMove m → mem m.y = mem m.src ∧ mem m.dst = upd (mem m.y) (see.ofMove m)

/-- **the memory records the view**: `MemoryOf` with the appending of the reading, empty at the
start state -/
def RecordsView [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (mem : X → List Ω)
    (x₀ : X) : Prop :=
  MemoryOf G see mem (fun μ ω => μ ++ [ω]) ∧ mem x₀ = []

/-- **the memory ticks** from `x₀`: no history has a proper prefix that ends with the same
memory -/
def MemTicks [Zero K] (G : EventGameForm S X K D) (x₀ : X) (mem : X → Mem) : Prop :=
  ∀ h h', G.IsHistory x₀ h' → h <+: h' →
    mem (EventGameForm.endState x₀ h) = mem (EventGameForm.endState x₀ h') → h = h'

theorem isHistory_of_append [Zero K] (G : EventGameForm S X K D) :
    ∀ (h t : List (Move S X)) (x : X), G.IsHistory x (h ++ t) → G.IsHistory x h
  | [], _, _, _ => trivial
  | m :: h, t, _, ⟨h1, h2, h3⟩ => ⟨h1, h2, isHistory_of_append G h t m.dst h3⟩

/-- along a history the memory that records the view is the view -/
theorem mem_endState_of_memoryOf [Zero K] {G : EventGameForm S X K D} {see : Sensor S X Ω}
    {mem : X → List Ω} (hm : MemoryOf G see mem fun μ ω => μ ++ [ω]) :
    ∀ (h : List (Move S X)) (x : X), G.IsHistory x h →
      mem (EventGameForm.endState x h) = mem x ++ view see h
  | [], x, _ => by simp [EventGameForm.endState, view]
  | m :: t, x, ⟨hs, hmv, ht⟩ => by
    rw [EventGameForm.endState_cons, mem_endState_of_memoryOf hm t m.dst ht,
      (hm m hmv).2, (hm m hmv).1, hs]
    simp [view]

/-- **the memory that records the view ticks** -/
theorem memTicks_of_recordsView [Zero K] {G : EventGameForm S X K D} {see : Sensor S X Ω}
    {mem : X → List Ω} {x₀ : X} (hr : RecordsView G see mem x₀) : MemTicks G x₀ mem := by
  intro h h' hh' hpre heq
  obtain ⟨t, rfl⟩ := hpre
  have hh := isHistory_of_append G h t x₀ hh'
  rw [mem_endState_of_memoryOf hr.1 _ _ hh, mem_endState_of_memoryOf hr.1 _ _ hh', hr.2] at heq
  have hl := congrArg List.length heq
  simp [view] at hl
  simp [hl]

/-- the measure `j` restricted to the states with memory `μ` -/
noncomputable def fibre [Semiring K] [DecidableEq Mem] (mem : X → Mem) (j : Meas K X)
    (μ : Mem) : Meas K X :=
  j.filter fun y => mem y = μ

/-- **`bel` is the belief given the memory**: for every `μ`, `bel μ` is a posterior of the image
under `about` of the occupation measure restricted to the states with memory `μ` -/
def IsBeliefAt [Semiring K] [DecidableEq Mem] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (x₀ : X) (mem : X → Mem) (about : X → Y)
    (bel : Mem → FinDist K Y) : Prop :=
  ∀ μ, IsPosteriorOf (bel μ).toFinsupp (Meas.map about (fibre mem (occ G σ x₀) μ))

/-- the mass of a fibre of the occupation measure as a scalar linear metric (for the table
evaluator) -/
noncomputable def fibreMass [Semiring K] [DecidableEq Mem] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (mem : X → Mem) (μ : Mem) (x : X) : K :=
  (if mem x = μ then 1 else 0) +
    G.linValue (fun _ => 1) σ (fun m => if mem m.dst = μ then (1 : K) else 0) (fun _ => 1)
      (fun _ => 0) x

theorem FD.map_expect [Semiring K] {α V W : Type} [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (d : FinDist K α) (g : α → V) :
    f (d.expect g) = d.expect fun a => f (g a) := by
  simp [FinDist.expect, map_list_sum, List.map_map, Function.comp_def]

/-- **the mass of a fibre of the occupation measure is a scalar linear metric** -/
theorem mass_fibre_occ [CommSemiring K] [DecidableEq Mem] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (mem : X → Mem) (μ : Mem) (x : X) :
    Meas.mass (fibre mem (occ G σ x) μ) = fibreMass G σ mem μ x := by
  classical
  let ind : X → K := fun x => if mem x = μ then 1 else 0
  have hψ : ∀ j : Meas K X, Meas.mass (fibre mem j μ) = Finsupp.linearCombination K ind j := by
    intro j
    rw [Finsupp.linearCombination_apply, fibre, Meas.mass, Finsupp.sum_filter_index,
      Finsupp.support_filter, Finset.sum_filter, Finsupp.sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [ind, smul_eq_mul]
  rw [hψ, occ, map_add, show Meas.pure x = Finsupp.single x (1 : K) from rfl,
    Finsupp.linearCombination_single, one_smul, fibreMass, linValue, linValue]
  congr 1
  rw [← linSolve_mapK (RingHom.id K) (Finsupp.linearCombination K ind)]
  congr 1
  · funext y
    simp only [linConst, map_add, FD.map_expect]
    congr 1
    · split_ifs <;> simp
    · congr 1
      funext m
      simp [ind, Meas.pure, Finsupp.linearCombination_single]
  · funext y
    ext z
    simp [Meas.mapK_apply]

/-- the mass of a fibre of the occupation measure by the table evaluator, after the check
`closedB` on the listed states -/
theorem fibreMass_eq_table [CommSemiring K] [DecidableEq K] [DecidableEq X] [DecidableEq Mem]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (mem : X → Mem)
    (μ : Mem) (xs : List X) (h : G.closedB xs = true) (x : X) (hx : x ∈ xs) :
    fibreMass G σ mem μ x = (if mem x = μ then 1 else 0) +
      tableValue (Staged.linear G σ (fun m => (1 : K) • if mem m.dst = μ then (1 : K) else 0)
        (fun _ => (1 : K) * 1) (fun _ => 0)).step 0 xs x := by
  rw [fibreMass, ← Staged.linear_value,
    ← Staged.table_eq (Staged.linear_local G σ hσ _ _ _) 0 xs h x hx]

/-- statement (expected): under `MemTicks`, well-formedness and a policy at the draws, the mass of a
fibre of the occupation measure is at most 1 (it is the mass of the complete histories that reach
the memory `μ`) -/
theorem fibre_mass_le_one [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Mem] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (x₀ : X)
    (mem : X → Mem) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (ht : MemTicks G x₀ mem) (μ : Mem) :
    Meas.mass (fibre mem (occ G σ x₀) μ) ≤ 1 := by
  sorry

/-- **the filter theorem, rank form** (statement, task 5.2): for a memory that records the view,
the filter from `x₀` is the fibre of the occupation measure at the readings -/
theorem fwd_eq_fibre [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D] [DecidableEq Ω]
    [DecidableEq X] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (mem : X → List Ω) (x₀ : X) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hr : RecordsView G see mem x₀) (o : List Ω) :
    (fwd G σ see (FinDist.pure x₀) o).toFinsupp = fibre mem (occ G σ x₀) o := by
  sorry

/-! ### The form with a mind (plan Section 5.10) -/

/-- **the form with a mind**: `augment` with the identity at the draw and the sensor at the
landing -/
def withMind (G : EventGameForm S X K D) (see : Sensor S X Ω) (upd : Mem → Ω → Mem) :
    EventGameForm S (X × Mem) K D :=
  G.augment (fun μ _ _ _ => μ) fun μ e y a x' => upd μ (see e y a x')

/-- the second component of the form with a mind is a memory in the sense of `MemoryOf` -/
theorem withMind_memoryOf [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) : MemoryOf (withMind G see upd) (see.comap Prod.fst) Prod.snd upd := by
  intro m hm
  obtain ⟨-, h1, h2⟩ := (G.augment_isMove _ _ m).1 hm
  exact ⟨h1, h2⟩

theorem withMind_rankLaw [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) (hG : G.RankLaw) : (withMind G see upd).RankLaw :=
  G.augment_rankLaw _ _ hG

/-- **the augmented form of a well-formed form is well formed** (L2) -/
theorem augment_wf [Semiring K] [PartialOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (updDraw : Mem → X → S.E → X → Mem) (updLand : Mem → S.E → X → S.A → X → Mem)
    (hG : G.WF) : (G.augment updDraw updLand).WF where
  pre_nonneg z := FD.nonNeg_map _ (hG.pre_nonneg z.1)
  pre_mass z := by
    rw [augment_isTerminal]
    rcases hG.pre_mass z.1 with h | h
    · exact Or.inl h
    · right
      show ((G.pre z.1).map _).mass = 1
      rw [FD.mass_map]
      exact h
  menu_ok z p hp := by
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    exact hG.menu_ok z.1 q hq
  chance_forced z p hp := by
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    exact hG.chance_forced z.1 q hq
  land_prob z p hp a ha := by
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    exact (hG.land_prob z.1 q hq a ha).map _
  rank_lt := G.augment_rankLaw _ _ hG.rank_lt
  hold_wf m hm := hG.hold_wf _ ((G.augment_isMove _ _ m).1 hm).1

theorem withMind_wf [Semiring K] [PartialOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (hG : G.WF) : (withMind G see upd).WF :=
  augment_wf G _ _ hG

/-- **the decision procedure as a state policy** of the form with a mind: `pol μ e b` at the
moves of `r`, `σ` elsewhere (plan Section 5.7: π_r(· | m_r)) -/
def mindPolicy (G : EventGameForm S X K D) (r : S.M) (pol : Mem → S.E → S.B → FinDist K S.A)
    (σ : StatePolicy S X K) : StatePolicy S (X × Mem) K :=
  fun e z => if S.owner e = r then pol z.2 e (G.info r z.1) else σ e z.1

/-- **σ reads the mind**: at the moves of `r`, σ reads the pre-event state only through the
memory and `r`'s information state -/
def ReadsMind (G : EventGameForm S X K D) (r : S.M) (mem : X → Mem) (σ : StatePolicy S X K) :
    Prop :=
  ∀ e, S.owner e = r → ∀ y y', mem y = mem y' → G.info r y = G.info r y' → σ e y = σ e y'

theorem mindPolicy_readsMind (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) (r : S.M) (pol : Mem → S.E → S.B → FinDist K S.A)
    (σ : StatePolicy S X K) : ReadsMind (withMind G see upd) r Prod.snd (mindPolicy G r pol σ) := by
  intro e he z z' hμ hi
  change G.info r z.1 = G.info r z'.1 at hi
  simp only [mindPolicy, he, ↓reduceIte]
  rw [hμ, hi]

/-- the procedure is a policy at the draws if `pol` is one on the menus and σ is one -/
theorem mindPolicy_isPolicyAtDraws [Semiring K] [PartialOrder K] (G : EventGameForm S X K D)
    (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (r : S.M) (pol : Mem → S.E → S.B → FinDist K S.A)
    (σ : StatePolicy S X K) (hpol : ∀ μ, Profile.IsPolicy (pol μ)) (hσ : σ.IsPolicyAtDraws G) :
    (mindPolicy G r pol σ).IsPolicyAtDraws (withMind G see upd) := by
  refine ⟨fun e z a ha => ?_, fun z p hp hne => ?_⟩
  · unfold mindPolicy at ha
    split_ifs at ha with he
    · have := (hpol z.2).onMenu e _ a ha
      show a ∈ S.menu e (G.info (S.owner e) z.1)
      rw [he]
      exact this
    · exact hσ.onMenu e z.1 a ha
  · obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    unfold mindPolicy
    split_ifs with he
    · apply (hpol _).prob
      change S.menu q.1 (G.info (S.owner q.1) q.2) ≠ [] at hne
      rwa [he] at hne
    · exact hσ.prob z.1 q hq hne

/-! ### Filters: memories with a meaning (L6) -/

/-- **a filter**: a memory with a meaning `bel` and an update `upd` -/
structure Filter (Ω Mem K Y : Type) where
  /-- the meaning of a memory: a belief -/
  bel : Mem → FinDist K Y
  /-- the update of the memory by a reading -/
  upd : Mem → Ω → Mem

/-- **a Bayes filter**: the meaning of the updated memory is a posterior of `bayesStep` applied
to the meaning of the memory, for every memory and reading -/
def Filter.IsBayes [Semiring K] [DecidableEq Ω] (F : Filter Ω Mem K X)
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) : Prop :=
  ∀ μ ω, IsPosteriorOf (F.bel (F.upd μ ω)).toFinsupp (bayesStep G σ see (F.bel μ) ω).toFinsupp

/-- the observation history as the memory, with the normalised filter as its meaning -/
def Filter.history [Field K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (b₀ : FinDist K X) : Filter Ω (List Ω) K X where
  bel o := normalise (fwd G σ see b₀ o)
  upd o ω := o ++ [ω]

/-- the history filter is a Bayes filter, for non-negative data -/
theorem Filter.history_isBayes [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq Ω]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (hm : ∀ x, (G.moveLaw σ x).NonNeg) {b₀ : FinDist K X} (hb : b₀.NonNeg) :
    (Filter.history G σ see b₀).IsBayes G σ see := by
  intro o ω
  simp only [Filter.history]
  rw [fwd_append]
  have hn : normalise (fwd G σ see b₀ o)
      = (fwd G σ see b₀ o).reweight fun _ => (fwd G σ see b₀ o).mass⁻¹ := rfl
  rw [hn, bayesStep_reweight_const]
  exact isPosteriorOf_reweight_const
    (normalise_isPosteriorOf (bayesStep_nonNeg G σ see hm (fwd_nonNeg G σ see hm hb o) ω)) _

/-- statement (task 5.2): a Bayes filter whose first meaning is the point mass at the start
state is the belief given the memory on the form with this memory, under the policy that does
not read the memory -/
theorem Filter.exact [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] [DecidableEq Mem] (F : Filter Ω Mem K X) (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hF : F.IsBayes G σ see) (x₀ : X) (μ₀ : Mem)
    (h₀ : IsPosteriorOf (F.bel μ₀).toFinsupp (Meas.pure x₀)) :
    IsBeliefAt (withMind G see F.upd) (fun e z => σ e z.1) (x₀, μ₀) Prod.snd Prod.fst F.bel := by
  sorry

/-- the reachable beliefs: the meanings of the memories at the reachable states -/
def reachableBeliefs [Zero K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K D)
    (x₀ : X) (mem : X → Mem) (bel : Mem → FinDist K Y) : List (FinDist K Y) :=
  (G.reachableStates x₀).map (bel ∘ mem)

/-- the list holds the belief at every reachable state -/
theorem mem_reachableBeliefs [Zero K] [DecidableEq K] [DecidableEq X]
    {G : EventGameForm S X K D} (hG : G.RankLaw) (x₀ : X) (mem : X → Mem)
    (bel : Mem → FinDist K Y) (y : X) (hy : Relation.ReflTransGen G.Succ x₀ y) :
    bel (mem y) ∈ reachableBeliefs G x₀ mem bel :=
  List.mem_map.2 ⟨y, (mem_reachableStates hG x₀ y).2 hy, rfl⟩

/-! ### The AI player's own policy (Section 2.6; question C19) -/

section Own

variable [Semiring K] [DecidableEq Ω]

/-- **one step of the filter with the own action as an input**: where `dec ω` shows an action `a`
of `r`, `bayesStep` under σ with `r`'s part replaced by the point mass at `a` -/
def bayesStepFree (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (b : FinDist K X) (ω : Ω) :
    FinDist K X :=
  match dec ω with
  | some (_, a) => bayesStep G (σ.update r fun _ _ => FinDist.pure a) see b ω
  | none => bayesStep G σ see b ω

/-- the filter with the own actions as inputs, along a list of readings -/
def fwdFree (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (see : Sensor S X Ω)
    (dec : Ω → Option (S.Label × S.A)) (b₀ : FinDist K X) (o : List Ω) : FinDist K X :=
  o.foldl (bayesStepFree G σ r see dec) b₀

omit [Semiring K] in
theorem update_update (σ σ' τ : StatePolicy S X K) (r : S.M) :
    (σ.update r σ').update r τ = σ.update r τ := by
  funext e
  simp only [StatePolicy.update]
  split_ifs <;> rfl

theorem bayesStepFree_update (G : EventGameForm S X K D) (σ σ' : StatePolicy S X K) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (hsee : SeesOwnPlay G r see dec)
    (b : FinDist K X) (ω : Ω) :
    bayesStepFree G (σ.update r σ') r see dec b ω = bayesStepFree G σ r see dec b ω := by
  unfold bayesStepFree
  rcases hd : dec ω with _ | ⟨l, a⟩
  · simp only
    unfold bayesStep
    rw [FD.filter_bind, FD.filter_bind]
    congr 1
    apply FD.bind_congr
    intro x
    unfold moveLaw
    rw [FD.filter_bind, FD.filter_bind]
    apply FD.bind_congr
    intro p
    by_cases hp : S.owner p.1 = r
    · have h0 : ∀ a, ((G.land p.1 p.2 a).map fun x' => (⟨x, p.1, p.2, a, x'⟩ : Move S X)).filter
          (fun m => decide (see.ofMove m = ω)) = FinDist.zero := by
        intro a
        rw [FD.filter_map]
        have : (G.land p.1 p.2 a).filter
            ((fun m => decide (see.ofMove m = ω)) ∘ fun x' => (⟨x, p.1, p.2, a, x'⟩ : Move S X))
            = FinDist.zero := by
          simp only [FinDist.filter, FinDist.zero, FinDist.mk.injEq, List.filter_eq_nil_iff,
            Function.comp_apply, decide_eq_true_eq]
          intro q _ heq
          have h1 := hsee p.1 p.2 a q.1
          simp only [Sensor.ofMove] at heq
          rw [heq, hd] at h1
          simp [hp] at h1
        rw [this]
        rfl
      rw [FD.filter_bind, FD.filter_bind]
      simp only [h0, FD.bind_zero]
    · simp [StatePolicy.update, hp]
  · simp only [update_update]

/-- **the filter with the own actions as inputs does not depend on `r`'s part of σ**, if the
sensor shows `r` its own play -/
theorem fwdFree_update (G : EventGameForm S X K D) (σ σ' : StatePolicy S X K) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (hsee : SeesOwnPlay G r see dec)
    (b : FinDist K X) (o : List Ω) :
    fwdFree G (σ.update r σ') r see dec b o = fwdFree G σ r see dec b o := by
  induction o generalizing b with
  | nil => rfl
  | cons ω o ih =>
    show fwdFree G _ r see dec (bayesStepFree G _ r see dec b ω) o = _
    rw [bayesStepFree_update G σ σ' r see dec hsee, ih]
    rfl

end Own

/-- **the memory is the same at all states that the belief `b` charges** -/
def WithinMem [Zero K] (mem : X → Mem) (b : FinDist K X) : Prop :=
  ∀ x x', b.Charges x → b.Charges x' → mem x = mem x'

/-- the product of the weights that the procedure `pol` gives to the own actions shown along the
readings, the memory updated by `upd` from `μ` -/
def ownWeight [Semiring K] (pol : Mem → S.E → S.B → FinDist K S.A) (upd : Mem → Ω → Mem)
    (dec : Ω → Option (S.Label × S.A)) : Mem → List Ω → K
  | _, [] => 1
  | μ, ω :: o =>
    (match dec ω with
      | some (l, a) => (pol μ l.1 l.2).weight a
      | none => 1) * ownWeight pol upd dec (upd μ ω) o

/-- a policy of the form `pol (mem y) e (info r y)` at the moves of `r` reads the mind -/
theorem readsMind_of_eq (G : EventGameForm S X K D) (r : S.M) (mem : X → Mem)
    (σ : StatePolicy S X K) (pol : Mem → S.E → S.B → FinDist K S.A)
    (hpol : ∀ e, S.owner e = r → ∀ y, σ e y = pol (mem y) e (G.info r y)) :
    ReadsMind G r mem σ := by
  intro e he y y' hm hi
  rw [hpol e he, hpol e he, hm, hi]

/-- **factorisation** (statement, task 5.2): if the sensor shows `r` its own play, the memory is
written from the readings, `r`'s policy reads the state through the memory and its information
only (in the form `pol (mem y) e (info r y)`), and the start belief lies within the memory `μ₀`,
then the filter is the filter with the own actions as inputs times the product of the weights
that `pol` gives to the actions shown -/
theorem fwd_factor [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] [DecidableEq Ω]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (see : Sensor S X Ω)
    (dec : Ω → Option (S.Label × S.A)) (mem : X → Mem) (upd : Mem → Ω → Mem)
    (pol : Mem → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hsee : SeesOwnPlay G r see dec) (hmem : MemoryOf G see mem upd)
    (hpol : ∀ e, S.owner e = r → ∀ y, σ e y = pol (mem y) e (G.info r y))
    (b : FinDist K X) (μ₀ : Mem) (hb : ∀ x, b.Charges x → mem x = μ₀) (o : List Ω) :
    (fwd G σ see b o).toFinsupp
      = ownWeight pol upd dec μ₀ o • (fwdFree G σ r see dec b o).toFinsupp := by
  sorry

theorem normalise_toFinsupp [Field K] (d : FinDist K X) :
    (normalise d).toFinsupp = d.mass⁻¹ • d.toFinsupp := by
  classical
  ext x
  rw [FinDist.toFinsupp_apply, normalise_weight, Finsupp.smul_apply, FinDist.toFinsupp_apply,
    smul_eq_mul, mul_comm]

theorem mass_smul [Semiring K] (c : K) (j : Meas K X) : Meas.mass (c • j) = c * Meas.mass j := by
  unfold Meas.mass
  rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.mul_sum]
  rfl

/-- a list whose denotation is a non-zero multiple of `F` has the normalisation of `F` -/
theorem normalise_toFinsupp_of_smul [Field K] {d : FinDist K X} {c : K} {F : Meas K X}
    (h : d.toFinsupp = c • F) (hd : d.mass ≠ 0) :
    (normalise d).toFinsupp = (Meas.mass F)⁻¹ • F := by
  have hm : d.mass = c * Meas.mass F := by rw [← FinDist.mass_toFinsupp, h, mass_smul]
  have hc : c ≠ 0 := fun h0 => hd (by rw [hm, h0, zero_mul])
  rw [normalise_toFinsupp, h, smul_smul, hm, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc,
    mul_one]

/-- **the posterior does not depend on the own policy** (from `fwd_factor` and
`fwdFree_update`): for two policies that differ at the moves of `r` only, both of the form of
`fwd_factor`, the normalised filters have the same denotation wherever both give the readings a
non-zero mass -/
theorem posterior_update [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] (G : EventGameForm S X K D) (σ₁ σ₂ : StatePolicy S X K) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (mem : X → Mem) (upd : Mem → Ω → Mem)
    (pol₁ pol₂ : Mem → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ₁ : σ₁.IsPolicyAtDraws G)
    (hσ₂ : σ₂.IsPolicyAtDraws G) (h₁₂ : ∀ e, S.owner e ≠ r → σ₂ e = σ₁ e)
    (hsee : SeesOwnPlay G r see dec) (hmem : MemoryOf G see mem upd)
    (hpol₁ : ∀ e, S.owner e = r → ∀ y, σ₁ e y = pol₁ (mem y) e (G.info r y))
    (hpol₂ : ∀ e, S.owner e = r → ∀ y, σ₂ e y = pol₂ (mem y) e (G.info r y))
    (b : FinDist K X) (μ₀ : Mem) (hb : ∀ x, b.Charges x → mem x = μ₀) (o : List Ω)
    (hm₁ : (fwd G σ₁ see b o).mass ≠ 0) (hm₂ : (fwd G σ₂ see b o).mass ≠ 0) :
    (normalise (fwd G σ₁ see b o)).toFinsupp = (normalise (fwd G σ₂ see b o)).toFinsupp := by
  have he : σ₂ = σ₁.update r σ₂ := by
    funext e
    simp only [StatePolicy.update]
    split_ifs with h
    · rfl
    · exact h₁₂ e h
  have hf : fwdFree G σ₂ r see dec b o = fwdFree G σ₁ r see dec b o := by
    conv_lhs => rw [he]
    exact fwdFree_update G σ₁ σ₂ r see dec hsee b o
  rw [normalise_toFinsupp_of_smul
      (fwd_factor G σ₁ r see dec mem upd pol₁ hG hσ₁ hsee hmem hpol₁ b μ₀ hb o) hm₁,
    normalise_toFinsupp_of_smul
      (fwd_factor G σ₂ r see dec mem upd pol₂ hG hσ₂ hsee hmem hpol₂ b μ₀ hb o) hm₂, hf]

/-! ### Example: a sensor that does not show the own action -/

namespace Forgetful

/-- states: the AI player's move at `s0`, the two outcomes -/
inductive St | s0 | sL | sR
  deriving DecidableEq, Repr

/-- actions -/
inductive Ac | L | R
  deriving DecidableEq, Repr

instance : Enum St := ⟨[.s0, .sL, .sR], fun x => by cases x <;> decide, by decide⟩

/-- one mover, one event type, one information state -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Ac
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [.L, .R]

/-- the AI player moves once and lands at the state of its action -/
def game : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .s0 => ⟨[(((), .s0), 1)]⟩
    | _ => ⟨[]⟩
  land := fun _ y a =>
    match y, a with
    | .s0, .L => ⟨[(.sL, 1)]⟩
    | .s0, .R => ⟨[(.sR, 1)]⟩
    | _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .s0 => 1
    | _ => 0

/-- the sensor shows nothing -/
def blind : Sensor sig St Unit := fun _ _ _ _ => ()

/-- two policies of the AI player -/
def even : StatePolicy sig St ℚ := fun _ _ => ⟨[(.L, 1 / 2), (.R, 1 / 2)]⟩

def left : StatePolicy sig St ℚ := fun _ _ => FinDist.pure .L

theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- the two policies differ at the moves of the AI player only (it owns every move) -/
theorem left_eq_update : left = even.update () left := by
  funext e
  simp [StatePolicy.update]

/-- the sensor does not show the AI player its own play, for any decoding -/
theorem not_seesOwnPlay (dec : Unit → Option (sig.Label × sig.A)) :
    ¬ SeesOwnPlay game () blind dec := by
  intro h
  have h1 := h () .s0 .L .sL
  have h2 := h () .s0 .R .sR
  simp only [blind, ↓reduceIte] at h1 h2
  rw [h1] at h2
  simp at h2

theorem posterior_even :
    (normalise (fwd game even blind (FinDist.pure .s0) [()])).normal.entries
      = [(.sL, 1 / 2), (.sR, 1 / 2)] := by
  decide +kernel

theorem posterior_left :
    (normalise (fwd game left blind (FinDist.pure .s0) [()])).normal.entries = [(.sL, 1)] := by
  decide +kernel

/-- **the posterior of the state depends on the AI player's own policy** -/
theorem posterior_depends :
    (normalise (fwd game even blind (FinDist.pure .s0) [()])).toFinsupp
      ≠ (normalise (fwd game left blind (FinDist.pure .s0) [()])).toFinsupp := by
  intro h
  have h' := (FinDist.equivB_iff _ _).2 h
  revert h'
  decide +kernel

end Forgetful

/-! ### Updating rules as parameters (ruling 54)

No updating rule is fixed by the framework, as no decision rule is: an AI player's updating rule
is a parameter.  `UpdateRule` is the type of rules on beliefs; a `Filter` is a rule on memories
with a meaning (`Filter.Implements`).  The Bayes filter of the sections above is the candidate
`bayes` (its forward form is `bayesStep`); `noUpdate`, `predictOnly`, `resetAt b₀` and
`partialBayes λ` are further candidates.  The candidate axioms are predicates; the theorems below
state which candidates satisfy which.  No axiom or candidate is preferred, required or chosen. -/

/-- **a belief-updating rule**: from the model (a form, the full state policy, the sensor), the
current belief and the reading, the next belief -/
abbrev UpdateRule (S : GameSig) (X K D Ω : Type) : Type :=
  EventGameForm S X K D → StatePolicy S X K → Sensor S X Ω → FinDist K X → Ω → FinDist K X

/-- the run of a rule along a list of readings -/
def UpdateRule.run (U : UpdateRule S X K D Ω) (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (b₀ : FinDist K X) (o : List Ω) :
    FinDist K X :=
  o.foldl (U G σ see) b₀

/-- the prediction step: the belief moved by the closed kernel, no reading used -/
def predict [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (b : FinDist K X) :
    FinDist K X :=
  (b.bind (G.moveLaw σ)).map Move.dst

/-- **candidate `bayes`**: the forward step, normalised -/
def bayes [Field K] [DecidableEq Ω] : UpdateRule S X K D Ω :=
  fun G σ see b ω => normalise (bayesStep G σ see b ω)

/-- candidate: no update -/
def noUpdate : UpdateRule S X K D Ω := fun _ _ _ b _ => b

/-- candidate: prediction only (the reading is not used) -/
def predictOnly [Field K] : UpdateRule S X K D Ω := fun G σ _ b _ => normalise (predict G σ b)

/-- candidate: `bayes`, reset to `b₀` after a reading of probability zero -/
def resetAt [Field K] [DecidableEq K] [DecidableEq Ω] (b₀ : FinDist K X) : UpdateRule S X K D Ω :=
  fun G σ see b ω =>
    if (bayesStep G σ see b ω).mass = 0 then b₀ else normalise (bayesStep G σ see b ω)

/-- candidate: partial Bayes with the weight `lam` on the evidence: the normalised mixture of the
forward step and the prediction -/
def partialBayes [Field K] [DecidableEq Ω] (lam : K) : UpdateRule S X K D Ω :=
  fun G σ see b ω => normalise (((bayesStep G σ see b ω).reweight fun _ => lam).add
    ((predict G σ b).reweight fun _ => 1 - lam))

/-- a rule on beliefs as a filter whose memory is the belief itself -/
def UpdateRule.toFilter (U : UpdateRule S X K D Ω) (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) : Filter Ω (FinDist K X) K X :=
  ⟨id, U G σ see⟩

/-- **a filter implements a rule**: the meaning of the updated memory is the rule applied to the
meaning of the memory -/
def Filter.Implements [Semiring K] (F : Filter Ω Mem K X) (U : UpdateRule S X K D Ω)
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) : Prop :=
  ∀ μ ω, (F.bel (F.upd μ ω)).toFinsupp = (U G σ see (F.bel μ) ω).toFinsupp

/-- the law of the state after the first `|o|` moves, restricted to the histories with the view
`o` -/
def viewLaw [Semiring K] [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (x₀ : X) (o : List Ω) : FinDist K X :=
  ((G.pathLawFrom σ x₀).filter fun c =>
    decide (o.length ≤ c.length ∧ view see (c.take o.length) = o)).map fun c =>
      EventGameForm.endState x₀ (c.take o.length)

section Axioms

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] [DecidableEq Ω]

/-- **axiom candidate: agreement with conditional probability where the reading has positive
mass** (M1 (a)) -/
def AgreesAtPositive (U : UpdateRule S X K D Ω) : Prop :=
  ∀ G σ see b ω, G.WF → σ.IsPolicyAtDraws G → b.NonNeg → (bayesStep G σ see b ω).mass ≠ 0 →
    IsPosteriorOf (U G σ see b ω).toFinsupp (bayesStep G σ see b ω).toFinsupp

/-- **axiom candidate: the product form at every reading** (M1 (c)) -/
def ProductForm (U : UpdateRule S X K D Ω) : Prop :=
  ∀ G σ see b ω, G.WF → σ.IsPolicyAtDraws G → b.NonNeg →
    IsPosteriorOf (U G σ see b ω).toFinsupp (bayesStep G σ see b ω).toFinsupp

/-- **axiom candidate: a probability after every reading**, also after readings of probability
zero (M1 (b), (d)) -/
def StaysProb (U : UpdateRule S X K D Ω) : Prop :=
  ∀ G σ see b ω, G.WF → σ.IsPolicyAtDraws G → b.IsProb → (U G σ see b ω).IsProb

/-- **axiom candidate: order independence** for two readings whose forward steps commute -/
def OrderIndependent (U : UpdateRule S X K D Ω) : Prop :=
  ∀ G σ see b ω₁ ω₂, G.WF → σ.IsPolicyAtDraws G → b.NonNeg →
    (bayesStep G σ see (bayesStep G σ see b ω₁) ω₂).toFinsupp
      = (bayesStep G σ see (bayesStep G σ see b ω₂) ω₁).toFinsupp →
    (U G σ see (U G σ see b ω₁) ω₂).toFinsupp = (U G σ see (U G σ see b ω₂) ω₁).toFinsupp

/-- **axiom candidate: consistency with the path law** (the filter theorem as a property of a
rule): the run from a start state is a posterior of the law of the state given the view -/
def PathConsistent (U : UpdateRule S X K D Ω) : Prop :=
  ∀ G σ see x₀ o, G.WF → σ.IsPolicyAtDraws G →
    IsPosteriorOf (U.run G σ see (FinDist.pure x₀) o).toFinsupp (viewLaw G σ see x₀ o).toFinsupp

end Axioms

/-- **axiom candidate on a memory: the memory ticks** (M2 (c)) -/
def Filter.Ticks [Zero K] (F : Filter Ω Mem K X) (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (x₀ : X) (μ₀ : Mem) : Prop :=
  MemTicks (withMind G see F.upd) (x₀, μ₀) Prod.snd

/-! #### Which candidates satisfy which axioms -/

theorem toFinsupp_eq_zero_of_mass_zero [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : FinDist K X} (hd : d.NonNeg) (h : d.mass = 0) : d.toFinsupp = 0 := by
  classical
  ext x
  rw [FinDist.toFinsupp_apply]
  unfold FinDist.weight
  apply List.sum_eq_zero
  intro w hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  exact FD.weight_zero_of_mass_zero hd h p (List.mem_filter.1 hp).1

theorem normalise_congr [Field K] {d d' : FinDist K X} (h : d.toFinsupp = d'.toFinsupp) :
    (normalise d).toFinsupp = (normalise d').toFinsupp := by
  rw [normalise_toFinsupp, normalise_toFinsupp, ← FinDist.mass_toFinsupp,
    ← FinDist.mass_toFinsupp d', h]

theorem normalise_pure [Field K] (x : X) :
    normalise (FinDist.pure x : FinDist K X) = FinDist.pure x := by
  simp [normalise, FinDist.reweight, FinDist.pure, FinDist.mass]

theorem meas_reweight_one [Semiring K] (d : Meas K X) : Meas.reweight (fun _ => 1) d = d :=
  Meas.bind_pure d

theorem meas_reweight_zero [Semiring K] (d : Meas K X) : Meas.reweight (fun _ => 0) d = 0 := by
  simp [Meas.reweight, Meas.bind]

section Candidates

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] [DecidableEq Ω]

/-- **the product form and agreement at positive mass are the same axiom** (for non-negative
data the forward step of mass zero denotes the zero measure, and every measure is a posterior of
it) -/
theorem productForm_iff_agreesAtPositive (U : UpdateRule S X K D Ω) :
    ProductForm U ↔ AgreesAtPositive U := by
  constructor
  · intro h G σ see b ω hG hσ hb _
    exact h G σ see b ω hG hσ hb
  · intro h G σ see b ω hG hσ hb
    by_cases hm : (bayesStep G σ see b ω).mass = 0
    · rw [toFinsupp_eq_zero_of_mass_zero
        (bayesStep_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ) hb ω) hm]
      intro x
      simp [Meas.mass]
    · exact h G σ see b ω hG hσ hb hm

theorem bayes_productForm : ProductForm (bayes : UpdateRule S X K D Ω) :=
  fun G σ see _ ω hG hσ hb =>
    normalise_isPosteriorOf (bayesStep_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ) hb ω)

theorem bayes_agreesAtPositive : AgreesAtPositive (bayes : UpdateRule S X K D Ω) :=
  (productForm_iff_agreesAtPositive _).1 bayes_productForm

theorem bayes_orderIndependent : OrderIndependent (bayes : UpdateRule S X K D Ω) := by
  intro G σ see b ω₁ ω₂ hG hσ hb h
  have hm := moveLaw_nonNeg G σ hG hσ
  simp only [bayes]
  rw [normalise_bayesStep_normalise G σ see (bayesStep_nonNeg G σ see hm hb ω₁),
    normalise_bayesStep_normalise G σ see (bayesStep_nonNeg G σ see hm hb ω₂)]
  exact normalise_congr h

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
theorem bayes_run (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (b₀ : FinDist K X) (o : List Ω) :
    (bayes : UpdateRule S X K D Ω).run G σ see (normalise b₀) o = fwdPost G σ see b₀ o := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
theorem viewLaw_apply [DecidableEq X] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (x₀ : X) (o : List Ω) (x : X) :
    (viewLaw G σ see x₀ o).toFinsupp x = viewMass G σ see x₀ o x := by
  rw [FinDist.toFinsupp_apply]
  obtain ⟨l⟩ := G.pathLawFrom σ x₀
  simp only [viewLaw, viewMass, FinDist.weight, FinDist.filter, FinDist.map, FinDist.mass,
    List.filter_map, List.map_map, Function.comp_def, List.filter_filter]
  congr 2
  apply List.filter_congr
  intro c _
  simp only [Bool.decide_and]
  rw [Bool.and_comm (decide (EventGameForm.endState x₀ _ = x))]
  simp [Bool.and_assoc]

/-- **`bayes` is consistent with the path law** (from the filter theorem `fwd_eq_viewMass`) -/
theorem bayes_pathConsistent : PathConsistent (bayes : UpdateRule S X K D Ω) := by
  classical
  intro G σ see x₀ o hG hσ
  have hm := moveLaw_nonNeg G σ hG hσ
  have hp : (FinDist.pure x₀ : FinDist K X).NonNeg := (FinDist.isProb_pure _).1
  have hv : (fwd G σ see (FinDist.pure x₀) o).toFinsupp = (viewLaw G σ see x₀ o).toFinsupp := by
    ext x
    rw [fwd_eq_viewMass G σ see hG hσ, viewLaw_apply]
  rw [← normalise_pure x₀, bayes_run, fwdPost_eq G σ see hm hp, ← hv]
  exact normalise_isPosteriorOf (fwd_nonNeg G σ see hm hp o)

omit [IsStrictOrderedRing K] [DecidableEq Ω] in
theorem noUpdate_staysProb : StaysProb (noUpdate : UpdateRule S X K D Ω) :=
  fun _ _ _ _ _ _ _ hb => hb

omit [IsStrictOrderedRing K] in
theorem noUpdate_orderIndependent : OrderIndependent (noUpdate : UpdateRule S X K D Ω) :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

omit [IsStrictOrderedRing K] in
theorem predictOnly_orderIndependent : OrderIndependent (predictOnly : UpdateRule S X K D Ω) :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem resetAt_agreesAtPositive [DecidableEq K] (b₀ : FinDist K X) :
    AgreesAtPositive (resetAt b₀ : UpdateRule S X K D Ω) := by
  intro G σ see b ω hG hσ hb hm
  simp only [resetAt, hm, ↓reduceIte]
  exact normalise_isPosteriorOf (bayesStep_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ) hb ω)

theorem resetAt_productForm [DecidableEq K] (b₀ : FinDist K X) :
    ProductForm (resetAt b₀ : UpdateRule S X K D Ω) :=
  (productForm_iff_agreesAtPositive _).2 (resetAt_agreesAtPositive b₀)

theorem resetAt_staysProb [DecidableEq K] {b₀ : FinDist K X} (h₀ : b₀.IsProb) :
    StaysProb (resetAt b₀ : UpdateRule S X K D Ω) := by
  intro G σ see b ω hG hσ hb
  unfold resetAt
  split_ifs with hm
  · exact h₀
  · exact (normalise_isProb (bayesStep_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ) hb.1 ω)).2 hm

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
theorem bayesStep_toFinsupp_zero (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) {b : FinDist K X} (hb : b.toFinsupp = 0) (ω : Ω) :
    (bayesStep G σ see b ω).toFinsupp = 0 := by
  simp only [bayesStep, FinDist.toFinsupp_map, FinDist.toFinsupp_filter, FinDist.toFinsupp_bind,
    hb]
  simp [Meas.bind, Meas.map, Finsupp.filter_zero, Finsupp.mapDomain_zero]

/-- the run of `resetAt` from a start state is a normalised forward step wherever the view has
positive mass -/
theorem resetAt_run [DecidableEq K] (b₀ : FinDist K X) (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (x₀ : X)
    (o : List Ω) :
    (fwd G σ see (FinDist.pure x₀) o).mass = 0
      ∨ ((resetAt b₀ : UpdateRule S X K D Ω).run G σ see (FinDist.pure x₀) o).toFinsupp
        = (normalise (fwd G σ see (FinDist.pure x₀) o)).toFinsupp := by
  have hm := moveLaw_nonNeg G σ hG hσ
  have hp : (FinDist.pure x₀ : FinDist K X).NonNeg := (FinDist.isProb_pure _).1
  induction o using List.reverseRecOn with
  | nil =>
    refine Or.inr ?_
    show (FinDist.pure x₀).toFinsupp = (normalise (FinDist.pure x₀)).toFinsupp
    rw [normalise_pure]
  | append_singleton o ω ih =>
    have hf := fwd_nonNeg G σ see hm hp o
    have hs : fwd G σ see (FinDist.pure x₀) (o ++ [ω])
        = bayesStep G σ see (fwd G σ see (FinDist.pure x₀) o) ω := by
      rw [fwd_append]; rfl
    have hr : (resetAt b₀ : UpdateRule S X K D Ω).run G σ see (FinDist.pure x₀) (o ++ [ω])
        = resetAt b₀ G σ see ((resetAt b₀ : UpdateRule S X K D Ω).run G σ see
          (FinDist.pure x₀) o) ω := by
      simp [UpdateRule.run, List.foldl_append]
    rw [hs, hr]
    rcases ih with h0 | h1
    · left
      rw [← FinDist.mass_toFinsupp, bayesStep_toFinsupp_zero G σ see
        (toFinsupp_eq_zero_of_mass_zero hf h0)]
      simp [Meas.mass]
    · have hc := bayesStep_congr G σ see h1 ω
      by_cases hz : (fwd G σ see (FinDist.pure x₀) o).mass = 0
      · left
        rw [← FinDist.mass_toFinsupp, bayesStep_toFinsupp_zero G σ see
          (toFinsupp_eq_zero_of_mass_zero hf hz)]
        simp [Meas.mass]
      have hn : normalise (fwd G σ see (FinDist.pure x₀) o)
          = (fwd G σ see (FinDist.pure x₀) o).reweight fun _ => (fwd G σ see _ o).mass⁻¹ := rfl
      rw [hn, bayesStep_reweight_const] at hc
      have hmass : (bayesStep G σ see ((resetAt b₀ : UpdateRule S X K D Ω).run G σ see
          (FinDist.pure x₀) o) ω).mass
          = (fwd G σ see (FinDist.pure x₀) o).mass⁻¹
            * (bayesStep G σ see (fwd G σ see (FinDist.pure x₀) o) ω).mass := by
        rw [← FinDist.mass_toFinsupp, hc, FinDist.mass_toFinsupp, FD.mass_reweight_const, mul_comm]
      by_cases hz' : (bayesStep G σ see (fwd G σ see (FinDist.pure x₀) o) ω).mass = 0
      · exact Or.inl hz'
      right
      have hne : (bayesStep G σ see ((resetAt b₀ : UpdateRule S X K D Ω).run G σ see
          (FinDist.pure x₀) o) ω).mass ≠ 0 := by
        rw [hmass]; exact mul_ne_zero (inv_ne_zero hz) hz'
      simp only [resetAt, hne, ↓reduceIte]
      rw [normalise_congr hc, normalise_reweight_const _ (inv_ne_zero hz)]

/-- **`resetAt` is consistent with the path law** -/
theorem resetAt_pathConsistent [DecidableEq K] (b₀ : FinDist K X) :
    PathConsistent (resetAt b₀ : UpdateRule S X K D Ω) := by
  classical
  intro G σ see x₀ o hG hσ
  have hm := moveLaw_nonNeg G σ hG hσ
  have hp : (FinDist.pure x₀ : FinDist K X).NonNeg := (FinDist.isProb_pure _).1
  have hv : (fwd G σ see (FinDist.pure x₀) o).toFinsupp = (viewLaw G σ see x₀ o).toFinsupp := by
    ext x
    rw [fwd_eq_viewMass G σ see hG hσ, viewLaw_apply]
  rw [← hv]
  rcases resetAt_run b₀ G σ see hG hσ x₀ o with h0 | h1
  · rw [toFinsupp_eq_zero_of_mass_zero (fwd_nonNeg G σ see hm hp o) h0]
    intro x
    simp [Meas.mass]
  · intro x
    rw [h1]
    exact normalise_isPosteriorOf (fwd_nonNeg G σ see hm hp o) x

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- partial Bayes with the weight 1 on the evidence is `bayes`, up to denotation -/
theorem partialBayes_one (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (b : FinDist K X) (ω : Ω) :
    ((partialBayes 1 : UpdateRule S X K D Ω) G σ see b ω).toFinsupp
      = ((bayes : UpdateRule S X K D Ω) G σ see b ω).toFinsupp := by
  apply normalise_congr
  rw [FinDist.toFinsupp_add, FinDist.toFinsupp_reweight, FinDist.toFinsupp_reweight, sub_self,
    meas_reweight_one, meas_reweight_zero, add_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- partial Bayes with the weight 0 on the evidence is prediction only, up to denotation -/
theorem partialBayes_zero (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (b : FinDist K X) (ω : Ω) :
    ((partialBayes 0 : UpdateRule S X K D Ω) G σ see b ω).toFinsupp
      = ((predictOnly : UpdateRule S X K D Ω) G σ see b ω).toFinsupp := by
  apply normalise_congr
  rw [FinDist.toFinsupp_add, FinDist.toFinsupp_reweight, FinDist.toFinsupp_reweight, sub_zero,
    meas_reweight_one, meas_reweight_zero, zero_add]

omit [WaitWF D] in
/-- the history filter implements `bayes` -/
theorem Filter.history_implements (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (hm : ∀ x, (G.moveLaw σ x).NonNeg) {b₀ : FinDist K X} (hb : b₀.NonNeg) :
    (Filter.history G σ see b₀).Implements bayes G σ see := by
  intro o ω
  simp only [Filter.history, bayes]
  rw [normalise_bayesStep_normalise G σ see (fwd_nonNeg G σ see hm hb o), fwd_append]
  rfl

end Candidates

/-- the history filter ticks -/
theorem Filter.history_ticks [Field K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (b₀ : FinDist K X) (x₀ : X) :
    (Filter.history G σ see b₀).Ticks G see x₀ [] :=
  memTicks_of_recordsView ⟨withMind_memoryOf G see _, rfl⟩

/-- a memory that some move from the start state keeps does not tick (for example the unit
memory) -/
theorem not_memTicks_of_keep [Zero K] (G : EventGameForm S X K D) (x₀ : X) (mem : X → Mem)
    (m : Move S X) (hm : G.IsMove m) (hs : m.src = x₀) (hk : mem m.dst = mem x₀) :
    ¬ MemTicks G x₀ mem := by
  intro h
  have := h [] [m] ⟨hs, hm, trivial⟩ (List.nil_prefix) (by simp [EventGameForm.endState, hk])
  simp at this

/-- the filter with the unit memory -/
def Filter.unit (b : FinDist K X) : Filter Ω Unit K X := ⟨fun _ => b, fun _ _ => ()⟩

theorem Filter.unit_not_ticks [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (b : FinDist K X) (x₀ : X) (m : Move S X) (hm : G.IsMove m) (hs : m.src = x₀) :
    ¬ (Filter.unit (Ω := Ω) b).Ticks G see x₀ () := by
  apply not_memTicks_of_keep _ _ _ ⟨(x₀, ()), m.e, (m.y, ()), m.a, (m.dst, ())⟩
  · exact (G.augment_isMove _ _ _).2 ⟨by rw [← hs]; exact hm, rfl, rfl⟩
  · rfl
  · rfl

namespace Forgetful

/-- a sensor that shows whether the play landed at `sL` -/
def showsL : Sensor sig St Bool := fun _ _ _ x' => decide (x' = .sL)

theorem even_isPolicy : even.IsPolicyAtDraws game := by
  refine ⟨fun e y a _ => ?_, fun _ _ _ _ => ?_⟩
  · cases a <;> simp [EventGameForm.menuAt, sig]
  · show FinDist.IsProb (⟨[(.L, 1 / 2), (.R, 1 / 2)]⟩ : FinDist ℚ Ac)
    refine ⟨fun p hp => ?_, by norm_num [FinDist.mass]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num

theorem left_isPolicy : left.IsPolicyAtDraws game := by
  refine ⟨fun e y a _ => ?_, fun _ _ _ _ => FinDist.isProb_pure _⟩
  cases a <;> simp [EventGameForm.menuAt, sig]

/-- **`bayes` does not stay a probability**: after a reading of probability zero it denotes the
zero measure -/
theorem bayes_not_staysProb :
    ¬ StaysProb (bayes : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  have := (h game left showsL (FinDist.pure .s0) false game_wf left_isPolicy
    (FinDist.isProb_pure _)).2
  revert this
  decide +kernel

/-- **no update does not agree with conditional probability** -/
theorem noUpdate_not_agreesAtPositive :
    ¬ AgreesAtPositive (noUpdate : UpdateRule sig St ℚ (WaitLaw ℚ) Unit) := by
  intro h
  have := h game even blind (FinDist.pure .s0) () game_wf even_isPolicy
    (FinDist.isProb_pure _).1 (by decide +kernel) .sL
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp] at this
  revert this
  decide +kernel

/-- **prediction only does not agree with conditional probability** -/
theorem predictOnly_not_agreesAtPositive :
    ¬ AgreesAtPositive (predictOnly : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  have := h game even showsL (FinDist.pure .s0) true game_wf even_isPolicy
    (FinDist.isProb_pure _).1 (by decide +kernel) .sL
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp] at this
  revert this
  decide +kernel

/-- **partial Bayes with the weight 1/2 does not agree with conditional probability** -/
theorem partialBayes_not_agreesAtPositive :
    ¬ AgreesAtPositive (partialBayes (1 / 2) : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  have := h game even showsL (FinDist.pure .s0) true game_wf even_isPolicy
    (FinDist.isProb_pure _).1 (by decide +kernel) .sL
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp] at this
  revert this
  decide +kernel

/-- **no update is not consistent with the path law** -/
theorem noUpdate_not_pathConsistent :
    ¬ PathConsistent (noUpdate : UpdateRule sig St ℚ (WaitLaw ℚ) Unit) := by
  intro h
  have := h game even blind .s0 [()] game_wf even_isPolicy .s0
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp] at this
  revert this
  decide +kernel

/-- **prediction only is not consistent with the path law** -/
theorem predictOnly_not_pathConsistent :
    ¬ PathConsistent (predictOnly : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  have := h game even showsL .s0 [true] game_wf even_isPolicy .sR
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp] at this
  revert this
  decide +kernel

/-- **prediction only does not stay a probability**: at a terminal state the prediction has
mass zero -/
theorem predictOnly_not_staysProb :
    ¬ StaysProb (predictOnly : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  have := (h game left showsL (FinDist.pure .sL) true game_wf left_isPolicy
    (FinDist.isProb_pure _)).2
  revert this
  decide +kernel

/-- **partial Bayes with the weight 1/2 does not stay a probability** -/
theorem partialBayes_not_staysProb :
    ¬ StaysProb (partialBayes (1 / 2) : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  have := (h game left showsL (FinDist.pure .sL) true game_wf left_isPolicy
    (FinDist.isProb_pure _)).2
  revert this
  decide +kernel

end Forgetful

/-! ### Route I: the memory in the information states (Section 2.5) -/

/-- the signature whose information states carry a second component, read off by the menus
through the first -/
@[reducible] def _root_.SafeAgents.GameSig.withInfo (S : GameSig) (Λ : Type) [DecidableEq Λ] :
    GameSig :=
  { S with
    B := S.B × Λ
    decB := inferInstance
    menu := fun e b => S.menu e b.1 }

/-- the move of the underlying form -/
def Move.forgetInfo {Λ : Type} [DecidableEq Λ] (m : Move (S.withInfo Λ) (X × Mem)) : Move S X :=
  ⟨m.src.1, m.e, m.y.1, m.a, m.dst.1⟩

/-- **the form augmented by a memory that the movers see** (route I): `augment` over
`S.withInfo Λ`, each mover seeing `look i` of the memory -/
def augmentInfo {Λ : Type} [DecidableEq Λ] (G : EventGameForm S X K D) (look : S.M → Mem → Λ)
    (updDraw : Mem → X → S.E → X → Mem) (updLand : Mem → S.E → X → S.A → X → Mem) :
    EventGameForm (S.withInfo Λ) (X × Mem) K D where
  info i z := (G.info i z.1, look i z.2)
  pre z := (G.pre z.1).map fun p => (p.1, (p.2, updDraw z.2 z.1 p.1 p.2))
  land e z a := (G.land e z.1 a).map fun x' => (x', updLand z.2 e z.1 a x')
  hold m := G.hold (Move.forgetInfo m)
  wp e z := G.wp e z.1
  rank z := G.rank z.1

section RouteI

variable {Λ : Type} [DecidableEq Λ] (G : EventGameForm S X K D) (look : S.M → Mem → Λ)
  (updDraw : Mem → X → S.E → X → Mem) (updLand : Mem → S.E → X → S.A → X → Mem)

theorem augmentInfo_menuAt (e : S.E) (z : X × Mem) :
    (augmentInfo G look updDraw updLand).menuAt e z = G.menuAt e z.1 := rfl

/-- the moves of the form with route I project to moves of the underlying form -/
theorem augmentInfo_isMove [Zero K] (m : Move (S.withInfo Λ) (X × Mem)) :
    (augmentInfo G look updDraw updLand).IsMove m ↔
      G.IsMove (Move.forgetInfo m) ∧ m.y.2 = updDraw m.src.2 m.src.1 m.e m.y.1 ∧
        m.dst.2 = updLand m.y.2 m.e m.y.1 m.a m.dst.1 := by
  obtain ⟨⟨x, μ⟩, e, ⟨y, μ'⟩, a, ⟨x', μ''⟩⟩ := m
  simp only [IsMove, augmentInfo, FinDist.charges_map_iff, Move.forgetInfo]
  constructor
  · rintro ⟨⟨p, hp, hpe⟩, ha, ⟨x₁, hx₁, hx₁e⟩⟩
    simp only [Prod.mk.injEq] at hpe hx₁e
    obtain ⟨rfl, rfl, rfl⟩ := hpe
    obtain ⟨rfl, rfl⟩ := hx₁e
    exact ⟨⟨hp, ha, hx₁⟩, rfl, rfl⟩
  · rintro ⟨⟨hp, ha, hx⟩, rfl, rfl⟩
    exact ⟨⟨(e, y), hp, rfl⟩, ha, ⟨x', hx, rfl⟩⟩

theorem augmentInfo_rankLaw [Zero K] (hG : G.RankLaw) :
    (augmentInfo G look updDraw updLand).RankLaw :=
  fun m hm => hG _ ((augmentInfo_isMove G look updDraw updLand m).1 hm).1

/-- **the closed chain of route I is that of route M** when the policies correspond (they are
the same function) -/
theorem augmentInfo_step [Semiring K] (σ : StatePolicy S (X × Mem) K) (z : X × Mem) :
    (augmentInfo G look updDraw updLand).step σ z = (G.augment updDraw updLand).step σ z := by
  simp only [step, moveLaw, FD.map_bind, FD.map_map]
  rfl

end RouteI

/-- statement (expected): on route I, with the view as the memory, shown to `r` alone, and a
sensor that shows `r` its own play, `r` has perfect recall and is not absent-minded from the
start state with the empty memory -/
theorem perfectRecall_of_recordsView [Zero K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (r : S.M) (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A))
    (hsee : SeesOwnPlay G r see dec) (x₀ : X) :
    (augmentInfo G (fun i (μ : List Ω) => if i = r then some μ else none) (fun μ _ _ _ => μ)
        (fun μ e y a x' => μ ++ [see e y a x'])).PerfectRecall (x₀, []) r ∧
      (augmentInfo G (fun i (μ : List Ω) => if i = r then some μ else none) (fun μ _ _ _ => μ)
        (fun μ e y a x' => μ ++ [see e y a x'])).NoAbsentMindedness (fun i => decide (i = r))
        (x₀, []) := by
  sorry

/-! ### Hypotheses ϑ and the root (Section 2.7) -/

/-- **ϑ is fixed**: every move keeps the component `hyp` -/
def HypFixed {Θ : Type} [Zero K] (G : EventGameForm S X K D) (hyp : X → Θ) : Prop :=
  ∀ m, G.IsMove m → hyp m.dst = hyp m.src ∧ hyp m.y = hyp m.src

/-- a move of `G` as a move of the form with a root -/
def liftMove (m : Move S X) : Move S (Option X) := ⟨some m.src, m.e, some m.y, m.a, some m.dst⟩

/-- the root move with the action `a` landing at `x` -/
def rootMove (e₀ : S.E) (a : S.A) (x : X) : Move S (Option X) := ⟨none, e₀, none, a, some x⟩

/-- **the form with a root** on `Option X`: at the root `none` one draw of the event type `e₀`,
whose action `a` lands by `priors a`; the root's information states, rank, waiting law and
waypoint flag are arguments -/
def withRoot [One K] (G : EventGameForm S X K D) (e₀ : S.E) (priors : S.A → FinDist K X)
    (rootInfo : S.M → S.B) (rootRank : ℕ) (rootHold : Move S (Option X) → D) (rootWp : Bool) :
    EventGameForm S (Option X) K D where
  info i z := match z with
    | none => rootInfo i
    | some x => G.info i x
  pre z := match z with
    | none => FinDist.pure (e₀, none)
    | some x => (G.pre x).map fun p => (p.1, some p.2)
  land e z a := match z with
    | none => (priors a).map some
    | some y => (G.land e y a).map some
  hold m := match m.src, m.y, m.dst with
    | some x, some y, some x' => G.hold ⟨x, m.e, y, m.a, x'⟩
    | _, _, _ => rootHold m
  wp e z := match z with
    | none => rootWp
    | some y => G.wp e y
  rank z := match z with
    | none => rootRank
    | some x => G.rank x

section Root

variable [Semiring K] (G : EventGameForm S X K D) (e₀ : S.E) (priors : S.A → FinDist K X)
  (rootInfo : S.M → S.B) (rootRank : ℕ) (rootHold : Move S (Option X) → D) (rootWp : Bool)

/-- the moves of the form with a root: root moves and lifted moves of `G` -/
theorem withRoot_isMove {m : Move S (Option X)}
    (hm : (withRoot G e₀ priors rootInfo rootRank rootHold rootWp).IsMove m) :
    (∃ x, m = rootMove e₀ m.a x ∧ m.a ∈ S.menu e₀ (rootInfo (S.owner e₀)) ∧
        (priors m.a).Charges x) ∨
      ∃ m', m = liftMove m' ∧ G.IsMove m' := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hp, ha, hl⟩ := hm
  cases src with
  | none =>
    have hpe := FinDist.Charges.of_pure hp
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    obtain ⟨x, hx, rfl⟩ := FinDist.charges_map_iff.1 hl
    exact Or.inl ⟨x, rfl, ha, hx⟩
  | some x =>
    obtain ⟨q, hq, hqe⟩ := FinDist.charges_map_iff.1 hp
    simp only [Prod.mk.injEq] at hqe
    obtain ⟨rfl, rfl⟩ := hqe
    obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 hl
    exact Or.inr ⟨⟨x, q.1, q.2, a, x'⟩, rfl, hq, ha, hx'⟩

/-- **well-formedness of the form with a root**, from that of `G` and of the priors -/
theorem withRoot_wf [PartialOrder K] [IsOrderedRing K] [WaitWF D] (hG : G.WF)
    (hmenu : S.menu e₀ (rootInfo (S.owner e₀)) ≠ [] ∧ (S.menu e₀ (rootInfo (S.owner e₀))).Nodup)
    (hchance : S.kind (S.owner e₀) = Kind.chance → (S.menu e₀ (rootInfo (S.owner e₀))).length = 1)
    (hprior : ∀ a ∈ S.menu e₀ (rootInfo (S.owner e₀)), (priors a).IsProb)
    (hrank : ∀ a ∈ S.menu e₀ (rootInfo (S.owner e₀)), ∀ x, (priors a).Charges x →
      G.rank x < rootRank)
    (hhold : ∀ a x, WaitWF.WF (rootHold (rootMove e₀ a x))) :
    (withRoot G e₀ priors rootInfo rootRank rootHold rootWp).WF where
  pre_nonneg z := by
    cases z with
    | none => exact (FinDist.isProb_pure _).1
    | some x => exact FD.nonNeg_map _ (hG.pre_nonneg x)
  pre_mass z := by
    cases z with
    | none => exact Or.inr (FinDist.mass_pure _)
    | some x =>
      rcases hG.pre_mass x with h | h
      · left
        simpa [isTerminal, withRoot, FinDist.map] using h
      · right
        show ((G.pre x).map _).mass = 1
        rw [FD.mass_map]
        exact h
  menu_ok z p hp := by
    cases z with
    | none =>
      obtain rfl := FinDist.Charges.of_pure hp
      exact hmenu
    | some x =>
      obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
      exact hG.menu_ok x q hq
  chance_forced z p hp := by
    cases z with
    | none =>
      obtain rfl := FinDist.Charges.of_pure hp
      exact hchance
    | some x =>
      obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
      exact hG.chance_forced x q hq
  land_prob z p hp a ha := by
    cases z with
    | none =>
      obtain rfl := FinDist.Charges.of_pure hp
      exact (hprior a ha).map _
    | some x =>
      obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
      exact (hG.land_prob x q hq a ha).map _
  rank_lt m hm := by
    rcases withRoot_isMove G e₀ priors rootInfo rootRank rootHold rootWp hm with
      ⟨x, he, ha, hx⟩ | ⟨m', rfl, hm'⟩
    · rw [he]
      exact hrank _ ha x hx
    · exact hG.rank_lt m' hm'
  hold_wf m hm := by
    rcases withRoot_isMove G e₀ priors rootInfo rootRank rootHold rootWp hm with
      ⟨x, he, -, -⟩ | ⟨m', rfl, hm'⟩
    · rw [he]
      exact hhold _ x
    · exact hG.hold_wf m' hm'

variable {G e₀ priors rootInfo rootRank rootHold rootWp}

theorem withRoot_moveLaw_some (σ : StatePolicy S (Option X) K) (σ' : StatePolicy S X K)
    (hσ : ∀ e y, σ e (some y) = σ' e y) (x : X) :
    (withRoot G e₀ priors rootInfo rootRank rootHold rootWp).moveLaw σ (some x)
      = (G.moveLaw σ' x).map liftMove := by
  simp only [moveLaw, withRoot, FD.bind_map, FD.map_bind, FD.map_map]
  apply FD.bind_congr
  intro p
  simp only [Function.comp_apply, hσ, FD.map_map]
  rfl

theorem withRoot_moveLaw_none (σ : StatePolicy S (Option X) K) (a₀ : S.A)
    (hroot : σ e₀ none = FinDist.pure a₀) :
    (withRoot G e₀ priors rootInfo rootRank rootHold rootWp).moveLaw σ none
      = (priors a₀).map (rootMove e₀ a₀) := by
  simp only [moveLaw, withRoot, FD.pure_bind, hroot, FD.map_map]
  rfl

theorem withRoot_isTerminal_some (x : X) :
    (withRoot G e₀ priors rootInfo rootRank rootHold rootWp).isTerminal (some x)
      = G.isTerminal x := by
  simp [isTerminal, withRoot, FinDist.map]

theorem withRoot_pathLaw_some (σ : StatePolicy S (Option X) K) (σ' : StatePolicy S X K)
    (hσ : ∀ e y, σ e (some y) = σ' e y) :
    ∀ n x, (withRoot G e₀ priors rootInfo rootRank rootHold rootWp).pathLaw σ n (some x)
      = (G.pathLaw σ' n x).map (List.map liftMove)
  | 0, x => rfl
  | n + 1, x => by
    simp only [pathLaw, withRoot_isTerminal_some]
    split_ifs
    · rfl
    · rw [withRoot_moveLaw_some σ σ' hσ, FD.bind_map, FD.map_bind]
      apply FD.bind_congr
      intro m
      simp only [Function.comp_apply, liftMove]
      rw [withRoot_pathLaw_some σ σ' hσ n m.dst, FD.map_map, FD.map_map]
      rfl

end Root

/-- under the rank law and a policy at the draws, the path law does not depend on fuel beyond the
rank -/
theorem pathLaw_fuel [Semiring K] [PartialOrder K] [IsOrderedRing K] [NoZeroDivisors K]
    [Nontrivial K] [WaitWF D] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hG : G.WF)
    (hσ : σ.IsPolicyAtDraws G) :
    ∀ n n' x, G.rank x ≤ n → G.rank x ≤ n' →
      (G.pathLaw σ n x).toFinsupp = (G.pathLaw σ n' x).toFinsupp := by
  have hterm : ∀ x, G.rank x = 0 → G.isTerminal x = true := by
    intro x h0
    by_contra ht
    obtain ⟨m, hm, hs⟩ := G.exists_move hG hσ (by simpa using ht)
    have := hG.rank_lt m hm
    rw [hs] at this
    omega
  intro n
  induction n with
  | zero =>
    intro n' x h0 _
    have ht := hterm x (by omega)
    cases n' with
    | zero => rfl
    | succ k => simp [pathLaw, ht]
  | succ k ih =>
    intro n' x hn hn'
    cases n' with
    | zero =>
      have ht := hterm x (by omega)
      simp [pathLaw, ht]
    | succ k' =>
      simp only [pathLaw]
      split_ifs with ht
      · rfl
      · apply FinDist.toFinsupp_bind_congr
        intro m hm
        obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
        have hr := hG.rank_lt m hmv
        rw [hs] at hr
        rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map, ih k' m.dst (by omega) (by omega)]

/-- **the path law from the root** under the action `a₀` is the mixture over `priors a₀` of the
path laws of `G`, each history with the root move in front -/
theorem pathLawFrom_withRoot [Semiring K] [PartialOrder K] [IsOrderedRing K] [NoZeroDivisors K]
    [Nontrivial K] [WaitWF D] (G : EventGameForm S X K D) (e₀ : S.E)
    (priors : S.A → FinDist K X) (rootInfo : S.M → S.B) (rootRank : ℕ)
    (rootHold : Move S (Option X) → D) (rootWp : Bool) (σ : StatePolicy S (Option X) K)
    (σ' : StatePolicy S X K) (a₀ : S.A) (hG : G.WF) (hσ' : σ'.IsPolicyAtDraws G)
    (hσ : ∀ e y, σ e (some y) = σ' e y) (hroot : σ e₀ none = FinDist.pure a₀)
    (hrank : ∀ x, (priors a₀).Charges x → G.rank x < rootRank) (hpos : 0 < rootRank) :
    ((withRoot G e₀ priors rootInfo rootRank rootHold rootWp).pathLawFrom σ none).toFinsupp
      = ((priors a₀).bind fun x =>
          (G.pathLawFrom σ' x).map fun h => rootMove e₀ a₀ x :: h.map liftMove).toFinsupp := by
  obtain ⟨k, rfl⟩ : ∃ k, rootRank = k + 1 := ⟨rootRank - 1, by omega⟩
  have hnt : (withRoot G e₀ priors rootInfo (k + 1) rootHold rootWp).isTerminal none = false :=
    rfl
  show ((withRoot G e₀ priors rootInfo (k + 1) rootHold rootWp).pathLaw σ (k + 1) none).toFinsupp
    = _
  simp only [pathLaw, hnt, Bool.false_eq_true, ↓reduceIte]
  rw [withRoot_moveLaw_none σ a₀ hroot, FD.bind_map]
  apply FinDist.toFinsupp_bind_congr
  intro x hx
  simp only [Function.comp_apply, rootMove]
  rw [withRoot_pathLaw_some σ σ' hσ k x, FD.map_map, FinDist.toFinsupp_map, FinDist.toFinsupp_map,
    pathLaw_fuel G σ' hG hσ' k (G.rank x) x (by have := hrank x hx; omega) le_rfl]
  rfl

/-- **the filter from the root agrees with the filter of `G` started at the prior** -/
theorem fwd_withRoot [Semiring K] [DecidableEq Ω] (G : EventGameForm S X K D) (e₀ : S.E)
    (priors : S.A → FinDist K X) (rootInfo : S.M → S.B) (rootRank : ℕ)
    (rootHold : Move S (Option X) → D) (rootWp : Bool) (σ : StatePolicy S (Option X) K)
    (σ' : StatePolicy S X K) (a₀ : S.A) (see : Sensor S X Ω) (seeR : Sensor S (Option X) Ω)
    (ω₀ : Ω) (hσ : ∀ e y, σ e (some y) = σ' e y) (hroot : σ e₀ none = FinDist.pure a₀)
    (hsee : ∀ e y a x', seeR e (some y) a (some x') = see e y a x')
    (hsee₀ : ∀ x', seeR e₀ none a₀ (some x') = ω₀) (o : List Ω) :
    fwd (withRoot G e₀ priors rootInfo rootRank rootHold rootWp) σ seeR (FinDist.pure none)
        (ω₀ :: o) = (fwd G σ' see (priors a₀) o).map some := by
  have hstep : ∀ (b : FinDist K X) ω,
      bayesStep (withRoot G e₀ priors rootInfo rootRank rootHold rootWp) σ seeR (b.map some) ω
        = (bayesStep G σ' see b ω).map some := by
    intro b ω
    simp only [bayesStep, FD.bind_map]
    have hk : ((withRoot G e₀ priors rootInfo rootRank rootHold rootWp).moveLaw σ ∘ some)
        = fun x => (G.moveLaw σ' x).map liftMove :=
      funext fun x => withRoot_moveLaw_some σ σ' hσ x
    have hP : ((fun m => decide (seeR.ofMove m = ω)) ∘ liftMove)
        = fun m => decide (see.ofMove m = ω) := by
      funext m
      show decide (seeR m.e (some m.y) m.a (some m.dst) = ω) = decide (see m.e m.y m.a m.dst = ω)
      rw [hsee]
    rw [hk, ← FD.map_bind, FD.filter_map, FD.map_map, FD.map_map, hP]
    rfl
  have h0 : bayesStep (withRoot G e₀ priors rootInfo rootRank rootHold rootWp) σ seeR
      (FinDist.pure none) ω₀ = (priors a₀).map some := by
    simp only [bayesStep, FD.pure_bind]
    rw [withRoot_moveLaw_none σ a₀ hroot, FD.filter_map, FD.map_map]
    have : (priors a₀).filter ((fun m => decide (seeR.ofMove m = ω₀)) ∘ rootMove e₀ a₀)
        = priors a₀ := by
      obtain ⟨l⟩ := priors a₀
      simp [FinDist.filter, Sensor.ofMove, rootMove, hsee₀]
    rw [this]
    rfl
  rw [fwd_cons, h0]
  clear h0
  generalize priors a₀ = b
  induction o generalizing b with
  | nil => rfl
  | cons ω o ih =>
    rw [fwd_cons, hstep, ih]
    rfl

/-! ### The example `Coin` (Section 2.7), by the kernel

Two hypotheses with the biases 1/4 and 3/4 and the prior 1/2 each; after the root, n throws
each show heads or tails.  The state of `world` is (ϑ, number of throws left); a throw is a
chance draw of the event type `heads` or `tails`.  The examples use explicit lists of states,
written when `reachableStates` sorted by well-founded recursion, which the kernel did not
evaluate; since ruling 76 it is a listing by rank that the kernel evaluates. -/

namespace Coin

/-- event types: the root and the two faces -/
inductive Ev | root | heads | tails
  deriving DecidableEq, Repr

/-- chance owns every event type; one information state, one action -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Ev
  B := Unit
  A := Unit
  kind := fun _ => .chance
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- the bias of the coin under ϑ -/
def bias : Bool → ℚ
  | false => 1 / 4
  | true => 3 / 4

/-- the model given ϑ -/
def world : EventGameForm sig (Bool × ℕ) ℚ where
  info := fun _ _ => ()
  pre := fun
    | (θ, k + 1) => ⟨[((.heads, (θ, k + 1)), bias θ), ((.tails, (θ, k + 1)), 1 - bias θ)]⟩
    | (_, 0) => ⟨[]⟩
  land := fun _ y _ =>
    match y with
    | (θ, k + 1) => FinDist.pure (θ, k)
    | (_, 0) => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun y => y.2

/-- the prior, with `n` throws left -/
def prior (n : ℕ) : FinDist ℚ (Bool × ℕ) := ⟨[((false, n), 1 / 2), ((true, n), 1 / 2)]⟩

/-- the form with the root in front -/
def game (n : ℕ) : EventGameForm sig (Option (Bool × ℕ)) ℚ :=
  withRoot world .root (fun _ => prior n) (fun _ => ()) (n + 1) (fun _ => WaitLaw.fixed 1) true

/-- the reading of an event type: the face, nothing at the root -/
def readOf : Ev → Option Bool
  | .root => none
  | .heads => some true
  | .tails => some false

/-- the sensor on `game`: it shows the outcome -/
def sees : Sensor sig (Option (Bool × ℕ)) (Option Bool) := fun e _ _ _ => readOf e

/-- the sensor on `world` -/
def seesW : Sensor sig (Bool × ℕ) (Option Bool) := fun e _ _ _ => readOf e

/-- the policy: the one action -/
def chance {X : Type} : StatePolicy sig X ℚ := fun _ _ => FinDist.pure ()

theorem fixed_wf : WaitLaw.WF (WaitLaw.fixed (1 : ℚ)) := (WaitLaw.wfB_iff _).1 (by decide +kernel)

theorem world_wf : world.WF where
  pre_nonneg x := by
    obtain ⟨θ, _ | k⟩ := x
    · intro p hp
      simp [world] at hp
    · intro p hp
      simp only [world, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> cases θ <;> norm_num [bias]
  pre_mass x := by
    obtain ⟨θ, _ | k⟩ := x
    · exact Or.inl rfl
    · exact Or.inr (by simp [world, FinDist.mass])
  menu_ok _ _ _ := by simp [EventGameForm.menuAt]
  chance_forced _ _ _ _ := by simp [EventGameForm.menuAt]
  land_prob x p hp a _ := by
    obtain ⟨w, hw, -⟩ := hp
    obtain ⟨θ, _ | k⟩ := x
    · simp [world] at hw
    · simp only [world, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact FinDist.isProb_pure _
  rank_lt := by
    rintro ⟨⟨θ, _ | k⟩, e, y, a, dst⟩ ⟨⟨w, hw, -⟩, -, hl⟩
    · simp [world] at hw
    · simp only [world, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
      have hy : y = (θ, k + 1) := by rcases hw with h | h <;> exact h.1.2
      subst hy
      have hd := FinDist.Charges.of_pure (a := (θ, k)) hl
      subst hd
      show k < k + 1
      omega
  hold_wf _ _ := fixed_wf

theorem prior_isProb (n : ℕ) : (prior n).IsProb := by
  refine ⟨fun p hp => ?_, by norm_num [prior, FinDist.mass]⟩
  simp only [prior, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

theorem game_wf (n : ℕ) : (game n).WF := by
  refine withRoot_wf world .root (fun _ => prior n) (fun _ => ()) (n + 1) (fun _ => WaitLaw.fixed 1)
    true world_wf (by simp) (fun _ => rfl) (fun _ _ => prior_isProb n) ?_
    (fun _ _ => fixed_wf)
  rintro _ _ x ⟨w, hw, -⟩
  simp only [prior, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
  rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact Nat.lt_succ_self n

/-- the views of `n` throws -/
def throws : ℕ → List (List (Option Bool))
  | 0 => [[]]
  | n + 1 => (throws n).flatMap fun o => [o ++ [some true], o ++ [some false]]

/-- the states of `game n`, by decreasing rank -/
def states (n : ℕ) : List (Option (Bool × ℕ)) :=
  none :: (List.range (n + 1)).flatMap fun d => [some (false, n - d), some (true, n - d)]

/-- **`fwd` and `viewMass` agree** (n = 3): on every view of the root and three throws, and at
every state -/
example : (throws 3).all (fun o => (states 3).all fun x =>
    decide ((fwd (game 3) chance sees (FinDist.pure none) (none :: o)).weight x
      = viewMass (game 3) chance sees none (none :: o) x)) = true := by
  decide +kernel

/-! #### Three memories: the view, the pair of counts, the unit memory -/

/-- the update of the pair of counts (heads, tails) -/
def updC : ℕ × ℕ → Option Bool → ℕ × ℕ
  | (h, t), some true => (h + 1, t)
  | (h, t), some false => (h, t + 1)
  | c, none => c

/-- the meaning of a pair of counts: the posterior after `h` heads and `t` tails of `n` throws -/
def countsBel (n : ℕ) (μ : ℕ × ℕ) : FinDist ℚ (Bool × ℕ) :=
  normalise ⟨[((false, n - (μ.1 + μ.2)), 1 / 2 * bias false ^ μ.1 * (1 - bias false) ^ μ.2),
    ((true, n - (μ.1 + μ.2)), 1 / 2 * bias true ^ μ.1 * (1 - bias true) ^ μ.2)]⟩

/-- the filter with the pair of counts as memory -/
def counts (n : ℕ) : Filter (Option Bool) (ℕ × ℕ) ℚ (Bool × ℕ) := ⟨countsBel n, updC⟩

/-- the pairs of counts of at most `n + 1` throws -/
def countsMems (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n + 2)).flatMap fun h => (List.range (n + 2 - h)).map fun t => (h, t)

/-- **the counts are `IsBayes`** on the model given the prior (n = 3), at every pair of counts
of at most four throws and every reading -/
theorem counts_isBayes_three : ∀ μ ∈ countsMems 3, ∀ ω : Option Bool,
    IsPosteriorOf ((counts 3).bel ((counts 3).upd μ ω)).toFinsupp
      (bayesStep world chance seesW ((counts 3).bel μ) ω).toFinsupp := by
  have h : (countsMems 3).all (fun μ => [none, some true, some false].all fun ω =>
      isPosteriorOfB ((counts 3).bel ((counts 3).upd μ ω))
        (bayesStep world chance seesW ((counts 3).bel μ) ω)) = true := by
    decide +kernel
  intro μ hμ ω
  apply isPosteriorOf_of_B
  exact List.all_eq_true.1 (List.all_eq_true.1 h μ hμ) ω (by rcases ω with _ | _ | _ <;> simp)

/-- **the numbers of reachable memories and beliefs** after n = 3 throws: 2ⁿ views, n + 1 pairs
of counts, n + 1 beliefs -/
example : (throws 3).length = 8 ∧ ((throws 3).map fun o => o.foldl updC (0, 0)).dedup.length = 4
    ∧ ((throws 3).map fun o =>
      (normalise (fwd world chance seesW (prior 3) o)).entries).dedup.length = 4 := by
  decide +kernel

/-- the form with the pair of counts as memory -/
def countsForm (n : ℕ) : EventGameForm sig (Option (Bool × ℕ) × (ℕ × ℕ)) ℚ :=
  withMind (game n) sees updC

/-- its states: 1 + 2 · (n + 1)(n + 2)/2 -/
def countsStates (n : ℕ) : List (Option (Bool × ℕ) × (ℕ × ℕ)) :=
  (none, (0, 0)) :: (List.range (n + 1)).flatMap fun d =>
    (List.range (d + 1)).flatMap fun h => [false, true].map fun θ => (some (θ, n - d), (h, d - h))

/-- the form with the unit memory -/
def unitForm (n : ℕ) : EventGameForm sig (Option (Bool × ℕ) × Unit) ℚ :=
  withMind (game n) sees fun _ _ => ()

theorem chance_onMenu {X D : Type} (G : EventGameForm sig X ℚ D) :
    (chance : StatePolicy sig X ℚ).OnMenu G :=
  fun _ _ _ _ => List.mem_singleton.2 rfl

/-- **the fibre of the unit memory has mass n + 2** (n = 3): the expected number of states on a
history, with the root; the unit memory does not tick -/
theorem unit_fibre_mass :
    Meas.mass (fibre Prod.snd (occ (unitForm 3) chance (none, ())) ()) = 5 := by
  rw [mass_fibre_occ, fibreMass_eq_table _ chance (chance_onMenu _) Prod.snd ()
    ((states 3).map fun x => (x, ())) (by decide +kernel) _ (by decide +kernel)]
  decide +kernel

/-! #### n = 30 -/

/-- **the posterior of ϑ after 20 heads and 10 tails**, by `fwdNormal` (about 1 s): the odds are
3¹⁰ : 1 -/
example : (normalise (fwdNormal world chance seesW (prior 30)
    (List.replicate 20 (some true) ++ List.replicate 10 (some false)))).weight (true, 0)
      = 59049 / 59050 := by
  decide +kernel

/-- **the likelihood of a count** by the table evaluator, as the mass of a fibre of the counts:
4 heads of 10 throws.  For n = 30 the same evaluation (count (20, 10), 993 states) took about
35 s in the kernel; it is not kept in the file. -/
theorem counts_likelihood_ten :
    Meas.mass (fibre Prod.snd (occ (countsForm 10) chance (none, (0, 0))) (4, 6))
      = 42525 / 524288 := by
  rw [mass_fibre_occ, fibreMass_eq_table _ chance (chance_onMenu _) Prod.snd (4, 6)
    (countsStates 10) (by decide +kernel) _ (by decide +kernel)]
  decide +kernel

end Coin

end Mind
end SafeAgents
