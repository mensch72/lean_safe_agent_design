import Trial.Mind.Belief
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Trial: active inference, expected free energy on the filter (plan task 2.7)

The specification is `notes/active-inference.md`, Sections 1.1 to 1.3.  The file changes nothing
in the core and nothing in the other trial files.  The EFE-minimising policy and the softmax of
the EFE are candidate decision rules, and the classical and the sophisticated EFE are two
candidate quantities (ruling 46): the file states what holds of each, never that one is
preferred.  `r` is the agent whose EFE is computed and `G` the model it holds.

* **The observation model** (decision 12).  `endBefore` (the probability that the play ends
  before `r` moves again), `obsLaw` (Ω: `r`'s next label, or `none` for the end),
  `obsLaw_update` (Ω does not read `r`'s own policy), `obsLaw_mass` (Ω is a probability),
  `predLand`, `predObs`.
* **The belief update.**  `fwdGo_append`, `fwdMass_snoc`, `beliefUpdate`, `beliefUpdate_mass`
  (the normaliser is the predicted probability of the observation), `bayesFilter_snoc`.
* **The cost.**  `riskWith`, `entWith`, `efeCost` (generic in a logarithm `lg`), `efeCostReal`
  (`Real.log`); the computing forms on weighted lists merge entries with `FinDist.normal` before
  the logarithm (`riskList_eq`, `entList_eq`).
* **The EFE.**  `soph` (the sophisticated recursion on records), `sophFixed`, `efeArgmin`,
  `efeSoftmax`, `sophProfile` (a profile of the record augmentation) with
  `sophProfile_readsInfo`; `landAfter`, `landLaw`, `obsAt`, `classicalEFE`.  Computing forms
  (`filterList`, `obsList`, `predObsList`, `sophList`, `classicalList`) with agreement lemmas.
* **The fixed policy on the record augmentation.**  `fixedAug` (a fixed policy of `r` reading
  its record, as a state policy of `withRecord`), `augActValue` (the value of `r`'s move under
  the linear recursion there), `efeMoveCost` (the cost at the filter at `r`'s moves, 0 elsewhere)
  with its computing form.  The statement that the sophisticated EFE of a fixed policy is this
  linear value, `sophFixed_eq_linear`, is in `InferenceOpen.lean`.
* **Example over ℚ, by the kernel** (`Mind.TwoDoors`): Section 1.3 of the specification, with
  the logarithm to base 2 as a table on powers of 2 (`lg2`): the filters, the costs, `soph` with
  the argmin rule, the classical EFE of three closed policies against `sophFixed`, the instance
  of `sophFixed_eq_linear` at the start, the risk term against a preference, and the agreement
  of the table with `Real.logb 2` on powers of 2.  The costs over ℝ (`efeCostReal` at
  `Real.logb 2`) are not derived: that needs the game over ℝ and a transfer of every
  construction through the cast (specification, Section 5.4, item 4).
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

namespace EventGameForm

/-! ### The observation model -/

section Obs

variable [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)

/-- the linear recursion of the probability that the play ends before `r` moves again: the moves
of `r` end it with value 0, terminal states contribute 1 -/
def endStaged : Staged G K K K :=
  Staged.linear G σ (fun _ => 0) (fun m => if S.owner m.e = r then 0 else 1) (fun _ => 1)

/-- **the probability that the play ends before `r` moves again** -/
def endBefore : X → K := (G.endStaged σ r).value 0

theorem endStaged_local (hσ : σ.OnMenu G) : (G.endStaged σ r).Local :=
  Staged.linear_local G σ hσ _ _ _

/-- **Ω: the law of `r`'s next observation from a state**: its next label, or `none` if the play
ends first (decision 12) -/
noncomputable def obsLaw (x : X) : Meas K (Option S.Label) :=
  Meas.map (fun p => some (G.label p.1 p.2)) (G.nextOwn σ r x) + G.endBefore σ r x • Meas.pure none

/-- q(s′ ∣ a): the law of the landing state after `r` takes `a` at its event `e`, under the belief
`β` over pre-event states -/
noncomputable def predLand (e : S.E) (β : Meas K X) (a : S.A) : Meas K X :=
  Meas.bind β fun y => (G.land e y a).toFinsupp

/-- q(o′ ∣ a): the predicted next observation -/
noncomputable def predObs (e : S.E) (β : Meas K X) (a : S.A) : Meas K (Option S.Label) :=
  Meas.bind (G.predLand e β a) (G.obsLaw σ r)

/-- one step of the end probability does not read `r`'s own policy -/
theorem endStaged_step_update (σ' : StatePolicy S X K) :
    (G.endStaged (σ.update r σ') r).step = (G.endStaged σ r).step := by
  funext x v
  simp only [Staged.step, endStaged, Staged.linear]
  congr 2
  funext p
  by_cases h : S.owner p.1 = r
  · simp [StatePolicy.update, h, expect_const_smul]
  · simp [StatePolicy.update, h]

theorem endBefore_update (σ' : StatePolicy S X K) :
    G.endBefore (σ.update r σ') r = G.endBefore σ r := by
  unfold endBefore Staged.value
  rw [endStaged_step_update]

/-- **Ω does not read `r`'s own policy** (question C19) -/
theorem obsLaw_update (σ' : StatePolicy S X K) : G.obsLaw (σ.update r σ') r = G.obsLaw σ r := by
  funext x
  simp only [obsLaw, nextOwn_update, endBefore_update]

end Obs

/-- auxiliary: the mass of an expectation of measures -/
theorem mass_expect [Semiring K] {α β : Type} (d : FinDist K α) (F : α → Meas K β) :
    Meas.mass (d.expect F) = d.expect fun a => Meas.mass (F a) := by
  have h : ∀ μ : Meas K β, Meas.mass μ = Finsupp.linearCombination K (fun _ => (1 : K)) μ :=
    fun μ => by rw [Meas.mass_eq_expect, Meas.expect_eq_linearCombination]
  simp only [h]
  exact expect_linearMap _ d F

/-- **Ω is a probability**: the next own move and the end have total mass one, on a well-formed
form under a policy legal at the draws -/
theorem nextOwn_mass_add_endBefore [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) {σ : StatePolicy S X K} (hG : G.WF) (hσ : σ.LegalAtDraws G)
    (r : S.M) : ∀ x, Meas.mass (G.nextOwn σ r x) + G.endBefore σ r x = 1 := by
  intro x
  induction' hn : G.rank x using Nat.strong_induction_on with n ih generalizing x
  rw [G.nextOwn_eq σ r hG.rank_lt hσ.onMenu x, endBefore,
    Staged.value_eq hG.rank_lt (G.endStaged_local σ r hσ.onMenu), ← endBefore, mass_expect]
  simp only [Staged.step, endStaged, Staged.linear]
  rw [add_left_comm, ← FinDist.expect_add_fun]
  have key : ∀ p ∈ (G.pre x).entries, p.2 ≠ 0 →
      ((Meas.mass (if S.owner p.1.1 = r then Meas.pure p.1 else
          (σ p.1.1 p.1.2).expect fun a => (G.land p.1.1 p.1.2 a).expect (G.nextOwn σ r))) +
        (σ p.1.1 p.1.2).expect fun a => (G.land p.1.1 p.1.2 a).expect fun x' =>
          (0 : K) + (if S.owner p.1.1 = r then (0 : K) else 1) • G.endBefore σ r x') = 1 := by
    intro p hp hw
    have hch : (G.pre x).Charges p.1 := ⟨p.2, hp, hw⟩
    by_cases ho : S.owner p.1.1 = r
    · simp [ho, Meas.mass_pure, expect_const_smul]
    · simp only [ho, ↓reduceIte, one_smul, zero_add, mass_expect]
      rw [← FinDist.expect_add_fun]
      have hmenu := hG.menu_ok x p.1 hch
      have hprob := hσ.prob x p.1 hch hmenu.1
      rw [FinDist.expect_congr _ _ (fun _ => (1 : K)), expect_const_smul, hprob.2, one_smul]
      intro q hq hqw
      have ha : q.1 ∈ G.menuAt p.1.1 p.1.2 := hσ.onMenu _ _ _ ⟨q.2, hq, hqw⟩
      rw [← FinDist.expect_add_fun]
      have hland := hG.land_prob x p.1 hch q.1 ha
      rw [FinDist.expect_congr _ _ (fun _ => (1 : K)), expect_const_smul, hland.2, one_smul]
      intro z hz hzw
      have hm : G.IsMove ⟨x, p.1.1, p.1.2, q.1, z.1⟩ := ⟨hch, ha, ⟨z.2, hz, hzw⟩⟩
      have hr : G.rank z.1 < n := hn ▸ hG.rank_lt _ hm
      exact ih _ hr z.1 rfl
  rw [FinDist.expect_congr _ _ (fun _ => (1 : K)) key, expect_const_smul, smul_eq_mul, mul_one]
  cases ht : G.isTerminal x
  · have hm : (G.pre x).mass = 1 := (hG.pre_mass x).resolve_left (by simp [ht])
    simp [hm]
  · have he : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
    simp [FinDist.mass, he]

theorem obsLaw_mass [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) {σ : StatePolicy S X K} (hG : G.WF) (hσ : σ.LegalAtDraws G)
    (r : S.M) (x : X) : Meas.mass (G.obsLaw σ r x) = 1 := by
  rw [obsLaw, Meas.mass, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ← Meas.mass,
    ← Meas.mass, Meas.mass_map, mass_smul, Meas.mass_pure, mul_one]
  exact G.nextOwn_mass_add_endBefore hG hσ r x

/-! ### The belief update -/

section Update

variable [Semiring K] (G : EventGameForm S X K D)

/-- **the forward pass of a record with one more entry** is one forward step after the pass of
the record -/
theorem fwdGo_append (ν : X → Meas K (S.E × X)) (rec : Record S) :
    ∀ (start : S.Label → Meas K X) (q : S.Label × S.A) (l' : S.Label),
      G.fwdGo ν start (rec ++ [q]) l' = G.fwdStep ν (G.fwdGo ν start rec q.1) q l' := by
  induction rec with
  | nil => intro start q l'; rfl
  | cons p rest ih => intro start q l'; exact ih _ q l'

theorem fwdMass_snoc (σ : StatePolicy S X K) (r : S.M) (x₀ : X) (rec : Record S)
    (q : S.Label × S.A) (l' : S.Label) :
    G.fwdMass σ r x₀ (rec ++ [q]) l' = G.fwdStep (G.nextOwn σ r) (G.fwdMass σ r x₀ rec q.1) q l' :=
  G.fwdGo_append _ rec _ q l'

/-- **the unnormalised update of a belief** by the action `a` at the event `e` and the next label
`l'` (the forward step applied to a belief) -/
noncomputable def beliefUpdate (σ : StatePolicy S X K) (r : S.M) (e : S.E) (β : Meas K X)
    (a : S.A) (l' : S.Label) : Meas K X :=
  Meas.bind β fun y => Meas.bind (G.land e y a).toFinsupp fun x' => G.atLabel (G.nextOwn σ r x') l'

theorem fwdStep_eq_beliefUpdate (σ : StatePolicy S X K) (r : S.M) (β : Meas K X)
    (q : S.Label × S.A) (l' : S.Label) :
    G.fwdStep (G.nextOwn σ r) β q l' = G.beliefUpdate σ r q.1.1 β q.2 l' := rfl

/-- auxiliary: the value of an image measure at a point -/
theorem map_apply' {α β : Type} [DecidableEq β] (f : α → β) (μ : Meas K α) (b : β) :
    Meas.map f μ b = μ.sum fun a w => if f a = b then w else 0 := by
  rw [Meas.map, Finsupp.mapDomain, Finsupp.sum_apply]
  apply Finsupp.sum_congr
  intro a _
  rw [Finsupp.single_apply]

/-- the mass of the part of a law at a label is the law of `some` that label -/
theorem mass_atLabel (ν : Meas K (S.E × X)) (l : S.Label) :
    Meas.mass (G.atLabel ν l) = Meas.map (fun p => some (G.label p.1 p.2)) ν (some l) := by
  classical
  rw [atLabel, Meas.mass_map, map_apply']
  simp only [Meas.mass, Finsupp.sum, Finsupp.support_filter, Finsupp.filter_apply,
    Option.some.injEq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> rfl

/-- **the normaliser of the update is the predicted probability of the observation** -/
theorem beliefUpdate_mass (σ : StatePolicy S X K) (r : S.M) (e : S.E) (β : Meas K X) (a : S.A)
    (l' : S.Label) :
    Meas.mass (G.beliefUpdate σ r e β a l') = G.predObs σ r e β a (some l') := by
  classical
  have hobs : ∀ x', G.obsLaw σ r x' (some l') = Meas.mass (G.atLabel (G.nextOwn σ r x') l') := by
    intro x'
    rw [mass_atLabel, obsLaw, Finsupp.add_apply, Finsupp.smul_apply, Meas.pure,
      Finsupp.single_apply]
    simp
  simp only [beliefUpdate, predObs, predLand, Meas.mass_bind, Meas.bind_apply, Meas.expect_bind,
    hobs]

end Update

/-- the normalised measure does not see a non-zero factor -/
theorem belief_smul [Field K] {α : Type} {c : K} (hc : c ≠ 0) (μ : Meas K α) :
    belief (c • μ) = belief μ := by
  rw [belief, belief, mass_smul, smul_smul, mul_inv, mul_assoc, mul_comm (Meas.mass μ)⁻¹ c,
    ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- the update is linear in the belief -/
theorem beliefUpdate_smul [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (r : S.M) (e : S.E) (c : K) (β : Meas K X) (a : S.A) (l' : S.Label) :
    G.beliefUpdate σ r e (c • β) a l' = c • G.beliefUpdate σ r e β a l' := by
  simp only [beliefUpdate, Meas.bind_eq_expect, Meas.expect_smul]

/-- **the filter of the extended record is the normalised update of the filter of the record**,
when the forward measure of the record has non-zero mass -/
theorem bayesFilter_snoc [Field K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)
    (x₀ : X) (rec : Record S) (l : S.Label) (a : S.A) (l' : S.Label)
    (hm : Meas.mass (G.fwdMass σ r x₀ rec l) ≠ 0) :
    G.bayesFilter σ r x₀ (rec ++ [(l, a)]) l'
      = belief (G.beliefUpdate σ r l.1 (G.bayesFilter σ r x₀ rec l) a l') := by
  have hJ : G.fwdMass σ r x₀ rec l
      = Meas.mass (G.fwdMass σ r x₀ rec l) • G.bayesFilter σ r x₀ rec l := by
    rw [bayesFilter, belief, smul_smul, mul_inv_cancel₀ hm, one_smul]
  rw [bayesFilter, fwdMass_snoc, fwdStep_eq_beliefUpdate]
  conv_lhs => rw [hJ]
  rw [beliefUpdate_smul, belief_smul hm]

/-! ### The cost: risk and ambiguity, generic in a logarithm -/

section Cost

variable {O : Type}

/-- **the risk term** against preference weights `p̃`, with a logarithm `lg`: KL[q ‖ p̃] for
`lg = Real.log` -/
noncomputable def riskWith [Ring K] (lg : K → K) (pref : O → K) (q : Meas K O) : K :=
  q.sum fun o w => w * (lg w - lg (pref o))

/-- the entropy with a logarithm `lg` -/
noncomputable def entWith [Ring K] (lg : K → K) (q : Meas K O) : K :=
  -(q.sum fun _ w => w * lg w)

/-- **the cost of the action `a` at the belief `β`**: the risk of the predicted observation plus
the expected entropy of Ω at the predicted landing states (the ambiguity term) -/
noncomputable def efeCost [Ring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)
    (lg : K → K) (pref : Option S.Label → K) (β : Meas K X) (e : S.E) (a : S.A) : K :=
  riskWith lg pref (G.predObs σ r e β a)
    + Meas.expect (G.predLand e β a) fun x' => entWith lg (G.obsLaw σ r x')

/-- the Shannon instance (decision 7: logarithms live over ℝ) -/
noncomputable def efeCostReal (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ) (r : S.M)
    (pref : Option S.Label → ℝ) : Meas ℝ X → S.E → S.A → ℝ :=
  G.efeCost σ r Real.log pref

/-- the risk term on a weighted list: equal points merged before the logarithm -/
def riskList [Ring K] [DecidableEq K] [DecidableEq O] (lg : K → K) (pref : O → K)
    (d : FinDist K O) : K :=
  (d.normal.entries.map fun p => p.2 * (lg p.2 - lg (pref p.1))).sum

/-- the entropy on a weighted list -/
def entList [Ring K] [DecidableEq K] [DecidableEq O] (lg : K → K) (d : FinDist K O) : K :=
  -(d.normal.entries.map fun p => p.2 * lg p.2).sum

/-- auxiliary: a sum over the merged list is a sum over the denotation, for a summand that
vanishes at weight zero -/
theorem normal_sum_eq [Ring K] [DecidableEq K] [DecidableEq O] (d : FinDist K O)
    (g : O → K → K) (hg : ∀ o, g o 0 = 0) :
    (d.normal.entries.map fun p => g p.1 p.2).sum = d.toFinsupp.sum g := by
  have hsub : d.toFinsupp.support ⊆ d.support.dedup.toFinset := by
    intro a ha
    rw [List.mem_toFinset, List.mem_dedup, FinDist.mem_support_iff]
    exact FinDist.charges_of_mem_support ha
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun o _ => hg o), List.sum_toFinset _
    (List.nodup_dedup _)]
  simp only [FinDist.normal, List.map_map, Function.comp_def, FinDist.toFinsupp_apply]

/-- **agreement of the risk term on lists with the risk term on measures** -/
theorem riskList_eq [Ring K] [DecidableEq K] [DecidableEq O] (lg : K → K) (pref : O → K)
    (d : FinDist K O) : riskList lg pref d = riskWith lg pref d.toFinsupp :=
  normal_sum_eq d (fun o w => w * (lg w - lg (pref o))) fun _ => zero_mul _

theorem entList_eq [Ring K] [DecidableEq K] [DecidableEq O] (lg : K → K) (d : FinDist K O) :
    entList lg d = entWith lg d.toFinsupp := by
  rw [entList, entWith, normal_sum_eq d (fun _ w => w * lg w) fun _ => zero_mul _]

end Cost

/-! ### The sophisticated EFE on records -/

section Soph

variable [Field K] {V : Type} [AddCommMonoid V] [Module K V]
  (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (x₀ : X)
  (cost : Meas K X → S.Label → S.A → V)
  (rule : Record S → S.Label → (S.A → V) → FinDist K S.A)

/-- **the sophisticated recursion on `r`'s records** (plan Section 5.11): with `n` further steps,
the cost at the filter of the record at the label `l`, plus the expectation over the predicted
observation of the expectation, under the rule's action law at the extended record, of the
recursion with one step less; the end of the play (`none`) contributes 0 -/
noncomputable def soph : ℕ → Record S → S.Label → S.A → V
  | 0, rec, l, a => cost (G.bayesFilter σ r x₀ rec l) l a
  | n + 1, rec, l, a => cost (G.bayesFilter σ r x₀ rec l) l a +
      Meas.expect (G.predObs σ r l.1 (G.bayesFilter σ r x₀ rec l) a) fun o =>
        match o with
        | none => 0
        | some l' => (rule (rec ++ [(l, a)]) l' (soph n (rec ++ [(l, a)]) l')).expect
            (soph n (rec ++ [(l, a)]) l')

/-- **the decision rule as a profile of the record augmentation** (L11): at the labels of `r`
the rule reads the record, elsewhere `π` reads the original information state -/
noncomputable def sophProfile (n : ℕ) (π : Profile S K) : Profile S.withRecord K := fun e b =>
  if S.owner e = r then rule b.2 (e, b.1) (G.soph σ r x₀ cost rule n b.2 (e, b.1))
  else π e b.1

end Soph

/-- the sophisticated EFE of a fixed policy that reads `r`'s record and label -/
noncomputable def sophFixed [Field K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (x₀ : X)
    (cost : Meas K X → S.Label → S.A → V) (pol : Record S → S.Label → FinDist K S.A) :
    ℕ → Record S → S.Label → S.A → V :=
  G.soph σ r x₀ cost fun rec l _ => pol rec l

/-- the lift of a profile reads the information states of every group that contains the owners
of its events -/
theorem lift_readsInfo (G : EventGameForm S X K D) (π : Profile S K) (grp : S.M → Bool) :
    (G.lift π).ReadsInfo G grp := by
  intro e he y y' h
  simp only [lift, infoAt, h _ he]

/-- **the rule is a joint policy of the record augmentation**: its lift reads only information
states of the augmented model -/
theorem sophProfile_readsInfo [Field K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (x₀ : X)
    (cost : Meas K X → S.Label → S.A → V)
    (rule : Record S → S.Label → (S.A → V) → FinDist K S.A) (n : ℕ) (π : Profile S K)
    (who grp : S.M → Bool) :
    ((G.withRecord who).lift (G.sophProfile σ r x₀ cost rule n π)).ReadsInfo
      (G.withRecord who) grp :=
  lift_readsInfo (G.withRecord who) (G.sophProfile σ r x₀ cost rule n π) grp

/-! ### Decision rules on the EFE (candidates; D10) -/

/-- the actions of least value in a list, in listed order -/
def leastOf {α : Type} [LinearOrder K] (l : List α) (f : α → K) : List α :=
  l.filter fun a => l.all fun b => decide (f a ≤ f b)

/-- **the argmin rule**: the weight of the tie rule on the actions of the menu of least EFE -/
def efeArgmin [LinearOrder K] (tie : List S.A → FinDist K S.A) :
    Record S → S.Label → (S.A → K) → FinDist K S.A :=
  fun _ l q => tie (leastOf (S.menu l.1 l.2) q)

/-- **the softmax rule** π(a) ∝ exp(−β · G(a)), over ℝ -/
noncomputable def efeSoftmax (β : ℝ) : Record S → S.Label → (S.A → ℝ) → FinDist ℝ S.A :=
  fun _ l q => ⟨(S.menu l.1 l.2).map fun a =>
    (a, Real.exp (-(β * q a)) / ((S.menu l.1 l.2).map fun b => Real.exp (-(β * q b))).sum)⟩

/-! ### The classical EFE of a closed policy -/

section Classical

variable [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)

/-- the law of the landing state after `r`'s next action from `x`, or `none` if the play ends
first -/
noncomputable def landAfter (x : X) : Meas K (Option X) :=
  Meas.bind (G.nextOwn σ r x) (fun p => Meas.bind (σ p.1 p.2).toFinsupp fun a =>
    Meas.map some (G.land p.1 p.2 a).toFinsupp) + G.endBefore σ r x • Meas.pure none

/-- **the law of the landing state after `r`'s `(k + 1)`-th action** from `x₀` (`none`: the play
has ended) -/
noncomputable def landLaw (x₀ : X) : ℕ → Meas K (Option X)
  | 0 => G.landAfter σ r x₀
  | k + 1 => Meas.bind (landLaw x₀ k) fun ox => ox.elim (Meas.pure none) (G.landAfter σ r)

/-- the law of the observation after `r`'s `(k + 1)`-th action -/
noncomputable def obsAt (x₀ : X) (k : ℕ) : Meas K (Option S.Label) :=
  Meas.bind (G.landLaw σ r x₀ k) fun ox => ox.elim (Meas.pure none) (G.obsLaw σ r)

end Classical

/-- **the classical EFE of the closed policy `σ`** over `T` actions of `r`: the risk of the law
of each observation plus the expected entropy of Ω at the landing state (with a fixed episode
length, the G(π) of the plan's bridge) -/
noncomputable def classicalEFE [Ring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (r : S.M) (lg : K → K) (pref : Option S.Label → K) (x₀ : X) (T : ℕ) : K :=
  ((List.range T).map fun k => riskWith lg pref (G.obsAt σ r x₀ k)
    + Meas.expect (G.landLaw σ r x₀ k) fun ox => ox.elim 0 fun x => entWith lg (G.obsLaw σ r x)).sum

/-! ### Computing forms on weighted lists -/

section Lists

variable [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)

theorem toFinsupp_single' {α : Type} (a : α) (c : K) :
    (⟨[(a, c)]⟩ : FinDist K α).toFinsupp = c • Meas.pure a := by
  simp [FinDist.toFinsupp, FinDist.expect, Meas.pure]

theorem toFinsupp_scale {α : Type} (d : FinDist K α) (c : K) :
    (⟨d.entries.map fun p => (p.1, c * p.2)⟩ : FinDist K α).toFinsupp = c • d.toFinsupp := by
  simp only [FinDist.toFinsupp, FinDist.expect, List.map_map, Function.comp_def, mul_smul,
    List.smul_sum]

theorem toFinsupp_elim {α β : Type} (f : α → FinDist K β) (b : β) (ox : Option α) :
    (ox.elim (FinDist.pure b) f).toFinsupp = ox.elim (Meas.pure b) fun a => (f a).toFinsupp := by
  cases ox <;> simp [FinDist.toFinsupp_pure]

/-- Ω on weighted lists -/
def obsList (x : X) : FinDist K (Option S.Label) :=
  ((G.nextOwnList σ r x).map fun p => some (G.label p.1 p.2)).add ⟨[(none, G.endBefore σ r x)]⟩

theorem obsList_toFinsupp (x : X) : (G.obsList σ r x).toFinsupp = G.obsLaw σ r x := by
  rw [obsList, FinDist.toFinsupp_add, FinDist.toFinsupp_map, nextOwnList_toFinsupp,
    toFinsupp_single', obsLaw]

/-- the predicted landing state on weighted lists -/
def predLandList (e : S.E) (β : FinDist K X) (a : S.A) : FinDist K X :=
  β.bind fun y => G.land e y a

theorem predLandList_toFinsupp (e : S.E) (β : FinDist K X) (a : S.A) :
    (G.predLandList e β a).toFinsupp = G.predLand e β.toFinsupp a :=
  FinDist.toFinsupp_bind _ _

/-- the predicted observation on weighted lists -/
def predObsList (e : S.E) (β : FinDist K X) (a : S.A) : FinDist K (Option S.Label) :=
  (G.predLandList e β a).bind (G.obsList σ r)

theorem predObsList_toFinsupp (e : S.E) (β : FinDist K X) (a : S.A) :
    (G.predObsList σ r e β a).toFinsupp = G.predObs σ r e β.toFinsupp a := by
  rw [predObsList, FinDist.toFinsupp_bind, predLandList_toFinsupp, predObs]
  simp only [obsList_toFinsupp]

/-- the filter on weighted lists -/
def filterList [Inv K] (x₀ : X) (rec : Record S) (l : S.Label) : FinDist K X :=
  ⟨(G.fwdList σ r x₀ rec l).entries.map fun p => (p.1, ((G.fwdList σ r x₀ rec l).mass)⁻¹ * p.2)⟩

/-- the law of the landing state after the next action, on weighted lists -/
def landAfterList (x : X) : FinDist K (Option X) :=
  ((G.nextOwnList σ r x).bind fun p => (σ p.1 p.2).bind fun a => (G.land p.1 p.2 a).map some).add
    ⟨[(none, G.endBefore σ r x)]⟩

theorem landAfterList_toFinsupp (x : X) :
    (G.landAfterList σ r x).toFinsupp = G.landAfter σ r x := by
  rw [landAfterList, FinDist.toFinsupp_add, FinDist.toFinsupp_bind, nextOwnList_toFinsupp,
    toFinsupp_single', landAfter]
  simp only [FinDist.toFinsupp_bind, FinDist.toFinsupp_map]

/-- the laws of the landing states on weighted lists -/
def landList (x₀ : X) : ℕ → FinDist K (Option X)
  | 0 => G.landAfterList σ r x₀
  | k + 1 => (landList x₀ k).bind fun ox => ox.elim (FinDist.pure none) (G.landAfterList σ r)

theorem landList_toFinsupp (x₀ : X) : ∀ k, (G.landList σ r x₀ k).toFinsupp = G.landLaw σ r x₀ k
  | 0 => G.landAfterList_toFinsupp σ r x₀
  | k + 1 => by
    rw [landList, landLaw, FinDist.toFinsupp_bind, landList_toFinsupp x₀ k]
    simp only [toFinsupp_elim, landAfterList_toFinsupp]

/-- the laws of the observations on weighted lists -/
def obsAtList (x₀ : X) (k : ℕ) : FinDist K (Option S.Label) :=
  (G.landList σ r x₀ k).bind fun ox => ox.elim (FinDist.pure none) (G.obsList σ r)

theorem obsAtList_toFinsupp (x₀ : X) (k : ℕ) :
    (G.obsAtList σ r x₀ k).toFinsupp = G.obsAt σ r x₀ k := by
  rw [obsAtList, obsAt, FinDist.toFinsupp_bind, landList_toFinsupp]
  simp only [toFinsupp_elim, obsList_toFinsupp]

end Lists

theorem filterList_toFinsupp [Field K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (r : S.M) (x₀ : X) (rec : Record S) (l : S.Label) :
    (G.filterList σ r x₀ rec l).toFinsupp = G.bayesFilter σ r x₀ rec l := by
  rw [filterList, toFinsupp_scale, bayesFilter, belief, ← G.fwdList_toFinsupp,
    FinDist.mass_toFinsupp]

/-- the cost on weighted lists -/
def efeCostList [Ring K] [DecidableEq K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (r : S.M) (lg : K → K) (pref : Option S.Label → K) (β : FinDist K X) (e : S.E) (a : S.A) : K :=
  riskList lg pref (G.predObsList σ r e β a)
    + (G.predLandList e β a).expect fun x' => entList lg (G.obsList σ r x')

/-- **agreement of the cost on lists with the cost on measures** -/
theorem efeCost_list [Ring K] [DecidableEq K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (r : S.M) (lg : K → K) (pref : Option S.Label → K) (β : FinDist K X) (e : S.E) (a : S.A) :
    G.efeCost σ r lg pref β.toFinsupp e a = G.efeCostList σ r lg pref β e a := by
  rw [efeCost, efeCostList, ← predObsList_toFinsupp, ← riskList_eq, ← predLandList_toFinsupp,
    FinDist.expect_toFinsupp]
  simp only [entList_eq, obsList_toFinsupp]

/-- the sophisticated recursion on weighted lists -/
def sophList [Semiring K] [Inv K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (x₀ : X)
    (cost : FinDist K X → S.Label → S.A → V)
    (rule : Record S → S.Label → (S.A → V) → FinDist K S.A) :
    ℕ → Record S → S.Label → S.A → V
  | 0, rec, l, a => cost (G.filterList σ r x₀ rec l) l a
  | n + 1, rec, l, a => cost (G.filterList σ r x₀ rec l) l a +
      (G.predObsList σ r l.1 (G.filterList σ r x₀ rec l) a).expect fun o =>
        match o with
        | none => 0
        | some l' =>
          (rule (rec ++ [(l, a)]) l' (sophList G σ r x₀ cost rule n (rec ++ [(l, a)]) l')).expect
            (sophList G σ r x₀ cost rule n (rec ++ [(l, a)]) l')

/-- **agreement of the recursion on lists with the recursion on measures** -/
theorem soph_eq_list [Field K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (x₀ : X)
    (cost : Meas K X → S.Label → S.A → V) (costL : FinDist K X → S.Label → S.A → V)
    (hc : ∀ d l a, cost d.toFinsupp l a = costL d l a)
    (rule : Record S → S.Label → (S.A → V) → FinDist K S.A) :
    ∀ n rec l a, G.soph σ r x₀ cost rule n rec l a = G.sophList σ r x₀ costL rule n rec l a := by
  intro n
  induction n with
  | zero => intro rec l a; rw [soph, sophList, ← hc, filterList_toFinsupp]
  | succ n ih =>
    intro rec l a
    have ih' : ∀ rec l, G.soph σ r x₀ cost rule n rec l = G.sophList σ r x₀ costL rule n rec l :=
      fun rec l => funext (ih rec l)
    rw [soph, sophList, ← hc, filterList_toFinsupp, ← filterList_toFinsupp,
      ← predObsList_toFinsupp, FinDist.expect_toFinsupp]
    simp only [ih']

/-- the classical EFE on weighted lists -/
def classicalList [Ring K] [DecidableEq K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (r : S.M) (lg : K → K) (pref : Option S.Label → K) (x₀ : X) (T : ℕ) : K :=
  ((List.range T).map fun k => riskList lg pref (G.obsAtList σ r x₀ k)
    + (G.landList σ r x₀ k).expect fun ox => ox.elim 0 fun x => entList lg (G.obsList σ r x)).sum

theorem classicalEFE_list [Ring K] [DecidableEq K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (r : S.M) (lg : K → K) (pref : Option S.Label → K) (x₀ : X)
    (T : ℕ) : G.classicalEFE σ r lg pref x₀ T = G.classicalList σ r lg pref x₀ T := by
  rw [classicalEFE, classicalList]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [riskList_eq, obsAtList_toFinsupp, ← landList_toFinsupp, FinDist.expect_toFinsupp]
  congr 2
  funext ox
  cases ox <;> simp [entList_eq, obsList_toFinsupp]

/-! ### A fixed policy of `r` on the record augmentation (the linear form of `sophFixed`) -/

/-- **a fixed policy of `r` as a state policy of the record augmentation**: `pol` at `r`'s moves,
reading `r`'s record and label; `σ` elsewhere, reading the original state -/
def fixedAug (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)
    (pol : Record S → S.Label → FinDist K S.A) : StatePolicy S.withRecord (X × Record S) K :=
  fun e z => if S.owner e = r then pol z.2 (G.label e z.1) else σ e z.1

/-- the value of `r`'s move with label `l` at the pre-event state `y` and the record `rec`: the
act stage of the linear recursion on the record augmentation for `r`, with the move contribution
`cm`, the factor 1 and the continuation 0 -/
def augActValue [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)
    (pol : Record S → S.Label → FinDist K S.A) (cm : Move S.withRecord (X × Record S) → V)
    (rec : Record S) (l : S.Label) (y : X) : V :=
  let T := Staged.linear (G.withRecord fun i => decide (i = r)) (G.fixedAug σ r pol) cm
    (fun _ => 1) (fun _ => 0)
  T.act (y, rec) l.1 (y, rec) fun a => T.land (y, rec) l.1 (y, rec) a (T.value 0)

/-- **the move contribution of the fixed-policy EFE**: the cost at the filter of the record, at
`r`'s moves; 0 at the others -/
noncomputable def efeMoveCost [Field K] {V : Type} [AddCommMonoid V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (x₀ : X)
    (cost : Meas K X → S.Label → S.A → V) : Move S.withRecord (X × Record S) → V := fun m =>
  if S.owner m.e = r then
    cost (G.bayesFilter σ r x₀ m.y.2 (G.label m.e m.y.1)) (G.label m.e m.y.1) m.a
  else 0

/-- the move contribution on weighted lists -/
def efeMoveCostList [Semiring K] [Inv K] {V : Type} [AddCommMonoid V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (x₀ : X)
    (cost : FinDist K X → S.Label → S.A → V) : Move S.withRecord (X × Record S) → V := fun m =>
  if S.owner m.e = r then
    cost (G.filterList σ r x₀ m.y.2 (G.label m.e m.y.1)) (G.label m.e m.y.1) m.a
  else 0

theorem efeMoveCost_list [Field K] {V : Type} [AddCommMonoid V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (x₀ : X)
    (cost : Meas K X → S.Label → S.A → V) (costL : FinDist K X → S.Label → S.A → V)
    (hc : ∀ d l a, cost d.toFinsupp l a = costL d l a) :
    G.efeMoveCost σ r x₀ cost = G.efeMoveCostList σ r x₀ costL := by
  funext m
  unfold efeMoveCost efeMoveCostList
  split_ifs
  · rw [← hc, filterList_toFinsupp]
  · rfl

end EventGameForm

/-! ### Example over ℚ, by the kernel: two doors (Section 1.3 of the specification) -/

namespace Mind

namespace TwoDoors

open EventGameForm

inductive Mv | nature | r
  deriving DecidableEq

inductive Ev | draw | act1 | sense | act2 | collect
  deriving DecidableEq

/-- actions: chance's and the collecting move's only action, look or rest, open a door -/
inductive Act | go | look | rest | open0 | open1
  deriving DecidableEq

/-- the signature: chance hides the reward and draws the bit; `r` looks or rests, opens a door
and collects -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := Fin 6 × Fin 2
  A := Act
  kind := fun
    | .nature => .chance
    | .r => .player
  owner := fun
    | .draw => .nature
    | .sense => .nature
    | _ => .r
  menu := fun
    | .act1, _ => [.look, .rest]
    | .act2, _ => [.open0, .open1]
    | _, _ => [.go]

/-- states: the door θ with the reward, whether `r` looked, the bit drawn, the door opened, the
phase -/
abbrev St : Type := Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 6

/-- the start state -/
def start : St := (0, 0, 0, 0, 0)

/-- **the game**: the bit is drawn by a chance move after the landing of `r`'s first move: θ
itself after looking, a fair coin after resting; `r` sees the bit, and at the last move whether
it found the reward -/
def game : EventGameForm sig St ℚ where
  info := fun
    | .r, x => (x.2.2.2.2, if x.2.2.2.2 = 3 then x.2.2.1
        else if x.2.2.2.2 = 4 then (if x.2.2.2.1 = x.1 then 1 else 0) else 0)
    | .nature, _ => (0, 0)
  pre x :=
    if x.2.2.2.2 = 0 then (if x = start then ⟨[((.draw, x), 1)]⟩ else ⟨[]⟩)
    else if x.2.2.2.2 = 1 then ⟨[((.act1, x), 1)]⟩
    else if x.2.2.2.2 = 2 then ⟨[((.sense, x), 1)]⟩
    else if x.2.2.2.2 = 3 then ⟨[((.act2, x), 1)]⟩
    else if x.2.2.2.2 = 4 then ⟨[((.collect, x), 1)]⟩ else ⟨[]⟩
  land e x a := match e with
    | .draw => ⟨[((0, 0, 0, 0, 1), 1 / 2), ((1, 0, 0, 0, 1), 1 / 2)]⟩
    | .act1 => ⟨[((x.1, if a = .look then 1 else 0, 0, 0, 2), 1)]⟩
    | .sense => if x.2.1 = 1 then ⟨[((x.1, 1, x.1, 0, 3), 1)]⟩
        else ⟨[((x.1, 0, 0, 0, 3), 1 / 2), ((x.1, 0, 1, 0, 3), 1 / 2)]⟩
    | .act2 => ⟨[((x.1, x.2.1, x.2.2.1, if a = .open1 then 1 else 0, 4), 1)]⟩
    | .collect => ⟨[((x.1, x.2.1, x.2.2.1, x.2.2.2.1, 5), 1)]⟩
  hold _ := WaitLaw.none
  wp _ _ := false
  rank x := 5 - x.2.2.2.2.val

theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- **the preference distribution**: 1/4 on each label showing a bit, `found` and `notFound` on the
labels of the last move, 1 on the end -/
def pref (found notFound : ℚ) : Option sig.Label → ℚ
  | none => 1
  | some (e, b) =>
    if e = .act2 then 1 / 4 else if e = .collect then (if b.2 = 1 then found else notFound) else 1

/-- **the base-2 logarithm as a table** on the powers of 2 from 2⁻¹⁰ to 2¹⁰ (0 elsewhere): every
argument of the logarithm in the example is such a power (decision 7, amendment) -/
def lg2 (q : ℚ) : ℚ :=
  ((List.range 11).filterMap fun (k : ℕ) =>
    if q = (2 : ℚ) ^ k then some (k : ℚ) else if q = 1 / (2 : ℚ) ^ k then some (-(k : ℚ))
    else none).headD 0

/-- `r`'s profiles: the first action, and the door as a function of the bit shown -/
def prof (a₁ : Act) (door : Fin 2 → Act) : Profile sig ℚ := fun e b => match e with
  | .act1 => FinDist.pure a₁
  | .act2 => FinDist.pure (door b.2)
  | _ => FinDist.pure .go

/-- three closed policies: look and open the door shown; rest and open door 0; look and open
door 0 -/
def lookShown : StatePolicy sig St ℚ :=
  game.lift (prof .look fun b => if b = 0 then .open0 else .open1)
def restOpen0 : StatePolicy sig St ℚ := game.lift (prof .rest fun _ => .open0)
def lookOpen0 : StatePolicy sig St ℚ := game.lift (prof .look fun _ => .open0)

/-- `r`'s first label -/
abbrev l₁ : sig.Label := (.act1, (1, 0))

/-- the label showing the bit `b` -/
abbrev l₂ (b : Fin 2) : sig.Label := (.act2, (3, b))

/-- the cost on lists, with the table logarithm -/
def cost (found notFound : ℚ) : FinDist ℚ St → sig.Label → sig.A → ℚ := fun d l a =>
  game.efeCostList lookShown .r lg2 (pref found notFound) d l.1 a

/-- the tie rule "the first of the least" -/
def tie : List Act → FinDist ℚ Act
  | [] => FinDist.zero
  | a :: _ => FinDist.pure a

/-! #### The filter (item 1) -/

/-- auxiliary: the measure of a list with two entries -/
theorem toFinsupp_two {α : Type} (a b : α) (c d : ℚ) :
    (⟨[(a, c), (b, d)]⟩ : FinDist ℚ α).toFinsupp = c • Meas.pure a + d • Meas.pure b := by
  simp [FinDist.toFinsupp, FinDist.expect, Meas.pure]

/-- the filter on lists at the start, by the kernel -/
theorem filterList_start : (game.filterList lookShown .r start [] l₁).entries
    = [((0, 0, 0, 0, 1), 1 / 2), ((1, 0, 0, 0, 1), 1 / 2)] := by
  decide +kernel

/-- the filter on lists after looking -/
theorem filterList_look (b : Fin 2) :
    (game.filterList lookShown .r start [(l₁, .look)] (l₂ b)).entries = [((b, 1, b, 0, 3), 1)] := by
  fin_cases b <;> decide +kernel

/-- the filter on lists after resting -/
theorem filterList_rest (b : Fin 2) :
    (game.filterList lookShown .r start [(l₁, .rest)] (l₂ b)).entries
      = [((0, 0, b, 0, 3), 1 / 2), ((1, 0, b, 0, 3), 1 / 2)] := by
  fin_cases b <;> decide +kernel

/-- **the filter at the start**: the door is unknown -/
theorem filter_start :
    game.bayesFilter lookShown .r start [] l₁
      = (1 / 2 : ℚ) • Meas.pure (0, 0, 0, 0, 1) + (1 / 2 : ℚ) • Meas.pure (1, 0, 0, 0, 1) := by
  rw [← filterList_toFinsupp, show game.filterList lookShown .r start [] l₁
    = ⟨[((0, 0, 0, 0, 1), 1 / 2), ((1, 0, 0, 0, 1), 1 / 2)]⟩ from FinDist.ext filterList_start,
    toFinsupp_two]

/-- **the filter after looking and seeing the bit `b`**: certainty that the reward is behind
door `b` -/
theorem filter_look (b : Fin 2) :
    game.bayesFilter lookShown .r start [(l₁, .look)] (l₂ b) = Meas.pure (b, 1, b, 0, 3) := by
  rw [← filterList_toFinsupp, show game.filterList lookShown .r start [(l₁, .look)] (l₂ b)
    = ⟨[((b, 1, b, 0, 3), 1)]⟩ from FinDist.ext (filterList_look b), toFinsupp_single',
    one_smul]

/-- **the filter after resting**: the bit says nothing about the door -/
theorem filter_rest (b : Fin 2) :
    game.bayesFilter lookShown .r start [(l₁, .rest)] (l₂ b)
      = (1 / 2 : ℚ) • Meas.pure (0, 0, b, 0, 3) + (1 / 2 : ℚ) • Meas.pure (1, 0, b, 0, 3) := by
  rw [← filterList_toFinsupp, show game.filterList lookShown .r start [(l₁, .rest)] (l₂ b)
    = ⟨[((0, 0, b, 0, 3), 1 / 2), ((1, 0, b, 0, 3), 1 / 2)]⟩
    from FinDist.ext (filterList_rest b), toFinsupp_two]

/-- the forward measures of the start and of the first records have non-zero mass -/
theorem fwd_mass_ne_zero :
    Meas.mass (game.fwdMass lookShown .r start [] l₁) ≠ 0
      ∧ ∀ a ∈ [Act.look, .rest], ∀ b : Fin 2,
        Meas.mass (game.fwdMass lookShown .r start [(l₁, a)] (l₂ b)) ≠ 0 := by
  simp only [← game.fwdList_toFinsupp, FinDist.mass_toFinsupp]
  decide +kernel

/-- **`bayesFilter_snoc` at the first record**, an instance -/
theorem filter_snoc (a : Act) (b : Fin 2) :
    game.bayesFilter lookShown .r start [(l₁, a)] (l₂ b)
      = belief (game.beliefUpdate lookShown .r .act1
          (game.bayesFilter lookShown .r start [] l₁) a (l₂ b)) :=
  game.bayesFilter_snoc lookShown .r start [] l₁ a (l₂ b) fwd_mass_ne_zero.1

/-- **`bayesFilter_snoc` at the second record**, an instance -/
theorem filter_snoc₂ (a : Act) (ha : a ∈ [Act.look, .rest]) (b : Fin 2) (d : Act) (l : sig.Label) :
    game.bayesFilter lookShown .r start [(l₁, a), (l₂ b, d)] l
      = belief (game.beliefUpdate lookShown .r .act2
          (game.bayesFilter lookShown .r start [(l₁, a)] (l₂ b)) d l) :=
  game.bayesFilter_snoc lookShown .r start [(l₁, a)] (l₂ b) d l (fwd_mass_ne_zero.2 a ha b)

/-! #### The costs (T3) -/

/-- the cost on measures, with the table logarithm -/
noncomputable def costM (found notFound : ℚ) : Meas ℚ St → sig.Label → sig.A → ℚ :=
  fun β l a => game.efeCost lookShown .r lg2 (pref found notFound) β l.1 a

theorem costM_list (found notFound : ℚ) (d : FinDist ℚ St) (l : sig.Label) (a : sig.A) :
    costM found notFound d.toFinsupp l a = cost found notFound d l a :=
  game.efeCost_list lookShown .r lg2 _ d l.1 a

/-- the cost at the filter is the cost on lists at the filter on lists -/
theorem cost_filter (found notFound : ℚ) (rec : Record sig) (l : sig.Label) (a : sig.A) :
    costM found notFound (game.bayesFilter lookShown .r start rec l) l a
      = cost found notFound (game.filterList lookShown .r start rec l) l a := by
  rw [← filterList_toFinsupp, costM_list]

/-- **the costs**: at the start, looking 1 and resting 2; after looking, the door shown 1 and the
other 5; after resting, either door 2; collecting 0 -/
theorem costs :
    [Act.look, .rest].map (cost (1 / 2) (1 / 32) (game.filterList lookShown .r start [] l₁) l₁)
        = [1, 2]
      ∧ (∀ b : Fin 2, [Act.open0, .open1].map (cost (1 / 2) (1 / 32)
          (game.filterList lookShown .r start [(l₁, .look)] (l₂ b)) (l₂ b))
          = if b = 0 then [1, 5] else [5, 1])
      ∧ (∀ b : Fin 2, [Act.open0, .open1].map (cost (1 / 2) (1 / 32)
          (game.filterList lookShown .r start [(l₁, .rest)] (l₂ b)) (l₂ b)) = [2, 2])
      ∧ ∀ a ∈ [Act.look, .rest], ∀ b : Fin 2, ∀ d ∈ [Act.open0, .open1], ∀ f : Fin 2,
          cost (1 / 2) (1 / 32) (game.filterList lookShown .r start [(l₁, a), (l₂ b, d)]
            (.collect, (4, f))) (.collect, (4, f)) .go = 0 := by
  decide +kernel

/-! #### The sophisticated EFE (T4) -/

/-- `soph` on measures is `soph` on lists, for the example's cost -/
theorem soph_list (rule : Record sig → sig.Label → (sig.A → ℚ) → FinDist ℚ sig.A) (n : ℕ)
    (rec : Record sig) (l : sig.Label) :
    game.soph lookShown .r start (costM (1 / 2) (1 / 32)) rule n rec l
      = game.sophList lookShown .r start (cost (1 / 2) (1 / 32)) rule n rec l :=
  funext (soph_eq_list game lookShown .r start _ _ (costM_list _ _) rule n rec l)

/-- **the sophisticated EFE with the argmin rule** at the start: looking 2, resting 4 -/
theorem soph_start :
    [Act.look, .rest].map (game.soph lookShown .r start (costM (1 / 2) (1 / 32))
      (efeArgmin tie) 2 [] l₁) = [2, 4] := by
  simp only [soph_list]
  decide +kernel

/-- **the argmin rule looks, and then opens the door it is shown** -/
theorem soph_choice :
    (efeArgmin tie [] l₁ (game.soph lookShown .r start (costM (1 / 2) (1 / 32))
        (efeArgmin tie) 2 [] l₁)).entries = [(.look, 1)]
      ∧ ∀ b : Fin 2, (efeArgmin tie [(l₁, .look)] (l₂ b) (game.soph lookShown .r start
        (costM (1 / 2) (1 / 32)) (efeArgmin tie) 1 [(l₁, .look)] (l₂ b))).entries
        = [(if b = 0 then .open0 else .open1, 1)] := by
  simp only [soph_list]
  decide +kernel

/-! #### Classical and sophisticated (T7) -/

/-- **the classical EFE of three closed policies**: "look, open the door shown" 2; "rest, open
door 0" 4; "look, open door 0" 3 -/
theorem classical_three :
    [lookShown, restOpen0, lookOpen0].map (fun σ =>
      game.classicalEFE σ .r lg2 (pref (1 / 2) (1 / 32)) start 3) = [2, 4, 3] := by
  simp only [classicalEFE_list]
  decide +kernel

/-- the fixed policy "look, open door 0" as a rule on records -/
def polFixed : Record sig → sig.Label → FinDist ℚ sig.A := fun _ l =>
  prof .look (fun _ => .open0) l.1 l.2

/-- **`sophFixed` of "look, open door 0" is 4, its classical EFE 3**: the classical EFE is the
smaller -/
theorem sophFixed_four :
    game.sophFixed lookShown .r start (costM (1 / 2) (1 / 32)) polFixed 2 [] l₁ .look = 4
      ∧ game.classicalEFE lookOpen0 .r lg2 (pref (1 / 2) (1 / 32)) start 3
        < game.sophFixed lookShown .r start (costM (1 / 2) (1 / 32)) polFixed 2 [] l₁ .look := by
  simp only [sophFixed, soph_list, classicalEFE_list]
  decide +kernel

/-! #### The linear form of the fixed-policy EFE (T5, the instance of item 4) -/

/-- **the instance of `sophFixed_eq_linear` at the start**: the expectation under the filter of
the linear recursion on the record augmentation, with the cost at the filter at `r`'s moves,
equals the mean of `sophFixed` under the fixed policy; both are 4 (fuel 4: the rank of the start
is 5) -/
theorem sophFixed_eq_linear_start :
    Meas.expect (game.bayesFilter lookShown .r start [] l₁) (game.augActValue lookShown .r
        polFixed (game.efeMoveCost lookShown .r start (costM (1 / 2) (1 / 32))) [] l₁)
      = (polFixed [] l₁).expect
        (game.sophFixed lookShown .r start (costM (1 / 2) (1 / 32)) polFixed 4 [] l₁)
      ∧ (polFixed [] l₁).expect
        (game.sophFixed lookShown .r start (costM (1 / 2) (1 / 32)) polFixed 4 [] l₁) = 4 := by
  rw [game.efeMoveCost_list lookShown .r start _ _ (costM_list _ _), ← filterList_toFinsupp,
    FinDist.expect_toFinsupp]
  simp only [sophFixed, soph_list]
  decide +kernel

/-! #### The risk term against a preference (item 5) -/

/-- the labels "found" and "not found" -/
abbrev lFound : Option sig.Label := some (.collect, (4, 1))
abbrev lNotFound : Option sig.Label := some (.collect, (4, 0))

/-- **certainty of "found" and a fair chance of either both have risk 1** against p̃ = 1/2 on
"found" and 1/8 on "not found" -/
theorem risk_certain_fair :
    riskWith lg2 (pref (1 / 2) (1 / 8)) (FinDist.pure lFound).toFinsupp = 1
      ∧ riskWith lg2 (pref (1 / 2) (1 / 8))
        (⟨[(lFound, 1 / 2), (lNotFound, 1 / 2)]⟩ : FinDist ℚ (Option sig.Label)).toFinsupp = 1 := by
  rw [← riskList_eq, ← riskList_eq]
  decide +kernel

/-! #### The logarithm (T8) -/

/-- the table is the base-2 exponent on the powers of 2 from 2⁻¹⁰ to 2¹⁰ -/
theorem lg2_table : ∀ k : Fin 11, lg2 ((2 : ℚ) ^ (k : ℕ)) = ((k : ℕ) : ℚ)
    ∧ lg2 (1 / (2 : ℚ) ^ (k : ℕ)) = -((k : ℕ) : ℚ) := by
  decide +kernel

/-- **the transfer of the table to `Real.logb 2`** through the cast from ℚ to ℝ -/
theorem lg2_logb (k : ℕ) (hk : k ≤ 10) :
    ((lg2 ((2 : ℚ) ^ k) : ℚ) : ℝ) = Real.logb 2 ((((2 : ℚ) ^ k : ℚ)) : ℝ)
      ∧ ((lg2 (1 / (2 : ℚ) ^ k) : ℚ) : ℝ) = Real.logb 2 (((1 / (2 : ℚ) ^ k : ℚ)) : ℝ) := by
  obtain ⟨h1, h2⟩ := lg2_table ⟨k, by omega⟩
  rw [h1, h2]
  push_cast
  rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  exact ⟨rfl, rfl⟩

end TwoDoors

end Mind

end SafeAgents
