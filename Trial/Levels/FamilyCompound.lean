import Trial.Levels.FamilyConsistent
import SafeAgents.Power.CompoundRec

/-!
# A hierarchy of refinements as a family of models (plan task 6.1)

A hierarchy (`SafeAgents/Power/Compound.lean`) is a tree of models in which a finer model takes over
at the start of a stretch of its parent and hands back at its exits. It is a family in the sense of
`Family.lean`, with two kinds of hand-overs:

* **entering**: at a state at which a child refines the stretch, the description passes to the
  child, with the entry law;
* **leaving**: at an exit of a model that is not the root, it passes to the parent, with the exit
  law. An exit of the root is an exit at which no link is used, and reads the input.

A situation of a hierarchy is a chain of states, the finest first. The *head* of the chain is a
place of the family, and the chain above it is forgotten: at an exit the old state of the parent is
dropped, and the exit law depends on the exit alone. So the head lumps the situations.

* `Hierarchy.passLink`, `Hierarchy.passOn`, `Hierarchy.family`: the links, the rule and the family,
  for any reading of the models.
* `Hierarchy.Above`: the lists that can stand above a state, one entry for each model above; the
  situations of the note are among them (`Hierarchy.above_of_isSit`).
* `Hierarchy.family_wellPosed`: play in the family is finite, so it is well posed.
* `Hierarchy.ReadBy.eq_value`: **every quantity on the situations that is read model by model is
  the value of the family at the head.** The count and the later levels of the metric are such
  quantities (`FamilyCompoundCount.lean`).
-/

namespace SafeAgents.Hierarchy

variable {K V D H A Ar ι : Type} {St : ι → Type}

section Semiring

variable [Semiring K] (Hy : Hierarchy K D H A Ar ι St)

/-! ## The links and the rule -/

open Classical in
/-- **The hand-overs of a hierarchy, model by model**: from an exit of `i` into its parent, with the
exit law; from another state of `i` into the child that refines the stretch that starts there, with
its entry law; no other.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `i`, `j`: the two models
* `x`: the state of `i`

The result is the law of the state of `j`, or `none`. -/
noncomputable def passTo (i j : ι) (x : St i) : Option (Meas K (St j)) :=
  if (Hy.model i).terminal x then
    if e : Hy.parent i = j then some (e ▸ Hy.exit i x) else none
  else (Hy.enter i x).bind fun cμ => if e : cμ.1 = j then some (e ▸ cμ.2) else none

/-- **The links of a hierarchy**: the hand-overs `passTo`; two states correspond if a hand-over can
lead from the one to the other.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `i`, `j`: the two models

The result is the link from `i` to `j`. The exits of the root have a link too; the rule `passOn`
does not use it. -/
noncomputable def passLink (i j : ι) : PartLink K (St i) (St j) where
  same x y := ∃ ε, Hy.passTo i j x = some ε ∧ y ∈ ε.support
  hand := Hy.passTo i j

open Classical in
/-- **The rule of a hierarchy**: every exit but those of the root is handed over to the parent, and
every start of a refined stretch to the child. So the finest model that applies is in use.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy

The result is a rule in the sense of `PassRule`. -/
noncomputable def passOn : PassRule ι St := fun p =>
  if (Hy.model p.1).terminal p.2 then if p.1 = Hy.root then none else some (Hy.parent p.1)
  else (Hy.enter p.1 p.2).map Sigma.fst

/-- **The family of a hierarchy**, for a reading of its models.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `V`: the values (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `G`: what is read from each model: exits, payments and weights of the moves

The result is a `ModelFamily` with the links `passLink`. -/
noncomputable def family (G : (i : ι) → PartModel K V (St i)) : ModelFamily K V ι St where
  model := G
  link := Hy.passLink

/-! ## The chains above a state -/

/-- **The lists that can stand above a state of a model**: one entry for each model on the way to
the root. Which states the entries are does not matter.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* the last two arguments: the model and the list

The result is a proposition. -/
def Above : ι → Sit ι St → Prop
  | i, [] => i = Hy.root
  | i, _ :: up => i ≠ Hy.root ∧ Above (Hy.parent i) up

variable {Hy}

/-- the chain above the finest state of a situation is such a list.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Semiring K]`: as in `Hierarchy` (implicit)
* `Hy`, `ht`: the hierarchy, with the laws of a tree
* `up`, `ix`: the chain above, and the finest state

The result is that `Hy.Above ix.1 up` holds if the chain is a situation. -/
theorem above_of_isSit (ht : Hy.IsTree) :
    ∀ (up : Sit ι St) (ix : Σ i, St i), Hy.IsSit (ix :: up) → Hy.Above ix.1 up
  | [], _, hs => hs
  | jy :: up, ix, hs => by
    obtain ⟨⟨μ, hμ⟩, hs'⟩ := hs
    obtain ⟨hp, hr⟩ := ht.enter_child _ _ _ hμ
    exact ⟨hr, by
      show Hy.Above (Hy.parent ix.1) up
      rw [show Hy.parent ix.1 = jy.1 from hp]
      exact above_of_isSit ht up jy hs'⟩

/-- above every state there is such a list.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Semiring K]`, `Hy`, `ht`: as in `above_of_isSit`
* `z`: any place, for the entries
* `i`: the model

The result is a list with `Hy.Above i up`. -/
theorem exists_above (ht : Hy.IsTree) (z : Σ i, St i) (i : ι) : ∃ up, Hy.Above i up := by
  induction hn : Hy.depth i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    by_cases hi : i = Hy.root
    · exact ⟨[], hi⟩
    · obtain ⟨up, hup⟩ := ih _ (hn ▸ ht.depth_lt i hi) (Hy.parent i) rfl
      exact ⟨z :: up, hi, hup⟩

omit Hy in
/-- a law on the states of one model, put on chains with one list above, in two steps.

* `K`, `ι`, `St`, `[Semiring K]`: as in `Hierarchy` (implicit)
* `j`: the model (implicit)
* `up`: the list above
* `ε`: the law

The result is that the law on the chains comes from the law on the places. -/
theorem map_cons (up : Sit ι St) {j : ι} (ε : Meas K (St j)) :
    Meas.map (fun x => (⟨j, x⟩ : Σ i, St i) :: up) ε =
      Meas.map (fun q : Place ι St => (q :: up : Sit ι St)) (Meas.map (Sigma.mk j) ε) :=
  Finsupp.mapDomain_comp (f := Sigma.mk j) (g := fun q : Place ι St => (q :: up : Sit ι St))

omit Hy in
/-- a place that a law charges is charged with the list above it too.

* `K`, `ι`, `St`, `[Semiring K]`: as in `Hierarchy` (implicit)
* `up`: the list above
* `ν`, `q`, `hq`: the law on the places and a place that it charges

The result is that the law on the chains charges `q :: up`. -/
theorem cons_mem_support (up : Sit ι St) {ν : Meas K (Place ι St)} {q : Place ι St}
    (hq : q ∈ ν.support) :
    (q :: up : Sit ι St) ∈ (Meas.map (fun q : Place ι St => (q :: up : Sit ι St)) ν).support := by
  have hinj : Function.Injective fun q : Place ι St => (q :: up : Sit ι St) :=
    fun a b hab => (List.cons.inj hab).1
  refine Finsupp.mem_support_iff.2 ?_
  show Finsupp.mapDomain (fun q : Place ι St => (q :: up : Sit ι St)) ν (q :: up) ≠ 0
  rw [Finsupp.mapDomain_apply_of_injective hinj]
  exact Finsupp.mem_support_iff.1 hq

variable (G : (i : ι) → PartModel K V (St i))

/-- **One hand-over on the situations is one hand-over of the family at the head**: both are absent,
or the law on the chains is the law on the places with one and the same list above.

* `K`, `V`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Semiring K]`, `Hy`, `ht`: as in `above_of_isSit`
* `G`: the reading of the models
* `p`: the place, the finest model and its state
* `up`, `hu`: a list that can stand above it

The result is the disjunction of the two cases. -/
theorem hand_lift (ht : Hy.IsTree) (p : Place ι St) {up : Sit ι St} (hu : Hy.Above p.1 up) :
    (Hy.hand (p :: up) = none ∧ (Hy.family G).handAt Hy.passOn p = none) ∨
      ∃ (up' : Sit ι St) (ν : Meas K (Place ι St)),
        Hy.hand (p :: up) = some (Meas.map (fun q => q :: up') ν) ∧
        (Hy.family G).handAt Hy.passOn p = some ν ∧ ∀ q ∈ ν.support, Hy.Above q.1 up' := by
  classical
  obtain ⟨i, x⟩ := p
  have hsupp : ∀ (j : ι) (ε : Meas K (St j)), ∀ q ∈ (Meas.map (Sigma.mk j) ε).support,
      q.1 = j := fun j ε q hq => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
    rfl
  cases hx : (Hy.model i).terminal x with
  | true =>
    cases up with
    | nil =>
      have hi : i = Hy.root := hu
      exact Or.inl ⟨by simp [hand_cons, hx, exitStep],
        (Hy.family G).handAt_none (by simp [passOn, hx, hi])⟩
    | cons jy up =>
      obtain ⟨hi, hup⟩ := hu
      refine Or.inr ⟨up, Meas.map (Sigma.mk (Hy.parent i)) (Hy.exit i x), ?_, ?_, fun q hq => ?_⟩
      · have h1 : Hy.hand ((⟨i, x⟩ : Σ i, St i) :: jy :: up) = some (Meas.map
            (fun x' => (⟨Hy.parent i, x'⟩ : Σ i, St i) :: up) (Hy.exit i x)) := by
          simp [hand_cons, hx, exitStep]
        exact h1.trans (congrArg some (map_cons up _))
      · exact (Hy.family G).handAt_eq (j := Hy.parent i)
          (by simp [passOn, hx, hi])
          (by simp [family, passLink, passTo, hx])
      · rw [hsupp _ _ q hq]; exact hup
  | false =>
    cases he : Hy.enter i x with
    | none =>
      exact Or.inl ⟨by simp [hand_cons, hx, enterStep, he],
        (Hy.family G).handAt_none (by simp [passOn, hx, he])⟩
    | some cμ =>
      obtain ⟨c, μ⟩ := cμ
      obtain ⟨hp, hr⟩ := ht.enter_child _ _ _ he
      refine Or.inr ⟨⟨i, x⟩ :: up, Meas.map (Sigma.mk c) μ, ?_, ?_, fun q hq => ?_⟩
      · have h1 : Hy.hand ((⟨i, x⟩ : Σ i, St i) :: up) = some (Meas.map
            (fun z => (⟨c, z⟩ : Σ i, St i) :: ⟨i, x⟩ :: up) μ) := by
          simp [hand_cons, hx, enterStep, he]
        exact h1.trans (congrArg some (map_cons _ μ))
      · exact (Hy.family G).handAt_eq (j := c) (by simp [passOn, hx, he])
          (by simp [family, passLink, passTo, hx, he])
      · rw [hsupp _ _ q hq]
        exact ⟨hr, by rw [show Hy.parent c = i from hp]; exact hu⟩

/-! ## Finite play -/

variable (Hy)

/-- **The moves of a reading lower the rank of the hierarchy**, at every chain that is not handed
over. For the count this follows from `Hierarchy.WayLaw`, for the later levels from
`Hierarchy.FlowLaw`.

* `K`, `V`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Semiring K]`: as in `family` (implicit)
* `Hy`, `G`: the hierarchy and the reading of its models

The result is a proposition. -/
def MovesLower : Prop :=
  ∀ (i : ι) (x : St i) (up : Sit ι St), Hy.hand ((⟨i, x⟩ : Σ i, St i) :: up) = none →
    (Hy.model i).terminal x = false → ∀ y ∈ ((G i).kern x).support,
      Hy.rank ((⟨i, y⟩ : Σ i, St i) :: up) < Hy.rank ((⟨i, x⟩ : Σ i, St i) :: up)

variable {Hy G}

/-- one step of the family lifts to one step on the situations, which lowers the rank there.

* `K`, `V`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Semiring K]`, `Hy`, `ht`: as in `hand_lift`
* `hh`: hand-overs lower the rank
* `G`, `he`, `hG`: the reading, whose exits are the terminal states, and whose moves lower the rank
* `p`, `q`, `hq`: a place and a place that one step of the joined system charges
* `up`, `hu`: a list that can stand above `p`

The result is a list above `q` with which the rank is lower. -/
theorem step_lift (ht : Hy.IsTree) (hh : Hy.HandLaw)
    (he : ∀ i x, (G i).exit x = (Hy.model i).terminal x) (hG : Hy.MovesLower G)
    {p q : Place ι St} (hq : q ∈ ((Hy.family G).joinKern Hy.passOn p).support) {up : Sit ι St}
    (hu : Hy.Above p.1 up) :
    ∃ up', Hy.Above q.1 up' ∧ Hy.rank (q :: up') < Hy.rank (p :: up) := by
  classical
  rcases hand_lift G ht p hu with ⟨h1, h2⟩ | ⟨up', ν, h1, h2, h3⟩
  · cases hx : (Hy.model p.1).terminal p.2 with
    | true =>
      rw [(Hy.family G).joinKern_stop h2 ((he p.1 p.2).trans hx)] at hq
      simp at hq
    | false =>
      rw [(Hy.family G).joinKern_move h2 ((he p.1 p.2).trans hx)] at hq
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
      exact ⟨up, hu, hG p.1 p.2 up h1 hx y hy⟩
  · rw [(Hy.family G).joinKern_hand h2] at hq
    exact ⟨up', h3 q hq, hh _ _ h1 _ (cons_mem_support up' hq)⟩

/-- **Play in the family of a hierarchy is finite.**

* `K`, `V`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Semiring K]`, `Hy`, `ht`, `hh`, `G`, `he`, `hG`: as in
  `step_lift`

The result is a rank on the places that every move and every hand-over lowers: the least rank of the
hierarchy over the chains with the place at the head. -/
theorem family_rank (ht : Hy.IsTree) (hh : Hy.HandLaw)
    (he : ∀ i x, (G i).exit x = (Hy.model i).terminal x) (hG : Hy.MovesLower G) :
    ∃ rk : Place ι St → ℕ, RankDecreasing rk ((Hy.family G).joinKern Hy.passOn) := by
  classical
  let R : Place ι St → Set ℕ := fun p => {n | ∃ up, Hy.Above p.1 up ∧ Hy.rank (p :: up) = n}
  have hR : ∀ p, (R p).Nonempty := fun p =>
    let ⟨up, hu⟩ := exists_above ht p p.1
    ⟨_, up, hu, rfl⟩
  refine ⟨fun p => sInf (R p), fun p q hq => ?_⟩
  obtain ⟨up, hu, hn⟩ := Nat.sInf_mem (hR p)
  obtain ⟨up', hu', hlt⟩ := step_lift ht hh he hG hq hu
  exact lt_of_le_of_lt (Nat.sInf_le ⟨up', hu', rfl⟩) (hlt.trans_eq hn)

end Semiring

/-! ## Quantities on the situations -/

section Value

variable [Semiring K] [AddCommGroup V] [Module K V] (Hy : Hierarchy K D H A Ar ι St)
  (G : (i : ι) → PartModel K V (St i))

/-- **A quantity on the situations that is read model by model**: at a hand-over it is the mean of
the quantity after it; at the edge it is the input; elsewhere it is the payment of the finest model
at its state plus the expectation over the moves of the finest model, with the same chain above.

* `K`, `V`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `family` (implicit)
* `[Semiring K]`, `[AddCommGroup V]`, `[Module K V]`: the values form a module over the scalars
* `Hy`, `G`: the hierarchy and the reading of its models
* `b`: the input at the edge
* `w`: the quantity

The result is a proposition, the conjunction of the fields. -/
structure ReadBy (b w : Sit ι St → V) : Prop where
  /-- a hand-over averages the quantity -/
  hand : ∀ (p : Place ι St) (up : Sit ι St) (μ : Meas K (Sit ι St)), Hy.Above p.1 up →
    Hy.hand (p :: up) = some μ → w (p :: up) = Meas.expect μ w
  /-- at the edge the quantity is the input -/
  edge : ∀ p : Place ι St, Hy.hand [p] = none → (Hy.model p.1).terminal p.2 = true → w [p] = b [p]
  /-- at every other settled chain the quantity is the payment plus the mean after the move -/
  move : ∀ (i : ι) (x : St i) (up : Sit ι St), Hy.Above i up →
    Hy.hand ((⟨i, x⟩ : Σ i, St i) :: up) = none → (Hy.model i).terminal x = false →
      w ((⟨i, x⟩ : Σ i, St i) :: up) =
        (G i).pay x + Meas.expect ((G i).kern x) fun y => w ((⟨i, y⟩ : Σ i, St i) :: up)

variable {Hy G}

/-- **The family of a hierarchy is well posed.**

* `K`, `V`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Semiring K]`, `[AddCommGroup V]`, `[Module K V]`: as
  in `ReadBy` (implicit)
* `Hy`, `ht`, `hh`, `G`, `he`, `hG`: as in `step_lift`

The result is that the joined system has exactly one solution, for all constants. -/
theorem family_wellPosed (ht : Hy.IsTree) (hh : Hy.HandLaw)
    (he : ∀ i x, (G i).exit x = (Hy.model i).terminal x) (hG : Hy.MovesLower G) :
    WellPosed V ((Hy.family G).joinKern Hy.passOn) :=
  let ⟨_, hr⟩ := family_rank ht hh he hG
  wellPosed_of_rank hr

/-- **Every quantity on the situations that is read model by model is the value of the family at the
head of the chain.** The states of the coarser models on the chain do not enter.

* `K`, `V`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Semiring K]`, `[AddCommGroup V]`, `[Module K V]`: as
  in `ReadBy` (implicit)
* `Hy`, `ht`, `hh`, `G`, `he`, `hG`: as in `step_lift`
* `b`, `w`, `hw`: the input at the edge and the quantity
* `p`: the place, the finest model and its state
* `up`, `hu`: a list that can stand above it

The result is `w (p :: up) = value p`, with the inputs `b [p]`. -/
theorem ReadBy.eq_value (ht : Hy.IsTree) (hh : Hy.HandLaw)
    (he : ∀ i x, (G i).exit x = (Hy.model i).terminal x) (hG : Hy.MovesLower G)
    {b w : Sit ι St → V} (hw : Hy.ReadBy G b w) (p : Place ι St) {up : Sit ι St}
    (hu : Hy.Above p.1 up) :
    w (p :: up) = (Hy.family G).value Hy.passOn (fun p => b [p]) p := by
  classical
  have hv := ModelFamily.value_isValue (family_wellPosed (V := V) ht hh he hG) fun p => b [p]
  induction hn : Hy.rank (p :: up) using Nat.strong_induction_on generalizing p up with
  | _ n ih =>
    rcases hand_lift G ht p hu with ⟨h1, h2⟩ | ⟨up', ν, h1, h2, h3⟩
    · cases hx : (Hy.model p.1).terminal p.2 with
      | true =>
        cases up with
        | nil =>
          rw [hw.edge p h1 hx]
          exact (hv.stop p h2 ((he p.1 p.2).trans hx)).symm
        | cons jy up => simp [hand_cons, hx, exitStep] at h1
      | false =>
        rw [hw.move p.1 p.2 up hu h1 hx, hv.move p h2 ((he p.1 p.2).trans hx)]
        exact congrArg ((G p.1).pay p.2 + ·) (Meas.expect_congr fun y hy =>
          ih _ (hn ▸ hG p.1 p.2 up h1 hx y hy) ⟨p.1, y⟩ hu rfl)
    · rw [hw.hand p up _ hu h1, hv.hand p ν h2, Meas.expect_map]
      exact Meas.expect_congr fun q hq =>
        ih _ (hn ▸ hh _ _ h1 _ (cons_mem_support up' hq)) q (h3 q hq) rfl

end Value

end SafeAgents.Hierarchy
