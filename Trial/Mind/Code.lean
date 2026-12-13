import Trial.Mind.Belief

/-!
# Trial: model codes (plan task 2.6)

The specification is `notes/mind.md`, Sections 1.2 and 3.  Nothing here changes the core or
another trial file.

* **The code and its meaning** (L6).  `CodeSpec` (one signature and one state type for all
  codes) and `CodeSpec.Bundled` (a `FinModel` per code, in `Type 1`); two universe checks.
* **Where the code lives** (L2).  `Learner`, `withCode`, `withCode_codeOf`; `reachableCodes`,
  `mem_reachableCodes`.
* **Counts.**  `Counts`, `Counts.learn`; `predictive`, `predictive_isProb`; `urnSpec`; the model
  given ϑ with independent readings (`iidWorld`) and `gridFilter`, `gridFilter_isBayes`
  (through `bayesStep_iid`), and a kernel check of it.
* **Codes of codes** (HX-4).  `Refers`, `RefersBelow`, `evalInner`, `evalInner_eq`,
  `refers_irrefl_of_wf`; `refers_of_start`; `SelfModel`; the reference of `urnSpec` to itself.

A learning update is a parameter, as the updating rule of `Trial/Mind/Belief.lean` is: a
`Learner` with a meaning of its codes is a `Filter` (`Learner.withMeaning`), to which the
candidate axioms of that file apply through `Filter.Implements` and `Filter.IsBayes`.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω Mem C Θ Y : Type}

/-! ### The code and its meaning -/

/-- **a meaning map** for a type `C` of codes: one signature and one state type for all codes -/
structure CodeSpec (C : Type) (S : GameSig) (X K D : Type) where
  /-- the meaning of a code -/
  mean : C → EventGameForm S X K D

/-- a signature, a state type and a form in one record -/
structure FinModel (K : Type) (D : Type := WaitLaw K) : Type 1 where
  /-- the signature -/
  S : GameSig
  /-- the state type -/
  X : Type
  /-- the form -/
  G : EventGameForm S X K D

/-- **a meaning map with a signature and a state type per code** -/
structure CodeSpec.Bundled (C K : Type) (D : Type := WaitLaw K) : Type 1 where
  /-- the meaning of a code -/
  mean : C → FinModel K D

/-- a state type that holds a code of a bundled meaning map stays in `Type` -/
example (C K : Type) (_cs : CodeSpec.Bundled C K) (X : Type) : Type := X × C

/-- a meaning map whose inner states hold codes stays in `Type` -/
example (C : Type) (S : GameSig) (X K D : Type) : Type := CodeSpec C S (X × C) K D

/-! ### Where the code lives -/

/-- **a learning update** of codes by readings -/
structure Learner (Ω C : Type) where
  /-- the code after a reading -/
  learn : C → Ω → C

/-- a learner whose codes have a meaning: a filter -/
def Learner.withMeaning (L : Learner Ω C) (bel : C → FinDist K Y) : Filter Ω C K Y :=
  ⟨bel, L.learn⟩

/-- **the form with a memory and a code**: `withMind` with the memory `Mem × C` -/
def withCode (G : EventGameForm S X K D) (see : Sensor S X Ω) (upd : Mem → Ω → Mem)
    (L : Learner Ω C) : EventGameForm S (X × (Mem × C)) K D :=
  withMind G see fun μc ω => (upd μc.1 ω, L.learn μc.2 ω)

/-- the code component is a memory with the learning update -/
theorem withCode_codeOf [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) (L : Learner Ω C) :
    MemoryOf (withCode G see upd L) (see.comap Prod.fst) (fun z => z.2.2) L.learn := by
  intro m hm
  obtain ⟨h1, h2⟩ := withMind_memoryOf G see _ m hm
  exact ⟨congrArg Prod.snd h1, by show m.dst.2.2 = _; rw [h2]⟩

/-- the memory component is a memory with its update -/
theorem withCode_memOf [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) (L : Learner Ω C) :
    MemoryOf (withCode G see upd L) (see.comap Prod.fst) (fun z => z.2.1) upd := by
  intro m hm
  obtain ⟨h1, h2⟩ := withMind_memoryOf G see _ m hm
  exact ⟨congrArg Prod.fst h1, by show m.dst.2.1 = _; rw [h2]⟩

/-- **the reachable codes**: a finite list, for every learning update -/
def reachableCodes [Zero K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K D) (x₀ : X)
    (codeOf : X → C) : List C :=
  (G.reachableStates x₀).map codeOf

theorem mem_reachableCodes [Zero K] [DecidableEq K] [DecidableEq X]
    {G : EventGameForm S X K D} (hG : G.RankLaw) (x₀ : X) (codeOf : X → C) (y : X)
    (hy : Relation.ReflTransGen G.Succ x₀ y) : codeOf y ∈ reachableCodes G x₀ codeOf :=
  List.mem_map.2 ⟨y, (mem_reachableStates hG x₀ y).2 hy, rfl⟩

/-! ### Counts -/

/-- **counts**: the multiset of the readings so far -/
abbrev Counts (Ω : Type) : Type := Multiset Ω

/-- the learning update of counts: add the reading -/
def Counts.learn : Learner Ω (Counts Ω) := ⟨fun c ω => ω ::ₘ c⟩

/-- **the predictive law of a count**: the weight (α ω + count ω) / (Σ α + |c|) at every listed
reading -/
def predictive [DivisionRing K] [DecidableEq Ω] (obs : List Ω) (α : Ω → ℕ) (c : Counts Ω) :
    FinDist K Ω :=
  FinDist.ofFn obs fun ω =>
    ((α ω + c.count ω : ℕ) : K) / (((obs.map α).sum + Multiset.card c : ℕ) : K)

example : (predictive (K := ℚ) [true, false] (fun _ => 1)
    ({true, true, false} : Counts Bool)).entries = [(true, 3 / 5), (false, 2 / 5)] := by
  decide +kernel

/-- **the predictive law is a probability** where Σ α + |c| is not 0, the listed readings have
no repetitions, and every counted reading is listed -/
theorem predictive_isProb [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq Ω]
    (obs : List Ω) (α : Ω → ℕ) (c : Counts Ω) (hobs : obs.Nodup) (hc : ∀ ω ∈ c, ω ∈ obs)
    (hne : (((obs.map α).sum + Multiset.card c : ℕ) : K) ≠ 0) :
    (predictive obs α c : FinDist K Ω).IsProb := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hp
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hcount : (obs.map fun ω => c.count ω).sum = Multiset.card c := by
      rw [← List.sum_toFinset _ hobs]
      exact Multiset.sum_count_eq_card fun a ha => List.mem_toFinset.2 (hc a ha)
    have hsum : (obs.map fun ω => α ω + c.count ω).sum = (obs.map α).sum + Multiset.card c := by
      rw [List.sum_map_add, hcount]
    have hcast : (obs.map fun ω => ((α ω + c.count ω : ℕ) : K)).sum
        = (((obs.map fun ω => α ω + c.count ω).sum : ℕ) : K) := by
      rw [Nat.cast_list_sum, List.map_map]; rfl
    simp only [predictive, FinDist.ofFn, FinDist.mass, List.map_map, Function.comp_def,
      div_eq_mul_inv]
    rw [List.sum_map_mul_right, hcast, hsum, mul_inv_cancel₀ hne]

/-! ### Independent readings given a hypothesis -/

/-- chance owns every event type; the readings are the event types; one information state, one
action -/
@[reducible] def iidSig (Ω : Type) [DecidableEq Ω] : GameSig where
  M := Unit
  E := Ω
  B := Unit
  A := Unit
  kind := fun _ => .chance
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- **the model given ϑ**: states (ϑ, readings left); every reading is drawn by chance with the
weights `lik ϑ` on the listed readings -/
def iidWorld [Semiring K] [DecidableEq Ω] (obs : List Ω) (lik : Θ → Ω → K) :
    EventGameForm (iidSig Ω) (Θ × ℕ) K where
  info := fun _ _ => ()
  pre := fun
    | (θ, k + 1) => ⟨obs.map fun ω => ((ω, (θ, k + 1)), lik θ ω)⟩
    | (_, 0) => ⟨[]⟩
  land := fun _ y _ =>
    match y with
    | (θ, k + 1) => FinDist.pure (θ, k)
    | (_, 0) => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun y => y.2

/-- the sensor: the event type -/
def iidSees [DecidableEq Ω] : Sensor (iidSig Ω) (Θ × ℕ) Ω := fun e _ _ _ => e

/-- the policy: the one action -/
def iidChance [Semiring K] [DecidableEq Ω] {X : Type} : StatePolicy (iidSig Ω) X K :=
  fun _ _ => FinDist.pure ()

/-- the likelihood of a count under ϑ -/
def countLik [CommMonoid K] (lik : Θ → Ω → K) (θ : Θ) (c : Counts Ω) : K := (c.map (lik θ)).prod

/-- **counts as the memory of a filter** for a finite list of hypotheses with prior weights `w`:
the meaning of a count is the prior reweighted by the likelihood of the count, on the states with
n − |c| readings left -/
def gridFilter [Field K] (hyps : List Θ) (w : Θ → K) (lik : Θ → Ω → K) (n : ℕ) :
    Filter Ω (Counts Ω) K (Θ × ℕ) :=
  Counts.learn.withMeaning fun c =>
    normalise ⟨hyps.map fun θ => ((θ, n - Multiset.card c), w θ * countLik lik θ c)⟩

theorem toFinsupp_flatMap {α β : Type} [Semiring K] (l : List β) (f : β → List (α × K)) :
    (⟨l.flatMap f⟩ : FinDist K α).toFinsupp
      = (l.map fun b => (⟨f b⟩ : FinDist K α).toFinsupp).sum := by
  induction l with
  | nil => simp [FinDist.toFinsupp, FinDist.expect]
  | cons b l ih =>
    rw [List.flatMap_cons, show (⟨f b ++ l.flatMap f⟩ : FinDist K α)
      = FinDist.add ⟨f b⟩ ⟨l.flatMap f⟩ from rfl, FinDist.toFinsupp_add, ih, List.map_cons,
      List.sum_cons]

theorem toFinsupp_single {α : Type} [Semiring K] (a : α) (v : K) :
    (⟨[(a, v)]⟩ : FinDist K α).toFinsupp = Finsupp.single a v := by
  simp [FinDist.toFinsupp, FinDist.expect]

theorem toFinsupp_nil {α : Type} [Semiring K] : (⟨[]⟩ : FinDist K α).toFinsupp = 0 := by
  simp [FinDist.toFinsupp, FinDist.expect]

theorem toFinsupp_mapList {α β : Type} [Semiring K] (l : List β) (g : β → α × K) :
    (⟨l.map g⟩ : FinDist K α).toFinsupp
      = (l.map fun b => Finsupp.single (g b).1 (g b).2).sum := by
  induction l with
  | nil => exact toFinsupp_nil
  | cons b l ih =>
    rw [List.map_cons, show (⟨g b :: l.map g⟩ : FinDist K α) = FinDist.add ⟨[g b]⟩ ⟨l.map g⟩
      from rfl, FinDist.toFinsupp_add, ih, toFinsupp_single, List.map_cons, List.sum_cons]

theorem sum_map_ite_eq {α β : Type} [AddCommMonoid β] [DecidableEq α] (l : List α) (a : α) (v : β) :
    (l.map fun x => if x = a then v else 0).sum = l.count a • v := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : x = a
    · subst h; simp [add_smul, add_comm]
    · simp [h]

/-- one step of `bayes` on the model given ϑ, from a reweighted prior with `n − |c|` readings
left: the count gains the reading, scaled by its number of occurrences in the list -/
theorem bayesStep_iid [Field K] [DecidableEq Ω] (hyps : List Θ) (w : Θ → K) (lik : Θ → Ω → K)
    (n : ℕ) (obs : List Ω) (c : Counts Ω) (ω : Ω) :
    (bayesStep (iidWorld obs lik) iidChance iidSees
      (⟨hyps.map fun θ => ((θ, n - Multiset.card c), w θ * countLik lik θ c)⟩ :
        FinDist K (Θ × ℕ)) ω).toFinsupp
    = (if Multiset.card c < n then (obs.count ω : K) else 0) •
      (⟨hyps.map fun θ => ((θ, n - Multiset.card (ω ::ₘ c)), w θ * countLik lik θ (ω ::ₘ c))⟩ :
        FinDist K (Θ × ℕ)).toFinsupp := by
  by_cases hc : Multiset.card c < n
  · obtain ⟨k, hk⟩ : ∃ k, n - Multiset.card c = k + 1 := ⟨n - Multiset.card c - 1, by omega⟩
    have hk' : n - Multiset.card (ω ::ₘ c) = k := by rw [Multiset.card_cons]; omega
    simp only [bayesStep, FinDist.bind, FinDist.filter, FinDist.map, moveLaw, iidWorld, hk, hk',
      List.flatMap_map, List.filter_flatMap, List.map_flatMap, List.filter_map, List.map_map,
      Function.comp_def, iidChance, FinDist.pure, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Sensor.ofMove, iidSees, hc, ↓reduceIte]
    rw [toFinsupp_flatMap, toFinsupp_mapList, List.smul_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro θ _
    rw [toFinsupp_flatMap, List.map_congr_left (g := fun a =>
      if a = ω then Finsupp.single (θ, k) (w θ * countLik lik θ c * lik θ ω) else 0),
      sum_map_ite_eq]
    · rw [Function.comp_apply, ← Nat.cast_smul_eq_nsmul K, Finsupp.smul_single,
        Finsupp.smul_single]
      congr 1
      simp only [countLik, Multiset.map_cons, Multiset.prod_cons, smul_eq_mul]
      ring
    · intro a _
      by_cases h : a = ω
      · subst h
        simp [toFinsupp_single]
      · simp [h, toFinsupp_nil]
  · have hk : n - Multiset.card c = 0 := by omega
    simp only [bayesStep, FinDist.bind, FinDist.filter, FinDist.map, moveLaw, iidWorld, hk,
      List.flatMap_map, List.filter_flatMap, List.map_flatMap, List.map_map,
      Function.comp_def, iidChance, FinDist.pure, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Sensor.ofMove, iidSees, hc, ↓reduceIte, zero_smul]
    rw [toFinsupp_flatMap]
    simp [toFinsupp_nil]
theorem toFinsupp_reweight_const [CommSemiring K] {α : Type} (d : FinDist K α) (c : K) :
    (d.reweight fun _ => c).toFinsupp = c • d.toFinsupp := by
  classical
  ext x
  rw [FinDist.toFinsupp_apply, FD.weight_reweight_const, Finsupp.smul_apply,
    FinDist.toFinsupp_apply, smul_eq_mul, mul_comm]

/-- a normalisation is a posterior of every multiple -/
theorem isPosteriorOf_normalise_smul [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : Type} {d : FinDist K α} (hd : d.NonNeg) (s : K) :
    IsPosteriorOf (normalise d).toFinsupp (s • d.toFinsupp) := by
  intro x
  by_cases hm : d.mass = 0
  · rw [toFinsupp_eq_zero_of_mass_zero hd hm]
    simp [Meas.mass]
  · rw [normalise_toFinsupp, mass_smul, FinDist.mass_toFinsupp, Finsupp.smul_apply,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp

/-- **the counts are `IsBayes`** for the model given ϑ (the model after the root; the root
gives the start belief, `fwd_withRoot`) -/
theorem gridFilter_isBayes [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq Ω]
    (hyps : List Θ) (w : Θ → K) (lik : Θ → Ω → K) (n : ℕ) (obs : List Ω) (hw : ∀ θ, 0 ≤ w θ)
    (hlik : ∀ θ ω, 0 ≤ lik θ ω) :
    (gridFilter hyps w lik n).IsBayes (iidWorld obs lik) iidChance iidSees := by
  intro c ω
  have hnn : ∀ c' : Counts Ω, (⟨hyps.map fun θ => ((θ, n - Multiset.card c'),
      w θ * countLik lik θ c')⟩ : FinDist K (Θ × ℕ)).NonNeg := by
    intro c' p hp
    obtain ⟨θ, -, rfl⟩ := List.mem_map.1 hp
    exact mul_nonneg (hw θ) (Multiset.prod_nonneg fun a ha => by
      obtain ⟨ω', -, rfl⟩ := Multiset.mem_map.1 ha
      exact hlik θ ω')
  show IsPosteriorOf (normalise ⟨hyps.map fun θ => ((θ, n - Multiset.card (ω ::ₘ c)),
      w θ * countLik lik θ (ω ::ₘ c))⟩).toFinsupp (bayesStep (iidWorld obs lik) iidChance iidSees
      (normalise ⟨hyps.map fun θ => ((θ, n - Multiset.card c), w θ * countLik lik θ c)⟩)
      ω).toFinsupp
  simp only [normalise]
  rw [bayesStep_reweight_const, toFinsupp_reweight_const (bayesStep _ _ _ _ ω), bayesStep_iid,
    smul_smul]
  exact isPosteriorOf_normalise_smul (hnn _) _

/-- a check of `gridFilter_isBayes` by the kernel: three hypotheses, three readings, n = 2, at
every count of at most three readings -/
example : let obs := [0, 1, 2]
    let lik : Fin 3 → Fin 3 → ℚ := fun θ ω => if θ = ω then 1 / 2 else 1 / 4
    let F := gridFilter [0, 1, 2] (fun θ => if θ = 0 then 1 / 2 else 1 / 4) lik 2
    let cs : List (Counts (Fin 3)) := [0, {0}, {1}, {2}, {0, 0}, {0, 1}, {1, 2}, {2, 2},
      {0, 1, 2}, {0, 0, 1}]
    (cs.all fun c => obs.all fun ω =>
      isPosteriorOfB (F.bel (F.upd c ω)) (bayesStep (iidWorld obs lik) iidChance iidSees
        (F.bel c) ω)) = true := by
  decide +kernel

/-- **the meaning of a count as an urn**: the remaining readings, at most `N` in all, are drawn
by chance with the predictive law of the current count, which the landing updates; the code is
read at the start state (c, N − |c|) -/
def urnSpec [Field K] [DecidableEq Ω] (obs : List Ω) (α : Ω → ℕ) :
    CodeSpec (Counts Ω) (iidSig Ω) (Counts Ω × ℕ) K (WaitLaw K) where
  mean _ :=
    { info := fun _ _ => ()
      pre := fun
        | (c, k + 1) => (predictive obs α c).map fun ω => (ω, (c, k + 1))
        | (_, 0) => ⟨[]⟩
      land := fun e y _ =>
        match y with
        | (c, k + 1) => FinDist.pure (e ::ₘ c, k)
        | (_, 0) => ⟨[]⟩
      hold := fun _ => WaitLaw.fixed 1
      wp := fun _ _ => true
      rank := fun y => y.2 }

/-- the start state of the urn of a count, with at most `N` readings in all -/
def urnStart (N : ℕ) (c : Counts Ω) : Counts Ω × ℕ := (c, N - Multiset.card c)

/-! ### Codes of codes (HX-4) -/

/-- **`c` refers to `c'`**: `codeOf` reads `c'` at a state reachable in the meaning of `c` from
its start state -/
def Refers [Zero K] (cs : CodeSpec C S X K D) (start : C → X) (codeOf : X → C) (c c' : C) :
    Prop :=
  ∃ x, Relation.ReflTransGen (cs.mean c).Succ (start c) x ∧ codeOf x = c'

/-- every code that `c` refers to is below `c` in `lt` -/
def RefersBelow [Zero K] (cs : CodeSpec C S X K D) (start : C → X) (codeOf : X → C)
    (lt : C → C → Prop) : Prop :=
  ∀ c c', Refers cs start codeOf c c' → lt c' c

/-- **a quantity of a code computed from the quantities of the codes below it** -/
noncomputable def evalInner {β : Type} {lt : C → C → Prop} (wf : WellFounded lt)
    (F : (c : C) → ((c' : C) → lt c' c → β) → β) : C → β :=
  wf.fix F

theorem evalInner_eq {β : Type} {lt : C → C → Prop} (wf : WellFounded lt)
    (F : (c : C) → ((c' : C) → lt c' c → β) → β) (c : C) :
    evalInner wf F c = F c fun c' _ => evalInner wf F c' :=
  wf.fix_eq F c

theorem not_rel_self_of_wf {lt : C → C → Prop} (wf : WellFounded lt) (c : C) : ¬ lt c c := by
  induction c using wf.induction with
  | _ c ih => exact fun h => ih c h h

/-- **under `RefersBelow lt` with `lt` well-founded, no code refers to itself** -/
theorem refers_irrefl_of_wf [Zero K] {cs : CodeSpec C S X K D} {start : C → X}
    {codeOf : X → C} {lt : C → C → Prop} (wf : WellFounded lt)
    (h : RefersBelow cs start codeOf lt) (c : C) : ¬ Refers cs start codeOf c c :=
  fun hc => not_rel_self_of_wf wf c (h c c hc)

/-- a code read at its own start state refers to itself (reachability includes the start) -/
theorem refers_of_start [Zero K] (cs : CodeSpec C S X K D) (start : C → X) (codeOf : X → C)
    (c : C) (h : codeOf (start c) = c) : Refers cs start codeOf c c :=
  ⟨start c, Relation.ReflTransGen.refl, h⟩

/-- **the urn of a count refers to the count itself**, since the count is read at the start
state; so no well-founded `lt` has `RefersBelow` for it -/
theorem urnSpec_refers_self [Field K] [DecidableEq Ω] (obs : List Ω) (α : Ω → ℕ) (N : ℕ)
    (c : Counts Ω) : Refers (urnSpec (K := K) obs α) (urnStart N) Prod.fst c c :=
  refers_of_start _ _ _ c rfl

/-- **a self-model**: the meaning of every code is `G` with the code held in every state, as the
code of an inner player -/
def SelfModel (G : EventGameForm S X K D) (see : Sensor S X Ω) : CodeSpec C S (X × C) K D :=
  ⟨fun _ => withMind G see fun c _ => c⟩

/-- in the self-model every code refers to itself, and `evalInner` with `RefersBelow` does not
apply -/
theorem selfModel_not_below [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (x₀ : X)
    {lt : C → C → Prop} (wf : WellFounded lt) [Nonempty C] :
    ¬ RefersBelow (SelfModel (C := C) G see) (fun c => (x₀, c)) Prod.snd lt := by
  intro h
  obtain ⟨c⟩ := ‹Nonempty C›
  exact refers_irrefl_of_wf wf h c (refers_of_start _ _ _ c rfl)

end Mind
end SafeAgents
