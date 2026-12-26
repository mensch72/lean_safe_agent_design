import Trial.Power.CountInfoPaths
import Trial.Power.CountInfoTree

/-!
# Trial: step G4: (C1) and N2 with full information force the count of the observed sequences

With observed states as waypoints, at unit waits (`Trial/Power/CountInfoObs.lean`), wave 12.

`obsReadingC1`: a count that depends only on the (length, probability) of the observed sequences
(`AxiomC1Obs`) and is N2 with full information (`AxiomG4Unit V a ζ`) is
`seqCount a ζ = Σ (a^k P(g₁ … g_k))^ζ` in every admissible situation. So for observed states (C1)
alone selects the count, as it does for world states (`infoCount_eq_of_c1`), and by
`seqCount_rec_iff` this count meets REC on the world states only for `ζ = 1`.

The proof realises the observed sequences as the paths of a tree with full information
(`exists_tree_seqGoals`): a node is a sequence, the aim probability of `gs ++ [g]` is
`P(gs ++ [g]) / P(gs)`. A label `none` that is never met gives every node a sibling (`optProb`),
since an only child is reached surely.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-! ### A label that is never met -/

/-- the sum over the members of a list of lists.

* `α`, `β`: the members of the two lists (implicit)
* `A`: the values (implicit)
* `[AddCommMonoid A]`: they are added
* `L`: the outer list
* `f`: the inner lists
* `G`: the function that is summed

The result is `Σ_{b ∈ L.flatMap f} G b = Σ_{a ∈ L} Σ_{b ∈ f a} G b`. -/
theorem listSum_map_flatMap {α β A : Type} [AddCommMonoid A] (L : List α) (f : α → List β)
    (G : β → A) : ((L.flatMap f).map G).sum = (L.map fun a => ((f a).map G).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- **a function of lists, extended by a label `none` that is never met**: a list with a `none`
gets the value 0.

* `Γ`: the labels (implicit)
* the function and the list

The result is a real. -/
def optProb {Γ : Type} : (List Γ → ℝ) → List (Option Γ) → ℝ
  | p, [] => p []
  | _, none :: _ => 0
  | p, some g :: l => optProb (fun gs => p (g :: gs)) l

/-- the added label does not change a sum of terms that are 0 at the probability 0.

* `k`: a natural number
* `p`: an element of `List Γ → ℝ`
* `F`: an element of `ℕ × ℝ → A`
* `Γ`: the labels (implicit)
* `A`: the values (implicit)
* `[AddCommMonoid A]`: they are added
* `L`: the listed labels
* the bound `k`, the function `p`, the function `F` and the hypothesis `F(j, 0) = 0`

The result is `Σ_l F(|l|, optProb p l) = Σ_gs F(|gs|, p gs)`, over the lists of at most `k`
labels, with `none` among the labels on the left. -/
theorem sum_optProb {Γ A : Type} [AddCommMonoid A] (L : List Γ) :
    ∀ (k : ℕ) (p : List Γ → ℝ) (F : ℕ × ℝ → A), (∀ j, F (j, 0) = 0) →
      ((listsUpTo (none :: L.map some) k).map fun l => F (l.length, optProb p l)).sum =
        ((listsUpTo L k).map fun gs => F (gs.length, p gs)).sum
  | 0, p, F, _ => by simp [listsUpTo, optProb]
  | k + 1, p, F, hF => by
    show (([] :: (none :: L.map some).flatMap fun o =>
        (listsUpTo (none :: L.map some) k).map (o :: ·)).map
          fun l => F (l.length, optProb p l)).sum =
      (([] :: L.flatMap fun g => (listsUpTo L k).map (g :: ·)).map
        fun gs => F (gs.length, p gs)).sum
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, listSum_map_flatMap,
      listSum_map_flatMap, List.map_cons, List.sum_cons, List.map_map, List.map_map]
    refine congrArg₂ (· + ·) rfl ?_
    rw [List.sum_eq_zero fun x hx => ?_, zero_add]
    · refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
      show (((listsUpTo (none :: L.map some) k).map (some g :: ·)).map _).sum = _
      rw [List.map_map, List.map_map]
      exact sum_optProb L k (fun gs => p (g :: gs)) (fun kp => F (kp.1 + 1, kp.2))
        fun j => hF (j + 1)
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
      exact hF _

/-- the extended function is non-negative if the function is.

* `l`: a list of goals; `none` is no goal
* `Γ`: the labels (implicit)
* `L`: the listed labels (implicit)
* the list, the hypothesis on its labels, the function `p` and the hypothesis that it is
  non-negative on the lists of listed labels

The result is `0 ≤ optProb p l`. -/
theorem optProb_nonneg {Γ : Type} {L : List Γ} :
    ∀ l : List (Option Γ), (∀ g, some g ∈ l → g ∈ L) → ∀ p : List Γ → ℝ,
      (∀ gs, (∀ g ∈ gs, g ∈ L) → 0 ≤ p gs) → 0 ≤ optProb p l
  | [], _, _, h0 => h0 [] fun _ hg => absurd hg List.not_mem_nil
  | none :: _, _, _, _ => le_rfl
  | some g :: l, hl, p, h0 =>
    optProb_nonneg l (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) (fun gs => p (g :: gs))
      fun gs hgs => h0 (g :: gs) fun g' hg' => by
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact hl _ List.mem_cons_self
        · exact hgs g' hg'

/-- the extended function does not increase when a label is appended, if the function does not.

* `l`: a list of goals; `none` is no goal
* `Γ`: the labels (implicit)
* `L`: the listed labels (implicit)
* `o`: the last label
* `ho`: it is `none` or listed
* the list, the hypothesis on its labels, the function `p` and the hypotheses that it is
  non-negative and does not increase, on the lists of listed labels

The result is `optProb p (l ++ [o]) ≤ optProb p l`. -/
theorem optProb_append_le {Γ : Type} {L : List Γ} (o : Option Γ) (ho : ∀ g, o = some g → g ∈ L) :
    ∀ l : List (Option Γ), (∀ g, some g ∈ l → g ∈ L) → ∀ p : List Γ → ℝ,
      (∀ gs, (∀ g ∈ gs, g ∈ L) → 0 ≤ p gs) →
      (∀ gs g, (∀ g' ∈ gs, g' ∈ L) → g ∈ L → p (gs ++ [g]) ≤ p gs) →
      optProb p (l ++ [o]) ≤ optProb p l
  | [], _, p, h0, h1 => by
    rcases o with _ | g
    · exact h0 [] fun _ hg => absurd hg List.not_mem_nil
    · exact h1 [] g (fun _ hg => absurd hg List.not_mem_nil) (ho g rfl)
  | none :: _, _, _, _, _ => le_rfl
  | some g :: l, hl, p, h0, h1 => by
    have hg : g ∈ L := hl g List.mem_cons_self
    have hcons : ∀ gs, (∀ g' ∈ gs, g' ∈ L) → ∀ g' ∈ g :: gs, g' ∈ L := by
      intro gs hgs g' hg'
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact hg
      · exact hgs g' hg'
    exact optProb_append_le o ho l (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))
      (fun gs => p (g :: gs)) (fun gs hgs => h0 _ (hcons gs hgs))
      fun gs g' hgs hg' => h1 (g :: gs) g' (hcons gs hgs) hg'

/-! ### The observed sequences as the paths of a tree -/

/-- **The sequences of goals of any model are the paths of a tree**: for a human with at least one
listed goal and any state there is a model of 𝒟₁ (a tree) with full information and a state from
which the same multiset of (length, probability) is reached.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human (implicit)
* `hg`: some goal is listed
* `s`: the state

The result is that such a model, a policy and a state exist. -/
theorem exists_tree_seqGoals {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    (hM : M.WF) {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) {h : Fin n}
    (hg : ∃ g, g ∈ M.goals h) (s : St) :
    ∃ (St' Ar' Ah' Γ' : Type) (M' : RoundModel 1 St' Ar' Ah' Γ' ℝ) (π' : St' → FinDist ℝ Ar')
      (x : St'), Adm singletonDagDomain M' π' ∧ M'.seqGoals π' 0 x = M.seqGoals πr h s := by
  classical
  obtain ⟨g₀, hg₀⟩ := hg
  set Lb : List (Option Γ) := none :: (M.goals h).map some with hLbdef
  have hLb : Lb.Nodup := List.nodup_cons.2
    ⟨by simp, (hM.goals_nodup h).map (Option.some_injective _)⟩
  have hsome : ∀ g, some g ∈ Lb → g ∈ M.goals h := by
    intro g hg
    rw [hLbdef, List.mem_cons] at hg
    rcases hg with hg | hg
    · exact absurd hg (Option.some_ne_none g)
    · obtain ⟨g', hg', e⟩ := List.mem_map.1 hg
      exact Option.some_injective _ e ▸ hg'
  have h2 : ∀ o ∈ Lb, ∃ o' ∈ Lb, o' ≠ o := by
    rintro (_ | g) -
    · exact ⟨some g₀, List.mem_cons_of_mem _ (List.mem_map_of_mem hg₀), Option.some_ne_none _⟩
    · exact ⟨none, List.mem_cons_self, (Option.some_ne_none g).symm⟩
  set p : List Γ → ℝ := fun gs => M.seqProb πr h gs s with hp
  have p0 : ∀ gs, (∀ g ∈ gs, g ∈ M.goals h) → 0 ≤ p gs :=
    fun gs hgs => RoundModel.seqProb_nonneg hM hπ h gs hgs s
  have p1 : ∀ gs g, (∀ g' ∈ gs, g' ∈ M.goals h) → g ∈ M.goals h → p (gs ++ [g]) ≤ p gs :=
    fun gs g hgs hg => RoundModel.seqProb_append_le hM hπ h hg gs hgs s
  have hP0 : ∀ l ∈ listsUpTo Lb (M.rank s), 0 ≤ optProb p l := fun l hl =>
    optProb_nonneg l (fun g hg => hsome g ((mem_listsUpTo.1 hl).2 _ hg)) p p0
  have hP1 : ∀ l o, l ++ [o] ∈ listsUpTo Lb (M.rank s) → optProb p (l ++ [o]) ≤ optProb p l :=
    fun l o hl => optProb_append_le o
      (fun g e => hsome g ((mem_listsUpTo.1 hl).2 _ (by rw [e]; simp))) l
      (fun g hg => hsome g ((mem_listsUpTo.1 hl).2 _ (List.mem_append_left _ hg))) p p0 p1
  have hq := seqTree_aim_mem hP0 hP1
  let T := seqTree Lb (M.rank s) hLb
  have hT : (T.treeModel fun v => optProb p v.1 / optProb p v.1.dropLast).SingletonDag :=
    singletonTreeDomain_sub_dag _ (FinTree.treeModel_singletonTree hq)
  have hπT : IsPolicy (T.treeModel fun v => optProb p v.1 / optProb p v.1.dropLast).robotMenu
      (unitPolicy (K := ℝ)) := unitPolicy_isPolicy _ fun _ => rfl
  let x : SeqNode Lb (M.rank s) :=
    ⟨[], mem_listsUpTo.2 ⟨Nat.zero_le _, fun _ ho => absurd ho List.not_mem_nil⟩⟩
  refine ⟨_, _, _, _, T.treeModel fun v => optProb p v.1 / optProb p v.1.dropLast, unitPolicy, x,
    ⟨hT, hπT⟩, ?_⟩
  set F : ℕ × ℝ → Multiset (ℕ × ℝ) := fun kp => if kp.2 ≠ 0 then {kp} else 0 with hFdef
  have hF : ∀ j, F (j, 0) = 0 := fun j => by simp [hFdef]
  have hroot : optProb p [] = 1 := RoundModel.seqProb_nil M πr h s
  have key := sum_depthProbs_seqTree hLb h2 (optProb p) hP0 hP1 (M.rank s) x (Nat.zero_add _) F hF
  rw [RoundModel.seqGoals_eq_depthProbs hT.1 hT.2.1 hπT 0 x, ← sum_ite_singleton]
  refine Eq.trans (congrArg Multiset.sum (Multiset.map_congr rfl fun kp _ => ?_)) (key.trans ?_)
  · show F kp = F (0 + kp.1, optProb p [] * kp.2)
    rw [hroot, one_mul, Nat.zero_add]
  · refine Eq.trans (congrArg List.sum (List.map_congr_left fun l _ => ?_))
      ((sum_optProb (M.goals h) (M.rank s) p F hF).trans ?_)
    · show F (0 + l.length, optProb p ([] ++ l)) = _
      rw [Nat.zero_add, List.nil_append]
    · rw [RoundModel.seqGoals, ← sum_ite_singleton, Multiset.map_coe, Multiset.sum_coe,
        List.map_map]
      rfl

/-! ### The characterisation -/

/-- a situation of 𝒟₁ with full information is one with observed states as waypoints.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `[NeZero n]`: there is a human
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: they are admissible for 𝒟₁

The result is `ObsAdm M (fun _ s => s) (fun s => s) πr`. -/
theorem obsAdm_full {n : ℕ} [NeZero n] {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {πr : St → FinDist ℝ Ar} (hA : Adm singletonDagDomain M πr) :
    ObsAdm M (fun _ s => s) (fun s => s) πr :=
  ⟨hA.1.1, hA.1.2.1, InfoModel.ofFull_readsInfo M fun _ => 1, hA.2, by rintro s _ - - rfl; rfl⟩

/-- **With observed states as waypoints, (C1) and N2 with full information select the count** (step
G4, the note's Section 5.4), at unit waits: it is `Σ (a^k P(g₁ … g_k))^ζ` over the sequences of
observations.

**Status**: proved in Lean (`obsReadingC1`).

The result is the proposition. -/
def ObsReadingC1 : Prop :=
  ∀ (V : InfoCountObject ℝ) (a ζ : ℝ), 0 ≤ a → ζ ≠ 0 → AxiomG4Unit V a ζ → AxiomC1Obs V →
    ∀ {n : ℕ} {St Ar Ah Γ O : Type} (M : RoundModel n St Ar Ah Γ ℝ) (b : Fin n → St → O)
      (bR : St → O) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), ObsAdm M b bR πr →
      V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s =
        (seqCount a ζ).val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s

/-- `ObsReadingC1` holds: the observed sequences are the paths of a tree with full information
(`exists_tree_seqGoals`); there both counts are N2, and both meet (C1).

The result is `ObsReadingC1`. -/
theorem obsReadingC1 : ObsReadingC1 := by
  intro V a ζ ha hζ hF hC n St Ar Ah Γ O M b bR πr h s hA
  obtain ⟨g, ⟨hg, -⟩, -⟩ := (hA.cells h).2 s
  obtain ⟨St', Ar', Ah', Γ', M', π', x, hA', e⟩ := exists_tree_seqGoals hA.wf hA.policy ⟨g, hg⟩ s
  exact (obsC1_eq hC hA (obsAdm_full hA') e.symm).trans (((hF M' π' 0 x hA').trans
    (seqCount_full ha hζ M' π' 0 x hA').symm).trans
      (obsC1_eq (seqCount_c1 a ζ) (obsAdm_full hA') hA e))

end SafeAgents
