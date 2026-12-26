import Trial.Power.CountInfoB4
import Trial.Power.CountInfoC1

/-!
# Trial: Observed states as events: the recursion axiom alone gives the paths of world states

With observed states as waypoints, at unit waits (`Trial/Power/CountInfoObs.lean`). REC as on the
acyclic graphs, a function of the pairs (probability, count) of the world successors alone
(`AxiomRecObsBlind`), together with N2 with full information (`AxiomG4Unit V a ζ`), gives without
(C1)

  `V(s) = 1 + Σ_c (a P(s → c | aim at the observation of c))^ζ V(c)`

over the world successors `c` (`obsReadingBlind`). This is the recursion of N2 along the paths of
world states: the goals are the observations, and still the states that the human does not tell
apart enter as waypoints of their own. `Trial/Power/CountInfoCell.lean` gives the count itself.
Beside `obsReadingC1`: REC selects the world states, (C1) the observed states, and both hold only
for `ζ = 1` (`obsReadingExponentOne`).

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {n : ℕ} {St Ar Ah Γ O : Type}

/-- **The joined pairs are those of the world successors**: each successor `c` lies in one goal
`lab c`, the set of the states that look like `c`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`: as in `InfoModel` (implicit)
* `V`: the count
* `M`: the model (implicit)
* `hM`: `M.WF`
* `b`: the information maps of the humans (implicit)
* `hb`: the goals are the cells of `b`
* `bR`: the information map of the robot
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is a function `lab` of the states such that `lab c` is listed and is the cell of `c`, and
the join of `cellPairs` is the multiset of the pairs `(P(s → c | lab c), V(c))`. -/
theorem cellPairs_join (V : InfoCountObject ℝ) {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF)
    {b : Fin n → St → O} (hb : M.CellGoals b) (bR : St → O) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (s : St) : ∃ lab : St → Γ,
      (∀ c, lab c ∈ M.goals h ∧ ∀ x, M.target (lab c) x = true ↔ b h x = b h c) ∧
      (cellPairs V M b bR πr h s).join = (M.children s).val.map fun c =>
        ((M.stepLaw πr (M.cond h (lab c)) s).toFinsupp c,
          V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h c) := by
  classical
  have hex : ∀ c, ∃ g, g ∈ M.goals h ∧ ∀ x, M.target g x = true ↔ b h x = b h c :=
    fun c => ((hb h).2 c).exists
  choose lab hlab using hex
  refine ⟨lab, hlab, ?_⟩
  -- a listed goal that contains `c` is `lab c`
  have huniq : ∀ g ∈ M.goals h, ∀ c, M.target g c = true → g = lab c := by
    intro g hg c hc
    obtain ⟨x, hx⟩ := (hb h).1 g hg
    have hcx := (hx c).1 hc
    exact ((hb h).2 c).unique ⟨hg, fun y => by rw [hx y, hcx]⟩ (hlab c)
  have hsing : ∀ (S : Finset St) (f : St → ℝ × ℝ),
      S.val.map f = ∑ c ∈ S, ({f c} : Multiset (ℝ × ℝ)) := by
    intro S f
    rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (S.val.map f), Multiset.map_map]
    rfl
  have hdrop : ∀ q : Multiset (Multiset (ℝ × ℝ)), (q.filter fun p => p ≠ 0).sum = q.sum := by
    intro q
    induction q using Multiset.induction_on with
    | empty => rfl
    | cons p q ih =>
      by_cases hp : p = 0
      · rw [Multiset.filter_cons_of_neg (p := fun p => p ≠ 0) q (not_not.2 hp), ih,
          Multiset.sum_cons, hp, zero_add]
      · rw [Multiset.filter_cons_of_pos (p := fun p => p ≠ 0) q hp, Multiset.sum_cons, ih,
          Multiset.sum_cons]
  show (cellPairs V M b bR πr h s).sum = _
  unfold cellPairs
  rw [hdrop, Multiset.map_coe, Multiset.sum_coe, ← List.sum_toFinset _ (hM.goals_nodup h), hsing]
  simp only [hsing, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (lab c)]
  · rw [ite_eq_left (((hlab c).2 c).2 rfl)]
  · intro g hg hne
    exact ite_eq_right fun hc => hne (huniq g (List.mem_toFinset.1 hg) c hc)
  · exact fun hno => absurd (List.mem_toFinset.2 (hlab c).1) hno

/-- **With observed states as waypoints, REC on the world successors gives their paths** (step G4,
the note's Section 5.4), at unit waits and without (C1): the count is N2 along the world states,
with the aims at the observations.

**Status**: proved in Lean (`obsReadingBlind`).

The result is the proposition; the sum is over the joined pairs `(P(s → c | cell of c), V(c))` of
the world successors `c` (`cellPairs_join`). -/
def ObsReadingBlind : Prop :=
  ∀ (V : InfoCountObject ℝ) (a ζ : ℝ), 0 < a → 0 < ζ → AxiomG4Unit V a ζ → AxiomRecObsBlind V →
    ∀ {n : ℕ} {St Ar Ah Γ O : Type} (M : RoundModel n St Ar Ah Γ ℝ) (b : Fin n → St → O)
      (bR : St → O) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), ObsAdm M b bR πr →
      V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s =
        1 + ((cellPairs V M b bR πr h s).join.map fun p => (a * p.1) ^ ζ * p.2).sum

/-- `ObsReadingBlind` holds: by induction on the rank the counts of the successors are at least 1,
so their pairs are those of a state of a tree with full information (`countReal_gen`), where the
count is N2; REC carries it over.

The result is `ObsReadingBlind`. -/
theorem obsReadingBlind : ObsReadingBlind := by
  intro V a ζ ha hζ hF hR n St Ar Ah Γ O M b bR πr h s hA
  obtain ⟨r0, r1, r2, r3, r4, -, -⟩ := n2Count_axioms ha hζ singletonTreeDomain_sub
  have hM := hA.wf
  -- the rule at a state whose successors have counts of at least 1
  have rule : ∀ s, (∀ c, M.IsChild s c →
      1 ≤ V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h c) →
      V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s =
        1 + ((cellPairs V M b bR πr h s).join.map fun p => (a * p.1) ^ ζ * p.2).sum := by
    intro s hs1
    obtain ⟨lab, hlab, hj⟩ := cellPairs_join V hM hA.cells bR πr h s
    set m := (cellPairs V M b bR πr h s).join with hm
    have hreal : ∃ v, CountRecAt (n2Count a ζ) singletonTreeDomain m v := by
      by_cases hleaf : ∀ c, ¬ M.IsChild s c
      · have hch : M.children s = ∅ := Finset.eq_empty_of_forall_notMem fun c hc =>
          hleaf c (RoundModel.mem_children.1 hc)
        rw [hj, hch]
        exact n2Count_treeLeaf ha hζ
      push Not at hleaf
      obtain ⟨c₀, hc₀⟩ := hleaf
      have hP : ∀ c, (M.stepLaw πr (M.cond h (lab c)) s).IsProb := fun c =>
        RoundModel.stepLaw_isProb hM hA.policy (hM.cond_joint h _ (hlab c).1) hc₀.1
      refine countReal_gen r0 r2 r3 r4.1 r4.2 r1 _ ?_ ?_
      · intro p hp
        rw [hj] at hp
        obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp
        refine ⟨(hP c).1.toFinsupp c, ?_, hs1 c (RoundModel.mem_children.1 hc)⟩
        classical
        show (M.stepLaw πr (M.cond h (lab c)) s).toFinsupp c ≤ 1
        rw [FinDist.toFinsupp_apply, ← (hP c).2]
        exact FinDist.weight_le_mass (hP c).1 c
      · by_cases honly : ∀ c, M.IsChild s c → c = c₀
        · right
          have hset : M.children s = {c₀} := Finset.eq_singleton_iff_unique_mem.2
            ⟨RoundModel.mem_children.2 hc₀, fun c hc => honly c (RoundModel.mem_children.1 hc)⟩
          refine ⟨_, hs1 c₀ hc₀, ?_⟩
          have hq : (M.stepLaw πr (M.cond h (lab c₀)) s).toFinsupp c₀ = 1 := by
            classical
            rw [FinDist.toFinsupp_apply, FinDist.weight_eq_mass _ fun c hc => honly c
              (RoundModel.isChild_of_stepLaw hA.policy (hM.cond_joint h _ (hlab c₀).1) hc₀.1 hc)]
            exact (hP c₀).2
          rw [hj, hset, Finset.singleton_val, Multiset.map_singleton, hq]
          rfl
        · left
          push Not at honly
          obtain ⟨c₁, hc₁, hne⟩ := honly
          rw [hj, Multiset.card_map, Finset.card_val]
          exact Finset.one_lt_card.2 ⟨c₁, RoundModel.mem_children.2 hc₁, c₀,
            RoundModel.mem_children.2 hc₀, hne⟩
    obtain ⟨v, n', St', Ar', Ah', Γ', M', πr', h', s', hA', hm', hv⟩ := hreal
    have : NeZero n' := ⟨fun hn => (hn ▸ h').elim0⟩
    have hA₁ : Adm singletonDagDomain M' πr' := ⟨singletonTreeDomain_sub_dag M' hA'.1, hA'.2⟩
    have hO := obsAdm_full hA₁
    -- the joined pairs of the tree
    have hjoin : (cellPairs V M' (fun _ s => s) (fun s => s) πr' h' s').join = m := by
      obtain ⟨lab', hlab', hj'⟩ := cellPairs_join V hO.wf hO.cells (fun s => s) πr' h' s'
      rw [hj', ← hm']
      unfold childPairs
      refine Multiset.map_congr rfl fun c _ => ?_
      rw [RoundModel.aimProb_eq hA₁.1.2.1 (hlab' c).1 (hlab' c).2]
      exact congrArg (Prod.mk _) (hF M' πr' h' c hA₁)
    have e := hR _ _ _ _ (hm.symm.trans hjoin.symm)
      ⟨n, St, Ar, Ah, Γ, O, M, b, bR, πr, h, s, hA, rfl, rfl⟩
      ⟨n', St', Ar', Ah', Γ', St', M', fun _ s => s, fun s => s, πr', h', s', hO, rfl, rfl⟩
    rw [e, show V.val (InfoModel.ofDur M' (fun _ => 1) (fun _ s => s) fun s => s) πr' h' s' =
      (n2Count a ζ).val M' πr' h' s' from hF M' πr' h' s' hA₁,
      n2Count_val a ζ hO.wf.form, hm']
    rfl
  -- the counts are at least 1
  have hone : ∀ k s, M.rank s < k →
      1 ≤ V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s := by
    intro k
    induction k with
    | zero => intro s hs; omega
    | succ k ih =>
      intro s hs
      have hs1 : ∀ c, M.IsChild s c →
          1 ≤ V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h c := fun c hc => ih c (by
        have := RoundModel.rank_lt_of_isChild hM.form hc
        omega)
      rw [rule s hs1]
      refine le_add_of_nonneg_right (Multiset.sum_nonneg fun x hx => ?_)
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨lab, hlab, hj⟩ := cellPairs_join V hM hA.cells bR πr h s
      rw [hj] at hp
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp
      have hcc := RoundModel.mem_children.1 hc
      have hP := RoundModel.stepLaw_isProb hM hA.policy (hM.cond_joint h _ (hlab c).1) hcc.1
      exact mul_nonneg (Real.rpow_nonneg (mul_nonneg ha.le (hP.1.toFinsupp c)) ζ)
        (zero_le_one.trans (hs1 c hcc))
  exact rule s fun c _ => hone _ c (Nat.lt_succ_self _)

end SafeAgents
