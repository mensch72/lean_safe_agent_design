import Responsibility.Results.NRVSum
import Responsibility.Results.LabelClosure

set_option linter.unusedSectionVars false

/-!
# The maximal swing `φ_R` and the additive measure `R.φ`

Given a responsibility function `R` (`RF K`), the **maximal swing** of an agent `i` at a position
`p` (backward and forward alike) is

  `φ_R(i)(p) = max_{H ⊆ A, i ∈ H} [R(H)(p) − R(H ∖ {i})(p)]`   (`0` for `i ∉ A`),

where `A = sigAgents S ag` is the finite set of agents of the signature: how much responsibility
`i` adds to some group, alone (`H = {i}`) or by joining others.  The additive measure

  `R.φ(G)(p) = Σ_{i ∈ G ∩ A} φ_R(i)(p)`

has (GA) by construction (`RF.phiSum_GA`).  Lean names: `RF.phi` (the per-agent function, an
`AgentRF`), `RF.phiSum` (the additive measure, an `RF`); variant names `<base>.φ`, e.g.
`eodpsuw.tφ` for `RF.phiSum (eodpsuw_t K)`.  Everything is generic in the ordered field `K`.

The combinatorial core is `swing A v i` for a set function `v : Finset I → K`, with:

* `le_swing`, `swing_le`: the defining bounds; `swing_ge_singleton`: `v {i} − v ∅ ≤ φ(i)`;
* `swing_nonneg_of` (`v ∅ ≤ v {i}`, e.g. under (GSM) or tameness), `swing_le_one`
  (`0 ≤ v ≤ 1`), `swing_le_top` (monotone `v`: `φ(i) ≤ v A − v ∅`), `swing_bystander`
  (an agent that never changes `v` gets `0`), `swing_le_singleton` (subadditive `v`:
  `φ(i) ≤ v {i}`, so under (GSA) and `v ∅ = 0` the measure is the sum of the singletons);
* the **chain argument** `sub_le_swingSum`: `v (G ∩ A) − v ∅ ≤ Σ_{i ∈ G ∩ A} φ(i)` for *every*
  `v` (telescoping along an enumeration of `G ∩ A`); hence the sandwich
  `R(G) ≤ R.φ(G) ≤ |G ∩ A| · max R` (`RF.le_phiSum`, `RF.phiSum_le_card_mul`), the lower half
  needing only `R(∅) = 0` and that `R` ignores members outside `A` (`RF.SigLocal`), not (GSM);
* the sum over a partition of `A` is the value of `A` (`swingSum_partition`), so for `R.φ`
  (NRVΣ∀) is (NRV1).

Transfer (all generic): every invariance axiom whose side condition does not depend on the group
((IST), (IZP), (IZP′), (ICPs), (INA), (INP), (IATchn), (Reindex), `RF.phiSum_InvariantUnder`), and
(IATdec), (IND), (OCon), (Relabel) = (ACon), (FCS), (BIL), (Anon) (`swingSum_image`), (ULI)
(with `RF.SigLocal`); (NRV1), (NRVΣ∀), (NRV); the single-agent example axioms (Norm), (NWT),
(NUT), (UFR), (CFR), (OPR), (MAR) (on a one-agent signature `R.φ(G) = R(G) − R(∅)`).  (IOAci) and
(IOA) do not transfer: their side condition (the converted node belongs to a non-member)
fails for the groups `H` that contain the owner, over which the swing ranges.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The swing of a set function -/

section swing
variable {I : Type} [DecidableEq I]

/-- the maximal swing of `i` for the set function `v` over the subgroups of `A` -/
def swing (A : Group I) (v : Finset I → K) (i : I) : K :=
  if i ∈ A then A.powerset.sup' ⟨∅, Finset.empty_mem_powerset A⟩
    (fun H => v (insert i H) - v (H.erase i)) else 0

/-- the sum of the swings of the members of `G` in `A` -/
def swingSum (A : Group I) (v : Finset I → K) (G : Group I) : K :=
  ∑ i ∈ G ∩ A, swing A v i

variable {A : Group I} {v w : Finset I → K} {i : I}

theorem swing_of_not_mem (h : i ∉ A) : swing A v i = 0 := if_neg h

theorem insert_erase_eq' (H : Group I) (i : I) : insert i (H.erase i) = insert i H := by
  ext x; by_cases hx : x = i <;> simp [hx]

/-- every group `H ⊆ A` containing `i` bounds the swing from below -/
theorem le_swing (hi : i ∈ A) {H : Group I} (hH : H ⊆ A) (hiH : i ∈ H) :
    v H - v (H.erase i) ≤ swing A v i := by
  rw [swing, if_pos hi]
  have := Finset.le_sup' (fun H => v (insert i H) - v (H.erase i)) (Finset.mem_powerset.2 hH)
  simpa [Finset.insert_eq_of_mem hiH] using this

theorem swing_le (hi : i ∈ A) {x : K}
    (h : ∀ H ⊆ A, i ∈ H → v H - v (H.erase i) ≤ x) : swing A v i ≤ x := by
  rw [swing, if_pos hi]
  refine Finset.sup'_le _ _ fun H hH => ?_
  have hH' : insert i H ⊆ A := Finset.insert_subset hi (Finset.mem_powerset.1 hH)
  have := h (insert i H) hH' (Finset.mem_insert_self i H)
  rwa [Finset.erase_insert_eq_erase] at this

theorem exists_swing_eq (hi : i ∈ A) :
    ∃ H ⊆ A, i ∈ H ∧ swing A v i = v H - v (H.erase i) := by
  obtain ⟨H, hH, h⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.empty_mem_powerset A⟩
    fun H => v (insert i H) - v (H.erase i)
  refine ⟨insert i H, Finset.insert_subset hi (Finset.mem_powerset.1 hH),
    Finset.mem_insert_self i H, ?_⟩
  rw [swing, if_pos hi, h, Finset.erase_insert_eq_erase]

/-- `φ(i) ≥ R({i}) − R(∅)`: the individual part -/
theorem swing_ge_singleton (hi : i ∈ A) : v {i} - v ∅ ≤ swing A v i := by
  have := le_swing (v := v) hi (Finset.singleton_subset_iff.2 hi) (Finset.mem_singleton_self i)
  simpa using this

theorem swing_nonneg_of (h : v ∅ ≤ v {i}) : 0 ≤ swing A v i := by
  by_cases hi : i ∈ A
  · exact (sub_nonneg.2 h).trans (swing_ge_singleton hi)
  · rw [swing_of_not_mem hi]

theorem swing_nonneg_of_mono (h : ∀ H H', H ⊆ H' → v H ≤ v H') : 0 ≤ swing A v i :=
  swing_nonneg_of (h _ _ (Finset.empty_subset _))

/-- with values in `[0, 1]` on the subgroups of `A`, the swing is at most `1` -/
theorem swing_le_one (h0 : ∀ H ⊆ A, 0 ≤ v H) (h1 : ∀ H ⊆ A, v H ≤ 1) : swing A v i ≤ 1 := by
  by_cases hi : i ∈ A
  · refine swing_le hi fun H hH _ => ?_
    have := h0 _ ((Finset.erase_subset i H).trans hH)
    linarith [h1 H hH]
  · rw [swing_of_not_mem hi]; exact zero_le_one

/-- with nonnegative values bounded by `M` on the subgroups of `A`, the swing is at most `M` -/
theorem swing_le_bound {M : K} (h0 : ∀ H ⊆ A, 0 ≤ v H) (hM : ∀ H ⊆ A, v H ≤ M) :
    swing A v i ≤ M := by
  by_cases hi : i ∈ A
  · refine swing_le hi fun H hH _ => ?_
    have := h0 _ ((Finset.erase_subset i H).trans hH)
    linarith [hM H hH]
  · rw [swing_of_not_mem hi]
    exact (h0 ∅ (Finset.empty_subset _)).trans (hM ∅ (Finset.empty_subset _))

/-- for a monotone `v`, the swing is at most `v A − v ∅` -/
theorem swing_le_top (h : ∀ H H', H ⊆ H' → v H ≤ v H') (hi : i ∈ A) :
    swing A v i ≤ v A - v ∅ :=
  swing_le hi fun H hH _ => sub_le_sub (h _ _ hH) (h _ _ (Finset.empty_subset _))

/-- **bystanders get nothing**: an agent whose membership never changes `v` has swing `0` -/
theorem swing_bystander (h : ∀ H, v (insert i H) = v H) : swing A v i = 0 := by
  by_cases hi : i ∈ A
  · refine le_antisymm (swing_le hi fun H _ hiH => ?_) ?_
    · have e : v H = v (H.erase i) := by
        rw [← h (H.erase i), insert_erase_eq', Finset.insert_eq_of_mem hiH]
      linarith
    · have := swing_ge_singleton (v := v) hi
      have e : v {i} = v ∅ := by simpa using h ∅
      rwa [e, sub_self] at this
  · exact swing_of_not_mem hi

/-- for a subadditive `v` (`v (H ∪ {i}) ≤ v {i} + v H`), the swing is at most `v {i}` -/
theorem swing_le_singleton (hi : i ∈ A)
    (h : ∀ H ⊆ A, i ∉ H → v (insert i H) ≤ v {i} + v H) : swing A v i ≤ v {i} :=
  swing_le hi fun H hH hiH => by
    have := h (H.erase i) ((Finset.erase_subset i H).trans hH) (Finset.notMem_erase i H)
    rw [insert_erase_eq', Finset.insert_eq_of_mem hiH] at this
    linarith

theorem swing_congr (h : ∀ H ⊆ A, v H = w H) : swing A v i = swing A w i := by
  by_cases hi : i ∈ A
  · rw [swing, swing, if_pos hi, if_pos hi]
    refine Finset.sup'_congr _ rfl fun H hH => ?_
    have hH := Finset.mem_powerset.1 hH
    rw [h _ (Finset.insert_subset hi hH), h _ ((Finset.erase_subset i H).trans hH)]
  · rw [swing_of_not_mem hi, swing_of_not_mem hi]

theorem swingSum_congr (h : ∀ H ⊆ A, v H = w H) (G : Group I) :
    swingSum A v G = swingSum A w G :=
  Finset.sum_congr rfl fun _ _ => swing_congr h

/-! #### The measure: additivity, monotonicity, the chain argument -/

theorem swingSum_union (G G' : Group I) (hd : Disjoint G G') :
    swingSum A v (G ∪ G') = swingSum A v G + swingSum A v G' := by
  unfold swingSum
  rw [Finset.union_inter_distrib_right]
  exact Finset.sum_union (hd.mono Finset.inter_subset_left Finset.inter_subset_left)

theorem swingSum_mono (hnn : ∀ i ∈ A, 0 ≤ swing A v i) {G G' : Group I} (hG : G ⊆ G') :
    swingSum A v G ≤ swingSum A v G' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_inter hG subset_rfl)
    fun i hi _ => hnn i (Finset.mem_inter.1 hi).2

theorem swingSum_union_le (hnn : ∀ i ∈ A, 0 ≤ swing A v i) (G G' : Group I) :
    swingSum A v (G ∪ G') ≤ swingSum A v G + swingSum A v G' := by
  unfold swingSum
  rw [Finset.union_inter_distrib_right, ← Finset.sum_union_inter]
  have : 0 ≤ ∑ i ∈ G ∩ A ∩ (G' ∩ A), swing A v i :=
    Finset.sum_nonneg fun i hi => hnn i (Finset.mem_inter.1 (Finset.mem_inter.1 hi).1).2
  linarith

theorem swingSum_nonneg (hnn : ∀ i ∈ A, 0 ≤ swing A v i) (G : Group I) : 0 ≤ swingSum A v G :=
  Finset.sum_nonneg fun i hi => hnn i (Finset.mem_inter.1 hi).2

/-- **the chain argument**: along any enumeration of `B ⊆ A` the increments telescope, and
each is bounded by the swing of the agent added -/
theorem sub_le_sum_swing {B : Group I} (hB : B ⊆ A) : v B - v ∅ ≤ ∑ i ∈ B, swing A v i := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [Finset.sum_insert ha]
    have hB' : B ⊆ A := (Finset.subset_insert a B).trans hB
    have haA : a ∈ A := hB (Finset.mem_insert_self a B)
    have h1 := le_swing (v := v) haA hB (Finset.mem_insert_self a B)
    rw [Finset.erase_insert ha] at h1
    linarith [ih hB']

theorem sub_le_swingSum (G : Group I) : v (G ∩ A) - v ∅ ≤ swingSum A v G :=
  sub_le_sum_swing Finset.inter_subset_right

theorem swingSum_le_card_mul {M : K} (hM : ∀ i ∈ A, swing A v i ≤ M) (G : Group I) :
    swingSum A v G ≤ (G ∩ A).card * M := by
  unfold swingSum
  calc ∑ i ∈ G ∩ A, swing A v i ≤ ∑ _i ∈ G ∩ A, M :=
        Finset.sum_le_sum fun i hi => hM i (Finset.mem_inter.1 hi).2
    _ = (G ∩ A).card * M := by rw [Finset.sum_const, nsmul_eq_mul]

/-- the blocks of a partition of `A` sum to the value of `A` -/
theorem swingSum_partition (P : Finpartition A) :
    ∑ B ∈ P.parts, swingSum A v B = swingSum A v A := by
  unfold swingSum
  have hB : ∀ B ∈ P.parts, B ∩ A = B := fun B hB => Finset.inter_eq_left.2 (P.le hB)
  have e1 : ∑ B ∈ P.parts, ∑ i ∈ B ∩ A, swing A v i = ∑ B ∈ P.parts, ∑ i ∈ B, swing A v i :=
    Finset.sum_congr rfl fun B hB' => by rw [hB B hB']
  rw [e1, Finset.inter_self]
  have := Finset.sum_biUnion (f := swing A v) P.disjoint
  rw [P.biUnion_parts] at this
  exact this.symm

/-! #### Renaming agents; extending the agent set -/

theorem swing_image {I' : Type} [DecidableEq I'] {f : I → I'} (hf : Function.Injective f)
    (w : Finset I' → K) (i : I) :
    swing (A.image f) w (f i) = swing A (fun H => w (H.image f)) i := by
  by_cases hi : i ∈ A
  · have hi' : f i ∈ A.image f := Finset.mem_image_of_mem f hi
    refine le_antisymm (swing_le hi' fun H' hH' hiH' => ?_) (swing_le hi fun H hH hiH => ?_)
    · obtain ⟨H, hH, rfl⟩ := Finset.subset_image_iff.1 hH'
      have hiH : i ∈ H := by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hiH'
        exact hf e ▸ hx
      have := le_swing (v := fun H => w (H.image f)) hi hH hiH
      try beta_reduce at this
      rwa [Finset.image_erase hf] at this
    · have := le_swing (v := w) hi' (Finset.image_subset_image hH) (Finset.mem_image_of_mem f hiH)
      rwa [← Finset.image_erase hf] at this
  · have hi' : f i ∉ A.image f := fun h => hi (by
      obtain ⟨x, hx, e⟩ := Finset.mem_image.1 h
      exact hf e ▸ hx)
    rw [swing_of_not_mem hi, swing_of_not_mem hi']

theorem swingSum_image {I' : Type} [DecidableEq I'] {f : I → I'} (hf : Function.Injective f)
    (w : Finset I' → K) (G : Group I) :
    swingSum (A.image f) w (G.image f) = swingSum A (fun H => w (H.image f)) G := by
  unfold swingSum
  rw [← Finset.image_inter _ _ hf, Finset.sum_image fun x _ y _ e => hf e]
  exact Finset.sum_congr rfl fun i _ => swing_image hf w i

/-- enlarging the agent set by agents that `v` ignores changes nothing -/
theorem swingSum_extend {A' : Group I} (hAA : A ⊆ A') (hv : ∀ H, v H = v (H ∩ A))
    (G : Group I) : swingSum A' v G = swingSum A v G := by
  have hsw : ∀ i ∈ A, swing A' v i = swing A v i := fun i hi => by
    refine le_antisymm (swing_le (hAA hi) fun H _ hiH => ?_) (swing_le hi fun H hH hiH =>
      le_swing (hAA hi) (hH.trans hAA) hiH)
    rw [hv H, hv (H.erase i), Finset.erase_inter]
    exact le_swing hi Finset.inter_subset_right (Finset.mem_inter.2 ⟨hiH, hi⟩)
  have hz : ∀ i, i ∉ A → swing A' v i = 0 := fun i hi => swing_bystander fun H => by
    rw [hv, hv H, Finset.insert_inter_of_notMem hi]
  unfold swingSum
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.inter_subset_inter subset_rfl hAA) (fun i hi => ?_)
    fun i hi => (hsw i (Finset.mem_inter.1 hi).2).symm
  · have := Finset.mem_sdiff.1 hi
    exact hz i fun hiA => this.2 (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 this.1).1, hiA⟩)

/-- on a one-agent set the measure of a group containing the agent is `v {a} − v ∅` -/
theorem swingSum_singleton (a : I) (G : Group I) :
    swingSum {a} v G = if a ∈ G then v {a} - v ∅ else 0 := by
  have hs : swing {a} v a = v {a} - v ∅ := by
    refine le_antisymm (swing_le (Finset.mem_singleton_self a) fun H hH haH => ?_)
      (swing_ge_singleton (Finset.mem_singleton_self a))
    have : H = {a} := Finset.Subset.antisymm hH (Finset.singleton_subset_iff.2 haH)
    subst this
    simp
  unfold swingSum
  by_cases ha : a ∈ G
  · rw [if_pos ha, Finset.inter_eq_right.2 (Finset.singleton_subset_iff.2 ha),
      Finset.sum_singleton, hs]
  · rw [if_neg ha, Finset.inter_singleton_of_notMem ha, Finset.sum_empty]

end swing

/-! ### The per-agent function and the additive measure -/

/-- per-agent values, backward (`b`) and forward (`f`): the shape of `RF` with an agent in place
of a group -/
structure AgentRF (K : Type) where
  /-- backward, per agent -/
  b : ∀ {I O : Type} [DecidableEq I] (S : Sig), (S.Y → I) → (T : GTree S O K) →
    (ε : Event O) → [DecidablePred ε] → I → Path T → K
  /-- forward, per agent -/
  f : ∀ {I O : Type} [DecidableEq I] (S : Sig), (S.Y → I) → (T : GTree S O K) →
    (ε : Event O) → [DecidablePred ε] → I → Path T → K

namespace RF

variable (R : RF K)

/-- **`φ_R`**, the maximal swing: `φ_R(i)(p) = max_{H ⊆ A, i ∈ H} [R(H)(p) − R(H ∖ {i})(p)]` with
`A = sigAgents S ag`, `0` for `i ∉ A`; pointwise in `p`, for `R_b` and `R_f` -/
def phi : AgentRF K where
  b S ag T ε _ i p := swing (sigAgents S ag) (fun H => R.Rb S ag T ε H p) i
  f S ag T ε _ i p := swing (sigAgents S ag) (fun H => R.Rf S ag T ε H p) i

/-- **`R.φ`**, the additive measure: `R.φ(G)(p) = Σ_{i ∈ G ∩ A} φ_R(i)(p)` -/
def phiSum : RF K where
  Rb S ag T ε _ G p := ∑ i ∈ G ∩ sigAgents S ag, R.phi.b S ag T ε i p
  Rf S ag T ε _ G p := ∑ i ∈ G ∩ sigAgents S ag, R.phi.f S ag T ε i p

section values
variable {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε]

theorem phiSum_Rb (G : Group I) (p : Path T) :
    R.phiSum.Rb S ag T ε G p = swingSum (sigAgents S ag) (fun H => R.Rb S ag T ε H p) G := rfl

theorem phiSum_Rf (G : Group I) (p : Path T) :
    R.phiSum.Rf S ag T ε G p = swingSum (sigAgents S ag) (fun H => R.Rf S ag T ε H p) G := rfl

theorem phi_b (i : I) (p : Path T) :
    R.phi.b S ag T ε i p = swing (sigAgents S ag) (fun H => R.Rb S ag T ε H p) i := rfl

theorem phi_f (i : I) (p : Path T) :
    R.phi.f S ag T ε i p = swing (sigAgents S ag) (fun H => R.Rf S ag T ε H p) i := rfl

/-- `φ_R(i) ≥ R({i}) − R(∅)` -/
theorem phi_ge_singleton {i : I} (hi : i ∈ sigAgents S ag) (p : Path T) :
    R.Rb S ag T ε {i} p - R.Rb S ag T ε ∅ p ≤ R.phi.b S ag T ε i p ∧
      R.Rf S ag T ε {i} p - R.Rf S ag T ε ∅ p ≤ R.phi.f S ag T ε i p :=
  ⟨swing_ge_singleton (v := fun H => R.Rb S ag T ε H p) hi, swing_ge_singleton (v := fun H => R.Rf S ag T ε H p) hi⟩

/-- **bystanders**: an agent whose membership never changes `R` at `p` gets `φ = 0` there -/
theorem phi_bystander {i : I} (p : Path T)
    (hb : ∀ H, R.Rb S ag T ε (insert i H) p = R.Rb S ag T ε H p)
    (hf : ∀ H, R.Rf S ag T ε (insert i H) p = R.Rf S ag T ε H p) :
    R.phi.b S ag T ε i p = 0 ∧ R.phi.f S ag T ε i p = 0 :=
  ⟨swing_bystander (v := fun H => R.Rb S ag T ε H p) hb, swing_bystander (v := fun H => R.Rf S ag T ε H p) hf⟩

/-- the singleton `{i}` gets `φ_R(i)` -/
theorem phiSum_singleton {i : I} (hi : i ∈ sigAgents S ag) (p : Path T) :
    R.phiSum.Rb S ag T ε {i} p = R.phi.b S ag T ε i p ∧
      R.phiSum.Rf S ag T ε {i} p = R.phi.f S ag T ε i p := by
  have : ({i} : Finset I) ∩ sigAgents S ag = {i} :=
    Finset.inter_eq_left.2 (Finset.singleton_subset_iff.2 hi)
  exact ⟨show swingSum (sigAgents S ag) (fun H => R.Rb S ag T ε H p) {i} =
      swing (sigAgents S ag) (fun H => R.Rb S ag T ε H p) i by
        rw [swingSum, this, Finset.sum_singleton],
    show swingSum (sigAgents S ag) (fun H => R.Rf S ag T ε H p) {i} =
      swing (sigAgents S ag) (fun H => R.Rf S ag T ε H p) i by
        rw [swingSum, this, Finset.sum_singleton]⟩

/-- **the chain argument**, for every `R`: `R(G ∩ A) − R(∅) ≤ R.φ(G)` -/
theorem sub_le_phiSum (G : Group I) (p : Path T) :
    R.Rb S ag T ε (G ∩ sigAgents S ag) p - R.Rb S ag T ε ∅ p ≤ R.phiSum.Rb S ag T ε G p ∧
      R.Rf S ag T ε (G ∩ sigAgents S ag) p - R.Rf S ag T ε ∅ p ≤ R.phiSum.Rf S ag T ε G p :=
  ⟨sub_le_swingSum (v := fun H => R.Rb S ag T ε H p) G, sub_le_swingSum (v := fun H => R.Rf S ag T ε H p) G⟩

end values

/-! ### Hypotheses on `R` -/

/-- `R` ignores group members that own no label of the signature:
`R(G) = R(G ∩ sigAgents S ag)` (implied by (OwnOnly), `RF.SigLocal.of_ownOnly`, and true for
every atom closure, `RF.atomClosure_sigLocal`) -/
def SigLocal : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
    [DecidablePred ε] (G : Group I) (p : Path T),
    R.Rb S ag T ε G p = R.Rb S ag T ε (G ∩ sigAgents S ag) p ∧
      R.Rf S ag T ε G p = R.Rf S ag T ε (G ∩ sigAgents S ag) p

/-- the empty group has the least responsibility on well-formed trees (implied by (GSM) and by
tameness) -/
def EmptyLeast : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      R.Rb S ag T ε ∅ p ≤ R.Rb S ag T ε G p ∧ R.Rf S ag T ε ∅ p ≤ R.Rf S ag T ε G p

theorem mem_sigAgents_iff' {I : Type} [DecidableEq I] {S : Sig} {ag : OwnerMap S I} {x : I} :
    x ∈ sigAgents S ag ↔ ∃ y, ag y = x := by
  simp [sigAgents, S.mem_ys]

theorem SigLocal.of_ownOnly (h : R.OwnOnly) : R.SigLocal := by
  intro I O _ S ag T ε _ G p
  have hm : ∀ y, ag y ∈ G ↔ ag y ∈ G ∩ sigAgents S ag := fun y => by
    simp [mem_sigAgents_iff']
  exact h S ag ag T ε G (G ∩ sigAgents S ag) hm p

theorem EmptyLeast.of_GSM (h : R.GSM) : R.EmptyLeast :=
  fun S ag T hT ε _ G p => h S ag T hT ε ∅ G (Finset.empty_subset G) p

theorem EmptyLeast.of_tame (h : R.Tame) : R.EmptyLeast := fun S ag T _ ε _ G p =>
  ⟨by rw [h.Rb_empty]; exact h.Rb_nonneg S ag T ε G p,
    by rw [h.Rf_empty]; exact h.Rf_nonneg S ag T ε G p⟩

/-! ### (GA), (GSM), (GSA), nonnegativity, the sandwich -/

/-- **(GA)** by construction -/
theorem phiSum_GA : R.phiSum.GA := fun S ag T _ ε _ G G' hd p =>
  ⟨swingSum_union (v := fun H => R.Rb S ag T ε H p) G G' hd, swingSum_union (v := fun H => R.Rf S ag T ε H p) G G' hd⟩

/-- **`φ ≥ 0`** when the empty group has the least responsibility -/
theorem phi_nonneg (hE : R.EmptyLeast) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (hT : T.WF) (ε : Event O) [DecidablePred ε] (i : I) (p : Path T) :
    0 ≤ R.phi.b S ag T ε i p ∧ 0 ≤ R.phi.f S ag T ε i p :=
  ⟨swing_nonneg_of (v := fun H => R.Rb S ag T ε H p) (hE S ag T hT ε {i} p).1, swing_nonneg_of (v := fun H => R.Rf S ag T ε H p) (hE S ag T hT ε {i} p).2⟩

/-- **(GSM)** for `R.φ`, from `φ ≥ 0` (no (GSM) of `R` needed) -/
theorem phiSum_GSM (hE : R.EmptyLeast) : R.phiSum.GSM := fun S ag T hT ε _ _ _ hG p =>
  ⟨swingSum_mono (v := fun H => R.Rb S ag T ε H p) (fun i _ => (R.phi_nonneg hE S ag T hT ε i p).1) hG,
    swingSum_mono (v := fun H => R.Rf S ag T ε H p) (fun i _ => (R.phi_nonneg hE S ag T hT ε i p).2) hG⟩

/-- **(GSA)** for `R.φ`, from `φ ≥ 0` -/
theorem phiSum_GSA (hE : R.EmptyLeast) : R.phiSum.GSA := fun S ag T hT ε _ G G' p =>
  ⟨swingSum_union_le (v := fun H => R.Rb S ag T ε H p) (fun i _ => (R.phi_nonneg hE S ag T hT ε i p).1) G G',
    swingSum_union_le (v := fun H => R.Rf S ag T ε H p) (fun i _ => (R.phi_nonneg hE S ag T hT ε i p).2) G G'⟩

theorem phiSum_GSM_of_GSM (h : R.GSM) : R.phiSum.GSM := R.phiSum_GSM (EmptyLeast.of_GSM R h)
theorem phiSum_GSA_of_GSM (h : R.GSM) : R.phiSum.GSA := R.phiSum_GSA (EmptyLeast.of_GSM R h)
theorem phiSum_GSM_of_tame (h : R.Tame) : R.phiSum.GSM := R.phiSum_GSM (EmptyLeast.of_tame R h)
theorem phiSum_GSA_of_tame (h : R.Tame) : R.phiSum.GSA := R.phiSum_GSA (EmptyLeast.of_tame R h)

/-- **the sandwich, lower half**: `R(G) ≤ R.φ(G)` when `R` ignores members outside `A` and the
empty group gets `0` (no (GSM) needed: the chain argument) -/
theorem le_phiSum (hL : R.SigLocal) (hT : R.Tame) {I O : Type} [DecidableEq I] (S : Sig)
    (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I)
    (p : Path T) :
    R.Rb S ag T ε G p ≤ R.phiSum.Rb S ag T ε G p ∧ R.Rf S ag T ε G p ≤ R.phiSum.Rf S ag T ε G p := by
  have h := R.sub_le_phiSum S ag T ε G p
  rw [hT.Rb_empty, hT.Rf_empty, sub_zero, sub_zero, ← (hL S ag T ε G p).1,
    ← (hL S ag T ε G p).2] at h
  exact h

/-- **the sandwich, upper half**: with nonnegative values bounded by `M` on the subgroups of
`A`, `R.φ(G) ≤ |G ∩ A| · M` -/
theorem phiSum_le_card_mul {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) {M : K}
    (h0 : ∀ H ⊆ sigAgents S ag, 0 ≤ R.Rb S ag T ε H p)
    (hM : ∀ H ⊆ sigAgents S ag, R.Rb S ag T ε H p ≤ M) :
    R.phiSum.Rb S ag T ε G p ≤ (G ∩ sigAgents S ag).card * M :=
  swingSum_le_card_mul (v := fun H => R.Rb S ag T ε H p) (fun _ _ => swing_le_bound h0 hM) G

/-- **the sandwich under (GSM)**: `R.φ(G) ≤ |G ∩ A| · R(A)` when `R(∅) ≥ 0` -/
theorem phiSum_le_card_mul_top (hG : R.GSM) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (hT : T.WF) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T)
    (h0 : 0 ≤ R.Rb S ag T ε ∅ p) :
    R.phiSum.Rb S ag T ε G p ≤ (G ∩ sigAgents S ag).card * R.Rb S ag T ε (sigAgents S ag) p :=
  swingSum_le_card_mul (v := fun H => R.Rb S ag T ε H p) (fun _ hi => (swing_le_top (v := fun H => R.Rb S ag T ε H p) (fun H H' hH =>
    (hG S ag T hT ε H H' hH p).1) hi).trans (by linarith)) G

/-- **`φ ≤ 1`** when `R` takes values in `[0, 1]` (at `p`, on the subgroups of `A`) -/
theorem phi_le_one {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (i : I) (p : Path T)
    (h0 : ∀ H ⊆ sigAgents S ag, 0 ≤ R.Rb S ag T ε H p)
    (h1 : ∀ H ⊆ sigAgents S ag, R.Rb S ag T ε H p ≤ 1) : R.phi.b S ag T ε i p ≤ 1 :=
  swing_le_one (v := fun H => R.Rb S ag T ε H p) h0 h1

/-- **`φ ≤ 1` under (GSM)** when `0 ≤ R(∅)` and `R(A) ≤ 1` -/
theorem phi_le_one_of_GSM (hG : R.GSM) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (hT : T.WF) (ε : Event O) [DecidablePred ε] (i : I) (p : Path T)
    (h0 : 0 ≤ R.Rb S ag T ε ∅ p) (h1 : R.Rb S ag T ε (sigAgents S ag) p ≤ 1) :
    R.phi.b S ag T ε i p ≤ 1 :=
  swing_le_one (v := fun H => R.Rb S ag T ε H p) (fun H _ => h0.trans (hG S ag T hT ε ∅ H (Finset.empty_subset H) p).1)
    fun H hH => (hG S ag T hT ε H _ hH p).1.trans h1

/-- under (GSA) and `R(∅) = 0`, `φ_R(i) = R({i})`: the measure is the sum of the singletons -/
theorem phi_eq_singleton_of_GSA (hG : R.GSA) (hT : R.Tame) {I O : Type} [DecidableEq I]
    (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (hwf : T.WF) (ε : Event O) [DecidablePred ε]
    {i : I} (hi : i ∈ sigAgents S ag) (p : Path T) :
    R.phi.b S ag T ε i p = R.Rb S ag T ε {i} p ∧ R.phi.f S ag T ε i p = R.Rf S ag T ε {i} p := by
  have hsub := fun (H : Group I) => hG S ag T hwf ε {i} H p
  refine ⟨le_antisymm (swing_le_singleton (v := fun H => R.Rb S ag T ε H p) hi fun H _ _ => ?_) ?_,
    le_antisymm (swing_le_singleton (v := fun H => R.Rf S ag T ε H p) hi fun H _ _ => ?_) ?_⟩
  · have := (hsub H).1
    rwa [← Finset.insert_eq] at this
  · have := (R.phi_ge_singleton S ag T ε hi p).1
    rwa [hT.Rb_empty, sub_zero] at this
  · have := (hsub H).2
    rwa [← Finset.insert_eq] at this
  · have := (R.phi_ge_singleton S ag T ε hi p).2
    rwa [hT.Rf_empty, sub_zero] at this

/-- with (GA), `R(∅) = 0` and `R.SigLocal`, `R.φ = R` on well-formed trees (strict causation) -/
theorem phiSum_eq_of_GA (hGA : R.GA) (hT : R.Tame) (hL : R.SigLocal) {I O : Type} [DecidableEq I]
    (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (hwf : T.WF) (ε : Event O) [DecidablePred ε]
    (G : Group I) (p : Path T) :
    R.phiSum.Rb S ag T ε G p = R.Rb S ag T ε G p ∧ R.phiSum.Rf S ag T ε G p = R.Rf S ag T ε G p := by
  have hsw : ∀ i ∈ sigAgents S ag, R.phi.b S ag T ε i p = R.Rb S ag T ε {i} p ∧
      R.phi.f S ag T ε i p = R.Rf S ag T ε {i} p := fun i hi => by
    have hdis : ∀ H : Group I, i ∉ H → Disjoint {i} H := fun H h => Finset.disjoint_singleton_left.2 h
    refine ⟨le_antisymm (swing_le_singleton (v := fun H => R.Rb S ag T ε H p) hi fun H _ hiH => ?_) ?_,
      le_antisymm (swing_le_singleton (v := fun H => R.Rf S ag T ε H p) hi fun H _ hiH => ?_) ?_⟩
    · have := (hGA S ag T hwf ε {i} H (hdis H hiH) p).1
      rw [← Finset.insert_eq] at this
      exact this.le
    · have := (R.phi_ge_singleton S ag T ε hi p).1
      rwa [hT.Rb_empty, sub_zero] at this
    · have := (hGA S ag T hwf ε {i} H (hdis H hiH) p).2
      rw [← Finset.insert_eq] at this
      exact this.le
    · have := (R.phi_ge_singleton S ag T ε hi p).2
      rwa [hT.Rf_empty, sub_zero] at this
  have hsum : ∀ B : Group I, (∑ i ∈ B, R.Rb S ag T ε {i} p) = R.Rb S ag T ε B p ∧
      (∑ i ∈ B, R.Rf S ag T ε {i} p) = R.Rf S ag T ε B p := fun B => by
    induction B using Finset.induction_on with
    | empty => simp [hT.Rb_empty, hT.Rf_empty]
    | insert a B ha ih =>
      have e := hGA S ag T hwf ε {a} B (Finset.disjoint_singleton_left.2 ha) p
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih.1, ih.2, Finset.insert_eq, e.1, e.2]
      exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · show ∑ i ∈ G ∩ sigAgents S ag, R.phi.b S ag T ε i p = _
    rw [Finset.sum_congr rfl fun i hi => (hsw i (Finset.mem_inter.1 hi).2).1,
      (hsum _).1, ← (hL S ag T ε G p).1]
  · show ∑ i ∈ G ∩ sigAgents S ag, R.phi.f S ag T ε i p = _
    rw [Finset.sum_congr rfl fun i hi => (hsw i (Finset.mem_inter.1 hi).2).2,
      (hsum _).2, ← (hL S ag T ε G p).2]

/-! ### Transfer of the invariance axioms -/

/-- invariance under a local rewrite whose side condition does not depend on the group
transfers to `R.φ` (the swing ranges over all groups `H ⊆ A`) -/
theorem phiSum_InvariantUnder {L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    {bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t}
    {cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop}
    (hcond : ∀ (I O : Type) [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G H : Group I)
      (T T' : GTree S O K) (h : Ctx (SigHom.id S) L T T'),
      cond I O S ag G T T' h → cond I O S ag H T T' h)
    (hR : R.InvariantUnder L bk cond) : R.phiSum.InvariantUnder L bk cond := by
  intro I O _ S ag T T' hT hT' h ε _ G hc q
  have k := fun H => hR S ag hT hT' h ε H (hcond I O S ag G H T T' h hc) q
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · rw [phiSum_Rb, phiSum_Rb]
    exact congrArg (swingSum _ · G) (funext fun H => (k H).1 hq)
  · rw [phiSum_Rf, phiSum_Rf]
    exact congrArg (swingSum _ · G) (funext fun H => (k H).2 hq)

theorem phiSum_IATchn (hR : R.IATchn) : R.phiSum.IATchn :=
  R.phiSum_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem phiSum_Reindex (hR : R.Reindex) : R.phiSum.Reindex :=
  R.phiSum_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem phiSum_IZP (hR : R.IZP) : R.phiSum.IZP :=
  R.phiSum_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem phiSum_IZP' (hR : R.IZP') : R.phiSum.IZP' :=
  R.phiSum_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem phiSum_ICPs (hR : R.ICPs) : R.phiSum.ICPs :=
  R.phiSum_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem phiSum_INA (hR : R.INA) : R.phiSum.INA :=
  R.phiSum_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem phiSum_INP (hR : R.INP) : R.phiSum.INP :=
  R.phiSum_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem phiSum_IST (hR : R.IST) : R.phiSum.IST :=
  R.phiSum_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ hc => hc) hR

theorem phiSum_IATdec (hR : R.IATdec) : R.phiSum.IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc q
  have k := fun H => hR S ι κ ag hT hT' h ε H hc q
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · rw [phiSum_Rb, phiSum_Rb]
    exact congrArg (swingSum _ · G) (funext fun H => (k H).1 hq)
  · rw [phiSum_Rf, phiSum_Rf]
    exact congrArg (swingSum _ · G) (funext fun H => (k H).2 hq)

theorem phiSum_IAT (hR : R.IAT) : R.phiSum.IAT := ⟨R.phiSum_IATchn hR.1, R.phiSum_IATdec hR.2⟩

theorem phiSum_BIL (hR : R.BIL) : R.phiSum.BIL := by
  intro I O _ S ag T hT ε _ G p q hp hq hpq
  rw [phiSum_Rb, phiSum_Rb]
  exact congrArg (swingSum _ · G) (funext fun H => hR S ag T hT ε H p q hp hq hpq)

theorem phiSum_FCS (hR : R.FCS) : R.phiSum.FCS := by
  intro I O _ S ag T hT ε _ G p
  rw [phiSum_Rf, phiSum_Rf]
  exact congrArg (swingSum _ · G) (funext fun H => hR S ag T hT ε H p)

theorem phiSum_OCon (hR : R.OCon) : R.phiSum.OCon := by
  intro I O O' _ S ag T hT ε _ ε' _ g hg G q
  refine ⟨?_, ?_⟩
  · rw [phiSum_Rb, phiSum_Rb]
    exact congrArg (swingSum _ · G) (funext fun H => (hR S ag T hT ε ε' g hg H q).1)
  · rw [phiSum_Rf, phiSum_Rf]
    exact congrArg (swingSum _ · G) (funext fun H => (hR S ag T hT ε ε' g hg H q).2)

/-- the agent set is preserved by a bijective relabelling -/
theorem sigAgents_relabel {I : Type} [DecidableEq I] {S S' : Sig} (φ : SigHom S S')
    (hφ : Function.Bijective φ.f) (ag : OwnerMap S I) (ag' : OwnerMap S' I) (hag : ∀ y, ag' (φ.f y) = ag y) :
    sigAgents S' ag' = sigAgents S ag := by
  ext x
  simp only [mem_sigAgents_iff']
  constructor
  · rintro ⟨y', rfl⟩
    obtain ⟨y, rfl⟩ := hφ.2 y'
    exact ⟨y, (hag y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨φ.f y, hag y⟩

theorem phiSum_Relabel (hR : R.Relabel) : R.phiSum.Relabel := by
  intro I O _ S S' φ hφ ag ag' hag T hT ε _ G q
  have hA := sigAgents_relabel φ hφ ag ag' hag
  refine ⟨?_, ?_⟩
  · rw [phiSum_Rb, phiSum_Rb, hA]
    exact congrArg (swingSum _ · G) (funext fun H => (hR S S' φ hφ ag ag' hag T hT ε H q).1)
  · rw [phiSum_Rf, phiSum_Rf, hA]
    exact congrArg (swingSum _ · G) (funext fun H => (hR S S' φ hφ ag ag' hag T hT ε H q).2)

/-- the agent set of the (IND) signature -/
theorem sigAgents_IND {I : Type} [DecidableEq I] (S : Sig) (ι : Ix) (κ : Ix)
    (ag : Option S.Y → I) :
    sigAgents ((S.addLabel (.opt ι)).addLabel κ) (fun z : Option (Option S.Y) => z.elim (ag none) ag) =
      sigAgents (S.addLabel (.opt ι)) ag := by
  ext x
  simp only [mem_sigAgents_iff']
  constructor
  · rintro ⟨z, rfl⟩
    cases z with
    | none => exact ⟨none, rfl⟩
    | some y => exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨some y, rfl⟩

theorem phiSum_IND (hR : R.IND) : R.phiSum.IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hag c1 c2 c3 c4 c5 q
  have k := fun H => hR S y' ι ag hT hT' h ε H hag c1 c2 c3 c4 c5 q
  have hA := sigAgents_IND S ι (.sum (S.act y') ι) ag
  refine ⟨fun hq => ?_, fun hq hql => ?_⟩
  · rw [phiSum_Rb, phiSum_Rb, hA]
    exact congrArg (swingSum _ · G) (funext fun H => (k H).1 hq)
  · rw [phiSum_Rf, phiSum_Rf, hA]
    exact congrArg (swingSum _ · G) (funext fun H => (k H).2 hq hql)

/-- the agent set of the renamed agents -/
theorem sigAgents_comp {I I' : Type} [DecidableEq I] [DecidableEq I'] (S : Sig) (ag : OwnerMap S I)
    (f : I → I') : sigAgents S (f ∘ ag) = (sigAgents S ag).image f := by
  ext x
  simp only [mem_sigAgents_iff', Finset.mem_image, Function.comp]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨ag y, ⟨y, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩

theorem phiSum_Anon (hR : R.Anon) : R.phiSum.Anon := by
  intro I I' O _ _ S ag T hT ε _ G f hf p
  refine ⟨?_, ?_⟩
  · rw [phiSum_Rb, phiSum_Rb, sigAgents_comp, swingSum_image hf]
    exact congrArg (swingSum _ · G) (funext fun H => (hR S ag T hT ε H f hf p).1)
  · rw [phiSum_Rf, phiSum_Rf, sigAgents_comp, swingSum_image hf]
    exact congrArg (swingSum _ · G) (funext fun H => (hR S ag T hT ε H f hf p).2)

/-- the agent set after adding a label -/
theorem sigAgents_addLabel_subset {I : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I)
    (ag' : (S.addLabel ι).Y → I) (hag : ∀ y, ag' (some y) = ag y) :
    sigAgents S ag ⊆ sigAgents (S.addLabel ι) ag' := fun x hx => by
  obtain ⟨y, rfl⟩ := mem_sigAgents_iff'.1 hx
  exact mem_sigAgents_iff'.2 ⟨some y, hag y⟩

/-- **(ULI)** transfers when `R` ignores members outside the agent set (the fresh label may
bring a new agent, which is a bystander) -/
theorem phiSum_ULI (hR : R.ULI) (hL : R.SigLocal) : R.phiSum.ULI := by
  intro I O _ S ι ag ag' hag T hT ε _ G q
  have hsub := sigAgents_addLabel_subset S ι ag ag' hag
  refine ⟨?_, ?_⟩
  · rw [phiSum_Rb, phiSum_Rb]
    exact (congrArg (swingSum _ · G) (funext fun H => (hR S ι ag ag' hag T hT ε H q).1)).trans
      (swingSum_extend hsub (fun H => (hL S ag T ε H _).1) G)
  · rw [phiSum_Rf, phiSum_Rf]
    exact (congrArg (swingSum _ · G) (funext fun H => (hR S ι ag ag' hag T hT ε H q).2)).trans
      (swingSum_extend hsub (fun H => (hL S ag T ε H _).2) G)

/-! ### (NRV) and its quantitative forms -/

/-- the empty group gets nothing on trees without uncertainty -/
def RbEmptyZeroNU : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε], T.noUncertainty = true →
    ∀ q : Path T, R.Rb S ag T ε ∅ q ≤ 0

theorem RbEmptyZeroNU.of_tame (h : R.Tame) : R.RbEmptyZeroNU :=
  fun S ag T _ ε _ _ q => (h.Rb_empty S ag T ε q).le

/-- **(NRV1)** from `R`'s -/
theorem phiSum_NRV1 (hR : R.NRV1) (h0 : R.RbEmptyZeroNU) : R.phiSum.NRV1 := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  have h1 := hR S ag T hT ε hnu hε q hq
  have h2 := (R.sub_le_phiSum S ag T ε (sigAgents S ag) q).1
  rw [Finset.inter_self] at h2
  linarith [h0 S ag T hT ε hnu q]

/-- **(NRVΣ∀)** from `R`'s (NRV1): every partition of `A` sums to `R.φ(A)` -/
theorem phiSum_NRVSumAll (hR : R.NRV1) (h0 : R.RbEmptyZeroNU) : R.phiSum.NRVSumAll := by
  intro I O _ S ag T hT ε _ hnu hε q hq P
  have h := R.phiSum_NRV1 hR h0 S ag T hT ε hnu hε q hq
  rw [phiSum_Rb] at h
  simp only [phiSum_Rb]
  rwa [swingSum_partition P]

theorem phiSum_NRV_of_NRV1 (hR : R.NRV1) (h0 : R.RbEmptyZeroNU) : R.phiSum.NRV :=
  R.phiSum.NRV_of_NRV1 (R.phiSum_NRV1 hR h0)

/-- **(NRV)** from `R`'s, when `R` ignores members outside `A` -/
theorem phiSum_NRV (hR : R.NRV) (h0 : R.RbEmptyZeroNU) (hL : R.SigLocal) : R.phiSum.NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := hR S ag T hT ε hnu hε q hq
  refine ⟨G, hG, ?_⟩
  have h2 := (R.sub_le_phiSum S ag T ε G q).1
  rw [← (hL S ag T ε G q).1] at h2
  linarith [h0 S ag T hT ε hnu q]

/-! ### The single-agent example axioms -/

section examples
open Examples

/-- on a signature whose only agent is `()`, `R.φ({()}) = R({()}) − R(∅)` -/
theorem phiSum_unit {O : Type} (S : Sig) (ag : S.Y → Unit) (T : GTree S O K) (ε : Event O)
    [DecidablePred ε] (y : S.Y) (p : Path T) :
    R.phiSum.Rb S ag T ε {()} p = R.Rb S ag T ε {()} p - R.Rb S ag T ε ∅ p ∧
      R.phiSum.Rf S ag T ε {()} p = R.Rf S ag T ε {()} p - R.Rf S ag T ε ∅ p := by
  have hA : sigAgents S ag = {()} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨mem_sigAgents_iff'.2 ⟨y, rfl⟩, fun _ _ => rfl⟩
  rw [phiSum_Rb, phiSum_Rf, hA, swingSum_singleton, swingSum_singleton,
    if_pos (Finset.mem_singleton_self _), if_pos (Finset.mem_singleton_self _)]
  exact ⟨rfl, rfl⟩

/-- the empty group gets `0` at the given positions of the paradigmatic one-agent trees -/
def EmptyZero : Prop :=
  ∀ {O : Type} (S : Sig) (ag : S.Y → Unit) (T : GTree S O K) (ε : Event O) [DecidablePred ε]
    (p : Path T), R.Rb S ag T ε ∅ p = 0 ∧ R.Rf S ag T ε ∅ p = 0

theorem EmptyZero.of_tame (h : R.Tame) : R.EmptyZero :=
  fun S ag T ε _ p => ⟨h.Rb_empty S ag T ε p, h.Rf_empty S ag T ε p⟩

variable {R}

theorem phiSum_unit_Rb (h0 : R.EmptyZero) (S : Sig) (ag : S.Y → Unit) {O : Type}
    {T : GTree S O K} (ε : Event O) [DecidablePred ε] (G : Finset Unit) (y : S.Y) (hG : () ∈ G)
    {p : Path T} : R.phiSum.Rb S ag T ε G p = R.Rb S ag T ε G p := by
  obtain rfl : G = {()} := Finset.eq_singleton_iff_unique_mem.2 ⟨hG, fun _ _ => rfl⟩
  rw [(R.phiSum_unit S ag T ε y p).1, (h0 S ag T ε p).1, sub_zero]

theorem phiSum_unit_Rf (h0 : R.EmptyZero) (S : Sig) (ag : S.Y → Unit) {O : Type}
    {T : GTree S O K} (ε : Event O) [DecidablePred ε] (G : Finset Unit) (y : S.Y) (hG : () ∈ G)
    {p : Path T} : R.phiSum.Rf S ag T ε G p = R.Rf S ag T ε G p := by
  obtain rfl : G = {()} := Finset.eq_singleton_iff_unique_mem.2 ⟨hG, fun _ _ => rfl⟩
  rw [(R.phiSum_unit S ag T ε y p).2, (h0 S ag T ε p).2, sub_zero]

theorem phiSum_Norm_iff (h0 : R.EmptyZero) : R.phiSum.Norm ↔ R.Norm := by
  unfold RF.Norm
  simp only [phiSum_unit_Rf h0 MinProb.Sg MinProb.ag MinProb.ε MinProb.G 0 (by decide),
    phiSum_unit_Rb h0 MinProb.Sg MinProb.ag MinProb.ε MinProb.G 0 (by decide)]

theorem phiSum_NWT_iff (h0 : R.EmptyZero) : R.phiSum.NWT ↔ R.NWT := by
  unfold RF.NWT
  simp only [phiSum_unit_Rf h0 Shoot.Sg Shoot.ag Shoot.ε Shoot.G 0 (by decide)]

theorem phiSum_NUT_iff (h0 : R.EmptyZero) : R.phiSum.NUT ↔ R.NUT := by
  unfold RF.NUT
  simp only [phiSum_unit_Rf h0 Shoot.Sg Shoot.ag Shoot.ε Shoot.G 0 (by decide)]

theorem phiSum_UFR_iff (h0 : R.EmptyZero) : R.phiSum.UFR ↔ R.UFR := by
  unfold RF.UFR
  simp only [phiSum_unit_Rb h0 Shoot.Sg Shoot.ag Shoot.ε Shoot.G 0 (by decide)]

theorem phiSum_CFR_iff (h0 : R.EmptyZero) : R.phiSum.CFR ↔ R.CFR := by
  unfold RF.CFR
  simp only [phiSum_unit_Rb h0 Shoot.Sg Shoot.ag Shoot.ε Shoot.G 0 (by decide)]

theorem phiSum_OPR_iff (h0 : R.EmptyZero) : R.phiSum.OPR ↔ R.OPR := by
  unfold RF.OPR
  simp only [phiSum_unit_Rf h0 MinProb.Sg MinProb.ag MinProb.ε MinProb.G 0 (by decide),
    phiSum_unit_Rb h0 MinProb.Sg MinProb.ag MinProb.ε MinProb.G 0 (by decide)]

theorem phiSum_MAR_iff (h0 : R.EmptyZero) : R.phiSum.MAR ↔ R.MAR := by
  unfold RF.MAR
  simp only [phiSum_unit_Rb h0 Multiple.Sg Multiple.ag Multiple.ε Multiple.G 0 (by decide)]

end examples

end RF

end Responsibility
