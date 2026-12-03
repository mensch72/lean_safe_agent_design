import Responsibility.Results.PastWeighted

set_option linter.unusedSectionVars false

/-!
# PLW and PLW.t: continuity in the probabilities at positions of positive probability

`paper_v2/PAST_WEIGHTING.md` §2.  (PCont⁺) (`RF.PContPos`) only perturbs trees all of whose
chance probabilities are positive.  `RF.PContReach` allows zero probabilities anywhere, before
and after the perturbation, and asks for continuity only at the positions of positive
probability: `0 < p.prob` for the evaluated history (backward) or node (forward).  It lies
between (PContJ) and (PCont⁺) (`RF.PContReach_of_PContJ`, `RF.PContPos_of_PContReach`).

* `eodksuw_PContReach`, `eodksuw_t_PContReach`: PLW and PLW.t have it.  The proof follows the pen and
  paper argument of PAST_WEIGHTING.md §2.2: the cell masses `Z` are sums of path probabilities
  over the members of the information set reached *ignoring* the chance probabilities
  (`Path.reachQ`, `cellQ`; a member behind a branch of probability `0` contributes `0`), so
  they are continuous (`tendsto_cellMass`); `Z*` is positive at a node of positive
  probability (`zStar_pos`), so the memberships converge; the shortfalls converge where the
  limit membership is positive, and elsewhere they stay in `[0, 1]`; the fuzzy maximum then
  converges by its Lipschitz bound (`tendsto_fuzzyMax`).
* `eodpsuw_not_PContReach`, `eodpsuw_t_not_PContReach`: eodpsuw and eodpsuw.t do not have it.  In the
  residual-jump tree `ZeroReach.T p` (`Results/NoPContIZP.lean`) the node `u2` has probability
  `1 − p`; for every `p ∈ (0, 1)` eodpsuw gives `R_f(u2) ≥ 1` (`one_le_Rf_eodpsuw_zeroReach`, in the
  scenario in which the outsider keeps the game away from `u2` the cell is `{U1}`), and at
  `p = 0` it gives `0`.  (The existing statements of `Results/NoPContIZP.lean` concern the full
  (PContJ) at the lone node `L p`, whose probability `p` tends to `0`; they do not give this.)
-/

namespace Responsibility

open Filter Topology

variable {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Reachability ignoring the chance probabilities -/

/-- is `q` reached when all decision nodes play `π` and ambiguity is resolved by `r`, whatever
the chance probabilities? -/
def Path.reachQ (π : Profile S) : {t : GTree S O K} → Res t → Path t → Bool
  | _, _, .here => true
  | .decision y _, r, .cons (.dec a) q => decide (π y = a) && Path.reachQ π (r a) q
  | .ambiguity _ _, (i, r), .cons (.amb j) q => decide (i = j) && Path.reachQ π (r j) q
  | .chance _ _ _, r, .cons (.chn j) q => Path.reachQ π (r j) q

theorem pos_of_mul_pos_nonneg {a b : K} (ha : 0 ≤ a) (_hb : 0 ≤ b) (h : 0 < a * b) :
    0 < a ∧ 0 < b := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h | h
  · exact h
  · exact absurd h.1 (not_lt.2 ha)

/-- on a well-formed tree, `reachP` is `reachQ` and positive path probability -/
theorem Path.reachP_eq (π : Profile S) : ∀ {t : GTree S O K}, t.WF → ∀ (r : Res t) (q : Path t),
    Path.reachP π r q = (Path.reachQ π r q && decide (0 < q.prob))
  | _, _, _, .here => by simp [Path.reachP, Path.reachQ, Path.prob]
  | .decision y _, hT, r, .cons (.dec a) q => by
      simp only [Path.reachP, Path.reachQ, Path.prob]
      rw [Path.reachP_eq π (hT.decision a) (r a) q, Bool.and_assoc]
      rfl
  | .ambiguity _ _, hT, (i, r), .cons (.amb j) q => by
      simp only [Path.reachP, Path.reachQ, Path.prob]
      rw [Path.reachP_eq π (hT.ambiguity j) (r j) q, Bool.and_assoc]
      rfl
  | .chance _ p _, hT, r, .cons (.chn j) q => by
      simp only [Path.reachP, Path.reachQ, Path.prob]
      rw [Path.reachP_eq π (hT.chance.2.2 j) (r j) q]
      have hp := hT.chance.1 j
      have hq := Path.prob_nonneg (hT.chance.2.2 j) q
      cases Path.reachQ π (r j) q
      · simp
      · simp only [Bool.true_and]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun h => mul_pos h.1 h.2, fun h => pos_of_mul_pos_nonneg hp hq h⟩

theorem GTree.SameShape.reachQ_transport (π : Profile S) :
    ∀ {t t' : GTree S O K} (h : t.SameShape t') (r : Res t) (q : Path t),
      Path.reachQ π (h.resFwd r) (h.transport q) = Path.reachQ π r q
  | _, _, .outcome _, _, .here => rfl
  | _, _, .decision _ _, _, .here => rfl
  | _, _, .ambiguity _ _, _, .here => rfl
  | _, _, .chance _ _ _ _, _, .here => rfl
  | _, _, @GTree.SameShape.decision _ _ _ _ y _ _ h, r, .cons (.dec a) q => by
      have ih := reachQ_transport π (h a) (r a) q
      show (decide (π y = a) && Path.reachQ π ((h a).resFwd (r a)) ((h a).transport q)) =
        (decide (π y = a) && Path.reachQ π (r a) q)
      rw [ih]
  | _, _, .ambiguity _ h, (i, r), .cons (.amb j) q => by
      have ih := reachQ_transport π (h j) (r j) q
      show (decide (i = j) && Path.reachQ π ((h j).resFwd (r j)) ((h j).transport q)) =
        (decide (i = j) && Path.reachQ π (r j) q)
      rw [ih]
  | _, _, .chance _ _ _ h, r, .cons (.chn j) q => reachQ_transport π (h j) (r j) q

/-- a position of positive probability is reached under some full profile and resolution -/
theorem Path.exists_reachP_of_prob_pos : ∀ {t : GTree S O K}, t.WF → ∀ q : Path t, 0 < q.prob →
    ∃ (π : Profile S) (r : Res t), Path.reachP π r q = true
  | _, _, .here, _ => ⟨S.defaultProfile, Res.default _, rfl⟩
  | .decision y child, hT, .cons (.dec a) q, hq => by
      obtain ⟨π, r, h⟩ := Path.exists_reachP_of_prob_pos (hT.decision a) q hq
      refine ⟨Function.update π y a, Function.update (β := fun b => Res (child b))
        (fun b => Res.default (child b)) a r, ?_⟩
      show (decide (Function.update π y a y = a) && Path.reachP (Function.update π y a)
        (Function.update (β := fun b => Res (child b)) (fun b => Res.default (child b)) a r a) q) = true
      rw [Function.update_self, Function.update_self, decide_eq_true (rfl : a = a), Bool.true_and]
      exact (Path.reachP_congr (π := Function.update π y a) (π' := π) (y := y)
        (fun z hz => Function.update_of_ne hz a π) (hT.countLabel_child a) r q).trans h
  | .ambiguity ι child, hT, .cons (.amb j) q, hq => by
      obtain ⟨π, r, h⟩ := Path.exists_reachP_of_prob_pos (hT.ambiguity j) q hq
      refine ⟨π, (j, Function.update (β := fun b => Res (child b))
        (fun b => Res.default (child b)) j r), ?_⟩
      show (decide (j = j) && Path.reachP π
        (Function.update (β := fun b => Res (child b)) (fun b => Res.default (child b)) j r j) q) = true
      rw [Function.update_self, decide_eq_true (rfl : j = j), Bool.true_and]
      exact h
  | .chance ι p child, hT, .cons (.chn j) q, hq => by
      have hp := hT.chance.1 j
      have hq0 := Path.prob_nonneg (hT.chance.2.2 j) q
      obtain ⟨hpj, hqp⟩ := pos_of_mul_pos_nonneg hp hq0 hq
      obtain ⟨π, r, h⟩ := Path.exists_reachP_of_prob_pos (hT.chance.2.2 j) q hqp
      refine ⟨π, Function.update (β := fun b => Res (child b))
        (fun b => Res.default (child b)) j r, ?_⟩
      show (decide (0 < p j) && Path.reachP π
        (Function.update (β := fun b => Res (child b)) (fun b => Res.default (child b)) j r j) q) = true
      rw [Function.update_self, decide_eq_true hpj, Bool.true_and]
      exact h

/-- the prefixes of a position of positive probability have positive probability -/
theorem Path.prob_pos_of_mem_prefixes : ∀ {t : GTree S O K}, t.WF → ∀ (q : Path t), 0 < q.prob →
    ∀ x ∈ q.prefixes, 0 < x.1.prob
  | _, _, .here, _, _, hx => by simp [Path.prefixes] at hx
  | .decision _ _, hT, .cons (.dec a) q, hq, x, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · exact one_pos
      · exact Path.prob_pos_of_mem_prefixes (hT.decision a) q hq x' hx'
  | .ambiguity _ _, hT, .cons (.amb i) q, hq, x, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · exact one_pos
      · exact Path.prob_pos_of_mem_prefixes (hT.ambiguity i) q hq x' hx'
  | .chance _ p _, hT, .cons (.chn j) q, hq, x, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      have hp := hT.chance.1 j
      have hq0 := Path.prob_nonneg (hT.chance.2.2 j) q
      obtain ⟨hpj, hqp⟩ := pos_of_mul_pos_nonneg hp hq0 hq
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · exact one_pos
      · exact mul_pos hpj (Path.prob_pos_of_mem_prefixes (hT.chance.2.2 j) q hqp x' hx')

/-! ### Cells over the positions reached ignoring chance -/

section cellQ
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {T : GTree S O K}

/-- the members of the class of `p` reached under `h`, `τ`, `r` ignoring the chance
probabilities -/
def cellQ (τ h : Profile S) (r : Res T) (p : Path T) : List (Path T) :=
  ((ownerInfo : InfoModel I S O K).cls T ag G p).dedup.filter fun q =>
    Path.reachQ (combine ag G h τ) r q

theorem sum_filter_prob_pos (l : List (Path T)) (f : Path T → K) (h0 : ∀ q ∈ l, 0 ≤ q.prob) :
    ((l.filter fun q => decide (0 < q.prob)).map fun q => q.prob * f q).sum =
      (l.map fun q => q.prob * f q).sum := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have ih' := ih fun x hx => h0 x (List.mem_cons_of_mem _ hx)
    by_cases hq : 0 < q.prob
    · simp [hq, ih']
    · have : q.prob = 0 := le_antisymm (not_lt.1 hq) (h0 q List.mem_cons_self)
      simp [ih', this]

theorem cellE_eq_filter (hT : T.WF) (τ h : Profile S) (r : Res T) (p : Path T) :
    cellE ownerInfo ag G T τ h r p = (cellQ ag G τ h r p).filter fun q => decide (0 < q.prob) := by
  unfold cellE cellQ
  rw [List.filter_filter]
  refine List.filter_congr fun q _ => ?_
  rw [Path.reachP_eq _ hT, Bool.and_comm]

/-- the weighted sums over a cell are sums over the positions reached ignoring chance -/
theorem cellSum_eq_cellQ (hT : T.WF) (τ h : Profile S) (r : Res T) (p : Path T) (f : Path T → K) :
    ((cellE ownerInfo ag G T τ h r p).map fun q => q.prob * f q).sum =
      ((cellQ ag G τ h r p).map fun q => q.prob * f q).sum := by
  rw [cellE_eq_filter ag G hT]
  exact sum_filter_prob_pos _ f fun q _ => Path.prob_nonneg hT q

theorem cellMass_eq_cellQ (hT : T.WF) (τ h : Profile S) (r : Res T) (p : Path T) :
    cellMass ownerInfo ag G T τ h r p = ((cellQ ag G τ h r p).map Path.prob).sum := by
  have := cellSum_eq_cellQ ag G hT τ h r p fun _ => 1
  simp only [mul_one] at this
  exact this

variable {T' : GTree S O K} (hs : T.SameShape T')

theorem cellQ_transport (τ π : Profile S) (r : Res T) (x : Path T) :
    (cellQ ag G τ π (hs.resFwd r) (hs.transport x)).Perm ((cellQ ag G τ π r x).map hs.transport) := by
  have hinj : Function.Injective hs.transport := fun a b e => hs.transport_inj a b e
  refine (List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _)
    (((List.nodup_dedup _).filter _).map hinj)).2 fun q' => ?_
  obtain ⟨q, rfl⟩ := hs.transport_surj q'
  rw [List.mem_map_of_injective hinj]
  rw [List.mem_filter, List.mem_filter, List.mem_dedup, List.mem_dedup, hs.reachQ_transport _ r q,
    mem_ownerInfo_cls_iff, mem_ownerInfo_cls_iff, hs.label_transport, hs.label_transport]
  refine and_congr_left fun _ => or_congr ⟨fun e => hs.transport_inj _ _ e, fun e => e ▸ rfl⟩
    Iff.rfl

theorem cellSum_transport (hT' : T'.WF) (τ π : Profile S) (r : Res T) (x : Path T)
    (f : Path T' → K) :
    ((cellE ownerInfo ag G T' τ π (hs.resFwd r) (hs.transport x)).map fun q => q.prob * f q).sum =
      ((cellQ ag G τ π r x).map fun q => (hs.transport q).prob * f (hs.transport q)).sum := by
  rw [cellSum_eq_cellQ ag G hT', ((cellQ_transport ag G hs τ π r x).map _).sum_eq, List.map_map]
  rfl

theorem cellMass_transport (hT' : T'.WF) (τ π : Profile S) (r : Res T) (x : Path T) :
    cellMass ownerInfo ag G T' τ π (hs.resFwd r) (hs.transport x) =
      ((cellQ ag G τ π r x).map fun q => (hs.transport q).prob).sum := by
  have := cellSum_transport ag G hs hT' τ π r x fun _ => 1
  simp only [mul_one] at this
  unfold cellMass
  rw [← this]

theorem zStar_transport (hT' : T'.WF) (x : Path T) :
    zStar ownerInfo ag G T' (hs.transport x) =
      pmax fun τ => rmax T fun r => pmax fun π =>
        ((cellQ ag G τ π r x).map fun q => (hs.transport q).prob).sum := by
  unfold zStar
  refine pmax_congr fun τ => ?_
  rw [← rmax_comp_surj hs.resFwd_surj]
  exact rmax_congr fun r => pmax_congr fun π => cellMass_transport ag G hs hT' τ π r x

end cellQ

/-- a node of positive probability has `Z* > 0` -/
theorem zStar_pos {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {T : GTree S O K}
    (hT : T.WF) (x : Path T) (hx : 0 < x.prob) : 0 < zStar ownerInfo ag G T x := by
  obtain ⟨π, r, hr⟩ := Path.exists_reachP_of_prob_pos hT x hx
  have hc : combine ag G π π = π := funext fun y => by unfold combine; split_ifs <;> rfl
  have hm : x ∈ cellE ownerInfo ag G T π π r x :=
    (mem_cellE ownerInfo ag G).2 ⟨InfoModel.self_mem _ _ _ _ _, hc.symm ▸ hr⟩
  exact (cellMass_pos ownerInfo ag G (List.ne_nil_of_mem hm)).trans_le
    (cellMass_le_zStar ownerInfo ag G π π r x)

section topo
variable [TopologicalSpace K] [OrderTopology K]

/-! ### The neighbourhood filter on well-formed trees of the same shape -/

/-- the well-formed trees of the same shape as `T` (zero probabilities allowed) -/
abbrev Nbr0 (T : GTree S O K) : Type := {x : Σ T' : GTree S O K, T.SameShape T' // x.1.WF}

/-- their neighbourhood filter, generated by `SameShape.dist` -/
def nbhd0 (T : GTree S O K) : Filter (Nbr0 T) := Filter.comap (fun x => x.1.2.dist) (𝓝 0)

theorem tendsto_nbhd0_iff {T : GTree S O K} {F : Nbr0 T → K} {c : K} :
    Tendsto F (nbhd0 T) (𝓝 c) ↔
      ∀ δ : K, 0 < δ → ∃ η : K, 0 < η ∧ ∀ x : Nbr0 T, x.1.2.dist < η → |F x - c| < δ := by
  rw [nbhd0, ((nhds_basis_abs_sub_lt (0 : K)).comap (fun x : Nbr0 T => x.1.2.dist)).tendsto_iff
    (nhds_basis_abs_sub_lt c)]
  refine forall₂_congr fun δ _ => exists_congr fun η => and_congr_right fun _ =>
    forall_congr' fun x => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, sub_zero, abs_of_nonneg x.1.2.dist_nonneg]

theorem tendsto_prob_transport0 {T : GTree S O K} (hT : T.WF) (q : Path T) :
    Tendsto (fun x : Nbr0 T => (x.1.2.transport q).prob) (nbhd0 T) (𝓝 q.prob) := by
  rw [tendsto_nbhd0_iff]
  intro δ hδ
  have hl : (0 : K) ≤ q.len := Nat.cast_nonneg _
  refine ⟨δ / (q.len + 1), div_pos hδ (by linarith), fun x hx => ?_⟩
  have hd := x.1.2.dist_nonneg
  calc _ ≤ q.len * x.1.2.dist := x.1.2.prob_transport_lipschitz hT x.2 q
    _ ≤ (q.len + 1) * x.1.2.dist := by nlinarith
    _ < (q.len + 1) * (δ / (q.len + 1)) := mul_lt_mul_of_pos_left hx (by linarith)
    _ = δ := by field_simp

theorem tendsto_likeAt0 {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
    [DecidablePred ε] {T : GTree S O K} (hT : T.WF) (σ τ : Profile S) (r : Res T) (q : Path T) :
    Tendsto (fun x : Nbr0 T => likeAt ag G ε σ τ x.1.1 (x.1.2.resFwd r) (x.1.2.transport q))
      (nbhd0 T) (𝓝 (likeAt ag G ε σ τ T r q)) := by
  rw [tendsto_nbhd0_iff]
  intro δ hδ
  set K := q.subtree.lipK
  have hK : 0 ≤ K := GTree.lipK_nonneg _
  refine ⟨δ / (K + 1), div_pos hδ (by linarith), fun x hx => ?_⟩
  have hd := x.1.2.dist_nonneg
  calc _ ≤ K * x.1.2.dist := likeAt_lipschitz ag G ε σ τ x.1.2 hT x.2 r q
    _ ≤ (K + 1) * x.1.2.dist := by nlinarith
    _ < (K + 1) * (δ / (K + 1)) := mul_lt_mul_of_pos_left hx (by linarith)
    _ = δ := by field_simp

/-! ### Convergence of the terms -/

section limits
variable [Archimedean K] {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K} (hT : T.WF)
include hT

theorem tendsto_cellMass (τ π : Profile S) (r : Res T) (x : Path T) :
    Tendsto (fun b : Nbr0 T => cellMass ownerInfo ag G b.1.1 τ π (b.1.2.resFwd r) (b.1.2.transport x))
      (nbhd0 T) (𝓝 (cellMass ownerInfo ag G T τ π r x)) := by
  have e : (fun b : Nbr0 T => cellMass ownerInfo ag G b.1.1 τ π (b.1.2.resFwd r) (b.1.2.transport x)) =
      fun b => ((cellQ ag G τ π r x).map fun q => (b.1.2.transport q).prob).sum :=
    funext fun b => cellMass_transport ag G b.1.2 b.2 τ π r x
  rw [e, cellMass_eq_cellQ ag G hT]
  exact tendsto_list_sum _ fun q _ => tendsto_prob_transport0 hT q

theorem tendsto_zStar (x : Path T) :
    Tendsto (fun b : Nbr0 T => zStar ownerInfo ag G b.1.1 (b.1.2.transport x))
      (nbhd0 T) (𝓝 (zStar ownerInfo ag G T x)) := by
  have e : (fun b : Nbr0 T => zStar ownerInfo ag G b.1.1 (b.1.2.transport x)) =
      fun b => pmax fun τ => rmax T fun r => pmax fun π =>
        cellMass ownerInfo ag G b.1.1 τ π (b.1.2.resFwd r) (b.1.2.transport x) :=
    funext fun b => by
      unfold zStar
      refine pmax_congr fun τ => ?_
      rw [← rmax_comp_surj b.1.2.resFwd_surj]
  rw [e]
  exact tendsto_pmax _ _ fun τ => tendsto_rmax _ _ fun r => tendsto_pmax _ _ fun π =>
    tendsto_cellMass ag G hT τ π r x

theorem tendsto_membW (x : Path T) (hz : 0 < zStar ownerInfo ag G T x) (τ π : Profile S)
    (r : Res T) :
    Tendsto (fun b : Nbr0 T => membW ownerInfo ag G b.1.1 τ π (b.1.2.resFwd r) (b.1.2.transport x))
      (nbhd0 T) (𝓝 (membW ownerInfo ag G T τ π r x)) :=
  (tendsto_cellMass ag G hT τ π r x).div (tendsto_zStar ag G hT x) hz.ne'

theorem tendsto_cellLike (x : Path T) (τ π : Profile S) (r : Res T)
    (hm : 0 < cellMass ownerInfo ag G T τ π r x) (σ : Profile S) :
    Tendsto (fun b : Nbr0 T =>
        cellLike ownerInfo ag G ε b.1.1 τ π (b.1.2.resFwd r) (b.1.2.transport x) σ)
      (nbhd0 T) (𝓝 (cellLike ownerInfo ag G ε T τ π r x σ)) := by
  unfold cellLike
  refine Tendsto.div ?_ (tendsto_cellMass ag G hT τ π r x) hm.ne'
  have e : (fun b : Nbr0 T => ((cellE ownerInfo ag G b.1.1 τ π (b.1.2.resFwd r)
      (b.1.2.transport x)).map fun q => q.prob * likeAt ag G ε σ τ b.1.1 (b.1.2.resFwd r) q).sum) =
      fun b => ((cellQ ag G τ π r x).map fun q => (b.1.2.transport q).prob *
        likeAt ag G ε σ τ b.1.1 (b.1.2.resFwd r) (b.1.2.transport q)).sum :=
    funext fun b => cellSum_transport ag G b.1.2 b.2 τ π r x _
  rw [e, cellSum_eq_cellQ ag G hT]
  exact tendsto_list_sum _ fun q _ =>
    (tendsto_prob_transport0 hT q).mul (tendsto_likeAt0 ag G ε hT σ τ r q)

theorem tendsto_shortW (x : Path T) (τ π : Profile S) (r : Res T)
    (hm : 0 < cellMass ownerInfo ag G T τ π r x) (y : S.Y) (a : S.Act y) :
    Tendsto (fun b : Nbr0 T =>
        shortW ownerInfo ag G ε b.1.1 τ π (b.1.2.resFwd r) (b.1.2.transport x) y a)
      (nbhd0 T) (𝓝 (shortW ownerInfo ag G ε T τ π r x y a)) :=
  (tendsto_pmin _ _ fun _ => tendsto_cellLike ag G ε hT x τ π r hm _).sub
    (tendsto_pmin _ _ fun σ => tendsto_cellLike ag G ε hT x τ π r hm σ)

/-- **the terms of PLW converge at a node with `Z* > 0`** -/
theorem tendsto_riskZ_eodksuw_Dec (x : Path T) (hz : 0 < zStar ownerInfo ag G T x) (τ : Profile S)
    (r : Res T) (y : S.Y) (a : S.Act y) :
    Tendsto (fun b : Nbr0 T =>
        riskZ_eodksuw_Dec ownerInfo ag G ε b.1.1 τ (b.1.2.resFwd r) (b.1.2.transport x) y a)
      (nbhd0 T) (𝓝 (riskZ_eodksuw_Dec ownerInfo ag G ε T τ r x y a)) := by
  set m : Nbr0 T → Profile S → K := fun b π =>
    membW ownerInfo ag G b.1.1 τ π (b.1.2.resFwd r) (b.1.2.transport x) with hm
  set d : Nbr0 T → Profile S → K := fun b π =>
    shortW ownerInfo ag G ε b.1.1 τ π (b.1.2.resFwd r) (b.1.2.transport x) y a with hd
  set m0 : Profile S → K := fun π => membW ownerInfo ag G T τ π r x with hm0
  set d0 : Profile S → K := fun π => shortW ownerInfo ag G ε T τ π r x y a with hd0
  have h1 : ∀ b, ∀ π ∈ S.allProfiles, 0 ≤ m b π ∧ m b π ≤ 1 := fun b π _ =>
    ⟨membW_nonneg _ ag G τ π _ _, membW_le_one _ ag G τ π _ _⟩
  have h2 : ∀ π ∈ S.allProfiles, 0 ≤ m0 π ∧ m0 π ≤ 1 := fun π _ =>
    ⟨membW_nonneg _ ag G τ π _ _, membW_le_one _ ag G τ π _ _⟩
  have h3 : ∀ b, ∀ π ∈ S.allProfiles, 0 ≤ d b π ∧ d b π ≤ 1 := fun b π _ =>
    ⟨shortW_nonneg _ ag G ε τ π _ _ y a, shortW_le_one _ ag G ε b.2 τ π _ _ y a⟩
  have h4 : ∀ π ∈ S.allProfiles, 0 ≤ d0 π ∧ d0 π ≤ 1 := fun π _ =>
    ⟨shortW_nonneg _ ag G ε τ π _ _ y a, shortW_le_one _ ag G ε hT τ π _ _ y a⟩
  have h5 : ∀ π ∈ S.allProfiles, Tendsto (fun b => m b π) (nbhd0 T) (𝓝 (m0 π)) := fun π _ =>
    tendsto_membW ag G hT x hz τ π r
  have h6 : ∀ π ∈ S.allProfiles, m0 π ≠ 0 → Tendsto (fun b => d b π) (nbhd0 T) (𝓝 (d0 π)) := by
    intro π _ hm
    have hm' : cellMass ownerInfo ag G T τ π r x ≠ 0 := fun e => hm (by simp [hm0, membW, e])
    exact tendsto_shortW ag G ε hT x τ π r
      (lt_of_le_of_ne (cellMass_nonneg ownerInfo ag G τ π r x) (Ne.symm hm')) y a
  exact tendsto_fuzzyMax S.allProfiles m d m0 d0 h1 h2 h3 h4 h5 h6

theorem tendsto_riskZ_eodksuw (x : Path T) (hz : 0 < zStar ownerInfo ag G T x) (τ : Profile S)
    (r : Res T) (s : Step x.subtree) :
    Tendsto (fun b : Nbr0 T => riskZ_eodksuw ownerInfo ag G ε b.1.1 τ (b.1.2.resFwd r)
        (b.1.2.transport x) ((b.1.2.sub x).stepFwd s))
      (nbhd0 T) (𝓝 (riskZ_eodksuw ownerInfo ag G ε T τ r x s)) := by
  rcases hs : s.actAt with _ | ⟨y, a⟩
  · rw [riskZ_eodksuw_eq_zero_of_actAt_none ownerInfo ag G ε τ r x s hs]
    exact tendsto_const_nhds.congr fun b => (riskZ_eodksuw_eq_zero_of_actAt_none ownerInfo ag G ε τ _ _ _
      (((b.1.2.sub x).actAt_stepFwd s).trans hs)).symm
  · rw [riskZ_eodksuw_eq_dec ownerInfo ag G ε τ r x s hs]
    exact (tendsto_riskZ_eodksuw_Dec ag G ε hT x hz τ r y a).congr fun b => (riskZ_eodksuw_eq_dec ownerInfo ag G ε τ
      _ _ _ (((b.1.2.sub x).actAt_stepFwd s).trans hs)).symm

omit hT in
theorem Rf_eodksuw_transport {T' : GTree S O K} (hs : T.SameShape T') (p : Path T) :
    Rf_eodksuw ownerInfo ag G ε T' (hs.transport p) =
      lmax (fun s => pmax fun τ => rmax T fun r =>
        riskZ_eodksuw ownerInfo ag G ε T' τ (hs.resFwd r) (hs.transport p) ((hs.sub p).stepFwd s))
        (Step.all p.subtree) := by
  unfold Rf_eodksuw stepMax
  rw [(hs.sub p).stepAll_eq, lmax_map']
  refine lmax_congr _ fun s _ => ?_
  unfold rho_eodksuw
  refine pmax_congr fun τ => ?_
  exact (rmax_comp_surj hs.resFwd_surj _).symm

omit hT in
theorem Rb_eodksuw_transport {T' : GTree S O K} (hs : T.SameShape T') (p : Path T) :
    Rb_eodksuw ownerInfo ag G ε T' (hs.transport p) =
      pmax fun τ => rmax T fun r => pathSum ag G T (fun x s =>
        riskZ_eodksuw ownerInfo ag G ε T' τ (hs.resFwd r) (hs.transport x) ((hs.sub x).stepFwd s)) p := by
  unfold Rb_eodksuw
  refine pmax_congr fun τ => ?_
  rw [← rmax_comp_surj hs.resFwd_surj]
  exact rmax_congr fun r => pathSum_transport ag G hs _ p

theorem tendsto_Rf_eodksuw (p : Path T) (hp : 0 < p.prob) :
    Tendsto (fun b : Nbr0 T => Rf_eodksuw ownerInfo ag G ε b.1.1 (b.1.2.transport p)) (nbhd0 T)
      (𝓝 (Rf_eodksuw ownerInfo ag G ε T p)) := by
  refine Tendsto.congr (fun b => (Rf_eodksuw_transport ag G ε b.1.2 p).symm) ?_
  unfold Rf_eodksuw stepMax rho_eodksuw
  exact tendsto_lmax _ _ _ fun s _ => tendsto_pmax _ _ fun τ => tendsto_rmax _ _ fun r =>
    tendsto_riskZ_eodksuw ag G ε hT p (zStar_pos ag G hT p hp) τ r s

omit hT in
/-- path sums converge if the terms at the group's prefixes do -/
theorem tendsto_pathSum_prefixes {β : Type*} {L : Filter β}
    (Δ : β → (q : Path T) → Step q.subtree → K) (Δ0 : (q : Path T) → Step q.subtree → K)
    (p : Path T) (H : ∀ x ∈ p.prefixes, Tendsto (fun b => Δ b x.1 x.2) L (𝓝 (Δ0 x.1 x.2))) :
    Tendsto (fun b => pathSum ag G T (Δ b) p) L (𝓝 (pathSum ag G T Δ0 p)) := by
  unfold pathSum
  refine tendsto_list_sum _ fun x hx => ?_
  by_cases hg : x.1.subtree.isGdec ag G = true
  · simp only [hg, ite_true]
    exact H x hx
  · simp only [hg]
    exact tendsto_const_nhds

theorem tendsto_Rb_eodksuw (p : Path T) (hp : 0 < p.prob) :
    Tendsto (fun b : Nbr0 T => Rb_eodksuw ownerInfo ag G ε b.1.1 (b.1.2.transport p)) (nbhd0 T)
      (𝓝 (Rb_eodksuw ownerInfo ag G ε T p)) := by
  refine Tendsto.congr (fun b => (Rb_eodksuw_transport ag G ε b.1.2 p).symm) ?_
  unfold Rb_eodksuw
  exact tendsto_pmax _ _ fun τ => tendsto_rmax _ _ fun r => tendsto_pathSum_prefixes ag G _ _ p
    fun x hx => tendsto_riskZ_eodksuw ag G ε hT x.1
      (zStar_pos ag G hT x.1 (Path.prob_pos_of_mem_prefixes hT p hp x hx)) τ r x.2

end limits

end topo

/-! ### The axiom -/

namespace RF

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-- (PContReach) continuity in the chance probabilities at every probability vector at which
the evaluated position has positive probability: zero probabilities are allowed anywhere,
before and after the perturbation -/
def PContReach : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T), 0 < p.prob → ∀ (δ : K), 0 < δ →
    ∃ η : K, 0 < η ∧ ∀ (T' : GTree S O K) (h : T.SameShape T'), T'.WF → h.dist < η →
      |R.Rb S ag T' ε G (h.transport p) - R.Rb S ag T ε G p| < δ ∧
        |R.Rf S ag T' ε G (h.transport p) - R.Rf S ag T ε G p| < δ

/-- (PContJ) implies (PContReach) -/
theorem PContReach_of_PContJ (h : R.PContJ) : R.PContReach :=
  fun S ag T hT ε _ G p _ δ hδ => h S ag T hT ε G p δ hδ

theorem Path.prob_pos_of_posProb : ∀ {t : GTree S O K}, t.PosProb → ∀ q : Path t, 0 < q.prob
  | _, _, .here => one_pos
  | .decision _ _, h, .cons (.dec a) q => Path.prob_pos_of_posProb (h.decision a) q
  | .ambiguity _ _, h, .cons (.amb i) q => Path.prob_pos_of_posProb (h.ambiguity i) q
  | .chance _ _ _, h, .cons (.chn j) q =>
      mul_pos (h.chance.1 j) (Path.prob_pos_of_posProb (h.chance.2 j) q)

/-- (PContReach) implies (PCont⁺): on a positive tree every position has positive
probability -/
theorem PContPos_of_PContReach (h : R.PContReach) : R.PContPos :=
  fun S ag T hT hP ε _ G p δ hδ => by
    obtain ⟨η, hη, H⟩ := h S ag T hT ε G p (Path.prob_pos_of_posProb hP p) δ hδ
    exact ⟨η, hη, fun T' h' hT' _ hd => H T' h' hT' hd⟩

section topoR
variable [TopologicalSpace K] [OrderTopology K]

/-- convergence along `nbhd0` at the positions of positive probability gives (PContReach) -/
theorem PContReach_of_tendsto
    (H : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
      ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T), 0 < p.prob →
      Tendsto (fun x : Nbr0 T => R.Rb S ag x.1.1 ε G (x.1.2.transport p)) (nbhd0 T)
          (𝓝 (R.Rb S ag T ε G p)) ∧
        Tendsto (fun x : Nbr0 T => R.Rf S ag x.1.1 ε G (x.1.2.transport p)) (nbhd0 T)
          (𝓝 (R.Rf S ag T ε G p))) :
    R.PContReach := by
  intro I O _ S ag T hT ε _ G p hp δ hδ
  obtain ⟨h1, h2⟩ := H S ag T hT ε G p hp
  obtain ⟨η1, hη1, H1⟩ := tendsto_nbhd0_iff.1 h1 δ hδ
  obtain ⟨η2, hη2, H2⟩ := tendsto_nbhd0_iff.1 h2 δ hδ
  refine ⟨min η1 η2, lt_min hη1 hη2, fun T' h hT' hd => ?_⟩
  exact ⟨H1 ⟨⟨T', h⟩, hT'⟩ (hd.trans_le (min_le_left _ _)),
    H2 ⟨⟨T', h⟩, hT'⟩ (hd.trans_le (min_le_right _ _))⟩

theorem tendsto_of_PContReach (hR : R.PContReach) {I O : Type} [DecidableEq I] (S : Sig)
    (ag : OwnerMap S I) (T : GTree S O K) (hT : T.WF) (ε : Event O) [DecidablePred ε]
    (G : Group I) (p : Path T) (hp : 0 < p.prob) :
    Tendsto (fun x : Nbr0 T => R.Rb S ag x.1.1 ε G (x.1.2.transport p)) (nbhd0 T)
        (𝓝 (R.Rb S ag T ε G p)) ∧
      Tendsto (fun x : Nbr0 T => R.Rf S ag x.1.1 ε G (x.1.2.transport p)) (nbhd0 T)
        (𝓝 (R.Rf S ag T ε G p)) := by
  refine ⟨tendsto_nbhd0_iff.2 fun δ hδ => ?_, tendsto_nbhd0_iff.2 fun δ hδ => ?_⟩
  · obtain ⟨η, hη, H⟩ := hR S ag T hT ε G p hp δ hδ
    exact ⟨η, hη, fun x hx => (H x.1.1 x.1.2 x.2 hx).1⟩
  · obtain ⟨η, hη, H⟩ := hR S ag T hT ε G p hp δ hδ
    exact ⟨η, hη, fun x hx => (H x.1.1 x.1.2 x.2 hx).2⟩

/-- the atom closure preserves (PContReach): the unions of atoms only depend on the shape -/
theorem atomClosure_PContReach_aux (hR : R.PContReach) : R.atomClosure.PContReach := by
  refine R.atomClosure.PContReach_of_tendsto fun S ag T hT ε _ G p hp => ⟨?_, ?_⟩
  · have e : (fun x : Nbr0 T => R.atomClosure.Rb S ag x.1.1 ε G (x.1.2.transport p)) =
        fun x => (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
          fun M => R.Rb S (agFict ag M) x.1.1 ε {none} (x.1.2.transport p) :=
      funext fun x => Finset.sup'_congr ⟨∅, empty_mem_atomSets ag _ G⟩ (x.1.2.atomSets_eq ag G)
        fun _ _ => rfl
    rw [e]
    exact Filter.Tendsto.finset_sup'_nhds_apply _ fun M _ =>
      (R.tendsto_of_PContReach hR S (agFict ag M) T hT ε {none} p hp).1
  · have e : (fun x : Nbr0 T => R.atomClosure.Rf S ag x.1.1 ε G (x.1.2.transport p)) =
        fun x => (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
          fun M => R.Rf S (agFict ag M) x.1.1 ε {none} (x.1.2.transport p) :=
      funext fun x => Finset.sup'_congr ⟨∅, empty_mem_atomSets ag _ G⟩ (x.1.2.atomSets_eq ag G)
        fun _ _ => rfl
    rw [e]
    exact Filter.Tendsto.finset_sup'_nhds_apply _ fun M _ =>
      (R.tendsto_of_PContReach hR S (agFict ag M) T hT ε {none} p hp).2

end topoR

/-- the atom closure preserves (PContReach) -/
theorem atomClosure_PContReach (hR : R.PContReach) : R.atomClosure.PContReach := by
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  exact @RF.atomClosure_PContReach_aux K _ _ _ R _ _ hR

end RF

/-- **PLW has (PContReach)**, over every Archimedean ordered field -/
theorem eodksuw_PContReach [Archimedean K] : (eodksuw (ownerInfos K)).PContReach := by
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  refine @RF.PContReach_of_tendsto K _ _ _ _ _ _ ?_
  intro I O _ S ag T hT ε _ G p hp
  exact ⟨tendsto_Rb_eodksuw ag G ε hT p hp, tendsto_Rf_eodksuw ag G ε hT p hp⟩

/-- **so does PLW.t** -/
theorem eodksuw_t_PContReach [Archimedean K] : (eodksuw_t K).PContReach :=
  (eodksuw (ownerInfos K)).atomClosure_PContReach eodksuw_PContReach

theorem eodksuw_PContPos [Archimedean K] : (eodksuw (ownerInfos K)).PContPos :=
  RF.PContPos_of_PContReach _ eodksuw_PContReach
theorem eodksuw_t_PContPos [Archimedean K] : (eodksuw_t K).PContPos := RF.PContPos_of_PContReach _ eodksuw_t_PContReach

/-! Over the reals -/

theorem eodksuw_PContReach_real : (eodksuw (ownerInfos ℝ)).PContReach := eodksuw_PContReach
theorem eodksuw_t_PContReach_real : (eodksuw_t ℝ).PContReach := eodksuw_t_PContReach
theorem eodksuw_PContPos_real : (eodksuw (ownerInfos ℝ)).PContPos := eodksuw_PContPos
theorem eodksuw_t_PContPos_real : (eodksuw_t ℝ).PContPos := eodksuw_t_PContPos

/-! ### eodpsuw and eodpsuw.t jump at a position of positive probability -/

namespace Examples.ZeroReach

/-- `U1` in `T p` -/
def vU1T (p : K) : Path (T p) := .cons (.chn none) .here

/-- the scenario in which the outsider `j` ends the game -/
def τEnd : Profile Sg := Function.update Sg.defaultProfile none (some 0)

theorem cls_vu2 (p : K) :
    ((ownerInfo : InfoModel (Fin 2) Sg (Fin 6) K).cls (T p) ag G (vu2 p)).dedup = [vU1T p, vu2 p] :=
  rfl

/-- if `j` ends the game, the cell of `u2` is `{U1}`, for every `p > 0` -/
theorem cellE_end (p : K) (hp : 0 < p) (h : Profile Sg) (r : Res (T p)) :
    cellE ownerInfo ag G (T p) τEnd h r (vu2 p) = [vU1T p] := by
  unfold cellE
  rw [cls_vu2]
  have hπ : combine ag G h τEnd none = some 0 := by simp [combine, ag, G, τEnd]
  have e1 : Path.reachP (combine ag G h τEnd) r (vU1T p) = true := by
    show (decide (0 < pv p none) && Path.reachP (combine ag G h τEnd) (r none) .here) = true
    simp [pv, hp, Path.reachP]
  have e2 : Path.reachP (combine ag G h τEnd) r (vu2 p) = false := by
    show (decide (0 < pv p (some 0)) && (decide (combine ag G h τEnd none = none) &&
      Path.reachP (combine ag G h τEnd) (r (some 0) none) .here)) = false
    rw [hπ]
    simp
  rw [List.filter_cons, List.filter_cons, List.filter_nil, e1, e2]
  rfl

theorem likeAt_vU1T (p : K) (σ τ : Profile Sg) (r : Res (T p)) :
    likeAt ag G MinProb.ε σ τ (T p) r (vU1T p) =
      like ag G MinProb.ε σ Sg.defaultProfile U1 (Res.default U1) := by
  show like ag G MinProb.ε σ τ U1 (r none) = _
  simp only [like, U1, ag, G]
  generalize σ (some 0) = b
  fin_cases b <;> rfl

/-- `U1` over `ℚ` and over `K` -/
def shU1 : (U1 : GTree Sg (Fin 6) ℚ).SameShape (U1 : GTree Sg (Fin 6) K) :=
  show (GTree.decision (S := Sg) (some 0) ![.outcome 2, .outcome 5] : GTree Sg (Fin 6) ℚ).SameShape
    (GTree.decision (S := Sg) (some 0) ![.outcome 2, .outcome 5] : GTree Sg (Fin 6) K) from
  GTree.SameShape.decision (S := Sg) (O := Fin 6) (K := ℚ) (L := K) (some 0) fun (a : Fin 2) => match a with
    | 0 => .outcome 2
    | 1 => .outcome 5

theorem shU1_isMap : (shU1 (K := K)).IsMap (Rat.castHom K) := fun a => by
  fin_cases a <;> exact True.intro

theorem resFwd_default_U1 :
    (shU1 (K := K)).resFwd (Res.default (U1 : GTree Sg (Fin 6) ℚ)) = Res.default U1 := by
  funext a
  fin_cases a <;> rfl

/-- the risk term of action `1` at `U1`, over every ordered field -/
theorem term_U1_K :
    (pmin fun σ : Profile Sg => like ag G MinProb.ε (Function.update σ (some 0) 1)
        Sg.defaultProfile (U1 : GTree Sg (Fin 6) K) (Res.default U1)) -
      (pmin fun σ : Profile Sg => like ag G MinProb.ε σ Sg.defaultProfile
        (U1 : GTree Sg (Fin 6) K) (Res.default U1)) = 1 := by
  have e := fun σ τ => like_isMap ag G MinProb.ε (Rat.castHom K) σ τ shU1 shU1_isMap
    (Res.default (U1 : GTree Sg (Fin 6) ℚ))
  simp only [resFwd_default_U1] at e
  have hmono : Monotone (Rat.castHom K) := Rat.cast_strictMono.monotone
  simp only [e]
  rw [pmin_map hmono (map_zero _), pmin_map hmono (map_zero _),
    ← map_sub, term_U1, map_one]

/-- eodpsuw's value at `u2` for every `p ∈ (0, 1)`: in the scenario in which `j` ends the game
the cell of `u2` is `{U1}`, whatever `p` is -/
theorem one_le_Rf_eodpsuw_zeroReach (p : K) (hp : 0 < p) :
    1 ≤ Rf_eodpsuw ownerInfo ag G MinProb.ε (T p) (vu2 p) := by
  rw [Rf_eodpsuw_eq_lmax ownerInfo ag G MinProb.ε (vu2 p) (rfl : (vu2 p).subtree.label? = some (some 0))]
  refine le_trans ?_ (le_lmax (rho_eodpsuw_Dec ownerInfo ag G MinProb.ε (vu2 p) (some 0))
    (Ix.mem_elems _ (1 : Fin 2)))
  refine le_trans ?_ (le_pmax_rmax
    (fun τ r => riskZ_eodpsuw_Dec ownerInfo ag G MinProb.ε (T p) τ r (vu2 p) (some 0) 1) τEnd
    (Res.default (T p)))
  have hc := cellE_end p hp Sg.defaultProfile (Res.default (T p))
  have hmem : Sg.defaultProfile ∈ pastsE ownerInfo ag G (T p) τEnd (Res.default (T p)) (vu2 p) :=
    (mem_pastsE ownerInfo ag G).2 (by rw [hc]; exact List.cons_ne_nil _ _)
  refine le_trans (le_of_eq ?_) (le_lmax _ hmem)
  simp only [cellLike_singleton ownerInfo ag G MinProb.ε hc, likeAt_vU1T]
  exact term_U1_K.symm

theorem prob_vu2_zero : 0 < (vu2 (0 : ℚ)).prob := by decide +kernel

theorem Rf_eodpsuw_zeroReach_zero : Rf_eodpsuw ownerInfo ag G MinProb.ε (T (0 : ℚ)) (vu2 (0 : ℚ)) = 0 := by decide +kernel

/-- a uniform lower bound for `p ∈ (0, 1)` and the value at `p = 0` contradict (PContReach) at
`u2`, which has probability `1` in `T 0` -/
theorem not_PContReach_of_values (R : RF ℚ) (hR : R.PContReach) (c : ℚ) (hc : 0 < c)
    (hL : ∀ p : ℚ, 0 < p → p < 1 → c ≤ R.Rf Sg ag (T p) MinProb.ε G (vu2 p))
    (h0 : R.Rf Sg ag (T (0 : ℚ)) MinProb.ε G (vu2 (0 : ℚ)) ≤ 0) : False := by
  obtain ⟨η, hη, hη'⟩ := hR Sg ag (T (0 : ℚ)) wfT0 MinProb.ε G (vu2 (0 : ℚ)) prob_vu2_zero (c / 2) (by linarith)
  set p : ℚ := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (T p) (shape p) (wfT p hp0.le hp1.le) hd).2
  rw [transport_shape] at h2
  have h3 := hL p hp0 hp1
  have h4 := (abs_lt.1 h2).2
  linarith

end Examples.ZeroReach

open Examples Examples.ZeroReach in
/-- **eodpsuw violates (PContReach)**: in the residual-jump tree `u2` has probability `1 − p`, and
`R_f(u2)` is at least `1` for `p ∈ (0, 1)` and `0` at `p = 0` (PLW gives `p`) -/
theorem eodpsuw_not_PContReach : ¬ (eodpsuw (ownerInfos ℚ)).PContReach := fun hR =>
  not_PContReach_of_values _ hR 1 one_pos (fun p hp _ => one_le_Rf_eodpsuw_zeroReach p hp)
    Rf_eodpsuw_zeroReach_zero.le

open Examples Examples.ZeroReach in
/-- **so does eodpsuw.t** (one label, so it agrees with eodpsuw) -/
theorem eodpsuw_t_not_PContReach : ¬ (eodpsuw_t ℚ).PContReach := fun hR =>
  not_PContReach_of_values _ hR 1 one_pos
    (fun p hp _ => (RF.atomClosure_Rf_card _ eodpsuw_ownOnly (eodpsuw_tame _) ag (T p) MinProb.ε
      labels_card (vu2 p)).symm ▸ one_le_Rf_eodpsuw_zeroReach p hp)
    ((RF.atomClosure_Rf_card _ eodpsuw_ownOnly (eodpsuw_tame _) ag (T (0 : ℚ)) MinProb.ε labels_card
      (vu2 (0 : ℚ))).trans Rf_eodpsuw_zeroReach_zero).le

end Responsibility
