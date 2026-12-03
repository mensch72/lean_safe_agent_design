import Responsibility.Results.ClaimsHookQik
import Responsibility.Results.Cap
import Responsibility.Results.CastWeighted

set_option linter.unusedSectionVars false

/-!
# The ten measures of the radar figure on the running example (`paper_v2/supplement/S9_running.tex`)

The values that tell the ten measures of Fig. 1 apart on the hook trees (`Examples/Hook.lean`):
Heitzig and Hiller's `clbodm`, `lbods`, `quwods`, `odquws`, `odquwns` and our `eodpsuw.t`,
`eodksuw.t`, `eodpsuw`, `odrsuw.t`, `eodpsuw.tv`.

* Symbolic, for every `q`:
  - `eodksuw_t_eq_eodpsuw_t_B`: with the board every label occurs once (complete information), so
    the memberships of eodksuw are crisp and eodksuw.t is eodpsuw.t there, at every position and for
    every group, also for the fictitious groups of the atom closure;
  - `eodpsuw_tv_hook_table`: the cap changes no value of the table of the text (all are `≤ 1`):
    the engineer's `q`, `{i, k}`'s `q` at `v6`, and the `0`/`1` values of the groups without `i`.
* At `q = 2/3` (the figure's value), by kernel computation over `ℚ` and cast to every ordered
  field `K` (`castB`, `castN` and the `*_isCast` lemmas):
  - `hook_clbodm`, `hook_lbods`: strict causation and guaranteed likelihood charge neither `i`
    nor `j` at harmful outcomes (harm is never certain after their choices, since `k` can still
    report) and charge `k` `1` where it stayed or exploited; `clbodm` has no forward value,
    `lbods` charges `k` forward `1` at its node;
  - `hook_quwods`: the minimax likelihood does not change with `j`'s choice (`k` can bring harm
    after either), so `j` gets `0` and `{i, j}` gets `q`; `{i, k}` gets `0` at `v6`;
  - `hook_odquws`: the risks of `i` and `j` are added: `{i, j}` gets `1 + q = 5/3` at `v6`;
  - `hook_odquwns`: negligence subtracts the least risk of the alternatives: with the board both
    of `j`'s choices risk `1`, so `j` gets `0` (also at `v3`); without the board `j` gets `1` at
    `v6` and `{i, j}` `5/3`;
  - `hook_eodpsuw_t`: eodpsuw.t's values at these cells (`{j}`: `1` at `v6`, `v8`; `{i, j}`: `1`
    at `v6`; `{k}`: `1` at `v4` without the board).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Examples.Hook

/-- the further groups -/
def Gij : Finset (Fin 3) := {0, 1}

/-- the further outcomes without the board -/
def v8NK (q : K) : Path (TNK q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 1) (.cons (.dec 2) .here)))
abbrev v8N (q : ℚ) : Path (TN q) := v8NK q

theorem twoThirds_eq : (2/3 : K) = ((2/3 : ℚ) : K) := by push_cast; ring

/-! ### Lifting kernel values at `q = 2/3` to every ordered field -/

theorem liftB {R : RF ℚ} {R' : RF K} (hc : R.IsCast (Rat.castHom K) R') (G : Finset (Fin 3))
    (x : Path (TBK (2/3 : ℚ))) (y : Path (TBK (2/3 : K)))
    (hy : (shBX (2/3) (2/3 : K)).transport x = y) {c : ℚ}
    (h : R.Rb SgB agB (TBK (2/3)) ε G x = c) : R'.Rb SgB agB (TBK (2/3 : K)) ε G y = (c : K) := by
  rw [← hy, castB hc G (2/3) (2/3 : K) twoThirds_eq x, h]

theorem liftN {R : RF ℚ} {R' : RF K} (hc : R.IsCast (Rat.castHom K) R') (G : Finset (Fin 3))
    (x : Path (TNK (2/3 : ℚ))) (y : Path (TNK (2/3 : K)))
    (hy : (shNX (2/3) (2/3 : K)).transport x = y) {c : ℚ}
    (h : R.Rb SgN agN (TNK (2/3)) ε G x = c) : R'.Rb SgN agN (TNK (2/3 : K)) ε G y = (c : K) := by
  rw [← hy, castN hc G (2/3) (2/3 : K) twoThirds_eq x, h]

theorem liftBf {R : RF ℚ} {R' : RF K} (hc : R.IsCast (Rat.castHom K) R') (G : Finset (Fin 3))
    (x : Path (TBK (2/3 : ℚ))) (y : Path (TBK (2/3 : K)))
    (hy : (shBX (2/3) (2/3 : K)).transport x = y) {c : ℚ}
    (h : R.Rf SgB agB (TBK (2/3)) ε G x = c) : R'.Rf SgB agB (TBK (2/3 : K)) ε G y = (c : K) := by
  rw [← hy, (hc SgB agB _ _ (shBX (2/3) (2/3 : K)) (shBX_isMap _ _ twoThirds_eq) ε G x).2, h]; rfl

theorem liftNf {R : RF ℚ} {R' : RF K} (hc : R.IsCast (Rat.castHom K) R') (G : Finset (Fin 3))
    (x : Path (TNK (2/3 : ℚ))) (y : Path (TNK (2/3 : K)))
    (hy : (shNX (2/3) (2/3 : K)).transport x = y) {c : ℚ}
    (h : R.Rf SgN agN (TNK (2/3)) ε G x = c) : R'.Rf SgN agN (TNK (2/3 : K)) ε G y = (c : K) := by
  rw [← hy, (hc SgN agN _ _ (shNX (2/3) (2/3 : K)) (shNX_isMap _ _ twoThirds_eq) ε G x).2, h]; rfl

local notation "κ" => Rat.castHom K
local notation "hκ" => (castQ_strictMono (K := K))

/-! ### Kernel computations at `q = 2/3` -/

section kernel

-- clbodm and lbods: harm is never certain after `i`'s or `j`'s choice
theorem clbodm_i_v5_23 : (clbodm ℚ).Rb SgB agB (TB (2/3)) ε Gi (v5 _) = 0 := by decide +kernel
theorem clbodm_j_v8_23 : (clbodm ℚ).Rb SgB agB (TB (2/3)) ε Gj (v8 _) = 0 := by decide +kernel
theorem clbodm_k_v7_23 : (clbodm ℚ).Rb SgB agB (TB (2/3)) ε Gk (v7 _) = 1 := by decide +kernel
theorem clbodm_iN_v5_23 : (clbodm ℚ).Rb SgN agN (TN (2/3)) ε Gi (v5N _) = 0 := by decide +kernel
theorem clbodm_jN_v8_23 : (clbodm ℚ).Rb SgN agN (TN (2/3)) ε Gj (v8N _) = 0 := by decide +kernel
theorem clbodm_kN_v7_23 : (clbodm ℚ).Rb SgN agN (TN (2/3)) ε Gk (v7N _) = 1 := by decide +kernel
theorem lbods_i_v5_23 : (lbods ℚ).Rb SgB agB (TB (2/3)) ε Gi (v5 _) = 0 := by decide +kernel
theorem lbods_j_v8_23 : (lbods ℚ).Rb SgB agB (TB (2/3)) ε Gj (v8 _) = 0 := by decide +kernel
theorem lbods_k_v7_23 : (lbods ℚ).Rb SgB agB (TB (2/3)) ε Gk (v7 _) = 1 := by decide +kernel
theorem lbods_k_fwd_23 : (lbods ℚ).Rf SgB agB (TB (2/3)) ε Gk (pK2 _) = 1 := by decide +kernel
theorem lbods_iN_v5_23 : (lbods ℚ).Rb SgN agN (TN (2/3)) ε Gi (v5N _) = 0 := by decide +kernel
theorem lbods_jN_v8_23 : (lbods ℚ).Rb SgN agN (TN (2/3)) ε Gj (v8N _) = 0 := by decide +kernel
theorem lbods_kN_v7_23 : (lbods ℚ).Rb SgN agN (TN (2/3)) ε Gk (v7N _) = 1 := by decide +kernel
theorem lbods_kN_fwd_23 : (lbods ℚ).Rf SgN agN (TN (2/3)) ε Gk (pK2N _) = 1 := by decide +kernel

-- quwods
theorem quwods_i_v5_23 : (quwods (ownerInfos ℚ)).Rb SgB agB (TB (2/3)) ε Gi (v5 _) = 2/3 := by
  decide +kernel
theorem quwods_j_v6_23 : (quwods (ownerInfos ℚ)).Rb SgB agB (TB (2/3)) ε Gj (v6 _) = 0 := by
  decide +kernel
theorem quwods_ij_v6_23 : (quwods (ownerInfos ℚ)).Rb SgB agB (TB (2/3)) ε Gij (v6 _) = 2/3 := by
  decide +kernel
theorem quwods_ik_v6_23 : (quwods (ownerInfos ℚ)).Rb SgB agB (TB (2/3)) ε Gik (v6 _) = 0 := by
  decide +kernel
theorem quwods_jN_v6_23 : (quwods (ownerInfos ℚ)).Rb SgN agN (TN (2/3)) ε Gj (v6N _) = 0 := by
  decide +kernel
theorem quwods_ijN_v6_23 : (quwods (ownerInfos ℚ)).Rb SgN agN (TN (2/3)) ε Gij (v6N _) = 2/3 := by
  decide +kernel
theorem quwods_ikN_v6_23 : (quwods (ownerInfos ℚ)).Rb SgN agN (TN (2/3)) ε Gik (v6N _) = 0 := by
  decide +kernel

-- odquws
theorem odquws_j_v3_23 : (odquws (ownerInfos ℚ)).Rb SgB agB (TB (2/3)) ε Gj (v3 _) = 1 := by
  decide +kernel
theorem odquws_ij_v6_23 : (odquws (ownerInfos ℚ)).Rb SgB agB (TB (2/3)) ε Gij (v6 _) = 5/3 := by
  decide +kernel
theorem odquws_ik_v6_23 : (odquws (ownerInfos ℚ)).Rb SgB agB (TB (2/3)) ε Gik (v6 _) = 0 := by
  decide +kernel
theorem odquws_ijN_v6_23 : (odquws (ownerInfos ℚ)).Rb SgN agN (TN (2/3)) ε Gij (v6N _) = 5/3 := by
  decide +kernel
theorem odquws_ikN_v6_23 : (odquws (ownerInfos ℚ)).Rb SgN agN (TN (2/3)) ε Gik (v6N _) = 0 := by
  decide +kernel

-- odquwns
theorem odquwns_j_v3_23 : (odquwns (ownerInfos ℚ)).Rb SgB agB (TB (2/3)) ε Gj (v3 _) = 0 := by
  decide +kernel
theorem odquwns_j_v6_23 : (odquwns (ownerInfos ℚ)).Rb SgB agB (TB (2/3)) ε Gj (v6 _) = 0 := by
  decide +kernel
theorem odquwns_ij_v6_23 : (odquwns (ownerInfos ℚ)).Rb SgB agB (TB (2/3)) ε Gij (v6 _) = 2/3 := by
  decide +kernel
theorem odquwns_jN_v6_23 : (odquwns (ownerInfos ℚ)).Rb SgN agN (TN (2/3)) ε Gj (v6N _) = 1 := by
  decide +kernel
theorem odquwns_ijN_v6_23 : (odquwns (ownerInfos ℚ)).Rb SgN agN (TN (2/3)) ε Gij (v6N _) = 5/3 := by
  decide +kernel

-- odrsuw.t (= eodpsuw.t on the hook trees)
theorem odrsuw_t_j_v8_23 : (odrsuw_t ℚ).Rb SgB agB (TB (2/3)) ε Gj (v8 _) = 1 := by decide +kernel
theorem odrsuw_t_ij_v6_23 : (odrsuw_t ℚ).Rb SgB agB (TB (2/3)) ε Gij (v6 _) = 1 := by decide +kernel
theorem odrsuw_t_jN_v6_23 : (odrsuw_t ℚ).Rb SgN agN (TN (2/3)) ε Gj (v6N _) = 1 := by decide +kernel
theorem odrsuw_t_jN_v8_23 : (odrsuw_t ℚ).Rb SgN agN (TN (2/3)) ε Gj (v8N _) = 1 := by decide +kernel
theorem odrsuw_t_ijN_v6_23 : (odrsuw_t ℚ).Rb SgN agN (TN (2/3)) ε Gij (v6N _) = 1 := by decide +kernel
theorem odrsuw_t_kN_v4_23 : (odrsuw_t ℚ).Rb SgN agN (TN (2/3)) ε Gk (v4N _) = 1 := by decide +kernel

end kernel

/-! ### Heitzig and Hiller's five measures at `q = 2/3`, over every ordered field -/

/-- **clbodm** (strict causation): `0` for `i` at `v5` and for `j` at `v8` (harm never became
certain right after their choices), `1` for `k` at `v7`; with and without the board -/
theorem hook_clbodm :
    (clbodm K).Rb SgB agB (TBK (2/3)) ε Gi (v5K (2/3)) = 0 ∧
      (clbodm K).Rb SgB agB (TBK (2/3)) ε Gj (v8K (2/3)) = 0 ∧
      (clbodm K).Rb SgB agB (TBK (2/3)) ε Gk (v7K (2/3)) = 1 ∧
      (clbodm K).Rb SgN agN (TNK (2/3)) ε Gi (v5NK (2/3)) = 0 ∧
      (clbodm K).Rb SgN agN (TNK (2/3)) ε Gj (v8NK (2/3)) = 0 ∧
      (clbodm K).Rb SgN agN (TNK (2/3)) ε Gk (v7NK (2/3)) = 1 ∧
      (clbodm K).Rf SgB agB (TBK (2/3)) ε Gk (pK2K (2/3)) = 0 := by
  have hc : (clbodm ℚ).IsCast κ (clbodm K) := clbodm_isCast κ hκ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simpa using liftB hc Gi _ (v5K _) rfl clbodm_i_v5_23
  · simpa using liftB hc Gj _ (v8K _) rfl clbodm_j_v8_23
  · simpa using liftB hc Gk _ (v7K _) rfl clbodm_k_v7_23
  · simpa using liftN hc Gi _ (v5NK _) rfl clbodm_iN_v5_23
  · simpa using liftN hc Gj _ (v8NK _) rfl clbodm_jN_v8_23
  · simpa using liftN hc Gk _ (v7NK _) rfl clbodm_kN_v7_23

/-- **lbods** (guaranteed likelihood): the backward values of clbodm at these cells, and a
forward value `1` for `k` at its node after `j` exploited (clbodm: `0`) -/
theorem hook_lbods :
    (lbods K).Rb SgB agB (TBK (2/3)) ε Gi (v5K (2/3)) = 0 ∧
      (lbods K).Rb SgB agB (TBK (2/3)) ε Gj (v8K (2/3)) = 0 ∧
      (lbods K).Rb SgB agB (TBK (2/3)) ε Gk (v7K (2/3)) = 1 ∧
      (lbods K).Rf SgB agB (TBK (2/3)) ε Gk (pK2K (2/3)) = 1 ∧
      (lbods K).Rb SgN agN (TNK (2/3)) ε Gi (v5NK (2/3)) = 0 ∧
      (lbods K).Rb SgN agN (TNK (2/3)) ε Gj (v8NK (2/3)) = 0 ∧
      (lbods K).Rb SgN agN (TNK (2/3)) ε Gk (v7NK (2/3)) = 1 ∧
      (lbods K).Rf SgN agN (TNK (2/3)) ε Gk (pK2NK (2/3)) = 1 := by
  have hc : (lbods ℚ).IsCast κ (lbods K) := lbods_isCast κ hκ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using liftB hc Gi _ (v5K _) rfl lbods_i_v5_23
  · simpa using liftB hc Gj _ (v8K _) rfl lbods_j_v8_23
  · simpa using liftB hc Gk _ (v7K _) rfl lbods_k_v7_23
  · simpa using liftBf hc Gk _ (pK2K _) rfl lbods_k_fwd_23
  · simpa using liftN hc Gi _ (v5NK _) rfl lbods_iN_v5_23
  · simpa using liftN hc Gj _ (v8NK _) rfl lbods_jN_v8_23
  · simpa using liftN hc Gk _ (v7NK _) rfl lbods_kN_v7_23
  · simpa using liftNf hc Gk _ (pK2NK _) rfl lbods_kN_fwd_23

/-- **quwods** (minimax likelihood): `i` gets `q` at `v5`; `j` gets `0` at `v6` and `{i, j}`
gets `q` (not `1`), `{i, k}` gets `0` at `v6`; with and without the board -/
theorem hook_quwods :
    (quwods (ownerInfos K)).Rb SgB agB (TBK (2/3)) ε Gi (v5K (2/3)) = 2/3 ∧
      (quwods (ownerInfos K)).Rb SgB agB (TBK (2/3)) ε Gj (v6K (2/3)) = 0 ∧
      (quwods (ownerInfos K)).Rb SgB agB (TBK (2/3)) ε Gij (v6K (2/3)) = 2/3 ∧
      (quwods (ownerInfos K)).Rb SgB agB (TBK (2/3)) ε Gik (v6K (2/3)) = 0 ∧
      (quwods (ownerInfos K)).Rb SgN agN (TNK (2/3)) ε Gj (v6NK (2/3)) = 0 ∧
      (quwods (ownerInfos K)).Rb SgN agN (TNK (2/3)) ε Gij (v6NK (2/3)) = 2/3 ∧
      (quwods (ownerInfos K)).Rb SgN agN (TNK (2/3)) ε Gik (v6NK (2/3)) = 0 := by
  have hc : (quwods (ownerInfos ℚ)).IsCast κ (quwods (ownerInfos K)) := quwods_isCast κ hκ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using liftB hc Gi _ (v5K _) rfl quwods_i_v5_23
  · simpa using liftB hc Gj _ (v6K _) rfl quwods_j_v6_23
  · simpa using liftB hc Gij _ (v6K _) rfl quwods_ij_v6_23
  · simpa using liftB hc Gik _ (v6K _) rfl quwods_ik_v6_23
  · simpa using liftN hc Gj _ (v6NK _) rfl quwods_jN_v6_23
  · simpa using liftN hc Gij _ (v6NK _) rfl quwods_ijN_v6_23
  · simpa using liftN hc Gik _ (v6NK _) rfl quwods_ikN_v6_23

/-- **odquws** (risk taken, summed): `{i, j}` gets `1 + q = 5/3 > 1` at `v6`, `{i, k}` gets `0`;
with the board `j` gets `1` at `v3` -/
theorem hook_odquws :
    (odquws (ownerInfos K)).Rb SgB agB (TBK (2/3)) ε Gj (v3K (2/3)) = 1 ∧
      (odquws (ownerInfos K)).Rb SgB agB (TBK (2/3)) ε Gij (v6K (2/3)) = 5/3 ∧
      (odquws (ownerInfos K)).Rb SgB agB (TBK (2/3)) ε Gik (v6K (2/3)) = 0 ∧
      (odquws (ownerInfos K)).Rb SgN agN (TNK (2/3)) ε Gij (v6NK (2/3)) = 5/3 ∧
      (odquws (ownerInfos K)).Rb SgN agN (TNK (2/3)) ε Gik (v6NK (2/3)) = 0 := by
  have hc : (odquws (ownerInfos ℚ)).IsCast κ (odquws (ownerInfos K)) := odquws_isCast κ hκ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using liftB hc Gj _ (v3K _) rfl odquws_j_v3_23
  · rw [liftB hc Gij _ (v6K _) rfl odquws_ij_v6_23]; push_cast; ring
  · simpa using liftB hc Gik _ (v6K _) rfl odquws_ik_v6_23
  · rw [liftN hc Gij _ (v6NK _) rfl odquws_ijN_v6_23]; push_cast; ring
  · simpa using liftN hc Gik _ (v6NK _) rfl odquws_ikN_v6_23

/-- **odquwns** (negligence, summed): with the board `j` gets `0` at `v3` and `v6` and `{i, j}`
gets `q` at `v6`; without the board `j` gets `1` and `{i, j}` gets `5/3` at `v6` -/
theorem hook_odquwns :
    (odquwns (ownerInfos K)).Rb SgB agB (TBK (2/3)) ε Gj (v3K (2/3)) = 0 ∧
      (odquwns (ownerInfos K)).Rb SgB agB (TBK (2/3)) ε Gj (v6K (2/3)) = 0 ∧
      (odquwns (ownerInfos K)).Rb SgB agB (TBK (2/3)) ε Gij (v6K (2/3)) = 2/3 ∧
      (odquwns (ownerInfos K)).Rb SgN agN (TNK (2/3)) ε Gj (v6NK (2/3)) = 1 ∧
      (odquwns (ownerInfos K)).Rb SgN agN (TNK (2/3)) ε Gij (v6NK (2/3)) = 5/3 := by
  have hc : (odquwns (ownerInfos ℚ)).IsCast κ (odquwns (ownerInfos K)) := odquwns_isCast κ hκ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using liftB hc Gj _ (v3K _) rfl odquwns_j_v3_23
  · simpa using liftB hc Gj _ (v6K _) rfl odquwns_j_v6_23
  · simpa using liftB hc Gij _ (v6K _) rfl odquwns_ij_v6_23
  · simpa using liftN hc Gj _ (v6NK _) rfl odquwns_jN_v6_23
  · rw [liftN hc Gij _ (v6NK _) rfl odquwns_ijN_v6_23]; push_cast; ring

/-! ### eodpsuw.t at the same cells -/

/-- **eodpsuw.t** at `q = 2/3`: `j` gets `1` at `v6` and `v8` and `{i, j}` gets `1` at `v6`, with
and without the board; without the board `k` gets `1` at `v4` (it stayed, not knowing that `j`
stayed) -/
theorem hook_eodpsuw_t :
    (eodpsuw_t K).Rb SgB agB (TBK (2/3)) ε Gj (v6K (2/3)) = 1 ∧
      (eodpsuw_t K).Rb SgB agB (TBK (2/3)) ε Gj (v8K (2/3)) = 1 ∧
      (eodpsuw_t K).Rb SgB agB (TBK (2/3)) ε Gij (v6K (2/3)) = 1 ∧
      (eodpsuw_t K).Rb SgN agN (TNK (2/3)) ε Gj (v6NK (2/3)) = 1 ∧
      (eodpsuw_t K).Rb SgN agN (TNK (2/3)) ε Gj (v8NK (2/3)) = 1 ∧
      (eodpsuw_t K).Rb SgN agN (TNK (2/3)) ε Gij (v6NK (2/3)) = 1 ∧
      (eodpsuw_t K).Rb SgN agN (TNK (2/3)) ε Gk (v4NK (2/3)) = 1 := by
  have hc : (odrsuw_t ℚ).IsCast κ (odrsuw_t K) := odrsuw_t_isCast κ hκ
  have h0 : (0 : K) ≤ 2/3 := by norm_num
  have h1 : (2/3 : K) ≤ 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (eodpsuw_t_eq_B _ h0 h1 _ _).1.trans (odrsuw_t_j_v6_q _ (by norm_num) h1)
  · rw [(eodpsuw_t_eq_B _ h0 h1 _ _).1]; simpa using liftB hc Gj _ (v8K _) rfl odrsuw_t_j_v8_23
  · rw [(eodpsuw_t_eq_B _ h0 h1 _ _).1]; simpa using liftB hc Gij _ (v6K _) rfl odrsuw_t_ij_v6_23
  · rw [(eodpsuw_t_eq_N _ h0 h1 _ _).1]; simpa using liftN hc Gj _ (v6NK _) rfl odrsuw_t_jN_v6_23
  · rw [(eodpsuw_t_eq_N _ h0 h1 _ _).1]; simpa using liftN hc Gj _ (v8NK _) rfl odrsuw_t_jN_v8_23
  · rw [(eodpsuw_t_eq_N _ h0 h1 _ _).1]; simpa using liftN hc Gij _ (v6NK _) rfl odrsuw_t_ijN_v6_23
  · rw [(eodpsuw_t_eq_N _ h0 h1 _ _).1]; simpa using liftN hc Gk _ (v4NK _) rfl odrsuw_t_kN_v4_23

/-! ### eodksuw.t = eodpsuw.t with the board, for every `q` -/

set_option maxHeartbeats 4000000 in
theorem complete_B (q : K) : ∀ y : SgB.Y, (TBK q).countLabel y ≤ 1 := by
  intro y
  fin_cases y <;> exact Nat.le_of_ble_eq_true rfl

/-- **eodksuw.t is eodpsuw.t on the hook tree with the board** (every group, every position, every
`q`): every label occurs once, so the memberships of eodksuw are crisp for every fictitious group of
the atom closure -/
theorem eodksuw_t_eq_eodpsuw_t_B (q : K) (G : Finset (Fin 3)) (x : Path (TBK q)) :
    (eodksuw_t K).Rb SgB agB (TBK q) ε G x = (eodpsuw_t K).Rb SgB agB (TBK q) ε G x :=
  Finset.sup'_congr ⟨∅, empty_mem_atomSets agB (TBK q) G⟩ rfl fun M _ =>
    eodksuw_eq_eodpsuw_of_ci SgB (agFict agB M) (TBK q) ε {none} (fun y _ => complete_B q y) x

/-! ### eodpsuw.tv: the cap changes no value of the table -/

theorem cap_Rb_eq {R : RF K} {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (x : Path T)
    (h : R.Rb S ag T ε G x ≤ 1) : R.cap.Rb S ag T ε G x = R.Rb S ag T ε G x :=
  min_eq_left h

/-- **eodpsuw.tv has the values of the table** (with the board, `q ∈ (0, 1]`): the engineer's
`q` after weak containment, `{i, k}`'s `q` at `v6`, `0` or `1` for every group without `i`;
all are `≤ 1`, so `min(·, 1)` keeps them -/
theorem eodpsuw_tv_hook_table (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (∀ x : Path (CK q), x.subtree.isOutcome = true →
        (eodpsuw_tv K).Rb SgB agB (TBK q) ε Gi (.cons (.dec 1) x) = q) ∧
      (eodpsuw_tv K).Rb SgB agB (TBK q) ε Gi (v1K q) = 0 ∧
      (eodpsuw_tv K).Rb SgB agB (TBK q) ε Gik (v6K q) = q ∧
      (eodpsuw_tv K).Rb SgB agB (TBK q) ε Gj (v3K q) = 1 ∧
      (∀ G : Finset (Fin 3), 0 ∉ G → ∀ x : Path (TBK q), x.subtree.isOutcome = true →
        (eodpsuw_tv K).Rb SgB agB (TBK q) ε G x = (eodpsuw_t K).Rb SgB agB (TBK q) ε G x) := by
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, fun G hG x hx => ?_⟩
  · rw [cap_Rb_eq _ _ _ _ _ _ (by rw [eodpsuw_t_i_weak q h0.le h1 x hx]; exact h1)]
    exact eodpsuw_t_i_weak q h0.le h1 x hx
  · rw [cap_Rb_eq _ _ _ _ _ _ (by rw [eodpsuw_t_i_v1 q h0.le h1]; exact zero_le_one)]
    exact eodpsuw_t_i_v1 q h0.le h1
  · rw [cap_Rb_eq _ _ _ _ _ _ (by rw [eodpsuw_t_ik_v6_q q h0.le h1]; exact h1)]
    exact eodpsuw_t_ik_v6_q q h0.le h1
  · rw [cap_Rb_eq _ _ _ _ _ _ (by rw [(eodpsuw_t_j_v3_q q h0 h1).1])]
    exact (eodpsuw_t_j_v3_q q h0 h1).1
  · refine cap_Rb_eq _ _ _ _ _ _ ?_
    rcases eodpsuw_t_B_zero_one q h0 h1 G hG x hx with h | h <;> rw [h]
    exact zero_le_one

end Examples.Hook
end Responsibility
