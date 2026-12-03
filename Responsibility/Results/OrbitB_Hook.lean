import Responsibility.Results.OrbitB_K
import Responsibility.Examples.Hook
import Responsibility.Results.ClaimsHookQ
import Responsibility.Results.CastWeighted

/-!
# Variants 10 and 10h on the hook tree (agent B, round 4; `paper_v2/CLAIMS.md` X8, X10)

**Without the board** (`Examples.Hook.TN q`), `k`'s two nodes form one information set, so no
orbit step can split, merge or prune them ((IND), (PAM), (CAM) need complete-information nodes):
variant 10 gives `k` variant 6's values at every outcome (`OrbitB.odrsuw_h_Rb_eq_odrsuw_of_card`), and
variant 10h lies between variants 6h and 6.  At `q = 1/4` and `q = 1`:

  `k` after the flaw: `v3` (j stayed, k reported) `0`, `v4` (stayed) `1`, `v5` (exploited) `1`,
  `v6` (j exploited, k reported) `0`, `v7` `1`, `v8` `1`,

for 10 and for 10h (`hookN_k_values`, `hookN_k_values_h`).  The prototype's information-set
version charges `1` at every outcome after the flaw; the Lean closure, whose (IND) and (PAM)
act on complete-information nodes only, does not.

**With the board** (`Examples.Hook.TB q`), `k` has one block, so variants 10 and 10h are at most
`1` at every outcome (`hookB_k_le_one`), and `1` at `v5`, `v7`, `v8` (`hookB_k_values`).  At `v3`,
`v4` variant 6 gives `0`; since renamings are orbit moves, the value there is that of the
presentations below, `1` (`hookB_k_v3_v4`, `Results/OrbitB_HookIso.lean`).  On the presentations
`M3 q`, `M4 q` of the tree (`Results/OrbitB_HookM.lean`), in which `k1` carries the merged label of (IND) (inner node
`{report, exploit}` resp. `{stay, exploit}`), the value is `1` (`hookM_k_v3_v4`):
the unmerger, handing the inner node to a new agent outside the group, and variant 6.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitB

namespace HookB
open Examples.Hook

/-! ### Without the board -/

def v4N (q : ℚ) : Path (TN q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) (.cons (.dec 1) .here)))
def v5N (q : ℚ) : Path (TN q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) (.cons (.dec 2) .here)))
def v8N (q : ℚ) : Path (TN q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 1) (.cons (.dec 2) .here)))

theorem ambN (q : ℚ) : (TN q).ambLe1 = true := rfl
theorem kcN (q : ℚ) : KC agN Gk (TN q) := by
  intro y hy _
  have : y = 2 := by revert hy; revert y; decide
  subst this
  rw [show (TN q).countLabel (2 : SgN.Y) = 2 from rfl]; decide
theorem cardN : (labelsOf agN Gk).card ≤ 1 := by decide

theorem odrsuw_h_N_eq (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (p : Path (TN q)) :
    (odrsuw_h ℚ).Rb SgN agN (TN q) ε Gk p = (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN q) ε Gk p :=
  odrsuw_h_Rb_eq_odrsuw_of_card _ _ _ _ _ (wfTN q h0 h1) (ambN q) (kcN q) cardN p

theorem odrspuw_h_N_le (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (p : Path (TN q)) :
    (odrspuw_h ℚ).Rb SgN agN (TN q) ε Gk p ≤ (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN q) ε Gk p :=
  odrspuw_h_Rb_le_odrsuw_of_card _ _ _ _ _ (wfTN q h0 h1) (ambN q) (kcN q) cardN p

theorem odrspuw_h_N_ge (q : ℚ) (p : Path (TN q)) :
    (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN q) ε Gk p ≤ (odrspuw_h ℚ).Rb SgN agN (TN q) ε Gk p :=
  odrspuw_below_odrspuw_h (Config.mk SgN agN (TN q) ε Gk p false)

section values
theorem Rb_odrsuw_N_q_v3N : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gk (v3N _) = 0 := by
  decide +kernel
theorem Rb_odrsuw_N_q_v4N : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gk (v4N _) = 1 := by
  decide +kernel
theorem Rb_odrsuw_N_q_v5N : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gk (v5N _) = 1 := by
  decide +kernel
theorem Rb_odrsuw_N_q_v6N : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gk (v6N _) = 0 := by
  decide +kernel
theorem Rb_odrsuw_N_q_v7N : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gk (v7N _) = 1 := by
  decide +kernel
theorem Rb_odrsuw_N_q_v8N : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gk (v8N _) = 1 := by
  decide +kernel
theorem Rb_odrsuw_N_1_v3N : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gk (v3N _) = 0 := by
  decide +kernel
theorem Rb_odrsuw_N_1_v4N : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gk (v4N _) = 1 := by
  decide +kernel
theorem Rb_odrsuw_N_1_v5N : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gk (v5N _) = 1 := by
  decide +kernel
theorem Rb_odrsuw_N_1_v6N : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gk (v6N _) = 0 := by
  decide +kernel
theorem Rb_odrsuw_N_1_v7N : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gk (v7N _) = 1 := by
  decide +kernel
theorem Rb_odrsuw_N_1_v8N : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gk (v8N _) = 1 := by
  decide +kernel
theorem Rb_odrspuw_N_q_v4N : (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gk (v4N _) = 1 := by
  decide +kernel
theorem Rb_odrspuw_N_q_v5N : (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gk (v5N _) = 1 := by
  decide +kernel
theorem Rb_odrspuw_N_q_v7N : (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gk (v7N _) = 1 := by
  decide +kernel
theorem Rb_odrspuw_N_q_v8N : (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gk (v8N _) = 1 := by
  decide +kernel
theorem Rb_odrspuw_N_1_v4N : (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gk (v4N _) = 1 := by
  decide +kernel
theorem Rb_odrspuw_N_1_v5N : (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gk (v5N _) = 1 := by
  decide +kernel
theorem Rb_odrspuw_N_1_v7N : (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gk (v7N _) = 1 := by
  decide +kernel
theorem Rb_odrspuw_N_1_v8N : (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN 1) ε Gk (v8N _) = 1 := by
  decide +kernel
end values

/-! ### With the board -/

theorem ambB (q : ℚ) : (TB q).ambLe1 = true := rfl
theorem ciB (q : ℚ) : CIm agB Gk (TB q) := by
  intro y hy _
  have : y = 2 ∨ y = 3 := by revert hy; revert y; decide
  rcases this with rfl | rfl
  · rw [show (TB q).countLabel (2 : SgB.Y) = 1 from rfl]
  · rw [show (TB q).countLabel (3 : SgB.Y) = 1 from rfl]
theorem blkB (q : ℚ) : (TB q).blk agB Gk false = 1 := rfl

/-- with the board, `k` has one block: variants 10 and 10h charge `k` at most `1` everywhere -/
theorem hookB_k_le_one (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (p : Path (TB q)) :
    (odrsuw_h ℚ).Rb SgB agB (TB q) ε Gk p ≤ 1 ∧ (odrspuw_h ℚ).Rb SgB agB (TB q) ε Gk p ≤ 1 := by
  have h := odrsuw_h_Rb_le_blk SgB agB (TB q) ε Gk (wfTB q h0 h1) (ambB q) (ciB q) p
  have h' := odrspuw_h_Rb_le_blk SgB agB (TB q) ε Gk (wfTB q h0 h1) (ambB q) (ciB q) p
  rw [blkB] at h h'
  exact ⟨by exact_mod_cast h, by exact_mod_cast h'⟩

theorem Rb_odrsuw_B_q_v3 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gk (v3 _) = 0 := by
  decide +kernel
theorem Rb_odrsuw_B_q_v4 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gk (v4 _) = 0 := by
  decide +kernel
theorem Rb_odrsuw_B_q_v5 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gk (v5 _) = 1 := by
  decide +kernel
theorem Rb_odrsuw_B_q_v7 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gk (v7 _) = 1 := by
  decide +kernel
theorem Rb_odrsuw_B_q_v8 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gk (v8 _) = 1 := by
  decide +kernel
theorem Rb_odrspuw_B_q_v5 : (odrspuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gk (v5 _) = 1 := by
  decide +kernel
theorem Rb_odrspuw_B_q_v7 : (odrspuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gk (v7 _) = 1 := by
  decide +kernel
theorem Rb_odrspuw_B_q_v8 : (odrspuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gk (v8 _) = 1 := by
  decide +kernel

/-! ### Summaries -/

/-- **X10 in Lean** (no board, `q = 1/4`): variants 10 and 10h give `k` variant 6's values,
`0` for reporting (`v3`, `v6`) and `1` at `v4`, `v5`, `v7`, `v8` -/
theorem hookN_k_values :
    (odrsuw_h ℚ).Rb SgN agN (TN (1/4)) ε Gk (v3N _) = 0 ∧ (odrsuw_h ℚ).Rb SgN agN (TN (1/4)) ε Gk (v4N _) = 1 ∧
    (odrsuw_h ℚ).Rb SgN agN (TN (1/4)) ε Gk (v5N _) = 1 ∧ (odrsuw_h ℚ).Rb SgN agN (TN (1/4)) ε Gk (v6N _) = 0 ∧
    (odrsuw_h ℚ).Rb SgN agN (TN (1/4)) ε Gk (v7N _) = 1 ∧ (odrsuw_h ℚ).Rb SgN agN (TN (1/4)) ε Gk (v8N _) = 1 := by
  have h0 : (0 : ℚ) ≤ 1/4 := by norm_num
  have h1 : (1/4 : ℚ) ≤ 1 := by norm_num
  simp only [odrsuw_h_N_eq _ h0 h1, Rb_odrsuw_N_q_v3N, Rb_odrsuw_N_q_v4N, Rb_odrsuw_N_q_v5N, Rb_odrsuw_N_q_v6N, Rb_odrsuw_N_q_v7N,
    Rb_odrsuw_N_q_v8N, and_self]

theorem hookN_k_values_one :
    (odrsuw_h ℚ).Rb SgN agN (TN 1) ε Gk (v3N _) = 0 ∧ (odrsuw_h ℚ).Rb SgN agN (TN 1) ε Gk (v4N _) = 1 ∧
    (odrsuw_h ℚ).Rb SgN agN (TN 1) ε Gk (v5N _) = 1 ∧ (odrsuw_h ℚ).Rb SgN agN (TN 1) ε Gk (v6N _) = 0 ∧
    (odrsuw_h ℚ).Rb SgN agN (TN 1) ε Gk (v7N _) = 1 ∧ (odrsuw_h ℚ).Rb SgN agN (TN 1) ε Gk (v8N _) = 1 := by
  simp only [odrsuw_h_N_eq _ zero_le_one le_rfl, Rb_odrsuw_N_1_v3N, Rb_odrsuw_N_1_v4N, Rb_odrsuw_N_1_v5N, Rb_odrsuw_N_1_v6N,
    Rb_odrsuw_N_1_v7N, Rb_odrsuw_N_1_v8N, and_self]

theorem hN_eq {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {p : Path (TN q)} {x : ℚ}
    (h6 : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN q) ε Gk p = x)
    (h6h : x ≤ (odrspuw (ownerInfos ℚ)).Rb SgN agN (TN q) ε Gk p) :
    (odrspuw_h ℚ).Rb SgN agN (TN q) ε Gk p = x :=
  le_antisymm ((odrspuw_h_N_le q h0 h1 p).trans h6.le) (h6h.trans (odrspuw_h_N_ge q p))

theorem hN_zero {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {p : Path (TN q)}
    (h6 : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN q) ε Gk p = 0) :
    (odrspuw_h ℚ).Rb SgN agN (TN q) ε Gk p = 0 :=
  hN_eq h0 h1 h6 (Rb_odrspuw_nonneg ownerInfo agN Gk ε p)

/-- the same for variant 10h -/
theorem hookN_k_values_h :
    (odrspuw_h ℚ).Rb SgN agN (TN (1/4)) ε Gk (v3N _) = 0 ∧ (odrspuw_h ℚ).Rb SgN agN (TN (1/4)) ε Gk (v4N _) = 1 ∧
    (odrspuw_h ℚ).Rb SgN agN (TN (1/4)) ε Gk (v5N _) = 1 ∧ (odrspuw_h ℚ).Rb SgN agN (TN (1/4)) ε Gk (v6N _) = 0 ∧
    (odrspuw_h ℚ).Rb SgN agN (TN (1/4)) ε Gk (v7N _) = 1 ∧ (odrspuw_h ℚ).Rb SgN agN (TN (1/4)) ε Gk (v8N _) = 1 := by
  have h0 : (0 : ℚ) ≤ 1/4 := by norm_num
  have h1 : (1/4 : ℚ) ≤ 1 := by norm_num
  exact ⟨hN_zero h0 h1 Rb_odrsuw_N_q_v3N, hN_eq h0 h1 Rb_odrsuw_N_q_v4N Rb_odrspuw_N_q_v4N.ge,
    hN_eq h0 h1 Rb_odrsuw_N_q_v5N Rb_odrspuw_N_q_v5N.ge, hN_zero h0 h1 Rb_odrsuw_N_q_v6N,
    hN_eq h0 h1 Rb_odrsuw_N_q_v7N Rb_odrspuw_N_q_v7N.ge, hN_eq h0 h1 Rb_odrsuw_N_q_v8N Rb_odrspuw_N_q_v8N.ge⟩

theorem hookN_k_values_h_one :
    (odrspuw_h ℚ).Rb SgN agN (TN 1) ε Gk (v3N _) = 0 ∧ (odrspuw_h ℚ).Rb SgN agN (TN 1) ε Gk (v4N _) = 1 ∧
    (odrspuw_h ℚ).Rb SgN agN (TN 1) ε Gk (v5N _) = 1 ∧ (odrspuw_h ℚ).Rb SgN agN (TN 1) ε Gk (v6N _) = 0 ∧
    (odrspuw_h ℚ).Rb SgN agN (TN 1) ε Gk (v7N _) = 1 ∧ (odrspuw_h ℚ).Rb SgN agN (TN 1) ε Gk (v8N _) = 1 :=
  ⟨hN_zero zero_le_one le_rfl Rb_odrsuw_N_1_v3N, hN_eq zero_le_one le_rfl Rb_odrsuw_N_1_v4N Rb_odrspuw_N_1_v4N.ge,
    hN_eq zero_le_one le_rfl Rb_odrsuw_N_1_v5N Rb_odrspuw_N_1_v5N.ge, hN_zero zero_le_one le_rfl Rb_odrsuw_N_1_v6N,
    hN_eq zero_le_one le_rfl Rb_odrsuw_N_1_v7N Rb_odrspuw_N_1_v7N.ge, hN_eq zero_le_one le_rfl Rb_odrsuw_N_1_v8N Rb_odrspuw_N_1_v8N.ge⟩

/-- with the board (`q = 1/4`): `k` gets `1` from 10 and 10h at `v5`, `v7`, `v8` (and at most
`1` everywhere, `hookB_k_le_one`) -/
theorem hookB_k_values :
    (odrsuw_h ℚ).Rb SgB agB (TB (1/4)) ε Gk (v5 _) = 1 ∧ (odrsuw_h ℚ).Rb SgB agB (TB (1/4)) ε Gk (v7 _) = 1 ∧
    (odrsuw_h ℚ).Rb SgB agB (TB (1/4)) ε Gk (v8 _) = 1 ∧ (odrspuw_h ℚ).Rb SgB agB (TB (1/4)) ε Gk (v5 _) = 1 ∧
    (odrspuw_h ℚ).Rb SgB agB (TB (1/4)) ε Gk (v7 _) = 1 ∧ (odrspuw_h ℚ).Rb SgB agB (TB (1/4)) ε Gk (v8 _) = 1 := by
  have h0 : (0 : ℚ) ≤ 1/4 := by norm_num
  have h1 : (1/4 : ℚ) ≤ 1 := by norm_num
  have e := fun (p : Path (TB (1/4))) (x : ℚ) (h6 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gk p = 1) =>
    le_antisymm (hookB_k_le_one _ h0 h1 p).1
      (le_of_eq_of_le h6.symm (odrsuw_below_odrsuw_h (Config.mk SgB agB (TB (1/4)) ε Gk p false)))
  have eh := fun (p : Path (TB (1/4))) (h6 : (odrspuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gk p = 1) =>
    le_antisymm (hookB_k_le_one _ h0 h1 p).2
      (le_of_eq_of_le h6.symm (odrspuw_below_odrspuw_h (Config.mk SgB agB (TB (1/4)) ε Gk p false)))
  exact ⟨e _ 1 Rb_odrsuw_B_q_v5, e _ 1 Rb_odrsuw_B_q_v7, e _ 1 Rb_odrsuw_B_q_v8, eh _ Rb_odrspuw_B_q_v5, eh _ Rb_odrspuw_B_q_v7,
    eh _ Rb_odrspuw_B_q_v8⟩

/-! ### Over every ordered field

The same values over every ordered field `K`: the structural bounds (`odrsuw_h_Rb_eq_odrsuw_of_card`,
`odrsuw_h_Rb_le_blk`, …) are generic, and the values of variants 6 and 6h at the hook trees are cast
from the kernel computations along `shNX`, `shBX` (`Results/ClaimsHookQ.lean`). -/

section fieldK

def v4NG (q : K) : Path (TNK q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) (.cons (.dec 1) .here)))
def v5NG (q : K) : Path (TNK q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) (.cons (.dec 2) .here)))
def v8NG (q : K) : Path (TNK q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 1) (.cons (.dec 2) .here)))

theorem ambNK (q : K) : (TNK q).ambLe1 = true := rfl
theorem kcNK (q : K) : KC agN Gk (TNK q) := by
  intro y hy _
  have : y = 2 := by revert hy; revert y; decide
  subst this
  rw [show (TNK q).countLabel (2 : SgN.Y) = 2 from rfl]; decide

theorem odrsuw_h_N_eqK (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (p : Path (TNK q)) :
    (odrsuw_h K).Rb SgN agN (TNK q) ε Gk p = (odrsuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gk p :=
  odrsuw_h_Rb_eq_odrsuw_of_card _ _ _ _ _ (wfTN q h0 h1) (ambNK q) (kcNK q) cardN p

theorem odrspuw_h_N_leK (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (p : Path (TNK q)) :
    (odrspuw_h K).Rb SgN agN (TNK q) ε Gk p ≤ (odrsuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gk p :=
  odrspuw_h_Rb_le_odrsuw_of_card _ _ _ _ _ (wfTN q h0 h1) (ambNK q) (kcNK q) cardN p

theorem odrspuw_h_N_geK (q : K) (p : Path (TNK q)) :
    (odrspuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gk p ≤ (odrspuw_h K).Rb SgN agN (TNK q) ε Gk p :=
  odrspuw_below_odrspuw_h (Config.mk SgN agN (TNK q) ε Gk p false)

theorem N_odrsuw {p : ℚ} {q : K} (e : q = p) {x : Path (TNK p)} {c : ℚ}
    (h : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TNK p) ε Gk x = c) :
    (odrsuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gk ((shNX p q).transport x) = c := by
  rw [castN (odrsuw_isCast _ castQ_strictMono) Gk p q e x, h]

theorem N_odrspuw {p : ℚ} {q : K} (e : q = p) {x : Path (TNK p)} {c : ℚ}
    (h : (odrspuw (ownerInfos ℚ)).Rb SgN agN (TNK p) ε Gk x = c) :
    (odrspuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gk ((shNX p q).transport x) = c := by
  rw [castN (odrspuw_isCast _ castQ_strictMono) Gk p q e x, h]

theorem B_odrsuw {p : ℚ} {q : K} (e : q = p) {x : Path (TBK p)} {c : ℚ}
    (h : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TBK p) ε Gk x = c) :
    (odrsuw (ownerInfos K)).Rb SgB agB (TBK q) ε Gk ((shBX p q).transport x) = c := by
  rw [castB (odrsuw_isCast _ castQ_strictMono) Gk p q e x, h]

theorem B_odrspuw {p : ℚ} {q : K} (e : q = p) {x : Path (TBK p)} {c : ℚ}
    (h : (odrspuw (ownerInfos ℚ)).Rb SgB agB (TBK p) ε Gk x = c) :
    (odrspuw (ownerInfos K)).Rb SgB agB (TBK q) ε Gk ((shBX p q).transport x) = c := by
  rw [castB (odrspuw_isCast _ castQ_strictMono) Gk p q e x, h]

theorem hNK_eq {q : K} (h0 : 0 ≤ q) (h1 : q ≤ 1) {p : Path (TNK q)} {x : K}
    (h6 : (odrsuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gk p = x)
    (h6h : x ≤ (odrspuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gk p) :
    (odrspuw_h K).Rb SgN agN (TNK q) ε Gk p = x :=
  le_antisymm ((odrspuw_h_N_leK q h0 h1 p).trans h6.le) (h6h.trans (odrspuw_h_N_geK q p))

theorem hNK_zero {q : K} (h0 : 0 ≤ q) (h1 : q ≤ 1) {p : Path (TNK q)}
    (h6 : (odrsuw (ownerInfos K)).Rb SgN agN (TNK q) ε Gk p = 0) :
    (odrspuw_h K).Rb SgN agN (TNK q) ε Gk p = 0 :=
  hNK_eq h0 h1 h6 (Rb_odrspuw_nonneg ownerInfo agN Gk ε p)

theorem q0 : (0 : K) ≤ 1 / 4 := by norm_num
theorem q1 : (1 / 4 : K) ≤ 1 := by norm_num

/-- `hookN_k_values` over every ordered field -/
theorem hookN_k_values_K :
    (odrsuw_h K).Rb SgN agN (TNK (1/4)) ε Gk (v3NK _) = 0 ∧ (odrsuw_h K).Rb SgN agN (TNK (1/4)) ε Gk (v4NG _) = 1 ∧
    (odrsuw_h K).Rb SgN agN (TNK (1/4)) ε Gk (v5NG _) = 1 ∧ (odrsuw_h K).Rb SgN agN (TNK (1/4)) ε Gk (v6NK _) = 0 ∧
    (odrsuw_h K).Rb SgN agN (TNK (1/4)) ε Gk (v7NK _) = 1 ∧ (odrsuw_h K).Rb SgN agN (TNK (1/4)) ε Gk (v8NG _) = 1 := by
  simp only [odrsuw_h_N_eqK _ q0 q1]
  exact ⟨(N_odrsuw quarter_eq Rb_odrsuw_N_q_v3N).trans Rat.cast_zero, (N_odrsuw quarter_eq Rb_odrsuw_N_q_v4N).trans Rat.cast_one,
    (N_odrsuw quarter_eq Rb_odrsuw_N_q_v5N).trans Rat.cast_one, (N_odrsuw quarter_eq Rb_odrsuw_N_q_v6N).trans Rat.cast_zero,
    (N_odrsuw quarter_eq Rb_odrsuw_N_q_v7N).trans Rat.cast_one, (N_odrsuw quarter_eq Rb_odrsuw_N_q_v8N).trans Rat.cast_one⟩

/-- `hookN_k_values_one` over every ordered field -/
theorem hookN_k_values_one_K :
    (odrsuw_h K).Rb SgN agN (TNK 1) ε Gk (v3NK _) = 0 ∧ (odrsuw_h K).Rb SgN agN (TNK 1) ε Gk (v4NG _) = 1 ∧
    (odrsuw_h K).Rb SgN agN (TNK 1) ε Gk (v5NG _) = 1 ∧ (odrsuw_h K).Rb SgN agN (TNK 1) ε Gk (v6NK _) = 0 ∧
    (odrsuw_h K).Rb SgN agN (TNK 1) ε Gk (v7NK _) = 1 ∧ (odrsuw_h K).Rb SgN agN (TNK 1) ε Gk (v8NG _) = 1 := by
  simp only [odrsuw_h_N_eqK _ zero_le_one le_rfl]
  exact ⟨(N_odrsuw one_eq Rb_odrsuw_N_1_v3N).trans Rat.cast_zero, (N_odrsuw one_eq Rb_odrsuw_N_1_v4N).trans Rat.cast_one,
    (N_odrsuw one_eq Rb_odrsuw_N_1_v5N).trans Rat.cast_one, (N_odrsuw one_eq Rb_odrsuw_N_1_v6N).trans Rat.cast_zero,
    (N_odrsuw one_eq Rb_odrsuw_N_1_v7N).trans Rat.cast_one, (N_odrsuw one_eq Rb_odrsuw_N_1_v8N).trans Rat.cast_one⟩

/-- `hookN_k_values_h` over every ordered field -/
theorem hookN_k_values_h_K :
    (odrspuw_h K).Rb SgN agN (TNK (1/4)) ε Gk (v3NK _) = 0 ∧ (odrspuw_h K).Rb SgN agN (TNK (1/4)) ε Gk (v4NG _) = 1 ∧
    (odrspuw_h K).Rb SgN agN (TNK (1/4)) ε Gk (v5NG _) = 1 ∧ (odrspuw_h K).Rb SgN agN (TNK (1/4)) ε Gk (v6NK _) = 0 ∧
    (odrspuw_h K).Rb SgN agN (TNK (1/4)) ε Gk (v7NK _) = 1 ∧ (odrspuw_h K).Rb SgN agN (TNK (1/4)) ε Gk (v8NG _) = 1 :=
  ⟨hNK_zero q0 q1 ((N_odrsuw quarter_eq Rb_odrsuw_N_q_v3N).trans Rat.cast_zero),
    hNK_eq q0 q1 ((N_odrsuw quarter_eq Rb_odrsuw_N_q_v4N).trans Rat.cast_one)
      ((N_odrspuw quarter_eq Rb_odrspuw_N_q_v4N).trans Rat.cast_one).ge,
    hNK_eq q0 q1 ((N_odrsuw quarter_eq Rb_odrsuw_N_q_v5N).trans Rat.cast_one)
      ((N_odrspuw quarter_eq Rb_odrspuw_N_q_v5N).trans Rat.cast_one).ge,
    hNK_zero q0 q1 ((N_odrsuw quarter_eq Rb_odrsuw_N_q_v6N).trans Rat.cast_zero),
    hNK_eq q0 q1 ((N_odrsuw quarter_eq Rb_odrsuw_N_q_v7N).trans Rat.cast_one)
      ((N_odrspuw quarter_eq Rb_odrspuw_N_q_v7N).trans Rat.cast_one).ge,
    hNK_eq q0 q1 ((N_odrsuw quarter_eq Rb_odrsuw_N_q_v8N).trans Rat.cast_one)
      ((N_odrspuw quarter_eq Rb_odrspuw_N_q_v8N).trans Rat.cast_one).ge⟩

/-- `hookN_k_values_h_one` over every ordered field -/
theorem hookN_k_values_h_one_K :
    (odrspuw_h K).Rb SgN agN (TNK 1) ε Gk (v3NK _) = 0 ∧ (odrspuw_h K).Rb SgN agN (TNK 1) ε Gk (v4NG _) = 1 ∧
    (odrspuw_h K).Rb SgN agN (TNK 1) ε Gk (v5NG _) = 1 ∧ (odrspuw_h K).Rb SgN agN (TNK 1) ε Gk (v6NK _) = 0 ∧
    (odrspuw_h K).Rb SgN agN (TNK 1) ε Gk (v7NK _) = 1 ∧ (odrspuw_h K).Rb SgN agN (TNK 1) ε Gk (v8NG _) = 1 :=
  ⟨hNK_zero zero_le_one le_rfl ((N_odrsuw one_eq Rb_odrsuw_N_1_v3N).trans Rat.cast_zero),
    hNK_eq zero_le_one le_rfl ((N_odrsuw one_eq Rb_odrsuw_N_1_v4N).trans Rat.cast_one)
      ((N_odrspuw one_eq Rb_odrspuw_N_1_v4N).trans Rat.cast_one).ge,
    hNK_eq zero_le_one le_rfl ((N_odrsuw one_eq Rb_odrsuw_N_1_v5N).trans Rat.cast_one)
      ((N_odrspuw one_eq Rb_odrspuw_N_1_v5N).trans Rat.cast_one).ge,
    hNK_zero zero_le_one le_rfl ((N_odrsuw one_eq Rb_odrsuw_N_1_v6N).trans Rat.cast_zero),
    hNK_eq zero_le_one le_rfl ((N_odrsuw one_eq Rb_odrsuw_N_1_v7N).trans Rat.cast_one)
      ((N_odrspuw one_eq Rb_odrspuw_N_1_v7N).trans Rat.cast_one).ge,
    hNK_eq zero_le_one le_rfl ((N_odrsuw one_eq Rb_odrsuw_N_1_v8N).trans Rat.cast_one)
      ((N_odrspuw one_eq Rb_odrspuw_N_1_v8N).trans Rat.cast_one).ge⟩

theorem ambBK (q : K) : (TBK q).ambLe1 = true := rfl
theorem ciBK (q : K) : CIm agB Gk (TBK q) := by
  intro y hy _
  have : y = 2 ∨ y = 3 := by revert hy; revert y; decide
  rcases this with rfl | rfl
  · rw [show (TBK q).countLabel (2 : SgB.Y) = 1 from rfl]
  · rw [show (TBK q).countLabel (3 : SgB.Y) = 1 from rfl]
theorem blkBK (q : K) : (TBK q).blk agB Gk false = 1 := rfl

/-- `hookB_k_le_one` over every ordered field -/
theorem hookB_k_le_one_K (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (p : Path (TBK q)) :
    (odrsuw_h K).Rb SgB agB (TBK q) ε Gk p ≤ 1 ∧ (odrspuw_h K).Rb SgB agB (TBK q) ε Gk p ≤ 1 := by
  have h := odrsuw_h_Rb_le_blk SgB agB (TBK q) ε Gk (wfTB q h0 h1) (ambBK q) (ciBK q) p
  have h' := odrspuw_h_Rb_le_blk SgB agB (TBK q) ε Gk (wfTB q h0 h1) (ambBK q) (ciBK q) p
  rw [blkBK] at h h'
  exact ⟨by exact_mod_cast h, by exact_mod_cast h'⟩

/-- `hookB_k_values` over every ordered field -/
theorem hookB_k_values_K :
    (odrsuw_h K).Rb SgB agB (TBK (1/4)) ε Gk (v5K _) = 1 ∧ (odrsuw_h K).Rb SgB agB (TBK (1/4)) ε Gk (v7K _) = 1 ∧
    (odrsuw_h K).Rb SgB agB (TBK (1/4)) ε Gk (v8K _) = 1 ∧ (odrspuw_h K).Rb SgB agB (TBK (1/4)) ε Gk (v5K _) = 1 ∧
    (odrspuw_h K).Rb SgB agB (TBK (1/4)) ε Gk (v7K _) = 1 ∧ (odrspuw_h K).Rb SgB agB (TBK (1/4)) ε Gk (v8K _) = 1 := by
  have e := fun (p : Path (TBK (1/4 : K))) (h6 : (odrsuw (ownerInfos K)).Rb SgB agB (TBK (1/4)) ε Gk p = 1) =>
    le_antisymm (hookB_k_le_one_K _ q0 q1 p).1
      (le_of_eq_of_le h6.symm (odrsuw_below_odrsuw_h (Config.mk SgB agB (TBK (1/4 : K)) ε Gk p false)))
  have eh := fun (p : Path (TBK (1/4 : K))) (h6 : (odrspuw (ownerInfos K)).Rb SgB agB (TBK (1/4)) ε Gk p = 1) =>
    le_antisymm (hookB_k_le_one_K _ q0 q1 p).2
      (le_of_eq_of_le h6.symm (odrspuw_below_odrspuw_h (Config.mk SgB agB (TBK (1/4 : K)) ε Gk p false)))
  exact ⟨e _ ((B_odrsuw quarter_eq Rb_odrsuw_B_q_v5).trans Rat.cast_one), e _ ((B_odrsuw quarter_eq Rb_odrsuw_B_q_v7).trans Rat.cast_one),
    e _ ((B_odrsuw quarter_eq Rb_odrsuw_B_q_v8).trans Rat.cast_one), eh _ ((B_odrspuw quarter_eq Rb_odrspuw_B_q_v5).trans Rat.cast_one),
    eh _ ((B_odrspuw quarter_eq Rb_odrspuw_B_q_v7).trans Rat.cast_one), eh _ ((B_odrspuw quarter_eq Rb_odrspuw_B_q_v8).trans Rat.cast_one)⟩

end fieldK

end HookB

end OrbitB

end Responsibility
