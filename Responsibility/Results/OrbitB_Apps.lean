import Responsibility.Results.OrbitB_K
import Responsibility.Results.PContHH

/-!
# Values and failures of variants 10 and 10h from the orbit bounds (agent B, round 4)

From `Results/OrbitB_Inv.lean` (block bound, complete information) and
`Results/OrbitB_K.lean` (no complete-information node of the group):

* forward example axioms: (NWT), (NUT), (NFT), (NUD) hold for 10 and 10h (forward values are at
  most `1`, variant 6 gives `1`);
* (MFR) holds for 10 and 10h (Rock throwing, `{i}`: one information set of two nodes, so
  variant 10 is variant 6 there);
* (GA) and (GPA) fail for 10 and 10h (`Examples.Relay`: `i` hands over to `j`, who may break the
  window; each alone gets `1`, the pair one block, so at most `1`);
* (PContJ) and H&H's (PCont) fail for 10 and 10h (`Examples.ZeroProb`: the group's one information
  set has two nodes, so variant 10's forward value is variant 6's: `0` at `p = 0`, `1` for
  `p > 0`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitB

/-! ### Forward example axioms -/

open Examples in
theorem odrsuw_h_NWT : (odrsuw_h ℚ).NWT :=
  le_antisymm (odrsuw_h_Rf_le_one _ _ _ _ _ Shoot.wf _)
    (le_of_eq_of_le odrsuw_NWT.symm (odrsuw_below_odrsuw_h (Config.mk Shoot.Sg Shoot.ag Shoot.T Shoot.ε
      Shoot.G Shoot.v2 true)))

open Examples in
theorem odrsuw_h_NUT : (odrsuw_h ℚ).NUT :=
  le_antisymm (odrsuw_h_Rf_le_one _ _ _ _ _ Shoot.wf _)
    (le_of_eq_of_le odrsuw_NUT.symm (odrsuw_below_odrsuw_h (Config.mk Shoot.Sg Shoot.ag Shoot.T Shoot.ε
      Shoot.G Shoot.v1 true)))

open Examples in
theorem odrsuw_h_NFT : (odrsuw_h ℚ).NFT :=
  le_antisymm (odrsuw_h_Rf_le_one _ _ _ _ _ Throw.wf _)
    (le_of_eq_of_le odrsuw_NFT.symm (odrsuw_below_odrsuw_h (Config.mk Throw.Sg Throw.ag Throw.T Throw.ε
      Throw.Gi Throw.v1 true)))

open Examples in
theorem odrsuw_h_NUD : (odrsuw_h ℚ).NUD :=
  le_antisymm (odrsuw_h_Rf_le_one _ _ _ _ _ Throw.wf _)
    (le_of_eq_of_le odrsuw_NUD.symm (odrsuw_below_odrsuw_h (Config.mk Throw.Sg Throw.ag Throw.T Throw.ε
      Throw.Gi Throw.v2 true)))

theorem odrspuw_h_NWT : (odrspuw_h ℚ).NWT := (odrspuw_h_Rf_eq _ _ _ _ _ _).trans odrsuw_h_NWT
theorem odrspuw_h_NUT : (odrspuw_h ℚ).NUT := (odrspuw_h_Rf_eq _ _ _ _ _ _).trans odrsuw_h_NUT
theorem odrspuw_h_NFT : (odrspuw_h ℚ).NFT := (odrspuw_h_Rf_eq _ _ _ _ _ _).trans odrsuw_h_NFT
theorem odrspuw_h_NUD : (odrspuw_h ℚ).NUD := (odrspuw_h_Rf_eq _ _ _ _ _ _).trans odrsuw_h_NUD

/-! ### (MFR): Rock throwing, `{i}` -/

namespace ThrowI
open Examples.Throw

theorem amb : T.ambLe1 = true := by decide
theorem kc : KC ag Gi T := by unfold KC; decide
theorem card : (labelsOf ag Gi).card ≤ 1 := by decide

end ThrowI

open Examples in
theorem odrsuw_h_MFR : (odrsuw_h ℚ).MFR :=
  (odrsuw_h_Rb_eq_odrsuw_of_card _ _ _ _ _ Throw.wf ThrowI.amb ThrowI.kc ThrowI.card _).trans odrsuw_MFR

open Examples in
theorem odrspuw_h_MFR : (odrspuw_h ℚ).MFR :=
  le_antisymm ((odrspuw_h_Rb_le_odrsuw_of_card _ _ _ _ _ Throw.wf ThrowI.amb ThrowI.kc ThrowI.card _).trans
      (le_of_eq odrsuw_MFR))
    (le_of_eq_of_le Throw.Rb_odrspuw_v6_i.symm
      (odrspuw_below_odrspuw_h (Config.mk Throw.Sg Throw.ag Throw.T Throw.ε Throw.Gi Throw.v6 false)))

/-! ### (GA) and (GPA) fail: the relay -/

namespace Examples.Relay

/-- `i` (label `0`) stops (`0`) or hands over (`1`); then `j` (label `1`) keeps the window
(`0`) or breaks it (`1`) -/
abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 2 := ![0, 1]

def T : GTree Sg (Fin 3) ℚ := .decision 0 ![.outcome 0, .decision 1 ![.outcome 1, .outcome 2]]

def ε (o : Fin 3) : Prop := o = 2
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 2))

/-- the window is broken after the hand-over -/
def vb : Path T := .cons (.dec 1) (.cons (.dec 1) .here)

def Gi : Finset (Fin 2) := {0}
def Gj : Finset (Fin 2) := {1}

theorem wf : T.WF := by decide
theorem amb : T.ambLe1 = true := by decide
theorem ci : CIm ag (Gi ∪ Gj) T := by unfold CIm; decide
theorem blk1 : T.blk ag (Gi ∪ Gj) false = 1 := by decide
theorem disj : Disjoint Gi Gj := by decide

theorem Rb_odrsuw_i : (odrsuw (ownerInfos ℚ)).Rb Sg ag T ε Gi vb = 1 := by decide +kernel
theorem Rb_odrsuw_j : (odrsuw (ownerInfos ℚ)).Rb Sg ag T ε Gj vb = 1 := by decide +kernel
theorem Rb_odrspuw_i : (odrspuw (ownerInfos ℚ)).Rb Sg ag T ε Gi vb = 1 := by decide +kernel
theorem Rb_odrspuw_j : (odrspuw (ownerInfos ℚ)).Rb Sg ag T ε Gj vb = 1 := by decide +kernel

end Examples.Relay

open Examples.Relay in
theorem relay_odrsuw_h : 1 ≤ (odrsuw_h ℚ).Rb Sg ag T ε Gi vb ∧ 1 ≤ (odrsuw_h ℚ).Rb Sg ag T ε Gj vb ∧
    (odrsuw_h ℚ).Rb Sg ag T ε (Gi ∪ Gj) vb ≤ 1 :=
  ⟨le_of_eq_of_le Rb_odrsuw_i.symm (odrsuw_below_odrsuw_h (Config.mk Sg ag T ε Gi vb false)),
    le_of_eq_of_le Rb_odrsuw_j.symm (odrsuw_below_odrsuw_h (Config.mk Sg ag T ε Gj vb false)),
    (odrsuw_h_Rb_le_blk Sg ag T ε _ wf amb ci vb).trans (by rw [blk1]; norm_num)⟩

open Examples.Relay in
theorem relay_odrspuw_h : 1 ≤ (odrspuw_h ℚ).Rb Sg ag T ε Gi vb ∧ 1 ≤ (odrspuw_h ℚ).Rb Sg ag T ε Gj vb ∧
    (odrspuw_h ℚ).Rb Sg ag T ε (Gi ∪ Gj) vb ≤ 1 :=
  ⟨le_of_eq_of_le Rb_odrspuw_i.symm (odrspuw_below_odrspuw_h (Config.mk Sg ag T ε Gi vb false)),
    le_of_eq_of_le Rb_odrspuw_j.symm (odrspuw_below_odrspuw_h (Config.mk Sg ag T ε Gj vb false)),
    (odrspuw_h_Rb_le_blk Sg ag T ε _ wf amb ci vb).trans (by rw [blk1]; norm_num)⟩

open Examples.Relay in
theorem odrsuw_h_not_GPA : ¬ (odrsuw_h ℚ).GPA := fun h => by
  have := (h Sg ag T wf ε Gi Gj vb).1
  obtain ⟨h1, h2, h3⟩ := relay_odrsuw_h
  linarith

open Examples.Relay in
theorem odrsuw_h_not_GA : ¬ (odrsuw_h ℚ).GA := fun h => by
  have := (h Sg ag T wf ε Gi Gj disj vb).1
  obtain ⟨h1, h2, h3⟩ := relay_odrsuw_h
  linarith

open Examples.Relay in
theorem odrspuw_h_not_GPA : ¬ (odrspuw_h ℚ).GPA := fun h => by
  have := (h Sg ag T wf ε Gi Gj vb).1
  obtain ⟨h1, h2, h3⟩ := relay_odrspuw_h
  linarith

open Examples.Relay in
theorem odrspuw_h_not_GA : ¬ (odrspuw_h ℚ).GA := fun h => by
  have := (h Sg ag T wf ε Gi Gj disj vb).1
  obtain ⟨h1, h2, h3⟩ := relay_odrspuw_h
  linarith

/-! ### (PContJ) and (PCont) fail: the zero-probability witness -/

namespace ZeroProbK
open Examples.ZeroProb

theorem amb0 : (Tp (0 : ℚ)).ambLe1 = true := by decide
theorem kc0 : KC ag G (Tp (0 : ℚ)) := by unfold KC; decide
theorem card : (labelsOf ag G).card ≤ 1 := by decide

theorem odrsuw_h_zero : (odrsuw_h ℚ).Rf Sg ag (Tp (0 : ℚ)) ε G (pu2 0) = 0 :=
  (odrsuw_h_Rf_eq_odrsuw_of_card _ _ _ _ _ (wf_Tp 0 le_rfl zero_le_one) amb0 kc0 card _).trans Rf_zero

theorem odrsuw_h_pos (p : ℚ) (hp : 0 < p) : 1 ≤ (odrsuw_h ℚ).Rf Sg ag (Tp p) ε G (pu2 p) :=
  (one_le_Rf p hp).trans (odrsuw_below_odrsuw_h (Config.mk Sg ag (Tp p) ε G (pu2 p) true))

end ZeroProbK

open Examples.ZeroProb ZeroProbK in
theorem odrsuw_h_not_PContJ : ¬ (odrsuw_h ℚ).PContJ := by
  intro h
  obtain ⟨η, hη, hη'⟩ := h Sg ag (Tp 0) (wf_Tp 0 le_rfl zero_le_one) ε G (pu2 0) (1 / 2)
    (by norm_num)
  set p : ℚ := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (Tp p) (shape p) (wf_Tp p hp0.le hp1) hd).2
  rw [transport_shape, odrsuw_h_zero, sub_zero] at h2
  have h3 := odrsuw_h_pos p hp0
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

open Examples.ZeroProb ZeroProbK in
theorem odrsuw_h_not_PCont : ¬ (odrsuw_h ℚ).PCont := by
  intro h
  obtain ⟨η, hη, hη'⟩ := h Sg ag (Tp 0) (wf_Tp 0 le_rfl zero_le_one) ε G (pu2 0) (1 / 2)
    (by norm_num)
  set p : ℚ := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (Tp p) (shape p) (wf_Tp p hp0.le hp1) (nodesChanged_shape p) hd).2
  rw [transport_shape, odrsuw_h_zero, sub_zero] at h2
  have h3 := odrsuw_h_pos p hp0
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

open Examples.ZeroProb ZeroProbK in
theorem odrspuw_h_not_PContJ : ¬ (odrspuw_h ℚ).PContJ := by
  intro h
  obtain ⟨η, hη, hη'⟩ := h Sg ag (Tp 0) (wf_Tp 0 le_rfl zero_le_one) ε G (pu2 0) (1 / 2)
    (by norm_num)
  set p : ℚ := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (Tp p) (shape p) (wf_Tp p hp0.le hp1) hd).2
  rw [transport_shape, odrspuw_h_Rf_eq, odrspuw_h_Rf_eq, odrsuw_h_zero, sub_zero] at h2
  have h3 := odrsuw_h_pos p hp0
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

open Examples.ZeroProb ZeroProbK in
theorem odrspuw_h_not_PCont : ¬ (odrspuw_h ℚ).PCont := by
  intro h
  obtain ⟨η, hη, hη'⟩ := h Sg ag (Tp 0) (wf_Tp 0 le_rfl zero_le_one) ε G (pu2 0) (1 / 2)
    (by norm_num)
  set p : ℚ := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (Tp p) (shape p) (wf_Tp p hp0.le hp1) (nodesChanged_shape p) hd).2
  rw [transport_shape, odrspuw_h_Rf_eq, odrspuw_h_Rf_eq, odrsuw_h_zero, sub_zero] at h2
  have h3 := odrsuw_h_pos p hp0
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

end OrbitB

end Responsibility
