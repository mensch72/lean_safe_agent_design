import Responsibility.Results.OrbitC
import Responsibility.Results.OrbitB_HookIso
import Responsibility.Results.NoPContAMF
import Responsibility.Results.Sweep12B

/-!
# Orbit 10D: variants 10 and 10h fail (IZPn), hence (IZP)

A probability-`0` branch can block the moves of the orbit: the complete-information moves
((IND), (PAM), (CAM)) need a label of the group that occurs once.  In the hook tree with the
board (`Examples.Hook.TB (1/4)`) the orbit charges `k` with `1` at `v3`
(`OrbitB.HookB.hookB_k_v3_v4`: renaming, unmerging `k1`, handing the inner node to a new
agent, (GSM)), while variant 6 gives `0`.  Put `TB` behind a chance node whose other branch has
probability `0` and contains a copy of `k`'s two nodes under a fair coin (`Told`).  Now both
labels of `k` occur twice, no complete-information move applies to `k`, and the orbit stays
below variant 8 (`OrbitB.odrsuw_h_Rb_le_odrsuw_i`), which gives `0` at `v3` (kernel computation).
Removing the branch (an (IZP) step, which removes no nesting of one agent's labels, so (IZPn)
applies) and the then trivial chance node ((IST), an orbit move) gives back `TB`: `0` becomes `1`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitD

open OrbitB Examples.Hook

def pz : (Ix.opt (Ix.fin 0)).T → ℚ := fun j => j.elim 0 fun _ => 1
/-- the removed branch: `k`'s two nodes under a fair coin -/
def Zb : GTree SgB (Fin 9) ℚ := .chance (.fin 1) ![1/2, 1/2] ![K1, K2]
def cz : (Ix.opt (Ix.fin 0)).T → GTree SgB (Fin 9) ℚ := fun j => j.elim Zb fun _ => TB (1/4)
/-- the hook tree behind a chance node with a probability-`0` copy of `k`'s nodes -/
def Told : GTree SgB (Fin 9) ℚ := .chance (.opt (.fin 0)) pz cz
/-- after the deletion: the hook tree below a chance node with one successor -/
def Tnew : GTree SgB (Fin 9) ℚ := .chance (.fin 0) (fun i => pz (some i)) fun i => cz (some i)

def hz : Ctx (SigHom.id SgB) Responsibility.IZP Told Tnew := .here (IZP.zero (.fin 0) pz cz rfl)
def hs : Ctx (SigHom.id SgB) Responsibility.IST Tnew (TB (1/4)) := .here (IST.chn _ (TB (1/4)))

def w3 : Path Told := .cons (.chn (some 0)) (v3 _)
def u3 : Path Tnew := .cons (.chn 0) (v3 _)

theorem wfOld : Told.WF := by decide +kernel
theorem wfNew : Tnew.WF := by decide +kernel
theorem wfTB4 : (TB (1/4 : ℚ)).WF := by decide +kernel
theorem ambOld : Told.ambLe1 = true := by decide
theorem kcOld : KC agB Gk Told := by unfold KC; decide +kernel
theorem condIZPn : ∀ pr : SgB.Y × SgB.Y, agB pr.1 = agB pr.2 →
    (pr ∈ Told.nestPairs ↔ pr ∈ Tnew.nestPairs) := by decide +kernel

theorem odrsuw_i_w3 : (odrsuw_i ℚ).Rb SgB agB Told ε Gk w3 = 0 := by decide +kernel

theorem back_u3 : hz.back IZP.bk u3 = w3 := rfl
theorem back_v3 : hs.back IST.bk (v3 _) = u3 := rfl

theorem hcIST : ∀ l ∈ hs.locals, ∀ y ∈ l.2.2.label?, (TB (1/4 : ℚ)).countLabel y = 0 := by
  intro l hl y hy
  simp only [hs, Ctx.locals, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  cases hy

theorem odrsuw_h_old : (odrsuw_h ℚ).Rb SgB agB Told ε Gk w3 ≤ 0 :=
  (odrsuw_h_Rb_le_odrsuw_i SgB agB Told ε Gk wfOld ambOld kcOld w3).trans (le_of_eq odrsuw_i_w3)

theorem odrspuw_h_old : (odrspuw_h ℚ).Rb SgB agB Told ε Gk w3 ≤ 0 :=
  (odrspuw_h_le_odrsuw_h (Config.mk SgB agB Told ε Gk w3 false) wfOld).trans odrsuw_h_old

theorem odrsuw_h_new : (odrsuw_h ℚ).Rb SgB agB Tnew ε Gk u3 = 1 := by
  have e := ((odrsuw_h_IST hasMax) SgB agB wfNew wfTB4 hs ε Gk hcIST (v3 _)).1 rfl
  rw [back_v3] at e
  rw [← e]
  exact HookB.hookB_k_v3_v4.1

theorem odrspuw_h_new : (odrspuw_h ℚ).Rb SgB agB Tnew ε Gk u3 = 1 := by
  have e := (odrspuw_h_IST SgB agB wfNew wfTB4 hs ε Gk hcIST (v3 _)).1 rfl
  rw [back_v3] at e
  rw [← e]
  exact HookB.hookB_k_v3_v4.2.1

/-- a function charging `1` after and at most `0` before the deletion fails (IZPn) -/
theorem not_IZPn_of (R : RF ℚ) (h1 : R.Rb SgB agB Tnew ε Gk u3 = 1)
    (h0 : R.Rb SgB agB Told ε Gk w3 ≤ 0) : ¬ R.IZPn := by
  intro hR
  have e := (hR SgB agB wfOld wfNew hz ε Gk condIZPn u3).1 rfl
  rw [back_u3, h1] at e
  rw [← e] at h0
  norm_num at h0

/-- **odrsuw.h fails (IZPn)** -/
theorem odrsuw_h_not_IZPn : ¬ (odrsuw_h ℚ).IZPn := not_IZPn_of _ odrsuw_h_new odrsuw_h_old
/-- **odrspuw.h fails (IZPn)** -/
theorem odrspuw_h_not_IZPn : ¬ (odrspuw_h ℚ).IZPn := not_IZPn_of _ odrspuw_h_new odrspuw_h_old
/-- **odrsuw.h fails (IZP)** -/
theorem odrsuw_h_not_IZP : ¬ (odrsuw_h ℚ).IZP := fun h => odrsuw_h_not_IZPn (RF.IZPn_of_IZP _ h)
/-- **odrspuw.h fails (IZP)** -/
theorem odrspuw_h_not_IZP : ¬ (odrspuw_h ℚ).IZP := fun h => odrspuw_h_not_IZPn (RF.IZPn_of_IZP _ h)

end OrbitD

end Responsibility
