import Responsibility.Results.INDclosure
import Responsibility.Results.Sweep12A
import Responsibility.Results.NoPContAMF
import Responsibility.Results.Gaps233X

/-!
# odrspuw.tm (7hi) fails (ICPs), (IATchn) and (IZPn)

The (IND) closure of odrspuw.t merges and splits complete-information nodes.  Cloning a
possibility of an ambiguity node copies its subtree, so every label in it occurs twice and no
(IND) move applies any more: on the orbit of the clone odrspuw.t is constant (`SAInv`,
`odrspuw_t_orbit_const`), so odrspuw.tm equals odrspuw.t there.  Before the cloning the (IND) split
is available.  With the merged tree of `Examples.IND_odrspuw_Fail` (odrspuw.t `1`, odrspuw.tm `3/2`)
as the only possibility of an ambiguity node: before cloning odrspuw.tm is at least odrspuw.t of
the split tree, `3/2`; after cloning it is odrspuw.t, which has (ICPs), `1`.

The same for (IATchn): pulling an ambiguity node with two possibilities before a chance node
copies the other branch of the chance node (`Old2`, `New2`).  And for (IZPn): a probability-`0`
copy of the merged tree blocks the (IND) moves; deleting it (no nesting of one agent's labels is
removed) unblocks them (`Old3`, `New3`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.Clone_odrspuw_tm

def pz : (Ix.opt (Ix.fin 0)).T → ℚ := fun j => j.elim 0 fun _ => 1

theorem val_false {I : Type} [DecidableEq I] (R : RF K) (G : Group I) {O : Type} (S : Sig)
    (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (p : Path T) :
    (NConf.mk S ag T ε p false).val R G = R.Rb S ag T ε G p := rfl

open IND_odrspuw_Fail

/-- eliminating an ambiguity node or a chance node with one successor keeps odrspuw.t -/
theorem odrspuw_t_amb1 {S : Sig} {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    (t : GTree S (Fin 2) K) (ht : t.WF) (q : Path t) (hq : q.subtree.isOutcome = true) :
    (odrspuw_t K).Rb S ag (.ambiguity (.fin 0) fun _ => t) ε G (.cons (.amb 0) q) = (odrspuw_t K).Rb S ag t ε G q := by
  have hw : (GTree.ambiguity (S := S) (.fin 0) fun _ => t).WF := by
    simp only [GTree.WF, GTree.wfB, List.all_eq_true]
    intro i _; exact ht
  exact ((odrspuw_t_ISTout S ag hw ht (Ctx.here (IST.amb t)) ε G (fun l hl y hy => by
    simp only [Ctx.locals, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; cases hy) q).1 hq).symm

theorem odrspuw_t_chn1 {S : Sig} {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    (t : GTree S (Fin 2) ℚ) (ht : t.WF) (q : Path t) (hq : q.subtree.isOutcome = true) :
    (odrspuw_t ℚ).Rb S ag (.chance (.fin 0) (fun i => pz (some i)) fun _ => t) ε G (.cons (.chn 0) q) =
      (odrspuw_t ℚ).Rb S ag t ε G q := by
  have hw : (GTree.chance (S := S) (.fin 0) (fun i => pz (some i)) fun _ => t).WF := by
    simp [GTree.WF, GTree.wfB, Ix.elems, List.finRange, pz]
    exact ht
  exact ((odrspuw_t_ISTout S ag hw ht (Ctx.here (IST.chn _ t)) ε G (fun l hl y hy => by
    simp only [Ctx.locals, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl; cases hy) q).1 hq).symm

/-- the merged tree as the only possibility of an ambiguity node -/
def Old : GTree Sg₂ (Fin 2) ℚ := .ambiguity (.fin 0) fun _ => T'
/-- its split version -/
def OldS : GTree Sg₁ (Fin 2) ℚ := .ambiguity (.fin 0) fun _ => T
/-- the possibility cloned -/
def New : GTree Sg₂ (Fin 2) ℚ := .ambiguity (.opt (.fin 0)) fun j => j.elim T' fun _ => T'

def hI : Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) OldS Old := .ambiguity (.fin 0) fun _ => h
def hC : Ctx (SigHom.id Sg₂) Responsibility.ICP Old New := .here (ICP.clone (.fin 0) (fun _ => T') 0)

def qO : Path Old := .cons (.amb 0) q'
def qN : Path New := .cons (.amb none) q'

theorem wfO : Old.WF := by decide +kernel
theorem wfOS : OldS.WF := by decide +kernel
theorem wfN : New.WF := by decide +kernel

theorem back_qN : hC.back ICP.bk qN = qO := rfl

theorem odrspuw_t_OldS : (odrspuw_t ℚ).Rb Sg₁ ag OldS ε G (hI.back IND.bk qO) = 3 / 2 :=
  (odrspuw_t_amb1 ag G T wf _ rfl).trans odrspuw_t_T
theorem odrspuw_t_New : (odrspuw_t ℚ).Rb Sg₂ ag' New ε G qN = 1 := by
  rw [(odrspuw_t_ICPs Sg₂ ag' wfO wfN hC ε G trivial qN).1 rfl, back_qN]
  exact (odrspuw_t_amb1 ag' G T' wf' q' rfl).trans odrspuw_t_T'

theorem sa_New : SAInv New := by
  unfold SAInv
  decide +kernel

theorem odrspuw_tm_Old : 3 / 2 ≤ (odrspuw_tm ℚ).Rb Sg₂ ag' Old ε G qO := by
  have e : (odrspuw_tm ℚ).Rb Sg₂ ag' Old ε G qO = (odrspuw_tm ℚ).Rb Sg₁ ag OldS ε G (hI.back IND.bk qO) :=
    (odrspuw_tm_IND Sg 0 (.fin 0) ag wfOS wfO hI ε G rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) qO).1 rfl
  rw [e, ← odrspuw_t_OldS]
  exact (odrspuw_t_le_odrspuw_tm _ _ _ _ _ _).1

theorem odrspuw_tm_New : (odrspuw_tm ℚ).Rb Sg₂ ag' New ε G qN ≤ 1 := by
  refine RF.indClosure_le_of odrspuw_t_indHasMax G (NConf.mk Sg₂ ag' New ε qN false) fun d hd => ?_
  have hc := (odrspuw_t_orbit_const G (NConf.mk Sg₂ ag' New ε qN false) wfN sa_New d hd).2.2
  rw [hc, val_false]
  exact odrspuw_t_New.le

end Examples.Clone_odrspuw_tm

open Examples.Clone_odrspuw_tm Examples.IND_odrspuw_Fail in
/-- **odrspuw.tm fails (ICPs)** -/
theorem odrspuw_tm_not_ICPs : ¬ (odrspuw_tm ℚ).ICPs := by
  intro hR
  have e := (hR Sg₂ ag' wfO wfN hC ε G trivial qN).1 rfl
  rw [back_qN] at e
  have h1 := odrspuw_tm_Old
  have h2 := odrspuw_tm_New
  rw [e] at h2
  linarith

namespace Examples.Clone_odrspuw_tm

open IND_odrspuw_Fail

def inner : (Ix.fin 1).T → GTree Sg₂ (Fin 2) ℚ := fun _ => .outcome 0
def innerS : (Ix.fin 1).T → GTree Sg₁ (Fin 2) ℚ := fun _ => .outcome 0
def Old2 : GTree Sg₂ (Fin 2) ℚ := .chance (.opt (.fin 0)) pz fun j => j.elim (.ambiguity (.fin 1) inner) fun _ => T'
def Old2S : GTree Sg₁ (Fin 2) ℚ := .chance (.opt (.fin 0)) pz fun j => j.elim (.ambiguity (.fin 1) innerS) fun _ => T
def New2 : GTree Sg₂ (Fin 2) ℚ :=
  .ambiguity (.fin 1) fun k => .chance (.opt (.fin 0)) pz fun j => j.elim (inner k) fun _ => T'

def hI2 : Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) Old2S Old2 :=
  .chance (.opt (.fin 0)) pz fun j => match j with
    | none => .ambiguity (.fin 1) fun _ => .outcome 0
    | some _ => h
def hC2 : Ctx (SigHom.id Sg₂) Responsibility.IATchn Old2 New2 :=
  .here (IATchn.pull (.fin 0) (.fin 1) pz inner fun _ => T')

def qO2 : Path Old2 := .cons (.chn (some 0)) q'
def qN2 : Path New2 := .cons (.amb 0) (.cons (.chn (some 0)) q')

theorem wfO2 : Old2.WF := by decide +kernel
theorem wfO2S : Old2S.WF := by decide +kernel
theorem wfN2 : New2.WF := by decide +kernel

theorem back_qN2 : hC2.back IATchn.bk qN2 = qO2 := rfl

def Old2Z : GTree Sg₂ (Fin 2) ℚ := .chance (.fin 0) (fun i => pz (some i)) fun _ => T'
def Old2SZ : GTree Sg₁ (Fin 2) ℚ := .chance (.fin 0) (fun i => pz (some i)) fun _ => T
def cz2 : (Ix.opt (Ix.fin 0)).T → GTree Sg₂ (Fin 2) ℚ := fun j => j.elim (.ambiguity (.fin 1) inner) fun _ => T'
def cz2S : (Ix.opt (Ix.fin 0)).T → GTree Sg₁ (Fin 2) ℚ := fun j => j.elim (.ambiguity (.fin 1) innerS) fun _ => T
def hZ2 : Ctx (SigHom.id Sg₂) Responsibility.IZP Old2 Old2Z := .here (IZP.zero (.fin 0) pz cz2 rfl)
def hZ2S : Ctx (SigHom.id Sg₁) Responsibility.IZP Old2S Old2SZ := .here (IZP.zero (.fin 0) pz cz2S rfl)

theorem wfO2Z : Old2Z.WF := by decide +kernel
theorem wfO2SZ : Old2SZ.WF := by decide +kernel

theorem odrspuw_t_Old2S : (odrspuw_t ℚ).Rb Sg₁ ag Old2S ε G (hI2.back IND.bk qO2) = 3 / 2 := by
  have e := (odrspuw_t_IZP1' Sg₁ ag wfO2S wfO2SZ hZ2S ε G ⟨rfl, fun l hl y hy => by
    have hl' : hZ2S.locals = [⟨_, _, IZP.zero (.fin 0) pz cz2S rfl⟩] := rfl
    rw [hl', List.mem_singleton] at hl
    subst hl
    exact absurd hy (by revert y; decide)⟩ (.cons (.chn 0) (h.back IND.bk q'))).1 rfl
  rw [show hI2.back IND.bk qO2 = hZ2S.back IZP.bk (.cons (.chn 0) (h.back IND.bk q')) from rfl, ← e]
  exact (odrspuw_t_chn1 ag G T wf _ rfl).trans odrspuw_t_T
theorem odrspuw_t_New2 : (odrspuw_t ℚ).Rb Sg₂ ag' New2 ε G qN2 = 1 := by
  rw [(odrspuw_t_IATchn Sg₂ ag' wfO2 wfN2 hC2 ε G trivial qN2).1 rfl, back_qN2]
  have e := (odrspuw_t_IZP1' Sg₂ ag' wfO2 wfO2Z hZ2 ε G ⟨rfl, fun l hl y hy => by
    have hl' : hZ2.locals = [⟨_, _, IZP.zero (.fin 0) pz cz2 rfl⟩] := rfl
    rw [hl', List.mem_singleton] at hl
    subst hl
    exact absurd hy (by revert y; decide)⟩ (.cons (.chn 0) q')).1 rfl
  rw [show qO2 = hZ2.back IZP.bk (.cons (.chn 0) q') from rfl, ← e]
  exact (odrspuw_t_chn1 ag' G T' wf' q' rfl).trans odrspuw_t_T'

theorem sa_New2 : SAInv New2 := by
  unfold SAInv
  decide +kernel

theorem odrspuw_tm_Old2 : 3 / 2 ≤ (odrspuw_tm ℚ).Rb Sg₂ ag' Old2 ε G qO2 := by
  have e : (odrspuw_tm ℚ).Rb Sg₂ ag' Old2 ε G qO2 = (odrspuw_tm ℚ).Rb Sg₁ ag Old2S ε G (hI2.back IND.bk qO2) :=
    (odrspuw_tm_IND Sg 0 (.fin 0) ag wfO2S wfO2 hI2 ε G rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) qO2).1 rfl
  rw [e, ← odrspuw_t_Old2S]
  exact (odrspuw_t_le_odrspuw_tm _ _ _ _ _ _).1

theorem odrspuw_tm_New2 : (odrspuw_tm ℚ).Rb Sg₂ ag' New2 ε G qN2 ≤ 1 := by
  refine RF.indClosure_le_of odrspuw_t_indHasMax G (NConf.mk Sg₂ ag' New2 ε qN2 false) fun d hd => ?_
  have hc := (odrspuw_t_orbit_const G (NConf.mk Sg₂ ag' New2 ε qN2 false) wfN2 sa_New2 d hd).2.2
  rw [hc, val_false]
  exact odrspuw_t_New2.le

end Examples.Clone_odrspuw_tm

open Examples.Clone_odrspuw_tm Examples.IND_odrspuw_Fail in
/-- **odrspuw.tm fails (IATchn)**, hence (IAT) -/
theorem odrspuw_tm_not_IATchn : ¬ (odrspuw_tm ℚ).IATchn := by
  intro hR
  have e := (hR Sg₂ ag' wfO2 wfN2 hC2 ε G trivial qN2).1 rfl
  rw [back_qN2] at e
  have h1 := odrspuw_tm_Old2
  have h2 := odrspuw_tm_New2
  rw [e] at h2
  linarith

namespace Examples.Clone_odrspuw_tm

open IND_odrspuw_Fail

def cz3 : (Ix.opt (Ix.fin 0)).T → GTree Sg₂ (Fin 2) ℚ := fun j => j.elim T' fun _ => T'
/-- the merged tree behind a chance node whose probability-`0` branch is a copy of it -/
def Old3 : GTree Sg₂ (Fin 2) ℚ := .chance (.opt (.fin 0)) pz cz3
/-- after the deletion -/
def New3 : GTree Sg₂ (Fin 2) ℚ := .chance (.fin 0) (fun i => pz (some i)) fun i => cz3 (some i)
/-- the split version of `New3` -/
def New3S : GTree Sg₁ (Fin 2) ℚ := .chance (.fin 0) (fun i => pz (some i)) fun _ => T

def hZ3 : Ctx (SigHom.id Sg₂) Responsibility.IZP Old3 New3 := .here (IZP.zero (.fin 0) pz cz3 rfl)
def hI3 : Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) New3S New3 :=
  .chance (.fin 0) (fun i => pz (some i)) fun _ => h

def qN3 : Path New3 := .cons (.chn 0) q'
def qO3 : Path Old3 := .cons (.chn (some 0)) q'

theorem wfO3 : Old3.WF := by decide +kernel
theorem wfN3 : New3.WF := by decide +kernel
theorem wfN3S : New3S.WF := by decide +kernel

theorem back_qN3 : hZ3.back IZP.bk qN3 = qO3 := rfl

theorem condIZPn3 : ∀ pr : Sg₂.Y × Sg₂.Y, ag' pr.1 = ag' pr.2 →
    (pr ∈ Old3.nestPairs ↔ pr ∈ New3.nestPairs) := by decide +kernel

theorem odrspuw_t_New3S : (odrspuw_t ℚ).Rb Sg₁ ag New3S ε G (hI3.back IND.bk qN3) = 3 / 2 :=
  (odrspuw_t_chn1 ag G T wf _ rfl).trans odrspuw_t_T
theorem odrspuw_t_Old3 : (odrspuw_t ℚ).Rb Sg₂ ag' Old3 ε G qO3 = 1 := by
  rw [← back_qN3, ← (odrspuw_t_IZPn Sg₂ ag' wfO3 wfN3 hZ3 ε G condIZPn3 qN3).1 rfl]
  exact (odrspuw_t_chn1 ag' G T' wf' q' rfl).trans odrspuw_t_T'

theorem sa_Old3 : SAInv Old3 := by
  unfold SAInv
  decide +kernel

theorem odrspuw_tm_New3 : 3 / 2 ≤ (odrspuw_tm ℚ).Rb Sg₂ ag' New3 ε G qN3 := by
  have e : (odrspuw_tm ℚ).Rb Sg₂ ag' New3 ε G qN3 = (odrspuw_tm ℚ).Rb Sg₁ ag New3S ε G (hI3.back IND.bk qN3) :=
    (odrspuw_tm_IND Sg 0 (.fin 0) ag wfN3S wfN3 hI3 ε G rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) qN3).1 rfl
  rw [e, ← odrspuw_t_New3S]
  exact (odrspuw_t_le_odrspuw_tm _ _ _ _ _ _).1

theorem odrspuw_tm_Old3 : (odrspuw_tm ℚ).Rb Sg₂ ag' Old3 ε G qO3 ≤ 1 := by
  refine RF.indClosure_le_of odrspuw_t_indHasMax G (NConf.mk Sg₂ ag' Old3 ε qO3 false) fun d hd => ?_
  have hc := (odrspuw_t_orbit_const G (NConf.mk Sg₂ ag' Old3 ε qO3 false) wfO3 sa_Old3 d hd).2.2
  rw [hc, val_false]
  exact odrspuw_t_Old3.le

end Examples.Clone_odrspuw_tm

open Examples.Clone_odrspuw_tm Examples.IND_odrspuw_Fail in
/-- **odrspuw.tm fails (IZPn)** -/
theorem odrspuw_tm_not_IZPn : ¬ (odrspuw_tm ℚ).IZPn := by
  intro hR
  have e := (hR Sg₂ ag' wfO3 wfN3 hZ3 ε G condIZPn3 qN3).1 rfl
  rw [back_qN3] at e
  have h1 := odrspuw_tm_New3
  have h2 := odrspuw_tm_Old3
  rw [← e] at h2
  linarith

end Responsibility
