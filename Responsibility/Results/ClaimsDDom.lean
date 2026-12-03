import Responsibility.Results.B6nrv
import Responsibility.Results.Variant_odrspuw
import Responsibility.Results.CalbSeq
import Responsibility.Results.CastConv
import Responsibility.Results.CastWeighted
import Responsibility.Results.CastExamples

/-!
# Dominance gaps: odrsuw.xky fails (MBF); variants 10 and 10h fail (CALb⁰)

For robust non-dominance of the candidates (eodpsuw.t, eodksuw.t have (MBF), (CALb), `eodpsuw_t_MBF`,
`eodpsuw_t_CALb`, `eodksuw_t_MBF`, `eodksuw_t_CALb`) against the tabulated variants:

* **odrsuw.xky (`odrsuw_xky`) fails (MBF)** (`odrsuw_xky_not_MBF`): in Climate (Fig. 2(a)) the gate cuts
  every backward value of `i` to `0` (every plan of `i` carries unavoidable variant-6
  responsibility, and the clean-safe augmentation needs a harmless plan), while the forward
  value at `i`'s information set stays `1` (the gate keeps the forward part).
* **odrsuw.h (`odrsuw_h`) and its coherent version 10h (`odrspuw_h`) fail (CALb⁰)**, hence (CALb)
  (`odrsuw_h_not_CALb0`, `odrsuw_h_not_CALb`, `odrspuw_h_not_CALb0`, `odrspuw_h_not_CALb`).  Generic form
  (`RF.subself_not_CALb0`): the sub-self closure of any base `B` with a greatest orbit value
  that charges the first key holder of the hand-over tree `TH` (two agents) `≥ 1` at "go,
  safe".  (GSM) passes this to the pair, (IGC) merges the pair into one agent, (IND) merges
  the two nested nodes into one node with three deterministic outcomes, at which the safe
  action "go, safe" carries at least `1`; (CALb⁰) asks `0`.  This is the prototype's smallest
  witness (the one-node tree `{o1, o2, o3*}`), now derived.  (The prototype's `5/9` in the
  repeated risk is a failure of (SEQ), not of (CALb).)
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-! ### odrsuw.xky fails (MBF) -/

namespace Examples.Climate

theorem odrsuw_xky_Rf_v4 : (odrsuw_xky ℚ).Rf Sg ag T ε G v4 = 1 := by decide +kernel

theorem odrsuw_xky_Rb_below_v4 : ∀ q : Path v4.subtree, (odrsuw_xky ℚ).Rb Sg ag T ε G (v4.append q) = 0 :=
  Path.forall_of_all (by decide +kernel)

end Examples.Climate

open Examples.Climate in
/-- **odrsuw.xky fails (MBF)**: forward `1` at `i`'s node in Climate, backward `0` below it -/
theorem odrsuw_xky_not_MBF : ¬ (odrsuw_xky ℚ).MBF := by
  intro h
  obtain ⟨σ, q, -, -, hle⟩ := h Sg ag T wf ε G v4 (by decide)
  rw [odrsuw_xky_Rf_v4, odrsuw_xky_Rb_below_v4 q] at hle
  norm_num at hle

/-! ### Variants 10 and 10h fail (CALb⁰) -/

namespace GSMlimit

open RF.ShootIAT

/-- the hand-over tree `TH` with two agents: `false` owns the outer node, `true` the inner -/
def agH2 : SgH.Y → Bool := fun z => z.elim false fun _ => true

theorem agH2_merge : (fun y => if agH2 y = true then false else agH2 y) = agH := by
  funext y
  rcases y with _ | y <;> rfl

theorem Rb_odrsuw_TH_two : (odrsuw (ownerInfos ℚ)).Rb SgH agH2 TH ε' {false} vH = 1 := by decide +kernel
theorem Rb_odrspuw_TH_two : (odrspuw (ownerInfos ℚ)).Rb SgH agH2 TH ε' {false} vH = 1 := by decide +kernel

/-- the hand-over tree over `ℚ` and over `K` (decision and outcome nodes only) -/
def shTH : (TH (K := ℚ)).SameShape (TH (K := K)) :=
  GTree.SameShape.decision (S := SgH) (O := Bool) (K := ℚ) (L := K) none fun a => match a with
    | none => GTree.SameShape.decision (S := SgH) (O := Bool) (K := ℚ) (L := K) (some 0) fun c => match c with
      | 0 => .outcome false
      | 1 => .outcome true
    | some 0 => .outcome false

theorem shTH_isMap : (shTH (K := K)).IsMap (Rat.castHom K) := fun a => by
  rcases a with _ | i
  · intro c; fin_cases c <;> trivial
  · fin_cases i; trivial

theorem transport_vH : (shTH (K := K)).transport vH = vH := rfl

theorem Rb_odrsuw_TH_two_K : (odrsuw (ownerInfos K)).Rb SgH agH2 TH ε' {false} vH = 1 := by
  have e := (odrsuw_isCast (Rat.castHom K) castQ_strictMono SgH agH2 _ _ (shTH (K := K)) shTH_isMap
    ε' {false} vH).1
  rw [transport_vH, Rb_odrsuw_TH_two, map_one] at e
  exact e

theorem Rb_odrspuw_TH_two_K : (odrspuw (ownerInfos K)).Rb SgH agH2 TH ε' {false} vH = 1 := by
  have e := (odrspuw_isCast (Rat.castHom K) castQ_strictMono SgH agH2 _ _ (shTH (K := K)) shTH_isMap
    ε' {false} vH).1
  rw [transport_vH, Rb_odrspuw_TH_two, map_one] at e
  exact e

/-- the merged one-node tree over `ℚ` and over `K` (decision and outcome nodes only) -/
def shTH' : (TH' (K := ℚ)).SameShape (TH' (K := K)) :=
  GTree.SameShape.decision (S := SgH') (O := Bool) (K := ℚ) (L := K) none fun j => match j with
    | .inl 0 => .outcome false
    | .inl 1 => .outcome true
    | .inr 0 => .outcome false

theorem shTH'_isMap : (shTH' (K := K)).IsMap (Rat.castHom K) := fun j => by
  rcases j with c | i
  · fin_cases c <;> trivial
  · fin_cases i; trivial

/-- (CALb⁰) gives `0` at "go, safe" in the merged one-node tree -/
theorem CALb0_TH' (R : RF K) (h : R.CALb0) : R.Rb SgH' agH' TH' ε' Finset.univ v = 0 := by
  have := h SgH' agH' none _ ε' Finset.univ wfTH'
    (fun c => by rcases c with c | i <;> first | (fin_cases c <;> rfl) | (fin_cases i; rfl))
    (Finset.mem_univ _) (Sum.inl 0) .here rfl
  refine this.trans ?_
  have hv : ∀ b, lotP ε' ((fun j => Sum.elim (fun c => (childH c).relabel (SgH.addLabelHom _))
      (fun i => (otherH i).relabel (SgH.addLabelHom _)) j : (SgH'.act none).T → GTree SgH' Bool K) b) =
        if b = Sum.inl 1 then 1 else 0 := by
    intro b
    rcases b with c | i
    · fin_cases c <;> simp [lotP, childH, GTree.relabel, ε']
    · fin_cases i; simp [lotP, otherH, GTree.relabel, ε']
  have hmin : lmin (fun b => lotP ε' ((fun j => Sum.elim (fun c => (childH c).relabel (SgH.addLabelHom _))
      (fun i => (otherH i).relabel (SgH.addLabelHom _)) j : (SgH'.act none).T → GTree SgH' Bool K) b))
      (SgH'.act none).elems = 0 := by
    refine le_antisymm ((lmin_le _ (Ix.mem_elems _ (Sum.inl 0))).trans_eq ?_)
      (le_lmin _ (Ix.elems_ne_nil _) fun b _ => ?_)
    · rw [hv]; rfl
    · rw [hv]; split_ifs <;> norm_num
  rw [hmin, hv, if_neg (by decide)]
  norm_num

end GSMlimit

namespace RF

open GSMlimit RF.ShootIAT

/-- **the sub-self closure fails (CALb⁰)** as soon as its base charges the first key holder of
the two-agent hand-over tree at least `1` at "go, safe" -/
theorem subself_not_CALb0 (B : RF K) (hmax : HasMaxOf B)
    (h1 : 1 ≤ B.Rb SgH agH2 TH ε' {false} vH) : ¬ B.subself.CALb0 := by
  intro hC
  have e2 : 1 ≤ B.subself.Rb SgH agH2 TH ε' {false} vH :=
    h1.trans (le_subself hmax (Config.mk SgH agH2 TH ε' {false} vH false))
  have e3 : 1 ≤ B.subself.Rb SgH agH2 TH ε' Finset.univ vH :=
    e2.trans ((subself_GSM hmax) SgH agH2 TH wfTH ε' {false} Finset.univ
      (Finset.subset_univ _) vH).1
  have e4 : 1 ≤ B.subself.Rb SgH agH TH ε' Finset.univ vH := by
    have := ((subself_IGC hmax) SgH agH2 TH wfTH ε' Finset.univ false true (Finset.mem_univ _)
      (Finset.mem_univ _) vH).1
    rw [agH2_merge] at this
    rw [this]
    exact e3
  have e5 : 1 ≤ B.subself.Rb SgH' agH' TH' ε' Finset.univ v := by
    have := ((subself_IND hmax) Examples.INDfail.Sg 0 (.fin 0) agH wfTH wfTH' hH ε' Finset.univ rfl cH1 cH2
      cH3 cH4 cH5 v).1 rfl
    rw [vH_back] at this
    show 1 ≤ B.subself.Rb SgH' (fun z : Option SgH.Y => z.elim (agH none) agH) TH' ε'
      Finset.univ v
    rw [this]
    exact e4
  rw [CALb0_TH' _ hC] at e5
  norm_num at e5

end RF

open GSMlimit in
/-- **odrsuw.h (variant 10) fails (CALb⁰)**, over every ordered field -/
theorem odrsuw_h_not_CALb0 : ¬ (odrsuw_h K).CALb0 :=
  RF.subself_not_CALb0 _ hasMax Rb_odrsuw_TH_two_K.symm.le

theorem odrsuw_h_not_CALb : ¬ (odrsuw_h K).CALb := fun h => odrsuw_h_not_CALb0 ((odrsuw_h K).CALb_CALb0 h)

open GSMlimit in
/-- **variant 10h fails (CALb⁰)**, over every ordered field -/
theorem odrspuw_h_not_CALb0 : ¬ (odrspuw_h K).CALb0 :=
  RF.subself_not_CALb0 _ hasMax_odrspuw Rb_odrspuw_TH_two_K.symm.le

theorem odrspuw_h_not_CALb : ¬ (odrspuw_h K).CALb := fun h => odrspuw_h_not_CALb0 ((odrspuw_h K).CALb_CALb0 h)

end Responsibility
