import Responsibility.Results.OrbitC
import Responsibility.Results.FCS

/-!
# Variants 10 and 10h have (FCS)

(FCS) asks that forward responsibility does not change when the event is complemented
(`RF.FCS`).  Variant 6 fails it (`odrsuw_not_FCS`), variant 8 has it (`odrsuw_i_FCS`).

* No orbit move looks at the event except through the outcomes it renames, so complementing the
  event commutes with the moves (`EqStep.compl`, `OrbitStep.compl`, `Deriv.compl`): the orbit of
  the complemented configuration is the complemented orbit.
* Variant 8 lies between variant 6 and variant 10 on every configuration (`val_odrsuw_le_odrsuw_i`;
  `OrbitC.odrsuw_i_le_odrsuw_h_Rf`: the fictitious groups of variant 8 are on the orbit).  So for a
  forward configuration `d` on the orbit of `c`,
  `odrsuw(d) ≤ odrsuw_i(d) = odrsuw_i(d̄) ≤ odrsuw_h(d̄) ≤ odrsuw_h(c̄)` (bars: complemented event), hence
  `odrsuw_h(c) ≤ odrsuw_h(c̄)` (`orbitMax_le_compl`), and the same with the event complemented once more
  gives the converse (`odrsuw_h_Rf_event_congr` for `¬¬ε`).
* Variant 10h has variant 10's forward part (`odrspuw_h_Rf_eq`).

So **10, 10h FCS ✓** (`odrsuw_h_FCS`, `odrspuw_h_FCS`), confirming the prototype's p✓.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- the configuration with the event complemented -/
def Config.compl (c : Config ℚ) : Config ℚ :=
  Config.mk c.S c.ag c.T (fun o => ¬ c.ε o) c.G c.p c.fwd

theorem EqStep.compl {c c' : Config ℚ} (h : EqStep c c') : EqStep c.compl c'.compl := by
  cases h with
  | own S ag ag' T ε G G' hm p b => exact EqStep.own S ag ag' T (fun o => ¬ ε o) G G' hm p b
  | igc S ag T hT ε G i i' hi hi' p b =>
    exact EqStep.igc S ag T hT (fun o => ¬ ε o) G i i' hi hi' p b
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    exact EqStep.ind S y' ι ag T T' hT hT' h (fun o => ¬ ε o) G hag c1 c2 c3 c4 c5 q hq
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    exact EqStep.indf S y' ι ag T T' hT hT' h (fun o => ¬ ε o) G hag c1 c2 c3 c4 c5 q hq hql
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact EqStep.iat S ι κ ag T T' hT hT' h (fun o => ¬ ε o) G c1 q hq
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    exact EqStep.iatf S ι κ ag T T' hT hT' h (fun o => ¬ ε o) G c1 q hq
  | iatc S ag T T' hT hT' h ε G q hq =>
    exact EqStep.iatc S ag T T' hT hT' h (fun o => ¬ ε o) G q hq
  | iatcf S ag T T' hT hT' h ε G q hq =>
    exact EqStep.iatcf S ag T T' hT hT' h (fun o => ¬ ε o) G q hq
  | ist S ag T T' hT hT' h hc ε G q hq =>
    exact EqStep.ist S ag T T' hT hT' h hc (fun o => ¬ ε o) G q hq
  | istf S ag T T' hT hT' h hc ε G q hq =>
    exact EqStep.istf S ag T T' hT hT' h hc (fun o => ¬ ε o) G q hq
  | reidx S ag T T' hT hT' h ε G q hq =>
    exact EqStep.reidx S ag T T' hT hT' h (fun o => ¬ ε o) G q hq
  | reidxf S ag T T' hT hT' h ε G q hq =>
    exact EqStep.reidxf S ag T T' hT hT' h (fun o => ¬ ε o) G q hq
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact EqStep.iso S S' φ hf g ag ag' hag T T' h hT (fun o => ¬ ε o) (fun o => ¬ ε' o)
      (fun o => not_congr (hε o)) G q b

theorem OrbitStep.compl {c c' : Config ℚ} (h : OrbitStep c c') : OrbitStep c.compl c'.compl := by
  cases h with
  | eq h => exact OrbitStep.eq h.compl
  | eq' h => exact OrbitStep.eq' h.compl
  | sub S ag T hT ε G H hH p b => exact OrbitStep.sub S ag T hT (fun o => ¬ ε o) G H hH p b
  | pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr =>
    exact OrbitStep.pam S ι ag y T T' hT hT' h (fun o => ¬ ε o) G q hl hq hy c1 r hr
  | cam S ι ag y T T' hT hT' h ε G q hl hq hy c1 =>
    exact OrbitStep.cam S ι ag y T T' hT hT' h (fun o => ¬ ε o) G q hl hq hy c1

theorem Deriv.compl {c c' : Config ℚ} (h : Deriv c c') : Deriv c.compl c'.compl := by
  induction h with
  | refl => exact Deriv.refl _
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih hs.compl

/-- the orbit maximum of a forward configuration does not decrease when the event is
complemented -/
theorem orbitMax_le_compl {c : Config ℚ} (hc : c.T.WF) (hf : c.fwd = true) :
    orbitMax c ≤ orbitMax c.compl := by
  obtain ⟨d, hd, hx⟩ := (orbitMax_spec hasMax c).1
  rw [hx]
  have hdw : d.T.WF := hd.wf hc
  have hdf : d.fwd = true := (Deriv.fwd_eq hd).trans hf
  have h8 : d.val (odrsuw (ownerInfos ℚ)) ≤ d.compl.val (odrsuw_h ℚ) := by
    refine (OrbitB.val_odrsuw_le_odrsuw_i d).trans ?_
    rcases d with ⟨S, ag, T, ε, G, p, b⟩
    subst hdf
    show (odrsuw_i ℚ).Rf S ag T ε G p ≤ (odrsuw_h ℚ).Rf S ag T (fun o => ¬ ε o) G p
    rw [← odrsuw_i_FCS S ag T hdw ε G p]
    exact OrbitC.odrsuw_i_le_odrsuw_h_Rf ag hdw (fun o => ¬ ε o) G p
  rw [odrsuw_h_val] at h8
  exact h8.trans (orbitMax_le_of_deriv hasMax hd.compl)

/-- variant 10's forward responsibility depends on the event only up to equivalence -/
theorem odrsuw_h_Rf_event_congr {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    {ε ε' : Event O} [DecidablePred ε] [DecidablePred ε'] (h : ∀ o, ε o ↔ ε' o) (G : Group I)
    (p : Path T) : (odrsuw_h K).Rf S ag T ε G p = (odrsuw_h K).Rf S ag T ε' G p := by
  obtain rfl : ε = ε' := funext fun o => propext (h o)
  congr

/-- **variant 10 has (FCS)** -/
theorem odrsuw_h_FCS : (odrsuw_h ℚ).FCS := by
  intro I O _ S ag T hT ε _ G p
  have h1 : (odrsuw_h ℚ).Rf S ag T ε G p ≤ (odrsuw_h ℚ).Rf S ag T (fun o => ¬ ε o) G p :=
    orbitMax_le_compl (c := Config.mk S ag T ε G p true) hT rfl
  have h2 : (odrsuw_h ℚ).Rf S ag T (fun o => ¬ ε o) G p ≤ (odrsuw_h ℚ).Rf S ag T (fun o => ¬ ¬ ε o) G p :=
    orbitMax_le_compl (c := Config.mk S ag T (fun o => ¬ ε o) G p true) hT rfl
  rw [odrsuw_h_Rf_event_congr S ag T (fun o => not_not) G p] at h2
  exact le_antisymm h2 h1

/-- **variant 10h has (FCS)**: its forward part is variant 10's -/
theorem odrspuw_h_FCS : (odrspuw_h ℚ).FCS := by
  intro I O _ S ag T hT ε _ G p
  rw [odrspuw_h_Rf_eq, odrspuw_h_Rf_eq]
  exact odrsuw_h_FCS S ag T hT ε G p

end Responsibility
