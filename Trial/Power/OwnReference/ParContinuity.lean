import Trial.Power.OwnReference.ParHomotopy

/-!
# Continuity of the constrained family `Par` in its numeric parameters
-/

namespace SafeAgents.Constrained

/-- The rule with the two strengths `betaA`, `betaP` changed. -/
def Par.withStrengths (P : Par) (betaA betaP : ℝ) : Par :=
  { P with betaA := betaA, betaP := betaP }

/-- The rule with the threshold `crit` changed. -/
def Par.withCrit (P : Par) (crit : ℝ) : Par :=
  { P with crit := crit }

/-- The rule with the band width `band` changed. -/
def Par.withBand (P : Par) (band : ℝ) : Par :=
  { P with band := band }

/-- The rule with the least margin `floor` changed. -/
def Par.withFloor (P : Par) (floor : ℝ) : Par :=
  { P with floor := floor }

/-- The rule with the pair of penalty numbers `(betaL, scale)` changed. -/
def Par.withPenaltyCoeff (P : Par) (betaL scale : ℝ) : Par :=
  { P with betaL := betaL, scale := scale }

end SafeAgents.Constrained

namespace SafeAgents.Constrained.ParHomotopy

open Filter Topology
open SafeAgents.Constrained

variable {A : Type}

/-! ### A general reduction to the net scores -/

/-- If the net scores depend continuously on a parameter, so do the laws. -/
theorem continuous_law_of_continuous_net {X : Type} [TopologicalSpace X]
    {l : List A} (hl : l ≠ []) (hn : l.Nodup)
    (F : X → Par) (hF : ∀ x, 0 < (F x).beta)
    (c : X → ChoicePoint A) (hc : ∀ x, (c x).menu = l)
    (r : X → ℝ)
    (hnet : Continuous fun x => fun a => (F x).net (c x) (r x) a) :
    Continuous fun x => fun a => (F x).law (c x) (r x) a := by
  have hpol : Continuous fun x => fun a =>
      (boltz l (fun b => (F x).net (c x) (r x) b)).toFinsupp a :=
    (SafeAgents.SoftmaxHomotopy.continuous_policy hl hn).comp hnet
  have heq : (fun x => fun a => (F x).law (c x) (r x) a) =
      fun x => fun a => (boltz l (fun b => (F x).net (c x) (r x) b)).toFinsupp a := by
    funext x a
    have h := congrFun (law_eq_boltz (hF x) (c x) (r x)) a
    simpa [hc x] using h
  rw [heq]
  exact hpol

/-- If the net scores depend continuously on a parameter in a set, so do the laws. -/
theorem continuousOn_law_of_continuousOn_net {X : Type} [TopologicalSpace X]
    {l : List A} (hl : l ≠ []) (hn : l.Nodup)
    (F : X → Par) (hF : ∀ x, 0 < (F x).beta)
    (c : X → ChoicePoint A) (hc : ∀ x, (c x).menu = l)
    (r : X → ℝ) {s : Set X}
    (hnet : ContinuousOn (fun x => fun a => (F x).net (c x) (r x) a) s) :
    ContinuousOn (fun x => fun a => (F x).law (c x) (r x) a) s := by
  rw [continuousOn_pi]
  intro a
  by_cases ha : a ∈ l
  · have heq : (fun x => (F x).law (c x) (r x) a) = fun x =>
        Real.exp ((F x).net (c x) (r x) a) /
          (l.map fun b => Real.exp ((F x).net (c x) (r x) b)).sum := by
      funext x
      have h := congrFun (law_eq_boltz (hF x) (c x) (r x)) a
      rw [h, hc x, boltz_apply hn _ ha]
    rw [heq]
    have hc' : ContinuousOn (fun x => fun b => (F x).net (c x) (r x) b) s := hnet
    have hcomp : ∀ b, ContinuousOn (fun x => (F x).net (c x) (r x) b) s :=
      fun b => (continuousOn_pi.1 hc') b
    have hnum : ContinuousOn (fun x => Real.exp ((F x).net (c x) (r x) a)) s :=
      (hcomp a).rexp
    have hsum : ContinuousOn
        (fun x => (l.map fun b => Real.exp ((F x).net (c x) (r x) b)).sum) s :=
      continuousOn_list_sum l fun b _ => (hcomp b).rexp
    exact hnum.div hsum fun x _ =>
      (sum_exp_pos hl (fun b => (F x).net (c x) (r x) b)).ne'
  · have heq : (fun x => (F x).law (c x) (r x) a) = fun _ => 0 := by
      funext x
      have h := congrFun (law_eq_boltz (hF x) (c x) (r x)) a
      rw [h, hc x, boltz_apply_out _ (by simpa [hc x] using ha)]
      -- wait ha : a ∉ l; after rw h, hc x goal a ∉ l?
    rw [heq]
    exact continuousOn_const

/-! ### Continuity in the reference and the two strengths -/

/-- The net scores of a fixed choice point are continuous in `(r, betaA, betaP)`. -/
theorem continuous_net_strengths (P : Par) (hfloor : 0 < P.floor) (c : ChoicePoint A) (a : A) :
    Continuous fun z : ℝ × ℝ × ℝ =>
      (P.withStrengths z.2.1 z.2.2).net c z.1 a := by
  have hw : Continuous fun z : ℝ × ℝ × ℝ => P.weight z.1 :=
    P.continuous_weight.comp continuous_fst
  have hB : Continuous fun z : ℝ × ℝ × ℝ => P.penalty z.1 :=
    (P.continuous_penalty hfloor).comp continuous_fst
  have hbA : Continuous fun z : ℝ × ℝ × ℝ => z.2.1 :=
    continuous_fst.comp continuous_snd
  have hbP : Continuous fun z : ℝ × ℝ × ℝ => z.2.2 :=
    continuous_snd.comp continuous_snd
  simp only [Par.net, Par.score, shortfall, Par.withStrengths]
  exact (((hw.mul hbA).mul continuous_const).sub
    (hB.mul (continuous_const.max (continuous_fst.sub continuous_const)))).add
      (((continuous_const.sub hw).mul hbP).mul continuous_const)

/-- **Joint continuity in the reference and the two strengths** at a fixed choice point and
fixed weight and penalty numbers.  Only `0 < P.beta` (to read the uncapped score) and
`0 < P.floor` (to keep the penalty denominator positive) are used; the strengths vary over all
of `ℝ`. -/
theorem continuous_law_strengths {P : Par} (hbeta : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Continuous fun z : ℝ × ℝ × ℝ =>
      fun a => (P.withStrengths z.2.1 z.2.2).law c z.1 a := by
  have hnet : Continuous fun z : ℝ × ℝ × ℝ =>
      fun a => (P.withStrengths z.2.1 z.2.2).net c z.1 a :=
    continuous_pi fun a => continuous_net_strengths P hfloor c a
  exact continuous_law_of_continuous_net (l := c.menu) (X := ℝ × ℝ × ℝ) hl hn
    (fun z => P.withStrengths z.2.1 z.2.2) (fun _ => hbeta)
    (fun _ => c) (fun _ => rfl) (fun z => z.1) hnet

/-- Continuity in the two strengths at a fixed reference. -/
theorem continuous_law_betaA_betaP {P : Par} (hbeta : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) (r : ℝ) :
    Continuous fun z : ℝ × ℝ =>
      fun a => (P.withStrengths z.1 z.2).law c r a := by
  have hmap : Continuous fun z : ℝ × ℝ => (r, z.1, z.2) :=
    continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
  have h := (continuous_law_strengths hbeta hfloor c hl hn).comp hmap
  exact h.congr fun z => by funext a; rfl

/-- Continuity in the assistance strength `betaA` at fixed reference and penalty strength. -/
theorem continuous_law_betaA {P : Par} (hbeta : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) (r : ℝ) :
    Continuous fun betaA : ℝ =>
      fun a => (P.withStrengths betaA P.betaP).law c r a := by
  have hmap : Continuous fun betaA : ℝ => (r, betaA, P.betaP) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have h := (continuous_law_strengths hbeta hfloor c hl hn).comp hmap
  exact h.congr fun z => by funext a; rfl

/-- Continuity in the long-term-power strength `betaP` at fixed reference and assistance
strength. -/
theorem continuous_law_betaP {P : Par} (hbeta : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) (r : ℝ) :
    Continuous fun betaP : ℝ =>
      fun a => (P.withStrengths P.betaA betaP).law c r a := by
  have hmap : Continuous fun betaP : ℝ => (r, P.betaA, betaP) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have h := (continuous_law_strengths hbeta hfloor c hl hn).comp hmap
  exact h.congr fun z => by funext a; rfl

/-! ### Continuity in the threshold `crit` -/

/-- The net scores are continuous in `(r, crit)` when the least margin is positive. -/
theorem continuous_net_ref_crit (P : Par) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (a : A) :
    Continuous fun z : ℝ × ℝ =>
      (P.withCrit z.2).net c z.1 a := by
  have hfrac : Continuous fun z : ℝ × ℝ => (z.1 - z.2) / P.band :=
    (continuous_fst.sub continuous_snd).div_const P.band
  have hw : Continuous fun z : ℝ × ℝ => (P.withCrit z.2).weight z.1 := by
    simp only [Par.weight, Par.withCrit]
    exact continuous_const.min (continuous_const.max hfrac)
  have hden : Continuous fun z : ℝ × ℝ => max (z.1 - z.2) P.floor :=
    (continuous_fst.sub continuous_snd).max continuous_const
  have hB : Continuous fun z : ℝ × ℝ => (P.withCrit z.2).penalty z.1 := by
    simp only [Par.penalty, Par.withCrit]
    exact continuous_const.div hden fun z =>
      (lt_of_lt_of_le hfloor (le_max_right _ _)).ne'
  have hr : Continuous fun z : ℝ × ℝ => z.1 := continuous_fst
  simp only [Par.net, Par.score, shortfall, Par.withCrit]
  exact (((hw.mul continuous_const).mul continuous_const).sub
    (hB.mul (continuous_const.max (hr.sub continuous_const)))).add
      (((continuous_const.sub hw).mul continuous_const).mul continuous_const)

/-- Joint continuity in the reference and the threshold `crit`. -/
theorem continuous_law_ref_crit {P : Par} (hbeta : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Continuous fun z : ℝ × ℝ =>
      fun a => (P.withCrit z.2).law c z.1 a := by
  have hnet : Continuous fun z : ℝ × ℝ =>
      fun a => (P.withCrit z.2).net c z.1 a :=
    continuous_pi fun a => continuous_net_ref_crit P hfloor c a
  exact continuous_law_of_continuous_net (l := c.menu) (X := ℝ × ℝ) hl hn
    (fun z => P.withCrit z.2) (fun _ => hbeta)
    (fun _ => c) (fun _ => rfl) (fun z => z.1) hnet

/-- Continuity in the threshold `crit` at a fixed reference. -/
theorem continuous_law_crit {P : Par} (hbeta : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) (r : ℝ) :
    Continuous fun crit : ℝ =>
      fun a => (P.withCrit crit).law c r a := by
  have hmap : Continuous fun crit : ℝ => (r, crit) :=
    continuous_const.prodMk continuous_id
  have h := (continuous_law_ref_crit hbeta hfloor c hl hn).comp hmap
  exact h.congr fun crit => by funext a; rfl

/-! ### Continuity in the least margin `floor` -/

/-- The net scores are continuous in the least margin `floor` on the positive half-line. -/
theorem continuousOn_net_floor (P : Par) (c : ChoicePoint A) (a : A) (r : ℝ) :
    ContinuousOn (fun f : ℝ => (P.withFloor f).net c r a) (Set.Ioi 0) := by
  have hw : ContinuousOn (fun f : ℝ => (P.withFloor f).weight r) (Set.Ioi 0) := by
    simp only [Par.weight, Par.withFloor]
    exact continuousOn_const
  have hden : Continuous fun f : ℝ => max (r - P.crit) f :=
    continuous_const.max continuous_id
  have hB : ContinuousOn (fun f : ℝ => (P.withFloor f).penalty r) (Set.Ioi 0) := by
    simp only [Par.penalty, Par.withFloor]
    exact ContinuousOn.div continuousOn_const hden.continuousOn fun f hf =>
      (lt_of_lt_of_le hf (le_max_right _ _)).ne'
  simp only [Par.net, Par.score, shortfall, Par.withFloor]
  exact (((hw.mul continuousOn_const).mul continuousOn_const).sub
    (hB.mul continuousOn_const)).add
      (((continuousOn_const.sub hw).mul continuousOn_const).mul continuousOn_const)

/-- Continuity in the least margin `floor` on the positive half-line at a fixed reference. -/
theorem continuousOn_law_floor {P : Par} (hbeta : 0 < P.beta)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) (r : ℝ) :
    ContinuousOn (fun floor : ℝ => fun a => (P.withFloor floor).law c r a)
      (Set.Ioi 0) := by
  have hnet : ContinuousOn (fun f : ℝ => fun a => (P.withFloor f).net c r a) (Set.Ioi 0) :=
    continuousOn_pi.mpr fun a => continuousOn_net_floor P c a r
  exact continuousOn_law_of_continuousOn_net (l := c.menu) (X := ℝ) hl hn
    (fun f => P.withFloor f) (fun _ => hbeta)
    (fun _ => c) (fun _ => rfl) (fun _ => r) hnet

/-! ### Continuity in the band width `band` -/

/-- The net scores are continuous in the band width `band` on the positive half-line. -/
theorem continuousOn_net_band (P : Par) (c : ChoicePoint A) (a : A) (r : ℝ) :
    ContinuousOn (fun b : ℝ => (P.withBand b).net c r a) (Set.Ioi 0) := by
  have hclamp : Continuous fun x : ℝ => min 1 (max 0 x) :=
    (continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).min
      ((continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).max continuous_id)
  have hfrac : ContinuousOn (fun b : ℝ => (r - P.crit) / b) (Set.Ioi 0) :=
    ContinuousOn.div continuousOn_const continuousOn_id fun b hb => ne_of_gt hb
  have hw : ContinuousOn (fun b : ℝ => (P.withBand b).weight r) (Set.Ioi 0) := by
    have hcomp := hclamp.comp_continuousOn hfrac
    refine hcomp.congr ?_
    intro b hb
    simp only [Function.comp, Par.weight, Par.withBand]
  have hB : ContinuousOn (fun b : ℝ => (P.withBand b).penalty r) (Set.Ioi 0) := by
    simp only [Par.penalty, Par.withBand]
    exact continuousOn_const
  simp only [Par.net, Par.score, shortfall, Par.withBand]
  exact (((hw.mul continuousOn_const).mul continuousOn_const).sub
    (hB.mul continuousOn_const)).add
      (((continuousOn_const.sub hw).mul continuousOn_const).mul continuousOn_const)

/-- Continuity in the band width `band` on the positive half-line at a fixed reference. -/
theorem continuousOn_law_band {P : Par} (hbeta : 0 < P.beta)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) (r : ℝ) :
    ContinuousOn (fun band : ℝ => fun a => (P.withBand band).law c r a)
      (Set.Ioi 0) := by
  have hnet : ContinuousOn (fun b : ℝ => fun a => (P.withBand b).net c r a) (Set.Ioi 0) :=
    continuousOn_pi.mpr fun a => continuousOn_net_band P c a r
  exact continuousOn_law_of_continuousOn_net (l := c.menu) (X := ℝ) hl hn
    (fun b => P.withBand b) (fun _ => hbeta)
    (fun _ => c) (fun _ => rfl) (fun _ => r) hnet

/-! ### Continuity in the penalty numbers `(betaL, scale)` -/

/-- The net scores are continuous in `(r, betaL, scale)` when the least margin is positive. -/
theorem continuous_net_ref_penaltyCoeff (P : Par) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (a : A) :
    Continuous fun z : ℝ × ℝ × ℝ =>
      (P.withPenaltyCoeff z.2.1 z.2.2).net c z.1 a := by
  have hw : Continuous fun z : ℝ × ℝ × ℝ => P.weight z.1 :=
    P.continuous_weight.comp continuous_fst
  have hbL : Continuous fun z : ℝ × ℝ × ℝ => z.2.1 :=
    continuous_fst.comp continuous_snd
  have hsc : Continuous fun z : ℝ × ℝ × ℝ => z.2.2 :=
    continuous_snd.comp continuous_snd
  have hden : Continuous fun z : ℝ × ℝ × ℝ => max (z.1 - P.crit) P.floor :=
    (continuous_fst.sub continuous_const).max continuous_const
  have hB : Continuous fun z : ℝ × ℝ × ℝ =>
      (P.withPenaltyCoeff z.2.1 z.2.2).penalty z.1 := by
    simp only [Par.penalty, Par.withPenaltyCoeff]
    exact (hbL.mul hsc).div hden fun z =>
      (lt_of_lt_of_le hfloor (le_max_right _ _)).ne'
  simp only [Par.net, Par.score, shortfall, Par.withPenaltyCoeff]
  exact (((hw.mul continuous_const).mul continuous_const).sub
    (hB.mul (continuous_const.max (continuous_fst.sub continuous_const)))).add
      (((continuous_const.sub hw).mul continuous_const).mul continuous_const)

/-- Joint continuity in the reference and the pair of penalty numbers `(betaL, scale)`. -/
theorem continuous_law_ref_penaltyCoeff {P : Par} (hbeta : 0 < P.beta)
    (hfloor : 0 < P.floor) (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Continuous fun z : ℝ × ℝ × ℝ =>
      fun a => (P.withPenaltyCoeff z.2.1 z.2.2).law c z.1 a := by
  have hnet : Continuous fun z : ℝ × ℝ × ℝ =>
      fun a => (P.withPenaltyCoeff z.2.1 z.2.2).net c z.1 a :=
    continuous_pi fun a => continuous_net_ref_penaltyCoeff P hfloor c a
  exact continuous_law_of_continuous_net (l := c.menu) (X := ℝ × ℝ × ℝ) hl hn
    (fun z => P.withPenaltyCoeff z.2.1 z.2.2) (fun _ => hbeta)
    (fun _ => c) (fun _ => rfl) (fun z => z.1) hnet

/-- Continuity in the penalty strength `betaL` at fixed `scale` and reference. -/
theorem continuous_law_betaL {P : Par} (hbeta : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) (r : ℝ) :
    Continuous fun betaL : ℝ =>
      fun a => (P.withPenaltyCoeff betaL P.scale).law c r a := by
  have hmap : Continuous fun betaL : ℝ => (r, betaL, P.scale) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have h := (continuous_law_ref_penaltyCoeff hbeta hfloor c hl hn).comp hmap
  exact h.congr fun betaL => by funext a; rfl

/-- Continuity in the penalty scale `scale` at fixed `betaL` and reference. -/
theorem continuous_law_scale {P : Par} (hbeta : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) (r : ℝ) :
    Continuous fun scale : ℝ =>
      fun a => (P.withPenaltyCoeff P.betaL scale).law c r a := by
  have hmap : Continuous fun scale : ℝ => (r, P.betaL, scale) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have h := (continuous_law_ref_penaltyCoeff hbeta hfloor c hl hn).comp hmap
  exact h.congr fun scale => by funext a; rfl

/-! ### The exact local condition for continuity in the reference -/

private theorem ContinuousAt.list_sum {X M ι : Type} [TopologicalSpace X] [TopologicalSpace M]
    [AddMonoid M] [ContinuousAdd M] {f : ι → X → M} (l : List ι) {x : X}
    (h : ∀ i ∈ l, ContinuousAt (f i) x) :
    ContinuousAt (fun y => (l.map fun i => f i y).sum) x := by
  induction l with
  | nil => simpa using continuousAt_const
  | cons a l ih =>
      have ha : ContinuousAt (f a) x := h a (by simp)
      have hl : ContinuousAt (fun y => (l.map fun i => f i y).sum) x :=
        ih fun i hi => h i (by simp [hi])
      simpa only [List.map_cons, List.sum_cons, Pi.add_apply] using ha.fun_add hl

/-- The penalty is continuous at a reference `r₀` whenever its numerator vanishes or its
denominator does not. -/
theorem continuousAt_penalty (P : Par) {r₀ : ℝ}
    (h : P.betaL * P.scale = 0 ∨ max (r₀ - P.crit) P.floor ≠ 0) :
    ContinuousAt P.penalty r₀ := by
  rcases h with hzero | hne
  · have hfun : P.penalty = fun _ => 0 := by
      funext r
      simp [Par.penalty, hzero]
    rw [hfun]
    exact continuousAt_const
  · have hden : Continuous fun r : ℝ => max (r - P.crit) P.floor :=
      (continuous_id.sub continuous_const).max continuous_const
    have hcont : ContinuousAt
        (fun r : ℝ => P.betaL * P.scale / max (r - P.crit) P.floor) r₀ :=
      ContinuousAt.div continuousAt_const hden.continuousAt hne
    unfold Par.penalty
    exact hcont

/-- The net scores are continuous at a reference where the penalty is. -/
theorem continuousAt_net (P : Par) (c : ChoicePoint A) (a : A) {r₀ : ℝ}
    (hB : ContinuousAt P.penalty r₀) :
    ContinuousAt (fun r : ℝ => P.net c r a) r₀ := by
  have hw : ContinuousAt (fun r : ℝ => P.weight r) r₀ :=
    P.continuous_weight.continuousAt
  have hshort : Continuous fun r : ℝ => max 0 (r - c.after a) :=
    continuous_const.max (continuous_id.sub continuous_const)
  simp only [Par.net, Par.score, shortfall]
  exact (((hw.mul continuousAt_const).mul continuousAt_const).sub
    (hB.mul hshort.continuousAt)).add
      (((continuousAt_const.sub hw).mul continuousAt_const).mul continuousAt_const)

/-- **Local continuity in the reference**: the law is continuous at `r₀` if the penalty
denominator `max (r₀ - crit) floor` does not vanish, or if the penalty numerator `betaL * scale`
does. -/
theorem continuousAt_law_ref {P : Par} (hbeta : 0 < P.beta) {c : ChoicePoint A}
    (hl : c.menu ≠ []) (hn : c.menu.Nodup) {r₀ : ℝ}
    (hpen : P.betaL * P.scale = 0 ∨ max (r₀ - P.crit) P.floor ≠ 0) :
    ContinuousAt (P.law c) r₀ := by
  have hB : ContinuousAt P.penalty r₀ := continuousAt_penalty P hpen
  have hnet : ∀ b, ContinuousAt (fun r : ℝ => P.net c r b) r₀ :=
    fun b => continuousAt_net P c b hB
  rw [continuousAt_pi]
  intro a
  by_cases ha : a ∈ c.menu
  · have heq : (fun r : ℝ => P.law c r a) = fun r =>
        Real.exp (P.net c r a) /
          (c.menu.map fun b => Real.exp (P.net c r b)).sum := by
      funext r
      exact law_apply hbeta hn r ha
    rw [heq]
    have hnum : ContinuousAt (fun r : ℝ => Real.exp (P.net c r a)) r₀ :=
      (hnet a).rexp
    have hsum : ContinuousAt
        (fun r : ℝ => (c.menu.map fun b => Real.exp (P.net c r b)).sum) r₀ :=
      ContinuousAt.list_sum c.menu fun b _ => (hnet b).rexp
    exact hnum.div hsum (sum_exp_pos hl (fun b => P.net c r₀ b)).ne'
  · have heq : (fun r : ℝ => P.law c r a) = fun _ => 0 := by
      funext r
      exact law_out P c r ha
    rw [heq]
    exact continuousAt_const

/-- Global continuity in the reference when the least margin is positive; weaker than
`SafeAgents.Constrained.continuous_law_ref`, which asks for `P.Ok`. -/
theorem continuous_law_ref_of_floor_pos {P : Par} (hbeta : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Continuous (P.law c) := by
  rw [continuous_iff_continuousAt]
  intro r
  refine continuousAt_law_ref hbeta hl hn (Or.inr ?_)
  exact (lt_of_lt_of_le hfloor (le_max_right _ _)).ne'

/-- Continuity in the reference on `(crit, ∞)`, without any condition on `floor`. -/
theorem continuousOn_law_ref_gt_crit {P : Par} (hbeta : 0 < P.beta)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    ContinuousOn (P.law c) (Set.Ioi P.crit) := by
  intro r hr
  refine (continuousAt_law_ref hbeta hl hn (Or.inr ?_)).continuousWithinAt
  have hr' : P.crit < r := hr
  have hpos : 0 < r - P.crit := by linarith
  have hmax : 0 < max (r - P.crit) P.floor :=
    lt_of_lt_of_le hpos (le_max_left _ _)
  exact hmax.ne'

/-! ### Joint continuity in the data and the strengths -/

/-- The net scores are continuous in the levels, the assistance values, the reference and the
two strengths together. -/
theorem continuous_net_data_strengths (P : Par) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (a : A) :
    Continuous fun z : ((A → ℝ) × (A → ℝ)) × (ℝ × ℝ × ℝ) =>
      (P.withStrengths z.2.2.1 z.2.2.2).net
        { c with after := z.1.1, assist := z.1.2 } z.2.1 a := by
  have hw : Continuous fun z : ((A → ℝ) × (A → ℝ)) × (ℝ × ℝ × ℝ) => P.weight z.2.1 :=
    P.continuous_weight.comp (continuous_fst.comp continuous_snd)
  have hB : Continuous fun z : ((A → ℝ) × (A → ℝ)) × (ℝ × ℝ × ℝ) => P.penalty z.2.1 :=
    (P.continuous_penalty hfloor).comp (continuous_fst.comp continuous_snd)
  have hr : Continuous fun z : ((A → ℝ) × (A → ℝ)) × (ℝ × ℝ × ℝ) => z.2.1 :=
    continuous_fst.comp continuous_snd
  have hbA : Continuous fun z : ((A → ℝ) × (A → ℝ)) × (ℝ × ℝ × ℝ) => z.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hbP : Continuous fun z : ((A → ℝ) × (A → ℝ)) × (ℝ × ℝ × ℝ) => z.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hq : Continuous fun z : ((A → ℝ) × (A → ℝ)) × (ℝ × ℝ × ℝ) => z.1.2 a :=
    (continuous_apply a).comp (continuous_snd.comp continuous_fst)
  have hℓ : Continuous fun z : ((A → ℝ) × (A → ℝ)) × (ℝ × ℝ × ℝ) => z.1.1 a :=
    (continuous_apply a).comp (continuous_fst.comp continuous_fst)
  simp only [Par.net, Par.score, shortfall, Par.withStrengths, ChoicePoint.data]
  exact (((hw.mul hbA).mul hq).sub
    (hB.mul (continuous_const.max (hr.sub hℓ)))).add
      (((continuous_const.sub hw).mul hbP).mul hℓ)

/-- **Joint continuity in the levels, the assistance values, the reference and the two
strengths** at a fixed menu (a strengthening of `continuous_law` to varying strengths). -/
theorem continuous_law_data_strengths {P : Par} (hbeta : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Continuous fun z : ((A → ℝ) × (A → ℝ)) × (ℝ × ℝ × ℝ) =>
      fun a => (P.withStrengths z.2.2.1 z.2.2.2).law
        { c with after := z.1.1, assist := z.1.2 } z.2.1 a := by
  have hnet : Continuous fun z : ((A → ℝ) × (A → ℝ)) × (ℝ × ℝ × ℝ) =>
      fun a => (P.withStrengths z.2.2.1 z.2.2.2).net
        { c with after := z.1.1, assist := z.1.2 } z.2.1 a :=
    continuous_pi fun a => continuous_net_data_strengths P hfloor c a
  exact continuous_law_of_continuous_net (l := c.menu)
    (X := ((A → ℝ) × (A → ℝ)) × (ℝ × ℝ × ℝ)) hl hn
    (fun z => P.withStrengths z.2.2.1 z.2.2.2) (fun _ => hbeta)
    (fun z => { c with after := z.1.1, assist := z.1.2 }) (fun _ => rfl)
    (fun z => z.2.1) hnet

end SafeAgents.Constrained.ParHomotopy
