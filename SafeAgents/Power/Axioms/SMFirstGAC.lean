import SafeAgents.Power.Axioms.SMGadgets
import SafeAgents.Power.Axioms.LemmaMD
import SafeAgents.Power.Axioms.FirstGAC
import SafeAgents.Power.Axioms.LevelCEndSat

/-!
# The first theorem of the level C on the timed part, with the steps read at the end of the event

`smFirstTheoremGACEnd` proves the claim `SMFirstTheoremGACEnd` (`notes/phase-a-g-semimarkov.md`,
Section 3.2, step Y4 of its Section 6): a capability object that meets (C1c), (C2a) and (C3-t) on
the timed part of the SemiMarkov domain, and (C4-t) and (C5a) on the steps read at the end of the
event, has the form `SMGACForm`.  The two classical hypotheses of the claim, Q1 for lotteries
(`QuasiArithRepLottery`) and Q3 (`AdditiveOuter`), are not used.

The proof reads the axioms in the gadgets of `SafeAgents/Power/Axioms/SMGadgets.lean`.
* By (C1c) the capability at a start state is a function of the law of the hitting time,
  `lawCap C` (`capv_eq_lawCap`).  Write `K q t` for its value at `mixLaw q t`, the law that hits
  at the time `t` with the probability `q` and misses with the probability `1 − q`.
* `q ↦ K q 0` is 0 at 0 by (C2a) (`lawCap_zero`), 1 at 1 by (C3-t) (`lawCap_one_zero`), strictly
  increasing (`lawCap_lt`) and continuous (`lawCap_continuousOn`) on `[0, 1]` by (C5a) at the
  duration 0.  Its inverse on `[0, 1]` (`exists_inv_Icc`) is the function `f` of the form.
* Mixture, by (C4-t) at the duration 0 (`mixture`): a chance event of the duration 0 that leads to
  the laws `mixLaw (q j) (d j)` with the probabilities `p j` has `f` of the capability equal to
  `∑ j, p j f (K (q j) (d j))`.  Hence `f` of the capability of a law `L` of a hitting time is
  the mean of `f (K 1 k)` over the hits `k` of `L`, with 0 for no hit (`decomp`).
* Shift, by (C4-t) at the duration `d` (`shift`): `f (K 1 (d + t)) = f (K 1 d) f (K 1 t)`.  With
  Lemma D (`lemmaD_mul`), `f (K 1 t) = a ^ t` with `a = f (K 1 1)`, and `0 < a < 1` by (C5a) and
  (C3-t).
-/

namespace SafeAgents

open Set

namespace SMFirstGAC

open SMGadget

/-! ### The capability as a function of the law of the hitting time -/

/-- **the capability that an object gives to a law of the hitting time**: its value at a start
state of some admissible timed situation, for a goal of a counted human, whose law of the hitting
time is `L`; an arbitrary value where there is none.  Under (C1c) every such state has this value
(`capv_eq_lawCap`).

* `C`: the capability object (level C)
* `L`: the law of the hitting time, a finite measure on `Option ℝ`

The result is a real number. -/
noncomputable def lawCap (C : GACObject ℝ) (L : Meas ℝ (Option ℝ)) : ℝ :=
  Classical.epsilon fun c => ∃ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm ∧
    σ.IsGoal h g ∧ σ.start x = true ∧ (σ.hitTimeLaw h g x).toFinsupp = L ∧ σ.capv C h g x = c

/-- **Under (C1c) the capability at a start state is `lawCap` of its law of the hitting time**.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `σ`: the timed situation (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `x`: the state (implicit)
* `L`: the law of the hitting time (implicit)
* `hA`: `σ` is admissible
* `hg`: `g` is a goal of the counted human `h`
* `hx`: `x` is a start state
* `hL`: the law of the hitting time of `g` from `x` is `L`

The result is `σ.capv C h g x = lawCap C L`. -/
theorem capv_eq_lawCap {C : GACObject ℝ} (h1 : AxiomC1cSM C) {σ : TimedSit ℝ} {h : σ.S.M}
    {g : σ.Γ} {x : σ.X} {L : Meas ℝ (Option ℝ)} (hA : σ.Adm) (hg : σ.IsGoal h g)
    (hx : σ.start x = true) (hL : (σ.hitTimeLaw h g x).toFinsupp = L) :
    σ.capv C h g x = lawCap C L := by
  have hex : ∃ c, ∃ (σ' : TimedSit ℝ) (h' : σ'.S.M) (g' : σ'.Γ) (x' : σ'.X), σ'.Adm ∧
      σ'.IsGoal h' g' ∧ σ'.start x' = true ∧ (σ'.hitTimeLaw h' g' x').toFinsupp = L ∧
      σ'.capv C h' g' x' = c := ⟨_, σ, h, g, x, hA, hg, hx, hL, rfl⟩
  obtain ⟨σ', h', g', x', hA', hg', hx', hL', hc⟩ := Classical.epsilon_spec hex
  exact (h1 σ h g x σ' h' g' x' hA hA' hg hg' hx hx' (hL.trans hL'.symm)).trans hc

/-- **the law of a hitting time that hits at the time `t` with the probability `q`**, and misses
with the probability `1 − q`.

* `q`: the probability of the hit
* `t`: the time of the hit

The result is `q δ_(some t) + (1 − q) δ_none`, a finite measure on `Option ℝ`. -/
noncomputable def mixLaw (q t : ℝ) : Meas ℝ (Option ℝ) :=
  Finsupp.single (some t) q + Finsupp.single none (1 - q)

/-- **`mixLaw q t` is a probability** for a probability `q`.

* `q`: the probability of the hit (implicit)
* `t`: the time of the hit
* `hq`: `q ∈ [0, 1]`

The result is `Meas.IsProb (mixLaw q t)`. -/
theorem mixLaw_isProb {q : ℝ} (t : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : Meas.IsProb (mixLaw q t) := by
  refine ⟨add_nonneg (Finsupp.single_nonneg.2 hq.1) (Finsupp.single_nonneg.2 (sub_nonneg.2 hq.2)),
    ?_⟩
  rw [Meas.mass, mixLaw, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  ring

/-- **The one hit time of `mixLaw q t` is `t`**.

* `q`, `t`: the probability and the time of the hit (implicit)
* `k`: a time (implicit)
* `hk`: `some k` lies in the support of `mixLaw q t`

The result is `k = t`. -/
theorem mixLaw_support {q t k : ℝ} (hk : some k ∈ (mixLaw q t).support) : k = t := by
  classical
  have h := Finsupp.support_add hk
  rw [Finset.mem_union] at h
  rcases h with h | h
  · exact Option.some_injective _ (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
  · exact absurd (Finset.mem_singleton.1 (Finsupp.support_single_subset h)) (by simp)

/-- **A sum over `mixLaw q t`**: the weight times a value.

* `q`, `t`: the probability and the time of the hit (implicit)
* `F`: the value of each outcome

The result is `(mixLaw q t).sum (fun o w => w * F o) = q * F (some t) + (1 − q) * F none`. -/
theorem mixLaw_sum {q t : ℝ} (F : Option ℝ → ℝ) :
    (mixLaw q t).sum (fun o w => w * F o) = q * F (some t) + (1 - q) * F none := by
  rw [mixLaw, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]

/-! ### Values in the gadgets -/

/-- **the gadget with one branch**: an event of the duration `d₀` at `root`, then one of the
duration `t` at `mid ()` that ends in the goal with the probability `q`.

* `d₀`: the duration of the event at `root`
* `t`: the duration of the event at `mid ()`
* `q`: the probability of the goal at its end

The result is the specification, with the branches `Unit`. -/
def one (d₀ t q : ℝ) : Spec Unit := ⟨d₀, fun _ => 1, fun _ => t, fun _ => q⟩

/-- **The gadget with one branch meets the laws of a specification**, for durations that are not
negative and a probability of the goal.

* `d₀`, `t`, `q`: the durations and the probability (implicit)
* `h0`: `0 ≤ d₀`
* `ht`: `0 ≤ t`
* `hq`: `q ∈ [0, 1]`

The result is `(one d₀ t q).WF`. -/
theorem one_wf {d₀ t q : ℝ} (h0 : 0 ≤ d₀) (ht : 0 ≤ t) (hq : q ∈ Icc (0 : ℝ) 1) :
    (one d₀ t q).WF :=
  ⟨h0, fun _ => zero_le_one, by simp [one], fun _ => ht, fun _ => hq.1, fun _ => hq.2⟩

/-- **(C3-t) at `goal j`**: the capability is 1 there.

* `C`: the capability object (implicit)
* `h3`: `C` meets (C3-t) on the timed part
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `j`: the branch

The result is `(sit s).capv C human main (goal j) = 1`. -/
theorem capv_goal {C : GACObject ℝ} (h3 : AxiomC3tSM C) {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : Spec ι} (hs : s.WF) (j : ι) : (sit s).capv C Mv.human Gl.main (St.goal j) = 1 :=
  (h3 (sit s) Mv.human Gl.main (St.goal j) (sit_adm hs) (isGoal s) rfl).1 fun o ho => by
    rw [hitTimeLaw_goal] at ho
    exact FinDist.Charges.of_pure ho

/-- **(C2a) at `dead j`**: the capability is 0 there.

* `C`: the capability object (implicit)
* `h2`: `C` meets (C2a)
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `j`: the branch

The result is `(sit s).capv C human main (dead j) = 0`. -/
theorem capv_dead {C : GACObject ℝ} (h2 : AxiomC2aSM C) {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : Spec ι} (hs : s.WF) (j : ι) : (sit s).capv C Mv.human Gl.main (St.dead j) = 0 :=
  (h2 (sit s).toSemiMarkovSit Mv.human Gl.main (St.dead j) (sit_adm hs).1 (isGoal s) rfl).2
    (by rw [cap_dead]; exact lt_irrefl 0)

/-- **The capability at `mid j`** is `lawCap` of `mixLaw (s.q j) (s.d j)`, under (C1c).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `j`: the branch

The result is `(sit s).capv C human main (mid j) = lawCap C (mixLaw (s.q j) (s.d j))`. -/
theorem capv_mid {C : GACObject ℝ} (h1 : AxiomC1cSM C) {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : Spec ι} (hs : s.WF) (j : ι) :
    (sit s).capv C Mv.human Gl.main (St.mid j) = lawCap C (mixLaw (s.q j) (s.d j)) :=
  capv_eq_lawCap h1 (sit_adm hs) (isGoal s) rfl (hitTimeLaw_mid s _ j)

/-- **The step at `mid j`**, with (C2a) and (C3-t) for the values at its ends: of the duration
`s.d j`, with the law `s.q j δ_1 + (1 − s.q j) δ_0` of the capability at the end of the event.

* `C`: the capability object (implicit)
* `h2`: `C` meets (C2a)
* `h3`: `C` meets (C3-t) on the timed part
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `j`: the branch

The result is `SMGACStepEnd C (s.d j) (s.q j δ_1 + (1 − s.q j) δ_0) c` for the capability `c` at
`mid j`. -/
theorem step_mid {C : GACObject ℝ} (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C) {ι : Type} [Fintype ι]
    [DecidableEq ι] {s : Spec ι} (hs : s.WF) (j : ι) :
    SMGACStepEnd C (s.d j) (Finsupp.single 1 (s.q j) + Finsupp.single 0 (1 - s.q j))
      ((sit s).capv C Mv.human Gl.main (St.mid j)) := by
  refine ⟨sit s, Mv.human, Gl.main, St.mid j, sit_adm hs, isGoal s, rfl, rfl, rfl,
    eventDuration_mid s j, ?_, rfl⟩
  rw [valueLaw_mid, capv_goal h3 hs, capv_dead h2 hs]

/-- **The step at `root`**: of the duration `s.d₀`, with the capability at `mid j` with the
probability `s.p j` at the end of the event.

* `C`: the capability object
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification

The result is `SMGACStepEnd C s.d₀ (∑ j, s.p j δ_(c j)) c₀` for the capabilities `c j` at `mid j`
and `c₀` at `root`. -/
theorem step_root (C : GACObject ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] {s : Spec ι}
    (hs : s.WF) :
    SMGACStepEnd C s.d₀
      (∑ j, Finsupp.single ((sit s).capv C Mv.human Gl.main (St.mid j)) (s.p j))
      ((sit s).capv C Mv.human Gl.main St.root) :=
  ⟨sit s, Mv.human, Gl.main, St.root, sit_adm hs, isGoal s, rfl, rfl, rfl,
    eventDuration_root s, valueLaw_root s _ _ _, rfl⟩

/-! ### The capability of the laws `mixLaw q t` -/

/-- **No hit has the capability 0**, by (C2a) at `dead ()`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a)
* `t`: the time in `mixLaw 0 t`, which has no hit

The result is `lawCap C (mixLaw 0 t) = 0`. -/
theorem lawCap_zero {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (t : ℝ) :
    lawCap C (mixLaw 0 t) = 0 := by
  have hs := one_wf (d₀ := 0) (t := 0) (q := 0) le_rfl le_rfl ⟨le_rfl, zero_le_one⟩
  have hL : ((sit (one 0 0 0)).hitTimeLaw Mv.human Gl.main (St.dead ())).toFinsupp =
      mixLaw 0 t := by
    rw [hitTimeLaw_dead, FinDist.toFinsupp_pure, Meas.pure, mixLaw, Finsupp.single_zero,
      zero_add, sub_zero]
  rw [← capv_eq_lawCap h1 (sit_adm hs) (isGoal _) rfl hL, capv_dead h2 hs]

/-- **A sure hit now has the capability 1**, by (C3-t) at `goal ()`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h3`: `C` meets (C3-t) on the timed part

The result is `lawCap C (mixLaw 1 0) = 1`. -/
theorem lawCap_one_zero {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h3 : AxiomC3tSM C) :
    lawCap C (mixLaw 1 0) = 1 := by
  have hs := one_wf (d₀ := 0) (t := 0) (q := 1) le_rfl le_rfl ⟨zero_le_one, le_rfl⟩
  have hL : ((sit (one 0 0 1)).hitTimeLaw Mv.human Gl.main (St.goal ())).toFinsupp =
      mixLaw 1 0 := by
    rw [hitTimeLaw_goal, FinDist.toFinsupp_pure, Meas.pure, mixLaw, sub_self,
      Finsupp.single_zero, add_zero]
  rw [← capv_eq_lawCap h1 (sit_adm hs) (isGoal _) rfl hL, capv_goal h3 hs]

/-- **The capability of `mixLaw q t` at `mid ()` of the gadget `one 0 t q`**, under (C1c).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `t`, `q`: the time and the probability of the hit (implicit)
* `ht`: `0 ≤ t`
* `hq`: `q ∈ [0, 1]`

The result is `(sit (one 0 t q)).capv C human main (mid ()) = lawCap C (mixLaw q t)`. -/
theorem capv_mid_one {C : GACObject ℝ} (h1 : AxiomC1cSM C) {t q : ℝ} (ht : 0 ≤ t)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    (sit (one 0 t q)).capv C Mv.human Gl.main (St.mid ()) = lawCap C (mixLaw q t) :=
  capv_mid h1 (one_wf le_rfl ht hq) ()

/-- **The capability of `mixLaw q t` is strictly increasing in `q`**, by (C5a) at the duration
`t`: from `q` to `q'` the mass `q' − q` moves from the capability 0 to the capability 1.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a)
* `h3`: `C` meets (C3-t) on the timed part
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `t`: the time of the hit (implicit)
* `ht`: `0 ≤ t`
* `q`, `q'`: the two probabilities of the hit (implicit)
* `hq`, `hq'`: they lie in `[0, 1]`
* `hlt`: `q < q'`

The result is `lawCap C (mixLaw q t) < lawCap C (mixLaw q' t)`. -/
theorem lawCap_lt {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h5 : AxiomC5aSMEnd C) {t : ℝ} (ht : 0 ≤ t) {q q' : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hq' : q' ∈ Icc (0 : ℝ) 1) (hlt : q < q') :
    lawCap C (mixLaw q t) < lawCap C (mixLaw q' t) := by
  have st : SMGACStepEnd C t (Finsupp.single 1 q + Finsupp.single 0 (1 - q))
      ((sit (one 0 t q)).capv C Mv.human Gl.main (St.mid ())) :=
    step_mid h2 h3 (one_wf le_rfl ht hq) ()
  have st' : SMGACStepEnd C t (Finsupp.single 1 q' + Finsupp.single 0 (1 - q'))
      ((sit (one 0 t q')).capv C Mv.human Gl.main (St.mid ())) :=
    step_mid h2 h3 (one_wf le_rfl ht hq') ()
  rw [← capv_mid_one h1 ht hq, ← capv_mid_one h1 ht hq']
  refine (h5 t).1 _ _ _ _ st st'
    ⟨Finsupp.single 1 q + Finsupp.single 0 (1 - q'), q' - q, 0, 1, sub_pos.2 hlt, zero_lt_one,
      ?_, ?_⟩ <;>
  · ext v
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring

/-- **The capability of `mixLaw q 0` is continuous in `q` on `[0, 1]`**, by (C5a) at the duration
0: the laws of the capability at the end of the event are close for close `q` (`nearLaw_mix`).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a)
* `h3`: `C` meets (C3-t) on the timed part
* `h5`: `C` meets (C5a) on the steps read at the end of the event

The result is `ContinuousOn (fun q => lawCap C (mixLaw q 0)) [0, 1]`. -/
theorem lawCap_continuousOn {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C)
    (h3 : AxiomC3tSM C) (h5 : AxiomC5aSMEnd C) :
    ContinuousOn (fun q => lawCap C (mixLaw q 0)) (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro q₀ hq₀ ε hε
  have st₀ : SMGACStepEnd C 0 (Finsupp.single 1 q₀ + Finsupp.single 0 (1 - q₀))
      ((sit (one 0 0 q₀)).capv C Mv.human Gl.main (St.mid ())) :=
    step_mid h2 h3 (one_wf le_rfl le_rfl hq₀) ()
  obtain ⟨δ, hδ, hnear⟩ := (h5 0).2 _ _ st₀ ε hε
  refine ⟨δ, hδ, fun q hq hd => ?_⟩
  have st : SMGACStepEnd C 0 (Finsupp.single 1 q + Finsupp.single 0 (1 - q))
      ((sit (one 0 0 q)).capv C Mv.human Gl.main (St.mid ())) :=
    step_mid h2 h3 (one_wf le_rfl le_rfl hq) ()
  have hN := nearLaw_mix (single_mem_finLotteries (mem_univ (1 : ℝ)))
    (single_mem_finLotteries (mem_univ (0 : ℝ))) hq₀ (by rwa [Real.dist_eq] at hd)
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one] at hN
  have e := hnear _ _ st hN
  rw [capv_mid_one h1 le_rfl hq, capv_mid_one h1 le_rfl hq₀] at e
  rwa [Real.dist_eq]

/-- **The capability of `mixLaw q t` lies in `[0, 1]`**, for a probability `q` and a time that is
not negative: at least that of no hit (`lawCap_zero`, `lawCap_lt`), at most 1 by (C3-t).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a)
* `h3`: `C` meets (C3-t) on the timed part
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `q`, `t`: the probability and the time of the hit (implicit)
* `hq`: `q ∈ [0, 1]`
* `ht`: `0 ≤ t`

The result is `lawCap C (mixLaw q t) ∈ [0, 1]`. -/
theorem lawCap_mem_Icc {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C)
    (h3 : AxiomC3tSM C) (h5 : AxiomC5aSMEnd C) {q t : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    lawCap C (mixLaw q t) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rcases hq.1.eq_or_lt with h | h
    · rw [← h, lawCap_zero h1 h2]
    · rw [← lawCap_zero h1 h2 t]
      exact (lawCap_lt h1 h2 h3 h5 ht ⟨le_rfl, zero_le_one⟩ hq h).le
  · have hs := one_wf (d₀ := 0) le_rfl ht hq
    rw [← capv_mid_one h1 ht hq]
    have h3' := h3 (sit (one 0 t q)) Mv.human Gl.main (St.mid ()) (sit_adm hs) (isGoal _) rfl
    by_cases hN : (sit (one 0 t q)).AttainedNow Mv.human Gl.main (St.mid ())
    · exact (h3'.1 hN).le
    · exact (h3'.2 hN).le

/-- **A sure hit at a positive time has a capability below 1**, by (C3-t) at `mid ()`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h3`: `C` meets (C3-t) on the timed part
* `t`: the time of the hit (implicit)
* `ht`: `0 < t`

The result is `lawCap C (mixLaw 1 t) < 1`. -/
theorem lawCap_one_lt {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h3 : AxiomC3tSM C) {t : ℝ}
    (ht : 0 < t) : lawCap C (mixLaw 1 t) < 1 := by
  have hq : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs := one_wf (d₀ := 0) le_rfl ht.le hq
  rw [← capv_mid_one h1 ht.le hq]
  refine (h3 _ _ _ _ (sit_adm hs) (isGoal _) rfl).2 fun hN => ?_
  have hc : ((sit (one 0 t 1)).hitTimeLaw Mv.human Gl.main (St.mid ())).Charges (some t) := by
    apply FinDist.charges_of_mem_support
    rw [hitTimeLaw_mid]
    simp [one]
  exact ht.ne' (Option.some_injective _ (hN _ hc))

/-! ### The inverse of the capability of a hit now -/

/-- **A continuous strictly increasing map of `[0, 1]` onto itself has a continuous strictly
increasing inverse on `[0, 1]`**.

* `g`: the map (implicit)
* `hc`: `g` is continuous on `[0, 1]`
* `hm`: `g` is strictly increasing on `[0, 1]`
* `h0`: `g 0 = 0`
* `h1`: `g 1 = 1`

The result is a map `e`, continuous and strictly increasing on `[0, 1]` with `e 0 = 0` and
`e 1 = 1`, with `e u ∈ [0, 1]` and `g (e u) = u` for `u ∈ [0, 1]` and `e (g x) = x` for
`x ∈ [0, 1]`. -/
theorem exists_inv_Icc {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 1))
    (hm : StrictMonoOn g (Icc 0 1)) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    ∃ e : ℝ → ℝ, ContinuousOn e (Icc 0 1) ∧ StrictMonoOn e (Icc 0 1) ∧ e 0 = 0 ∧ e 1 = 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Icc (0 : ℝ) 1 ∧ g (e u) = u) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, e (g x) = x := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmaps : ∀ x ∈ Icc (0 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨h0 ▸ hm.monotoneOn h0m hx hx.1, h1 ▸ hm.monotoneOn hx h1m hx.2⟩
  let φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun x => ⟨g x, hmaps x x.2⟩
  have hφ : StrictMono φ := fun x y hxy => hm x.2 y.2 hxy
  have hφs : Function.Surjective φ := by
    rintro ⟨u, hu⟩
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc zero_le_one hc (by rw [h0, h1]; exact hu)
    exact ⟨⟨x, hx⟩, Subtype.ext hgx⟩
  let e : ℝ → ℝ := fun u =>
    ((StrictMono.orderIsoOfSurjective φ hφ hφs).symm (projIcc 0 1 zero_le_one u) : ℝ)
  have hec : Continuous e :=
    continuous_subtype_val.comp
      ((StrictMono.orderIsoOfSurjective φ hφ hφs).symm.continuous.comp continuous_projIcc)
  have hem : ∀ u, e u ∈ Icc (0 : ℝ) 1 := fun u => Subtype.property _
  have hge : ∀ u ∈ Icc (0 : ℝ) 1, g (e u) = u := by
    intro u hu
    have := congrArg Subtype.val (StrictMono.orderIsoOfSurjective_self_symm_apply φ hφ hφs
      (projIcc 0 1 zero_le_one u))
    rw [projIcc_of_mem _ hu] at this
    simp only [e]
    rw [projIcc_of_mem _ hu]
    exact this
  have heg : ∀ x ∈ Icc (0 : ℝ) 1, e (g x) = x := fun x hx =>
    hm.injOn (hem _) hx (hge _ (hmaps x hx))
  refine ⟨e, hec.continuousOn, fun u hu v hv huv => ?_, ?_, ?_, fun u hu => ⟨hem u, hge u hu⟩,
    heg⟩
  · by_contra hle
    have := hm.monotoneOn (hem v) (hem u) (not_lt.1 hle)
    rw [hge u hu, hge v hv] at this
    exact absurd huv (not_lt.2 this)
  · simpa [h0] using heg 0 h0m
  · simpa [h1] using heg 1 h1m

/-! ### Mixture and shift -/

/-- **Mixture**, by (C4-t) at the duration 0: in a gadget whose event at `root` has the duration
0, `e` of the capability at `root` is the mean of `e` of the capabilities of the laws
`mixLaw (s.q j) (s.d j)`, for an inverse `e` of `q ↦ lawCap C (mixLaw q 0)` on `[0, 1]`.  The
second gadget leads with the same probabilities to the laws `mixLaw (u j) 0` of the same
capabilities, and its law at `root` is `mixLaw (∑ j, s.p j u j) 0`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `e`: the inverse (implicit)
* `hge`: for `u ∈ [0, 1]`, `e u ∈ [0, 1]` and `lawCap C (mixLaw (e u) 0) = u`
* `heg`: for `x ∈ [0, 1]`, `e (lawCap C (mixLaw x 0)) = x`
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `hd₀`: `s.d₀ = 0`
* `hK`: the capability of each law `mixLaw (s.q j) (s.d j)` lies in `[0, 1]`

The result is `e (capability at root) = ∑ j, s.p j * e (lawCap C (mixLaw (s.q j) (s.d j)))`. -/
theorem mixture {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h4 : AxiomC4tSMEnd C) {e : ℝ → ℝ}
    (hge : ∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Icc (0 : ℝ) 1 ∧ lawCap C (mixLaw (e u) 0) = u)
    (heg : ∀ x ∈ Icc (0 : ℝ) 1, e (lawCap C (mixLaw x 0)) = x) {ι : Type} [Fintype ι]
    [DecidableEq ι] {s : Spec ι} (hs : s.WF) (hd₀ : s.d₀ = 0)
    (hK : ∀ j, lawCap C (mixLaw (s.q j) (s.d j)) ∈ Icc (0 : ℝ) 1) :
    e ((sit s).capv C Mv.human Gl.main St.root) =
      ∑ j, s.p j * e (lawCap C (mixLaw (s.q j) (s.d j))) := by
  let u : ι → ℝ := fun j => e (lawCap C (mixLaw (s.q j) (s.d j)))
  let s' : Spec ι := ⟨0, s.p, fun _ => 0, u⟩
  have hs' : s'.WF := ⟨le_rfl, hs.p_nonneg, hs.p_sum, fun _ => le_rfl,
    fun j => (hge _ (hK j)).1.1, fun j => (hge _ (hK j)).1.2⟩
  have hmid : ∀ j, (sit s').capv C Mv.human Gl.main (St.mid j) =
      (sit s).capv C Mv.human Gl.main (St.mid j) := by
    intro j
    rw [capv_mid h1 hs', capv_mid h1 hs]
    exact (hge _ (hK j)).2
  have st := step_root C hs
  have st' := step_root C hs'
  simp only [hmid] at st'
  rw [hd₀] at st
  have heq := h4 0 _ _ _ st st'
  have hU : ∑ j, s.p j * u j ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hs.p_nonneg j) (hge _ (hK j)).1.1, ?_⟩
    calc ∑ j, s.p j * u j ≤ ∑ j, s.p j := Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (hs.p_nonneg j) (hge _ (hK j)).1.2
      _ = 1 := hs.p_sum
  have hL : (∑ j, (Finsupp.single (some ((0 : ℝ) + 0)) (s.p j * u j) +
      Finsupp.single none (s.p j * (1 - u j))) : Meas ℝ (Option ℝ)) =
      mixLaw (∑ j, s.p j * u j) 0 := by
    rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum, mixLaw,
      add_zero]
    congr 2
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs.p_sum]
  have hroot : (sit s').capv C Mv.human Gl.main St.root = lawCap C (mixLaw (∑ j, s.p j * u j) 0) :=
    capv_eq_lawCap h1 (sit_adm hs') (isGoal _) rfl ((hitTimeLaw_root s' _).trans hL)
  rw [heq, hroot]
  exact heg _ hU

/-- **Every law of a hitting time is a mixture**: `e` of its capability is the mean over it of
`e (lawCap C (mixLaw 1 k))` at a hit at the time `k`, and of 0 at no hit.  By `mixture` in the
gadget with one branch for each outcome `o` of `L`, of the probability `L o`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a)
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `e`: the inverse (implicit)
* `he0`: `e 0 = 0`
* `hge`: for `u ∈ [0, 1]`, `e u ∈ [0, 1]` and `lawCap C (mixLaw (e u) 0) = u`
* `heg`: for `x ∈ [0, 1]`, `e (lawCap C (mixLaw x 0)) = x`
* `hK`: the capability of `mixLaw q t` lies in `[0, 1]` for `q ∈ [0, 1]` and `0 ≤ t`
* `L`: the law (implicit)
* `hP`: `L` is a probability
* `ht`: its hit times are not negative

The result is `e (lawCap C L) = L.sum (fun o w => w * o.elim 0 (fun k => e (lawCap C
(mixLaw 1 k))))`. -/
theorem decomp {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h4 : AxiomC4tSMEnd C)
    {e : ℝ → ℝ} (he0 : e 0 = 0)
    (hge : ∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Icc (0 : ℝ) 1 ∧ lawCap C (mixLaw (e u) 0) = u)
    (heg : ∀ x ∈ Icc (0 : ℝ) 1, e (lawCap C (mixLaw x 0)) = x)
    (hK : ∀ q t, q ∈ Icc (0 : ℝ) 1 → 0 ≤ t → lawCap C (mixLaw q t) ∈ Icc (0 : ℝ) 1)
    {L : Meas ℝ (Option ℝ)} (hP : Meas.IsProb L) (ht : ∀ k : ℝ, some k ∈ L.support → 0 ≤ k) :
    e (lawCap C L) = L.sum fun o w => w * o.elim 0 fun k => e (lawCap C (mixLaw 1 k)) := by
  classical
  let s : Spec L.support :=
    ⟨0, fun o => L o.1, fun o => o.1.getD 0, fun o => if o.1.isSome then 1 else 0⟩
  have hd : ∀ o : L.support, 0 ≤ s.d o := by
    rintro ⟨_ | k, ho⟩
    · exact le_rfl
    · exact ht k ho
  have hq : ∀ o : L.support, s.q o ∈ Icc (0 : ℝ) 1 := by
    intro o
    by_cases h : o.1.isSome <;> simp [s, h]
  have hs : s.WF := ⟨le_rfl, fun o => Finsupp.le_def.1 hP.1 o.1,
    (Finset.sum_coe_sort L.support fun o => L o).trans hP.2, hd, fun o => (hq o).1,
    fun o => (hq o).2⟩
  have hL : (∑ o : L.support, (Finsupp.single (some (s.d₀ + s.d o)) (s.p o * s.q o) +
      Finsupp.single none (s.p o * (1 - s.q o)))) = L := by
    rw [Finset.sum_congr rfl fun (o : L.support) _ => (show
      Finsupp.single (some (s.d₀ + s.d o)) (s.p o * s.q o) +
        Finsupp.single none (s.p o * (1 - s.q o)) = Finsupp.single o.1 (L o.1) by
      rcases o with ⟨_ | k, ho⟩ <;> simp [s])]
    exact (Finset.sum_coe_sort L.support fun o => Finsupp.single o (L o)).trans
      (Finsupp.sum_single L)
  rw [← capv_eq_lawCap h1 (sit_adm hs) (isGoal _) rfl ((hitTimeLaw_root s _).trans hL),
    mixture h1 h4 hge heg hs rfl fun o => hK _ _ (hq o) (hd o)]
  refine (Finset.sum_congr rfl fun (o : L.support) _ => ?_).trans
    (Finset.sum_coe_sort L.support fun o => L o * o.elim 0 fun k => e (lawCap C (mixLaw 1 k)))
  rcases o with ⟨_ | k, ho⟩
  · simp [s, lawCap_zero h1 h2, he0]
  · simp [s]

/-- **Shift**, by (C4-t) at the duration `d`: `e (lawCap C (mixLaw 1 t))` is multiplicative in
`t`.  A wait of `d` before a hit after `t` (the gadget `one d t 1`) and a wait of `d` before a
chance event of the duration 0 with the same capability (`one d 0 u`) have the same capability;
the second has the law `mixLaw u d`, a mixture (`decomp`).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a)
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `e`: the inverse (implicit)
* `he0`: `e 0 = 0`
* `hge`: for `u ∈ [0, 1]`, `e u ∈ [0, 1]` and `lawCap C (mixLaw (e u) 0) = u`
* `heg`: for `x ∈ [0, 1]`, `e (lawCap C (mixLaw x 0)) = x`
* `hK`: the capability of `mixLaw q t` lies in `[0, 1]` for `q ∈ [0, 1]` and `0 ≤ t`
* `d`, `t`: the two times (implicit)
* `hd`: `0 ≤ d`
* `ht`: `0 ≤ t`

The result is `e (lawCap C (mixLaw 1 (d + t))) = e (lawCap C (mixLaw 1 d)) *
e (lawCap C (mixLaw 1 t))`. -/
theorem shift {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h4 : AxiomC4tSMEnd C)
    {e : ℝ → ℝ} (he0 : e 0 = 0)
    (hge : ∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Icc (0 : ℝ) 1 ∧ lawCap C (mixLaw (e u) 0) = u)
    (heg : ∀ x ∈ Icc (0 : ℝ) 1, e (lawCap C (mixLaw x 0)) = x)
    (hK : ∀ q t, q ∈ Icc (0 : ℝ) 1 → 0 ≤ t → lawCap C (mixLaw q t) ∈ Icc (0 : ℝ) 1)
    {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    e (lawCap C (mixLaw 1 (d + t))) = e (lawCap C (mixLaw 1 d)) * e (lawCap C (mixLaw 1 t)) := by
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hu, hKu⟩ := hge _ (hK 1 t h1m ht)
  set u := e (lawCap C (mixLaw 1 t)) with hu_def
  have hsA := one_wf hd ht h1m
  have hsB := one_wf hd le_rfl hu
  have eA : ∀ j, (sit (one d t 1)).capv C Mv.human Gl.main (St.mid j) =
      lawCap C (mixLaw 1 t) := fun j => capv_mid h1 hsA j
  have eB : ∀ j, (sit (one d 0 u)).capv C Mv.human Gl.main (St.mid j) =
      lawCap C (mixLaw 1 t) := fun j => (capv_mid h1 hsB j).trans hKu
  have stA := step_root C hsA
  have stB := step_root C hsB
  simp only [eA] at stA
  simp only [eB] at stB
  have hroot := h4 d _ _ _ stA stB
  have hLA : (∑ _j : Unit, (Finsupp.single (some (d + t)) ((1 : ℝ) * 1) +
      Finsupp.single none ((1 : ℝ) * (1 - 1))) : Meas ℝ (Option ℝ)) = mixLaw 1 (d + t) := by
    simp [mixLaw]
  have hLB : (∑ _j : Unit, (Finsupp.single (some (d + 0)) ((1 : ℝ) * u) +
      Finsupp.single none ((1 : ℝ) * (1 - u))) : Meas ℝ (Option ℝ)) = mixLaw u d := by
    simp [mixLaw]
  rw [capv_eq_lawCap h1 (sit_adm hsA) (isGoal _) rfl ((hitTimeLaw_root _ _).trans hLA),
    capv_eq_lawCap h1 (sit_adm hsB) (isGoal _) rfl ((hitTimeLaw_root _ _).trans hLB)] at hroot
  rw [hroot, decomp h1 h2 h4 he0 hge heg hK (mixLaw_isProb d hu)
    fun k hk => (mixLaw_support hk).symm ▸ hd, mixLaw_sum]
  simp only [Option.elim]
  ring

end SMFirstGAC

open SMFirstGAC

/-- **`SMFirstTheoremGAC` with the steps read at the end of the event** (wave 9): the claim
`SMFirstTheoremGAC` with (C4-t) and (C5a) read on the steps `SMGACStepEnd` (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`) in place of `AxiomC4tSM` and `AxiomC5aSM`; nothing else changes.  Status
[proved] (wave 10): `smFirstTheoremGACEnd`, without its two classical hypotheses.  The sketch of
`notes/phase-a-g-semimarkov.md`, Section 3.2, is meant for this reading (step Y4); its
hypotheses on `C` are met together (`exists_axiomsC1cC2aC3tC4tC5aEnd_SM`), by an object that
has the form `SMGACForm` (`levelCEndGAC_smGACForm`).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`SMFirstTheoremGAC`, with `AxiomC4tSMEnd C` and `AxiomC5aSMEnd C` in place of `AxiomC4tSM C` and
`AxiomC5aSM C`. -/
def SMFirstTheoremGACEnd : Prop :=
  QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ), AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C →
    AxiomC5aSMEnd C → SMGACForm C

/-- **The first theorem of the level C on the timed part, with the steps read at the end of the
event** [proved]: a capability object that meets (C1c), (C2a), (C3-t), (C4-t) and (C5a) there has
the form `SMGACForm`.  The function `f` of the form is the inverse of the capability of a hit now
with the probability `q` (`exists_inv_Icc`), and `a` is `f` of the capability of a sure hit after
the time 1; the hypotheses `QuasiArithRepLottery` and `AdditiveOuter` are not used.  See the
module docstring for the steps.

It has no parameters; the result is the claim `SMFirstTheoremGACEnd`. -/
theorem smFirstTheoremGACEnd : SMFirstTheoremGACEnd := by
  intro _ _ C h1 h2 h3 h4 h5
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, hec, hem, he0, he1, hge, heg⟩ := exists_inv_Icc (g := fun q => lawCap C (mixLaw q 0))
    (lawCap_continuousOn h1 h2 h3 h5)
    (fun q hq q' hq' hlt => lawCap_lt h1 h2 h3 h5 le_rfl hq hq' hlt)
    (lawCap_zero h1 h2 0) (lawCap_one_zero h1 h3)
  have hK : ∀ q t, q ∈ Icc (0 : ℝ) 1 → 0 ≤ t → lawCap C (mixLaw q t) ∈ Icc (0 : ℝ) 1 :=
    fun q t hq ht => lawCap_mem_Icc h1 h2 h3 h5 hq ht
  -- `H t = e (lawCap C (mixLaw 1 t))`, the value of a sure hit after the time `t`
  have hHmem : ∀ t, 0 ≤ t → e (lawCap C (mixLaw 1 t)) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    (hge _ (hK 1 t h1m ht)).1
  have hHpos : ∀ t, 0 ≤ t → 0 < e (lawCap C (mixLaw 1 t)) := by
    intro t ht
    rw [← he0]
    refine hem h0m (hK 1 t h1m ht) ?_
    rw [← lawCap_zero h1 h2 t]
    exact lawCap_lt h1 h2 h3 h5 ht h0m h1m zero_lt_one
  have hHmul : ∀ d, 0 ≤ d → ∀ t, 0 ≤ t → e (lawCap C (mixLaw 1 (d + t))) =
      e (lawCap C (mixLaw 1 d)) * e (lawCap C (mixLaw 1 t)) := fun d hd t ht =>
    shift h1 h2 h4 he0 hge heg hK hd ht
  have hHanti : AntitoneOn (fun t => e (lawCap C (mixLaw 1 t))) (Ici 0) := by
    intro d hd d' hd' hle
    have hm := hHmul d hd (d' - d) (sub_nonneg.2 hle)
    rw [add_sub_cancel] at hm
    simp only
    rw [hm]
    exact mul_le_of_le_one_right (hHpos d hd).le (hHmem _ (sub_nonneg.2 hle)).2
  have hHpow : ∀ t, 0 ≤ t → e (lawCap C (mixLaw 1 t)) = e (lawCap C (mixLaw 1 1)) ^ t :=
    lemmaD_mul (δ := fun t => e (lawCap C (mixLaw 1 t))) hHpos (Or.inr hHanti) hHmul
  refine ⟨e, e (lawCap C (mixLaw 1 1)), hec, hem, he0, he1, hHpos 1 zero_le_one, ?_,
    fun σ h g x hA hg hx => ?_⟩
  · exact (hem (hK 1 1 h1m zero_le_one) h1m (lawCap_one_lt h1 h3 one_pos)).trans_eq he1
  · obtain ⟨-, -, hσ⟩ := SemiMarkovSit.levelCEnd_goal hA.1 hg x
    have hP : Meas.IsProb (σ.hitTimeLaw h g x).toFinsupp :=
      ((EventGameForm.pathLaw_isProb _ hA.1.1.gameWF _ hσ _ x).map _).toFinsupp
    have ht : ∀ k : ℝ, some k ∈ (σ.hitTimeLaw h g x).toFinsupp.support → 0 ≤ k := by
      intro k hk
      obtain ⟨hist, hc, hhist⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hk)
      exact levelCEnd_hitTime_nonneg σ.W (fun m hm hwp => (hA.2.time m hm).2 hwp) hA.2.events
        hσ (σ.target h g) x hc k hhist
    rw [capv_eq_lawCap h1 hA hg hx rfl, decomp h1 h2 h4 he0 hge heg hK hP ht,
      ← FinDist.expect_toFinsupp, Meas.expect]
    refine Finsupp.sum_congr fun o ho => ?_
    rcases o with _ | k
    · simp
    · rw [Option.elim, hHpow k (ht k ho), smul_eq_mul]
      rfl

end SafeAgents
