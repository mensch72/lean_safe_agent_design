import SafeAgents.Power.Axioms.TickFirstGACGadgets
import SafeAgents.Power.Axioms.SMFirstGAC

/-!
# The first theorem of the level C on the Tick domain, with the steps read at the end of the event

`tickFirstTheoremGACEnd` proves the claim `TickFirstTheoremGACEnd` (`notes/phase-a-g-semimarkov.md`,
Section 3.2, with the durations 0 and 1): a capability object that meets (C1c), (C2a) and (C3-t)
on the Tick domain, and (C4-t) and (C5a) on the steps read at the end of the event, has the form
`TickGACForm`.  Its classical hypothesis, Q1 for lotteries (`QuasiArithRepLottery`), is not used.

The proof is that of `smFirstTheoremGACEnd` (`SafeAgents/Power/Axioms/SMFirstGAC.lean`), read in
the gadgets with chains of `SafeAgents/Power/Axioms/TickFirstGACGadgets.lean`.
* By (C1c) the capability at a start state is a function `lawCap C` of the law of the hitting
  time (`capv_eq_lawCap`); `K q n` is its value at `mixLaw q n`, the law that hits at the time
  `n` with the probability `q` and misses with the probability `1 − q`.
* `q ↦ K q 0` is 0 at 0 (C2a), 1 at 1 (C3-t), strictly increasing and continuous on `[0, 1]`
  (C5a at the duration 0); its inverse `f` on `[0, 1]` (`SMFirstGAC.exists_inv_Icc`) is the
  function of the form.  `q ↦ K q n` is strictly increasing for every `n`, by (C5a) at the
  duration 1 along the chain (`lawCap_lt`).
* Mixture, by (C4-t) at the duration 0 (`mixture`, `decomp`), as on the SemiMarkov domain.
* Shift, by (C4-t) at the duration 1 (`shift`): `f (K 1 (n + 1)) = f (K 1 n) f (K 1 1)`, so
  `f (K 1 n) = a ^ n` with `a = f (K 1 1)` by induction; no lemma on functional equations is
  needed.
-/

namespace SafeAgents

open Set

namespace TickFirstGAC

open SMGadget TickGadget

/-! ### The capability as a function of the law of the hitting time -/

/-- **the capability that an object gives to a law of the hitting time**, on the Tick domain: its
value at a start state of some admissible situation, for a goal of a counted human, whose law of
the hitting time is `L`; an arbitrary value where there is none.

* `C`: the capability object (level C)
* `L`: the law of the hitting time, a finite measure on `Option ℤ`

The result is a real number. -/
noncomputable def lawCap (C : GACObject ℝ) (L : Meas ℝ (Option ℤ)) : ℝ :=
  Classical.epsilon fun c => ∃ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm ∧
    σ.IsGoal h g ∧ σ.start x = true ∧ (σ.hitTimeLaw h g x).toFinsupp = L ∧ σ.capv C h g x = c

/-- **Under (C1c) the capability at a start state is `lawCap` of its law of the hitting time**,
on the Tick domain.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `σ`: the situation (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `x`: the state (implicit)
* `L`: the law of the hitting time (implicit)
* `hA`: `σ` is admissible
* `hg`: `g` is a goal of the counted human `h`
* `hx`: `x` is a start state
* `hL`: the law of the hitting time of `g` from `x` is `L`

The result is `σ.capv C h g x = lawCap C L`. -/
theorem capv_eq_lawCap {C : GACObject ℝ} (h1 : AxiomC1cTick C) {σ : TickSit ℝ} {h : σ.S.M}
    {g : σ.Γ} {x : σ.X} {L : Meas ℝ (Option ℤ)} (hA : σ.Adm) (hg : σ.IsGoal h g)
    (hx : σ.start x = true) (hL : (σ.hitTimeLaw h g x).toFinsupp = L) :
    σ.capv C h g x = lawCap C L := by
  have hex : ∃ c, ∃ (σ' : TickSit ℝ) (h' : σ'.S.M) (g' : σ'.Γ) (x' : σ'.X), σ'.Adm ∧
      σ'.IsGoal h' g' ∧ σ'.start x' = true ∧ (σ'.hitTimeLaw h' g' x').toFinsupp = L ∧
      σ'.capv C h' g' x' = c := ⟨_, σ, h, g, x, hA, hg, hx, hL, rfl⟩
  obtain ⟨σ', h', g', x', hA', hg', hx', hL', hc⟩ := Classical.epsilon_spec hex
  exact (h1 σ h g x σ' h' g' x' hA hA' hg hg' hx hx' (hL.trans hL'.symm)).trans hc

/-- **the law of a hitting time that hits at the time `n` with the probability `q`**, and misses
with the probability `1 − q`.

* `q`: the probability of the hit
* `n`: the time of the hit, a natural number

The result is `q δ_(some n) + (1 − q) δ_none`, a finite measure on `Option ℤ`. -/
noncomputable def mixLaw (q : ℝ) (n : ℕ) : Meas ℝ (Option ℤ) :=
  Finsupp.single (some (n : ℤ)) q + Finsupp.single none (1 - q)

/-- **`mixLaw q n` is a probability** for a probability `q`.

* `q`: the probability of the hit (implicit)
* `n`: the time of the hit
* `hq`: `q ∈ [0, 1]`

The result is `Meas.IsProb (mixLaw q n)`. -/
theorem mixLaw_isProb {q : ℝ} (n : ℕ) (hq : q ∈ Icc (0 : ℝ) 1) : Meas.IsProb (mixLaw q n) := by
  refine ⟨add_nonneg (Finsupp.single_nonneg.2 hq.1) (Finsupp.single_nonneg.2 (sub_nonneg.2 hq.2)),
    ?_⟩
  rw [Meas.mass, mixLaw, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  ring

/-- **The one hit time of `mixLaw q n` is `n`**.

* `q`: the probability of the hit (implicit)
* `n`: the time of the hit (implicit)
* `z`: a time (implicit)
* `hz`: `some z` lies in the support of `mixLaw q n`

The result is `z = n`. -/
theorem mixLaw_support {q : ℝ} {n : ℕ} {z : ℤ} (hz : some z ∈ (mixLaw q n).support) :
    z = n := by
  classical
  have h := Finsupp.support_add hz
  rw [Finset.mem_union] at h
  rcases h with h | h
  · exact Option.some_injective _ (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
  · exact absurd (Finset.mem_singleton.1 (Finsupp.support_single_subset h)) (by simp)

/-- **A sum over `mixLaw q n`**: the weight times a value.

* `q`: the probability of the hit (implicit)
* `n`: the time of the hit (implicit)
* `F`: the value of each outcome

The result is `(mixLaw q n).sum (fun o w => w * F o) = q * F (some n) + (1 − q) * F none`. -/
theorem mixLaw_sum {q : ℝ} {n : ℕ} (F : Option ℤ → ℝ) :
    (mixLaw q n).sum (fun o w => w * F o) = q * F (some (n : ℤ)) + (1 - q) * F none := by
  rw [mixLaw, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]

/-! ### Values in the gadgets -/

/-- **the gadget with one branch and the probability `q` of the goal**: its chain has the length
0; its states `node () n` for every `n` are start states, from which the goal is hit at the time
`n` with the probability `q`.

* `q`: the probability of the goal

The result is the specification, with the branches `Unit`. -/
def one (q : ℝ) : TickGadget.Spec Unit := ⟨fun _ => 1, fun _ => 0, fun _ => q⟩

/-- **The gadget with one branch meets the laws of a specification**, for a probability `q`.

* `q`: the probability (implicit)
* `hq`: `q ∈ [0, 1]`

The result is `(one q).WF`. -/
theorem one_wf {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : (one q).WF :=
  ⟨fun _ => zero_le_one, by simp [one], fun _ => hq.1, fun _ => hq.2⟩

/-- **(C3-t) at `goal j`**: the capability is 1 there.

* `C`: the capability object (implicit)
* `h3`: `C` meets (C3-t)
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `j`: the branch

The result is `(sit s).capv C human main (goal j) = 1`. -/
theorem capv_goal {C : GACObject ℝ} (h3 : AxiomC3t C) {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : TickGadget.Spec ι} (hs : s.WF) (j : ι) :
    (TickGadget.sit s).capv C Mv.human Gl.main (TickGadget.St.goal j) = 1 :=
  (h3 (TickGadget.sit s) Mv.human Gl.main (TickGadget.St.goal j) (TickGadget.sit_adm hs)
    (TickGadget.isGoal s) rfl).1 fun o ho => by
    rw [TickGadget.hitTimeLaw_goal] at ho
    exact FinDist.Charges.of_pure ho

/-- **(C2a) at `dead j`**: the capability is 0 there.

* `C`: the capability object (implicit)
* `h2`: `C` meets (C2a) on the Tick domain
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `j`: the branch

The result is `(sit s).capv C human main (dead j) = 0`. -/
theorem capv_dead {C : GACObject ℝ} (h2 : AxiomC2aTick C) {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : TickGadget.Spec ι} (hs : s.WF) (j : ι) :
    (TickGadget.sit s).capv C Mv.human Gl.main (TickGadget.St.dead j) = 0 :=
  (h2 (TickGadget.sit s) Mv.human Gl.main (TickGadget.St.dead j) (TickGadget.sit_adm hs)
    (TickGadget.isGoal s) rfl).2 (by rw [TickGadget.cap_dead]; exact lt_irrefl 0)

/-- **The capability at `node j n`** is `lawCap` of `mixLaw (s.q j) n`, under (C1c).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `j`: the branch
* `n`: the index of the state

The result is `(sit s).capv C human main (node j n) = lawCap C (mixLaw (s.q j) n)`. -/
theorem capv_node {C : GACObject ℝ} (h1 : AxiomC1cTick C) {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : TickGadget.Spec ι} (hs : s.WF) (j : ι) (n : ℕ) :
    (TickGadget.sit s).capv C Mv.human Gl.main (TickGadget.St.node j n) =
      lawCap C (mixLaw (s.q j) n) :=
  capv_eq_lawCap h1 (TickGadget.sit_adm hs) (TickGadget.isGoal s) rfl
    (TickGadget.hitTimeLaw_node s _ j n)

/-- **The step at `node j 0`**, with (C2a) and (C3-t) for the values at its ends: of the
duration 0, with the law `s.q j δ_1 + (1 − s.q j) δ_0` of the capability at the end of the event.

* `C`: the capability object (implicit)
* `h2`: `C` meets (C2a) on the Tick domain
* `h3`: `C` meets (C3-t)
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `j`: the branch

The result is `TickGACStepEnd C 0 (s.q j δ_1 + (1 − s.q j) δ_0) c` for the capability `c` at
`node j 0`. -/
theorem step_node_zero {C : GACObject ℝ} (h2 : AxiomC2aTick C) (h3 : AxiomC3t C) {ι : Type}
    [Fintype ι] [DecidableEq ι] {s : TickGadget.Spec ι} (hs : s.WF) (j : ι) :
    TickGACStepEnd C 0 (Finsupp.single 1 (s.q j) + Finsupp.single 0 (1 - s.q j))
      ((TickGadget.sit s).capv C Mv.human Gl.main (TickGadget.St.node j 0)) := by
  refine ⟨TickGadget.sit s, Mv.human, Gl.main, TickGadget.St.node j 0, TickGadget.sit_adm hs,
    TickGadget.isGoal s, rfl, rfl, rfl, TickGadget.eventDuration_node_zero s j, ?_, rfl⟩
  rw [TickGadget.valueLaw_node_zero, capv_goal h3 hs, capv_dead h2 hs]

/-- **The step at `node j (n + 1)`**: of the duration 1, with the capability at `node j n` at the
end of the event, surely.

* `C`: the capability object
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `j`: the branch
* `n`: the index of the landing state

The result is `TickGACStepEnd C 1 δ_c c'` for the capabilities `c` at `node j n` and `c'` at
`node j (n + 1)`. -/
theorem step_node_succ (C : GACObject ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : TickGadget.Spec ι} (hs : s.WF) (j : ι) (n : ℕ) :
    TickGACStepEnd C 1
      (Finsupp.single ((TickGadget.sit s).capv C Mv.human Gl.main (TickGadget.St.node j n)) 1)
      ((TickGadget.sit s).capv C Mv.human Gl.main (TickGadget.St.node j (n + 1))) :=
  ⟨TickGadget.sit s, Mv.human, Gl.main, TickGadget.St.node j (n + 1), TickGadget.sit_adm hs,
    TickGadget.isGoal s, rfl, rfl, rfl, TickGadget.eventDuration_node_succ s j n,
    TickGadget.valueLaw_node_succ s _ _ j n _, rfl⟩

/-- **The step at `root`**: of the duration 0, with the capability at `node j (s.k j)` with the
probability `s.p j` at the end of the event.

* `C`: the capability object
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification

The result is `TickGACStepEnd C 0 (∑ j, s.p j δ_(c j)) c₀` for the capabilities `c j` at
`node j (s.k j)` and `c₀` at `root`. -/
theorem step_root (C : GACObject ℝ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : TickGadget.Spec ι} (hs : s.WF) :
    TickGACStepEnd C 0
      (∑ j, Finsupp.single
        ((TickGadget.sit s).capv C Mv.human Gl.main (TickGadget.St.node j (s.k j))) (s.p j))
      ((TickGadget.sit s).capv C Mv.human Gl.main TickGadget.St.root) :=
  ⟨TickGadget.sit s, Mv.human, Gl.main, TickGadget.St.root, TickGadget.sit_adm hs,
    TickGadget.isGoal s, rfl, rfl, rfl, TickGadget.eventDuration_root s,
    TickGadget.valueLaw_root s _ _ _, rfl⟩

/-! ### The capability of the laws `mixLaw q n` -/

/-- **No hit has the capability 0**, by (C2a) at `dead ()`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `n`: the time in `mixLaw 0 n`, which has no hit

The result is `lawCap C (mixLaw 0 n) = 0`. -/
theorem lawCap_zero {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C) (n : ℕ) :
    lawCap C (mixLaw 0 n) = 0 := by
  have hs := one_wf (q := 0) ⟨le_rfl, zero_le_one⟩
  have hL : ((TickGadget.sit (one 0)).hitTimeLaw Mv.human Gl.main
      (TickGadget.St.dead ())).toFinsupp = mixLaw 0 n := by
    rw [TickGadget.hitTimeLaw_dead, FinDist.toFinsupp_pure, Meas.pure, mixLaw,
      Finsupp.single_zero, zero_add, sub_zero]
  rw [← capv_eq_lawCap h1 (TickGadget.sit_adm hs) (TickGadget.isGoal _) rfl hL,
    capv_dead h2 hs]

/-- **A sure hit now has the capability 1**, by (C3-t) at `goal ()`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h3`: `C` meets (C3-t)

The result is `lawCap C (mixLaw 1 0) = 1`. -/
theorem lawCap_one_zero {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h3 : AxiomC3t C) :
    lawCap C (mixLaw 1 0) = 1 := by
  have hs := one_wf (q := 1) ⟨zero_le_one, le_rfl⟩
  have hL : ((TickGadget.sit (one 1)).hitTimeLaw Mv.human Gl.main
      (TickGadget.St.goal ())).toFinsupp = mixLaw 1 0 := by
    rw [TickGadget.hitTimeLaw_goal, FinDist.toFinsupp_pure, Meas.pure, mixLaw, sub_self,
      Finsupp.single_zero, add_zero]
    rfl
  rw [← capv_eq_lawCap h1 (TickGadget.sit_adm hs) (TickGadget.isGoal _) rfl hL,
    capv_goal h3 hs]

/-- **The capability of `mixLaw q n` at `node () n` of the gadget `one q`**, under (C1c).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `q`: the probability of the hit (implicit)
* `hq`: `q ∈ [0, 1]`
* `n`: the time of the hit

The result is `(sit (one q)).capv C human main (node () n) = lawCap C (mixLaw q n)`. -/
theorem capv_node_one {C : GACObject ℝ} (h1 : AxiomC1cTick C) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (n : ℕ) :
    (TickGadget.sit (one q)).capv C Mv.human Gl.main (TickGadget.St.node () n) =
      lawCap C (mixLaw q n) :=
  capv_node h1 (one_wf hq) () n

/-- **The capability of `mixLaw q n` is strictly increasing in `q`**: by (C5a) at the duration 0
for `n = 0` (the mass `q' − q` moves from the capability 0 to the capability 1), and by (C5a) at
the duration 1 along the chain for `n + 1`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h3`: `C` meets (C3-t)
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `n`: the time of the hit
* `q`, `q'`: the two probabilities of the hit (implicit)
* `hq`, `hq'`: they lie in `[0, 1]`
* `hlt`: `q < q'`

The result is `lawCap C (mixLaw q n) < lawCap C (mixLaw q' n)`. -/
theorem lawCap_lt {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C)
    (h3 : AxiomC3t C) (h5 : AxiomC5aTickEnd C) (n : ℕ) {q q' : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hq' : q' ∈ Icc (0 : ℝ) 1) (hlt : q < q') :
    lawCap C (mixLaw q n) < lawCap C (mixLaw q' n) := by
  induction n with
  | zero =>
    have st : TickGACStepEnd C 0 (Finsupp.single 1 q + Finsupp.single 0 (1 - q))
        ((TickGadget.sit (one q)).capv C Mv.human Gl.main (TickGadget.St.node () 0)) :=
      step_node_zero h2 h3 (one_wf hq) ()
    have st' : TickGACStepEnd C 0 (Finsupp.single 1 q' + Finsupp.single 0 (1 - q'))
        ((TickGadget.sit (one q')).capv C Mv.human Gl.main (TickGadget.St.node () 0)) :=
      step_node_zero h2 h3 (one_wf hq') ()
    rw [← capv_node_one h1 hq, ← capv_node_one h1 hq']
    refine (h5 0).1 _ _ _ _ st st'
      ⟨Finsupp.single 1 q + Finsupp.single 0 (1 - q'), q' - q, 0, 1, sub_pos.2 hlt,
        zero_lt_one, ?_, ?_⟩ <;>
    · ext v
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> ring
  | succ n ih =>
    have st := step_node_succ C (one_wf hq) () n
    have st' := step_node_succ C (one_wf hq') () n
    rw [capv_node_one h1 hq] at st
    rw [capv_node_one h1 hq'] at st'
    rw [← capv_node_one h1 hq, ← capv_node_one h1 hq']
    exact (h5 1).1 _ _ _ _ st st' ⟨0, 1, _, _, zero_lt_one, ih, by rw [zero_add],
      by rw [zero_add]⟩

/-- **The capability of `mixLaw q 0` is continuous in `q` on `[0, 1]`**, by (C5a) at the duration
0 (`nearLaw_mix`).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h3`: `C` meets (C3-t)
* `h5`: `C` meets (C5a) on the steps read at the end of the event

The result is `ContinuousOn (fun q => lawCap C (mixLaw q 0)) [0, 1]`. -/
theorem lawCap_continuousOn {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C)
    (h3 : AxiomC3t C) (h5 : AxiomC5aTickEnd C) :
    ContinuousOn (fun q => lawCap C (mixLaw q 0)) (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro q₀ hq₀ ε hε
  have st₀ : TickGACStepEnd C 0 (Finsupp.single 1 q₀ + Finsupp.single 0 (1 - q₀))
      ((TickGadget.sit (one q₀)).capv C Mv.human Gl.main (TickGadget.St.node () 0)) :=
    step_node_zero h2 h3 (one_wf hq₀) ()
  obtain ⟨δ, hδ, hnear⟩ := (h5 0).2 _ _ st₀ ε hε
  refine ⟨δ, hδ, fun q hq hd => ?_⟩
  have st : TickGACStepEnd C 0 (Finsupp.single 1 q + Finsupp.single 0 (1 - q))
      ((TickGadget.sit (one q)).capv C Mv.human Gl.main (TickGadget.St.node () 0)) :=
    step_node_zero h2 h3 (one_wf hq) ()
  have hN := nearLaw_mix (single_mem_finLotteries (mem_univ (1 : ℝ)))
    (single_mem_finLotteries (mem_univ (0 : ℝ))) hq₀ (by rwa [Real.dist_eq] at hd)
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one] at hN
  have e := hnear _ _ st hN
  rw [capv_node_one h1 hq, capv_node_one h1 hq₀] at e
  rwa [Real.dist_eq]

/-- **The capability of `mixLaw q n` lies in `[0, 1]`**, for a probability `q`: at least that of
no hit (`lawCap_zero`, `lawCap_lt`), at most 1 by (C3-t).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h3`: `C` meets (C3-t)
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `q`: the probability of the hit (implicit)
* `hq`: `q ∈ [0, 1]`
* `n`: the time of the hit

The result is `lawCap C (mixLaw q n) ∈ [0, 1]`. -/
theorem lawCap_mem_Icc {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C)
    (h3 : AxiomC3t C) (h5 : AxiomC5aTickEnd C) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    lawCap C (mixLaw q n) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rcases hq.1.eq_or_lt with h | h
    · rw [← h, lawCap_zero h1 h2]
    · rw [← lawCap_zero h1 h2 n]
      exact (lawCap_lt h1 h2 h3 h5 n ⟨le_rfl, zero_le_one⟩ hq h).le
  · rw [← capv_node_one h1 hq]
    have h3' := h3 (TickGadget.sit (one q)) Mv.human Gl.main (TickGadget.St.node () n)
      (TickGadget.sit_adm (one_wf hq)) (TickGadget.isGoal _) rfl
    by_cases hN : (TickGadget.sit (one q)).AttainedNow Mv.human Gl.main (TickGadget.St.node () n)
    · exact (h3'.1 hN).le
    · exact (h3'.2 hN).le

/-- **A sure hit at the time 1 has a capability below 1**, by (C3-t) at `node () 1`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h3`: `C` meets (C3-t)

The result is `lawCap C (mixLaw 1 1) < 1`. -/
theorem lawCap_one_lt {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h3 : AxiomC3t C) :
    lawCap C (mixLaw 1 1) < 1 := by
  have hq : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [← capv_node_one h1 hq]
  refine (h3 _ _ _ _ (TickGadget.sit_adm (one_wf hq)) (TickGadget.isGoal _) rfl).2 fun hN => ?_
  have hc : ((TickGadget.sit (one 1)).hitTimeLaw Mv.human Gl.main
      (TickGadget.St.node () 1)).Charges (some 1) := by
    apply FinDist.charges_of_mem_support
    rw [TickGadget.hitTimeLaw_node]
    simp [one]
  exact absurd (Option.some_injective _ (hN _ hc)) (by norm_num)

/-! ### Mixture and shift -/

/-- **Mixture**, by (C4-t) at the duration 0: in a gadget with chains, `e` of the capability at
`root` is the mean of `e` of the capabilities of the laws `mixLaw (s.q j) (s.k j)`, for an inverse
`e` of `q ↦ lawCap C (mixLaw q 0)` on `[0, 1]`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `e`: the inverse (implicit)
* `hge`: for `u ∈ [0, 1]`, `e u ∈ [0, 1]` and `lawCap C (mixLaw (e u) 0) = u`
* `heg`: for `x ∈ [0, 1]`, `e (lawCap C (mixLaw x 0)) = x`
* `ι`: the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many, with a decidable equality
* `s`: the specification (implicit)
* `hs`: `s` meets the laws of a specification
* `hK`: the capability of each law `mixLaw (s.q j) (s.k j)` lies in `[0, 1]`

The result is `e (capability at root) = ∑ j, s.p j * e (lawCap C (mixLaw (s.q j) (s.k j)))`. -/
theorem mixture {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h4 : AxiomC4tEnd C) {e : ℝ → ℝ}
    (hge : ∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Icc (0 : ℝ) 1 ∧ lawCap C (mixLaw (e u) 0) = u)
    (heg : ∀ x ∈ Icc (0 : ℝ) 1, e (lawCap C (mixLaw x 0)) = x) {ι : Type} [Fintype ι]
    [DecidableEq ι] {s : TickGadget.Spec ι} (hs : s.WF)
    (hK : ∀ j, lawCap C (mixLaw (s.q j) (s.k j)) ∈ Icc (0 : ℝ) 1) :
    e ((TickGadget.sit s).capv C Mv.human Gl.main TickGadget.St.root) =
      ∑ j, s.p j * e (lawCap C (mixLaw (s.q j) (s.k j))) := by
  let u : ι → ℝ := fun j => e (lawCap C (mixLaw (s.q j) (s.k j)))
  let s' : TickGadget.Spec ι := ⟨s.p, fun _ => 0, u⟩
  have hs' : s'.WF := ⟨hs.p_nonneg, hs.p_sum, fun j => (hge _ (hK j)).1.1,
    fun j => (hge _ (hK j)).1.2⟩
  have hnode : ∀ j, (TickGadget.sit s').capv C Mv.human Gl.main (TickGadget.St.node j (s'.k j)) =
      (TickGadget.sit s).capv C Mv.human Gl.main (TickGadget.St.node j (s.k j)) := by
    intro j
    rw [capv_node h1 hs', capv_node h1 hs]
    exact (hge _ (hK j)).2
  have st := step_root C hs
  have st' := step_root C hs'
  simp only [hnode] at st'
  have heq := h4 0 _ _ _ st st'
  have hU : ∑ j, s.p j * u j ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hs.p_nonneg j) (hge _ (hK j)).1.1, ?_⟩
    calc ∑ j, s.p j * u j ≤ ∑ j, s.p j := Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (hs.p_nonneg j) (hge _ (hK j)).1.2
      _ = 1 := hs.p_sum
  have hL : (∑ j, (Finsupp.single (some ((0 : ℕ) : ℤ)) (s.p j * u j) +
      Finsupp.single none (s.p j * (1 - u j))) : Meas ℝ (Option ℤ)) =
      mixLaw (∑ j, s.p j * u j) 0 := by
    rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum, mixLaw]
    congr 2
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs.p_sum]
  have hroot : (TickGadget.sit s').capv C Mv.human Gl.main TickGadget.St.root =
      lawCap C (mixLaw (∑ j, s.p j * u j) 0) :=
    capv_eq_lawCap h1 (TickGadget.sit_adm hs') (TickGadget.isGoal _) rfl
      ((TickGadget.hitTimeLaw_root s' _).trans hL)
  rw [heq, hroot]
  exact heg _ hU

/-- **Every law of a hitting time is a mixture**: `e` of its capability is the mean over it of
`e (lawCap C (mixLaw 1 z.toNat))` at a hit at the time `z`, and of 0 at no hit.  By `mixture` in
the gadget with one branch for each outcome `o` of `L`, of the probability `L o`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `e`: the inverse (implicit)
* `he0`: `e 0 = 0`
* `hge`: for `u ∈ [0, 1]`, `e u ∈ [0, 1]` and `lawCap C (mixLaw (e u) 0) = u`
* `heg`: for `x ∈ [0, 1]`, `e (lawCap C (mixLaw x 0)) = x`
* `hK`: the capability of `mixLaw q n` lies in `[0, 1]` for `q ∈ [0, 1]`
* `L`: the law (implicit)
* `hP`: `L` is a probability
* `ht`: its hit times are not negative

The result is `e (lawCap C L) = L.sum (fun o w => w * o.elim 0 (fun z => e (lawCap C
(mixLaw 1 z.toNat))))`. -/
theorem decomp {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C)
    (h4 : AxiomC4tEnd C) {e : ℝ → ℝ} (he0 : e 0 = 0)
    (hge : ∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Icc (0 : ℝ) 1 ∧ lawCap C (mixLaw (e u) 0) = u)
    (heg : ∀ x ∈ Icc (0 : ℝ) 1, e (lawCap C (mixLaw x 0)) = x)
    (hK : ∀ q (n : ℕ), q ∈ Icc (0 : ℝ) 1 → lawCap C (mixLaw q n) ∈ Icc (0 : ℝ) 1)
    {L : Meas ℝ (Option ℤ)} (hP : Meas.IsProb L) (ht : ∀ z : ℤ, some z ∈ L.support → 0 ≤ z) :
    e (lawCap C L) =
      L.sum fun o w => w * o.elim 0 fun z => e (lawCap C (mixLaw 1 z.toNat)) := by
  classical
  let s : TickGadget.Spec L.support :=
    ⟨fun o => L o.1, fun o => (o.1.getD 0).toNat, fun o => if o.1.isSome then 1 else 0⟩
  have hq : ∀ o : L.support, s.q o ∈ Icc (0 : ℝ) 1 := by
    intro o
    by_cases h : o.1.isSome <;> simp [s, h]
  have hs : s.WF := ⟨fun o => Finsupp.le_def.1 hP.1 o.1,
    (Finset.sum_coe_sort L.support fun o => L o).trans hP.2, fun o => (hq o).1,
    fun o => (hq o).2⟩
  have hL : (∑ o : L.support, (Finsupp.single (some (s.k o : ℤ)) (s.p o * s.q o) +
      Finsupp.single none (s.p o * (1 - s.q o)))) = L := by
    rw [Finset.sum_congr rfl fun (o : L.support) _ => (show
      Finsupp.single (some (s.k o : ℤ)) (s.p o * s.q o) +
        Finsupp.single none (s.p o * (1 - s.q o)) = Finsupp.single o.1 (L o.1) by
      rcases o with ⟨_ | z, ho⟩
      · simp [s]
      · simp [s, Int.toNat_of_nonneg (ht z ho)])]
    exact (Finset.sum_coe_sort L.support fun o => Finsupp.single o (L o)).trans
      (Finsupp.sum_single L)
  rw [← capv_eq_lawCap h1 (TickGadget.sit_adm hs) (TickGadget.isGoal _) rfl
    ((TickGadget.hitTimeLaw_root s _).trans hL), mixture h1 h4 hge heg hs fun o => hK _ _ (hq o)]
  refine (Finset.sum_congr rfl fun (o : L.support) _ => ?_).trans
    (Finset.sum_coe_sort L.support fun o =>
      L o * o.elim 0 fun z => e (lawCap C (mixLaw 1 z.toNat)))
  rcases o with ⟨_ | z, ho⟩
  · simp [s, lawCap_zero h1 h2, he0]
  · simp [s]

/-- **Shift**, by (C4-t) at the duration 1: `e (lawCap C (mixLaw 1 (n + 1)))` is the product of
`e (lawCap C (mixLaw 1 n))` and `e (lawCap C (mixLaw 1 1))`.  A tick before a sure hit after `n`
(`node () (n + 1)` of `one 1`) and a tick before a chance event of the duration 0 with the same
capability (`node () 1` of `one u`) have the same capability; the second has the law
`mixLaw u 1`, a mixture (`decomp`).

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `e`: the inverse (implicit)
* `he0`: `e 0 = 0`
* `hge`: for `u ∈ [0, 1]`, `e u ∈ [0, 1]` and `lawCap C (mixLaw (e u) 0) = u`
* `heg`: for `x ∈ [0, 1]`, `e (lawCap C (mixLaw x 0)) = x`
* `hK`: the capability of `mixLaw q n` lies in `[0, 1]` for `q ∈ [0, 1]`
* `n`: the time

The result is `e (lawCap C (mixLaw 1 (n + 1))) = e (lawCap C (mixLaw 1 n)) *
e (lawCap C (mixLaw 1 1))`. -/
theorem shift {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C) (h4 : AxiomC4tEnd C)
    {e : ℝ → ℝ} (he0 : e 0 = 0)
    (hge : ∀ u ∈ Icc (0 : ℝ) 1, e u ∈ Icc (0 : ℝ) 1 ∧ lawCap C (mixLaw (e u) 0) = u)
    (heg : ∀ x ∈ Icc (0 : ℝ) 1, e (lawCap C (mixLaw x 0)) = x)
    (hK : ∀ q (n : ℕ), q ∈ Icc (0 : ℝ) 1 → lawCap C (mixLaw q n) ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    e (lawCap C (mixLaw 1 (n + 1))) = e (lawCap C (mixLaw 1 n)) * e (lawCap C (mixLaw 1 1)) := by
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hu, hKu⟩ := hge _ (hK 1 n h1m)
  set u := e (lawCap C (mixLaw 1 n)) with hu_def
  have stA := step_node_succ C (one_wf h1m) () n
  have stB := step_node_succ C (one_wf hu) () 0
  rw [capv_node_one h1 h1m, capv_node_one h1 h1m] at stA
  rw [capv_node_one h1 hu, capv_node_one h1 hu, hKu] at stB
  have hroot := h4 1 _ _ _ stA stB
  rw [hroot, decomp h1 h2 h4 he0 hge heg hK (mixLaw_isProb 1 hu)
    fun z hz => (mixLaw_support hz).symm ▸ zero_le_one, mixLaw_sum]
  simp only [Option.elim]
  norm_num

end TickFirstGAC

open TickFirstGAC

/-- **`TickFirstTheoremGAC` with the steps read at the end of the event** (wave 9): the claim
`TickFirstTheoremGAC` with (C4-t) and (C5a) read on the steps `TickGACStepEnd` (`AxiomC4tEnd`,
`AxiomC5aTickEnd`) in place of `AxiomC4t` and `AxiomC5aTick`; nothing else changes.  Status
[proved] (wave 10): `tickFirstTheoremGACEnd`, without its classical hypothesis.  The sketch of
`notes/phase-a-g-semimarkov.md`, Section 3.2, with the durations 0 and 1, is meant for this
reading; its hypotheses on `C` are met together (`exists_axiomsC1cC2aC3tC4tC5aEnd_Tick`), by an
object that has the form `TickGACForm` (`levelCEndGAC_tickGACForm`).

The claim has no parameters; inside it, the hypotheses and the conclusion are those of
`TickFirstTheoremGAC`, with `AxiomC4tEnd C` and `AxiomC5aTickEnd C` in place of `AxiomC4t C` and
`AxiomC5aTick C`. -/
def TickFirstTheoremGACEnd : Prop :=
  QuasiArithRepLottery →
  ∀ (C : GACObject ℝ), AxiomC1cTick C → AxiomC2aTick C →
    AxiomC3t C → AxiomC4tEnd C → AxiomC5aTickEnd C → TickGACForm C

/-- **The first theorem of the level C on the Tick domain, with the steps read at the end of the
event** [proved]: a capability object that meets (C1c), (C2a), (C3-t), (C4-t) and (C5a) there has
the form `TickGACForm`.  The function `f` of the form is the inverse of the capability of a hit
now with the probability `q` (`SMFirstGAC.exists_inv_Icc`), and `a` is `f` of the capability of
a sure hit after one tick; the hypothesis `QuasiArithRepLottery` is not used.  See the module
docstring for the steps.

It has no parameters; the result is the claim `TickFirstTheoremGACEnd`. -/
theorem tickFirstTheoremGACEnd : TickFirstTheoremGACEnd := by
  intro _ C h1 h2 h3 h4 h5
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, hec, hem, he0, he1, hge, heg⟩ :=
    SMFirstGAC.exists_inv_Icc (g := fun q => lawCap C (mixLaw q 0))
      (lawCap_continuousOn h1 h2 h3 h5)
      (fun q hq q' hq' hlt => lawCap_lt h1 h2 h3 h5 0 hq hq' hlt)
      (lawCap_zero h1 h2 0) (lawCap_one_zero h1 h3)
  have hK : ∀ q (n : ℕ), q ∈ Icc (0 : ℝ) 1 → lawCap C (mixLaw q n) ∈ Icc (0 : ℝ) 1 :=
    fun q n hq => lawCap_mem_Icc h1 h2 h3 h5 hq n
  have hpow : ∀ n : ℕ, e (lawCap C (mixLaw 1 n)) = e (lawCap C (mixLaw 1 1)) ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, lawCap_one_zero h1 h3, he1]
    | succ n ih => rw [shift h1 h2 h4 he0 hge heg hK n, ih, pow_succ]
  refine ⟨e, e (lawCap C (mixLaw 1 1)), hec, hem, he0, he1, ?_, ?_,
    fun σ h g x hA hg hx => ?_⟩
  · rw [← he0]
    refine hem h0m (hK 1 1 h1m) ?_
    rw [← lawCap_zero h1 h2 1]
    exact lawCap_lt h1 h2 h3 h5 1 h0m h1m zero_lt_one
  · exact (hem (hK 1 1 h1m) h1m (lawCap_one_lt h1 h3)).trans_eq he1
  · obtain ⟨-, -, hσ⟩ := TickSit.levelCEnd_goal hA hg x
    have hP : Meas.IsProb (σ.hitTimeLaw h g x).toFinsupp :=
      ((EventGameForm.pathLaw_isProb _ hA.1.gameWF _ hσ _ x).map _).toFinsupp
    have ht : ∀ z : ℤ, some z ∈ (σ.hitTimeLaw h g x).toFinsupp.support → 0 ≤ z := by
      intro z hz
      obtain ⟨hist, hc, hhist⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hz)
      have hk : 0 ≤ (z : ℝ) := levelCEnd_hitTime_nonneg σ.W (T := fun x => (σ.t x : ℝ))
        (fun m hm hwp => (hA.1.time m hm).2 hwp) hA.1.events hσ (σ.target h g) x hc z
        (by rw [σ.levelCEnd_hitTime_cast h g x hist, hhist]; rfl)
      exact_mod_cast hk
    rw [capv_eq_lawCap h1 hA hg hx rfl, decomp h1 h2 h4 he0 hge heg hK hP ht,
      ← FinDist.expect_toFinsupp, Meas.expect]
    refine Finsupp.sum_congr fun o _ => ?_
    rcases o with _ | z
    · simp
    · rw [Option.elim, hpow z.toNat, smul_eq_mul]

end SafeAgents
