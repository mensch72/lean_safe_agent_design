import SafeAgents.Power.Axioms.SMIPC01Gadget
import SafeAgents.Power.Axioms.SMSuffI
import SafeAgents.Power.Axioms.SMFirstIPPow

/-!
# The scaled profiles of `levelCEndGAC 1` are realised on the SemiMarkov domain

The hypothesis `ScaledRealisedSM (levelCEndGAC 1) I` of the conditional refutations of
`Trial/Power/SMFirstIPPow.lean` and `Trial/Power/I6Verdicts.lean` (`notes/phase-a-g-semimarkov.md`,
Section 6, step Y6) holds, for every individual power object `I`
(`SMScaled.scaledRealisedSM_levelCEndGAC`).  The proof does not put a wait before the start
state of the given situation: it realises the scaled profile afresh.  A wait with a cut clock
has a discount weight above 1 (`SMScaled.discount_cutLaw`), so `levelCEndGAC 1` realises on the
situations that are not timed every profile whose entries are not negative and one positive
(`SMScaled.realise_pos`): the timed gadget of `SMIPC01Gadget.lean` realises `p / W` at `root`,
and the wait `cutLaw W` on the moves from `root` multiplies every capability at `root` by `W`
(`SMScaled.capv_sitW`).  The entries of a realised profile are not negative
(`levelCEnd_capv_nonneg`), so a scaled profile is the profile itself (all entries 0) or one of
these.

* `SMScaled.cutLaw`, `SMScaled.cutLaw_wf`, `SMScaled.discount_cutLaw`: the wait of the weight
  `W > 1`.
* `SMScaled.worldW`, `SMScaled.sitW`, `SMScaled.sitW_adm`: the gadget with a wait at `root`, an
  admissible situation of the SemiMarkov domain.
* `SMScaled.capv_sitW`: the capability at `root` is scaled by the weight of the wait.
* `SMScaled.realise_pos`, `SMScaled.scaledRealisedSM_levelCEndGAC`: the realisations.
* `SMScaled.not_axiomI5aSM_zeroI`: the zero power `SMLeak.zeroI` fails (I5a) for
  `levelCEndGAC 1`, since the profiles `{1/4, 1/2}` and `{1/8, 5/8}` are realised.
-/

namespace SafeAgents

namespace SMScaled

open SMGadget Finset

/-- **the survival probability of the cut clock of the weight `W`**:
`(2W − 1)/(2W − e^{−1})`, which lies in `(0, 1)` for `W > 1`.

* `W`: the weight

The result is the survival probability. -/
noncomputable def surv (W : ℝ) : ℝ := (2 * W - 1) / (2 * W - Real.exp (-1))

/-- For `W > 1` the survival probability lies in `(0, 1)`.

* `W`: the weight (implicit)
* `hW`: `1 < W`

The result is `0 < surv W ∧ surv W < 1`. -/
theorem surv_mem {W : ℝ} (hW : 1 < W) : 0 < surv W ∧ surv W < 1 := by
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hd : 0 < 2 * W - Real.exp (-1) := by linarith
  refine ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩

/-- **the wait of the weight `W`**: the sure cut clock of the rate 1, the cut-off time 1 and the
survival probability `surv W`.

* `W`: the weight

The result is the law of the wait. -/
noncomputable def cutLaw (W : ℝ) : WaitLaw ℝ := FinDist.pure [WaitPiece.cut 1 1 (surv W)]

/-- For `W > 1` the wait `cutLaw W` is well formed.

* `W`: the weight (implicit)
* `hW`: `1 < W`

The result is `(cutLaw W).WF`. -/
theorem cutLaw_wf {W : ℝ} (hW : 1 < W) : (cutLaw W).WF := by
  refine ⟨FinDist.isProb_pure _, fun ps hps p hp => ?_⟩
  have := FinDist.Charges.of_pure hps
  subst this
  simp only [List.mem_singleton] at hp
  subst hp
  exact ⟨one_pos, one_pos, (surv_mem hW).1, (surv_mem hW).2⟩

/-- **The wait `cutLaw W` has the discount weight `W` at the rate 1**, for `W > 1`:
`1/2 · (1 − s e^{−1})/(1 − s) = W` for `s = surv W`.  So a well-formed wait has a weight above 1
(the leak of `SMFirstIP.lean`).

* `W`: the weight (implicit)
* `hW`: `1 < W`

The result is `WaitLaw.discount 1 (expFactor 1) (cutLaw W) = W`. -/
theorem discount_cutLaw {W : ℝ} (hW : 1 < W) :
    WaitLaw.discount 1 (expFactor 1) (cutLaw W) = W := by
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hd : 2 * W - Real.exp (-1) ≠ 0 := by linarith
  have h1 : 1 - Real.exp (-1) ≠ 0 := by linarith
  simp only [WaitLaw.discount, WaitLaw.weightOf, cutLaw, FinDist.expect_pure, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, WaitPiece.discount, expFactor, surv]
  have k1 : 1 - (2 * W - 1) / (2 * W - Real.exp (-1)) =
      (1 - Real.exp (-1)) / (2 * W - Real.exp (-1)) := by field_simp; ring
  have k2 : 1 - (2 * W - 1) / (2 * W - Real.exp (-1)) * Real.exp (-1) =
      2 * W * (1 - Real.exp (-1)) / (2 * W - Real.exp (-1)) := by field_simp; ring
  rw [k1, k2, div_div_div_cancel_right₀ hd]
  field_simp
  ring

variable {ι : Type} [Fintype ι]

/-- **The world model of a gadget with the wait `l` at `root`**: the world model `world s` of
`SafeAgents/Power/Axioms/SMGadgets.lean`, whose moves from `root` wait `l` in place of the
difference of the times.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `l`: the wait of the moves from `root`

The result is the world model over ℝ. -/
noncomputable def worldW (s : Spec ι) (l : WaitLaw ℝ) : WorldModel sig (St ι) ℝ :=
  { world s with hold := fun m => match m.src with
      | .root => l
      | _ => (world s).hold m }

/-- The event game form of `worldW s l` is well formed, for a specification that meets its laws
and a well-formed wait: the laws other than the waits are those of `world s`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `l`: the wait (implicit)
* `hl`: `l` is well formed

The result is `(worldW s l).toEventGameForm.WF`. -/
theorem gameWFW {s : Spec ι} (hs : s.WF) {l : WaitLaw ℝ} (hl : l.WF) :
    (worldW s l).toEventGameForm.WF where
  pre_nonneg := (SMGadget.gameWF hs).pre_nonneg
  pre_mass := (SMGadget.gameWF hs).pre_mass
  menu_ok := (SMGadget.gameWF hs).menu_ok
  chance_forced := (SMGadget.gameWF hs).chance_forced
  land_prob := (SMGadget.gameWF hs).land_prob
  rank_lt := SMGadget.rankLaw s
  hold_wf := by
    intro m hm
    obtain ⟨j, rfl | rfl | rfl⟩ := isMove_cases (s := s) hm
    · exact hl
    · exact (SMGadget.gameWF hs).hold_wf _ hm
    · exact (SMGadget.gameWF hs).hold_wf _ hm

/-- The record `SMIPC01.record n tgt` is well formed over `worldW s l`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `l`: the wait
* `n`: the number of goals
* `tgt`: the targets

The result is `(SMIPC01.record n tgt).WF (worldW s l).toEventGameForm GoalSet.toGoalFamily`. -/
theorem recordWFW (s : Spec ι) (l : WaitLaw ℝ) (n : ℕ) (tgt : Fin n → St ι → Bool) :
    (SMIPC01.record n tgt).WF (worldW s l).toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [SMIPC01.record, sig]
  relevant_nodup := by intro _; simp [SMIPC01.record]
  relevant_believed := by
    intro _ i hi
    simp [SMIPC01.record] at hi
    subst hi
    simp [believed, SMIPC01.record, sig]
  joint_isPolicy := by
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, SMIPC01.record, sig] at he
    · simp [believed, SMIPC01.record, sig] at hg
  cond_isPolicy := by
    intro _ _ _ _ _ _ _
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, SMIPC01.record, sig] at he
    · simp [believed, SMIPC01.record, sig] at hg

variable [DecidableEq ι]

/-- **The situation of the SemiMarkov domain with the wait `l` at `root`**: the world model
`worldW s l`, the record `SMIPC01.record n tgt`, the robot `robot`, the human `human`; every state
is a start state; the profile plays `()`.  It is `SMIPC01.sit s n tgt` with that wait and without
the times: for `l` a cut clock it is not timed.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `n`: the number of goals
* `tgt`: the targets
* `l`: the wait at `root`

The result is the situation over ℝ. -/
@[reducible] noncomputable def sitW (s : Spec ι) (n : ℕ) (tgt : Fin n → St ι → Bool)
    (l : WaitLaw ℝ) : SemiMarkovSit ℝ where
  S := sig
  X := St ι
  Γ := Fin n
  decX := inferInstance
  W := worldW s l
  H := SMIPC01.record n tgt
  r := Mv.robot
  humans := [Mv.human]
  start := fun _ => true
  π := fun _ _ => FinDist.pure ()

/-- **The situation `sitW s n tgt l` is admissible**, for a specification that meets its laws, a
well-formed wait, and targets of which one contains every state `goal b` and `dead b`: the
capabilities with the weight 1, and so weak coverage, are those of `SMIPC01.sit s n tgt`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `n`: the number of goals (implicit)
* `tgt`: the targets (implicit)
* `hs`: the laws of `s`
* `l`: the wait (implicit)
* `hl`: `l` is well formed
* `j₀`: the goal
* `hj₀`: `tgt j₀` contains every state `goal b` and `dead b`

The result is `(sitW s n tgt l).Adm`. -/
theorem sitW_adm {s : Spec ι} {n : ℕ} {tgt : Fin n → St ι → Bool} (hs : s.WF) {l : WaitLaw ℝ}
    (hl : l.WF) (j₀ : Fin n)
    (hj₀ : ∀ b, tgt j₀ (St.goal b) = true ∧ tgt j₀ (St.dead b) = true) :
    (sitW s n tgt l).Adm := by
  refine ⟨?_, SMIPC01.isPolicy s n tgt, SMIPC01.weakCoverage hs j₀ hj₀⟩
  exact
    { gameWF := gameWFW hs hl
      dataWF := ⟨recordWFW s l n tgt, fun h _ => SMIPC01.goals_wf n tgt h⟩
      flat := (SMIPC01.isSemiMarkov (tgt := tgt) hs).flat
      posWeights := (SMIPC01.isSemiMarkov (tgt := tgt) hs).posWeights
      robot := (SMIPC01.isSemiMarkov (tgt := tgt) hs).robot
      relevant_eq := (SMIPC01.isSemiMarkov (tgt := tgt) hs).relevant_eq
      listed := (SMIPC01.isSemiMarkov (tgt := tgt) hs).listed
      reach := (SMIPC01.isSemiMarkov (tgt := tgt) hs).reach
      starts := ⟨fun _ _ _ => rfl, fun _ _ hw => by simp [worldW, world] at hw⟩
      sub := fun _ _ hw => by simp [worldW, world] at hw }

omit [DecidableEq ι] in
/-- At `goal j` and `dead j` the goal-attainment capability below the target is 0, with the
continuation 0 and every weight: these states are terminal.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `w`: the weights of the moves
* `g`: the target
* `x`: the state (implicit)
* `hx`: `x` is `goal j` or `dead j` for some `j`

The result is `(world s).gacBelow w pol g (fun _ => 0) x = 0`. -/
theorem gacBelow_leaf (s : Spec ι) (w : Move sig (St ι) → ℝ) (g : St ι → Bool) {x : St ι}
    (hx : ∃ j, x = St.goal j ∨ x = St.dead j) :
    (world s).gacBelow w pol g (fun _ => 0) x = 0 := by
  obtain ⟨j, rfl | rfl⟩ := hx
  · rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s)]
    have hM : (world s).moveLaw pol (St.goal j) = FinDist.zero := rfl
    simp only [EventGameForm.moveLawAt, hM]
    simp [FinDist.reweight, FinDist.zero, FinDist.expect]
  · rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s)]
    have hM : (world s).moveLaw pol (St.dead j) = FinDist.zero := rfl
    simp only [EventGameForm.moveLawAt, hM]
    simp [FinDist.reweight, FinDist.zero, FinDist.expect]

omit [DecidableEq ι] in
/-- At `mid j` the goal-attainment capability below the target reads the weights of the two
moves from `mid j` only.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `w₁`, `w₂`: the two weights (implicit)
* `g`: the target
* `j`: the branch
* `hG`: they agree at `mGoal j`
* `hD`: they agree at `mDead j`

The result is the equality of the two capabilities at `mid j`. -/
theorem gacBelow_mid_congr (s : Spec ι) {w₁ w₂ : Move sig (St ι) → ℝ} (g : St ι → Bool) (j : ι)
    (hG : w₁ (mGoal j) = w₂ (mGoal j)) (hD : w₁ (mDead j) = w₂ (mDead j)) :
    (world s).gacBelow w₁ pol g (fun _ => 0) (St.mid j) =
      (world s).gacBelow w₂ pol g (fun _ => 0) (St.mid j) := by
  rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s),
    EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
    EventGameForm.moveLawAt, FinDist.expect_reweight, FinDist.expect_reweight, expect_moveLaw_mid,
    expect_moveLaw_mid, hG, hD]
  have h1 : (mGoal j).dst = St.goal j := rfl
  have h2 : (mDead j).dst = St.dead j := rfl
  rw [h1, h2, gacBelow_leaf s w₁ g ⟨j, Or.inl rfl⟩, gacBelow_leaf s w₁ g ⟨j, Or.inr rfl⟩,
    gacBelow_leaf s w₂ g ⟨j, Or.inl rfl⟩, gacBelow_leaf s w₂ g ⟨j, Or.inr rfl⟩]

omit [DecidableEq ι] in
/-- **A factor on the weights of the moves from `root` scales the capability at `root`**: if
`w₁ = c w₂` on the moves from `root` and `w₁ = w₂` on the other moves, the goal-attainment
capability below the target at `root` with `w₁` is `c` times that with `w₂`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `w₁`, `w₂`: the two weights (implicit)
* `g`: the target
* `c`: the factor
* `hR`: `w₁ (mRoot j) = c * w₂ (mRoot j)` for every `j`
* `hG`: they agree at every `mGoal j`
* `hD`: they agree at every `mDead j`

The result is `(world s).gacBelow w₁ pol g (fun _ => 0) root = c *
(world s).gacBelow w₂ pol g (fun _ => 0) root`. -/
theorem gacBelow_root_scale (s : Spec ι) {w₁ w₂ : Move sig (St ι) → ℝ} (g : St ι → Bool) (c : ℝ)
    (hR : ∀ j, w₁ (mRoot j) = c * w₂ (mRoot j)) (hG : ∀ j, w₁ (mGoal j) = w₂ (mGoal j))
    (hD : ∀ j, w₁ (mDead j) = w₂ (mDead j)) :
    (world s).gacBelow w₁ pol g (fun _ => 0) St.root =
      c * (world s).gacBelow w₂ pol g (fun _ => 0) St.root := by
  rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s),
    EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
    EventGameForm.moveLawAt, FinDist.expect_reweight, FinDist.expect_reweight,
    expect_moveLaw_root, expect_moveLaw_root]
  have hT : (world s).isTerminal St.root = false := rfl
  simp only [hT, Bool.false_eq_true, ↓reduceIte, zero_add, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (mRoot j).dst = St.mid j := rfl
  rw [hR j, h1, gacBelow_mid_congr s g j (hG j) (hD j)]
  ring

/-- **The wait `l` at `root` scales the capability of `levelCEndGAC 1` at `root` by its discount
weight**, for a specification whose event at `root` has the duration 0 and a target without
`root`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `hd`: `s.d₀ = 0`
* `n`: the number of goals
* `tgt`: the targets
* `l`: the wait at `root`
* `j`: the goal
* `hr`: `tgt j` does not contain `root`

The result is that the capability in `sitW s n tgt l` is `WaitLaw.discount 1 (expFactor 1) l`
times that in `SMIPC01.sit s n tgt`. -/
theorem capv_sitW (s : Spec ι) (hd : s.d₀ = 0) (n : ℕ) (tgt : Fin n → St ι → Bool)
    (l : WaitLaw ℝ) (j : Fin n) (hr : tgt j St.root = false) :
    (sitW s n tgt l).capv (levelCEndGAC 1) Mv.human j St.root =
      WaitLaw.discount 1 (expFactor 1) l *
        (SMIPC01.sit s n tgt).capv (levelCEndGAC 1) Mv.human j St.root := by
  have hx : ¬ ∃ m, (worldW s l).IsMove m ∧ (worldW s l).wp m.e m.y = false ∧
      m.dst = St.root := by
    rintro ⟨m, -, hw, -⟩
    simp [worldW, world] at hw
  have hx' : ¬ ∃ m, (world s).IsMove m ∧ (world s).wp m.e m.y = false ∧ m.dst = St.root := by
    rintro ⟨m, -, hw, -⟩
    simp [world] at hw
  simp only [SemiMarkovSit.capv, levelCEndGAC, hx, hx', ↓reduceIte]
  show (world s).gac (levelCEndWeight 1 (worldW s l)) pol (tgt j) (fun _ => 0) St.root =
    _ * (world s).gac (levelCEndWeight 1 (world s)) pol (tgt j) (fun _ => 0) St.root
  rw [EventGameForm.gac, EventGameForm.gac]
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  refine gacBelow_root_scale s _ _ (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
  simp [levelCEndWeight, worldW, world, mRoot, levelCEnd_discount_fixed, Spec.time, hd,
    expFactor]

/-- `levelCEndGAC 1` lies in `[0, 1]` at the start states of the admissible timed situations, by
its axioms (`SMLeak.capv_mem_Icc_of_axioms`).

* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x`: the state
* `hA`: `σ` is admissible
* `hg`: `g` is a goal of the counted human `h`
* `hx`: `x` is a start state

The result is `σ.capv (levelCEndGAC 1) h g x ∈ [0, 1]`. -/
theorem capv_mem_levelCEnd (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X) (hA : σ.Adm)
    (hg : σ.IsGoal h g) (hx : σ.start x = true) :
    σ.capv (levelCEndGAC 1) h g x ∈ Set.Icc (0 : ℝ) 1 :=
  SMLeak.capv_mem_Icc_of_axioms (levelCEndGAC_axiomC1cSM 1) (levelCEndGAC_axiomC2aSM zero_le_one)
    (levelCEndGAC_axiomC3tSM one_pos) (levelCEndGAC_axiomC4tSMEnd zero_le_one)
    (levelCEndGAC_axiomC5aSMEnd zero_le_one) σ h g x hA hg hx

/-- **Every profile with entries that are not negative and a positive one is realised for
`levelCEndGAC 1` on the SemiMarkov domain**: with `W = 1 + Σ p`, the timed gadget
`SMIPC01.realise_sit` realises `p / W` at `root`, and the wait `cutLaw W` at `root` scales it by
`W` (`capv_sitW`).

* `I`: the individual power object
* `n`: the number of entries (implicit)
* `p`: the entries
* `hp`: they are not negative
* `hpos`: one is positive

The result is `∃ v, SMIPAt (levelCEndGAC 1) I (Finset.univ.val.map p) v`. -/
theorem realise_pos (I : IPObject ℝ) {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hpos : ∃ j, 0 < p j) : ∃ v, SMIPAt (levelCEndGAC 1) I (Finset.univ.val.map p) v := by
  obtain ⟨j₁, hj₁⟩ := hpos
  set W := 1 + ∑ j, p j with hWdef
  have hle : ∀ j, p j ≤ ∑ j, p j := fun j =>
    Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ j)
  have hW : 1 < W := by have := hle j₁; linarith
  have hW0 : 0 < W := by linarith
  have hp' : ∀ j, p j / W ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨div_nonneg (hp j) hW0.le, (div_le_one hW0).2 (by have := hle j; linarith)⟩
  obtain ⟨q, D, pos, hs, ⟨j₀, hj₀⟩, hcap⟩ :=
    SMIPC01.realise_sit levelCEndGAC_smGACForm capv_mem_levelCEnd (fun j => p j / W) hp'
      ⟨j₁, div_pos hj₁ hW0⟩
  refine ⟨_, sitW (SMIPC01.spec q D) n (SMIPC01.tgt pos) (cutLaw W), Mv.human, St.root,
    List.finRange n, SMIPC01.tgt pos, fun _ => 1, sitW_adm hs (cutLaw_wf hW) j₀ hj₀,
    List.mem_singleton.2 rfl, rfl, List.nodup_finRange n, rfl, ?_, rfl⟩
  have hcap' : ∀ j, (sitW (SMIPC01.spec q D) n (SMIPC01.tgt pos) (cutLaw W)).capv
      (levelCEndGAC 1) Mv.human j St.root = p j := by
    intro j
    rw [capv_sitW _ rfl _ _ _ j rfl, discount_cutLaw hW, hcap j]
    field_simp
  rw [Fin.univ_val_map, List.ofFn_eq_map]
  exact congrArg _ (List.map_congr_left fun j _ => hcap' j)

/-- **The scaled profiles of `levelCEndGAC 1` are realised on the SemiMarkov domain**, for every
individual power object: the entries of a realised profile are not negative
(`levelCEnd_capv_nonneg`); if all are 0 the scaled profile is the profile, otherwise it has a
positive entry and `realise_pos` realises it.

* `I`: the individual power object

The result is `ScaledRealisedSM (levelCEndGAC 1) I`. -/
theorem scaledRealisedSM_levelCEndGAC (I : IPObject ℝ) :
    ScaledRealisedSM (levelCEndGAC 1) I := by
  rintro m v γ ⟨σ, h, x, goals, tg, vol, hA, hh, hgoals, hnd, hx, hm, hv⟩ hγ0 -
  have hnn : ∀ g ∈ goals, 0 ≤ σ.capv (levelCEndGAC 1) h g x := fun g hg =>
    levelCEnd_capv_nonneg zero_le_one hA ⟨hh, by rw [hgoals]; exact hg⟩ hx
  by_cases hz : ∀ g ∈ goals, σ.capv (levelCEndGAC 1) h g x = 0
  · refine ⟨v, σ, h, x, goals, tg, vol, hA, hh, hgoals, hnd, hx, ?_, hv⟩
    rw [← hm, Multiset.map_coe, List.map_map]
    exact congrArg _ (List.map_congr_left fun g hg => by simp [hz g hg])
  · push Not at hz
    obtain ⟨g₀, hg₀, hne⟩ := hz
    obtain ⟨j₀, hj₀⟩ := List.mem_iff_get.1 hg₀
    set F : σ.Γ → ℝ := fun g => γ * σ.capv (levelCEndGAC 1) h g x with hF
    obtain ⟨w, hw⟩ := realise_pos I (fun j => F (goals.get j))
      (fun j => mul_nonneg hγ0.le (hnn _ (List.get_mem _ _)))
      ⟨j₀, by
        rw [hj₀]
        exact mul_pos hγ0 (lt_of_le_of_ne (hnn g₀ hg₀) (Ne.symm hne))⟩
    refine ⟨w, ?_⟩
    have he : m.map (fun a => γ * a) = Finset.univ.val.map fun j => F (goals.get j) := by
      rw [← hm, Multiset.map_coe, List.map_map, Fin.univ_val_map]
      congr 1
      rw [show (fun j => F (goals.get j)) = F ∘ goals.get from rfl, ← List.map_ofFn,
        List.ofFn_get]
      rfl
    rw [he]
    exact hw

/-- **The zero power fails (I5a) on the SemiMarkov domain** for `levelCEndGAC 1`: the profiles
`{1/4, 1/2}` and `{1/4 − 1/8, 1/2 + 1/8}` are realised (`realise_pos`), both with the power 0.

It has no parameters; the result is `¬ AxiomI5aSM (levelCEndGAC 1) SMLeak.zeroI`. -/
theorem not_axiomI5aSM_zeroI : ¬ AxiomI5aSM (levelCEndGAC 1) SMLeak.zeroI := by
  intro hI5
  obtain ⟨v₁, hv₁⟩ := realise_pos SMLeak.zeroI ![(1 / 4 : ℝ), 1 / 2]
    (fun j => by fin_cases j <;> norm_num) ⟨0, by norm_num⟩
  obtain ⟨v₂, hv₂⟩ := realise_pos SMLeak.zeroI ![(1 / 4 : ℝ) - 1 / 8, 1 / 2 + 1 / 8]
    (fun j => by fin_cases j <;> norm_num) ⟨0, by norm_num⟩
  have e : ∀ x y : ℝ, Finset.univ.val.map ![x, y] = x ::ₘ y ::ₘ 0 := fun x y => by
    rw [Fin.univ_val_map]
    simp [List.ofFn_succ]
    rfl
  rw [e] at hv₁ hv₂
  have hlt := hI5 0 (1 / 4) (1 / 2) (1 / 8) v₁ v₂ (by norm_num) (by norm_num) hv₁ hv₂
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hv₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hv₂
  exact lt_irrefl _ hlt

end SMScaled

end SafeAgents
