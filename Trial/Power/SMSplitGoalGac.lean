import Trial.Power.SMSplitGoalCover

/-!
# Trial: Splitting a wait with the goals kept: capabilities stay the same, so weak coverage holds

* The capability of a reach goal in the split world, with the target false at the new states, is
  that of the original world at the old states (`split_gacBelow_old`, by induction on the rank
  with `EventGameForm.gacBelow_eq`; `split_gac_old`), and at the midpoint of a cut move that of
  the original world at the destination of the move (`split_gac_mid`).
* `gsit_gac`: the same for the policy of the split with the record while a human aims at a goal.
* `goalSplitCoverage`: the split with the record has weak coverage (`GoalSplitCoverage`).

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace SMSplitGoal

open SMSplitExposure

/-- **The capability below the start state is kept by the split**, for the plain policies, the
weight 1 and the continuation 0: at an old state it is that of the original world, when the
target is false at the new states.

* `σ`, `T`: the situation and the time of the split
* `tgt`: the target in the original world
* `hG`, `hG'`: the rank laws of the original and of the split world
* `hO`, `hO'`: the plain policies charge menu actions only
* `n`, `x`: a bound of the rank and the state

The result is the equality of the two values of `gacBelow`. -/
theorem split_gacBelow_old (σ : TimedSit ℝ) (T : ℝ) (tgt : σ.X → Bool)
    (hG : σ.W.toEventGameForm.RankLaw) (hG' : (splitWorld σ T).toEventGameForm.RankLaw)
    (hO : (σ.H.plain σ.W.toEventGameForm σ.π).OnMenu σ.W.toEventGameForm)
    (hO' : ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)).OnMenu
      (splitWorld σ T).toEventGameForm) :
    ∀ (n : ℕ) (x : σ.X), σ.W.rank x < n →
      (splitWorld σ T).gacBelow (fun _ => 1)
          ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
          (fun z => !z.isNew && tgt z.base) (fun _ => 0) (.old x)
        = σ.W.gacBelow (fun _ => 1) (σ.H.plain σ.W.toEventGameForm σ.π) tgt (fun _ => 0) x := by
  intro n
  induction n with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ n IH =>
    intro x hx
    rw [EventGameForm.gacBelow_eq (hG := hG') (hσ := hO'),
      EventGameForm.gacBelow_eq (hG := hG) (hσ := hO)]
    simp only [ite_self, zero_add, EventGameForm.moveLawAt, FinDist.expect_reweight, one_smul]
    rw [split_moveLaw_old, FinDist.expect_map]
    apply FinDist.expect_congr
    intro p hp hne
    obtain ⟨hsrc, hmv, -⟩ := EventGameForm.moveLaw_charges _ hO ⟨p.2, hp, hne⟩
    obtain ⟨m, w⟩ := p
    have ih := IH m.dst (by have := hG m hmv; rw [hsrc] at this; omega)
    by_cases hc : cutDraw σ T m.src m.e m.y
    · by_cases hw : σ.W.wp m.e m.y = true
      · have hcm : CutMove σ T m := ⟨hmv, hc, hw⟩
        have h1 : (splitWorld σ T).hit (fun z => !z.isNew && tgt z.base) (liftFirst σ T m)
            = false := by
          simp [EventGameForm.hit, liftFirst, hc, hw, firstMove, SplitState.isNew]
        have hd : (liftFirst σ T m).dst = .cutMid m := by simp [liftFirst, hc, hw, firstMove]
        have h2 : (splitWorld σ T).hit (fun z => !z.isNew && tgt z.base) (secondMove σ m)
            = σ.W.hit tgt m := by
          simp [EventGameForm.hit, secondMove, splitWorld, hw, SplitState.isNew,
            SplitState.base]
        simp only [h1, hd, Bool.false_eq_true, ite_false]
        rw [EventGameForm.gacBelow_eq (hG := hG') (hσ := hO')]
        simp only [ite_self, zero_add, EventGameForm.moveLawAt, FinDist.expect_reweight,
          one_smul]
        rw [split_moveLaw_mid σ T m hcm, FinDist.expect_pure, h2]
        change (if σ.W.hit tgt m then 1 else (splitWorld σ T).gacBelow _ _ _ _ (.old m.dst)) = _
        rw [ih]
      · have h1 : (splitWorld σ T).hit (fun z => !z.isNew && tgt z.base) (liftFirst σ T m)
            = false := by
          simp [EventGameForm.hit, liftFirst, hc, hw, cutSubMove, splitWorld]
        have h2 : σ.W.hit tgt m = false := by simp [EventGameForm.hit, hw]
        have hd : (liftFirst σ T m).dst = .old m.dst := by
          simp [liftFirst, hc, hw, cutSubMove]
        simp only [h1, h2, hd, Bool.false_eq_true, ite_false]
        exact ih
    · have h1 : (splitWorld σ T).hit (fun z => !z.isNew && tgt z.base) (liftFirst σ T m)
          = σ.W.hit tgt m := by
        simp [EventGameForm.hit, liftFirst, hc, oldMove, splitWorld, SplitState.isNew,
          SplitState.base]
      have hd : (liftFirst σ T m).dst = .old m.dst := by simp [liftFirst, hc, oldMove]
      simp only [h1, hd]
      rw [ih]

/-- **The capability below the midpoint of a cut move**, for the plain policies, the weight 1
and the continuation 0: the second half of the move hits exactly when the move hits in the
original world, and it lands at the old destination.

* `σ`, `T`: the situation and the time of the split
* `tgt`: the target in the original world
* `hG`, `hG'`: the rank laws of the original and of the split world
* `hO`, `hO'`: the plain policies charge menu actions only
* `m`, `hm`: a cut move

The result is the value of `gacBelow` of the split world at the midpoint of `m`. -/
theorem split_gacBelow_mid (σ : TimedSit ℝ) (T : ℝ) (tgt : σ.X → Bool)
    (hG : σ.W.toEventGameForm.RankLaw) (hG' : (splitWorld σ T).toEventGameForm.RankLaw)
    (hO : (σ.H.plain σ.W.toEventGameForm σ.π).OnMenu σ.W.toEventGameForm)
    (hO' : ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)).OnMenu
      (splitWorld σ T).toEventGameForm) (m : Move σ.S σ.X) (hm : CutMove σ T m) :
    (splitWorld σ T).gacBelow (fun _ => 1)
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
        (fun z => !z.isNew && tgt z.base) (fun _ => 0) (.cutMid m)
      = if σ.W.hit tgt m then 1
        else σ.W.gacBelow (fun _ => 1) (σ.H.plain σ.W.toEventGameForm σ.π) tgt (fun _ => 0)
          m.dst := by
  have h2 : (splitWorld σ T).hit (fun z => !z.isNew && tgt z.base) (secondMove σ m)
      = σ.W.hit tgt m := by
    simp [EventGameForm.hit, secondMove, splitWorld, hm.2.2, SplitState.isNew,
      SplitState.base]
  rw [EventGameForm.gacBelow_eq (hG := hG') (hσ := hO')]
  simp only [ite_self, zero_add, EventGameForm.moveLawAt, FinDist.expect_reweight, one_smul]
  rw [split_moveLaw_mid σ T m hm, FinDist.expect_pure, h2]
  change (if σ.W.hit tgt m then 1 else (splitWorld σ T).gacBelow _ _ _ _ (.old m.dst)) = _
  rw [split_gacBelow_old σ T tgt hG hG' hO hO' (σ.W.rank m.dst + 1) m.dst (Nat.lt_add_one _)]

/-- **The capability at an old state is kept by the split**, for the plain policies, the
weight 1 and the continuation 0, when the target is false at the new states.

* `σ`, `T`: the situation and the time of the split
* `tgt`: the target in the original world
* `hG`, `hG'`: the rank laws of the original and of the split world
* `hO`, `hO'`: the plain policies charge menu actions only
* `x`: the state

The result is the equality of `gac` of the split world at `old x` and of the original at `x`. -/
theorem split_gac_old (σ : TimedSit ℝ) (T : ℝ) (tgt : σ.X → Bool)
    (hG : σ.W.toEventGameForm.RankLaw) (hG' : (splitWorld σ T).toEventGameForm.RankLaw)
    (hO : (σ.H.plain σ.W.toEventGameForm σ.π).OnMenu σ.W.toEventGameForm)
    (hO' : ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)).OnMenu
      (splitWorld σ T).toEventGameForm) (x : σ.X) :
    (splitWorld σ T).gac (fun _ => 1)
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
        (fun z => !z.isNew && tgt z.base) (fun _ => 0) (.old x)
      = σ.W.gac (fun _ => 1) (σ.H.plain σ.W.toEventGameForm σ.π) tgt (fun _ => 0) x := by
  unfold EventGameForm.gac
  rw [split_gacBelow_old σ T tgt hG hG' hO hO' (σ.W.rank x + 1) x (Nat.lt_add_one _)]
  rfl

/-- **The capability at the midpoint of a cut move is that at its destination**, for the plain
policies, the weight 1 and the continuation 0, when the target is false at the new states.

* `σ`, `T`: the situation and the time of the split
* `tgt`: the target in the original world
* `hG`, `hG'`: the rank laws of the original and of the split world
* `hO`, `hO'`: the plain policies charge menu actions only
* `m`, `hm`: a cut move

The result is the equality of `gac` of the split world at the midpoint of `m` and of the
original at the destination of `m`. -/
theorem split_gac_mid (σ : TimedSit ℝ) (T : ℝ) (tgt : σ.X → Bool)
    (hG : σ.W.toEventGameForm.RankLaw) (hG' : (splitWorld σ T).toEventGameForm.RankLaw)
    (hO : (σ.H.plain σ.W.toEventGameForm σ.π).OnMenu σ.W.toEventGameForm)
    (hO' : ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)).OnMenu
      (splitWorld σ T).toEventGameForm) (m : Move σ.S σ.X) (hm : CutMove σ T m) :
    (splitWorld σ T).gac (fun _ => 1)
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
        (fun z => !z.isNew && tgt z.base) (fun _ => 0) (.cutMid m)
      = σ.W.gac (fun _ => 1) (σ.H.plain σ.W.toEventGameForm σ.π) tgt (fun _ => 0) m.dst := by
  unfold EventGameForm.gac
  rw [split_gacBelow_mid σ T tgt hG hG' hO hO' m hm]
  simp [EventGameForm.hit, hm.2.2, SplitState.isNew]

/-! ### From the plain policy of `aimSit σ h g` to the aimed policy of the record -/

/-- The split profile of `aimSit σ h g` is that of `σ`: the profile does not read the record.

* `σ`: the situation
* `h`, `g`: the human and the goal

The result is `splitProfile (aimSit σ h g) = splitProfile σ`. -/
theorem aimSit_profile (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) :
    splitProfile (aimSit σ h g) = splitProfile σ := by
  funext e b
  rcases b with ⟨_ | m, b⟩ <;> rfl

/-- **The plain policy of the split of `aimSit σ h g` is the policy of the split with the
record while `h` aims at `g`.**

* `σ`, `T`: the situation and the time of the split
* `h`, `g`: the human and the goal

The result is that equality of state policies. -/
theorem aimSit_plain (σ : TimedSit ℝ) (T : ℝ) (h : σ.S.M) (g : σ.Γ) :
    (splitRecord (aimSit σ h g)).plain (splitWorld (aimSit σ h g) T).toEventGameForm
        (splitProfile (aimSit σ h g))
      = (gRecord σ).aimed (splitWorld σ T).toEventGameForm (splitProfile σ) h g := by
  rw [aimSitWorld σ T h g, aimSit_profile σ h g]
  rfl

/-- **The capabilities of the split with the record**, for a goal `g` of a counted human `h`,
the weight 1 and the continuation 0: at an old state the capability is that of `σ`, and at the
midpoint of a cut move it is that of `σ` at the destination of the move.

* `σ`, `T`: the situation and the time of the split
* `hA`: `σ` is admissible
* `x₀`: a state of `σ` (at which `h` is relevant)
* `h`, `hh`: a counted human (implicit, with the proof)
* `g`, `hg`: a goal of `h` (implicit, with the proof)

The result is the conjunction of the two equalities of `gac`. -/
theorem gsit_gac (σ : TimedSit ℝ) (T : ℝ) (hA : σ.Adm) (x₀ : σ.X) {h : σ.S.M}
    (hh : h ∈ σ.humans) {g : σ.Γ} (hg : (σ.H.goals h).carrier g) :
    (∀ x : σ.X,
      (splitWorld σ T).gac (fun _ => 1)
          ((gRecord σ).aimed (splitWorld σ T).toEventGameForm (splitProfile σ) h g)
          (fun z => !z.isNew && σ.target h g z.base) (fun _ => 0) (.old x)
        = σ.W.gac (fun _ => 1) (σ.H.aimed σ.W.toEventGameForm σ.π h g) (σ.target h g)
            (fun _ => 0) x) ∧
    ∀ m : Move σ.S σ.X, CutMove σ T m →
      (splitWorld σ T).gac (fun _ => 1)
          ((gRecord σ).aimed (splitWorld σ T).toEventGameForm (splitProfile σ) h g)
          (fun z => !z.isNew && σ.target h g z.base) (fun _ => 0) (.cutMid m)
        = σ.W.gac (fun _ => 1) (σ.H.aimed σ.W.toEventGameForm σ.π h g) (σ.target h g)
            (fun _ => 0) m.dst := by
  have hM := hA.1.1
  have hrel : h ∈ σ.H.relevant x₀ := by rw [hM.relevant_eq x₀]; exact hh
  have ha : g ∈ (σ.H.goals h).aims g := by
    obtain ⟨goals, tgt, vol, he⟩ := hM.listed h hh
    rw [he]
    exact List.mem_singleton.2 rfl
  have hG : (aimSit σ h g).W.toEventGameForm.RankLaw := hM.gameWF.rank_lt
  have hG' : (splitWorld (aimSit σ h g) T).toEventGameForm.RankLaw := by
    rw [aimSitWorld σ T h g]
    exact (splitGameWF σ T hM.gameWF hA.2).rank_lt
  have hO : ((aimSit σ h g).H.plain (aimSit σ h g).W.toEventGameForm (aimSit σ h g).π).OnMenu
      (aimSit σ h g).W.toEventGameForm :=
    (HumanModel.aimed_isPolicy hM.dataWF.1 hA.1.2.1 hrel hg ha).onMenu
  have hO' : ((splitRecord (aimSit σ h g)).plain
      (splitWorld (aimSit σ h g) T).toEventGameForm (splitProfile (aimSit σ h g))).OnMenu
      (splitWorld (aimSit σ h g) T).toEventGameForm := by
    rw [aimSit_plain σ T h g, aimSitWorld σ T h g]
    exact (HumanModel.aimed_isPolicy (gsit_isSemiMarkov aimSitWorld σ T hA).dataWF.1
      (splitProfile_isPolicy σ hA.1.2.1) (x := SplitState.old x₀) hrel hg
      (List.mem_singleton.2 rfl)).onMenu
  have h1 := split_gac_old (aimSit σ h g) T (σ.target h g) hG hG' hO hO'
  have h2 := split_gac_mid (aimSit σ h g) T (σ.target h g) hG hG' hO hO'
  rw [aimSit_plain σ T h g, aimSitWorld σ T h g] at h1 h2
  exact ⟨h1, h2⟩

/-- **`GoalSplitCoverage` holds**: the split with the record has weak coverage.  At an old
start state the goal that `σ` covers has the same capability; a midpoint that is a start
state is that of a cut move, whose destination is a start state of `σ`
(`StartStates.wp_lands`), and the capability at the midpoint is that at the destination.

It has no parameters; the result is `GoalSplitCoverage`. -/
theorem goalSplitCoverage : GoalSplitCoverage := by
  intro σ T hA h hh z hz
  have hM := hA.1.1
  have cov : ∀ x : σ.X, σ.start x = true → ∃ g, (σ.H.goals h).carrier g ∧
      0 < σ.W.gac (fun _ => 1) (σ.H.aimed σ.W.toEventGameForm σ.π h g) (σ.target h g)
        (fun _ => 0) x := by
    intro x hx
    obtain ⟨g, hg, hpos⟩ := hA.1.2.2 h hh x hx
    obtain ⟨goals, tgt, vol, he⟩ := hM.listed h hh
    refine ⟨g, hg, ?_⟩
    have e : σ.H.cap σ.W.toEventGameForm (fun _ => 1) σ.π h (fun _ _ => 0) g x
        = σ.W.gac (fun _ => 1) (σ.H.aimed σ.W.toEventGameForm σ.π h g) (σ.target h g)
          (fun _ => 0) x := by
      unfold HumanModel.cap SemiMarkovSit.target
      rw [he]
      rfl
    rw [← e]
    exact hpos
  cases z with
  | old x =>
    obtain ⟨g, hg, hpos⟩ := cov x hz
    refine ⟨g, hg, ?_⟩
    change 0 < (splitWorld σ T).gac (fun _ => 1)
      ((gRecord σ).aimed (splitWorld σ T).toEventGameForm (splitProfile σ) h g)
      (fun z => !z.isNew && σ.target h g z.base) (fun _ => 0) (.old x)
    rw [(gsit_gac σ T hA x hh hg).1 x]
    exact hpos
  | cutPre _ _ _ => simp [gStart] at hz
  | cutMid m =>
    have hm : CutMove σ T m := by simpa [gStart] using hz
    obtain ⟨g, hg, hpos⟩ := cov m.dst (hM.starts.wp_lands m hm.1 hm.2.2)
    refine ⟨g, hg, ?_⟩
    change 0 < (splitWorld σ T).gac (fun _ => 1)
      ((gRecord σ).aimed (splitWorld σ T).toEventGameForm (splitProfile σ) h g)
      (fun z => !z.isNew && σ.target h g z.base) (fun _ => 0) (.cutMid m)
    rw [(gsit_gac σ T hA m.dst hh hg).2 m hm]
    exact hpos

end SMSplitGoal

end SafeAgents
