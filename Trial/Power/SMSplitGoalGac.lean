import Trial.Power.SMSplitGoalCover

/-!
# Trial: the weak coverage of the split with the record

The capability of a reach goal in the split world, with the target false at the new states, is
that of the original world at the old states (`split_gacBelow_old`, by induction on the rank
with `EventGameForm.gacBelow_eq`).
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

end SMSplitGoal

end SafeAgents
