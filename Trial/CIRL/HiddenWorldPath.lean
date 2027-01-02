import Trial.CIRL.HiddenWorldOptimal
import Trial.Mind.InferenceRule
import SafeAgents.CIRL.Utility

/-!
# Path-law values of optimal hidden-belief rules

This module connects `HiddenWorldOptimal.optV` to the library path law.  The unit-discount utility
meaning `fixedUtilMeaning` makes `Mind.fixedValue` an expected sum along complete plays.  For the
own-action Bayes update, `optV_eq_fixedPathValue` identifies the optimal recursive value with the
path value of its own induced procedure.  Under the non-negativity hypotheses of
`sophFixed_le_optV`, `isGreatest_optV_fixedPathValue` then gives the attained optimum among all
fixed menu-legal belief procedures.  Arbitrary history-dependent policies are not in this comparison
class.
-/

namespace SafeAgents.CIRL.HiddenWorldPath

open SafeAgents
open SafeAgents.CIRL.HiddenWorldOptimal

variable {S : GameSig} {X K D Ω : Type}

/-- The unit-discount, unit-continuation utility meaning whose rewards are the own-move costs used
by `Mind.fixedValue`.  Terminal final value is zero. -/
def fixedUtilMeaning [Semiring K] (G : EventGameForm S X K D) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → K) :
    UtilMeaning S (X × FinDist K X) K D where
  reward := Mind.efeMoveCost G r cost
  factor := fun _ => 1
  final := fun _ => 0
  disc := fun _ => 1

/-- The expected own-move cost along the complete path law of a fixed belief procedure. -/
noncomputable def fixedPathValue [Semiring K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω) (U : Mind.UpdateRule S X K D Ω)
    (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → K)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A) (z : X × FinDist K X) : K :=
  ((Mind.withMind G see (U G σ see)).pathLawFrom (Mind.mindPolicy G r pol σ) z).expect
    (histSum (Mind.withMind G see (U G σ see)) (fixedUtilMeaning G r cost) z)

/-- `Mind.fixedValue` is the utility value for `fixedUtilMeaning`. -/
theorem fixedValue_eq_utilValue [Semiring K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω) (U : Mind.UpdateRule S X K D Ω)
    (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → K)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A) (z : X × FinDist K X) :
    Mind.fixedValue G σ see U r cost pol z =
      utilValue (Mind.withMind G see (U G σ see)) (fixedUtilMeaning G r cost)
        (Mind.mindPolicy G r pol σ) z := by
  rfl

/-- A fixed belief procedure's linear value is its expected own-move cost under the complete path
law, for every start state and memory. -/
theorem fixedValue_eq_pathLaw [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω)
    (U : Mind.UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → K)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hpol : ∀ b, Profile.IsPolicy (pol b)) (z : X × FinDist K X) :
    Mind.fixedValue G σ see U r cost pol z = fixedPathValue G σ see U r cost pol z := by
  rw [fixedValue_eq_utilValue]
  exact utilValue_eq_pathLaw _ (Mind.withMind_wf G see _ hG) _ _
    (Mind.mindPolicy_isPolicyAtDraws G see _ r pol σ hpol hσ) z

/-- The pure argmax rule is a menu-legal profile for every assignment of action values. -/
theorem optRule_isPolicy [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (b : FinDist K X) (q : S.E → S.B → S.A → K) :
    Profile.IsPolicy (fun e β => optRule (S := S) b e β (q e β)) := by
  constructor
  · intro e β a ha
    exact (optRule_menuPolicy b e β (q e β)).1 a ha
  · intro e β hmenu
    exact (optRule_menuPolicy b e β (q e β)).2 hmenu

/-- Two action-value assignments agreeing on a menu give the same pure argmax law. -/
theorem maxAction_congr [Zero K] [One K] [LinearOrder K] {A : Type}
    (q q' : A → K) (l : List A) (h : ∀ a ∈ l, q a = q' a) :
    maxAction q l = maxAction q' l := by
  classical
  unfold maxAction
  have hp : (fun a => a ∈ l ∧ ∀ b ∈ l, q b ≤ q a) =
      (fun a => a ∈ l ∧ ∀ b ∈ l, q' b ≤ q' a) := by
    funext a
    apply propext
    constructor
    · rintro ⟨ha, hmax⟩
      refine ⟨ha, fun b hb => ?_⟩
      rw [← h a ha, ← h b hb]
      exact hmax b hb
    · rintro ⟨ha, hmax⟩
      refine ⟨ha, fun b hb => ?_⟩
      rw [h a ha, h b hb]
      exact hmax b hb
  simp only [hp]

/-- The argmax rule reads action values on the current menu only. -/
theorem optRule_readsMenu [Field K] [LinearOrder K] :
    Mind.ReadsMenu (optRule (S := S) (X := X) (K := K)) := by
  intro b e β q q' h
  exact maxAction_congr q q' (S.menu e β) h

/-- The fixed procedure induced by the argmax rule at action-value horizon `n`. -/
noncomputable def optProcedure [Field K] [LinearOrder K] [DecidableEq Ω]
    (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω) (r : S.M)
    (dec : Ω → Option (S.Label × S.A)) (cost : FinDist K X → S.E → S.B → S.A → K)
    (n : ℕ) : FinDist K X → S.E → S.B → FinDist K S.A :=
  Mind.sophPol G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost
    (optRule (S := S)) n

/-- The procedure induced by the argmax rule is menu-legal at every belief. -/
theorem optProcedure_isPolicy [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq Ω]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω)
    (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (cost : FinDist K X → S.E → S.B → S.A → K) (n : ℕ) (b : FinDist K X) :
    Profile.IsPolicy (optProcedure G σ see r dec cost n b) := by
  exact optRule_isPolicy b _

/-- The optimal recursive value is the linear value of its own induced fixed procedure, from the
point-mass start and at every horizon at least the start rank. -/
theorem optV_eq_fixedValue [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Mind.Sensor S X Ω) (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (cost : FinDist K X → S.E → S.B → S.A → K)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hsee : Mind.SeesOwnPlay G r see dec)
    (x₀ : X) (n : ℕ) (hn : G.rank x₀ ≤ n) :
    Mind.fixedValue G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost
        (optProcedure G σ see r dec cost n) (x₀, FinDist.pure x₀) =
      optV G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost n (FinDist.pure x₀) := by
  exact Mind.sophV_eq_linear_bayes G σ see r dec cost (optRule (S := S)) hG hσ
    (fun b q => optRule_isPolicy b q) optRule_readsMenu hsee x₀ n n hn (Nat.le_succ n)

/-- The optimal recursive value is the complete-path expected own-move cost of its own induced
procedure.  This is a path-law identity, not merely an inequality between recursive scores. -/
theorem optV_eq_fixedPathValue [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Mind.Sensor S X Ω) (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (cost : FinDist K X → S.E → S.B → S.A → K)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hsee : Mind.SeesOwnPlay G r see dec)
    (x₀ : X) (n : ℕ) (hn : G.rank x₀ ≤ n) :
    optV G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost n (FinDist.pure x₀) =
      fixedPathValue G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost
        (optProcedure G σ see r dec cost n) (x₀, FinDist.pure x₀) := by
  refine (optV_eq_fixedValue G σ see r dec cost hG hσ hsee x₀ n hn).symm.trans ?_
  exact fixedValue_eq_pathLaw G σ see _ r cost _ hG hσ
    (optProcedure_isPolicy G σ see r dec cost n) _

/-- Non-negative draw, action and landing laws make every one-move law non-negative. -/
theorem moveLaw_nonNeg_of_laws [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (hpre : ∀ x, (G.pre x).NonNeg) (hland : ∀ e y a, (G.land e y a).NonNeg)
    (hσ : ∀ e y, (σ e y).NonNeg) (x : X) : (G.moveLaw σ x).NonNeg := by
  unfold EventGameForm.moveLaw
  exact Mind.FD.nonNeg_bind (hpre x) fun p =>
    Mind.FD.nonNeg_bind (hσ p.1 p.2) fun a => Mind.FD.nonNeg_map _ (hland p.1 p.2 a)

/-- Replacing one mover by a point mass preserves non-negativity of a state policy. -/
theorem update_pure_nonNeg [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (σ : StatePolicy S X K) (hσ : ∀ e y, (σ e y).NonNeg) (r : S.M) (a : S.A)
    (e : S.E) (y : X) : ((σ.update r fun _ _ => FinDist.pure a) e y).NonNeg := by
  by_cases he : S.owner e = r
  · simp only [StatePolicy.update, he, ↓reduceIte]
    exact (FinDist.isProb_pure a).1
  · simp only [StatePolicy.update, he, ↓reduceIte]
    exact hσ e y

/-- Own-action Bayes updating preserves non-negativity whenever the draw, action and landing laws
are non-negative.  No well-formedness or sensor hypothesis is needed for this algebraic fact. -/
theorem ownInput_bayes_nonNeg [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq Ω]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω)
    (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (hpre : ∀ x, (G.pre x).NonNeg) (hland : ∀ e y a, (G.land e y a).NonNeg)
    (hσ : ∀ e y, (σ e y).NonNeg) (b : FinDist K X) (ω : Ω) (hb : b.NonNeg) :
    ((Mind.UpdateRule.ownInput r dec Mind.bayes) G σ see b ω).NonNeg := by
  rw [Mind.ownInput_bayes]
  apply normalise_nonNeg
  unfold Mind.bayesStepFree
  rcases dec ω with _ | ⟨l, a⟩
  · exact Mind.bayesStep_nonNeg G σ see
      (moveLaw_nonNeg_of_laws G σ hpre hland hσ) hb ω
  · exact Mind.bayesStep_nonNeg G (σ.update r fun _ _ => FinDist.pure a) see
      (moveLaw_nonNeg_of_laws G _ hpre hland (update_pure_nonNeg σ hσ r a)) hb ω

/-- Every fixed legal belief procedure has complete-path value at most `optV`, under the
non-negativity hypotheses of `sophFixed_le_optV` and the own-action Bayes linear-value bridge. -/
theorem fixedPathValue_le_optV [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Mind.Sensor S X Ω) (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (cost : FinDist K X → S.E → S.B → S.A → K)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hsee : Mind.SeesOwnPlay G r see dec)
    (hpre : ∀ x, (G.pre x).NonNeg) (hland : ∀ e y a, (G.land e y a).NonNeg)
    (hσ0 : ∀ e y, (σ e y).NonNeg)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A)
    (hpol : ∀ b, Profile.IsPolicy (pol b)) (x₀ : X) (n : ℕ) (hn : G.rank x₀ ≤ n) :
    fixedPathValue G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost pol
        (x₀, FinDist.pure x₀) ≤
      optV G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost n (FinDist.pure x₀) := by
  calc
    fixedPathValue G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost pol
        (x₀, FinDist.pure x₀) =
        Mind.fixedValue G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost pol
          (x₀, FinDist.pure x₀) :=
      (fixedValue_eq_pathLaw G σ see _ r cost pol hG hσ hpol _).symm
    _ = Mind.sophFixed G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost pol n
        (FinDist.pure x₀) :=
      Mind.sophFixed_eq_linear_bayes G σ see r dec cost pol hG hσ hpol hsee x₀ n hn
    _ ≤ optV G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost n
        (FinDist.pure x₀) :=
      sophFixed_le_optV G σ see _ r cost hpre hland hσ0
        (ownInput_bayes_nonNeg G σ see r dec hpre hland hσ0) pol hpol n _
        (FinDist.isProb_pure x₀).1

/-- `optV` is the attained greatest complete-path value among all fixed menu-legal belief
procedures.  This comparison class does not include arbitrary history-dependent policies. -/
theorem isGreatest_optV_fixedPathValue [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [WaitWF D] [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Mind.Sensor S X Ω) (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (cost : FinDist K X → S.E → S.B → S.A → K)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hsee : Mind.SeesOwnPlay G r see dec)
    (hpre : ∀ x, (G.pre x).NonNeg) (hland : ∀ e y a, (G.land e y a).NonNeg)
    (hσ0 : ∀ e y, (σ e y).NonNeg)
    (x₀ : X) (n : ℕ) (hn : G.rank x₀ ≤ n) :
    IsGreatest {v | ∃ pol : FinDist K X → S.E → S.B → FinDist K S.A,
      (∀ b, Profile.IsPolicy (pol b)) ∧
        v = fixedPathValue G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost pol
          (x₀, FinDist.pure x₀)}
      (optV G σ see (Mind.UpdateRule.ownInput r dec Mind.bayes) r cost n (FinDist.pure x₀)) := by
  constructor
  · refine ⟨optProcedure G σ see r dec cost n,
      optProcedure_isPolicy G σ see r dec cost n, ?_⟩
    exact optV_eq_fixedPathValue G σ see r dec cost hG hσ hsee x₀ n hn
  · rintro v ⟨pol, hpol, rfl⟩
    exact fixedPathValue_le_optV G σ see r dec cost hG hσ hsee hpre hland hσ0 pol hpol x₀ n hn

end SafeAgents.CIRL.HiddenWorldPath
