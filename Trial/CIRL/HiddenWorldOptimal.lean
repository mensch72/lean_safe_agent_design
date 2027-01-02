import SafeAgents.Mind.Inference
import SafeAgents.Steer.SequentialAux

/-!
# Optimal finite-horizon rules on hidden-state beliefs

The existing `Mind.sophV` recursion evaluates a rule on a belief over the hidden state.  This
module optimises that recursion over each finite action menu.  The main theorem, `isGreatest_optV`,
says that the argmax rule attains the greatest value among all legal belief-based rules, for every
horizon and every non-negative initial belief.  Fixed procedures are covered by
`sophFixed_le_optV`.

The hypotheses are deliberately algebraic: draw, action and landing laws are non-negative, and the
belief update preserves non-negativity.  No rank, measurability, infinite-horizon convergence, or
sufficiency of the belief for arbitrary history-dependent policies is assumed.
-/

namespace SafeAgents.CIRL.HiddenWorldOptimal

open SafeAgents

variable {S : GameSig} {X K D Ω : Type}

/-! ### Menu maxima and legal one-label laws -/

/-- A law is legal at one label when it charges only menu actions and is a probability whenever
the menu is nonempty. -/
def MenuPolicy {K A : Type} [Semiring K] [PartialOrder K] (d : FinDist K A) (l : List A) : Prop :=
  (∀ a, d.Charges a → a ∈ l) ∧ (l ≠ [] → d.IsProb)

/-- The largest value on a list, with `d` as the value on the empty list. -/
def menuMax {K A : Type} [LinearOrder K] (q : A → K) (d : K) (l : List A) : K :=
  Steerability.maxD d (l.map q)

/-- On a nonempty list, `menuMax` bounds every value and is attained. -/
theorem menuMax_spec {K A : Type} [LinearOrder K] (q : A → K) (d : K) {l : List A}
    (hl : l ≠ []) :
    (∀ a ∈ l, q a ≤ menuMax q d l) ∧ ∃ a ∈ l, menuMax q d l = q a := by
  constructor
  · intro a ha
    exact Steerability.le_maxD_of_mem d (l.map q) (List.mem_map_of_mem ha)
  · have hm : menuMax q d l ∈ l.map q :=
      Steerability.maxD_mem d (l.map q) (by simpa using hl)
    obtain ⟨a, ha, heq⟩ := List.mem_map.1 hm
    exact ⟨a, ha, heq.symm⟩

/-- A pure argmax action on a list, and zero when no argmax exists (in particular on the empty
list). -/
noncomputable def maxAction {K A : Type} [Zero K] [One K] [LinearOrder K]
    (q : A → K) (l : List A) : FinDist K A :=
  if h : ∃ a ∈ l, ∀ b ∈ l, q b ≤ q a then FinDist.pure h.choose else FinDist.zero

/-- On a nonempty list, `maxAction` is a point mass at an argmax. -/
theorem maxAction_spec {K A : Type} [Zero K] [One K] [LinearOrder K]
    (q : A → K) {l : List A} (hl : l ≠ []) :
    ∃ a ∈ l, maxAction q l = FinDist.pure a ∧ ∀ b ∈ l, q b ≤ q a := by
  classical
  obtain ⟨hub, b, hb, heq⟩ := menuMax_spec q 0 hl
  have hex : ∃ a ∈ l, ∀ c ∈ l, q c ≤ q a :=
    ⟨b, hb, fun c hc => (hub c hc).trans_eq heq⟩
  refine ⟨hex.choose, hex.choose_spec.1, ?_, hex.choose_spec.2⟩
  rw [maxAction, dite_eq_left hex]

/-- `maxAction` is legal at its list. -/
theorem maxAction_menuPolicy {K A : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : A → K) (l : List A) : MenuPolicy (maxAction q l) l := by
  constructor
  · intro a ha
    unfold maxAction at ha
    split_ifs at ha with hex
    · rw [FinDist.Charges.of_pure ha]
      exact hex.choose_spec.1
    · obtain ⟨w, hw, -⟩ := ha
      simp [FinDist.zero] at hw
  · intro hl
    obtain ⟨a, -, heq, -⟩ := maxAction_spec q hl
    rw [heq]
    exact FinDist.isProb_pure a

/-- The menu maximum with empty-menu value zero is the expectation under `maxAction`, including
on the empty list. -/
theorem menuMax_zero_eq_expect_maxAction {K A : Type} [Field K] [LinearOrder K]
    (q : A → K) (l : List A) : menuMax q 0 l = (maxAction q l).expect q := by
  by_cases hl : l = []
  · subst l
    simp [menuMax, maxAction, Steerability.maxD]
  · obtain ⟨hub, b, hb, hmax⟩ := menuMax_spec q 0 hl
    obtain ⟨a, ha, haction, hamax⟩ := maxAction_spec q hl
    rw [haction, FinDist.expect_pure]
    apply le_antisymm
    · rw [hmax]
      exact hamax b hb
    · exact hub a ha

/-! ### Non-negativity of the laws used by the belief recursion -/

/-- Normalisation preserves non-negativity. -/
theorem normalise_nonNeg {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {b : FinDist K X} (hb : b.NonNeg) : (Mind.normalise b).NonNeg := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact mul_nonneg (hb q hq) (inv_nonneg.2 (Mind.FD.mass_nonneg hb))

/-- The draws following a non-negative belief are non-negative. -/
theorem pre_bind_nonNeg {S : GameSig} {X K D : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (G : EventGameForm S X K D) {b : FinDist K X}
    (hpre : ∀ x, (G.pre x).NonNeg) (hb : b.NonNeg) :
    ((Mind.normalise b).bind G.pre).NonNeg :=
  Mind.FD.nonNeg_bind (normalise_nonNeg hb) hpre

/-- The pending belief is non-negative when the initial belief and all draw laws are. -/
theorem pendingBelief_nonNeg_of_pre {S : GameSig} {X K D : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (G : EventGameForm S X K D) {b : FinDist K X}
    (hpre : ∀ x, (G.pre x).NonNeg) (hb : b.NonNeg) (e : S.E) (β : S.B) :
    (Mind.pendingBelief G b e β).NonNeg := by
  exact Mind.FD.nonNeg_map _ (Mind.FD.nonNeg_filter _ (Mind.FD.nonNeg_bind hb hpre))

/-- The predicted observation law is non-negative under the stated draw and landing hypotheses. -/
theorem predObs_nonNeg_of_laws {S : GameSig} {X K D Ω : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (G : EventGameForm S X K D) (see : Mind.Sensor S X Ω)
    {b : FinDist K X} (hpre : ∀ x, (G.pre x).NonNeg)
    (hland : ∀ e y a, (G.land e y a).NonNeg) (hb : b.NonNeg) (e : S.E) (β : S.B) (a : S.A) :
    (Mind.predObs G see b e β a).NonNeg := by
  unfold Mind.predObs Mind.decBelief Mind.ownObs
  exact Mind.FD.nonNeg_bind
    (normalise_nonNeg (pendingBelief_nonNeg_of_pre G hpre hb e β))
    (fun y => Mind.FD.nonNeg_map _ (hland e y a))

/-! ### The argmax belief rule and its value -/

/-- The pure argmax decision rule on the current menu; the belief argument is retained so that
this has the type of decision rule used by `Mind.sophV`. -/
noncomputable def optRule [Field K] [LinearOrder K] {S : GameSig} {X : Type}
    (_b : FinDist K X) (e : S.E) (β : S.B) (q : S.A → K) : FinDist K S.A :=
  maxAction q (S.menu e β)

/-- The argmax rule is legal at every belief, label and action-value function. -/
theorem optRule_menuPolicy [Field K] [LinearOrder K] [IsStrictOrderedRing K] {S : GameSig} {X : Type}
    (b : FinDist K X) (e : S.E) (β : S.B) (q : S.A → K) :
    MenuPolicy (optRule b e β q) (S.menu e β) :=
  maxAction_menuPolicy q (S.menu e β)

/-- The finite-horizon value of the argmax rule on a hidden-state belief. -/
noncomputable def optV [Field K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω) (U : Mind.UpdateRule S X K D Ω)
    (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → K) (n : ℕ) (b : FinDist K X) : K :=
  Mind.sophV G σ see U r cost (optRule (S := S)) n b

/-- The action value associated with `optV`. -/
noncomputable def optQ [Field K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω) (U : Mind.UpdateRule S X K D Ω)
    (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → K) (n : ℕ) (b : FinDist K X)
    (e : S.E) (β : S.B) (a : S.A) : K :=
  cost b e β a + (Mind.predObs G see b e β a).expect fun ω =>
    optV G σ see U r cost n (U G σ see b ω)

/-- The optimal value is zero at horizon zero. -/
theorem optV_zero [Field K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω) (U : Mind.UpdateRule S X K D Ω)
    (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → K) (b : FinDist K X) :
    optV G σ see U r cost 0 b = 0 :=
  rfl

/-- One step of the optimal belief recursion: maximise the action value at the AI player's moves
and average at all other moves. -/
theorem optV_succ [Field K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω) (U : Mind.UpdateRule S X K D Ω)
    (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → K) (n : ℕ) (b : FinDist K X) :
    optV G σ see U r cost (n + 1) b = ((Mind.normalise b).bind G.pre).expect fun p =>
      if S.owner p.1 = r then
        menuMax (optQ G σ see U r cost n b p.1 (G.infoAt p.1 p.2)) 0
          (S.menu p.1 (G.infoAt p.1 p.2))
      else (σ p.1 p.2).expect fun a => (G.land p.1 p.2 a).expect fun x' =>
        optV G σ see U r cost n (U G σ see b (see p.1 p.2 a x')) := by
  unfold optV optQ optRule
  rw [Mind.sophV_succ]
  congr 1
  funext p
  split_ifs
  · exact (menuMax_zero_eq_expect_maxAction _ _).symm
  · rfl

/-! ### Optimality among belief-based rules -/

/-- Every legal rule has value at most `optV`, at every horizon and non-negative belief.  The
proof is backward induction; empty menus and zero-mass beliefs need no separate convention. -/
theorem sophV_le_optV [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω)
    (U : Mind.UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → K)
    (hpre : ∀ x, (G.pre x).NonNeg) (hland : ∀ e y a, (G.land e y a).NonNeg)
    (hσ : ∀ e y, (σ e y).NonNeg)
    (hU : ∀ b ω, b.NonNeg → (U G σ see b ω).NonNeg)
    (rule : FinDist K X → S.E → S.B → (S.A → K) → FinDist K S.A)
    (hrule : ∀ b e β q, MenuPolicy (rule b e β q) (S.menu e β)) :
    ∀ (n : ℕ) (b : FinDist K X), b.NonNeg →
      Mind.sophV G σ see U r cost rule n b ≤ optV G σ see U r cost n b := by
  intro n
  induction n with
  | zero =>
      intro b hb
      exact le_rfl
  | succ n ih =>
      intro b hb
      rw [Mind.sophV_succ, optV_succ]
      refine Steerability.expect_mono_of_charges _ (pre_bind_nonNeg G hpre hb) _ _ ?_
      intro p hp
      by_cases hown : S.owner p.1 = r
      · rw [ite_eq_left hown, ite_eq_left hown]
        by_cases hmenu : S.menu p.1 (G.infoAt p.1 p.2) = []
        · have hzero : (rule b p.1 (G.infoAt p.1 p.2)
              (Mind.sophQ G σ see U r cost rule n b p.1 (G.infoAt p.1 p.2))).expect
              (Mind.sophQ G σ see U r cost rule n b p.1 (G.infoAt p.1 p.2)) = 0 := by
            apply Mind.expect_eq_zero_of_not_charges
            intro a ha
            have hm := (hrule b p.1 (G.infoAt p.1 p.2)
              (Mind.sophQ G σ see U r cost rule n b p.1 (G.infoAt p.1 p.2))).1 a ha
            simp [hmenu] at hm
          rw [hzero]
          simp [menuMax, Steerability.maxD, hmenu]
        · refine Steerability.expect_le_of_isProb _
            ((hrule b p.1 (G.infoAt p.1 p.2)
              (Mind.sophQ G σ see U r cost rule n b p.1 (G.infoAt p.1 p.2))).2 hmenu) _ _ ?_
          intro a ha
          have haMenu := (hrule b p.1 (G.infoAt p.1 p.2)
            (Mind.sophQ G σ see U r cost rule n b p.1 (G.infoAt p.1 p.2))).1 a ha
          have hQ : Mind.sophQ G σ see U r cost rule n b p.1 (G.infoAt p.1 p.2) a ≤
              optQ G σ see U r cost n b p.1 (G.infoAt p.1 p.2) a := by
            unfold Mind.sophQ optQ
            apply add_le_add le_rfl
            refine Steerability.expect_mono_of_charges _
              (predObs_nonNeg_of_laws G see hpre hland hb p.1 (G.infoAt p.1 p.2) a) _ _ ?_
            intro ω hω
            exact ih _ (hU _ _ hb)
          exact hQ.trans ((menuMax_spec
            (optQ G σ see U r cost n b p.1 (G.infoAt p.1 p.2)) 0 hmenu).1 a haMenu)
      · rw [ite_eq_right hown, ite_eq_right hown]
        refine Steerability.expect_mono_of_charges _ (hσ _ _) _ _ ?_
        intro a ha
        refine Steerability.expect_mono_of_charges _ (hland _ _ _) _ _ ?_
        intro x' hx'
        exact ih _ (hU _ _ hb)

/-- `optV` is the greatest value attained by a legal belief-based rule, and the argmax rule
attains it. -/
theorem isGreatest_optV [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω)
    (U : Mind.UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → K)
    (hpre : ∀ x, (G.pre x).NonNeg) (hland : ∀ e y a, (G.land e y a).NonNeg)
    (hσ : ∀ e y, (σ e y).NonNeg)
    (hU : ∀ b ω, b.NonNeg → (U G σ see b ω).NonNeg)
    (n : ℕ) (b : FinDist K X) (hb : b.NonNeg) :
    IsGreatest {v | ∃ rule : FinDist K X → S.E → S.B → (S.A → K) → FinDist K S.A,
      (∀ b e β q, MenuPolicy (rule b e β q) (S.menu e β)) ∧
        v = Mind.sophV G σ see U r cost rule n b} (optV G σ see U r cost n b) := by
  constructor
  · refine ⟨optRule (S := S), fun b e β q => optRule_menuPolicy b e β q, rfl⟩
  · rintro v ⟨rule, hrule, rfl⟩
    exact sophV_le_optV G σ see U r cost hpre hland hσ hU rule hrule n b hb

/-- In particular, no fixed legal procedure has a larger finite-horizon value than `optV`. -/
theorem sophFixed_le_optV [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Mind.Sensor S X Ω)
    (U : Mind.UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → K)
    (hpre : ∀ x, (G.pre x).NonNeg) (hland : ∀ e y a, (G.land e y a).NonNeg)
    (hσ : ∀ e y, (σ e y).NonNeg)
    (hU : ∀ b ω, b.NonNeg → (U G σ see b ω).NonNeg)
    (pol : FinDist K X → S.E → S.B → FinDist K S.A)
    (hpol : ∀ b, Profile.IsPolicy (pol b)) :
    ∀ (n : ℕ) (b : FinDist K X), b.NonNeg →
      Mind.sophFixed G σ see U r cost pol n b ≤ optV G σ see U r cost n b := by
  intro n b hb
  apply sophV_le_optV G σ see U r cost hpre hland hσ hU
    (fun b e β _ => pol b e β) _ n b hb
  intro b e β q
  exact ⟨(hpol b).onMenu e β, (hpol b).prob e β⟩

end SafeAgents.CIRL.HiddenWorldOptimal
