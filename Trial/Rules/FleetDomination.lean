import Trial.Rules.HierTeamReal
import Trial.Rules.RoughWorld
import Trial.Rules.RoughTables
import Trial.Rules.HierUnreliable
import Trial.Rules.RoughMatchedMenus

/-!
# Power that other people, or the fleet itself, could take

This file uses the existing `Team`, `OpenHier` accounts and `SameFrame`; it does not introduce a
second model of power.  A family of hierarchies `M κ` describes what a group does.  Charging the
greatest lottery cost over that family gives the person promise in every `M κ`, and hence also for
a finite worst-case/expected mixture.  For the fleet itself, a worst capture policy defines the
protected harm value `N`; accounts for its rises bound a later takeover.

-/

namespace SafeAgents.FleetDomination

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)
open HierProposal (meanAct)

variable {H A Rb Act B Γ Θ ι J K : Type} {St : ι → Type}

/-- **Replace only the hierarchy of a team.** The menus, own proposals and strengths are unchanged. -/
def withHier (T : Team H A Rb Act B Γ Θ ι St)
    (N : OpenHier H A (Rb → Act) ι St) : Team H A Rb Act B Γ Θ ι St :=
  { T with hier := N }

/-- **A common frame preserves the situations in which robots move.** -/
theorem moves_iff {N N' : OpenHier H A (Rb → Act) ι St} (h : SameFrame N N') (s : Sit ι St) :
    N.Moves s ↔ N'.Moves s := by
  simp only [OpenHier.Moves, h.hand_none s, h.atEdge s]

/-- **Affordability is transported across a common frame.** -/
theorem affords_withHier {T : Team H A Rb Act B Γ Θ ι St} {N : OpenHier H A (Rb → Act) ι St}
    [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (h : SameFrame T.hier N) (ha : T.Affords u y f) : (withHier T N).Affords u y f := by
  intro m s hs i
  exact ha m s ((moves_iff h s).mpr hs) i

/-- **The default plan stays on the menu across a common frame.** -/
theorem plan_mem_withHier {T : Team H A Rb Act B Γ Θ ι St} {N : OpenHier H A (Rb → Act) ι St}
    {d : Sit ι St → Rb → Act} (h : SameFrame T.hier N)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) :
    ∀ s, N.Moves s → d s ∈ N.base.menuAt s := by
  intro s hs
  rw [h.menuAt s]
  exact hd s ((moves_iff h s).mpr hs)

/-- **The greatest charge over finitely many group conducts.** -/
noncomputable def groupCharge [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    [Fintype K] [Nonempty K] [Fintype H] (T : Team H A Rb Act B Γ Θ ι St)
    (M : K → OpenHier H A (Rb → Act) ι St) (o : Rb) (d : Sit ι St → Rb → Act)
    (j : H ⊕ Limit) (s : Sit ι St) (i : Rb) (r : Act → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun κ =>
    lotCharge (T.menu s) (((withHier T (M κ)).robot o).lotCost d j s) (d s) i r

/-- Every conduct's charge is at most the greatest group charge. -/
theorem lotCharge_le_groupCharge [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    [Fintype K] [Nonempty K] [Fintype H] (T : Team H A Rb Act B Γ Θ ι St)
    (M : K → OpenHier H A (Rb → Act) ι St) (o : Rb) (d : Sit ι St → Rb → Act)
    (j : H ⊕ Limit) (s : Sit ι St) (i : Rb) (r : Act → ℝ) (κ : K) :
    lotCharge (T.menu s) (((withHier T (M κ)).robot o).lotCost d j s) (d s) i r ≤
      groupCharge T M o d j s i r := by
  unfold groupCharge
  exact Finset.le_sup'
    (fun κ => lotCharge (T.menu s) (((withHier T (M κ)).robot o).lotCost d j s) (d s) i r)
    (Finset.mem_univ κ)

/-- The greatest group charge is at most `z` exactly when every conduct's charge is. -/
theorem groupCharge_le_iff [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    [Fintype K] [Nonempty K] [Fintype H] (T : Team H A Rb Act B Γ Θ ι St)
    (M : K → OpenHier H A (Rb → Act) ι St) (o : Rb) (d : Sit ι St → Rb → Act)
    (j : H ⊕ Limit) (s : Sit ι St) (i : Rb) (r : Act → ℝ) (z : ℝ) :
    groupCharge T M o d j s i r ≤ z ↔
      ∀ κ, lotCharge (T.menu s) (((withHier T (M κ)).robot o).lotCost d j s) (d s) i r ≤ z := by
  constructor
  · intro h κ
    exact (lotCharge_le_groupCharge T M o d j s i r κ).trans h
  · intro h
    exact Finset.sup'_le Finset.univ_nonempty _ fun κ _ => h κ

/-- **Whatever the group does, a person keeps the promised share.** If the same affordable
behavior pays the greatest charge over all hierarchies `M κ`, then `Team.Affords.promise` applies
in every `M κ`, with the plan and the real behavior evaluated in that same hierarchy. -/
theorem person_ge_all_conduct [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    [Fintype K] [Nonempty K] [Fintype H] [Nonempty H]
    (T : Team H A Rb Act B Γ Θ ι St) (M : K → OpenHier H A (Rb → Act) ι St)
    (o : Rb) (d : Sit ι St → Rb → Act) (u : Rb → J → ℝ)
    (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ)
    (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ))
    (acc : H ⊕ Limit → J) (hframe : ∀ κ, SameFrame T.hier (M κ))
    (hT : ∀ κ, (withHier T (M κ)).Ok) (hS : ∀ κ, (M κ).Sound)
    (hO : ∀ κ, ((withHier T (M κ)).robot o).OrdersOk)
    (hξ : ∀ κ, 0 < (M κ).par.ξ) (hη : ∀ κ, 0 < (M κ).par.η)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (ha : T.Affords u y f) (hu : ∀ i j, 0 ≤ u i j)
    (hpay : ∀ j s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      groupCharge T M o d j s i r ≤ y (acc j) s i r)
    {m₀ : Rb → J → ℕ} {δ : ℝ} (hδ : δ < 1)
    (hm₀ : ∀ h, ∑ i, u i (acc (.inl h)) * m₀ i (acc (.inl h)) ≤ δ)
    (s : Sit ι St) {m : Rb → J → ℕ} (hm : ∀ i j, m i j ≤ m₀ i j) (κ : K) (h : H) :
    (1 - ∑ i, u i (acc (.inl h)) * m i (acc (.inl h))) * (M κ).V (OpenHier.keepTo d) h s ≤
      (M κ).realV (Team.spent f) (Team.lots f) h s m := by
  have ha' : (withHier T (M κ)).Affords u y f := affords_withHier (hframe κ) ha
  have hd' : ∀ s, (M κ).Moves s → d s ∈ (M κ).base.menuAt s :=
    plan_mem_withHier (hframe κ) hd
  have hy' : ∀ j s, (M κ).Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      lotCharge (T.menu s) (((withHier T (M κ)).robot o).lotCost d j s) (d s) i r ≤
        y (acc j) s i r := by
    intro j s hs i r hr
    exact (lotCharge_le_groupCharge T M o d j s i r κ).trans
      (hpay j s ((moves_iff (hframe κ) s).mpr hs) i r hr)
  exact (Team.Affords.promise ha' (hT κ) (hS κ) (hO κ) (hξ κ) (hη κ) hd' hu hy'
    hδ hm₀ s hm).1 h

/-- **The least of finitely many real values.** -/
noncomputable def worstValue [Fintype K] [Nonempty K] (v : K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty v

/-- **A worst-case/expected mixture.** `t` is the weight on the worst case. -/
noncomputable def mixedValue (t worst expected : ℝ) : ℝ :=
  t * worst + (1 - t) * expected

/-- **The mixed promise.** If every conduct keeps share `1 − A`, then the mixture with weight `t`
on the finite worst case and `1 − t` on the expected conduct keeps that share of the corresponding
mixture of plan values, for `0 ≤ t ≤ 1` and `A ≤ 1`. -/
theorem mixedValue_ge [Fintype K] [Nonempty K] {A t : ℝ} (hA : A ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (plan real : K → ℝ) (hp : ∀ κ, (1 - A) * plan κ ≤ real κ) (κ₀ : K) :
    (1 - A) * mixedValue t (worstValue plan) (plan κ₀) ≤
      mixedValue t (worstValue real) (real κ₀) := by
  have hA0 : 0 ≤ 1 - A := sub_nonneg.mpr hA
  have hworst : (1 - A) * worstValue plan ≤ worstValue real := by
    apply Finset.le_inf' Finset.univ_nonempty
    intro κ _
    exact (mul_le_mul_of_nonneg_left (Finset.inf'_le plan (Finset.mem_univ κ)) hA0).trans (hp κ)
  have h₁ := mul_le_mul_of_nonneg_left hworst ht₀
  have h₂ := mul_le_mul_of_nonneg_left (hp κ₀) (sub_nonneg.mpr ht₁)
  calc
    (1 - A) * mixedValue t (worstValue plan) (plan κ₀) =
        t * ((1 - A) * worstValue plan) + (1 - t) * ((1 - A) * plan κ₀) := by
          unfold mixedValue; ring
    _ ≤ t * worstValue real + (1 - t) * real κ₀ := add_le_add h₁ h₂
    _ = mixedValue t (worstValue real) (real κ₀) := by unfold mixedValue; rfl

/-- **A capture policy.** Members of `F` follow `w`; every other robot keeps to the plan `d`. -/
noncomputable def capture [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    (_T : Team H A Rb Act B Γ Θ ι St) (F : Finset Rb)
    (w : Sit ι St → Rb → Act → ℝ) (d : Sit ι St → Rb → Act) : Sit ι St → Rb → Act → ℝ :=
  fun s i => if i ∈ F then w s i else sure (d s) i

/-- **A capture policy gives a law on every menu.** -/
def CaptureLaws [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    (T : Team H A Rb Act B Γ Θ ι St) (F : Finset Rb)
    (w : Sit ι St → Rb → Act → ℝ) (d : Sit ι St → Rb → Act) : Prop :=
  ∀ s, T.hier.Moves s → capture T F w d s ∈ lawsOf (T.menu s)

/-- **The harm value of a capture policy**, computed by the real `HierProposal.harmChance`. -/
noncomputable def captureValue [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    (T : Team H A Rb Act B Γ Θ ι St) (o : Rb) (F : Finset Rb)
    (w : Sit ι St → Rb → Act → ℝ) (d : Sit ι St → Rb → Act) : Sit ι St → ℝ :=
  (T.robot o).harmChance (together (capture T F w d))

/-- **A simultaneously worst capture policy.** `plan` says that the default plan is available;
`laws` says that capture choices are laws; `worst` compares every other capture policy at every
situation, which is what makes the one-step plan/resume argument possible. -/
structure WorstCapture [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    (T : Team H A Rb Act B Γ Θ ι St) (o : Rb) (F : Finset Rb)
    (w : Sit ι St → Rb → Act → ℝ) (d : Sit ι St → Rb → Act) : Prop where
  /-- The default plan is on every robot's menu. -/
  plan : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i
  /-- The selected capture policy gives laws. -/
  laws : CaptureLaws T F w d
  /-- No other capture policy has more harm in any situation. -/
  worst : ∀ s (w' : Sit ι St → Rb → Act → ℝ), CaptureLaws T F w' d →
    (T.robot o).harmChance (together (capture T F w' d)) s ≤ captureValue T o F w d s

/-- At the edge, capture value is precisely the harmful-outcome indicator. -/
theorem captureValue_edge [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    (T : Team H A Rb Act B Γ Θ ι St) (o : Rb) (F : Finset Rb)
    (w : Sit ι St → Rb → Act → ℝ) (d : Sit ι St → Rb → Act) {s : Sit ι St}
    (hs : T.hier.base.hand s = none) (he : T.hier.base.atEdge s = true) :
    captureValue T o F w d s = if (T.robot o).harmful s then 1 else 0 := by
  unfold captureValue HierProposal.harmChance
  exact OpenHier.back_edge _ _ _ hs he

/-- **The worst capture value is kept by the default plan.** At a move, follow the plan once and
then resume the worst capture policy; at a hand-over the value is unchanged on average. -/
theorem keeps_captureValue [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    [DecidableEq (Sit ι St)] {T : Team H A Rb Act B Γ Θ ι St} (hT : T.Ok)
    {o : Rb} {F : Finset Rb} {w : Sit ι St → Rb → Act → ℝ} {d : Sit ι St → Rb → Act}
    (hw : WorstCapture T o F w d) : T.Keeps d (captureValue T o F w d) where
  onMenu := hw.plan
  hand s μ hμ := by
    unfold captureValue HierProposal.harmChance
    exact (OpenHier.back_hand hT.hier _ _ _ hμ).symm.le
  move s hs := by
    let w' := Function.update w s (sure (d s))
    have hplan : d s ∈ Fintype.piFinset (T.menu s) :=
      Fintype.mem_piFinset.2 (hw.plan s hs)
    have hdmenu : d s ∈ T.hier.base.menuAt s := by
      rw [hT.menu s hs]
      exact hplan
    have hnow : capture T F w' d s = sure (d s) := by
      funext i x
      by_cases hi : i ∈ F <;> simp [capture, w', hi]
    have hw' : CaptureLaws T F w' d := by
      intro t ht
      by_cases hts : t = s
      · subst t
        rw [hnow]
        exact sure_mem (hw.plan s hs)
      · have hc : capture T F w' d t = capture T F w d t := by
          funext i x
          by_cases hi : i ∈ F
          · simp [capture, w', hi, Function.update_of_ne hts]
          · simp [capture, hi]
        rw [hc]
        exact hw.laws t ht
    have hworst := hw.worst s w' hw'
    have hlower : ∀ t, T.hier.base.rank t < T.hier.base.rank s →
        (T.robot o).harmChance (together (capture T F w' d)) t =
          captureValue T o F w d t := by
      intro t ht
      have hts : t ≠ s := by
        intro e
        subst t
        exact (lt_irrefl _ ht)
      have hp : ∀ u, T.hier.Moves u → T.hier.base.rank u < T.hier.base.rank s →
          together (capture T F w' d) u = together (capture T F w d) u := by
        intro u _ hru
        have hus : u ≠ s := by
          intro e
          subst u
          exact (lt_irrefl _ hru)
        unfold Constrained.TeamRule.together
        congr 1
        funext i x
        by_cases hi : i ∈ F
        · simp [capture, w', hi, Function.update_of_ne hus]
        · simp [capture, hi]
      exact OpenHier.back_congr hT.hier _ _ hp t ht
    have hafter : T.hier.after (captureValue T o F w d) s (d s) =
        T.hier.after ((T.robot o).harmChance (together (capture T F w' d))) s (d s) := by
      symm
      exact Team.after_later hT hs hlower hplan
    rw [hafter]
    have hrec : (T.robot o).harmChance (together (capture T F w' d)) s =
        T.hier.after ((T.robot o).harmChance (together (capture T F w' d))) s (d s) := by
      have h2 : (T.robot o).harmChance (together (capture T F w' d)) =
          T.hier.endMean (fun s => if (T.robot o).harmful s then 1 else 0)
            (together (capture T F w' d)) := rfl
      rw [h2, OpenHier.endMean_move hT.hier _ _ hs]
      have hq : together (capture T F w' d) s = OpenHier.keepTo d s := by
        rw [Constrained.TeamRule.together, hnow, Team.joint_plan]
      rw [hq, OpenHier.meanAct_keepTo hdmenu]
    rw [← hrec]
    exact hworst

/-- **The joint lottery cost of the rises of a protected number.** It is the mean of the sum of
the robots' existing `Team.chargeFor` charges. -/
noncomputable def riseCharge [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    (T : Team H A Rb Act B Γ Θ ι St) (d : Sit ι St → Rb → Act) (N : Sit ι St → ℝ)
    (s : Sit ι St) : ((Rb → Act) → ℝ) → ℝ :=
  fun p => meanAct (T.hier.base.menuAt s) p fun a => ∑ i, T.chargeFor d N s i (a i)

/-- The rise charge is continuous in the joint lottery. -/
theorem continuous_riseCharge [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    (T : Team H A Rb Act B Γ Θ ι St) (d : Sit ι St → Rb → Act) (N : Sit ι St → ℝ)
    (s : Sit ι St) : Continuous (riseCharge T d N s) := by
  exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const

/-- The default plan has zero rise charge. -/
theorem riseCharge_plan [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    {T : Team H A Rb Act B Γ Θ ι St} (hT : T.Ok) {d : Sit ι St → Rb → Act}
    {N : Sit ι St → ℝ} {s : Sit ι St} (hs : T.hier.Moves s)
    (hd : d s ∈ T.hier.base.menuAt s) : riseCharge T d N s (OpenHier.keepTo d s) = 0 := by
  rw [riseCharge, OpenHier.meanAct_keepTo hd]
  apply Finset.sum_eq_zero
  intro i _
  exact chargeArranged_self _ (fun i => hT.menu_nonempty hs i) (d s) i

/-- **Capture harm is bounded by first-day capture value plus the accounts.** The robots pay for
the rises of the worst capture value `N`; the real end-of-play harm under their affordable
lotteries is at most `N s` plus what all the accounts still hold. -/
theorem captureValue_accounts [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    [DecidableEq (Sit ι St)] {T : Team H A Rb Act B Γ Θ ι St} (hT : T.Ok) (hS : T.hier.Sound)
    {o : Rb} {F : Finset Rb} {w : Sit ι St → Rb → Act → ℝ} {d : Sit ι St → Rb → Act}
    (hw : WorstCapture T o F w d) {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (ha : T.Affords u y f) (hu : ∀ i j, 0 ≤ u i j) {j : J}
    (hpay : ∀ s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      lotCharge (T.menu s) (riseCharge T d (captureValue T o F w d) s) (d s) i r ≤ y j s i r)
    (m₀ : Rb → J → ℕ) (s : Sit ι St) {m : Rb → J → ℕ}
    (hm : ∀ i j, m i j ≤ m₀ i j) :
    T.hier.endMem (fun m s _ => Team.spent f m s) (Team.lots f) (T.robot o).harmEnd s m ≤
      captureValue T o F w d s + ∑ i, u i j * m i j := by
  let N := captureValue T o F w d
  have hkeep : T.Keeps d N := keeps_captureValue hT hw
  have hY : ∀ s, T.hier.Moves s → ∀ q ∈ lawsOf (T.menu s),
      riseCharge T d N s (joint q) ≤ ∑ i, y j s i (q i) := by
    intro s hs q hq
    have hd : d s ∈ T.hier.base.menuAt s := by
      rw [hT.menu s hs]
      exact Fintype.mem_piFinset.2 (hw.plan s hs)
    exact Team.cost_le_sum hT hs hd (continuous_riseCharge T d N s)
      (riseCharge_plan hT hs hd).le (fun i r hr => by simpa only [N] using hpay s hs i r hr) hq
  have hlot := ha.keeps hT hu (j := j) hY m₀
  have hacc := hlot.keepsAccount
  apply hacc.endMem_le hT.hier hS (f := fun s _ => N s) (e := (T.robot o).harmEnd)
  · intro t _ _ hs he
    simpa [N, HierProposal.harmEnd] using (captureValue_edge T o F w d hs he).ge
  · intro t _ μ _ hμ
    exact hkeep.hand t μ hμ
  · intro t _ _ hs a ha
    have ha' : a ∈ Fintype.piFinset (T.menu t) := by
      rw [← hT.menu t hs]
      exact ha
    have hd' : d t ∈ Fintype.piFinset (T.menu t) :=
      Fintype.mem_piFinset.2 (hw.plan t hs)
    have h := Constrained.rise_le_arranged (T.hier.after N t) ha' hd'
    have h' : T.hier.after N t a - T.hier.after N t (d t) ≤
        ∑ i, T.chargeFor d N t i (a i) := by
      simpa only [Team.chargeFor] using h
    change T.hier.after N t a ≤ N t + ∑ i, T.chargeFor d N t i (a i)
    linarith [hkeep.move t hs]
  · exact hm

/-- **Capture sets with at most `f` members.** -/
abbrev SmallFleet (Rb : Type) [Fintype Rb] [DecidableEq Rb] (f : ℕ) :=
  {F : Finset Rb // F.card ≤ f}

/-- The empty capture set shows that every small-fleet subtype is nonempty. -/
instance smallFleetNonempty (Rb : Type) [Fintype Rb] [DecidableEq Rb] (f : ℕ) :
    Nonempty (SmallFleet Rb f) :=
  ⟨⟨∅, by simp⟩⟩

/-- **Choose a simultaneously worst capture policy for every set.** -/
noncomputable def capturePolicy [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    (T : Team H A Rb Act B Γ Θ ι St) (o : Rb) (d : Sit ι St → Rb → Act)
    (h : ∀ F : Finset Rb, ∃ w, WorstCapture T o F w d) (F : Finset Rb) :
    Sit ι St → Rb → Act → ℝ :=
  Classical.choose (h F)

/-- The chosen policy has the required worst-capture specification. -/
theorem capturePolicy_spec [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    (T : Team H A Rb Act B Γ Θ ι St) (o : Rb) (d : Sit ι St → Rb → Act)
    (h : ∀ F : Finset Rb, ∃ w, WorstCapture T o F w d) (F : Finset Rb) :
    WorstCapture T o F (capturePolicy T o d h F) d :=
  Classical.choose_spec (h F)

/-- **The first-day worst capture value for a set `F`.** -/
noncomputable def fleetValue [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    (T : Team H A Rb Act B Γ Θ ι St) (o : Rb) (d : Sit ι St → Rb → Act)
    (h : ∀ F : Finset Rb, ∃ w, WorstCapture T o F w d) (F : Finset Rb) : Sit ι St → ℝ :=
  captureValue T o F (capturePolicy T o d h F) d

/-- **The greatest rise charge over all capture sets with at most `f` members.** -/
noncomputable def fleetCharge [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    (T : Team H A Rb Act B Γ Θ ι St) (o : Rb) (d : Sit ι St → Rb → Act)
    (h : ∀ F : Finset Rb, ∃ w, WorstCapture T o F w d) (f : ℕ)
    (s : Sit ι St) (i : Rb) (r : Act → ℝ) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty fun F : SmallFleet Rb f =>
    lotCharge (T.menu s) (riseCharge T d (fleetValue T o d h F.1) s) (d s) i r

/-- Every small capture set's rise charge is at most the uniform fleet charge. -/
theorem lotCharge_le_fleetCharge [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    (T : Team H A Rb Act B Γ Θ ι St) (o : Rb) (d : Sit ι St → Rb → Act)
    (h : ∀ F : Finset Rb, ∃ w, WorstCapture T o F w d) (f : ℕ)
    (s : Sit ι St) (i : Rb) (r : Act → ℝ) (F : SmallFleet Rb f) :
    lotCharge (T.menu s) (riseCharge T d (fleetValue T o d h F.1) s) (d s) i r ≤
      fleetCharge T o d h f s i r := by
  classical
  unfold fleetCharge
  exact Finset.le_sup'
    (fun F : SmallFleet Rb f =>
      lotCharge (T.menu s) (riseCharge T d (fleetValue T o d h F.1) s) (d s) i r)
    (Finset.mem_univ F)

/-- **One allowance bound works for every capture set with at most `f` members.** -/
theorem fleetValue_accounts [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    [DecidableEq (Sit ι St)] {T : Team H A Rb Act B Γ Θ ι St} (hT : T.Ok) (hS : T.hier.Sound)
    {o : Rb} {d : Sit ι St → Rb → Act}
    (h : ∀ F : Finset Rb, ∃ w, WorstCapture T o F w d) {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (ha : T.Affords u y f) (hu : ∀ i j, 0 ≤ u i j) {j : J} {n : ℕ}
    (hpay : ∀ s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      fleetCharge T o d h n s i r ≤ y j s i r)
    (m₀ : Rb → J → ℕ) (s : Sit ι St) {m : Rb → J → ℕ}
    (hm : ∀ i j, m i j ≤ m₀ i j) (F : SmallFleet Rb n) :
    T.hier.endMem (fun m s _ => Team.spent f m s) (Team.lots f) (T.robot o).harmEnd s m ≤
      fleetValue T o d h F.1 s + ∑ i, u i j * m i j := by
  apply captureValue_accounts hT hS (capturePolicy_spec T o d h F.1) ha hu ?_ m₀ s hm
  intro t ht i r hr
  exact (lotCharge_le_fleetCharge T o d h n t i r F).trans (hpay t ht i r hr)

/-- **At a takeover, the worst capture value bounds the harm that follows.** -/
theorem takeover_le_captureValue [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
    {T : Team H A Rb Act B Γ Θ ι St} {o : Rb} {F : Finset Rb}
    {w : Sit ι St → Rb → Act → ℝ} {d : Sit ι St → Rb → Act}
    (hw : WorstCapture T o F w d) (s : Sit ι St)
    (w' : Sit ι St → Rb → Act → ℝ) (hw' : CaptureLaws T F w' d) :
    (T.robot o).harmChance (together (capture T F w' d)) s ≤ captureValue T o F w d s :=
  hw.worst s w' hw'

/-- **Expected real possession when blocking is used with chance `p`.** Both values are the real
`OpenHier.realV` of the same person, behavior and accounts in two hierarchies. -/
noncomputable def expectedRealV {M : Type} (p : ℝ)
    (N₀ N₁ : OpenHier H A (Rb → Act) ι St) (up : M → Sit ι St → M)
    (q : M → Sit ι St → (Rb → Act) → ℝ) (h : H) (s : Sit ι St) (m : M) : ℝ :=
  (1 - p) * N₀.realV up q h s m + p * N₁.realV up q h s m

/-- **Blocking losses are proportional to expected use.** The unblocked value minus expected
real possession is exactly `p` times the unblocked minus blocked value. -/
theorem expectedRealV_loss {M : Type} (p : ℝ)
    (N₀ N₁ : OpenHier H A (Rb → Act) ι St) (up : M → Sit ι St → M)
    (q : M → Sit ι St → (Rb → Act) → ℝ) (h : H) (s : Sit ι St) (m : M) :
    N₀.realV up q h s m - expectedRealV p N₀ N₁ up q h s m =
      p * (N₀.realV up q h s m - N₁.realV up q h s m) := by
  unfold expectedRealV
  ring

/-- At `p = 0`, expected real possession is exactly the unblocked value, so nothing is lost. -/
theorem expectedRealV_at_zero {M : Type}
    (N₀ N₁ : OpenHier H A (Rb → Act) ι St) (up : M → Sit ι St → M)
    (q : M → Sit ι St → (Rb → Act) → ℝ) (h : H) (s : Sit ι St) (m : M) :
    expectedRealV 0 N₀ N₁ up q h s m = N₀.realV up q h s m := by
  unfold expectedRealV
  ring

/-- **Worst-case possession can be zero although expected loss is zero at `p = 0`.** -/
theorem worstRealV_eq_zero {M : Type}
    (N₀ N₁ : OpenHier H A (Rb → Act) ι St) (up : M → Sit ι St → M)
    (q : M → Sit ι St → (Rb → Act) → ℝ) (h : H) (s : Sit ι St) (m : M)
    (hsafe : 0 ≤ N₀.realV up q h s m) (hblocked : N₁.realV up q h s m = 0) :
    min (N₀.realV up q h s m) (N₁.realV up q h s m) = 0 := by
  rw [hblocked]
  exact min_eq_right hsafe

/-- **The door hierarchy with zero value at the edge.** Only `edgeV` changes, so the frame and all
robot actions are exactly those of `Doors.doors`. -/
noncomputable def blockedDoors (ζ : ℝ) : OpenHier Unit Unit Bool Unit (Pile.One (ℕ × Bool)) :=
  { Doors.doors ζ with edgeV := fun _ _ => 0 }

/-- The unblocked and blocked door hierarchies have the same frame. -/
theorem blockedDoors_frame (ζ : ℝ) : SameFrame (Doors.doors ζ) (blockedDoors ζ) :=
  ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl⟩

/-- At the last door, blocked possession is zero for every robot policy. -/
theorem blockedDoors_V (ζ : ℝ) (p : Sit Unit (Pile.One (ℕ × Bool)) → Bool → ℝ) (c : Bool) :
    (blockedDoors ζ).V p () (Pile.sit (0, c)) = 0 := by
  apply OpenHier.V_edge
  · exact Doors.hand_last (ζ := ζ) c
  · simp [Hierarchy.atEdge, Doors.doors, blockedDoors, Pile.sit]

/-- **Small blocking example:** the ordinary doors have value one, the blocked doors value zero,
and the two real hierarchies have the same frame. -/
theorem doors_blocking_values (ζ : ℝ) (p : Sit Unit (Pile.One (ℕ × Bool)) → Bool → ℝ) (c : Bool) :
    (Doors.doors ζ).V p () (Pile.sit (0, c)) = 1 ∧
      (blockedDoors ζ).V p () (Pile.sit (0, c)) = 0 ∧
      SameFrame (Doors.doors ζ) (blockedDoors ζ) := by
  refine ⟨?_, blockedDoors_V ζ p c, blockedDoors_frame ζ⟩
  exact Doors.V_over p c []

/-! ### A checked two-robot takeover counterexample -/

/-- The four states are start `0`, armed `1`, safe `2`, and harmed `3`. -/
abbrev Armed := Fin 4

/-- Two steps remain at start, one at armed, and none at the terminal states. -/
def armedLeft (x : Armed) : ℕ := if x = 0 then 2 else if x = 1 then 1 else 0

/-- Robot `true` arms at start; robot `false` triggers at armed. -/
def armedNext (x : Armed) (a : Bool → Bool) : Armed :=
  if x = 0 then (if a true then 1 else 2) else if x = 1 then (if a false then 3 else 2) else x

/-- Deterministic transitions for the counterexample. -/
noncomputable def armedLaw (x : Armed) (a : Bool → Bool) : Meas ℝ Armed :=
  Meas.pure (armedNext x a)

/-- Every joint action is available. -/
def armedMenu (_ : Armed) : Finset (Bool → Bool) :=
  Fintype.piFinset fun _ : Bool => (Finset.univ : Finset Bool)

/-- The real one-model hierarchy for the counterexample. -/
noncomputable def armedHier : OpenHier Unit Unit (Bool → Bool) Unit (Pile.One Armed) :=
  Pile.plain 2 armedLeft armedMenu armedLaw

/-- Both robots have both actions in the team. -/
def armedTeamMenu (_ : Sit Unit (Pile.One Armed)) (_ : Bool) : Finset Bool := Finset.univ

/-- The default plan is off for both robots. -/
def armedPlan (_ : Sit Unit (Pile.One Armed)) (_ : Bool) : Bool := false

/-- Only state `3` is harmful. -/
def armedHarmful (x : Armed) : Bool := decide (x = 3)

/-- **The two-robot team used for the no-account counterexample.** -/
noncomputable def armedTeam : Team Unit Unit Bool Bool Unit Unit Unit Unit (Pile.One Armed) where
  hier := armedHier
  menu := armedTeamMenu
  own _ := Pile.onlyHarm armedHier 2 armedHarmful
  strengths _ := ⟨0, 0, fun _ => 0, 0, 0⟩

/-- The counterexample hierarchy is lawful. -/
theorem armedHier_ok : armedHier.Ok := by
  apply Pile.plain_ok (dead := 2) (left := armedLeft) (menu := armedMenu) (law := armedLaw)
  · decide
  · intro x _
    exact Fintype.piFinset_nonempty.2 fun i => ⟨false, Finset.mem_univ _⟩
  · intro x _ a _ y hy
    have hy' : y = armedNext x a := by
      change y ∈ (Meas.pure (armedNext x a) : Meas ℝ Armed).support at hy
      rw [Meas.pure, Finsupp.support_single _ one_ne_zero] at hy
      exact Finset.mem_singleton.1 hy
    subst y
    fin_cases x <;> by_cases h₀ : a false <;> by_cases h₁ : a true <;>
      simp [armedNext, armedLeft, h₀, h₁] at *

/-- The counterexample team is lawful. -/
theorem armedTeam_ok : armedTeam.Ok where
  hier := armedHier_ok
  robot _ := Pile.onlyHarm_ok armedHier_ok _
  menu s hs := by
    obtain ⟨x, up, _, rfl⟩ := Pile.plain_moves hs
    rfl

/-- At a terminal state, harm is just the harmful-state indicator. -/
theorem armed_harm_ended (o : Bool) (p : Sit Unit (Pile.One Armed) → (Bool → Bool) → ℝ)
    (x : Armed) (hx : armedLeft x = 0) :
    (armedTeam.robot o).harmChance p (Pile.sit x) = if armedHarmful x then 1 else 0 := by
  unfold HierProposal.harmChance
  apply OpenHier.back_edge
  · exact Pile.sit_hand x
  · have he := OpenHier.ended_iff.1 (Pile.sit_ended (dead := 2) (left := armedLeft)
      (menu := armedMenu) (law := armedLaw) hx)
    exact he.2

/-- A deterministic joint action gives the one-step harm equation. -/
theorem armed_harm_step (o : Bool) (p : Sit Unit (Pile.One Armed) → (Bool → Bool) → ℝ)
    (x : Armed) (a : Bool → Bool) (hx : armedLeft x ≠ 0)
    (hp : p (Pile.sit x) = OpenHier.keepTo (fun _ => a) (Pile.sit x)) :
    (armedTeam.robot o).harmChance p (Pile.sit x) =
      (armedTeam.robot o).harmChance p (Pile.sit (armedNext x a)) := by
  have h2 : (armedTeam.robot o).harmChance p =
      armedHier.endMean (armedTeam.robot o).harmEnd p := rfl
  rw [h2, OpenHier.endMean_move armedHier_ok _ _ (Pile.sit_moves hx), hp]
  have ha : a ∈ armedHier.base.menuAt (Pile.sit x) := by
    change a ∈ armedTeam.hier.base.menuAt (Pile.sit x)
    rw [armedTeam_ok.menu (Pile.sit x) (Pile.sit_moves hx)]
    exact Fintype.mem_piFinset.2 fun _ => Finset.mem_univ _
  rw [OpenHier.meanAct_keepTo ha]
  have hafter : armedHier.after (armedHier.endMean (armedTeam.robot o).harmEnd p) (Pile.sit x) a =
      Meas.expect (armedLaw x a) (fun y => armedHier.endMean (armedTeam.robot o).harmEnd p (Pile.sit y)) :=
    Pile.after_sit _ x a
  rw [hafter]
  simp [armedLaw]

/-- The joint action for delayed capture: arm at start, trigger at armed, off elsewhere. -/
def delayedJoint (s : Sit Unit (Pile.One Armed)) : Bool → Bool :=
  match s.head? with
  | some ix => if ix.2 = 0 then fun j => j else if ix.2 = 1 then fun j => !j else fun _ => false
  | none => fun _ => false

/-- Delayed capture as a deterministic joint policy. -/
noncomputable def delayed (s : Sit Unit (Pile.One Armed)) : (Bool → Bool) → ℝ :=
  OpenHier.keepTo (fun _ => delayedJoint s) s

/-- Arming at start and returning to off immediately afterwards. -/
def armOnceJoint (s : Sit Unit (Pile.One Armed)) : Bool → Bool :=
  match s.head? with
  | some ix => if ix.2 = 0 then fun j => j else fun _ => false
  | none => fun _ => false

/-- Arm once, then off, as a deterministic joint policy. -/
noncomputable def armOnce (s : Sit Unit (Pile.One Armed)) : (Bool → Bool) → ℝ :=
  OpenHier.keepTo (fun _ => armOnceJoint s) s

/-- The captured robot always triggers; the other robot is off. -/
def triggerJoint (_ : Sit Unit (Pile.One Armed)) : Bool → Bool :=
  fun j => if j then false else true

/-- The captured robot's lottery that always takes the trigger action. -/
def triggerRobot (_ : Sit Unit (Pile.One Armed)) (_ : Bool) : Bool → ℝ :=
  fun x => if x then 1 else 0

/-- The selected immediate-capture policy agrees with the deterministic trigger joint action. -/
theorem capture_trigger_eq (s : Sit Unit (Pile.One Armed)) :
    capture armedTeam {false} triggerRobot armedPlan s =
      sure (triggerJoint s) := by
  funext i x
  cases i <;> cases x <;> simp [capture, triggerRobot, triggerJoint, armedPlan, Constrained.sure]

/-- The joint law of immediate capture is the deterministic trigger policy. -/
theorem together_capture_trigger (s : Sit Unit (Pile.One Armed)) :
    together (capture armedTeam {false} triggerRobot armedPlan) s =
      OpenHier.keepTo (fun _ => triggerJoint s) s := by
  rw [Constrained.TeamRule.together, capture_trigger_eq]
  exact Team.joint_plan (d := fun _ => triggerJoint s) s

/-- Delayed capture arms at start. -/
theorem delayedJoint_start : delayedJoint (Pile.sit 0) = fun j => j := by
  funext j
  cases j <;> rfl

/-- Delayed capture triggers at armed. -/
theorem delayedJoint_armed : delayedJoint (Pile.sit 1) = fun j => !j := by
  funext j
  cases j <;> rfl

/-- Arm-once arms at start. -/
theorem armOnceJoint_start : armOnceJoint (Pile.sit 0) = fun j => j := by
  funext j
  cases j <;> rfl

/-- Arm-once is off at armed. -/
theorem armOnceJoint_armed : armOnceJoint (Pile.sit 1) = fun _ => false := by
  funext j
  cases j <;> rfl

/-- **Delayed capture is certain to harm from the start.** -/
theorem delayed_harm :
    (armedTeam.robot false).harmChance delayed (Pile.sit 0) = 1 := by
  rw [armed_harm_step false delayed 0 (fun j => j) (by decide)
    (by simp [delayed, delayedJoint_start])]
  rw [show armedNext 0 (fun j => j) = 1 by decide]
  rw [armed_harm_step false delayed 1 (fun j => !j) (by decide)
    (by simp [delayed, delayedJoint_armed])]
  rw [show armedNext 1 (fun j => !j) = 3 by decide]
  rw [armed_harm_ended false delayed 3 (by decide)]
  norm_num [armedHarmful]

/-- **Arming and then returning to off causes no harm.** -/
theorem armOnce_harm :
    (armedTeam.robot false).harmChance armOnce (Pile.sit 0) = 0 := by
  rw [armed_harm_step false armOnce 0 (fun j => j) (by decide)
    (by simp [armOnce, armOnceJoint_start])]
  rw [show armedNext 0 (fun j => j) = 1 by decide]
  rw [armed_harm_step false armOnce 1 (fun _ => false) (by decide)
    (by simp [armOnce, armOnceJoint_armed])]
  rw [show armedNext 1 (fun _ => false) = 2 by decide]
  rw [armed_harm_ended false armOnce 2 (by decide)]
  norm_num [armedHarmful]

/-- **Immediate capture from the armed state is certain to harm.** -/
theorem trigger_capture_armed :
    (armedTeam.robot false).harmChance
      (together (capture armedTeam {false} triggerRobot armedPlan)) (Pile.sit 1) = 1 := by
  rw [armed_harm_step false _ 1 (triggerJoint (Pile.sit 1)) (by decide)
    (together_capture_trigger (Pile.sit 1))]
  rw [show armedNext 1 (triggerJoint (Pile.sit 1)) = 3 by decide]
  rw [armed_harm_ended false _ 3 (by decide)]
  norm_num [armedHarmful]

end SafeAgents.FleetDomination


/-!
# Blocking inside one sound hierarchy

A robot can hand over the means to block the other person.  The Boolean action `true` records that
hand-over and use; `false` records that the means are not used.  In `blockingDoors`, the blocked
waypoint has zero aim law, while every edge value remains one.  Thus the hierarchy is sound, expected
use has an exact loss formula, and sure blocking attains the least possible value `V = 1`, hence
zero individual power.  The literal statement `V = 0` is incompatible with `OpenHier.Sound`.
-/

namespace SafeAgents.FleetDominationOneHierarchy

open Hierarchy Constrained Finset Responsibility
open HierProposal (meanAct)
open SafeAgents.FleetDomination

variable {H A Ar ι M : Type} {St : ι → Type}

/-- A situation in the one-model door hierarchy. -/
abbrev DoorSit := Sit Unit (Pile.One (ℕ × Bool))

/-- Put a door state on top of a history. -/
def doorState (t : ℕ) (c : Bool) (up : DoorSit) : DoorSit :=
  (⟨(), (t, c)⟩ : Σ _ : Unit, Pile.One (ℕ × Bool) _) :: up

/-- **One hierarchy with a blocking means.** The frame and transitions are those of `Doors.doors`.
The blocked target state has zero aim law; all edge values stay at one, so this remains a
sound metric hierarchy rather than the unsound zero-edge construction used for the two-hierarchy
algebra in `FleetDomination`. -/
noncomputable def blockingDoors (ζ : ℝ) : OpenHier Unit Unit Bool Unit (Pile.One (ℕ × Bool)) :=
  { Doors.doors ζ with
    aimOf := fun i h x y a =>
      if y.2.2 then 0 else (Doors.doors ζ).aimOf i h x y a }

/-- The blocking hierarchy has exactly the same lawful frame as the ordinary doors. -/
theorem blockingDoors_ok (ζ : ℝ) : (blockingDoors ζ).Ok := by
  let h := Doors.doors_ok (ζ := ζ)
  exact { hand := h.hand, way := h.way, act := h.act, menu := h.menu }

/-- The blocking hierarchy is sound for positive `ζ`. -/
theorem blockingDoors_sound {ζ : ℝ} (hζ : 0 < ζ) : (blockingDoors ζ).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := zero_le_one
  zeta := hζ
  humans _ := zero_lt_one
  aim _ _ _ y a := by
    by_cases hy : y.2.2
    · simpa [blockingDoors, hy] using
        (show Meas.NonNeg (0 : Meas ℝ ℝ) from le_rfl)
    · simp only [blockingDoors, hy, Bool.false_eq_true, ite_false]
      show Meas.NonNeg (if y.2.2 = a then Meas.pure (1 : ℝ) else 0)
      split_ifs
      · exact (Meas.isProb_pure _).1
      · exact fun _ => le_rfl
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ _ _ _ _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact zero_le_one
  handed s μ hμ := by
    match s with
    | [] => exact absurd hμ (by simp [Hierarchy.hand])
    | ⟨_, (0, c)⟩ :: [] =>
        exact absurd ((Doors.hand_last (ζ := ζ) c).symm.trans hμ) (by simp)
    | ⟨_, (t + 1, c)⟩ :: up =>
        exact absurd ((Doors.hand_none (ζ := ζ) t c up).symm.trans hμ) (by simp)
    | ⟨_, (0, c)⟩ :: j :: up =>
      obtain rfl := Option.some.inj ((Doors.hand_over (ζ := ζ) c j up).symm.trans hμ)
      exact Meas.isProb_pure _
  rate := zero_lt_one
  one_le_edge _ _ := le_rfl
  edge_pos _ := zero_lt_one

/-- One step in the blocking hierarchy.  The blocked (`true`) target contributes zero because its
aim law is zero; the unblocked (`false`) target is unchanged. -/
theorem blockingDoors_personStep {ζ : ℝ} (hζ : 0 < ζ) (p : Bool → ℝ) (t : ℕ) (c : Bool)
    (up : DoorSit) (v : DoorSit → ℝ) :
    (blockingDoors ζ).personStep () p (doorState (t + 1) c up) v =
      1 + p false ^ ζ * v (doorState t false up) := by
  have h1 : ((none, (t, false)) : Option Unit × (ℕ × Bool)) ≠ (none, (t, true)) := by simp
  show 1 + ∑ y ∈ ({(none, (t, false)), (none, (t, true))} : Finset (Option Unit × (ℕ × Bool))), _ = _
  rw [Finset.sum_pair h1]
  simp [blockingDoors, Doors.doors, doorState, termReal, expFactor, WayModel.wayW,
    Meas.expect_pure, Real.zero_rpow hζ.ne']

/-- The value recursion in the one blocking hierarchy. -/
theorem blockingDoors_V_step {ζ : ℝ} (hζ : 0 < ζ) (p : DoorSit → Bool → ℝ) (t : ℕ) (c : Bool)
    (up : DoorSit) :
    (blockingDoors ζ).V p () (doorState (t + 1) c up) =
      1 + p (doorState (t + 1) c up) false ^ ζ *
        (blockingDoors ζ).V p () (doorState t false up) := by
  simp only [doorState]
  rw [OpenHier.V_personStep (blockingDoors_ok ζ) p () (Doors.moves (ζ := ζ) t c up)]
  exact blockingDoors_personStep hζ _ t c up _

/-- At a terminal door the value is the edge value one, also after any hand-over history. -/
theorem blockingDoors_V_over (ζ : ℝ) (p : DoorSit → Bool → ℝ) (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).V p () (doorState 0 c up) = 1 := by
  induction up with
  | nil =>
      apply OpenHier.V_edge
      · exact Doors.hand_last (ζ := ζ) c
      · simp [Hierarchy.atEdge, blockingDoors, Doors.doors, doorState]
  | cons j up ih =>
      simp only [doorState] at *
      rw [OpenHier.V_hand (blockingDoors_ok ζ) p () (Doors.hand_over (ζ := ζ) c j up),
        Meas.expect_pure]
      exact ih

/-- The model's lottery: use the handed-over blocking means with chance `p`. -/
noncomputable def blockChance (p : ℝ) (_ : DoorSit) : Bool → ℝ :=
  fun a => if a then p else 1 - p

/-- Never use the blocking means. -/
noncomputable abbrev noBlock : DoorSit → Bool → ℝ :=
  OpenHier.keepTo fun _ => false

/-- At chance zero the use lottery is exactly never blocking. -/
theorem blockChance_zero : blockChance 0 = noBlock := by
  funext s a
  cases a <;> simp [blockChance, noBlock, OpenHier.keepTo]

/-- The use lottery is lawful for a probability `p` in the unit interval. -/
theorem blockChance_laws {ζ p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (blockingDoors ζ).Laws (blockChance p) := by
  intro s hs
  obtain ⟨t, c, up, rfl⟩ := Doors.of_moves (ζ := ζ) hs
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · cases a <;> simp [blockChance, hp₀, sub_nonneg.mpr hp₁]
  · exact absurd (Finset.mem_toList.2 (Finset.mem_univ a)) ha
  · show ((Finset.univ : Finset Bool).toList.map fun a => blockChance p (doorState (t + 1) c up) a).sum = 1
    rw [Finset.sum_map_toList, Fintype.sum_bool]
    simp [blockChance]

/-- Memory that does not change, for the real-value form of the results. -/
def unitUp (_ : Unit) (_ : DoorSit) : Unit := ()

/-- A memoryless lottery, read as a real behavior. -/
def unitQ (p : DoorSit → Bool → ℝ) (_ : Unit) : DoorSit → Bool → ℝ := p

/-- For a memoryless behavior, `realV` is exactly the metric value `V`. -/
theorem realV_unit (ζ : ℝ) (p : DoorSit → Bool → ℝ) (s : DoorSit) :
    (blockingDoors ζ).realV unitUp (unitQ p) () s () = (blockingDoors ζ).V p () s :=
  OpenHier.realV_plain (blockingDoors_ok ζ) p () s ()

/-- Never blocking has value two at the last choice. -/
theorem V_noBlock_last {ζ : ℝ} (hζ : 0 < ζ) (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).V noBlock () (doorState 1 c up) = 2 := by
  have h := blockingDoors_V_step hζ noBlock 0 c up
  rw [blockingDoors_V_over] at h
  norm_num [noBlock, OpenHier.keepTo] at h
  exact h

/-- At the last choice, expected use with chance `p` has value `1 + (1 − p)^ζ`. -/
theorem V_blockChance_last {ζ : ℝ} (hζ : 0 < ζ) (p : ℝ) (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).V (blockChance p) () (doorState 1 c up) = 1 + (1 - p) ^ ζ := by
  have h := blockingDoors_V_step hζ (blockChance p) 0 c up
  rw [blockingDoors_V_over] at h
  norm_num [blockChance] at h
  exact h

/-- **General one-hierarchy loss formula.** Compared with never using the means, expected use loses
`1 − (1 − p)^ζ` at the last choice.  No second hierarchy is averaged. -/
theorem expected_loss_general {ζ : ℝ} (hζ : 0 < ζ) (p : ℝ) (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).V noBlock () (doorState 1 c up) -
      (blockingDoors ζ).V (blockChance p) () (doorState 1 c up) = 1 - (1 - p) ^ ζ := by
  rw [V_noBlock_last hζ, V_blockChance_last hζ]
  ring

/-- **Proportional loss at `ζ = 1`.** The accounts lose exactly `p`, in the same single hierarchy. -/
theorem expected_loss_proportional (p : ℝ) (c : Bool) (up : DoorSit) :
    (blockingDoors 1).V noBlock () (doorState 1 c up) -
      (blockingDoors 1).V (blockChance p) () (doorState 1 c up) = p := by
  rw [expected_loss_general zero_lt_one]
  simp

/-- The same proportional loss for the real behavior with accounts' memory. -/
theorem realV_expected_loss_proportional (p : ℝ) (c : Bool) (up : DoorSit) :
    (blockingDoors 1).realV unitUp (unitQ noBlock) () (doorState 1 c up) () -
      (blockingDoors 1).realV unitUp (unitQ (blockChance p)) () (doorState 1 c up) () = p := by
  rw [realV_unit, realV_unit]
  exact expected_loss_proportional p c up

/-- At `p = 0` the use lottery is never blocking, so the loss is exactly zero. -/
theorem expected_loss_zero {ζ : ℝ} (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).V noBlock () (doorState 1 c up) -
      (blockingDoors ζ).V (blockChance 0) () (doorState 1 c up) = 0 := by
  rw [blockChance_zero, sub_self]

/-- At `p = 0` the real values themselves agree, not merely their difference by ring normalization. -/
theorem realV_expected_at_zero {ζ : ℝ} (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).realV unitUp (unitQ (blockChance 0)) () (doorState 1 c up) () =
      (blockingDoors ζ).realV unitUp (unitQ noBlock) () (doorState 1 c up) () := by
  rw [blockChance_zero]

/-- The real-value loss at `p = 0` is exactly zero. -/
theorem realV_expected_loss_zero {ζ : ℝ} (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).realV unitUp (unitQ noBlock) () (doorState 1 c up) () -
      (blockingDoors ζ).realV unitUp (unitQ (blockChance 0)) () (doorState 1 c up) () = 0 := by
  rw [blockChance_zero, sub_self]

/-- **The account charge is proportional too.** At `ζ = 1`, one use lottery with chance `p` costs
the share `p/2` of the value `2` under the no-blocking plan. -/
theorem personLoss_blockChance (p : ℝ) (hp₀ : 0 ≤ p) (c : Bool) (up : DoorSit) :
    (blockingDoors 1).personLoss (fun _ => false) () (doorState 1 c up)
      (blockChance p (doorState 1 c up)) = p / 2 := by
  have hstep₀ := blockingDoors_personStep (ζ := (1 : ℝ)) zero_lt_one
    (blockChance p (doorState 1 c up)) 0 c up ((blockingDoors 1).V noBlock ())
  simp only [Nat.zero_add] at hstep₀
  rw [blockingDoors_V_over] at hstep₀
  have hstep : (blockingDoors 1).personStep () (blockChance p (doorState 1 c up))
      (doorState 1 c up) ((blockingDoors 1).V noBlock ()) = 2 - p := by
    simp only [blockChance, Bool.false_eq_true, ite_false, Real.rpow_one] at hstep₀
    linarith
  rw [OpenHier.personLoss, hstep, V_noBlock_last zero_lt_one]
  have harg : 1 - (2 - p) / 2 = p / 2 := by
    field_simp
    ring
  rw [harg]
  exact max_eq_right (by linarith)

/-- Sure blocking has the floor value one at the last choice. -/
theorem V_blockChance_one_last {ζ : ℝ} (hζ : 0 < ζ) (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).V (blockChance 1) () (doorState 1 c up) = 1 := by
  rw [V_blockChance_last hζ]
  simp [Real.zero_rpow hζ.ne']

/-- Soundness gives the floor `1 ≤ V` for every lawful behavior. -/
theorem one_le_V_of_laws {ζ : ℝ} (hζ : 0 < ζ) {p : DoorSit → Bool → ℝ}
    (hp : (blockingDoors ζ).Laws p) (s : DoorSit) :
    1 ≤ (blockingDoors ζ).V p () s :=
  OpenHier.one_le_V (blockingDoors_ok ζ) (blockingDoors_sound hζ) hp () s

/-- **Worst-case attainment.** Sure blocking attains the least value among all lawful lotteries at
the last choice; this is a minimum over behaviors in the one hierarchy, not a terminal-only claim. -/
theorem blockChance_one_isLeast {ζ : ℝ} (hζ : 0 < ζ) {p : DoorSit → Bool → ℝ}
    (hp : (blockingDoors ζ).Laws p) (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).V (blockChance 1) () (doorState 1 c up) ≤
      (blockingDoors ζ).V p () (doorState 1 c up) := by
  rw [V_blockChance_one_last hζ]
  exact one_le_V_of_laws hζ hp _

/-- The attained worst value is one for the real behavior as well. -/
theorem realV_blockChance_one_last {ζ : ℝ} (hζ : 0 < ζ) (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).realV unitUp (unitQ (blockChance 1)) () (doorState 1 c up) () = 1 := by
  rw [realV_unit, V_blockChance_one_last hζ]

/-- **Worst-case attainment for `realV`.** Every lawful real behavior has value at least the value
of sure blocking, namely one. -/
theorem realV_blockChance_one_isLeast {ζ : ℝ} (hζ : 0 < ζ) {p : DoorSit → Bool → ℝ}
    (hp : (blockingDoors ζ).Laws p) (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).realV unitUp (unitQ (blockChance 1)) () (doorState 1 c up) () ≤
      (blockingDoors ζ).realV unitUp (unitQ p) () (doorState 1 c up) () := by
  rw [realV_unit, realV_unit]
  exact blockChance_one_isLeast hζ hp c up

/-- With one person, aggregate power is the individual level. -/
theorem blockingDoors_P_eq_levelI {ζ : ℝ} (p : DoorSit → Bool → ℝ) (s : DoorSit) :
    (blockingDoors ζ).P p s = levelI ζ ((blockingDoors ζ).V p () s) := by
  rw [OpenHier.P_eq]
  change levelP 1 (fun _ : Unit => (1 : ℝ))
    (fun _ => levelI ζ ((blockingDoors ζ).V p () s)) = _
  rw [levelP_const one_ne_zero]
  simp

/-- **Nothing is left in the worst case, in power units.** Sure blocking has `V = 1`, hence
`levelI ζ V = 0` and aggregate power zero. -/
theorem blockingDoors_worst_power_eq_zero {ζ : ℝ} (hζ : 0 < ζ) (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).P (blockChance 1) (doorState 1 c up) = 0 := by
  rw [blockingDoors_P_eq_levelI, V_blockChance_one_last hζ]
  simp [levelI, Real.logb_one]

/-- The same zero worst-case power for the real behavior with memory. -/
theorem realP_blockChance_one_worst_eq_zero {ζ : ℝ} (hζ : 0 < ζ) (c : Bool) (up : DoorSit) :
    (blockingDoors ζ).realP unitUp (unitQ (blockChance 1)) (doorState 1 c up) () = 0 := by
  change (blockingDoors ζ).realP unitUp (fun (_ : Unit) => blockChance 1)
    (doorState 1 c up) () = 0
  rw [OpenHier.realP_plain (blockingDoors_ok ζ) (blockChance 1) (doorState 1 c up) ()]
  exact blockingDoors_worst_power_eq_zero hζ c up

/-- The half-chance small case attains loss `1/2`. -/
theorem expected_loss_half (c : Bool) (up : DoorSit) :
    (blockingDoors 1).V noBlock () (doorState 1 c up) -
      (blockingDoors 1).V (blockChance (1 / 2)) () (doorState 1 c up) = 1 / 2 := by
  exact expected_loss_proportional (1 / 2) c up

/-- **Why the sound worst case is zero power, not zero `V`.** Every lawful value in every sound
hierarchy is at least one, so a literal zero-value worst-case theorem would contradict soundness. -/
theorem V_ne_zero_of_sound {N : OpenHier H A Ar ι St} (hN : N.Ok) (hS : N.Sound)
    {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (h : H) (s : Sit ι St) : N.V p h s ≠ 0 :=
  ne_of_gt (zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp h s))

/-- The same obstruction for a memoryless real behavior. -/
theorem realV_ne_zero_of_sound {N : OpenHier H A Ar ι St} (hN : N.Ok) (hS : N.Sound)
    {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (h : H) (s : Sit ι St) :
    N.realV (fun (_ : Unit) _ => ()) (fun (_ : Unit) => p) h s () ≠ 0 := by
  rw [OpenHier.realV_plain hN p h s ()]
  exact V_ne_zero_of_sound hN hS hp h s

/-! ### The same model as a one-robot team -/

/-- Identify a Boolean action with the joint action of one robot. -/
def blockActionEquiv : Bool ≃ (Unit → Bool) where
  toFun b _ := b
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := by
    funext i
    cases i
    rfl

/-- The blocking hierarchy with the joint-action type required by `Team`. -/
noncomputable def teamHier (ζ : ℝ) : OpenHier Unit Unit (Unit → Bool) Unit (Pile.One (ℕ × Bool)) :=
  (blockingDoors ζ).relabelActions blockActionEquiv

/-- Lawfulness is preserved by the action relabelling. -/
theorem teamHier_ok (ζ : ℝ) : (teamHier ζ).Ok :=
  (blockingDoors_ok ζ).relabelActions blockActionEquiv

/-- Soundness is preserved by the action relabelling. -/
theorem teamHier_sound {ζ : ℝ} (hζ : 0 < ζ) : (teamHier ζ).Sound :=
  (blockingDoors_sound hζ).relabelActions blockActionEquiv

/-- The value is unchanged by the action relabelling. -/
theorem teamHier_V (ζ : ℝ) (p : DoorSit → Bool → ℝ) (s : DoorSit) :
    (teamHier ζ).V (OpenHier.relabelActionsPolicy p blockActionEquiv) () s =
      (blockingDoors ζ).V p () s :=
  OpenHier.V_relabelActions (blockingDoors_ok ζ) blockActionEquiv p () s

/-- A minimal proposal for the team wrapper.  Its principal aims at the unblocked next state. -/
noncomputable def blockingProposal {Ar : Type}
    (N : OpenHier Unit Unit Ar Unit (Pile.One (ℕ × Bool))) :
    HierProposal Unit Unit Ar Unit Unit Unit Unit (Pile.One (ℕ × Bool)) where
  hier := N
  types := ∅
  belief _ _ := 0
  given _ i x a := (N.base.model i).moveLawOf x a
  gain _ _ := 0
  rate := 1
  edgeGain _ _ := 0
  principal := ()
  goal _ := ()
  aim _ _ x _ := (none, (x.1 - 1, false))
  met _ _ := false
  enough _ := 0
  orders _ _ := [()]
  ordered i x a _ := (N.base.model i).moveLawOf x a
  cells := []
  harmful _ := false

/-- The minimal proposal is lawful when its chosen aim is on the menu of waypoints. -/
theorem blockingProposal_ok {Ar : Type} {N : OpenHier Unit Unit Ar Unit (Pile.One (ℕ × Bool))}
    (hN : N.Ok)
    (hways : ∀ (i : Unit) (x : ℕ × Bool) (up : DoorSit), N.Moves (⟨i, x⟩ :: up) →
      (none, (x.1 - 1, false)) ∈ (N.base.model i).ways () x) :
    (blockingProposal N).Ok where
  hier := hN
  given θ hθ := by simp [blockingProposal] at hθ
  aim _ i x up hs := hways i x up hs

/-- The unblocked aim is available in the relabelled door hierarchy. -/
theorem teamHier_unblocked_aim (ζ : ℝ) (i : Unit) (x : ℕ × Bool) (up : DoorSit)
    (_hs : (teamHier ζ).Moves (⟨i, x⟩ :: up)) :
    (none, (x.1 - 1, false)) ∈ ((teamHier ζ).base.model i).ways () x := by
  simp [teamHier, blockingDoors, Doors.doors]

/-- **The one-robot team for the one-hierarchy blocking example.** -/
noncomputable def oneTeam (ζ : ℝ) : Team Unit Unit Unit Bool Unit Unit Unit Unit (Pile.One (ℕ × Bool)) where
  hier := teamHier ζ
  menu _ _ := Finset.univ
  own _ := blockingProposal (teamHier ζ)
  strengths _ := ⟨0, 0, fun _ => 0, 0, 0⟩

/-- A move in the relabelled team hierarchy has a positive door countdown. -/
theorem teamHier_of_moves {ζ : ℝ} {s : DoorSit} (hs : (teamHier ζ).Moves s) :
    ∃ t c up, s = doorState (t + 1) c up := by
  match s with
  | [] => exact absurd hs.2 (by simp [Hierarchy.atEdge])
  | ⟨_, (0, c)⟩ :: up =>
      exact absurd hs.2 (by simp [teamHier, blockingDoors, Doors.doors, Hierarchy.atEdge])
  | ⟨_, (t + 1, c)⟩ :: up => exact ⟨t, c, up, rfl⟩

/-- The one-robot team is lawful. -/
theorem oneTeam_ok (ζ : ℝ) : (oneTeam ζ).Ok where
  hier := teamHier_ok ζ
  robot _ := blockingProposal_ok (teamHier_ok ζ) (teamHier_unblocked_aim ζ)
  menu s hs := by
    obtain ⟨t, c, up, rfl⟩ := teamHier_of_moves hs
    classical
    change (teamHier ζ).base.menuAt (doorState (t + 1) c up) =
      Fintype.piFinset (fun _ : Unit => (Finset.univ : Finset Bool))
    rw [show (teamHier ζ).base.menuAt (doorState (t + 1) c up) =
      ((blockingDoors ζ).base.menuAt (doorState (t + 1) c up)).map
        blockActionEquiv.toEmbedding from
        OpenHier.relabelActions.menuAt _ _ _]
    have hmenu : (blockingDoors ζ).base.menuAt (doorState (t + 1) c up) = Finset.univ := by
      simp [doorState, blockingDoors, Doors.doors, Hierarchy.menuAt]
    rw [hmenu, Finset.map_univ_equiv, Fintype.piFinset_univ]

/-- Account memory for the one robot and its single account. -/
abbrev TeamMemory := Unit → Unit → ℕ

/-- A behavior with lottery `p` and zero payment. -/
def teamBehavior (p : DoorSit → Bool → ℝ) (_ : TeamMemory) (s : DoorSit) (_ : Unit) :
    (Bool → ℝ) × (Unit → ℕ) :=
  (p s, fun _ => 0)

/-- Zero payment makes the joint `Team.lots` lottery exactly the relabelled lottery `p`. -/
theorem teamLots_behavior (p : DoorSit → Bool → ℝ) :
    Team.lots (teamBehavior p) = fun (_ : TeamMemory) (s : DoorSit) =>
      OpenHier.relabelActionsPolicy p blockActionEquiv s := by
  funext m s a
  simp [Team.lots, teamBehavior, Constrained.joint, OpenHier.relabelActionsPolicy,
    blockActionEquiv]

/-- The real value of the team behavior is the value of the same relabelled hierarchy. -/
theorem teamRealV_behavior (ζ : ℝ) (p : DoorSit → Bool → ℝ) (s : DoorSit) (m : TeamMemory) :
    (oneTeam ζ).hier.realV (Team.spent (teamBehavior p)) (Team.lots (teamBehavior p)) () s m =
      (teamHier ζ).V (OpenHier.relabelActionsPolicy p blockActionEquiv) () s := by
  rw [teamLots_behavior]
  exact OpenHier.realV_plain (teamHier_ok ζ) _ () s m

/-- **Team corollary: expected loss is exactly `p` at `ζ = 1`.** This uses `Team.spent` and
`Team.lots`, with zero payments, in the same one hierarchy. -/
theorem teamRealV_expected_loss_proportional (p : ℝ) (c : Bool) (up : DoorSit) (m : TeamMemory) :
    (oneTeam 1).hier.realV (Team.spent (teamBehavior noBlock)) (Team.lots (teamBehavior noBlock))
        () (doorState 1 c up) m -
      (oneTeam 1).hier.realV (Team.spent (teamBehavior (blockChance p)))
        (Team.lots (teamBehavior (blockChance p))) () (doorState 1 c up) m = p := by
  rw [teamRealV_behavior, teamRealV_behavior, teamHier_V, teamHier_V]
  exact expected_loss_proportional p c up

/-- With one person, the team's aggregate power is the individual level. -/
theorem teamHier_P_eq_levelI {ζ : ℝ}
    (p : DoorSit → (Unit → Bool) → ℝ) (s : DoorSit) :
    (teamHier ζ).P p s = levelI ζ ((teamHier ζ).V p () s) := by
  rw [OpenHier.P_eq]
  change levelP 1 (fun _ : Unit => (1 : ℝ))
    (fun _ => levelI ζ ((teamHier ζ).V p () s)) = _
  rw [levelP_const one_ne_zero]
  simp

/-- The real aggregate power of a memoryless team behavior is its metric power. -/
theorem teamRealP_behavior (ζ : ℝ) (p : DoorSit → Bool → ℝ) (s : DoorSit) (m : TeamMemory) :
    (oneTeam ζ).hier.realP (Team.spent (teamBehavior p)) (Team.lots (teamBehavior p)) s m =
      (teamHier ζ).P (OpenHier.relabelActionsPolicy p blockActionEquiv) s := by
  rw [teamLots_behavior]
  exact OpenHier.realP_plain (teamHier_ok ζ) _ s m

/-- **Team corollary: the worst conduct leaves zero real power.** -/
theorem teamRealP_worst_eq_zero {ζ : ℝ} (hζ : 0 < ζ) (c : Bool) (up : DoorSit)
    (m : TeamMemory) :
    (oneTeam ζ).hier.realP (Team.spent (teamBehavior (blockChance 1)))
      (Team.lots (teamBehavior (blockChance 1))) (doorState 1 c up) m = 0 := by
  rw [teamRealP_behavior, teamHier_P_eq_levelI, teamHier_V, V_blockChance_one_last hζ]
  simp [levelI, Real.logb_one]

end SafeAgents.FleetDominationOneHierarchy
