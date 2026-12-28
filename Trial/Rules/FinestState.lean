import Trial.Rules.ClosedSits

/-!
# In a proper situation only the state of the finest model matters

A situation of a hierarchy is a chain of states, from the finest model up to the root. In an
ordinary hierarchy an exit drops the state of the model above and draws a new one, by a law that
reads the exit only. So nothing that comes later depends on the states higher up in the chain. This
file proves it for proper situations (`Hierarchy.IsSit`) in a tree of models.

* `V_finest`, `VL_finest`: if what the robot does depends on the finest state only, so do the power
  of each person and the long-term power.
* `consistent_finest`: the soft rule is such a behaviour. `finest_state`: so there is one count for
  each person, one long-term count and one choice of the robot for each state of each model. The
  work to compute the metric grows with the sum of the sizes of the models, not with their product.
* `withForecast`, `own_forecast`: the laws of each model can be those under the soft rule itself. In
  the hierarchy with these laws, the metric of the published note is the given one, and the soft
  rule that one reads off this metric is the behaviour behind the laws. So the soft rule is its own
  forecast, and no copies of models are needed for it. `own_forecast_iff`: no other forecast is.

If the place where a model was entered is to matter, see `ChainHier.lean`.
-/

namespace SafeAgents.OpenHier

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- **Two proper situations with the same finest state do the same next.** Either no hand-over is
due in either of them, and if the play has ended they are equal; or the finest model of the next
situation and the law of its state are the same.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `ht`: the models form a tree
* `ix`, `up`, `up'`: the finest state and the two chains above it (implicit)
* `h1`, `h2`: both situations are proper

The result is this alternative. -/
theorem hand_twin (ht : N.base.IsTree) {ix : Σ i, St i} {up up' : Sit ι St}
    (h1 : N.base.IsSit (ix :: up)) (h2 : N.base.IsSit (ix :: up')) :
    (N.base.hand (ix :: up) = none ∧ N.base.hand (ix :: up') = none ∧
      (N.base.atEdge (ix :: up) = true → up = up')) ∨
    ∃ (j : ι) (μ : Meas ℝ (St j)) (u u' : Sit ι St),
      N.base.hand (ix :: up) = some (Meas.map (fun x => (⟨j, x⟩ : Σ i, St i) :: u) μ) ∧
        N.base.hand (ix :: up') = some (Meas.map (fun x => (⟨j, x⟩ : Σ i, St i) :: u') μ) := by
  rw [hand_cons, hand_cons]
  by_cases hx : (N.base.model ix.1).terminal ix.2 = true
  · rw [ite_eq_left hx, ite_eq_left hx]
    cases up with
    | nil =>
      cases up' with
      | nil => exact Or.inl ⟨rfl, rfl, fun _ => rfl⟩
      | cons jy up' =>
        obtain ⟨⟨μ, hμ⟩, -⟩ := h2
        exact absurd h1 (ht.enter_child _ _ _ hμ).2
    | cons jy up =>
      cases up' with
      | nil =>
        obtain ⟨⟨μ, hμ⟩, -⟩ := h1
        exact absurd h2 (ht.enter_child _ _ _ hμ).2
      | cons jz up' => exact Or.inr ⟨_, N.base.exit ix.1 ix.2, up, up', rfl, rfl⟩
  · rw [ite_eq_right hx, ite_eq_right hx]
    cases he : N.base.enter ix.1 ix.2 with
    | none =>
      exact Or.inl ⟨by rw [enterStep, he]; rfl, by rw [enterStep, he]; rfl, fun h => absurd h hx⟩
    | some cμ =>
      exact Or.inr ⟨cμ.1, cμ.2, ix :: up, ix :: up', by rw [enterStep, he]; rfl,
        by rw [enterStep, he]; rfl⟩

/-- **What the robot does depends on the finest state only**, in proper situations with a rank below
a number.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `N`: the hierarchy
* `p`: the behaviour
* `n`: the number

The result is a proposition. -/
def ReadsFinest (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ) (n : ℕ) : Prop :=
  ∀ ix up up', N.base.IsSit (ix :: up) → N.base.IsSit (ix :: up') → N.Moves (ix :: up) →
    N.base.rank (ix :: up) < n → p (ix :: up) = p (ix :: up')

/-- the states after a hand-over have a lower rank and are proper.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `hN`, `ht`: its laws, and that the models form a tree
* `s`, `hs`: a proper situation (implicit)
* `j`, `μ`, `u`, `hμ`: its hand-over: the next finest model, the law of its state, and the chain
  above it (implicit)
* `x`, `hx`: a possible state

The result: both properties. -/
theorem hand_next (hN : N.Ok) (ht : N.base.IsTree) {s : Sit ι St} (hs : N.base.IsSit s) {j : ι}
    {μ : Meas ℝ (St j)} {u : Sit ι St}
    (hμ : N.base.hand s = some (Meas.map (fun x => (⟨j, x⟩ : Σ i, St i) :: u) μ)) {x : St j}
    (hx : x ∈ μ.support) : N.base.rank ((⟨j, x⟩ : Σ i, St i) :: u) < N.base.rank s ∧
      N.base.IsSit ((⟨j, x⟩ : Σ i, St i) :: u) := by
  have h1 : ((⟨j, x⟩ : Σ i, St i) :: u) ∈
      (Meas.map (fun x => (⟨j, x⟩ : Σ i, St i) :: u) μ).support :=
    mem_support_map (fun y y' hy => eq_of_heq (Sigma.mk.inj (List.cons.inj hy).1).2) hx
  exact ⟨hN.hand s _ hμ _ h1, (closed_isSit ht).hand s _ hs hμ _ h1⟩

/-- **The power of a person depends on the finest state only**, if what the robot does does.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `hN`, `ht`: its laws, and that the models form a tree
* `p`, `n`, `hp`: a behaviour that reads the finest state only, below the rank `n`
* `h`: the person
* `ix`, `up`, `up'`, `h1`, `h2`: two proper situations with the same finest state
* `hn`: the first one has a rank below `n`

The result: the counts are equal. -/
theorem V_finest (hN : N.Ok) (ht : N.base.IsTree) {p : Sit ι St → Ar → ℝ} {n : ℕ}
    (hp : N.ReadsFinest p n) (h : H) (ix : Σ i, St i) (up up' : Sit ι St)
    (h1 : N.base.IsSit (ix :: up)) (h2 : N.base.IsSit (ix :: up'))
    (hn : N.base.rank (ix :: up) < n) : N.V p h (ix :: up) = N.V p h (ix :: up') := by
  induction hk : N.base.rank (ix :: up) using Nat.strong_induction_on generalizing ix up up' with
  | _ k ih =>
    rcases hand_twin ht h1 h2 with ⟨a1, a2, a3⟩ | ⟨j, μ, u, u', a1, a2⟩
    · cases he : N.base.atEdge (ix :: up) with
      | true => rw [a3 he]
      | false =>
        have hx : (N.base.model ix.1).terminal ix.2 = false := he
        rw [V_move hN p h a1 hx, V_move hN p h a2 hx, hp ix up up' h1 h2 ⟨a1, he⟩ hn]
        refine congrArg (1 + ·) (Finset.sum_congr rfl fun y hy => ?_)
        have hw := hN.way ix.1 ix.2 up a1 hx h y hy
        rw [ih _ (hk ▸ hw) ⟨ix.1, y.2⟩ up up' (isSit_state h1 _) (isSit_state h2 _) (hw.trans hn)
          rfl]
    · rw [V_hand hN p h a1, V_hand hN p h a2, Meas.expect_map, Meas.expect_map]
      refine Meas.expect_congr fun x hx => ?_
      obtain ⟨b1, b2⟩ := hand_next hN ht h1 a1 hx
      exact ih _ (hk ▸ b1) ⟨j, x⟩ u u' b2 (hand_next hN ht h2 a2 hx).2 (b1.trans hn) rfl

/-- **So does the long-term count.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `hN`, `ht`: the laws of the hierarchy, and that the models form a tree
* `p`, `n`, `hp`: a behaviour that reads the finest state only, below the rank `n`
* `ix`, `up`, `up'`, `h1`, `h2`: two proper situations with the same finest state
* `hn`: the first one has a rank below `n`

The result: the values of `V_L` are equal. -/
theorem VL_finest [Fintype H] (hN : N.Ok) (ht : N.base.IsTree) {p : Sit ι St → Ar → ℝ} {n : ℕ}
    (hp : N.ReadsFinest p n) (ix : Σ i, St i) (up up' : Sit ι St)
    (h1 : N.base.IsSit (ix :: up)) (h2 : N.base.IsSit (ix :: up'))
    (hn : N.base.rank (ix :: up) < n) : N.VL p (ix :: up) = N.VL p (ix :: up') := by
  induction hk : N.base.rank (ix :: up) using Nat.strong_induction_on generalizing ix up up' with
  | _ k ih =>
    rcases hand_twin ht h1 h2 with ⟨a1, a2, a3⟩ | ⟨j, μ, u, u', a1, a2⟩
    · cases he : N.base.atEdge (ix :: up) with
      | true => rw [a3 he]
      | false =>
        have hx : (N.base.model ix.1).terminal ix.2 = false := he
        have e : N.P p (ix :: up) = N.P p (ix :: up') := by
          rw [P_eq, P_eq]
          exact congrArg _ (funext fun h => by rw [V_finest hN ht hp h ix up up' h1 h2 hn])
        rw [VL_move hN p a1 hx, VL_move hN p a2 hx, hp ix up up' h1 h2 ⟨a1, he⟩ hn, e]
        refine Finset.sum_congr rfl fun a ha => congrArg _ (Meas.expect_congr fun k hk' => ?_)
        have hw := hN.act ix.1 ix.2 up a1 hx a ha k hk'
        rw [ih _ (hk ▸ hw) ⟨ix.1, k.2⟩ up up' (isSit_state h1 _) (isSit_state h2 _) (hw.trans hn)
          rfl]
    · rw [VL_hand hN p a1, VL_hand hN p a2, Meas.expect_map, Meas.expect_map]
      refine Meas.expect_congr fun x hx => ?_
      obtain ⟨b1, b2⟩ := hand_next hN ht h1 a1 hx
      exact ih _ (hk ▸ b1) ⟨j, x⟩ u u' b2 (hand_next hN ht h2 a2 hx).2 (b1.trans hn) rfl

/-- **The soft rule depends on the finest state only.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `hN`, `ht`: the laws of the hierarchy, and that the models form a tree
* `p`, `hp`: the behaviour of the robot follows the soft rule
* `n`: a number

The result is `ReadsFinest` for every `n`. -/
theorem consistent_finest [Fintype H] (hN : N.Ok) (ht : N.base.IsTree) {p : Sit ι St → Ar → ℝ}
    (hp : N.Consistent p) (n : ℕ) : N.ReadsFinest p n := by
  intro ix up up' h1 h2 hs hn
  induction hk : N.base.rank (ix :: up) using Nat.strong_induction_on generalizing ix up up' with
  | _ k ih =>
    have hs' : N.Moves (ix :: up') := by
      rcases hand_twin ht h1 h2 with ⟨_, a2, _⟩ | ⟨j, μ, u, u', a1, _⟩
      · exact ⟨a2, hs.2⟩
      · exact absurd (hs.1.symm.trans a1) (by simp)
    have hl : N.ReadsFinest p k := fun iy v v' b1 b2 b3 b4 =>
      ih _ b4 iy v v' b1 b2 b3 (b4.trans (hk ▸ hn)) rfl
    have hp' := consistentOn_univ.2 hp
    funext a
    rw [hp' _ trivial hs a, hp' _ trivial hs' a]
    refine softRule_on (fun c hc => ?_) a
    rw [Q_eq hN, Q_eq hN]
    refine congrArg _ (Meas.expect_congr fun y hy => ?_)
    exact VL_finest hN ht hl ⟨ix.1, y.2⟩ up up' (isSit_state h1 _) (isSit_state h2 _)
      (hk ▸ hN.act ix.1 ix.2 up hs.1 hs.2 c hc y hy)

open Classical in
/-- **A proper situation with a given finest state**, if there is one: the first chain above it that
one finds.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `N`: the hierarchy
* `ix`: the finest state

The result is a situation with this finest state. -/
noncomputable def example_above (N : OpenHier H A Ar ι St) (ix : Σ i, St i) : Sit ι St :=
  if h : ∃ up, N.base.IsSit (ix :: up) then ix :: h.choose else [ix]

/-- the chosen situation is proper if some proper one has this finest state.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `ix`, `up`, `hs`: a proper situation

The result: the chosen situation is proper, and `ix` is its finest state. -/
theorem example_above_spec {ix : Σ i, St i} {up : Sit ι St} (hs : N.base.IsSit (ix :: up)) :
    ∃ u, N.example_above ix = ix :: u ∧ N.base.IsSit (ix :: u) := by
  have h : ∃ up, N.base.IsSit (ix :: up) := ⟨up, hs⟩
  exact ⟨h.choose, by rw [example_above, dite_eq_left h], h.choose_spec⟩

/-- **One number for each state of each model is enough.** If the robot follows the soft rule, there
is one count for each person, one long-term count and one choice of the robot for each state of each
model, whatever lies above it.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `hN`, `ht`: the laws of the hierarchy, and that the models form a tree
* `p`, `hp`: the behaviour of the robot follows the soft rule

The result: functions `v`, `l` and `q` of the finest state that give the metric and the behaviour in
every proper situation. -/
theorem finest_state [Fintype H] (hN : N.Ok) (ht : N.base.IsTree) {p : Sit ι St → Ar → ℝ}
    (hp : N.Consistent p) : ∃ (v : H → (Σ i, St i) → ℝ) (l : (Σ i, St i) → ℝ)
      (q : (Σ i, St i) → Ar → ℝ), ∀ ix up, N.base.IsSit (ix :: up) →
        (∀ h, N.V p h (ix :: up) = v h ix) ∧ N.VL p (ix :: up) = l ix ∧
          (N.Moves (ix :: up) → p (ix :: up) = q ix) := by
  refine ⟨fun h ix => N.V p h (N.example_above ix), fun ix => N.VL p (N.example_above ix),
    fun ix => p (N.example_above ix), fun ix up hs => ?_⟩
  obtain ⟨u, e, hu⟩ := example_above_spec hs
  have hr := consistent_finest hN ht hp (N.base.rank (ix :: up) + 1)
  have hl := Nat.lt_succ_self (N.base.rank (ix :: up))
  dsimp only
  rw [e]
  exact ⟨fun h => V_finest hN ht hr h ix up u hs hu hl, VL_finest hN ht hr ix up u hs hu hl,
    fun hm => hr ix up u hs hu hm hl⟩

/-! ### The soft rule is its own forecast -/

/-- **The hierarchy with a forecast of the robot**: the laws of each model are the means over the
robot's action, with the probabilities that the forecast gives in each state.

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `N`: the hierarchy
* `q`: the forecast: a weight for each state of each model and each action

The result is the same hierarchy with these laws. -/
noncomputable def withForecast (N : OpenHier H A Ar ι St) (q : (Σ i, St i) → Ar → ℝ) :
    OpenHier H A Ar ι St :=
  { N with
    base :=
      { N.base with
        model := fun i =>
          { N.base.model i with
            aimLaw := fun h x y => ∑ a ∈ (N.base.model i).robotMenu x,
              q ⟨i, x⟩ a • N.aimOf i h x y a
            moveLaw := fun x => ∑ a ∈ (N.base.model i).robotMenu x,
              q ⟨i, x⟩ a • (N.base.model i).moveLawOf x a } } }

/-- the behaviour that does in every situation what the forecast says for its finest state.

* `Ar`, `ι`, `St`: the actions, the names of the models and their states (implicit)
* `q`: the forecast
* the last arguments: the situation and the action

The result is a weight. -/
def asForecast (q : (Σ i, St i) → Ar → ℝ) : Sit ι St → Ar → ℝ
  | [], _ => 0
  | ix :: _, a => q ix a

/-- a hierarchy with a forecast has the same laws.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `hN`: its laws
* `q`: the forecast

The result is `OpenHier.Ok`. -/
theorem withForecast_ok (hN : N.Ok) (q : (Σ i, St i) → Ar → ℝ) : (N.withForecast q).Ok where
  hand := hN.hand
  way := hN.way
  act := hN.act
  menu := hN.menu

/-- the moves under a forecast lower the rank.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `hN`: its laws
* `q`: the forecast

The result is `Hierarchy.FlowLaw`. -/
theorem withForecast_flow (hN : N.Ok) (q : (Σ i, St i) → Ar → ℝ) :
    (N.withForecast q).base.FlowLaw := by
  classical
  intro i x up hs hx k hk
  have hk' : k ∈ (∑ a ∈ (N.base.model i).robotMenu x,
      q ⟨i, x⟩ a • (N.base.model i).moveLawOf x a).support := hk
  obtain ⟨a, ha, h1⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hk')
  exact hN.act i x up hs hx a ha k (Finsupp.support_smul h1)

/-- the behaviour that follows the forecast is inside the laws.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `q`: the forecast

The result is `OpenHier.Inside`. -/
theorem withForecast_inside (q : (Σ i, St i) → Ar → ℝ) :
    (N.withForecast q).Inside (asForecast q) := fun _ _ _ _ => ⟨rfl, fun _ _ _ => rfl⟩

/-- the soft rule that one reads off the metric with a forecast is the soft rule for a robot that
follows this forecast.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `hN`: the laws of the hierarchy
* `q`: the forecast
* `s`: a situation
* `a`: an action

The result is the equation. -/
theorem forecast_pi [Fintype H] (hN : N.Ok) (q : (Σ i, St i) → Ar → ℝ) (s : Sit ι St) (a : Ar) :
    (N.withForecast q).base.metricPi N.par N.edgeV N.edgeVL s a =
      softRule (N.base.menuAt s) N.par.β (N.Q (asForecast q) s) a := by
  refine (softRule_on (fun c _ => ?_) a : softRule ((N.withForecast q).base.menuAt s) N.par.β _ a =
    softRule ((N.withForecast q).base.menuAt s) N.par.β _ a)
  cases s with
  | nil => rfl
  | cons ix up =>
    rw [Q_eq hN]
    refine congrArg (levelL N.par.η) (Meas.expect_congr fun k _ => ?_)
    refine ((N.withForecast q).base.lowCount_settle hN.hand (withForecast_flow hN q) _ _ _ _
      _).symm.trans ?_
    exact (VL_given (withForecast_ok hN q) (withForecast_flow hN q) (withForecast_inside q) _).symm

/-- **There is exactly one forecast that is its own soft rule.** Take a forecast of what the robot
does in each state of each model, and the hierarchy with this forecast in its laws. The soft rule
that one reads off its metric is the forecast, wherever the robot chooses in a proper situation, if
and only if the forecast is the behaviour that follows the soft rule.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `hN`, `ht`: the laws of the hierarchy, and that the models form a tree
* `p`, `hp`: the behaviour that follows the soft rule (`OpenHier.consistent_exactly_one`)
* `q`: a forecast

The result is the equivalence. -/
theorem own_forecast_iff [Fintype H] (hN : N.Ok) (ht : N.base.IsTree) {p : Sit ι St → Ar → ℝ}
    (hp : N.Consistent p) (q : (Σ i, St i) → Ar → ℝ) :
    (∀ ix up, N.base.IsSit (ix :: up) → N.Moves (ix :: up) → ∀ a,
      q ix a = (N.withForecast q).base.metricPi N.par N.edgeV N.edgeVL (ix :: up) a) ↔
        ∀ ix up, N.base.IsSit (ix :: up) → N.Moves (ix :: up) → q ix = p (ix :: up) := by
  have h := consistentOn_iff hN (closed_isSit ht) hp (asForecast q)
  constructor
  · intro h1 ix up hs hm
    refine h.1 (fun s hs hm a => ?_) _ hs hm
    cases s with
    | nil => exact hs.elim
    | cons ix up => exact (h1 ix up hs hm a).trans (forecast_pi hN q _ a)
  · intro h1 ix up hs hm a
    refine (h.2 (fun s hs hm => ?_) _ hs hm a).trans (forecast_pi hN q _ a).symm
    cases s with
    | nil => exact hs.elim
    | cons ix up => exact h1 ix up hs hm

/-- **The soft rule is its own forecast.** In a tree of models there is a forecast of what the robot
does in each state of each model, such that the following holds in every proper situation of the
hierarchy with this forecast in its laws. The metric of the published note, `metricV` and
`metricVL`, is the metric for a robot that follows the soft rule. And where the robot chooses, the
soft rule that one reads off this metric, `metricPi`, is the forecast.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `hN`, `ht`: the laws of the hierarchy, and that the models form a tree
* `p`, `hp`: the behaviour that follows the soft rule (`OpenHier.consistent_exactly_one`)

The result is the forecast with these properties. -/
theorem own_forecast [Fintype H] (hN : N.Ok) (ht : N.base.IsTree) {p : Sit ι St → Ar → ℝ}
    (hp : N.Consistent p) : ∃ q : (Σ i, St i) → Ar → ℝ, ∀ ix up, N.base.IsSit (ix :: up) →
      (∀ h, (N.withForecast q).base.metricV N.par N.edgeV h (ix :: up) = N.V p h (ix :: up)) ∧
      (N.withForecast q).base.metricVL N.par N.edgeV N.edgeVL (ix :: up) = N.VL p (ix :: up) ∧
      (N.Moves (ix :: up) → ∀ a, q ix a = p (ix :: up) a ∧
        q ix a = (N.withForecast q).base.metricPi N.par N.edgeV N.edgeVL (ix :: up) a) := by
  obtain ⟨v, l, q, h⟩ := finest_state hN ht hp
  have hN' := withForecast_ok hN q
  have hi := withForecast_inside (N := N) q
  have hq : ∀ s, N.base.IsSit s → N.Moves s → asForecast q s = p s := fun s hs hm => by
    cases s with
    | nil => exact hs.elim
    | cons ix up => exact ((h ix up hs).2.2 hm).symm
  refine ⟨q, fun ix up hs => ⟨fun j => ?_, ?_, fun hm a => ⟨by rw [(h ix up hs).2.2 hm], ?_⟩⟩⟩
  · exact (V_given hN' hi j _).symm.trans
      (V_on hN (closed_isSit ht) (fun s h1 h2 _ => hq s h1 h2) j _ hs (Nat.lt_succ_self _))
  · exact (VL_given hN' (withForecast_flow hN q) hi _).symm.trans
      (VL_on hN (closed_isSit ht) (fun s h1 h2 _ => hq s h1 h2) _ hs (Nat.lt_succ_self _))
  · exact (own_forecast_iff hN ht hp q).2 (fun ix up hs hm => ((h ix up hs).2.2 hm).symm) ix up hs
      hm a

end SafeAgents.OpenHier
