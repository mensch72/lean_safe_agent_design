import Trial.Rules.ClosedSits

/-!
# The soft rule on a hierarchy, for any present lack of power

The published note adds up over time the lack of power `2^(−η P(u))` of all persons in the
situations `u` to come, and its rule weighs an action by a power of the long-term lack that is
expected after it. Other metrics put another number in the place of `2^(−η P(u))`: a mean over
persons instead of a sum, a sum over those who live, or numbers of persons that depend on the
situation. The number may also depend on the situation `s` in which the robot evaluates it, for
example if only those count who live now.

* `Lack`: any such number, as a function of the policy, of `s` and of `u`, that reads the policy
  from `u` on only. `Lack.long`: the long-term lack, with the equations of the note (`long_hand`,
  `long_edge`, `long_move`). A factor of the present lack is one of the long-term lack
  (`long_scale`).
* `Lack.FollowsBy g`: the behaviour of a robot that follows the soft rule, where `g` says how the
  expected long-term lack is turned into the value of an action, and that knows that later it will
  do so, too, each time with its evaluation of that moment. `Lack.Follows`: with the `g` of the
  published note.
* **`Lack.exactly_one_by`**, `Lack.exactly_one`: exactly one behaviour follows the rule, whatever is
  put in.
* `Lack.odds`: with the note's `g`, the odds of two actions are the inverse odds of the long-term
  lacks after them, to the power `β/η`. `soft_lt_iff`: of two actions the one with the greater value
  is the more likely one.
-/

namespace SafeAgents.OpenHier

open Hierarchy

variable {H A Ar ι : Type} {St : ι → Type}

/-- **Exactly one behaviour follows a soft rule that is computed backwards.** The value of an action
reads the choices in states of lower rank only.

* `X`, `B`: the states and the actions (implicit)
* `rank`, `moves`, `menu`: the rank of a state, where the robot chooses, and among which actions
* `β`: how strongly the values count
* `q`: the values of the actions, under a behaviour
* `hq`: they read only what the robot does in states of lower rank

The result is a behaviour that follows the rule wherever the robot chooses, and every other one
agrees with it there. -/
theorem soft_exactly_one {X B : Type} (rank : X → ℕ) (moves : X → Prop) (menu : X → Finset B)
    (β : ℝ) (q : (X → B → ℝ) → X → B → ℝ)
    (hq : ∀ p p' s, moves s → (∀ s', moves s' → rank s' < rank s → p s' = p' s') →
      ∀ a ∈ menu s, q p s a = q p' s a) :
    ∃ p : X → B → ℝ, (∀ s, moves s → ∀ a, p s a = softRule (menu s) β (q p s) a) ∧
      ∀ p' : X → B → ℝ, (∀ s, moves s → ∀ a, p' s a = softRule (menu s) β (q p' s) a) →
        ∀ s, moves s → p' s = p s := by
  classical
  let F : ∀ s, (∀ s', rank s' < rank s → B → ℝ) → B → ℝ := fun s ih =>
    softRule (menu s) β (q (fun s' => if h : rank s' < rank s then ih s' h else 0) s)
  let p : X → B → ℝ := (measure rank).wf.fix F
  have hp : ∀ s, p s =
      softRule (menu s) β (q (fun s' => if rank s' < rank s then p s' else 0) s) := fun s =>
    (measure rank).wf.fix_eq F s
  refine ⟨p, fun s hs a => ?_, fun p' hp' => ?_⟩
  · refine (congrFun (hp s) a).trans (softRule_on (fun c hc => hq _ _ s hs (fun s' _ hr => ?_)
      c hc) a)
    exact ite_eq_left hr
  · intro s
    induction hk : rank s using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      intro hs
      funext a
      rw [hp' s hs a, congrFun (hp s) a]
      refine softRule_on (fun c hc => hq _ _ s hs (fun s' hs' hr => ?_) c hc) a
      rw [ite_eq_left hr]
      exact ih _ (hk ▸ hr) s' rfl hs'

/-- **The action with the greater value is the more likely one.**

* `B`: the actions (implicit)
* `M`, `β`, `q`: the menu, the exponent and the values (implicit)
* `hβ`: the exponent is positive
* `a`, `b`, `ha`, `hb`: two actions of the menu (`a`, `b` implicit)

The result is the equivalence. -/
theorem soft_lt_iff {B : Type} {M : Finset B} {β : ℝ} {q : B → ℝ} (hβ : 0 < β) {a b : B}
    (ha : a ∈ M) (hb : b ∈ M) : softRule M β q a < softRule M β q b ↔ q a < q b := by
  rw [softRule, softRule, ite_eq_left ha, ite_eq_left hb, div_lt_div_iff_of_pos_right
    (Finset.sum_pos (fun d _ => Real.rpow_pos_of_pos two_pos _) ⟨a, ha⟩),
    Real.rpow_lt_rpow_left_iff one_lt_two, mul_lt_mul_iff_right₀ hβ]

/-! ### Any present lack of power -/

/-- **What the robot counts as the present lack of power.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy

The result is a structure with the present lack, the values at the edge and one law. -/
structure Lack (N : OpenHier H A Ar ι St) where
  /-- the lack in the situation `u`, the last argument, for the robot that evaluates it in `s`, the
  one before, under a policy -/
  low : (Sit ι St → Ar → ℝ) → Sit ι St → Sit ι St → ℝ
  /-- the long-term lack at the edge, the last argument, for the robot that evaluates it in `s` -/
  edge : Sit ι St → Sit ι St → ℝ
  /-- the present lack reads the policy from `u` on only -/
  later : ∀ (p p' : Sit ι St → Ar → ℝ) (n : ℕ),
    (∀ s, N.Moves s → N.base.rank s < n → p s = p' s) →
      ∀ s u, N.base.rank u < n → low p s u = low p' s u

namespace Lack

variable {N : OpenHier H A Ar ι St} (K : N.Lack)

/-- **The long-term lack of power**, evaluated in one situation and counted from another one on.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `K`: the present lack
* `p`: the policy
* `s`, `u`: the situation of the evaluation, and the one whose value is asked for

The result is a real; less is better. -/
noncomputable def long (p : Sit ι St → Ar → ℝ) (s u : Sit ι St) : ℝ :=
  (N.under p).lowCount (fun c => K.low p s (flat c)) (stayExp N.par.ωr) (expFactor N.par.ωr)
    (fun c => K.edge s (flat c)) (lift u)

/-- a hand-over is a mean.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `K`: the present lack
* `hN`: the laws of the hierarchy
* `p`, `s`: the policy and the situation of the evaluation
* `u`, `μ`, `hμ`: a situation in which a hand-over is due, and its law (implicit but `hμ`)

The result is the equation. -/
theorem long_hand (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) {u : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand u = some μ) :
    K.long p s u = Meas.expect μ (K.long p s) := by
  have e : (N.under p).hand (lift u) = some (Meas.map lift μ) := by
    rw [under, hand_under_lift, hμ]
    rfl
  refine ((N.under p).lowCount_hand (handLaw_under N.aimOf p hN.hand)
    (flowLaw_under N.aimOf p hN.act) _ _ _ _ e).trans ?_
  rw [Meas.expect_map]
  rfl

/-- at the edge it is the given value.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `K`: the present lack
* `p`, `s`: the policy and the situation of the evaluation
* `u`, `hu`, `he`: a settled situation at the edge (`u` implicit)

The result is the equation. -/
theorem long_edge (p : Sit ι St → Ar → ℝ) (s : Sit ι St) {u : Sit ι St}
    (hu : N.base.hand u = none) (he : N.base.atEdge u = true) : K.long p s u = K.edge s u := by
  have e : (N.under p).hand (lift u) = none := by
    rw [under, hand_under_lift, hu]
    rfl
  refine ((N.under p).lowCount_edge _ _ _ _ e ((atEdge_lift N.base N.aimOf p u).trans he)).trans ?_
  show K.edge s (flat (lift u)) = _
  rw [flat_lift]

/-- where the robot chooses, the present lack counts while the move lasts, and the rest is
discounted.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `K`: the present lack
* `hN`: the laws of the hierarchy
* `p`, `s`: the policy and the situation of the evaluation
* `ix`, `up`: the state of the finest model with its name, and the chain above it (implicit)
* `hs`, `ht`: no hand-over is due, and the state is not terminal

The result is the equation. -/
theorem long_move (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) {ix : Σ i, St i}
    {up : Sit ι St} (hs : N.base.hand (ix :: up) = none)
    (ht : (N.base.model ix.1).terminal ix.2 = false) :
    K.long p s (ix :: up) = ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
      Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        K.low p s (ix :: up) * stayExp N.par.ωr m.1 +
          expFactor N.par.ωr m.1 * K.long p s ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
  have e : (N.under p).hand (lift (ix :: up)) = none := by
    rw [under, hand_under_lift, hs]
    rfl
  refine ((N.under p).lowCount_move (handLaw_under N.aimOf p hN.hand)
    (flowLaw_under N.aimOf p hN.act) _ _ _ _ e ht).trans ?_
  show Meas.expect (∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
    p (ix :: up) a • (N.base.model ix.1).moveLawOf ix.2 a) _ = _
  rw [compound_expect_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Meas.expect_smul, smul_eq_mul]
  refine congrArg (p (ix :: up) a * ·) (Meas.expect_congr fun m _ => ?_)
  show K.low p s (flat (lift (ix :: up))) * _ + _ = _
  rw [flat_lift]
  rfl

/-- **The long-term lack reads the policy from now on only.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `K`: the present lack
* `hN`: the laws of the hierarchy
* `p`, `p'`: two policies (implicit)
* `n`, `hp`: a rank below which the policies agree, wherever the robot chooses (`n` implicit)
* `s`: the situation of the evaluation
* `u`, `hu`: a situation of lower rank

The result is that the two values are equal. -/
theorem long_congr (hN : N.Ok) {p p' : Sit ι St → Ar → ℝ} {n : ℕ}
    (hp : ∀ s, N.Moves s → N.base.rank s < n → p s = p' s) (s u : Sit ι St)
    (hu : N.base.rank u < n) : K.long p s u = K.long p' s u := by
  induction hk : N.base.rank u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    cases hμ : N.base.hand u with
    | some μ =>
      rw [K.long_hand hN p s hμ, K.long_hand hN p' s hμ]
      exact Meas.expect_congr fun u' hu' =>
        ih _ (hk ▸ hN.hand u μ hμ u' hu') u' ((hN.hand u μ hμ u' hu').trans hu) rfl
    | none =>
      cases he : N.base.atEdge u with
      | true => rw [K.long_edge p s hμ he, K.long_edge p' s hμ he]
      | false =>
        cases u with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          rw [K.long_move hN p s hμ ht, K.long_move hN p' s hμ ht, hp _ ⟨hμ, he⟩ hu,
            K.later p p' n hp s _ hu]
          refine Finset.sum_congr rfl fun a ha => congrArg _ (Meas.expect_congr fun m hm => ?_)
          have hw := hN.act ix.1 ix.2 up hμ ht a ha m hm
          rw [ih _ (hk ▸ hw) _ (hw.trans hu) rfl]

/-- **A factor of the present lack is a factor of the long-term lack.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `hN`: the laws of the hierarchy
* `K`, `K'`, `q`, `hl`, `he`: two present lacks, the second one `q` times the first one, at the edge
  as well (`K`, `K'`, `q` implicit)
* `p`, `s`, `u`: the policy, the situation of the evaluation, and the one whose value is asked for

The result is the equation. -/
theorem long_scale (hN : N.Ok) {K K' : N.Lack} {q : ℝ}
    (hl : ∀ p s u, K'.low p s u = q * K.low p s u) (he : ∀ s u, K'.edge s u = q * K.edge s u)
    (p : Sit ι St → Ar → ℝ) (s u : Sit ι St) : K'.long p s u = q * K.long p s u := by
  induction hk : N.base.rank u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    cases hμ : N.base.hand u with
    | some μ =>
      rw [K.long_hand hN p s hμ, K'.long_hand hN p s hμ, ← expect_mul_left]
      exact Meas.expect_congr fun u' hu' => ih _ (hk ▸ hN.hand u μ hμ u' hu') u' rfl
    | none =>
      cases hd : N.base.atEdge u with
      | true => rw [K.long_edge p s hμ hd, K'.long_edge p s hμ hd, he]
      | false =>
        cases u with
        | nil => exact absurd hd (by simp [atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := hd
          rw [K.long_move hN p s hμ ht, K'.long_move hN p s hμ ht, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [mul_left_comm, ← expect_mul_left _ q]
          refine congrArg (p (ix :: up) a * ·) (Meas.expect_congr fun m hm => ?_)
          rw [ih _ (hk ▸ hN.act ix.1 ix.2 up hμ ht a ha m hm) _ rfl, hl]
          ring

/-! ### The rule -/

/-- **What the robot expects after an action**, evaluated where it chooses.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `K`: the present lack
* `p`: the policy
* the last two arguments: the situation and the action

The result is the mean long-term lack (0 for the empty list, which is no situation). -/
noncomputable def after (p : Sit ι St → Ar → ℝ) : Sit ι St → Ar → ℝ
  | [], _ => 0
  | ix :: up, a => Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
      K.long p (ix :: up) ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)

/-- a factor of the present lack is a factor of what is expected.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `hN`, `K`, `K'`, `q`, `hl`, `he`: as in `long_scale`
* `p`, `s`, `a`: the policy, the situation and the action

The result is the equation. -/
theorem after_scale (hN : N.Ok) {K K' : N.Lack} {q : ℝ}
    (hl : ∀ p s u, K'.low p s u = q * K.low p s u) (he : ∀ s u, K'.edge s u = q * K.edge s u)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : K'.after p s a = q * K.after p s a := by
  cases s with
  | nil => exact (mul_zero q).symm
  | cons ix up =>
    show Meas.expect _ _ = q * Meas.expect _ _
    rw [← expect_mul_left]
    exact Meas.expect_congr fun m _ => long_scale hN hl he p _ _

/-- **The behaviour follows the soft rule.** In each situation the robot computes the long-term lack
that it expects after an action, and turns it into a value of the action. It knows that later it
will do so, too, each time with the evaluation of that moment.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `K`: the present lack
* `g`: how a long-term lack is turned into a value; it may read the situation
* `p`: the policy

The result is a proposition. -/
def FollowsBy (g : Sit ι St → ℝ → ℝ) (p : Sit ι St → Ar → ℝ) : Prop := ∀ s, N.Moves s → ∀ a,
  p s a = softRule (N.base.menuAt s) N.par.β (fun a => g s (K.after p s a)) a

/-- **The behaviour follows the soft rule of the published note**, with another present lack: an
action counts by the long-term lack that is expected after it, to the power `−β/η`.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `K`: the present lack
* `p`: the policy

The result is a proposition. -/
def Follows (p : Sit ι St → Ar → ℝ) : Prop := K.FollowsBy (fun _ => levelL N.par.η) p

/-- **Exactly one behaviour follows the soft rule**, whatever counts as the present lack of power,
and however the long-term lack is turned into the value of an action.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `K`: the present lack
* `hN`: the laws of the hierarchy
* `g`: how a long-term lack is turned into a value

The result is a behaviour that follows the rule, and every other one agrees with it in every
situation where the robot chooses. -/
theorem exactly_one_by (hN : N.Ok) (g : Sit ι St → ℝ → ℝ) :
    ∃ p, K.FollowsBy g p ∧ ∀ p', K.FollowsBy g p' → ∀ s, N.Moves s → p' s = p s :=
  soft_exactly_one N.base.rank N.Moves N.base.menuAt N.par.β
    (fun p s a => g s (K.after p s a)) fun p p' s hs hl a ha => by
      cases s with
      | nil => rfl
      | cons ix up =>
        exact congrArg (g _) (Meas.expect_congr fun m hm =>
          K.long_congr hN hl _ _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm))

/-- **Exactly one behaviour follows the soft rule of the note, whatever counts as the present lack
of power.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `K`: the present lack
* `hN`: the laws of the hierarchy

The result is a behaviour that follows the rule, and every other one agrees with it in every
situation where the robot chooses. -/
theorem exactly_one (hN : N.Ok) :
    ∃ p, K.Follows p ∧ ∀ p', K.Follows p' → ∀ s, N.Moves s → p' s = p s :=
  K.exactly_one_by hN _

/-- **The odds of two actions** are the inverse odds of the long-term lacks after them, to the power
`β/η`.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `K`: the present lack (implicit)
* `p`, `hp`: a behaviour that follows the rule (`p` implicit)
* `s`, `hs`: a situation where the robot chooses (`s` implicit)
* `a`, `b`, `ha`, `hb`: two actions of the menu (`a`, `b` implicit)
* `ha0`, `hb0`: the long-term lacks after them are positive

The result is that the two probabilities, each times this power of the lack, are equal and
positive. -/
theorem odds {K : N.Lack} {p : Sit ι St → Ar → ℝ} (hp : K.Follows p) {s : Sit ι St}
    (hs : N.Moves s) {a b : Ar} (ha : a ∈ N.base.menuAt s) (hb : b ∈ N.base.menuAt s)
    (ha0 : 0 < K.after p s a) (hb0 : 0 < K.after p s b) :
    p s a * K.after p s a ^ (N.par.β / N.par.η) = p s b * K.after p s b ^ (N.par.β / N.par.η) ∧
      0 < p s a * K.after p s a ^ (N.par.β / N.par.η) := by
  have key : ∀ c ∈ N.base.menuAt s, 0 < K.after p s c →
      p s c * K.after p s c ^ (N.par.β / N.par.η) = 1 / ∑ d ∈ N.base.menuAt s,
        (2 : ℝ) ^ (N.par.β * levelL N.par.η (K.after p s d)) := fun c hc h0 => by
    have e : p s c = softRule (N.base.menuAt s) N.par.β
      (fun a => levelL N.par.η (K.after p s a)) c := hp s hs c
    rw [e, softRule, ite_eq_left hc, div_mul_eq_mul_div]
    congr 1
    rw [levelL, show N.par.β * (-(1 / N.par.η) * Real.logb 2 (K.after p s c)) =
      Real.logb 2 (K.after p s c) * (-(N.par.β / N.par.η)) by ring, Real.rpow_mul two_pos.le,
      Real.rpow_logb two_pos (by norm_num) h0, ← Real.rpow_add h0, neg_add_cancel, Real.rpow_zero]
  refine ⟨(key a ha ha0).trans (key b hb hb0).symm, ?_⟩
  rw [key a ha ha0]
  exact one_div_pos.2 (Finset.sum_pos (fun d _ => Real.rpow_pos_of_pos two_pos _) ⟨a, ha⟩)

end Lack

end SafeAgents.OpenHier
