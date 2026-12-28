import Trial.Power.BirthsLevelForm
import Trial.Rules.HierLack

/-!
# The soft rule on a hierarchy when persons are born or die

If persons are born or die, one has to say who is counted. Here a player `h` counts in the situation
`u`, evaluated in the situation `s`, with a number of persons `w s h u` that may depend on both, and
the lack of power of those who count is divided by a number `n s u` (1 for sums, the number of those
who count for means):

`((∑_h w s h u · 2^(−ξ I_h(u))) / n s u)^(η/ξ)`.

* **`births_exactly_one`**: exactly one behaviour of the robot follows the soft rule, for every such
  way to count, on every hierarchy in which each play ends. This holds also if later robots count
  others than the robot now does, as when only those count who live at the time of the evaluation.
* `everyone_long`, `everyone_follows`: if everybody counts always and sums are not divided, this is
  the metric and the rule of the published note.
* `level_exactly_one`: the same with a critical level `c`, where a person counts by
  `2^(−ξ I) − 2^(−ξ c)`, which has both signs. The note's rule takes a power of the long-term lack,
  which does not fit signs; here any other valuation of the long-term lack may take its place
  (`BirthsCopies.lean`).

**What the ways to count do to a robot that can bring about a death or a birth** (`fate`). The robot
has two actions. After one of them two persons live on for ever; after the other one the first
person is dead, or is not born, and the power of the second person is the same. For all parameters,
and all numbers of persons that the two players stand for, the soft rule does this:

* *everybody counts*: if the first person has power when alive, the death is the less likely action,
  and the birth the more likely one (`fate_everybody`);
* *who lives there counts*: the death is the more likely action, and the birth the less likely one,
  whatever power the person has (`fate_there`);
* *the same, with a critical level*: this is so exactly if the person would have less power than the
  level (`fate_level`);
* *the mean of those who live there counts*: this is so exactly if the person would have less power
  than the other one (`fate_mean`);
* *who lives now counts*: if the first person has power when alive, the death is the less likely
  action; whether the person is born makes no difference (`fate_now`).
-/

namespace SafeAgents.OpenHier

open Hierarchy

variable {H A Ar ι : Type} {St : ι → Type}

/-! ### Who counts -/

/-- **The lack of power of those who count.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy
* `w`: with how many persons a player counts in a situation, the last argument, if the robot
  evaluates it in another one, the first argument
* `n`: the divisor, for the two situations
* `p`: the policy
* `s`, `u`: the situation of the evaluation, and the one whose lack is asked for

The result is a real. -/
noncomputable def countedLow [Fintype H] (N : OpenHier H A Ar ι St)
    (w : Sit ι St → H → Sit ι St → ℝ) (n : Sit ι St → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ)
    (s u : Sit ι St) : ℝ :=
  ((∑ h, w s h u * (2 : ℝ) ^ (-(N.par.ξ * levelI N.par.ζ (N.V p h u)))) / n s u) ^
    (N.par.η / N.par.ξ)

/-- **A way to count, as a present lack of power.**

* `H`, `A`, `Ar`, `ι`, `St`: as in `countedLow` (implicit)
* `[Fintype H]`: finitely many players
* `N`, `hN`: the hierarchy and its laws
* `w`, `n`: as in `countedLow`
* `edge`: the long-term lack at the edge, for each situation of the evaluation

The result is a `Lack`. -/
noncomputable def counting [Fintype H] (N : OpenHier H A Ar ι St) (hN : N.Ok)
    (w : Sit ι St → H → Sit ι St → ℝ) (n edge : Sit ι St → Sit ι St → ℝ) : N.Lack where
  low := N.countedLow w n
  edge := edge
  later p p' k hp s u hu := by
    unfold countedLow
    simp only [V_congr hN _ hp u hu]

variable {N : OpenHier H A Ar ι St}

/-- **Exactly one behaviour follows the soft rule, however persons who are born or die are
counted.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the laws of the hierarchy
* `w`, `n`, `edge`: with how many persons a player counts, the divisor, and the values at the edge

The result is a behaviour that follows the rule, and every other one agrees with it in every
situation where the robot chooses. -/
theorem births_exactly_one [Fintype H] (hN : N.Ok) (w : Sit ι St → H → Sit ι St → ℝ)
    (n edge : Sit ι St → Sit ι St → ℝ) :
    ∃ p, (N.counting hN w n edge).Follows p ∧ ∀ p', (N.counting hN w n edge).Follows p' →
      ∀ s, N.Moves s → p' s = p s :=
  Lack.exactly_one _ hN

/-- **A way to count with a critical level.** A person counts by the lack of power against a person
at the level, and the sum, which has both signs, is raised to the power `η/ξ` on both sides of zero
(`Births.level_all_iff` and its companions).

* `H`, `A`, `Ar`, `ι`, `St`: as in `countedLow` (implicit)
* `[Fintype H]`: finitely many players
* `N`, `hN`: the hierarchy and its laws
* `c`, `b`: the level, and how much a surplus counts against a shortfall
* `w`: with how many persons a player counts, as in `countedLow`
* `edge`: the long-term lack at the edge, for each situation of the evaluation

The result is a `Lack`. -/
noncomputable def countingLevel [Fintype H] (N : OpenHier H A Ar ι St) (hN : N.Ok) (c b : ℝ)
    (w : Sit ι St → H → Sit ι St → ℝ) (edge : Sit ι St → Sit ι St → ℝ) : N.Lack where
  low p s u := Births.signedPow (N.par.η / N.par.ξ) b (∑ h, w s h u *
    ((2 : ℝ) ^ (-(N.par.ξ * levelI N.par.ζ (N.V p h u))) - WholeLow.lowOf N.par.ξ c))
  edge := edge
  later p p' k hp s u hu := by
    simp only [V_congr hN _ hp u hu]

/-- **With a critical level, too, exactly one behaviour follows the soft rule**, however the
long-term lack is turned into the value of an action.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the laws of the hierarchy
* `c`, `b`, `w`, `edge`: as in `countingLevel`
* `g`: how a long-term lack, which may have both signs, is turned into a value

The result is a behaviour that follows the rule, and every other one agrees with it in every
situation where the robot chooses. -/
theorem level_exactly_one [Fintype H] (hN : N.Ok) (c b : ℝ) (w : Sit ι St → H → Sit ι St → ℝ)
    (edge : Sit ι St → Sit ι St → ℝ) (g : Sit ι St → ℝ → ℝ) :
    ∃ p, (N.countingLevel hN c b w edge).FollowsBy g p ∧
      ∀ p', (N.countingLevel hN c b w edge).FollowsBy g p' → ∀ s, N.Moves s → p' s = p s :=
  Lack.exactly_one_by _ hN g

/-- **Everybody counts always, and sums are not divided.**

* `H`, `A`, `Ar`, `ι`, `St`: as in `countedLow` (implicit)
* `[Fintype H]`: finitely many players
* `N`, `hN`: the hierarchy and its laws

The result is a `Lack`. -/
noncomputable def everyone [Fintype H] (N : OpenHier H A Ar ι St) (hN : N.Ok) : N.Lack :=
  N.counting hN (fun _ h _ => N.base.humans h) (fun _ _ => 1) fun _ => N.edgeVL

/-- if everybody counts, the present lack is that of the published note.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the laws of the hierarchy
* `h0`, `h1`: no player stands for a negative number of persons, and some player for a positive one
* `p`, `s`, `u`: the policy, the situation of the evaluation, and the one whose lack is asked for

The result is the equation. -/
theorem everyone_low [Fintype H] (hN : N.Ok) (h0 : ∀ h, 0 ≤ N.base.humans h)
    (h1 : ∃ h, 0 < N.base.humans h) (p : Sit ι St → Ar → ℝ)
    (s u : Sit ι St) : (N.everyone hN).low p s u = (2 : ℝ) ^ (-(N.par.η * N.P p u)) := by
  have hs : 0 < ∑ h, N.base.humans h * (2 : ℝ) ^ (-(N.par.ξ * levelI N.par.ζ (N.V p h u))) := by
    obtain ⟨h, hh⟩ := h1
    exact Finset.sum_pos' (fun h _ => mul_nonneg (h0 h) (Real.rpow_nonneg two_pos.le _))
      ⟨h, Finset.mem_univ _, mul_pos hh (Real.rpow_pos_of_pos two_pos _)⟩
  have e : ∀ x : ℝ, 0 < x → (x / 1) ^ (N.par.η / N.par.ξ) =
      (2 : ℝ) ^ (-(N.par.η * (-(1 / N.par.ξ) * Real.logb 2 x))) := fun x hx => by
    rw [div_one, show -(N.par.η * (-(1 / N.par.ξ) * Real.logb 2 x)) =
      Real.logb 2 x * (N.par.η / N.par.ξ) by ring, Real.rpow_mul two_pos.le,
      Real.rpow_logb two_pos (by norm_num) hx]
  rw [P_eq]
  exact e _ hs

/-- **If everybody counts, the long-term lack is that of the published note**, wherever it is
evaluated.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many players
* `hN`, `h0`, `h1`: as in `everyone_low`
* `p`, `s`, `u`: the policy, the situation of the evaluation, and the one whose value is asked for

The result is the equation. -/
theorem everyone_long [Fintype H] (hN : N.Ok) (h0 : ∀ h, 0 ≤ N.base.humans h)
    (h1 : ∃ h, 0 < N.base.humans h) (p : Sit ι St → Ar → ℝ)
    (s u : Sit ι St) : (N.everyone hN).long p s u = N.VL p u := by
  induction hk : N.base.rank u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    cases hμ : N.base.hand u with
    | some μ =>
      rw [Lack.long_hand _ hN p s hμ, VL_hand hN p hμ]
      exact Meas.expect_congr fun u' hu' => ih _ (hk ▸ hN.hand u μ hμ u' hu') u' rfl
    | none =>
      cases he : N.base.atEdge u with
      | true =>
        rw [Lack.long_edge _ p s hμ he, VL_edge p hμ he]
        rfl
      | false =>
        cases u with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          rw [Lack.long_move _ hN p s hμ ht, VL_move hN p hμ ht, everyone_low hN h0 h1]
          refine Finset.sum_congr rfl fun a ha =>
            congrArg _ (Meas.expect_congr fun m hm => ?_)
          rw [ih _ (hk ▸ hN.act ix.1 ix.2 up hμ ht a ha m hm) _ rfl]

/-- **If everybody counts, the rule is that of the published note.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many players
* `hN`, `h0`, `h1`: as in `everyone_low`
* `p`: a behaviour of the robot

The result: it follows the one rule if and only if it follows the other. -/
theorem everyone_follows [Fintype H] (hN : N.Ok) (h0 : ∀ h, 0 ≤ N.base.humans h)
    (h1 : ∃ h, 0 < N.base.humans h) (p : Sit ι St → Ar → ℝ) :
    (N.everyone hN).Follows p ↔ N.Consistent p := by
  refine forall_congr' fun s => forall_congr' fun hs => forall_congr' fun a => ?_
  have e : (fun a => levelL N.par.η ((N.everyone hN).after p s a)) = N.Q p s := by
    funext a
    cases s with
    | nil => exact absurd hs.2 (by simp [atEdge])
    | cons ix up =>
      rw [Q_eq hN]
      exact congrArg _ (Meas.expect_congr fun m _ => everyone_long hN h0 h1 p _ _)
  rw [e, metricPi_eq]

/-! ### A death that the robot can bring about -/

/-- The three states of the example. -/
inductive Fate
  /-- the robot chooses -/
  | start
  /-- both persons live, for ever -/
  | both
  /-- only the second person lives, for ever -/
  | alone

/-- where the play has ended.

* the argument: the state

The result is a Boolean. -/
def Fate.ended : Fate → Bool
  | .start => false
  | _ => true

/-- **A robot that can bring about a death.** By the action `true` both persons live on, by the
action `false` the person `true` dies. The numbers of what the persons can bring about in the end
are given, as `1` for a person who is dead.

* `m`: the numbers of the metric
* `ω`: how many persons the two players stand for
* `v`: the number of what each of them can bring about in the end, if alive

The result is a hierarchy with one model. -/
noncomputable def fate (m : MetricPar) (ω v : Bool → ℝ) :
    OpenHier Bool Unit Bool Unit (fun _ => Fate) where
  base :=
    { model := fun _ =>
        { terminal := Fate.ended
          stateW := fun _ => 1
          actW := fun _ _ => 1
          ways := fun _ _ => ∅
          aimLaw := fun _ _ _ => 0
          moveLaw := fun _ => Meas.pure (0, .both)
          robotMenu := fun _ => Finset.univ
          moveLawOf := fun _ a => Meas.pure (0, if a then .both else .alone)
          rank := fun x => if x.ended then 0 else 1 }
      humans := ω
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ e => Meas.pure e
      rank := fun s => (s.map fun ix => (if ix.2.ended then 0 else 1) + 1).sum }
  aimOf _ _ _ _ _ := 0
  par := m
  edgeV h
    | ⟨_, .alone⟩ :: _ => if h then 1 else v h
    | _ => v h
  edgeVL _ := 0

/-- the example obeys the laws of a hierarchy.

* `m`, `ω`, `v`: as in `fate`

The result is `OpenHier.Ok`. -/
theorem fate_ok (m : MetricPar) (ω v : Bool → ℝ) : (fate m ω v).Ok where
  hand := by
    rintro (_ | ⟨⟨i, x⟩, up⟩) μ hμ s' hs'
    · cases hμ
    · rw [Hierarchy.hand_cons] at hμ
      split_ifs at hμ with hx
      · cases up with
        | nil => cases hμ
        | cons iy up =>
          have e : μ = Meas.map (fun x' => (⟨(), x'⟩ : Σ _ : Unit, Fate) :: up) (Meas.pure x) :=
            (Option.some.inj hμ).symm
          rw [e, WholeLow.map_pure] at hs'
          rw [WholeLow.eq_of_mem_support_pure hs']
          simp only [fate, List.map_cons, List.sum_cons]
          omega
      · cases hμ
  way := fun i x up _ _ h' y hy => absurd hy (Finset.notMem_empty y)
  act := by
    intro i x up _ hx a _ m' hm
    have hx' : x.ended = false := hx
    have hm' : m' = (0, if a then Fate.both else Fate.alone) := WholeLow.eq_of_mem_support_pure hm
    have h1 : (if a then Fate.both else Fate.alone).ended = true := by cases a <;> rfl
    rw [hm']
    simp only [fate, List.map_cons, List.sum_cons, hx', h1]
    simp
  menu := fun s h1 h2 => by
    cases s with
    | nil => exact absurd h2 (by simp [atEdge])
    | cons ix up => exact ⟨true, Finset.mem_univ _⟩

/-- **The last situation lasts for ever**: the long-term lack at the edge, for a way to count.

* `m`, `ω`, `v`: as in `fate`
* `w`, `n`: as in `countedLow`
* `s`, `u`: the situation of the evaluation, and the one at the edge

The result is the present lack divided by the discount rate of the robot. -/
noncomputable def fateEdge (m : MetricPar) (ω v : Bool → ℝ)
    (w : Sit Unit (fun _ => Fate) → Bool → Sit Unit (fun _ => Fate) → ℝ)
    (n : Sit Unit (fun _ => Fate) → Sit Unit (fun _ => Fate) → ℝ)
    (s u : Sit Unit fun _ => Fate) : ℝ :=
  ((∑ h, w s h u * (2 : ℝ) ^ (-(m.ξ * levelI m.ζ ((fate m ω v).edgeV h u)))) / n s u) ^
    (m.η / m.ξ) / m.ωr

/-- **Which action is more likely**: the one after which the long-term lack at the edge has the
greater value.

* `m`, `ω`, `v`: as in `fate` (implicit)
* `hβ`: the exponent `β` is positive
* `K`: the present lack (implicit)
* `g`: how a long-term lack is turned into a value (implicit)
* `p`, `hp`: a behaviour that follows the soft rule (`p` implicit)
* `a`, `a'`: the two actions

The result is the equivalence. -/
theorem fate_lt_iff {m : MetricPar} {ω v : Bool → ℝ} (hβ : 0 < m.β) {K : (fate m ω v).Lack}
    {g : Sit Unit (fun _ => Fate) → ℝ → ℝ} {p : Sit Unit (fun _ => Fate) → Bool → ℝ}
    (hp : K.FollowsBy g p) (a a' : Bool) :
    p [⟨(), .start⟩] a < p [⟨(), .start⟩] a' ↔
      g [⟨(), .start⟩] (K.edge [⟨(), .start⟩] [⟨(), if a then .both else .alone⟩]) <
        g [⟨(), .start⟩] (K.edge [⟨(), .start⟩] [⟨(), if a' then .both else .alone⟩]) := by
  classical
  have hhand : ∀ x : Fate, (fate m ω v).base.hand [⟨(), x⟩] = none := fun x => by
    rw [Hierarchy.hand_cons]
    split_ifs <;> rfl
  have hs : (fate m ω v).Moves [⟨(), .start⟩] := ⟨hhand _, rfl⟩
  have hafter : ∀ a, K.after p [⟨(), .start⟩] a =
      K.edge [⟨(), .start⟩] [⟨(), if a then .both else .alone⟩] := fun a => by
    have h1 : K.after p [⟨(), .start⟩] a = K.long p [⟨(), .start⟩]
        [⟨(), if a then .both else .alone⟩] := Meas.expect_pure _ _
    rw [h1, K.long_edge p _ (hhand _) (by cases a <;> rfl)]
  have h := soft_lt_iff (M := (fate m ω v).base.menuAt [⟨(), .start⟩]) (β := m.β)
    (q := fun a => g [⟨(), .start⟩] (K.after p [⟨(), .start⟩] a)) hβ (a := a) (b := a')
    (Finset.mem_univ _) (Finset.mem_univ _)
  rw [hafter, hafter] at h
  rw [hp _ hs a, hp _ hs a']
  exact h

/-- **Which action is more likely under the note's rule**: the one after which the lack of those who
count is smaller.

* `m`, `ω`, `v`: as in `fate` (implicit)
* `hξ`, `hη`, `hβ`, `hr`: the numbers `ξ`, `η`, `β` and `ω_r` are positive
* `w`, `n`: as in `countedLow` (implicit)
* `p`, `hp`: a behaviour that follows the soft rule (`p` implicit)
* `X`, `Y`: the lack of those who count if both live, and if one of them is dead (implicit)
* `hX`, `hY`, `eX`, `eY`: they are positive, and what they are

The result is that the death is the more likely one if and only if `Y < X`, and the less likely one
if and only if `X < Y`. -/
theorem fate_iff {m : MetricPar} {ω v : Bool → ℝ} (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hr : 0 < m.ωr) {w : Sit Unit (fun _ => Fate) → Bool → Sit Unit (fun _ => Fate) → ℝ}
    {n : Sit Unit (fun _ => Fate) → Sit Unit (fun _ => Fate) → ℝ}
    {p : Sit Unit (fun _ => Fate) → Bool → ℝ}
    (hp : ((fate m ω v).counting (fate_ok m ω v) w n (fateEdge m ω v w n)).Follows p) {X Y : ℝ}
    (hX : 0 < X) (hY : 0 < Y)
    (eX : (∑ h, w [⟨(), .start⟩] h [⟨(), .both⟩] * (2 : ℝ) ^ (-(m.ξ * levelI m.ζ (v h)))) /
      n [⟨(), .start⟩] [⟨(), .both⟩] = X)
    (eY : (∑ h, w [⟨(), .start⟩] h [⟨(), .alone⟩] *
      (2 : ℝ) ^ (-(m.ξ * levelI m.ζ (if h then 1 else v h)))) /
        n [⟨(), .start⟩] [⟨(), .alone⟩] = Y) :
    (p [⟨(), .start⟩] true < p [⟨(), .start⟩] false ↔ Y < X) ∧
      (p [⟨(), .start⟩] false < p [⟨(), .start⟩] true ↔ X < Y) := by
  have ht : fateEdge m ω v w n [⟨(), .start⟩] [⟨(), .both⟩] = X ^ (m.η / m.ξ) / m.ωr := by
    rw [← eX]
    rfl
  have hf : fateEdge m ω v w n [⟨(), .start⟩] [⟨(), .alone⟩] = Y ^ (m.η / m.ξ) / m.ωr := by
    rw [← eY]
    rfl
  have cmp : ∀ {a b : ℝ}, 0 < a → 0 < b →
      (levelL m.η (a ^ (m.η / m.ξ) / m.ωr) < levelL m.η (b ^ (m.η / m.ξ) / m.ωr) ↔ b < a) :=
    fun {a b} ha hb => by
      rw [levelL, levelL, neg_mul, neg_mul, neg_lt_neg_iff,
        mul_lt_mul_iff_right₀ (one_div_pos.2 hη), Real.logb_lt_logb_iff one_lt_two
          (div_pos (Real.rpow_pos_of_pos hb _) hr) (div_pos (Real.rpow_pos_of_pos ha _) hr),
        div_lt_div_iff_of_pos_right hr, Real.rpow_lt_rpow_iff hb.le ha.le (div_pos hη hξ)]
  constructor
  · refine (fate_lt_iff hβ hp true false).trans ?_
    show levelL m.η (fateEdge m ω v w n [⟨(), .start⟩] [⟨(), .both⟩]) <
      levelL m.η (fateEdge m ω v w n [⟨(), .start⟩] [⟨(), .alone⟩]) ↔ _
    rw [ht, hf, cmp hX hY]
  · refine (fate_lt_iff hβ hp false true).trans ?_
    show levelL m.η (fateEdge m ω v w n [⟨(), .start⟩] [⟨(), .alone⟩]) <
      levelL m.η (fateEdge m ω v w n [⟨(), .start⟩] [⟨(), .both⟩]) ↔ _
    rw [ht, hf, cmp hY hX]

/-- **Who lives.** The second person always lives. The first one lives if both do, and does not if
the other one is alone.

* `b`: whether the first person lives at the start; if not, the action `true` brings about a birth,
  and otherwise the action `false` brings about a death
* the last two arguments: the person and the situation

The result is a Boolean. -/
def living (b : Bool) : Bool → Sit Unit (fun _ => Fate) → Bool
  | true, ⟨_, .start⟩ :: _ => b
  | true, ⟨_, .alone⟩ :: _ => false
  | _, _ => true

/-- the lack of power of a person who is alive in the end, or was never dead.

* `m`, `v`: as in `fate`
* `h`: the person

The result is a real. -/
noncomputable def endLow (m : MetricPar) (v : Bool → ℝ) (h : Bool) : ℝ :=
  (2 : ℝ) ^ (-(m.ξ * levelI m.ζ (v h)))

/-- it is positive.

* `m`, `v`, `h`: as in `endLow`

The result is the inequality. -/
theorem endLow_pos (m : MetricPar) (v : Bool → ℝ) (h : Bool) : 0 < endLow m v h :=
  Real.rpow_pos_of_pos two_pos _

/-- a dead person counts by 1, the greatest lack of power.

* `m`: as in `fate`

The result is the equation. -/
theorem low_dead (m : MetricPar) : (2 : ℝ) ^ (-(m.ξ * levelI m.ζ 1)) = 1 := by
  rw [levelI, Real.logb_one, mul_zero, mul_zero, neg_zero, Real.rpow_zero]

/-- **If everybody counts**, a person with power is saved, and is brought to life.

* `m`, `ω`, `v`: as in `fate` (implicit)
* `hξ`, `hη`, `hβ`, `hr`, `hζ`: the numbers `ξ`, `η`, `β`, `ω_r` and `ζ` are positive
* `hω`: each player stands for a positive number of persons
* `hv`: the first person has power if alive
* `p`, `hp`: a behaviour that follows the soft rule if everybody counts (`p` implicit)

The result: the action after which the first person is dead is the less likely one. -/
theorem fate_everybody {m : MetricPar} {ω v : Bool → ℝ} (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hr : 0 < m.ωr) (hζ : 0 < m.ζ) (hω : ∀ h, 0 < ω h) (hv : 1 < v true)
    {p : Sit Unit (fun _ => Fate) → Bool → ℝ}
    (hp : ((fate m ω v).counting (fate_ok m ω v) (fun _ h _ => ω h) (fun _ _ => 1)
      (fateEdge m ω v (fun _ h _ => ω h) fun _ _ => 1)).Follows p) :
    p [⟨(), .start⟩] false < p [⟨(), .start⟩] true := by
  have ht := endLow_pos m v true
  have hf := endLow_pos m v false
  refine (fate_iff hξ hη hβ hr hp (X := ω true * endLow m v true + ω false * endLow m v false)
    (Y := ω true + ω false * endLow m v false) (add_pos (mul_pos (hω _) ht) (mul_pos (hω _) hf))
    (add_pos (hω _) (mul_pos (hω _) hf)) ?_ ?_).2.2 ?_
  · rw [Fintype.sum_bool, div_one]
    rfl
  · rw [Fintype.sum_bool, div_one, ite_eq_left rfl, low_dead, mul_one]
    rfl
  · have h1 : endLow m v true < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (neg_lt_zero.2 (mul_pos hξ (mul_pos (one_div_pos.2 hζ) (Real.logb_pos one_lt_two hv))))
    have := mul_lt_mul_of_pos_left h1 (hω true)
    linarith

/-- **If only those count who live there**, a death is brought about, and a birth is prevented.

* `m`, `ω`, `v`: as in `fate` (implicit)
* `hξ`, `hη`, `hβ`, `hr`: the numbers `ξ`, `η`, `β` and `ω_r` are positive
* `hω`: each player stands for a positive number of persons
* `b`: whether the first person lives at the start (implicit)
* `p`, `hp`: a behaviour that follows the soft rule if those count who live there (`p` implicit)

The result: the action after which the first person is dead is the more likely one, whatever the
person would have been able to do. -/
theorem fate_there {m : MetricPar} {ω v : Bool → ℝ} (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hr : 0 < m.ωr) (hω : ∀ h, 0 < ω h) {b : Bool}
    {p : Sit Unit (fun _ => Fate) → Bool → ℝ}
    (hp : ((fate m ω v).counting (fate_ok m ω v) (fun _ h u => if living b h u then ω h else 0)
      (fun _ _ => 1) (fateEdge m ω v (fun _ h u => if living b h u then ω h else 0)
        fun _ _ => 1)).Follows p) :
    p [⟨(), .start⟩] true < p [⟨(), .start⟩] false := by
  have ht := endLow_pos m v true
  have hf := endLow_pos m v false
  refine (fate_iff hξ hη hβ hr hp (X := ω true * endLow m v true + ω false * endLow m v false)
    (Y := ω false * endLow m v false) (add_pos (mul_pos (hω _) ht) (mul_pos (hω _) hf))
    (mul_pos (hω _) hf) ?_ ?_).1.2 (lt_add_of_pos_left _ (mul_pos (hω _) ht))
  · rw [Fintype.sum_bool, div_one]
    rfl
  · rw [Fintype.sum_bool, div_one]
    show (0 : ℝ) * _ + ω false * endLow m v false = _
    rw [zero_mul, zero_add]

/-- **If those count who live now**, a person who lives and has power is saved, and whether a person
is born makes no difference.

* `m`, `ω`, `v`: as in `fate` (implicit)
* `hξ`, `hη`, `hβ`, `hr`, `hζ`: the numbers `ξ`, `η`, `β`, `ω_r` and `ζ` are positive
* `hω`: each player stands for a positive number of persons
* `hv`: the first person has power if alive
* `b`: whether the first person lives at the start (implicit)
* `p`, `hp`: a behaviour that follows the soft rule if those count who live at the time of the
  evaluation (`p` implicit)

The result: if the first person lives at the start, the death is the less likely action; if not,
both actions are equally likely. -/
theorem fate_now {m : MetricPar} {ω v : Bool → ℝ} (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hr : 0 < m.ωr) (hζ : 0 < m.ζ) (hω : ∀ h, 0 < ω h) (hv : 1 < v true) {b : Bool}
    {p : Sit Unit (fun _ => Fate) → Bool → ℝ}
    (hp : ((fate m ω v).counting (fate_ok m ω v) (fun s h _ => if living b h s then ω h else 0)
      (fun _ _ => 1) (fateEdge m ω v (fun s h _ => if living b h s then ω h else 0)
        fun _ _ => 1)).Follows p) :
    (b = true → p [⟨(), .start⟩] false < p [⟨(), .start⟩] true) ∧
      (b = false → p [⟨(), .start⟩] false = p [⟨(), .start⟩] true) := by
  have ht := endLow_pos m v true
  have hf := endLow_pos m v false
  constructor
  · rintro rfl
    refine (fate_iff hξ hη hβ hr hp (X := ω true * endLow m v true + ω false * endLow m v false)
      (Y := ω true + ω false * endLow m v false)
      (add_pos (mul_pos (hω _) ht) (mul_pos (hω _) hf))
      (add_pos (hω _) (mul_pos (hω _) hf)) ?_ ?_).2.2 ?_
    · rw [Fintype.sum_bool, div_one]
      rfl
    · rw [Fintype.sum_bool, div_one, ite_eq_left (rfl : (true : Bool) = true), low_dead]
      show ω true * 1 + ω false * endLow m v false = _
      rw [mul_one]
    · have h1 : endLow m v true < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (neg_lt_zero.2 (mul_pos hξ (mul_pos (one_div_pos.2 hζ) (Real.logb_pos one_lt_two hv))))
      have := mul_lt_mul_of_pos_left h1 (hω true)
      linarith
  · rintro rfl
    have h := fate_iff hξ hη hβ hr hp (X := ω false * endLow m v false)
      (Y := ω false * endLow m v false) (mul_pos (hω _) hf) (mul_pos (hω _) hf) (by
        rw [Fintype.sum_bool, div_one]
        show (0 : ℝ) * _ + ω false * endLow m v false = _
        rw [zero_mul, zero_add]) (by
        rw [Fintype.sum_bool, div_one]
        show (0 : ℝ) * _ + ω false * endLow m v false = _
        rw [zero_mul, zero_add])
    exact le_antisymm (not_lt.1 fun h' => lt_irrefl _ (h.1.1 h'))
      (not_lt.1 fun h' => lt_irrefl _ (h.2.1 h'))

/-- **If the mean of those who live there counts**, persons with less power than the mean of the
others are not wanted.

* `m`, `ω`, `v`: as in `fate` (implicit)
* `hξ`, `hη`, `hβ`, `hr`, `hζ`: the numbers `ξ`, `η`, `β`, `ω_r` and `ζ` are positive
* `hω`: each player stands for a positive number of persons
* `hv`: each person can bring about something if alive
* `b`: whether the first person lives at the start (implicit)
* `p`, `hp`: a behaviour that follows the soft rule if the mean of those counts who live there (`p`
  implicit)

The result: the action after which the first person is dead is the more likely one exactly if this
person would have less power than the other one. -/
theorem fate_mean {m : MetricPar} {ω v : Bool → ℝ} (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hr : 0 < m.ωr) (hζ : 0 < m.ζ) (hω : ∀ h, 0 < ω h) (hv : ∀ h, 0 < v h)
    {b : Bool} {p : Sit Unit (fun _ => Fate) → Bool → ℝ}
    (hp : ((fate m ω v).counting (fate_ok m ω v) (fun _ h u => if living b h u then ω h else 0)
      (fun _ u => ∑ h, if living b h u then ω h else 0)
      (fateEdge m ω v (fun _ h u => if living b h u then ω h else 0)
        fun _ u => ∑ h, if living b h u then ω h else 0)).Follows p) :
    p [⟨(), .start⟩] true < p [⟨(), .start⟩] false ↔ v true < v false := by
  have ht := endLow_pos m v true
  have hf := endLow_pos m v false
  have hs : 0 < ω true + ω false := add_pos (hω _) (hω _)
  refine (fate_iff hξ hη hβ hr hp
    (X := (ω true * endLow m v true + ω false * endLow m v false) / (ω true + ω false))
    (Y := endLow m v false) (div_pos (add_pos (mul_pos (hω _) ht) (mul_pos (hω _) hf)) hs)
    hf ?_ ?_).1.trans ?_
  · rw [Fintype.sum_bool, Fintype.sum_bool]
    rfl
  · rw [Fintype.sum_bool, Fintype.sum_bool]
    show ((0 : ℝ) * _ + ω false * endLow m v false) / (0 + ω false) = _
    rw [zero_mul, zero_add, zero_add, mul_div_cancel_left₀ _ (hω false).ne']
  · rw [lt_div_iff₀ hs]
    have e : endLow m v false < endLow m v true ↔ v true < v false := by
      rw [endLow, endLow, Real.rpow_lt_rpow_left_iff one_lt_two, neg_lt_neg_iff,
        mul_lt_mul_iff_right₀ hξ, levelI, levelI, mul_lt_mul_iff_right₀ (one_div_pos.2 hζ),
        Real.logb_lt_logb_iff one_lt_two (hv _) (hv _)]
    rw [← e]
    constructor
    · intro h
      by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.1 hc) (hω true).le
      nlinarith
    · intro h
      have := mul_lt_mul_of_pos_left h (hω true)
      nlinarith

/-- **If those count who live there, with a critical level**, a person below the level is not
wanted.

* `m`, `ω`, `v`: as in `fate` (implicit)
* `hξ`, `hη`, `hβ`, `hr`: the numbers `ξ`, `η`, `β` and `ω_r` are positive
* `hω`: each player stands for a positive number of persons
* `c`, `c'`, `hc`: the level, and how much a surplus counts, which is positive (implicit but `hc`)
* `b`: whether the first person lives at the start (implicit)
* `g`, `hg`: a valuation of the long-term lack by which less is better (`g` implicit)
* `p`, `hp`: a behaviour that follows the soft rule with this valuation (`p` implicit)

The result: the action after which the first person is dead is the more likely one exactly if this
person would have less power than the level. -/
theorem fate_level {m : MetricPar} {ω v : Bool → ℝ} (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hr : 0 < m.ωr) (hω : ∀ h, 0 < ω h) {c c' : ℝ} (hc : 0 < c') {b : Bool}
    {g : Sit Unit (fun _ => Fate) → ℝ → ℝ} (hg : ∀ s, StrictAnti (g s))
    {p : Sit Unit (fun _ => Fate) → Bool → ℝ}
    (hp : ((fate m ω v).countingLevel (fate_ok m ω v) c c'
      (fun _ h u => if living b h u then ω h else 0) (fun _ u =>
        Births.signedPow (m.η / m.ξ) c' (∑ h, (if living b h u then ω h else 0) *
          ((2 : ℝ) ^ (-(m.ξ * levelI m.ζ ((fate m ω v).edgeV h u))) - WholeLow.lowOf m.ξ c)) /
            m.ωr)).FollowsBy g p) :
    p [⟨(), .start⟩] true < p [⟨(), .start⟩] false ↔ levelI m.ζ (v true) < c := by
  refine (fate_lt_iff hβ hp true false).trans ((hg _).lt_iff_gt.trans ?_)
  have e : ∀ x y : ℝ, Births.signedPow (m.η / m.ξ) c' x / m.ωr <
      Births.signedPow (m.η / m.ξ) c' y / m.ωr ↔ x < y := fun x y => by
    rw [div_lt_div_iff_of_pos_right hr, (Births.signedPow_strictMono (div_pos hη hξ) hc).lt_iff_lt]
  refine (e _ _).trans ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  show (0 : ℝ) * _ + ω false * (endLow m v false - WholeLow.lowOf m.ξ c) <
    ω true * (endLow m v true - WholeLow.lowOf m.ξ c) +
      ω false * (endLow m v false - WholeLow.lowOf m.ξ c) ↔ _
  rw [zero_mul, add_lt_add_iff_right, mul_pos_iff_of_pos_left (hω true), sub_pos, endLow,
    WholeLow.lowOf, Real.rpow_lt_rpow_left_iff one_lt_two, neg_lt_neg_iff,
    mul_lt_mul_iff_right₀ hξ]

end SafeAgents.OpenHier
