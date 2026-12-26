import Trial.Levels.EntityBounds
import Trial.AxiomPool.ChanceLemmas
import Trial.AxiomPool.OthersGames
import Trial.AxiomPool.OptionsLemmas

/-!
# A player that acts for a group as one: the group's power against the right value

Plan task 6.6 (trial, for review). A coarse model may give a group one player that decides for all:
it chooses one plan for the group and reads what any member sees. How does the power of this player
compare with the value `oneValue` of the members' own powers, which is the right input for the
player that stands for these humans (`EntityValue.lean`)?

* `countFrom`, `powerFrom`: the note's count and power for given capabilities.
* **`oneValue_powerFrom_le`**: if no member has more of any capability than another player, then the
  one value of the members' powers is at most the power of that player; it is the same exactly if
  every member has all its capabilities.
* `Team`: the plans of each member, the plans of the group as one, and that the plans of all members
  together are a plan of the group.
* **`Team.chain`**: for every goal, the chance that a member can be sure of alone is at most its
  chance against any believed behaviour of the others, this is at most the best chance of all tuples
  of the members' plans, and this is at most the chance of the group as one.
* **`Team.oneValue_le`**: so the right value is at most the power of the group as one, and it is the
  same exactly if every member alone attains every goal as well as the group.
* `Team.le_oneValue`: the least of the powers that members can be sure of is a lower bound.

How far the group's power can be from the right value is in `EntityTeamEx.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `countFrom`, `powerFrom`, `Team` with `group`, `tuples`, `member`, `sure`, `IsBelief`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births Pool

namespace Entity

/-! ### Power from given capabilities -/

section Capabilities

variable {Γ : Type} [Fintype Γ]

/-- **The count of goals for given capabilities**: `∑_g μ_g^(1−ζ) C_g^ζ`.

* `[Fintype Γ]`: `Γ` is finite
* `Γ`: the goals (implicit), finitely many
* `ζ`: the exponent of capabilities
* `v`: the volumes of the goals
* `C`: the capability for each goal

The result is a real number. -/
noncomputable def countFrom (ζ : ℝ) (v C : Γ → ℝ) : ℝ := ∑ g, v g ^ (1 - ζ) * C g ^ ζ

/-- **Individual power for given capabilities**: `(1/ζ) log₂` of the count.

* `[Fintype Γ]`: `Γ` is finite
* `Γ`: the goals (implicit), finitely many
* `ζ`: the exponent of capabilities
* `v`: the volumes of the goals
* `C`: the capability for each goal

The result is a real number, in bits. -/
noncomputable def powerFrom (ζ : ℝ) (v C : Γ → ℝ) : ℝ := 1 / ζ * Real.logb 2 (countFrom ζ v C)

/-- the power of a menu is that of its capabilities.

* `[Fintype Ω]`: `Ω` is finite
* `M`: the menu
* `Ω`: the outcomes (implicit), finitely many
* `ζ`: the exponent of capabilities
* `G`: the goals, `M`: the menu

The result is the equation. -/
theorem goalPower_eq {Ω : Type} [Fintype Ω] (ζ : ℝ) (G : Goals Ω) (M : Menu Ω) :
    goalPower ζ G M = powerFrom ζ G.vol fun g => M.best (G.util g) := rfl

variable {ζ : ℝ} {v C C' : Γ → ℝ}

/-- more capability for every goal is at least as much power.

* `Γ`: the goals (implicit)
* `[Fintype Γ]`: `Γ` is finite
* `hζ`, `hv`, `h0`, `h`: `0 < ζ`; `∀ (g : Γ), 0 < v g`; `∀ (g : Γ), 0 ≤ C g`; `∀ (g : Γ), C g ≤ C'
  g`
* `ζ`: the exponent (implicit), `hζ`: positive
* `v`: the volumes (implicit), `hv`: positive
* `C`, `C'`: the capabilities (implicit), `h0`: those of the first are not negative, `h`: they are
  at most those of the second
* `hpos`: the first count is positive, as it is if some goal is attained anyway

The result is the inequality of the two powers. -/
theorem powerFrom_le (hζ : 0 < ζ) (hv : ∀ g, 0 < v g) (h0 : ∀ g, 0 ≤ C g) (h : ∀ g, C g ≤ C' g)
    (hpos : 0 < countFrom ζ v C) : powerFrom ζ v C ≤ powerFrom ζ v C' :=
  mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two hpos
    (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h0 g) (h g) hζ.le)
      (Real.rpow_nonneg (hv g).le _))) (one_div_pos.2 hζ).le

/-- with at most the capabilities of another, equal power means equal capabilities.

* `Γ`: the goals (implicit)
* `[Fintype Γ]`: `Γ` is finite
* `ζ`, `hζ`, `v`, `hv`, `C`, `C'`, `h0`, `h`, `hpos`: as in `powerFrom_le`

The result is the equivalence. -/
theorem powerFrom_eq_iff (hζ : 0 < ζ) (hv : ∀ g, 0 < v g) (h0 : ∀ g, 0 ≤ C g)
    (h : ∀ g, C g ≤ C' g) (hpos : 0 < countFrom ζ v C) :
    powerFrom ζ v C = powerFrom ζ v C' ↔ ∀ g, C g = C' g := by
  refine ⟨fun he g => ?_, fun he => by rw [funext he]⟩
  by_contra hne
  have hlt : countFrom ζ v C < countFrom ζ v C' :=
    Finset.sum_lt_sum (fun g _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (h0 g) (h g) hζ.le) (Real.rpow_nonneg (hv g).le _))
      ⟨g, Finset.mem_univ g, mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (h0 g) (lt_of_le_of_ne (h g) hne) hζ) (Real.rpow_pos_of_pos (hv g) _)⟩
  exact he.not_lt (mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two hpos hlt)
    (one_div_pos.2 hζ))

variable {I : Type} [Fintype I] [Nonempty I]

/-- **The one value is at most a power that no member exceeds**, and it is equal to it exactly if
all members have this power.

* `I`: the members (implicit)
* `[Fintype I]`, `[Nonempty I]`: `I` is finite; `I` is not empty
* `hξ`, `hω`, `h`: `0 < ξ`; `∀ (i : I), 0 < ω i`; `∀ (i : I), x i ≤ b`
* `ξ`: the exponent over the humans (implicit), `hξ`: positive
* `ω`: the numbers of humans of the members (implicit), `hω`: positive
* `x`: the powers of the members (implicit)
* `b`: the power that no member exceeds (implicit), `h`: none does

The result is the pair of the inequality and the equivalence. -/
theorem oneValue_players_le {ξ : ℝ} (hξ : 0 < ξ) {ω : I → ℝ} (hω : ∀ i, 0 < ω i) {x : I → ℝ}
    {b : ℝ} (h : ∀ i, x i ≤ b) :
    oneValue ξ (players ω x) ≤ b ∧ (oneValue ξ (players ω x) = b ↔ ∀ i, x i = b) := by
  have hm := players_peopled hω x
  have hmem : ∀ {q}, q ∈ players ω x ↔ ∃ i, (ω i, x i) = q := by simp [players]
  have h1 : oneValue ξ (players ω x) ≤ b := by
    refine oneValue_le_of hξ hm (c := b) ?_
    rw [sub_self, lowOf_zero, mul_one]
    refine Multiset.sum_map_le_sum_map Prod.fst (fun q => q.1 * lowOf ξ (q.2 - b)) fun q hq => ?_
    obtain ⟨i, rfl⟩ := hmem.1 hq
    have := (lowOf_le hξ).2 (sub_nonpos.2 (h i))
    rw [lowOf_zero] at this
    exact le_mul_of_one_le_right (hω i).le this
  refine ⟨h1, fun he i => ?_, fun he => ?_⟩
  · by_contra hne
    have h2 := sum_lowOf_sub hξ.ne' hm b
    rw [he, sub_self, lowOf_zero, mul_one] at h2
    refine h2.not_gt (Multiset.sum_lt_sum (f := Prod.fst) (fun q hq => ?_)
      ⟨_, hmem.2 ⟨i, rfl⟩, ?_⟩)
    · obtain ⟨j, rfl⟩ := hmem.1 hq
      have := (lowOf_le hξ).2 (sub_nonpos.2 (h j))
      rw [lowOf_zero] at this
      exact le_mul_of_one_le_right (hω j).le this
    · have := (lowOf_lt_iff hξ).2 (sub_neg.2 (lt_of_le_of_ne (h i) hne))
      rw [lowOf_zero] at this
      exact lt_mul_of_one_lt_right (hω i) this
  · obtain ⟨⟨h3, -⟩, -⟩ := oneValue_mem hξ hm (a := b) (b := b) fun q hq => by
      obtain ⟨i, rfl⟩ := hmem.1 hq
      exact ⟨(he i).ge, (he i).le⟩
    exact le_antisymm h1 h3

/-- **Members with at most the capabilities of another player**: the one value of their powers is at
most the power of that player, and it is equal to it exactly if every member has all capabilities of
that player.

* `Γ`, `I`: the goals, the members (implicit)
* `[Fintype Γ]`, `[Fintype I]`, `[Nonempty I]`: `Γ` is finite; `I` is finite; `I` is not empty
* `hξ`, `hζ`, `hv`, `hω`: `0 < ξ`; `0 < ζ`; `∀ (g : Γ), 0 < v g`; `∀ (i : I), 0 < ω i`
* `h0`, `h`: `∀ (i : I) (g : Γ), 0 ≤ c i g`; `∀ (i : I) (g : Γ), c i g ≤ C g`
* `ξ`: the exponent over the humans (implicit), `hξ`: positive
* `ζ`: the exponent of capabilities (implicit), `hζ`: positive
* `v`: the volumes (implicit), `hv`: positive
* `ω`: the numbers of humans of the members (implicit), `hω`: positive
* `c`: the capabilities of the members (implicit), `h0`: not negative
* `C`: the capabilities of the other player (implicit), `h`: no member has more of any
* `hpos`: the counts of the members are positive

The result is the pair of the inequality and the equivalence. -/
theorem oneValue_powerFrom_le {ξ : ℝ} (hξ : 0 < ξ) (hζ : 0 < ζ) (hv : ∀ g, 0 < v g) {ω : I → ℝ}
    (hω : ∀ i, 0 < ω i) {c : I → Γ → ℝ} (h0 : ∀ i g, 0 ≤ c i g) (h : ∀ i g, c i g ≤ C g)
    (hpos : ∀ i, 0 < countFrom ζ v (c i)) :
    oneValue ξ (players ω fun i => powerFrom ζ v (c i)) ≤ powerFrom ζ v C ∧
      (oneValue ξ (players ω fun i => powerFrom ζ v (c i)) = powerFrom ζ v C ↔
        ∀ i g, c i g = C g) := by
  obtain ⟨h1, h2⟩ := oneValue_players_le hξ hω fun i => powerFrom_le hζ hv (h0 i) (h i) (hpos i)
  exact ⟨h1, h2.trans (forall_congr' fun i => powerFrom_eq_iff hζ hv (h0 i) (h i) (hpos i))⟩

end Capabilities

/-! ### Teams -/

/-- **A team**: finitely many members, and the player that acts for all of them as one.

* `I`: the members
* `Ω`: the outcomes

A plan of a member is a rule that reads what the member itself sees; a plan of the group as one may
read what any member sees. Both can cover several rounds. The result is the type of teams. -/
structure Team (I Ω : Type) where
  /-- the plans of each member -/
  Plan : I → Type
  /-- the plans of the group as one player -/
  Joint : Type
  /-- each member has finitely many plans -/
  [finPlan : ∀ i, Fintype (Plan i)]
  /-- each member has at least one plan -/
  [nePlan : ∀ i, Nonempty (Plan i)]
  /-- the group as one has finitely many plans -/
  [finJoint : Fintype Joint]
  /-- a plan of every member together is a plan of the group as one -/
  asOne : (∀ i, Plan i) → Joint
  /-- the probability of each outcome under each plan of the group as one -/
  law : Joint → Ω → ℝ

attribute [instance] Team.finPlan Team.nePlan Team.finJoint

namespace Team

variable {I Ω : Type}

/-- the group as one has at least one plan.

* `I`, `Ω`: the members and the outcomes (implicit)
* `T`: the team

The result is the instance. -/
instance (T : Team I Ω) : Nonempty T.Joint := ⟨T.asOne fun _ => Classical.arbitrary _⟩

/-- every plan of the group as one has a probability law on the outcomes.

* `I`, `Ω`: the members, the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `T`: the team

The result is a proposition. -/
def Ok [Fintype Ω] (T : Team I Ω) : Prop := ∀ j, (∀ ω, 0 ≤ T.law j ω) ∧ ∑ ω, T.law j ω = 1

/-- **The menu of the group as one.**

* `I`, `Ω`: the members, the outcomes (implicit)
* `T`: the team

The result is the menu on the outcomes whose options are the plans of the group as one. -/
def group (T : Team I Ω) : Menu Ω where
  Opt := T.Joint
  law := T.law

variable [Fintype I] [DecidableEq I]

/-- **What the members can bring about together**, each with its own plan.

* `I`, `Ω`: the members, the outcomes (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `T`: the team

The result is the menu on the outcomes whose options are the tuples of the members' plans. -/
def tuples (T : Team I Ω) : Menu Ω where
  Opt := ∀ i, T.Plan i
  law := fun g => T.law (T.asOne g)

/-- **What one member can bring about** against the believed behaviour of the others.

* `I`, `Ω`: the members, the outcomes (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `T`: the team
* `i`: the member
* `b`: the believed probability of each tuple of plans; the entry of `i` itself is not used

The result is the menu on the outcomes whose options are the plans of the member. -/
noncomputable def member (T : Team I Ω) (i : I) (b : (∀ j, T.Plan j) → ℝ) : Menu Ω where
  Opt := T.Plan i
  law := fun h ω => ∑ g, b g * T.law (T.asOne (Function.update g i h)) ω

/-- **The chance that one member can be sure of**, whatever the others do: the best over its plans
of the least chance over the plans of the others.

* `I`: the members (implicit)
* `[Fintype I]`, `[DecidableEq I]`, `[Fintype Ω]`: `I` is finite; equality in `I` can be decided;
  `Ω` is finite
* `Ω`: the outcomes, finitely many
* `T`: the team
* `i`: the member
* `u`: the degree to which each outcome attains the goal

The result is a real number. -/
noncomputable def sure [Fintype Ω] (T : Team I Ω) (i : I) (u : Ω → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun h : T.Plan i =>
    Finset.univ.inf' Finset.univ_nonempty fun g : ∀ j, T.Plan j =>
      ∑ ω, T.law (T.asOne (Function.update g i h)) ω * u ω

/-- a believed behaviour is a probability law on the tuples of plans.

* `I`, `Ω`: the members, the outcomes (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `T`: the team
* `b`: the believed probabilities

The result is a proposition. -/
def IsBelief (T : Team I Ω) (b : (∀ j, T.Plan j) → ℝ) : Prop := (∀ g, 0 ≤ b g) ∧ ∑ g, b g = 1

variable [Fintype Ω] {T : Team I Ω}

/-- the menus of a team are proper.

* `I`, `Ω`: the members, the outcomes (implicit)
* `[Fintype I]`, `[DecidableEq I]`, `[Fintype Ω]`: `I` is finite; equality in `I` can be decided;
  `Ω` is finite
* `hT`: `T.Ok`
* `T`: the team (implicit), `hT`: its plans have probability laws

The result: so have the options of the menus of the group as one, of all tuples, and of each member
against a believed behaviour. -/
theorem Ok.menus (hT : T.Ok) : T.group.Ok ∧ T.tuples.Ok ∧
    ∀ i b, T.IsBelief b → (T.member i b).Ok :=
  ⟨hT, fun g => hT (T.asOne g), fun i b hb h =>
    ⟨fun ω => Finset.sum_nonneg fun g _ => mul_nonneg (hb.1 g) ((hT _).1 ω), by
      show ∑ ω, ∑ g, b g * T.law (T.asOne (Function.update g i h)) ω = 1
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (hT _).2, mul_one, hb.2]⟩⟩

omit [Fintype Ω] in
/-- a member against a believed behaviour draws one of the tuples.

* `I`, `Ω`: the members, the outcomes (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hb`: `T.IsBelief b`
* `T`: the team (implicit)
* `i`: the member
* `b`: the believed behaviour (implicit), `hb`: a probability law

The result is `Menu.Within`. -/
theorem member_within (i : I) {b : (∀ j, T.Plan j) → ℝ} (hb : T.IsBelief b) :
    (T.member i b).Within T.tuples := fun h => by
  classical
  -- the indicator of a tuple
  obtain ⟨d, hd, hd'⟩ : ∃ d : (∀ i, T.Plan i) → (∀ i, T.Plan i) → ℝ, (∀ k, d k k = 1) ∧
      ∀ k l, k ≠ l → d k l = 0 :=
    ⟨fun k l => if k = l then 1 else 0, fun k => by simp, fun k l h => by simp [h]⟩
  have hd0 : ∀ k l, 0 ≤ d k l := fun k l => by
    rcases eq_or_ne k l with rfl | h
    · rw [hd]; exact zero_le_one
    · rw [hd' k l h]
  have sum_d : ∀ (k : ∀ i, T.Plan i) (f : (∀ i, T.Plan i) → ℝ), ∑ l, d k l * f l = f k :=
    fun k f => by
      rw [Finset.sum_eq_single k (fun l _ h => by rw [hd' k l h.symm, zero_mul])
        fun h => absurd (Finset.mem_univ k) h, hd, one_mul]
  refine ⟨fun k => ∑ g, b g * d (Function.update g i h) k, fun k =>
    Finset.sum_nonneg fun g _ => mul_nonneg (hb.1 g) (hd0 _ _), ?_, fun ω => ?_⟩
  · show ∑ k : ∀ i, T.Plan i, ∑ g, b g * d (Function.update g i h) k = 1
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun g _ => ?_).trans hb.2
    rw [← Finset.mul_sum]
    have := sum_d (Function.update g i h) fun _ => 1
    simp only [mul_one] at this
    rw [this, mul_one]
  · show ∑ g, b g * T.law (T.asOne (Function.update g i h)) ω =
      ∑ k : ∀ i, T.Plan i, (∑ g, b g * d (Function.update g i h) k) * T.law (T.asOne k) ω
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_d (Function.update g i h) fun k => T.law (T.asOne k) ω]

/-- **The chain of capabilities.**

* `I`, `Ω`: the members, the outcomes (implicit)
* `[Fintype I]`, `[DecidableEq I]`, `[Fintype Ω]`: `I` is finite; equality in `I` can be decided;
  `Ω` is finite
* `hb`: `T.IsBelief b`
* `T`: the team (implicit)
* `i`: the member
* `b`: a believed behaviour of the others (implicit), `hb`: a probability law
* `u`: the degree to which each outcome attains the goal

The result: the chance that the member can be sure of is at most its chance against `b`, this is at
most the best chance of the tuples, and this is at most the chance of the group as one. -/
theorem chain (i : I) {b : (∀ j, T.Plan j) → ℝ} (hb : T.IsBelief b) (u : Ω → ℝ) :
    T.sure i u ≤ (T.member i b).best u ∧ (T.member i b).best u ≤ T.tuples.best u ∧
      T.tuples.best u ≤ T.group.best u := by
  refine ⟨Finset.sup'_le _ _ fun h _ => ?_, (member_within i hb).best_le u,
    (Menu.Sub.within fun g => ⟨T.asOne g, rfl⟩ : T.tuples.Within T.group).best_le u⟩
  refine le_trans ?_ ((T.member i b).le_best u h)
  have e : ∑ ω, (T.member i b).law h ω * u ω =
      ∑ g, b g * ∑ ω, T.law (T.asOne (Function.update g i h)) ω * u ω := by
    show ∑ ω, (∑ g, b g * T.law (T.asOne (Function.update g i h)) ω) * u ω = _
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [e]
  calc _ = ∑ g, b g * Finset.univ.inf' Finset.univ_nonempty fun g : ∀ j, T.Plan j =>
        ∑ ω, T.law (T.asOne (Function.update g i h)) ω * u ω := by
        rw [← Finset.sum_mul, hb.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun g _ =>
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ g)) (hb.1 g)

/-- what a member can be sure of is not negative.

* `I`, `Ω`: the members, the outcomes (implicit)
* `[Fintype I]`, `[DecidableEq I]`, `[Fintype Ω]`: `I` is finite; equality in `I` can be decided;
  `Ω` is finite
* `hT`, `hu`: `T.Ok`; `∀ (ω : Ω), 0 ≤ u ω`
* `T`: the team (implicit), `hT`: its plans have probability laws
* `i`: the member
* `u`: the degree to which each outcome attains the goal (implicit), `hu`: not negative

The result is the inequality. -/
theorem Ok.sure_nonneg (hT : T.Ok) (i : I) {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω) : 0 ≤ T.sure i u := by
  obtain ⟨h⟩ := T.nePlan i
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ h))
  exact Finset.le_inf' _ _ fun g _ =>
    Finset.sum_nonneg fun ω _ => mul_nonneg ((hT _).1 ω) (hu ω)

/-! ### The power of the group against the right value -/

variable [Nonempty I] {ξ ζ : ℝ} {G : Goals Ω}

/-- **The power of the group as one is an upper bound of the right value**, and it is the right
value exactly if every member alone attains every goal as well as the group as one.

* `I`, `Ω`: the members, the outcomes (implicit)
* `[Fintype I]`, `[DecidableEq I]`, `[Fintype Ω]`, `[Nonempty I]`: `I` is finite; equality in `I`
  can be decided; `Ω` is finite; `I` is not empty
* `hT`, `hξ`, `hζ`, `hG`: `T.Ok`; `0 < ξ`; `0 < ζ`; `G.Ok`
* `hS`, `hω`, `hb`: `G.Stays`; `∀ (i : I), 0 < ω i`; `∀ (i : I), T.IsBelief (b i)`
* `T`: the team (implicit), `hT`: its plans have probability laws
* `ξ`: the exponent over the humans (implicit), `hξ`: positive
* `ζ`: the exponent of capabilities (implicit), `hζ`: positive
* `G`: the goals (implicit), `hG`: a proper family, `hS`: to stay is one of them
* `ω`: the numbers of humans of the members (implicit), `hω`: positive
* `b`: what is believed about the others, for each member (implicit), `hb`: probability laws

The result: the one value of the members' powers is at most the power of the group as one, and
equality holds exactly if for every member and every goal the two capabilities are the same. -/
theorem oneValue_le (hT : T.Ok) (hξ : 0 < ξ) (hζ : 0 < ζ) (hG : G.Ok) (hS : G.Stays) {ω : I → ℝ}
    (hω : ∀ i, 0 < ω i) {b : I → (∀ j, T.Plan j) → ℝ} (hb : ∀ i, T.IsBelief (b i)) :
    oneValue ξ (players ω fun i => goalPower ζ G (T.member i (b i))) ≤ goalPower ζ G T.group ∧
      (oneValue ξ (players ω fun i => goalPower ζ G (T.member i (b i))) = goalPower ζ G T.group ↔
        ∀ i g, (T.member i (b i)).best (G.util g) = T.group.best (G.util g)) :=
  oneValue_powerFrom_le hξ hζ hG.1 hω
    (fun i g => Menu.best_nonneg (hT.menus.2.2 i _ (hb i)) fun ω => (hG.2 g ω).1)
    (fun i g => ((T.chain i (hb i) (G.util g)).2.1).trans (T.chain i (hb i) (G.util g)).2.2)
    fun i => options_count_pos ζ hG hS (hT.menus.2.2 i _ (hb i))

/-- **What the members can be sure of alone is a lower bound of the right value.**

* `I`, `Ω`: the members, the outcomes (implicit)
* `[Fintype I]`, `[DecidableEq I]`, `[Fintype Ω]`, `[Nonempty I]`: `I` is finite; equality in `I`
  can be decided; `Ω` is finite; `I` is not empty
* `h`: `∀ (i : I), c ≤ Entity.powerFrom ζ G.vol fun g ↦ T.sure i (G.util g)`
* `T`, `hT`, `ξ`, `hξ`, `ζ`, `hζ`, `G`, `hG`, `ω`, `hω`, `b`, `hb`: as in `Team.oneValue_le`
* `c`: a number (implicit), `h`: every member has at least this power from the chances that it can
  be sure of
* `hpos`: the counts of these chances are positive

The result: the one value of the members' powers is at least `c`. -/
theorem le_oneValue (hT : T.Ok) (hξ : 0 < ξ) (hζ : 0 < ζ) (hG : G.Ok) {ω : I → ℝ}
    (hω : ∀ i, 0 < ω i) {b : I → (∀ j, T.Plan j) → ℝ} (hb : ∀ i, T.IsBelief (b i)) {c : ℝ}
    (h : ∀ i, c ≤ powerFrom ζ G.vol fun g => T.sure i (G.util g))
    (hpos : ∀ i, 0 < countFrom ζ G.vol fun g => T.sure i (G.util g)) :
    c ≤ oneValue ξ (players ω fun i => goalPower ζ G (T.member i (b i))) := by
  have h1 : ∀ i, c ≤ goalPower ζ G (T.member i (b i)) := fun i => (h i).trans
    (powerFrom_le hζ hG.1 (fun g => hT.sure_nonneg i fun ω => (hG.2 g ω).1)
      (fun g => (T.chain i (hb i) (G.util g)).1) (hpos i))
  refine le_oneValue_of hξ (players_peopled hω _) (c := c) ?_
  rw [sub_self, lowOf_zero, mul_one]
  refine Multiset.sum_map_le_sum_map (fun q : ℝ × ℝ => q.1 * lowOf ξ (q.2 - c)) Prod.fst
    fun q hq => ?_
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hq
  have := (lowOf_le hξ).2 (sub_nonneg.2 (h1 i))
  rw [lowOf_zero] at this
  exact mul_le_of_le_one_right (hω i).le this

end Team

end Entity

end SafeAgents
