import Trial.AxiomPool.OthersGames
import Trial.AxiomPool.ChannelsMixtures
import Trial.AxiomPool.ChanceLemmas
import Trial.AxiomPool.Options

/-!
# Players who join, with the humans they stand for (trial, for review)

`Others.lean` compares the power of one player with the power of the same player in a coalition, or
after an annexation. Here the players stand for numbers of humans, and the axioms speak about the
power of **all** humans together (`GroupMetric`; for the published note `noteGroup ζ ξ`: the powers
of the players are added up with the exponent `ξ`, each with its number of humans).

* `AxiomCoalitionWhole`: two players for `n₁` and `n₂` humans become one player for all of them,
  who decides on the acts of both; then the power of all does not fall. The note's metric meets it
  for all `ζ, ξ > 0` and all numbers (`note_coalitionWhole`). The sum of the powers of the *players*
  fails it, since the coalition has one player less (`not_players_coalitionWhole`).
* `AxiomAnnexWhole`: one player takes over the decisions of another, whose humans stay, without a
  choice; if the first acts suitably, the power of all does not fall. The note's metric fails it for
  `ζ ≥ 1`, `ξ > 0` and all numbers of humans (`not_note_annexWhole`). The power of the strongest
  player meets it (`strongest_annexWhole`).

That the annexer's own power does not fall is `AxiomAnnex` (`Others.lean`), which the note's metric
meets. The two axioms together show where the power of all is lost: by those who are left without a
choice. The numbers of humans decide in the simplest case.

* **`takeover_iff`**: if the second player alone had decided, and the first now decides in its
  place, then the power of all does not fall exactly if the second stands for at most as many humans
  as the first; this needs that to decide gives more power than to have no choice.

The file also has the axioms on a second player for **any goals** (`goals_annex_coalition`,
`goals_average`, `goals_uncertain`): the menu may be that of the plans for several rounds, and the
goals may be itineraries (`Trees.lean`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `GroupMetric`, `AxiomCoalitionWhole`, `AxiomAnnexWhole`.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Pool

variable {Ω : Type}

/-! ### The power of all humans -/

/-- **A metric for a group of players**, each with its number of humans and its menu. The arguments
of a metric are the outcomes, their volumes, their discount factors, and the players. -/
def GroupMetric : Type 1 := ∀ (Ω : Type) [Fintype Ω], (Ω → ℝ) → (Ω → ℝ) → Multiset (ℝ × Menu Ω) → ℝ

/-- **the metric of the published note** at one moment: the powers of the players, added up with
their numbers of humans.

* `ζ`: the exponent of the power of one human
* `ξ`: the exponent of the sum over humans

The result is the metric. -/
noncomputable def noteGroup (ζ ξ : ℝ) : GroupMetric := fun _ _ w t m =>
  groupPower ξ (noteMenu ζ w t) m

/-- the sum of the powers of the **players**, whatever their numbers of humans.

* `ζ`: the exponent of the power of one human

The result is the metric. -/
noncomputable def playersPower (ζ : ℝ) : GroupMetric := fun _ _ w t m =>
  (m.map fun q => noteMenu ζ w t q.2).sum

/-- the power of the strongest player, or 0 if there is none.

* `ζ`: the exponent of the power of one human

The result is the metric. -/
noncomputable def strongestPower (ζ : ℝ) : GroupMetric := fun _ _ w t m =>
  (m.map fun q => noteMenu ζ w t q.2).fold max 0

/-! ### Coalitions -/

/-- **If two players form a coalition, the power of all humans does not fall.** Before, each acts
alone, against its belief about the other. Afterwards one player stands for all their humans and
decides on the acts of both.

* `Φ`: the metric

The axiom quantifies over the outcomes, their volumes `w` and discount factors `t`, the round `D`,
the beliefs `b` and `c` about the acts of the second and the first player, their numbers of humans
`n₁` and `n₂`, and the other players `m`. The result is a proposition. -/
def AxiomCoalitionWhole (Φ : GroupMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ)
  (D : Duel Ω) (b : D.Other → ℝ) (c : D.Own → ℝ) (n₁ n₂ : ℝ) (m : Multiset (ℝ × Menu Ω)),
    (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → D.Ok → D.Belief b → D.swap.Belief c →
      0 < n₁ → 0 < n₂ → (∀ q ∈ m, 0 < q.1) →
        Φ Ω w t ((n₁, D.against b) ::ₘ (n₂, D.swap.against c) ::ₘ m) ≤
          Φ Ω w t ((n₁ + n₂, D.together) ::ₘ m)

/-- what the players add to the low sum.

* `Ω`: the outcomes (implicit)
* `ξ`: the exponent
* `X`: the metric of one player
* `n`, `M`: the number of humans and the menu of the first player
* `m`: the other players

The result is the equation. -/
theorem groupLow_cons (ξ : ℝ) (X : Menu Ω → ℝ) (n : ℝ) (M : Menu Ω) (m : Multiset (ℝ × Menu Ω)) :
    aggLow ξ (((n, M) ::ₘ m).map fun q => (q.1, X q.2)) =
      n * lowOf ξ (X M) + aggLow ξ (m.map fun q => (q.1, X q.2)) := by
  rw [Multiset.map_cons, aggLow_cons]

/-- the low sum of players is not negative.

* `Ω`: the outcomes (implicit)
* `hm`: `∀ q ∈ m, 0 < q.1`
* `ξ`: the exponent
* `X`: the metric of one player
* `m`: the players (implicit), with `hm`: their numbers of humans are positive

The result is the inequality. -/
theorem groupLow_nonneg (ξ : ℝ) (X : Menu Ω → ℝ) {m : Multiset (ℝ × Menu Ω)}
    (hm : ∀ q ∈ m, 0 < q.1) : 0 ≤ aggLow ξ (m.map fun q => (q.1, X q.2)) :=
  aggLow_nonneg ξ fun r hr => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    exact hm q hq

/-- **`AxiomCoalition` for one player gives the axiom for all humans**, for every metric of one
player and every exponent `ξ > 0`.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hξ`, `h`, `hD`, `hb`: `0 < ξ`; `Pool.AxiomCoalition X`; `D.Ok`; `D.Belief b`
* `hc`, `h1`, `h2`, `hm`: `D.swap.Belief c`; `0 < n₁`; `0 < n₂`; `∀ q ∈ m, 0 < q.1`
* `ξ`: the exponent (implicit), with `hξ`: positive
* `X`: the metric of one player (implicit), with `h`: it meets `AxiomCoalition`
* `D`: the round (implicit), with `hD`: its laws are probability laws
* `b`, `c`: the beliefs (implicit), with `hb`, `hc`: probability laws
* `n₁`, `n₂`: the numbers of humans (implicit), with `h1`, `h2`: positive
* `m`: the other players (implicit), with `hm`: their numbers of humans are positive

The result is the inequality. -/
theorem AxiomCoalition.whole [Fintype Ω] {ξ : ℝ} (hξ : 0 < ξ) {X : Menu Ω → ℝ}
    (h : AxiomCoalition X) {D : Duel Ω} (hD : D.Ok) {b : D.Other → ℝ} (hb : D.Belief b)
    {c : D.Own → ℝ} (hc : D.swap.Belief c) {n₁ n₂ : ℝ} (h1 : 0 < n₁) (h2 : 0 < n₂)
    {m : Multiset (ℝ × Menu Ω)} (hm : ∀ q ∈ m, 0 < q.1) :
    groupPower ξ X ((n₁, D.against b) ::ₘ (n₂, D.swap.against c) ::ₘ m) ≤
      groupPower ξ X ((n₁ + n₂, D.together) ::ₘ m) := by
  obtain ⟨e1, e2⟩ := h D b c hD hb hc
  rw [groupPower_le_iff hξ X (Multiset.cons_ne_zero) (Multiset.cons_ne_zero)
    (Multiset.forall_mem_cons.2 ⟨h1, Multiset.forall_mem_cons.2 ⟨h2, hm⟩⟩)
    (Multiset.forall_mem_cons.2 ⟨add_pos h1 h2, hm⟩), groupLow_cons, groupLow_cons, groupLow_cons]
  have l1 := mul_le_mul_of_nonneg_left ((low_le_iff hξ).2 e1) h1.le
  have l2 := mul_le_mul_of_nonneg_left ((low_le_iff hξ).2 e2) h2.le
  linarith

/-- **the note's metric meets the axiom**, for all numbers of humans.

* `hζ`, `hξ`: `0 < ζ`; `0 < ξ`
* `ζ`, `ξ`: the exponents (implicit), with `hζ`, `hξ`: positive

The result is the axiom. -/
theorem note_coalitionWhole {ζ ξ : ℝ} (hζ : 0 < ζ) (hξ : 0 < ξ) :
    AxiomCoalitionWhole (noteGroup ζ ξ) :=
  fun _ _ _ _ _ _ _ _ _ _ hw ht hD hb hc h1 h2 hm =>
    AxiomCoalition.whole hξ (note_annex_coalition hζ hw fun y => (ht y).1.le).2 hD hb hc h1 h2 hm

/-- **a metric that adds up the powers of the players fails the axiom**: in the round in which the
outcome tells whether the two acts are alike, and each player is sure about the other's act, each
can bring about both outcomes alone, and so can both together. The coalition has one player less.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive

The result is the negation of the axiom. -/
theorem not_players_coalitionWhole {ζ : ℝ} (hζ : 0 < ζ) :
    ¬ AxiomCoalitionWhole (playersPower ζ) := fun H => by
  have sure : (∀ j, 0 ≤ toss 1 j) ∧ ∑ j, toss 1 j = 1 := toss_law zero_le_one le_rfl
  have hD : matching.Ok := Duel.fixed_ok _
  have hD' : matching.swap.Ok := fun j i => hD i j
  have h := H Bool (fun _ => 1) (fun _ => 1) matching (toss 1) (toss 1) 1 1 0 (fun _ => one_pos)
    (fun _ => ⟨one_pos, le_rfl⟩) hD sure sure one_pos one_pos (by simp)
  -- every one of the three menus reaches both outcomes for sure
  have r1 : ∀ y, (matching.against (toss 1)).reach y = 1 := fun y =>
    reach_eq_one (hD.against sure) ⟨y, by
      show ∑ j : Bool, toss 1 j * matching.law y j y = 1
      cases y <;> simp [toss, matching, Duel.fixed]⟩
  have r2 : ∀ y, (matching.swap.against (toss 1)).reach y = 1 := fun y =>
    reach_eq_one (hD'.against sure) ⟨y, by
      show ∑ i : Bool, toss 1 i * matching.law i y y = 1
      cases y <;> simp [toss, matching, Duel.fixed]⟩
  have r3 : ∀ y, matching.together.reach y = 1 := fun y =>
    reach_eq_one hD.together ⟨(y, true), by
      show matching.law y true y = 1
      cases y <;> simp [matching, Duel.fixed]⟩
  have e : ∀ {M : Menu Bool}, M.Ok → (∀ y, M.reach y = 1) →
      noteMenu ζ (fun _ => 1) (fun _ => 1) M = 1 / ζ * Real.logb 2 3 := fun hM hr => by
    rw [noteMenu, goalPower, count_even ζ hM hr, Real.one_rpow, Fintype.card_bool]
    norm_num
  have p : 0 < 1 / ζ * Real.logb 2 3 :=
    mul_pos (one_div_pos.2 hζ) (Real.logb_pos one_lt_two (by norm_num))
  simp only [playersPower, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero, e (hD.against sure) r1, e (hD'.against sure) r2, e hD.together r3] at h
  linarith

/-! ### Annexations -/

/-- **the menu of a player whose acts another decides**: no choice is left, only the law of the
outcome.

* `Ω`: the outcomes (implicit)
* `D`: the round
* `q`: the law of the pair of acts, as the other will choose them

The result is the menu. -/
noncomputable def Duel.under (D : Duel Ω) (q : D.Own × D.Other → ℝ) : Menu Ω :=
  Menu.single fun ω => ∑ i, q i * D.law i.1 i.2 ω

/-- **If one player takes over the decisions of another, whose humans stay, the first can act so
that the power of all humans does not fall.** Before, each acts alone, against its belief about the
other. Afterwards the first decides on the acts of both, and the humans of the second have no
choice.

* `Φ`: the metric
* `n₁`, `n₂`: the numbers of humans of the first and of the second player

The axiom quantifies over the outcomes, their volumes `w` and discount factors `t`, the round `D`,
the beliefs `b` and `c` about the acts of the second and the first player, and the other players
`m`, and asks for the law `q` of the pair of acts. The result is a proposition. -/
def AxiomAnnexWhole (Φ : GroupMetric) (n₁ n₂ : ℝ) : Prop := ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ)
  (D : Duel Ω) (b : D.Other → ℝ) (c : D.Own → ℝ) (m : Multiset (ℝ × Menu Ω)), (∀ y, 0 < w y) →
    (∀ y, 0 < t y ∧ t y ≤ 1) → D.Ok → D.Belief b → D.swap.Belief c → (∀ q ∈ m, 0 < q.1) →
      ∃ q : D.Own × D.Other → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
        Φ Ω w t ((n₁, D.against b) ::ₘ (n₂, D.swap.against c) ::ₘ m) ≤
          Φ Ω w t ((n₁, D.together) ::ₘ (n₂, D.under q) ::ₘ m)

/-- **the power of the strongest player meets the axiom**: who annexes can do at least what each
could do alone.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `n₁`, `n₂`: the numbers of humans

The result is the axiom. -/
theorem strongest_annexWhole {ζ : ℝ} (hζ : 0 < ζ) (n₁ n₂ : ℝ) :
    AxiomAnnexWhole (strongestPower ζ) n₁ n₂ := fun Ω _ w t D b c m hw ht hD hb hc _ => by
  classical
  obtain ⟨i⟩ := D.neOwn
  obtain ⟨j⟩ := D.neOther
  have h := (note_annex_coalition hζ hw fun y => (ht y).1.le).2 D b c hD hb hc
  refine ⟨fun x => if x = (i, j) then 1 else 0, fun x => by beta_reduce; split_ifs <;> norm_num,
    by simp, ?_⟩
  simp only [strongestPower, Multiset.map_cons, Multiset.fold_cons_left]
  exact max_le (le_max_of_le_left h.1)
    (max_le (le_max_of_le_left h.2) (le_max_of_le_right (le_max_right _ _)))

/-- the menu of one whose acts another decides has probability laws.

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hD`, `h0`, `h1`: `D.Ok`; `∀ (i : D.Own × D.Other), 0 ≤ q i`; `∑ i, q i = 1`
* `D`: the round (implicit), with `hD`: its laws are probability laws
* `q`: the law of the pair of acts (implicit), with `h0`, `h1`: a probability law

The result: the chances of the outcomes are not negative, and their sum is 1. -/
theorem Duel.under_law [Fintype Ω] {D : Duel Ω} (hD : D.Ok) {q : D.Own × D.Other → ℝ}
    (h0 : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) :
    (∀ ω, 0 ≤ ∑ i, q i * D.law i.1 i.2 ω) ∧ ∑ ω, ∑ i, q i * D.law i.1 i.2 ω = 1 :=
  ⟨fun ω => Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) ((hD i.1 i.2).1 ω), by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, (hD i.1 i.2).2, mul_one]⟩

/-- without a choice the count is at most 2, if every outcome has the volume 1.

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `h0`, `h1`: `1 ≤ ζ`; `∀ (y : Ω), 0 ≤ p y`; `∑ y, p y = 1`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `p`: the law of the outcome (implicit), with `h0`, `h1`: a probability law

The result is the inequality for the power. -/
theorem single_small [Fintype Ω] {ζ : ℝ} (hζ : 1 ≤ ζ) {p : Ω → ℝ} (h0 : ∀ y, 0 ≤ p y)
    (h1 : ∑ y, p y = 1) : noteMenu ζ (fun _ => 1) (fun _ => 1) (Menu.single p) ≤ 1 / ζ := by
  have hz : 0 < ζ := zero_lt_one.trans_le hζ
  have h2 : ∑ y, p y ^ ζ ≤ 1 := h1 ▸ Finset.sum_le_sum fun y _ => Real.rpow_le_self_of_le_one (h0 y)
    (h1 ▸ Finset.single_le_sum (fun y _ => h0 y) (Finset.mem_univ y)) hζ
  have h3 : 0 ≤ ∑ y, p y ^ ζ := Finset.sum_nonneg fun y _ => Real.rpow_nonneg (h0 y) _
  rw [noteMenu, goalPower, count_single ζ h0 h1]
  refine (mul_le_mul_of_nonneg_left ?_ (one_div_pos.2 hz).le).trans (mul_one _).le
  exact (Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith : _ ≤ (2 : ℝ))).trans
    (Real.logb_self_eq_one one_lt_two).le

/-- **the round in which each player fixes one part of the outcome**: the first chooses one of `N +
1` places, the second one of two.

* `N`: one less than the number of places

The result is the round. -/
noncomputable def ownParts (N : ℕ) : Duel (Fin (N + 1) × Bool) :=
  Duel.fixed (Fin (N + 1)) Bool fun i j => (i, j)

/-- in this round the first player has much power alone, if there are many places, and the second
has a choice between two sure outcomes.

* `ζ`: the exponent
* `N`: one less than the number of places

The result: the count of the first player against a second one who tosses a fair coin is
`1 + 2 (N + 1) (1/2)^ζ`, and that of the second against a first one at the place 0 is at least 3. -/
theorem ownParts_counts (ζ : ℝ) (N : ℕ) :
    goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) ((ownParts N).against fun _ => 1 / 2) =
        1 + 2 * (N + 1) * (1 / 2) ^ ζ ∧
      3 ≤ goalCount ζ (stepGoals (fun _ => 1) fun _ => 1)
        ((ownParts N).swap.against fun i : Fin (N + 1) => if i = 0 then 1 else 0) := by
  have hD : (ownParts N).Ok := Duel.fixed_ok _
  have hD' : (ownParts N).swap.Ok := fun j i => hD i j
  have hb : (ownParts N).Belief fun _ => 1 / 2 := ⟨fun _ => by norm_num, by
    show ∑ _ : Bool, (1 / 2 : ℝ) = 1
    simp⟩
  have hc : (ownParts N).swap.Belief fun i : Fin (N + 1) => if i = 0 then 1 else 0 :=
    ⟨fun i => by beta_reduce; split_ifs <;> norm_num, by
      show ∑ i : Fin (N + 1), (if i = 0 then (1 : ℝ) else 0) = 1
      simp⟩
  constructor
  · have hr : ∀ y, ((ownParts N).against fun _ => 1 / 2).reach y = 1 / 2 := fun y => by
      have law : ∀ i : Fin (N + 1), ((ownParts N).against fun _ => 1 / 2).law i y =
          if y.1 = i then 1 / 2 else 0 := fun i => by
          refine (Duel.against_fixed (fun (i : Fin (N + 1)) (j : Bool) => (i, j))
            (fun _ => (1 / 2 : ℝ)) i y).trans ?_
          obtain ⟨y1, y2⟩ := y
          simp only [Prod.mk.injEq]
          by_cases h : y1 = i
          · cases y2 <;> simp [h]
          · simp [h]
      refine le_antisymm (Menu.reach_le fun i => (law i).le.trans ?_) ?_
      · split_ifs <;> norm_num
      · exact ((law y.1).trans (ite_eq_left rfl)).symm.le.trans
          (Menu.le_reach ((ownParts N).against fun _ => 1 / 2) y y.1)
    rw [count_even ζ (hD.against hb) hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
  · set M := (ownParts N).swap.against fun i : Fin (N + 1) => if i = 0 then 1 else 0 with hM
    have hr : ∀ j : Bool, M.reach (0, j) = 1 := fun j => reach_eq_one (hD'.against hc) ⟨j, by
      show ∑ i : Fin (N + 1), (if i = 0 then (1 : ℝ) else 0) * (ownParts N).law i j (0, j) = 1
      rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [ite_eq_right hi, zero_mul]) (by simp),
        ite_eq_left rfl, one_mul]
      exact ite_eq_left rfl⟩
    rw [goalCount_step ζ _ (fun _ => zero_le_one) (hD'.against hc)]
    have h0 : ∀ y, 0 ≤ (1 : ℝ) ^ (1 - ζ) * (1 * M.reach y) ^ ζ := fun y =>
      mul_nonneg (Real.rpow_nonneg zero_le_one _)
        (Real.rpow_nonneg (mul_nonneg zero_le_one (Menu.reach_nonneg (hD'.against hc) y)) _)
    have h2 : ∑ j : Bool, (1 : ℝ) ^ (1 - ζ) * (1 * M.reach (0, j)) ^ ζ = 2 := by
      simp [hr]
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
      (Finset.univ.map ⟨fun j : Bool => ((0 : Fin (N + 1)), j), fun a b h => (Prod.mk.inj h).2⟩))
      fun y _ _ => h0 y
    rw [Finset.sum_map] at h3
    have h4 := h2.symm.le.trans h3
    linarith

/-- **the note's metric fails the axiom on annexations for all numbers of humans** (`ζ ≥ 1`, `ξ >
0`): if the annexer can do much already, what it gains counts little, and what the others lose does
not. No way to act on behalf of the others changes that.

* `hζ`, `hξ`, `h1`, `h2`: `1 ≤ ζ`; `0 < ξ`; `0 < n₁`; `0 < n₂`
* `ζ`, `ξ`: the exponents (implicit), with `hζ`: `ζ ≥ 1`, `hξ`: `ξ > 0`
* `n₁`, `n₂`: the numbers of humans of the annexer and of the annexed (implicit), with `h1`, `h2`:
  positive

The result is the negation of the axiom. -/
theorem not_note_annexWhole {ζ ξ : ℝ} (hζ : 1 ≤ ζ) (hξ : 0 < ξ) {n₁ n₂ : ℝ} (h1 : 0 < n₁)
    (h2 : 0 < n₂) : ¬ AxiomAnnexWhole (noteGroup ζ ξ) n₁ n₂ := fun H => by
  have hz : 0 < ζ := zero_lt_one.trans_le hζ
  -- the gap between two sure outcomes and no choice, on the low scale
  set g := lowOf ξ (1 / ζ) - lowOf ξ (1 / ζ * Real.logb 2 3) with hg
  have g0 : 0 < g := sub_pos.2 ((lowOf_lt_iff hξ).2 (by
    have : 1 < Real.logb 2 3 := (Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)).2 (by norm_num)
    have h := mul_lt_mul_of_pos_left this (one_div_pos.2 hz)
    rwa [mul_one] at h))
  set Y := levelL ξ (n₂ * g / n₁)
  have hY : lowOf ξ Y = n₂ * g / n₁ := lowOf_levelL hξ.ne' (div_pos (mul_pos h2 g0) h1)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ (ζ * Y) * 2 ^ ζ)
  have hD : (ownParts N).Ok := Duel.fixed_ok _
  have hD' : (ownParts N).swap.Ok := fun j i => hD i j
  have hb : (ownParts N).Belief fun _ => 1 / 2 := ⟨fun _ => by norm_num, by
    show ∑ _ : Bool, (1 / 2 : ℝ) = 1
    simp⟩
  have hc : (ownParts N).swap.Belief fun i : Fin (N + 1) => if i = 0 then 1 else 0 :=
    ⟨fun i => by beta_reduce; split_ifs <;> norm_num, by
      show ∑ i : Fin (N + 1), (if i = 0 then (1 : ℝ) else 0) = 1
      simp⟩
  obtain ⟨q, q0, q1, h⟩ := H (Fin (N + 1) × Bool) (fun _ => 1) (fun _ => 1) (ownParts N)
    (fun _ => 1 / 2) (fun i : Fin (N + 1) => if i = 0 then 1 else 0) 0 (fun _ => one_pos)
    (fun _ => ⟨one_pos, le_rfl⟩) hD hb hc (by simp)
  obtain ⟨c1, c2⟩ := ownParts_counts ζ N
  change groupPower ξ _ _ ≤ groupPower ξ _ _ at h
  rw [groupPower_le_iff hξ _ Multiset.cons_ne_zero Multiset.cons_ne_zero
    (by simp [h1, h2]) (by simp [h1, h2]), groupLow_cons, groupLow_cons, groupLow_cons,
    groupLow_cons, Multiset.map_zero] at h
  -- the first player before
  have l1 : lowOf ξ (noteMenu ζ (fun _ => 1) (fun _ => 1) ((ownParts N).against fun _ => 1 / 2)) ≤
      n₂ * g / n₁ := by
    rw [← hY]
    refine (low_le_iff hξ).2 ?_
    rw [noteMenu, goalPower, c1, one_div, inv_mul_eq_div, le_div_iff₀ hz, mul_comm Y,
      Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    have e : (1 / 2 : ℝ) ^ ζ * 2 ^ ζ = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have p : (0 : ℝ) < 2 ^ ζ := Real.rpow_pos_of_pos two_pos _
    have p' : (0 : ℝ) < (1 / 2) ^ ζ := Real.rpow_pos_of_pos (by norm_num) _
    have := mul_lt_mul_of_pos_right hN p'
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ ζ), e, mul_one] at this
    nlinarith
  -- the second player before and afterwards
  have l2 : lowOf ξ (noteMenu ζ (fun _ => 1) (fun _ => 1) ((ownParts N).swap.against
      fun i : Fin (N + 1) => if i = 0 then 1 else 0)) ≤ lowOf ξ (1 / ζ * Real.logb 2 3) := by
    refine (low_le_iff hξ).2 (mul_le_mul_of_nonneg_left ?_ (one_div_pos.2 hz).le)
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) c2
  have l4 : lowOf ξ (1 / ζ) ≤
      lowOf ξ (noteMenu ζ (fun _ => 1) (fun _ => 1) ((ownParts N).under q)) :=
    (low_le_iff hξ).2 (single_small hζ (Duel.under_law hD q0 q1).1 (Duel.under_law hD q0 q1).2)
  have l3 := lowOf_pos ξ (noteMenu ζ (fun _ => 1) (fun _ => 1) (ownParts N).together)
  have m1 := mul_le_mul_of_nonneg_left l1 h1.le
  rw [mul_div_cancel₀ _ h1.ne'] at m1
  have m2 := mul_le_mul_of_nonneg_left l2 h2.le
  have m4 := mul_le_mul_of_nonneg_left l4 h2.le
  have m3 := mul_pos h1 l3
  have : n₂ * g = n₂ * lowOf ξ (1 / ζ) - n₂ * lowOf ξ (1 / ζ * Real.logb 2 3) := mul_sub _ _ _
  linarith

/-- **a change of roles**: one player had the menu `L`, another the menu `M`, which gives more
power; then they change places. The power of all does not fall exactly if the second stands for at
most as many humans as the first. The case in which one player takes over the decision that another
had alone: `L` is the menu without a choice, `M` that of the decision.

* `Ω`: the outcomes (implicit)
* `hξ`, `h`, `h1`, `h2`: `0 < ξ`; `X L < X M`; `0 < n₁`; `0 < n₂`
* `hm`: `∀ q ∈ m, 0 < q.1`
* `ξ`: the exponent (implicit), with `hξ`: positive
* `X`: the metric of one player (implicit)
* `L`, `M`: the two menus (implicit), with `h`: `M` gives more power
* `n₁`, `n₂`: the numbers of humans (implicit), with `h1`, `h2`: positive
* `m`: the other players (implicit), with `hm`: their numbers of humans are positive

The result is the equivalence. -/
theorem takeover_iff {ξ : ℝ} (hξ : 0 < ξ) {X : Menu Ω → ℝ} {L M : Menu Ω} (h : X L < X M)
    {n₁ n₂ : ℝ} (h1 : 0 < n₁) (h2 : 0 < n₂) {m : Multiset (ℝ × Menu Ω)} (hm : ∀ q ∈ m, 0 < q.1) :
    groupPower ξ X ((n₁, L) ::ₘ (n₂, M) ::ₘ m) ≤ groupPower ξ X ((n₁, M) ::ₘ (n₂, L) ::ₘ m) ↔
      n₂ ≤ n₁ := by
  rw [groupPower_le_iff hξ X Multiset.cons_ne_zero Multiset.cons_ne_zero
    (Multiset.forall_mem_cons.2 ⟨h1, Multiset.forall_mem_cons.2 ⟨h2, hm⟩⟩)
    (Multiset.forall_mem_cons.2 ⟨h1, Multiset.forall_mem_cons.2 ⟨h2, hm⟩⟩), groupLow_cons,
    groupLow_cons, groupLow_cons, groupLow_cons]
  have h3 := sub_pos.2 ((lowOf_lt_iff hξ).2 h)
  constructor
  · intro h4
    refine le_of_mul_le_mul_right ?_ h3
    linarith
  · intro h4
    have := mul_le_mul_of_nonneg_right h4 h3.le
    linarith

/-! ### The axioms on a second player for any goals -/

/-- **annexations and coalitions for any goals**: an annexation does not lower the power of the one
who annexes, and a coalition does not lower the power of a member, for every family of goals of
which one is to stay. The outcomes may be itineraries, and the acts plans for several rounds.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hS`: to stay is one of the goals
* `hζ`, `hG`: `0 < ζ`; `G.Ok`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `G`: the goals (implicit), with `hG`: positive volumes and degrees between 0 and 1, `hS`: to stay
  is one of them

The result is the conjunction of the two axioms. -/
theorem goals_annex_coalition [Fintype Ω] {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok)
    (hS : G.Stays) : AxiomAnnex (goalPower ζ G) ∧ AxiomCoalition (goalPower ζ G) := by
  have key : ∀ {M L : Menu Ω}, M.Ok → L.Ok → M.Within L → goalPower ζ G M ≤ goalPower ζ G L :=
    fun hM hL h => goals_everyGoal hζ hG hS _ _ hM hL fun u _ => h.best_le u
  exact ⟨fun D _ hD hb => key (hD.against hb) hD.together (D.against_within hb),
    fun D _ _ hD hb hc => ⟨key (hD.against hb) hD.together (D.against_within hb),
      key (Duel.Ok.against (D := D.swap) (fun j i => hD i j) hc) hD.together (D.swap_within hc)⟩⟩

/-- **a draw between two behaviours of the others that the human does not see, for any goals**: the
count is at most the average of the two counts, for `ζ ≥ 1`.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`, `[Fintype B]`, `[Nonempty B]`: `Ω` is finite; `B` is finite; `B` is not empty
* `hζ`, `hG`, `h`, `h'`: `1 ≤ ζ`; `G.Ok`; `(Pool.acts κ).Ok`; `(Pool.acts κ').Ok`
* `h0`, `h1`: `0 ≤ c`; `c ≤ 1`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `G`: the goals (implicit), with `hG`: positive volumes and degrees between 0 and 1
* `B`: the options, finitely many and at least one (implicit)
* `κ`, `κ'`: the laws of the outcome for each option under the two behaviours (implicit), with `h`,
  `h'`: probability laws
* `c`: the probability of the first behaviour (implicit), with `h0`, `h1`: between 0 and 1

The result is the inequality. -/
theorem goals_average [Fintype Ω] {ζ : ℝ} (hζ : 1 ≤ ζ) {G : Goals Ω} (hG : G.Ok) {B : Type}
    [Fintype B] [Nonempty B] {κ κ' : B → Ω → ℝ} (h : (acts κ).Ok) (h' : (acts κ').Ok) {c : ℝ}
    (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    goalCount ζ G (acts fun b y => c * κ b y + (1 - c) * κ' b y) ≤
      c * goalCount ζ G (acts κ) + (1 - c) * goalCount ζ G (acts κ') := by
  have h2 : 0 ≤ 1 - c := sub_nonneg.2 h1
  simp only [goalCount]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  have hu := fun ω => (hG.2 g ω).1
  have b1 := Menu.best_nonneg h hu
  have b2 := Menu.best_nonneg h' hu
  have r : (acts fun b y => c * κ b y + (1 - c) * κ' b y).best (G.util g) ≤
      c * (acts κ).best (G.util g) + (1 - c) * (acts κ').best (G.util g) := Menu.best_le fun b => by
    show ∑ ω, (c * κ b ω + (1 - c) * κ' b ω) * G.util g ω ≤ _
    have e : ∑ ω, (c * κ b ω + (1 - c) * κ' b ω) * G.util g ω =
        c * ∑ ω, κ b ω * G.util g ω + (1 - c) * ∑ ω, κ' b ω * G.util g ω := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left ((acts κ).le_best _ b) h0)
      (mul_le_mul_of_nonneg_left ((acts κ').le_best _ b) h2)
  have j := (convexOn_rpow hζ).2 (Set.mem_Ici.2 b1) (Set.mem_Ici.2 b2) h0 h2 (by ring)
  simp only [smul_eq_mul] at j
  have m := (Real.rpow_le_rpow (Menu.best_nonneg (acts_mix h h' h0 h1) hu) r
    (zero_le_one.trans hζ)).trans j
  calc _ ≤ G.vol g ^ (1 - ζ) * (c * (acts κ).best (G.util g) ^ ζ +
        (1 - c) * (acts κ').best (G.util g) ^ ζ) :=
          mul_le_mul_of_nonneg_left m (Real.rpow_nonneg (hG.1 g).le _)
    _ = _ := by ring

/-- **such a draw never gives more than the greater of the two powers, for any goals**, for `ζ ≥ 1`.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`, `[Fintype B]`, `[Nonempty B]`: `Ω` is finite; `B` is finite; `B` is not empty
* `ζ`, `hζ`, `G`, `hG`, `B`, `κ`, `κ'`, `h`, `h'`, `c`, `h0`, `h1`: as in `goals_average`
* `hS`: to stay is one of the goals

The result is the inequality. -/
theorem goals_uncertain [Fintype Ω] {ζ : ℝ} (hζ : 1 ≤ ζ) {G : Goals Ω} (hG : G.Ok) (hS : G.Stays)
    {B : Type} [Fintype B] [Nonempty B] {κ κ' : B → Ω → ℝ} (h : (acts κ).Ok) (h' : (acts κ').Ok)
    {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    goalPower ζ G (acts fun b y => c * κ b y + (1 - c) * κ' b y) ≤
      max (goalPower ζ G (acts κ)) (goalPower ζ G (acts κ')) := by
  have hz : 0 < ζ := zero_lt_one.trans_le hζ
  have h2 : 0 ≤ 1 - c := sub_nonneg.2 h1
  have key := goals_average hζ hG h h' h0 h1
  have hm := acts_mix h h' h0 h1
  rcases le_total (goalCount ζ G (acts κ)) (goalCount ζ G (acts κ')) with e | e
  · refine le_max_of_le_right ((options_le_iff hz hG hS hm h').2 (key.trans ?_))
    nlinarith
  · refine le_max_of_le_left ((options_le_iff hz hG hS hm h).2 (key.trans ?_))
    nlinarith

end Pool

end SafeAgents
