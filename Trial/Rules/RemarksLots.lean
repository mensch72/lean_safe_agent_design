import SafeAgents.Power.WholeAggForm
import Trial.Rules.Damage
import Trial.Rules.LedgerMany
import Trial.Rules.LedgerSoft
import Trial.Rules.PrincipalsPlay
import Trial.Rules.PrincipalsWorst
import Trial.Rules.PromiseLuckLevel
import Trial.Rules.Wishes

/-!
# Small facts about lots, ledgers, promises and hints

* **One lot before the play, for any rule for one person** (`anyOnce`). Let `f i y u` be the mean of
  `u` at the end if the robot helps person `i` alone, who reports the values `y`. If this is a mean,
  whatever the rule, then a report changes the mean of a number between 0 and 1 by at most the
  weight of the person (`anyOnce_say`), and each person gets the share of the weight of what the
  person would get alone, counted from a lower bound of the values (`anyOnce_share`). So this also
  holds if the robot follows the proposed rule with its restraints for the person on whom the lot
  falls (`obeys_once`).
* **The ledger with probabilities is a lottery times the rule "the worst off first"**
  (`softLedger_worst`): the probability of an action is proportional to its probability in the lot
  times `exp(lam γ W(a))`, where `W(a)` is the soft minimum of the totals after the action, with
  sizes that depend on what is due.
* **The two bounds on what somebody can lack** in a ledger (`ledger_loss`, `loss_many`) differ by a
  factor below 8 (`loss_factor`).
* **After luck the same level and the same shortfall depend on the path** (`path_matters`): the same
  state gets the levels `3/4` and `1`, or `7/8` and `1/2`, on two ways to it. With the same fraction
  it gets `4/5` on both.
* **A hint changes what two choices do together** (`draw_twice`), also for a drawn type: the
  probability of doing the same thing twice rises by a variance, and it stays the same only if all
  types that are possible would do this thing with the same probability (`draw_twice_iff`).
-/

namespace SafeAgents.Constrained

open Finset

/-! ### One lot before the play, for any rule for one person -/

section Once

variable {Ω I : Type} [Fintype I]

/-- **One lot before the play decides whom the robot helps**, for any rule for one person.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `w`: the weight of each person, the chance that the lot falls on them
* `f`: for each person, report and number `u` for each end: the mean of `u` at the end if the robot
  helps this person alone
* `x`: the reported values of each person
* `u`: a number for each end

The result is the mean of `u` at the end. -/
def anyOnce (w : I → ℝ) (f : I → (Ω → ℝ) → (Ω → ℝ) → ℝ) (x : I → Ω → ℝ) (u : Ω → ℝ) : ℝ :=
  ∑ i, w i * f i (x i) u

/-- `Course.lotOnce` is this for the soft rule for one person.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`, `w`: the strength and the weight of each person
* `x`: the reported values of each person
* `T`: the play
* `u`: a number for each end

The result is an equation. -/
theorem lotOnce_eq (α w : I → ℝ) (x : I → Ω → ℝ) (T : Course Ω) (u : Ω → ℝ) :
    Course.lotOnce α w x T u = anyOnce w (fun i y u => Course.alone (α i) y T u) x u := rfl

variable {w : I → ℝ} {f : I → (Ω → ℝ) → (Ω → ℝ) → ℝ}

/-- **With any rule for one person a report has a small say**, if one lot decides before the play.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: persons can be told apart
* `w`, `hw`: the weights, not negative (`w` implicit)
* `f`, `hf`: the means at the end if one person is helped alone, for each person and report; `hf`: a
  number between 0 and 1 has a mean between 0 and 1 (`f` implicit)
* `x`: the reported values of each person
* `i`, `y`: a person and another report of this person
* `u`, `hu`: a number for each end, between 0 and 1 (`u` implicit)

The result: the mean of `u` changes by at most the weight of the person. -/
theorem anyOnce_say [DecidableEq I] (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i y u, (∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) → 0 ≤ f i y u ∧ f i y u ≤ 1) (x : I → Ω → ℝ) (i : I)
    (y : Ω → ℝ) {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) :
    |anyOnce w f (Function.update x i y) u - anyOnce w f x u| ≤ w i := by
  have h : anyOnce w f (Function.update x i y) u - anyOnce w f x u =
      w i * (f i y u - f i (x i) u) := by
    rw [anyOnce, anyOnce, ← sum_sub_distrib, sum_eq_single i]
    · rw [Function.update_self, mul_sub]
    · intro j _ hj
      rw [Function.update_of_ne hj, sub_self]
    · exact fun h => absurd (mem_univ i) h
  rw [h, abs_mul, abs_of_nonneg (hw i)]
  have h1 := hf i y u hu
  have h2 := hf i (x i) u hu
  exact mul_le_of_le_one_right (hw i) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- **With any rule for one person each person gets their share**, if one lot decides before the
play: the share of the weight of what they would get if the robot helped them alone, counted from a
lower bound of the values.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `w`, `hw`: the weights, a law (`w` implicit)
* `f`, `hf`: the means at the end if one person is helped alone; `hf`: a lower bound of a number is
  a lower bound of its mean (`f` implicit)
* `x`: the reported values of each person
* `i`: a person
* `m`, `hx`: a lower bound of the values of this person (`m` implicit)

The result is the inequality. -/
theorem anyOnce_share (hw : IsLaw w)
    (hf : ∀ i y u, ∀ m : ℝ, (∀ ω, m ≤ u ω) → m ≤ f i y u) (x : I → Ω → ℝ) (i : I) {m : ℝ}
    (hx : ∀ ω, m ≤ x i ω) :
    w i * (f i (x i) (x i) - m) ≤ anyOnce w f x (x i) - m := by
  have h1 : anyOnce w f x (x i) - m = ∑ j, w j * (f j (x j) (x i) - m) := by
    simp only [anyOnce, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hw.2, one_mul]
  rw [h1]
  exact single_le_sum (f := fun j => w j * (f j (x j) (x i) - m))
    (fun j _ => mul_nonneg (hw.1 j) (sub_nonneg.2 (hf j (x j) (x i) m hx))) (mem_univ i)

end Once

namespace Proposal

variable {n : ℕ} {St Ar Ah Γ Θ : Type} {D : Proposal n St Ar Ah Γ Θ}

/-- **A smaller number at the end has a smaller mean.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws (`D` implicit)
* `π`, `hπ`: the robot's policy (`π` implicit)
* `u`, `u'`, `h`: two numbers for each state, the first one never greater (`u`, `u'` implicit)
* `s`: the state

The result is the inequality of the means. -/
theorem meanDamage_mono (hD : D.Ok) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π)
    {u u' : St → ℝ} (h : ∀ s, u s ≤ u' s) (s : St) :
    D.meanDamage u π s ≤ D.meanDamage u' π s := by
  have key : ∀ k s, D.model.rank s < k → D.meanDamage u π s ≤ D.meanDamage u' π s := by
    intro k
    induction k with
    | zero => exact fun s h => absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro s hk
      cases hs : D.model.terminal s with
      | true =>
        rw [meanDamage_end u π hs, meanDamage_end u' π hs]
        exact h s
      | false =>
        rw [meanDamage_step hD u hπ hs, meanDamage_step hD u' hπ hs]
        have hp := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
        refine FinDist.domQB_expect_mono _ hp.1 _ _ fun a ha => ?_
        have ha' := (hπ s).1 a ha
        refine le_of_eq_of_le (after_reads hD hs ha' (g := fun s' =>
          min (D.meanDamage u π s') (D.meanDamage u' π s')) fun s' h' =>
            (min_eq_left (ih s' (h'.trans_le (Nat.le_of_lt_succ hk)))).symm) ?_
        exact FinDist.domQB_expect_mono _ (nextLaw_isProb hD hs ha').1 _ _
          fun s' _ => min_le_right _ _
  exact key _ s (Nat.lt_succ_self _)

/-- **The mean of a constant is the constant.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws (`D` implicit)
* `π`, `hπ`: the robot's policy (`π` implicit)
* `c`: the constant
* `s`: the state

The result is an equation. -/
theorem meanDamage_const (hD : D.Ok) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π)
    (c : ℝ) (s : St) : D.meanDamage (fun _ => c) π s = c := by
  have key : ∀ k s, D.model.rank s < k → D.meanDamage (fun _ => c) π s = c := by
    intro k
    induction k with
    | zero => exact fun s h => absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro s hk
      cases hs : D.model.terminal s with
      | true => rw [meanDamage_end _ π hs]
      | false =>
        rw [meanDamage_step hD _ hπ hs]
        have hp := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
        refine (FinDist.expect_congr _ _ (fun _ => c) fun a ha h0 => ?_).trans ?_
        · have ha' := (hπ s).1 a.1 ⟨a.2, ha, h0⟩
          rw [after_reads hD hs ha' (g := fun _ => c) fun s' h' =>
            ih s' (h'.trans_le (Nat.le_of_lt_succ hk))]
          exact (FinDist.domQB_expect_const _ _).trans (by
            rw [(nextLaw_isProb hD hs ha').2, one_smul])
        · rw [FinDist.domQB_expect_const, hp.2, one_smul]
  exact key _ s (Nat.lt_succ_self _)

/-- **One lot before the play, and then the proposed rule with all its restraints for the person on
whom the lot falls**: a report has a small say, and each person gets their share. The data, the
versions and the behaviour may depend on the person and on their report in any way.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `I`, `[Fintype I]`, `[DecidableEq I]`: the persons who may be helped, finitely many, who can be
  told apart (`I` implicit)
* `w`, `hw`: the weights, a law (`w` implicit)
* `D`, `hD`: the data for each person and report, and their laws (`D` implicit)
* `b`, `v`, `p`, `hp`: the strengths, the versions, and a behaviour that obeys the rule, for each
  person and report (`b`, `v`, `p` implicit)
* `s`: the state at the start
* `x`: the reported values of the ends for each person
* `i`: a person

The result: another report of `i` changes the mean of a number between 0 and 1 by at most `w i`; and
`i` gets at least the share `w i` of what they would get alone, counted from a lower bound of the
values. -/
theorem obeys_once {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ} (hw : IsLaw w)
    {D : I → (St → ℝ) → Proposal n St Ar Ah Γ Θ} (hD : ∀ i y, (D i y).Ok) {b : I → Strengths}
    {v : I → (St → ℝ) → Versions St Ar} {p : I → (St → ℝ) → St → Ar → ℝ}
    (hp : ∀ i y, (D i y).Obeys (b i) (v i y) (p i y)) (s : St) (x : I → St → ℝ) (i : I) :
    (∀ (y u : St → ℝ), (∀ s', 0 ≤ u s' ∧ u s' ≤ 1) →
      |anyOnce w (fun i y u => (D i y).meanDamage u ((D i y).policy (p i y)) s)
          (Function.update x i y) u -
        anyOnce w (fun i y u => (D i y).meanDamage u ((D i y).policy (p i y)) s) x u| ≤ w i) ∧
    ∀ m : ℝ, (∀ s', m ≤ x i s') →
      w i * ((D i (x i)).meanDamage (x i) ((D i (x i)).policy (p i (x i))) s - m) ≤
        anyOnce w (fun i y u => (D i y).meanDamage u ((D i y).policy (p i y)) s) x (x i) - m := by
  have hπ : ∀ i y, IsPolicy (D i y).model.robotMenu ((D i y).policy (p i y)) := fun i y =>
    policy_isPolicy (hD i y) fun s hs => (hp i y s hs).1
  refine ⟨fun y u hu => anyOnce_say hw.1 (fun i y u hu => ⟨?_, ?_⟩) x i y hu, fun m hx =>
    anyOnce_share (f := fun i y u => (D i y).meanDamage u ((D i y).policy (p i y)) s) hw
      (fun i y u m hu => ?_) x i hx⟩
  · exact (meanDamage_const (hD i y) (hπ i y) 0 s).symm.le.trans
      (meanDamage_mono (hD i y) (hπ i y) (fun s' => (hu s').1) s)
  · exact (meanDamage_mono (hD i y) (hπ i y) (fun s' => (hu s').2) s).trans
      (meanDamage_const (hD i y) (hπ i y) 1 s).le
  · exact (meanDamage_const (hD i y) (hπ i y) m s).symm.le.trans
      (meanDamage_mono (hD i y) (hπ i y) hu s)

end Proposal

/-! ### The ledger with probabilities -/

section Soft

open Ledger WholeAgg WholeLow

variable {A P : Type} [Fintype A] [Fintype P]

/-- **The sum of all that is lacking, as a soft minimum of the totals.**

* `P`: the persons (implicit)
* `[Fintype P]`, `[Nonempty P]`: finitely many persons, at least one
* `lam`, `hl`: how strongly a lack counts, not 0 (`lam` implicit)
* `θ`: the part of what is due that is to be reached
* `D`, `T`: what is due to each person, and what each has got

The result: the sum is `exp(−lam W)`, where `W` is the aggregate `−(1/ξ) log₂ ∑ ω_j 2^(−ξ T_j)` of
the totals with `ξ = lam / ln 2` and the sizes `ω_j = exp(lam θ D_j)`. -/
theorem lack_eq_exp [Nonempty P] {lam : ℝ} (hl : lam ≠ 0) (θ : ℝ) (D T : P → ℝ) :
    lack lam θ D T = Real.exp (-(lam * aggOf (lam / Real.log 2)
      (players (fun j => Real.exp (lam * (θ * D j))) T))) := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have e : aggLow (lam / Real.log 2) (players (fun j => Real.exp (lam * (θ * D j))) T) =
      lack lam θ D T := by
    rw [aggLow, players, Multiset.map_map, lack]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ => ?_)
    show Real.exp (lam * (θ * D j)) * (2 : ℝ) ^ (-(lam / Real.log 2 * T j)) = _
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hp := lack_pos lam θ D T
  rw [aggOf, e, levelL, Real.logb]
  refine ((Real.exp_log hp).symm.trans (congrArg Real.exp ?_))
  field_simp

/-- **The ledger with probabilities is the lot times the rule "the worst off first"** on the totals.

* `A`, `P`: the actions, the persons (implicit)
* `[Fintype A]`, `[Fintype P]`, `[Nonempty P]`: finitely many of both, at least one person
* `lam`, `hl`: how strongly a lack counts, not 0 (`lam` implicit)
* `θ`: the part of what is due that is to be reached
* `γ`: how strongly the ledger counts
* `D`, `T`: what is due to each person, and what each has got before the choice
* `o`: the offer: the chance of each action in the lot, and what each person gets from it
* `a`: the action

The result: the probability of `a` is proportional to `lot(a) · exp(lam γ W(a))`, where `W(a)` is
the soft minimum of the totals after `a` that `worstOfRule` uses, with the sizes `exp(lam θ due_j)`.
-/
theorem softLedger_worst [Nonempty P] {lam : ℝ} (hl : lam ≠ 0) (θ γ : ℝ) (D T : P → ℝ)
    (o : Offer A P) (a : A) :
    softLedger lam θ γ D T o a =
      o.lot a * Real.exp (lam * γ * aggOf (lam / Real.log 2)
        (players (fun j => Real.exp (lam * (θ * (D j + o.mean j)))) fun j => T j + o.gain a j)) /
      ∑ b, o.lot b * Real.exp (lam * γ * aggOf (lam / Real.log 2)
        (players (fun j => Real.exp (lam * (θ * (D j + o.mean j))))
          fun j => T j + o.gain b j)) := by
  have h : ∀ b, after lam θ D T o b ^ (-γ) = Real.exp (lam * γ * aggOf (lam / Real.log 2)
      (players (fun j => Real.exp (lam * (θ * (D j + o.mean j)))) fun j => T j + o.gain b j)) :=
    fun b => by
      rw [after, lack_eq_exp hl, ← Real.exp_mul]
      congr 1
      ring
  simp only [softLedger, h]

end Soft

/-- **The two bounds on what somebody can lack differ by a factor below 8.** With a ledger nobody
lacks more than `G √(n ln N / 2)` after `n` choices (`Ledger.ledger_loss`), and for every way to
help without a lot somebody can lack `G √(n ⌊log₂ N⌋) / 10` (`Ledger.loss_many`).

* `N`, `hN`: the number of persons, at least 2 (`N` implicit)
* `n`, `hn`: the number of choices, positive (`n` implicit)
* `G`, `hG`: how much a choice can give, positive (`G` implicit)

The result: the first number is less than 8 times the second one. -/
theorem loss_factor {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) {G : ℝ} (hG : 0 < G) :
    G * √(n * Real.log N / 2) < 8 * (G * √(n * Nat.log 2 N) / 10) := by
  have hk : 1 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by simpa using hN)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have l2 := Real.log_two_lt_d9
  -- `ln N < 1.28 ⌊log₂ N⌋`
  have hlog : Real.log N < 1.28 * Nat.log 2 N := by
    rcases hk.eq_or_lt with h1 | h1
    · have h3 : N ≤ 3 := by
        have := Nat.lt_pow_succ_log_self one_lt_two N
        rw [← h1] at this
        omega
      have h4 : Real.log N ≤ Real.log 3 := Real.log_le_log hN' (by exact_mod_cast h3)
      have h5 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
        rw [← Real.log_mul two_ne_zero (by norm_num)]
        norm_num
      have h6 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      rw [← h1]
      push_cast
      linarith
    · have h3 : (N : ℝ) < 2 ^ (Nat.log 2 N + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two N
      have h4 := Real.log_lt_log hN' h3
      rw [Real.log_pow] at h4
      push_cast at h4
      have h5 : (2 : ℝ) ≤ Nat.log 2 N := by exact_mod_cast h1
      nlinarith [Real.log_pos one_lt_two]
  have h1 : √(n * Real.log N / 2) < 8 / 10 * √(n * Nat.log 2 N) := by
    rw [show (8 / 10 : ℝ) = √((8 / 10) ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
      ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_lt_sqrt (by have := Real.log_natCast_nonneg N; positivity) ?_
    nlinarith [mul_lt_mul_of_pos_left hlog hn']
  calc G * √(n * Real.log N / 2) < G * (8 / 10 * √(n * Nat.log 2 N)) :=
        mul_lt_mul_of_pos_left h1 hG
    _ = _ := by ring

/-! ### After luck: levels that depend on the path -/

section Path

open Luck

/-- **The level of a state after two lots.** First comes a lot with even chances. In one branch the
state in question, where the goal can surely be reached, follows at once. In the other one the best
chance is `1/4`: a second lot leads to the same state with the chance `1/4`, and else to a state
where the goal cannot be reached. The robot has promised `1/2` at the start.

* `R`: the way to hand on a promise

The result: the level of the state after the first branch, and the one after both lots. -/
noncomputable def twoWays (R : HandOn) : ℝ × ℝ :=
  (R Unit ⟨fun _ => 1, fun _ => 1⟩ (R Bool (two (1 / 2) 1 (1 / 4)) (1 / 2) true) (),
    R Bool (two (1 / 4) 1 0) (R Bool (two (1 / 2) 1 (1 / 4)) (1 / 2) false) true)

/-- **The same fraction gives a state one level; the same level and the same shortfall do not**:
with them the level depends on the path to the state.

The result: the two levels, for the three ways to hand on a promise. -/
theorem path_matters : twoWays fractionRule = (4 / 5, 4 / 5) ∧
    twoWays sameLevelRule = (3 / 4, 1) ∧ twoWays sameLossRule = (7 / 8, 1 / 2) := by
  have o1 : (two (1 / 2) 1 (1 / 4)).Ok :=
    two_ok (by norm_num) (by norm_num) ⟨zero_le_one, le_rfl⟩ ⟨by norm_num, by norm_num⟩
  have o2 : (two (1 / 4) 1 0).Ok :=
    two_ok (by norm_num) (by norm_num) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  have o3 : (⟨fun _ => 1, fun _ => 1⟩ : Luck Unit).Ok :=
    ⟨fun _ => one_pos, by simp, fun _ => zero_le_one, fun _ => le_rfl⟩
  have m1 : (two (1 / 2) 1 (1 / 4)).mean = 5 / 8 := by rw [two_mean]; norm_num
  have m2 : (two (1 / 4) 1 0).mean = 1 / 4 := by rw [two_mean]; norm_num
  have m3 : (⟨fun _ => 1, fun _ => 1⟩ : Luck Unit).mean = 1 := by simp [Luck.mean]
  have c1 : ∀ t : ℝ, (two (1 / 2) 1 (1 / 4)).capped t =
      1 / 2 * min 1 t + (1 - 1 / 2) * min (1 / 4) t := fun t => by
    rw [Luck.capped, Fintype.sum_bool]
    rfl
  have c2 : ∀ t : ℝ, (two (1 / 4) 1 0).capped t =
      1 / 4 * min 1 t + (1 - 1 / 4) * min 0 t := fun t => by
    rw [Luck.capped, Fintype.sum_bool]
    rfl
  have c3 : ∀ t : ℝ, (⟨fun _ => 1, fun _ => 1⟩ : Luck Unit).capped t = min 1 t := fun t => by
    simp [Luck.capped]
  have f1 : (two (1 / 2) 1 (1 / 4)).Fits (1 / 2) := ⟨o1, by norm_num, by rw [m1]; norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · show 1 / 2 / (two (1 / 2) 1 (1 / 4)).mean * 1 /
        (⟨fun _ => 1, fun _ => 1⟩ : Luck Unit).mean * 1 = (4 / 5 : ℝ)
      rw [m1, m3]
      norm_num
    · show 1 / 2 / (two (1 / 2) 1 (1 / 4)).mean * (1 / 4) / (two (1 / 4) 1 0).mean * 1 = (4 / 5 : ℝ)
      rw [m1, m2]
      norm_num
  · have h1 : ∀ i, sameLevelRule Bool (two (1 / 2) 1 (1 / 4)) (1 / 2) i =
        min ((two (1 / 2) 1 (1 / 4)).best i) (3 / 4) :=
      sameLevelRule_eq f1 (by rw [c1]; norm_num)
    have e1 : sameLevelRule Bool (two (1 / 2) 1 (1 / 4)) (1 / 2) true = 3 / 4 := by
      rw [h1]
      show min 1 (3 / 4 : ℝ) = 3 / 4
      norm_num
    have e2 : sameLevelRule Bool (two (1 / 2) 1 (1 / 4)) (1 / 2) false = 1 / 4 := by
      rw [h1]
      show min (1 / 4) (3 / 4 : ℝ) = 1 / 4
      norm_num
    refine Prod.ext ?_ ?_
    · show sameLevelRule Unit _ (sameLevelRule Bool _ _ true) () = (3 / 4 : ℝ)
      rw [e1, sameLevelRule_eq (t := 3 / 4) ⟨o3, by norm_num, by rw [m3]; norm_num⟩
        (by rw [c3]; norm_num)]
      show min 1 (3 / 4 : ℝ) = 3 / 4
      norm_num
    · show sameLevelRule Bool _ (sameLevelRule Bool _ _ false) true = (1 : ℝ)
      rw [e2, sameLevelRule_eq (t := 1) ⟨o2, by norm_num, by rw [m2]⟩ (by rw [c2]; norm_num)]
      show min 1 (1 : ℝ) = 1
      norm_num
  · have h1 : ∀ i, sameLossRule Bool (two (1 / 2) 1 (1 / 4)) (1 / 2) i =
        (two (1 / 2) 1 (1 / 4)).best i - min ((two (1 / 2) 1 (1 / 4)).best i) (1 / 8) := fun i => by
      rw [sameLossRule, dual, sameLevelRule_eq f1.dual (t := 1 / 8) (by rw [c1, m1]; norm_num)]
    have e1 : sameLossRule Bool (two (1 / 2) 1 (1 / 4)) (1 / 2) true = 7 / 8 := by
      rw [h1]
      show 1 - min 1 (1 / 8 : ℝ) = 7 / 8
      norm_num
    have e2 : sameLossRule Bool (two (1 / 2) 1 (1 / 4)) (1 / 2) false = 1 / 8 := by
      rw [h1]
      show 1 / 4 - min (1 / 4) (1 / 8 : ℝ) = 1 / 8
      norm_num
    refine Prod.ext ?_ ?_
    · show sameLossRule Unit _ (sameLossRule Bool _ _ true) () = (7 / 8 : ℝ)
      have f3 : (⟨fun _ => 1, fun _ => 1⟩ : Luck Unit).Fits (7 / 8) :=
        ⟨o3, by norm_num, by rw [m3]; norm_num⟩
      rw [e1, sameLossRule, dual, sameLevelRule_eq f3.dual (t := 1 / 8) (by rw [c3, m3]; norm_num)]
      show 1 - min 1 (1 / 8 : ℝ) = 7 / 8
      norm_num
    · show sameLossRule Bool _ (sameLossRule Bool _ _ false) true = (1 / 2 : ℝ)
      have f2 : (two (1 / 4) 1 0).Fits (1 / 8) := ⟨o2, by norm_num, by rw [m2]; norm_num⟩
      rw [e2, sameLossRule, dual, sameLevelRule_eq f2.dual (t := 1 / 2) (by rw [c2, m2]; norm_num)]
      show 1 - min 1 (1 / 2 : ℝ) = 1 / 2
      norm_num

end Path

/-! ### Two choices with a drawn type -/

section Twice

variable {Θ A : Type} [Fintype Θ]

/-- **A hint that tells the type makes it likelier that both of two equal choices end in the same
action**, for a drawn type. Without the hint a type is drawn for each choice, and the two draws are
independent; after the hint both draws give the type.

* `Θ`, `A`: the types, the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength
* `b`, `hb`: the belief, a law (`b` implicit)
* `l`, `hl`: the menu, without repetition (`l` implicit)
* `x`: the value of each action for each type
* `a`, `ha`: an action of the menu (`a` implicit)

The result: with the hint the probability of doing `a` twice is, on average, the one without the
hint plus the variance of the probabilities of `a` for the types. -/
theorem draw_twice (α : ℝ) {b : Θ → ℝ} (hb : IsLaw b) {l : List A} (hl : l.Nodup) (x : A → Θ → ℝ)
    {a : A} (ha : a ∈ l) :
    ∑ θ, b θ * actProb (ownRule (fun _ => α) θ) l x a ^ 2 =
      actProb (Wishes.drawRule α b) l x a ^ 2 +
        ∑ θ, b θ * (actProb (ownRule (fun _ => α) θ) l x a -
          actProb (Wishes.drawRule α b) l x a) ^ 2 := by
  have h : actProb (Wishes.drawRule α b) l x a =
      ∑ θ, b θ * actProb (ownRule (fun _ => α) θ) l x a := lottery_prob _ _ hl x ha
  set q := actProb (Wishes.drawRule α b) l x a
  have e : ∀ θ, b θ * (actProb (ownRule (fun _ => α) θ) l x a - q) ^ 2 =
      b θ * actProb (ownRule (fun _ => α) θ) l x a ^ 2 -
        2 * q * (b θ * actProb (ownRule (fun _ => α) θ) l x a) + q ^ 2 * b θ := fun θ => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [← h, hb.2]
  ring

/-- **The hint changes nothing exactly if all possible types would do the action with the same
probability.**

* `Θ`, `A`: the types, the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength
* `b`, `hb`: the belief, a law (`b` implicit)
* `l`, `hl`: the menu, without repetition (`l` implicit)
* `x`: the value of each action for each type
* `a`, `ha`: an action of the menu (`a` implicit)

The result is the equivalence. -/
theorem draw_twice_iff (α : ℝ) {b : Θ → ℝ} (hb : IsLaw b) {l : List A} (hl : l.Nodup)
    (x : A → Θ → ℝ) {a : A} (ha : a ∈ l) :
    ∑ θ, b θ * actProb (ownRule (fun _ => α) θ) l x a ^ 2 =
        actProb (Wishes.drawRule α b) l x a ^ 2 ↔
      ∀ θ, b θ ≠ 0 → actProb (ownRule (fun _ => α) θ) l x a =
        actProb (Wishes.drawRule α b) l x a := by
  rw [draw_twice α hb hl x ha, add_eq_left,
    sum_eq_zero_iff_of_nonneg fun θ _ => mul_nonneg (hb.1 θ) (sq_nonneg _)]
  refine ⟨fun h θ h0 => ?_, fun h θ _ => ?_⟩
  · have := (mul_eq_zero.1 (h θ (mem_univ θ))).resolve_left h0
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · by_cases h0 : b θ = 0
    · rw [h0, zero_mul]
    · rw [h θ h0, sub_self]
      ring

end Twice

end SafeAgents.Constrained
