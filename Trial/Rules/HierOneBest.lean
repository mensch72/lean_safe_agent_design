import Trial.Rules.HierSurePlays
import Trial.Rules.HierUnreliable

/-!
# When a robot with allowances has exactly one best lottery

The complete rule for a robot that pays for its lotteries (`Trial/Rules/HierRealRule.lean`) lets it
take a best lottery among those that it can afford. Is there only one?

* **`OpenHier.LotCosts.exactly_one_best`**: yes, for each payment, if for each account the lotteries
  that cost at most a given amount form a convex set (`lotteryWorth_unique`).
* This is so for each mean cost, as for harm and long-term power (`OpenHier.mean_convex`), for the
  cost of the dearest action (`OpenHier.dearest_convex`), and for the loss of a person if `ζ ≤ 1`
  (`OpenHier.personLoss_convex`).
* **`Doors.two_best`**: for `ζ > 1` it can fail. A robot that has to open one of two doors, that has
  no reason to prefer one of them, and that cannot afford to toss a coin has two best lotteries. In
  the one it nearly always opens the first door, in the other one the second door.

So for `ζ > 1` the complete rule needs a further sentence that breaks ties, for example in favour of
the default plan. The promises do not depend on it.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

open OpenHier (keepTo lotteryWorth lotteryWorth_cont)

variable {H A Ar ι : Type} {St : ι → Type}

/-- **There is at most one best lottery if what the robot can afford is convex.**

* `Ar`: the actions (implicit)
* `t`: the menu (implicit)
* `w`: what the robot wishes for each action (implicit)
* `S`, `hS`, `hl`: what the robot can afford: a convex set of lotteries over the menu
* `p`, `p'`, `hp`, `hp'`, `h`, `h'`: two best lotteries in this set

The result is an equation. -/
theorem lotteryWorth_unique {t : Finset Ar} {w : Ar → ℝ} {S : Set (Ar → ℝ)} (hS : Convex ℝ S)
    (hl : S ⊆ lawsOn t.toList) {p p' : Ar → ℝ} (hp : p ∈ S) (hp' : p' ∈ S)
    (h : ∀ r ∈ S, lotteryWorth t w r ≤ lotteryWorth t w p)
    (h' : ∀ r ∈ S, lotteryWorth t w r ≤ lotteryWorth t w p') : p = p' := by
  by_contra hne
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
  have hat : a ∈ t := by
    by_contra h1
    exact ha (((hl hp).2.1 a (by simpa using h1)).trans ((hl hp').2.1 a (by simpa using h1)).symm)
  have hm := hS hp hp' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have key : 1 / 2 * lotteryWorth t w p + 1 / 2 * lotteryWorth t w p' <
      lotteryWorth t w ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • p') := by
    unfold lotteryWorth
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_lt_sum (fun b _ => ?_) ⟨a, hat, ?_⟩
    · have h1 := Real.concaveOn_negMulLog.2 ((hl hp).1 b) ((hl hp').1 b)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at h1 ⊢
      linarith
    · have h1 := Real.strictConcaveOn_negMulLog.2 ((hl hp).1 a) ((hl hp').1 a) ha
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at h1 ⊢
      linarith
  linarith [h _ hm, h' _ hm]

namespace OpenHier

variable {N : OpenHier H A Ar ι St} {J : Type} {d : Sit ι St → Ar}
  {y : J → Sit ι St → (Ar → ℝ) → ℝ}

/-- **Exactly one best lottery for each payment**, if for each account the lotteries that cost at
most a given amount form a convex set.

* `H`, `A`, `Ar`, `ι`, `St`, `J`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan (implicit)
* `y`, `hy`: what a lottery costs in each account; such costs are sound
* `hd`: the plan is on the menu
* `s`: the situation (implicit)
* `hs`: the robot moves there
* `c`, `hc`: what can be paid in each account, not negative
* `hv`: for each account the lotteries that can be paid form a convex set
* `w`: what the robot wishes for each action

The result says that there is exactly one best lottery. -/
theorem LotCosts.exactly_one_best (hy : N.LotCosts d y)
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {s : Sit ι St} (hs : N.Moves s) {c : J → ℝ}
    (hc : ∀ j, 0 ≤ c j)
    (hv : ∀ j, Convex ℝ {p | p ∈ lawsOn (N.base.menuAt s).toList ∧ y j s p ≤ c j}) (w : Ar → ℝ) :
    ∃! p, (p ∈ lawsOn (N.base.menuAt s).toList ∧ ∀ j, y j s p ≤ c j) ∧
      ∀ p' ∈ lawsOn (N.base.menuAt s).toList, (∀ j, y j s p' ≤ c j) →
        lotteryWorth (N.base.menuAt s) w p' ≤ lotteryWorth (N.base.menuAt s) w p := by
  obtain ⟨p, hp, hb⟩ := hy.exists_best hd hs hc (lotteryWorth_cont (N.base.menuAt s) w).continuousOn
  refine ⟨p, ⟨hp, hb⟩, fun p' h' => ?_⟩
  refine lotteryWorth_unique (S := {p | p ∈ lawsOn (N.base.menuAt s).toList ∧ ∀ j, y j s p ≤ c j})
    (w := w) ?_ (fun _ h => h.1) h'.1 hp (fun r hr => h'.2 r hr.1 hr.2) fun r hr => hb r hr.1 hr.2
  exact fun q hq q' hq' a b ha hb' hab => ⟨convex_lawsOn _ hq.1 hq'.1 ha hb' hab, fun j =>
    (hv j ⟨hq.1, hq.2 j⟩ ⟨hq'.1, hq'.2 j⟩ ha hb' hab).2⟩

/-- For `ζ ≤ 1` one step of `V` of a person is concave in the lottery of the robot.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hS`: its chances are probabilities, and the signs of the metric
* `hζ`: the exponent of the level `I` is at most 1
* `h`: the person
* `s`: the situation (implicit)
* `p`, `p'`, `hp`, `hp'`: two tables of chances of the robot's actions
* `a`, `b`, `ha`, `hb`, `hab`: the weights of a mixture of both
* `v`, `hv`: the later values, not negative

The result is an inequality. -/
theorem personStep_concave (hS : N.Sound) (hζ : N.par.ζ ≤ 1) (h : H) {s : Sit ι St}
    {p p' : Ar → ℝ} (hp : ∀ a, 0 ≤ p a) (hp' : ∀ a, 0 ≤ p' a) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) {v : Sit ι St → ℝ} (hv : ∀ s, 0 ≤ v s) :
    a * N.personStep h p s v + b * N.personStep h p' s v ≤ N.personStep h (a • p + b • p') s v := by
  match s with
  | [] =>
    show a * (0 : ℝ) + b * 0 ≤ 0
    simp
  | ix :: up =>
    show a * (1 + ∑ y ∈ _, _) + b * (1 + ∑ y ∈ _, _) ≤ 1 + ∑ y ∈ _, _
    rw [mul_add, mul_add, mul_one, mul_one, add_add_add_comm, hab, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine add_le_add le_rfl (sum_le_sum fun y _ => ?_)
    have h3 : ∀ x, 0 ≤ Meas.expect (N.aimOf ix.1 h ix.2 y x) (expFactor N.par.ωH) := fun x =>
      Meas.expect_nonneg (hS.aim ix.1 h ix.2 y x) fun _ _ => (Real.exp_pos _).le
    have h4 := (Real.concaveOn_rpow hS.zeta.le hζ).2
      (sum_nonneg fun x (_ : x ∈ (N.base.model ix.1).robotMenu ix.2) => mul_nonneg (hp x) (h3 x))
      (sum_nonneg fun x (_ : x ∈ (N.base.model ix.1).robotMenu ix.2) => mul_nonneg (hp' x) (h3 x))
      ha hb hab
    have h5 : 0 ≤ ((N.base.model ix.1).wayW h y / N.par.p₀) ^ (1 - N.par.ζ) :=
      Real.rpow_nonneg (Rough.volume_nonneg hS _ _ _) _
    have h6 : ∑ x ∈ (N.base.model ix.1).robotMenu ix.2, (a • p + b • p') x *
        Meas.expect (N.aimOf ix.1 h ix.2 y x) (expFactor N.par.ωH) =
          a * ∑ x ∈ (N.base.model ix.1).robotMenu ix.2, p x *
            Meas.expect (N.aimOf ix.1 h ix.2 y x) (expFactor N.par.ωH) +
          b * ∑ x ∈ (N.base.model ix.1).robotMenu ix.2, p' x *
            Meas.expect (N.aimOf ix.1 h ix.2 y x) (expFactor N.par.ωH) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [smul_eq_mul] at h4
    rw [h6]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 h5) (hv _))
    unfold termReal
    ring

/-- **For `ζ ≤ 1` the lotteries that take at most a given share of a person's `V` form a convex
set.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `d`: the default plan (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hζ`: the exponent of the level `I` is at most 1
* `hd`: the plan is on the menu
* `h`: the person
* `s`: the situation
* `c`, `hc`: what can be paid, not negative

The result is that the set is convex. -/
theorem personLoss_convex (hN : N.Ok) (hS : N.Sound) (hζ : N.par.ζ ≤ 1)
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (h : H) (s : Sit ι St) {c : ℝ} (hc : 0 ≤ c) :
    Convex ℝ {p | p ∈ lawsOn (N.base.menuAt s).toList ∧ N.personLoss d h s p ≤ c} := by
  have hV : ∀ s, 0 < N.V (keepTo d) h s := fun s =>
    zero_lt_one.trans_le (one_le_V hN hS (keepTo_laws hd) h s)
  have e : ∀ p, N.personLoss d h s p ≤ c ↔
      (1 - c) * N.V (keepTo d) h s ≤ N.personStep h p s (N.V (keepTo d) h) := fun p => by
    rw [personLoss, max_le_iff, and_iff_right hc, sub_le_comm, le_div_iff₀ (hV s)]
  intro p hp p' hp' a b ha hb hab
  refine ⟨convex_lawsOn _ hp.1 hp'.1 ha hb hab, (e _).2 ?_⟩
  have h1 := (e p).1 hp.2
  have h2 := (e p').1 hp'.2
  have h3 := personStep_concave hS hζ h (s := s) hp.1.1 hp'.1.1 ha hb hab fun s => (hV s).le
  have h4 := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  rw [← add_mul, hab, one_mul] at h4
  exact h4.trans h3

/-- **The lotteries whose dearest action costs at most a given amount form a convex set**, for every
table of costs.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `s`, `c`, `hc`: as in `personLoss_convex`
* `y`: what each action costs in each situation (implicit)
* `hne`: the menu is not empty

The result is that the set is convex. -/
theorem dearest_convex {y : Sit ι St → Ar → ℝ} {s : Sit ι St} (hne : (N.base.menuAt s).Nonempty)
    {c : ℝ} (hc : 0 ≤ c) :
    Convex ℝ {p | p ∈ lawsOn (N.base.menuAt s).toList ∧ N.dearest y s p ≤ c} := by
  intro p hp p' hp' a b ha hb hab
  refine ⟨convex_lawsOn _ hp.1 hp'.1 ha hb hab, (dearest_le_iff hne hc).2 fun x hx h => ?_⟩
  by_cases h1 : p x = 0
  · refine (dearest_le_iff hne hc).1 hp'.2 x hx fun h2 => h ?_
    simp [h1, h2]
  · exact (dearest_le_iff hne hc).1 hp.2 x hx h1

/-- **The lotteries whose mean cost is at most a given amount form a convex set.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `f`: what each action costs
* `s`: the situation
* `c`: what can be paid

The result is that the set is convex. -/
theorem mean_convex (f : Ar → ℝ) (s : Sit ι St) (c : ℝ) :
    Convex ℝ {p | p ∈ lawsOn (N.base.menuAt s).toList ∧ meanAct (N.base.menuAt s) p f ≤ c} := by
  intro p hp p' hp' a b ha hb hab
  refine ⟨convex_lawsOn _ hp.1 hp'.1 ha hb hab, ?_⟩
  have h1 : meanAct (N.base.menuAt s) (a • p + b • p') f =
      a * meanAct (N.base.menuAt s) p f + b * meanAct (N.base.menuAt s) p' f := by
    unfold HierProposal.meanAct
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1]
  calc _ ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
        (mul_le_mul_of_nonneg_left hp'.2 hb)
    _ = c := by rw [← add_mul, hab, one_mul]

end OpenHier

namespace Doors

open Pile (One)

variable {ζ : ℝ}

/-- **Two best lotteries for `ζ > 1`.** A robot that will open one of two doors, for which nothing
else speaks for one of them, and that cannot afford a toss, has two best lotteries.

* `ζ`, `hζ`: the exponent of the level `I`; it is greater than 1
* `C`, `hC0`, `hC`: what the robot can pay: less than what a toss costs at least
* `c`, `up`: the door that was opened last, and the states of the chain above

The result is the existence of two different best lotteries. -/
theorem two_best (hζ : 1 < ζ) {C : ℝ} (hC0 : 0 ≤ C) (hC : C < (1 - (2 : ℝ) ^ (1 - ζ)) / 2)
    (c : Bool) (up : Sit Unit (One (ℕ × Bool))) : ∃ p p' : Bool → ℝ, p ≠ p' ∧
      ∀ q ∈ ({p, p'} : Set (Bool → ℝ)),
      (q ∈ lawsOn (univ : Finset Bool).toList ∧ (doors ζ).personLoss (fun _ => false) ()
        ((⟨(), (1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) q ≤ C) ∧
      ∀ r ∈ lawsOn (univ : Finset Bool).toList, (doors ζ).personLoss (fun _ => false) ()
        ((⟨(), (1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) r ≤ C →
          lotteryWorth univ (fun _ => 0) r ≤ lotteryWorth univ (fun _ => 0) q := by
  set s : Sit Unit (One (ℕ × Bool)) := (⟨(), (1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up with hs
  let L : (Bool → ℝ) → ℝ := (doors ζ).personLoss (fun _ => false) () s
  let S : Set (Bool → ℝ) := {q | q ∈ lawsOn (univ : Finset Bool).toList ∧ L q ≤ C}
  have h0 : 0 < ζ := zero_lt_one.trans hζ
  have hstep : ∀ q : Bool → ℝ,
      (doors ζ).personStep () q s ((doors ζ).V (keepTo fun _ => false) ()) =
      1 + (q false ^ ζ + q true ^ ζ) := fun q => by
    rw [hs, show (1 : ℕ) = 0 + 1 from rfl, step_doors, V_over, V_over, mul_one, mul_one]
  have hL : ∀ q, L q = max 0 (1 - (1 + (q false ^ ζ + q true ^ ζ)) /
      (doors ζ).V (keepTo fun _ => false) () s) := fun q => by
    show max 0 _ = _
    rw [hstep]
  have hLs : ∀ q : Bool → ℝ, L (fun a => q !a) = L q := fun q => by
    rw [hL, hL, Bool.not_false, Bool.not_true, add_comm (q true ^ ζ)]
  have hls : ∀ q ∈ lawsOn (univ : Finset Bool).toList,
      (fun a => q !a) ∈ lawsOn (univ : Finset Bool).toList := fun q hq => by
    refine ⟨fun a => hq.1 _, fun a ha => absurd (Finset.mem_toList.2 (mem_univ a)) ha, ?_⟩
    have h1 := OpenHier.sum_laws hq
    rw [Fintype.sum_bool] at h1
    rw [Finset.sum_map_toList, Fintype.sum_bool]
    exact (add_comm _ _).trans h1
  have hW : ∀ q : Bool → ℝ, lotteryWorth univ (fun _ => 0) (fun a => q !a) =
      lotteryWorth univ (fun _ => 0) q := fun q => by
    unfold OpenHier.lotteryWorth
    rw [Fintype.sum_bool, Fintype.sum_bool]
    exact add_comm _ _
  have hcont : Continuous L := by
    have : L = fun q => max 0 (1 - (1 + (q false ^ ζ + q true ^ ζ)) /
        (doors ζ).V (keepTo fun _ => false) () s) := funext hL
    rw [this]
    exact continuous_const.max (continuous_const.sub ((continuous_const.add
      (((Real.continuous_rpow_const h0.le).comp (continuous_apply false)).add
        ((Real.continuous_rpow_const h0.le).comp (continuous_apply true)))).div_const _))
  have hK : IsCompact S := (isCompact_lawsOn _).inter_right (isClosed_le hcont continuous_const)
  have hd : ∀ s, (doors ζ).Moves s → false ∈ (doors ζ).base.menuAt s := fun s h => by
    obtain ⟨t, c, up, rfl⟩ := of_moves h
    exact mem_univ _
  have hne : S.Nonempty := by
    refine ⟨keepTo (fun _ => false) s, ?_, ?_⟩
    · exact OpenHier.keepTo_laws (N := doors ζ) (d := fun _ => false) hd s (hs ▸ moves 0 c up)
    · exact (OpenHier.personLoss_plan doors_ok (doors_sound h0) hd ()
        (hs ▸ moves 0 c up)).le.trans hC0
  obtain ⟨p, hp, hb⟩ := hK.exists_isMaxOn hne
    (OpenHier.lotteryWorth_cont (univ : Finset Bool) fun _ => 0).continuousOn
  refine ⟨p, fun a => p !a, fun h => ?_, fun q hq => ?_⟩
  · have h1 : p false = p true := congrFun h false
    have h2 := OpenHier.sum_laws hp.1
    rw [Fintype.sum_bool, h1] at h2
    have h3 : p = fun _ => 1 / 2 := funext fun a => by cases a <;> linarith
    have h4 := toss_costs hζ.le 0 c up
    have h5 : L p ≤ C := hp.2
    rw [h3] at h5
    exact absurd (h4.trans h5) (not_le.2 hC)
  · rcases hq with rfl | hq
    · exact ⟨hp, fun r h1 h2 => hb ⟨h1, h2⟩⟩
    · rw [Set.mem_singleton_iff.1 hq]
      refine ⟨⟨hls p hp.1, (hLs p).trans_le hp.2⟩, fun r h1 h2 => ?_⟩
      rw [hW]
      exact hb ⟨h1, h2⟩

end Doors

end SafeAgents
