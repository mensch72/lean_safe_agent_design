import Trial.Rules.RoughTeam
import Trial.Rules.WideProposalPlay

/-!
# Common tables for finitely many robots on a continuum of states

The robots and their menus are finite, but the state and landing types are arbitrary.  `O.along`
is the expected terminal value of a play, computed by rank recursion with integrals over landings.
The main theorem is the continuum analogue of the arranged-charge step in `Team.carefulBy_le`:
if every robot uses its own model after a joint action, but all use the same protected table `F`,
then the expected terminal value is bounded by `F` plus the rank times the budgets and model errors.
-/

namespace SafeAgents

open Hierarchy Constrained Finset MeasureTheory
open Constrained.TeamRule (together)
open HierProposal (meanAct)

namespace Team.Continuum

variable {Rb Act : Type} [Fintype Rb] [DecidableEq Rb] [Fintype Act] [DecidableEq Act]

/-- The sum over all joint actions is the sum over the joint menu. -/
theorem sum_joint_univ {t : Rb → Finset Act} {q : Rb → Act → ℝ}
    (hq : q ∈ lawsOf t) (f : (Rb → Act) → ℝ) :
    ∑ a, joint q a * f a = ∑ a ∈ Fintype.piFinset t, joint q a * f a := by
  classical
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro a _ ha
  have h0 : joint q a = 0 := (joint_mem hq).2.1 a (by
    rw [Finset.mem_toList]
    exact ha)
  rw [h0, zero_mul]

/-- Independent choices on the menus give a probability on all joint actions. -/
theorem joint_sum_univ {t : Rb → Finset Act} {q : Rb → Act → ℝ}
    (hq : q ∈ lawsOf t) : ∑ a, joint q a = 1 := by
  classical
  have h := sum_joint_univ hq (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, ← Finset.sum_map_toList]
  exact (joint_mem hq).2.2

/-- Independent choices give a behaviour in the sense of `WideOpen`. -/
theorem isBehaviour_joint {S : Type} {t : S → Rb → Finset Act} {p : S → Rb → Act → ℝ}
    (hp : ∀ x, p x ∈ lawsOf (t x)) :
    WideOpen.IsBehaviour (fun x a => joint (p x) a) where
  nonneg x a := (joint_mem (hp x)).1 a
  sum_one x := joint_sum_univ (hp x)

variable {H A Ar I S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar I S Y} [Fintype Ar]

/-- **A bound along a continuum play.** This is `WideOpen.along_le` with the single
rank-positivity hypothesis made explicit, so no metric or topological structure is needed. -/
theorem along_le_of_rank_pos {law : S → Ar → Y → ℝ} (hlaw : O.Law law)
    {φ : S → Ar → ℝ} (hφ : WideOpen.IsBehaviour φ)
    {last : S → ℝ} {add : S → Ar → ℝ} {V : S → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hV : ∀ x, 0 ≤ V x) (hlast : ∀ x ∈ O.terminal, last x ≤ V x)
    (hint : ∀ x b, Integrable (fun z => law x b z * V (O.next x z)) (O.vol x))
    (hrank : ∀ x ∉ O.terminal, 0 < O.rank x)
    (h : ∀ x ∉ O.terminal,
      ∑ b, φ x b * (add x b + ∫ z, law x b z * V (O.next x z) ∂O.vol x) ≤ V x + c)
    (x : S) :
    O.along law φ last add x ≤ V x + O.rank x * c := by
  classical
  induction hn : O.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [WideOpen.along_eq hlaw.rank]
    by_cases hx : x ∈ O.terminal
    · rw [ite_eq_left hx]
      exact (hlast x hx).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hc))
    · rw [ite_eq_right hx]
      have h1 : 1 ≤ n := hn ▸ hrank x hx
      have h2 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast h1)
      have h3 : ∀ b, ∫ z, law x b z * O.along law φ last add (O.next x z) ∂O.vol x ≤
          ∫ z, law x b z * V (O.next x z) ∂O.vol x + ((n : ℝ) - 1) * c := fun b => by
        refine WideOpen.integral_le_add (hlaw.nonneg x b) (hlaw.int x b) (hlaw.le_one x hx b)
          (mul_nonneg h2 hc) (fun z => hV _) (hint x b) fun z hz => ?_
        have h4 : O.rank (O.next x z) < n := by
          by_contra h5
          exact hz (hlaw.rank x hx b z (by omega))
        refine (ih _ h4 _ rfl).trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ hc) _)
        rw [le_sub_iff_add_le]
        exact_mod_cast h4
      calc
        ∑ b, φ x b * (add x b + ∫ z, law x b z * O.along law φ last add (O.next x z) ∂O.vol x)
            ≤ ∑ b, (φ x b * (add x b + ∫ z, law x b z * V (O.next x z) ∂O.vol x) +
              φ x b * (((n : ℝ) - 1) * c)) := Finset.sum_le_sum fun b _ => by
                rw [← mul_add]
                exact mul_le_mul_of_nonneg_left (by linarith [h3 b]) (hφ.nonneg x b)
        _ ≤ V x + c + ((n : ℝ) - 1) * c := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, hφ.sum_one, one_mul]
              exact add_le_add_left (h x hx) _
        _ = V x + n * c := by ring

variable {J : Type} [Fintype J]

/-- **Common tables on a continuum of states.** Each robot `i` charges deviations using its own
after-action values `V i k`, but the protected table `F` for the selected limit `j` is common.
If that table is within `η i` of robot `i`'s after-action value after every joint action, and the
arranged action raises its world mean by at most `ρ`, then the expected terminal value is at most
`F x` plus the rank times all robots' budgets and `2 * ∑ i, η i + ρ`.

Only the robots, limits and menus are finite.  No measurability or topology is imposed on `S`;
the required integrability of the protected table after every joint action is explicit. -/
theorem common_table_along_le {H A I S Y : Type} [MeasurableSpace Y]
    {O : WideOpen H A (Rb → Act) I S Y}
    {t : S → Rb → Finset Act} {c : S → Rb → Act}
    {V : Rb → J → S → (Rb → Act) → ℝ} {b : Rb → J → ℝ}
    {w : S → Rb → Act → ℝ} {p : S → Rb → Act → ℝ}
    {law : S → (Rb → Act) → Y → ℝ} {F last : S → ℝ}
    (hlaw : O.Law law) (hp : ∀ x, p x ∈ lawsOf (t x))
    (hcare : ∀ x ∉ O.terminal, ∀ i, ∀ a ∈ t x i,
      p x i a = Real.exp (w x i a - ∑ k, b i k *
        chargeArranged (t x) (V i k x) (c x) i a) /
        ∑ y ∈ t x i, Real.exp (w x i y - ∑ k, b i k *
          chargeArranged (t x) (V i k x) (c x) i y))
    (hb : ∀ i k, 0 ≤ b i k) {j : J} (hj : ∀ i, 0 < b i j)
    (hc : ∀ x ∉ O.terminal, ∀ i, c x i ∈ t x i)
    (hmenu : ∀ x ∉ O.terminal, ∀ i, (t x i).Nonempty)
    {η : Rb → ℝ} (hη : ∀ i, 0 ≤ η i)
    (hV : ∀ x ∉ O.terminal, ∀ i, ∀ a ∈ Fintype.piFinset (t x),
      |(∫ z, law x a z * F (O.next x z) ∂O.vol x) - V i j x a| ≤ η i)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdrift : ∀ x ∉ O.terminal,
      (∫ z, law x (c x) z * F (O.next x z) ∂O.vol x) ≤ F x + ρ)
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ x ∉ O.terminal, ∀ i, ∀ a ∈ t x i, w x i a - w x i (c x i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ x ∉ O.terminal, ∀ i, (t x i).card ≤ n i)
    (hF : ∀ x, 0 ≤ F x)
    (hint : ∀ x a, Integrable (fun z => law x a z * F (O.next x z)) (O.vol x))
    (hlast : ∀ x ∈ O.terminal, last x ≤ F x)
    (hrank : ∀ x ∉ O.terminal, 0 < O.rank x)
    (x : S) :
    O.along law (fun x a => joint (p x) a) last (fun _ _ => 0) x ≤
      F x + O.rank x * (∑ i, (U i + Real.log (n i)) / b i j +
        2 * ∑ i, η i + ρ) := by
  classical
  let C : ℝ := ∑ i, (U i + Real.log (n i)) / b i j + 2 * ∑ i, η i + ρ
  change O.along law (fun x a => joint (p x) a) last (fun _ _ => 0) x ≤
    F x + O.rank x * C
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg
      (add_nonneg
        (sum_nonneg fun i _ => div_nonneg
          (add_nonneg (hU0 i) (Real.log_natCast_nonneg _)) (hj i).le)
        (mul_nonneg zero_le_two (sum_nonneg fun i _ => hη i))) hρ
  have hstep : ∀ x ∉ O.terminal,
      ∑ a, joint (p x) a * (∫ z, law x a z * F (O.next x z) ∂O.vol x) ≤ F x + C := by
    intro x hx
    let g : (Rb → Act) → ℝ := fun a => ∫ z, law x a z * F (O.next x z) ∂O.vol x
    have hmean : ∑ a, joint (p x) a * g a ≤
        g (c x) + ∑ i, ∑ a ∈ t x i, p x i a * chargeArranged (t x) g (c x) i a := by
      rw [sum_joint_univ (hp x) g]
      exact mean_le_arranged (V := g) (hp x) (Fintype.mem_piFinset.2 (hc x hx))
    have hown : ∀ i, ∑ a ∈ t x i,
        p x i a * chargeArranged (t x) (V i j x) (c x) i a ≤
          (U i + Real.log (n i)) / b i j := by
      intro i
      exact soft_charges_le (ch := fun k => chargeArranged (t x) (V i k x) (c x) i)
        (hp x i) (hcare x hx i) (hb i)
        (fun _ _ _ => chargeArranged_nonneg _ _ _ _ _) (hc x hx i)
        (fun _ => chargeArranged_self _ (hmenu x hx) (c x) i)
        (hj i) (hU x hx i) (hn x hx i)
    have hcompare : ∀ i, ∑ a ∈ t x i,
        p x i a * chargeArranged (t x) g (c x) i a ≤
          (U i + Real.log (n i)) / b i j + 2 * η i := by
      intro i
      have hpoint : ∀ a ∈ t x i,
          p x i a * chargeArranged (t x) g (c x) i a ≤
            p x i a * chargeArranged (t x) (V i j x) (c x) i a + p x i a * (2 * η i) := by
        intro a ha
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left
          (chargeArranged_le_add (t := t x) (V := g) (V' := V i j x) (η := η i)
            (fun a ha => by simpa [g] using hV x hx i a ha) (hη i)
            (hmenu x hx) (hc x hx i) ha) ((hp x i).1 a)
      refine (sum_le_sum hpoint).trans ?_
      rw [sum_add_distrib, ← Finset.sum_mul, lawsOf_sum (hp x) i, one_mul]
      exact add_le_add_left (hown i) _
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => hcompare i
    rw [sum_add_distrib, ← mul_sum] at hsum
    have hdrift' : g (c x) ≤ F x + ρ := by simpa [g] using hdrift x hx
    dsimp [C]
    change ∑ a, joint (p x) a * g a ≤ _
    linarith
  refine along_le_of_rank_pos hlaw (isBehaviour_joint hp) hC hF hlast hint hrank ?_ x
  intro x hx
  simpa only [zero_add] using hstep x hx

end Team.Continuum

end SafeAgents
