import Trial.GoalFree.NoLotsAbove
import SafeAgents.GoalFree.MeanLots

/-!
# Prospects without the axiom on seen lots: the bound from above without a constant

Let `g y` bound the chances of the outcome `y` under all plans, up to a factor `2^J` and on average
in a certain sense (`Cert`). Then `2^X ≤ ∑_y g_y^(1 + c) u_y` for every metric with the numbers
`c`, `χ`, `ρ`, where `u_y` is the number of options of the outcome `y` if it were sure.

* `Cert`, `Cert.mul`: such bounds, and that they multiply for prospects one after the other.
* `PointForm.cert_le`: the bound with a further factor, a power of `J + 1`. A pair of a plan and an
  outcome has the level `k` if its chance is about `2^k` times `g y`. The items of the bound by
  random rooms (`PointForm.rooms_le`) are the pairs of a level and an outcome.
* `PointForm.exists_copies`: `n` plays of the prospect, one after the other.
* **`PointForm.le_of_cert`**: the bound without a factor, since that of `n` plays grows only like a
  power of `n`.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

open Prospect

variable {X : Prospect → ℝ} {c χ ρ θ : ℝ} {A B Ω Ω' : Type} [Nonempty A] [Nonempty B] [Fintype Ω]
  [Fintype Ω'] {q : A → Ω → ℝ} {v d g : Ω → ℝ} {q' : B → Ω' → ℝ} {v' d' g' : Ω' → ℝ} {J J' : ℕ}

/-- **A bound on the chances of all plans**: the chance of each outcome is at most `2^J` times `g
y`, and on average over the outcomes a power of the ratio is at most 1.

* `A`, `Ω`, `[Fintype Ω]`: the plans (implicit); the outcomes (implicit), finitely many
* `q`: the chance of each outcome under each plan
* `θ`: the power of the ratio
* `J`: the number of doublings
* `g`: the bound for each outcome

The three fields are the conditions. -/
structure Cert (θ : ℝ) (J : ℕ) (q : A → Ω → ℝ) (g : Ω → ℝ) : Prop where
  /-- the bound is not negative -/
  nonneg : ∀ y, 0 ≤ g y
  /-- no chance exceeds the bound by more than the factor `2^J` -/
  top : ∀ a y, q a y ≤ 2 ^ J * g y
  /-- under each plan the mean of the power `θ` of the ratio of chance and bound is at most 1 -/
  sum : ∀ a, ∑ y, q a y * (q a y / g y) ^ θ ≤ 1

omit [Nonempty A] [Nonempty B] in
/-- such bounds multiply for two prospects, one after the other, also where the second plan depends
on the first outcome.

* `A`, `Ω`, `[Fintype Ω]`: the plans (implicit); the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `B`, `Ω'`, `[Fintype Ω']`: the further plans (implicit); the further outcomes (implicit), finitely
  many
* `q'`, `v'`, `d'`: the chance of each outcome under each plan; the volume and the time of each
  outcome (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `h'`: the further ones make one, too
* `θ`, `J`, `g`, `hg`: an exponent, a number of doublings and a bound `g` on the chances of all
  plans (implicit), with `GoalFree.Cert θ J q g`
* `g'`, `J'`, `hg'`: a bound for the further prospect (implicit), with its number of doublings
  (implicit) and the same exponent

The result is the bound for the pairs of outcomes. -/
theorem Cert.mul (h : TimedOk q v d) (h' : TimedOk q' v' d') (hg : Cert θ J q g)
    (hg' : Cert θ J' q' g') :
    Cert θ (J + J') (fun (f : A × (Ω → B)) (z : Ω × Ω') => q f.1 z.1 * q' (f.2 z.1) z.2)
      fun z => g z.1 * g' z.2 where
  nonneg := fun z => mul_nonneg (hg.nonneg _) (hg'.nonneg _)
  top := fun f z => by
    refine (mul_le_mul (hg.top f.1 z.1) (hg'.top (f.2 z.1) z.2) (h'.nonneg _ _)
      (mul_nonneg (pow_nonneg two_pos.le _) (hg.nonneg _))).trans (le_of_eq ?_)
    rw [pow_add]
    ring
  sum := fun f => by
    have r0 : ∀ y, 0 ≤ q f.1 y / g y := fun y => div_nonneg (h.nonneg _ _) (hg.nonneg _)
    have r0' : ∀ y z, 0 ≤ q' (f.2 y) z / g' z := fun y z =>
      div_nonneg (h'.nonneg _ _) (hg'.nonneg _)
    have e : ∀ z : Ω × Ω', q f.1 z.1 * q' (f.2 z.1) z.2 *
        (q f.1 z.1 * q' (f.2 z.1) z.2 / (g z.1 * g' z.2)) ^ θ =
          q f.1 z.1 * (q f.1 z.1 / g z.1) ^ θ *
            (q' (f.2 z.1) z.2 * (q' (f.2 z.1) z.2 / g' z.2) ^ θ) := fun z => by
      rw [mul_div_mul_comm, Real.mul_rpow (r0 _) (r0' _ _)]
      ring
    rw [Finset.sum_congr rfl fun z _ => e z, Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (hg.sum f.1)
    show ∑ z, q f.1 y * (q f.1 y / g y) ^ θ * (q' (f.2 y) z * (q' (f.2 y) z / g' z) ^ θ) ≤ _
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (h.nonneg _ _) (Real.rpow_nonneg (r0 _) _))
      (hg'.sum _)

open Classical in
/-- **The bound by levels**, with a factor that grows with the number of doublings.

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `θ`, `J`, `g`, `hg`: an exponent, a number of doublings and a bound `g` on the chances of all
  plans (implicit), with `GoalFree.Cert θ J q g`
* `hθ`, `θ0`: the exponent fits the numbers of the metric, and it is not negative

The result is the inequality. -/
theorem PointForm.cert_le (h : PointForm X c χ ρ) (h' : TimedOk q v d) (hg : Cert θ J q g)
    (hθ : 0 < J → θ * (χ - (1 + c)) = 1 + c) (θ0 : 0 ≤ θ) :
    2 ^ X (timed q v d) ≤ 4 ^ χ * 2 ^ (1 + c) * ((J : ℝ) + 1) ^ (1 + c) *
      ∑ y, g y ^ (1 + c) * sureCount c ρ (v y) (d y) := by
  have c1 : 0 < 1 + c := by linarith [h.vol]
  have K0 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  -- the chance of a level
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ k, s k = 2 ^ (-(θ * ((k - 1 : ℕ) : ℝ))) := ⟨_, fun _ => rfl⟩
  have s0 : ∀ k, 0 < s k := fun k => hs k ▸ Real.rpow_pos_of_pos two_pos _
  have s1 : ∀ k, s k ≤ 1 := fun k => hs k ▸ Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (neg_nonpos.2 (mul_nonneg θ0 (Nat.cast_nonneg _)))
  -- the level of a plan at an outcome
  have ex : ∀ a y, ∃ k, q a y ≤ 2 ^ k * g y := fun a y => ⟨J, hg.top a y⟩
  obtain ⟨l, hl⟩ : ∃ l : A → Ω → ℕ, ∀ a y, l a y = Nat.find (ex a y) := ⟨_, fun _ _ => rfl⟩
  have l1 : ∀ a y, q a y ≤ 2 ^ l a y * g y := fun a y => hl a y ▸ Nat.find_spec (ex a y)
  have l2 : ∀ a y, l a y ≤ J := fun a y => hl a y ▸ Nat.find_le (hg.top a y)
  have l3 : ∀ a y, q a y / s (l a y) ≤ q a y + q a y * (q a y / g y) ^ θ := fun a y => by
    have r0 : 0 ≤ q a y / g y := div_nonneg (h'.nonneg _ _) (hg.nonneg _)
    rcases Nat.eq_zero_or_pos (l a y) with h0 | h0
    · have : s 0 = 1 := by simp [hs]
      rw [h0, this, div_one]
      exact le_add_of_nonneg_right (mul_nonneg (h'.nonneg _ _) (Real.rpow_nonneg r0 _))
    · have h1 : ¬ q a y ≤ 2 ^ (l a y - 1) * g y := by
        rw [hl] at h0 ⊢
        exact Nat.find_min (ex a y) (by omega)
      have g0 : 0 < g y := (hg.nonneg y).lt_of_ne fun h2 => by
        refine h1 ((hg.top a y).trans ?_)
        rw [← h2, mul_zero, mul_zero]
      have h3 : (2 : ℝ) ^ (l a y - 1) ≤ q a y / g y := (le_div_iff₀ g0).2 (not_le.1 h1).le
      have h4 : (s (l a y))⁻¹ ≤ (q a y / g y) ^ θ := by
        rw [hs, Real.rpow_neg two_pos.le, inv_inv, mul_comm, Real.rpow_mul two_pos.le,
          Real.rpow_natCast]
        exact Real.rpow_le_rpow (pow_nonneg two_pos.le _) h3 θ0
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left h4 (h'.nonneg _ _)).trans
        (le_add_of_nonneg_left (h'.nonneg _ _))
  have key := h.rooms_le h' (ι := Fin (J + 1) × Ω) (out := Prod.snd) (s := fun i => s i.1)
    (b := fun i => v i.2 / ((J : ℝ) + 1)) (g := fun i => 2 ^ (i.1 : ℕ) * g i.2 / s i.1) (K := 2)
    two_pos.le (fun _ => s0 _) (fun _ => s1 _) (fun i => div_pos (h'.vol _) K0) (fun y => ?_)
    fun a => ?_
  · refine key.trans ?_
    have e : ∀ i : Fin (J + 1) × Ω, s i.1 ^ χ * ((2 ^ (i.1 : ℕ) * g i.2 / s i.1) ^ (1 + c) *
        sureCount c ρ (v i.2 / ((J : ℝ) + 1)) (d i.2)) ≤ 2 ^ (1 + c) * ((J : ℝ) + 1) ^ c *
          (g i.2 ^ (1 + c) * sureCount c ρ (v i.2) (d i.2)) := by
      rintro ⟨k, y⟩
      show s k ^ χ * ((2 ^ (k : ℕ) * g y / s k) ^ (1 + c) *
        sureCount c ρ (v y / ((J : ℝ) + 1)) (d y)) ≤ _
      have p2 : (0 : ℝ) < 2 ^ (k : ℕ) := pow_pos two_pos _
      rw [sureCount_over (h'.vol y) K0, mul_div_right_comm,
        Real.mul_rpow (div_pos p2 (s0 _)).le (hg.nonneg y), Real.div_rpow p2.le (s0 _).le]
      have lev : s k ^ χ * ((2 ^ (k : ℕ)) ^ (1 + c) / s k ^ (1 + c)) ≤ 2 ^ (1 + c) := by
        have e1 : s k ^ χ * (((2 : ℝ) ^ (k : ℕ)) ^ (1 + c) / s k ^ (1 + c)) =
            s k ^ (χ - (1 + c)) * ((2 : ℝ) ^ (k : ℕ)) ^ (1 + c) := by
          rw [Real.rpow_sub (s0 _)]
          ring
        rw [e1]
        rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
        · rw [h0, pow_zero, Real.one_rpow, mul_one, show s 0 = 1 by simp [hs], Real.one_rpow]
          exact Real.one_le_rpow one_le_two c1.le
        · have hJ : 0 < J := h0.trans_le (Nat.lt_succ_iff.1 k.2)
          have e2 : (((k : ℕ) - 1 : ℕ) : ℝ) = (k : ℕ) - 1 := by rw [Nat.cast_pred h0]
          rw [hs, e2, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_add two_pos]
          refine le_of_eq (congrArg _ ?_)
          linear_combination (-((k : ℕ) - 1 : ℝ)) * hθ hJ
      calc s k ^ χ * ((2 ^ (k : ℕ)) ^ (1 + c) / s k ^ (1 + c) * g y ^ (1 + c) *
            (((J : ℝ) + 1) ^ c * sureCount c ρ (v y) (d y)))
          = s k ^ χ * ((2 ^ (k : ℕ)) ^ (1 + c) / s k ^ (1 + c)) * (((J : ℝ) + 1) ^ c *
              (g y ^ (1 + c) * sureCount c ρ (v y) (d y))) := by ring
        _ ≤ 2 ^ (1 + c) * (((J : ℝ) + 1) ^ c *
              (g y ^ (1 + c) * sureCount c ρ (v y) (d y))) :=
            mul_le_mul_of_nonneg_right lev (mul_nonneg (Real.rpow_nonneg K0.le _)
              (mul_nonneg (Real.rpow_nonneg (hg.nonneg y) _) (sureCount_pos (h'.vol y) _).le))
        _ = _ := by ring
    have e3 : ∑ i : Fin (J + 1) × Ω, 2 ^ (1 + c) * ((J : ℝ) + 1) ^ c *
        (g i.2 ^ (1 + c) * sureCount c ρ (v i.2) (d i.2)) = 2 ^ (1 + c) * ((J : ℝ) + 1) ^ (1 + c) *
          ∑ y, g y ^ (1 + c) * sureCount c ρ (v y) (d y) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      show _ * ∑ _k : Fin (J + 1), ∑ y, g y ^ (1 + c) * sureCount c ρ (v y) (d y) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.rpow_add K0,
        Real.rpow_one, Nat.cast_add, Nat.cast_one]
      ring
    have p4 : (0 : ℝ) ≤ 4 ^ χ := Real.rpow_nonneg (by norm_num) _
    calc (2 + 2 : ℝ) ^ χ * ∑ i : Fin (J + 1) × Ω, s i.1 ^ χ *
          ((2 ^ (i.1 : ℕ) * g i.2 / s i.1) ^ (1 + c) *
            sureCount c ρ (v i.2 / ((J : ℝ) + 1)) (d i.2))
        ≤ 4 ^ χ * (2 ^ (1 + c) * ((J : ℝ) + 1) ^ (1 + c) *
            ∑ y, g y ^ (1 + c) * sureCount c ρ (v y) (d y)) := by
          rw [show (2 + 2 : ℝ) = 4 by norm_num, ← e3]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => e i) p4
      _ = _ := by ring
  · rw [Fintype.sum_prod_type]
    have e : ∀ k : Fin (J + 1), ∑ y' : Ω, (if y' = y then v y' / ((J : ℝ) + 1) else 0) =
        v y / ((J : ℝ) + 1) := fun k => by simp
    show ∑ _k : Fin (J + 1), ∑ y' : Ω, (if y' = y then v y' / ((J : ℝ) + 1) else 0) ≤ v y
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ K0.ne']
  · refine ⟨fun i => if (i.1 : ℕ) = l a i.2 then q a i.2 / s i.1 else 0, fun i => ?_, fun i => ?_,
      ?_, fun y => ?_⟩
    · show 0 ≤ if (i.1 : ℕ) = l a i.2 then q a i.2 / s i.1 else 0
      split_ifs
      exacts [div_nonneg (h'.nonneg _ _) (s0 _).le, le_rfl]
    · show (if (i.1 : ℕ) = l a i.2 then q a i.2 / s i.1 else 0) ≤ _
      split_ifs with h0
      · exact div_le_div_of_nonneg_right (h0 ▸ l1 a i.2) (s0 _).le
      · exact div_nonneg (mul_nonneg (pow_nonneg two_pos.le _) (hg.nonneg _)) (s0 _).le
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      have e : ∀ y, ∑ k : Fin (J + 1), (if (k : ℕ) = l a y then q a y / s k else 0) =
          q a y / s (l a y) := fun y => by
        rw [Finset.sum_eq_single (⟨l a y, Nat.lt_succ_iff.2 (l2 a y)⟩ : Fin (J + 1))
          (fun k _ hk => ite_eq_right fun h0 => hk (Fin.ext h0))
          fun h0 => absurd (Finset.mem_univ _) h0]
        exact ite_eq_left rfl
      show ∑ y, ∑ k : Fin (J + 1), (if (k : ℕ) = l a y then q a y / s k else 0) ≤ 2
      rw [Finset.sum_congr rfl fun y _ => e y]
      refine (Finset.sum_le_sum fun y _ => l3 a y).trans ?_
      rw [Finset.sum_add_distrib]
      linarith [h'.total a, hg.sum a]
    · rw [Fintype.sum_prod_type]
      show q a y ≤ ∑ k : Fin (J + 1), ∑ y' : Ω, if y' = y then
        s k * (if (k : ℕ) = l a y' then q a y' / s k else 0) else 0
      have e : ∀ k : Fin (J + 1), ∑ y' : Ω, (if y' = y then
          s k * (if (k : ℕ) = l a y' then q a y' / s k else 0) else 0) =
            if (k : ℕ) = l a y then q a y else 0 := fun k => by
        rw [Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ y)]
        split_ifs
        · exact mul_div_cancel₀ _ (s0 _).ne'
        · exact mul_zero _
      rw [Finset.sum_congr rfl fun k _ => e k,
        Finset.sum_eq_single (⟨l a y, Nat.lt_succ_iff.2 (l2 a y)⟩ : Fin (J + 1))
          (fun k _ hk => ite_eq_right fun h0 => hk (Fin.ext h0))
          fun h0 => absurd (Finset.mem_univ _) h0]
      exact le_of_eq (ite_eq_left rfl).symm

/-! ### Copies in a row -/

/-- `n` plays of a prospect, one after the other: the power is `n` times as large, and the bounds
multiply.

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `θ`, `J`, `g`, `hg`: an exponent, a number of doublings and a bound `g` on the chances of all
  plans (implicit), with `GoalFree.Cert θ J q g`
* `n`: the number of plays

The result has the prospect of all plays, its bound with `n J` doublings and the two equations. -/
theorem PointForm.exists_copies (h : PointForm X c χ ρ) (h' : TimedOk q v d) (hg : Cert θ J q g)
    (n : ℕ) : ∃ (A' Ω' : Type) (_ : Nonempty A') (_ : Fintype Ω') (q' : A' → Ω' → ℝ)
      (v' d' g' : Ω' → ℝ), TimedOk q' v' d' ∧ Cert θ (n * J) q' g' ∧
        X (timed q' v' d') = n * X (timed q v d) ∧
        ∑ y, g' y ^ (1 + c) * sureCount c ρ (v' y) (d' y) =
          (∑ y, g y ^ (1 + c) * sureCount c ρ (v y) (d y)) ^ n := by
  induction n with
  | zero =>
    have o : TimedOk (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ => 1) fun _ => 0 :=
      timedOk_seen (fun _ => one_pos) (by simp)
    refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ _ => 1, fun _ => 1, fun _ => 0,
      fun _ => 1, o, ⟨fun _ => zero_le_one, fun _ _ => by simp, fun _ => by simp⟩, ?_, ?_⟩
    · rw [h.ax.point_one, Nat.cast_zero, zero_mul]
    · simp [sureCount_one]
  | succ n ih =>
    obtain ⟨A', Ω', _, _, q', v', d', g', o, hg', e1, e2⟩ := ih
    refine ⟨A × (Ω → A'), Ω × Ω', inferInstance, inferInstance,
      fun f z => q f.1 z.1 * q' (f.2 z.1) z.2, fun z => v z.1 * v' z.2, fun z => d z.1 + d' z.2,
      fun z => g z.1 * g' z.2, h'.mul o, ?_, ?_, ?_⟩
    · have := hg.mul h' o hg'
      rwa [show J + n * J = (n + 1) * J by ring] at this
    · rw [h.ax.timed_mul h' o, e1]
      push_cast
      ring
    · rw [Fintype.sum_prod_type, pow_succ', ← e2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      show (g y * g' z) ^ (1 + c) * sureCount c ρ (v y * v' z) (d y + d' z) = _
      rw [Real.mul_rpow (hg.nonneg y) (hg'.nonneg z), sureCount_mul (h'.vol y) (o.vol z)]
      ring

/-- **The bound from above without a constant.**

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `θ`, `J`, `g`, `hg`: an exponent, a number of doublings and a bound `g` on the chances of all
  plans (implicit), with `GoalFree.Cert θ J q g`
* `hθ`, `θ0`: the exponent fits the numbers of the metric, and it is not negative

The result is the inequality `2^X ≤ ∑_y g_y^(1 + c) u_y`, where `u_y` is the number of options of
the outcome `y` if it were sure. -/
theorem PointForm.le_of_cert (h : PointForm X c χ ρ) (h' : TimedOk q v d) (hg : Cert θ J q g)
    (hθ : 0 < J → θ * (χ - (1 + c)) = 1 + c) (θ0 : 0 ≤ θ) :
    2 ^ X (timed q v d) ≤ ∑ y, g y ^ (1 + c) * sureCount c ρ (v y) (d y) := by
  have c1 : 0 < 1 + c := by linarith [h.vol]
  have b0 : 0 < ∑ y, g y ^ (1 + c) * sureCount c ρ (v y) (d y) := by
    obtain ⟨a, y, hy⟩ := h'.some
    have g0 : 0 < g y := by
      by_contra hn
      have := hg.top a y
      have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg two_pos.le J : (0 : ℝ) ≤ 2 ^ J)
        (not_lt.1 hn)
      linarith
    refine Finset.sum_pos' (fun z _ => mul_nonneg (Real.rpow_nonneg (hg.nonneg z) _)
      (sureCount_pos (h'.vol z) _).le) ⟨y, Finset.mem_univ y, mul_pos (Real.rpow_pos_of_pos g0 _)
        (sureCount_pos (h'.vol y) _)⟩
  refine le_of_pow_le_poly (c := 4 ^ χ * 2 ^ (1 + c)) (J := J) (L := ⌈1 + c⌉₊)
    (Real.rpow_pos_of_pos two_pos _) b0 fun n => ?_
  obtain ⟨A', Ω', _, _, q', v', d', g', o, hg', e1, e2⟩ := h.exists_copies h' hg n
  have key := h.cert_le o hg' (fun hn => hθ (Nat.pos_of_mul_pos_left hn)) θ0
  rw [e1, e2, mul_comm (n : ℝ), Real.rpow_mul two_pos.le, Real.rpow_natCast] at key
  refine key.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (pow_nonneg b0.le _))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by
    have : (0 : ℝ) ≤ ((n * J : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith) (Nat.le_ceil _)

end GoalFree

end SafeAgents
