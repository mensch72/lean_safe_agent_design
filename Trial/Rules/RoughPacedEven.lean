import Trial.Rules.RoughActionBudget
import Trial.Rules.RoughEvenBoundary

/-!
# Equal-length error iteration with an explicit menu-wise mean bound

This file separates the iteration layer from the scalar optimization problem for bounded action
menus. `MenuMeanBound Ar K s c` says that every nonempty menu with at most `K` actions has tilted-mean
error at most `c * b` bits when its inputs have error at most `b` bits. Given such a bound, `pacedCore`
propagates the long-term error with pace `g`, and `pacedPower` is the associated power bound.

No scalar bound for two actions or for a fixed `K ≥ 2` is assumed here. In particular, the file does
not claim to solve the remaining high-β scalar optimization problem. The final transfer theorem shows
exactly what such a scalar result would imply for `EvenBoundsAtMost`.
-/

namespace SafeAgents.Rough

open Hierarchy Constrained Finset

/-- A uniform tilted-mean error bound on all nonempty menus with at most `K` actions. -/
def MenuMeanBound (Ar : Type) (K : ℕ) (s c : ℝ) : Prop :=
  ∀ {t : Finset Ar} (ht : t.Nonempty) (hcard : t.card ≤ K) {b : ℝ} {q q' : Ar → ℝ},
    (∀ a ∈ t, 0 < q a) → (∀ a ∈ t, 0 < q' a) →
      (∀ a ∈ t, Upto b (q a) (q' a)) →
        Upto (c * b) (tiltedMean t s q) (tiltedMean t s q')

/-- The existing general tilted-mean estimate supplies the interface, without any menu restriction. -/
theorem menuMeanBound_generic {Ar : Type} {K : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    MenuMeanBound Ar K s (|1 - s| + s) := by
  intro t ht _ b q q' hq hq' h
  exact tiltedMean_upto ht hs hq hq' h

/-- The power bound associated with a long-term pace `g`. Its recursion adds `2β` times the
long-term bound after the move. -/
noncomputable def pacedPower (β g ε₀ : ℝ) (n : ℕ) : ℝ :=
  (1 + 2 * β / (g - 1) * (g ^ n - 1)) * ε₀

@[simp] theorem pacedPower_zero (β g ε₀ : ℝ) : pacedPower β g ε₀ 0 = ε₀ := by
  simp [pacedPower]

/-- One step of the power recursion. The hypothesis `1 + 2β ≤ g` also handles `g = 1`, since then
`β = 0` and the apparent division by zero is harmless. -/
theorem pacedPower_succ {β g : ℝ} (hβ : 0 ≤ β) (hbase : 1 + 2 * β ≤ g)
    (ε₀ : ℝ) (n : ℕ) :
    pacedPower β g ε₀ (n + 1) = pacedPower β g ε₀ n + 2 * (β * (g ^ n * ε₀)) := by
  have h1 : 2 * β / (g - 1) * (g - 1) = 2 * β := by
    refine div_mul_cancel_of_imp fun h => ?_
    linarith
  rw [pacedPower, pacedPower, pow_succ]
  linear_combination g ^ n * ε₀ * h1

/-- The paced power bound is monotone when the pace is at least one. -/
theorem pacedPower_mono {β g ε₀ : ℝ} (hβ : 0 ≤ β) (hg : 1 ≤ g)
    (hbase : 1 + 2 * β ≤ g) (h0 : 0 ≤ ε₀) : Monotone (pacedPower β g ε₀) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pacedPower_succ hβ hbase]
  exact le_add_of_nonneg_right (mul_nonneg two_pos.le (mul_nonneg hβ
    (mul_nonneg (pow_nonneg (zero_le_one.trans hg) n) h0)))

/-- The paced power bound is no larger than the long-term bound with the same pace. -/
theorem pacedPower_le {β g ε₀ : ℝ} (hβ : 0 ≤ β) (hg : 1 ≤ g)
    (hbase : 1 + 2 * β ≤ g) (h0 : 0 ≤ ε₀) (n : ℕ) :
    pacedPower β g ε₀ n ≤ g ^ n * ε₀ := by
  have h1 : 2 * β / (g - 1) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (sub_nonneg.2 hg)
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1
    (sub_nonneg.2 (one_le_pow₀ (n := n) hg))
  exact mul_le_mul_of_nonneg_right (by linarith) h0

/-- The canonical pace associated with a power-feedback term `1 + 2β` and a mean-error factor `c`. -/
noncomputable def meanPace (β c : ℝ) : ℝ := max (1 + 2 * β) c

/-- The canonical pace satisfies the hypotheses of the iteration theorem when `β ≥ 0` and `c ≥ 1`. -/
theorem meanPace_spec {β c : ℝ} (hβ : 0 ≤ β) (hc : 1 ≤ c) :
    1 ≤ meanPace β c ∧ 1 + 2 * β ≤ meanPace β c ∧ c ≤ meanPace β c := by
  refine ⟨?_, le_max_left _ _, le_max_right _ _⟩
  exact (by linarith : 1 ≤ 1 + 2 * β).trans (le_max_left _ _)

/-- Strict improvement over the tilted-mean factor is equivalent to strict improvement of both
contributions to the canonical pace. -/
theorem meanPace_lt_tilt_iff {β η c : ℝ} :
    meanPace β c < 2 * β / η - 1 ↔
      1 + 2 * β < 2 * β / η - 1 ∧ c < 2 * β / η - 1 := by
  exact max_lt_iff

/-- On the strict high-β side, the power-feedback contribution is strictly below the old factor. -/
theorem one_add_two_mul_lt_tilt_of_high {β η : ℝ} (hη : 0 < η)
    (h : η * (1 + β) < β) : 1 + 2 * β < 2 * β / η - 1 := by
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hη]
  nlinarith [mul_lt_mul_of_pos_left h (show (0 : ℝ) < 2 by norm_num)]


variable {H A Ar ι : Type} {St : ι → Type} {N N' : OpenHier H A Ar ι St} {ε₀ : ℝ}

/-- Propagate an explicit menu-wise tilted-mean bound through the equal-length hierarchy recursion. -/
theorem pacedCore [Fintype H] [Nonempty H] {K : ℕ} {g c : ℝ}
    (h : Near N N' 0 ε₀) (hE : EvenMoves N) (hbudget : MenuCardLe K N)
    (hmean : MenuMeanBound Ar K (N.par.β / N.par.η) c)
    (hcg : c ≤ g) (hg : 1 ≤ g) (hbase : 1 + 2 * N.par.β ≤ g)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, Upto (N.par.ζ * pacedPower N.par.β g ε₀ (N.base.rank s)) (N.V p j s) (N'.V p' j s)) ∧
      Upto (N.par.η * (g ^ N.base.rank s * ε₀)) (N.VL p s) (N'.VL p' s) := by

  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hζ := hS.zeta
  have c1 := hg
  have hm : Monotone fun n : ℕ => g ^ n * ε₀ := fun a b hab =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c1 hab) h0
  have hf := pacedPower_mono hβ hg hbase h0
  have F0 : ∀ n : ℕ, 0 ≤ pacedPower N.par.β g ε₀ n := fun n =>
    h0.trans ((pacedPower_zero N.par.β g ε₀).ge.trans (hf (Nat.zero_le n)))
  have E0 : ∀ n : ℕ, 0 ≤ g ^ n * ε₀ := fun n =>
    mul_nonneg (pow_nonneg (zero_le_one.trans c1) n) h0
  have v1 : ∀ j s, 0 < N.V p j s := fun j s =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s)
  have v1' : ∀ j s, 0 < N'.V p' j s := fun j s =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' (h.laws.2 hp') j s)
  have l1 : ∀ s, 0 < N.VL p s := fun s => OpenHier.VL_pos hN hS hp s
  have l1' : ∀ s, 0 < N'.VL p' s := fun s => OpenHier.VL_pos hN' hS' (h.laws.2 hp') s
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      have hμ0 : N'.base.hand s ≠ none := fun e => by
        rw [(h.hand_none s).2 e] at hμ
        cases hμ
      obtain ⟨μ', hμ'⟩ := Option.ne_none_iff_exists'.1 hμ0
      have hl : ∀ s' ∈ μ.support, N.base.rank s' < k := fun s' hs' =>
        hk ▸ hN.hand s μ hμ s' hs'
      refine ⟨fun j => ?_, ?_⟩
      · rw [OpenHier.V_hand hN p j hμ, OpenHier.V_hand hN' p' j hμ']
        have a1 : Upto (N.par.ζ * pacedPower N.par.β g ε₀ k) (Meas.expect μ (N.V p j))
            (Meas.expect μ (N'.V p' j)) :=
          expect_upto (hS.handed s μ hμ).1 fun s' hs' =>
            ((ih _ (hl s' hs') s' rfl).1 j).mono (v1 _ _).le (v1' _ _).le
              (mul_le_mul_of_nonneg_left (hf (hl s' hs').le) hζ.le)
        have a2 := (h.hand_law s μ μ' hμ hμ').expect fun s => (v1' j s).le
        rw [mul_zero] at a2
        have a3 := a1.trans a2
        rwa [add_zero] at a3
      · rw [OpenHier.VL_hand hN p hμ, OpenHier.VL_hand hN' p' hμ']
        have a1 : Upto (N.par.η * (g ^ k * ε₀)) (Meas.expect μ (N.VL p))
            (Meas.expect μ (N'.VL p')) :=
          expect_upto (hS.handed s μ hμ).1 fun s' hs' =>
            ((ih _ (hl s' hs') s' rfl).2).mono (l1 _).le (l1' _).le
              (mul_le_mul_of_nonneg_left (hm (hl s' hs').le) hη.le)
        have a2 := (h.hand_law s μ μ' hμ hμ').expect fun s => (l1' s).le
        rw [mul_zero] at a2
        have a3 := a1.trans a2
        rwa [add_zero] at a3
    | none =>
      have hμ' := (h.hand_none s).1 hμ
      cases he : N.base.atEdge s with
      | true =>
        have hb : ε₀ ≤ g ^ k * ε₀ := le_mul_of_one_le_left h0 (one_le_pow₀ c1)
        have hb' : ε₀ ≤ pacedPower N.par.β g ε₀ k :=
          (pacedPower_zero N.par.β g ε₀).ge.trans (hf (Nat.zero_le k))
        refine ⟨fun j => ?_, ?_⟩
        · rw [OpenHier.V_edge p j hμ he, OpenHier.V_edge p' j hμ' ((h.atEdge s).trans he)]
          exact (h.edgeV j s).mono (zero_le_one.trans (hS.one_le_edge j s))
            (zero_le_one.trans (hS'.one_le_edge j s)) (mul_le_mul_of_nonneg_left hb' hζ.le)
        · rw [OpenHier.VL_edge p hμ he, OpenHier.VL_edge p' hμ' ((h.atEdge s).trans he)]
          exact (hL s).mono (hS.edge_pos s).le (hS'.edge_pos s).le
            (mul_le_mul_of_nonneg_left hb hη.le)
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
          have hM : N.Moves (ix :: up) := ⟨hμ, he⟩
          have hM' := (h.moves _).2 hM
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
            ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_moves hN hS hM)).symm⟩
          have hl : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
              ∀ x ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
                Upto (N.par.η * (g ^ m * ε₀))
                  (N.VL p ((⟨ix.1, x.2⟩ : Σ i, St i) :: up))
                  (N'.VL p' ((⟨ix.1, x.2⟩ : Σ i, St i) :: up)) := fun a ha x hx => by
            have hl : N.base.rank ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) < m + 1 :=
              hk ▸ hN.act ix.1 ix.2 up hμ ht a ha x hx
            exact ((ih _ hl _ rfl).2).mono (l1 _).le (l1' _).le
              (mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 hl)) hη.le)
          have way : ∀ j, ∀ y ∈ (N.base.model ix.1).ways j ix.2,
              Upto (N.par.ζ * pacedPower N.par.β g ε₀ m)
                (N.V p j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))
                (N'.V p' j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) := fun j y hy => by
            have hl : N.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < m + 1 :=
              hk ▸ hN.way ix.1 ix.2 up hμ ht j y hy
            exact ((ih _ hl _ rfl).1 j).mono (v1 _ _).le (v1' _ _).le
              (mul_le_mul_of_nonneg_left (hf (Nat.lt_succ_iff.1 hl)) hζ.le)
          set q : Ar → ℝ := fun a => Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun x =>
            N.VL p ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) with eq
          set q' : Ar → ℝ := fun a => Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun x =>
            N'.VL p' ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) with eq'
          have q0 : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2, 0 < q a := fun a ha =>
            expect_pos (hS.move _ _ ht a ha) fun _ => l1 _
          have q0' : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2, 0 < q' a := fun a ha =>
            expect_pos (hS.move _ _ ht a ha) fun _ => l1' _
          have qq : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
              Upto (N.par.η * (g ^ m * ε₀)) (q a) (q' a) := fun a ha =>
            expect_upto (hS.move _ _ ht a ha).1 fun x hx => hl a ha x hx
          have land : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
              (Meas.expect ((N'.base.model ix.1).moveLawOf ix.2 a) fun x =>
                N'.VL p' ((⟨ix.1, x.2⟩ : Σ i, St i) :: up)) = q' a := fun a ha =>
            (upto_zero (h.land ix.1 ix.2 ht a ha
              (fun x' => N'.VL p' ((⟨ix.1, x'⟩ : Σ i, St i) :: up)) fun x' => (l1' _).le)).symm
          have hQ : ∀ a ∈ N.base.menuAt (ix :: up), |N.Q p (ix :: up) a - N'.Q p' (ix :: up) a| ≤
              g ^ m * ε₀ := fun a ha => by
            rw [OpenHier.Q_eq hN, OpenHier.Q_eq hN', h.par, land a ha]
            exact (levelL_upto hη (q0 a ha) (q0' a ha)).2 (qq a ha)
          obtain ⟨τ, hτ, hr⟩ := soft_shift (hN.menu _ hμ he) hβ hQ
          have hr' : ∀ a ∈ N.base.menuAt (ix :: up),
              Upto (N.par.β * (g ^ m * ε₀)) (p' (ix :: up) a)
                ((2 : ℝ) ^ τ * p (ix :: up) a) := fun a ha => by
            rw [consistent_soft hc hM, consistent_soft hc' hM', h.menuAt, h.par]
            exact hr a ha
          have hV := fun j => V_step h hN hN' hS hS' hp hp' hM hτ (F0 m) le_rfl hr' j (way j)
          have u0 : ∀ y : ℝ, (0 : ℝ) < 2 ^ y := fun y => Real.rpow_pos_of_pos two_pos _
          have hV' : ∀ j, Upto (N.par.ζ * pacedPower N.par.β g ε₀ (m + 1)) (N.V p j (ix :: up))
              (N'.V p' j (ix :: up)) := fun j => by
            have one : Upto (N.par.ζ * (N.par.β * (g ^ m * ε₀)))
                ((2 : ℝ) ^ (N.par.ζ * τ) * N.V p j (ix :: up)) (N.V p j (ix :: up)) := by
              have q := (upto_two_rpow (a := N.par.ζ * τ) (b := 0)
                (e := N.par.ζ * (N.par.β * (g ^ m * ε₀))) (by
                  rw [sub_zero, abs_mul, abs_of_nonneg hζ.le]
                  exact mul_le_mul_of_nonneg_left hτ hζ.le)).mul
                    (upto_self le_rfl (v1 j (ix :: up)).le) (u0 _).le (u0 _).le
                      (v1 _ _).le (v1 _ _).le
              rwa [Real.rpow_zero, one_mul, add_zero] at q
            refine ((hV j).trans one).symm.mono (v1 _ _).le (v1' _ _).le (le_of_eq ?_)
            rw [pacedPower_succ hβ hbase]
            ring
          refine ⟨hV', ?_⟩
          obtain ⟨D, hD⟩ := hE ix.1 ix.2 ht
          have hω : 0 < N.par.ωr := hS.rate
          have D0 : 0 ≤ D := by
            obtain ⟨a, ha⟩ : ((N.base.model ix.1).robotMenu ix.2).Nonempty := hN.menu _ hμ he
            have h1 := (hS.move _ _ ht a ha).2
            obtain ⟨x, hx⟩ : ((N.base.model ix.1).moveLawOf ix.2 a).support.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro h2
              rw [Finsupp.support_eq_empty.1 h2] at h1
              exact zero_ne_one h1
            exact hD a ha x hx ▸ hS.dur _ _ ht a ha x hx
          have e1 := VL_even hN hc hM (D := D) (r := q) q0 (fun a ha =>
            expect_sameTime (hS.move _ _ ht a ha) (hD a ha) _ _ fun x' =>
              N.VL p ((⟨ix.1, x'⟩ : Σ i, St i) :: up)) fun a _ => rfl
          have e2 := VL_even hN' hc' hM' (D := D) (r := q')
            (fun a ha => q0' a (h.menu ix.1 ix.2 ▸ ha)) (fun a ha => by
              have ha' := h.menu ix.1 ix.2 ▸ ha
              have h1 := upto_zero (h.move ix.1 ix.2 ht a ha'
                ((2 : ℝ) ^ (-(N.par.η * N'.P p' (ix :: up))))
                (fun x' => N'.VL p' ((⟨ix.1, x'⟩ : Σ i, St i) :: up)) (u0 _).le
                  fun x' => (l1' _).le)
              rw [h.par, ← h1]
              exact expect_sameTime (hS.move _ _ ht a ha') (hD a ha') _ _ fun x' =>
                N'.VL p' ((⟨ix.1, x'⟩ : Σ i, St i) :: up))
            fun a ha => land a (h.menu ix.1 ix.2 ▸ ha)
          rw [h.par, h.menu] at e2
          rw [e1, e2]
          have hP : |N.P p (ix :: up) - N'.P p' (ix :: up)| ≤ g ^ (m + 1) * ε₀ := by
            rw [OpenHier.P_eq, OpenHier.P_eq, h.par, h.humans]
            refine le_trans ?_ (pacedPower_le hβ hg hbase h0 (m + 1))
            exact (levelP_upto hξ hS.humans hS.humans (d := 0)
              (fun j => (levelI_upto hζ (v1 _ _) (v1' _ _)).2 (hV' j)) fun j =>
                upto_self (mul_zero _).ge (hS.humans j).le).trans_eq (zero_add _)
          refine Upto.add ?_ ?_
          · rw [mul_comm _ (stayExp _ _), mul_comm _ (stayExp _ _)]
            refine Upto.const_mul (upto_two_rpow ?_) (OpenHier.stayExp_nonneg hω D0)
            rw [neg_sub_neg, ← mul_sub, abs_mul, abs_of_pos hη, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left hP hη.le
          · refine Upto.const_mul ?_ (Real.exp_pos _).le
            have pos : ∀ r : Ar → ℝ, (∀ a ∈ (N.base.model ix.1).robotMenu ix.2, 0 < r a) →
                0 ≤ tiltedMean ((N.base.model ix.1).robotMenu ix.2) (N.par.β / N.par.η) r :=
              fun r hr => div_nonneg (sum_nonneg fun a ha => (Real.rpow_pos_of_pos (hr a ha) _).le)
                (sum_nonneg fun a ha => (Real.rpow_pos_of_pos (hr a ha) _).le)
            refine (hmean (hN.menu _ hμ he) (hbudget ix.1 ix.2) q0 q0' qq).mono
              (pos _ q0) (pos _ q0') ?_
            have h1 := mul_le_mul_of_nonneg_right (hcg)
              (mul_nonneg hη.le (E0 m))
            refine h1.trans (le_of_eq ?_)
            rw [pow_succ']
            ring


/-- Absolute power and long-term-level errors for an explicit menu-wise mean bound. -/
theorem near_paced [Fintype H] [Nonempty H] {K : ℕ} {g c : ℝ}
    (h : Near N N' 0 ε₀) (hE : EvenMoves N) (hbudget : MenuCardLe K N)
    (hmean : MenuMeanBound Ar K (N.par.β / N.par.η) c)
    (hcg : c ≤ g) (hg : 1 ≤ g) (hbase : 1 + 2 * N.par.β ≤ g)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        pacedPower N.par.β g ε₀ (N.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤ pacedPower N.par.β g ε₀ (N.base.rank s) ∧
        |N.L p s - N'.L p' s| ≤ g ^ N.base.rank s * ε₀ := by
  obtain ⟨h1, h2⟩ := pacedCore h hE hbudget hmean hcg hg hbase hL hN hN' hS hS' hξ hη hβ h0
    hc hc' s
  have hp := consistent_laws hN hc
  have hp' := consistent_laws hN' hc'
  have hI : ∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
      pacedPower N.par.β g ε₀ (N.base.rank s) := fun j =>
    (levelI_upto hS.zeta (zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s))
      (zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' hp' j s))).2 (h1 j)
  refine ⟨hI, ?_, ?_⟩
  · rw [OpenHier.P_eq, OpenHier.P_eq, h.par, h.humans]
    exact (levelP_upto hξ hS.humans hS.humans (d := 0) hI fun j =>
      upto_self (mul_zero _).ge (hS.humans j).le).trans_eq (zero_add _)
  · rw [L_eq, L_eq, h.par]
    exact (levelL_upto hη (OpenHier.VL_pos hN hS hp s)
      (OpenHier.VL_pos hN' hS' hp' s)).2 h2

/-- Transfer a menu-wise scalar estimate to all hierarchies obeying the same action budget. -/
theorem evenBoundsMenu_paced {m : MetricPar} {K : ℕ} {ε₀ g c : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀)
    (hcg : c ≤ g) (hg : 1 ≤ g) (hbase : 1 + 2 * m.β ≤ g)
    (Ar : Type) (hmean : MenuMeanBound Ar K (m.β / m.η) c) :
    EvenBoundsMenu Ar m K ε₀ (fun n => g ^ n * ε₀) (pacedPower m.β g ε₀) := by
  intro N N' h1 hN hbudget hNear hNok hN'ok hS hS' hL p p' hc hc' s
  subst h1
  obtain ⟨-, hP, hL'⟩ := near_paced hNear hN hbudget hmean hcg hg hbase hL hNok hN'ok hS hS'
    hξ hη hβ h0 hc hc' s
  exact ⟨hL', hP⟩

/-- Transfer a uniform scalar estimate for every action type to `EvenBoundsAtMost`. -/
theorem evenBoundsAtMost_paced {m : MetricPar} {K : ℕ} {ε₀ g c : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀)
    (hcg : c ≤ g) (hg : 1 ≤ g) (hbase : 1 + 2 * m.β ≤ g)
    (hmean : ∀ Ar : Type, MenuMeanBound Ar K (m.β / m.η) c) :
    EvenBoundsAtMost m K ε₀ (fun n => g ^ n * ε₀) (pacedPower m.β g ε₀) := by
  intro Ar
  exact evenBoundsMenu_paced hξ hη hβ h0 hcg hg hbase Ar (hmean Ar)

/-- The canonical pace `max (1 + 2β) c` needs no additional pace hypotheses. -/
theorem evenBoundsAtMost_meanPace {m : MetricPar} {K : ℕ} {ε₀ c : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀) (hc : 1 ≤ c)
    (hmean : ∀ Ar : Type, MenuMeanBound Ar K (m.β / m.η) c) :
    EvenBoundsAtMost m K ε₀ (fun n => (meanPace m.β c) ^ n * ε₀)
      (pacedPower m.β (meanPace m.β c) ε₀) := by
  obtain ⟨hg, hbase, hcg⟩ := meanPace_spec hβ hc
  exact evenBoundsAtMost_paced hξ hη hβ h0 hcg hg hbase hmean

/-- In the high-β regime, a mean factor below the old tilted factor gives a strictly smaller pace. -/
theorem meanPace_lt_evenPace_of_high {m : MetricPar} {c : ℝ} (hη : 0 < m.η)
    (hhigh : m.η * (1 + m.β) < m.β) (hc : c < 2 * m.β / m.η - 1) :
    meanPace m.β c < evenPace m := by
  rw [evenPace_eq_right_of_gt hη hhigh]
  exact meanPace_lt_tilt_iff.2 ⟨tilt_gt_of_gt hη hhigh, hc⟩

/-- In the non-strict high-β regime, every mean factor below the old one gives no larger pace. -/
theorem meanPace_le_evenPace_of_high {m : MetricPar} {c : ℝ} (hη : 0 < m.η)
    (hhigh : m.η * (1 + m.β) ≤ m.β) (hc : c ≤ 2 * m.β / m.η - 1) :
    meanPace m.β c ≤ evenPace m := by
  rw [evenPace_eq_right_iff hη |>.2 hhigh]
  exact max_le ((tilt_ge_iff hη).2 hhigh) hc

end SafeAgents.Rough
