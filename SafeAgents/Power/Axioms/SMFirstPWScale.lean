import SafeAgents.Power.Axioms.SMFirstPSumModel
import SafeAgents.Power.Axioms.SMSuffP

/-!
# The weighted log-sum form with the scaling of the weights on the SemiMarkov domain

The proof of the weighted log-sum form `SMPPWeightedLogSumForm` under the hypotheses of
`SMFirstTheoremPWeightedScale` (`Trial/Power/SMLevels.lean`, ruling 112), with (P4a) on the
well-formed models.

* **Weighted realisations** (`SMWLat.realise`): the gadget of several counted humans
  (`SMMulti.sit`) with other positive weights (`SMWLat.wsit`) is admissible, and its capabilities,
  hence by (I1a) its powers, do not read the weights (`SMWLat.capv_wsit`): every non-empty
  weighted profile with positive weights is realised, those with unit weights also with unit
  weights, where the log-sum form (`SMLat.logSumForm`) holds.
* **The steps** (`SMWLat.WGood`, for any relation that realises every such profile): (Split)
  carries the form from unit weights to whole weights (`SMWLat.good_whole`); the scaling by a
  whole `q` (`AxiomPWScaleSM`), against the profile `{(1, 0)}`, carries it to the weights with a
  common denominator `q` (`SMWLat.good_rat`); the continuity in a weight (`AxiomPWContSM`), one
  entry at a time, to all positive weights (`SMWLat.good_real`).
-/

namespace SafeAgents

namespace SMWLat

open Set

/-! ### The steps -/

/-- **the weighted log-sum form** of a weighted profile: `−κ ld Σ_{(w, x) ∈ m} w 2^(−ξ x)`.

* `κ`, `ξ`: the constants
* `m`: the weighted profile, a multiset of pairs (weight, value)

The result is that real number. -/
noncomputable def wForm (κ ξ : ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  -κ * Real.logb 2 (m.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum

/-- **the form holds at a profile**: every aggregate that `R` relates to `m` is `wForm κ ξ m`.

* `R`: the realised relation between weighted profiles and aggregates
* `κ`, `ξ`: the constants
* `m`: the weighted profile

The result is that proposition. -/
def WGood (R : Multiset (ℝ × ℝ) → ℝ → Prop) (κ ξ : ℝ) (m : Multiset (ℝ × ℝ)) : Prop :=
  ∀ v, R m v → v = wForm κ ξ m

/-- **positive weights**: every entry of `m` has a positive weight.

* `m`: the weighted profile

The result is that proposition. -/
def PosW (m : Multiset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ m, 0 < p.1

section Steps

variable {R : Multiset (ℝ × ℝ) → ℝ → Prop} {κ ξ : ℝ}

/-- The sum of the form is non-negative at positive weights.

* `ξ`: the constant (implicit)
* `m`: the weighted profile (implicit)
* `hm`: its weights are positive

The result is `0 ≤ Σ_{(w, x) ∈ m} w 2^(−ξ x)`. -/
theorem wsum_nonneg {m : Multiset (ℝ × ℝ)} (hm : PosW m) :
    0 ≤ (m.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum :=
  Multiset.sum_nonneg fun y hy => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hy
    exact (mul_pos (hm p hp) (Real.rpow_pos_of_pos two_pos _)).le

/-- The sum of the form is positive at a non-empty profile with positive weights.

* `ξ`: the constant (implicit)
* `m`: the weighted profile (implicit)
* `hm`: its weights are positive
* `h0`: it is not empty

The result is `0 < Σ_{(w, x) ∈ m} w 2^(−ξ x)`. -/
theorem wsum_pos {m : Multiset (ℝ × ℝ)} (hm : PosW m) (h0 : m ≠ 0) :
    0 < (m.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum := by
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h0
  rw [← Multiset.cons_erase hp, Multiset.map_cons, Multiset.sum_cons]
  exact add_pos_of_pos_of_nonneg (mul_pos (hm p hp) (Real.rpow_pos_of_pos two_pos _))
    (wsum_nonneg fun q hq => hm q (Multiset.mem_of_mem_erase hq))

/-- **(Split) carries the form**: if it holds at `(w₁, x), (w₂, x), m`, it holds at
`(w₁ + w₂, x), m`.

* `R`: the relation (implicit)
* `κ`, `ξ`: the constants (implicit)
* `hreal`: every non-empty profile with positive weights is related to some aggregate
* `hWS`: (Split) for `R`
* `m`: the rest (implicit)
* `hm`: its weights are positive
* `w₁`, `w₂`, `x`: the two weights and the value (implicit)
* `h₁`, `h₂`: the weights are positive
* `hg`: the form holds at `(w₁, x), (w₂, x), m`

The result is that the form holds at `(w₁ + w₂, x), m`. -/
theorem good_split (hreal : ∀ m : Multiset (ℝ × ℝ), m ≠ 0 → PosW m → ∃ v, R m v)
    (hWS : Weighted.AxiomSplit R) {m : Multiset (ℝ × ℝ)} (hm : PosW m) {w₁ w₂ x : ℝ}
    (h₁ : 0 < w₁) (h₂ : 0 < w₂) (hg : WGood R κ ξ ((w₁, x) ::ₘ (w₂, x) ::ₘ m)) :
    WGood R κ ξ ((w₁ + w₂, x) ::ₘ m) := by
  intro v hv
  obtain ⟨v', hv'⟩ := hreal ((w₁, x) ::ₘ (w₂, x) ::ₘ m) Multiset.cons_ne_zero (by
    intro p hp
    rcases Multiset.mem_cons.1 hp with e | hp
    · rw [e]
      exact h₁
    rcases Multiset.mem_cons.1 hp with e | hp
    · rw [e]
      exact h₂
    exact hm p hp)
  rw [hWS m w₁ w₂ x v v' h₁ h₂ hv hv', hg v' hv']
  simp only [wForm, Multiset.map_cons, Multiset.sum_cons]
  congr 2
  ring

/-- **A whole weight against its unit parts**: if the form holds at `n` copies of `(1, x)` and
`m`, it holds at `(n, x), m`, for `n ≥ 1`.

* `R`: the relation (implicit)
* `κ`, `ξ`: the constants (implicit)
* `hreal`: every non-empty profile with positive weights is related to some aggregate
* `hWS`: (Split) for `R`
* `x`: the value (implicit)
* `n`: the weight (implicit)
* `hn`: `0 < n`
* `m`: the rest, with positive weights (implicit), bound in the result

The result is that implication, for every `m` with positive weights. -/
theorem good_nat (hreal : ∀ m : Multiset (ℝ × ℝ), m ≠ 0 → PosW m → ∃ v, R m v)
    (hWS : Weighted.AxiomSplit R) {x : ℝ} {n : ℕ} (hn : 0 < n) :
    ∀ {m : Multiset (ℝ × ℝ)}, PosW m → WGood R κ ξ (Multiset.replicate n (1, x) + m) →
      WGood R κ ξ (((n : ℝ), x) ::ₘ m) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro m _ hg
    simpa using hg
  | succ n hn ih =>
    intro m hm hg
    rw [Multiset.replicate_succ, Multiset.cons_add, ← Multiset.add_cons] at hg
    have h' := ih (m := (1, x) ::ₘ m) (by
      intro p hp
      rcases Multiset.mem_cons.1 hp with rfl | hp
      · exact one_pos
      exact hm p hp) hg
    have := good_split hreal hWS hm (Nat.cast_pos.2 hn) one_pos h'
    simpa [Nat.cast_succ] using this

/-- **Whole weights**: if the form holds at the profiles with unit weights, it holds at every
non-empty profile with whole positive weights, with unit entries added.

* `R`: the relation (implicit)
* `κ`, `ξ`: the constants (implicit)
* `hreal`: every non-empty profile with positive weights is related to some aggregate
* `hWS`: (Split) for `R`
* `hunit`: the form holds at every non-empty profile with unit weights
* `m`: the entries with whole positive weights, bound in the result

The result is that the form holds at `m + {(1, y) : y ∈ u}`, for `m` with whole positive weights
and `u`, if that profile is not empty. -/
theorem good_whole (hreal : ∀ m : Multiset (ℝ × ℝ), m ≠ 0 → PosW m → ∃ v, R m v)
    (hWS : Weighted.AxiomSplit R)
    (hunit : ∀ u : Multiset ℝ, u ≠ 0 → WGood R κ ξ (u.map fun y => (1, y))) :
    ∀ m : Multiset (ℝ × ℝ), (∀ p ∈ m, ∃ j : ℕ, 0 < j ∧ p.1 = j) → ∀ u : Multiset ℝ,
      m + u.map (fun y => (1, y)) ≠ 0 → WGood R κ ξ (m + u.map fun y => (1, y)) := by
  intro m
  induction m using Multiset.induction_on with
  | empty =>
    intro _ u hu
    rw [zero_add] at hu ⊢
    exact hunit u (by rintro rfl; simp at hu)
  | cons p m ih =>
    intro hp u _
    obtain ⟨w, x⟩ := p
    obtain ⟨j, hj, hjw⟩ := hp (w, x) (Multiset.mem_cons_self _ _)
    dsimp only at hjw
    subst hjw
    have hpos : PosW (m + u.map fun y => (1, y)) := by
      intro q hq
      rcases Multiset.mem_add.1 hq with hq | hq
      · obtain ⟨j', hj', e⟩ := hp q (Multiset.mem_cons_of_mem hq)
        rw [e]
        exact Nat.cast_pos.2 hj'
      · obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hq
        exact one_pos
    rw [Multiset.cons_add]
    refine good_nat hreal hWS hj hpos ?_
    have e : Multiset.replicate j ((1 : ℝ), x) + (m + u.map fun y => (1, y))
        = m + (u + Multiset.replicate j x).map fun y => (1, y) := by
      rw [Multiset.map_add, Multiset.map_replicate]
      abel
    rw [e]
    refine ih (fun q hq => hp q (Multiset.mem_cons_of_mem hq)) _ ?_
    intro h
    have h' := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
      Multiset.card_zero] at h'
    omega

/-- **Weights with a common denominator**: under the scaling of the weights, if the form holds
at the profiles with whole weights (by `good_whole`), it holds at every non-empty profile whose
weights times `q` are whole and positive. Against the profile `{(1, 0)}`, the scaling by `q`
changes the aggregate by `−κ ld q`.

* `R`: the relation (implicit)
* `κ`, `ξ`: the constants (implicit)
* `hreal`: every non-empty profile with positive weights is related to some aggregate
* `hWS`: (Split) for `R`
* `hunit`: the form holds at every non-empty profile with unit weights
* `hWSc`: the scaling of the weights for `R` (as `AxiomPWScaleSM`)
* `m`: the weighted profile (implicit)
* `h0`: it is not empty
* `q`: the denominator (implicit)
* `hq`: `0 < q`
* `hj`: every weight of `m` times `q` is a positive whole number

The result is that the form holds at `m`. -/
theorem good_rat (hreal : ∀ m : Multiset (ℝ × ℝ), m ≠ 0 → PosW m → ∃ v, R m v)
    (hWS : Weighted.AxiomSplit R)
    (hunit : ∀ u : Multiset ℝ, u ≠ 0 → WGood R κ ξ (u.map fun y => (1, y)))
    (hWSc : ∀ (m m' : Multiset (ℝ × ℝ)) (c v w v' w' : ℝ), 0 < c → R m v →
      R (m.map fun p => (c * p.1, p.2)) w → R m' v' → R (m'.map fun p => (c * p.1, p.2)) w' →
      w - v = w' - v')
    {m : Multiset (ℝ × ℝ)} (h0 : m ≠ 0) {q : ℕ} (hq : 0 < q)
    (hj : ∀ p ∈ m, ∃ j : ℕ, 0 < j ∧ (q : ℝ) * p.1 = j) : WGood R κ ξ m := by
  intro v hv
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hm : PosW m := fun p hp => by
    obtain ⟨j, hj0, e⟩ := hj p hp
    have h : 0 < (q : ℝ) * p.1 := e ▸ Nat.cast_pos.2 hj0
    exact pos_of_mul_pos_right h hq'.le
  set mq := m.map fun p => ((q : ℝ) * p.1, p.2) with hmq_def
  have hmq : ∀ p ∈ mq, ∃ j : ℕ, 0 < j ∧ p.1 = j := by
    intro p hp
    obtain ⟨p', hp', rfl⟩ := Multiset.mem_map.1 hp
    exact hj p' hp'
  have hmq0 : mq ≠ 0 := by simpa [hmq_def] using h0
  obtain ⟨wq, hwq⟩ := hreal mq hmq0 fun p hp => by
    obtain ⟨j, hj0, e⟩ := hmq p hp
    rw [e]
    exact Nat.cast_pos.2 hj0
  set o : Multiset (ℝ × ℝ) := {((1 : ℝ), (0 : ℝ))} with ho
  obtain ⟨v₁, hv₁⟩ := hreal o (Multiset.singleton_ne_zero _) fun p hp => by
    rw [Multiset.mem_singleton.1 hp]
    exact one_pos
  have hoq : o.map (fun p => ((q : ℝ) * p.1, p.2)) = {((q : ℝ), (0 : ℝ))} := by
    simp [ho]
  obtain ⟨w₁, hw₁⟩ := hreal (o.map fun p => ((q : ℝ) * p.1, p.2)) (by simp [ho]) fun p hp => by
    rw [hoq] at hp
    rw [Multiset.mem_singleton.1 hp]
    exact hq'
  have hs := hWSc m o q v wq v₁ w₁ hq' hv hwq hv₁ hw₁
  have gq := good_whole hreal hWS hunit mq hmq 0 (by simpa using hmq0)
  rw [Multiset.map_zero, add_zero] at gq
  have g1 := hunit {0} (Multiset.singleton_ne_zero _)
  rw [Multiset.map_singleton] at g1
  have gq1 := good_whole hreal hWS hunit {((q : ℝ), (0 : ℝ))}
    (fun p hp => ⟨q, hq, by rw [Multiset.mem_singleton.1 hp]⟩) 0 (by simp)
  rw [Multiset.map_zero, add_zero] at gq1
  have e1 := gq wq hwq
  have e2 := g1 v₁ hv₁
  rw [hoq] at hw₁
  have e3 := gq1 w₁ hw₁
  have hS := wsum_pos (ξ := ξ) hm h0
  have hv' : v = wq - w₁ + v₁ := by linarith
  rw [hv', e1, e2, e3]
  have hsum : (mq.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum
      = q * (m.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum := by
    rw [hmq_def, Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply]
    ring
  simp only [wForm]
  rw [hsum, Real.logb_mul hq'.ne' hS.ne']
  simp only [Multiset.map_singleton, Multiset.sum_singleton, mul_zero, neg_zero,
    Real.rpow_zero, mul_one, Real.logb_one]
  ring

/-- **A common denominator**: positive rational weights have one.

* `m`: the weighted profile
* `hm`: every weight of `m` is positive and rational

The result is some `q > 0` that makes every weight of `m` times `q` a positive whole number. -/
theorem common_den (m : Multiset (ℝ × ℝ)) (hm : ∀ p ∈ m, 0 < p.1 ∧ ∃ r : ℚ, (r : ℝ) = p.1) :
    ∃ q : ℕ, 0 < q ∧ ∀ p ∈ m, ∃ j : ℕ, 0 < j ∧ (q : ℝ) * p.1 = j := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, fun p hp => absurd hp (Multiset.notMem_zero p)⟩
  | cons p m ih =>
    obtain ⟨q, hq, hj⟩ := ih fun p' hp' => hm p' (Multiset.mem_cons_of_mem hp')
    obtain ⟨hp0, r, hr⟩ := hm p (Multiset.mem_cons_self p m)
    have hr0 : 0 < r := by
      rw [← hr] at hp0
      exact_mod_cast hp0
    have hnum : 0 < r.num := Rat.num_pos.2 hr0
    have hden : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
    refine ⟨q * r.den, Nat.mul_pos hq r.den_pos, fun p' hp' => ?_⟩
    rcases Multiset.mem_cons.1 hp' with e | hp'
    · refine ⟨q * r.num.toNat, Nat.mul_pos hq (by omega), ?_⟩
      have hcast : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
        have := Int.toNat_of_nonneg hnum.le
        exact_mod_cast this
      rw [e, ← hr, Nat.cast_mul, Nat.cast_mul, hcast, ← hden]
      ring
    · obtain ⟨j, hj0, e⟩ := hj p' hp'
      refine ⟨r.den * j, Nat.mul_pos r.den_pos hj0, ?_⟩
      push_cast
      rw [← e]
      ring

/-- **All positive weights**: by the continuity in a weight, one entry at a time, the form holds
at `l + m₀` for any positive weights in `l` and positive rational weights in `m₀`.

* `R`: the relation (implicit)
* `κ`, `ξ`: the constants (implicit)
* `hreal`: every non-empty profile with positive weights is related to some aggregate
* `hWS`: (Split) for `R`
* `hunit`: the form holds at every non-empty profile with unit weights
* `hWSc`: the scaling of the weights for `R` (as `AxiomPWScaleSM`)
* `hWC`: the continuity in a weight for `R` (as `AxiomPWContSM`)
* `l`: the entries with any positive weights

The result is that the form holds at `l + m₀` for every `m₀` with positive rational weights, if
`l` has positive weights and `l + m₀` is not empty. -/
theorem good_real (hreal : ∀ m : Multiset (ℝ × ℝ), m ≠ 0 → PosW m → ∃ v, R m v)
    (hWS : Weighted.AxiomSplit R)
    (hunit : ∀ u : Multiset ℝ, u ≠ 0 → WGood R κ ξ (u.map fun y => (1, y)))
    (hWSc : ∀ (m m' : Multiset (ℝ × ℝ)) (c v w v' w' : ℝ), 0 < c → R m v →
      R (m.map fun p => (c * p.1, p.2)) w → R m' v' → R (m'.map fun p => (c * p.1, p.2)) w' →
      w - v = w' - v')
    (hWC : ∀ (r : Multiset (ℝ × ℝ)) (w x v : ℝ), R ((w, x) ::ₘ r) v → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (w' v' : ℝ), R ((w', x) ::ₘ r) v' → |w' - w| < δ → |v' - v| < ε)
    (l : List (ℝ × ℝ)) : (∀ p ∈ l, 0 < p.1) → ∀ m₀ : Multiset (ℝ × ℝ),
      (∀ p ∈ m₀, 0 < p.1 ∧ ∃ r : ℚ, (r : ℝ) = p.1) → (l : Multiset (ℝ × ℝ)) + m₀ ≠ 0 →
      WGood R κ ξ ((l : Multiset (ℝ × ℝ)) + m₀) := by
  induction l with
  | nil =>
    intro _ m₀ hm₀ h0
    rw [Multiset.coe_nil, zero_add] at h0 ⊢
    obtain ⟨q, hq, hj⟩ := common_den m₀ hm₀
    exact good_rat hreal hWS hunit hWSc h0 hq hj
  | cons p l ih =>
    intro hl m₀ hm₀ _
    obtain ⟨w, x⟩ := p
    have hw : 0 < w := hl _ List.mem_cons_self
    have hl' : ∀ p ∈ l, 0 < p.1 := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    set r := (l : Multiset (ℝ × ℝ)) + m₀ with hr
    have hrpos : PosW r := by
      intro p hp
      rcases Multiset.mem_add.1 hp with hp | hp
      · exact hl' p (Multiset.mem_coe.1 hp)
      · exact (hm₀ p hp).1
    rw [← Multiset.cons_coe, Multiset.cons_add]
    intro v hv
    set a : ℝ := (2 : ℝ) ^ (-(ξ * x)) with ha_def
    set S := (r.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum with hS_def
    have hF : ∀ w', wForm κ ξ ((w', x) ::ₘ r) = -κ * Real.logb 2 (w' * a + S) := fun w' => by
      simp only [wForm, Multiset.map_cons, Multiset.sum_cons, ha_def, hS_def]
    have hS : 0 ≤ S := wsum_nonneg hrpos
    have ha : 0 < a := Real.rpow_pos_of_pos two_pos _
    have hpos : w * a + S ≠ 0 := (add_pos_of_pos_of_nonneg (mul_pos hw ha) hS).ne'
    have hcont : ContinuousAt (fun w' : ℝ => -κ * Real.logb 2 (w' * a + S)) w := by
      show ContinuousAt (fun w' : ℝ => -κ * (Real.log (w' * a + S) / Real.log 2)) w
      exact continuousAt_const.mul
        ((((continuousAt_id.mul continuousAt_const).add continuousAt_const).log hpos).div_const _)
    rw [hF]
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨δ₁, hδ₁, H₁⟩ := hWC r w x v hv (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (half_pos hε)
    obtain ⟨w', hw'1, hw'2⟩ := exists_rat_btwn (max_lt (sub_lt_self w (lt_min hδ₁ hδ₂)) hw)
    have hw'0 : (0 : ℝ) < w' := lt_of_le_of_lt (le_max_right _ _) hw'1
    have hw'3 : w - min δ₁ δ₂ < w' := lt_of_le_of_lt (le_max_left _ _) hw'1
    have hd₁ : |(w' : ℝ) - w| < δ₁ := by
      rw [abs_sub_lt_iff]
      constructor <;> linarith [min_le_left δ₁ δ₂]
    have hd₂ : dist (w' : ℝ) w < δ₂ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [min_le_right δ₁ δ₂]
    obtain ⟨v', hv'⟩ := hreal ((w', x) ::ₘ r) Multiset.cons_ne_zero fun p hp => by
      rcases Multiset.mem_cons.1 hp with e | hp
      · rw [e]
        exact hw'0
      · exact hrpos p hp
    have hg := ih hl' ((w', x) ::ₘ m₀) (by
      intro p hp
      rcases Multiset.mem_cons.1 hp with e | hp
      · rw [e]
        exact ⟨hw'0, w', rfl⟩
      · exact hm₀ p hp) (by rw [Multiset.add_cons]; exact Multiset.cons_ne_zero)
    rw [Multiset.add_cons] at hg
    have e' := hg v' hv'
    rw [hF] at e'
    have h1 := H₁ w' v' hv' hd₁
    have h2 := H₂ hd₂
    rw [e'] at h1
    rw [Real.dist_eq] at h2 ⊢
    have h1' := abs_sub_lt_iff.1 h1
    have h2' := abs_sub_lt_iff.1 h2
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-- **The weighted form**: under the steps, the form holds at every non-empty profile with
positive weights.

* `R`: the relation (implicit)
* `κ`, `ξ`: the constants (implicit)
* `hreal`: every non-empty profile with positive weights is related to some aggregate
* `hWS`: (Split) for `R`
* `hunit`: the form holds at every non-empty profile with unit weights
* `hWSc`: the scaling of the weights for `R` (as `AxiomPWScaleSM`)
* `hWC`: the continuity in a weight for `R` (as `AxiomPWContSM`)
* `m`: the weighted profile (implicit)
* `hm`: its weights are positive
* `h0`: it is not empty

The result is that the form holds at `m`. -/
theorem good_all (hreal : ∀ m : Multiset (ℝ × ℝ), m ≠ 0 → PosW m → ∃ v, R m v)
    (hWS : Weighted.AxiomSplit R)
    (hunit : ∀ u : Multiset ℝ, u ≠ 0 → WGood R κ ξ (u.map fun y => (1, y)))
    (hWSc : ∀ (m m' : Multiset (ℝ × ℝ)) (c v w v' w' : ℝ), 0 < c → R m v →
      R (m.map fun p => (c * p.1, p.2)) w → R m' v' → R (m'.map fun p => (c * p.1, p.2)) w' →
      w - v = w' - v')
    (hWC : ∀ (r : Multiset (ℝ × ℝ)) (w x v : ℝ), R ((w, x) ::ₘ r) v → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (w' v' : ℝ), R ((w', x) ::ₘ r) v' → |w' - w| < δ → |v' - v| < ε)
    {m : Multiset (ℝ × ℝ)} (hm : PosW m) (h0 : m ≠ 0) : WGood R κ ξ m := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep m
  have h := good_real hreal hWS hunit hWSc hWC l (fun p hp => hm p (Multiset.mem_coe.2 hp)) 0
    (fun p hp => absurd hp (Multiset.notMem_zero p)) (by simpa using h0)
  simpa using h

end Steps

/-! ### Weighted realisations -/

/-- **the timed situation with other weights**: `σ` with the weight `wt` of every mover in its
record (as `SemiMarkovSit.withWeight`, with the times of `σ`).

* `σ`: the timed situation over ℝ
* `wt`: the weights

The result is the timed situation. -/
abbrev wsit (σ : TimedSit ℝ) (wt : σ.S.M → ℝ) : TimedSit ℝ :=
  { σ with H := { σ.H with weight := wt } }

/-- **the timed situation with positive weights is admissible** where `σ` is.

* `σ`: the timed situation (implicit)
* `hA`: `σ` is admissible
* `wt`: the weights (implicit)
* `hw`: they are positive

The result is `(wsit σ wt).Adm`. -/
theorem wsit_adm {σ : TimedSit ℝ} (hA : σ.Adm) {wt : σ.S.M → ℝ} (hw : ∀ i, 0 < wt i) :
    (wsit σ wt).Adm :=
  ⟨SemiMarkovSit.adm_withWeight (σ := σ.toSemiMarkovSit) hA.1 hw, hA.2⟩

/-- **The capabilities do not read the weights**: for a capability object with the form
`SMGACForm` and values in `[0, 1]` on the timed part, the capability in `wsit σ wt` is that in
`σ`, since the law of the hitting time does not read the weights.

* `C`: the capability object (implicit)
* `hF`: `C` has the form `SMGACForm`
* `hmem`: the capabilities of the timed part lie in `[0, 1]`
* `σ`: the timed situation (implicit)
* `hA`: `σ` is admissible
* `wt`: the weights (implicit)
* `hw`: they are positive
* `h`, `g`, `x`: the human, the goal and the state (implicit)
* `hg`: `g` is a goal of `h`
* `hx`: `x` is a start state

The result is `(wsit σ wt).capv C h g x = σ.capv C h g x`. -/
theorem capv_wsit {C : GACObject ℝ} (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {σ : TimedSit ℝ} (hA : σ.Adm) {wt : σ.S.M → ℝ} (hw : ∀ i, 0 < wt i) {h : σ.S.M} {g : σ.Γ}
    {x : σ.X} (hg : σ.IsGoal h g) (hx : σ.start x = true) :
    (wsit σ wt).capv C h g x = σ.capv C h g x := by
  obtain ⟨f, a, -, hfm, -, -, -, -, hform⟩ := hF
  have hA' := wsit_adm hA hw
  have e₁ := hform (wsit σ wt) h g x hA' hg hx
  have e₂ := hform σ h g x hA hg hx
  exact hfm.injOn (hmem (wsit σ wt) h g x hA' hg hx) (hmem σ h g x hA hg hx) (e₁.trans e₂.symm)

/-- **Every weighted profile is realised**: for a capability object with the form `SMGACForm`
and values in `[0, 1]` on the timed part, and an individual power object with the logarithmic
form `λ ld Σ φ` on the filled profiles, the gadget `SMMulti.sit` with the weights of `l`
(`wsit`) realises the non-empty weighted profile `l` with positive weights at `root true` (each
human has `n` goals with one capability `c`, `n φ(c) = 2^(x / λ)`, as in `SMMulti.multiPair`);
if every weight is 1, the situation has unit weights and realises the profile of the values.

* `C`: the capability object (implicit)
* `I`: the individual power object
* `P`: the aggregate object
* `hF`: `C` has the form `SMGACForm`
* `hmem`: the capabilities of the timed part lie in `[0, 1]`
* `lam`: the factor `λ` (implicit)
* `φ`: the generator (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hv`: every realised filled profile `m` has the power `λ ld Σ φ(m)`
* `l`: the weighted profile, a list of pairs (weight, value)
* `hl0`: it is not empty
* `hl`: its weights are positive

The result is an aggregate `v` with `SMWPPAt I P l v`, and `SMPPAt I P (l.map Prod.snd) v` if
every weight is 1. -/
theorem realise {C : GACObject ℝ} (I : IPObject ℝ) (P : PPObject ℝ) (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℝ} {φ : ℝ → ℝ} (hlam : 0 < lam) (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hv : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → SMIPC01.Fill m →
      v = lam * Real.logb 2 (m.map φ).sum)
    (l : List (ℝ × ℝ)) (hl0 : l ≠ []) (hl : ∀ p ∈ l, 0 < p.1) :
    ∃ v : ℝ, SMWPPAt I P (l : Multiset (ℝ × ℝ)) v ∧
      ((∀ p ∈ l, p.1 = 1) → SMPPAt I P ((l.map Prod.snd : List ℝ) : Multiset ℝ) v) := by
  classical
  set N := l.length with hNd
  have hN : 0 < N := List.length_pos_of_ne_nil hl0
  set a : Fin N → ℝ := fun i => (l.get i).2 with ha_def
  set w : Fin N → ℝ := fun i => (l.get i).1 with hw_def
  have hw : ∀ i, 0 < w i := fun i => hl _ (List.get_mem l i)
  -- one number of goals for all humans
  set y : Fin N → ℝ := fun i => (2 : ℝ) ^ (a i / lam) with hyd
  have hy0 : ∀ i, 0 < y i := fun _ => Real.rpow_pos_of_pos two_pos _
  obtain ⟨n, hn⟩ := exists_nat_gt (∑ i, y i)
  have hyn : ∀ i, y i < n := fun i =>
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => (hy0 j).le) (Finset.mem_univ i)) hn
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h := hyn ⟨0, hN⟩
      rw [h0, Nat.cast_zero] at h
      linarith [hy0 ⟨0, hN⟩]
    · exact h0
  have hc : ∀ i, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (n : ℝ) * φ c = y i := fun i =>
    SMMulti.exists_const hφc hφm hφ0 (hy0 i) (by rw [hφ1, mul_one]; exact hyn i)
  choose c hc0 hc1 hcn using hc
  obtain ⟨q, D, pos, hs, hcov, hcap⟩ := SMMulti.realise_sit hF hmem (N := N) (n := n)
    (fun _ ij => c ij.1) (fun _ ij => ⟨(hc0 ij.1).le, (hc1 ij.1).le⟩)
    (fun _ i => ⟨⟨0, hn1⟩, hc0 i⟩)
  set σ := SMMulti.sit N (SMMulti.spec q D) n (SMMulti.tgt pos) with hσ
  have hA : σ.Adm := SMMulti.sit_adm hs hcov
  set wt : SMMulti.Mv N → ℝ := fun h => match h with
    | .human i => w i
    | _ => 1 with hwt_def
  have hwt : ∀ h, 0 < wt h := by
    intro h
    cases h with
    | human i => exact hw i
    | robot => exact one_pos
    | chance => exact one_pos
  have hA' := wsit_adm (σ := σ) hA (wt := wt) hwt
  have hmemh : ∀ i : Fin N, SMMulti.Mv.human i ∈ (List.finRange N).map SMMulti.Mv.human :=
    fun i => List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
  have hne : (List.finRange N).map SMMulti.Mv.human ≠ [] := by simpa using hN.ne'
  have hgoal : ∀ i (j : Fin n), σ.IsGoal (SMMulti.Mv.human i) j := fun i j =>
    ⟨hmemh i, (List.mem_finRange j : j ∈ List.finRange n)⟩
  -- the powers in the gadget with the weights
  have e₁ : ∀ i, (wsit σ wt).ipv I (SMMulti.Mv.human i) (SMMulti.St.root true) = a i := by
    intro i
    have hR : SMIPAt C I (Multiset.replicate n (c i))
        ((wsit σ wt).ipv I (SMMulti.Mv.human i) (SMMulti.St.root true)) := by
      refine ⟨_, SMMulti.Mv.human i, SMMulti.St.root true, List.finRange n, SMMulti.tgt pos i,
        fun _ => 1, hA'.1, hmemh i, rfl, List.nodup_finRange _, rfl, ?_, rfl⟩
      rw [List.map_congr_left fun j _ =>
        (capv_wsit hF hmem hA hwt (hgoal i j) rfl).trans (hcap true i j)]
      simp only [List.map_const', List.length_finRange]
      rfl
    rw [hv _ _ hR (SMIPC01.fill_replicate hn1 (hc0 i) (hc1 i).le), Multiset.map_replicate,
      Multiset.sum_replicate, nsmul_eq_mul, hcn, hyd, Real.logb_rpow two_pos (by norm_num)]
    field_simp
  have hget : (List.finRange N).map l.get = l := List.map_get_finRange l
  refine ⟨(wsit σ wt).ppv P (SMMulti.St.root true), ⟨(wsit σ wt).toSemiMarkovSit,
    SMMulti.St.root true, hA'.1, fun _ h _ => hwt h, hne, rfl, ?_, rfl⟩, fun h1 => ?_⟩
  · change ((((List.finRange N).map SMMulti.Mv.human).map
      (fun h => (wt h, (wsit σ wt).ipv I h (SMMulti.St.root true))) : List (ℝ × ℝ)) :
        Multiset (ℝ × ℝ)) = _
    rw [List.map_map]
    refine congrArg _ (Eq.trans ?_ hget)
    exact List.map_congr_left fun i _ => by
      simp only [Function.comp_apply, e₁]
      rfl
  · refine ⟨(wsit σ wt).toSemiMarkovSit, SMMulti.St.root true, hA'.1, fun _ h hh => ?_, hne,
      rfl, ?_, rfl⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hh
      exact h1 _ (List.get_mem l i)
    · change ((((List.finRange N).map SMMulti.Mv.human).map
        (fun h => (wsit σ wt).ipv I h (SMMulti.St.root true)) : List ℝ) : Multiset ℝ) = _
      rw [List.map_map]
      refine congrArg _ (Eq.trans ?_ (congrArg (List.map Prod.snd) hget))
      rw [List.map_map]
      exact List.map_congr_left fun i _ => by
        simp only [Function.comp_apply, e₁]
        rfl

/-! ### The weighted form -/

/-- **The weighted log-sum form on the SemiMarkov domain**: under Q1 for sequences and for
lotteries, Q3, the level C, (I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S), (P3a), (P4a) on the
well-formed models, (P5-SC), and (P1a), (Split), the continuity in a weight and the scaling of
the weights for weighted players, the aggregate has the weighted log-sum form on every realised
weighted profile, with the constants of the log-sum form (`SMLat.logSumForm`). Every non-empty
weighted profile with positive weights is realised (`realise`), those with unit weights also
with unit weights; `good_all` applies.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the aggregate object (implicit)
* `hQ1`: the named hypothesis Q1 for sequences (`QuasiArithRepSeq`)
* `hQL`: the named hypothesis Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3t), (C4t) and (C5a) at the end of time
* `hI1`, `hI2`, `hI3`, `hI4`, `hI7`: (I1a), (I2a), (I3a), (I4b) and (I7-S)
* `hP1`, `hP2`, `hP8`, `hP3`: (P1a), (P2a), (P8-S) and (P3a)
* `hP4`: (P4a) on the well-formed models (`AxiomP4aSMWF`)
* `hP5`: (P5-SC)
* `hW1`: (P1a) for weighted players (`Weighted.AxiomP1a`) on `SMWPPAt I P`
* `hWS`: (Split) for weighted players (`Weighted.AxiomSplit`) on `SMWPPAt I P`
* `hWC`: the continuity in a weight (`AxiomPWContSM`)
* `hWSc`: the scaling of the weights (`AxiomPWScaleSM`)

The result is `SMPPWeightedLogSumForm I P`. -/
theorem weightedForm {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I)
    (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) (hI7 : AxiomI7SSM I) (hP1 : AxiomP1aSM I P)
    (hP2 : AxiomP2aSM I P) (hP8 : AxiomP8SSM P) (hP3 : AxiomP3aSM I P)
    (hP4 : AxiomP4aSMWF I P) (hP5 : AxiomP5SCSM P) (hW1 : Weighted.AxiomP1a (SMWPPAt I P))
    (hWS : Weighted.AxiomSplit (SMWPPAt I P)) (hWC : AxiomPWContSM I P)
    (hWSc : AxiomPWScaleSM I P) : SMPPWeightedLogSumForm I P := by
  have hF := smFirstTheoremGACEnd hQL hAO C h1 h2 h3 h4 h5
  have hmem := SMLeak.capv_mem_Icc_of_axioms h1 h2 h3 h4 h5
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hv⟩ :=
    SMIPC01.logForm_filled hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7
  obtain ⟨κ, ξ, hκ, hξ, hform⟩ :=
    SMLat.logSumForm hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5
  have hreal : ∀ m : Multiset (ℝ × ℝ), m ≠ 0 → PosW m → ∃ v, SMWPPAt I P m v := by
    intro m h0 hm
    obtain ⟨l, rfl⟩ : ∃ l : List (ℝ × ℝ), (l : Multiset (ℝ × ℝ)) = m := Quotient.exists_rep m
    obtain ⟨v, hv', -⟩ := realise I P hF hmem hlam hφc hφm hφ0 hφ1 hv l
      (by rintro rfl; exact h0 rfl) fun p hp => hm p (Multiset.mem_coe.2 hp)
    exact ⟨v, hv'⟩
  have hunit : ∀ u : Multiset ℝ, u ≠ 0 → WGood (SMWPPAt I P) κ ξ (u.map fun y => (1, y)) := by
    intro u hu v hvu
    obtain ⟨lu, rfl⟩ : ∃ l : List ℝ, (l : Multiset ℝ) = u := Quotient.exists_rep u
    obtain ⟨v₀, hw₀, hu₀⟩ := realise I P hF hmem hlam hφc hφm hφ0 hφ1 hv
      (lu.map fun y => ((1 : ℝ), y)) (by
        intro h
        apply hu
        rw [List.map_eq_nil_iff] at h
        rw [h, Multiset.coe_nil])
      (fun p hp => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hp
        exact one_pos)
    have hU := hu₀ fun p hp => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hp
      rfl
    rw [List.map_map] at hU
    have e : (Prod.snd ∘ fun y : ℝ => ((1 : ℝ), y)) = id := rfl
    rw [e, List.map_id] at hU
    rw [Multiset.map_coe] at hvu
    rw [hW1 _ _ _ hvu hw₀, hform _ _ hU, wForm, Multiset.map_coe, Multiset.map_coe,
      Multiset.map_coe, List.map_map]
    simp only [Function.comp_def, one_mul]
  refine ⟨κ, ξ, hκ, hξ, fun m v h => ?_⟩
  have hm : PosW m := by
    obtain ⟨σ, x, hA, hpos, -, -, hm, -⟩ := h
    intro p hp
    rw [← hm, Multiset.mem_coe] at hp
    obtain ⟨h', hh', rfl⟩ := List.mem_map.1 hp
    exact hpos x h' (by rw [hA.1.relevant_eq x]; exact hh')
  have h0 : m ≠ 0 := by
    obtain ⟨σ, x, -, -, hne, -, hm, -⟩ := h
    rw [← hm]
    simpa using hne
  exact good_all hreal hWS hunit hWSc hWC hm h0 v h

end SMWLat

end SafeAgents
