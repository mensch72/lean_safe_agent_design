import Trial.Power.BirthsMoment

/-!
# Trial: births and deaths at one moment, the verdicts for total, critical level and "all"

The versions `vTotal`, `vLevel` and `vAll` of `BirthsMoment.lean` compare populations in one way:
by the sum `∑_h ω_h (2^(−ξ I_h) − k)`, where less counts more (`RanksBy ξ k`). The number `k` is
what stands in the sum of powerlessness for a human who does not live:

* `k = 0` for the total: a human who does not live counts like one with unbounded power
  (`total_ranksBy`);
* `k = 2^(−ξ c)` for the critical level `c` (`level_ranksBy`);
* `k = 2^(−ξ z)` for "all", with the dead and the unborn at the power `z` (`all_ranksBy`). So for
  every number `N` of all humans, "all" ranks like the critical level `c = z`.

Each axiom is decided here once, in terms of `k` or of the level. The columns are put together in
`BirthsMomentVerdicts.lean`: `total_verdicts`, `level_verdicts`, `all_verdicts`. For `ξ > 0` and
levels at least 0:

| Axiom | total | critical level `c`, and all with `z = c` |
|---|---|---|
| more power of one player is more | holds | holds |
| common shift, (P3) for comparisons | holds | fails |
| existence independence | holds | holds |
| a constant critical level | fails | holds, the level is `c` |
| mere addition | fails | holds, from `c` on |
| no repugnant conclusion above `b ≥ 0` | holds | holds iff `b < c` |
| no sadistic conclusion for `b > 0` | fails | holds iff `b = c` |
| neutral births | fails | fails |
| no gain from a death | fails | holds iff `c = 0` |
| no gain from a replacement | fails | fails |
| the empty population is not the best | fails | holds |

In consequence, for a critical level `c ≥ 0`: "no gain from a death" holds only for `c = 0`, and
then the repugnant conclusion holds above every level; and "no repugnant conclusion" and "no
sadistic conclusion" do not hold together for the same `b > 0`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

variable {ξ k : ℝ} {Φ : Version}

/-! ### Comparison by one sum -/

/-- the sum with one player more.

* `ξ`, `k`: the exponent and the amount
* `ω`, `x`: the player's number of humans and power
* `m`: the others

The result is that equation. -/
theorem loss_cons (ξ k ω x : ℝ) (m : Population ℝ) :
    loss ξ k ((ω, x) ::ₘ m) = ω * (lowOf ξ x - k) + loss ξ k m := by
  rw [loss, Multiset.map_cons, Multiset.sum_cons, loss]

/-- the sum for one player.

* `ξ`, `k`: the exponent and the amount
* `ω`, `x`: the player's number of humans and power

The result is that equation. -/
theorem loss_one (ξ k ω x : ℝ) : loss ξ k {(ω, x)} = ω * (lowOf ξ x - k) := by
  rw [loss, Multiset.map_singleton, Multiset.sum_singleton]

/-- the sum for two populations together.

* `ξ`, `k`: the exponent and the amount
* `m`, `n`: the populations

The result is that equation. -/
theorem loss_add (ξ k : ℝ) (m n : Population ℝ) :
    loss ξ k (m + n) = loss ξ k m + loss ξ k n := by
  rw [loss, Multiset.map_add, Multiset.sum_add, loss, loss]

/-- the sum is powerlessness less `k` for each human.

* `ξ`, `k`: the exponent and the amount
* `m`: the population

The result is `loss ξ k m = aggLow ξ m - k * size m`. -/
theorem loss_eq (ξ k : ℝ) (m : Population ℝ) : loss ξ k m = aggLow ξ m - k * size m := by
  induction m using Multiset.induction_on with
  | empty => simp [loss, aggLow, size]
  | cons q m ih =>
    obtain ⟨ω, x⟩ := q
    rw [loss_cons, ih, aggLow_cons, size_cons]
    ring

/-- the sum is not negative if every power has powerlessness at least `k`.

* `ξ`: how strongly the least powerful count (implicit)
* `k`: a number (implicit)
* `m`: the population (implicit)
* `hm`: positive numbers
* `h`: every powerlessness is at least `k`

The result is `0 ≤ loss ξ k m`. -/
theorem loss_nonneg {m : Population ℝ} (hm : ∀ q ∈ m, 0 < q.1) (h : ∀ q ∈ m, k ≤ lowOf ξ q.2) :
    0 ≤ loss ξ k m := Multiset.sum_nonneg fun x hx => by
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
  exact mul_nonneg (hm q hq).le (sub_nonneg.2 (h q hq))

/-- the sum is not positive if every power has powerlessness at most `k`.

* `ξ`: how strongly the least powerful count (implicit)
* `k`: a number (implicit)
* `m`: the population (implicit)
* `hm`: positive numbers
* `h`: every powerlessness is at most `k`

The result is `loss ξ k m ≤ 0`. -/
theorem loss_nonpos {m : Population ℝ} (hm : ∀ q ∈ m, 0 < q.1) (h : ∀ q ∈ m, lowOf ξ q.2 ≤ k) :
    loss ξ k m ≤ 0 := by
  induction m using Multiset.induction_on with
  | empty => exact (by simp [loss])
  | cons q m ih =>
    obtain ⟨ω, x⟩ := q
    obtain ⟨h1, h2⟩ := Multiset.forall_mem_cons.1 hm
    obtain ⟨h3, h4⟩ := Multiset.forall_mem_cons.1 h
    rw [loss_cons]
    linarith [ih h2 h4, mul_nonneg (le_of_lt h1) (sub_nonneg.2 h3)]

/-- for a positive exponent, more power is less powerlessness.

* `ξ`: how strongly the least powerful count (implicit)
* `hξ`: the exponent is positive
* `x`, `y`: two powers (implicit)

The result is `lowOf ξ y ≤ lowOf ξ x ↔ x ≤ y`. -/
theorem lowOf_le_iff (hξ : 0 < ξ) {x y : ℝ} : lowOf ξ y ≤ lowOf ξ x ↔ x ≤ y :=
  le_iff_le_iff_lt_iff_lt.2 (lowOf_lt_iff hξ)

/-- **The version compares populations by `∑_h ω_h (2^(−ξ I_h) − k)`**, less being more.

* `ξ`, `k`: the exponent and the amount
* `Φ`: the version

The result is a proposition. -/
def RanksBy (ξ k : ℝ) (Φ : Version) : Prop := ∀ (N : ℝ) (m m' : Population ℝ), Fits N m →
  Fits N m' → (Φ N m ≤ Φ N m' ↔ loss ξ k m' ≤ loss ξ k m)

/-- the total ranks by powerlessness itself, `k = 0`.

* `ξ`: how strongly the least powerful count (implicit)
* `hξ`: the exponent is positive

The result is `RanksBy ξ 0 (vTotal ξ)`. -/
theorem total_ranksBy (hξ : 0 < ξ) : RanksBy ξ 0 (vTotal ξ) := fun N m m' hm hm' => by
  rw [loss_eq, loss_eq, zero_mul, zero_mul, sub_zero, sub_zero]
  exact levelL_le_iff hξ (aggLow_pos ξ hm.profile.ne_zero hm.profile.weight_pos)
    (aggLow_pos ξ hm'.profile.ne_zero hm'.profile.weight_pos)

/-- the critical level `c` has the amount `k = 2^(−ξ c)`.

* `ξ`, `c`: the exponent and the level

The result is `RanksBy ξ (lowOf ξ c) (vLevel ξ c)`. -/
theorem level_ranksBy (ξ c : ℝ) : RanksBy ξ (lowOf ξ c) (vLevel ξ c) :=
  fun _ _ _ _ _ => neg_le_neg_iff

/-- the sum of powerlessness over all `N` humans, the living `n` and the others at the power `z`.

* `ξ`, `z`: the exponent and the power of a human who does not live
* `N`: the number of all humans
* `n`: the living

The result is `N 2^(−ξ z)` plus the sum of the critical level `z`. -/
theorem aggLow_all (ξ z N : ℝ) (n : Population ℝ) : aggLow ξ ((N - size n, z) ::ₘ n) =
    N * lowOf ξ z + loss ξ (lowOf ξ z) n := by
  rw [aggLow_cons, loss_eq]
  ring

/-- **"All" ranks like a critical level**: with the dead and the unborn at the power `z`, the
populations of at most `N` living humans compare as with the critical level `z`, for every `N`
(`aggLow_all`).

* `ξ`: how strongly the least powerful count (implicit)
* `hξ`: the exponent is positive
* `z`: the power of a human who does not live

The result is `RanksBy ξ (lowOf ξ z) (vAll ξ z)`. -/
theorem all_ranksBy (hξ : 0 < ξ) (z : ℝ) : RanksBy ξ (lowOf ξ z) (vAll ξ z) :=
  fun N m m' hm hm' => by
    have hp : ∀ n, Fits N n → 0 < aggLow ξ ((N - size n, z) ::ₘ n) := fun n hn => by
      rw [aggLow_cons]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hn.size_le) (lowOf_pos ξ z).le)
        (aggLow_pos ξ hn.profile.ne_zero hn.profile.weight_pos)
    refine (levelL_le_iff hξ (hp m hm) (hp m' hm')).trans ?_
    rw [aggLow_all, aggLow_all, add_le_add_iff_left]

/-- strict comparison by the sum.

* `ξ`: how strongly the least powerful count (implicit)
* `k`: a number (implicit)
* `Φ`: the version (implicit)
* `h`: the version ranks by the sum
* `N`, `m`, `m'`: the number of all humans and two populations (implicit)
* `hm`, `hm'`: they fit

The result is that equivalence. -/
theorem RanksBy.lt_iff (h : RanksBy ξ k Φ) {N : ℝ} {m m' : Population ℝ} (hm : Fits N m)
    (hm' : Fits N m') : Φ N m < Φ N m' ↔ loss ξ k m' < loss ξ k m := by
  rw [← not_le, ← not_le, h N m' m hm' hm]

/-! ### Each axiom, once for all versions that rank by the sum -/

/-- **More power of one player is more**, for every version that ranks by the sum.

* `ξ`: how strongly the least powerful count (implicit)
* `k`: a number (implicit)
* `Φ`: the version (implicit)
* `hξ`: the exponent is positive
* `h`: the version ranks by the sum

The result is `AxiomMorePower Φ`. -/
theorem RanksBy.morePower (hξ : 0 < ξ) (h : RanksBy ξ k Φ) : AxiomMorePower Φ :=
  fun N ω x y m hxy hF => by
    have hω : 0 < ω := (Multiset.forall_mem_cons.1 hF.profile.weight_pos).1
    have hx : 0 ≤ x := (Multiset.forall_mem_cons.1 hF.profile.power_nonneg).1
    rw [h.lt_iff hF (hF.replace hω le_rfl (hx.trans hxy.le)), loss_cons, loss_cons,
      add_lt_add_iff_right, mul_lt_mul_iff_right₀ hω, sub_lt_sub_iff_right]
    exact (lowOf_lt_iff hξ).2 hxy

/-- **Existence independence**, for every version that ranks by the sum: a further population adds
the same on both sides.

* `ξ`: how strongly the least powerful count (implicit)
* `k`: a number (implicit)
* `Φ`: the version (implicit)
* `h`: the version ranks by the sum

The result is `AxiomExistence Φ`. -/
theorem RanksBy.existence (h : RanksBy ξ k Φ) : AxiomExistence Φ :=
  fun N m m' n hm hm' hF hF' => by
    rw [h _ _ _ hF hF', h _ _ _ (hF.left hm) (hF'.left hm'), loss_add, loss_add,
      add_le_add_iff_right]

/-- **The level `c` is critical** for a version with the amount `k = 2^(−ξ c)`.

* `ξ`: how strongly the least powerful count (implicit)
* `Φ`: the version (implicit)
* `c`: the level (implicit)
* `h`: the version ranks by the sum with that amount

The result is `IsLevel c Φ`. -/
theorem RanksBy.isLevel {c : ℝ} (h : RanksBy ξ (lowOf ξ c) Φ) : IsLevel c Φ :=
  fun N ω m hm hF => by
    have e : loss ξ (lowOf ξ c) ((ω, c) ::ₘ m) = loss ξ (lowOf ξ c) m := by
      rw [loss_cons, sub_self, mul_zero, zero_add]
    exact le_antisymm ((h _ _ _ hF (hF.tail hm)).2 e.ge) ((h _ _ _ (hF.tail hm) hF).2 e.le)

/-- **Mere addition** from the critical level on.

* `ξ`: how strongly the least powerful count (implicit)
* `Φ`: the version (implicit)
* `hξ`: the exponent is positive
* `c`: the level (implicit)
* `h`: the version ranks by the sum with the amount `2^(−ξ c)`

The result is `AxiomAddition Φ`. -/
theorem RanksBy.addition (hξ : 0 < ξ) {c : ℝ} (h : RanksBy ξ (lowOf ξ c) Φ) : AxiomAddition Φ :=
  ⟨c, fun N ω x m hx hm hF => by
    have hω : 0 < ω := (Multiset.forall_mem_cons.1 hF.profile.weight_pos).1
    rw [h _ _ _ (hF.tail hm) hF, loss_cons]
    linarith [mul_nonneg hω.le (sub_nonneg.2 ((lowOf_le_iff hξ).2 hx))]⟩

/-- **No mere addition for the total** (`k = 0`): however powerful the newborn are, they add to the
sum of powerlessness.

* `ξ`: how strongly the least powerful count (implicit)
* `Φ`: the version (implicit)
* `h`: the version ranks by powerlessness

The result is `¬ AxiomAddition Φ`. -/
theorem RanksBy.not_addition (h : RanksBy ξ 0 Φ) : ¬ AxiomAddition Φ := by
  rintro ⟨c, hc⟩
  have hne : ({(1, 0)} : Population ℝ) ≠ 0 := Multiset.singleton_ne_zero _
  have hF : Fits 2 ((1, max c 0) ::ₘ {(1, 0)}) := fits_two (le_max_right _ _) le_rfl
  have h1 := (h _ _ _ (hF.tail hne) hF).1 (hc 2 1 _ _ (le_max_left _ _) hne hF)
  rw [loss_cons] at h1
  linarith [lowOf_pos ξ (max c 0)]

/-- **No repugnant conclusion above `b`**: exactly for `k < 2^(−ξ b)`. For smaller `k` there is a
power above `b` at which every human still adds to the sum, so that no number of them counts more
than one human with more power. For `k ≥ 2^(−ξ b)` every human above `b` lowers the sum, and enough
of them lower it below any given value.

* `ξ`: how strongly the least powerful count (implicit)
* `k`: a number (implicit)
* `Φ`: the version (implicit)
* `hξ`: the exponent is positive
* `hk`: `0 ≤ k`
* `h`: the version ranks by the sum
* `b`: the level (implicit)
* `hb`: it is at least 0

The result is the equivalence. -/
theorem RanksBy.noRepugnant_iff (hξ : 0 < ξ) (hk : 0 ≤ k) (h : RanksBy ξ k Φ) {b : ℝ}
    (hb : 0 ≤ b) : AxiomNoRepugnant b Φ ↔ k < lowOf ξ b := by
  constructor
  · intro H
    by_contra hle
    rw [not_lt] at hle
    refine H fun n x x' hn hx hx' => ?_
    have hd : 0 < k - lowOf ξ x' := sub_pos.2 (((lowOf_lt_iff hξ).2 hx').trans_le hle)
    have hK : n ≤ n + n * k / (k - lowOf ξ x') :=
      le_add_of_nonneg_right (div_nonneg (mul_nonneg hn.le hk) hd.le)
    refine ⟨n + n * k / (k - lowOf ξ x'), _, hK, le_rfl, ?_⟩
    rw [h.lt_iff (fits_one hn hx hK) (fits_one (hn.trans_le hK) (hb.trans hx'.le) le_rfl),
      loss_one, loss_one]
    have e : (n + n * k / (k - lowOf ξ x')) * (lowOf ξ x' - k) =
        -(n * (k - lowOf ξ x')) - n * k / (k - lowOf ξ x') * (k - lowOf ξ x') := by ring
    rw [e, div_mul_cancel₀ _ hd.ne']
    linarith [mul_pos hn (lowOf_pos ξ x), mul_pos hn hd]
  · intro hlt H
    obtain ⟨v, hv1, hv2⟩ := exists_between hlt
    have ex : lowOf ξ (levelL ξ v) = v := lowOf_levelL hξ.ne' (hk.trans_lt hv1)
    have hbx : b < levelL ξ v := (lowOf_lt_iff hξ).1 (by rw [ex]; exact hv2)
    have hx1 : 0 ≤ levelL ξ v + 1 := by linarith
    obtain ⟨K, N, h1, h2, h3⟩ := H 1 (levelL ξ v + 1) (levelL ξ v) one_pos hx1 hbx
    rw [h.lt_iff (fits_one one_pos hx1 (h1.trans h2))
      (fits_one (one_pos.trans_le h1) (hb.trans hbx.le) h2), loss_one, loss_one, ex] at h3
    have h4 : lowOf ξ (levelL ξ v + 1) < v :=
      ((lowOf_lt_iff hξ).2 (lt_add_one _)).trans_eq ex
    linarith [mul_le_mul_of_nonneg_right h1 (sub_pos.2 hv1).le]

/-- **No sadistic conclusion for `b > 0`**: exactly for `k = 2^(−ξ b)`. For smaller `k` a human a
little above `b` adds more to the sum than few enough humans with the power 0; for larger `k` a
human a little below `b` lowers the sum more than few enough humans above `b`.

* `ξ`: how strongly the least powerful count (implicit)
* `k`: a number (implicit)
* `Φ`: the version (implicit)
* `hξ`: the exponent is positive
* `hk`, `hk1`: `0 ≤ k ≤ 1`
* `h`: the version ranks by the sum
* `b`: the level (implicit)
* `hb`: it is positive

The result is the equivalence. -/
theorem RanksBy.noSadistic_iff (hξ : 0 < ξ) (hk : 0 ≤ k) (hk1 : k ≤ 1) (h : RanksBy ξ k Φ)
    {b : ℝ} (hb : 0 < b) : AxiomNoSadistic b Φ ↔ k = lowOf ξ b := by
  constructor
  · intro H
    have key : ∀ α β x y : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 → 0 ≤ x → x < b → b < y →
        β * (lowOf ξ y - k) ≤ α * (lowOf ξ x - k) := by
      intro α β x y hα hα1 hβ hβ1 hx hxb hby
      have f : ∀ γ w : ℝ, 0 < γ → γ ≤ 1 → 0 ≤ w →
          Fits 2 (({(1, 0)} : Population ℝ) + {(γ, w)}) := fun γ w h0 h1 hw => by
        rw [Multiset.singleton_add]
        exact fits_cons one_pos le_rfl (isProfile_singleton h0 hw)
          (by rw [size_one]; linarith)
      have hne : ∀ q : ℝ × ℝ, ({q} : Population ℝ) ≠ 0 := Multiset.singleton_ne_zero
      have h1 := (h _ _ _ (f α x hα hα1 hx) (f β y hβ hβ1 (hb.trans hby).le)).1
        (H 2 {(1, 0)} {(α, x)} {(β, y)} (hne _) (hne _) (hne _) (f α x hα hα1 hx)
          (f β y hβ hβ1 (hb.trans hby).le)
          (fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hxb)
          fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hby)
      rwa [loss_add, loss_add, add_le_add_iff_left, loss_one, loss_one] at h1
    rcases lt_trichotomy k (lowOf ξ b) with hlt | heq | hgt
    · obtain ⟨v, hv1, hv2⟩ := exists_between hlt
      have ex : lowOf ξ (levelL ξ v) = v := lowOf_levelL hξ.ne' (hk.trans_lt hv1)
      have hby : b < levelL ξ v := (lowOf_lt_iff hξ).1 (by rw [ex]; exact hv2)
      have hv3 : v < 1 := by
        have h1 := (lowOf_lt_iff hξ).2 hb
        rw [lowOf_zero] at h1
        linarith
      have h1 := key ((v - k) / 2) 1 0 (levelL ξ v) (by linarith) (by linarith) one_pos le_rfl
        le_rfl hb hby
      rw [ex, lowOf_zero] at h1
      linarith [mul_nonneg (sub_pos.2 hv1).le hk]
    · exact heq
    · obtain ⟨v, hv1, hv2⟩ := exists_between hgt
      have ex : lowOf ξ (levelL ξ v) = v :=
        lowOf_levelL hξ.ne' ((lowOf_pos ξ b).trans hv1)
      have hxb : levelL ξ v < b := (lowOf_lt_iff hξ).1 (by rw [ex]; exact hv1)
      have hx0 : 0 ≤ levelL ξ v := (lowOf_le_iff hξ).1 (by rw [ex, lowOf_zero]; linarith)
      have hv0 : 0 < v := (lowOf_pos ξ b).trans hv1
      have h1 := key 1 ((k - v) / 2) (levelL ξ v) (b + 1) one_pos le_rfl (by linarith)
        (by linarith) hx0 hxb (lt_add_one b)
      rw [ex] at h1
      linarith [mul_pos (sub_pos.2 hv2) (lowOf_pos ξ (b + 1)),
        mul_nonneg (sub_pos.2 hv2).le (sub_nonneg.2 hk1)]
  · rintro rfl N m a d hm ha hd hFa hFd ha' hd'
    rw [h _ _ _ hFa hFd, loss_add, loss_add]
    have h1 : 0 ≤ loss ξ (lowOf ξ b) a := loss_nonneg
      (fun q hq => hFa.profile.weight_pos q (Multiset.mem_add.2 (Or.inr hq)))
      fun q hq => (lowOf_le_iff hξ).2 (ha' q hq).le
    have h2 : loss ξ (lowOf ξ b) d ≤ 0 := loss_nonpos
      (fun q hq => hFd.profile.weight_pos q (Multiset.mem_add.2 (Or.inr hq)))
      fun q hq => (lowOf_le_iff hξ).2 (hd' q hq).le
    linarith

/-- **No gain from a death**: exactly for `k ≥ 1`, the powerlessness of a human with the power 0.
For smaller `k` the death of such a human lowers the sum.

* `ξ`: how strongly the least powerful count (implicit)
* `k`: a number (implicit)
* `Φ`: the version (implicit)
* `hξ`: the exponent is positive
* `h`: the version ranks by the sum

The result is the equivalence. -/
theorem RanksBy.noGainDeath_iff (hξ : 0 < ξ) (h : RanksBy ξ k Φ) :
    AxiomNoGainDeath Φ ↔ 1 ≤ k := by
  constructor
  · intro H
    have hne : ({(1, 0)} : Population ℝ) ≠ 0 := Multiset.singleton_ne_zero _
    have hF : Fits 2 ((1, 0) ::ₘ {(1, 0)}) := fits_two le_rfl le_rfl
    have h1 := (h _ _ _ (hF.tail hne) hF).1 (H.whole 2 1 0 _ hne hF)
    rw [loss_cons, lowOf_zero] at h1
    linarith
  · intro hk
    have hx : ∀ {N ω x : ℝ} {m : Population ℝ}, Fits N ((ω, x) ::ₘ m) → lowOf ξ x ≤ k :=
      fun {N ω x m} hF => by
        have h1 : 0 ≤ x := (Multiset.forall_mem_cons.1 hF.profile.power_nonneg).1
        have h2 := (lowOf_le_iff hξ).2 h1
        rw [lowOf_zero] at h2
        exact h2.trans hk
    refine ⟨fun N ω x m hm hF => ?_, fun N a b x m ha hb hF => ?_⟩
    · have hω : 0 < ω := (Multiset.forall_mem_cons.1 hF.profile.weight_pos).1
      rw [h _ _ _ (hF.tail hm) hF, loss_cons]
      linarith [mul_nonneg hω.le (sub_nonneg.2 (hx hF))]
    · have hx0 : 0 ≤ x := (Multiset.forall_mem_cons.1 hF.profile.power_nonneg).1
      rw [h _ _ _ (hF.replace ha (le_add_of_nonneg_right hb.le) hx0) hF, loss_cons, loss_cons]
      linarith [mul_nonneg hb.le (sub_nonneg.2 (hx hF))]

end Births

end SafeAgents
