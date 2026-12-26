import Trial.Power.BirthsMomentTable

/-!
# Trial: births and deaths at one moment, the tables of the four versions

For `ξ > 0`, and levels `c ≥ 0`, `z ≥ 0`; `b` is the level that an axiom names:

| Axiom | total | mean | critical level `c` | all, others at `z` |
|---|---|---|---|---|
| split, a player for `a + b` humans | holds | holds | holds | holds |
| more power of one player is more | holds | holds | holds | holds |
| common shift, (P3) for comparisons | holds | holds | fails | fails |
| existence independence | holds | fails | holds | holds |
| a constant critical level | fails | fails | holds, `c` | holds, `z` |
| mere addition | fails | fails | holds | holds |
| no repugnant conclusion above `b ≥ 0` | holds | holds | iff `b < c` | iff `b < z` |
| no sadistic conclusion for `b > 0` | fails | fails | iff `b = c` | iff `b = z` |
| neutral births | fails | fails | fails | fails |
| no gain from a death | fails | fails | iff `c = 0` | iff `z = 0` |
| no gain from a replacement | fails | fails | fails | fails |
| the empty population is not the best | fails | (*) | holds | holds |

(*) The mean gives no value to the empty population. The axiom holds for every real value that is
given to it, and fails for `⊤` (`mean_emptyNotBest_iff`).

The columns are `versions_split` with **`total_verdicts`**, **`level_verdicts`**,
**`all_verdicts`**, and **`mean_verdicts`** of `BirthsMomentMean.lean`.

**Which axioms of the list (P1) to (P5) of `WholeAggRule.lean` hold.** On all populations with
somebody alive, of any size, the list as a whole holds exactly for the total: that is
`WholeAgg.aggAxioms_iff`, whose profiles may have any size. The mean breaks (P2), separability,
alone (`mean_aggAxioms`). The critical level breaks (P3) and (P5) and meets the rest
(`level_aggAxioms`). "All" breaks (P3), and (P5) if more than one human is counted
(`all_not_ratio`, `all_lt_unit`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Filter Topology

namespace Births

variable {ξ : ℝ} {Φ : Version}

/-- **All four versions meet "split"**: a player for `a + b` humans counts as two players for `a`
and `b` humans with the same power. So by `axiomHumans_iff_split` they depend only on how many
humans have which power.

* `ξ`: the exponent
* `c`: the critical level, and the power of those who do not live
* `N`: the number of all humans
* `a`, `b`, `x`: the numbers of humans of the two players, and their power
* `m`: the others

The result is the conjunction of the four equations. -/
theorem versions_split (ξ c N a b x : ℝ) (m : Population ℝ) :
    vTotal ξ N ((a + b, x) ::ₘ m) = vTotal ξ N ((a, x) ::ₘ (b, x) ::ₘ m) ∧
    vMean ξ N ((a + b, x) ::ₘ m) = vMean ξ N ((a, x) ::ₘ (b, x) ::ₘ m) ∧
    vLevel ξ c N ((a + b, x) ::ₘ m) = vLevel ξ c N ((a, x) ::ₘ (b, x) ::ₘ m) ∧
    vAll ξ c N ((a + b, x) ::ₘ m) = vAll ξ c N ((a, x) ::ₘ (b, x) ::ₘ m) := by
  have hl : aggLow ξ ((a + b, x) ::ₘ m) = aggLow ξ ((a, x) ::ₘ (b, x) ::ₘ m) := by
    rw [aggLow_cons, aggLow_cons, aggLow_cons]
    ring
  have hs : size ((a + b, x) ::ₘ m) = size ((a, x) ::ₘ (b, x) ::ₘ m) := by
    rw [size_cons, size_cons, size_cons, add_assoc]
  refine ⟨congrArg (levelL ξ) hl, ?_, ?_, ?_⟩
  · show levelL ξ _ + 1 / ξ * Real.logb 2 _ = levelL ξ _ + 1 / ξ * Real.logb 2 _
    rw [hl, hs]
  · show -loss ξ (lowOf ξ c) _ = -loss ξ (lowOf ξ c) _
    rw [loss_cons, loss_cons, loss_cons]
    ring
  · show levelL ξ (aggLow ξ _) = levelL ξ (aggLow ξ _)
    rw [aggLow_cons ξ _ ((a + b, x) ::ₘ m), aggLow_cons ξ _ ((a, x) ::ₘ (b, x) ::ₘ m), hl, hs]

/-! ### The total -/

/-- where the value of the empty population is `⊤`, no population is above it.

* `Φ`: the version

The result is that the axiom fails. -/
theorem not_emptyNotBest_top (Φ : Version) : ¬ AxiomEmptyNotBest (fun _ => ⊤) Φ := fun h => by
  obtain ⟨m, -, hlt⟩ := h 1 one_pos
  exact not_top_lt hlt

/-- **The total grows without bound as the last humans disappear**, whatever power they have. So the
value of the empty population that continues the formula is `−(1/ξ) log₂ 0 = ⊤`.

* `ξ`: the exponent (implicit)
* `hξ`: the exponent is positive
* `N`, `x`: the number of all humans, and the power of those who live

The result is that limit, as the number `ω` of the living falls to 0. -/
theorem tendsto_total (hξ : 0 < ξ) (N x : ℝ) :
    Tendsto (fun ω => vTotal ξ N {(ω, x)}) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun ω => -(1 / ξ) * Real.logb 2 ω + x) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atBot_of_neg
      (neg_neg_of_pos (one_div_pos.2 hξ))
      (Real.tendsto_log_nhdsGT_zero.atBot_div_const (Real.log_pos one_lt_two)))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  show _ = levelL ξ (aggLow ξ {(ω, x)})
  rw [aggLow_singleton, levelL_mul ξ hω (lowOf_pos ξ x), levelL_lowOf hξ.ne']
  rfl

/-- **Under the total, every further human lowers the value, whatever power this human has.** Read
the other way: every death raises it, as long as somebody else is left.

* `ξ`, `hξ`: the exponent, which is positive (implicit, explicit)
* `N`, `m`: the number of all humans, and the other players (implicit)
* `ω`, `x`: the further player's number of humans and power (implicit)
* `h`: the population with this player is admissible
* `hm`: there are other players

The result is that strict inequality. -/
theorem total_cons_lt (hξ : 0 < ξ) {N ω x : ℝ} {m : Population ℝ} (h : Fits N ((ω, x) ::ₘ m))
    (hm : m ≠ 0) : vTotal ξ N ((ω, x) ::ₘ m) < vTotal ξ N m := by
  rw [(total_ranksBy hξ).lt_iff h (h.tail hm), loss_cons, sub_zero]
  exact lt_add_of_pos_left _
    (mul_pos (h.profile.weight_pos _ (Multiset.mem_cons_self _ _)) (lowOf_pos ξ x))

/-- **The table of the total.**

* `ξ`: the exponent (implicit)
* `hξ`: the exponent is positive

The result is the conjunction of the verdicts, in the order of the table above. -/
theorem total_verdicts (hξ : 0 < ξ) :
    AxiomMorePower (vTotal ξ) ∧ AxiomCommonShift (vTotal ξ) ∧ AxiomExistence (vTotal ξ) ∧
    ¬ AxiomLevel (vTotal ξ) ∧ ¬ AxiomAddition (vTotal ξ) ∧
    (∀ b, 0 ≤ b → AxiomNoRepugnant b (vTotal ξ)) ∧
    (∀ b, 0 < b → ¬ AxiomNoSadistic b (vTotal ξ)) ∧ ¬ AxiomNeutralBirths (vTotal ξ) ∧
    ¬ AxiomNoGainDeath (vTotal ξ) ∧ ¬ AxiomNoGainReplace (vTotal ξ) ∧
    ¬ AxiomEmptyNotBest (fun _ => ⊤) (vTotal ξ) := by
  have h := total_ranksBy hξ
  have h1 := h.morePower hξ
  have h2 : AxiomCommonShift (vTotal ξ) := commonShift_of_ratio fun N t m ht hm =>
    aggOf_ratio hξ.ne' t m ht hm.profile
  exact ⟨h1, h2, h.existence, not_level h1 h2, h.not_addition,
    fun b hb => (h.noRepugnant_iff hξ le_rfl hb).2 (lowOf_pos ξ b),
    fun b hb H => (lowOf_pos ξ b).ne ((h.noSadistic_iff hξ le_rfl zero_le_one hb).1 H),
    not_neutralBirths h1, fun H => h.not_addition H.addition, not_noGainReplace h1,
    not_emptyNotBest_top _⟩

/-! ### The critical level, and "all" -/

/-- **The table of a version with the critical level `c`**, for the levels `b` of the axioms.

* `c`: the level
* `Φ`: the version, defined for the empty population, too

The result is a proposition, the conjunction of the verdicts. -/
structure LevelTable (c : ℝ) (Φ : Version) : Prop where
  /-- more power of one player is more -/
  morePower : AxiomMorePower Φ
  /-- a common shift changes some comparison -/
  not_commonShift : ¬ AxiomCommonShift Φ
  /-- a further population changes no comparison -/
  existence : AxiomExistence Φ
  /-- the constant critical level is `c` -/
  level : IsLevel c Φ
  /-- births with enough power do not lower the value -/
  addition : AxiomAddition Φ
  /-- no repugnant conclusion above `b`, exactly for `b < c` -/
  noRepugnant : ∀ b, 0 ≤ b → (AxiomNoRepugnant b Φ ↔ b < c)
  /-- no sadistic conclusion for `b`, exactly for `b = c` -/
  noSadistic : ∀ b, 0 < b → (AxiomNoSadistic b Φ ↔ b = c)
  /-- births are not neutral -/
  not_neutral : ¬ AxiomNeutralBirths Φ
  /-- no gain from a death, exactly for `c = 0` -/
  noGainDeath : AxiomNoGainDeath Φ ↔ c = 0
  /-- some replacement raises the value -/
  not_replace : ¬ AxiomNoGainReplace Φ
  /-- some population is above the empty one -/
  empty : AxiomEmptyNotBest (fun N => (Φ N 0 : WithTop ℝ)) Φ

/-- the table for every version that ranks by the critical level `c`.

* `ξ`: the exponent (implicit)
* `Φ`: an element of `Births.Version`
* `hξ`: the exponent is positive
* `c`: the level (implicit)
* `hc`: it is at least 0
* `h`: the version ranks by it
* `he`: some population is above the empty one

The result is `LevelTable c Φ`. -/
theorem RanksBy.table (hξ : 0 < ξ) {c : ℝ} (hc : 0 ≤ c) (h : RanksBy ξ (lowOf ξ c) Φ)
    (he : AxiomEmptyNotBest (fun N => (Φ N 0 : WithTop ℝ)) Φ) : LevelTable c Φ := by
  have h1 := h.morePower hξ
  have h0 := (lowOf_pos ξ c).le
  have hk1 : lowOf ξ c ≤ 1 := by
    rw [← lowOf_zero ξ]
    exact (lowOf_le_iff hξ).2 hc
  refine ⟨h1, fun H => not_level h1 H ⟨c, hc, h.isLevel⟩, h.existence, h.isLevel, h.addition hξ,
    fun b hb => (h.noRepugnant_iff hξ h0 hb).trans (lowOf_lt_iff hξ), fun b hb => ?_,
    not_neutralBirths h1, ?_, not_noGainReplace h1, he⟩
  · rw [h.noSadistic_iff hξ h0 hk1 hb]
    exact ⟨fun e => (lowOf_inj hξ.ne' e).symm, fun e => by rw [e]⟩
  · rw [h.noGainDeath_iff hξ, ← lowOf_zero ξ, lowOf_le_iff hξ]
    exact ⟨fun e => le_antisymm e hc, fun e => e.le⟩

/-- **The table of the critical level `c`.**

* `ξ`: the exponent (implicit)
* `hξ`: the exponent is positive
* `c`: the level (implicit)
* `hc`: it is at least 0

The result is `LevelTable c (vLevel ξ c)`. -/
theorem level_verdicts (hξ : 0 < ξ) {c : ℝ} (hc : 0 ≤ c) : LevelTable c (vLevel ξ c) :=
  (level_ranksBy ξ c).table hξ hc fun N hN =>
    ⟨{(N, c + 1)}, fits_one hN (by linarith) le_rfl, WithTop.coe_lt_coe.2 (by
      show -loss ξ (lowOf ξ c) 0 < -loss ξ (lowOf ξ c) {(N, c + 1)}
      have e : loss ξ (lowOf ξ c) 0 = 0 := by simp [loss]
      rw [e, loss_one]
      linarith [mul_pos hN (sub_pos.2 ((lowOf_lt_iff hξ).2 (lt_add_one c)))])⟩

/-- **The table of "all"**, with the dead and the unborn at the power `z`: it is the table of the
critical level `z`.

* `ξ`: the exponent (implicit)
* `hξ`: the exponent is positive
* `z`: the power of a human who does not live (implicit)
* `hz`: it is at least 0

The result is `LevelTable z (vAll ξ z)`. -/
theorem all_verdicts (hξ : 0 < ξ) {z : ℝ} (hz : 0 ≤ z) : LevelTable z (vAll ξ z) :=
  (all_ranksBy hξ z).table hξ hz fun N hN =>
    ⟨{(N, z + 1)}, fits_one hN (by linarith) le_rfl, WithTop.coe_lt_coe.2 (by
      have e : loss ξ (lowOf ξ z) 0 = 0 := by simp [loss]
      have h1 := mul_pos hN (sub_pos.2 ((lowOf_lt_iff hξ).2 (lt_add_one z)))
      have h2 := mul_pos hN (lowOf_pos ξ (z + 1))
      show levelL ξ (aggLow ξ _) < levelL ξ (aggLow ξ _)
      rw [aggLow_all, aggLow_all, e, loss_one, ← not_le,
        levelL_le_iff hξ (by linarith) (by linarith [mul_pos hN (lowOf_pos ξ z)]), not_le]
      linarith)⟩

/-- **The critical level and the list (P1) to (P5)**: it breaks (P3) and (P5) and meets the others.

* `ξ`: the exponent (implicit)
* `hξ`: the exponent is positive
* `c`: the level (implicit)
* `hc`: it is at least 0
* `N`: the number of all humans

The result is the conjunction. -/
theorem level_aggAxioms (hξ : 0 < ξ) {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : AxiomSplit (vLevel ξ c N) ∧
    AxiomSeparable (vLevel ξ c N) ∧ ¬ AxiomRatio (vLevel ξ c N) ∧
    WholeAgg.AxiomNoComp (vLevel ξ c N) ∧ ¬ AxiomUnit (vLevel ξ c N) := by
  refine ⟨fun a b x m _ => (versions_split ξ c N a b x m).2.2.1, fun q m m' _ _ _ _ => ?_,
    fun h => (level_verdicts hξ hc).not_commonShift (commonShift_of_ratio fun _ t m ht hm =>
      h t m ht hm.profile), ⟨1, 2 * lowOf ξ c, {(1, 0)}, one_pos,
      isProfile_singleton one_pos le_rfl, fun x _ => ?_⟩, fun h => ?_⟩
  · obtain ⟨ω, x⟩ := q
    show -loss ξ (lowOf ξ c) _ ≤ -loss ξ (lowOf ξ c) _ ↔ -loss ξ (lowOf ξ c) _ ≤ -loss ξ _ _
    rw [loss_cons, loss_cons, neg_le_neg_iff, neg_le_neg_iff, add_le_add_iff_left]
  · show -loss ξ (lowOf ξ c) _ ≤ _
    rw [loss_cons, loss_one]
    linarith [lowOf_pos ξ x, lowOf_pos ξ 0]
  · have h1 : -loss ξ (lowOf ξ c) {(1, 2)} = 2 := h 2 zero_le_two
    have h2 := (lowOf_le_iff hξ).2 hc
    rw [loss_one] at h1
    rw [lowOf_zero] at h2
    linarith [lowOf_pos ξ 2]

/-- "All" breaks (P3), also on the populations that fit.

* `ξ`: the exponent (implicit)
* `hξ`: the exponent is positive
* `z`: the power of a human who does not live (implicit)
* `hz`: it is at least 0

The result is that raising the powers of the living does not always raise the value as much. -/
theorem all_not_ratio (hξ : 0 < ξ) {z : ℝ} (hz : 0 ≤ z) : ¬ ∀ (N t : ℝ) (m : Population ℝ),
    0 ≤ t → Fits N m → vAll ξ z N (raise t m) = vAll ξ z N m + t :=
  fun h => (all_verdicts hξ hz).not_commonShift (commonShift_of_ratio h)

/-- "All" breaks (P5) if more than one human is counted: one living human with the power `z` does
not have this power as the value.

* `ξ`: the exponent (implicit)
* `hξ`: the exponent is positive
* `z`, `N`: the power of a human who does not live, and the number of all humans (implicit)
* `hN`: more than one human is counted

The result is `vAll ξ z N {(1, z)} < z`. -/
theorem all_lt_unit (hξ : 0 < ξ) {z N : ℝ} (hN : 1 < N) : vAll ξ z N {(1, z)} < z := by
  have h1 := lowOf_pos ξ z
  have h2 : 0 < N * lowOf ξ z := mul_pos (one_pos.trans hN) h1
  show levelL ξ (aggLow ξ _) < z
  rw [aggLow_all, loss_one, sub_self, mul_zero, add_zero, ← not_le]
  intro h
  rw [← levelL_lowOf hξ.ne' z, levelL_le_iff hξ (lowOf_pos ξ _) (by
    rw [levelL_lowOf hξ.ne']; exact h2), levelL_lowOf hξ.ne'] at h
  nlinarith

end Births

end SafeAgents
