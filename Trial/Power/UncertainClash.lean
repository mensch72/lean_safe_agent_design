import Trial.Power.UncertainGoals

/-!
# Uncertain models: which demands go together

The demands of `UncertainModels.lean` and `UncertainGoals.lean` on everybody's power when it is
uncertain which of several models holds. Here, for at least two goals and any positive numbers `ζ`,
`ξ`, volumes and numbers of humans:

* `sameInEach_onlyChances_iff`: "if it is `x` whichever model holds, then it is `x`"
  (`AxiomSameInEach`) and "only the chances of the goals count" (`AxiomOnlyChances`) go together
  exactly if there is a single person and `ζ = 1`. In all other cases no version meets both.
* `eachPerson_onlyChances_iff`: "only the prospects of each person, taken alone, count"
  (`AxiomEachPersonPower`) and "only the chances of the goals count" go together exactly if `ζ = 1`.

The third pair, each model and each person, goes together for every `ζ` and leaves one version
(`eachModel_eachPerson_iff` in `UncertainModels.lean`).

The idea. With `ζ ≠ 1`: in the one model a person surely reaches the one goal, in the other model
the other goal. The power is the same in both; but the averaged chances are 1/2 and 1/2, and `2 ·
(1/2)^ζ ≠ 1`. With `ζ = 1` and two persons: in the one model one of them has a goal, in the other
model the other one, such that everybody's power is the same. In the average each has half a chance,
and lack of power is convex in the chance (`half_step`).
-/

namespace SafeAgents

open Finset WholeLow WholeAgg

namespace Uncertain

variable {H G : Type} [Fintype H] [Fintype G]

/-! ### Exponent 1: the count of the mean is the mean of the counts -/

/-- for `ζ = 1` the count is 1 plus the sum of the chances.

* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `v`: the volume of each goal (implicit); it does not matter for `ζ = 1`
* `c`: the chance of each goal

The result is the equation. -/
theorem chanceCount_one {v : G → ℝ} (c : G → ℝ) : chanceCount 1 v c = 1 + ∑ g, c g := by
  unfold chanceCount
  simp

omit [Fintype H] in
/-- for `ζ = 1` the count of the averaged chances is the average of the counts.

* `hp`: `IsLaw p`
* `H`: the persons (implicit)
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `p`: the probability of each model (implicit), with `hp`: a law
* `v`: the volume of each goal for each person
* `c`: the chances in each model
* `h`: the person

The result is the equation. -/
theorem chanceCount_one_mean {M : Type} [Fintype M] {p : M → ℝ} (hp : IsLaw p)
    (v : H → G → ℝ) (c : M → H → G → ℝ) (h : H) :
    chanceCount 1 (v h) (meanChance p c h) = ∑ m, p m * chanceCount 1 (v h) (c m h) := by
  simp only [chanceCount_one, mul_add, sum_add_distrib, mul_one, hp.2, meanChance, mul_sum]
  rw [sum_comm]

/-! ### Two persons -/

/-- **half a chance takes away more than half of the lack of power**, for `ζ = 1`: with `d(x) = 1 −
(1 + x)^(−ξ)`, `d(x)/2 < d(x/2)`.

* `hξ`, `hx`: `0 < ξ`; `0 < x`
* `ξ`: the exponent over the persons (implicit), with `hξ`: positive
* `x`: the chance (implicit), with `hx`: positive

The result is the strict inequality. -/
theorem half_step {ξ : ℝ} (hξ : 0 < ξ) {x : ℝ} (hx : 0 < x) :
    (1 - (1 + x) ^ (-ξ)) / 2 < 1 - (1 + x / 2) ^ (-ξ) := by
  have h1 : (1 + x / 2) ^ (-ξ) < (1 + x) ^ (-(ξ / 2)) := by
    have e : (1 + x / 2) ^ (-ξ) = ((1 + x / 2) ^ (2 : ℝ)) ^ (-(ξ / 2)) := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [e]
    refine Real.rpow_lt_rpow_of_neg (by positivity) ?_ (by linarith)
    rw [Real.rpow_two]
    nlinarith
  have h2 : (1 + x) ^ (-ξ) = (1 + x) ^ (-(ξ / 2)) * (1 + x) ^ (-(ξ / 2)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  nlinarith [sq_nonneg ((1 + x) ^ (-(ξ / 2)) - 1)]

/-- each small enough reduction of the lack of power belongs to a chance, for `ζ = 1`.

* `hr0`, `hr`: `0 < r`; `r ≤ 1 - 2 ^ (-ξ)`
* `ξ`: the exponent over the persons (implicit)
* `r`: the reduction (implicit), with `hr0`: positive; `hr`: at most the one for a sure goal

The result: there is a positive chance `x ≤ 1` with `1 − (1 + x)^(−ξ) = r`. -/
theorem solve_loss {ξ r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 - 2 ^ (-ξ)) :
    ∃ x, 0 < x ∧ x ≤ 1 ∧ 1 - (1 + x) ^ (-ξ) = r := by
  have hc : ContinuousOn (fun x : ℝ => 1 - (1 + x) ^ (-ξ)) (Set.Icc 0 1) :=
    continuousOn_const.sub ((continuousOn_const.add continuousOn_id).rpow_const fun x hx =>
      Or.inl (ne_of_gt (by have := hx.1; change 0 < 1 + x; linarith)))
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc zero_le_one hc
    (show r ∈ Set.Icc _ _ from ⟨by simpa using hr0.le, by norm_num; linarith⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 fun h0 => ?_, hx.2, e⟩
  rw [← h0] at e
  simp at e
  exact hr0.ne e

open Classical in
/-- **two persons, `ζ = 1`**: there are two cases with the same power of all, such that the averaged
chances give another power. In the one case one person has a goal, in the other case the other
person.

* `hξ`, `hw`, `hv`, `h12`: `0 < ξ`; `∀ (h : H), 0 < w h`; `∀ (h : H) (g : G), 0 < v h g`; `h₁ ≠ h₂`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `[Nonempty G]`: there is a goal
* `ξ`: the exponent over the persons (implicit), with `hξ`: positive
* `w`: the number of humans of each person (implicit), with `hw`: positive
* `v`: the volume of each goal for each person (implicit), with `hv`: positive
* `h₁`, `h₂`: the two persons (implicit), with `h12`: different

The result: there are such chances `c` and `c'`. -/
theorem two_persons [Nonempty G] {ξ : ℝ} (hξ : 0 < ξ) {w : H → ℝ} (hw : ∀ h, 0 < w h)
    {v : H → G → ℝ} (hv : ∀ h g, 0 < v h g) {h₁ h₂ : H} (h12 : h₁ ≠ h₂) :
    ∃ c c' : H → G → ℝ, AreChances c ∧ AreChances c' ∧
      chancePower 1 ξ w v c = chancePower 1 ξ w v c' ∧
      chancePower 1 ξ w v (fun h g => (c h g + c' h g) / 2) ≠ chancePower 1 ξ w v c := by
  obtain ⟨g₀⟩ := ‹Nonempty G›
  have W0 : 0 < ∑ h, w h := sum_pos (fun h _ => hw h) ⟨h₁, mem_univ _⟩
  have hw0 : ∀ h, 0 ≤ w h := fun h => (hw h).le
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → H → G → ℝ, F = fun x y h g =>
      if g = g₀ then (if h = h₁ then x else if h = h₂ then y else 0) else 0 := ⟨_, rfl⟩
  have ok : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → AreChances (F x y) := by
    intro x y hx hx' hy hy' h g
    rw [hF]
    dsimp only
    split_ifs <;> constructor <;> first | assumption | norm_num
  have low : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      lowOf ξ (chancePower 1 ξ w v (F x y)) =
        ∑ h, w h - w h₁ * (1 - (1 + x) ^ (-ξ)) - w h₂ * (1 - (1 + y) ^ (-ξ)) := by
    intro x y hx hx' hy hy'
    rw [lowOf_chancePower hξ.ne' hw0 W0 hv fun h g => (ok x y hx hx' hy hy' h g).1]
    have e : ∀ h, w h * chanceCount 1 (v h) (F x y h) ^ (-(ξ / 1)) =
        w h - (if h = h₁ then w h₁ * (1 - (1 + x) ^ (-ξ)) else 0) -
          if h = h₂ then w h₂ * (1 - (1 + y) ^ (-ξ)) else 0 := by
      intro h
      rw [chanceCount_one, hF, div_one]
      simp only [sum_ite_eq', mem_univ, ite_true]
      by_cases a1 : h = h₁
      · subst a1
        simp [h12]
        ring
      · by_cases a2 : h = h₂
        · subst a2
          simp [a1]
          ring
        · simp [a1, a2]
    rw [sum_congr rfl fun h _ => e h, sum_sub_distrib, sum_sub_distrib]
    simp
  obtain ⟨d, hd⟩ : ∃ d, d = min (w h₁) (w h₂) * (1 - 2 ^ (-ξ)) := ⟨_, rfl⟩
  have t1 : (2 : ℝ) ^ (-ξ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have d0 : 0 < d := by
    rw [hd]
    exact mul_pos (lt_min (hw _) (hw _)) (by linarith)
  have dle : ∀ k, min (w h₁) (w h₂) ≤ k → 0 < k → d / k ≤ 1 - 2 ^ (-ξ) := by
    intro k hk k0
    rw [div_le_iff₀ k0, hd, mul_comm]
    exact mul_le_mul_of_nonneg_left hk (by linarith)
  obtain ⟨x, x0, x1, hx⟩ := solve_loss (div_pos d0 (hw h₁)) (dle _ (min_le_left _ _) (hw _))
  obtain ⟨y, y0, y1, hy⟩ := solve_loss (div_pos d0 (hw h₂)) (dle _ (min_le_right _ _) (hw _))
  have z0 : (1 : ℝ) - (1 + 0) ^ (-ξ) = 0 := by simp
  have L1 := low x 0 x0.le x1 le_rfl zero_le_one
  have L2 := low 0 y le_rfl zero_le_one y0.le y1
  rw [hx, z0, mul_div_cancel₀ _ (hw h₁).ne', mul_zero, sub_zero] at L1
  rw [hy, z0, mul_div_cancel₀ _ (hw h₂).ne', mul_zero, sub_zero] at L2
  refine ⟨F x 0, F 0 y, ok _ _ x0.le x1 le_rfl zero_le_one, ok _ _ le_rfl zero_le_one y0.le y1,
    lowOf_inj hξ.ne' (L1.trans L2.symm), fun e => ?_⟩
  have hmid : (fun h g => (F x 0 h g + F 0 y h g) / 2) = F (x / 2) (y / 2) := by
    funext h g
    rw [hF]
    dsimp only
    split_ifs with a b c
    · ring
    · ring
    · ring
    · ring
  rw [hmid] at e
  have e2 := congrArg (lowOf ξ) e
  rw [L1, low (x / 2) (y / 2) (by linarith) (by linarith) (by linarith) (by linarith)] at e2
  have s1 := mul_lt_mul_of_pos_left (half_step hξ x0) (hw h₁)
  have s2 := mul_lt_mul_of_pos_left (half_step hξ y0) (hw h₂)
  rw [hx] at s1
  rw [hy] at s2
  have r1 : w h₁ * (d / w h₁ / 2) = d / 2 := by
    have := (hw h₁).ne'
    field_simp
  have r2 : w h₂ * (d / w h₂ / 2) = d / 2 := by
    have := (hw h₂).ne'
    field_simp
  linarith

/-! ### Which demands go together -/

/-- "chances first" gives the known metric if the chances are known, and reads only the averaged
chances.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `v`: the volume of each goal for each person

The result: the two properties. -/
theorem chancesFirst_known (ζ ξ : ℝ) (w : H → ℝ) (v : H → G → ℝ) :
    AxiomKnownChances ζ ξ w v (chancesFirst ζ ξ w v) ∧ AxiomOnlyChances (chancesFirst ζ ξ w v) :=
  (onlyChances_iff ζ ξ w v _).2 fun _ _ _ _ _ _ => rfl

/-- **"The same in each model" and "only the chances count" exclude each other, but for a single
person and `ζ = 1`.**

* `hζ`, `hξ`, `hw`, `hv`: `0 < ζ`; `0 < ξ`; `∀ (h : H), 0 < w h`; `∀ (h : H) (g : G), 0 < v h g`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `[Nonempty H]`: there is a person
* `[Nontrivial G]`: there are at least two goals
* `ζ`: the exponent of the count (implicit), with `hζ`: positive
* `ξ`: the exponent over the persons (implicit), with `hξ`: positive
* `w`: the number of humans of each person (implicit), with `hw`: positive
* `v`: the volume of each goal for each person (implicit), with `hv`: positive

The result is the equivalence: some version meets both demands if and only if there is at most one
person and `ζ = 1`. -/
theorem sameInEach_onlyChances_iff [Nonempty H] [Nontrivial G] {ζ ξ : ℝ} (hζ : 0 < ζ)
    (hξ : 0 < ξ) {w : H → ℝ} (hw : ∀ h, 0 < w h) {v : H → G → ℝ} (hv : ∀ h g, 0 < v h g) :
    (∃ U : ChanceUnderBelief H G, AxiomSameInEach ζ ξ w v U ∧ AxiomOnlyChances U) ↔
      Subsingleton H ∧ ζ = 1 := by
  have W0 : 0 < ∑ h, w h := sum_pos (fun h _ => hw h) univ_nonempty
  have hw0 : ∀ h, 0 ≤ w h := fun h => (hw h).le
  constructor
  · rintro ⟨U, hS, hC⟩
    have mid : ∀ c c' : H → G → ℝ, AreChances c → AreChances c' →
        chancePower ζ ξ w v c = chancePower ζ ξ w v c' →
        chancePower ζ ξ w v (fun h g => (c h g + c' h g) / 2) = chancePower ζ ξ w v c := by
      intro c c' h1 h2 e
      rw [← mid_of_demands hS.known hC h1 h2]
      refine hS Bool _ half_law _ (fun k => ?_) _ fun k => ?_
      · cases k
        · exact h2
        · exact h1
      · cases k
        · exact e.symm
        · rfl
    have z1 : ζ = 1 := exponent_one_of_mid hζ hξ hw hv fun c c' h1 h2 e =>
      mid c c' h1 h2 (by unfold chancePower; congr 1; funext h; rw [e h])
    refine ⟨⟨fun h₁ h₂ => ?_⟩, z1⟩
    by_contra h12
    subst z1
    obtain ⟨c, c', k1, k2, e, hne⟩ := two_persons hξ hw hv h12
    exact hne (mid c c' k1 k2 e)
  · rintro ⟨hs, rfl⟩
    refine ⟨chancesFirst 1 ξ w v, fun M _ p hp c hc x hx => ?_, (chancesFirst_known 1 ξ w v).2⟩
    have hne : Nonempty M := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      have := hp.2
      simp at this
    obtain ⟨m₀⟩ := hne
    have hN : ∀ m h, chanceCount 1 (v h) (c m h) = chanceCount 1 (v h) (c m₀ h) := by
      intro m h
      have e := congrArg (lowOf ξ) ((hx m).trans (hx m₀).symm)
      rw [lowOf_chancePower hξ.ne' hw0 W0 hv fun h g => (hc m h g).1,
        lowOf_chancePower hξ.ne' hw0 W0 hv fun h g => (hc m₀ h g).1,
        Fintype.sum_subsingleton _ h, Fintype.sum_subsingleton _ h] at e
      exact (Real.rpow_left_inj (chanceCount_pos (hv h) fun g => (hc m h g).1).le
        (chanceCount_pos (hv h) fun g => (hc m₀ h g).1).le
        (neg_ne_zero.2 (div_pos hξ one_pos).ne')).1 (mul_left_cancel₀ (hw h).ne' e)
    rw [← hx m₀]
    unfold chancesFirst chancePower
    congr 1
    funext h
    rw [chanceCount_one_mean hp, sum_congr rfl fun m _ => by rw [hN m h], ← sum_mul, hp.2, one_mul]

/-- **"Only the prospects of each person count" and "only the chances count" go together exactly if
`ζ = 1`**, for versions that give the known metric if the chances are known.

* `hζ`, `hξ`, `hw`, `hv`: `0 < ζ`; `0 < ξ`; `∀ (h : H), 0 < w h`; `∀ (h : H) (g : G), 0 < v h g`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `[Nonempty H]`: there is a person
* `[Nontrivial G]`: there are at least two goals
* `ζ`: the exponent of the count (implicit), with `hζ`: positive
* `ξ`: the exponent over the persons (implicit), with `hξ`: positive
* `w`: the number of humans of each person (implicit), with `hw`: positive
* `v`: the volume of each goal for each person (implicit), with `hv`: positive

The result is the equivalence. -/
theorem eachPerson_onlyChances_iff [Nonempty H] [Nontrivial G] {ζ ξ : ℝ} (hζ : 0 < ζ)
    (hξ : 0 < ξ) {w : H → ℝ} (hw : ∀ h, 0 < w h) {v : H → G → ℝ} (hv : ∀ h g, 0 < v h g) :
    (∃ U : ChanceUnderBelief H G, AxiomKnownChances ζ ξ w v U ∧ AxiomEachPersonPower ζ v U ∧
      AxiomOnlyChances U) ↔ ζ = 1 := by
  constructor
  · rintro ⟨U, hK, hP, hC⟩
    refine exponent_one_of_mid hζ hξ hw hv fun c c' h1 h2 e => ?_
    rw [← mid_of_demands hK hC h1 h2, ← hK Unit _ unit_law c h1]
    refine hP Bool Unit _ _ half_law unit_law _ _ (fun k => ?_) (fun _ => h1) fun h f => ?_
    · cases k
      · exact h2
      · exact h1
    · rw [Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false, ← e h, Finset.univ_unique, sum_singleton]
      ring
  · rintro rfl
    refine ⟨chancesFirst 1 ξ w v, (chancesFirst_known 1 ξ w v).1, ?_,
      (chancesFirst_known 1 ξ w v).2⟩
    intro M M' _ _ p p' hp hp' c c' hc hc' h
    unfold chancesFirst chancePower
    congr 1
    funext k
    rw [chanceCount_one_mean hp, chanceCount_one_mean hp']
    have e := h k fun x => (2 : ℝ) ^ ((1 : ℝ) * x)
    have s : ∀ {c : H → G → ℝ}, AreChances c → (2 : ℝ) ^ ((1 : ℝ) * levelI 1 (chanceCount 1 (v k)
        (c k))) = chanceCount 1 (v k) (c k) := fun hc =>
      two_rpow_levelI one_ne_zero (chanceCount_pos (hv k) fun g => (hc k g).1)
    have a1 : ∑ m, p m * (2 : ℝ) ^ ((1 : ℝ) * levelI 1 (chanceCount 1 (v k) (c m k))) =
        ∑ m, p m * chanceCount 1 (v k) (c m k) := sum_congr rfl fun m _ => by rw [s (hc m)]
    have a2 : ∑ m, p' m * (2 : ℝ) ^ ((1 : ℝ) * levelI 1 (chanceCount 1 (v k) (c' m k))) =
        ∑ m, p' m * chanceCount 1 (v k) (c' m k) := sum_congr rfl fun m _ => by rw [s (hc' m)]
    rw [(a1.symm.trans e).trans a2]

end Uncertain

end SafeAgents
