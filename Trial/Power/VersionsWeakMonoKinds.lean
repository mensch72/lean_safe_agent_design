import Trial.Power.VersionsWeakMonoRule

/-!
# The kinds of long-term power that are left if more is only never worse

Long-term power goes back over one move of a process by a rule. This file lists the rules that are
left if the axiom "more power now or later gives more" is weakened to "gives no less".

**Results.**
* Moves without duration (`weakChance_iff`): the possible ends are summed up by an exponential
  mean of either sign, the plain mean, the worst end or the best end, and by nothing else. Each of
  them occurs, also together with (L6), no compensation over time.
* Moves with duration, worst end or best end (`lowAxiomsWeak_of_ends`): every effect of time that
  meets `IsPull` is possible. So the axioms leave the effect of time open there.
* An example (`pullBy`): the later value moves towards the present power, by at most `k` per unit
  of time. It meets (L6), too (`pullBy_noComp`), and with a mean of any kind it breaks the axioms
  (`not_lowAxiomsWeak_pullBy`).
-/

namespace SafeAgents

namespace WholeLow

open Set

variable {D : Type} [AddCommMonoid D] [PartialOrder D]

/-! ### Moves without duration -/

/-- time without effect.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations

The result is that it is an effect of time in the sense of `IsPull`. -/
theorem isPull_none : IsPull fun (_ : D) (u : ℝ) => u where
  zero _ := rfl
  add _ _ _ _ _ := rfl
  mono _ _ := monotone_id
  slow _ _ x y _ := by simp
  rest _ _ := rfl

/-- **(L6) in terms of the effect of time**: no present power makes up for what comes later if and
only if some wait lifts every distance by at most some bound.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule (implicit)
* `m`: the way to sum up chance (implicit)
* `hm`: it is a weak certainty equivalent
* `g`: the effect of time (implicit)
* `hR`: the rule is that of `m` and `g`

The result is the equivalence. -/
theorem noComp_iff_pull {R : MoveRule D} {m : Meas ℝ ℝ → ℝ} (hm : IsWeakEquiv m)
    {g : D → ℝ → ℝ} (hR : ∀ p lam, IsMoveLaw lam → R p lam = pullRule m g p lam) :
    AxiomNoComp R ↔ ∃ d : D, 0 < d ∧ ∃ B : ℝ, ∀ u, g d u ≤ u + B := by
  have sure : ∀ (p : ℝ) (d : D) (x : ℝ), 0 ≤ d → valueSure R p d x = p + g d (x - p) :=
    fun p d x hd => (hR p _ (isMoveLaw_pure hd x)).trans (valueSure_pullRule hm g p d x)
  constructor
  · rintro ⟨d, hd, x, B, h⟩
    refine ⟨d, hd, B - x, fun u => ?_⟩
    have := h (x - u)
    rw [sure _ d x hd.le, sub_sub_cancel] at this
    linarith
  · rintro ⟨d, hd, B, h⟩
    refine ⟨d, hd, 0, B, fun p => ?_⟩
    have := h (0 - p)
    rw [sure p d 0 hd.le]
    linarith

/-- **Moves without duration if more is only never worse**: a function of the law of the later value
is the value of moves without duration under some rule with the weak axioms and (L6) if and only if
it is an exponential mean or the plain mean, the worst end, or the best end.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `hD`: some duration is positive
* `m`: the function

The result is the equivalence. -/
theorem weakChance_iff [IsOrderedAddMonoid D] (hD : ∃ d : D, 0 < d) (m : Meas ℝ ℝ → ℝ) :
    (∃ R : MoveRule D, LowAxiomsWeak R ∧ AxiomNoComp R ∧
      ∀ p μ, Meas.IsProb μ → valueChance R p μ = m μ) ↔
    (∃ lam : ℝ, ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → m ℓ = certEquiv lam ℓ) ∨
    (∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsLeast {x | x ∈ ℓ.support} (m ℓ)) ∨
    ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsGreatest {x | x ∈ ℓ.support} (m ℓ) := by
  rw [← isWeakEquiv_iff]
  constructor
  · rintro ⟨R, hR, -, e⟩
    have h := hR.isWeakEquiv 0
    refine ⟨fun x => ?_, fun ρ hρ x y hxy α hα => ?_, fun ℓ₁ ℓ₂ ρ h₁ h₂ hρ α hα e' => ?_,
      fun ℓ hℓ t => ?_⟩
    · rw [← e 0 _ (Meas.isProb_pure x), h.sure]
    · have hI : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
      rw [← e 0 _ (isProb_mixture (Meas.isProb_pure x) hρ hI),
        ← e 0 _ (isProb_mixture (Meas.isProb_pure y) hρ hI)]
      exact h.mono ρ hρ x y hxy α hα
    · have hI : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
      rw [← e 0 _ (isProb_mixture h₁ hρ hI), ← e 0 _ (isProb_mixture h₂ hρ hI)]
      refine h.subst ℓ₁ ℓ₂ ρ h₁ h₂ hρ α hα ?_
      rwa [e 0 _ h₁, e 0 _ h₂]
    · rw [← e 0 _ hℓ, ← e 0 _ (hℓ.map _), h.shift ℓ hℓ t]
  · intro hm
    have hR : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam →
        pullRule m (fun _ u => u) p lam = pullRule m (fun _ u => u) p lam := fun _ _ _ => rfl
    have hk : KeepsPull m fun (_ : D) (u : ℝ) => u := fun _ _ ℓ _ => by
      rw [show Meas.map (fun u : ℝ => u) ℓ = ℓ from Finsupp.mapDomain_id]
    refine ⟨pullRule m fun _ u => u, lowAxiomsWeak_of_pull hm isPull_none hk hR,
      (noComp_iff_pull hm hR).2 ?_, fun p μ _ => ?_⟩
    · obtain ⟨d, hd⟩ := hD
      exact ⟨d, hd, 0, fun u => (add_zero u).ge⟩
    · rw [valueChance, pullRule, afterWait, Meas.map_map]
      simp only [Function.comp_def, add_sub_cancel]
      exact congrArg m Finsupp.mapDomain_id

/-! ### Moves with duration: the worst end and the best end -/

/-- the possible values after an effect that does not change the order.

* `f`: the effect (implicit)
* `ℓ`: the law (implicit)
* `hℓ`: it is a probability

The result is that they are the images of the possible values. -/
theorem support_image (f : ℝ → ℝ) {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) :
    {a | a ∈ (ℓ.map f).support} = f '' {a | a ∈ ℓ.support} := by
  refine isProb_induction (P := fun ℓ => {a | a ∈ (ℓ.map f).support} = f '' {a | a ∈ ℓ.support})
    (fun x => ?_) (fun x ρ q hq hρ ih => ?_) ℓ hℓ
  · rw [map_pure, support_sure, support_sure, image_singleton]
  · rw [map_mixture, map_pure, support_mixture (Meas.isProb_pure _) (hρ.map f) hq,
      support_mixture (Meas.isProb_pure x) hρ hq, image_union, ih, support_sure, support_sure,
      image_singleton]

/-- **The worst end and the best end leave the effect of time open**: they may be exchanged with
each increasing function, so each effect of time gives a rule that meets the weak axioms.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `m`: the way to sum up chance (implicit)
* `hm`: it is the worst end, or it is the best end
* `g`: the effect of time (implicit)
* `hg`: it meets `IsPull`

The result is `LowAxiomsWeak (pullRule m g)`. -/
theorem lowAxiomsWeak_of_ends [IsOrderedAddMonoid D] {m : Meas ℝ ℝ → ℝ}
    (hm : (∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsLeast {x | x ∈ ℓ.support} (m ℓ)) ∨
      ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsGreatest {x | x ∈ ℓ.support} (m ℓ))
    {g : D → ℝ → ℝ} (hg : IsPull g) : LowAxiomsWeak (pullRule m g) := by
  refine lowAxiomsWeak_of_pull ((isWeakEquiv_iff m).2 (Or.inr hm)) hg (fun d hd ℓ hℓ => ?_)
    fun _ _ _ => rfl
  rcases hm with h | h
  · have := h _ (hℓ.map (g d))
    rw [support_image _ hℓ] at this
    exact this.unique ((hg.mono d hd).map_isLeast (h ℓ hℓ))
  · have := h _ (hℓ.map (g d))
    rw [support_image _ hℓ] at this
    exact this.unique ((hg.mono d hd).map_isGreatest (h ℓ hℓ))

/-! ### An example: a pull of bounded speed -/

/-- **A pull of bounded speed**: during a wait the later value moves towards the present power, by
at most `k` per unit of time.

* `k`: the speed
* `d`: the wait
* `u`: the distance between the later value and the present power

The result is the distance that is left. -/
noncomputable def pullBy (k d u : ℝ) : ℝ := max (u - k * d) (min (u + k * d) 0)

/-- the pull of bounded speed is an effect of time.

* `k`: the speed (implicit)
* `hk`: it is not negative

The result is `IsPull (pullBy k)`. -/
theorem isPull_pullBy {k : ℝ} (hk : 0 ≤ k) : IsPull (pullBy k) where
  zero u := by
    rw [pullBy, mul_zero, sub_zero, add_zero]
    exact max_eq_left (min_le_left _ _)
  add d d' hd hd' u := by
    have h1 := mul_nonneg hk hd
    have h2 := mul_nonneg hk hd'
    simp only [pullBy, mul_add]
    grind
  mono d _ x y hxy := max_le_max (by linarith) (min_le_min_right 0 (by linarith))
  slow d hd x y hxy := by
    have h1 := mul_nonneg hk hd
    simp only [pullBy]
    grind
  rest d hd := by
    have h1 := mul_nonneg hk hd
    simp only [pullBy]
    grind

/-- with the pull of bounded speed no present power makes up for what comes later: (L6).

* `k`: the speed (implicit)
* `hk`: it is not negative
* `m`: the way to sum up chance (implicit)
* `hm`: it is a weak certainty equivalent

The result is `AxiomNoComp (pullRule m (pullBy k))`. -/
theorem pullBy_noComp {k : ℝ} (hk : 0 ≤ k) {m : Meas ℝ ℝ → ℝ} (hm : IsWeakEquiv m) :
    AxiomNoComp (pullRule m (pullBy k)) := by
  refine (noComp_iff_pull (g := pullBy k) hm fun _ _ _ => rfl).2 ⟨1, one_pos, k, fun u => ?_⟩
  simp only [pullBy, mul_one]
  exact max_le (by linarith) (min_le_left _ _)

/-- **A mean of any kind may not be exchanged with the pull of bounded speed**: this fails for a
coin on the distance 0 and a distance a little above the pull.

* `k`: the speed (implicit)
* `hk`: it is positive
* `lam`: the parameter of the mean

The result is that failure. -/
theorem not_keepsPull_pullBy {k : ℝ} (hk : 0 < k) (lam : ℝ) :
    ¬ KeepsPull (certEquiv lam) (pullBy k) := by
  intro h
  have hd : 0 ≤ 1 / k := (one_div_pos.2 hk).le
  have hd1 : k * (1 / k) = 1 := mul_one_div_cancel hk.ne'
  have hw := (certEquiv_isCertEquiv lam).weak
  have half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the value of the coin on 0 and `u`
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, ∀ u, c u = twoEndsOf (certEquiv lam) (1 / 2) u := ⟨_, fun _ => rfl⟩
  have mono : StrictMono c := fun x y hxy => by
    rw [hc, hc]
    exact (certEquiv_isCertEquiv lam).mono _ (Meas.isProb_pure 0) x y hxy _ half
  have key : ∀ u, c (pullBy k (1 / k) u) = pullBy k (1 / k) (c u) := fun u => by
    have e := h (1 / k) hd _ (isProb_twoEnds half u 0)
    rw [map_mixture, map_pure, map_pure, (isPull_pullBy hk.le).rest _ hd] at e
    rw [hc, hc]
    exact e
  have h0 : c 0 = 0 := by rw [hc]; exact hw.twoEnds.zero _ half
  have pull1 : ∀ u, 0 ≤ u → u ≤ 1 → pullBy k (1 / k) u = 0 := fun u h1 h2 => by
    simp only [pullBy, hd1]
    grind
  have pull2 : ∀ u, 1 ≤ u → pullBy k (1 / k) u = u - 1 := fun u h1 => by
    simp only [pullBy, hd1]
    grind
  have turn : ∀ u, c u = u + c (-u) := fun u => by
    have e := hw.twoEnds.turn _ half u
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at e
    rw [hc, hc, ← e]
  -- a distance above 1 whose coin is still pulled to 0
  have h1 : c 1 < 1 := by linarith [turn 1, mono (by norm_num : (-1 : ℝ) < 0)]
  have h2 : c (2 - c 1) ≤ 1 := by
    linarith [turn 1, turn (2 - c 1), mono (by linarith : -(2 - c 1) < -1)]
  have h3 : 0 ≤ c (2 - c 1) := h0 ▸ mono.monotone (by linarith)
  have e := key (2 - c 1)
  rw [pull1 _ h3 h2, pull2 _ (by linarith), ← h0] at e
  linarith [mono.injective e]

/-- a rule of this form with the weak axioms lets chance and time be exchanged.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `m`: the way to sum up chance (implicit)
* `hm`: it is a weak certainty equivalent
* `g`: the effect of time (implicit)
* `hg`: a wait of length 0 has no effect
* `h`: the rule of `m` and `g` meets the weak axioms

The result is `KeepsPull m g`. -/
theorem keepsPull_of_rule {m : Meas ℝ ℝ → ℝ} (hm : IsWeakEquiv m) {g : D → ℝ → ℝ}
    (hg : ∀ u, g 0 u = u) (h : LowAxiomsWeak (pullRule m g)) : KeepsPull m g := by
  intro d hd ℓ hℓ
  have e := h.cut.chanceAfter 0 d ℓ hd hℓ
  have e1 : valueChance (pullRule m g) 0 ℓ = m ℓ := by
    rw [valueChance, pullRule, afterWait, Meas.map_map]
    simp only [Function.comp_def, hg, sub_zero, zero_add]
    exact congrArg m Finsupp.mapDomain_id
  rw [valueSure_pullRule hm, e1, pullRule, afterWait, Meas.map_map] at e
  simpa only [Function.comp_def, sub_zero, zero_add] using e

/-- **With a mean of any kind the pull of bounded speed breaks the axioms.**

* `k`: the speed (implicit)
* `hk`: it is positive
* `lam`: the parameter of the mean

The result is that the rule does not meet the weak axioms. -/
theorem not_lowAxiomsWeak_pullBy {k : ℝ} (hk : 0 < k) (lam : ℝ) :
    ¬ LowAxiomsWeak (pullRule (certEquiv lam) (pullBy k)) := fun h =>
  not_keepsPull_pullBy hk lam
    (keepsPull_of_rule (certEquiv_isCertEquiv lam).weak (isPull_pullBy hk.le).zero h)

end WholeLow

end SafeAgents
