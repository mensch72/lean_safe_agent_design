import Trial.Rules.VersionsEndlessThree

/-!
# Policy-dependent harm where a situation recurs

The room in `EndlessExample` has three consistent policies. Here away is harmful and the
finite-cut value at home is initially zero. If `q` is the chance of staying, the chance of harm
after `n` further moves is `1 - q^n`. Its limit is the policy-dependent value used below.
The contribution of an action is its harm after the action less the least harm after an action,
as in `HierProposal.harmGiven`.
-/

namespace SafeAgents.OpenHier.EndlessHarm

open Hierarchy Constrained EndlessRoom Filter Topology
open SafeAgents.OpenHier.EndlessThree
open SafeAgents.HierProposal

/-- A policy that stays with chance `q` in every situation. -/
def constantPolicy (q : ℝ) : Sit Unit Room → Bool → ℝ :=
  fun _ a => if a then q else 1 - q

/-- The chance of eventual harm after `n` moves, with no harm assumed at the cut. -/
def cutHarm (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => q * cutHarm q n + (1 - q)

/-- The finite-cut harm equation has the explicit solution `1 - q^n`. -/
theorem cutHarm_eq (q : ℝ) (n : ℕ) : cutHarm q n = 1 - q ^ n := by
  induction n with
  | zero => simp [cutHarm]
  | succ n ih => rw [cutHarm, ih, pow_succ]; ring

/-- The harm value selected by taking the limit of the finite cuts. -/
noncomputable def limitHarm (q : ℝ) : ℝ := by
  classical
  exact if q = 1 then 0 else 1

/-- The finite cuts select no harm under always-stay, and certain harm under every other
staying chance in `[0,1]`. -/
theorem tendsto_cutHarm {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Tendsto (cutHarm q) atTop (𝓝 (limitHarm q)) := by
  by_cases hq : q = 1
  · subst q
    have hfun : cutHarm 1 = fun _ => 0 := by
      funext n
      simp [cutHarm_eq]
    rw [hfun, show limitHarm 1 = 0 by simp [limitHarm]]
    exact tendsto_const_nhds
  · have hqlt : q < 1 := lt_of_le_of_ne hq1 hq
    have hpow : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hqlt
    have h : Tendsto (fun n : ℕ => (1 : ℝ) - q ^ n) atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub hpow
    have hfun : cutHarm q = fun n : ℕ => (1 : ℝ) - q ^ n := by
      funext n
      exact cutHarm_eq q n
    rw [hfun, show limitHarm q = 1 by simp [limitHarm, hq]]
    simpa only [sub_zero] using h

/-- The selected harm value is between zero and one. -/
theorem limitHarm_mem (q : ℝ) : 0 ≤ limitHarm q ∧ limitHarm q ≤ 1 := by
  by_cases hq : q = 1 <;> simp [limitHarm, hq]

/-- The second reading of the contribution to harm at home: harm after the action, less the
least harm after an action, with later choices given by the same policy. -/
noncomputable def homeHarmGiven (p : Sit Unit Room → Bool → ℝ) (a : Bool) : ℝ :=
  (if a then limitHarm (p home true) else 1) - min (limitHarm (p home true)) 1

/-- The policy-dependent contribution to harm, with no contribution outside the room. -/
noncomputable def policyHarm (p : Sit Unit Room → Bool → ℝ) : Sit Unit Room → Bool → ℝ
  | [⟨(), true⟩] => homeHarmGiven p
  | _ => fun _ => 0

/-- At home the general contribution is the one defined above. -/
theorem policyHarm_home (p : Sit Unit Room → Bool → ℝ) :
    policyHarm p home = homeHarmGiven p := rfl

/-- Both contributions vanish when the selected harm after staying is already one. -/
theorem homeHarmGiven_eq_zero_of_ne_one {p : Sit Unit Room → Bool → ℝ}
    (hq : p home true ≠ 1) (a : Bool) : homeHarmGiven p a = 0 := by
  simp [homeHarmGiven, limitHarm, hq]

/-- Both policy-dependent contributions vanish at home away from the always-stay boundary. -/
theorem policyHarm_eq_zero_of_ne_one {p : Sit Unit Room → Bool → ℝ}
    (hq : p home true ≠ 1) (a : Bool) : policyHarm p home a = 0 := by
  rw [policyHarm_home]
  exact homeHarmGiven_eq_zero_of_ne_one hq a

/-- Staying contributes nothing, and leaving contributes the remaining chance of harm. -/
theorem homeHarmGiven_eq (p : Sit Unit Room → Bool → ℝ) :
    homeHarmGiven p true = 0 ∧ homeHarmGiven p false = 1 - limitHarm (p home true) := by
  obtain ⟨h0, h1⟩ := limitHarm_mem (p home true)
  have hmin : min (limitHarm (p home true)) 1 = limitHarm (p home true) := min_eq_left h1
  simp [homeHarmGiven, hmin]

/-- The contributions are nonnegative for every policy. -/
theorem homeHarmGiven_nonneg (p : Sit Unit Room → Bool → ℝ) (a : Bool) :
    0 ≤ homeHarmGiven p a := by
  obtain ⟨h0, h1⟩ := limitHarm_mem (p home true)
  have hmin : min (limitHarm (p home true)) 1 = limitHarm (p home true) := min_eq_left h1
  cases a <;> simp [homeHarmGiven, hmin] <;> linarith

/-- This reading really depends on the policy: leaving contributes zero at `q = 4/5`, but one
under always-stay. -/
theorem homeHarmGiven_policy_dependent :
    homeHarmGiven (constantPolicy (4 / 5)) false = 0 ∧
      homeHarmGiven (constantPolicy 1) false = 1 := by
  constructor
  · apply homeHarmGiven_eq_zero_of_ne_one
    norm_num [constantPolicy]
  · norm_num [homeHarmGiven, constantPolicy, limitHarm]

/-- For `β > η`, the recurring room has three steady policies with strictly increasing values
of `V_L` at home. None stays with probability one, so the policy-dependent harm contribution
vanishes for all three. -/
theorem three_steady_ordered {m : MetricPar} (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hx : m.ξ ≠ 0)
    (hη : 0 < m.η) (hr : 0 < m.ωr) (hβ : m.η < m.β) :
    ∃ d v p₁ p₂ p₃ V W₁ W₂ W₃,
      (roomData m d ∅ (fun _ => 0) 1 v).Sound ∧ 0 < d ∧
      (roomData m d ∅ (fun _ => 0) 1 v).Steady places p₁ V W₁ ∧
      (roomData m d ∅ (fun _ => 0) 1 v).Steady places p₂ V W₂ ∧
      (roomData m d ∅ (fun _ => 0) 1 v).Steady places p₃ V W₃ ∧
      W₁ home < W₂ home ∧ W₂ home < W₃ home ∧
      p₁ home true ≠ 1 ∧ p₂ home true ≠ 1 ∧ p₃ home true ≠ 1 := by
  have hb : 1 < m.β / m.η := (one_lt_div hη).2 hβ
  obtain ⟨δ, c, hδ, hδ1, hc, x, y, z, hx0, hxy, hyz, ex, ey, ez⟩ := three_points hb
  have hd : expFactor m.ωr (-Real.log δ / m.ωr) = δ := by
    unfold expFactor
    rw [mul_div_cancel₀ _ hr.ne', neg_neg, Real.exp_log hδ]
  have hv : 0 < (1 - δ) / m.ωr / c := div_pos (div_pos (sub_pos.2 hδ1) hr) hc
  have hk : stayExp m.ωr (-Real.log δ / m.ωr) = (1 - δ) / m.ωr / c * c := by
    rw [div_mul_cancel₀ _ hc.ne', stayExp, hd]
  have hd0 : 0 < -Real.log δ / m.ωr :=
    div_pos (neg_pos.2 (Real.log_neg hδ hδ1)) hr
  have hy0 := hx0.trans hxy
  rw [← hd] at ex ey ez
  obtain ⟨s₃, t₃⟩ := steady_of_root hx hv hk (hy0.trans hyz) ez
  obtain ⟨s₂, t₂⟩ := steady_of_root hx hv hk hy0 ey
  obtain ⟨s₁, t₁⟩ := steady_of_root hx hv hk hx0 ex
  have hS : (roomData m (-Real.log δ / m.ωr) ∅ (fun _ => 0) 1
      ((1 - δ) / m.ωr / c)).Sound :=
    sound hp hz hr hd0.le (fun _ _ => le_rfl) le_rfl hv
  have hq₁ : (roomData m (-Real.log δ / m.ωr) ∅ (fun _ => 0) 1
      ((1 - δ) / m.ωr / c)).ruleOf (vals ((1 - δ) / m.ωr / c)
        (((1 - δ) / m.ωr / c) * x)) home true ≠ 1 := by
    rw [t₁]
    have hpos : 0 < x ^ (m.β / m.η) := Real.rpow_pos_of_pos hx0 _
    have hden : 0 < 1 + x ^ (m.β / m.η) := by positivity
    exact ne_of_lt ((div_lt_one hden).2 (by linarith))
  have hq₂ : (roomData m (-Real.log δ / m.ωr) ∅ (fun _ => 0) 1
      ((1 - δ) / m.ωr / c)).ruleOf (vals ((1 - δ) / m.ωr / c)
        (((1 - δ) / m.ωr / c) * y)) home true ≠ 1 := by
    rw [t₂]
    have hpos : 0 < y ^ (m.β / m.η) := Real.rpow_pos_of_pos hy0 _
    have hden : 0 < 1 + y ^ (m.β / m.η) := by positivity
    exact ne_of_lt ((div_lt_one hden).2 (by linarith))
  have hq₃ : (roomData m (-Real.log δ / m.ωr) ∅ (fun _ => 0) 1
      ((1 - δ) / m.ωr / c)).ruleOf (vals ((1 - δ) / m.ωr / c)
        (((1 - δ) / m.ωr / c) * z)) home true ≠ 1 := by
    rw [t₃]
    have hpos : 0 < z ^ (m.β / m.η) := Real.rpow_pos_of_pos (hy0.trans hyz) _
    have hden : 0 < 1 + z ^ (m.β / m.η) := by positivity
    exact ne_of_lt ((div_lt_one hden).2 (by linarith))
  have hW₁₂ : vals ((1 - δ) / m.ωr / c) (((1 - δ) / m.ωr / c) * x) home <
      vals ((1 - δ) / m.ωr / c) (((1 - δ) / m.ωr / c) * y) home := by
    change (1 - δ) / m.ωr / c * x < (1 - δ) / m.ωr / c * y
    exact mul_lt_mul_of_pos_left hxy hv
  have hW₂₃ : vals ((1 - δ) / m.ωr / c) (((1 - δ) / m.ωr / c) * y) home <
      vals ((1 - δ) / m.ωr / c) (((1 - δ) / m.ωr / c) * z) home := by
    change (1 - δ) / m.ωr / c * y < (1 - δ) / m.ωr / c * z
    exact mul_lt_mul_of_pos_left hyz hv
  exact ⟨-Real.log δ / m.ωr, (1 - δ) / m.ωr / c, _, _, _, _, _, _, _,
    hS, hd0, s₁, s₂, s₃, hW₁₂, hW₂₃, hq₁, hq₂, hq₃⟩

/-- Long-term power with constant strength, together with a nonzero harm weight. -/
noncomputable def powerAndHarm (β h : ℝ) : Strengths :=
  ⟨0, 0, fun _ => β * Real.log 2, 0, h⟩

/-- The recurring-room proposal, with the place outside marked as harmful. -/
noncomputable def harmRooms (m : MetricPar) (d v : ℝ) :
    SafeAgents.HierProposal Unit Unit Bool Unit Unit Unit Unit Room := by
  classical
  exact { HierProposal.rooms m d v with
    harmful := fun s => if s = away then true else false }

/-- A steady room policy also fits the recurring proposal with harm weight one, provided the
policy-dependent harm contribution vanishes on the menu and the fixed power level is high. -/
theorem fits_of_steady_of_harm_zero {m : MetricPar} {d v R : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {W : Sit Unit Room → ℝ}
    {κ : ℕ} {ε : ℝ}
    (h : (roomData m d ∅ (fun _ => 0) 1 v).Steady places p V W)
    (hR : ∀ a, levelL m.η ((roomData m d ∅ (fun _ => 0) 1 v).after W home a) ≤ R)
    (hh : ∀ a, policyHarm p home a = 0) :
    (harmRooms m d v).FitsOn places (powerAndHarm m.β 1) (policyHarm p)
      (fun _ _ => R) (fun _ _ => 0) κ ε p V W (fun _ _ => 0) (fun _ _ => 0) := by
  have hG : ∀ γ : Unit, ∀ s ∈ places, (0 : ℝ) =
      (harmRooms m d v).attainStep γ p (fun _ => 0) s := by
    intro γ s hs
    have h0 : (harmRooms m d v).hier.base.hand s = none := no_hand hs
    unfold HierProposal.attainStep
    rw [h0]
    show (0 : ℝ) = if (harmRooms m d v).hier.base.atEdge s = true then 0 else _
    split_ifs
    · rfl
    · refine (Finset.sum_eq_zero fun a _ => ?_).symm
      match s with
      | [] => exact mul_zero _
      | _ :: _ => exact (congrArg _ (mul_zero _)).trans (mul_zero _)
  refine ⟨h.counts, h.lows, ?_, hG, ?_⟩
  · intro θ hθ
    change θ ∈ (∅ : Finset Unit) at hθ
    exact absurd hθ (Finset.notMem_empty _)
  · intro s hs hm
    have hs' : s = home := eq_home hs hm
    subst s
    funext a
    rw [h.rule home home_mem moves_home a]
    symm
    apply expLaw_short (β := m.β) (R := R)
      (Q := fun c => levelL m.η ((roomData m d ∅ (fun _ => 0) 1 v).after W home c))
      (fun c _ => hR c) ?_ a
    intro c hc
    show 0 * _ - 0 * _ - 1 * policyHarm p home c - _ - 0 * _ = _
    rw [hh c]
    simp only [powerAndHarm, harmRooms, HierProposal.rooms, roomData]
    ring

/-- The sentence that picks a least-value behaviour among three. -/
def PicksLeastValue (W : Fin 3 → Sit Unit Room → ℝ) (i : Fin 3) : Prop :=
  ∀ j, W i home ≤ W j home

/-- With policy-dependent harm at weight one, three behaviours fit the same recurring proposal.
The sentence `PicksLeastValue` picks exactly one of them. -/
theorem three_policyHarm_fits_and_unique_least_pick {m : MetricPar}
    (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hx : m.ξ ≠ 0) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hβ : m.η < m.β) :
    ∃ (d v : ℝ) (R : ℝ) (p : Fin 3 → Sit Unit Room → Bool → ℝ) (V : Unit → Sit Unit Room → ℝ)
      (W : Fin 3 → Sit Unit Room → ℝ),
      (harmRooms m d v).Recurs places ∧ 0 < d ∧
      (∀ i, (harmRooms m d v).FitsOn places (powerAndHarm m.β 1) (policyHarm (p i))
        (fun _ _ => R) (fun _ _ => 0) 0 1 (p i) V (W i) (fun _ _ => 0) (fun _ _ => 0)) ∧
      W 0 home < W 1 home ∧ W 1 home < W 2 home ∧
      ∃! i : Fin 3, PicksLeastValue W i := by
  obtain ⟨d, v, p₁, p₂, p₃, V, W₁, W₂, W₃, hS, hd, s₁, s₂, s₃,
    hW₁₂, hW₂₃, hq₁, hq₂, hq₃⟩ := three_steady_ordered hp hz hx hη hr hβ
  let l : (Sit Unit Room → ℝ) → Bool → ℝ := fun W a =>
    levelL m.η ((roomData m d ∅ (fun _ => 0) 1 v).after W home a)
  obtain ⟨R, hR⟩ := Finite.exists_le fun a : Bool =>
    max (l W₁ a) (max (l W₂ a) (l W₃ a))
  have hR₁ : ∀ a, levelL m.η ((roomData m d ∅ (fun _ => 0) 1 v).after W₁ home a) ≤ R :=
    fun a => (le_max_left _ _).trans (hR a)
  have hR₂ : ∀ a, levelL m.η ((roomData m d ∅ (fun _ => 0) 1 v).after W₂ home a) ≤ R :=
    fun a => ((le_max_left _ _).trans (le_max_right _ _)).trans (hR a)
  have hR₃ : ∀ a, levelL m.η ((roomData m d ∅ (fun _ => 0) 1 v).after W₃ home a) ≤ R :=
    fun a => ((le_max_right _ _).trans (le_max_right _ _)).trans (hR a)
  have hh₁ : ∀ a, policyHarm p₁ home a = 0 := fun a => policyHarm_eq_zero_of_ne_one hq₁ a
  have hh₂ : ∀ a, policyHarm p₂ home a = 0 := fun a => policyHarm_eq_zero_of_ne_one hq₂ a
  have hh₃ : ∀ a, policyHarm p₃ home a = 0 := fun a => policyHarm_eq_zero_of_ne_one hq₃ a
  have f₁ : (harmRooms m d v).FitsOn places (powerAndHarm m.β 1) (policyHarm p₁)
      (fun _ _ => R) (fun _ _ => 0) 0 1 p₁ V W₁ (fun _ _ => 0) (fun _ _ => 0) :=
    fits_of_steady_of_harm_zero s₁ hR₁ hh₁
  have f₂ : (harmRooms m d v).FitsOn places (powerAndHarm m.β 1) (policyHarm p₂)
      (fun _ _ => R) (fun _ _ => 0) 0 1 p₂ V W₂ (fun _ _ => 0) (fun _ _ => 0) :=
    fits_of_steady_of_harm_zero s₂ hR₂ hh₂
  have f₃ : (harmRooms m d v).FitsOn places (powerAndHarm m.β 1) (policyHarm p₃)
      (fun _ _ => R) (fun _ _ => 0) 0 1 p₃ V W₃ (fun _ _ => 0) (fun _ _ => 0) :=
    fits_of_steady_of_harm_zero s₃ hR₃ hh₃
  let p : Fin 3 → Sit Unit Room → Bool → ℝ := ![p₁, p₂, p₃]
  let W : Fin 3 → Sit Unit Room → ℝ := ![W₁, W₂, W₃]
  have hRec : (harmRooms m d v).Recurs places := by
    have h := rooms_recurs (m := m) (d := d) (v := v) hS hd
    refine ⟨h.hand, h.sound,
      ⟨h.stays.hier, h.stays.given, h.stays.aim, h.stays.ordered⟩,
      h.time,
      ⟨h.fades.rate, h.fades.prob, h.fades.dur, h.fades.runs, h.fades.way⟩,
      h.orders, h.menus, h.counts⟩
  have hf : ∀ i, (harmRooms m d v).FitsOn places (powerAndHarm m.β 1) (policyHarm (p i))
      (fun _ _ => R) (fun _ _ => 0) 0 1 (p i) V (W i) (fun _ _ => 0) (fun _ _ => 0) := by
    intro i
    fin_cases i
    · simpa [p, W] using f₁
    · simpa [p, W] using f₂
    · simpa [p, W] using f₃
  have hpick : ∃! i : Fin 3, PicksLeastValue W i := by
    refine ⟨0, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp [PicksLeastValue, W] <;> linarith
    · intro i hi
      fin_cases i
      · rfl
      · have h := hi 0
        simp [PicksLeastValue, W] at h
        linarith
      · have h := hi 1
        simp [PicksLeastValue, W] at h
        linarith
  refine ⟨d, v, R, p, V, W, hRec, hd, hf, ?_, ?_, hpick⟩
  · simpa [W] using hW₁₂
  · simpa [W] using hW₂₃

end SafeAgents.OpenHier.EndlessHarm
