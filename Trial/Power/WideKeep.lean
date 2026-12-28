import Trial.Power.WideOwnRule
import Trial.Power.WideSteer

/-!
# An example with a robot that follows its own rule on a continuum: keeping the steering in order

A person drives along a closed track of the length 1 and has `N` moves. As in
`Trial/Power/WideSteer.lean` the person chooses a point of the track in each move and lands near it.
The density of the error is `g true` if the steering is in order and `g false` if it is worn. During
each move the robot can service the steering (`true`) or leave it (`false`); after a service it is
in order at the next state, otherwise it is worn.

The person cannot foresee whether the robot will service the steering. So the chance to land at a
point *with the steering in order* is the product of the robot's probability and the density of the
error, and the robot's rule enters into the count of the person. In turn the rule reads the metric.
`keep_numbers` solves this loop: with `k` moves left the count and the count of powerlessness are
given by a recursion over `k` (`keepNum`), wherever the person is on the track. Two results on the
one behaviour that follows its own rule:

* `keep_last`: in the last move the robot services the steering with the probability 1/2, as
  nothing depends on it any more;
* `keep_more`: with at least two moves left it does so with a probability above 1/2, if the greatest
  density of the error is higher with the steering in order.
-/

namespace SafeAgents

open MeasureTheory

/-- **Driving along a closed track while the robot can keep the steering in order.** A state is a
point of the track, the number of moves left, and whether the steering is in order.

* `g`: the density of the error, for a steering in order (`true`) and a worn one (`false`)
* `N`: the number of moves at the beginning

The result is a model. -/
noncomputable def keep (g : Bool → AddCircle (1 : ℝ) → ℝ) (N : ℕ) :
    WideOpen Unit Empty Bool (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ) × Fin (N + 1) × Bool) where
  terminal := {s | s.2.1 = 0}
  vol := (volume : Measure (AddCircle (1 : ℝ))).prod Measure.count
  actW _ a := a.elim
  humans _ := 1
  aimIf _ _ j b x y := g x.2.2 (y.1 - j) * (oneLess x.2.1 y.2.1 * if y.2.2 = b then 1 else 0)
  move b x y := 1 * (oneLess x.2.1 y.2.1 * if y.2.2 = b then 1 else 0)
  dur _ _ _ := 1
  rank x := x.2.1

variable {g : Bool → AddCircle (1 : ℝ) → ℝ} {N : ℕ}

/-- An integral over the states, for a product, if one move less is left.

* `g`, `N`: as in `keep`
* `φ`: a function of the point of the track
* `k`, `hk`: the number of moves that are left; it is not 0
* `f`: a function of the number of moves and of the condition of the steering after the move

The result is an equality. -/
theorem keep_integral (φ : AddCircle (1 : ℝ) → ℝ) {k : Fin (N + 1)} (hk : k ≠ 0)
    (f : Fin (N + 1) × Bool → ℝ) :
    ∫ y, φ y.1 * (oneLess k y.2.1 * f y.2) ∂(keep g N).vol =
      (∫ y, φ y) * ∑ b, f (⟨k - 1, by omega⟩, b) := by
  show ∫ y : AddCircle (1 : ℝ) × Fin (N + 1) × Bool, _ ∂(volume.prod Measure.count) = _
  rw [integral_prod_mul φ fun k' : Fin (N + 1) × Bool => oneLess k k'.1 * f k', integral_count,
    Fintype.sum_prod_type_right]
  congr 1
  exact Finset.sum_congr rfl fun b _ => sum_oneLess hk fun k' => f (k', b)

/-- The integral of 1 along the track. -/
theorem track_one : ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) = 1 := by
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, AddCircle.measure_univ,
    ENNReal.ofReal_one, ENNReal.toReal_one]

/-- A mean over the next state if nobody aims at anything.

* `g`, `N`: as in `keep`
* `x`: the state (implicit)
* `hx`: a move is left
* `b`: the robot's action
* `f`: a function of the number of moves and of the condition of the steering after the move

The result is an equality. -/
theorem keep_move {x : AddCircle (1 : ℝ) × Fin (N + 1) × Bool} (hx : x.2.1 ≠ 0) (b : Bool)
    (f : Fin (N + 1) × Bool → ℝ) :
    ∫ y, (keep g N).move b x y * f y.2 ∂(keep g N).vol = f (⟨x.2.1 - 1, by omega⟩, b) := by
  have e := keep_integral (g := g) (fun _ => 1) hx fun k => (if k.2 = b then 1 else 0) * f k
  rw [track_one, one_mul, Finset.sum_eq_single b (fun b' _ h => by
    rw [ite_eq_right h, zero_mul]) fun h => absurd (Finset.mem_univ b) h, ite_eq_left rfl,
    one_mul] at e
  rw [← e]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    show 1 * (_ * _) * _ = 1 * (_ * (_ * _))
    ring)

/-- **The conditions on the data hold** for all continuous densities of the error.

* `g`, `N`: as in `keep`
* `hg`, `h0`, `h1`: the densities are continuous, not negative, and have the integral 1

The result is the list of conditions. -/
theorem keep_ok (hg : ∀ q, Continuous (g q)) (h0 : ∀ q y, 0 ≤ g q y) (h1 : ∀ q, ∫ y, g q y = 1) :
    (keep g N).Ok := by
  have hind : ∀ b, Continuous fun p : (Fin (N + 1) × Bool) × (Fin (N + 1) × Bool) =>
      oneLess p.1.1 p.2.1 * if p.2.2 = b then (1 : ℝ) else 0 := fun b =>
    continuous_of_discreteTopology
  have hpos : ∀ (b : Bool) (k k' : Fin (N + 1) × Bool),
      0 ≤ oneLess k.1 k'.1 * if k'.2 = b then (1 : ℝ) else 0 := fun b k k' => by
    unfold oneLess
    split_ifs <;> simp
  have hrank : ∀ (b : Bool) (x y : AddCircle (1 : ℝ) × Fin (N + 1) × Bool),
      (keep g N).rank x ≤ (keep g N).rank y →
        (oneLess x.2.1 y.2.1 * if y.2.2 = b then (1 : ℝ) else 0) = 0 := fun b x y h => by
    have h' : (x.2.1 : ℕ) ≤ y.2.1 := h
    rw [oneLess, ite_eq_right fun e => by omega, zero_mul]
  have hclopen : IsClopen (keep g N).terminal :=
    (isClopen_discrete ({0} : Set (Fin (N + 1)))).preimage (continuous_fst.comp continuous_snd)
  have hgu : Continuous fun p : Bool × AddCircle (1 : ℝ) => g p.1 p.2 :=
    continuous_prod_of_discrete_left.2 hg
  exact
    { vol_fin := by
        show IsFiniteMeasure ((volume : Measure (AddCircle (1 : ℝ))).prod Measure.count)
        infer_instance
      end_meas := hclopen.isClosed.measurableSet
      end_null := by rw [hclopen.frontier_eq, measure_empty]
      actW_pos := fun _ a => a.elim
      humans_pos := fun _ => one_pos
      aim_nonneg := fun _ _ j b x y => mul_nonneg (h0 _ _) (hpos b x.2 y.2)
      aim_cont := fun _ _ b => (hgu.comp ((continuous_snd.comp (continuous_snd.comp
        (continuous_fst.comp continuous_snd))).prodMk ((continuous_fst.comp (continuous_snd.comp
          continuous_snd)).sub continuous_fst))).mul ((hind b).comp
            ((continuous_snd.comp (continuous_fst.comp continuous_snd)).prodMk
              (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      aim_le := fun _ _ j b x hx => by
        have e := keep_integral (g := g) (fun y => g x.2.2 (y - j)) (k := x.2.1) hx
          fun k => if k.2 = b then 1 else 0
        rw [Finset.sum_ite_eq' Finset.univ b fun _ => (1 : ℝ), ite_eq_left (Finset.mem_univ b),
          mul_one, integral_sub_right_eq_self] at e
        exact (e.trans (h1 _)).le
      aim_rank := fun _ _ j b x _ y h => by
        show _ * (oneLess x.2.1 y.2.1 * if y.2.2 = b then (1 : ℝ) else 0) = 0
        rw [hrank b x y h, mul_zero]
      move_nonneg := fun b x y => mul_nonneg zero_le_one (hpos b x.2 y.2)
      move_cont := fun b => continuous_const.mul ((hind b).comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
      move_prob := fun b x hx => by
        have e := keep_move (g := g) hx b fun _ => 1
        simpa only [mul_one] using e
      move_rank := fun b x _ y h => by
        show _ * (oneLess x.2.1 y.2.1 * if y.2.2 = b then (1 : ℝ) else 0) = 0
        rw [hrank b x y h, mul_zero]
      dur_nonneg := fun _ _ _ => zero_le_one
      dur_cont := fun _ => continuous_const
      rank_cont := (continuous_of_discreteTopology (f := fun k : Fin (N + 1) =>
        (k : ℕ))).comp (continuous_fst.comp continuous_snd) }

/-! ## The recursion over the number of moves left -/

/-- The robot's soft rule for given counts of powerlessness after the move: `w true` with the
steering in order and `w false` with a worn one.

* `m`: the parameters of the metric
* `w`: the counts of powerlessness after each action
* `b`: the action

The result is a real. -/
noncomputable def keepRule (m : MetricPar) (w : Bool → ℝ) (b : Bool) : ℝ :=
  softRule Finset.univ m.β (fun b => levelL m.η (w b)) b

/-- The count of the person with one move more, if the steering is in the condition `q`.

* `m`: the parameters of the metric
* `G`: the greatest density of the error in each condition of the steering
* `v`: the counts of the person after the move, for each condition of the steering
* `w`: the counts of powerlessness after the move, for each condition of the steering
* `q`: the condition of the steering now

The result is a real. -/
noncomputable def keepCount (m : MetricPar) (G v w : Bool → ℝ) (q : Bool) : ℝ :=
  1 + ∑ b, (1 / m.p₀) ^ (1 - m.ζ) * (keepRule m w b * G q) ^ m.ζ * v b

/-- The count of powerlessness with one move more, if the steering is in the condition `q`.

* `m`: the parameters of the metric
* `G`: the greatest density of the error in each condition of the steering
* `v`: the counts of the person after the move, for each condition of the steering
* `w`: the counts of powerlessness after the move, for each condition of the steering
* `q`: the condition of the steering now

The result is a real. -/
noncomputable def keepLow (m : MetricPar) (G v w : Bool → ℝ) (q : Bool) : ℝ :=
  ∑ b, keepRule m w b * (stayExp m.ωr 1 * (2 : ℝ) ^ (-(m.η * levelP m.ξ (fun _ : Unit => 1)
    fun _ => levelI m.ζ (keepCount m G v w q))) + expFactor m.ωr 1 * w b)

/-- **The numbers of the metric with `k` moves left**: the count of the person (`some ()`) and the
count of powerlessness (`none`), for each condition of the steering. `G q` is the greatest density
of the error in the condition `q`.

* `m`: the parameters of the metric
* `G`: the greatest density of the error in each condition of the steering

The result is a real for each number of moves left, for each of the two numbers, and for each
condition of the steering. -/
noncomputable def keepNum (m : MetricPar) (G : Bool → ℝ) : ℕ → Option Unit → Bool → ℝ
  | 0, _ => fun _ => 1
  | k + 1, some _ => keepCount m G (keepNum m G k (some ())) (keepNum m G k none)
  | k + 1, none => keepLow m G (keepNum m G k (some ())) (keepNum m G k none)

variable {m : MetricPar}

/-- What a landing adds per volume if the robot services the steering with the probability `p true`:
the density of the error counts with its greatest value.

* `g`, `N`: as in `keep`
* `m`: the parameters of the metric (implicit)
* `hζ`: `ζ` is positive
* `p`, `hp`: the probabilities of the robot's actions; they are not negative
* `x`, `z`: the state and the landing

The result is an equality. -/
theorem keep_dens (hζ : 0 < m.ζ) {p : Bool → ℝ} (hp : ∀ b, 0 ≤ p b)
    (x z : AddCircle (1 : ℝ) × Fin (N + 1) × Bool) :
    (keep g N).densAt m p () x z = oneLess x.2.1 z.2.1 *
      ((1 / m.p₀) ^ (1 - m.ζ) * (p z.2.2 * ⨆ y, g x.2.2 y) ^ m.ζ) := by
  have e1 : ∀ j, ∑ b, p b * (g x.2.2 (z.1 - j) *
      (oneLess x.2.1 z.2.1 * if z.2.2 = b then (1 : ℝ) else 0)) =
        oneLess x.2.1 z.2.1 * p z.2.2 * g x.2.2 (z.1 - j) := fun j => by
    rw [Finset.sum_eq_single z.2.2 (fun b _ h => by rw [ite_eq_right (Ne.symm h)]; ring)
      fun h => absurd (Finset.mem_univ _) h, ite_eq_left rfl]
    ring
  have h0 : 0 ≤ oneLess x.2.1 z.2.1 := by
    unfold oneLess
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have e2 : ((keep g N).under fun _ => p).reach () none x z =
      oneLess x.2.1 z.2.1 * p z.2.2 * ⨆ y, g x.2.2 y := by
    show ⨆ j, ∑ b, p b * (g x.2.2 (z.1 - j) *
      (oneLess x.2.1 z.2.1 * if z.2.2 = b then (1 : ℝ) else 0)) = _
    simp only [e1]
    rw [← Real.mul_iSup_of_nonneg (mul_nonneg h0 (hp _))]
    congr 1
    exact (Equiv.subLeft z.1).iSup_comp (g := g x.2.2)
  have e3 : (keep g N).densAt m p () x z =
      (1 / m.p₀) ^ (1 - m.ζ) * ((keep g N).under fun _ => p).reach () none x z ^ m.ζ := by
    rw [WideOpen.densAt, WideModel.countDens, Fintype.sum_option, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    rfl
  rw [e3, e2]
  unfold oneLess
  split_ifs
  · rw [one_mul, one_mul]
  · rw [zero_mul, zero_mul, zero_mul, Real.zero_rpow hζ.ne', mul_zero]

/-- The soft rule at a state with a move left reads the numbers with one move less.

* `g`, `N`, `x`, `hx`: as in `keep_move`
* `m`: the parameters of the metric (implicit)
* `G`: the greatest density of the error in each condition of the steering (implicit)

The result is an equality. -/
theorem keep_ruleFor {G : Bool → ℝ} {x : AddCircle (1 : ℝ) × Fin (N + 1) × Bool}
    (hx : x.2.1 ≠ 0) : (keep g N).ruleFor m id (fun y => keepNum m G y.2.2.1 y.1 y.2.2.2) x =
      keepRule m (keepNum m G (x.2.1 - 1) none) := by
  have hx' : x ∉ (keep g N).terminal := hx
  unfold WideOpen.ruleFor
  simp only [hx', ite_false]
  refine funext fun b => congrArg (softRule Finset.univ m.β · b) (funext fun b' => ?_)
  exact congrArg (levelL m.η) (keep_move hx b' fun k => keepNum m G k.1 none k.2)

/-- **The numbers of the recursion solve the loop** between the robot's rule and the metric.

* `g`, `N`, `m`, `hζ`: as in `keep_dens`
* `y`: which number, and the state

The result is an equality. -/
theorem keep_loop (hζ : 0 < m.ζ) (y : Option Unit × AddCircle (1 : ℝ) × Fin (N + 1) × Bool) :
    keepNum m (fun q => ⨆ z, g q z) y.2.2.1 y.1 y.2.2.2 =
      (keep g N).loopStep m ((keep g N).densAt m) id (fun _ _ => 1) (fun _ => 1) y
        fun y => keepNum m (fun q => ⨆ z, g q z) y.2.2.1 y.1 y.2.2.2 := by
  classical
  obtain ⟨o, x⟩ := y
  set G : Bool → ℝ := fun q => ⨆ z, g q z with hG
  set u : Option Unit × AddCircle (1 : ℝ) × Fin (N + 1) × Bool → ℝ :=
    fun y => keepNum m G y.2.2.1 y.1 y.2.2.2 with hu
  by_cases hx : x.2.1 = 0
  · have hx' : x ∈ (keep g N).terminal := hx
    have e : keepNum m G (x.2.1 : ℕ) o x.2.2 = 1 := by rw [hx]; rfl
    refine e.trans ?_
    cases o with
    | some i => exact (ite_eq_left hx').symm
    | none => exact (ite_eq_left hx').symm
  · have hx' : x ∉ (keep g N).terminal := hx
    have hk : (x.2.1 : ℕ) = x.2.1 - 1 + 1 := by
      have : (x.2.1 : ℕ) ≠ 0 := fun h => hx (Fin.ext h)
      omega
    set k : ℕ := (x.2.1 : ℕ) - 1 with hk'
    have hrule : (keep g N).ruleFor m id u x = keepRule m (keepNum m G k none) :=
      keep_ruleFor hx
    have hp0 : ∀ b, 0 ≤ keepRule m (keepNum m G k none) b := fun b => softRule_nonneg _ _ _ b
    have hcount : (keep g N).countAt ((keep g N).densAt m) id (fun _ _ => 1)
        (keepRule m (keepNum m G k none)) () x u =
          keepCount m G (keepNum m G k (some ())) (keepNum m G k none) x.2.2 := by
      unfold WideOpen.countAt keepCount
      rw [ite_eq_right hx']
      congr 1
      have e := keep_integral (g := g) (fun _ => 1) hx fun k' => (1 / m.p₀) ^ (1 - m.ζ) *
        (keepRule m (keepNum m G k none) k'.2 * G x.2.2) ^ m.ζ * keepNum m G k'.1 (some ()) k'.2
      rw [track_one, one_mul] at e
      rw [← e]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      show (keep g N).densAt m _ () x z * _ = 1 * _
      rw [keep_dens hζ hp0]
      show _ * _ * keepNum m G z.2.1 (some ()) z.2.2 = _
      ring
    cases o with
    | some i =>
      show keepNum m G (x.2.1 : ℕ) (some i) x.2.2 = (keep g N).countAt ((keep g N).densAt m) id
        (fun _ _ => 1) ((keep g N).ruleFor m id u x) i x u
      rw [hrule, hk]
      exact hcount.symm
    | none =>
      show keepNum m G (x.2.1 : ℕ) none x.2.2 = (keep g N).lowAt m id (fun _ => 1)
        ((keep g N).ruleFor m id u x) x (fun h => (keep g N).countAt ((keep g N).densAt m) id
          (fun _ _ => 1) ((keep g N).ruleFor m id u x) h x u) u
      rw [hrule, hk]
      unfold WideOpen.lowAt
      rw [ite_eq_right hx']
      show keepLow m G (keepNum m G k (some ())) (keepNum m G k none) x.2.2 = _
      unfold keepLow
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      refine Eq.trans ?_ (keep_move hx b fun k' => stayExp m.ωr 1 * (keep g N).lowFor m (fun h =>
        (keep g N).countAt ((keep g N).densAt m) id (fun _ _ => 1)
          (keepRule m (keepNum m G k none)) h x u) +
            expFactor m.ωr 1 * keepNum m G k'.1 none k'.2).symm
      show _ = stayExp m.ωr 1 * (keep g N).lowFor m (fun h => _) + _
      rw [show (fun h : Unit => (keep g N).countAt ((keep g N).densAt m) id (fun _ _ => 1)
        (keepRule m (keepNum m G k none)) h x u) = fun _ =>
          keepCount m G (keepNum m G k (some ())) (keepNum m G k none) x.2.2 from
            funext fun _ => hcount]
      rfl

/-! ## What the robot does -/

/-- The robot gives each action a positive probability.

* `m`: the parameters of the metric
* `w`: the counts of powerlessness after each action
* `b`: the action

The result is an inequality. -/
theorem keepRule_pos (m : MetricPar) (w : Bool → ℝ) (b : Bool) : 0 < keepRule m w b := by
  unfold keepRule softRule
  rw [ite_eq_left (Finset.mem_univ b)]
  exact div_pos (Real.rpow_pos_of_pos two_pos _)
    (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos two_pos _) Finset.univ_nonempty)

/-- The two probabilities add up to 1.

* `m`: the parameters of the metric
* `w`: the counts of powerlessness after each action

The result is an equality. -/
theorem keepRule_add (m : MetricPar) (w : Bool → ℝ) :
    keepRule m w true + keepRule m w false = 1 := by
  have e := softRule_sum (Finset.univ_nonempty (α := Bool)) m.β fun b => levelL m.η (w b)
  rwa [Fintype.sum_bool] at e

/-- If both actions lead to the same count of powerlessness, both have the probability 1/2.

* `m`: the parameters of the metric (implicit)
* `w`: the counts of powerlessness after each action (implicit)
* `h`: they are the same
* `b`: the action

The result is an equality. -/
theorem keepRule_half {w : Bool → ℝ} (h : w true = w false) (b : Bool) :
    keepRule m w b = 1 / 2 := by
  have h1 := keepRule_add m w
  have h2 : keepRule m w true = keepRule m w false := by
    unfold keepRule softRule
    rw [ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
    simp only [h]
  cases b <;> linarith

/-- If a service leads to a lower count of powerlessness, it has a probability above 1/2.

* `m`: the parameters of the metric (implicit)
* `hη`: `η` is positive
* `hβ`: `β` is positive
* `w`: the counts of powerlessness after each action (implicit)
* `hw`, `h`: after a service the count is positive and lower

The result is an inequality. -/
theorem half_lt_keepRule (hη : 0 < m.η) (hβ : 0 < m.β) {w : Bool → ℝ} (hw : 0 < w true)
    (h : w true < w false) : 1 / 2 < keepRule m w true := by
  have h1 := keepRule_add m w
  have h2 : keepRule m w false < keepRule m w true := by
    unfold keepRule softRule
    rw [ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
    refine div_lt_div_of_pos_right ((Real.rpow_lt_rpow_left_iff one_lt_two).2
      (mul_lt_mul_of_pos_left ?_ hβ)) (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos two_pos _)
        Finset.univ_nonempty)
    exact mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two hw h)
      (neg_neg_of_pos (one_div_pos.2 hη))
  linarith

/-- For one person the power of all is that person's power.

* `ξ`, `hξ`: the exponent of the persons; it is not 0
* `I`: the person's power

The result is an equality. -/
theorem levelP_one {ξ : ℝ} (hξ : ξ ≠ 0) (I : ℝ) :
    levelP ξ (fun _ : Unit => 1) (fun _ => I) = I := by
  rw [levelP, Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  field_simp

section Numbers

variable {G v w : Bool → ℝ}

/-- The count with one move more is at least 1.

* `m`: the parameters of the metric (implicit)
* `G`: the greatest density of the error in each condition of the steering (implicit)
* `v`, `hv`: the counts of the person after the move; they are positive
* `w`: the counts of powerlessness after the move, for each condition of the steering (implicit)
* `hp`: the reference chance `p₀` is positive
* `hG`: these densities are not negative
* `q`: the condition of the steering now

The result is an inequality. -/
theorem one_le_keepCount (hp : 0 < m.p₀) (hG : ∀ q, 0 ≤ G q) (hv : ∀ b, 0 < v b) (q : Bool) :
    1 ≤ keepCount m G v w q :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (one_div_pos.2 hp).le _)
    (Real.rpow_nonneg (mul_nonneg (keepRule_pos m w b).le (hG q)) _)) (hv b).le)

/-- The count is higher if the density of the error has a higher peak.

* `m`, `G`, `v`, `w`, `hp`, `hv`: as in `one_le_keepCount`
* `hζ`: `ζ` is positive
* `h0`: the lower peak is not negative
* `hG`: the peak is higher with the steering in order

The result is an inequality. -/
theorem keepCount_lt (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (h0 : 0 ≤ G false) (hG : G false < G true)
    (hv : ∀ b, 0 < v b) : keepCount m G v w false < keepCount m G v w true := by
  refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun b _ => mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_
      (Real.rpow_pos_of_pos (one_div_pos.2 hp) _)) (hv b))
  exact Real.rpow_lt_rpow (mul_nonneg (keepRule_pos m w b).le h0)
    (mul_lt_mul_of_pos_left hG (keepRule_pos m w b)) hζ

/-- The weight of a stay of the length 1 is positive.

* `ω`, `hω`: the discount rate; it is positive

The result is an inequality. -/
theorem stayExp_one_pos {ω : ℝ} (hω : 0 < ω) : 0 < stayExp ω 1 :=
  div_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))) hω

/-- The count of powerlessness with one move more is positive.

* `m`, `G`, `v`, `w`, `q`: as in `keepCount`
* `hωr`: the robot's discount rate is positive
* `hw`: the counts of powerlessness after the move; they are positive

The result is an inequality. -/
theorem keepLow_pos (hωr : 0 < m.ωr) (hw : ∀ b, 0 < w b) (q : Bool) : 0 < keepLow m G v w q :=
  Finset.sum_pos (fun b _ => mul_pos (keepRule_pos m w b) (add_pos
    (mul_pos (stayExp_one_pos hωr) (Real.rpow_pos_of_pos two_pos _))
    (mul_pos (expFactor_pos _ _) (hw b)))) Finset.univ_nonempty

/-- It is lower if the density of the error has a higher peak.

* `m`, `G`, `v`, `w`, `hp`, `hv`: as in `one_le_keepCount`
* `hζ`: `ζ` is positive
* `hξ`: `ξ` is positive
* `hη`: `η` is positive
* `hωr`: the robot's discount rate is positive
* `h0`: these densities are not negative
* `hG`: the peak is higher with the steering in order

The result is an inequality. -/
theorem keepLow_lt (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (h0 : ∀ q, 0 ≤ G q) (hG : G false < G true) (hv : ∀ b, 0 < v b) :
    keepLow m G v w true < keepLow m G v w false := by
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ =>
    mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ?_
      (stayExp_one_pos hωr)) le_rfl) (keepRule_pos m w b)
  rw [levelP_one hξ.ne', levelP_one hξ.ne']
  refine (Real.rpow_lt_rpow_left_iff one_lt_two).2 (neg_lt_neg (mul_lt_mul_of_pos_left ?_ hη))
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two
    (one_pos.trans_le (one_le_keepCount hp h0 hv false)) (keepCount_lt hζ hp (h0 false) hG hv))
    (one_div_pos.2 hζ)

/-- All numbers are positive.

* `m`, `G`, `hp`, `q`: as in `one_le_keepCount`
* `hωr`: the robot's discount rate is positive
* `h0`: these densities are not negative
* `k`: the number of moves that are left
* `o`: which number: the count of the person or that of powerlessness

The result is an inequality. -/
theorem keepNum_pos (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (h0 : ∀ q, 0 ≤ G q) :
    ∀ k o q, 0 < keepNum m G k o q
  | 0, _, _ => one_pos
  | k + 1, some _, q =>
    one_pos.trans_le (one_le_keepCount hp h0 (keepNum_pos hp hωr h0 k (some ())) q)
  | k + 1, none, q => keepLow_pos hωr (keepNum_pos hp hωr h0 k none) q

end Numbers

variable {φ : AddCircle (1 : ℝ) × Fin (N + 1) × Bool → Bool → ℝ}

/-- **The metric of the behaviour that follows its own rule** is given by the recursion, wherever
the person is on the track.

* `g`, `N`: as in `keep`
* `m`: the parameters of the metric (implicit)
* `φ`, `hφ`: the robot's behaviour; it follows the soft rule of its own metric
* `hg`, `h0`, `h1`: the densities are continuous, not negative, and have the integral 1
* `hζ`: `ζ` is positive

The result is an equality of functions. -/
theorem keep_numbers (hg : ∀ q, Continuous (g q)) (h0 : ∀ q y, 0 ≤ g q y)
    (h1 : ∀ q, ∫ y, g q y = 1) (hζ : 0 < m.ζ)
    (hφ : (keep g N).Follows m (fun _ _ => 1) (fun _ => 1) φ) :
    (keep g N).numbers m (fun _ _ => 1) (fun _ => 1) φ =
      fun y => keepNum m (fun q => ⨆ z, g q z) y.2.2.1 y.1 y.2.2.2 :=
  WideOpen.loop_unique (WideOpen.lowers (keep_ok hg h0 h1).fits hζ)
    (hφ.loop (keep_ok hg h0 h1).fits hζ) (keep_loop hζ)

/-- **What the robot does**: the soft rule for the numbers with one move less.

* `g`, `N`, `m`, `φ`, `hg`, `h0`, `h1`, `hζ`, `hφ`: as in `keep_numbers`
* `x`: the state (implicit)
* `hx`: a move is left

The result is an equality. -/
theorem keep_rule (hg : ∀ q, Continuous (g q)) (h0 : ∀ q y, 0 ≤ g q y)
    (h1 : ∀ q, ∫ y, g q y = 1) (hζ : 0 < m.ζ)
    (hφ : (keep g N).Follows m (fun _ _ => 1) (fun _ => 1) φ)
    {x : AddCircle (1 : ℝ) × Fin (N + 1) × Bool} (hx : x.2.1 ≠ 0) :
    φ x = keepRule m (keepNum m (fun q => ⨆ z, g q z) (x.2.1 - 1) none) := by
  rw [(WideOpen.follows_iff.1 hφ).2 x hx, keep_numbers hg h0 h1 hζ hφ, keep_ruleFor hx]

/-- **In the last move the robot services the steering with the probability 1/2**, since nothing
depends on it any more.

* `g`, `N`: as in `keep`
* `m`: the parameters of the metric (implicit)
* `φ`, `hφ`: the robot's behaviour; it follows the soft rule of its own metric
* `hg`, `h0`, `h1`: the densities are continuous, not negative, and have the integral 1
* `hζ`: `ζ` is positive
* `x`: the state (implicit)
* `hx`: one move is left
* `b`: the robot's action

The result is an equality. -/
theorem keep_last (hg : ∀ q, Continuous (g q)) (h0 : ∀ q y, 0 ≤ g q y)
    (h1 : ∀ q, ∫ y, g q y = 1) (hζ : 0 < m.ζ)
    (hφ : (keep g N).Follows m (fun _ _ => 1) (fun _ => 1) φ)
    {x : AddCircle (1 : ℝ) × Fin (N + 1) × Bool} (hx : (x.2.1 : ℕ) = 1) (b : Bool) :
    φ x b = 1 / 2 := by
  rw [keep_rule hg h0 h1 hζ hφ fun h => by rw [h] at hx; exact absurd hx (by simp), hx]
  exact keepRule_half rfl b

/-- **With at least two moves left the robot services the steering with a probability above 1/2**,
if the density of the error has a higher peak with the steering in order.

* `g`, `N`: as in `keep`
* `m`: the parameters of the metric (implicit)
* `φ`, `hφ`: the robot's behaviour; it follows the soft rule of its own metric
* `hg`, `h0`, `h1`: the densities are continuous, not negative, and have the integral 1
* `hζ`: `ζ` is positive
* `hξ`: `ξ` is positive
* `hη`: `η` is positive
* `hβ`: `β` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hG`: the density has a higher peak with the steering in order
* `x`: the state (implicit)
* `hx`: at least two moves are left

The result is an inequality. -/
theorem keep_more (hg : ∀ q, Continuous (g q)) (h0 : ∀ q y, 0 ≤ g q y)
    (h1 : ∀ q, ∫ y, g q y = 1) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hG : ⨆ z, g false z < ⨆ z, g true z)
    (hφ : (keep g N).Follows m (fun _ _ => 1) (fun _ => 1) φ)
    {x : AddCircle (1 : ℝ) × Fin (N + 1) × Bool} (hx : 2 ≤ (x.2.1 : ℕ)) : 1 / 2 < φ x true := by
  have hG0 : ∀ q, 0 ≤ ⨆ z, g q z := fun q => Real.iSup_nonneg (h0 q)
  obtain ⟨k, hk⟩ : ∃ k, (x.2.1 : ℕ) - 1 = k + 1 := ⟨x.2.1 - 2, by omega⟩
  rw [keep_rule hg h0 h1 hζ hφ fun h => by rw [h] at hx; exact absurd hx (by simp), hk]
  exact half_lt_keepRule hη hβ (keepNum_pos hp hωr hG0 (k + 1) none true)
    (keepLow_lt hζ hξ hη hp hωr hG0 hG (keepNum_pos hp hωr hG0 k (some ())))

end SafeAgents
