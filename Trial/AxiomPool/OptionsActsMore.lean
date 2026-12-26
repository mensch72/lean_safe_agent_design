import Trial.AxiomPool.OptionsNamedMore

/-!
# Trial: Goals that read the own act: prevention, a common chance of failure, joint waypoints

Goals on the pair of the own act and the landing (`noteActs`), one round. Before, three verdicts
were given for goals on the landing only, or in one direction only.

* `acts_prevention_iff`: to attain and to prevent rank menus alike exactly if `ζ = 1`, for two or
  more landings of equal volume that take no time. For `ζ = 1` both powers read nothing but the
  number of acts.
* `failure_iff`: the same chance of a failure changes no comparison of two menus, where the failure
  counts as a waypoint, exactly if `ζ = 1`; for goals on the landing and for goals on act and
  landing, for two or more landings of equal volume that take no time. (`failure_waypoint_iff` is
  the case of two landings and goals on the landing.)
* `acts_not_productJoint`: if only joint waypoints count, the powers over two unrelated situations
  do not add up, for any `ζ > 0`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. No new definition.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type} [Fintype Ω]

/-! ### To attain and to prevent -/

/-- for `ζ = 1`, equal volumes and no time, each act adds 1 to the count.

* `[Fintype Ω]`: `Ω` is finite
* `hp`: `∑ y, p y = 1`
* `Ω`: the landings, finitely many (implicit)
* `p`: the law of the landing under the act (implicit), with `hp`: a probability law

The result is the equation. -/
theorem actShare_one {p : Ω → ℝ} (hp : ∑ y, p y = 1) :
    actShare 1 (fun _ => 1) (fun _ => 1) p = 1 := by
  simp only [actShare, sub_self, Real.rpow_zero, Real.rpow_one, one_mul, hp]

open Classical in
/-- **who has two acts can prevent every pair of an act and a landing**: the count for the goals to
prevent is 1 plus the number of pairs.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h2`: `M.Ok`; `∀ (i : M.Opt), ∃ j, j ≠ i`
* `Ω`: the landings, finitely many (implicit)
* `ζ`: the exponent
* `M`: the menu (implicit), with `hM`: its options are probability laws, `h2`: for each act there is
  another one

The result is the equation. -/
theorem count_prevent_two (ζ : ℝ) {M : Menu Ω} (hM : M.Ok) (h2 : ∀ i : M.Opt, ∃ j, j ≠ i) :
    goalCount ζ (avoidGoals (M.Opt × Ω)) M.recorded =
      1 + Fintype.card M.Opt * Fintype.card Ω := by
  have hA := hM.recorded
  rw [count_avoid ζ hA, ← Nat.cast_mul, ← Fintype.card_prod, Finset.sum_congr rfl fun x _ => ?_,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  obtain ⟨j, hj⟩ := h2 x.1
  refine (congrArg (· ^ ζ) (le_antisymm (Menu.best_le_one hA fun z => ?_) ?_)).trans
    (Real.one_rpow ζ)
  · split_ifs <;> norm_num
  · refine le_trans (le_of_eq ((hA j).2.symm.trans (Finset.sum_congr rfl fun z _ => ?_)))
      (Menu.le_best M.recorded _ j)
    by_cases hz : z = x
    · rw [show M.recorded.law j z = 0 from ite_eq_right fun e => hj (by rw [← hz, e]), zero_mul]
    · rw [ite_eq_right hz, mul_one]

open Classical in
/-- **who has one act only prevents a landing by chance**: for `ζ = 1` the count for the goals to
prevent is the number of landings.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h1`: `M.Ok`; `∀ (i j : M.Opt), i = j`
* `Ω`: the landings, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: its options are probability laws, `h1`: it has one act only

The result is the equation. -/
theorem count_prevent_one {M : Menu Ω} (hM : M.Ok) (h1 : ∀ i j : M.Opt, i = j) :
    goalCount 1 (avoidGoals (M.Opt × Ω)) M.recorded = Fintype.card Ω := by
  have hA := hM.recorded
  obtain ⟨i⟩ : Nonempty M.Opt := inferInstance
  have b : ∀ x : M.Opt × Ω, M.recorded.best (fun z => if z = x then 0 else 1) ^ (1 : ℝ) =
      1 - M.law i x.2 := fun x => by
    rw [Real.rpow_one]
    have v : ∀ j : M.Opt, ∑ z, M.recorded.law j z * (if z = x then 0 else 1) =
        1 - M.law i x.2 := fun j => by
      have e : ∑ z, M.recorded.law j z * (if z = x then (0 : ℝ) else 1) =
          ∑ z, (M.recorded.law j z - if z = x then M.recorded.law j z else 0) :=
        Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      rw [e, Finset.sum_sub_distrib, (hA j).2, Finset.sum_ite_eq' Finset.univ x,
        ite_eq_left (Finset.mem_univ x), h1 j i]
      exact congrArg _ (ite_eq_left (h1 x.1 i))
    exact le_antisymm (Menu.best_le fun j => (v j).le)
      ((v i).ge.trans (Menu.le_best M.recorded _ i))
  have : Unique M.Opt := ⟨⟨i⟩, fun j => h1 j i⟩
  rw [count_avoid 1 hA]
  refine (congrArg (1 + ·) (Finset.sum_congr rfl fun x _ =>
    (by convert b x : _ = 1 - M.law i x.2))).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Finset.sum_sub_distrib, (hM i).2,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- **to attain and to prevent rank menus alike exactly for `ζ = 1`**, where the goals are to
attain, or to prevent, one pair of an act and a landing. For `ζ = 1` both powers rank menus by their
numbers of acts.

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hζ`: `0 < ζ`
* `Ω`: the landings, at least two (implicit)
* `ζ`: the exponent (implicit), with `hζ`: positive

The result is the equivalence, for landings of equal volume that take no time. -/
theorem acts_prevention_iff [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ) :
    AxiomPrevention (noteActs (Ω := Ω) ζ (fun _ => 1) fun _ => 1)
      (fun M => goalPower ζ (avoidGoals (M.Opt × Ω)) M.recorded) ↔ ζ = 1 := by
  refine ⟨acts_prevention hζ, ?_⟩
  rintro rfl M L hM hL
  have hn : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  -- the count for the goals to prevent, as a function of the number of acts
  have cnt : ∀ {K : Menu Ω}, K.Ok → goalCount 1 (avoidGoals (K.Opt × Ω)) K.recorded =
      if Fintype.card K.Opt = 1 then (Fintype.card Ω : ℝ)
        else 1 + Fintype.card K.Opt * Fintype.card Ω := fun {K} hK => by
    split_ifs with h
    · exact count_prevent_one hK fun i j => Fintype.card_le_one_iff.1 h.le i j
    · exact count_prevent_two 1 hK fun i => by
        have : Nontrivial K.Opt := Fintype.one_lt_card_iff_nontrivial.1
          (lt_of_le_of_ne Fintype.card_pos (Ne.symm h))
        exact exists_ne i
  have pos : ∀ {K : Menu Ω}, K.Ok → 0 < goalCount 1 (avoidGoals (K.Opt × Ω)) K.recorded :=
    fun {K} hK => by
      rw [cnt hK]
      split_ifs
      · exact hn
      · positivity
  beta_reduce
  rw [acts_le_iff one_pos (fun _ => one_pos) (fun _ => zero_le_one) hM hL,
    goalPower_le_iff one_pos (pos hM) (pos hL), cnt hM, cnt hL,
    Finset.sum_congr rfl fun i _ => actShare_one (hM i).2,
    Finset.sum_congr rfl fun i _ => actShare_one (hL i).2, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, Nat.cast_le]
  have m1 : 1 ≤ Fintype.card M.Opt := Fintype.card_pos
  have l1 : 1 ≤ Fintype.card L.Opt := Fintype.card_pos
  split_ifs with h h' h'
  · rw [h, h']
    simp
  · rw [h]
    refine iff_of_true l1 ?_
    have : (1 : ℝ) ≤ Fintype.card L.Opt := Nat.one_le_cast.2 l1
    nlinarith
  · refine iff_of_false (by omega) (not_le.2 ?_)
    have : (1 : ℝ) ≤ Fintype.card M.Opt := Nat.one_le_cast.2 m1
    nlinarith
  · rw [add_le_add_iff_left, mul_le_mul_iff_left₀ hn, Nat.cast_le]

/-! ### A failure that counts as a waypoint -/

/-- the shares of a sure landing and of a coin between two landings, for equal volumes and no time.

* `[Fintype Ω]`, `[DecidableEq Ω]`: `Ω` is finite; equality in `Ω` can be decided
* `hζ`, `h`: `0 < ζ`; `y ≠ f`
* `Ω`: the landings, finitely many (implicit)
* `ζ`: the exponent (implicit), with `hζ`: positive
* `y`, `f`: two landings (implicit), with `h`: they differ

The result: the coin adds `2 (1/2)^ζ`, and a coin between a landing and itself adds 1. -/
theorem actShare_coin [DecidableEq Ω] {ζ : ℝ} (hζ : 0 < ζ) {y f : Ω} (h : y ≠ f) :
    actShare ζ (fun _ => 1) (fun _ => 1) (fun ω => 1 / 2 * sureOf y ω + (1 - 1 / 2) * sureOf f ω) =
        2 * (1 / 2) ^ ζ ∧
      actShare ζ (fun _ => 1) (fun _ => 1)
        (fun ω => 1 / 2 * sureOf f ω + (1 - 1 / 2) * sureOf f ω) = 1 := by
  simp only [actShare, Real.one_rpow, one_mul]
  constructor
  · rw [Fintype.sum_eq_add y f h fun z hz => by
      rw [sureOf_ne hz.1, sureOf_ne hz.2, mul_zero, mul_zero, add_zero, Real.zero_rpow hζ.ne'],
      sureOf_self, sureOf_self, sureOf_ne h, sureOf_ne h.symm]
    norm_num
    ring
  · rw [Fintype.sum_eq_single f fun z hz => by
      rw [sureOf_ne hz, mul_zero, mul_zero, add_zero, Real.zero_rpow hζ.ne'], sureOf_self]
    norm_num

/-- **a failure that counts as a waypoint changes no comparison exactly for `ζ = 1`**, whether goals
read the landing or the act and the landing.

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hζ`: `0 < ζ`
* `Ω`: the landings, at least two (implicit)
* `ζ`: the exponent (implicit), with `hζ`: positive
* `f`: the failure

The result is the pair of the equivalences, for landings of equal volume that take no time. -/
theorem failure_iff [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ) (f : Ω) :
    (AxiomFailure f (noteMenu ζ (fun _ => 1) fun _ => 1) ↔ ζ = 1) ∧
      (AxiomFailure f (noteActs ζ (fun _ => 1) fun _ => 1) ↔ ζ = 1) := by
  classical
  have w1 : ∀ _ : Ω, (0 : ℝ) < 1 := fun _ => one_pos
  have t0 : ∀ _ : Ω, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have t1 : ∀ _ : Ω, (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 := fun _ => ⟨one_pos, le_rfl⟩
  obtain ⟨y, hy⟩ := exists_ne f
  have hY := ok_sureOf y
  have hF := ok_sureOf f
  have c0 : (0 : ℝ) < 1 / 2 := by norm_num
  have c1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  -- a menu of one act has the same power in both readings
  have one : ∀ {K : Menu Ω}, K.Ok → (∀ i j : K.Opt, i = j) →
      noteActs ζ (fun _ => 1) (fun _ => 1) K = noteMenu ζ (fun _ => 1) (fun _ => 1) K :=
    fun {K} hK h1 => by
      obtain ⟨i⟩ : Nonempty K.Opt := inferInstance
      have : Unique K.Opt := ⟨⟨i⟩, fun j => h1 j i⟩
      have r : ∀ x, K.reach x = K.law i x := fun x => le_antisymm
        (Menu.reach_le fun j => by rw [h1 j i]) (K.le_reach x i)
      refine congrArg (fun x => 1 / ζ * Real.logb 2 x) ?_
      have e1 := count_acts ζ (fun _ => 1) (t := fun _ => 1) t0 hK
      have e2 := goalCount_step ζ (fun _ => 1) (t := fun _ => 1) t0 hK
      rw [Fintype.sum_unique] at e1
      refine e1.trans (Eq.trans ?_ e2.symm)
      simp only [r, actShare, h1 default i]
  -- the example: a sure landing `y`, and the failure itself
  have need : ∀ X : Menu Ω → ℝ, (∀ {K : Menu Ω}, K.Ok → (∀ i j : K.Opt, i = j) →
      X K = noteActs ζ (fun _ => 1) (fun _ => 1) K) → AxiomFailure f X → ζ = 1 := by
    intro X hX H
    have hA : (Menu.mix (1 / 2) (Menu.single (sureOf y)) (Menu.single (sureOf f))).Ok :=
      hY.mix c0.le c1 hF
    have hB : (Menu.mix (1 / 2) (Menu.single (sureOf f)) (Menu.single (sureOf f))).Ok :=
      hF.mix c0.le c1 hF
    have uA : ∀ i j : (Menu.mix (1 / 2) (Menu.single (sureOf y)) (Menu.single (sureOf f))).Opt,
        i = j := fun i j => @Subsingleton.elim (Unit × Unit) _ i j
    have uB : ∀ i j : (Menu.mix (1 / 2) (Menu.single (sureOf f)) (Menu.single (sureOf f))).Opt,
        i = j := fun i j => @Subsingleton.elim (Unit × Unit) _ i j
    have e := note_sameFate hζ (w := fun _ : Ω => 1) (t := fun _ => 1) w1
      (fun _ => ⟨zero_le_one, le_rfl⟩) y f rfl rfl
    have h1 := H (Menu.single (sureOf y)) (Menu.single (sureOf f)) (1 / 2) hY hF c0 c1
    have h2 := H (Menu.single (sureOf f)) (Menu.single (sureOf y)) (1 / 2) hF hY c0 c1
    rw [hX hA uA, hX hB uB, hX hY fun _ _ => rfl, hX hF fun _ _ => rfl, one hY fun _ _ => rfl,
      one hF fun _ _ => rfl] at h1 h2
    have h3 := le_antisymm (h1.2 e.le) (h2.2 e.ge)
    have h4 := (acts_le_iff hζ w1 t0 hA hB).1 h3.le
    have h5 := (acts_le_iff hζ w1 t0 hB hA).1 h3.ge
    have s1 := (actShare_coin hζ hy).1
    have s2 := (actShare_coin hζ hy).2
    have a1 : ∑ i, actShare ζ (fun _ : Ω => 1) (fun _ => 1)
        ((Menu.mix (1 / 2) (Menu.single (sureOf y)) (Menu.single (sureOf f))).law i) =
          2 * (1 / 2) ^ ζ := by
      rw [← s1]
      exact Fintype.sum_eq_single ((), ()) fun i hi =>
        (hi (@Subsingleton.elim (Unit × Unit) _ i _)).elim
    have a2 : ∑ i, actShare ζ (fun _ : Ω => 1) (fun _ => 1)
        ((Menu.mix (1 / 2) (Menu.single (sureOf f)) (Menu.single (sureOf f))).law i) = 1 := by
      refine Eq.trans ?_ s2
      exact Fintype.sum_eq_single ((), ()) fun i hi =>
        (hi (@Subsingleton.elim (Unit × Unit) _ i _)).elim
    rw [a1, a2] at h4 h5
    exact two_half_iff.1 (le_antisymm h4 h5)
  refine ⟨⟨need _ fun hK h1 => (one hK h1).symm, ?_⟩, ⟨need _ fun _ _ => rfl, ?_⟩⟩
  · intro h M L c hM hL h0 h1
    exact (note_chanceHidden_iff hζ).1.2 h Ω (fun _ => 1) (fun _ => 1) M L _ c w1 t1 hM hL hF h0 h1
  · rintro rfl M L c hM hL h0 h1
    have hA := hM.mix h0.le h1 hF
    have hB := hL.mix h0.le h1 hF
    rw [acts_le_iff one_pos w1 t0 hA hB, acts_le_iff one_pos w1 t0 hM hL,
      Finset.sum_congr rfl fun i _ => actShare_one (hA i).2,
      Finset.sum_congr rfl fun i _ => actShare_one (hB i).2,
      Finset.sum_congr rfl fun i _ => actShare_one (hM i).2,
      Finset.sum_congr rfl fun i _ => actShare_one (hL i).2]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_le]
    show Fintype.card (M.Opt × Unit) ≤ Fintype.card (L.Opt × Unit) ↔ _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_unit, mul_one, mul_one]

/-! ### Two situations with joint waypoints -/

/-- **if only joint waypoints count, the powers do not add up**, also where goals read the acts:
with one act and one sure landing in each situation there are two ways to go on in each, but only
two in the pair.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive

The result is the negation. -/
theorem acts_not_productJoint {ζ : ℝ} (hζ : 0 < ζ) :
    ¬ AxiomProductJoint fun _ _ w t M => noteActs ζ w t M := by
  intro H
  have hM := ok_sureOf ()
  have hP : ((Menu.single (sureOf ())).prod (Menu.single (sureOf ()))).Ok := hM.prod hM
  have h : noteActs ζ (fun _ : Unit × Unit => (1 : ℝ) * 1) (fun _ => (1 : ℝ) * 1)
      ((Menu.single (sureOf ())).prod (Menu.single (sureOf ())))
      = noteActs ζ (fun _ => 1) (fun _ => 1) (Menu.single (sureOf ()))
        + noteActs ζ (fun _ => 1) (fun _ => 1) (Menu.single (sureOf ())) :=
    H Unit Unit (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) _ _ (fun _ => one_pos)
      (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) (fun _ => ⟨one_pos, le_rfl⟩) hM hM
  have t0 : ∀ _ : Unit, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have c1 : noteActs ζ (fun _ => 1) (fun _ => 1) (Menu.single (sureOf ())) = 1 / ζ := by
    show 1 / ζ * Real.logb 2 _ = _
    rw [count_acts ζ (fun _ => 1) (t := fun _ => 1) t0 hM]
    show 1 / ζ * Real.logb 2 (1 + ∑ i : Unit, actShare ζ (fun _ => 1) (fun _ => 1) (sureOf ())) = _
    simp [actShare, sureOf_self, one_add_one_eq_two, Real.logb_self_eq_one]
  have c2 : noteActs ζ (fun _ : Unit × Unit => (1 : ℝ) * 1) (fun _ => (1 : ℝ) * 1)
      ((Menu.single (sureOf ())).prod (Menu.single (sureOf ()))) = 1 / ζ := by
    show 1 / ζ * Real.logb 2 _ = _
    rw [count_acts ζ (fun _ : Unit × Unit => (1 : ℝ) * 1) (t := fun _ => (1 : ℝ) * 1)
      (fun _ => by norm_num) hP]
    show 1 / ζ * Real.logb 2 (1 + ∑ i : Unit × Unit, actShare ζ (fun _ : Unit × Unit => (1 : ℝ) * 1)
      (fun _ => (1 : ℝ) * 1) fun ω => sureOf () ω.1 * sureOf () ω.2) = _
    simp [actShare, sureOf_self, one_add_one_eq_two, Real.logb_self_eq_one]
  rw [c1, c2] at h
  linarith [one_div_pos.2 hζ]

end Pool

end SafeAgents
