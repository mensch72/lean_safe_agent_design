import Trial.GoalFree.UniqueSteps

/-!
# Power without goals: lots, choices and sure outcomes (trial, for review)

Second part of the proof that the axioms of `Situations.lean` force the metric of the published
note:

* `coin_eq_lot`: the fair lot in the place of a choice is a seen lot over the two situations with
  twice the volumes; `choice_assoc`: a choice among three does not depend on the brackets.
* `exists_one`: the choice between two sure outcomes of volume 1/2 has the power of one bit.
* `sure_volume`, `sure_delay`: the power of a sure outcome falls with the logarithm of its volume
  and in proportion to its delay. That more volume does not give more power is not an axiom: it
  follows, since a seen lot over sure outcomes can be merged into one (`sure_mean_le`, `sure_anti`).

**Status**: proved with the standard axioms only; no `sorry`. New definitions: `coinEquiv`,
`delays`, devices of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ}

/-! ### Merging outcomes -/

/-- merging outcomes does not raise power.

* `hX`, `hS`, `hT`, `hv`: `GoalFree.AxiomsShared X`; `S.Ok`; `T.Ok`; `∀ (z : T.Out), T.vol z = ∑ y,
  S.vol y * Pool.mergeBy f y z`
* `hd`: `∀ (y : S.Out), S.delay y ≤ T.delay (f y)`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws
* `f`: the new outcome for each old one, with `hv`: volumes of merged outcomes add up, `hd`: nothing
  comes earlier
* `hl`: for each plan of `T` there is a plan of `S` whose law becomes its law

The result is the inequality. -/
theorem le_of_merge (hX : AxiomsShared X) {S T : Situation} (hS : S.Ok) (hT : T.Ok)
    (f : S.Out → T.Out) (hv : ∀ z, T.vol z = ∑ y, S.vol y * mergeBy f y z)
    (hd : ∀ y, S.delay y ≤ T.delay (f y))
    (hl : ∀ i, ∃ j, ∀ z, T.menu.law i z = ∑ y, S.menu.law j y * mergeBy f y z) : X T ≤ X S := by
  refine le_of_simulated hX hS hT (mergeBy f) (mergeBy_channel f) hv (fun y z h => ?_) hl
  have : f y = z := by
    by_contra hc
    exact h (by simp [mergeBy, hc])
  exact this ▸ hd y

/-- merging everything adds up all terms.

* `[Fintype α]`: `α` is finite
* `α`: the outcomes, finitely many (implicit)
* `g`: the terms
* `z`: the one outcome that is left

The result is the equation. -/
theorem sum_mergeBy_unit {α : Type} [Fintype α] (g : α → ℝ) (z : Unit) :
    ∑ y, g y * mergeBy (fun _ : α => ()) y z = ∑ y, g y :=
  Finset.sum_congr rfl fun y _ => by simp [mergeBy]

/-! ### Fair lots, choices -/

/-- the outcomes of a seen lot over two situations, each followed by a sure outcome, under the names
of the outcomes of a choice.

* `e`: an element of `U.Out ≃ Unit`
* `S`, `T`: the two situations
* `U`: the situation that follows, with `e`: it has one outcome

The result is the renaming. -/
def coinEquiv (S T U : Situation) (e : U.Out ≃ Unit) :
    (Σ b : Bool, ((cond b S T).andThen U).Out) ≃ S.Out ⊕ T.Out where
  toFun z := match z with
    | ⟨true, (y, _)⟩ => Sum.inl y
    | ⟨false, (y, _)⟩ => Sum.inr y
  invFun := Sum.elim (fun y => ⟨true, (y, e.symm ())⟩) fun y => ⟨false, (y, e.symm ())⟩
  left_inv := by
    rintro ⟨_ | _, y, u⟩
    · exact congrArg (fun u => (⟨false, (y, u)⟩ : Σ b : Bool, ((cond b S T).andThen U).Out))
        (e.symm_apply_apply u)
    · exact congrArg (fun u => (⟨true, (y, u)⟩ : Σ b : Bool, ((cond b S T).andThen U).Out))
        (e.symm_apply_apply u)
  right_inv := by rintro (y | y) <;> rfl

/-- the chances of a fair lot are positive. -/
theorem half_pos_lot : ∀ _ : Bool, (0 : ℝ) < 1 / 2 := fun _ => by norm_num

/-- the chances of a fair lot add up to 1. -/
theorem half_sum_lot : ∑ _ : Bool, (1 / 2 : ℝ) = 1 := by simp

/-- two situations, one for each result of a lot with two results, have their laws.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws
* `b`: the result of the lot

The result is the property. -/
theorem ok_cond {S T : Situation} (hS : S.Ok) (hT : T.Ok) (b : Bool) : (cond b S T).Ok := by
  cases b
  exacts [hT, hS]

/-- **the fair lot in the place of a choice is a seen lot** over the two situations with twice the
volumes.

* `hX`, `hS`, `hT`: `GoalFree.AxiomsShared X`; `S.Ok`; `T.Ok`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws

The result is the equation; twice the volumes means that a sure outcome of volume 2 follows. -/
theorem coin_eq_lot (hX : AxiomsShared X) {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    X (S.coin T) = X (lot (fun _ : Bool => 1 / 2) fun b => (cond b S T).andThen (sure 2 0)) := by
  have h2 : (sure 2 0).Ok := ok_sure two_pos le_rfl
  refine eq_of_relabel hX (ok_lot half_pos_lot half_sum_lot fun b => (ok_cond hS hT b).andThen h2)
    (hS.coin hT) (coinEquiv S T (sure 2 0) (Equiv.refl _)) ?_ ?_ ?_ ?_
  · rintro ⟨_ | _, y, u⟩
    · show T.vol y = 1 / 2 * (T.vol y * 2)
      ring
    · show S.vol y = 1 / 2 * (S.vol y * 2)
      ring
  · rintro ⟨_ | _, y, u⟩
    · show T.delay y = T.delay y + 0
      rw [add_zero]
    · show S.delay y = S.delay y + 0
      rw [add_zero]
  · rintro ⟨i, j⟩
    refine ⟨fun b => match b with
      | true => (i, fun _ => ())
      | false => (j, fun _ => ()), ?_⟩
    rintro ⟨_ | _, y, u⟩
    · show T.menu.law j y / 2 = 1 / 2 * (T.menu.law j y * 1)
      ring
    · show S.menu.law i y / 2 = 1 / 2 * (S.menu.law i y * 1)
      ring
  · intro j
    refine ⟨((j true).1, (j false).1), ?_⟩
    rintro ⟨_ | _, y, u⟩
    · show 1 / 2 * (T.menu.law (j false).1 y * 1) = T.menu.law (j false).1 y / 2
      ring
    · show 1 / 2 * (S.menu.law (j true).1 y * 1) = S.menu.law (j true).1 y / 2
      ring

/-- a choice among three situations does not depend on the brackets.

* `hX`, `hS`, `hT`, `hU`: `GoalFree.AxiomsShared X`; `S.Ok`; `T.Ok`; `U.Ok`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `S`, `T`, `U`: the situations (implicit), with `hS`, `hT`, `hU`: their laws

The result is the equation. -/
theorem choice_assoc (hX : AxiomsShared X) {S T U : Situation} (hS : S.Ok) (hT : T.Ok)
    (hU : U.Ok) : X (S.choice (T.choice U)) = X ((S.choice T).choice U) := by
  refine eq_of_relabel hX ((hS.choice hT).choice hU) (hS.choice (hT.choice hU))
    (Equiv.sumAssoc _ _ _) ?_ ?_ ?_ ?_
  · rintro ((y | y) | y) <;> rfl
  · rintro ((y | y) | y) <;> rfl
  · intro i
    refine ⟨(Equiv.sumAssoc _ _ _).symm i, ?_⟩
    rcases i with i | i | i <;> rintro ((y | y) | y) <;> rfl
  · intro i
    refine ⟨Equiv.sumAssoc _ _ _ i, ?_⟩
    rcases i with (i | i) | i <;> rintro ((y | y) | y) <;> rfl

/-- a lot over situations of the same power has this power.

* `[Fintype C]`: `C` is finite
* `hX`, `h0`, `h1`, `hS`: `GoalFree.AxiomsShared X`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c :
  C), (S c).Ok`
* `h`: `∀ (c : C), X (S c) = x`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: positive, `h1`: of sum 1
* `S`: the situation after each result (implicit), with `hS`: their laws
* `x`: the common power (implicit), with `h`: it is one

The result is the equation. -/
theorem lot_same (hX : AxiomsShared X) {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Situation}
    (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) {x : ℝ} (h : ∀ c, X (S c) = x) :
    X (lot γ S) = x := by
  obtain ⟨φ, hφ, H⟩ := hX.seenLot
  refine hφ.injective ?_
  rw [H C γ S h0 h1 hS]
  simp only [h, ← Finset.sum_mul, h1, one_mul]

/-- **some situation has the power of one bit**: the choice between two sure outcomes of volume 1/2.

* `hX`: `GoalFree.GoalFreeAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result is the existence. -/
theorem exists_one (hX : GoalFreeAxioms X) : ∃ S : Situation, S.Ok ∧ X S = 1 := by
  have hh : (sure (1 / 2) 0).Ok := ok_sure (by norm_num) le_rfl
  refine ⟨_, hh.choice hh, ?_⟩
  have e := hX.lotForChoice _ _ hh hh
  rw [coin_eq_lot hX.toAxiomsShared hh hh,
    lot_same hX.toAxiomsShared (x := 0) half_pos_lot half_sum_lot
      (fun b => (ok_cond hh hh b).andThen (ok_sure two_pos le_rfl)) ?_] at e
  · linarith
  · intro b
    have : cond b (sure (1 / 2) 0) (sure (1 / 2) 0) = sure (1 / 2) 0 := by cases b <;> rfl
    rw [this, hX.oneAfterOther _ _ hh (ok_sure two_pos le_rfl),
      ← sure_andThen hX.toAxiomsShared (by norm_num) two_pos le_rfl le_rfl]
    norm_num
    exact sureWorld_of hX.toAxiomsShared

/-! ### Sure outcomes: volumes -/

/-- a lot over sure outcomes is a situation.

* `[Fintype C]`: `C` is finite
* `h0`, `h1`, `ha`: `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C), 0 < a c`
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: positive, `h1`: of sum 1
* `a`: the volumes (implicit), with `ha`: positive

The result is the property. -/
theorem ok_sure_lot {C : Type} [Fintype C] {γ a : C → ℝ} (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1)
    (ha : ∀ c, 0 < a c) : (lot γ fun c => sure (a c) 0).Ok :=
  ok_lot h0 h1 fun c => ok_sure (ha c) le_rfl

/-- a seen lot over sure outcomes gives at least the power of one sure outcome of the mean volume.

* `[Fintype C]`: `C` is finite
* `hX`, `h0`, `h1`, `ha`: `GoalFree.AxiomsShared X`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c :
  C), 0 < a c`
* `hb`: `∑ c, γ c * a c = b`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: positive, `h1`: of sum 1
* `a`: the volumes (implicit), with `ha`: positive
* `b`: their mean (implicit), with `hb`: it is the mean

The result is the inequality. -/
theorem sure_mean_le (hX : AxiomsShared X) {C : Type} [Fintype C] {γ a : C → ℝ}
    (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1) (ha : ∀ c, 0 < a c) {b : ℝ}
    (hb : ∑ c, γ c * a c = b) : X (sure b 0) ≤ X (lot γ fun c => sure (a c) 0) := by
  have hb0 : 0 < b := by
    rw [← hb]
    have : Nonempty C := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      simp at h1
    exact Finset.sum_pos (fun c _ => mul_pos (h0 c) (ha c)) Finset.univ_nonempty
  refine le_of_merge hX (ok_sure_lot h0 h1 ha) (ok_sure hb0 le_rfl) (fun _ => ()) (fun z => ?_)
    (fun _ => le_rfl) fun _ => ⟨fun _ => (), fun z => ?_⟩
  · refine Eq.trans ?_
      (sum_mergeBy_unit (fun y : (Σ c, (sure (a c) 0).Out) => γ y.1 * a y.1) z).symm
    rw [Fintype.sum_sigma]
    exact hb.symm.trans
      (Finset.sum_congr rfl fun c _ => (Fintype.sum_unique fun _ : Unit => γ c * a c).symm)
  · refine Eq.trans ?_
      (sum_mergeBy_unit (fun y : (Σ c, (sure (a c) 0).Out) => γ y.1 * 1) z).symm
    rw [Fintype.sum_sigma]
    exact h1.symm.trans (Finset.sum_congr rfl fun c _ =>
      ((Fintype.sum_unique fun _ : Unit => γ c * 1).trans (mul_one _)).symm)

/-- doubling the volume `n` times.

* `hX`, `ha`: `GoalFree.AxiomsShared X`; `0 < a`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `a`: the volume (implicit), with `ha`: positive
* `n`: how often it is doubled

The result is the equation. -/
theorem sure_pow (hX : AxiomsShared X) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    X (sure (a * 2 ^ n) 0) = X (sure a 0) + n * X (sure 2 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := sure_andThen hX (mul_pos ha (pow_pos two_pos n)) two_pos le_rfl (le_refl 0)
    rw [add_zero, ih, mul_assoc, ← pow_succ] at this
    rw [this]
    push_cast
    ring

/-- a sure outcome of larger volume does not give more power, if twice the volume does not.

* `hX`, `h2`, `ha`, `hab`: `GoalFree.AxiomsShared X`; `X (GoalFree.sure 2 0) ≤ 0`; `0 < a`; `a ≤ b`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms, `h2`: a sure outcome of volume
  2 has a power of at most 0
* `a`, `b`: the volumes (implicit), with `ha`: positive, `hab`: `b` is not smaller

The result is the inequality. -/
theorem sure_anti (hX : AxiomsShared X) (h2 : X (sure 2 0) ≤ 0) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : X (sure b 0) ≤ X (sure a 0) := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b / a) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ ha, mul_comm] at hn
  set d := a * 2 ^ n with hd
  have hda : 0 < d - a := by linarith
  have h0 : ∀ c : Bool, 0 < cond c ((d - b) / (d - a)) ((b - a) / (d - a)) := by
    rintro (_ | _)
    exacts [div_pos (by linarith) hda, div_pos (by linarith) hda]
  have h1 : ∑ c : Bool, cond c ((d - b) / (d - a)) ((b - a) / (d - a)) = 1 := by
    rw [Fintype.sum_bool]
    show (d - b) / (d - a) + (b - a) / (d - a) = 1
    rw [← add_div, div_eq_one_iff_eq hda.ne']
    ring
  have hp : ∀ c : Bool, 0 < cond c a d := by
    rintro (_ | _)
    exacts [mul_pos ha (pow_pos two_pos n), ha]
  refine (sure_mean_le hX h0 h1 hp (b := b) ?_).trans ?_
  · rw [Fintype.sum_bool]
    show (d - b) / (d - a) * a + (b - a) / (d - a) * d = b
    field_simp
    ring
  · obtain ⟨φ, hφ, H⟩ := hX.seenLot
    refine hφ.le_iff_le.1 ?_
    rw [H _ _ _ h0 h1 fun c => ok_sure (hp c) le_rfl]
    have key : ∀ c : Bool, φ (X (sure (cond c a d) 0)) ≤ φ (X (sure a 0)) := by
      rintro (_ | _)
      · refine hφ.monotone ?_
        show X (sure d 0) ≤ _
        rw [hd, sure_pow hX ha]
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (neg_nonneg.2 h2)
        linarith
      · exact le_rfl
    calc _ ≤ ∑ c : Bool, cond c ((d - b) / (d - a)) ((b - a) / (d - a)) * φ (X (sure a 0)) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (key c) (h0 c).le
      _ = _ := by rw [← Finset.sum_mul, h1, one_mul]

/-- **the power of a sure outcome falls with the logarithm of its volume.**

* `hX`, `h2`, `ha`: `GoalFree.AxiomsShared X`; `X (GoalFree.sure 2 0) ≤ 0`; `0 < a`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms, `h2`: a sure outcome of volume
  2 has a power of at most 0
* `a`: the volume (implicit), with `ha`: positive

The result is the equation; the factor is the power of a sure outcome of volume 2. -/
theorem sure_volume (hX : AxiomsShared X) (h2 : X (sure 2 0) ≤ 0) {a : ℝ} (ha : 0 < a) :
    X (sure a 0) = X (sure 2 0) * Real.logb 2 a := by
  obtain ⟨k, _, hk⟩ := Steerability.monotone_additive_linear ⊤
    (ω := fun x => -X (sure (2 ^ (x : ℝ)) 0)) (fun x y hxy => neg_le_neg
      (sure_anti hX h2 (Real.rpow_pos_of_pos two_pos _)
        (Real.rpow_le_rpow_of_exponent_le one_le_two hxy))) fun x y => by
    have := sure_andThen hX (Real.rpow_pos_of_pos two_pos (x : ℝ))
      (Real.rpow_pos_of_pos two_pos (y : ℝ)) le_rfl (le_refl 0)
    rw [← Real.rpow_add two_pos, add_zero] at this
    show -X (sure (2 ^ ((x : ℝ) + y)) 0) = _
    rw [this]
    ring
  have e1 := hk ⟨1, trivial⟩
  have e2 := hk ⟨Real.logb 2 a, trivial⟩
  simp only [Real.rpow_one, mul_one] at e1
  simp only [Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1) ha] at e2
  rw [← e1] at e2
  linarith

/-! ### Sure outcomes: delays -/

/-- the delays: the reals that are not negative; sums of delays are delays. -/
def delays : AddSubsemigroup ℝ where
  carrier := Set.Ici 0
  add_mem' := fun {_ _} ha hb => Set.mem_Ici.2 (add_nonneg (Set.mem_Ici.1 ha) (Set.mem_Ici.1 hb))

/-- a sure outcome that comes later does not give more power.

* `hX`, `hδ`, `h`: `GoalFree.AxiomsShared X`; `0 ≤ δ`; `δ ≤ ε`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `δ`, `ε`: the delays (implicit), with `hδ`: not negative, `h`: `ε` is not shorter

The result is the inequality. -/
theorem sure_later (hX : AxiomsShared X) {δ ε : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ ε) :
    X (sure 1 ε) ≤ X (sure 1 δ) := by
  have e : ∀ z : Unit, (1 : ℝ) = ∑ y : Unit, 1 * mergeBy (Equiv.refl Unit) y z := fun z =>
    (sum_mergeBy (Equiv.refl Unit) (fun _ => (1 : ℝ)) z).symm
  exact le_of_merge hX (ok_sure one_pos hδ) (ok_sure one_pos (hδ.trans h)) (Equiv.refl Unit) e
    (fun _ => h) fun _ => ⟨(), e⟩

/-- **the power of a sure outcome falls in proportion to its delay.**

* `hX`: `GoalFree.AxiomsShared X`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms

The result is the existence of the rate `ρ ≥ 0`. -/
theorem sure_delay (hX : AxiomsShared X) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ δ, 0 ≤ δ →
    X (sure 1 δ) = -(ρ * δ) := by
  have add : ∀ x y : delays, -X (sure 1 ((x + y : delays) : ℝ))
      = -X (sure 1 (x : ℝ)) + -X (sure 1 (y : ℝ)) := fun x y => by
    have := sure_andThen hX one_pos one_pos (Set.mem_Ici.1 x.2) (Set.mem_Ici.1 y.2)
    rw [one_mul] at this
    show -X (sure 1 ((x : ℝ) + y)) = _
    rw [this]
    ring
  obtain ⟨ρ, hρ, h⟩ := Steerability.monotone_additive_linear delays
    (ω := fun x => -X (sure 1 (x : ℝ)))
    (fun x y hxy => neg_le_neg (sure_later hX (Set.mem_Ici.1 x.2) hxy)) add
  refine ⟨ρ, hρ, fun δ hδ => ?_⟩
  have := h ⟨δ, Set.mem_Ici.2 hδ⟩
  simp only at this
  linarith

end GoalFree

end SafeAgents
