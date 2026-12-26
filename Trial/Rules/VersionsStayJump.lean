import Trial.Rules.VersionsStay

/-!
# A chance without discount may jump: a room with a door that opens ever more rarely

A robot is in a room. At each step it opens the door with the chance `x`, and the play ends badly;
else it stays, and the same situation comes back. An overseer has nothing to choose. For every
`x > 0` the play ends badly for sure (`leak_pos`), however small `x` is, but for `x = 0` it never
does (`leak_zero`). So the best chance that the play never ends badly is not continuous at `x = 0`
(`leak_jump`), although the play obeys its laws (`leak_ok`). It is continuous where `x` keeps a
fixed least value (`Trial/Rules/VersionsStayCont.lean`), since then the parameter does not change
what is possible.

Definition: `leak`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmax)

/-- **The room with the door.** The situation `true` is the room, `false` is the bad end; the
parameter is the chance that the door opens in one step.

The result is a play in which nothing can be chosen. -/
noncomputable def leak : StayGame Bool Unit (Set.Icc (0 : ℝ) 1) where
  on := Finset.univ
  ends := fun s => !s
  good := fun _ => false
  menu := fun _ => [()]
  next := fun x _ f _ => x.1 * f false + (1 - x.1) * f true

/-- **It obeys the laws.** -/
theorem leak_ok : leak.Ok where
  menu_ne := fun _ _ _ => List.cons_ne_nil _ _
  lin := fun x _ _ _ _ _ c f g => by
    show x.1 * (c * f false + g false) + (1 - x.1) * (c * f true + g true) =
      c * (x.1 * f false + (1 - x.1) * f true) + (x.1 * g false + (1 - x.1) * g true)
    ring
  one := fun x _ _ _ _ _ => by
    show x.1 * 1 + (1 - x.1) * 1 = 1
    ring
  mono := fun x _ _ _ _ _ f g h => add_le_add
    (mul_le_mul_of_nonneg_left (h false (Finset.mem_univ _)) x.2.1)
    (mul_le_mul_of_nonneg_left (h true (Finset.mem_univ _)) (sub_nonneg.2 x.2.2))
  cont := fun _ _ _ _ _ f h =>
    (continuous_subtype_val.mul (h false (Finset.mem_univ _))).add
      ((continuous_const.sub continuous_subtype_val).mul (h true (Finset.mem_univ _)))

/-- After `k + 1` steps the play has not ended badly with the chance `(1 − x)^k`.

* `x`, `k`: the chance that the door opens in one step, and the number of steps

The result is an equation. -/
theorem leak_within (x : Set.Icc (0 : ℝ) 1) (k : ℕ) :
    leak.within x (k + 1) true = (1 - x.1) ^ k := by
  have h : ∀ k, leak.within x (k + 1) false = 0 := fun _ => rfl
  induction k with
  | zero =>
    show x.1 * 1 + (1 - x.1) * 1 = _
    rw [pow_zero]
    ring
  | succ k ih =>
    show x.1 * leak.within x (k + 1) false + (1 - x.1) * leak.within x (k + 1) true = _
    rw [h, ih, pow_succ]
    ring

/-- **If the door never opens, the play never ends badly.** -/
theorem leak_zero : leak.stay ⟨0, le_rfl, zero_le_one⟩ true = 1 := by
  refine le_antisymm (StayGame.stay_range leak_ok _ true (Finset.mem_univ _)).2
    (le_ciInf fun k => ?_)
  cases k with
  | zero => exact le_rfl
  | succ k =>
    rw [leak_within]
    simp

/-- **If it opens with any positive chance, the play ends badly for sure.**

* `x`, `hx`: the chance that the door opens in one step; it is positive

The result: the chance that the play never ends badly is 0. -/
theorem leak_pos (x : Set.Icc (0 : ℝ) 1) (hx : 0 < x.1) : leak.stay x true = 0 := by
  refine le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 x.2.2)
    (by linarith)) fun k => ?_) (StayGame.stay_range leak_ok _ true (Finset.mem_univ _)).1
  rw [← leak_within]
  exact StayGame.stay_le_within leak_ok x (k + 1) (Finset.mem_univ _)

/-- **So the chance jumps**: it is not a continuous function of the chance that the door opens. -/
theorem leak_jump : ¬ Continuous fun x => leak.stay x true := by
  intro h
  have h1 : Filter.Tendsto (fun n : ℕ => (⟨1 / ((n : ℝ) + 1), by positivity, by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩ : Set.Icc (0 : ℝ) 1)) Filter.atTop
      (nhds ⟨0, le_rfl, zero_le_one⟩) :=
    tendsto_subtype_rng.2 tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := (h.tendsto _).comp h1
  have h3 : ((fun x => leak.stay x true) ∘ fun n : ℕ => (⟨1 / ((n : ℝ) + 1), by positivity, by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩ : Set.Icc (0 : ℝ) 1)) = fun _ => 0 :=
    funext fun n => leak_pos _ (by show (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity)
  rw [h3, leak_zero] at h2
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h2)

end SafeAgents.Constrained
