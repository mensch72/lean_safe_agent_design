import SafeAgents.Power.RandCountIff

/-!
# A count in which goals that are alike add less

In the present count each goal adds its own number, whatever other goals there are. Here goals may
be alike. Each goal has a share `a f ≥ 0` in each of finitely many features `f`, and its shares add
up to 1. For each feature only the goal counts that is best at it:

`V = 1 + ∑_f max_y a_y(f) c_y`, where `c_y` is what the goal `y` adds in the present count.

* `likeCount_eq_timeCount`: If no two goals share a feature this is the present count.
* `likeCount_same`: If all goals have the same shares it is 1 plus the greatest `c_y`: only the best
  goal counts.
* `likeCount_bounds`: It always lies between these two.
* `likeCount_mono`, `likeCount_cons_bounds`: It never falls if a goal gets better or if one is
  added.
* `likeCount_pair_iff`: Two goals add up exactly if they share no feature.
* `likeCount_cons_alone`, `likeCount_adds_less`: A goal that shares no feature with the others adds
  what it adds at present. In general a goal adds the less, the more others there are.

Which of the axioms on the count hold is in `Trial/Power/VersionsLikenessAxioms.lean`.
-/

namespace SafeAgents

open MeasureTheory

/-! ### The count -/

/-- **a goal with its shares in the features.**

* `F`: the features

The result is the type of the pairs of the shares and the data of the waypoint. -/
abbrev LikeWay (F : Type) : Type := (F → ℝ) × TimeDatum

/-- **shares**: they are not negative and add up to 1.

* `F`, `[Fintype F]`: the features, finitely many
* `a`: the share in each feature

The result is a proposition, the conjunction of the fields. -/
structure IsShares {F : Type} [Fintype F] (a : F → ℝ) : Prop where
  /-- no share is negative -/
  nonneg : ∀ f, 0 ≤ a f
  /-- the shares add up to 1 -/
  sum_one : ∑ f, a f = 1

/-- what a waypoint adds in the present count.

* `ζ`: the exponent
* `ω`: the discount rate
* `e`: the waypoint

The result is a real. -/
noncomputable def wayAdds (ζ ω : ℝ) (e : TimeDatum) : ℝ :=
  termReal ζ (e.act * e.vol) (laplace ω e.law) * e.later

/-- **what the goal that is best at a feature adds through it.**

* `F`: the features (implicit)
* `ζ`: the exponent
* `ω`: the discount rate
* `f`: the feature
* `m`: the goals with their shares

The result is the greatest product of a goal's share in `f` and what it adds at present; without
goals it is 0. -/
noncomputable def topShare {F : Type} (ζ ω : ℝ) (f : F) (m : Multiset (LikeWay F)) : ℝ :=
  (m.map fun e => e.1 f * wayAdds ζ ω e.2).fold max 0

/-- **the count in which goals that are alike add less.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`: the exponent
* `ω`: the discount rate
* `m`: the goals with their shares

The result is `1 + ∑_f max_y a_y(f) c_y`. -/
noncomputable def likeCount {F : Type} [Fintype F] (ζ ω : ℝ) (m : Multiset (LikeWay F)) : ℝ :=
  1 + ∑ f, topShare ζ ω f m

/-- goals that are fit for the count: shares and good data.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `m`: the goals with their shares

The result is a proposition. -/
def AllFit {F : Type} [Fintype F] (m : Multiset (LikeWay F)) : Prop :=
  ∀ e ∈ m, IsShares e.1 ∧ e.2.Good

variable {F : Type} {ζ ω : ℝ}

/-- what a good waypoint adds is not negative.

* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hω`: it is not negative
* `e`: the waypoint (implicit)
* `he`: its data are good

The result is the inequality. -/
theorem wayAdds_nonneg (hω : 0 ≤ ω) {e : TimeDatum} (he : e.Good) : 0 ≤ wayAdds ζ ω e :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_pos he.act_pos he.vol_pos).le _)
    (Real.rpow_nonneg (laplace_mem hω he.wait).1 _)) (zero_le_one.trans he.one_le)

/-- one more goal: the feature goes to it or stays with the best of the others.

* `F`: the features (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `f`: the feature
* `e`, `m`: the goal, and the others

The result is the equation. -/
theorem topShare_cons (f : F) (e : LikeWay F) (m : Multiset (LikeWay F)) :
    topShare ζ ω f (e ::ₘ m) = max (e.1 f * wayAdds ζ ω e.2) (topShare ζ ω f m) := by
  rw [topShare, Multiset.map_cons, Multiset.fold_cons_left]
  rfl

/-- without goals nothing is added.

* `F`: the features (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `f`: the feature

The result is the equation. -/
theorem topShare_zero (f : F) : topShare ζ ω f (0 : Multiset (LikeWay F)) = 0 := rfl

/-- what is added through a feature is not negative.

* `F`: the features (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `f`: the feature
* `m`: the goals

The result is the inequality. -/
theorem topShare_nonneg (f : F) (m : Multiset (LikeWay F)) : 0 ≤ topShare ζ ω f m := by
  induction m using Multiset.induction_on with
  | empty => exact le_rfl
  | cons e m ih => exact (topShare_cons f e m).symm ▸ ih.trans (le_max_right _ _)

/-- with more goals no less is added through a feature.

* `F`: the features (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `f`: the feature
* `m`, `n`: the goals, and the further goals

The result is the inequality. -/
theorem topShare_le_add (f : F) (m n : Multiset (LikeWay F)) :
    topShare ζ ω f m ≤ topShare ζ ω f (m + n) := by
  induction m using Multiset.induction_on with
  | empty => exact topShare_nonneg f _
  | cons e m ih =>
    rw [Multiset.cons_add, topShare_cons, topShare_cons]
    exact max_le_max_left _ ih

variable [Fintype F]

/-- one more goal, summed over the features.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `e`, `m`: the goal, and the others

The result is the equation. -/
theorem likeCount_cons (e : LikeWay F) (m : Multiset (LikeWay F)) : likeCount ζ ω (e ::ₘ m)
    = 1 + ∑ f, max (e.1 f * wayAdds ζ ω e.2) (topShare ζ ω f m) := by
  simp only [likeCount, topShare_cons]

/-- the shares of a goal divide up what it adds.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `a`: the shares (implicit)
* `ha`: they are not negative and add up to 1
* `c`: what the goal adds

The result is the equation. -/
theorem sum_shares {a : F → ℝ} (ha : IsShares a) (c : ℝ) : ∑ f, a f * c = c := by
  rw [← Finset.sum_mul, ha.sum_one, one_mul]

/-! ### What one goal adds -/

/-- **one more goal never lowers the count, and it adds at most what it adds at present.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hω`: it is not negative
* `e`: the goal (implicit)
* `he`: they are shares, with good data
* `m`: the others

The result is the pair of inequalities. -/
theorem likeCount_cons_bounds (hω : 0 ≤ ω) {e : LikeWay F} (he : IsShares e.1 ∧ e.2.Good)
    (m : Multiset (LikeWay F)) : likeCount ζ ω m ≤ likeCount ζ ω (e ::ₘ m) ∧
      likeCount ζ ω (e ::ₘ m) ≤ likeCount ζ ω m + wayAdds ζ ω e.2 := by
  have hc := wayAdds_nonneg (ζ := ζ) hω he.2
  rw [likeCount_cons]
  refine ⟨add_le_add_right (Finset.sum_le_sum fun f _ => le_max_right _ _) 1, ?_⟩
  rw [likeCount, add_assoc, ← sum_shares he.1 (wayAdds ζ ω e.2), ← Finset.sum_add_distrib]
  refine add_le_add_right (Finset.sum_le_sum fun f _ => ?_) 1
  rw [sum_shares he.1]
  exact max_le (le_add_of_nonneg_left (topShare_nonneg f m))
    (le_add_of_nonneg_right (mul_nonneg (he.1.nonneg f) hc))

/-- **the more other goals there are, the less a goal adds.** This is what is left in general of the
axiom that goals are counted one by one.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `e`: the goal
* `m`, `n`: the other goals, and further ones

The result is the inequality of the two differences. -/
theorem likeCount_adds_less (e : LikeWay F) (m n : Multiset (LikeWay F)) :
    likeCount ζ ω (e ::ₘ (m + n)) - likeCount ζ ω (m + n)
      ≤ likeCount ζ ω (e ::ₘ m) - likeCount ζ ω m := by
  rw [likeCount_cons, likeCount_cons, likeCount, likeCount, add_sub_add_left_eq_sub,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun f _ => ?_
  have h := topShare_le_add (ζ := ζ) (ω := ω) f m n
  rcases max_cases (e.1 f * wayAdds ζ ω e.2) (topShare ζ ω f (m + n)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    linarith [le_max_left (e.1 f * wayAdds ζ ω e.2) (topShare ζ ω f m)]
  · rw [h1, sub_self]
    exact sub_nonneg.2 (le_max_right _ _)

/-- **a goal that shares no feature with the others adds what it adds at present.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hω`: it is not negative
* `e`: the goal (implicit)
* `he`: they are shares, with good data
* `m`: the others (implicit)
* `h`: none of them shares a feature with `e`

The result is the equation. -/
theorem likeCount_cons_alone (hω : 0 ≤ ω) {e : LikeWay F} (he : IsShares e.1 ∧ e.2.Good)
    {m : Multiset (LikeWay F)} (h : ∀ x ∈ m, ∀ f, e.1 f = 0 ∨ x.1 f = 0) :
    likeCount ζ ω (e ::ₘ m) = likeCount ζ ω m + wayAdds ζ ω e.2 := by
  have hc := wayAdds_nonneg (ζ := ζ) hω he.2
  have h0 : ∀ f, (∀ x ∈ m, x.1 f = 0) → topShare ζ ω f m = 0 := fun f => by
    induction m using Multiset.induction_on with
    | empty => exact fun _ => rfl
    | cons x m ih =>
      intro h1
      rw [topShare_cons, h1 x (Multiset.mem_cons_self x m), zero_mul,
        ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
          fun y hy => h1 y (Multiset.mem_cons_of_mem hy), max_self]
  have key : ∀ f, max (e.1 f * wayAdds ζ ω e.2) (topShare ζ ω f m)
      = topShare ζ ω f m + e.1 f * wayAdds ζ ω e.2 := fun f => by
    by_cases hf : e.1 f = 0
    · rw [hf, zero_mul, add_zero, max_eq_right (topShare_nonneg f m)]
    · rw [h0 f fun x hx => (h x hx f).resolve_left hf, zero_add,
        max_eq_left (mul_nonneg (he.1.nonneg f) hc)]
  rw [likeCount_cons, likeCount, add_assoc]
  simp only [key]
  rw [Finset.sum_add_distrib, sum_shares he.1]

/-- **the count never falls if a goal gets better.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `a`: the shares of the goal (implicit)
* `ha`: they are shares
* `e`, `e'`: its data before and after (implicit)
* `h`: it adds no less at present
* `m`: the other goals

The result is the inequality. -/
theorem likeCount_mono {a : F → ℝ} (ha : IsShares a) {e e' : TimeDatum}
    (h : wayAdds ζ ω e ≤ wayAdds ζ ω e') (m : Multiset (LikeWay F)) :
    likeCount ζ ω ((a, e) ::ₘ m) ≤ likeCount ζ ω ((a, e') ::ₘ m) := by
  rw [likeCount_cons, likeCount_cons]
  exact add_le_add_right (Finset.sum_le_sum fun f _ =>
    max_le_max_right _ (mul_le_mul_of_nonneg_left h (ha.nonneg f))) 1

/-! ### Between the best goal and the present count -/

/-- **no two goals share a feature.**

* `F`: the features (implicit)
* `m`: the goals with their shares

The result is a proposition: for each goal and each other one, one of them has no share in a given
feature. -/
def NoneAlike {F : Type} (m : Multiset (LikeWay F)) : Prop :=
  ∀ e n, m = e ::ₘ n → ∀ x ∈ n, ∀ f, e.1 f = 0 ∨ x.1 f = 0

/-- **if no two goals share a feature this is the present count.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hω`: it is not negative
* `m`: the goals (implicit)
* `hm`: they are shares, with good data
* `h`: no two share a feature

The result is the equation. -/
theorem likeCount_eq_timeCount (hω : 0 ≤ ω) {m : Multiset (LikeWay F)} (hm : AllFit m)
    (h : NoneAlike m) : likeCount ζ ω m = timeCount ζ ω (m.map Prod.snd) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, timeCount_zero, likeCount]
    simp only [topShare_zero, Finset.sum_const_zero, add_zero]
  | cons e m ih =>
    have h1 : NoneAlike m := fun x n hn y hy => h x (e ::ₘ n) (by rw [hn, Multiset.cons_swap]) y
      (Multiset.mem_cons_of_mem hy)
    rw [likeCount_cons_alone hω (hm e (Multiset.mem_cons_self e m)) (h e m rfl),
      ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx)) h1, Multiset.map_cons, timeCount_cons,
      add_comm]
    rfl

/-- **if all goals have the same shares only the best goal counts.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `a`: the shares of all goals (implicit)
* `ha`: they are shares
* `m`: the data of the goals

The result is the equation; the last term is the greatest number that a goal adds at present. -/
theorem likeCount_same {a : F → ℝ} (ha : IsShares a) (m : Multiset TimeDatum) :
    likeCount ζ ω (m.map fun e => (a, e)) = 1 + (m.map (wayAdds ζ ω)).fold max 0 := by
  have key : ∀ f, topShare ζ ω f (m.map fun e => (a, e))
      = a f * (m.map (wayAdds ζ ω)).fold max 0 := fun f => by
    induction m using Multiset.induction_on with
    | empty => exact (mul_zero _).symm
    | cons e m ih =>
      rw [Multiset.map_cons, topShare_cons, ih, Multiset.map_cons, Multiset.fold_cons_left,
        mul_max_of_nonneg _ _ (ha.nonneg f)]
  simp only [likeCount, key, sum_shares ha]

/-- **the count lies between that of the best goal and the present one.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hω`: it is not negative
* `m`: the goals (implicit)
* `hm`: they are shares, with good data

The result is the pair: the bound from below by each single goal, and the bound from above. -/
theorem likeCount_bounds (hω : 0 ≤ ω) {m : Multiset (LikeWay F)} (hm : AllFit m) :
    (∀ e ∈ m, 1 + wayAdds ζ ω e.2 ≤ likeCount ζ ω m) ∧
      likeCount ζ ω m ≤ timeCount ζ ω (m.map Prod.snd) := by
  constructor
  · intro e he
    obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem he
    rw [likeCount_cons]
    refine add_le_add_right ((sum_shares (hm e he).1 _).symm.le.trans
      (Finset.sum_le_sum fun f _ => le_max_left _ _)) 1
  · induction m using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, timeCount_zero, likeCount]
      simp only [topShare_zero, Finset.sum_const_zero, add_zero, le_refl]
    | cons e m ih =>
      rw [Multiset.map_cons, timeCount_cons, add_comm]
      exact (likeCount_cons_bounds hω (hm e (Multiset.mem_cons_self e m)) m).2.trans
        (add_le_add_left (ih fun x hx => hm x (Multiset.mem_cons_of_mem hx)) _)

/-- **two goals add up exactly if they share no feature.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `e`, `x`: the two goals (implicit)
* `he`, `hx`: both have shares
* `h1`, `h2`: each adds something at present

The result is the equivalence. -/
theorem likeCount_pair_iff {e x : LikeWay F} (he : IsShares e.1) (hx : IsShares x.1)
    (h1 : 0 < wayAdds ζ ω e.2) (h2 : 0 < wayAdds ζ ω x.2) :
    likeCount ζ ω (e ::ₘ x ::ₘ 0) = 1 + wayAdds ζ ω e.2 + wayAdds ζ ω x.2 ↔
      ∀ f, e.1 f = 0 ∨ x.1 f = 0 := by
  have p1 := fun f => mul_nonneg (he.nonneg f) h1.le
  have p2 := fun f => mul_nonneg (hx.nonneg f) h2.le
  have e1 : likeCount ζ ω (e ::ₘ x ::ₘ 0)
      = 1 + ∑ f, max (e.1 f * wayAdds ζ ω e.2) (x.1 f * wayAdds ζ ω x.2) := by
    simp only [likeCount_cons, topShare_cons, topShare_zero, max_eq_left (p2 _)]
  have e2 : wayAdds ζ ω e.2 + wayAdds ζ ω x.2
      = ∑ f, (e.1 f * wayAdds ζ ω e.2 + x.1 f * wayAdds ζ ω x.2) := by
    rw [Finset.sum_add_distrib, sum_shares he, sum_shares hx]
  rw [e1, add_assoc, add_right_inj, e2, Finset.sum_eq_sum_iff_of_le fun f _ =>
    max_le_add_of_nonneg (p1 f) (p2 f)]
  refine ⟨fun h f => ?_, fun h f _ => ?_⟩
  · have h3 := h f (Finset.mem_univ f)
    rcases le_total (e.1 f * wayAdds ζ ω e.2) (x.1 f * wayAdds ζ ω x.2) with h4 | h4
    · rw [max_eq_right h4, right_eq_add] at h3
      exact Or.inl ((mul_eq_zero.1 h3).resolve_right h1.ne')
    · rw [max_eq_left h4, left_eq_add] at h3
      exact Or.inr ((mul_eq_zero.1 h3).resolve_right h2.ne')
  · rcases h f with h3 | h3
    · rw [h3, zero_mul, zero_add, max_eq_right (p2 f)]
    · rw [h3, zero_mul, add_zero, max_eq_left (p1 f)]

end SafeAgents
