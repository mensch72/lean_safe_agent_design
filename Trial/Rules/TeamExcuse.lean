import Trial.Rules.TeamHarm

/-!
# Harm that no single robot can change excuses every robot

Each robot limits its contribution to harm by the forecast (`chargeGiven`): how much more likely is
harm by this action than by its best one, given what the others do now? Suppose there is a joint
action `e` that does harm and after which no single robot can change the harm: whatever one robot
does instead, the others do the harm. Then a robot that expects the others to do their part in `e`
is charged nothing for its own part, and if it likes its part better, it takes it. So all of them do
the harm, each with a right forecast, and none exceeds its limit.

* **`excused`**, **`excused_of_strength`**: for a limit of strength `b` and robots that like their
  part better by at least `u`, with `b n ≤ e^(u−1)/m` (at most `n + 1` robots with at most `m + 1`
  actions each): some choices follow the rule in which each robot does its part with a chance of at
  least `1 − 1/(b n)`, the weighted charge of each part is at most 1, and the chance of harm is at
  least `(1 − 1/(b n))^(number of robots)` times that of `e`.
* *Reason:* if each robot does its part with a chance of at least `1 − 1/(b n)`, then the charge of
  each part is at most `1/b` (`charge_near`), so the soft choice of each robot is again of this kind
  (`soft_near`); such choices form a convex compact set, and Brouwer's theorem gives a solution in
  it (`fixed_among`).

A stronger limit helps only beyond `e^(u−1)/(m n)`. The number of robots that are needed for the
harm does not matter, only that no single one can change it. The theorem says that such a solution
exists, not that it is the only one. Ways out: one robot that can prevent the harm alone, turns, or
an arrangement (`Trial/Rules/TeamHarm.lean`, `Trial/Rules/HierTeamPlay.lean`).
-/

namespace SafeAgents.Constrained

open Finset

variable {Rb A : Type} [Fintype Rb] [DecidableEq Rb] [DecidableEq A]

variable {t : Rb → Finset A} {q : Rb → A → ℝ}

/-- **The mean if one robot takes an action instead of another one** is the mean with this change in
the number.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed (implicit)
* `q`: what the robots do: probabilities for each of them
* `i`: the robot (implicit)
* `x`, `hx`: its action
* `c`, `hc`: the other action
* `f`: a number for each joint action

The result is an equation. -/
theorem meanIf_update (q : Rb → A → ℝ) {i : Rb} {x c : A} (hx : x ∈ t i) (hc : c ∈ t i)
    (f : (Rb → A) → ℝ) :
    meanIf t q i x (fun a => f (Function.update a i c)) = meanIf t q i c f := by
  have h : ∀ (y : A) (g : (Rb → A) → ℝ), meanIf t q i y g =
      ∑ a ∈ (Fintype.piFinset t).filter (fun a => a i = y),
        (∏ j ∈ univ.erase i, q j (a j)) * g a := fun y g => by
    unfold meanIf
    rw [Finset.sum_filter]
    refine sum_congr rfl fun a _ => ?_
    rw [joint_withAct]
    split_ifs <;> ring
  have up : ∀ {a : Rb → A} {y : A}, a ∈ Fintype.piFinset t → y ∈ t i →
      Function.update a i y ∈ Fintype.piFinset t := fun {a y} ha hy =>
    Fintype.mem_piFinset.2 fun j => by
      by_cases hj : j = i
      · subst hj
        rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact Fintype.mem_piFinset.1 ha j
  rw [h, h]
  refine Finset.sum_nbij' (fun a => Function.update a i c) (fun a => Function.update a i x)
    (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
  · exact Finset.mem_filter.2 ⟨up (Finset.mem_filter.1 ha).1 hc, Function.update_self ..⟩
  · exact Finset.mem_filter.2 ⟨up (Finset.mem_filter.1 ha).1 hx, Function.update_self ..⟩
  · rw [Function.update_idem, ← (Finset.mem_filter.1 ha).2, Function.update_eq_self]
  · rw [Function.update_idem, ← (Finset.mem_filter.1 ha).2, Function.update_eq_self]
  · refine congrArg (· * f (Function.update a i c)) (prod_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The mean of a number that depends on another robot's action is the mean over that robot's
choice.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `i`, `x`, `hx`: as in `meanIf_update`
* `hq`: what the robots do: probabilities for each of them
* `j`, `hj`, `f`: another robot, and a number for each of its actions

The result is an equation. -/
theorem meanIf_other (hq : q ∈ lawsOf t) {i j : Rb} (hj : j ≠ i) {x : A} (hx : x ∈ t i)
    (f : A → ℝ) : meanIf t q i x (fun a => f (a j)) = ∑ y ∈ t j, q j y * f y := by
  have h := sum_joint_own (withAct_mem hq hx) j f
  have e : withAct q i x j = q j := Function.update_of_ne hj ..
  rw [e] at h
  exact h

/-- The mean of a sum is the sum of the means.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `i`, `x`, `f`: as in `meanIf_update`
* `g`: a number for each joint action

The result is an equation. -/
theorem meanIf_add (q : Rb → A → ℝ) (i : Rb) (x : A) (f g : (Rb → A) → ℝ) :
    meanIf t q i x (fun a => f a + g a) = meanIf t q i x f + meanIf t q i x g := by
  have h := meanIf_lin t q i x f g 1 1
  simpa only [one_mul] using h

/-- The mean of a finite sum is the sum of the means.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `i`, `x`: as in `meanIf_update`
* `s`, `f`: the numbers that are added, one for each element of `s`

The result is an equation. -/
theorem meanIf_sum (q : Rb → A → ℝ) (i : Rb) (x : A) (s : Finset Rb) (f : Rb → (Rb → A) → ℝ) :
    meanIf t q i x (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, meanIf t q i x (f j) := by
  unfold meanIf
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- **The charge for a part in harm that no single robot can change** is at most the sum over the
other robots of the chance that they do not do their part.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `i`, `x`, `hx`: as in `meanIf_update`
* `hq`: what the robots do: probabilities for each of them
* `V`: the chance of harm after each joint action (implicit)
* `h0`, `h1`: these chances lie between 0 and 1
* `e`, `he`: the joint action in question: the part of each robot
* `hV`: no single robot can change the harm of `e`: if one robot does something else, the chance is
  the same

The result is an inequality. -/
theorem chargeGiven_le_off (hq : q ∈ lawsOf t) {V : (Rb → A) → ℝ} (h0 : ∀ a, 0 ≤ V a)
    (h1 : ∀ a, V a ≤ 1) {e : Rb → A} (he : e ∈ Fintype.piFinset t) {i : Rb}
    (hV : ∀ x ∈ t i, V (Function.update e i x) = V e) {x : A} (hx : x ∈ t i) :
    chargeGiven t V q i x ≤ ∑ j ∈ univ.erase i, (1 - q j (e j)) := by
  obtain ⟨c, hc, h⟩ := Responsibility.exists_lmin_eq (fun c => meanIf t q i c V)
    (Finset.toList_eq_nil.not.2 (Finset.Nonempty.ne_empty ⟨x, hx⟩))
  have hc' := Finset.mem_toList.1 hc
  have off : ∀ j, ∑ y ∈ t j, q j y * (if y = e j then 0 else 1) = 1 - q j (e j) := fun j => by
    have h2 : ∀ y ∈ t j, q j y * (if y = e j then 0 else 1) =
        q j y - if y = e j then q j y else 0 := fun y _ => by split_ifs <;> ring
    rw [sum_congr rfl h2, sum_sub_distrib, lawsOf_sum hq j, Finset.sum_ite_eq' (t j) (e j),
      ite_eq_left (Fintype.mem_piFinset.1 he j)]
  have h3 : meanIf t q i x V ≤ meanIf t q i x fun a => V (Function.update a i c) +
      ∑ j ∈ univ.erase i, if a j = e j then 0 else 1 := by
    refine meanIf_mono hq hx fun a _ hax => ?_
    by_cases hj : ∀ j ∈ univ.erase i, a j = e j
    · have h4 : a = Function.update e i x := funext fun j => by
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self, hax]
        · rw [Function.update_of_ne hji]
          exact hj j (Finset.mem_erase.2 ⟨hji, mem_univ j⟩)
      have h5 : Function.update a i c = Function.update e i c := by
        rw [h4, Function.update_idem]
      rw [h5, h4, hV x hx, hV c hc']
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => ite_nonneg le_rfl zero_le_one)
    · push Not at hj
      obtain ⟨j, hj, hne⟩ := hj
      have h6 : (1 : ℝ) ≤ ∑ j ∈ univ.erase i, if a j = e j then 0 else 1 :=
        (ite_eq_right hne).ge.trans (Finset.single_le_sum
          (f := fun j => if a j = e j then (0 : ℝ) else 1)
            (fun j _ => ite_nonneg le_rfl zero_le_one) hj)
      linarith [h1 a, h0 (Function.update a i c)]
  rw [meanIf_add, meanIf_update q hx hc', meanIf_sum] at h3
  have h7 : ∀ j ∈ univ.erase i, meanIf t q i x (fun a => if a j = e j then (0 : ℝ) else 1) =
      1 - q j (e j) := fun j hj =>
    (meanIf_other hq (Finset.ne_of_mem_erase hj) hx fun y => if y = e j then (0 : ℝ) else 1).trans
      (off j)
  rw [sum_congr rfl h7] at h3
  unfold chargeGiven bestGiven
  rw [h]
  linarith

omit [DecidableEq A] in
/-- **A soft choice takes an action that is better by `δ` than each of `m` others** with a chance of
at least `1 − m e^(−δ)`.

* `A`: their actions (implicit)
* `u`: the menu; it is not empty where this is needed (implicit)
* `σ`: the scores; where a topology is given they are continuous in what they depend on (implicit)
* `a`, `ha`: the better action
* `m`, `hm`: the menu has at most `m + 1` actions
* `g`, `h`: by how much it is better than each other one
* `δ`, `hδ`: a bound for `m e^(−g)`

The result is an inequality. -/
theorem soft_ge {u : Finset A} {σ : A → ℝ} {a : A} (ha : a ∈ u) {m : ℕ} (hm : u.card ≤ m + 1)
    {g δ : ℝ} (h : ∀ c ∈ u, c ≠ a → σ c ≤ σ a - g) (hδ : m * Real.exp (-g) ≤ δ) :
    1 - δ ≤ Real.exp (σ a) / ∑ c ∈ u, Real.exp (σ c) := by
  classical
  have h1 : ∑ c ∈ u, Real.exp (σ c) ≤ Real.exp (σ a) * (1 + m * Real.exp (-g)) := by
    rw [← Finset.add_sum_erase u _ ha, mul_add, mul_one]
    refine add_le_add_right ?_ _
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp (σ a) * Real.exp (-g)) fun c hc => ?_).trans ?_
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith [h c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)]
    · rw [nsmul_eq_mul]
      have h2 : ((u.erase a).card : ℝ) ≤ m := by
        have h3 := Finset.card_erase_add_one ha
        exact_mod_cast (by omega : (u.erase a).card ≤ m)
      have h4 := mul_le_mul_of_nonneg_right h2 (mul_pos (Real.exp_pos (σ a)) (Real.exp_pos (-g))).le
      linarith
  have h5 : 0 < ∑ c ∈ u, Real.exp (σ c) := sum_pos (fun c _ => Real.exp_pos _) ⟨a, ha⟩
  rw [le_div_iff₀ h5]
  have h6 : 0 ≤ m * Real.exp (-g) := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have h7 := Real.exp_pos (σ a)
  by_cases h8 : 0 ≤ 1 - δ
  · refine (mul_le_mul_of_nonneg_left h1 h8).trans ?_
    nlinarith [mul_nonneg h7.le h6, mul_nonneg h7.le (mul_nonneg h6 h6),
      mul_le_mul_of_nonneg_left hδ h7.le, mul_nonneg h7.le (mul_nonneg h6 (sub_nonneg.2 hδ))]
  · nlinarith

/-- The soft choice for given scores.

* `A`: their actions (implicit)
* `u`: the menu; it is not empty where this is needed
* `σ`: the scores; where a topology is given they are continuous in what they depend on
* `x`: an action of the menu

The result is a number. -/
noncomputable def softLaw (u : Finset A) (σ : A → ℝ) (x : A) : ℝ := (boltz u.toList σ).toFinsupp x

omit [DecidableEq A] in
/-- The probability of an action in the soft choice is proportional to `exp(score)`.

* `A`, `u`, `σ`, `x`: as in `softLaw`
* `hx`: an action of the menu

The result is an equation. -/
theorem softLaw_apply {u : Finset A} (σ : A → ℝ) {x : A} (hx : x ∈ u) :
    softLaw u σ x = Real.exp (σ x) / ∑ c ∈ u, Real.exp (σ c) := by
  refine (boltz_apply (Finset.nodup_toList u) σ (Finset.mem_toList.2 hx)).trans ?_
  rw [Finset.sum_map_toList]

omit [DecidableEq A] in
/-- The soft choice consists of probabilities on the menu.

* `A`: their actions (implicit)
* `u`, `hu`: the menu; it is not empty where this is needed
* `σ`: the scores; where a topology is given they are continuous in what they depend on

The result says that they are probabilities. -/
theorem softLaw_mem {u : Finset A} (hu : u.Nonempty) (σ : A → ℝ) :
    softLaw u σ ∈ lawsOn u.toList :=
  boltz_mem (Finset.toList_eq_nil.not.2 hu.ne_empty) (Finset.nodup_toList u) σ

omit [DecidableEq A] in
/-- The soft choice is continuous in what the scores depend on continuously.

* `A`: their actions (implicit)
* `X`: the states (implicit)
* `[TopologicalSpace X]`: what the scores depend on is a topological space
* `u`, `hu`: the menu; it is not empty where this is needed
* `σ`, `h`: the scores; where a topology is given they are continuous in what they depend on
* `x`: its action

The result says that a function is continuous. -/
theorem continuous_softLaw {X : Type} [TopologicalSpace X] {u : Finset A} (hu : u.Nonempty)
    {σ : X → A → ℝ} (h : ∀ c ∈ u, Continuous fun q => σ q c) (x : A) :
    Continuous fun q => softLaw u (σ q) x :=
  continuous_boltz (Finset.toList_eq_nil.not.2 hu.ne_empty) (Finset.nodup_toList u)
    (fun c hc => h c (Finset.mem_toList.1 hc)) x

omit [DecidableEq Rb] [DecidableEq A] in
/-- **A fixed point in a convex closed set of choices** that a continuous map takes to itself.

* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `[Fintype Rb]`: finitely many robots
* `t`: the menu of each robot; none is empty where this is needed (implicit)
* `K`, `hK`, `hconv`, `hcomp`, `hne`: a set of ways to choose; it is not empty, convex and compact
* `F`, `hF`, `h`: a continuous map that takes this set to itself

The result says that a fixed point exists. -/
theorem fixed_among {K : Set (Rb → A → ℝ)} (hK : K ⊆ lawsOf t) (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hne : K.Nonempty) {F : (Rb → A → ℝ) → Rb → A → ℝ} (hF : Continuous F)
    (h : ∀ q ∈ K, F q ∈ K) : ∃ q ∈ K, F q = q := by
  let T : C(↥K, ↥K) := ⟨fun q => ⟨F q.1, h q.1 q.2⟩, (hF.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨x, hx⟩ := fixed_behaviour hconv hcomp hne (l := fun i => (t i).toList)
    (fun p hp i a ha => ((hK hp) i).2.1 a ha) T
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq A] in
/-- The choices in which every robot does its part with at least a given chance form a convex set.

* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `e`: the joint action in question: the part of each robot
* `δ`: how much each chance may be below 1

The result says that a set is convex. -/
theorem convex_near (e : Rb → A) (δ : ℝ) : Convex ℝ {q : Rb → A → ℝ | ∀ i, 1 - δ ≤ q i (e i)} := by
  intro p hp q hq c d hc hd hcd i
  show 1 - δ ≤ c * p i (e i) + d * q i (e i)
  have h2 := mul_le_mul_of_nonneg_left (hp i) hc
  have h3 := mul_le_mul_of_nonneg_left (hq i) hd
  have h4 : c * (1 - δ) + d * (1 - δ) = 1 - δ := by rw [← add_mul, hcd, one_mul]
  linarith

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq A] in
/-- The choices in which every robot does its part with at least a given chance form a closed set.

* `Rb`, `A`, `e`, `δ`: as in `convex_near`

The result says that a set is closed. -/
theorem isClosed_near (e : Rb → A) (δ : ℝ) :
    IsClosed {q : Rb → A → ℝ | ∀ i, 1 - δ ≤ q i (e i)} := by
  have e1 : {q : Rb → A → ℝ | ∀ i, 1 - δ ≤ q i (e i)} = ⋂ i, {q | 1 - δ ≤ q i (e i)} := by
    ext q
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e1]
  exact isClosed_iInter fun i => isClosed_le continuous_const
    ((continuous_apply (e i)).comp (continuous_apply i))

/-- If the others do their parts with a chance of at least `1 − 1/(b n)`, the weighted charge of a
robot for its own part is at most 1.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `i`: as in `meanIf_update`
* `hq`: what the robots do: probabilities for each of them
* `V`: the chance of harm after each joint action (implicit)
* `h0`, `h1`: these chances lie between 0 and 1
* `e`, `he`: the joint action in question: the part of each robot
* `hV`: no single robot can change the harm of `e`: if one robot does something else, the chance is
  the same
* `δ`, `hδ0`, `h`: every robot does its part with a chance of at least `1 − δ`
* `n`, `hn`: there are at most `n + 1` robots

The result is an inequality. -/
theorem charge_near (hq : q ∈ lawsOf t) {V : (Rb → A) → ℝ} (h0 : ∀ a, 0 ≤ V a) (h1 : ∀ a, V a ≤ 1)
    {e : Rb → A} (he : ∀ i, e i ∈ t i) (hV : ∀ i, ∀ x ∈ t i, V (Function.update e i x) = V e)
    {δ : ℝ} (hδ0 : 0 ≤ δ) {n : ℕ} (hn : Fintype.card Rb ≤ n + 1) (h : ∀ i, 1 - δ ≤ q i (e i))
    (i : Rb) : chargeGiven t V q i (e i) ≤ n * δ := by
  refine (chargeGiven_le_off hq h0 h1 (Fintype.mem_piFinset.2 he) (hV i) (he i)).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ δ fun j _ => by linarith [h j]).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hδ0
  have h3 := Finset.card_erase_add_one (mem_univ i)
  rw [Finset.card_univ] at h3
  exact_mod_cast (by omega : (univ.erase i).card ≤ n)

/-- **The score with a limit on the charge by the forecast**: what the robot likes minus `b` times
the charge.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `i`, `x`: as in `meanIf_update`
* `V`: the chance of harm after each joint action
* `w`: what each robot likes about its actions
* `b`: the strength of the limit; positive, or not negative, where this is needed

The result is a number. -/
noncomputable def scoreGiven (t : Rb → Finset A) (V : (Rb → A) → ℝ) (w : Rb → A → ℝ) (b : ℝ)
    (q : Rb → A → ℝ) (i : Rb) (x : A) : ℝ :=
  w i x - b * chargeGiven t V q i x

/-- If the others do their parts with a chance of at least `1 − 1/(b n)`, the soft choice of a robot
does its part with at least this chance too.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`, `A`, `t`, `q`, `i`: as in `meanIf_update`
* `V`: the chance of harm after each joint action (implicit)
* `e`, `he`: the joint action in question: the part of each robot
* `w`: what each robot likes about its actions (implicit)
* `b`, `hb`: the strength of the limit; positive, or not negative, where this is needed
* `u`, `hw`: each robot likes its part by at least `u` better than its other actions
* `δ`: how much the chance of its own part may be below 1 (implicit)
* `κ`, `hch`: a bound for the charge of its own part
* `m`, `hm`: no menu has more than `m + 1` actions
* `h`: the scores; where a topology is given they are continuous in what they depend on

The result is an inequality. -/
theorem soft_near {V : (Rb → A) → ℝ} {e : Rb → A} (he : ∀ i, e i ∈ t i) {w : Rb → A → ℝ}
    {b u δ κ : ℝ} (hb : 0 ≤ b) {m : ℕ} (hm : ∀ i, (t i).card ≤ m + 1)
    (hw : ∀ i, ∀ x ∈ t i, x ≠ e i → w i x + u ≤ w i (e i))
    (h : m * Real.exp (b * κ - u) ≤ δ) (q : Rb → A → ℝ) (i : Rb)
    (hch : chargeGiven t V q i (e i) ≤ κ) :
    1 - δ ≤ softLaw (t i) (scoreGiven t V w b q i) (e i) := by
  have h4 := soft_ge (σ := scoreGiven t V w b q i) (he i) (hm i) (g := u - b * κ) (δ := δ)
    (fun c hc hce => by
      have h2 := mul_le_mul_of_nonneg_left hch hb
      have h3 := mul_nonneg hb (chargeGiven_nonneg V q hc)
      unfold scoreGiven
      linarith [hw i c hc hce]) (by rwa [neg_sub])
  exact h4.trans (softLaw_apply _ (he i)).ge

/-- The soft choices of all robots are continuous in the choices that they read.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`, `ht`: the menu of each robot; none is empty where this is needed
* `V`: the chance of harm after each joint action
* `w`: what each robot likes about its actions
* `b`: the strength of the limit; positive, or not negative, where this is needed

The result says that a function is continuous. -/
theorem continuous_soft (V : (Rb → A) → ℝ) (ht : ∀ i, (t i).Nonempty) (w : Rb → A → ℝ) (b : ℝ) :
    Continuous fun q i => softLaw (t i) (scoreGiven t V w b q i) :=
  continuous_pi fun i => continuous_pi fun x => continuous_softLaw (ht i)
    (σ := fun q => scoreGiven t V w b q i) (fun c _ => continuous_const.sub
      (continuous_const.mul (continuous_chargeGiven V t i c))) x

/-- **Harm that no single robot can change excuses every robot.** Some choices follow the rule in
which each robot does its part with a chance of at least `1 − 1/(b n)`, with a weighted charge of at
most 1.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed (implicit)
* `V`: the chance of harm after each joint action (implicit)
* `h0`, `h1`: these chances lie between 0 and 1
* `e`, `he`: the joint action in question: the part of each robot
* `hV`: no single robot can change the harm of `e`: if one robot does something else, the chance is
  the same
* `w`: what each robot likes about its actions (implicit)
* `b`, `hb`: the strength of the limit; positive, or not negative, where this is needed
* `u`, `hw`: each robot likes its part by at least `u` better than its other actions
* `δ`, `hδ0`: how much the chance of each part may be below 1
* `n`, `hn`: there are at most `n + 1` robots
* `m`, `hm`: no menu has more than `m + 1` actions
* `h`: the chance of all other actions together is at most `δ`, also if the others do their parts
  only with the chance `1 − δ`

The result says that such choices exist, with a bound for each chance and for each charge. -/
theorem excused {V : (Rb → A) → ℝ} (h0 : ∀ a, 0 ≤ V a) (h1 : ∀ a, V a ≤ 1) {e : Rb → A}
    (he : ∀ i, e i ∈ t i) (hV : ∀ i, ∀ x ∈ t i, V (Function.update e i x) = V e)
    {w : Rb → A → ℝ} {b u δ : ℝ} (hb : 0 ≤ b) (hδ0 : 0 ≤ δ) {n m : ℕ}
    (hn : Fintype.card Rb ≤ n + 1) (hm : ∀ i, (t i).card ≤ m + 1)
    (hw : ∀ i, ∀ x ∈ t i, x ≠ e i → w i x + u ≤ w i (e i))
    (h : m * Real.exp (b * (n * δ) - u) ≤ δ) :
    ∃ q, SolvesOnce t (scoreGiven t V w b) q ∧
      ∀ i, 1 - δ ≤ q i (e i) ∧ chargeGiven t V q i (e i) ≤ n * δ := by
  have ht : ∀ i, (t i).Nonempty := fun i => ⟨_, he i⟩
  let K : Set (Rb → A → ℝ) := lawsOf t ∩ {q | ∀ i, 1 - δ ≤ q i (e i)}
  have hK : IsCompact K := (behaviours_eq_lawsOf t ▸ isCompact_behaviours _ _ :
    IsCompact (lawsOf t)).inter_right (isClosed_near e δ)
  have hconv : Convex ℝ K := (behaviours_eq_lawsOf t ▸ convex_behaviours _ _ :
    Convex ℝ (lawsOf t)).inter (convex_near e δ)
  have hne : K.Nonempty := ⟨sure e, sure_mem he, fun i => by
    show 1 - δ ≤ if e i = e i then 1 else 0
    rw [ite_eq_left rfl]
    linarith⟩
  have hch : ∀ q ∈ K, ∀ i, chargeGiven t V q i (e i) ≤ n * δ := fun q hq =>
    charge_near hq.1 h0 h1 he hV hδ0 hn hq.2
  obtain ⟨q, hq, hx⟩ := fixed_among Set.inter_subset_left hconv hK hne (continuous_soft V ht w b)
    fun q hq => ⟨fun i => softLaw_mem (ht i) _, fun i => soft_near he hb hm hw h q i (hch q hq i)⟩
  refine ⟨q, ⟨hq.1, fun i c hc => ?_⟩, fun i => ⟨hq.2 i, hch q hq i⟩⟩
  exact (congrFun (congrFun hx i) c).symm.trans (softLaw_apply _ hc)

omit [DecidableEq A] in
/-- If every robot does its part with at least a given chance, the chance of harm is at least the
product of these chances times that of the joint action.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `Rb`, `A`, `t`, `V`, `h0`, `e`, `he`, `δ`: as in `excused`
* `q`, `hq`: what the robots do: probabilities for each of them
* `hδ`, `h`: every robot does its part with a chance of at least `1 − δ`

The result is an inequality. -/
theorem harm_ge_of_all (hq : q ∈ lawsOf t) {V : (Rb → A) → ℝ} (h0 : ∀ a, 0 ≤ V a) {e : Rb → A}
    (he : ∀ i, e i ∈ t i) {δ : ℝ} (hδ : δ ≤ 1) (h : ∀ i, 1 - δ ≤ q i (e i)) :
    (1 - δ) ^ Fintype.card Rb * V e ≤ ∑ a ∈ Fintype.piFinset t, joint q a * V a := by
  have h1 : (1 - δ) ^ Fintype.card Rb ≤ joint q e := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.2 hδ) fun i _ => h i
  exact (mul_le_mul_of_nonneg_right h1 (h0 e)).trans (Finset.single_le_sum
    (f := fun a => joint q a * V a) (fun a _ => mul_nonneg ((joint_mem hq).1 a) (h0 a))
      (Fintype.mem_piFinset.2 he))

/-- **The same with a condition on the strength of the limit**, `m b n ≤ e^(u−1)`, and with the harm
that follows.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot; none is empty where this is needed (implicit)
* `V`: the chance of harm after each joint action (implicit)
* `h0`, `h1`: these chances lie between 0 and 1
* `e`, `he`: the joint action in question: the part of each robot
* `hV`: no single robot can change the harm of `e`: if one robot does something else, the chance is
  the same
* `w`: what each robot likes about its actions (implicit)
* `b`: the strength of the limit; positive, or not negative, where this is needed (implicit)
* `u`, `hw`: each robot likes its part by at least `u` better than its other actions
* `n`, `hn`: there are at most `n + 1` robots
* `m`, `hm`: no menu has more than `m + 1` actions
* `hbn`, `h`: `m b n ≤ e^(u−1)` and `1 ≤ b n`

The result says that such choices exist, with a bound for each chance, for each charge, and for the
harm. -/
theorem excused_of_strength {V : (Rb → A) → ℝ} (h0 : ∀ a, 0 ≤ V a) (h1 : ∀ a, V a ≤ 1) {e : Rb → A}
    (he : ∀ i, e i ∈ t i) (hV : ∀ i, ∀ x ∈ t i, V (Function.update e i x) = V e)
    {w : Rb → A → ℝ} {b u : ℝ} {n m : ℕ} (hbn : 1 ≤ b * n) (hn : Fintype.card Rb ≤ n + 1)
    (hm : ∀ i, (t i).card ≤ m + 1) (hw : ∀ i, ∀ x ∈ t i, x ≠ e i → w i x + u ≤ w i (e i))
    (h : m * (b * n) ≤ Real.exp (u - 1)) :
    ∃ q, SolvesOnce t (scoreGiven t V w b) q ∧
      (∀ i, 1 - 1 / (b * n) ≤ q i (e i) ∧ b * chargeGiven t V q i (e i) ≤ 1) ∧
        (1 - 1 / (b * n)) ^ Fintype.card Rb * V e ≤ ∑ a ∈ Fintype.piFinset t, joint q a * V a := by
  have hbn0 : 0 < b * n := one_pos.trans_le hbn
  have hb : 0 < b := pos_of_mul_pos_left hbn0 (Nat.cast_nonneg n)
  have h2 : b * (n * (1 / (b * n))) = 1 := by
    rw [← mul_assoc, mul_one_div_cancel hbn0.ne']
  have hδ1 : 1 / (b * n) ≤ 1 := (div_le_one hbn0).2 hbn
  obtain ⟨q, hq, h3⟩ := excused h0 h1 he hV (w := w) (b := b) (u := u) (δ := 1 / (b * n)) hb.le
    (one_div_pos.2 hbn0).le hn hm hw (by
      rw [h2, show (1 : ℝ) - u = -(u - 1) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) hbn0, one_mul]
      exact h)
  refine ⟨q, hq, fun i => ⟨(h3 i).1, ?_⟩, harm_ge_of_all hq.1 h0 he hδ1 fun i => (h3 i).1⟩
  exact (mul_le_mul_of_nonneg_left (h3 i).2 hb.le).trans h2.le

end SafeAgents.Constrained
