import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Trial.Power.PolicyModel

/-!
# The tie rule by action volume, and the limit of soft rules (trial; plan task 3.6)

Ruling 64: in models with weighted actions the default tie rule at β_r = ∞ puts on each best
action a probability proportional to its volume; without weights this is the uniform distribution,
and it is "the limit of the rule".

* `volumeTie vol`: the tie rule by volume; `volumeTie_isTie`: its laws, for positive volumes;
  `volumeTie_one`: equal volumes give the uniform tie rule.
* `tendsto_softWeight`: for positive costs `q` and positive volumes, the weight that the paper's
  power law gives to an action, `vol a · q(a)^(−β) / ∑_b vol b · q(b)^(−β)`, tends for `β → ∞` to
  the weight under `leastRule (volumeTie vol)`: proportional to the volume among the actions of
  least cost, 0 elsewhere.
-/

namespace SafeAgents

open Filter Topology

variable {K A : Type}

/-- The **tie rule by action volume** (ruling 64): the weight is divided among the best actions
in proportion to their volumes.

* `K`: the scalars
* `A`: the actions
* `[DivisionRing K]`: weights are added and divided
* `vol`: the volume of each action

The result is the tie rule with the weight `vol a / ∑_{b ∈ l} vol b` at each entry `a` of `l`. -/
def volumeTie [DivisionRing K] (vol : A → K) : TieRule K A := fun l =>
  ⟨l.map fun a => (a, vol a / (l.map vol).sum)⟩

/-- If every action has the volume 1, the tie rule by volume is the uniform one.

* `K`: the scalars
* `A`: the actions
* `[DivisionRing K]`: weights are added and divided

The result is `volumeTie (fun _ => 1) = uniformTie`. -/
theorem volumeTie_one [DivisionRing K] : volumeTie (fun _ : A => (1 : K)) = uniformTie := by
  funext l
  have h : (l.map fun _ : A => (1 : K)).sum = (l.length : K) := by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add,
        Nat.cast_one, add_comm]
  show (⟨l.map fun a => (a, 1 / (l.map fun _ : A => (1 : K)).sum)⟩ : FinDist K A)
    = ⟨l.map fun a => (a, 1 / (l.length : K))⟩
  rw [h]

/-- auxiliary: a non-empty list of positive numbers has a positive sum

* `K`: the scalars
* `A`: the actions
* `[Semiring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a linearly ordered semiring
* `f`: the numbers
* `l`: the list
* `hf`: `f` is positive on the list
* `hl`: the list is not empty

The result is `0 < (l.map f).sum`. -/
theorem volumeTie_sum_pos [Semiring K] [LinearOrder K] [IsStrictOrderedRing K] {f : A → K} :
    ∀ {l : List A}, (∀ a ∈ l, 0 < f a) → l ≠ [] → 0 < (l.map f).sum
  | [], _, hl => absurd rfl hl
  | [a], hf, _ => by simpa using hf a (List.mem_singleton.2 rfl)
  | a :: b :: l, hf, _ => by
    rw [List.map_cons, List.sum_cons]
    exact add_pos (hf a (List.mem_cons.2 (.inl rfl)))
      (volumeTie_sum_pos (fun c hc => hf c (List.mem_cons.2 (.inr hc))) (List.cons_ne_nil b l))

/-- The tie rule by volume obeys the laws of a tie rule, for positive volumes.

* `K`: the scalars
* `A`: the actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a linearly ordered field
* `vol`: the volume of each action
* `hv`: every volume is positive

The result is `(volumeTie vol).IsTie`. -/
theorem volumeTie_isTie [Field K] [LinearOrder K] [IsStrictOrderedRing K] {vol : A → K}
    (hv : ∀ a, 0 < vol a) : (volumeTie vol).IsTie where
  onList l a h := by
    obtain ⟨w, hw, -⟩ := h
    obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hw
    exact (Prod.mk.inj hbe).1 ▸ hb
  prob l hl := by
    have hs := volumeTie_sum_pos (fun a _ => hv a) hl
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp
      exact div_nonneg (hv b).le hs.le
    · show ((l.map fun a => (a, vol a / (l.map vol).sum)).map Prod.snd).sum = 1
      have h : (l.map fun a => (a, vol a / (l.map vol).sum)).map Prod.snd
          = l.map fun a => vol a * (l.map vol).sum⁻¹ := by
        rw [List.map_map]
        exact List.map_congr_left fun a _ => div_eq_mul_inv _ _
      rw [h, List.sum_map_mul_right, mul_inv_cancel₀ hs.ne']

/-- auxiliary: a sum over a list in which the terms outside a filter are 0

* `A`: the actions
* `f`: the numbers
* `P`: the filter
* `l`: the list

The result: the sum of `if P b then f b else 0` over `l` is the sum of `f` over the filtered
list. -/
theorem volumeTie_sum_filter (f : A → ℝ) (P : A → Bool) (l : List A) :
    (l.map fun b => if P b then f b else 0).sum = ((l.filter P).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases h : P a = true
    · simp only [h, ite_true, List.map_cons, List.sum_cons]
    · simp only [h, Bool.false_eq_true, ite_false, zero_add]

/-- **The rule of least cost with ties by volume is the limit of the soft rules** (ruling 64):
the weight of an action under the paper's power law on positive costs, with each action weighted
by its volume, tends for `β → ∞` to its weight under `leastRule (volumeTie vol)`.

* `A`: the actions
* `[DecidableEq A]`: actions are compared
* `l`: the available actions
* `q`: the cost of each action
* `vol`: the volume of each action
* `hq`, `hv`: costs and volumes are positive on the list
* `a`: the action
* `ha`: `a` is available

The result: the limit is `vol a` over the sum of the volumes of the actions of least cost if `a` is
one of them, and 0 otherwise. -/
theorem tendsto_softWeight [DecidableEq A] {l : List A} {q vol : A → ℝ} (hq : ∀ b ∈ l, 0 < q b)
    (hv : ∀ b ∈ l, 0 < vol b) {a : A} (ha : a ∈ l) :
    Tendsto (fun β : ℝ => vol a * q a ^ (-β) / (l.map fun b => vol b * q b ^ (-β)).sum) atTop
      (𝓝 (if a ∈ leastActions l q then vol a / ((leastActions l q).map vol).sum else 0)) := by
  have hl : l ≠ [] := List.ne_nil_of_mem ha
  obtain ⟨c, hc, hmin⟩ := exists_least_of_ne_nil q l hl
  have hm : 0 < q c := hq c hc
  let P : A → Bool := fun b => l.all fun d => decide (q b ≤ q d)
  have hP : ∀ b ∈ l, (P b = true ↔ q b = q c) := fun b hb => by
    show (l.all fun d => decide (q b ≤ q d)) = true ↔ _
    rw [List.all_eq_true]
    exact ⟨fun h => le_antisymm (of_decide_eq_true (h c hc)) (hmin b hb),
      fun h d hd => decide_eq_true (h.le.trans (hmin d hd))⟩
  -- one term, with the factor of the least cost taken out
  have hterm : ∀ b ∈ l, Tendsto (fun β : ℝ => vol b * (q c / q b) ^ β) atTop
      (𝓝 (if P b then vol b else 0)) := fun b hb => by
    by_cases h : P b = true
    · have h1 : q c / q b = 1 := by rw [(hP b hb).1 h, div_self hm.ne']
      simp only [h, ite_true, h1, Real.one_rpow, mul_one]
      exact tendsto_const_nhds
    · have hlt : q c < q b := lt_of_le_of_ne (hmin b hb) fun he => h ((hP b hb).2 he.symm)
      have h0 : Tendsto (fun β : ℝ => (q c / q b) ^ β) atTop (𝓝 0) :=
        tendsto_rpow_atTop_of_base_lt_one _
          (lt_of_lt_of_le (by norm_num) (div_nonneg hm.le (hq b hb).le))
          ((div_lt_one (hq b hb)).2 hlt)
      simpa only [h, Bool.false_eq_true, ite_false, mul_zero] using h0.const_mul (vol b)
  have hsum : Tendsto (fun β : ℝ => (l.map fun b => vol b * (q c / q b) ^ β).sum) atTop
      (𝓝 ((leastActions l q).map vol).sum) := by
    have h := tendsto_list_sum (f := fun b (β : ℝ) => vol b * (q c / q b) ^ β)
      (a := fun b => if P b then vol b else 0) (x := atTop) l hterm
    rwa [volumeTie_sum_filter vol P l] at h
  have hpos : 0 < ((leastActions l q).map vol).sum :=
    volumeTie_sum_pos (fun b hb => hv b (mem_leastActions.1 hb).1) (leastActions_ne_nil q hl)
  have hlim := (hterm a ha).div hsum hpos.ne'
  have hval : (if P a then vol a else 0) / ((leastActions l q).map vol).sum
      = if a ∈ leastActions l q then vol a / ((leastActions l q).map vol).sum else 0 := by
    have hiff : P a = true ↔ a ∈ leastActions l q :=
      ⟨fun h => List.mem_filter.2 ⟨ha, h⟩, fun h => (List.mem_filter.1 h).2⟩
    by_cases h : P a = true
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.2 h'), zero_div]
  rw [hval] at hlim
  refine hlim.congr fun β => ?_
  have hfac : ∀ b ∈ l, vol b * q b ^ (-β) = q c ^ (-β) * (vol b * (q c / q b) ^ β) := fun b hb => by
    rw [Real.div_rpow hm.le (hq b hb).le, Real.rpow_neg (hq b hb).le, Real.rpow_neg hm.le]
    have h1 := (Real.rpow_pos_of_pos hm β).ne'
    field_simp
  show vol a * (q c / q a) ^ β / (l.map fun b => vol b * (q c / q b) ^ β).sum
    = vol a * q a ^ (-β) / (l.map fun b => vol b * q b ^ (-β)).sum
  rw [hfac a ha, List.map_congr_left hfac, List.sum_map_mul_left,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hm (-β)).ne']

end SafeAgents
