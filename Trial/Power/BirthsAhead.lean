import Trial.Power.BirthsDemands
import Trial.Power.BirthsFamilies
import Trial.Power.BirthsTimeViews

/-!
# Births to come: what the conditions for one moment ask of a metric over time

The conditions of population ethics are stated for one moment. A robot meets them when it chooses
who will be born. `births_compare`: in an example with one choice, where the group `a` is born at
one end and the group `d` at the other, the robot's metric prefers the end at which the births add
less, and what births add is a sum over the persons (`bornLoss`). So the births to come are ranked,
too, and the conditions can be asked for this ranking.

* **`bornLoss_level`**: let the metric rank groups of living players by a level, let somebody who
  lives neither now nor there change nothing, and let the metric rank groups alike before and after
  they are born (`AxiomTermOrder`). Then births to come are ranked by a level as well.
* **`ahead_conflict`**: so the conflicts of `Trial/Power/BirthsConflicts.lean` hold for births to
  come: such a metric has the repugnant or the sadistic conclusion for them, and it fails weak
  non-sadism or weak quality addition.
* **`ahead_price`**: a metric that avoids both conclusions for births to come ranks some groups in
  another way before than after they are born.
* **`asym_ahead`, `now_ahead`**: the asymmetry and the rule by which only those count who live now
  do avoid both conclusions. They pay in the same way: for persons who are to be born, more power
  for all is not always better (`AxiomMoreForEquals` fails).
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

variable {p : LongPar} {T : PersonTerm} {k b ξ : ℝ}

/-- **What the births of a group add to powerlessness, seen beforehand**: for every person the term
of somebody who does not live now and lives there, minus the term of somebody who lives neither now
nor there.

* `T`: what a person adds to powerlessness, given whether they live now and there, and their power
* `m`: the persons who are born: their numbers and their powers

The result is a number. -/
noncomputable def bornLoss (T : PersonTerm) (m : Multiset (ℝ × ℝ)) : ℝ :=
  (m.map fun q => q.1 * (T (false, true) q.2 - T (false, false) q.2)).sum

/-- One more birth.

* `T`: what a person adds to powerlessness, given whether they live now and there, and their power
* `ω`, `x`: how many persons are born, and their power
* `m`: the persons who are born: their numbers and their powers

The result is an equation. -/
theorem bornLoss_cons (T : PersonTerm) (ω x : ℝ) (m : Multiset (ℝ × ℝ)) :
    bornLoss T ((ω, x) ::ₘ m) = ω * (T (false, true) x - T (false, false) x) + bornLoss T m := by
  rw [bornLoss, Multiset.map_cons, Multiset.sum_cons, bornLoss]

/-- A single birth.

* `T`: what a person adds to powerlessness, given whether they live now and there, and their power
* `ω`, `x`: how many persons are born, and their power

The result is an equation. -/
theorem bornLoss_one (T : PersonTerm) (ω x : ℝ) :
    bornLoss T {(ω, x)} = ω * (T (false, true) x - T (false, false) x) := by
  rw [bornLoss, Multiset.map_singleton, Multiset.sum_singleton]

/-- What the births of two groups add is added up.

* `T`: what a person adds to powerlessness, given whether they live now and there, and their power
* `m`, `n`: the two groups

The result is an equation. -/
theorem bornLoss_add (T : PersonTerm) (m n : Multiset (ℝ × ℝ)) :
    bornLoss T (m + n) = bornLoss T m + bornLoss T n := by
  rw [bornLoss, Multiset.map_add, Multiset.sum_add, bornLoss, bornLoss]

/-- The persons of a group who are born at one of the two ends of the example with one choice.

* `e`: the end where they are born
* `m`: the persons who are born: their numbers and their powers

The result is a population. -/
def bornAt (e : Bool) (m : Multiset (ℝ × ℝ)) : Population (Life Four) :=
  m.map fun q => (q.1, ⟨fun _ => q.2, fun u => u = endOf e⟩)

/-- The sum over two populations together.

* `S`: the situations (implicit)
* `T`: what a person adds to powerlessness, given whether they live now and there, and their power
* `m`, `n`: the two populations
* `s`, `u`: the situation from which one looks, and the one where the sum is taken

The result is an equation. -/
theorem personSum_add {S : Type} (T : PersonTerm) (m n : Population (Life S)) (s u : S) :
    personSum T (m + n) s u = personSum T m s u + personSum T n s u := by
  rw [personSum, Multiset.map_add, Multiset.sum_add, personSum, personSum]

/-- The sum over persons who are born at one end, seen from the start.

* `T`: what a person adds to powerlessness, given whether they live now and there, and their power
* `e`, `e'`: the end where they are born, and the end where the sum is taken
* `m`: the persons who are born: their numbers and their powers

The result is an equation. -/
theorem personSum_bornAt (T : PersonTerm) (e e' : Bool) (m : Multiset (ℝ × ℝ)) :
    personSum T (bornAt e m) .now (endOf e') =
      (m.map fun q => q.1 * T (false, e == e') q.2).sum := by
  rw [personSum, bornAt, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
  have h : seen (⟨fun _ => q.2, fun u => u = endOf e⟩ : Life Four) .now (endOf e')
      = (false, e == e') := by
    cases e <;> cases e' <;> simp [seen, endOf]
  show q.1 * T (seen _ _ _) q.2 = _
  rw [h]

/-- **The robot's choice between two groups who would be born**: the group `a` is born at one end
and the group `d` at the other. The first end has no more long-term powerlessness than the second
exactly if the births of `a` add no more than those of `d`.

* `p`: the exponents and rates of long-term power
* `T`: what a person adds to powerlessness, given whether they live now and there, and their power
* `a`, `d`: the persons who are born at the first and at the second end
* `n`, `hn`: other persons, who add the same at both ends

The result is an equivalence. -/
theorem births_compare (p : LongPar) (T : PersonTerm) (a d : Multiset (ℝ × ℝ))
    (n : Population (Life Four)) (hn : personSum T n .now .left = personSum T n .now .right) :
    termAt (toEnd true) p T (bornAt true a + bornAt false d + n) .now ≤
      termAt (toEnd false) p T (bornAt true a + bornAt false d + n) .now ↔
        bornLoss T a ≤ bornLoss T d := by
  have h := (toEnd_compare p (personSum T (bornAt true a + bornAt false d + n) .now)).1
  have e : ∀ m : Multiset (ℝ × ℝ), bornLoss T m =
      (m.map fun q => q.1 * T (false, true) q.2).sum -
        (m.map fun q => q.1 * T (false, false) q.2).sum := fun m => by
    rw [bornLoss, ← Multiset.sum_map_sub]
    exact congrArg _ (Multiset.map_congr rfl fun q _ => mul_sub _ _ _)
  have l1 := personSum_bornAt T true true a
  have l2 := personSum_bornAt T false true d
  have r1 := personSum_bornAt T true false a
  have r2 := personSum_bornAt T false false d
  simp only [endOf, beq_self_eq_true] at l1 l2 r1 r2
  rw [termAt, termFrom, termAt, termFrom, h, personSum_add, personSum_add, personSum_add,
    personSum_add, l1, l2, r1, r2, hn, e a, e d]
  constructor <;> intro h <;>
    simp only [show (false == true) = false from rfl, show (true == false) = false from rfl] at *
        <;>
    linarith

/-- **If the metric ranks groups alike before and after they are born, births to come are ranked by
a level**: what births add is the loss against one number `κ`.

* `p`: the exponents and rates of long-term power (implicit)
* `T`: what a person adds to powerlessness, given whether they live now and there, and their power
  (implicit)
* `k`, `hT`: the number that belongs to the level: living persons add `2^(−ξ x) − k`
* `h1`: who lives neither now nor there changes nothing
* `h2`: groups are ranked alike before and after they are born

The result is one number `κ` for all groups. -/
theorem bornLoss_level (hT : LevelTerm p.ξ k T) (h1 : AxiomTermAbsent p T)
    (h2 : AxiomTermOrder p T) :
    ∃ κ, ∀ m : Multiset (ℝ × ℝ), (∀ q ∈ m, 0 ≤ q.2) → bornLoss T m = loss p.ξ κ m := by
  obtain ⟨K, hK⟩ := (termOrder_iff hT).1 h2
  have h0 := termAbsent_iff.1 h1
  refine ⟨k - K + T (false, false) 0, fun m hm => ?_⟩
  rw [bornLoss, loss]
  refine congrArg _ (Multiset.map_congr rfl fun q hq => ?_)
  rw [hK true q.2 (hm q hq), hT q.2 (hm q hq), h0 q.2 (hm q hq)]
  ring

/-- So the ranking of births to come meets the axioms on groups of equal number.

* `p`, `T`, `k`, `hT`, `h1`, `h2`: as in `bornLoss_level`

The result says that the ranking by `−bornLoss T` meets `RankEqual`. -/
theorem ahead_rankEqual (hT : LevelTerm p.ξ k T) (h1 : AxiomTermAbsent p T)
    (h2 : AxiomTermOrder p T) : RankEqual fun m => -bornLoss T m := by
  obtain ⟨κ, hκ⟩ := bornLoss_level hT h1 h2
  refine ((level_family _).2 ⟨p.ξ, κ, p.ξ_pos, fun m m' hm hm' => ?_⟩).1
  rw [hκ m hm.power_nonneg, hκ m' hm'.power_nonneg, neg_le_neg_iff]

/-- **The conflicts for one moment reach the births to come**: a metric that ranks groups alike
before and after they are born has the repugnant or the sadistic conclusion for births to come, and
it fails weak non-sadism or weak quality addition for them.

* `p`: the exponents and rates of long-term power (implicit)
* `T`: what a person adds to powerlessness, given whether they live now and there, and their power
  (implicit)
* `k`, `hT`: the number that belongs to the level: living persons add `2^(−ξ x) − k`
* `b`, `hb`: the power up to which a power is called small
* `c`: the power that weak quality addition asks for
* `h1`: who lives neither now nor there changes nothing
* `h2`: groups are ranked alike before and after they are born

The result says that neither pair of conditions holds as a whole. -/
theorem ahead_conflict (hb : 0 < b) (c : ℝ) (hT : LevelTerm p.ξ k T) (h1 : AxiomTermAbsent p T)
    (h2 : AxiomTermOrder p T) :
    ¬ (AxiomNoRepugnant b (fun _ m => -bornLoss T m) ∧
      AxiomNoSadistic b fun _ m => -bornLoss T m) ∧
    ¬ (AxiomWeakNonSadism b (fun m => -bornLoss T m) ∧
      AxiomWeakQuality b c fun m => -bornLoss T m) :=
  ⟨fun h => (ahead_rankEqual hT h1 h2).repugnant_of_noSadistic hb h.2 h.1,
    (ahead_rankEqual hT h1 h2).not_nonSadism_quality⟩

/-- **The price of avoiding both conclusions for births to come**: the metric ranks some groups in
another way before than after they are born.

* `p`: the exponents and rates of long-term power (implicit)
* `T`: what a person adds to powerlessness, given whether they live now and there, and their power
  (implicit)
* `k`, `hT`: the number that belongs to the level: living persons add `2^(−ξ x) − k`
* `b`, `hb`: the power up to which a power is called small
* `h1`: who lives neither now nor there changes nothing
* `h3`, `h4`: births to come have neither the repugnant nor the sadistic conclusion

The result says that `AxiomTermOrder` fails. -/
theorem ahead_price (hb : 0 < b) (hT : LevelTerm p.ξ k T) (h1 : AxiomTermAbsent p T)
    (h3 : AxiomNoRepugnant b fun _ m => -bornLoss T m)
    (h4 : AxiomNoSadistic b fun _ m => -bornLoss T m) : ¬ AxiomTermOrder p T :=
  fun h2 => (ahead_conflict hb 0 hT h1 h2).1 ⟨h3, h4⟩

/-- **Births that are never a gain avoid both conclusions**, if births with at least the power `b`
are no loss either. But then more power for all who will be born is not always better.

* `T`: what a person adds to powerlessness, given whether they live now and there, and their power
  (implicit)
* `b`, `hb`: the power up to which a power is called small
* `g`, `hg`: what the birth of one person adds, as a function of their power
* `h0`: no birth is a gain
* `hgb`: births with at least the power `b` change nothing

The result is the two conditions that hold and the one that fails. -/
theorem ahead_escape {g : ℝ → ℝ} (hg : ∀ x, T (false, true) x - T (false, false) x = g x)
    (h0 : ∀ x, 0 ≤ x → 0 ≤ g x) (hb : 0 ≤ b) (hgb : ∀ x, b ≤ x → g x = 0) :
    AxiomNoRepugnant b (fun _ m => -bornLoss T m) ∧ AxiomNoSadistic b (fun _ m => -bornLoss T m) ∧
      ¬ AxiomMoreForEquals fun m => -bornLoss T m := by
  have e : ∀ ω x, b ≤ x → bornLoss T {(ω, x)} = 0 := fun ω x hx => by
    rw [bornLoss_one, hg, hgb x hx, mul_zero]
  refine ⟨fun h => ?_, fun N m a d _ _ _ h1 h2 ha hd => ?_, fun h => ?_⟩
  · obtain ⟨k, N, -, -, h⟩ := h 1 b (b + 1) one_pos hb (lt_add_one b)
    simp only [e _ _ le_rfl, e _ _ (lt_add_one b).le] at h
    exact lt_irrefl _ h
  · show -bornLoss T (m + a) ≤ -bornLoss T (m + d)
    rw [bornLoss_add, bornLoss_add]
    have hd0 : bornLoss T d = 0 := by
      rw [bornLoss]
      refine Multiset.sum_eq_zero fun y hy => ?_
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hy
      rw [hg, hgb _ (hd q hq).le, mul_zero]
    have ha0 : 0 ≤ bornLoss T a := by
      refine Multiset.sum_nonneg fun y hy => ?_
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hy
      have hq' : q ∈ m + a := Multiset.mem_add.2 (Or.inr hq)
      rw [hg]
      exact mul_nonneg (h1.profile.weight_pos q hq').le (h0 _ (h1.profile.power_nonneg q hq'))
    linarith
  · have := h 1 b (b + 1) one_pos hb (lt_add_one b)
    simp only [e _ _ le_rfl, e _ _ (lt_add_one b).le] at this
    exact lt_irrefl _ this

/-- What one birth adds under the asymmetry.

* `ξ`: the exponent of the metric over persons
* `b`: the power from which on a birth changes nothing
* `x`: the power of the person

The result is an equation. -/
theorem bornLoss_asym (ξ b x : ℝ) : asymTerm ξ b (false, true) x - asymTerm ξ b (false, false) x
    = max (lowOf ξ x - lowOf ξ b) 0 := by
  rw [(asym_apply ξ b x).2.1, (asym_apply ξ b x).2.2, sub_zero]

/-- **The asymmetry avoids both conclusions for births to come**, and gives up that more power for
all who will be born is better.

* `b`: the power from which on a birth changes nothing (implicit)
* `ξ`, `hξ`: the exponent of the metric over persons
* `hb`: this power is not negative

The result is the two conditions that hold and the one that fails. -/
theorem asym_ahead (hξ : 0 < ξ) (hb : 0 ≤ b) :
    AxiomNoRepugnant b (fun _ m => -bornLoss (asymTerm ξ b) m) ∧
      AxiomNoSadistic b (fun _ m => -bornLoss (asymTerm ξ b) m) ∧
        ¬ AxiomMoreForEquals fun m => -bornLoss (asymTerm ξ b) m :=
  ahead_escape (fun x => bornLoss_asym ξ b x) (fun _ _ => le_max_right _ _) hb fun _ hx =>
    max_eq_right (sub_nonpos.2 ((lowOf_le_iff hξ).2 hx))

/-- **If only those count who live now, births to come are all alike.** So both conclusions are
avoided, at the same price.

* `b`, `hb`: the power up to which a power is called small
* `ξ`: the exponent of the metric over persons

The result is that no birth adds anything, the two conditions that hold and the one that fails. -/
theorem now_ahead (ξ : ℝ) (hb : 0 ≤ b) :
    (∀ m, bornLoss (weightTerm ξ weightNow) m = 0) ∧
      AxiomNoRepugnant b (fun _ m => -bornLoss (weightTerm ξ weightNow) m) ∧
        AxiomNoSadistic b (fun _ m => -bornLoss (weightTerm ξ weightNow) m) ∧
          ¬ AxiomMoreForEquals fun m => -bornLoss (weightTerm ξ weightNow) m := by
  have e : ∀ x, weightTerm ξ weightNow (false, true) x - weightTerm ξ weightNow (false, false) x
      = 0 := fun x => by
    show weightNow (false, true) * lowOf ξ x - weightNow (false, false) * lowOf ξ x = 0
    rw [show weightNow (false, true) = 0 from rfl, show weightNow (false, false) = 0 from rfl]
    ring
  refine ⟨fun m => ?_, ahead_escape e (fun _ _ => le_rfl) hb fun _ _ => rfl⟩
  rw [bornLoss]
  refine Multiset.sum_eq_zero fun y hy => ?_
  obtain ⟨q, _, rfl⟩ := Multiset.mem_map.1 hy
  rw [e, mul_zero]

end Births

end SafeAgents
