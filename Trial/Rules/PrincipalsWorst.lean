import Trial.Rules.PrincipalsSay
import Trial.Power.WholeAggForm

/-!
# Several principals at one choice: the worst off first

A third rule for several people, next to those of `Trial/Rules/Principals.lean`: an action is worth
`W(a) = −(1/ξ) log₂ ∑_i ω_i 2^(−ξ Q_i(a))` for all of them together, and `π(a) ∝ exp(α W(a))`
(`worstRule`). This is the mean over persons that the note's metric of power uses, with the values
`Q_i` in the place of the powers. `ω_i` is the number of humans whom player `i` stands for. For
`ξ > 0` the worse off a person is with the action, the more their value counts.

**Characterisation** (`worst_iff`). The rule reads of an action the **profile**: the list of pairs
`(ω_i, Q_i(a))`. Let there be at least three actions. A positive rule that does not read the names
of the actions (`AxiomD2`), and in which other actions do not matter for the ratio of two
probabilities (`AxiomD4`), has this form, with some `α > 0` and some `ξ ≠ 0`, if and only if

* a player who stands for `ω + ω'` humans may be split into two (`SplitFree`);
* a further person with the same value in both of two actions does not change which of the two is
  more probable, whatever the sizes of the two groups (`OthersFree`);
* an amount that is added to all values of everybody, in every action, changes nothing
  (`AllRaised`);
* of two actions with the same persons, the one that is worth more to everybody by the same amount
  is more probable (`RaiseCounts`).

The proof uses the theorem on the mean of the metric (`aggForms_iff`). The number of persons may
differ from action to action. With one sum, `∑_i ω_i Q_i`, an amount that is added to all values
would then count more for the action with more persons, so the third axiom excludes it. If the
persons were the same in all actions, one sum would meet all these axioms, too **[by hand]**.

**Further facts.** An amount that is added to the values of one person changes the rule, as soon as
there are two persons (`worst_not_noZero`; `worst_reads_zero` is an example). For fixed persons
(`worstOfRule`) and `ξ > 0`, everybody can take over by saying that all other actions are a disaster
for them (`worst_takeOver`); and a compromise that is nearly the best for two persons gets a
probability near 1, if the robot assists firmly enough (`worst_compromise`).

The rules stand side by side; nothing is adopted (rulings 91, 109 and 119).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open WholeAgg

open WholeLow (lowOf lowOf_pos)

variable {I A : Type}

/-! ### The data, the rule, the axioms -/

/-- **A group with values**: a multiset of pairs, one for each player: the number of humans that the
player stands for, and the player's value, any real number. There is at least one player, and every
player stands for a positive number of humans. -/
def groups : Set (Multiset (ℝ × ℝ)) := {m | m ≠ 0 ∧ ∀ q ∈ m, 0 < q.1}

/-- **The worst off first**: `π(a) ∝ exp(α W(a))` with `W(a) = −(1/ξ) log₂ ∑_i ω_i 2^(−ξ Q_i(a))`.

* `A`: the actions
* `α`: how firmly the robot assists
* `ξ`: how much more the worse off count

The result is a rule that reads a profile of each action: the pairs of the number of humans that a
player stands for, and the player's value. -/
noncomputable def worstRule (α ξ : ℝ) : DataRule (Multiset (ℝ × ℝ)) A :=
  luceRule fun m => Real.exp (α * aggOf ξ m)

/-- **A player may be split into two** with the same value, in the data of one action.

* `A`: the actions (implicit)
* `R`: the rule

The result is a proposition. -/
def SplitFree (R : DataRule (Multiset (ℝ × ℝ)) A) : Prop :=
  ∀ (ω ω' q : ℝ) (m : Multiset (ℝ × ℝ)), (ω, q) ::ₘ (ω', q) ::ₘ m ∈ groups →
    ∀ (l : List A) (x x' : A → Multiset (ℝ × ℝ)), IsMenu groups l x → IsMenu groups l x' →
      ∀ b ∈ l, x b = (ω + ω', q) ::ₘ m → x' b = (ω, q) ::ₘ (ω', q) ::ₘ m →
        (∀ c ∈ l, c ≠ b → x' c = x c) → ∀ a ∈ l, actProb R l x' a = actProb R l x a

/-- **A further person who has the same value in all actions does not change which of two actions is
more probable.**

* `A`: the actions (implicit)
* `R`: the rule

The result is a proposition. -/
def OthersFree (R : DataRule (Multiset (ℝ × ℝ)) A) : Prop :=
  ∀ q : ℝ × ℝ, 0 < q.1 → ∀ (l : List A) (x : A → Multiset (ℝ × ℝ)), IsMenu groups l x →
    ∀ a ∈ l, ∀ b ∈ l, (actProb R l (fun c => q ::ₘ x c) a ≤ actProb R l (fun c => q ::ₘ x c) b ↔
      actProb R l x a ≤ actProb R l x b)

/-- **An amount that is added to all values of everybody, in every action, changes nothing.**

* `A`: the actions (implicit)
* `R`: the rule

The result is a proposition. -/
def AllRaised (R : DataRule (Multiset (ℝ × ℝ)) A) : Prop :=
  ∀ t : ℝ, InvariantUnder groups (raise t) R

/-- **Of two actions with the same persons, the one with which everybody has the same amount more is
more probable.**

* `A`: the actions (implicit)
* `R`: the rule

The result is a proposition. -/
def RaiseCounts (R : DataRule (Multiset (ℝ × ℝ)) A) : Prop :=
  ∀ (l : List A) (x : A → Multiset (ℝ × ℝ)), IsMenu groups l x → ∀ a ∈ l, ∀ b ∈ l, ∀ t : ℝ, 0 < t →
    x a = raise t (x b) → actProb R l x b < actProb R l x a

/-! ### Facts on groups -/

/-- raising the values keeps a group a group.

* `t`, `m`, `hm`: the amount and the group

The result is the membership. -/
theorem raise_mem (t : ℝ) {m : Multiset (ℝ × ℝ)} (hm : m ∈ groups) : raise t m ∈ groups := by
  refine ⟨fun h => hm.1 (Multiset.map_eq_zero.1 h), fun q hq => ?_⟩
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
  exact hm.2 r hr

/-- two raises are one.

* `s`, `t`, `m`: the amounts and the group

The result is the equation. -/
theorem raise_raise (s t : ℝ) (m : Multiset (ℝ × ℝ)) :
    raise s (raise t m) = raise (s + t) m := by
  rw [raise, raise, raise, Multiset.map_map]
  refine Multiset.map_congr rfl fun q _ => ?_
  show (q.1, q.2 + t + s) = (q.1, q.2 + (s + t))
  rw [add_assoc, add_comm t s]

/-- every group is a profile after a raise by some amount.

* `m`, `hm`: the group

The result: an amount that makes all values at least 0. -/
theorem raise_profile {m : Multiset (ℝ × ℝ)} (hm : m ∈ groups) : ∃ t, IsProfile (raise t m) := by
  have h : ∀ m : Multiset (ℝ × ℝ), ∃ t : ℝ, ∀ q ∈ m, 0 ≤ q.2 + t := by
    intro m
    induction m using Multiset.induction_on with
    | empty => exact ⟨0, fun q hq => absurd hq (Multiset.notMem_zero q)⟩
    | cons r m ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨max t (-r.2), fun q hq => ?_⟩
      rcases Multiset.mem_cons.1 hq with rfl | hq
      · linarith [le_max_right t (-q.2)]
      · linarith [ht q hq, le_max_left t (-r.2)]
  obtain ⟨t, ht⟩ := h m
  have h1 := raise_mem t hm
  exact ⟨t, h1.1, h1.2, fun q hq => by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    exact ht r hr⟩

/-- the mean of a raised group is the raised mean.

* `ξ`, `hξ`: the exponent, not 0
* `t`, `m`, `hm`: the amount and the group

The result is the equation. -/
theorem aggOf_raise {ξ : ℝ} (hξ : ξ ≠ 0) (t : ℝ) {m : Multiset (ℝ × ℝ)} (hm : m ∈ groups) :
    aggOf ξ (raise t m) = aggOf ξ m + t := by
  rw [aggOf, aggLow_raise, levelL_mul ξ (lowOf_pos ξ t) (aggLow_pos ξ hm.1 hm.2),
    WholeLow.levelL_lowOf hξ, aggOf, add_comm]

/-! ### The characterisation -/

/-- **The rules that put the worse off (or the better off) first, by axioms.**

* `A`: the actions (implicit)
* `hA`: there are at least three actions
* `R`, `hR`: a rule that reads groups with values, and its laws

The result: the names of the actions do not matter, the rule is positive, other actions do not
matter for the ratio of two probabilities, and it meets `SplitFree`, `OthersFree`, `AllRaised` and
`RaiseCounts`, if and only if it is `∝ exp(α W)` with `W = −(1/ξ) log₂ ∑_i ω_i 2^(−ξ Q_i)`, for some
`α > 0` and some `ξ ≠ 0`. -/
theorem worst_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {R : DataRule (Multiset (ℝ × ℝ)) A} (hR : R.IsRuleOn groups) :
    (AxiomD2 groups R ∧ AxiomD3 groups R ∧ AxiomD4 groups R ∧ SplitFree R ∧ OthersFree R ∧
      AllRaised R ∧ RaiseCounts R) ↔
      ∃ α ξ : ℝ, 0 < α ∧ ξ ≠ 0 ∧ SameOn groups R (worstRule α ξ) := by
  constructor
  · rintro ⟨h2, h3, h4, hS, hO, hT, hC⟩
    obtain ⟨v, hv, hs⟩ := luceForm_of_axioms hA hR h2 h3 h4
    obtain ⟨a₀, b₀, -, hab, -, -⟩ := hA
    have ha : a₀ ∈ [a₀, b₀] := List.mem_cons_self
    have hb : b₀ ∈ [a₀, b₀] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
    -- two groups
    have pair : ∀ m ∈ groups, ∀ m' ∈ groups, ∃ x : A → Multiset (ℝ × ℝ), x a₀ = m ∧ x b₀ = m' ∧
        IsMenu groups [a₀, b₀] x := fun m hm m' hm' => by
      obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab m m'
      exact ⟨x, hxa, hxb, isMenu_pair hab (hxa ▸ hm) (hxb ▸ hm')⟩
    have probs : ∀ {x : A → Multiset (ℝ × ℝ)}, IsMenu groups [a₀, b₀] x →
        actProb R [a₀, b₀] x a₀ = v (x a₀) / (v (x a₀) + v (x b₀)) ∧
          actProb R [a₀, b₀] x b₀ = v (x b₀) / (v (x a₀) + v (x b₀)) := fun {x} hm => by
      rw [hs _ x hm a₀ ha, hs _ x hm b₀ hb]
      exact actProb_luceRule_pair v hab x
    have hle : ∀ {x : A → Multiset (ℝ × ℝ)}, IsMenu groups [a₀, b₀] x →
        (actProb R [a₀, b₀] x a₀ ≤ actProb R [a₀, b₀] x b₀ ↔ v (x a₀) ≤ v (x b₀)) :=
      fun {x} hm => by
        rw [(probs hm).1, (probs hm).2, div_le_div_iff_of_pos_right
          (add_pos (hv _ (hm.mem _ ha)) (hv _ (hm.mem _ hb)))]
    -- raising all values
    have hq : ∀ (t : ℝ), ∀ m ∈ groups, ∀ m' ∈ groups, v (raise t m) * v m' = v (raise t m') * v m :=
      fun t m hm m' hm' => luceRule_ratio_of_invariant ⟨a₀, b₀, hab⟩ hv (hs.invariantUnder (hT t))
        hm hm' (raise_mem t hm) (raise_mem t hm')
    set o : Multiset (ℝ × ℝ) := {(1, 0)} with ho
    have hog : o ∈ groups := ⟨Multiset.singleton_ne_zero _, fun q hq => by
      rw [Multiset.mem_singleton.1 hq]
      exact one_pos⟩
    have ho0 := hv o hog
    obtain ⟨hα, hlin⟩ := additive_strictMono_linear
      (fun t => Real.log (v (raise t o)) - Real.log (v o))
      (fun s t hst => by
        refine sub_lt_sub_right (Real.log_lt_log (hv _ (raise_mem s hog)) ?_) _
        obtain ⟨x, hxa, hxb, hm⟩ := pair _ (raise_mem t hog) _ (raise_mem s hog)
        have h := hC _ x hm a₀ ha b₀ hb (t - s) (sub_pos.2 hst) (by
          rw [hxa, hxb, raise_raise, sub_add_cancel])
        have h' := mt (hle hm).2 (not_le.2 h)
        rw [hxa, hxb] at h'
        exact not_le.1 h')
      fun s t => by
        have h := congrArg Real.log (hq s (raise t o) (raise_mem t hog) o hog)
        rw [raise_raise, Real.log_mul (hv _ (raise_mem _ hog)).ne' ho0.ne',
          Real.log_mul (hv _ (raise_mem s hog)).ne' (hv _ (raise_mem t hog)).ne'] at h
        linarith
    set α : ℝ := Real.log (v (raise 1 o)) - Real.log (v o) with hαd
    have hlog : ∀ t, ∀ m ∈ groups, Real.log (v (raise t m)) = Real.log (v m) + α * t := by
      intro t m hm
      have h := congrArg Real.log (hq t m hm o hog)
      rw [Real.log_mul (hv _ (raise_mem t hm)).ne' ho0.ne',
        Real.log_mul (hv _ (raise_mem t hog)).ne' (hv m hm).ne'] at h
      linarith [hlin t]
    -- the mean over the persons
    have hprof : ∀ {m : Multiset (ℝ × ℝ)}, IsProfile m → m ∈ groups := fun h =>
      ⟨h.ne_zero, h.weight_pos⟩
    have hdiv : ∀ {u w : ℝ}, u / α ≤ w / α ↔ u ≤ w := div_le_div_iff_of_pos_right hα
    obtain ⟨ξ, c, hξ, hΦ⟩ := (aggForms_iff fun m => Real.log (v m) / α).1 ⟨
      fun ω ω' q m hm => by
        have hg := hprof hm
        have hj : (ω + ω', q) ::ₘ m ∈ groups := ⟨Multiset.cons_ne_zero, fun r hr => by
          rcases Multiset.mem_cons.1 hr with rfl | hr
          · exact add_pos (hg.2 (ω, q) (Multiset.mem_cons_self _ _))
              (hg.2 (ω', q) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
          · exact hg.2 r (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))⟩
        obtain ⟨x, hxa, hxb, hx⟩ := pair _ hj _ hj
        obtain ⟨y, hya, hyb, hy⟩ := pair _ hj _ hg
        have h := hS ω ω' q m hg _ x y hx hy b₀ hb hxb hyb (fun d hd hdb => by
          rcases List.mem_pair.1 hd with rfl | rfl
          · rw [hya, hxa]
          · exact absurd rfl hdb) a₀ ha
        have j0 := hv _ hj
        have g0 := hv _ hg
        rw [(probs hx).1, (probs hy).1, hxa, hxb, hya, hyb,
          div_eq_div_iff (add_pos j0 g0).ne' (add_pos j0 j0).ne'] at h
        show Real.log _ / α = Real.log _ / α
        rw [add_left_cancel (mul_left_cancel₀ j0.ne' h)],
      fun q m m' hq1 _ hm hm' => by
        have h1 : ∀ {m : Multiset (ℝ × ℝ)}, m ∈ groups → q ::ₘ m ∈ groups := fun h =>
          ⟨Multiset.cons_ne_zero, fun r hr => by
            rcases Multiset.mem_cons.1 hr with rfl | hr
            · exact hq1
            · exact h.2 r hr⟩
        obtain ⟨x, hxa, hxb, hx⟩ := pair _ (hprof hm) _ (hprof hm')
        have hx' : IsMenu groups [a₀, b₀] fun d => q ::ₘ x d :=
          ⟨hx.ne_nil, hx.nodup, fun d hd => h1 (hx.mem d hd)⟩
        have h := hO q hq1 _ x hx a₀ ha b₀ hb
        rw [hle hx, hle hx'] at h
        simp only [hxa, hxb] at h
        show Real.log _ / α ≤ Real.log _ / α ↔ Real.log _ / α ≤ Real.log _ / α
        rw [hdiv, hdiv, Real.log_le_log_iff (hv _ (h1 (hprof hm))) (hv _ (h1 (hprof hm'))),
          Real.log_le_log_iff (hv _ (hprof hm)) (hv _ (hprof hm'))]
        exact h,
      fun t m _ hm => by
        show Real.log _ / α = Real.log _ / α + t
        rw [hlog t m (hprof hm), add_div, mul_div_cancel_left₀ _ hα.ne']⟩
    refine ⟨α, ξ, hα, hξ, fun l x hm a ha => (hs l x hm a ha).trans ?_⟩
    refine luce_factor (Real.exp_pos (α * c)) (fun m hm => ?_) l x hm a ha
    obtain ⟨t, ht⟩ := raise_profile hm
    have h := hΦ _ ht
    simp only [hlog t m hm, aggOf_raise hξ t hm] at h
    rw [div_eq_iff hα.ne'] at h
    rw [← Real.exp_add, ← Real.exp_log (hv m hm)]
    congr 1
    linarith
  · rintro ⟨α, ξ, hα, hξ, h⟩
    set v : Multiset (ℝ × ℝ) → ℝ := fun m => Real.exp (α * aggOf ξ m) with hvd
    have hv : ∀ m ∈ groups, 0 < v m := fun _ _ => Real.exp_pos _
    have hle : ∀ {l : List A} {x : A → Multiset (ℝ × ℝ)}, IsMenu groups l x → ∀ a ∈ l, ∀ b ∈ l,
        (actProb R l x a ≤ actProb R l x b ↔ aggOf ξ (x a) ≤ aggOf ξ (x b)) := by
      intro l x hm a ha b hb
      rw [h l x hm a ha, h l x hm b hb, worstRule, actProb_luceRule _ hm.nodup x ha,
        actProb_luceRule _ hm.nodup x hb, div_le_div_iff_of_pos_right
          (sum_map_pos_of_pos hm.ne_nil fun _ _ => Real.exp_pos _), Real.exp_le_exp,
        mul_le_mul_iff_right₀ hα]
    refine ⟨fun σ l l' x x' hm hm' hp hx a ha => ?_, fun l x hm a ha => ?_,
      fun l l' x hm hm' a b ha hb ha' hb' => ?_,
      fun ω ω' q m _ l x x' hm hm' b _ hxb hxb' hc a ha => ?_, fun q hq l x hm a ha b hb => ?_,
      fun t l x hm hm' a ha => ?_, fun l x hm a ha b hb t ht hab => ?_⟩
    · rw [h l x hm a ha, h l' x' hm' (σ a) (hp.mem_iff.2 (List.mem_map_of_mem ha))]
      exact luceRule_axiomD2 groups v σ l l' x x' hm hm' hp hx a ha
    · rw [h l x hm a ha]
      exact luceRule_axiomD3 hv l x hm a ha
    · rw [h l x hm a ha, h l x hm b hb, h l' x hm' a ha', h l' x hm' b hb']
      exact luceRule_axiomD4 groups v l l' x hm hm' a b ha hb ha' hb'
    · have e : ∀ c ∈ l, v (x' c) = v (x c) := fun c hcl => by
        by_cases hcb : c = b
        · rw [hcb, hxb, hxb']
          show Real.exp (α * _) = Real.exp (α * _)
          rw [aggOf, aggOf, aggLow_cons, aggLow_cons, aggLow_cons]
          congr 3
          ring
        · rw [hc c hcl hcb]
      rw [h l x' hm' a ha, h l x hm a ha, worstRule, actProb_luceRule _ hm.nodup x' ha,
        actProb_luceRule _ hm.nodup x ha]
      exact congrArg₂ (· / ·) (e a ha) (congrArg List.sum (List.map_congr_left e))
    · have hm' : IsMenu groups l fun c => q ::ₘ x c := ⟨hm.ne_nil, hm.nodup, fun c hc =>
        ⟨Multiset.cons_ne_zero, fun r hr => by
          rcases Multiset.mem_cons.1 hr with rfl | hr
          · exact hq
          · exact (hm.mem c hc).2 r hr⟩⟩
      rw [hle hm' a ha b hb, hle hm a ha b hb]
      have hp := mul_pos hq (lowOf_pos ξ q.2)
      have h1 := aggLow_pos ξ (hm.mem a ha).1 (hm.mem a ha).2
      have h2 := aggLow_pos ξ (hm.mem b hb).1 (hm.mem b hb).2
      rw [aggOf, aggOf, aggOf, aggOf, aggLow_cons, aggLow_cons]
      rcases lt_or_gt_of_ne hξ with h | h
      · rw [levelL_le_iff_neg h (add_pos hp h1) (add_pos hp h2), levelL_le_iff_neg h h1 h2,
          add_le_add_iff_left]
      · rw [levelL_le_iff h (add_pos hp h1) (add_pos hp h2), levelL_le_iff h h1 h2,
          add_le_add_iff_left]
    · have e : ∀ c ∈ l, v (raise t (x c)) = Real.exp (α * t) * v (x c) := fun c hc => by
        show Real.exp _ = Real.exp _ * Real.exp _
        rw [← Real.exp_add, aggOf_raise hξ t (hm.mem c hc)]
        congr 1
        ring
      rw [h l _ hm' a ha, h l x hm a ha, worstRule, actProb_luceRule _ hm.nodup _ ha,
        actProb_luceRule _ hm.nodup x ha]
      show v (raise t (x a)) / (l.map fun c => v (raise t (x c))).sum =
        v (x a) / (l.map fun c => v (x c)).sum
      rw [e a ha, List.map_congr_left e, List.sum_map_mul_left,
        mul_div_mul_left _ _ (Real.exp_pos _).ne']
    · refine not_le.1 fun hba => ?_
      rw [hle hm a ha b hb, hab, aggOf_raise hξ t (hm.mem b hb)] at hba
      linarith

/-! ### One person's scale -/

/-- **An amount that is added to the values of one person changes the rule.** Two persons, each of
whom stands for one human, and two actions with the values `(1, 0)` and `(0, 1)`: both actions have
the same probability. After 1 is added to both values of the first person, they do not.

* `A`: the actions (implicit)
* `hxa`, `hxb`, `hya`, `hyb`: `x a = {(1, 1), (1, 0)}`; `x b = {(1, 0), (1, 1)}`; `y a = {(1, 2),
  (1, 0)}`; `y b = {(1, 1), (1, 1)}`
* `a`, `b`, `hab`: two different actions
* `α`, `hα`, `ξ`, `hξ`: the parameters of the rule, with `α > 0` and `ξ ≠ 0`
* `x`, `y`: the data before and after

The result is both facts. -/
theorem worst_reads_zero {a b : A} (hab : a ≠ b) {α ξ : ℝ} (hα : 0 < α) (hξ : ξ ≠ 0)
    {x y : A → Multiset (ℝ × ℝ)} (hxa : x a = {(1, 1), (1, 0)}) (hxb : x b = {(1, 0), (1, 1)})
    (hya : y a = {(1, 2), (1, 0)}) (hyb : y b = {(1, 1), (1, 1)}) :
    actProb (worstRule α ξ) [a, b] x a = actProb (worstRule α ξ) [a, b] x b ∧
      actProb (worstRule α ξ) [a, b] y a ≠ actProb (worstRule α ξ) [a, b] y b := by
  have hn : [a, b].Nodup := by simp [hab]
  have ha : a ∈ [a, b] := List.mem_cons_self
  have hb : b ∈ [a, b] := List.mem_cons_of_mem _ List.mem_cons_self
  constructor
  · rw [worstRule, actProb_luceRule _ hn x ha, actProb_luceRule _ hn x hb, hxa, hxb,
      Multiset.pair_comm]
  · intro h
    have hp : 0 < ([a, b].map fun c => Real.exp (α * aggOf ξ (y c))).sum :=
      sum_map_pos_of_pos (List.cons_ne_nil _ _) fun _ _ => Real.exp_pos _
    rw [worstRule, actProb_luceRule _ hn y ha, actProb_luceRule _ hn y hb,
      div_left_inj₀ hp.ne', Real.exp_eq_exp, mul_right_inj' hα.ne', hya, hyb, aggOf, aggOf,
      Multiset.insert_eq_cons, Multiset.insert_eq_cons, aggLow_cons, aggLow_cons,
      aggLow_singleton, aggLow_singleton] at h
    simp only [one_mul] at h
    have p0 := lowOf_pos ξ 0
    have p1 := lowOf_pos ξ 1
    have p2 := lowOf_pos ξ 2
    have h1 : lowOf ξ 2 + lowOf ξ 0 = lowOf ξ 1 + lowOf ξ 1 := by
      rcases lt_or_gt_of_ne hξ with hneg | hpos
      · exact le_antisymm ((levelL_le_iff_neg hneg (add_pos p2 p0) (add_pos p1 p1)).1 h.le)
          ((levelL_le_iff_neg hneg (add_pos p1 p1) (add_pos p2 p0)).1 h.ge)
      · exact le_antisymm ((levelL_le_iff hpos (add_pos p1 p1) (add_pos p2 p0)).1 h.ge)
          ((levelL_le_iff hpos (add_pos p2 p0) (add_pos p1 p1)).1 h.le)
    have h0 : lowOf ξ 0 = 1 := by simp [lowOf]
    have h2 : lowOf ξ 2 = lowOf ξ 1 * lowOf ξ 1 := by
      rw [lowOf, lowOf, ← Real.rpow_add two_pos]
      congr 1
      ring
    have h3 : lowOf ξ 1 = 1 := by
      rw [h0, h2] at h1
      nlinarith [sq_nonneg (lowOf ξ 1 - 1)]
    have h4 := congrArg Real.log h3
    rw [lowOf, Real.log_rpow two_pos, Real.log_one, mul_one] at h4
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact hξ (neg_eq_zero.1 h5)
    · exact (Real.log_pos one_lt_two).ne' h5

/-! ### Fixed persons -/

/-- **The group with given numbers of humans and given values.**

* `I`: the principals (implicit)
* `[Fintype I]`: `I` is finite
* `ω`, `x`: for each player the number of humans that they stand for, and their value

The result is the multiset of pairs. -/
def groupOf [Fintype I] (ω x : I → ℝ) : Multiset (ℝ × ℝ) := Finset.univ.val.map fun i => (ω i, x i)

/-- **The worst off first, for fixed persons.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`: `I` is finite
* `α`, `ξ`: the parameters of the rule
* `ω`: for each player the number of humans that they stand for

The result is a rule that reads one number for each person. -/
noncomputable def worstOfRule [Fintype I] (α ξ : ℝ) (ω : I → ℝ) : DataRule (I → ℝ) A :=
  fun l x => worstRule α ξ l fun a => groupOf ω (x a)

/-- the sum in the mean over fixed persons.

* `I`: the principals (implicit)
* `[Fintype I]`: `I` is finite
* `ξ`, `ω`, `x`: the exponent, the numbers of humans and the values

The result is the formula. -/
theorem aggLow_groupOf [Fintype I] (ξ : ℝ) (ω x : I → ℝ) :
    aggLow ξ (groupOf ω x) = ∑ i, ω i * lowOf ξ (x i) := by
  show ((Finset.univ.val.map fun i => (ω i, x i)).map _).sum = _
  rw [Multiset.map_map]
  rfl

/-- the group of fixed persons is a group.

* `I`: the principals (implicit)
* `[Fintype I]`, `[Nonempty I]`: `I` is finite; `I` is not empty
* `ω`, `hω`, `x`: positive numbers of humans, and values

The result is the membership. -/
theorem groupOf_mem [Fintype I] [Nonempty I] {ω : I → ℝ} (hω : ∀ i, 0 < ω i) (x : I → ℝ) :
    groupOf ω x ∈ groups := by
  refine ⟨fun h => ?_, fun q hq => ?_⟩
  · have h1 := Multiset.map_eq_zero.1 h
    exact (Finset.univ_nonempty (α := I)).ne_empty (Finset.val_eq_zero.1 h1)
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hq
    exact hω i

/-- **With the worst off first, what is at least as good for everybody is at least as probable.**

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`, `[Nonempty I]`: `I` is finite; `I` is not empty
* `α`, `hα`, `ξ`, `hξ`: the parameters of the rule, `α ≥ 0` and `ξ > 0`
* `ω`, `hω`: the numbers of humans, all positive

The result is `AllAgree`. -/
theorem worst_agree [Fintype I] [Nonempty I] {α ξ : ℝ} (hα : 0 ≤ α) (hξ : 0 < ξ) {ω : I → ℝ}
    (hω : ∀ i, 0 < ω i) : AllAgree (worstOfRule α ξ ω : DataRule (I → ℝ) A) :=
  fun l x hm a ha b hb hab => by
    show actProb (luceRule fun m => Real.exp (α * aggOf ξ m)) l (fun c => groupOf ω (x c)) b ≤
      actProb (luceRule fun m => Real.exp (α * aggOf ξ m)) l (fun c => groupOf ω (x c)) a
    rw [actProb_luceRule _ hm.nodup _ ha, actProb_luceRule _ hm.nodup _ hb]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hα))
      (sum_map_pos_of_pos hm.ne_nil fun _ _ => Real.exp_pos _).le
    have pos : ∀ y : I → ℝ, 0 < aggLow ξ (groupOf ω y) := fun y =>
      aggLow_pos ξ (groupOf_mem hω y).1 (groupOf_mem hω y).2
    refine (levelL_le_iff hξ (pos _) (pos _)).2 ?_
    rw [aggLow_groupOf, aggLow_groupOf]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (not_lt.1 fun h => absurd ((WholeLow.lowOf_lt_iff hξ).1 h) (not_lt.2 (hab i))) (hω i).le

/-- **With the worst off first the zero of one person's scale matters**, as soon as there are two
persons.

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `a`, `b`, `hab`: two different actions
* `α`, `hα`, `ξ`, `hξ`: the parameters of the rule, both different from 0
* `ω`, `hω`: the numbers of humans, all positive
* `i`, `j`, `hij`: two different persons

The result: the rule does not meet `NoZero`. -/
theorem worst_not_noZero [Fintype I] [DecidableEq I] {a b : A} (hab : a ≠ b) {α ξ : ℝ}
    (hα : α ≠ 0) (hξ : ξ ≠ 0) {ω : I → ℝ} (hω : ∀ i, 0 < ω i) {i j : I} (hij : i ≠ j) :
    ¬ NoZero (worstOfRule α ξ ω : DataRule (I → ℝ) A) := by
  intro h
  have : Nonempty I := ⟨i⟩
  set S : (I → ℝ) → ℝ := fun y => aggLow ξ (groupOf ω y) with hS
  have pos : ∀ y, 0 < S y := fun y => aggLow_pos ξ (groupOf_mem hω y).1 (groupOf_mem hω y).2
  obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab (0 : I → ℝ) (Pi.single j 1)
  have hn : [a, b].Nodup := by simp [hab]
  have hm : ∀ y : A → I → ℝ, IsMenu Set.univ [a, b] y := fun _ =>
    ⟨List.cons_ne_nil _ _, hn, fun _ _ => Set.mem_univ _⟩
  have h1 := h i 1 [a, b] x (hm _) (hm _) a List.mem_cons_self
  -- the four sums
  set u := lowOf ξ 1 with hu
  have hu1 : u ≠ 1 := by
    rw [hu, lowOf, mul_one]
    intro h0
    have h2 := congrArg (Real.logb 2) h0
    rw [Real.logb_rpow two_pos (by norm_num), Real.logb_one, neg_eq_zero] at h2
    exact hξ h2
  have low0 : lowOf ξ 0 = 1 := by simp [lowOf]
  have s0 : S 0 = ∑ k, ω k := by
    rw [hS]
    show aggLow ξ (groupOf ω 0) = _
    rw [aggLow_groupOf]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.zero_apply, low0, mul_one]
  have one : ∀ k₀ : I, S (Pi.single k₀ 1) = ∑ k, ω k + ω k₀ * (u - 1) := fun k₀ => by
    show aggLow ξ (groupOf ω (Pi.single k₀ 1)) = _
    rw [aggLow_groupOf, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
      ← Finset.add_sum_erase _ ω (Finset.mem_univ k₀), Pi.single_eq_same,
      Finset.sum_congr rfl fun k hk => by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), low0, mul_one]]
    ring
  have both : S (Pi.single j 1 + Pi.single i 1) = ∑ k, ω k + ω i * (u - 1) + ω j * (u - 1) := by
    show aggLow ξ (groupOf ω (Pi.single j 1 + Pi.single i 1)) = _
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    rw [aggLow_groupOf, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ ω (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj,
      ← Finset.add_sum_erase _ ω hj, Pi.add_apply, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, zero_add, add_zero,
      Finset.sum_congr rfl fun k hk => by
        rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk),
          Pi.single_eq_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)), add_zero, low0,
          mul_one]]
    ring
  -- the ratio of the two probabilities
  have pr : ∀ y : A → I → ℝ, actProb (worstOfRule α ξ ω) [a, b] y a =
      Real.exp (α * levelL ξ (S (y a))) /
        (Real.exp (α * levelL ξ (S (y a))) + Real.exp (α * levelL ξ (S (y b)))) := fun y =>
    (actProb_luceRule_pair (fun m => Real.exp (α * aggOf ξ m)) hab fun c => groupOf ω (y c)).1
  rw [pr, pr, div_eq_div_iff (by positivity) (by positivity)] at h1
  have h2 : Real.exp (α * levelL ξ (S (x a + Pi.single i 1))) * Real.exp (α * levelL ξ (S (x b))) =
      Real.exp (α * levelL ξ (S (x a))) * Real.exp (α * levelL ξ (S (x b + Pi.single i 1))) := by
    linear_combination h1
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp, ← mul_add, ← mul_add] at h2
  have h3 := mul_left_cancel₀ hα h2
  have h4 : S (x a + Pi.single i 1) * S (x b) = S (x a) * S (x b + Pi.single i 1) := by
    refine Real.logb_injOn_pos one_lt_two (Set.mem_Ioi.2 (mul_pos (pos _) (pos _)))
      (Set.mem_Ioi.2 (mul_pos (pos _) (pos _))) ?_
    rw [Real.logb_mul (pos _).ne' (pos _).ne', Real.logb_mul (pos _).ne' (pos _).ne']
    have h5 : -(1 / ξ) * Real.logb 2 (S (x a + Pi.single i 1)) + -(1 / ξ) * Real.logb 2 (S (x b)) =
        -(1 / ξ) * Real.logb 2 (S (x a)) + -(1 / ξ) * Real.logb 2 (S (x b + Pi.single i 1)) := h3
    rw [← mul_add, ← mul_add] at h5
    exact mul_left_cancel₀ (neg_ne_zero.2 (one_div_ne_zero hξ)) h5
  rw [hxa, hxb, zero_add, s0, one, one, both] at h4
  have h6 : ω i * (u - 1) * (ω j * (u - 1)) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 h6 with h7 | h7
  · exact (mul_ne_zero (hω i).ne' (sub_ne_zero.2 hu1)) h7
  · exact (mul_ne_zero (hω j).ne' (sub_ne_zero.2 hu1)) h7

/-- **With the worst off first everybody can take over**: they say that every other action is a
disaster for them.

* `I`, `A`: the principals, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`, `[Nonempty I]`: `I` is finite; equality in `I` can be decided;
  `I` is not empty
* `α`, `hα`, `ξ`, `hξ`: the parameters of the rule, both positive
* `ω`, `hω`: the numbers of humans, all positive
* `i`: the person

The result is `CanTakeOver`. -/
theorem worst_takeOver [Fintype I] [DecidableEq I] [Nonempty I] {α ξ : ℝ} (hα : 0 < α) (hξ : 0 < ξ)
    {ω : I → ℝ} (hω : ∀ i, 0 < ω i) (i : I) :
    CanTakeOver i (worstOfRule α ξ ω : DataRule (I → ℝ) A) := by
  classical
  intro l x hm a ha ε hε
  set v : (I → ℝ) → ℝ := fun y => Real.exp (α * aggOf ξ (groupOf ω y)) with hv
  -- what an action is worth at most, if it is worth `-T` to person `i`
  have low : ∀ (y : I → ℝ) (T : ℝ), v (Function.update y i (-T)) ≤
      Real.exp (α * (levelL ξ (ω i) - T)) := by
    intro y T
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hα.le)
    have h1 : 0 < ω i * lowOf ξ (-T) := mul_pos (hω i) (lowOf_pos ξ _)
    have h2 : ω i * lowOf ξ (-T) ≤ aggLow ξ (groupOf ω (Function.update y i (-T))) := by
      rw [aggLow_groupOf, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hω j).le (lowOf_pos ξ _).le)
    have h3 := (levelL_le_iff hξ (h1.trans_le h2) h1).2 h2
    rw [levelL_mul ξ (hω i) (lowOf_pos ξ _), WholeLow.levelL_lowOf hξ.ne', ← sub_eq_add_neg] at h3
    exact h3
  have hva : 0 < v (x a) := Real.exp_pos _
  have hN : (0 : ℝ) < l.length := Nat.cast_pos.2 (List.length_pos_iff.2 hm.ne_nil)
  -- how bad the person says that the other actions are
  set T : ℝ := levelL ξ (ω i) - Real.log (ε * v (x a) / l.length) / α with hT
  have hTe : Real.exp (α * (levelL ξ (ω i) - T)) = ε * v (x a) / l.length := by
    rw [hT, sub_sub_cancel, mul_div_cancel₀ _ hα.ne', Real.exp_log (by positivity)]
  refine ⟨fun c => if c = a then x a else Function.update (x c) i (-T), fun c _ j hj => ?_, ?_⟩
  · by_cases hc : c = a
    · simp only [hc, ite_true]
    · simp only [hc, ite_false]
      exact Function.update_of_ne hj _ _
  have hsum := ((List.perm_cons_erase ha).map fun c => v
    (if c = a then x a else Function.update (x c) i (-T))).sum_eq
  rw [List.map_cons, List.sum_cons] at hsum
  simp only [ite_true] at hsum
  have hrest : ((l.erase a).map fun c => v
      (if c = a then x a else Function.update (x c) i (-T))).sum ≤ ε * v (x a) := by
    have h1 : ((l.erase a).map fun c => v
        (if c = a then x a else Function.update (x c) i (-T))).sum ≤
          ((l.erase a).map fun _ => ε * v (x a) / l.length).sum :=
      List.sum_le_sum fun c hc => by
        rw [ite_eq_right ((hm.nodup.mem_erase_iff.1 hc).1)]
        exact (low (x c) T).trans hTe.le
    refine h1.trans ?_
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    have h2 : ((l.erase a).length : ℝ) ≤ l.length :=
      Nat.cast_le.2 (List.erase_sublist.length_le)
    calc ((l.erase a).length : ℝ) * (ε * v (x a) / l.length)
        ≤ l.length * (ε * v (x a) / l.length) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε * v (x a) := mul_div_cancel₀ _ hN.ne'
  show 1 - ε ≤ actProb (luceRule fun m => Real.exp (α * aggOf ξ m)) l _ a
  rw [actProb_luceRule _ hm.nodup _ ha]
  show 1 - ε ≤ v (if a = a then x a else Function.update (x a) i (-T)) / (l.map fun c => v
    (if c = a then x a else Function.update (x c) i (-T))).sum
  rw [hsum]
  simp only [ite_true]
  have hr0 : 0 ≤ ((l.erase a).map fun c => v
      (if c = a then x a else Function.update (x c) i (-T))).sum := List.sum_nonneg fun y hy => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
    exact (Real.exp_pos _).le
  rw [le_div_iff₀ (add_pos_of_pos_of_nonneg hva hr0)]
  nlinarith [mul_nonneg hε.le hr0]

/-- **A compromise that is nearly the best for both**, with the worst off first. Two persons, each
of whom stands for one human; the actions `a`, `b` and `z` have the values `(1, 0)`, `(0, 1)` and
`(m, m)`, with `1/2 < m`.

* `A`: the actions (implicit)
* `a`, `b`, `z`, `hab`, `haz`, `hbz`: three different actions
* `m`, `hm`: what the compromise is worth to each of the two
* `ξ`, `hξ`: the exponent, positive
* `x`, `hxa`, `hxb`, `hxz`: the values

The result: the compromise is worth more than the other actions by some `δ > 0`, and for every `α`
its probability is at least `1 − 2 exp(−α δ)`. -/
theorem worst_compromise {a b z : A} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) {m : ℝ}
    (hm : 1 / 2 < m) {ξ : ℝ} (hξ : 0 < ξ) {x : A → Fin 2 → ℝ} (hxa : x a = ![1, 0])
    (hxb : x b = ![0, 1]) (hxz : x z = ![m, m]) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ,
      1 - 2 * Real.exp (-(α * δ)) ≤ actProb (worstOfRule α ξ fun _ => 1) [a, b, z] x z := by
  have hω : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ => one_pos
  have pa := aggLow_pos ξ (groupOf_mem hω (x a)).1 (groupOf_mem hω (x a)).2
  have pz := aggLow_pos ξ (groupOf_mem hω (x z)).1 (groupOf_mem hω (x z)).2
  have ea : aggLow ξ (groupOf (fun _ => 1) (x a)) = lowOf ξ 1 + 1 := by
    rw [aggLow_groupOf, Fin.sum_univ_two, hxa]
    simp [lowOf]
  have eb : aggLow ξ (groupOf (fun _ => 1) (x b)) = lowOf ξ 1 + 1 := by
    rw [aggLow_groupOf, Fin.sum_univ_two, hxb]
    simp [lowOf, add_comm]
  have ez : aggLow ξ (groupOf (fun _ => 1) (x z)) = 2 * lowOf ξ m := by
    rw [aggLow_groupOf, Fin.sum_univ_two, hxz]
    simp [two_mul]
  have hlt : aggLow ξ (groupOf (fun _ => 1) (x z)) < aggLow ξ (groupOf (fun _ => 1) (x a)) := by
    rw [ea, ez]
    have h1 : lowOf ξ m < lowOf ξ (1 / 2) := (WholeLow.lowOf_lt_iff hξ).2 hm
    have h2 : lowOf ξ 1 = lowOf ξ (1 / 2) * lowOf ξ (1 / 2) := by
      rw [lowOf, lowOf, ← Real.rpow_add two_pos]
      congr 1
      ring
    rw [h2]
    nlinarith [sq_nonneg (lowOf ξ (1 / 2) - 1)]
  have hδ : aggOf ξ (groupOf (fun _ => 1) (x a)) < aggOf ξ (groupOf (fun _ => 1) (x z)) :=
    not_le.1 fun h => absurd ((levelL_le_iff hξ pz pa).1 h) (not_le.2 hlt)
  refine ⟨_, sub_pos.2 hδ, fun α => ?_⟩
  have hn : [a, b, z].Nodup := by simp [hab, haz, hbz]
  have hz : z ∈ [a, b, z] := by simp
  show _ ≤ actProb (luceRule fun m => Real.exp (α * aggOf ξ m)) [a, b, z]
    (fun c => groupOf (fun _ => 1) (x c)) z
  rw [actProb_luceRule _ hn _ hz]
  have eab : aggOf ξ (groupOf (fun _ => 1) (x b)) = aggOf ξ (groupOf (fun _ => 1) (x a)) := by
    rw [aggOf, aggOf, ea, eb]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eab]
  set u := aggOf ξ (groupOf (fun _ => 1) (x a))
  set w := aggOf ξ (groupOf (fun _ => 1) (x z))
  have e1 : Real.exp (α * u) = Real.exp (-(α * (w - u))) * Real.exp (α * w) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e1]
  have h2 := Real.exp_pos (α * w)
  have h3 := Real.exp_pos (-(α * (w - u)))
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos h3 h3) h2]

end SafeAgents.Constrained
