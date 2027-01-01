import Trial.AxiomPool.OthersManyPlay

/-!
# General-`k` binary parity tables

Map `false` to `1` and `true` to `-1`.  On a profile `r`, the product of these
signs is `1` exactly when the profile has an even number of `true` actions.
The payoff `(1 + profileSign r) / 2` is therefore the binary even-parity table:
it is `1` on even-parity profiles and `0` on odd-parity profiles.  With a
distinguished own action `a`, `jointTable a r` is `1` exactly when `a` equals
the XOR parity of the opponent bits in `r` (equivalently, when the own action
and the opponent profile have even total parity).

The key algebraic fact is that independence makes the expected signed product
factor into a product of one-coordinate means.  A fair coordinate has signed
mean zero.  Consequently a fair own action guarantees `1 / 2`, and, whenever
there is at least one opponent, fair independent opponents prevent every own
law from getting more than `1 / 2`.  This gives an explicit independent saddle,
unlike the all-agree tables.
-/

namespace SafeAgents.Others.Parity

open Finset
open SafeAgents

noncomputable section

/-- A binary action profile on `k` sides. -/
abbrev Profile (k : ℕ) := Fin k → Bool

/-- One real-valued lot for each of `k` sides. -/
abbrev Laws (k : ℕ) := Fin k → Bool → ℝ

/-- Lots for the `k` opponents of the distinguished side. -/
abbrev OppLaws (k : ℕ) := Fin k → Bool → ℝ

/-- The sign of a binary action: `false` is positive and `true` is negative.
Thus the sign is `(-1)` raised to the number of `true` actions. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The product of all action signs; this records the parity of the profile. -/
def profileSign {k : ℕ} (r : Profile k) : ℝ := ∏ i, sign (r i)

/-- The product lot induced by independent side laws. -/
def profileLot {k : ℕ} (q : Laws k) (r : Profile k) : ℝ := ∏ i, q i (r i)

/-- The even-parity payoff on a whole profile. -/
def fullTable {k : ℕ} (r : Profile k) : ℝ := (1 + profileSign r) / 2

/-- The parity payoff with a distinguished own action and an opponent profile. -/
def jointTable {k : ℕ} (a : Bool) (r : Profile k) : ℝ :=
  (1 + sign a * profileSign r) / 2

/-- Expected even-parity payoff under independent laws of all sides. -/
def fullMix {k : ℕ} (p : Laws k) : ℝ := ∑ r, profileLot p r * fullTable r

/-- Put the distinguished side's law at coordinate zero and the opponents after it. -/
def fullLaws {k : ℕ} (x : Bool → ℝ) (q : OppLaws k) : Laws (k + 1) :=
  Fin.cons x q

/-- Expected parity payoff with one distinguished side and independent opponents. -/
def mix {k : ℕ} (x : Bool → ℝ) (q : OppLaws k) : ℝ := fullMix (fullLaws x q)

/-- The fair binary lot. -/
def uniform : Bool → ℝ := fun _ => 1 / 2

lemma uniform_law : IsLaw uniform := by
  refine ⟨fun _ => by norm_num [uniform], ?_⟩
  norm_num [uniform, Fintype.sum_bool]

lemma profileLot_law {k : ℕ} (q : Laws k) (hq : ∀ i, IsLaw (q i)) :
    IsLaw (profileLot q) := by
  change IsLaw (ManyContest.piLot (A := fun _ : Fin k => Bool) q)
  exact ManyContest.piLot_law q hq

lemma fullLaws_law {k : ℕ} {x : Bool → ℝ} {q : OppLaws k}
    (hx : IsLaw x) (hq : ∀ i, IsLaw (q i)) : ∀ i, IsLaw (fullLaws x q i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [fullLaws, Fin.cons_zero] using hx
  · simpa only [fullLaws, Fin.cons_succ] using hq j

lemma sum_uniform_sign : ∑ b, uniform b * sign b = 0 := by
  norm_num [uniform, sign, Fintype.sum_bool]

/-- **Parity cancellation under a product lot.**  The expected product of the
action signs is the product of the individual expected signs.  No nonnegativity
or normalization of the weights is needed for this algebraic identity. -/
lemma sum_profileLot_mul_profileSign {k : ℕ} (p : Laws k) :
    ∑ r : Profile k, profileLot p r * profileSign r =
      ∏ i, ∑ b, p i b * sign b := by
  classical
  induction k with
  | zero => simp [profileLot, profileSign]
  | succ k ih =>
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Bool))
        (fun r => profileLot p r * profileSign r)]
      rw [Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, profileLot, profileSign,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      calc
        (∑ b : Bool, ∑ r : Fin k → Bool,
            (p 0 b * ∏ i : Fin k, p i.succ (r i)) *
              (sign b * ∏ i : Fin k, sign (r i))) =
            ∑ b : Bool, (p 0 b * sign b) *
              ∑ r : Fin k → Bool,
                (∏ i : Fin k, p i.succ (r i)) * ∏ i : Fin k, sign (r i) := by
          apply sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro r _
          ring
        _ = _ := by
          have h := ih (fun i : Fin k => p i.succ)
          simp only [profileLot, profileSign] at h
          rw [h]
          rw [Finset.sum_mul]

/-- Under independent laws, the full expectation is determined by the product
of the one-coordinate signed means. -/
lemma fullMix_eq {k : ℕ} (p : Laws k) (hp : ∀ i, IsLaw (p i)) :
    fullMix p = (1 + ∏ i, ∑ b, p i b * sign b) / 2 := by
  have hlaw : ∑ r : Profile k, profileLot p r = 1 := (profileLot_law p hp).2
  have hsign := sum_profileLot_mul_profileSign p
  unfold fullMix
  calc
    (∑ r : Profile k, profileLot p r * fullTable r) =
        ∑ r : Profile k, (profileLot p r + profileLot p r * profileSign r) / 2 := by
      apply sum_congr rfl
      intro r _
      simp only [fullTable]
      ring
    _ = (∑ r : Profile k, (profileLot p r + profileLot p r * profileSign r)) / 2 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = (1 + ∏ i, ∑ b, p i b * sign b) / 2 := by
      rw [sum_add_distrib, hlaw, hsign]

/-- One fair coordinate makes the full independent expectation exactly `1 / 2`. -/
lemma fullMix_eq_half_of_fair {k : ℕ} (p : Laws k) (hp : ∀ i, IsLaw (p i))
    {i : Fin k} (hi : p i = uniform) : fullMix p = 1 / 2 := by
  rw [fullMix_eq p hp]
  have hzero : ∑ b, p i b * sign b = 0 := by rw [hi]; exact sum_uniform_sign
  have hprod : ∏ j, ∑ b, p j b * sign b = 0 := by
    apply Finset.prod_eq_zero (i := i) (mem_univ i)
    exact hzero
  rw [hprod]
  norm_num

/-- Split the full independent expectation into the own action and the
opponent profile. -/
lemma mix_eq_sum {k : ℕ} (x : Bool → ℝ) (q : OppLaws k) :
    mix x q = ∑ a, x a * ∑ r : Profile k, profileLot q r * jointTable a r := by
  classical
  unfold mix fullMix
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Bool))
    (fun r => profileLot (fullLaws x q) r * fullTable r)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, fullLaws, profileLot, profileSign, fullTable,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [jointTable, profileSign]
  ring

/-- A fair own action has expectation `1 / 2` against every independent
opponent profile of laws. -/
lemma mix_ownUniform {k : ℕ} (q : OppLaws k) (hq : ∀ i, IsLaw (q i)) :
    mix uniform q = 1 / 2 := by
  unfold mix
  exact fullMix_eq_half_of_fair _ (fullLaws_law uniform_law hq) (i := 0)
    (by simp [fullLaws])

/-- With at least one opponent, making every opponent fair holds every own law
to exactly `1 / 2`. -/
lemma mix_uniformOpponents (k : ℕ) (x : Bool → ℝ) (hx : IsLaw x) :
    mix x (fun _ : Fin (k + 1) => uniform) = 1 / 2 := by
  unfold mix
  exact fullMix_eq_half_of_fair _
    (fullLaws_law hx (fun _ => uniform_law)) (i := Fin.succ (0 : Fin (k + 1)))
    (by simp [fullLaws])

/-- A value guaranteed by one own law against all independent opponent laws. -/
def Guaranteed (k : ℕ) (v : ℝ) : Prop :=
  ∃ x : Bool → ℝ, IsLaw x ∧
    ∀ q : OppLaws k, (∀ i, IsLaw (q i)) → v ≤ mix x q

/-- A value imposed by one independent opponent profile on every own law. -/
def Prevented (k : ℕ) (v : ℝ) : Prop :=
  ∃ q : OppLaws k, (∀ i, IsLaw (q i)) ∧
    ∀ x : Bool → ℝ, IsLaw x → mix x q ≤ v

/-- An independent saddle value for the parity game with `k` opponents. -/
def IsIndependentValue (k : ℕ) (v : ℝ) : Prop :=
  Guaranteed k v ∧ Prevented k v

/-- The fair own law guarantees `1 / 2` for every number of opponents. -/
theorem guaranteed_half (k : ℕ) : Guaranteed k (1 / 2) := by
  refine ⟨uniform, uniform_law, ?_⟩
  intro q hq
  rw [mix_ownUniform q hq]

/-- Against fair opponents, no own law can guarantee more than `1 / 2`
(when at least one opponent is present). -/
theorem guaranteed_le_half {k : ℕ} {v : ℝ} (h : Guaranteed (k + 1) v) : v ≤ 1 / 2 := by
  obtain ⟨x, hx, h⟩ := h
  have hh := h (fun _ : Fin (k + 1) => uniform) (fun _ => uniform_law)
  rwa [mix_uniformOpponents k x hx] at hh

/-- Every independent prevention bound is at least the fair own guarantee. -/
theorem half_le_prevented {k : ℕ} {v : ℝ} (h : Prevented k v) : 1 / 2 ≤ v := by
  obtain ⟨q, hq, h⟩ := h
  have hh := h uniform uniform_law
  rwa [mix_ownUniform q hq] at hh

/-- Fair independent opponents prevent more than `1 / 2` whenever at least one
opponent is present. -/
theorem prevented_half (k : ℕ) : Prevented (k + 1) (1 / 2) := by
  refine ⟨fun _ => uniform, fun _ => uniform_law, ?_⟩
  intro x hx
  rw [mix_uniformOpponents k x hx]

/-- **The greatest independent guarantee is exactly `1 / 2` for every positive
number of opponents.** -/
theorem independent_greatest_guarantee (k : ℕ) :
    IsGreatest {v : ℝ | Guaranteed (k + 1) v} (1 / 2) := by
  refine ⟨guaranteed_half (k + 1), ?_⟩
  rintro v h
  exact guaranteed_le_half h

/-- **The least independent prevention bound is exactly `1 / 2` for every
positive number of opponents.** -/
theorem independent_least_prevention (k : ℕ) :
    IsLeast {v : ℝ | Prevented (k + 1) v} (1 / 2) := by
  refine ⟨prevented_half k, ?_⟩
  rintro v h
  exact half_le_prevented h

/-- **An explicit independent saddle exists for every positive number of
opponents**: the own law is fair and every opponent is fair. -/
theorem independent_saddle_value (k : ℕ) : IsIndependentValue (k + 1) (1 / 2) :=
  ⟨guaranteed_half (k + 1), prevented_half k⟩

/-- The independent saddle value is unique. -/
theorem independent_value_eq_half {k : ℕ} {v : ℝ}
    (h : IsIndependentValue (k + 1) v) : v = 1 / 2 :=
  le_antisymm (guaranteed_le_half h.1) (half_le_prevented h.2)

/-- The same saddle theorem indexed directly by a positive opponent count. -/
theorem independent_saddle_value_of_pos {k : ℕ} (hk : 0 < k) :
    IsIndependentValue k (1 / 2) := by
  cases k with
  | zero => omega
  | succ k => exact independent_saddle_value k

lemma jointTable_false {k : ℕ} (r : Profile k) :
    jointTable false r = (1 + profileSign r) / 2 := by
  simp [jointTable, sign]

lemma jointTable_true {k : ℕ} (r : Profile k) :
    jointTable true r = (1 - profileSign r) / 2 := by
  simp [jointTable, sign]
  ring

/-- Against each fixed joint opponent action, the fair own law has mean `1 / 2`. -/
lemma ownMix_uniform_joint {k : ℕ} (r : Profile k) :
    ownMix uniform (jointTable (k := k)) r = 1 / 2 := by
  rw [ownMix, Fintype.sum_bool, jointTable_false, jointTable_true]
  dsimp [uniform]
  ring

/-- A pure own action in the independent expectation is the ordinary joint
`otherMix` expectation. -/
lemma mix_pure_eq_otherMix {k : ℕ} (a : Bool) (q : OppLaws k) :
    mix (Pi.single a (1 : ℝ)) q =
      otherMix (profileLot q) (jointTable (k := k)) a := by
  rw [mix_eq_sum]
  cases a <;> simp [otherMix]

/-- **Allowing the opponents to correlate their actions does not change the
value**: for every positive opponent count, the ordinary two-sided value of the
joint parity table is `1 / 2`. -/
theorem joint_value_eq_half (k : ℕ) :
    sureHidden (jointTable (k := k + 1)) = 1 / 2 := by
  let q : OppLaws (k + 1) := fun _ => uniform
  have hq : ∀ i, IsLaw (q i) := fun _ => uniform_law
  refine sureHidden_eq uniform_law (profileLot_law q hq) ?_ ?_
  · intro r
    rw [ownMix_uniform_joint]
  · intro a
    have h : mix (Pi.single a (1 : ℝ)) q = 1 / 2 := by
      simpa only [q] using mix_uniformOpponents k (Pi.single a (1 : ℝ)) (point_law a)
    rw [mix_pure_eq_otherMix] at h
    rw [h]

/-- One opponent already has the exact independent parity value `1 / 2`. -/
theorem one_opponent_value : IsIndependentValue 1 (1 / 2) := by
  simpa using independent_saddle_value 0

/-- Two opponents already have the exact independent parity value `1 / 2`. -/
theorem two_opponents_value : IsIndependentValue 2 (1 / 2) := by
  simpa using independent_saddle_value 1

/-- **Main theorem:** for every positive number of independent binary
opponents, the greatest guarantee and least prevention bound are both `1 / 2`,
an explicit independent saddle exists, and the correlated joint-opponent value
is also `1 / 2`. -/
theorem parity_main (k : ℕ) :
    IsGreatest {v : ℝ | Guaranteed (k + 1) v} (1 / 2) ∧
      IsLeast {v : ℝ | Prevented (k + 1) v} (1 / 2) ∧
      IsIndependentValue (k + 1) (1 / 2) ∧
      sureHidden (jointTable (k := k + 1)) = 1 / 2 :=
  ⟨independent_greatest_guarantee k, independent_least_prevention k,
    independent_saddle_value k, joint_value_eq_half k⟩

end
end SafeAgents.Others.Parity
