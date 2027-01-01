import Trial.AxiomPool.OthersManyPlay
import Trial.AxiomPool.OthersVoteWholePlay

/-!
# Dummy independent sides do not change a binary projection game

For `k + 2` sides, the payoff below depends only on sides `0` and `1`.
All remaining `k` sides may use arbitrary independent laws.  We prove that
their product law sums out of the expectation, so the exact independent value
is the ordinary two-sided value `1 / 2`, with an explicit saddle.
-/

namespace SafeAgents.Others.DummySides

open Finset
open SafeAgents

noncomputable section

/-- Action profiles with two distinguished sides and `k` dummy sides. -/
abbrev Profile (k : ℕ) := Fin (k + 2) → Bool

/-- One binary law for each of the `k + 2` sides. -/
abbrev Laws (k : ℕ) := ∀ _i : Fin (k + 2), Bool → ℝ

/-- The two-coordinate payoff: zero on agreement and one on disagreement. -/
def xorTable (a b : Bool) : ℝ :=
  if a = b then 0 else 1

/-- The product weight of a profile under independent side laws. -/
def profileLot {k : ℕ} (x : ∀ _i : Fin k, Bool → ℝ) (a : Fin k → Bool) : ℝ :=
  ∏ i, x i (a i)

/-- The four-or-more-sided table, viewed as a function of the whole profile. -/
def projectionTable {k : ℕ} (a : Profile k) : ℝ :=
  xorTable (a 0) (a 1)

/-- Expected payoff under independent laws of all `k + 2` sides. -/
def mix {k : ℕ} (x : Laws k) : ℝ :=
  ∑ a : Profile k, profileLot x a * projectionTable a

/-- The ordinary two-sided expectation of `xorTable`. -/
def twoMix (x y : Bool → ℝ) : ℝ :=
  ∑ a, x a * ∑ b, y b * xorTable a b

/-- A product of independent binary laws is a law on profiles. -/
lemma profileLot_law {k : ℕ} (x : ∀ _i : Fin k, Bool → ℝ)
    (hx : ∀ i, IsLaw (x i)) : IsLaw (profileLot x) := by
  change IsLaw (ManyContest.piLot (A := fun _i : Fin k => Bool) x)
  exact ManyContest.piLot_law x hx

/-- Split off the two distinguished coordinates in a product weight. -/
lemma profileLot_cons_cons {k : ℕ} (x : Laws k) (a b : Bool) (r : Fin k → Bool) :
    profileLot x (Fin.cons a (Fin.cons b r)) =
      x 0 a * x 1 b * ∏ i : Fin k, x i.succ.succ (r i) := by
  simp only [profileLot, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.succ_zero_eq_one]
  ring

/-- The projected table on a profile split into its first two coordinates. -/
lemma projectionTable_cons_cons {k : ℕ} (a b : Bool) (r : Fin k → Bool) :
    projectionTable (Fin.cons a (Fin.cons b r)) = xorTable a b := by
  simp [projectionTable, Fin.cons_zero, Fin.cons_one]

/-- Enumerate profiles by their first two coordinates and the dummy tail. -/
lemma mix_eq_sum_cons {k : ℕ} (x : Laws k) :
    mix x = ∑ a : Bool, ∑ b : Bool, ∑ r : Fin k → Bool,
      profileLot x (Fin.cons a (Fin.cons b r)) *
        projectionTable (Fin.cons a (Fin.cons b r)) := by
  unfold mix
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 2) => Bool))
    (fun a => profileLot x a * projectionTable a)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply]
  apply sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Bool))
    (fun u => profileLot x (Fin.cons a u) * projectionTable (Fin.cons a u))]
  rw [Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply]

/-- **Dummy-side invariance.**  After summing out all `k` dummy profiles,
the independent expectation is exactly the two-sided expectation. -/
lemma mix_eq_twoMix {k : ℕ} (x : Laws k) (hx : ∀ i, IsLaw (x i)) :
    mix x = twoMix (x 0) (x 1) := by
  rw [mix_eq_sum_cons]
  simp_rw [profileLot_cons_cons, projectionTable_cons_cons]
  have htail : ∑ r : Fin k → Bool, (∏ i : Fin k, x i.succ.succ (r i)) = 1 := by
    have h := (profileLot_law (fun i : Fin k => x i.succ.succ)
      (fun i => hx i.succ.succ)).2
    simpa only [profileLot] using h
  calc
    _ = ∑ a : Bool, ∑ b : Bool,
        (x 0 a * x 1 b * xorTable a b) *
          ∑ r : Fin k → Bool, (∏ i : Fin k, x i.succ.succ (r i)) := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    _ = _ := by
      simp only [htail, mul_one]
      simp only [twoMix, Finset.mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring

/-- Laws of the `k + 1` opponents, indexed by their successors in the full profile. -/
abbrev OppLaws (k : ℕ) := ∀ _i : Fin (k + 1), Bool → ℝ

/-- Put the person's law at side `0` and the independent opponent laws after it. -/
def fullLaws {k : ℕ} (x : Bool → ℝ) (y : OppLaws k) : Laws k :=
  Fin.cons x y

lemma fullLaws_law {k : ℕ} {x : Bool → ℝ} {y : OppLaws k}
    (hx : IsLaw x) (hy : ∀ i, IsLaw (y i)) : ∀ i, IsLaw (fullLaws x y i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [fullLaws, Fin.cons_zero] using hx
  · simpa only [fullLaws, Fin.cons_succ] using hy j

/-- The full independent expectation with the person split from the opponents. -/
lemma mix_fullLaws {k : ℕ} (x : Bool → ℝ) (y : OppLaws k)
    (hx : IsLaw x) (hy : ∀ i, IsLaw (y i)) :
    mix (fullLaws x y) = twoMix x (y 0) := by
  have h := mix_eq_twoMix (fullLaws x y) (fullLaws_law hx hy)
  simpa only [fullLaws, Fin.cons_zero, Fin.cons_one] using h

/-- A value guaranteed by one law of the person against all independent opponents. -/
def Guaranteed (k : ℕ) (v : ℝ) : Prop :=
  ∃ x : Bool → ℝ, IsLaw x ∧
    ∀ y : OppLaws k, (∀ i, IsLaw (y i)) → v ≤ mix (fullLaws x y)

/-- A value imposed by one independent opponent profile on every law of the person. -/
def Prevented (k : ℕ) (v : ℝ) : Prop :=
  ∃ y : OppLaws k, (∀ i, IsLaw (y i)) ∧
    ∀ x : Bool → ℝ, IsLaw x → mix (fullLaws x y) ≤ v

/-- A saddle value for the independent `(k + 2)`-sided projection game. -/
def IsIndependentValue (k : ℕ) (v : ℝ) : Prop :=
  Guaranteed k v ∧ Prevented k v

/-- The fair binary lot. -/
def uniform : Bool → ℝ := fun _ => 1 / 2

lemma uniform_law : IsLaw uniform := by
  refine ⟨fun _ => by norm_num [uniform], ?_⟩
  norm_num [uniform, Fintype.sum_bool]

/-- Expanding the two-sided expectation gives the two disagreeing profiles. -/
lemma twoMix_eq (x y : Bool → ℝ) :
    twoMix x y = x true * y false + x false * y true := by
  norm_num [twoMix, xorTable, Fintype.sum_bool]

lemma twoMix_uniform_left {y : Bool → ℝ} (hy : IsLaw y) :
    twoMix uniform y = 1 / 2 := by
  rw [twoMix_eq]
  have hsum : y true + y false = 1 := by
    simpa only [Fintype.sum_bool] using hy.2
  simp only [uniform]
  linarith

lemma twoMix_uniform_right {x : Bool → ℝ} (hx : IsLaw x) :
    twoMix x uniform = 1 / 2 := by
  rw [twoMix_eq]
  have hsum : x true + x false = 1 := by
    simpa only [Fintype.sum_bool] using hx.2
  simp only [uniform]
  linarith

/-- Every opponent uses the same pure action `b`; dummy coordinates are arbitrary here. -/
def pureOpponents {k : ℕ} (b : Bool) : OppLaws k :=
  fun _ => Pi.single b (1 : ℝ)

lemma pureOpponents_law {k : ℕ} (b : Bool) : ∀ i, IsLaw (pureOpponents (k := k) b i) := by
  intro i
  exact point_law b

lemma twoMix_pure_false (x : Bool → ℝ) :
    twoMix x (Pi.single false (1 : ℝ)) = x true := by
  rw [twoMix_eq]
  simp

lemma twoMix_pure_true (x : Bool → ℝ) :
    twoMix x (Pi.single true (1 : ℝ)) = x false := by
  rw [twoMix_eq]
  simp

lemma mix_pureOpponents_false {k : ℕ} (x : Bool → ℝ) (hx : IsLaw x) :
    mix (fullLaws x (pureOpponents (k := k) false)) = x true := by
  rw [mix_fullLaws x _ hx (pureOpponents_law false)]
  simpa only [pureOpponents] using twoMix_pure_false x

lemma mix_pureOpponents_true {k : ℕ} (x : Bool → ℝ) (hx : IsLaw x) :
    mix (fullLaws x (pureOpponents (k := k) true)) = x false := by
  rw [mix_fullLaws x _ hx (pureOpponents_law true)]
  simpa only [pureOpponents] using twoMix_pure_true x

/-- The fair law of the person guarantees `1 / 2`, regardless of all dummy laws. -/
theorem guaranteed_half (k : ℕ) : Guaranteed k (1 / 2) := by
  refine ⟨uniform, uniform_law, ?_⟩
  intro y hy
  rw [mix_fullLaws uniform y uniform_law hy, twoMix_uniform_left (hy 0)]

/-- Two pure designated-opponent replies bound every guarantee by `1 / 2`. -/
theorem guaranteed_le_half {k : ℕ} {v : ℝ} (h : Guaranteed k v) : v ≤ 1 / 2 := by
  obtain ⟨x, hx, h⟩ := h
  have hf := h (pureOpponents (k := k) false) (pureOpponents_law false)
  have ht := h (pureOpponents (k := k) true) (pureOpponents_law true)
  rw [mix_pureOpponents_false x hx] at hf
  rw [mix_pureOpponents_true x hx] at ht
  have hsum : x true + x false = 1 := by
    simpa only [Fintype.sum_bool] using hx.2
  linarith

/-- **The exact greatest independent guarantee is `1 / 2` for every number of dummy sides.** -/
theorem independent_greatest_guarantee (k : ℕ) :
    IsGreatest {v : ℝ | Guaranteed k v} (1 / 2) := by
  refine ⟨guaranteed_half k, ?_⟩
  rintro v h
  exact guaranteed_le_half h

/-- Uniform independent opponents, including the designated opponent, prevent more than `1 / 2`. -/
theorem prevented_half (k : ℕ) : Prevented k (1 / 2) := by
  refine ⟨fun _ => uniform, fun _ => uniform_law, ?_⟩
  intro x hx
  rw [mix_fullLaws x _ hx (fun _ => uniform_law)]
  rw [twoMix_uniform_right hx]

/-- Every prevented value is at least the guarantee supplied by the fair own law. -/
theorem half_le_prevented {k : ℕ} {v : ℝ} (h : Prevented k v) : 1 / 2 ≤ v := by
  obtain ⟨y, hy, h⟩ := h
  have hh := h uniform uniform_law
  rw [mix_fullLaws uniform y uniform_law hy, twoMix_uniform_left (hy 0)] at hh
  exact hh

/-- **The exact independent minimax value is also `1 / 2`.** -/
theorem independent_minimax_eq_half (k : ℕ) :
    IsLeast {v : ℝ | Prevented k v} (1 / 2) := by
  refine ⟨prevented_half k, ?_⟩
  rintro v h
  exact half_le_prevented h

/-- **An explicit independent saddle exists for every `k + 2` sides.** -/
theorem independent_saddle_value (k : ℕ) : IsIndependentValue k (1 / 2) :=
  ⟨guaranteed_half k, prevented_half k⟩

/-- The saddle value is unique. -/
theorem independent_value_eq_half {k : ℕ} {v : ℝ}
    (h : IsIndependentValue k v) : v = 1 / 2 :=
  le_antisymm (guaranteed_le_half h.1) (half_le_prevented h.2)

/-- **Four sides (`k = 2`): the greatest guarantee is exactly `1 / 2`.** -/
theorem four_sided_greatest_guarantee :
    IsGreatest {v : ℝ | Guaranteed 2 v} (1 / 2) :=
  independent_greatest_guarantee 2

/-- **Four sides (`k = 2`): the independent minimax is exactly `1 / 2`.** -/
theorem four_sided_minimax_eq_half :
    IsLeast {v : ℝ | Prevented 2 v} (1 / 2) :=
  independent_minimax_eq_half 2

/-- **Four sides (`k = 2`): an explicit independent saddle value exists.** -/
theorem four_sided_value : IsIndependentValue 2 (1 / 2) :=
  independent_saddle_value 2

/-- A joint action of all `k + 1` opponents. -/
abbrev OppProfile (k : ℕ) := Fin (k + 1) → Bool

/-- The same projection payoff when all opponents may correlate their actions. -/
def jointTable {k : ℕ} (a : Bool) (r : OppProfile k) : ℝ :=
  xorTable a (r 0)

/-- The constant opponent profile. -/
def constantOppProfile {k : ℕ} (b : Bool) : OppProfile k := fun _ => b

/-- A correlated joint law: all opponents play `false` or all play `true`, with equal chance. -/
def correlatedOpponents {k : ℕ} : OppProfile k → ℝ := fun r =>
  (1 / 2 : ℝ) * (Pi.single (constantOppProfile (k := k) false) (1 : ℝ) : OppProfile k → ℝ) r +
    (1 / 2 : ℝ) * (Pi.single (constantOppProfile (k := k) true) (1 : ℝ) : OppProfile k → ℝ) r

lemma correlatedOpponents_law {k : ℕ} : IsLaw (correlatedOpponents (k := k)) := by
  unfold correlatedOpponents
  exact SafeAgents.VoteWholePlay.half_point_law
    (constantOppProfile (k := k) false) (constantOppProfile (k := k) true)

/-- Against every fixed joint opponent action, the fair own law has mean `1 / 2`. -/
lemma ownMix_uniform_joint {k : ℕ} (r : OppProfile k) :
    ownMix uniform (jointTable (k := k)) r = 1 / 2 := by
  cases h : r 0 <;>
    norm_num [ownMix, jointTable, uniform, xorTable, Fintype.sum_bool, h]

/-- The correlated joint law holds every pure own action to exactly `1 / 2`. -/
lemma otherMix_correlatedOpponents {k : ℕ} (a : Bool) :
    otherMix (correlatedOpponents (k := k)) (jointTable (k := k)) a = 1 / 2 := by
  simp only [otherMix, correlatedOpponents]
  rw [SafeAgents.VoteWholePlay.sum_half_point]
  cases a <;> norm_num [jointTable, constantOppProfile, xorTable]

/-- **Correlating the opponents does not change this projection game's value.** -/
theorem joint_value_eq_half (k : ℕ) : sureHidden (jointTable (k := k)) = 1 / 2 := by
  refine sureHidden_eq uniform_law (correlatedOpponents_law (k := k)) ?_ ?_
  · intro r
    rw [ownMix_uniform_joint]
  · intro a
    rw [otherMix_correlatedOpponents]

/-- **Main theorem:** dummy independent sides preserve both exact values and the saddle;
the correlated joint-opponent value is the same. -/
theorem dummy_sides_main (k : ℕ) :
    IsGreatest {v : ℝ | Guaranteed k v} (1 / 2) ∧
      IsLeast {v : ℝ | Prevented k v} (1 / 2) ∧
      IsIndependentValue k (1 / 2) ∧
      sureHidden (jointTable (k := k)) = 1 / 2 :=
  ⟨independent_greatest_guarantee k, independent_minimax_eq_half k,
    independent_saddle_value k, joint_value_eq_half k⟩

end
end SafeAgents.Others.DummySides
