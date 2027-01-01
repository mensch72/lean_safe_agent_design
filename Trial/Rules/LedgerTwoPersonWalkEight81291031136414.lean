import Trial.Rules.LedgerTwoPersonWalkEight2919833160799

/-!
# The next continued-fraction scale for the eighth-moment walk bound

The eighth-moment minorant is evaluated at
`a = (81291031136414 / 74214204617643) / sqrt n`.  This is the next
continued-fraction convergent after `2919833160799 / 2665645798997` to the
maximizer of the leading polynomial (partial quotient 27).  Its finite-horizon
correction is a nonnegative quadratic for every `n ≥ 2`, and its leading
coefficient strictly improves the `2919833160799 / 2665645798997` constant.

This gives a strictly larger explicit rational no-lot two-person lower bound;
it does not claim that this walk bound is the global ledger constant.
-/

namespace SafeAgents.Rough.Cap4.LedgerWalk.Scale81291031136414

open SafeAgents.Ledger SafeAgents.Ledger.TwoPersonWalkEight

/-- The next continued-fraction approximation to the optimal rational scale. -/
noncomputable def scale : ℝ := 81291031136414 / 74214204617643

/-- The exact leading coefficient at scale `a = (81291031136414/74214204617643) / sqrt n`. -/
noncomputable def walkConstant : ℝ :=
  64795779708801981820947972130695473947829399775366366514281782717123036171452482782634121147097597 /
    103330377286924281419569838973763089080500025152227350270137525910473643831625299607026831844399225

/-- The induced no-lot policy loss constant, namely `walkConstant / 4`. -/
noncomputable def policyConstant : ℝ :=
  64795779708801981820947972130695473947829399775366366514281782717123036171452482782634121147097597 /
    413321509147697125678279355895052356322000100608909401080550103641894575326501198428107327377596900

/-- The coefficient of `n²` in the finite-horizon correction numerator. -/
noncomputable def correctionA : ℝ :=
  (37 / 100 : ℝ) * scale ^ 3 - (81 / 128 : ℝ) * scale ^ 5 +
    (105 / 256 : ℝ) * scale ^ 7

/-- The coefficient of `n` in the finite-horizon correction numerator. -/
noncomputable def correctionB : ℝ :=
  (27 / 80 : ℝ) * scale ^ 5 - (147 / 256 : ℝ) * scale ^ 7

/-- The constant coefficient in the finite-horizon correction numerator. -/
noncomputable def correctionC : ℝ := (17 / 64 : ℝ) * scale ^ 7

lemma scale_eq : scale = (81291031136414 / 74214204617643 : ℝ) := rfl

lemma walkConstant_eq : walkConstant =
    (64795779708801981820947972130695473947829399775366366514281782717123036171452482782634121147097597 /
      103330377286924281419569838973763089080500025152227350270137525910473643831625299607026831844399225 : ℝ) := rfl

lemma policyConstant_eq : policyConstant = walkConstant / 4 := by
  unfold policyConstant walkConstant
  ring

lemma correctionA_eq : correctionA =
    (109280794727127031653543190236410269377529919380264746069424368232544777856084964736678884806000301 /
      413321509147697125678279355895052356322000100608909401080550103641894575326501198428107327377596900 : ℝ) := by
  rw [correctionA, scale_eq]
  norm_num

lemma correctionB_eq : correctionB =
    (-22905047981765807722247957838074238603175009980484976231178717737601044734902370936766890284362687 /
      41332150914769712567827935589505235632200010060890940108055010364189457532650119842810732737759690 : ℝ) := by
  rw [correctionB, scale_eq]
  norm_num

lemma correctionC_eq : correctionC =
    (6231138065577556684150141932545672139861865601873144542873752127038359301180885995128306286028862 /
      12399645274430913770348380676851570689660003018267282032416503109256837259795035952843219821327907 : ℝ) := by
  rw [correctionC, scale_eq]
  norm_num

/-- The registered walk constant is exactly the leading polynomial at `scale`. -/
lemma walkConstant_eq_leadingPolynomial :
    walkConstant = (24 / 25 : ℝ) * scale - (111 / 200 : ℝ) * scale ^ 3 +
      (81 / 256 : ℝ) * scale ^ 5 - (105 / 1024 : ℝ) * scale ^ 7 := by
  rw [walkConstant_eq, scale_eq]
  norm_num

/-- The two consecutive continued-fraction scales have determinant `1`. -/
lemma scale_determinant :
    (81291031136414 : ℤ) * 2665645798997 - 2919833160799 * 74214204617643 = 1 := by
  norm_num

/-- The new numerator is the next continued-fraction step (partial quotient 27)
from the two preceding convergents. -/
lemma scale_recurrence_num :
    (81291031136414 : ℤ) = 27 * 2919833160799 + 2455535794841 := by
  norm_num

/-- The new denominator is the next continued-fraction step (partial quotient 27)
from the two preceding convergents. -/
lemma scale_recurrence_den :
    (74214204617643 : ℤ) = 27 * 2665645798997 + 2241768044724 := by
  norm_num

/-- The finite-horizon correction is nonnegative.  In terms of `n - 2`, its
numerator is `A * (n-2)² + (4*A+B) * (n-2) + (4*A+2*B+C)`, and all three
coefficients are nonnegative. -/
lemma correction_numerator_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ correctionA * (n : ℝ) ^ 2 + correctionB * (n : ℝ) + correctionC := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn20 : 0 ≤ (n : ℝ) - 2 := sub_nonneg.mpr hn2
  have hA : 0 ≤ correctionA := by
    rw [correctionA_eq]
    norm_num
  have hlin : 0 ≤ 4 * correctionA + correctionB := by
    rw [correctionA_eq, correctionB_eq]
    norm_num
  have hconst : 0 ≤ 4 * correctionA + 2 * correctionB + correctionC := by
    rw [correctionA_eq, correctionB_eq, correctionC_eq]
    norm_num
  have hquad : 0 ≤ correctionA * ((n : ℝ) - 2) ^ 2 :=
    mul_nonneg hA (sq_nonneg _)
  have hlinear : 0 ≤ (4 * correctionA + correctionB) * ((n : ℝ) - 2) :=
    mul_nonneg hlin hn20
  nlinarith

/-- The rescaled eighth-moment minorant gives the exact leading-coefficient
bound at every horizon at least two. -/
theorem walkConstant_mul_sqrt_le_walk_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    walkConstant * Real.sqrt n ≤ walk n 0 := by
  set r := Real.sqrt (n : ℝ) with hrdef
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < r := Real.sqrt_pos.2 hnpos
  have hr2 : r ^ 2 = (n : ℝ) := by
    rw [hrdef, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hs : 0 < scale := by rw [scale_eq]; norm_num
  have h := momentPoly_le_walk (a := scale / r) (div_pos hs hr) n 0
  have heq : momentPoly (scale / r) n 0 =
      walkConstant * r + correctionA / r + correctionB / r ^ 3 + correctionC / r ^ 5 := by
    simp only [momentPoly, moment_one, moment_two, moment_three, moment_four]
    rw [walkConstant_eq_leadingPolynomial]
    simp only [correctionA, correctionB, correctionC]
    rw [← hr2]
    field_simp [hr.ne']
    ring
  rw [heq] at h
  have hP := correction_numerator_nonneg hn
  have hfrac : 0 ≤
      (correctionA * (n : ℝ) ^ 2 + correctionB * (n : ℝ) + correctionC) / r ^ 5 :=
    div_nonneg hP (by positivity)
  have hid :
      walkConstant * r + correctionA / r + correctionB / r ^ 3 + correctionC / r ^ 5 -
        walkConstant * r =
      (correctionA * (n : ℝ) ^ 2 + correctionB * (n : ℝ) + correctionC) / r ^ 5 := by
    rw [← hr2]
    field_simp [hr.ne']
    ring
  have hdiff : 0 ≤
      walkConstant * r + correctionA / r + correctionB / r ^ 3 + correctionC / r ^ 5 -
        walkConstant * r := by
    rw [hid]
    exact hfrac
  rw [hrdef]
  linarith

/-- The optimized rescaled eighth-moment bound at every horizon. -/
theorem walkConstant_mul_sqrt_le_walk (n : ℕ) :
    walkConstant * Real.sqrt n ≤ walk n 0 := by
  by_cases h0 : n = 0
  · subst n
    simp [walk]
  by_cases h1 : n = 1
  · subst n
    norm_num [walk, walkConstant_eq]
  exact walkConstant_mul_sqrt_le_walk_of_two_le (by omega)

/-- The next convergent strictly improves the `2919833160799/2665645798997` walk constant. -/
theorem scale2919833160799_walkConstant_lt_walkConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale2919833160799.walkConstant < walkConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale2919833160799.walkConstant_eq, walkConstant_eq]
  norm_num

/-- The induced policy constant strictly improves the `2919833160799/2665645798997` one. -/
theorem scale2919833160799_policyConstant_lt_policyConstant :
    SafeAgents.Rough.Cap4.LedgerWalk.Scale2919833160799.policyConstant < policyConstant := by
  rw [SafeAgents.Rough.Cap4.LedgerWalk.Scale2919833160799.policyConstant_eq,
    SafeAgents.Rough.Cap4.LedgerWalk.Scale2919833160799.walkConstant_eq,
    policyConstant_eq, walkConstant_eq]
  norm_num

/-- The literal walk constants also strictly improve the `2919833160799/2665645798997` file. -/
theorem scale2919833160799_walkConstant_lt_explicit_walkConstant :
    (15352381746938990264381687011542105759835735438261620758684826625659660490510840024703568669 /
    24482572866525756144826291391715354085000312645265992809317470666331519370958469357947212800 : ℝ) <
      64795779708801981820947972130695473947829399775366366514281782717123036171452482782634121147097597 /
        103330377286924281419569838973763089080500025152227350270137525910473643831625299607026831844399225 := by
  norm_num

/-- The literal no-lot policy constant strictly improves the previous one. -/
theorem scale2919833160799_policyConstant_lt_explicit_policyConstant :
    (15352381746938990264381687011542105759835735438261620758684826625659660490510840024703568669 /
      97930291466103024579305165566861416340001250581063971237269882665326077483833877431788851200 : ℝ) <
      64795779708801981820947972130695473947829399775366366514281782717123036171452482782634121147097597 /
        413321509147697125678279355895052356322000100608909401080550103641894575326501198428107327377596900 := by
  norm_num

/-- The new policy constant also strictly improves `3 / 20`. -/
theorem three_twentieths_lt_policyConstant :
    (3 / 20 : ℝ) < policyConstant := by
  norm_num [policyConstant]

/-- **A further improved explicit two-person lower bound for every no-lot rule.**
For every policy and every horizon, some valid play of exactly `n` choices
leaves one person short by at least `policyConstant * G * sqrt n`. -/
theorem two_person_no_lot_lower_bound_walkConstant {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j - policyConstant * G * Real.sqrt n := by
  obtain ⟨l, hl, hlen, j, hj⟩ := owed_play hG w n [] (by simp)
  refine ⟨l, hl, by simpa using hlen, j, ?_⟩
  have howed : owed G w n [] = G / 4 * walk n 0 := by simp [owed, due, got]
  rw [howed] at hj
  have hwalk := mul_le_mul_of_nonneg_left (walkConstant_mul_sqrt_le_walk n)
    (show 0 ≤ G / 4 by positivity)
  have heq : policyConstant * G * Real.sqrt n =
      (G / 4) * (walkConstant * Real.sqrt n) := by
    rw [policyConstant_eq]
    ring
  rw [heq]
  exact hj.trans (sub_le_sub_left hwalk _)

/-- The walk bound with its rational constant written literally. -/
theorem walk_bound_explicit (n : ℕ) :
    (64795779708801981820947972130695473947829399775366366514281782717123036171452482782634121147097597 /
      103330377286924281419569838973763089080500025152227350270137525910473643831625299607026831844399225 : ℝ) *
        Real.sqrt n ≤ walk n 0 := by
  simpa only [walkConstant_eq] using walkConstant_mul_sqrt_le_walk n

/-- The no-lot policy bound with its rational constant written literally. -/
theorem two_person_no_lot_lower_bound_explicit {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j -
        (64795779708801981820947972130695473947829399775366366514281782717123036171452482782634121147097597 /
          413321509147697125678279355895052356322000100608909401080550103641894575326501198428107327377596900 : ℝ) *
          G * Real.sqrt n := by
  simpa only [policyConstant] using two_person_no_lot_lower_bound_walkConstant hG w n

/-- The literal policy constant is strictly greater than `3 / 20`. -/
theorem three_twentieths_lt_explicit_policyConstant :
    (3 / 20 : ℝ) <
      64795779708801981820947972130695473947829399775366366514281782717123036171452482782634121147097597 /
        413321509147697125678279355895052356322000100608909401080550103641894575326501198428107327377596900 := by
  norm_num

end SafeAgents.Rough.Cap4.LedgerWalk.Scale81291031136414
