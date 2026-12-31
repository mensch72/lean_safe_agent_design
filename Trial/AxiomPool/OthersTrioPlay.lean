import Trial.AxiomPool.OthersPlay

/-!
# Three-sided whole plays

`TrioContest` adds a third simultaneously acting side to `Contest`.  The backward
value `sureIn` treats the other two sides as one coordinated side.  The theorem
`sureIn_guaranteed` shows that this value is still guaranteed against independent
plans of those two sides.  The binary example at the end shows that the preventing
half of the two-sided minimax theorem does not extend: independent opponents cannot
always hold the play to that value.
-/

namespace SafeAgents.Others

open Finset

variable {Ω : Type}

/-- A finite-depth play with three sides choosing simultaneously at every move. -/
inductive TrioContest (Ω : Type) : Type 1
  | done (ω : Ω) : TrioContest Ω
  | move {A B C S : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype S]
      [Nonempty A] [Nonempty B] [Nonempty C]
      (p : A → B → C → S → ℝ) (next : S → TrioContest Ω) : TrioContest Ω

namespace TrioContest

/-- The chances in a play are laws and all continuation plays are valid. -/
def Ok : TrioContest Ω → Prop
  | done _ => True
  | move p next => (∀ a b c, IsLaw (p a b c)) ∧ ∀ s, (next s).Ok

/-- No chance in the play is negative. -/
def Nonneg : TrioContest Ω → Prop
  | done _ => True
  | move p next => (∀ a b c s, 0 ≤ p a b c s) ∧ ∀ s, (next s).Nonneg

/-- A behavioral plan for the first side. -/
def APlan : TrioContest Ω → Type
  | done _ => Unit
  | move (A := A) (B := B) (C := C) (S := S) _ next =>
      (A → ℝ) × (A → B → C → (s : S) → APlan (next s))

/-- A behavioral plan for the second side. -/
def BPlan : TrioContest Ω → Type
  | done _ => Unit
  | move (A := A) (B := B) (C := C) (S := S) _ next =>
      (B → ℝ) × (A → B → C → (s : S) → BPlan (next s))

/-- A behavioral plan for the third side. -/
def CPlan : TrioContest Ω → Type
  | done _ => Unit
  | move (A := A) (B := B) (C := C) (S := S) _ next =>
      (C → ℝ) × (A → B → C → (s : S) → CPlan (next s))

/-- All local lots in a first-side plan are laws. -/
def AOk : (T : TrioContest Ω) → T.APlan → Prop
  | done _, _ => True
  | move _ next, x => IsLaw x.1 ∧ ∀ a b c s, AOk (next s) (x.2 a b c s)

/-- All local lots in a second-side plan are laws. -/
def BOk : (T : TrioContest Ω) → T.BPlan → Prop
  | done _, _ => True
  | move _ next, y => IsLaw y.1 ∧ ∀ a b c s, BOk (next s) (y.2 a b c s)

/-- All local lots in a third-side plan are laws. -/
def COk : (T : TrioContest Ω) → T.CPlan → Prop
  | done _, _ => True
  | move _ next, z => IsLaw z.1 ∧ ∀ a b c s, COk (next s) (z.2 a b c s)

/-- The mean terminal value under three independent behavioral plans. -/
noncomputable def reach (u : Ω → ℝ) : (T : TrioContest Ω) →
    T.APlan → T.BPlan → T.CPlan → ℝ
  | done ω, _, _, _ => u ω
  | move p next, x, y, z => ∑ a, x.1 a * ∑ b, y.1 b * ∑ c, z.1 c *
      ∑ s, p a b c s * reach u (next s) (x.2 a b c s) (y.2 a b c s) (z.2 a b c s)

/-- Backward recursion, with a joint action of sides two and three as one column.
Thus the lot over columns may correlate those two sides. -/
noncomputable def sureIn (u : Ω → ℝ) : TrioContest Ω → ℝ
  | done ω => u ω
  | move (A := A) (B := B) (C := C) p next =>
      sureHidden fun (a : A) (r : B × C) => ∑ s, p a r.1 r.2 s * sureIn u (next s)

/-- The backward value is guaranteed even when the other two sides use independent
plans rather than a correlated joint plan. -/
theorem sureIn_guaranteed (u : Ω → ℝ) : ∀ T : TrioContest Ω, T.Nonneg →
    ∃ x : T.APlan, T.AOk x ∧ ∀ (y : T.BPlan) (z : T.CPlan),
      T.BOk y → T.COk z → T.sureIn u ≤ T.reach u x y z
  | done _, _ => ⟨(), trivial, fun _ _ _ _ => by simp [sureIn, reach]⟩
  | move (A := A) (B := B) (C := C) (S := S) p next, h => by
    choose w hw g using fun s => sureIn_guaranteed u (next s) (h.2 s)
    obtain ⟨⟨x, hx, h1⟩, _⟩ := sureHidden_spec
      (fun (a : A) (r : B × C) => ∑ s, p a r.1 r.2 s * sureIn u (next s))
    refine ⟨(x, fun _ _ _ s => w s), ⟨hx, fun _ _ _ s => hw s⟩, ?_⟩
    intro y z hy hz
    let q : _ × _ → ℝ := fun r => y.1 r.1 * z.1 r.2
    let M : _ → _ × _ → ℝ := fun a r => ∑ s, p a r.1 r.2 s * sureIn u (next s)
    let N : _ → _ × _ → ℝ := fun a r => ∑ s, p a r.1 r.2 s *
      reach u (next s) (w s) (y.2 a r.1 r.2 s) (z.2 a r.1 r.2 s)
    have hq : IsLaw q := prodLaw hy.1 hz.1
    have hMN : ∀ a r, M a r ≤ N a r := by
      intro a r
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (g s (y.2 a r.1 r.2 s) (z.2 a r.1 r.2 s) (hy.2 a r.1 r.2 s)
          (hz.2 a r.1 r.2 s)) (h.1 a r.1 r.2 s)
    have hn := Contest.node_ge hx hq h1 hMN
    change _ ≤ ∑ a, x a * ∑ b, y.1 b * ∑ c, z.1 c *
      ∑ s, p a b c s * reach u (next s) (w s) (y.2 a b c s) (z.2 a b c s)
    simpa only [sureIn, q, N, Fintype.sum_prod_type, mul_sum, mul_assoc] using hn

/-! ## A binary play with no independent saddle value -/

/-- The terminal outcome records all three actions. -/
structure GapOutcome where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq, Fintype

/-- Side one wins except against `000` when voting `false`, and except against
`111` when voting `true`. -/
noncomputable def gapValue (ω : GapOutcome) : ℝ :=
  if ω.a = true then
    if (ω.b && ω.c) = true then 0 else 1
  else
    if (ω.b || ω.c) = true then 1 else 0

/-- The one-move play whose chance outcome records the three actions. -/
noncomputable def gapContest : TrioContest GapOutcome :=
  move (A := Bool) (B := Bool) (C := Bool) (S := GapOutcome)
    (fun a b c s => if s = ⟨a, b, c⟩ then 1 else 0)
    (fun s => done s)

/-- The table used by the backward recursion. -/
noncomputable def gapTable (a : Bool) (r : Bool × Bool) : ℝ :=
  gapValue ⟨a, r.1, r.2⟩

theorem gapContest_nonneg : gapContest.Nonneg := by
  refine ⟨?_, ?_⟩
  · intro a b c s
    change 0 ≤ if s = ⟨a, b, c⟩ then (1 : ℝ) else 0
    split_ifs <;> norm_num
  · intro s
    trivial

/-- Summing a deterministic chance move selects its unique outcome. -/
theorem gap_sum (a b c : Bool) (f : GapOutcome → ℝ) :
    ∑ s, (if s = ⟨a, b, c⟩ then (1 : ℝ) else 0) * f s = f ⟨a, b, c⟩ := by
  classical
  rw [sum_eq_single ⟨a, b, c⟩ (fun s _ hs => by simp [hs])
    (fun h => absurd (mem_univ _) h)]
  simp

/-- Reach in the example is the independent expectation of `gapValue`. -/
theorem gap_reach (x : gapContest.APlan) (y : gapContest.BPlan) (z : gapContest.CPlan) :
    reach gapValue gapContest x y z =
      ∑ a, x.1 a * ∑ b, y.1 b * ∑ c, z.1 c * gapValue ⟨a, b, c⟩ := by
  change (∑ a, x.1 a * ∑ b, y.1 b * ∑ c, z.1 c *
    ∑ s, (if s = ⟨a, b, c⟩ then (1 : ℝ) else 0) * gapValue s) = _
  simp only [gap_sum]

/-- The recursive value in the example is the value of `gapTable`. -/
theorem gap_sureIn_eq : sureIn gapValue gapContest = sureHidden gapTable := by
  change sureHidden (fun (a : Bool) (r : Bool × Bool) =>
    ∑ s, (if s = ⟨a, r.1, r.2⟩ then (1 : ℝ) else 0) * gapValue s) = _
  congr 1
  funext a r
  exact gap_sum a r.1 r.2 gapValue

/-- The uniform lot on `Bool`. -/
noncomputable def halfLot : Bool → ℝ := fun _ => 1 / 2

theorem halfLot_law : IsLaw halfLot := by
  refine ⟨fun _ => by norm_num [halfLot], ?_⟩
  norm_num [halfLot, Fintype.sum_bool]

/-- The correlated lot that chooses `00` and `11` with equal chance. -/
noncomputable def correlatedLot : Bool × Bool → ℝ :=
  fun r => if r.1 = r.2 then 1 / 2 else 0

theorem correlatedLot_law : IsLaw correlatedLot := by
  refine ⟨fun r => by dsimp [correlatedLot]; split_ifs <;> norm_num, ?_⟩
  norm_num [correlatedLot, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Correlation gives the two opponents a preventing lot at value `1/2`, while
the uniform lot of side one guarantees that value. -/
theorem gapTable_value : sureHidden gapTable = 1 / 2 := by
  refine sureHidden_eq halfLot_law correlatedLot_law ?_ ?_
  · intro r
    rcases r with ⟨b, c⟩
    cases b <;> cases c <;>
      norm_num [ownMix, gapTable, gapValue, halfLot, Fintype.sum_bool]
  · intro a
    cases a <;>
      norm_num [otherMix, gapTable, gapValue, correlatedLot,
        Fintype.sum_prod_type, Fintype.sum_bool]

theorem gap_sureIn_value : sureIn gapValue gapContest = 1 / 2 :=
  gap_sureIn_eq.trans gapTable_value

/-- The expected payoff of the `false` row under independent lots. -/
theorem gap_row_false (y z : Bool → ℝ) (hy : IsLaw y) (hz : IsLaw z) :
    ∑ b, y b * ∑ c, z c * gapValue ⟨false, b, c⟩ =
      y true + z true - y true * z true := by
  have hy0 : y false = 1 - y true := by
    have h := hy.2
    rw [Fintype.sum_bool] at h
    linarith
  have hz0 : z false = 1 - z true := by
    have h := hz.2
    rw [Fintype.sum_bool] at h
    linarith
  simp only [Fintype.sum_bool]
  norm_num [gapValue]
  rw [hy0, hz0]
  ring

/-- The expected payoff of the `true` row under independent lots. -/
theorem gap_row_true (y z : Bool → ℝ) (hy : IsLaw y) (hz : IsLaw z) :
    ∑ b, y b * ∑ c, z c * gapValue ⟨true, b, c⟩ =
      1 - y true * z true := by
  have hy0 : y false = 1 - y true := by
    have h := hy.2
    rw [Fintype.sum_bool] at h
    linarith
  have hz0 : z false = 1 - z true := by
    have h := hz.2
    rw [Fintype.sum_bool] at h
    linarith
  simp only [Fintype.sum_bool]
  norm_num [gapValue]
  rw [hy0, hz0]
  ring

/-- Against every pair of independent lots, one of the two pure rows gets at
least `3/4`. -/
theorem gap_root_response (y z : Bool → ℝ) (hy : IsLaw y) (hz : IsLaw z) :
    ∃ a : Bool, 3 / 4 ≤ ∑ b, y b * ∑ c, z c * gapValue ⟨a, b, c⟩ := by
  have hp : 0 ≤ y true := hy.1 true
  have hq : 0 ≤ z true := hz.1 true
  have hp1 : y true ≤ 1 := by
    have h := hy.2
    rw [Fintype.sum_bool] at h
    have h0 := hy.1 false
    linarith
  have hq1 : z true ≤ 1 := by
    have h := hz.2
    rw [Fintype.sum_bool] at h
    have h0 := hz.1 false
    linarith
  by_cases h : (3 / 4 : ℝ) ≤ 1 - y true * z true
  · refine ⟨true, ?_⟩
    rwa [gap_row_true y z hy hz]
  · have hpq : 1 / 4 < y true * z true := by linarith
    refine ⟨false, ?_⟩
    rw [gap_row_false y z hy hz]
    have hsq : 4 * (y true * z true) ≤ (y true + z true) ^ 2 := by
      nlinarith [sq_nonneg (y true - z true)]
    have hs : 1 < y true + z true := by
      by_contra! hsum
      have hnonneg : 0 ≤ y true + z true := add_nonneg hp hq
      have hfactor : 0 ≤ (y true + z true) * (1 - (y true + z true)) :=
        mul_nonneg hnonneg (sub_nonneg.mpr hsum)
      nlinarith
    have hfactor : 0 ≤ (y true + z true - 1) * (3 - (y true + z true)) :=
      mul_nonneg (sub_nonneg.mpr hs.le) (by linarith)
    nlinarith

/-- A pure first-side plan in the one-move example. -/
noncomputable def pureA (a : Bool) : gapContest.APlan :=
  (Pi.single a 1, fun _ _ _ _ => ())

/-- A pure second-side plan in the one-move example. -/
noncomputable def pureB (b : Bool) : gapContest.BPlan :=
  (Pi.single b 1, fun _ _ _ _ => ())

/-- A pure third-side plan in the one-move example. -/
noncomputable def pureC (c : Bool) : gapContest.CPlan :=
  (Pi.single c 1, fun _ _ _ _ => ())

theorem pureA_ok (a : Bool) : gapContest.AOk (pureA a) := by
  refine ⟨point_law a, ?_⟩
  intro a' b c s
  trivial

theorem pureB_ok (b : Bool) : gapContest.BOk (pureB b) := by
  refine ⟨point_law b, ?_⟩
  intro a b' c s
  trivial

theorem pureC_ok (c : Bool) : gapContest.COk (pureC c) := by
  refine ⟨point_law c, ?_⟩
  intro a b c' s
  trivial

theorem gap_reach_pureA (a : Bool) (y : gapContest.BPlan) (z : gapContest.CPlan) :
    reach gapValue gapContest (pureA a) y z =
      ∑ b, y.1 b * ∑ c, z.1 c * gapValue ⟨a, b, c⟩ := by
  rw [gap_reach]
  cases a <;> simp [pureA, Pi.single_apply]

theorem gap_reach_pureBC (x : gapContest.APlan) (b c : Bool) :
    reach gapValue gapContest x (pureB b) (pureC c) =
      ∑ a, x.1 a * gapValue ⟨a, b, c⟩ := by
  rw [gap_reach]
  cases b <;> cases c <;> simp [pureB, pureC, Pi.single_apply]

theorem gap_reach_00 (x : gapContest.APlan) :
    reach gapValue gapContest x (pureB false) (pureC false) = x.1 true := by
  rw [gap_reach_pureBC, Fintype.sum_bool]
  norm_num [gapValue]

theorem gap_reach_11 (x : gapContest.APlan) :
    reach gapValue gapContest x (pureB true) (pureC true) = x.1 false := by
  rw [gap_reach_pureBC, Fintype.sum_bool]
  norm_num [gapValue]

/-- The root response theorem, expressed with whole plans. -/
theorem gap_response (y : gapContest.BPlan) (z : gapContest.CPlan)
    (hy : gapContest.BOk y) (hz : gapContest.COk z) :
    ∃ x : gapContest.APlan, gapContest.AOk x ∧
      3 / 4 ≤ reach gapValue gapContest x y z := by
  obtain ⟨a, ha⟩ := gap_root_response y.1 z.1 hy.1 hz.1
  refine ⟨pureA a, pureA_ok a, ?_⟩
  rwa [gap_reach_pureA]

/-- A value guaranteed by one first-side plan against all independent opponent plans. -/
def GapGuaranteed (v : ℝ) : Prop :=
  ∃ x : gapContest.APlan, gapContest.AOk x ∧ ∀ (y : gapContest.BPlan) (z : gapContest.CPlan),
    gapContest.BOk y → gapContest.COk z → v ≤ reach gapValue gapContest x y z

/-- A value imposed by one pair of independent opponent plans on every first-side plan. -/
def GapPrevented (v : ℝ) : Prop :=
  ∃ (y : gapContest.BPlan) (z : gapContest.CPlan), gapContest.BOk y ∧ gapContest.COk z ∧
    ∀ x : gapContest.APlan, gapContest.AOk x → reach gapValue gapContest x y z ≤ v

/-- The recursive value is the greatest guaranteed value in the example. -/
theorem gap_guaranteed_le {v : ℝ} (h : GapGuaranteed v) : v ≤ 1 / 2 := by
  obtain ⟨x, hx, h⟩ := h
  have h00 := h (pureB false) (pureC false) (pureB_ok false) (pureC_ok false)
  have h11 := h (pureB true) (pureC true) (pureB_ok true) (pureC_ok true)
  rw [gap_reach_00] at h00
  rw [gap_reach_11] at h11
  have hxsum : x.1 true + x.1 false = 1 := by
    have hh := hx.1.2
    rw [Fintype.sum_bool] at hh
    exact hh
  linarith

theorem gap_guaranteed_half : GapGuaranteed (1 / 2) := by
  obtain ⟨x, hx, h⟩ := sureIn_guaranteed gapValue gapContest gapContest_nonneg
  refine ⟨x, hx, ?_⟩
  intro y z hy hz
  have hh := h y z hy hz
  rwa [gap_sureIn_value] at hh

/-- `sureIn_isGreatest` extends to this three-sided example, even with independent
opponents. -/
theorem gap_greatest : IsGreatest {v | GapGuaranteed v} (1 / 2) :=
  ⟨gap_guaranteed_half, fun _ h => gap_guaranteed_le h⟩

/-- No independent opponent pair prevents the recursive value. -/
theorem gap_not_prevented_half : ¬ GapPrevented (1 / 2) := by
  rintro ⟨y, z, hy, hz, h⟩
  obtain ⟨x, hx, hx3⟩ := gap_response y z hy hz
  have hle := h x hx
  linarith

/-- There is no saddle value with independent opponents: a guaranteed value is at
most `1/2`, while every preventing pair allows a response worth at least `3/4`. -/
theorem gap_no_value : ¬ ∃ v : ℝ, GapGuaranteed v ∧ GapPrevented v := by
  rintro ⟨v, hg, y, z, hy, hz, hprev⟩
  have hv := gap_guaranteed_le hg
  obtain ⟨x, hx, hx3⟩ := gap_response y z hy hz
  have hle := hprev x hx
  linarith

/-- Main result: the recursion still gives the greatest guarantee, but the
independent three-sided play has no value satisfying both guarantee and prevention. -/
theorem gap_main : sureIn gapValue gapContest = 1 / 2 ∧
    IsGreatest {v | GapGuaranteed v} (1 / 2) ∧
    ¬ ∃ v : ℝ, GapGuaranteed v ∧ GapPrevented v :=
  ⟨gap_sureIn_value, gap_greatest, gap_no_value⟩

end TrioContest
end SafeAgents.Others
