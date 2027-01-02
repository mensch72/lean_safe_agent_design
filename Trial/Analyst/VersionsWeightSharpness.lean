import Trial.Analyst.VersionsWeightGac

/-!
# Sharpness of the unequal-weight error bounds

A deterministic one-move form gives exact witnesses for the bounds in
`Trial/Analyst/VersionsWeightError.lean` and `Trial/Analyst/VersionsWeightGac.lean`.
With reality weight `1 - ε` and model weight `1`, the linear met-sum
expression equals `ε` for `0 ≤ ε`.  For `0 ≤ ε ≤ 1`, the capability met-sum
bound instance and the exponent-one natural-count met-sum instance are checked
with all their hypotheses; the capability plain-sum and rank expressions, and
the exponent-one natural-count rank expression, also equal `ε`.  At natural
exponent two the rank bound is strict for every `0 < ε ≤ 1`.  The real-exponent
rank bound is attained for every `ε ∈ [0,1]` and every exponent at least one.

Only finite forms over ordered fields are used here.  Multi-move and multi-goal
calculations are outside this file's scope; measurable reality is not treated.
-/

namespace SafeAgents.WeightSharpness

open SafeAgents.InterpMap

variable {K : Type}

/-- The signature of the deterministic one-move test model. -/
def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- The start and the terminal state of the test model. -/
inductive St
  | start
  | finish
  deriving DecidableEq, Repr

/-- The unique move of the test model. -/
def move : Move sig St := ⟨.start, (), .start, (), .finish⟩

/-- The deterministic one-move form, over an arbitrary semiring of scalars. -/
def form [Semiring K] : EventGameForm sig St K where
  info _ _ := ()
  pre x := match x with
    | .start => FinDist.pure ((), .start)
    | .finish => FinDist.zero
  land _ y _ := match y with
    | .start => FinDist.pure .finish
    | .finish => FinDist.zero
  hold _ := WaitLaw.fixed 1
  wp _ _ := true
  rank x := match x with
    | .start => 1
    | .finish => 0

/-- The sole-action policy. -/
def policy [Semiring K] : StatePolicy sig St K := fun _ _ => FinDist.pure ()

/-- The goal that is false at the start and true at the terminal state. -/
def goal : St → Bool
  | .start => false
  | .finish => true

/-- The identity interpretation map. -/
def same : InterpMap sig sig St St := ⟨id, id, id⟩

/-- A constant weight on all moves. -/
def weight [Semiring K] (c : K) : Move sig St → K := fun _ => c

/-- Only the displayed move is a move of the one-move form. -/
theorem isMove_iff [Semiring K] [NeZero (1 : K)] (m : Move sig St) :
    (form : EventGameForm sig St K).IsMove m ↔ m = move := by
  constructor
  · intro h
    rcases m with ⟨x, e, y, a, z⟩
    cases x
    · have hpre : (e, y) = ((), .start) := by
        exact FinDist.Charges.of_pure (K := K) h.1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpre
      have hland : z = .finish := by
        exact FinDist.Charges.of_pure (K := K) h.2.2
      obtain rfl := hland
      cases a
      rfl
    · rcases h.1 with ⟨w, hw, hw0⟩
      simp [form, FinDist.zero] at hw
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · exact FinDist.charges_pure (K := K) ((), St.start)
    · exact List.mem_cons_self
    · exact FinDist.charges_pure (K := K) St.finish

/-- The one-move form is well formed. -/
theorem form_wf [Field K] [LinearOrder K] [IsStrictOrderedRing K] : (form : EventGameForm sig St K).WF := by
  constructor
  · intro x p hp
    cases x
    · simp [form, FinDist.pure] at hp
      subst p
      exact zero_le_one
    · simp [form, FinDist.zero] at hp
  · intro x
    cases x <;> simp [form, EventGameForm.isTerminal, FinDist.mass, FinDist.pure, FinDist.zero]
  · intro x p hp
    simp [form, EventGameForm.menuAt, sig]
  · intro x p hp h
    simp [sig] at h
  · intro x p hp a ha
    cases x
    · have hpp : p = ((), .start) := by
        exact FinDist.Charges.of_pure (K := K) hp
      subst p
      simp [form, EventGameForm.menuAt, sig] at ha ⊢
      change (FinDist.pure .finish : FinDist K St).IsProb
      exact FinDist.isProb_pure _
    · rcases hp with ⟨w, hw, hw0⟩
      simp [form, FinDist.zero] at hw
  · intro m hm
    rw [isMove_iff] at hm
    subst m
    simp [form, move]
  · intro m hm
    exact WaitLaw.fixed_wf zero_le_one

/-- The sole-action policy is legal at every draw. -/
theorem policy_isPolicy [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (policy : StatePolicy sig St K).IsPolicyAtDraws form := by
  constructor
  · intro e y a ha
    rw [FinDist.Charges.of_pure ha]
    exact List.mem_cons_self
  · intro x p hp hne
    exact FinDist.isProb_pure _

/-- The identity map commutes with the closed dynamics. -/
theorem same_commutes [Semiring K] : same.Commutes (form : EventGameForm sig St K) policy form policy := by
  constructor
  · intro x
    have hmap : (Move.map id id id : Move sig St → Move sig St) = id := by
      funext m
      cases m
      rfl
    simp [same, InterpMap.move, Meas.map, hmap, Finsupp.mapDomain_id]
  · intro x
    rfl
  · intro e y
    rfl

/-- The closed law at the start is the point mass at the unique move. -/
theorem moveLaw_start [Semiring K] :
    (form : EventGameForm sig St K).moveLaw policy .start = FinDist.pure move := by
  simp [EventGameForm.moveLaw, form, policy, move, FinDist.bind, FinDist.map, FinDist.pure]

/-- The path law from the start is the one-entry history. -/
theorem pathLawFrom_start [Semiring K] :
    (form : EventGameForm sig St K).pathLawFrom policy .start = FinDist.pure [move] := by
  change (form : EventGameForm sig St K).pathLaw policy 1 .start = FinDist.pure [move]
  rw [EventGameForm.pathLaw]
  have ht : (form : EventGameForm sig St K).isTerminal .start = false := rfl
  rw [ht, moveLaw_start]
  simp [FinDist.bind, FinDist.map, FinDist.pure, move, EventGameForm.pathLaw]

/-- A linear value at the terminal state is its continuation value. -/
theorem linValue_finish [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w cm κ : Move sig St → K) (cont : St → K) :
    (form : EventGameForm sig St K).linValue w policy cm κ cont .finish = cont .finish := by
  exact EventGameForm.linValue_of_terminal (form : EventGameForm sig St K)
    form_wf.rank_lt w policy_isPolicy.onMenu cm κ cont (by rfl)

/-- A linear value at the start is the value of its unique move. -/
theorem linValue_start [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w cm κ : Move sig St → K) (cont : St → K) :
    (form : EventGameForm sig St K).linValue w policy cm κ cont .start =
      w move * (cm move + κ move * cont .finish) := by
  rw [EventGameForm.linValue_of_not_terminal (form : EventGameForm sig St K)
    form_wf.rank_lt w policy_isPolicy.onMenu cm κ cont (by rfl)]
  rw [moveLaw_start]
  simp [FinDist.expect, FinDist.pure, move, linValue_finish]

/-- The met sum on the unique history is just the tolerance at the start. -/
theorem expect_metSum_start [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (κ : Move sig St → K) (ε : St → K) :
    ((form : EventGameForm sig St K).pathLawFrom policy .start).expect (metSum κ ε) =
      ε .start := by
  rw [pathLawFrom_start]
  simp [FinDist.expect, FinDist.pure, metSum, move]

/-- The identity map leaves every state unchanged. -/
theorem same_st (x : St) : same.st x = x := rfl

/-- Pulling the test goal back along the identity map changes nothing. -/
theorem goal_comp_same : goal ∘ same.st = goal := by
  funext x
  cases x <;> rfl

/-- The identity map leaves every move unchanged. -/
theorem same_move (m : Move sig St) : same.move m = m := by
  cases m
  rfl

/-- A constant weight in the unit interval is a unit weight. -/
theorem unitWeight [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : K) (h0 : 0 ≤ c) (h1 : c ≤ 1) : (form : EventGameForm sig St K).UnitWeight (weight c) := by
  intro m hm
  exact ⟨h0, h1⟩

/-- The gap between weights `1 - ε` and `1` is exactly the constant tolerance `ε`. -/
theorem weightGap [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hε : 0 ≤ ε) :
    WeightGapAt same (form : EventGameForm sig St K) (weight (1 - ε)) (weight 1) (fun _ => ε) := by
  intro m hm
  rw [same_move]
  simp only [weight]
  have h : (1 : K) - (1 - ε) = ε := by ring
  rw [h, abs_of_nonneg hε]

/-- The capability at the start is the weight of the unique move. -/
theorem gac_start [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : Move sig St → K) (cont : St → K) :
    (form : EventGameForm sig St K).gac w policy goal cont .start = w move := by
  simp only [EventGameForm.gac, goal, Bool.false_eq_true, ↓reduceIte, EventGameForm.gacBelow]
  rw [linValue_start]
  have hhit : (form : EventGameForm sig St K).hit goal move = true := by rfl
  rw [hhit]
  simp

/-- The plain sum of state tolerances on the unique history is the start tolerance. -/
theorem expect_sum_start [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : St → K) :
    ((form : EventGameForm sig St K).pathLawFrom policy .start).expect
      (fun l => (l.map fun m => ε m.src).sum) = ε .start := by
  rw [pathLawFrom_start]
  simp [FinDist.expect, FinDist.pure, move]

/-- The linear met-sum bound is attained by weights `1 - ε` and `1`. -/
theorem linValue_weight_error_eq_met [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hε : 0 ≤ ε) :
    |(form : EventGameForm sig St K).linValue (weight 1) policy (fun _ => 1) (fun _ => 0)
        (fun _ => 0) (same.st .start) -
      (form : EventGameForm sig St K).linValue (weight (1 - ε)) policy (fun _ => 1) (fun _ => 0)
        (fun _ => 0) .start| =
    1 * ((form : EventGameForm sig St K).pathLawFrom policy .start).expect
      (metSum (fun m => weight (1 - ε) m * (fun _ => 0) m) (fun _ => ε)) := by
  simp only [same, id_eq]
  simp only [linValue_start, expect_metSum_start]
  simp [weight, abs_of_nonneg hε]

/-- The capability met-sum expression equals the start tolerance in the one-move model. -/
theorem gac_weight_error_eq_met [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hε : 0 ≤ ε) :
    |(form : EventGameForm sig St K).gac (weight 1) policy goal (fun _ => 0) (same.st .start) -
      (form : EventGameForm sig St K).gac (weight (1 - ε)) policy
        (goal ∘ same.st) (fun _ => 0) .start| =
    ((form : EventGameForm sig St K).pathLawFrom policy .start).expect
      (metSum (fun m => weight (1 - ε) m *
        if (form : EventGameForm sig St K).hit (goal ∘ same.st) m then 0 else 1)
        (fun _ => ε)) := by
  rw [goal_comp_same, same_st]
  rw [gac_start (weight 1) (fun _ => 0), gac_start (weight (1 - ε)) (fun _ => 0)]
  rw [expect_metSum_start]
  simp [weight, abs_of_nonneg hε]

/-- The capability plain-sum expression equals the start tolerance in the one-move model. -/
theorem gac_weight_error_eq_met_sum [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hε : 0 ≤ ε) :
    |(form : EventGameForm sig St K).gac (weight 1) policy goal (fun _ => 0) (same.st .start) -
      (form : EventGameForm sig St K).gac (weight (1 - ε)) policy
        (goal ∘ same.st) (fun _ => 0) .start| =
    ((form : EventGameForm sig St K).pathLawFrom policy .start).expect
      (fun l => (l.map fun m => (fun _ => ε) m.src).sum) := by
  rw [goal_comp_same, same_st]
  rw [gac_start (weight 1) (fun _ => 0), gac_start (weight (1 - ε)) (fun _ => 0)]
  rw [expect_sum_start (fun _ => ε)]
  simp [weight, abs_of_nonneg hε]

/-- The capability error equals rank times the tolerance at the one-move start state. -/
theorem gac_weight_error_eq_rank [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hε : 0 ≤ ε) :
    |(form : EventGameForm sig St K).gac (weight 1) policy goal (fun _ => 0) (same.st .start) -
      (form : EventGameForm sig St K).gac (weight (1 - ε)) policy
        (goal ∘ same.st) (fun _ => 0) .start| =
      ((form : EventGameForm sig St K).rank .start : K) * ε := by
  rw [goal_comp_same, same_st]
  rw [gac_start (weight 1) (fun _ => 0), gac_start (weight (1 - ε)) (fun _ => 0)]
  simp [form, weight, abs_of_nonneg hε]

/-- The one-goal natural power count is the corresponding power of the move weight. -/
theorem capCount_start [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : Move sig St → K) (ζ : ℕ) :
    (form : EventGameForm sig St K).capCount w (fun _ : Unit => policy)
      (fun _ : Unit => goal) (fun _ => 0) ζ [()] .start = (w move) ^ ζ := by
  simp [EventGameForm.capCount, gac_start]

/-- The one-goal real power count is the corresponding real power of the move weight. -/
theorem capCountR_start (w : Move sig St → ℝ) (ζ : ℝ) :
    (form : EventGameForm sig St ℝ).capCountR w (fun _ : Unit => policy)
      (fun _ : Unit => goal) (fun _ => 0) ζ [()] .start = (w move) ^ ζ := by
  simp [EventGameForm.capCountR, gac_start]

/-- At exponent one, the natural-count error equals its met-sum expression. -/
theorem capCount_weight_error_eq_met_sum_one [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hε : 0 ≤ ε) :
    |(form : EventGameForm sig St K).capCount (weight 1) (fun _ : Unit => policy)
        (fun _ : Unit => goal) (fun _ => 0) 1 [()] (same.st .start) -
      (form : EventGameForm sig St K).capCount (weight (1 - ε)) (fun _ : Unit => policy)
        (fun _ : Unit => goal ∘ same.st) (fun _ => 0) 1 [()] .start| =
    (1 : K) * (([()] : List Unit).map fun _ : Unit =>
      ((form : EventGameForm sig St K).pathLawFrom policy .start).expect
        (fun l => (l.map fun m => (fun _ : St => ε) m.src).sum)).sum := by
  rw [goal_comp_same, same_st]
  simp only [capCount_start]
  rw [expect_sum_start (fun _ : St => ε)]
  simp [weight, abs_of_nonneg hε]

/-- At exponent one, the natural-count error equals its rank expression. -/
theorem capCount_weight_error_eq_rank_one [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hε : 0 ≤ ε) :
    |(form : EventGameForm sig St K).capCount (weight 1) (fun _ : Unit => policy)
        (fun _ : Unit => goal) (fun _ => 0) 1 [()] (same.st .start) -
      (form : EventGameForm sig St K).capCount (weight (1 - ε)) (fun _ : Unit => policy)
        (fun _ : Unit => goal ∘ same.st) (fun _ => 0) 1 [()] .start| =
    ([()] : List Unit).length * ((1 : K) * (((form : EventGameForm sig St K).rank .start : K) * ε)) := by
  rw [goal_comp_same, same_st]
  simp only [capCount_start]
  simp [form, weight, abs_of_nonneg hε]

/-- At exponent two the natural-count rank bound is strict for every positive tolerance at most one. -/
theorem capCount_weight_error_lt_rank_two [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |(form : EventGameForm sig St K).capCount (weight 1) (fun _ : Unit => policy)
        (fun _ : Unit => goal) (fun _ => 0) 2 [()] (same.st .start) -
      (form : EventGameForm sig St K).capCount (weight (1 - ε)) (fun _ : Unit => policy)
        (fun _ : Unit => goal ∘ same.st) (fun _ => 0) 2 [()] .start| <
    ([()] : List Unit).length * ((2 : K) * (((form : EventGameForm sig St K).rank .start : K) * ε)) := by
  rw [goal_comp_same, same_st]
  simp only [capCount_start, weight, one_pow]
  have hpow : 0 ≤ (1 : K) - (1 - ε) ^ 2 := by
    nlinarith [sq_nonneg ε]
  rw [abs_of_nonneg hpow]
  simp [form]
  nlinarith [mul_pos hε hε]

/-- The real-exponent count rank bound is attained for every exponent at least one. -/
theorem capCountR_weight_error_eq_rank (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ζ : ℝ) (hζ : 1 ≤ ζ) :
    |(form : EventGameForm sig St ℝ).capCountR (weight 1) (fun _ : Unit => policy)
        (fun _ : Unit => goal) (fun _ => 0) ζ [()] (same.st .start) -
      (form : EventGameForm sig St ℝ).capCountR (weight (1 - ε)) (fun _ : Unit => policy)
        (fun _ : Unit => goal ∘ same.st) (fun _ => 0) ζ [()] .start| =
    (([()] : List Unit).length : ℝ) *
      (1 - (1 - ((form : EventGameForm sig St ℝ).rank .start : ℝ) * ε) ^ ζ) := by
  rw [goal_comp_same, same_st]
  simp only [capCountR_start, weight, Real.one_rpow]
  have hζ0 : 0 ≤ ζ := by linarith
  have hbase : 0 ≤ 1 - ε := by linarith
  have hbase1 : 1 - ε ≤ (1 : ℝ) := by linarith
  have hpow : (1 - ε) ^ ζ ≤ (1 : ℝ) := by
    calc
      (1 - ε) ^ ζ ≤ (1 : ℝ) ^ ζ := Real.rpow_le_rpow hbase hbase1 hζ0
      _ = 1 := Real.one_rpow ζ
  rw [abs_of_nonneg (sub_nonneg.2 hpow)]
  simp [form]

/-- The linear bound holds and is attained in the one-move instance. -/
theorem linValue_weight_error_sharp [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hε : 0 ≤ ε) :
    (|(form : EventGameForm sig St K).linValue (weight 1) policy (fun _ => 1) (fun _ => 0)
        (fun _ => 0) (same.st .start) -
      (form : EventGameForm sig St K).linValue (weight (1 - ε)) policy (fun _ => 1) (fun _ => 0)
        (fun _ => 0) .start| ≤
    1 * ((form : EventGameForm sig St K).pathLawFrom policy .start).expect
      (metSum (fun m => weight (1 - ε) m * (fun _ => 0) m) (fun _ => ε))) ∧
    (|(form : EventGameForm sig St K).linValue (weight 1) policy (fun _ => 1) (fun _ => 0)
        (fun _ => 0) (same.st .start) -
      (form : EventGameForm sig St K).linValue (weight (1 - ε)) policy (fun _ => 1) (fun _ => 0)
        (fun _ => 0) .start| =
    1 * ((form : EventGameForm sig St K).pathLawFrom policy .start).expect
      (metSum (fun m => weight (1 - ε) m * (fun _ => 0) m) (fun _ => ε))) := by
  constructor
  · exact linValue_weight_error_le_met (φ := same) (G := form) (σ := policy)
      (G' := form) (σ' := policy) same_commutes form_wf policy_isPolicy form_wf policy_isPolicy
      (w := weight (1 - ε)) (cm := fun _ => 1) (κ := fun _ => 0) (cont := fun _ => 0)
      (w' := weight 1) (cm' := fun _ => 1) (κ' := fun _ => 0) (cont' := fun _ => 0)
      (by intro x ht; rfl) (by intro m hm; exact ⟨rfl, rfl⟩) (by intro m hm; simp [weight])
      (fun _ => hε) (weightGap ε hε) (R := 1) zero_le_one (by intro m hm; simp) .start
  · exact linValue_weight_error_eq_met ε hε

/-- The capability met-sum bound holds in the one-move instance. -/
theorem gac_weight_error_le_met_instance [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |(form : EventGameForm sig St K).gac (weight 1) policy goal (fun _ => 0) (same.st .start) -
      (form : EventGameForm sig St K).gac (weight (1 - ε)) policy
        (goal ∘ same.st) (fun _ => 0) .start| ≤
    ((form : EventGameForm sig St K).pathLawFrom policy .start).expect
      (metSum (fun m => weight (1 - ε) m *
        if (form : EventGameForm sig St K).hit (goal ∘ same.st) m then 0 else 1)
        (fun _ => ε)) := by
  exact InterpMap.Commutes.gac_weight_error_le_met (φ := same) (G := form) (σ := policy)
    (G' := form) (σ' := policy) same_commutes form_wf policy_isPolicy form_wf policy_isPolicy
    (w := weight (1 - ε)) (w' := weight 1)
    (unitWeight (1 - ε) (by linarith) (by linarith)) (unitWeight 1 zero_le_one le_rfl)
    (fun _ => hε) (weightGap ε hε) goal (cont := fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) .start

/-- The real-exponent count rank bound holds in the one-move instance. -/
theorem capCountR_weight_error_le_rank_instance (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ζ : ℝ) (hζ : 1 ≤ ζ) :
    |(form : EventGameForm sig St ℝ).capCountR (weight 1) (fun _ : Unit => policy)
        (fun _ : Unit => goal) (fun _ => 0) ζ [()] (same.st .start) -
      (form : EventGameForm sig St ℝ).capCountR (weight (1 - ε)) (fun _ : Unit => policy)
        (fun _ : Unit => goal ∘ same.st) (fun _ => 0) ζ [()] .start| ≤
    (([()] : List Unit).length : ℝ) *
      (1 - (1 - ((form : EventGameForm sig St ℝ).rank .start : ℝ) * ε) ^ ζ) := by
  exact InterpMap.Commutes.capCountR_weight_error_le_rank (φ := same) (G := form)
    (G' := form) (τ := fun _ : Unit => policy)
    (τ' := fun _ : Unit => policy) (fun _ => same_commutes) form_wf
    (fun _ => policy_isPolicy) form_wf (fun _ => policy_isPolicy)
    (w := weight (1 - ε)) (w' := weight 1)
    (unitWeight (1 - ε) (by linarith) (by linarith)) (unitWeight 1 zero_le_one le_rfl)
    (fun _ => hε) (weightGap ε hε) (fun _ : Unit => goal) (cont := fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) hε (fun _ => le_rfl) ζ hζ [()] .start (by simp [form]; exact hε1)

/-- The exponent-two natural-count rank bound holds in the one-move instance. -/
theorem capCount_weight_error_le_rank_two_instance [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |(form : EventGameForm sig St K).capCount (weight 1) (fun _ : Unit => policy)
        (fun _ : Unit => goal) (fun _ => 0) 2 [()] (same.st .start) -
      (form : EventGameForm sig St K).capCount (weight (1 - ε)) (fun _ : Unit => policy)
        (fun _ : Unit => goal ∘ same.st) (fun _ => 0) 2 [()] .start| ≤
    ([()] : List Unit).length * ((2 : K) * (((form : EventGameForm sig St K).rank .start : K) * ε)) := by
  exact InterpMap.Commutes.capCount_weight_error_le_rank (φ := same) (G := form) (G' := form)
    (τ := fun _ : Unit => policy) (τ' := fun _ : Unit => policy)
    (fun _ => same_commutes) form_wf (fun _ => policy_isPolicy) form_wf
    (fun _ => policy_isPolicy) (w := weight (1 - ε)) (w' := weight 1)
    (unitWeight (1 - ε) (by linarith) (by linarith)) (unitWeight 1 zero_le_one le_rfl)
    (fun _ => hε.le) (weightGap ε hε.le) (fun _ : Unit => goal) (cont := fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) 2 [()] .start (ε₀ := ε) hε.le (fun _ => le_rfl)

/-- The exponent-one natural-count met-sum bound holds in the one-move instance. -/
theorem capCount_weight_error_le_met_sum_one_instance [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |(form : EventGameForm sig St K).capCount (weight 1) (fun _ : Unit => policy)
        (fun _ : Unit => goal) (fun _ => 0) 1 [()] (same.st .start) -
      (form : EventGameForm sig St K).capCount (weight (1 - ε)) (fun _ : Unit => policy)
        (fun _ : Unit => goal ∘ same.st) (fun _ => 0) 1 [()] .start| ≤
    (1 : K) * (([()] : List Unit).map fun _ : Unit =>
      ((form : EventGameForm sig St K).pathLawFrom policy .start).expect
        (fun l => (l.map fun m => (fun _ : St => ε) m.src).sum)).sum := by
  simpa [Function.comp_def] using
    (InterpMap.Commutes.capCount_weight_error_le_met_sum (φ := same) (G := form) (G' := form)
    (τ := fun _ : Unit => policy) (τ' := fun _ : Unit => policy)
    (fun _ => same_commutes) form_wf (fun _ => policy_isPolicy) form_wf
    (fun _ => policy_isPolicy) (w := weight (1 - ε)) (w' := weight 1)
    (unitWeight (1 - ε) (by linarith) (by linarith)) (unitWeight 1 zero_le_one le_rfl)
    (fun _ => hε) (weightGap ε hε) (fun _ : Unit => goal) (cont := fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) 1 [()] .start)

end SafeAgents.WeightSharpness
