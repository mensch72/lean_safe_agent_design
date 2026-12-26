import Trial.Power.VersionsKindTimeEvent

/-!
# A count that reads kinds and durations: verdicts on the two lists of axioms

`Trial/Power/VersionsKindTimeRate.lean` lets a wait be split into two events, and each kind of
events keeps a rate per unit of time. `Trial/Power/VersionsKindTimeEvent.lean` lets the count read
of a goal only the way to it, and each kind keeps a factor per event as well.

* **The theorems for kinds alone and for durations alone are cases** of the first list: with events
  of one kind only its count is D-t (`kindTimeCount_pure`), and with every duration 1 it is the
  count by kinds (`kindTimeCount_unit`). The per-state count is a case of the second
  (`kindEventCount_perState`).
* **No factor per event if a wait may be split** (`not_KindTimeFactorClaim`).
* **One exponent needs its axiom** (`kindTime_exponents_free`): if nothing is said on what is read
  of a goal, each kind can have an exponent of its own.
* **The two lists exclude each other** (`not_split_and_arrival`).
* **An example** (`kindTime_example`, `kindEvent_example`): an event that takes two units of time
  before one sure goal.
-/

namespace SafeAgents

open Set

variable {n : ℕ} {St Ar Ah Γ κ : Type}

/-! ### Kinds alone and durations alone are cases -/

/-- **With events of one kind only** the count is the count with durations D-t of this kind.

* `κ`: the kinds (implicit)
* `a`: the rates
* `ζ`: the exponent
* `k`: the kind

The result is that `(kindTimeCount a ζ).pure k` is `dtCount (a k) ζ` if `a k ≠ 1`, and
`dtCountOne ζ` if `a k = 1`. -/
theorem kindTimeCount_pure (a : κ → ℝ) (ζ : ℝ) (k : κ) :
    (a k ≠ 1 → (kindTimeCount a ζ).pure k = dtCount (a k) ζ) ∧
      (a k = 1 → (kindTimeCount a ζ).pure k = dtCountOne ζ) := by
  constructor
  · intro h
    show durShapeCount (dtOwn (a k) ζ) (fun d => a k ^ (ζ * d)) ζ = dtCount (a k) ζ
    unfold dtCount
    congr 1
    funext d
    exact ite_eq_right h
  · intro h
    show durShapeCount (dtOwn (a k) ζ) (fun d => a k ^ (ζ * d)) ζ = dtCountOne ζ
    unfold dtCountOne
    congr 1 <;> funext d
    · exact ite_eq_left h
    · rw [h, Real.one_rpow]

/-- **With every duration 1** the count is the count by kinds, `V(s) = 1 + Σ (a_k q)^ζ V(c)`: the
rate of a kind is its discount per event.

* `κ`: the kinds (implicit)
* `a`: the rates (implicit)
* `ζ`: the exponent (implicit)
* `ha`: the rates are positive
* `hζ`: `ζ ≠ 0`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: they are admissible for 𝒟₁
* `lab`: the kinds
* `h`: the human
* `s`: the state

The result is the equality of the two counts at `s`. -/
theorem kindTimeCount_unit {a : κ → ℝ} {ζ : ℝ} (ha : ∀ k, 0 < a k) (hζ : ζ ≠ 0)
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} (hA : Adm singletonDagDomain M πr)
    (lab : St → κ) (h : Fin n) (s : St) :
    (kindTimeCount a ζ).unit.val M lab πr h s = (kindCount a fun _ => ζ).val M lab πr h s := by
  show (kindTimeCount a ζ).val (SemiMarkovModel.ofDur M fun _ => 1) lab πr h s = _
  unfold kindTimeCount kindDtCount
  rw [kindShapeCount_ofDur]
  refine (RoundModel.stateVal_unique hA.1.1.form πr h _
    (fun s => (kindCount a fun _ => ζ).val M lab πr h s) (fun s => ?_) s).symm
  show (kindCount a fun _ => ζ).val M lab πr h s = _
  rw [kindCount_rec a _ hA.1.1.form]
  refine (durRule_one_eq_n2Rule (ha _).le (dtOwn_zero_one (ha _) hζ).2 (by rw [mul_one])
    fun p hp => ?_).symm
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hp
  exact RoundModel.aimProb_nonneg hA.1.1 hA.2 (RoundModel.mem_children.1 hx)

/-- **The per-state count is a case of the second list**: with events of one kind, the factor 1 and
the rate `a`, the count is `V(s) = 1 + a^(ζ d) Σ q^ζ V(c)`.

* `κ`: the kinds (implicit)
* `a`: the rates (implicit)
* `ζ`: the exponent
* `ha`: the rates are at least 0
* `k`: the kind

The result is `(kindEventCount (fun _ => 1) a ζ).pure k = perStateCount (a k) ζ`. -/
theorem kindEventCount_perState {a : κ → ℝ} (ζ : ℝ) (ha : ∀ k, 0 ≤ a k) (k : κ) :
    (kindEventCount (fun _ => 1) a ζ).pure k = perStateCount (a k) ζ := by
  show durShapeCount (fun _ => 1) (fun d => (1 * a k ^ d) ^ ζ) ζ = perStateCount (a k) ζ
  unfold perStateCount
  congr 1
  funext d
  rw [one_mul, ← Real.rpow_mul (ha k), mul_comm]

/-! ### No factor per event, and what one exponent needs -/

/-- **Claim: each kind keeps a factor per event beside its rate per unit of time**: for any positive
factors `f` and rates `a` of two kinds there is a count that meets all axioms of `kindTime_iff` and
discounts what comes after an event of the kind `k` and the duration `d` by `(f k * a k ^ d)^ζ`.
This is false (`not_KindTimeFactorClaim`).

The result is the proposition. -/
def KindTimeFactorClaim : Prop :=
  ∀ f a : Bool → ℝ, (∀ k, 0 < f k) → (∀ k, 0 < a k) → ∃ V : KindTimeCountObject Bool,
    (KindTimeBase V ∧ (∀ k, AxiomG3SplitSM (V.pure k) durDagDomainT) ∧ ReadsOnly id V) ∧
      ∃ (c : Bool → ℝ → ℝ) (ζ : ℝ), 0 < ζ ∧
        SameCount V (kindShapeCount c (fun k d => (f k * a k ^ d) ^ ζ) fun _ => ζ)

/-- **A factor per event is impossible if a wait may be split**: an event of the duration 0 would
discount what follows by `f^ζ`, and the axioms leave the discount 1 for it.

The result is `¬ KindTimeFactorClaim`. -/
theorem not_KindTimeFactorClaim : ¬ KindTimeFactorClaim := by
  intro H
  obtain ⟨V, hV, c, ζ, hζ, e⟩ := H (fun _ => 2) (fun _ => 1) (fun _ => two_pos) fun _ => one_pos
  obtain ⟨a, ζ', ha, hζ', e'⟩ := (kindTime_iff V).1 hV
  have hS : G3ShapeWith (V.pure true) durDagDomainT (dtOwn (a true) ζ')
      (fun d => a true ^ (ζ' * d)) ζ' := fun w m v r =>
    kindDtCount_shape a (fun _ => ζ') true w m v (e'.countRecD r)
  have hS' : G3ShapeWith (V.pure true) durDagDomainT (c true)
      (fun d => ((2 : ℝ) * 1 ^ d) ^ ζ) ζ := fun w m v r =>
    kindShapeCount_shape c (fun _ d => ((2 : ℝ) * 1 ^ d) ^ ζ) (fun _ => ζ) true w m v
      (e.countRecD r)
  have h1 : dtOwn (a true) ζ' 1 ≠ 0 := by
    rw [(dtOwn_zero_one (ha true) hζ'.ne').2]
    exact one_ne_zero
  have h := (durShape_unique hS hS' h1 (Real.rpow_pos_of_pos (ha true) _).ne' le_rfl).2
  simp only [mul_zero, Real.rpow_zero, mul_one] at h
  exact (Real.one_lt_rpow one_lt_two hζ).ne h

/-- **Without an axiom on what is read of a goal each kind can have an exponent of its own**: a
count with positive rates and exponents for each kind meets all other axioms of `kindTime_iff`; and
if two exponents differ, it reads of a goal more than the kinds and durations of its events and its
probability.

* `κ`: the kinds (implicit)
* `a`, `ζ`: the rates and the exponents (implicit)
* `ha`, `hζ`: they are positive
* `k`, `l`: two kinds (implicit)
* `hkl`: their exponents differ

The result is the conjunction of the three statements. -/
theorem kindTime_exponents_free {a ζ : κ → ℝ} (ha : ∀ k, 0 < a k) (hζ : ∀ k, 0 < ζ k) {k l : κ}
    (hkl : ζ k ≠ ζ l) :
    KindTimeBase (kindDtCount a ζ) ∧
      (∀ k, AxiomG3SplitSM ((kindDtCount a ζ).pure k) durDagDomainT) ∧
      ¬ ReadsOnly id (kindDtCount a ζ) := by
  have e : SameCount (kindDtCount a ζ) (kindDtCount a ζ) := fun _ _ _ _ _ _ _ _ => rfl
  exact ⟨kindDtCount_base ha hζ, kindDtCount_split ha hζ, fun h =>
    hkl (kindDt_exponent ha hζ e h k l)⟩

/-! ### The two lists exclude each other -/

/-- **The split of a wait and reading only the way to a goal exclude each other**: with the first
the own count of an event of the duration 0 is 0, with the second it is 1.

* `κ`: the kinds (implicit)
* `V`: the count
* `hB`: the shared axioms
* `k`: a kind
* `hSp`: with events of the kind `k` only a wait may be split

The result is that `V` does not read of a goal only the way to it, by kind. -/
theorem not_split_and_arrival (V : KindTimeCountObject κ) (hB : KindTimeBase V) (k : κ)
    (hSp : AxiomG3SplitSM (V.pure k) durDagDomainT) : ¬ ReadsOnly arrivalByKind V := by
  intro hG
  obtain ⟨a, ζ, ha, hζ, hS⟩ := dtShape_of_axioms (hB.unit k) (hB.shape k) hSp
  obtain ⟨f, a', ζ', hf, ha', hζ', hS'⟩ := kindEvent_pure hB hG k
  have h1 : dtOwn a ζ 1 ≠ 0 := by
    rw [(dtOwn_zero_one ha hζ.ne').2]
    exact one_ne_zero
  have h := (durShape_unique hS hS' h1 (Real.rpow_pos_of_pos ha _).ne' le_rfl).1
  rw [(dtOwn_zero_one ha hζ.ne').1] at h
  exact zero_ne_one h

/-! ### An example -/

/-- **An example**: one event that takes two units of time, and after it one goal that is surely
reached, with the exponent 1. At the rate 1 this counts 3: the two units of time of the event, and
the goal. At the rate ½ it counts `1 + ½ + ¼`. So whether the event is of the first or of the second
kind, for example an own event or one of others, matters by the rates only.

* `a`: the rates of the two kinds (implicit)
* `h₁`: the rate of the kind `true` is 1
* `h₂`: the rate of the kind `false` is ½

The result is the two values. -/
theorem kindTime_example {a : Bool → ℝ} (h₁ : a true = 1) (h₂ : a false = 1 / 2) :
    (kindTimeCount a 1).val (SemiMarkovModel.ofDur chain4Model (dur4 0 0 2)) (fun _ => true)
        unitPolicy 0 2 = 3 ∧
      (kindTimeCount a 1).val (SemiMarkovModel.ofDur chain4Model (dur4 0 0 2)) (fun _ => false)
        unitPolicy 0 2 = 7 / 4 := by
  have hd : ∀ i, 0 ≤ dur4 0 0 2 i := dur4_nonneg le_rfl le_rfl zero_le_two
  obtain ⟨-, -, d2, d3⟩ := dur4_val 0 0 2
  constructor
  · obtain ⟨e3, e2, -, -⟩ := chain4_vals (kindDtCount_shape a (fun _ => 1) true) hd d3
    rw [e3, d2, h₁] at e2
    refine e2.trans ?_
    norm_num [dtOwn]
  · obtain ⟨e3, e2, -, -⟩ := chain4_vals (kindDtCount_shape a (fun _ => 1) false) hd d3
    rw [e3, d2, h₂] at e2
    refine e2.trans ?_
    norm_num [dtOwn]

/-- **An example**: one event that takes two units of time, and after it one goal that is surely
reached, with the exponent 1. With the factor `f` per event and the rate `a` per unit of time it
counts `1 + f a²`: the goal at which the event begins, and the discounted goal after it. With the
split of a wait it would count `1 + a + a²` (`kindTime_example`), one goal for each unit of time.

* `κ`: the kinds (implicit)
* `f`, `a`: the factors and the rates
* `k`: the kind of the event

The result is the value of the count. -/
theorem kindEvent_example (f a : κ → ℝ) (k : κ) :
    (kindEventCount f a 1).val (SemiMarkovModel.ofDur chain4Model (dur4 0 0 2)) (fun _ => k)
      unitPolicy 0 2 = 1 + f k * a k ^ 2 := by
  have hd : ∀ i, 0 ≤ dur4 0 0 2 i := dur4_nonneg le_rfl le_rfl zero_le_two
  obtain ⟨-, -, d2, d3⟩ := dur4_val 0 0 2
  obtain ⟨e3, e2, -, -⟩ := chain4_vals (kindEventCount_shape f a 1 k) hd d3
  rw [e3, d2] at e2
  refine e2.trans ?_
  rw [Real.rpow_one, mul_one, Real.rpow_two]

end SafeAgents
