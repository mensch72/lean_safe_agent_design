import SafeAgents.Power.Axioms.LSelect
import SafeAgents.Power.Axioms.FirstGAC

/-!
# (L2b) against far atoms of small mass: the models `M(n, k, ε)`

Step W17 of `notes/phase-a-ptl-findings.md` (Sections 5.6 and 7), with the finding of ruling 112
on the forms of Proposition 6 (the last sentence of Section 5.6).

* **The models `M(n, k, ε)`** (`l2bModel`): `n + 1` humans; the start state `r` and the terminal
  states `a` and `b`; human `0` chooses at `r` between `a` and `b`, the others have one action;
  under `M.joint` human `0` chooses `b` with probability `ε`; every human has the goal
  `{r, a, b}` and `k` goals `{r, a}` (separate labels). They lie in the Round domain for
  `0 ≤ ε ≤ 1` (`l2bModel_wf`, `l2bModel_adm`); the law of the rest of the trajectory from `r` is
  `[b]` with weight `ε` and `[a]` with `1 − ε` (`l2bModel_restLaw`, `l2bModel_valueLaw`), so the
  law `ε δ_Y + (1 − ε) δ_X` of `T` at `r`, `X = T(r, [a])`, `Y = T(r, [b])`, is realised for
  every `T` and `L` (`l2bModel_lpAt`).
* **The counts in place of the limits** (`l2b_counts`): numbers `n + 1` of humans and `k + 1`
  of goals with `ld(n + 1)` within `δ` of `ξ ld(k + 1)` and beyond any bound.
* **The Lévy bound** (`l2b_nearLaw`): `(1 − ε) δ_x + ε δ_y` is within `δ` of `δ_x₀` when
  `|x − x₀| < δ` and `0 ≤ ε ≤ δ`, wherever `y` lies.
* **The models `M(n, k, j, ε)`** (`l2bAboveModel`), for far atoms above: `M(n, k + j, ε)` with
  `k` goals `{r, a}` and `j` goals `{r, b}` (`l2bAboveTarget`, `l2bAboveModel_wf`,
  `l2bAboveModel_adm`, `l2bAboveModel_lpAt`, `l2bAbove_count`), and counts with an offset
  (`l2bAbove_counts`).
* **The finding** (`FindingL2bForms`, ruling 112): where a point mass `δ_x₀` is realised and laws
  `(1 − ε) δ_x + ε δ_y` with `x` near `x₀`, small fixed `ε` and `y` beyond every bound below
  (`FarAtomsBelow`) or above (`FarAtomsAbove`), (L2b) excludes the first and the third form of
  Proposition 6 (below), and the first and the second (above), for every `λ ≠ 0`.

The EMPO paper's objects in these models, and `paperL2bFails`, are in
`Trial/Power/Axioms/Findings.lean`.

**Departures from the note.** The `k` goals are `{r, a}`, not `{a}`: every capability at `r` and
at `a` is then 1, whatever the believed behaviour, and with `N = n + 1` counted humans the
paper's `T(r, [a])` is exactly `−ld(1 + γ_r) + η(ξ ld(k + 1) − ld N)`. The limits of the note
(`k_n = ⌈c n^(1/ξ)⌉`, `ε_n = n^(−ηρ/2)`) are replaced by `l2b_counts` with `ε` fixed first, and
the base law `δ_τ₀` is that of `M(0, 0, 0)`, not of `A`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-! ### The models `M(n, k, ε)` -/

/-- **The states of the models `M(n, k, ε)`** (`notes/phase-a-ptl-findings.md`, Section 5.6): the
start state `r` and the terminal states `a` and `b`.

The result is the type of the three states; its constructors are below. -/
inductive L2bState : Type
  /-- the start state, where human `0` chooses between `a` and `b` -/
  | r
  /-- the terminal state of the main branch -/
  | a
  /-- the terminal state of the far branch, taken with probability `ε` -/
  | b
  deriving DecidableEq

/-- **The set of states of each goal label of `M(n, k, ε)`**: `none` is the goal `{r, a, b}` of
all states, `some i` (for `i < k`) a goal `{r, a}`.

* `k`: the number of goals `{r, a}` (implicit)
* `g`: the goal label
* `x`: the state

The result is `true` if `x` lies in the goal `g`. -/
def l2bTarget {k : ℕ} (g : Option (Fin k)) (x : L2bState) : Bool :=
  match g with
  | none => true
  | some _ => decide (x ≠ .b)

/-- **The model `M(n, k, ε)`** (`notes/phase-a-ptl-findings.md`, Section 5.6, with goals `{r, a}`
in place of `{a}`): `n + 1` humans, the single action `()` for the robot; at `r` human `0` has
the actions `true` (to `a`) and `false` (to `b`), the other humans the action `true`; the
transition from `r` goes to `b` if human `0` plays `false` and to `a` otherwise; `a` and `b` are
terminal; the ranks are 1 at `r` and 0 at `a` and `b`; every human has the goal labels `none`
(`{r, a, b}`) and `some i`, `i < k` (`{r, a}`, `l2bTarget`); the believed behaviour under every
goal is the point mass on the joint action `true, …, true`, and without a goal (`joint`) it is
`false, true, …, true` with weight `ε` and `true, …, true` with weight `1 − ε`; the weight is the
counting measure on the three states. It lies in the Round domain for `0 ≤ ε ≤ 1`
(`l2bModel_wf`).

* `K`: the scalars
* `[Ring K]`: `K` is a ring (for the weight `1 − ε`)
* `n`: the number of humans less one
* `k`: the number of goals `{r, a}` of each human
* `ε`: the probability that human `0` chooses `b` under `joint`

The result is a model of the Round domain as a type, with `n + 1` humans, the states `L2bState`
and the goal labels `Option (Fin k)`. -/
def l2bModel (K : Type) [Ring K] (n k : ℕ) (ε : K) :
    RoundModel (n + 1) L2bState Unit Bool (Option (Fin k)) K where
  terminal x := match x with
    | .r => false
    | _ => true
  robotMenu _ := [()]
  humanMenu h x := match x with
    | .r => if h.val = 0 then [true, false] else [true]
    | _ => [true]
  trans x _ as := match x with
    | .r => FinDist.pure (if as.head? = some false then .b else .a)
    | _ => FinDist.zero
  rank x := match x with
    | .r => 1
    | _ => 0
  goals _ := none :: (List.finRange k).map some
  target := l2bTarget
  cond _ _ _ := FinDist.pure (true :: List.replicate n true)
  joint _ := ⟨[(false :: List.replicate n true, ε), (true :: List.replicate n true, 1 - ε)]⟩
  weight := countingWeight [.r, .a, .b]

/-- the list `c, true, …, true` (human `0` plays `c`, the other `n` humans `true`) is a joint
action of `M(n, k, ε)` at `r`.

* `K`: the scalars (implicit)
* `[Ring K]`: `K` is a ring
* `n`, `k`, `ε`: the parameters of the model
* `c`: the action of human `0`

The result is `(l2bModel K n k ε).JointAction .r (c :: List.replicate n true)`. -/
private theorem l2bModel_jointAction {K : Type} [Ring K] (n k : ℕ) (ε : K) (c : Bool) :
    (l2bModel K n k ε).JointAction .r (c :: List.replicate n true) := by
  refine ⟨by simp, by simp, fun h x hx => ?_⟩
  obtain ⟨_ | j, hj⟩ := h
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    cases c <;> simp [l2bModel]
  · simp only [List.getElem?_cons_succ, List.getElem?_replicate] at hx
    split_ifs at hx
    simp only [Option.some.injEq] at hx
    subst hx
    simp [l2bModel]

/-- **`M(n, k, ε)` lies in the Round domain** for `0 ≤ ε ≤ 1`: the menus are not empty and have
no repetitions, the step from `r` is a point mass on `a` or `b`, which lowers the rank from 1 to
0, the goal labels are distinct, every believed behaviour is a joint law (`joint` a probability
for `0 ≤ ε ≤ 1`), and the goal `{r, a, b}` covers every state.

* `K`: the scalars (implicit)
* `[Ring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered ring
* `n`, `k`: the parameters of the model (implicit)
* `ε`: the probability of the far branch (implicit)
* `hε0`: `0 ≤ ε`
* `hε1`: `ε ≤ 1`

The result is `(l2bModel K n k ε).WF`. -/
theorem l2bModel_wf {K : Type} [Ring K] [PartialOrder K] [IsOrderedRing K] {n k : ℕ} {ε : K}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : (l2bModel K n k ε).WF := by
  refine ⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    fun _ _ => ⟨none, List.mem_cons_self .., rfl⟩⟩
  · rintro (_ | _ | _) hs h
    · show (if h.val = 0 then [true, false] else [true]) ≠ [] ∧
        (if h.val = 0 then [true, false] else [true]).Nodup
      split_ifs <;> simp
    all_goals simp [l2bModel] at hs
  · rintro (_ | _ | _) hs _ _ _ _
    · exact FinDist.isProb_pure _
    all_goals simp [l2bModel] at hs
  · rintro (_ | _ | _) hs _ _ _ _ y hy
    · obtain rfl := FinDist.Charges.of_pure hy
      split_ifs <;> simp [l2bModel]
    all_goals simp [l2bModel] at hs
  · exact fun _ => List.Nodup.cons (by simp) ((List.nodup_finRange k).map (Option.some_injective _))
  · rintro _ _ _ (_ | _ | _) hs
    · exact ⟨FinDist.isProb_pure _, fun as has => (FinDist.Charges.of_pure has) ▸
        l2bModel_jointAction n k ε true⟩
    all_goals simp [l2bModel] at hs
  · rintro (_ | _ | _) hs
    · refine ⟨FinDist.isProb_pair _ _ hε0 hε1, fun as has => ?_⟩
      obtain ⟨w, hw, -⟩ := has
      simp only [l2bModel, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact l2bModel_jointAction n k ε false
      · exact l2bModel_jointAction n k ε true
    all_goals simp [l2bModel] at hs

/-- **`M(n, k, ε)` is admissible under `unitPolicy`** for `0 ≤ ε ≤ 1`: it lies in the Round
domain (`l2bModel_wf`) and the policy of the one action is a policy of `M(n, k, ε)`.

* `K`: the scalars (implicit)
* `[Ring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered ring
* `n`, `k`: the parameters of the model (implicit)
* `ε`: the probability of the far branch (implicit)
* `hε0`: `0 ≤ ε`
* `hε1`: `ε ≤ 1`

The result is `Adm (roundDomain K) (l2bModel K n k ε) unitPolicy`. -/
theorem l2bModel_adm {K : Type} [Ring K] [PartialOrder K] [IsOrderedRing K] {n k : ℕ} {ε : K}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : Adm (roundDomain K) (l2bModel K n k ε) unitPolicy :=
  ⟨l2bModel_wf hε0 hε1, unitPolicy_isPolicy _ fun _ => rfl⟩

/-- **The law of the rest of the trajectory of `M(n, k, ε)` from `r`**, under `unitPolicy` and
the believed behaviour `joint`: the rest `[b]` with weight `ε` and the rest `[a]` with weight
`1 − ε`.

* `K`: the scalars (implicit)
* `[Ring K]`: `K` is a ring
* `n`, `k`, `ε`: the parameters of the model

The result is the equation `(l2bModel K n k ε).restLaw unitPolicy (l2bModel K n k ε).joint .r =
⟨[([.b], ε), ([.a], 1 - ε)]⟩`. -/
theorem l2bModel_restLaw {K : Type} [Ring K] (n k : ℕ) (ε : K) :
    (l2bModel K n k ε).restLaw unitPolicy (l2bModel K n k ε).joint .r =
      ⟨[([.b], ε), ([.a], 1 - ε)]⟩ := by
  show (l2bModel K n k ε).restLawAux unitPolicy _ 1 .r = _
  simp [RoundForm.restLawAux, RoundForm.stepLaw, l2bModel, unitPolicy, FinDist.bind,
    FinDist.pure, FinDist.map]

/-- **The law of a value of the rest of the trajectory of `M(n, k, ε)` from `r`**:
`ε δ_{v [b]} + (1 − ε) δ_{v [a]}`, by `l2bModel_restLaw`.

* `K`: the scalars (implicit)
* `[Ring K]`: `K` is a ring
* `n`, `k`, `ε`: the parameters of the model
* `v`: the value of a rest of a trajectory

The result is the equation `valueLaw ((l2bModel K n k ε).restLaw unitPolicy
(l2bModel K n k ε).joint .r) v = Finsupp.single (v [.b]) ε + Finsupp.single (v [.a]) (1 - ε)`. -/
theorem l2bModel_valueLaw {K : Type} [Ring K] (n k : ℕ) (ε : K) (v : List L2bState → K) :
    valueLaw ((l2bModel K n k ε).restLaw unitPolicy (l2bModel K n k ε).joint .r) v =
      Finsupp.single (v [.b]) ε + Finsupp.single (v [.a]) (1 - ε) := by
  rw [l2bModel_restLaw, valueLaw]
  exact FinDist.toFinsupp_pair _ _ _ _

/-- **The law of `T` at `r` in `M(n, k, ε)` is realised** (`notes/phase-a-ptl-findings.md`,
Section 5.6): for `0 ≤ ε ≤ 1`, the law `ε δ_Y + (1 − ε) δ_X`, with `X = T(r, [a])` and
`Y = T(r, [b])` for all `n + 1` humans counted under `unitPolicy`, and the value of `L` at `r` are
related by `LPAt` on the Round domain.

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain
* `n`, `k`: the parameters of the model
* `ε`: the probability of the far branch (implicit)
* `hε0`: `0 ≤ ε`
* `hε1`: `ε ≤ 1`

The result is `LPAt T L (roundDomain K) ℓ (L.val (l2bModel K n k ε) unitPolicy who .r)`, where
`who = List.finRange (n + 1)` and `ℓ = Finsupp.single Y ε + Finsupp.single X (1 - ε)`. -/
theorem l2bModel_lpAt {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (T : RoundTPObject K) (L : RoundLPObject K) (n k : ℕ) {ε : K} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    LPAt T L (roundDomain K)
      (Finsupp.single (T.val (l2bModel K n k ε) unitPolicy (List.finRange (n + 1)) .r [.b]) ε +
        Finsupp.single (T.val (l2bModel K n k ε) unitPolicy (List.finRange (n + 1)) .r [.a])
          (1 - ε))
      (L.val (l2bModel K n k ε) unitPolicy (List.finRange (n + 1)) .r) :=
  ⟨n + 1, _, _, _, _, _, _, List.finRange (n + 1), .r, l2bModel_adm hε0 hε1,
    List.nodup_finRange _, by simp, l2bModel_valueLaw _ _ _ _, rfl⟩

/-! ### The counts and the Lévy bound -/

/-- **Counts in place of the limits of Section 5.6**: for `ξ > 0`, `δ > 0` and every bound `B`
there are `n`, `k` with `ld(n + 1)` within `δ` of `ξ ld(k + 1)` and at least `B`. Proof: take
`m = k + 1 ≥ 1` with `x = m^ξ ≥ R = max(1/(2^δ − 1), 2^B) + 1` and `N = n + 1 = ⌈x⌉`; then
`x ≤ N < x + 1 ≤ x 2^δ`, so `0 ≤ ld N − ξ ld m < δ`, and `ld N ≥ ld x > B`.

* `ξ`: the exponent (implicit)
* `hξ`: `0 < ξ`
* `δ`: the tolerance (implicit)
* `hδ`: `0 < δ`
* `B`: the bound

The result is `∃ n k : ℕ, |ld(n + 1) − ξ ld(k + 1)| < δ ∧ B ≤ ld(n + 1)`. -/
theorem l2b_counts {ξ : ℝ} (hξ : 0 < ξ) {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ n k : ℕ, |Real.logb 2 ((n : ℝ) + 1) - ξ * Real.logb 2 ((k : ℝ) + 1)| < δ ∧
      B ≤ Real.logb 2 ((n : ℝ) + 1) := by
  set c := (2 : ℝ) ^ δ - 1 with hc
  have hc0 : 0 < c := sub_pos.2 (Real.one_lt_rpow one_lt_two hδ)
  set R := max (1 / c) ((2 : ℝ) ^ B) + 1 with hR
  have hB0 : 0 < (2 : ℝ) ^ B := Real.rpow_pos_of_pos two_pos _
  have hR1 : 1 / c < R := by linarith [le_max_left (1 / c) ((2 : ℝ) ^ B)]
  have hR2 : (2 : ℝ) ^ B < R := by linarith [le_max_right (1 / c) ((2 : ℝ) ^ B)]
  have hR0 : 0 < R := hB0.trans hR2
  set m := ⌈R ^ (1 / ξ)⌉₊ with hm
  have hRpos : 0 < R ^ (1 / ξ) := Real.rpow_pos_of_pos hR0 _
  have hm1 : R ^ (1 / ξ) ≤ m := Nat.le_ceil _
  have hm0 : 0 < (m : ℝ) := hRpos.trans_le hm1
  have hx : R ≤ (m : ℝ) ^ ξ := by
    calc R = (R ^ (1 / ξ)) ^ ξ := by
          rw [← Real.rpow_mul hR0.le, one_div_mul_cancel hξ.ne', Real.rpow_one]
      _ ≤ (m : ℝ) ^ ξ := Real.rpow_le_rpow hRpos.le hm1 hξ.le
  set x := (m : ℝ) ^ ξ with hxdef
  have hx0 : 0 < x := hR0.trans_le hx
  set N := ⌈x⌉₊ with hN
  have hN1 : x ≤ N := Nat.le_ceil x
  have hN2 : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have hN0 : 0 < (N : ℝ) := hx0.trans_le hN1
  have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by rintro h; rw [h] at hN0; simp at hN0)
  have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by rintro h; rw [h] at hm0; simp at hm0)
  have hNc : ((N - 1 : ℕ) : ℝ) + 1 = N := by rw [Nat.cast_sub hNpos, Nat.cast_one, sub_add_cancel]
  have hmc : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [Nat.cast_sub hmpos, Nat.cast_one, sub_add_cancel]
  refine ⟨N - 1, m - 1, ?_, ?_⟩
  · rw [hNc, hmc, ← Real.logb_rpow_eq_mul_logb_of_pos hm0]
    have h1 : Real.logb 2 x ≤ Real.logb 2 N := Real.logb_le_logb_of_le one_lt_two hx0 hN1
    have hxc : 1 < x * c := (div_lt_iff₀ hc0).1 (hR1.trans_le hx)
    have h2 : Real.logb 2 N < Real.logb 2 x + δ := by
      have hlt : (N : ℝ) < x * (2 : ℝ) ^ δ := by
        have : (2 : ℝ) ^ δ = c + 1 := by rw [hc]; ring
        rw [this]; nlinarith
      calc Real.logb 2 N < Real.logb 2 (x * (2 : ℝ) ^ δ) := Real.logb_lt_logb one_lt_two hN0 hlt
        _ = Real.logb 2 x + δ := by
          rw [Real.logb_mul hx0.ne' (Real.rpow_pos_of_pos two_pos _).ne',
            Real.logb_rpow two_pos (by norm_num)]
    rw [abs_lt]
    constructor <;> linarith
  · rw [hNc]
    calc B = Real.logb 2 ((2 : ℝ) ^ B) := (Real.logb_rpow two_pos (by norm_num)).symm
      _ ≤ Real.logb 2 N := Real.logb_le_logb_of_le one_lt_two hB0 (by linarith)

/-- **The Lévy bound of Section 5.6**: the law `(1 − ε) δ_x + ε δ_y` is within `δ` of `δ_x₀` in
the Lévy distance (`NearLaw`) if `|x − x₀| < δ` and `0 ≤ ε ≤ δ`, wherever `y` lies. Below
`x₀ − δ` the new distribution function is at most `ε`, from `x₀ + δ` on at least `1 − ε`.

* `x₀`, `x`, `y`: the old atom, the near atom and the far atom (implicit)
* `ε`, `δ`: the mass of the far atom and the distance (implicit)
* `hx`: `|x − x₀| < δ`
* `hε0`: `0 ≤ ε`
* `hεδ`: `ε ≤ δ`

The result is `NearLaw δ δ_x₀ ((1 − ε) δ_x + ε δ_y)`. -/
theorem l2b_nearLaw {x₀ x y ε δ : ℝ} (hx : |x - x₀| < δ) (hε0 : 0 ≤ ε) (hεδ : ε ≤ δ) :
    NearLaw δ (Finsupp.single x₀ 1) (Finsupp.single x (1 - ε) + Finsupp.single y ε) := by
  intro t
  rw [cdf_add, cdf_single, cdf_single, cdf_single, cdf_single]
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
  constructor
  · split_ifs <;> linarith
  · split_ifs <;> linarith

/-! ### The models `M(n, k, j, ε)`: far atoms above -/

/-- **The set of states of each goal label of `M(n, k, j, ε)`**: `none` is the goal `{r, a, b}`
of all states, `some i` a goal `{r, a}` for `i < k` and a goal `{r, b}` otherwise.

* `k`: the number of goals `{r, a}`
* `m`: the number of labels `some i` (implicit)
* `g`: the goal label
* `x`: the state

The result is `true` if `x` lies in the goal `g`. -/
def l2bAboveTarget (k : ℕ) {m : ℕ} (g : Option (Fin m)) (x : L2bState) : Bool :=
  match g with
  | none => true
  | some i => if (i : ℕ) < k then decide (x ≠ .b) else decide (x ≠ .a)

/-- **The model `M(n, k, j, ε)`**: `M(n, k + j, ε)` (`l2bModel`) with the goals `some i`,
`i < k`, the sets `{r, a}` and the goals `some i`, `k ≤ i < k + j`, the sets `{r, b}`
(`l2bAboveTarget`). With many goals `{r, b}` the far branch `b` and the start `r` gain power
while the main branch `a` keeps it, so that the paper's `T` realises far atoms above.

* `K`: the scalars
* `[Ring K]`: `K` is a ring (for the weight `1 − ε`)
* `n`: the number of humans less one
* `k`: the number of goals `{r, a}` of each human
* `j`: the number of goals `{r, b}` of each human
* `ε`: the probability that human `0` chooses `b` under `joint`

The result is a model of the Round domain as a type, with `n + 1` humans, the states `L2bState`
and the goal labels `Option (Fin (k + j))`. -/
def l2bAboveModel (K : Type) [Ring K] (n k j : ℕ) (ε : K) :
    RoundModel (n + 1) L2bState Unit Bool (Option (Fin (k + j))) K :=
  { l2bModel K n (k + j) ε with target := l2bAboveTarget k }

/-- **`M(n, k, j, ε)` lies in the Round domain** for `0 ≤ ε ≤ 1`: the laws are those of
`M(n, k + j, ε)` (`l2bModel_wf`), and the goal `{r, a, b}` covers every state.

* `K`: the scalars (implicit)
* `[Ring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered ring
* `n`, `k`, `j`: the parameters of the model (implicit)
* `ε`: the probability of the far branch (implicit)
* `hε0`: `0 ≤ ε`
* `hε1`: `ε ≤ 1`

The result is `(l2bAboveModel K n k j ε).WF`. -/
theorem l2bAboveModel_wf {K : Type} [Ring K] [PartialOrder K] [IsOrderedRing K] {n k j : ℕ}
    {ε : K} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : (l2bAboveModel K n k j ε).WF :=
  have w := l2bModel_wf (K := K) (n := n) (k := k + j) hε0 hε1
  ⟨w.form, w.goals_nodup, w.cond_joint, w.joint_joint,
    fun _ _ => ⟨none, List.mem_cons_self .., rfl⟩⟩

/-- **`M(n, k, j, ε)` is admissible under `unitPolicy`** for `0 ≤ ε ≤ 1`.

* `K`: the scalars (implicit)
* `[Ring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered ring
* `n`, `k`, `j`: the parameters of the model (implicit)
* `ε`: the probability of the far branch (implicit)
* `hε0`: `0 ≤ ε`
* `hε1`: `ε ≤ 1`

The result is `Adm (roundDomain K) (l2bAboveModel K n k j ε) unitPolicy`. -/
theorem l2bAboveModel_adm {K : Type} [Ring K] [PartialOrder K] [IsOrderedRing K] {n k j : ℕ}
    {ε : K} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Adm (roundDomain K) (l2bAboveModel K n k j ε) unitPolicy :=
  ⟨l2bAboveModel_wf hε0 hε1, unitPolicy_isPolicy _ fun _ => rfl⟩

/-- **The law of `T` at `r` in `M(n, k, j, ε)` is realised**: as `l2bModel_lpAt`, the law of
the rest of the trajectory being that of `M(n, k + j, ε)` (`l2bModel_valueLaw`).

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain
* `n`, `k`, `j`: the parameters of the model
* `ε`: the probability of the far branch (implicit)
* `hε0`: `0 ≤ ε`
* `hε1`: `ε ≤ 1`

The result is `LPAt T L (roundDomain K) ℓ (L.val (l2bAboveModel K n k j ε) unitPolicy who .r)`,
where `who = List.finRange (n + 1)` and `ℓ = Finsupp.single Y ε + Finsupp.single X (1 − ε)`,
`X = T(r, [a])`, `Y = T(r, [b])`. -/
theorem l2bAboveModel_lpAt {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (T : RoundTPObject K) (L : RoundLPObject K) (n k j : ℕ) {ε : K} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    LPAt T L (roundDomain K)
      (Finsupp.single (T.val (l2bAboveModel K n k j ε) unitPolicy (List.finRange (n + 1)) .r
          [.b]) ε +
        Finsupp.single (T.val (l2bAboveModel K n k j ε) unitPolicy (List.finRange (n + 1)) .r
          [.a]) (1 - ε))
      (L.val (l2bAboveModel K n k j ε) unitPolicy (List.finRange (n + 1)) .r) :=
  ⟨n + 1, _, _, _, _, _, _, List.finRange (n + 1), .r, l2bAboveModel_adm hε0 hε1,
    List.nodup_finRange _, by simp, l2bModel_valueLaw (K := K) n (k + j) ε _, rfl⟩

/-- **the number of goals `some i` of `M(n, k, j, ε)` that contain a state**: `k + j` at `r`,
`k` at `a`, `j` at `b`.

* `k`, `j`: the numbers of goals `{r, a}` and `{r, b}`
* `x`: the state

The result is `∑_{i < k + j} 1{x ∈ some i} = (k if x ≠ b) + (j if x ≠ a)`. -/
theorem l2bAbove_count (k j : ℕ) (x : L2bState) :
    ((List.finRange (k + j)).map fun i =>
      if l2bAboveTarget k (some i) x then (1 : ℝ) else 0).sum =
      (if x = .b then 0 else (k : ℝ)) + (if x = .a then 0 else (j : ℝ)) := by
  rw [← Fin.sum_univ_def, Fin.sum_univ_add]
  have h1 : ∀ i : Fin k, (Fin.castAdd j i : ℕ) < k := fun i => by
    rw [Fin.val_castAdd]; exact i.is_lt
  have h2 : ∀ i : Fin j, ¬ ((Fin.natAdd k i : Fin (k + j)) : ℕ) < k := fun i => by
    rw [Fin.val_natAdd]; omega
  simp only [l2bAboveTarget, h1, h2, ite_true, ite_false]
  cases x <;> simp

/-- **Counts with an offset**: for `ξ > 0`, `δ > 0` and every `c` there are `n`, `k` with
`ld(n + 1)` within `δ` of `ξ ld(k + 1) + c`. Proof: as `l2b_counts`, with `x = m^ξ 2^c ≥ R` for
`R = 1/(2^δ − 1) + 1` and `N = n + 1 = ⌈x⌉`, so `0 ≤ ld N − ld x < δ` and `ld x = ξ ld m + c`.

* `ξ`: the exponent (implicit)
* `hξ`: `0 < ξ`
* `δ`: the tolerance (implicit)
* `hδ`: `0 < δ`
* `c`: the offset

The result is `∃ n k : ℕ, |ld(n + 1) − ξ ld(k + 1) − c| < δ`. -/
theorem l2bAbove_counts {ξ : ℝ} (hξ : 0 < ξ) {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    ∃ n k : ℕ, |Real.logb 2 ((n : ℝ) + 1) - ξ * Real.logb 2 ((k : ℝ) + 1) - c| < δ := by
  set d := (2 : ℝ) ^ δ - 1 with hd
  have hd0 : 0 < d := sub_pos.2 (Real.one_lt_rpow one_lt_two hδ)
  have hc0 : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos two_pos _
  set R := (1 / d + 1) / (2 : ℝ) ^ c with hR
  have hR0 : 0 < R := by positivity
  set m := ⌈R ^ (1 / ξ)⌉₊ with hm
  have hRpos : 0 < R ^ (1 / ξ) := Real.rpow_pos_of_pos hR0 _
  have hm1 : R ^ (1 / ξ) ≤ m := Nat.le_ceil _
  have hm0 : 0 < (m : ℝ) := hRpos.trans_le hm1
  have hmξ : R ≤ (m : ℝ) ^ ξ := by
    calc R = (R ^ (1 / ξ)) ^ ξ := by
          rw [← Real.rpow_mul hR0.le, one_div_mul_cancel hξ.ne', Real.rpow_one]
      _ ≤ (m : ℝ) ^ ξ := Real.rpow_le_rpow hRpos.le hm1 hξ.le
  set x := (m : ℝ) ^ ξ * (2 : ℝ) ^ c with hxdef
  have hx : 1 / d + 1 ≤ x := by
    have := mul_le_mul_of_nonneg_right hmξ hc0.le
    rwa [hR, div_mul_cancel₀ _ hc0.ne'] at this
  have hd1 : 0 < 1 / d := by positivity
  have hx0 : 0 < x := by linarith
  set N := ⌈x⌉₊ with hN
  have hN1 : x ≤ N := Nat.le_ceil x
  have hN2 : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have hN0 : 0 < (N : ℝ) := hx0.trans_le hN1
  have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by rintro h; rw [h] at hN0; simp at hN0)
  have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by rintro h; rw [h] at hm0; simp at hm0)
  have hNc : ((N - 1 : ℕ) : ℝ) + 1 = N := by rw [Nat.cast_sub hNpos, Nat.cast_one, sub_add_cancel]
  have hmc : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [Nat.cast_sub hmpos, Nat.cast_one, sub_add_cancel]
  refine ⟨N - 1, m - 1, ?_⟩
  have hlx : Real.logb 2 x = ξ * Real.logb 2 m + c := by
    rw [hxdef, Real.logb_mul (Real.rpow_pos_of_pos hm0 _).ne' hc0.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hm0, Real.logb_rpow two_pos (by norm_num)]
  rw [hNc, hmc]
  have h1 : Real.logb 2 x ≤ Real.logb 2 N := Real.logb_le_logb_of_le one_lt_two hx0 hN1
  have hxd : 1 < x * d := by
    have h1d : 1 / d < x := by linarith
    rwa [div_lt_iff₀ hd0] at h1d
  have h2 : Real.logb 2 N < Real.logb 2 x + δ := by
    have hlt : (N : ℝ) < x * (2 : ℝ) ^ δ := by
      have : (2 : ℝ) ^ δ = d + 1 := by rw [hd]; ring
      rw [this]; nlinarith
    calc Real.logb 2 N < Real.logb 2 (x * (2 : ℝ) ^ δ) := Real.logb_lt_logb one_lt_two hN0 hlt
      _ = Real.logb 2 x + δ := by
        rw [Real.logb_mul hx0.ne' (Real.rpow_pos_of_pos two_pos _).ne',
          Real.logb_rpow two_pos (by norm_num)]
  rw [abs_lt]
  constructor <;> linarith

/-! ### Far atoms against the forms of Proposition 6 (ruling 112) -/

/-- **Far atoms of small mass below are realised near `δ_x₀`** (`notes/phase-a-ptl-findings.md`,
Section 5.6): for every `δ > 0` there is a mass `ε ∈ (0, min(δ, 1)]` such that, for every bound
`B`, some law `(1 − ε) δ_x + ε δ_y` with `|x − x₀| < δ` and `y ≤ B` is realised (`LPAt`).

* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain over ℝ
* `x₀`: the atom of the point mass approached

The result is that proposition. -/
def FarAtomsBelow (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (𝒟 : RoundDomain ℝ) (x₀ : ℝ) :
    Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ε ≤ 1 ∧ ∀ B : ℝ, ∃ x y v : ℝ,
    |x - x₀| < δ ∧ y ≤ B ∧ LPAt T L 𝒟 (Finsupp.single x (1 - ε) + Finsupp.single y ε) v

/-- **Far atoms of small mass above are realised near `δ_x₀`**: as `FarAtomsBelow`, with
`B ≤ y` in place of `y ≤ B`.

* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain over ℝ
* `x₀`: the atom of the point mass approached

The result is that proposition. -/
def FarAtomsAbove (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (𝒟 : RoundDomain ℝ) (x₀ : ℝ) :
    Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ε ≤ 1 ∧ ∀ B : ℝ, ∃ x y v : ℝ,
    |x - x₀| < δ ∧ B ≤ y ∧ LPAt T L 𝒟 (Finsupp.single x (1 - ε) + Finsupp.single y ε) v

/-- the far atom alone bounds the weighted sum from below:
`ld((1 − ε) 2^(−ρx) + ε 2^(−ρy)) ≥ ld ε − ρy` for `0 < ε ≤ 1`.

* `ε`: the mass of the far atom (implicit)
* `hε0`: `0 < ε`
* `hε1`: `ε ≤ 1`
* `ρ`: the risk parameter
* `x`, `y`: the near and the far atom

The result is that inequality. -/
private theorem l2b_logb_low {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (ρ x y : ℝ) :
    Real.logb 2 ε - ρ * y ≤
      Real.logb 2 ((1 - ε) * (2 : ℝ) ^ (-(ρ * x)) + ε * (2 : ℝ) ^ (-(ρ * y))) := by
  have hfx := lsel_exp_pos ρ x
  have hfy := lsel_exp_pos ρ y
  have e : Real.logb 2 (ε * (2 : ℝ) ^ (-(ρ * y))) = Real.logb 2 ε - ρ * y := by
    rw [Real.logb_mul hε0.ne' hfy.ne', Real.logb_rpow (by norm_num) (by norm_num)]
    ring
  rw [← e]
  exact Real.logb_le_logb_of_le one_lt_two (mul_pos hε0 hfy)
    (by nlinarith [mul_nonneg (sub_nonneg.2 hε1) hfx.le])

/-- the core of the finding: if `δ_x₀` is realised with the value `v₀` and, for every `δ > 0`,
some law `(1 − ε) δ_x + ε δ_y` with `|x − x₀| < δ` and `0 ≤ ε ≤ δ` is realised with a value
`v = λ X` where `|λ| X > 1 + |v₀|`, then (L2b) fails (its continuity at `δ_x₀` with tolerance 1;
`l2b_nearLaw`, `lsel_not_bounded`).

* `T`, `L`: the objects of trajectory-specific and long-term power (implicit)
* `𝒟`: the domain (implicit)
* `x₀`, `v₀`: the atom of the point mass and its value of `L` (implicit)
* `h₀`: `δ_x₀` is realised with the value `v₀`
* `hL`: (L2b) for `T`, `L` on `𝒟`
* `hfar`: the realised laws within every `δ` with values far from `v₀`

The result is `False`. -/
private theorem l2b_core {T : RoundTPObject ℝ} {L : RoundLPObject ℝ} {𝒟 : RoundDomain ℝ}
    {x₀ v₀ : ℝ} (h₀ : LPAt T L 𝒟 (Finsupp.single x₀ 1) v₀) (hL : AxiomL2b T L 𝒟)
    (hfar : ∀ δ : ℝ, 0 < δ → ∃ (x y ε v lam X : ℝ), |x - x₀| < δ ∧ 0 ≤ ε ∧ ε ≤ δ ∧
      LPAt T L 𝒟 (Finsupp.single x (1 - ε) + Finsupp.single y ε) v ∧ v = lam * X ∧
      1 + |v₀| < |lam| * X) : False := by
  obtain ⟨δ, hδ, H⟩ := hL.2 _ _ h₀ 1 one_pos
  obtain ⟨x, y, ε, v, lam, X, hx, hε0, hεδ, hv, hvX, hX⟩ := hfar δ hδ
  have := H _ _ hv (l2b_nearLaw hx hε0 hεδ)
  exact lsel_not_bounded hvX (by rwa [abs_one]) this.le

/-- **(L2b) excludes the forms of Proposition 6 against far atoms of small mass** (ruling 112;
`notes/phase-a-ptl-findings.md`, the last sentence of Section 5.6; proved): where `δ_x₀` is
realised and so are laws `(1 − ε) δ_x + ε δ_y` with `x` near `x₀`, `ε ≤ δ` fixed and `y` beyond
every bound, the value of `L` there is not within 1 of its value at `δ_x₀`, although the laws are
within `δ` (`l2b_nearLaw`). Towards `−∞` (`FarAtomsBelow`) this holds for the first form
(`|λ| |(1 − ε)x + εy − x₀| → ∞`) and for the third (`ld E 2^(−ρT) ≥ ld ε − ρy → ∞`, `ρ > 0`);
towards `+∞` (`FarAtomsAbove`) for the first and for the second (`ρ < 0`); for every `λ ≠ 0`.
The second form towards `−∞` and the third towards `+∞` tend to the value at `δ_x₀` and are not
excluded [by hand].

* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain over ℝ
* `x₀`: the atom of the point mass
* `v₀`: its value of `L`; the unnamed hypothesis after it is that `δ_x₀` is realised with the
  value `v₀` (`LPAt`)

The result is the conjunction: with `FarAtomsBelow T L 𝒟 x₀`, the first or the third form of
Proposition 6 contradicts (L2b); with `FarAtomsAbove T L 𝒟 x₀`, the first or the second form
does. -/
theorem FindingL2bForms :
    ∀ (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (𝒟 : RoundDomain ℝ) (x₀ v₀ : ℝ),
      LPAt T L 𝒟 (Finsupp.single x₀ 1) v₀ →
      (FarAtomsBelow T L 𝒟 x₀ → LPFirstForm T L 𝒟 ∨ LPThirdForm T L 𝒟 → ¬ AxiomL2b T L 𝒟) ∧
      (FarAtomsAbove T L 𝒟 x₀ → LPFirstForm T L 𝒟 ∨ LPSecondForm T L 𝒟 → ¬ AxiomL2b T L 𝒟) := by
  intro T L 𝒟 x₀ v₀ h₀
  refine ⟨fun hfar hF hL => l2b_core h₀ hL fun δ hδ => ?_,
    fun hfar hF hL => l2b_core h₀ hL fun δ hδ => ?_⟩
  · obtain ⟨ε, hε0, hεδ, hε1, hB⟩ := hfar δ hδ
    rcases hF with ⟨lam, hl, h⟩ | ⟨lam, ρ, hl, hρ, h⟩
    · -- the first form: `v = (−λ)(−((1 − ε)x + εy))`, and `−εy` beyond every bound
      have hl' : 0 < |lam| := abs_pos.2 hl
      set C := (1 + |v₀|) / |lam| + |x₀| + δ + 1
      obtain ⟨x, y, v, hx, hy, hv⟩ := hB (-C / ε)
      refine ⟨x, y, ε, v, -lam, -((1 - ε) * x + ε * y), hx, hε0.le, hεδ, hv, ?_, ?_⟩
      · rw [h _ _ hv]; beta_reduce
        rw [lsel_sum_add, lsel_sum_single, lsel_sum_single]; ring
      · rw [abs_neg]
        have hxa : (1 - ε) * x ≤ |x₀| + δ := by
          have h1 : (1 - ε) * x ≤ (1 - ε) * |x| :=
            mul_le_mul_of_nonneg_left (le_abs_self x) (sub_nonneg.2 hε1)
          have h2 : (1 - ε) * |x| ≤ |x| := by nlinarith [abs_nonneg x]
          have h3 : |x| < |x₀| + δ := by
            have := abs_sub_abs_le_abs_sub x x₀
            linarith
          linarith
        have hy' : ε * y ≤ -C := by rwa [le_div_iff₀ hε0, mul_comm] at hy
        have : (1 + |v₀|) / |lam| < -((1 - ε) * x + ε * y) := by linarith
        rwa [div_lt_iff₀ hl', mul_comm] at this
    · -- the third form: `v = (−λ) ld S` with `ld S ≥ ld ε − ρy`, `ρ > 0`
      have hl' : 0 < |lam| := abs_pos.2 hl
      set C := (1 + |v₀|) / |lam|
      obtain ⟨x, y, v, hx, hy, hv⟩ := hB ((Real.logb 2 ε - C - 1) / ρ)
      refine ⟨x, y, ε, v, -lam, Real.logb 2 ((1 - ε) * (2 : ℝ) ^ (-(ρ * x)) +
        ε * (2 : ℝ) ^ (-(ρ * y))), hx, hε0.le, hεδ, hv, ?_, ?_⟩
      · rw [h _ _ hv]; beta_reduce
        rw [lsel_sum_add, lsel_sum_single, lsel_sum_single]; ring
      · rw [abs_neg]
        have hlow := l2b_logb_low hε0 hε1 ρ x y
        have hy' : ρ * y ≤ Real.logb 2 ε - C - 1 := by rwa [le_div_iff₀ hρ, mul_comm] at hy
        have : C < Real.logb 2 ((1 - ε) * (2 : ℝ) ^ (-(ρ * x)) + ε * (2 : ℝ) ^ (-(ρ * y))) := by
          linarith
        rwa [div_lt_iff₀ hl', mul_comm] at this
  · obtain ⟨ε, hε0, hεδ, hε1, hB⟩ := hfar δ hδ
    rcases hF with ⟨lam, hl, h⟩ | ⟨lam, ρ, hl, hρ, h⟩
    · -- the first form: `v = λ((1 − ε)x + εy)`, and `εy` beyond every bound
      have hl' : 0 < |lam| := abs_pos.2 hl
      set C := (1 + |v₀|) / |lam| + |x₀| + δ + 1
      obtain ⟨x, y, v, hx, hy, hv⟩ := hB (C / ε)
      refine ⟨x, y, ε, v, lam, (1 - ε) * x + ε * y, hx, hε0.le, hεδ, hv, ?_, ?_⟩
      · rw [h _ _ hv]; beta_reduce
        rw [lsel_sum_add, lsel_sum_single, lsel_sum_single]
      · have hxa : -(|x₀| + δ) ≤ (1 - ε) * x := by
          have h1 : -((1 - ε) * |x|) ≤ (1 - ε) * x := by
            have := neg_abs_le x
            nlinarith [sub_nonneg.2 hε1]
          have h2 : (1 - ε) * |x| ≤ |x| := by nlinarith [abs_nonneg x]
          have h3 : |x| < |x₀| + δ := by
            have := abs_sub_abs_le_abs_sub x x₀
            linarith
          linarith
        have hy' : C ≤ ε * y := by rwa [div_le_iff₀ hε0, mul_comm] at hy
        have : (1 + |v₀|) / |lam| < (1 - ε) * x + ε * y := by linarith
        rwa [div_lt_iff₀ hl', mul_comm] at this
    · -- the second form: `v = λ ld S` with `ld S ≥ ld ε − ρy`, `ρ < 0`
      have hl' : 0 < |lam| := abs_pos.2 hl
      set C := (1 + |v₀|) / |lam|
      obtain ⟨x, y, v, hx, hy, hv⟩ := hB ((C + 1 - Real.logb 2 ε) / (-ρ))
      refine ⟨x, y, ε, v, lam, Real.logb 2 ((1 - ε) * (2 : ℝ) ^ (-(ρ * x)) +
        ε * (2 : ℝ) ^ (-(ρ * y))), hx, hε0.le, hεδ, hv, ?_, ?_⟩
      · rw [h _ _ hv]; beta_reduce
        rw [lsel_sum_add, lsel_sum_single, lsel_sum_single]
      · have hlow := l2b_logb_low hε0 hε1 ρ x y
        have hy' : C + 1 - Real.logb 2 ε ≤ -ρ * y := by
          rwa [div_le_iff₀ (neg_pos.2 hρ), mul_comm] at hy
        have : C < Real.logb 2 ((1 - ε) * (2 : ℝ) ^ (-(ρ * x)) + ε * (2 : ℝ) ^ (-(ρ * y))) := by
          linarith
        rwa [div_lt_iff₀ hl', mul_comm] at this

end SafeAgents
