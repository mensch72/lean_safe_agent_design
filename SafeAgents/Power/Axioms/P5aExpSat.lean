import SafeAgents.Power.Axioms.P5aExpSM
import SafeAgents.Power.Axioms.SMFirstIPPowClaim
import SafeAgents.Power.Axioms.SMSuffI

/-!
# (P5a) with (A-P): which functions `f` occur on the SemiMarkov domain

The theorem `P5aExp.sm_exp_of_pow` says that (P5a) with (A-P) and formula (2) leaves
`f x = a e^(r x)`.  Here the converse: for all `a`, `r` some objects meet every hypothesis with this
`f`, so the hypotheses are satisfiable and the conclusion is exact.  The same for (P5a) between
situations with equally many counted humans, whose functions are the affine ones and
`a e^(r x) + b`.

The objects are, with `S_h(x) = ∑_g C_h^g(x)²` (`P5aExp.sqSum`) and the capability
`levelCEndGAC 1`: the individual power `ld S_h` (`P5aExp.ldIP`, formula (2) with `λ = 1`, `ζ = 2`),
and the aggregate `Φ (S_h(x))_h` (`P5aExp.aggPP`) for a function `Φ` of the list.  Scaled
capabilities scale every `S_h` by one factor `c > 0`, at every state.

* `P5aExp.sumAgg`: `Φ = ∑_h (a S_h^ρ + b)`, for the exponential functions; scaling takes it to
  `c^ρ Φ + (1 − c^ρ) b N`, with `N` the number of counted humans.
* `P5aExp.prodAgg`: `Φ = ∏_h e^b S_h^(a/ln 2)`, for the affine functions, with `F = exp`.
* `P5aExp.sm_exp_iff`: **the functions `f` of (P5a) are exactly the functions `a e^(r x)`**.
* `P5aExp.sm_affine_or_exp_iff`: **those of (P5a) for equally many counted humans are exactly the
  functions `a x + b` and `a e^(r x) + b`**.

The Tick domain is in `SafeAgents/Power/Axioms/P5aExpSatTick.lean`, with the same objects.

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace P5aExp

/-! ### The objects -/

/-- **The sum of the squared capabilities** of a human at a state, over the goals of the goal set.

* `C`: the capability object
* `S`, `Γ`, `A`, `X`: the signature and the types of the labels, trajectories and states (implicit)
* `W`: the world model
* `H`: the record of the humans
* `π`: the own policy
* `h`: the human
* `x`: the state

The result is `∑_g C_h^g(x)²`, a real number. -/
noncomputable def sqSum (C : GACObject ℝ) {S : GameSig} {Γ A X : Type} (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ A X ℝ) A X ℝ) (π : Profile S ℝ) (h : S.M) (x : X) : ℝ :=
  ∑ᶠ g ∈ {g | (H.goals h).carrier g}, C.val W H π h g x ^ 2

/-- **The individual power `ld ∑_g C(g)²`**, formula (2) with `λ = 1` and `ζ = 2`.

* `C`: the capability object

The result is an individual power object over ℝ. -/
noncomputable def ldIP (C : GACObject ℝ) : IPObject ℝ where
  rule := C.rule
  val := fun {_ _ _ _} W H π h x => Real.logb 2 (sqSum C W H π h x)

/-- **The aggregate of the sums of squared capabilities**: `Φ` of the list of the `∑_g C_h^g(x)²`
of the humans whose power counts at `x`.

* `C`: the capability object
* `Φ`: the function of the list

The result is an aggregate object over ℝ. -/
noncomputable def aggPP (C : GACObject ℝ) (Φ : List ℝ → ℝ) : PPObject ℝ where
  rule := C.rule
  val := fun {_ _ _ _} W H π who x => Φ ((who x).map fun h => sqSum C W H π h x)

section Record

variable {C : GACObject ℝ} {S : GameSig} {Γ X : Type} {W : WorldModel S X ℝ}
  {H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ} {π : Profile S ℝ}

open Classical in
/-- The sum of the squared capabilities for a listed goal set is the sum over its list.

* `S`, `Γ`, `X`: the signature and the types of the labels and states (implicit)
* `C`, `W`, `H`, `π`: the capability object, the model, the record and the policy (implicit)
* `h`: the human (implicit)
* `goals`, `tg`, `vol`: the listed goals, their targets and volumes (implicit)
* `hL`: the goal set of `h` is the listed one
* `x`: the state

The result is `sqSum C W H π h x = ∑ g ∈ goals.toFinset, C_h^g(x)²`. -/
theorem sqSum_listed {h : S.M} {goals : List Γ} {tg : Γ → X → Bool} {vol : Γ → ℝ}
    (hL : H.goals h = GoalSet.listed goals tg vol) (x : X) :
    sqSum C W H π h x = ∑ g ∈ goals.toFinset, C.val W H π h g x ^ 2 := by
  unfold sqSum
  rw [hL]
  exact finsum_mem_listed goals _

/-- The sum of the squared capabilities is not negative.

* `S`, `Γ`, `X`: the signature and the types of the labels and states (implicit)
* `C`, `W`, `H`, `π`: the capability object, the model, the record and the policy (implicit)
* `h`: the human
* `x`: the state

The result is `0 ≤ sqSum C W H π h x`. -/
theorem sqSum_nonneg (h : S.M) (x : X) : 0 ≤ sqSum C W H π h x :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => sq_nonneg _

/-- The sum of the squared capabilities is positive where some capability is not 0.

* `S`, `Γ`, `X`: the signature and the types of the labels and states (implicit)
* `C`, `W`, `H`, `π`: the capability object, the model, the record and the policy (implicit)
* `h`: the human (implicit)
* `goals`, `tg`, `vol`: the listed goals, their targets and volumes (implicit)
* `hL`: the goal set of `h` is the listed one
* `x`: the state (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of `h`
* `h0`: its capability at `x` is not 0

The result is `0 < sqSum C W H π h x`. -/
theorem sqSum_pos {h : S.M} {goals : List Γ} {tg : Γ → X → Bool} {vol : Γ → ℝ}
    (hL : H.goals h = GoalSet.listed goals tg vol) {x : X} {g : Γ} (hg : (H.goals h).carrier g)
    (h0 : C.val W H π h g x ≠ 0) : 0 < sqSum C W H π h x := by
  classical
  rw [sqSum_listed hL]
  rw [hL] at hg
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨g, List.mem_toFinset.2 hg, by positivity⟩

/-- **The scaling of the capabilities of every human scales the sums of the squares**, at every two
states.

* `S`, `Γ`, `X`: the signature and the types of the labels and states (implicit)
* `C`, `W`, `H`, `π`: the capability object, the model, the record and the policy (implicit)
* `hs`: the humans
* `hL`: their goal sets are listed
* `γ`: the factor (implicit)
* `x₁`, `x₂`: the two states (implicit)
* `hsc`: every capability at `x₁` is `γ` times that at `x₂`

The result is that the list of the sums at `x₁` is `γ²` times that at `x₂`. -/
theorem map_scale (hs : List S.M)
    (hL : ∀ h ∈ hs, ∃ (goals : List Γ) (tg : Γ → X → Bool) (vol : Γ → ℝ),
      H.goals h = GoalSet.listed goals tg vol) {γ : ℝ} {x₁ x₂ : X}
    (hsc : ∀ h ∈ hs, ∀ g, (H.goals h).carrier g →
      C.val W H π h g x₁ = γ * C.val W H π h g x₂) :
    (hs.map fun h => sqSum C W H π h x₁) =
      (hs.map fun h => sqSum C W H π h x₂).map fun y => γ ^ 2 * y := by
  classical
  rw [List.map_map]
  refine List.map_congr_left fun h hh => ?_
  obtain ⟨goals, tg, vol, hLh⟩ := hL h hh
  show sqSum C W H π h x₁ = γ ^ 2 * sqSum C W H π h x₂
  rw [sqSum_listed hLh, sqSum_listed hLh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [hsc h hh g (by rw [hLh]; exact List.mem_toFinset.1 hg), mul_pow]

/-- The sum of the squared capabilities as formula (2) reads it off the profile of the
capabilities.

* `S`, `Γ`, `X`: the signature and the types of the labels and states (implicit)
* `C`, `W`, `H`, `π`: the capability object, the model, the record and the policy (implicit)
* `h`: the human (implicit)
* `goals`, `tg`, `vol`: the listed goals, their targets and volumes (implicit)
* `hL`: the goal set of `h` is the listed one
* `hnd`: no goal is listed twice
* `x`: the state

The result is that the sum of `a^2` over the profile of the capabilities is `sqSum C W H π h x`. -/
theorem sqSum_profile {h : S.M} {goals : List Γ} {tg : Γ → X → Bool} {vol : Γ → ℝ}
    (hL : H.goals h = GoalSet.listed goals tg vol) (hnd : goals.Nodup) (x : X) :
    ((((goals.map fun g => C.val W H π h g x : List ℝ) : Multiset ℝ)).map
      fun a => a ^ (2 : ℝ)).sum = sqSum C W H π h x := by
  classical
  rw [sqSum_listed hL, List.sum_toFinset _ hnd, Multiset.map_coe, Multiset.sum_coe, List.map_map]
  exact congrArg _ (List.map_congr_left fun g _ => Real.rpow_two _)

end Record

/-! ### The two aggregates -/

/-- **What (P5a) needs of the function `Φ`**: a common factor `c > 0` of the entries keeps the
order of the values, for lists of entries that are not negative whose lengths stand in the
relation `R`.

* `R`: the relation on the lengths
* `Φ`: the function of the lists

The result is a proposition. -/
def ScaleKeeps (R : ℕ → ℕ → Prop) (Φ : List ℝ → ℝ) : Prop :=
  ∀ (L L' : List ℝ) (c : ℝ), 0 < c → R L.length L'.length → (∀ y ∈ L, 0 ≤ y) →
    (∀ y ∈ L', 0 ≤ y) → Φ L < Φ L' → Φ (L.map fun y => c * y) < Φ (L'.map fun y => c * y)

/-- **What (A-P) needs of the function `Φ`**: on the lists of positive entries it is `F` of the sum
of `f` over the logarithms.

* `f`, `F`: the functions of (A-P)
* `Φ`: the function of the lists

The result is a proposition. -/
def IsSumOf (f F : ℝ → ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ L : List ℝ, (∀ y ∈ L, 0 < y) → Φ L = F ((L.map (Real.logb 2)).map f).sum

/-- **The aggregate `∑ (a y^(r/ln 2) + b)`**.

* `a`, `b`, `r`: the constants
* `L`: the list of the entries `y`

The result is the sum. -/
noncomputable def sumAgg (a b r : ℝ) (L : List ℝ) : ℝ :=
  (L.map fun y => a * y ^ (r / Real.log 2) + b).sum

/-- **The aggregate `∏ e^b y^(a/ln 2)`**.

* `a`, `b`: the constants
* `L`: the list of the entries `y`

The result is the product. -/
noncomputable def prodAgg (a b : ℝ) (L : List ℝ) : ℝ :=
  (L.map fun y => Real.exp b * y ^ (a / Real.log 2)).prod

/-- A power of a positive number as an exponential of its logarithm to the base 2.

* `y`: the number (implicit)
* `hy`: `0 < y`
* `r`: the constant

The result is `y ^ (r / ln 2) = e ^ (r * ld y)`. -/
theorem rpow_eq_exp {y : ℝ} (hy : 0 < y) (r : ℝ) :
    y ^ (r / Real.log 2) = Real.exp (r * Real.logb 2 y) := by
  rw [Real.rpow_def_of_pos hy, Real.logb]
  congr 1
  ring

/-- `sumAgg a b r` is the sum of `a e^(r x) + b` over the logarithms.

* `a`, `b`, `r`: the constants

The result is `IsSumOf (fun x => a * e^(r x) + b) id (sumAgg a b r)`. -/
theorem sumAgg_isSumOf (a b r : ℝ) :
    IsSumOf (fun x => a * Real.exp (r * x) + b) id (sumAgg a b r) := by
  intro L hL
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun y hy => by
    show a * y ^ (r / Real.log 2) + b = a * Real.exp (r * Real.logb 2 y) + b
    rw [rpow_eq_exp (hL y hy)])

/-- `prodAgg a b` is the exponential of the sum of `a x + b` over the logarithms.

* `a`, `b`: the constants

The result is `IsSumOf (fun x => a * x + b) exp (prodAgg a b)`. -/
theorem prodAgg_isSumOf (a b : ℝ) :
    IsSumOf (fun x => a * x + b) Real.exp (prodAgg a b) := by
  intro L hL
  rw [Real.exp_list_sum, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun y hy => by
    show Real.exp b * y ^ (a / Real.log 2) = Real.exp (a * Real.logb 2 y + b)
    rw [rpow_eq_exp (hL y hy), Real.exp_add, mul_comm])

/-- The scaling of the entries takes `sumAgg a b r` to `c^ρ Φ + (1 − c^ρ) b N`, with `ρ = r/ln 2`
and `N` the length of the list.

* `a`, `b`, `r`: the constants
* `c`: the factor (implicit)
* `hc`: `0 < c`
* `L`: the list
* `hL`: its entries are not negative

The result is that equality. -/
theorem sumAgg_scale (a b r : ℝ) {c : ℝ} (hc : 0 < c) (L : List ℝ) (hL : ∀ y ∈ L, 0 ≤ y) :
    sumAgg a b r (L.map fun y => c * y) = c ^ (r / Real.log 2) * sumAgg a b r L +
      (1 - c ^ (r / Real.log 2)) * b * L.length := by
  induction L with
  | nil => simp [sumAgg]
  | cons y L ih =>
    have h := ih fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have hy : (c * y) ^ (r / Real.log 2) = c ^ (r / Real.log 2) * y ^ (r / Real.log 2) :=
      Real.mul_rpow hc.le (hL y List.mem_cons_self)
    simp only [sumAgg, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at h ⊢
    rw [h, hy]
    ring

/-- The scaling of the entries takes `prodAgg a b` to `(c^ρ)^N Φ`, with `ρ = a/ln 2` and `N` the
length of the list.

* `a`, `b`: the constants
* `c`: the factor (implicit)
* `hc`: `0 < c`
* `L`: the list
* `hL`: its entries are not negative

The result is that equality. -/
theorem prodAgg_scale (a b : ℝ) {c : ℝ} (hc : 0 < c) (L : List ℝ) (hL : ∀ y ∈ L, 0 ≤ y) :
    prodAgg a b (L.map fun y => c * y) =
      (c ^ (a / Real.log 2)) ^ L.length * prodAgg a b L := by
  induction L with
  | nil => simp [prodAgg]
  | cons y L ih =>
    have h := ih fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have hy : (c * y) ^ (a / Real.log 2) = c ^ (a / Real.log 2) * y ^ (a / Real.log 2) :=
      Real.mul_rpow hc.le (hL y List.mem_cons_self)
    simp only [prodAgg, List.map_cons, List.prod_cons, List.length_cons, pow_succ] at h ⊢
    rw [h, hy]
    ring

/-- `sumAgg a 0 r` keeps the order under a common factor, for lists of all lengths.

* `a`, `r`: the constants

The result is `ScaleKeeps (fun _ _ => True) (sumAgg a 0 r)`. -/
theorem sumAgg_scaleKeeps (a r : ℝ) : ScaleKeeps (fun _ _ => True) (sumAgg a 0 r) := by
  intro L L' c hc _ hL hL' hlt
  rw [sumAgg_scale a 0 r hc L hL, sumAgg_scale a 0 r hc L' hL', mul_zero, zero_mul, zero_mul,
    add_zero, add_zero]
  exact mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hc _)

/-- `sumAgg a b r` keeps the order under a common factor, for lists of equal lengths.

* `a`, `b`, `r`: the constants

The result is `ScaleKeeps (fun i j => i = j) (sumAgg a b r)`. -/
theorem sumAgg_scaleKeeps_eq (a b r : ℝ) : ScaleKeeps (fun i j => i = j) (sumAgg a b r) := by
  intro L L' c hc hlen hL hL' hlt
  rw [sumAgg_scale a b r hc L hL, sumAgg_scale a b r hc L' hL', hlen]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hc _)) le_rfl

/-- `prodAgg a b` keeps the order under a common factor, for lists of equal lengths.

* `a`, `b`: the constants

The result is `ScaleKeeps (fun i j => i = j) (prodAgg a b)`. -/
theorem prodAgg_scaleKeeps_eq (a b : ℝ) : ScaleKeeps (fun i j => i = j) (prodAgg a b) := by
  intro L L' c hc hlen hL hL' hlt
  rw [prodAgg_scale a b hc L hL, prodAgg_scale a b hc L' hL', hlen]
  exact mul_lt_mul_of_pos_left hlt (pow_pos (Real.rpow_pos_of_pos hc _) _)

/-! ### The SemiMarkov domain -/

section SM

variable {C : GACObject ℝ} {R : ℕ → ℕ → Prop} {Φ : List ℝ → ℝ} {f F : ℝ → ℝ}

/-- The individual power `ldIP C` is formula (2) with `λ = 1` and `ζ = 2` on the SemiMarkov domain.

* `C`: the capability object (implicit)

The result is the existence of `λ > 0` and `ζ > 1` with `I = λ ld ∑ C^ζ` on the realised
profiles. -/
theorem sm_ldIP : ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ),
    SMIPAt C (ldIP C) m v → v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum := by
  refine ⟨1, 2, one_pos, one_lt_two, ?_⟩
  rintro m v ⟨σ, h, x, goals, tg, vol, -, -, hL, hnd, -, rfl, rfl⟩
  rw [one_mul]
  exact congrArg (Real.logb 2) (sqSum_profile hL hnd x).symm

/-- The aggregate `aggPP C Φ` meets (P5a) on the SemiMarkov domain, where `Φ` keeps the order under
a common factor.

* `C`: the capability object (implicit)
* `R`: the relation on the numbers of counted humans (implicit)
* `Φ`: the function of the lists (implicit)
* `hΦ`: it keeps the order under a common factor

The result is `SMRel R C (aggPP C Φ)`. -/
theorem sm_aggPP_rel (hΦ : ScaleKeeps R Φ) : SMRel R C (aggPP C Φ) := by
  intro σ x₁ x₂ σ' x₁' x₂' γ hA hA' _ _ _ _ hR h0 _ hs hs' hlt
  have e : ∀ x, σ.ppv (aggPP C Φ) x = Φ (σ.humans.map fun h => sqSum C σ.W σ.H σ.π h x) :=
    fun x => by
      show Φ ((σ.H.relevant x).map _) = _
      rw [hA.1.relevant_eq x]
  have e' : ∀ x, σ'.ppv (aggPP C Φ) x =
      Φ (σ'.humans.map fun h => sqSum C σ'.W σ'.H σ'.π h x) := fun x => by
    show Φ ((σ'.H.relevant x).map _) = _
    rw [hA'.1.relevant_eq x]
  rw [e, e'] at hlt ⊢
  rw [map_scale σ.humans hA.1.listed hs, map_scale σ'.humans hA'.1.listed hs']
  refine hΦ _ _ _ (pow_pos h0 2) (by simpa using hR) ?_ ?_ hlt
  · intro y hy
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hy
    exact sqSum_nonneg h x₂
  · intro y hy
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hy
    exact sqSum_nonneg h x₂'

/-- The aggregate `aggPP C Φ` has the sum form (A-P) over `ldIP C` on the SemiMarkov domain, for a
capability with (C2a).

* `C`: the capability object (implicit)
* `Φ`: the function of the lists (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `h2`: `C` meets (C2a) on the SemiMarkov domain
* `hf`: `f` is continuous
* `hF`: `F` is strictly increasing
* `hΦ`: `Φ` is `F` of the sum of `f` over the logarithms

The result is `SMPPSumForm (ldIP C) (aggPP C Φ) f F`. -/
theorem sm_aggPP_sumForm (h2 : AxiomC2aSM C) (hf : Continuous f) (hF : StrictMono F)
    (hΦ : IsSumOf f F Φ) : SMPPSumForm (ldIP C) (aggPP C Φ) f F := by
  refine ⟨hf, hF.strictMonoOn _, ?_⟩
  rintro m v ⟨σ, x, hA, -, -, hx, rfl, rfl⟩
  show Φ ((σ.H.relevant x).map _) = _
  rw [hA.1.relevant_eq x, hΦ _ ?_, Multiset.map_coe, Multiset.sum_coe]
  · simp only [List.map_map]
    rfl
  · intro y hy
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hy
    obtain ⟨goals, tg, vol, hL⟩ := hA.1.listed h hh
    obtain ⟨g, hg, hpos⟩ := hA.2.2 h hh x hx
    exact sqSum_pos hL hg fun h0 => (h2 σ h g x hA ⟨hh, hg⟩ hx).1 h0 hpos

/-- **The hypotheses of the SemiMarkov claims are satisfiable**, for each function `Φ` with the two
properties: with the capability `levelCEndGAC 1`, the individual power `ldIP` and the aggregate
`aggPP Φ`.

* `R`: the relation on the numbers of counted humans (implicit)
* `Φ`: the function of the lists (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `hf`: `f` is continuous
* `hF`: `F` is strictly increasing
* `hΦ`: `Φ` is `F` of the sum of `f` over the logarithms
* `hR`: `Φ` keeps the order under a common factor

The result is some objects with the power form, formula (2), (A-P) with `f` and `F`, (P5a) for the
relation `R`, and realised profiles closed under common shifts by `δ < 0`. -/
theorem sm_sat (hf : Continuous f) (hF : StrictMono F) (hΦ : IsSumOf f F Φ)
    (hR : ScaleKeeps R Φ) :
    ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ), SMGACPowForm C ∧
      (∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
        v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum) ∧
      SMPPSumForm I P f F ∧ SMRel R C P ∧
      ∀ (m : Multiset ℝ) (v δ : ℝ), SMPPAt I P m v → δ < 0 →
        ∃ w, SMPPAt I P (m.map fun a => a + δ) w := by
  refine ⟨levelCEndGAC 1, ldIP _, aggPP _ Φ, smGACPowForm_levelCEndGAC, sm_ldIP,
    sm_aggPP_sumForm (levelCEndGAC_axiomC2aSM zero_le_one) hf hF hΦ, sm_aggPP_rel hR, ?_⟩
  rintro m v δ ⟨σ, x, -, -, hne, -, hm, -⟩ hδ
  have hm0 : m ≠ 0 := by
    rw [← hm]
    simpa using hne
  obtain ⟨hform, hmem⟩ := smForm_of_pow smGACPowForm_levelCEndGAC
  obtain ⟨lam, ζ, hlam, hζ, hI⟩ := sm_ldIP (C := levelCEndGAC 1)
  obtain ⟨σ', x₁, -, -, -, -, -, -, -, h1⟩ := sm_pair (aggPP (levelCEndGAC 1) Φ) hform hmem hlam
    (zero_lt_one.trans hζ) hI m hm0 δ hδ.le
  exact ⟨_, h1⟩

/-- **The functions `f` that (P5a) with (A-P) and formula (2) leaves on the SemiMarkov domain are
exactly the functions `a e^(r x)`**: the hypotheses of `FindingP5aExpSM`
(`Trial/Power/SemiMarkovReadings.lean`) are met by some objects with the function `f` if and only
if `f` is one of them.

* `f`: the function

The result is that equivalence. -/
theorem sm_exp_iff (f : ℝ → ℝ) :
    (∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (F : ℝ → ℝ), SMGACPowForm C ∧
      (∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
        v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum) ∧
      SMPPSumForm I P f F ∧ AxiomP5aSM C P ∧
      ∀ (m : Multiset ℝ) (v δ : ℝ), SMPPAt I P m v → δ < 0 →
        ∃ w, SMPPAt I P (m.map fun a => a + δ) w) ↔
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x) := by
  constructor
  · rintro ⟨C, I, P, F, hC, hI, hP, h5, -⟩
    exact sm_exp_of_pow hC hI hP h5
  · rintro ⟨a, r, hf⟩
    obtain rfl : f = fun x => a * Real.exp (r * x) + 0 := funext fun x => by rw [hf, add_zero]
    obtain ⟨C, I, P, hC, hI, hP, h5, hcl⟩ := sm_sat (by fun_prop) strictMono_id
      (sumAgg_isSumOf a 0 r) (sumAgg_scaleKeeps a r)
    exact ⟨C, I, P, id, hC, hI, hP, smRel_true.1 h5, hcl⟩

/-- **For (P5a) between situations with equally many counted humans the functions `f` on the
SemiMarkov domain are exactly the affine ones and `a e^(r x) + b`**.

* `f`: the function

The result is that the hypotheses, with (P5a) for equally many counted humans, are met by some
objects with the function `f` if and only if `f` is `a x + b` or `a e^(r x) + b` with `a ≠ 0`
(constants by `r = 0`). -/
theorem sm_affine_or_exp_iff (f : ℝ → ℝ) :
    (∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (F : ℝ → ℝ), SMGACPowForm C ∧
      (∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
        v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum) ∧
      SMPPSumForm I P f F ∧ SMRel (fun i j => i = j) C P ∧
      ∀ (m : Multiset ℝ) (v δ : ℝ), SMPPAt I P m v → δ < 0 →
        ∃ w, SMPPAt I P (m.map fun a => a + δ) w) ↔
    ∃ a b r : ℝ, a ≠ 0 ∧
      ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b) := by
  constructor
  · rintro ⟨C, I, P, F, hC, ⟨lam, ζ, hlam, hζ, hI⟩, hP, h5, -⟩
    obtain ⟨hF, hmem⟩ := smForm_of_pow hC
    exact sm_affine_or_exp hF hmem hlam (zero_lt_one.trans hζ) hI hP h5
  · rintro ⟨a, b, r, -, hf | hf⟩
    · obtain rfl : f = fun x => a * x + b := funext hf
      obtain ⟨C, I, P, h⟩ := sm_sat (by fun_prop) Real.exp_strictMono (prodAgg_isSumOf a b)
        (prodAgg_scaleKeeps_eq a b)
      exact ⟨C, I, P, _, h⟩
    · obtain rfl : f = fun x => a * Real.exp (r * x) + b := funext hf
      obtain ⟨C, I, P, h⟩ := sm_sat (by fun_prop) strictMono_id (sumAgg_isSumOf a b r)
        (sumAgg_scaleKeeps_eq a b r)
      exact ⟨C, I, P, _, h⟩

end SM

end P5aExp

end SafeAgents
