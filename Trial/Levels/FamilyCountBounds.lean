import Trial.Levels.FamilyCountSum

/-!
# Trial: bounds of the count of a family (plan task 6.1)

`FamilyContained.lean` bounds a value from both sides with a function that lies below, or above, one
step of the joined system at every place. There a rank is asked, that is finite play across the
family. For counts, whose weights and payments are not negative, no rank is needed, so links may
lead back:

* `ModelFamily.value_nonneg`: where every row is a sub-probability, well posed is enough: for
  payments and inputs that are not negative the value is nowhere negative.
* `ModelFamily.value_le_of_upper`: **an upper function that is nowhere negative is a certificate.**
  If there is one, the family is well posed, the sum over all sequences is finite, and the value
  lies between 0 and the function.
* `ModelFamily.le_value_of_lower`: where the value is nowhere negative, every lower function lies
  below it, also one that is negative at some places.
* `countFamily_value_le`: **volumes and probabilities in a bracket.** Two families with the same
  terminal states and links, in the second of which every waypoint of the first is a waypoint with a
  term at least as large: if the second has a value that is nowhere negative, then so has the first,
  and it is at most that of the second. For `ζ ≥ 1` a term grows with the probability and falls with
  the volume (`termReal_le_termReal`).
-/

namespace SafeAgents

open Filter Topology

/-! ## Where no row increases a positive function -/

/-- **A well posed system with a constant that is not negative has a solution that is nowhere
negative**, if its weights are not negative and no row increases some positive function, for example
if every row is a sub-probability (the function 1). Without such a function this can fail
(`Loops.isValue_iff`, `FamilyCountLoops.lean`).

* `X`, `K`: the states and the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[Finite X]`: there are finitely many states
* `k`, `hk`: the kernel, with weights that are not negative
* `u`, `hu`, `hle`: a positive function that no row increases
* `hw`: the system is well posed
* `c`, `v`, `hc`, `hv`: a constant that is not negative, and the solution
* `x`: the state

The result is `0 ≤ v x`. -/
theorem nonneg_of_wellPosed {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite X] {k : Kern K X X} (hk : ∀ x, Meas.NonNeg (k x)) {u : X → K} (hu : ∀ x, 0 < u x)
    (hle : ∀ x, Meas.expect (k x) u ≤ u x) (hw : WellPosed K k) {c v : X → K} (hc : ∀ x, 0 ≤ c x)
    (hv : ∀ x, v x = c x + Meas.expect (k x) v) (x : X) : 0 ≤ v x := by
  by_contra hx
  have : Nonempty X := ⟨x⟩
  obtain ⟨p, hp⟩ := Finite.exists_min fun y => v y / u y
  obtain ⟨m, hm⟩ : ∃ m, m = v p / u p := ⟨_, rfl⟩
  have hm0 : m < 0 := hm ▸ lt_of_le_of_lt (hp x) (div_neg_of_neg_of_pos (not_le.1 hx) (hu x))
  have hb : ∀ y, m * u y ≤ v y := fun y => hm ▸ (le_div_iff₀ (hu y)).1 (hp y)
  have hE : ∀ y, m * Meas.expect (k y) u ≤ Meas.expect (k y) v := fun y => by
    rw [← expect_mul_left]
    exact Meas.expect_mono (hk y) fun z _ => hb z
  have key : ∀ y, Passes k p y → v y = m * u y := by
    intro y hy
    induction hy with
    | refl => rw [hm, div_mul_cancel₀ _ (hu p).ne']
    | @tail y z _ hyz ih =>
      refine le_antisymm (not_lt.1 fun hlt => ?_) (hb z)
      have s := expect_lt_expect (hk y) (fun a _ => hb a) hyz hlt
      rw [expect_mul_left] at s
      have t := mul_le_mul_of_nonpos_left (hle y) hm0.le
      linarith [hv y, hc y]
  obtain ⟨y, hy, hlt⟩ := (wellPosed_iff_loses hk hu hle).1 hw p
  linarith [hv y, hc y, hE y, mul_lt_mul_of_neg_left hlt hm0, key y hy]

/-- **Where every row is a sub-probability, well posed is enough**: the value of a finite family is
then nowhere negative, for payments and inputs that are not negative.

* `K`, `ι`, `St`: the scalars, the names of the models and their states (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[Finite ι]`, `[∀ i, Finite (St i)]`: finitely many models with finitely many states
* `F`, `r`, `b`: the family, the rule and the inputs (implicit)
* `hε`, `hk`: the entry laws are probabilities, and every row of every model is a sub-probability
* `hw`: the family is well posed
* `hc`: the payment or the input at every place that is not handed over is not negative
* `p`: the place

The result is `0 ≤ F.value r b p`. -/
theorem ModelFamily.value_nonneg {K ι : Type} {St : ι → Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Finite ι] [∀ i, Finite (St i)] {F : ModelFamily K K ι St}
    {r : PassRule ι St} {b : Place ι St → K} (hε : ∀ i j, (F.link i j).EntryProb)
    (hk : ∀ i x, Meas.IsSubProb ((F.model i).kern x)) (hw : WellPosed K (F.joinKern r))
    (hc : ∀ p, F.handAt r p = none → 0 ≤ F.joinPay r b p) (p : Place ι St) :
    0 ≤ F.value r b p :=
  nonneg_of_wellPosed (fun p => (ModelFamily.joinKern_isSubProb hε hk p).1) (fun _ => one_pos)
    (fun p => by
      rw [← Meas.mass_eq_expect]
      exact (ModelFamily.joinKern_isSubProb hε hk p).2) hw
    (fun p => by
      cases hp : F.handAt r p with
      | none => exact hc p hp
      | some ε => exact (F.joinPay_hand b hp).ge)
    ((F.isValue_iff r b _).1 (ModelFamily.value_isValue hw b)) p

/-! ## Lower functions without a rank -/

section Kernel

variable {X : Type} {k : Kern ℝ X X}

/-- the powers of a kernel take a factor out.

* `X`, `k`: the states and the kernel (implicit)
* `m`, `f`: the factor and the function
* `n`, `x`: the power and the state

The result is `kPow k n (m * f) x = m * kPow k n f x`. -/
theorem kPow_mul_left (m : ℝ) (f : X → ℝ) :
    ∀ n x, kPow k n (fun y => m * f y) x = m * kPow k n f x
  | 0, _ => rfl
  | n + 1, x => by
    have h : kPow k n (fun y => m * f y) = fun y => m * kPow k n f y :=
      funext (kPow_mul_left m f n)
    show Meas.expect (k x) (kPow k n fun y => m * f y) = m * Meas.expect (k x) (kPow k n f)
    rw [h, expect_mul_left]

/-- **A lower function lies below the limit of the sums over the plays**, if a multiple of this
limit lies above it.

* `X`: the states (implicit)
* `k`, `hk`: the kernel, with weights that are not negative
* `c`, `v`, `hv`: the constant and a solution of the system
* `hlim`: the solution is the limit of the sums over the plays of bounded length
* `L`, `hL`: a function that lies below one step of the system
* `m`, `hm`: a factor with `L ≤ m v`
* `x`: the state

The result is `L x ≤ v x`. -/
theorem le_of_lower_of_tendsto (hk : ∀ x, Meas.NonNeg (k x)) {c v L : X → ℝ}
    (hv : ∀ x, v x = c x + Meas.expect (k x) v)
    (hlim : ∀ x, Tendsto (fun n => cutSolve c k 0 n x) atTop (𝓝 (v x)))
    (hL : ∀ x, L x ≤ c x + Meas.expect (k x) L) {m : ℝ} (hm : ∀ x, L x ≤ m * v x) (x : X) :
    L x ≤ v x := by
  have h1 : ∀ n x, L x ≤ rankRec (linStep c k) (fun y => m * v y) n x := by
    intro n
    induction n with
    | zero => exact hm
    | succ n ih =>
      exact fun x => (hL x).trans (add_le_add le_rfl (Meas.expect_mono (hk x) fun y _ => ih y))
  have h2 : ∀ n, cutSolve c k (fun y => m * v y) n x =
      v x - (1 - m) * (v x - cutSolve c k 0 n x) := fun n => by
    have e1 := cutSolve_error c k hv (fun y => m * v y) n x
    have e2 := cutSolve_error c k hv 0 n x
    have e3 : (fun y => v y - m * v y) = fun y => (1 - m) * (v y - (0 : X → ℝ) y) :=
      funext fun y => by rw [Pi.zero_apply]; ring
    rw [e3, kPow_mul_left, ← e2] at e1
    linarith
  have h3 : Tendsto (fun n => cutSolve c k (fun y => m * v y) n x) atTop (𝓝 (v x)) := by
    simp only [h2]
    simpa using ((hlim x).const_sub (v x)).const_mul (1 - m) |>.const_sub (v x)
  exact ge_of_tendsto' h3 fun n => h1 (n + 1) x

end Kernel

/-! ## Families -/

namespace ModelFamily

variable {ι : Type} {St : ι → Type} [Finite ι] [∀ i, Finite (St i)] {F : ModelFamily ℝ ℝ ι St}
  {r : PassRule ι St} {b : Place ι St → ℝ}

/-- **An upper function that is nowhere negative is a certificate for a count**: the family is then
well posed and its value lies between 0 and the function. No rank is asked, and no bound of the
rows.

* `ι`, `St`, `[Finite ι]`, `[∀ i, Finite (St i)]`: finitely many models with finitely many states
* `F`, `r`, `b`: the family, the rule and the inputs (implicit)
* `hε`: every entry law is a probability
* `hk`: the weights of the moves are not negative
* `hη`: there is no circle of hand-overs without a move
* `hc`: the constant is positive at every place that is not handed over
* `U`, `h0`, `hU`: a function that is nowhere negative and lies above one step of the joined system

The result is that the joined system has exactly one solution for all constants, and
`0 ≤ F.value r b p ≤ U p` at every place. -/
theorem value_le_of_upper (hε : ∀ i j, (F.link i j).EntryProb)
    (hk : ∀ i x, Meas.NonNeg ((F.model i).kern x)) (hη : F.HandEnds r)
    (hc : ∀ p, F.handAt r p = none → 0 < F.joinPay r b p) {U : Place ι St → ℝ}
    (h0 : ∀ p, 0 ≤ U p)
    (hU : ∀ p, F.joinPay r b p + Meas.expect (F.joinKern r p) U ≤ U p) :
    WellPosed ℝ (F.joinKern r) ∧ ∀ p, 0 ≤ F.value r b p ∧ F.value r b p ≤ U p := by
  have hn := joinKern_nonNeg (r := r) (fun i j x ε h => (hε i j x ε h).1) hk
  obtain ⟨hw, hv⟩ := (sums_bounded_iff hε hk hη hc).1 fun p =>
    ⟨U p, Set.forall_mem_range.2 fun n => cutSolve_zero_le hn h0 hU n p⟩
  refine ⟨hw, fun p => ⟨hv p, ?_⟩⟩
  rw [value_eq_iSup hε hk hη hc hw hv]
  exact ciSup_le fun n => cutSolve_zero_le hn h0 hU n p

/-- **Every lower function lies below a count**, where the family is well posed and its value
nowhere negative. No rank is asked, and the lower function may be negative.

* `ι`, `St`, `[Finite ι]`, `[∀ i, Finite (St i)]`, `F`, `r`, `b`, `hε`, `hk`, `hη`, `hc`: as in
  `value_le_of_upper`
* `hw`, `h0`: the family is well posed and its value nowhere negative
* `L`, `hL`: a function that lies below one step of the joined system
* `p`: the place

The result is `L p ≤ F.value r b p`. -/
theorem le_value_of_lower (hε : ∀ i j, (F.link i j).EntryProb)
    (hk : ∀ i x, Meas.NonNeg ((F.model i).kern x)) (hη : F.HandEnds r)
    (hc : ∀ p, F.handAt r p = none → 0 < F.joinPay r b p) (hw : WellPosed ℝ (F.joinKern r))
    (h0 : ∀ p, 0 ≤ F.value r b p) {L : Place ι St → ℝ}
    (hL : ∀ p, L p ≤ F.joinPay r b p + Meas.expect (F.joinKern r p) L) (p : Place ι St) :
    L p ≤ F.value r b p := by
  have hn := joinKern_nonNeg (r := r) (fun i j x ε h => (hε i j x ε h).1) hk
  have hc0 : ∀ p, 0 ≤ F.joinPay r b p := fun p => by
    cases hp : F.handAt r p with
    | none => exact (hc p hp).le
    | some ε => exact (F.joinPay_hand b hp).ge
  have hv := value_isValue hw b
  have hpos := value_pos hε hk hη hc hv h0
  obtain ⟨m, hm⟩ := (Set.finite_range fun p => L p / F.value r b p).bddAbove
  refine le_of_lower_of_tendsto hn ((F.isValue_iff r b _).1 hv) (fun q => ?_) hL (m := m)
    (fun q => (div_le_iff₀ (hpos q)).1 (hm ⟨q, rfl⟩)) p
  rw [value_eq_iSup hε hk hη hc hw h0]
  exact tendsto_atTop_ciSup (cutSolve_zero_mono hn hc0 q)
    ((sums_bounded_iff hε hk hη hc).2 ⟨hw, h0⟩ q)

end ModelFamily

/-! ## Counts with volumes and probabilities in a bracket -/

/-- **For `ζ ≥ 1` a term grows with the probability and falls with the volume.**

* `ζ`, `hζ`: the exponent, at least 1
* `w`, `w'`, `hw`, `hww`: two volumes, `0 < w' ≤ w`
* `q`, `q'`, `hq`, `hqq`: two probabilities, `0 ≤ q ≤ q'`

The result is `termReal ζ w q ≤ termReal ζ w' q'`. -/
theorem termReal_le_termReal {ζ w w' q q' : ℝ} (hζ : 1 ≤ ζ) (hw : 0 < w') (hww : w' ≤ w)
    (hq : 0 ≤ q) (hqq : q ≤ q') : termReal ζ w q ≤ termReal ζ w' q' :=
  mul_le_mul (Real.rpow_le_rpow_of_nonpos hw hww (by linarith))
    (Real.rpow_le_rpow hq hqq (by linarith)) (Real.rpow_nonneg hq _) (Real.rpow_nonneg hw.le _)

section Count

variable {D H A Ar ι : Type} {St : ι → Type} {M M' : (i : ι) → WayModel ℝ D H A Ar (St i)}
  {L : (i j : ι) → PartLink ℝ (St i) (St j)} {term : ℝ → ℝ → ℝ} {p₀ p₀' : ι → ℝ}
  {disc disc' : D → ℝ} {h : H}

/-- the row of the count grows with the waypoints and their terms.

* `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `N`, `N'`: two models with the same states (implicit)
* `term`: the term of a waypoint (implicit)
* `c`, `c'`, `disc`, `disc'`, `h`: the yardsticks and discounts of the two, and the human (implicit)
* `x`: the state (implicit)
* `ht`: `x` is terminal in both or in neither
* `hw`: the waypoints of the first are waypoints of the second
* `hle`: their terms in the second are at least as large
* `h0`: the terms of the second are not negative

The result is the inequality of the two rows, state by state. -/
theorem WayModel.countKern_le {X : Type} {N N' : WayModel ℝ D H A Ar X} {c c' : ℝ} {x : X}
    (ht : N.terminal x = N'.terminal x) (hw : N.ways h x ⊆ N'.ways h x)
    (hle : ∀ y ∈ N.ways h x, N.wayTerm term c disc h x y ≤ N'.wayTerm term c' disc' h x y)
    (h0 : ∀ y ∈ N'.ways h x, 0 ≤ N'.wayTerm term c' disc' h x y) :
    N.countKern term c disc h x ≤ N'.countKern term c' disc' h x := by
  unfold WayModel.countKern
  rw [← ht]
  split_ifs
  · exact le_rfl
  · have hp : ∀ y : Option A × X, Meas.NonNeg (Meas.pure (K := ℝ) y.2) :=
      fun y => (Meas.isProb_pure y.2).1
    refine (Finset.sum_le_sum fun y hy a => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hw fun y hy _ a => ?_)
    · exact mul_le_mul_of_nonneg_right (hle y hy) (hp y a)
    · exact mul_nonneg (h0 y hy) (hp y a)

variable [Finite ι] [∀ i, Finite (St i)] {r : PassRule ι St} {b b' : Place ι St → ℝ}

/-- **The count of a family with volumes and probabilities in a bracket**: a family whose waypoints
are among those of a second one, with terms that are at most as large, has at most its count, if the
second has a finite one. Links may lead back.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Finite ι]`, `[∀ i, Finite (St i)]`: finitely many models with
  finitely many states (implicit)
* `M`, `M'`: the models of the two families, with the same states (implicit)
* `L`, `r`: their links and the rule, the same in both (implicit)
* `term`, `p₀`, `p₀'`, `disc`, `disc'`, `h`: the term, the yardsticks, the discounts and the human
* `hε`: every entry law is a probability
* `ht`: the terminal states are the same
* `hw`: the waypoints of the first are waypoints of the second
* `h0`: the terms of the first are not negative
* `hle`: the terms of the first are at most those of the second, for the waypoints of the first
* `h0'`: the terms of the second are not negative
* `hη`: there is no circle of hand-overs without a move
* `b`, `b'`, `hb`, `hbb`: the inputs, positive, those of the first at most those of the second
* `v'`, `hv'`, `hn`: a value of the second family that is nowhere negative

The result is that the first family is well posed and its value lies between 0 and `v'`. -/
theorem countFamily_value_le (hε : ∀ i j, (L i j).EntryProb)
    (ht : ∀ i x, (M i).terminal x = (M' i).terminal x)
    (hw : ∀ i x, (M i).ways h x ⊆ (M' i).ways h x)
    (h0 : ∀ i x, ∀ y ∈ (M i).ways h x, 0 ≤ (M i).wayTerm term (p₀ i) disc h x y)
    (hle : ∀ i x, ∀ y ∈ (M i).ways h x,
      (M i).wayTerm term (p₀ i) disc h x y ≤ (M' i).wayTerm term (p₀' i) disc' h x y)
    (h0' : ∀ i x, ∀ y ∈ (M' i).ways h x, 0 ≤ (M' i).wayTerm term (p₀' i) disc' h x y)
    (hη : (countFamily M L term p₀ disc h).HandEnds r) (hb : ∀ p, 0 < b p)
    (hbb : ∀ p, b p ≤ b' p) {v' : Place ι St → ℝ}
    (hv' : (countFamily M' L term p₀' disc' h).IsValue r b' v') (hn : ∀ p, 0 ≤ v' p) :
    WellPosed ℝ ((countFamily M L term p₀ disc h).joinKern r) ∧
      ∀ p, 0 ≤ (countFamily M L term p₀ disc h).value r b p ∧
        (countFamily M L term p₀ disc h).value r b p ≤ v' p := by
  set F := countFamily M L term p₀ disc h with hF
  set F' := countFamily M' L term p₀' disc' h with hF'
  have hh : ∀ p, F.handAt r p = F'.handAt r p := fun _ => rfl
  refine ModelFamily.value_le_of_upper hε (fun i => WayModel.countKern_nonNeg (h0 i)) hη
    (fun p hp => ?_) hn fun p => ?_
  · cases hx : (F.model p.1).exit p.2 with
    | true => rw [F.joinPay_stop b hp hx]; exact hb p
    | false => rw [F.joinPay_move b hp hx]; exact zero_lt_one
  · rw [(F'.isValue_iff r b' v').1 hv' p]
    cases hp : F.handAt r p with
    | some ε =>
      rw [F.joinPay_hand b hp, F.joinKern_hand hp, F'.joinPay_hand b' ((hh p).symm.trans hp),
        F'.joinKern_hand ((hh p).symm.trans hp)]
    | none =>
      have hp' : F'.handAt r p = none := (hh p).symm.trans hp
      cases hx : (F.model p.1).exit p.2 with
      | true =>
        have hx' : (F'.model p.1).exit p.2 = true := (ht p.1 p.2).symm.trans hx
        rw [F.joinPay_stop b hp hx, F.joinKern_stop hp hx, F'.joinPay_stop b' hp' hx',
          F'.joinKern_stop hp' hx']
        exact add_le_add (hbb p) le_rfl
      | false =>
        have hx' : (F'.model p.1).exit p.2 = false := (ht p.1 p.2).symm.trans hx
        rw [F.joinPay_move b hp hx, F.joinKern_move hp hx, F'.joinPay_move b' hp' hx',
          F'.joinKern_move hp' hx', Meas.expect_map, Meas.expect_map]
        exact add_le_add le_rfl (Meas.expect_mono_measure (WayModel.countKern_le (ht p.1 p.2)
          (hw p.1 p.2) (hle p.1 p.2) (h0' p.1 p.2)) fun x => hn _)

end Count

end SafeAgents
