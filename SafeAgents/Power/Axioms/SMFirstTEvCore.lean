import SafeAgents.Power.Axioms.FirstTSCCore
import SafeAgents.Power.Axioms.SMLevelsT

/-!
# The first theorem of the level T per event: the analytic core

Step Y9 of `notes/phase-a-g-semimarkov.md`, Section 6 (the note's Section 3.5): the analytic part
of the proof of the claims `SMFirstTheoremTEvSC` and `SMFirstTheoremTEv`
(`Trial/Power/SMLevels.lean`), on a function `Φ` of the lists of event pairs (value, duration).
The lists are those that plays can give (`EvValid`): not empty, durations not negative, and the
last pair of duration 1 (the terminal state counts one unit, `eventPairs`). The hypotheses
(`FirstTEvHyp`) are the per-event readings (T0-w), the merge, (T2-w), (T3-w), (T5-w), (T6-w) on
these lists, and the shift law that (T8-S) gives with static components of the values `c₀ ld j`:
`Φ (ps + c₀ ld j) = Φ ps + Φ [(c₀ ld j, 1)]` for `j ≥ 1`.

* **Unit durations** (`firstTEv_unit`): on the lists with durations 1 the hypotheses are those of
  the Round core (`FirstTSCHyp`, with every list realised and `c = c₀`), so `firstTSC_core` gives
  `Φ = s · firstTCE γ η` there.
* **The pair map** `Θ_d(z, y) = Φ [(z, d), (y, 1)] / s` (`evΘ`) carries all of `Φ`: by (T5-w),
  `Φ ((z, d) :: ps) = s Θ_d(z, Φ ps / s)` (`FirstTEvUnit.cons`). It is translation-equivariant
  for every real shift (`FirstTEvUnit.Θ_shift`: periodic under `c₀ ld j`, continuous, and the
  values `c₀ (ld k − ld N)` are dense). In the weights `w = 2^(−η v)` it is the map `K_d(a, m)`
  (`evK`): homogeneous, `K_0(a, m) = m` ((T0-w)), `K_(d+d') = K_d ∘ K_(d')` (the merge),
  `K_1(a, m) = a + γ m` (unit durations).
* **The half step** (`evAffine_of_comp`): a homogeneous map whose square is affine, with (T3-w)
  between a list `(x, h) (y, h) (z, 1)` and a list `(u, 2h) (z, 1)`, is affine; so
  `K_h(a, m) = [h] a + γ^h m` at `h = 2^(−i)` (`FirstTEvUnit.K_dyadic`), at the multiples of
  `2^(−i)` (`FirstTEvUnit.K_dyadicMul`), and by the continuity in the durations at every `d ≥ 0`
  (`FirstTEvUnit.K_eq`).
* **The form** (`firstTEv_core`): `Φ ps = s · (−ld W(ps) / η)` with
  `W(ps) = evDiscSum γ` of the pairs `(2^(−η P_k), d_k)`, for `s > 0`, `γ ∈ (0, 1)`, `η ≠ 0`;
  the third form (`η > 0`) under the reading of (T4a) (`firstTEv_core_T4a`).

**Status**: every result is proved in Lean, under the named hypothesis Q1 for sequences (through
`firstTSC_core`), taken as an argument.
-/

namespace SafeAgents
open Set Filter Topology

/-! ### The lists of event pairs of plays -/

/-- **a list of event pairs that a play can give**: not empty, with durations that are not
negative and a last pair of duration 1.

* `ps`: the list of pairs (value, duration)

The result is the proposition that `ps = qs ++ [(y, 1)]` with the durations of `qs` not
negative. -/
def EvValid (ps : List (ℝ × ℝ)) : Prop :=
  ∃ qs : List (ℝ × ℝ), ∃ y : ℝ, ps = qs ++ [(y, 1)] ∧ ∀ p ∈ qs, 0 ≤ p.2

/-- **One pair of duration 1 is a list of a play.**

* `y`: the value

The result is `EvValid [(y, 1)]`. -/
theorem evValid_single (y : ℝ) : EvValid [(y, 1)] := ⟨[], y, rfl, by simp⟩

/-- **A pair of a duration that is not negative before a list of a play.**

* `z`, `d`: the value and the duration of the first pair (implicit)
* `ps`: the later pairs (implicit)
* `hd`: `0 ≤ d`
* `h`: `EvValid ps`

The result is `EvValid ((z, d) :: ps)`. -/
theorem evValid_cons {z d : ℝ} {ps : List (ℝ × ℝ)} (hd : 0 ≤ d) (h : EvValid ps) :
    EvValid ((z, d) :: ps) := by
  obtain ⟨qs, y, rfl, hq⟩ := h
  exact ⟨(z, d) :: qs, y, rfl, fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hd
    · exact hq p hp⟩

/-- **The lists of a play are not empty.**

* `ps`: the list (implicit)
* `h`: `EvValid ps`

The result is `ps ≠ []`. -/
theorem EvValid.ne_nil {ps : List (ℝ × ℝ)} (h : EvValid ps) : ps ≠ [] := by
  obtain ⟨qs, y, rfl, -⟩ := h
  simp

/-- **The first pair of a list of a play**: either it is the only pair, of duration 1, or its
duration is not negative and the rest is a list of a play.

* `z`, `d`: the value and the duration of the first pair (implicit)
* `ps`: the later pairs (implicit)
* `h`: `EvValid ((z, d) :: ps)`

The result is `ps = [] ∧ d = 1` or `0 ≤ d ∧ EvValid ps`. -/
theorem EvValid.cases {z d : ℝ} {ps : List (ℝ × ℝ)} (h : EvValid ((z, d) :: ps)) :
    (ps = [] ∧ d = 1) ∨ (0 ≤ d ∧ EvValid ps) := by
  obtain ⟨qs, y, e, hq⟩ := h
  rcases qs with _ | ⟨q, qs⟩
  · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at e
    exact Or.inl ⟨e.2, e.1.2⟩
  · simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Or.inr ⟨hq _ (List.mem_cons_self ..), qs, y, rfl,
      fun p hp => hq p (List.mem_cons_of_mem _ hp)⟩

/-- **A list of a play with every value shifted by `c` is a list of a play.**

* `ps`: the list (implicit)
* `h`: `EvValid ps`
* `c`: the shift

The result is `EvValid (ps.map fun p => (p.1 + c, p.2))`. -/
theorem EvValid.shift {ps : List (ℝ × ℝ)} (h : EvValid ps) (c : ℝ) :
    EvValid (ps.map fun p => (p.1 + c, p.2)) := by
  obtain ⟨qs, y, rfl, hq⟩ := h
  refine ⟨qs.map fun p => (p.1 + c, p.2), y + c, by simp, fun p hp => ?_⟩
  obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
  exact hq q hq'

/-- **A list of values that is not empty, with durations 1, is a list of a play.**

* `xs`: the values (implicit)
* `h`: `xs ≠ []`

The result is `EvValid (xs.map fun x => (x, 1))`. -/
theorem evValid_unit {xs : List ℝ} (h : xs ≠ []) : EvValid (xs.map fun x => (x, 1)) := by
  obtain ⟨ys, y, rfl⟩ : ∃ ys y, xs = ys ++ [y] :=
    ⟨xs.dropLast, xs.getLast h, (List.dropLast_append_getLast h).symm⟩
  exact ⟨ys.map fun x => (x, 1), y, by simp, fun p hp => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    exact zero_le_one⟩

/-- **The total duration of a list with durations 1 is its length.**

* `xs`: the values

The result is `((xs.map fun x => (x, 1)).map Prod.snd).sum = xs.length`. -/
theorem evUnit_sum (xs : List ℝ) :
    ((xs.map fun x => ((x, 1) : ℝ × ℝ)).map Prod.snd).sum = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

/-! ### The hypotheses of the core -/

/-- **The hypotheses of the core per event**: what the per-event readings give a function `Φ` of
the lists of event pairs when every list of a play is realised (`EvValid`): the shift law of
(T8-S) with the static components, whose values are `c₀ ld j`, (T0-w), the merge, (T2-w) with
the continuity, (T3-w), (T5-w) and (T6-w).

* `Φ`: the function of the lists of pairs
* `c₀`: the coefficient of the values `c₀ ld j` of the static components

The result is the proposition that the fields below hold. -/
structure FirstTEvHyp (Φ : List (ℝ × ℝ) → ℝ) (c₀ : ℝ) : Prop where
  /-- `0 < c₀`. -/
  hc : 0 < c₀
  /-- A shift of every value by `c₀ ld j` adds `Φ [(c₀ ld j, 1)]` ((T8-S) with a static
  component). -/
  shift : ∀ (ps : List (ℝ × ℝ)) (j : ℕ), EvValid ps → 1 ≤ j →
    Φ (ps.map fun p => (p.1 + c₀ * Real.logb 2 j, p.2)) = Φ ps + Φ [(c₀ * Real.logb 2 j, 1)]
  /-- A pair of duration 0 counts nothing ((T0-w)). -/
  zero : ∀ (a b : List (ℝ × ℝ)) (x : ℝ), EvValid (a ++ (x, 0) :: b) → EvValid (a ++ b) →
    Φ (a ++ (x, 0) :: b) = Φ (a ++ b)
  /-- Two consecutive pairs with one value merge (the merge). -/
  merge : ∀ (a b : List (ℝ × ℝ)) (x d d' : ℝ), 0 ≤ d → 0 ≤ d' →
    EvValid (a ++ (x, d) :: (x, d') :: b) → EvValid (a ++ (x, d + d') :: b) →
    Φ (a ++ (x, d) :: (x, d') :: b) = Φ (a ++ (x, d + d') :: b)
  /-- Strictly increasing in the value of a pair of positive duration ((T2-w)). -/
  mono : ∀ (a b : List (ℝ × ℝ)) (x y d : ℝ), 0 < d → EvValid (a ++ (x, d) :: b) →
    EvValid (a ++ (y, d) :: b) → x < y → Φ (a ++ (x, d) :: b) < Φ (a ++ (y, d) :: b)
  /-- Continuous in the values and the durations ((T2-w)). -/
  cont : ∀ ps, EvValid ps → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ qs, EvValid qs →
    NearList δ (ps.map Prod.fst) (qs.map Prod.fst) →
    NearList δ (ps.map Prod.snd) (qs.map Prod.snd) → |Φ qs - Φ ps| < ε
  /-- A common pair after the same total duration does not change the order ((T3-w)). -/
  indep : ∀ (a b a' b' : List (ℝ × ℝ)) (z z' d : ℝ),
    (a.map Prod.snd).sum = (a'.map Prod.snd).sum →
    EvValid (a ++ (z, d) :: b) → EvValid (a' ++ (z, d) :: b') →
    EvValid (a ++ (z', d) :: b) → EvValid (a' ++ (z', d) :: b') →
    (Φ (a ++ (z, d) :: b) < Φ (a' ++ (z, d) :: b') ↔
      Φ (a ++ (z', d) :: b) < Φ (a' ++ (z', d) :: b'))
  /-- A common first pair keeps the order, both ways ((T5-w)). -/
  pre : ∀ (ps qs : List (ℝ × ℝ)) (z d : ℝ), EvValid ps → EvValid qs →
    EvValid ((z, d) :: ps) → EvValid ((z, d) :: qs) →
    (Φ ps < Φ qs ↔ Φ ((z, d) :: ps) < Φ ((z, d) :: qs))
  /-- Of two first pairs of one positive duration, the larger value later is better ((T6-w)). -/
  impat : ∀ (zs : List (ℝ × ℝ)) (x y d : ℝ), x < y → 0 < d →
    EvValid ((x, d) :: (y, d) :: zs) → EvValid ((y, d) :: (x, d) :: zs) →
    Φ ((x, d) :: (y, d) :: zs) < Φ ((y, d) :: (x, d) :: zs)

/-! ### Step 1: unit durations -/

section Unit

variable {Φ : List (ℝ × ℝ) → ℝ} {c₀ : ℝ}

/-- **`Φ [(0, 1)] = 0`**, from the shift by `c₀ ld 1 = 0`.

* `Φ`, `c₀`: the function of the lists of pairs and the coefficient (implicit)
* `H`: the hypotheses of the core

The result is `Φ [(0, 1)] = 0`. -/
theorem FirstTEvHyp.zero_single (H : FirstTEvHyp Φ c₀) : Φ [(0, 1)] = 0 := by
  have h := H.shift [(0, 1)] 1 (evValid_single 0) le_rfl
  simp only [List.map_cons, List.map_nil, Nat.cast_one, Real.logb_one, mul_zero,
    add_zero] at h
  linarith

/-- **On the lists with durations 1 the hypotheses of the Round core hold**, with every list
that is not empty realised and the coefficients `κ = 1` and `c = c₀`.

* `Φ`, `c₀`: the function of the lists of pairs and the coefficient (implicit)
* `H`: the hypotheses of the core

The result is `FirstTSCHyp` of `xs ↦ Φ (xs.map (·, 1))` on the lists that are not empty. -/
theorem firstTEv_unitHyp (H : FirstTEvHyp Φ c₀) :
    FirstTSCHyp (fun xs => Φ (xs.map fun x => (x, 1))) (fun xs => xs ≠ []) 1 c₀ := by
  have hm : ∀ (a b : List ℝ) (x : ℝ), (a ++ x :: b).map (fun x => ((x, 1) : ℝ × ℝ)) =
      a.map (fun x => (x, 1)) ++ (x, 1) :: b.map (fun x => (x, 1)) := by simp
  have hv : ∀ (a b : List ℝ) (x : ℝ),
      EvValid (a.map (fun x => (x, 1)) ++ (x, 1) :: b.map (fun x => (x, 1))) :=
    fun a b x => hm a b x ▸ evValid_unit (by simp)
  have hsh : ∀ (xs : List ℝ) (j : ℕ), xs ≠ [] → 1 ≤ j →
      Φ ((xs.map (· + c₀ * Real.logb 2 j)).map fun x => (x, 1)) - Φ (xs.map fun x => (x, 1)) =
        Φ [(c₀ * Real.logb 2 j, 1)] := by
    intro xs j hxs hj
    have e : (xs.map (· + c₀ * Real.logb 2 j)).map (fun x => ((x, 1) : ℝ × ℝ)) =
        (xs.map fun x => (x, 1)).map fun p => (p.1 + c₀ * Real.logb 2 j, p.2) := by simp
    rw [e, H.shift _ j (evValid_unit hxs) hj]
    ring
  refine ⟨one_pos, H.hc, fun _ _ _ _ _ _ => by simp, ?_, fun _ h => h, fun _ _ _ h => h,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N k k' j ys ys' _ _ _ hj _ _
    rw [hsh _ _ (by simp) hj, hsh _ _ (by simp) hj]
  · intro a b x y _ _ hxy
    simp only [hm]
    exact H.mono _ _ x y 1 one_pos (hv a b x) (hv a b y) hxy
  · intro xs hxs ε hε
    obtain ⟨δ, hδ, hδ'⟩ := H.cont _ (evValid_unit hxs) ε hε
    refine ⟨δ, hδ, fun ys hys hn => hδ' _ (evValid_unit hys) ?_ ?_⟩
    · simpa [List.map_map, Function.comp_def] using hn
    · simp only [List.map_map, Function.comp_def]
      exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
        (hn.imp fun _ _ _ => by simpa using hδ))
  · intro a b a' b' z z' hl _ _ _ _
    simp only [hm]
    refine H.indep _ _ _ _ z z' 1 ?_ (hv _ _ _) (hv _ _ _) (hv _ _ _) (hv _ _ _)
    rw [evUnit_sum, evUnit_sum, hl]
  · intro xs ys z hxs hys _ _
    exact H.pre _ _ z 1 (evValid_unit hxs) (evValid_unit hys)
      (evValid_unit (xs := z :: xs) (by simp)) (evValid_unit (xs := z :: ys) (by simp))
  · intro zs x y hxy _ _
    exact H.impat _ x y 1 hxy one_pos (evValid_unit (xs := x :: y :: zs) (by simp))
      (evValid_unit (xs := y :: x :: zs) (by simp))
  · simpa using H.zero_single

/-- **The Round forms on unit durations**: under the hypotheses of the core and Q1, `Φ` on the
lists with durations 1 is `s · firstTCE γ η` with `s > 0`, `γ ∈ (0, 1)`, `η ≠ 0`
(`firstTSC_core`).

* `Φ`, `c₀`: the function of the lists of pairs and the coefficient (implicit)
* `H`: the hypotheses of the core
* `hQ1`: the named hypothesis Q1 for sequences

The result is the existence of `s`, `γ`, `η` with those bounds and
`Φ (xs.map (·, 1)) = s · firstTCE γ η xs` for every list `xs ≠ []`. -/
theorem firstTEv_unit (H : FirstTEvHyp Φ c₀) (hQ1 : QuasiArithRepSeq) :
    ∃ s γ η : ℝ, 0 < s ∧ 0 < γ ∧ γ < 1 ∧ η ≠ 0 ∧
      ∀ xs : List ℝ, xs ≠ [] → Φ (xs.map fun x => (x, 1)) = s * firstTCE γ η xs :=
  firstTSC_core (firstTEv_unitHyp H) hQ1

end Unit

/-! ### The half step: a homogeneous map with an affine square -/

/-- **A homogeneous map whose square is affine, with (T3-w) against an affine map, is affine.**
The map `K_h(a, m)` of a half step: positive, homogeneous of degree 1, strictly increasing in
each argument, with `K_h(a, K_h(a, m)) = α a + β m` (two half steps merge into one step), and with
the order of `K_h(a, K_h(b, m))` against `α c + β m` not depending on `m` ((T3-w) between the
lists `(x, h) (y, h) (z, 1)` and `(u, 2h) (z, 1)`). Then `K_h(a, K_h(b, m)) − β m` does not depend
on `m` (it is at least `α min(a, b) > 0`, so a value `α c` would separate two values), and with
`φ = K_h(1, ·)` the identity `φ(w φ(u) / φ(1)) = φ(w) + (w / φ(1)) β (u − 1)` read at
`w = φ(u₁) / φ(1)` two ways makes `φ` affine.

* `Kh`: the map of the half step (implicit)
* `α`, `β`: the coefficients of the square (implicit)
* `hα`: `0 < α`
* `hβ`: `0 < β`
* `hpos`: `Kh` is positive on positive arguments
* `hhom`: `Kh (l a) (l m) = l Kh a m` for `l > 0`
* `hsq`: `Kh a (Kh a m) = α a + β m`
* `hmonoM`: `Kh` is strictly increasing in its second argument
* `hmonoA`: `Kh` is strictly increasing in its first argument
* `hT3`: the order against `α c + β m` does not depend on `m`

The result is `Kh a m = α / (1 + √β) a + √β m` for all `a, m > 0`. -/
theorem evAffine_of_comp {Kh : ℝ → ℝ → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hpos : ∀ a m, 0 < a → 0 < m → 0 < Kh a m)
    (hhom : ∀ l a m, 0 < l → 0 < a → 0 < m → Kh (l * a) (l * m) = l * Kh a m)
    (hsq : ∀ a m, 0 < a → 0 < m → Kh a (Kh a m) = α * a + β * m)
    (hmonoM : ∀ a m m', 0 < a → 0 < m → m < m' → Kh a m < Kh a m')
    (hmonoA : ∀ a a' m, 0 < a → a < a' → 0 < m → Kh a m < Kh a' m)
    (hT3 : ∀ a b c m m', 0 < a → 0 < b → 0 < c → 0 < m → 0 < m' →
      Kh a (Kh b m) < α * c + β * m → Kh a (Kh b m') < α * c + β * m') :
    ∀ a m, 0 < a → 0 < m → Kh a m = α / (1 + √β) * a + √β * m := by
  -- weak monotonicity
  have hleM : ∀ a m m', 0 < a → 0 < m → m ≤ m' → Kh a m ≤ Kh a m' := fun a m m' ha hm h =>
    (lt_or_eq_of_le h).elim (fun h => (hmonoM a m m' ha hm h).le) (fun h => h ▸ le_rfl)
  have hleA : ∀ a a' m, 0 < a → a ≤ a' → 0 < m → Kh a m ≤ Kh a' m := fun a a' m ha h hm =>
    (lt_or_eq_of_le h).elim (fun h => (hmonoA a a' m ha h hm).le) (fun h => h ▸ le_rfl)
  -- the bound `α min(a, b) + β m ≤ K(a, K(b, m))`
  have hbound : ∀ a b m, 0 < a → 0 < b → 0 < m → α * min a b + β * m ≤ Kh a (Kh b m) := by
    intro a b m ha hb hm
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, ← hsq a m ha hm]
      exact hleM a _ _ ha (hpos a m ha hm) (hleA a b m ha hab hm)
    · rw [min_eq_right hab, ← hsq b m hb hm]
      exact hleA b a _ hb hab (hpos b m hb hm)
  -- `K(a, K(b, m)) − β m` does not depend on `m`
  have hconst : ∀ a b m m', 0 < a → 0 < b → 0 < m → 0 < m' →
      Kh a (Kh b m) - β * m = Kh a (Kh b m') - β * m' := by
    have key : ∀ a b m m', 0 < a → 0 < b → 0 < m → 0 < m' →
        ¬ (Kh a (Kh b m) - β * m < Kh a (Kh b m') - β * m') := by
      intro a b m m' ha hb hm hm' hlt
      have h1 := hbound a b m ha hb hm
      have h2 := hbound a b m' ha hb hm'
      have hmin : 0 < min a b := lt_min ha hb
      set F₁ := Kh a (Kh b m) - β * m
      set F₂ := Kh a (Kh b m') - β * m'
      have hc : 0 < (F₁ + F₂) / (2 * α) := by
        apply div_pos _ (by positivity)
        nlinarith [mul_pos hα hmin]
      have hαc : α * ((F₁ + F₂) / (2 * α)) = (F₁ + F₂) / 2 := by field_simp
      have := hT3 a b _ m m' ha hb hc hm hm' (by rw [hαc]; linarith)
      rw [hαc] at this
      linarith
    intro a b m m' ha hb hm hm'
    exact le_antisymm (not_lt.1 (key a b m' m ha hb hm' hm)) (not_lt.1 (key a b m m' ha hb hm hm'))
  -- the map `φ = K(1, ·)`
  set φ : ℝ → ℝ := fun u => Kh 1 u with hφ
  have hv₀ : 0 < φ 1 := hpos 1 1 one_pos one_pos
  have hb : ∀ b u, 0 < b → 0 < u → Kh b (b * u) = b * φ u := by
    intro b u hb hu
    simpa using hhom b 1 u hb one_pos hu
  -- the identity `φ(w φ(u) / φ(1)) = φ(w) + (w / φ(1)) β (u − 1)`
  have hf : ∀ w u, 0 < w → 0 < u → φ (w * (φ u / φ 1)) = φ w + w / φ 1 * β * (u - 1) := by
    intro w u hw hu
    have hbw : 0 < w / φ 1 := div_pos hw hv₀
    have e := hconst 1 (w / φ 1) (w / φ 1 * u) (w / φ 1 * 1) one_pos hbw (mul_pos hbw hu)
      (by simpa using hbw)
    rw [hb _ _ hbw hu, hb _ _ hbw one_pos] at e
    have e1 : w / φ 1 * φ u = w * (φ u / φ 1) := by ring
    have e2 : w / φ 1 * φ 1 = w := by field_simp
    simp only [hφ] at e e1 e2 ⊢
    rw [e1, e2] at e
    linarith
  have hc : 0 < β / φ 1 := div_pos hβ hv₀
  have hf' : ∀ w u, 0 < w → 0 < u →
      φ (w * (φ u / φ 1)) = φ w + w * (β / φ 1) * (u - 1) := by
    intro w u hw hu
    rw [hf w u hw hu]
    ring
  -- read at `w = φ(u₁) / φ(1)` two ways
  have hsym : ∀ u₁ u₂, 0 < u₁ → 0 < u₂ →
      (u₁ - 1) + φ u₁ / φ 1 * (u₂ - 1) = (u₂ - 1) + φ u₂ / φ 1 * (u₁ - 1) := by
    intro u₁ u₂ h₁ h₂
    have hp₁ : 0 < φ u₁ / φ 1 := div_pos (hpos 1 u₁ one_pos h₁) hv₀
    have hp₂ : 0 < φ u₂ / φ 1 := div_pos (hpos 1 u₂ one_pos h₂) hv₀
    have a₁ := hf' (φ u₁ / φ 1) u₂ hp₁ h₂
    have a₂ := hf' (φ u₂ / φ 1) u₁ hp₂ h₁
    have b₁ := hf' 1 u₁ one_pos h₁
    have b₂ := hf' 1 u₂ one_pos h₂
    rw [one_mul] at b₁ b₂
    have e : φ u₂ / φ 1 * (φ u₁ / φ 1) = φ u₁ / φ 1 * (φ u₂ / φ 1) := mul_comm _ _
    rw [e, a₁, b₁, b₂] at a₂
    have : β / φ 1 * ((u₁ - 1) + φ u₁ / φ 1 * (u₂ - 1)) =
        β / φ 1 * ((u₂ - 1) + φ u₂ / φ 1 * (u₁ - 1)) := by linear_combination a₂
    exact mul_left_cancel₀ hc.ne' this
  -- `φ` is affine
  have haff : ∀ u, 0 < u → φ u = (2 * φ 1 - φ 2) + (φ 2 - φ 1) * u := by
    intro u hu
    have h := hsym u 2 hu two_pos
    have eu : φ 1 * (φ u / φ 1) = φ u := mul_div_cancel₀ _ hv₀.ne'
    have e2 : φ 1 * (φ 2 / φ 1) = φ 2 := mul_div_cancel₀ _ hv₀.ne'
    linear_combination φ 1 * h - eu - (1 - u) * e2
  have hq : 0 < φ 2 - φ 1 := sub_pos.2 (hmonoM 1 1 2 one_pos one_pos one_lt_two)
  have hK : ∀ a m, 0 < a → 0 < m → Kh a m = (2 * φ 1 - φ 2) * a + (φ 2 - φ 1) * m := by
    intro a m ha hm
    have h := hb a (m / a) ha (div_pos hm ha)
    rw [mul_div_cancel₀ m ha.ne'] at h
    rw [h, haff _ (div_pos hm ha)]
    have : a * (m / a) = m := mul_div_cancel₀ m ha.ne'
    linear_combination (φ 2 - φ 1) * this
  -- the coefficients from the square
  have k1 : Kh 1 1 = (2 * φ 1 - φ 2) + (φ 2 - φ 1) := by rw [hK 1 1 one_pos one_pos]; ring
  have k2 : Kh 1 2 = (2 * φ 1 - φ 2) + 2 * (φ 2 - φ 1) := by rw [hK 1 2 one_pos two_pos]; ring
  have pos1 : 0 < (2 * φ 1 - φ 2) + (φ 2 - φ 1) := k1 ▸ hpos 1 1 one_pos one_pos
  have pos2 : 0 < (2 * φ 1 - φ 2) + 2 * (φ 2 - φ 1) := k2 ▸ hpos 1 2 one_pos two_pos
  have s1 := hsq 1 1 one_pos one_pos
  rw [k1, hK 1 _ one_pos pos1] at s1
  have s2 := hsq 1 2 one_pos two_pos
  rw [k2, hK 1 _ one_pos pos2] at s2
  have hqβ : (φ 2 - φ 1) ^ 2 = β := by linear_combination s2 - s1
  have hpα : (2 * φ 1 - φ 2) * (1 + (φ 2 - φ 1)) = α := by linear_combination s1 - hqβ
  have hsq' : √β = φ 2 - φ 1 := by rw [← hqβ]; exact Real.sqrt_sq hq.le
  intro a m ha hm
  have h1q : (0 : ℝ) < 1 + (φ 2 - φ 1) := by linarith
  rw [hK a m ha hm, hsq', ← hpα, mul_div_cancel_right₀ _ h1q.ne']

/-! ### The pair map and the weights -/

/-- **The hypotheses of the core with the Round forms on unit durations**: the hypotheses of the
core and the conclusion of `firstTEv_unit` for given `s`, `γ`, `η`.

* `Φ`: the function of the lists of pairs
* `c₀`: the coefficient of the static components
* `s`, `γ`, `η`: the scale, the discount factor and the rate

The result is the proposition that the fields below hold. -/
structure FirstTEvUnit (Φ : List (ℝ × ℝ) → ℝ) (c₀ s γ η : ℝ) : Prop where
  /-- The hypotheses of the core. -/
  hyp : FirstTEvHyp Φ c₀
  /-- `0 < s`. -/
  hs : 0 < s
  /-- `0 < γ`. -/
  hγ0 : 0 < γ
  /-- `γ < 1`. -/
  hγ1 : γ < 1
  /-- `η ≠ 0`. -/
  hη : η ≠ 0
  /-- The Round form on the lists with durations 1. -/
  unit : ∀ xs : List ℝ, xs ≠ [] → Φ (xs.map fun x => (x, 1)) = s * firstTCE γ η xs

/-- **the pair map** `Θ_d(z, y) = Φ [(z, d), (y, 1)] / s`.

* `Φ`: the function of the lists of pairs
* `s`: the scale
* `d`: the duration of the first pair
* `z`: the value of the first pair
* `y`: the value of the last pair

The result is that real number. -/
noncomputable def evΘ (Φ : List (ℝ × ℝ) → ℝ) (s d z y : ℝ) : ℝ := Φ [(z, d), (y, 1)] / s

/-- **the value of a weight**: `g(w) = −ld w / η`, the inverse of `v ↦ 2^(−η v)`.

* `η`: the rate
* `w`: the weight

The result is that real number. -/
noncomputable def evG (η w : ℝ) : ℝ := -Real.logb 2 w / η

/-- **the pair map in the weights** `K_d(a, m) = 2^(−η Θ_d(g a, g m))`.

* `Φ`: the function of the lists of pairs
* `s`: the scale
* `η`: the rate
* `d`: the duration of the first pair
* `a`: the weight of the first value
* `m`: the weight of the last value

The result is that real number. -/
noncomputable def evK (Φ : List (ℝ × ℝ) → ℝ) (s η d a m : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(η * evΘ Φ s d (evG η a) (evG η m)))

/-- **the weight of a duration** `[d] = (1 − γ^d) / (1 − γ)`.

* `γ`: the discount factor
* `d`: the duration

The result is that real number. -/
noncomputable def evBr (γ d : ℝ) : ℝ := (1 - γ ^ d) / (1 - γ)

/-- **`2^(−η g(w)) = w`** for `w > 0`, `η ≠ 0`.

* `η`: the rate (implicit)
* `w`: the weight (implicit)
* `hη`: `η ≠ 0`
* `hw`: `0 < w`

The result is `(2 : ℝ) ^ (-(η * evG η w)) = w`. -/
theorem evG_inv {η w : ℝ} (hη : η ≠ 0) (hw : 0 < w) : (2 : ℝ) ^ (-(η * evG η w)) = w := by
  have : -(η * evG η w) = Real.logb 2 w := by unfold evG; field_simp
  rw [this, Real.rpow_logb two_pos (by norm_num) hw]

/-- **`g(2^(−η x)) = x`** for `η ≠ 0`.

* `η`: the rate (implicit)
* `hη`: `η ≠ 0`
* `x`: the value

The result is `evG η ((2 : ℝ) ^ (-(η * x))) = x`. -/
theorem evG_rpow {η : ℝ} (hη : η ≠ 0) (x : ℝ) : evG η ((2 : ℝ) ^ (-(η * x))) = x := by
  unfold evG
  rw [Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- **`g` of a product is the sum**: `g(l a) = g(a) + g(l)` for `l, a > 0`.

* `η`: the rate (implicit)
* `l`, `a`: the weights (implicit)
* `hl`: `0 < l`
* `ha`: `0 < a`

The result is `evG η (l * a) = evG η a + evG η l`. -/
theorem evG_mul {η l a : ℝ} (hl : 0 < l) (ha : 0 < a) : evG η (l * a) = evG η a + evG η l := by
  unfold evG
  rw [Real.logb_mul hl.ne' ha.ne']
  ring

/-- **The order of the weights `2^(−η u)`**: for `η > 0` it reverses the order of the values,
for `η < 0` it keeps it.

* `η`: the rate (implicit)
* `hη`: `η ≠ 0`
* `u`, `v`: the values

The result is `2^(−η u) < 2^(−η v) ↔ (η < 0 ∧ u < v) ∨ (0 < η ∧ v < u)`. -/
theorem evRpow_lt_iff {η : ℝ} (hη : η ≠ 0) (u v : ℝ) :
    (2 : ℝ) ^ (-(η * u)) < (2 : ℝ) ^ (-(η * v)) ↔ (η < 0 ∧ u < v) ∨ (0 < η ∧ v < u) := by
  rw [Real.rpow_lt_rpow_left_iff one_lt_two]
  rcases lt_or_gt_of_ne hη with h | h
  · constructor
    · intro hl; exact Or.inl ⟨h, by nlinarith⟩
    · rintro (⟨-, hl⟩ | ⟨h', -⟩)
      · nlinarith
      · linarith
  · constructor
    · intro hl; exact Or.inr ⟨h, by nlinarith⟩
    · rintro (⟨h', -⟩ | ⟨-, hl⟩)
      · linarith
      · nlinarith

/-- **The order of the values `g(w)`**: for `η < 0` `g` keeps the order of the weights, for
`η > 0` it reverses it.

* `η`: the rate (implicit)
* `hη`: `η ≠ 0`
* `a`, `a'`: the weights (implicit)
* `ha`: `0 < a`
* `haa`: `a < a'`

The result is `(η < 0 ∧ g a < g a') ∨ (0 < η ∧ g a' < g a)`. -/
theorem evG_lt {η a a' : ℝ} (hη : η ≠ 0) (ha : 0 < a) (haa : a < a') :
    (η < 0 ∧ evG η a < evG η a') ∨ (0 < η ∧ evG η a' < evG η a) := by
  have hl := Real.logb_lt_logb one_lt_two ha haa
  unfold evG
  rcases lt_or_gt_of_ne hη with h | h
  · have e : ∀ x : ℝ, -x / η = x / -η := fun x => by rw [div_neg, neg_div]
    exact Or.inl ⟨h, by rw [e, e]; exact div_lt_div_of_pos_right hl (neg_pos.2 h)⟩
  · exact Or.inr ⟨h, by rw [div_lt_div_iff_of_pos_right h]; linarith⟩

section Pair

variable {Φ : List (ℝ × ℝ) → ℝ} {c₀ s γ η : ℝ}

/-- **The values of one pair**: `Φ [(y, 1)] = s y`.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `y`: the value

The result is `Φ [(y, 1)] = s * y`. -/
theorem FirstTEvUnit.single (U : FirstTEvUnit Φ c₀ s γ η) (y : ℝ) : Φ [(y, 1)] = s * y := by
  simpa [firstTCE_singleton γ U.hη] using U.unit [y] (by simp)

/-- **The cons law**: `Φ ((z, d) :: ps) = s Θ_d(z, Φ ps / s)` for `d ≥ 0` and a list of a play
`ps`, from (T5-w) against the pair `[(Φ ps / s, 1)]` of the same value.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `z`, `d`: the first pair (implicit)
* `ps`: the later pairs (implicit)
* `hd`: `0 ≤ d`
* `hps`: `EvValid ps`

The result is `Φ ((z, d) :: ps) = s * evΘ Φ s d z (Φ ps / s)`. -/
theorem FirstTEvUnit.cons (U : FirstTEvUnit Φ c₀ s γ η) {z d : ℝ} {ps : List (ℝ × ℝ)}
    (hd : 0 ≤ d) (hps : EvValid ps) : Φ ((z, d) :: ps) = s * evΘ Φ s d z (Φ ps / s) := by
  have hs := U.hs
  have hq : Φ [(Φ ps / s, 1)] = Φ ps := by rw [U.single]; field_simp
  have v1 : EvValid ((z, d) :: ps) := evValid_cons hd hps
  have v2 : EvValid [(z, d), (Φ ps / s, 1)] := evValid_cons hd (evValid_single _)
  have h1 := U.hyp.pre ps [(Φ ps / s, 1)] z d hps (evValid_single _) v1 v2
  have h2 := U.hyp.pre [(Φ ps / s, 1)] ps z d (evValid_single _) hps v2 v1
  rw [hq, lt_self_iff_false, false_iff] at h1 h2
  unfold evΘ
  rw [mul_div_cancel₀ _ hs.ne']
  exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

/-- **The pair map under a shift by `c₀ ld j`** (the shift law).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`
* `z`, `y`: the values
* `j`: the number of goals of the static component (implicit)
* `hj`: `1 ≤ j`

The result is `Θ_d(z + c₀ ld j, y + c₀ ld j) = Θ_d(z, y) + c₀ ld j`. -/
theorem FirstTEvUnit.Θ_shift_logb (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 ≤ d) (z y : ℝ)
    {j : ℕ} (hj : 1 ≤ j) :
    evΘ Φ s d (z + c₀ * Real.logb 2 j) (y + c₀ * Real.logb 2 j) =
      evΘ Φ s d z y + c₀ * Real.logb 2 j := by
  have h := U.hyp.shift [(z, d), (y, 1)] j (evValid_cons hd (evValid_single _)) hj
  simp only [List.map_cons, List.map_nil] at h
  unfold evΘ
  rw [h, U.single]
  field_simp [U.hs.ne']

/-- **The pair map is continuous along the diagonal shifts** (the continuity per event).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`
* `z`, `y`: the values
* `ε`: the tolerance (implicit)
* `hε`: `0 < ε`

The result is the existence of `δ > 0` with `|Θ_d(z + t, y + t) − Θ_d(z, y)| < ε` for
`|t| < δ`. -/
theorem FirstTEvUnit.Θ_cont_val (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 ≤ d) (z y : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      |evΘ Φ s d (z + t) (y + t) - evΘ Φ s d z y| < ε := by
  have hs := U.hs
  obtain ⟨δ, hδ, hδ'⟩ := U.hyp.cont [(z, d), (y, 1)] (evValid_cons hd (evValid_single _))
    (ε * s) (mul_pos hε hs)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have ht' : |z - (z + t)| < δ := by rw [show z - (z + t) = -t by ring, abs_neg]; exact ht
  have ht'' : |y - (y + t)| < δ := by rw [show y - (y + t) = -t by ring, abs_neg]; exact ht
  have h := hδ' [(z + t, d), (y + t, 1)] (evValid_cons hd (evValid_single _))
    (by simp only [List.map_cons, List.map_nil]
        exact List.Forall₂.cons ht' (List.Forall₂.cons ht'' List.Forall₂.nil))
    (by simp only [List.map_cons, List.map_nil]
        exact List.Forall₂.cons (by simpa using hδ) (List.Forall₂.cons (by simpa using hδ)
          List.Forall₂.nil))
  unfold evΘ
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  exact h

/-- **The pair map is translation-equivariant**: the defect `ψ(t) = Θ_d(z + t, y + t) − t` is
periodic under the shifts `c₀ ld j`, so constant on the dense values `c₀ (ld k − ld N)`
(`firstTSC_dense`), and continuous, so constant.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`
* `z`, `y`, `c`: the values and the shift

The result is `Θ_d(z + c, y + c) = Θ_d(z, y) + c`. -/
theorem FirstTEvUnit.Θ_shift (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 ≤ d) (z y c : ℝ) :
    evΘ Φ s d (z + c) (y + c) = evΘ Φ s d z y + c := by
  set ψ : ℝ → ℝ := fun t => evΘ Φ s d (z + t) (y + t) - t with hψ
  have hper : ∀ (t : ℝ) (j : ℕ), 1 ≤ j → ψ (t + c₀ * Real.logb 2 j) = ψ t := by
    intro t j hj
    simp only [hψ]
    rw [← add_assoc, ← add_assoc, U.Θ_shift_logb hd (z + t) (y + t) hj]
    ring
  have hcont : ∀ (t ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t', |t' - t| < δ → |ψ t' - ψ t| < ε := by
    intro t ε hε
    obtain ⟨δ, hδ, h⟩ := U.Θ_cont_val hd (z + t) (y + t) (half_pos hε)
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun t' ht' => ?_⟩
    have h1 := h (t' - t) (lt_of_lt_of_le ht' (min_le_left _ _))
    rw [show z + t + (t' - t) = z + t' by ring, show y + t + (t' - t) = y + t' by ring] at h1
    have h2 : |t' - t| < ε / 2 := lt_of_lt_of_le ht' (min_le_right _ _)
    simp only [hψ]
    have e : evΘ Φ s d (z + t') (y + t') - t' - (evΘ Φ s d (z + t) (y + t) - t) =
        (evΘ Φ s d (z + t') (y + t') - evΘ Φ s d (z + t) (y + t)) - (t' - t) := by ring
    rw [e]
    calc _ ≤ |evΘ Φ s d (z + t') (y + t') - evΘ Φ s d (z + t) (y + t)| + |t' - t| :=
          abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hD : ∀ N k : ℕ, 1 ≤ N → 1 ≤ k → ψ (firstTSCe c₀ c₀ N k) = ψ 0 := by
    intro N k hN hk
    unfold firstTSCe
    have h1 := hper (-c₀ * Real.logb 2 N) k hk
    have h2 := hper (-c₀ * Real.logb 2 N) N hN
    rw [h1, ← h2]
    congr 1
    ring
  have hall : ∀ t, ψ t = ψ 0 := by
    intro t
    by_contra hne
    have hε : 0 < |ψ t - ψ 0| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨δ, hδ, h⟩ := hcont t _ hε
    obtain ⟨N, k, -, hN, hk, h1, h2⟩ :=
      firstTSC_dense U.hyp.hc U.hyp.hc 0 (a := t - δ) (b := t + δ) (by linarith)
    have := h _ (by rw [abs_lt]; constructor <;> linarith)
    rw [hD N k hN hk, abs_sub_comm] at this
    exact lt_irrefl _ this
  have := hall c
  simp only [hψ, add_zero, sub_zero] at this
  linarith

/-- **A first pair of duration 0 counts nothing**: `Θ_0(z, y) = y` ((T0-w)).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `z`, `y`: the values

The result is `Θ_0(z, y) = y`. -/
theorem FirstTEvUnit.Θ_zero (U : FirstTEvUnit Φ c₀ s γ η) (z y : ℝ) : evΘ Φ s 0 z y = y := by
  have h := U.hyp.zero [] [(y, 1)] z (evValid_cons le_rfl (evValid_single _)) (evValid_single _)
  simp only [List.nil_append] at h
  unfold evΘ
  rw [h, U.single]
  field_simp [U.hs.ne']

/-- **The pair map of a sum of durations is the composition** (the merge).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`, `d'`: the durations (implicit)
* `hd`: `0 ≤ d`
* `hd'`: `0 ≤ d'`
* `z`, `y`: the values

The result is `Θ_(d+d')(z, y) = Θ_d(z, Θ_(d')(z, y))`. -/
theorem FirstTEvUnit.Θ_merge (U : FirstTEvUnit Φ c₀ s γ η) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (z y : ℝ) : evΘ Φ s (d + d') z y = evΘ Φ s d z (evΘ Φ s d' z y) := by
  have v' : EvValid [(z, d'), (y, 1)] := evValid_cons hd' (evValid_single _)
  have h := U.hyp.merge [] [(y, 1)] z d d' hd hd' (evValid_cons hd v')
    (evValid_cons (add_nonneg hd hd') (evValid_single _))
  simp only [List.nil_append] at h
  have hc := U.cons (z := z) hd v'
  unfold evΘ at hc ⊢
  rw [← h, hc, mul_div_cancel_left₀ _ U.hs.ne']

/-- **The pair map of a unit duration is the Round map**.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `z`, `y`: the values

The result is `Θ_1(z, y) = firstTCE γ η [z, y]`. -/
theorem FirstTEvUnit.Θ_one (U : FirstTEvUnit Φ c₀ s γ η) (z y : ℝ) :
    evΘ Φ s 1 z y = firstTCE γ η [z, y] := by
  have h := U.unit [z, y] (by simp)
  simp only [List.map_cons, List.map_nil] at h
  unfold evΘ
  rw [h]
  field_simp [U.hs.ne']

/-- **The pair map is strictly increasing in the last value** ((T5-w)).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`
* `z`: the first value
* `y`, `y'`: the last values (implicit)
* `hy`: `y < y'`

The result is `Θ_d(z, y) < Θ_d(z, y')`. -/
theorem FirstTEvUnit.Θ_lt_right (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 ≤ d) (z : ℝ)
    {y y' : ℝ} (hy : y < y') : evΘ Φ s d z y < evΘ Φ s d z y' := by
  have h := (U.hyp.pre [(y, 1)] [(y', 1)] z d (evValid_single _) (evValid_single _)
    (evValid_cons hd (evValid_single _)) (evValid_cons hd (evValid_single _))).1
    (by rw [U.single, U.single]; exact mul_lt_mul_of_pos_left hy U.hs)
  exact div_lt_div_of_pos_right h U.hs

/-- **The pair map is strictly increasing in the first value for a positive duration**
((T2-w)).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 < d`
* `z`, `z'`: the first values (implicit)
* `y`: the last value
* `hz`: `z < z'`

The result is `Θ_d(z, y) < Θ_d(z', y)`. -/
theorem FirstTEvUnit.Θ_lt_left (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 < d) {z z' : ℝ}
    (y : ℝ) (hz : z < z') : evΘ Φ s d z y < evΘ Φ s d z' y := by
  have h := U.hyp.mono [] [(y, 1)] z z' d hd (evValid_cons hd.le (evValid_single _))
    (evValid_cons hd.le (evValid_single _)) hz
  exact div_lt_div_of_pos_right h U.hs

/-- **(T3-w) between `(x, h) (y, h) (z, 1)` and `(u, h + h) (z, 1)`**: the order of
`Θ_h(x, Θ_h(y, z))` against `Θ_(h+h)(u, z)` does not depend on `z`, either way round.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `h`: the half duration (implicit)
* `hh`: `0 ≤ h`
* `x`, `y`, `u`, `z`, `z'`: the values

The result is the conjunction of the two equivalences. -/
theorem FirstTEvUnit.Θ_T3 (U : FirstTEvUnit Φ c₀ s γ η) {h : ℝ} (hh : 0 ≤ h) (x y u z z' : ℝ) :
    (evΘ Φ s h x (evΘ Φ s h y z) < evΘ Φ s (h + h) u z ↔
      evΘ Φ s h x (evΘ Φ s h y z') < evΘ Φ s (h + h) u z') ∧
    (evΘ Φ s (h + h) u z < evΘ Φ s h x (evΘ Φ s h y z) ↔
      evΘ Φ s (h + h) u z' < evΘ Φ s h x (evΘ Φ s h y z')) := by
  have hs := U.hs
  have v3 : ∀ w, EvValid [(x, h), (y, h), (w, 1)] := fun w =>
    evValid_cons hh (evValid_cons hh (evValid_single _))
  have v2 : ∀ w, EvValid [(u, h + h), (w, 1)] := fun w =>
    evValid_cons (add_nonneg hh hh) (evValid_single _)
  have e3 : ∀ w, Φ [(x, h), (y, h), (w, 1)] = s * evΘ Φ s h x (evΘ Φ s h y w) := fun w => by
    rw [U.cons hh (evValid_cons hh (evValid_single _))]
    rfl
  have e2 : ∀ w, Φ [(u, h + h), (w, 1)] = s * evΘ Φ s (h + h) u w := fun w => by
    unfold evΘ; field_simp
  have hsum : ([(x, h), (y, h)].map Prod.snd).sum = ([(u, h + h)].map Prod.snd).sum := by simp
  have i1 := U.hyp.indep [(x, h), (y, h)] [] [(u, h + h)] [] z z' 1 hsum (v3 z) (v2 z) (v3 z')
    (v2 z')
  have i2 := U.hyp.indep [(u, h + h)] [] [(x, h), (y, h)] [] z z' 1 hsum.symm (v2 z) (v3 z)
    (v2 z') (v3 z')
  simp only [List.cons_append, List.nil_append] at i1 i2
  rw [e3, e3, e2, e2, mul_lt_mul_iff_of_pos_left hs, mul_lt_mul_iff_of_pos_left hs] at i1
  rw [e3, e3, e2, e2, mul_lt_mul_iff_of_pos_left hs, mul_lt_mul_iff_of_pos_left hs] at i2
  exact ⟨i1, i2⟩

/-- **The pair map is continuous in the duration** (the continuity per event).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`
* `z`, `y`: the values
* `ε`: the tolerance (implicit)
* `hε`: `0 < ε`

The result is the existence of `δ > 0` with `|Θ_(d')(z, y) − Θ_d(z, y)| < ε` for every
`d' ≥ 0` with `|d' − d| < δ`. -/
theorem FirstTEvUnit.Θ_cont (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 ≤ d) (z y : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ d' : ℝ, 0 ≤ d' → |d' - d| < δ →
      |evΘ Φ s d' z y - evΘ Φ s d z y| < ε := by
  have hs := U.hs
  obtain ⟨δ, hδ, hδ'⟩ := U.hyp.cont [(z, d), (y, 1)] (evValid_cons hd (evValid_single _))
    (ε * s) (mul_pos hε hs)
  refine ⟨δ, hδ, fun d' hd' hdd => ?_⟩
  have h := hδ' [(z, d'), (y, 1)] (evValid_cons hd' (evValid_single _))
    (by simp only [List.map_cons, List.map_nil]
        exact List.Forall₂.cons (by simpa using hδ)
          (List.Forall₂.cons (by simpa using hδ) List.Forall₂.nil))
    (by simp only [List.map_cons, List.map_nil]
        exact List.Forall₂.cons (by rw [abs_sub_comm]; exact hdd)
          (List.Forall₂.cons (by simpa using hδ) List.Forall₂.nil))
  unfold evΘ
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  exact h

end Pair

/-! ### The pair map in the weights -/

section Weights

variable {Φ : List (ℝ × ℝ) → ℝ} {c₀ s γ η : ℝ}

/-- **The weight map is positive.**

* `Φ`, `s`, `η`: the function and the constants (implicit)
* `d`, `a`, `m`: the duration and the weights

The result is `0 < evK Φ s η d a m`. -/
theorem evK_pos (d a m : ℝ) : 0 < evK Φ s η d a m := Real.rpow_pos_of_pos two_pos _

/-- **The weight map is homogeneous of degree 1** (the shift law).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`, `l`, `a`, `m`: the duration, the factor and the weights (implicit)
* `hd`: `0 ≤ d`
* `hl`, `ha`, `hm`: `0 < l`, `0 < a`, `0 < m`

The result is `K_d(l a, l m) = l K_d(a, m)`. -/
theorem FirstTEvUnit.K_hom (U : FirstTEvUnit Φ c₀ s γ η) {d l a m : ℝ} (hd : 0 ≤ d) (hl : 0 < l)
    (ha : 0 < a) (hm : 0 < m) : evK Φ s η d (l * a) (l * m) = l * evK Φ s η d a m := by
  unfold evK
  rw [evG_mul hl ha, evG_mul hl hm, U.Θ_shift hd, mul_add, neg_add, Real.rpow_add two_pos,
    evG_inv U.hη hl, mul_comm]

/-- **A first pair of duration 0**: `K_0(a, m) = m`.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `a`: the first weight
* `m`: the last weight (implicit)
* `hm`: `0 < m`

The result is `K_0(a, m) = m`. -/
theorem FirstTEvUnit.K_zero (U : FirstTEvUnit Φ c₀ s γ η) (a : ℝ) {m : ℝ} (hm : 0 < m) :
    evK Φ s η 0 a m = m := by
  unfold evK
  rw [U.Θ_zero, evG_inv U.hη hm]

/-- **The merge in the weights**: `K_(d+d')(a, m) = K_d(a, K_(d')(a, m))`.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`, `d'`: the durations (implicit)
* `hd`, `hd'`: `0 ≤ d`, `0 ≤ d'`
* `a`, `m`: the weights

The result is that equation. -/
theorem FirstTEvUnit.K_merge (U : FirstTEvUnit Φ c₀ s γ η) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (a m : ℝ) : evK Φ s η (d + d') a m = evK Φ s η d a (evK Φ s η d' a m) := by
  unfold evK
  rw [evG_rpow U.hη, U.Θ_merge hd hd']

/-- **A unit duration in the weights**: `K_1(a, m) = a + γ m`.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `a`, `m`: the weights (implicit)
* `ha`, `hm`: `0 < a`, `0 < m`

The result is `K_1(a, m) = a + γ m`. -/
theorem FirstTEvUnit.K_one (U : FirstTEvUnit Φ c₀ s γ η) {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    evK Φ s η 1 a m = a + γ * m := by
  have hW : firstTW γ η [evG η a, evG η m] = a + γ * m := by
    rw [firstTW_cons, firstTW_singleton, evG_inv U.hη ha, evG_inv U.hη hm]
  unfold evK
  rw [U.Θ_one, firstTCE, hW]
  exact evG_inv U.hη (by have := U.hγ0; positivity)

/-- **The weight map is strictly increasing in the last weight.**

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`, `a`, `m`, `m'`: the duration and the weights (implicit)
* `hd`: `0 ≤ d`
* `hm`: `0 < m`
* `hmm`: `m < m'`

The result is `K_d(a, m) < K_d(a, m')`. -/
theorem FirstTEvUnit.K_lt_right (U : FirstTEvUnit Φ c₀ s γ η) {d a m m' : ℝ} (hd : 0 ≤ d)
    (hm : 0 < m) (hmm : m < m') : evK Φ s η d a m < evK Φ s η d a m' := by
  unfold evK
  rw [evRpow_lt_iff U.hη]
  rcases evG_lt U.hη hm hmm with ⟨h, hg⟩ | ⟨h, hg⟩
  · exact Or.inl ⟨h, U.Θ_lt_right hd _ hg⟩
  · exact Or.inr ⟨h, U.Θ_lt_right hd _ hg⟩

/-- **The weight map is strictly increasing in the first weight for a positive duration.**

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`, `a`, `a'`, `m`: the duration and the weights (implicit)
* `hd`: `0 < d`
* `ha`: `0 < a`
* `haa`: `a < a'`

The result is `K_d(a, m) < K_d(a', m)`. -/
theorem FirstTEvUnit.K_lt_left (U : FirstTEvUnit Φ c₀ s γ η) {d a a' m : ℝ} (hd : 0 < d)
    (ha : 0 < a) (haa : a < a') : evK Φ s η d a m < evK Φ s η d a' m := by
  unfold evK
  rw [evRpow_lt_iff U.hη]
  rcases evG_lt U.hη ha haa with ⟨h, hg⟩ | ⟨h, hg⟩
  · exact Or.inl ⟨h, U.Θ_lt_left hd _ hg⟩
  · exact Or.inr ⟨h, U.Θ_lt_left hd _ hg⟩

/-- **(T3-w) in the weights**: the order of `K_h(a, K_h(b, m))` against `K_(h+h)(c, m)` does not
depend on `m`.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `h`: the half duration (implicit)
* `hh`: `0 ≤ h`
* `a`, `b`, `c`, `m`, `m'`: the weights
* `hlt`: `K_h(a, K_h(b, m)) < K_(h+h)(c, m)`

The result is `K_h(a, K_h(b, m')) < K_(h+h)(c, m')`. -/
theorem FirstTEvUnit.K_T3 (U : FirstTEvUnit Φ c₀ s γ η) {h : ℝ} (hh : 0 ≤ h) (a b c m m' : ℝ)
    (hlt : evK Φ s η h a (evK Φ s η h b m) < evK Φ s η (h + h) c m) :
    evK Φ s η h a (evK Φ s η h b m') < evK Φ s η (h + h) c m' := by
  unfold evK at hlt ⊢
  rw [evG_rpow U.hη] at hlt ⊢
  rw [evRpow_lt_iff U.hη] at hlt ⊢
  have T := U.Θ_T3 hh (evG η a) (evG η b) (evG η c) (evG η m) (evG η m')
  rcases hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, T.1.1 h2⟩
  · exact Or.inr ⟨h1, T.2.1 h2⟩

end Weights

/-! ### The weight map of every duration -/

/-- **The weight of a positive duration is positive**: `[d] > 0` for `d > 0`, `γ ∈ (0, 1)`.

* `γ`, `d`: the discount factor and the duration (implicit)
* `hγ0`, `hγ1`: `0 < γ`, `γ < 1`
* `hd`: `0 < d`

The result is `0 < evBr γ d`. -/
theorem evBr_pos {γ d : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hd : 0 < d) : 0 < evBr γ d :=
  div_pos (sub_pos.2 (Real.rpow_lt_one hγ0.le hγ1 hd)) (sub_pos.2 hγ1)

/-- **The weight of a duration that is not negative is not negative.**

* `γ`, `d`: the discount factor and the duration (implicit)
* `hγ0`, `hγ1`: `0 < γ`, `γ < 1`
* `hd`: `0 ≤ d`

The result is `0 ≤ evBr γ d`. -/
theorem evBr_nonneg {γ d : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hd : 0 ≤ d) : 0 ≤ evBr γ d :=
  div_nonneg (sub_nonneg.2 (Real.rpow_le_one hγ0.le hγ1.le hd)) (sub_pos.2 hγ1).le

/-- **The weight of a unit duration is 1.**

* `γ`: the discount factor (implicit)
* `hγ`: `γ ≠ 1`

The result is `evBr γ 1 = 1`. -/
theorem evBr_one {γ : ℝ} (hγ : γ ≠ 1) : evBr γ 1 = 1 := by
  unfold evBr
  rw [Real.rpow_one, div_self (sub_ne_zero.2 (Ne.symm hγ))]

/-- **The weights of durations add with the discount**: `[d + d'] = [d] + γ^d [d']`.

* `γ`: the discount factor (implicit)
* `hγ0`: `0 < γ`
* `hγ1`: `γ ≠ 1`
* `d`, `d'`: the durations

The result is that equation. -/
theorem evBr_add {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) (d d' : ℝ) :
    evBr γ (d + d') = evBr γ d + γ ^ d * evBr γ d' := by
  have h : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ1)
  unfold evBr
  rw [Real.rpow_add hγ0]
  field_simp
  ring

section Dyadic

variable {Φ : List (ℝ × ℝ) → ℝ} {c₀ s γ η : ℝ}

/-- **The weight map at the durations `2^(−i)`**: `K_h(a, m) = [h] a + γ^h m`, by induction on
`i` with the half step (`evAffine_of_comp`).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `i`: the exponent

The result is `K_h(a, m) = [h] a + γ^h m` for `h = (1/2)^i` and all `a, m > 0`. -/
theorem FirstTEvUnit.K_dyadic (U : FirstTEvUnit Φ c₀ s γ η) (i : ℕ) : ∀ a m : ℝ, 0 < a → 0 < m →
    evK Φ s η ((1 / 2 : ℝ) ^ i) a m =
      evBr γ ((1 / 2 : ℝ) ^ i) * a + γ ^ ((1 / 2 : ℝ) ^ i) * m := by
  have hγ0 := U.hγ0
  have hγ1 := U.hγ1
  induction i with
  | zero =>
    intro a m ha hm
    rw [pow_zero, U.K_one ha hm, evBr_one hγ1.ne, Real.rpow_one, one_mul]
  | succ i ih =>
    set h : ℝ := (1 / 2 : ℝ) ^ (i + 1) with hh_def
    have hh : 0 < h := by positivity
    have hh2 : h + h = (1 / 2 : ℝ) ^ i := by rw [hh_def, pow_succ]; ring
    have hT : ∀ a m, 0 < a → 0 < m →
        evK Φ s η (h + h) a m = evBr γ (h + h) * a + γ ^ (h + h) * m := by
      rw [hh2]; exact ih
    have hα : 0 < evBr γ (h + h) := evBr_pos hγ0 hγ1 (by linarith)
    have hβ : 0 < γ ^ (h + h) := Real.rpow_pos_of_pos hγ0 _
    have key := evAffine_of_comp (Kh := evK Φ s η h) hα hβ (fun a m _ _ => evK_pos h a m)
      (fun l a m hl ha hm => U.K_hom hh.le hl ha hm)
      (fun a m ha hm => by rw [← U.K_merge hh.le hh.le, hT a m ha hm])
      (fun a m m' _ hm hmm => U.K_lt_right hh.le hm hmm)
      (fun a a' m ha haa _ => U.K_lt_left hh ha haa)
      (fun a b c m m' _ _ hc hm hm' hlt => by
        rw [← hT c m' hc hm']
        rw [← hT c m hc hm] at hlt
        exact U.K_T3 hh.le a b c m m' hlt)
    have hsq : √(γ ^ (h + h)) = γ ^ h := by
      rw [Real.rpow_add hγ0, ← sq]
      exact Real.sqrt_sq (Real.rpow_nonneg hγ0.le _)
    have hbr : evBr γ (h + h) / (1 + γ ^ h) = evBr γ h := by
      have h1 : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ1.ne)
      have h2 : (1 : ℝ) + γ ^ h ≠ 0 := by have := Real.rpow_pos_of_pos hγ0 h; positivity
      unfold evBr
      rw [Real.rpow_add hγ0]
      field_simp
      ring
    intro a m ha hm
    rw [key a m ha hm, hsq, hbr]

/-- **The weight map at the multiples of `2^(−i)`**: `K_(j h)(a, m) = [j h] a + γ^(j h) m`, by
the merge.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `i`, `j`: the exponent and the multiple

The result is that equation for `h = (1/2)^i` and all `a, m > 0`. -/
theorem FirstTEvUnit.K_dyadicMul (U : FirstTEvUnit Φ c₀ s γ η) (i j : ℕ) :
    ∀ a m : ℝ, 0 < a → 0 < m →
      evK Φ s η (j * (1 / 2 : ℝ) ^ i) a m =
        evBr γ (j * (1 / 2 : ℝ) ^ i) * a + γ ^ ((j : ℝ) * (1 / 2 : ℝ) ^ i) * m := by
  have hγ0 := U.hγ0
  have hγ1 := U.hγ1
  have hh : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i := by positivity
  induction j with
  | zero =>
    intro a m _ hm
    simp only [Nat.cast_zero, zero_mul, Real.rpow_zero]
    rw [U.K_zero a hm]
    unfold evBr
    simp
  | succ j ih =>
    intro a m ha hm
    have e : ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i = (1 / 2 : ℝ) ^ i + j * (1 / 2 : ℝ) ^ i := by
      push_cast; ring
    rw [e, U.K_merge hh (by positivity), U.K_dyadic i a _ ha (evK_pos _ _ _), ih a m ha hm,
      evBr_add hγ0 hγ1.ne, Real.rpow_add hγ0]
    ring

/-- **The weight map at every duration**: `K_d(a, m) = [d] a + γ^d m` for `d ≥ 0`, from the
multiples of `2^(−i)` below `d` by the continuity in the duration.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`, `a`, `m`: the duration and the weights (implicit)
* `hd`: `0 ≤ d`
* `ha`, `hm`: `0 < a`, `0 < m`

The result is `K_d(a, m) = [d] a + γ^d m`. -/
theorem FirstTEvUnit.K_eq (U : FirstTEvUnit Φ c₀ s γ η) {d a m : ℝ} (hd : 0 ≤ d) (ha : 0 < a)
    (hm : 0 < m) : evK Φ s η d a m = evBr γ d * a + γ ^ d * m := by
  have hγ0 := U.hγ0
  set D : ℕ → ℝ := fun i => (⌊d * 2 ^ i⌋₊ : ℝ) * (1 / 2 : ℝ) ^ i with hD
  have h2 : ∀ i : ℕ, (2 : ℝ) ^ i * (1 / 2 : ℝ) ^ i = 1 := fun i => by
    rw [← mul_pow]; norm_num
  have hD0 : ∀ i, 0 ≤ D i := fun i => by positivity
  have hDle : ∀ i, D i ≤ d := fun i => by
    have := Nat.floor_le (a := d * 2 ^ i) (by positivity)
    calc D i ≤ d * 2 ^ i * (1 / 2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = d := by rw [mul_assoc, h2, mul_one]
  have hDge : ∀ i, d - (1 / 2 : ℝ) ^ i ≤ D i := fun i => by
    have := Nat.lt_floor_add_one (d * 2 ^ i)
    have e : d - (1 / 2 : ℝ) ^ i = (d * 2 ^ i - 1) * (1 / 2 : ℝ) ^ i := by
      rw [sub_mul, mul_assoc, h2, mul_one, one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hDt : Tendsto D atTop (𝓝 d) := by
    have hlow : Tendsto (fun i : ℕ => d - (1 / 2 : ℝ) ^ i) atTop (𝓝 d) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_sub d
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hDge hDle
  -- the left side tends to `K_d(a, m)`
  have hΘ : Tendsto (fun i => evΘ Φ s (D i) (evG η a) (evG η m)) atTop
      (𝓝 (evΘ Φ s d (evG η a) (evG η m))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := U.Θ_cont hd (evG η a) (evG η m) hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hDt δ hδ
    exact ⟨N, fun n hn => by
      rw [Real.dist_eq]
      exact hδ' (D n) (hD0 n) (by rw [← Real.dist_eq]; exact hN n hn)⟩
  have hc : Continuous fun x : ℝ => (2 : ℝ) ^ (-(η * x)) :=
    continuous_const.rpow (continuous_const.mul continuous_id).neg fun _ => Or.inl two_ne_zero
  have hL : Tendsto (fun i => evK Φ s η (D i) a m) atTop (𝓝 (evK Φ s η d a m)) :=
    (hc.tendsto _).comp hΘ
  -- the right side tends to `[d] a + γ^d m`
  have hγc : Continuous fun x : ℝ => γ ^ x :=
    continuous_const.rpow continuous_id fun _ => Or.inl hγ0.ne'
  have hRc : Continuous fun x : ℝ => evBr γ x * a + γ ^ x * m := by
    unfold evBr
    exact (((continuous_const.sub hγc).div_const _).mul continuous_const).add
      (hγc.mul continuous_const)
  have hR : Tendsto (fun i => evBr γ (D i) * a + γ ^ (D i) * m) atTop
      (𝓝 (evBr γ d * a + γ ^ d * m)) := (hRc.tendsto d).comp hDt
  have heq : (fun i => evK Φ s η (D i) a m) = fun i => evBr γ (D i) * a + γ ^ (D i) * m :=
    funext fun i => U.K_dyadicMul i ⌊d * 2 ^ i⌋₊ a m ha hm
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-- **The pair map at every duration**: `Θ_d(z, y) = g([d] 2^(−η z) + γ^d 2^(−η y))`.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`
* `z`, `y`: the values

The result is that equation. -/
theorem FirstTEvUnit.Θ_eq (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 ≤ d) (z y : ℝ) :
    evΘ Φ s d z y =
      evG η (evBr γ d * (2 : ℝ) ^ (-(η * z)) + γ ^ d * (2 : ℝ) ^ (-(η * y))) := by
  have h := U.K_eq hd (a := (2 : ℝ) ^ (-(η * z))) (m := (2 : ℝ) ^ (-(η * y)))
    (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos two_pos _)
  unfold evK at h
  rw [evG_rpow U.hη, evG_rpow U.hη] at h
  rw [← h, evG_rpow U.hη]

end Dyadic

/-! ### The form -/

/-- **the weight of a list per event** `W(ps) = Σ_k γ^(t_k − t_0) [d_k] 2^(−η P_k)`
(`evDiscSum` of the pairs `(2^(−η P_k), d_k)`).

* `γ`, `η`: the discount factor and the rate
* `ps`: the pairs (value, duration)

The result is that real number. -/
noncomputable def evW (γ η : ℝ) (ps : List (ℝ × ℝ)) : ℝ :=
  evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2))

/-- **the certainty equivalent per event** `−ld W(ps) / η`.

* `γ`, `η`: the discount factor and the rate
* `ps`: the pairs (value, duration)

The result is that real number. -/
noncomputable def evCE (γ η : ℝ) (ps : List (ℝ × ℝ)) : ℝ := evG η (evW γ η ps)

/-- **`W` of the empty list is 0.**

* `γ`, `η`: the discount factor and the rate

The result is `evW γ η [] = 0`. -/
theorem evW_nil (γ η : ℝ) : evW γ η [] = 0 := rfl

/-- **`W` one pair at a time**: `W((z, d) :: ps) = [d] 2^(−η z) + γ^d W(ps)`.

* `γ`, `η`: the discount factor and the rate
* `z`, `d`: the first pair
* `ps`: the later pairs

The result is that equation. -/
theorem evW_cons (γ η z d : ℝ) (ps : List (ℝ × ℝ)) :
    evW γ η ((z, d) :: ps) = evBr γ d * (2 : ℝ) ^ (-(η * z)) + γ ^ d * evW γ η ps := rfl

/-- **`W` of a list of a play is positive**, for `γ ∈ (0, 1)`.

* `γ`, `η`: the discount factor and the rate (implicit)
* `hγ0`, `hγ1`: `0 < γ`, `γ < 1`
* `ps`: the list (implicit)
* `h`: `EvValid ps`

The result is `0 < evW γ η ps`. -/
theorem evW_pos {γ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {ps : List (ℝ × ℝ)} (h : EvValid ps) :
    0 < evW γ η ps := by
  induction ps with
  | nil => exact absurd rfl h.ne_nil
  | cons p ps ih =>
    obtain ⟨z, d⟩ := p
    rw [evW_cons]
    have hz : 0 < (2 : ℝ) ^ (-(η * z)) := Real.rpow_pos_of_pos two_pos _
    rcases h.cases with ⟨rfl, rfl⟩ | ⟨hd, hps⟩
    · rw [evBr_one hγ1.ne, evW_nil]; simpa using hz
    · have := ih hps
      have := evBr_nonneg hγ0 hγ1 hd
      have := Real.rpow_pos_of_pos hγ0 d
      positivity

/-- **The form on the lists of a play**: `Φ ps = s · evCE γ η ps`, by the cons law and the pair
map at every duration.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms

The result is `Φ ps = s * evCE γ η ps` for every list `ps` with `EvValid ps`. -/
theorem FirstTEvUnit.form {Φ : List (ℝ × ℝ) → ℝ} {c₀ s γ η : ℝ} (U : FirstTEvUnit Φ c₀ s γ η) :
    ∀ ps, EvValid ps → Φ ps = s * evCE γ η ps := by
  intro ps
  induction ps with
  | nil => intro h; exact absurd rfl h.ne_nil
  | cons p ps ih =>
    intro h
    obtain ⟨z, d⟩ := p
    rcases h.cases with ⟨rfl, rfl⟩ | ⟨hd, hps⟩
    · rw [U.single]
      congr 1
      unfold evCE
      rw [evW_cons, evW_nil, evBr_one U.hγ1.ne, Real.rpow_one, mul_zero, add_zero, one_mul,
        evG_rpow U.hη]
    · rw [U.cons hd hps, ih hps, mul_div_cancel_left₀ _ U.hs.ne', U.Θ_eq hd]
      congr 1
      unfold evCE
      rw [evW_cons, evG_inv U.hη (evW_pos U.hγ0 U.hγ1 hps)]

/-- **The first theorem of the level T per event, the analytic core**: under the hypotheses of
the core and Q1, `Φ ps = s · (−ld W(ps) / η)` on the lists of a play, with `s > 0`,
`γ ∈ (0, 1)` and `η ≠ 0`.

* `Φ`, `c₀`: the function of the lists of pairs and the coefficient (implicit)
* `H`: the hypotheses of the core
* `hQ1`: the named hypothesis Q1 for sequences

The result is the existence of `s`, `γ`, `η` with those bounds and `Φ ps = s * evCE γ η ps`
for every list `ps` with `EvValid ps`. -/
theorem firstTEv_core {Φ : List (ℝ × ℝ) → ℝ} {c₀ : ℝ} (H : FirstTEvHyp Φ c₀)
    (hQ1 : QuasiArithRepSeq) :
    ∃ s γ η : ℝ, 0 < s ∧ 0 < γ ∧ γ < 1 ∧ η ≠ 0 ∧
      ∀ ps, EvValid ps → Φ ps = s * evCE γ η ps := by
  obtain ⟨s, γ, η, hs, hγ0, hγ1, hη, hU⟩ := firstTEv_unit H hQ1
  exact ⟨s, γ, η, hs, hγ0, hγ1, hη, (FirstTEvUnit.mk H hs hγ0 hγ1 hη hU).form⟩

/-- **With (T4a) the rate is positive** (the third form): a last pair `(y, 1)` with `y` large
changes `Φ` by little, which fails for `η < 0`, where `Φ [(0, 1), (y, 1)] ≥ s (y + ld γ / (−η))`.

* `Φ`, `c₀`: the function of the lists of pairs and the coefficient (implicit)
* `H`: the hypotheses of the core
* `hQ1`: the named hypothesis Q1 for sequences
* `hT4`: the reading of (T4a) on the lists of a play

The result is the conclusion of `firstTEv_core` with `0 < η`. -/
theorem firstTEv_core_T4a {Φ : List (ℝ × ℝ) → ℝ} {c₀ : ℝ} (H : FirstTEvHyp Φ c₀)
    (hQ1 : QuasiArithRepSeq)
    (hT4 : ∀ ps, EvValid ps → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ y : ℝ, B < y →
      |Φ (ps ++ [(y, 1)]) - Φ ps| < ε) :
    ∃ s γ η : ℝ, 0 < s ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧
      ∀ ps, EvValid ps → Φ ps = s * evCE γ η ps := by
  obtain ⟨s, γ, η, hs, hγ0, hγ1, hη, hF⟩ := firstTEv_core H hQ1
  refine ⟨s, γ, η, hs, hγ0, hγ1, ?_, hF⟩
  rcases lt_or_gt_of_ne hη with hneg | hpos
  swap
  · exact hpos
  exfalso
  obtain ⟨B, hB⟩ := hT4 [(0, 1)] (evValid_single 0) 1 one_pos
  set L := Real.logb 2 γ / -η
  set y : ℝ := max B 0 + 1 + |L| + 1 / s
  have hy : B < y := by
    have := le_max_left B 0; have := abs_nonneg L; have := one_div_pos.2 hs; linarith
  have h := hB y hy
  have v2 : EvValid [(0, 1), (y, 1)] := evValid_cons zero_le_one (evValid_single _)
  rw [show [(0, 1)] ++ [(y, 1)] = [((0 : ℝ), (1 : ℝ)), (y, 1)] from rfl, hF _ v2, H.zero_single,
    sub_zero] at h
  -- the lower bound on the certainty equivalent
  have hW : evW γ η [(0, 1), (y, 1)] = 1 + γ * (2 : ℝ) ^ (-(η * y)) := by
    rw [evW_cons, evW_cons, evW_nil, evBr_one hγ1.ne, Real.rpow_one]
    simp
  have hp : 0 < γ * (2 : ℝ) ^ (-(η * y)) := mul_pos hγ0 (Real.rpow_pos_of_pos two_pos _)
  have hlog : Real.logb 2 γ + -(η * y) ≤ Real.logb 2 (1 + γ * (2 : ℝ) ^ (-(η * y))) := by
    have e : Real.logb 2 (γ * (2 : ℝ) ^ (-(η * y))) = Real.logb 2 γ + -(η * y) := by
      rw [Real.logb_mul hγ0.ne' (Real.rpow_pos_of_pos two_pos _).ne',
        Real.logb_rpow two_pos (by norm_num)]
    rw [← e]
    exact Real.logb_le_logb_of_le one_lt_two hp (by linarith)
  have hCE : L + y ≤ evCE γ η [(0, 1), (y, 1)] := by
    unfold evCE evG
    rw [hW]
    have e : -Real.logb 2 (1 + γ * (2 : ℝ) ^ (-(η * y))) / η =
        Real.logb 2 (1 + γ * (2 : ℝ) ^ (-(η * y))) / -η := by rw [div_neg, neg_div]
    rw [e, le_div_iff₀ (neg_pos.2 hneg)]
    have : (L + y) * -η = Real.logb 2 γ + -(η * y) := by
      simp only [L]; field_simp; ring
    linarith
  have hLy : 1 / s < L + y := by
    have := neg_abs_le L; have := le_max_right B 0; linarith
  have h1 : 1 < s * evCE γ η [(0, 1), (y, 1)] := by
    have := mul_lt_mul_of_pos_left (hLy.trans_le hCE) hs
    rwa [mul_one_div_cancel hs.ne'] at this
  have := le_abs_self (s * evCE γ η [(0, 1), (y, 1)])
  linarith

end SafeAgents
