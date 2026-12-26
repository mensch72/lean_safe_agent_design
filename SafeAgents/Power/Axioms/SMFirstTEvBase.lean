import SafeAgents.Power.Axioms.FirstTSCCore
import SafeAgents.Power.Axioms.SMLevelsT

/-!
# The first theorem of the level T per event: lists of plays, hypotheses, unit durations

The first part of the analytic core of step Y9 (`notes/phase-a-g-semimarkov.md`, Section 6; the
overview is in `SafeAgents/Power/Axioms/SMFirstTEvCore.lean`).

* The lists of event pairs that plays can give (`EvValid`): not empty, durations not negative,
  and the last pair of duration 1.
* The hypotheses of the core (`FirstTEvHyp`): (T0-w), the merge, (T2-w), (T3-w), (T5-w), (T6-w)
  and the shift law of static components on these lists.
* **Unit durations** (`firstTEv_unit`): on the lists with durations 1 the hypotheses are those of
  the Round core, so `firstTSC_core` gives `Φ = s · firstTCE γ η` there.
* **The half step** (`evAffine_of_comp`): a homogeneous map whose square is affine, with (T3-w)
  against an affine map, is affine.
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

* `a`, `m`: a number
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

end SafeAgents
