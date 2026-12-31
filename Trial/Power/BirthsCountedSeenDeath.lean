import Trial.Power.BirthsCountedScaled
import Trial.Power.BirthsSeenAxioms

/-!
# The `deathSame` seen-table line for counted power with a divisor

The finite-player formula in `OpenHier.countedLow` is written here as a
population formula.  This makes the four life kinds in `BirthsSeenAxioms`
available without changing the weighted sum or its divisor.
-/

namespace SafeAgents.CountedSeen

open WholeAgg WholeLow Lives Relation Births CountedTime

variable {S : Type}

/-- The weighted, divided powerlessness sum of a population of lives. -/
noncomputable def populationSum (ξ : ℝ) (c : SeenKind → ℝ) (n : S → S → ℝ)
    (m : Population (Life S)) (s u : S) : ℝ :=
  kindLow ξ c (seenGroup m s u) / n s u

/-- The present lack associated with `populationSum`. -/
noncomputable def populationPresent (ξ η : ℝ) (c : SeenKind → ℝ) (n : S → S → ℝ)
    (m : Population (Life S)) (s u : S) : ℝ :=
  populationSum ξ c n m s u ^ (η / ξ)

/-- Long-term powerlessness with the counting rule of the evaluation `s`. -/
noncomputable def populationLowFrom (F : Flow S) (p : LongPar) (c : SeenKind → ℝ)
    (n : S → S → ℝ) (m : Population (Life S)) (s u : S) : ℝ :=
  longLow F p (populationPresent p.ξ p.η c n m s) u

/-- Long-term powerlessness evaluated at the situation of the evaluation. -/
noncomputable def populationLowAt (F : Flow S) (p : LongPar) (c : SeenKind → ℝ)
    (n : S → S → ℝ) (m : Population (Life S)) (s : S) : ℝ :=
  populationLowFrom F p c n m s s

/-- The ordinary seen-power metric with the explicit kind weights `c`. -/
noncomputable def weightedPower (ξ : ℝ) (c : SeenKind → ℝ) : SeenPower :=
  fun g => levelL ξ (kindLow ξ c g)

/-- The explicit weighted power has the weights `c`. -/
theorem hasWeights_weightedPower (ξ : ℝ) (c : SeenKind → ℝ)
    (hc : ∀ k, 0 ≤ c k) (h1 : c (true, true) = 1) :
    HasWeights ξ c (weightedPower ξ c) :=
  ⟨hc, h1, fun _ _ => rfl⟩

/-- A finite family of weighted lives as a population. -/
def populationOf {H : Type} [Fintype H] (ω : H → ℝ) (l : H → Life S) :
    Population (Life S) :=
  Finset.univ.val.map fun h => (ω h, l h)

/-- The effective weight of one finite player, using its two life facts. -/
noncomputable def seenWeight {H : Type} (c : SeenKind → ℝ) (ω : H → ℝ)
    (l : H → Life S) (s : S) (h : H) (u : S) : ℝ :=
  ω h * c (seen (l h) s u)

/-- The population formula is the finite formula used by `countedLow`. -/
theorem populationSum_populationOf {H : Type} [Fintype H] (ξ : ℝ)
    (c : SeenKind → ℝ) (n : S → S → ℝ) (ω : H → ℝ) (l : H → Life S) (s u : S) :
    populationSum ξ c n (populationOf ω l) s u =
      countedSum ξ (seenWeight c ω l) n (fun h u => (l h).power u) s u := by
  unfold populationSum countedSum populationOf seenGroup kindLow seenWeight
  simp only [Multiset.map_map, Function.comp_apply]
  rfl

/-- The present population formula is the present finite formula. -/
theorem populationPresent_populationOf {H : Type} [Fintype H] (ξ η : ℝ)
    (c : SeenKind → ℝ) (n : S → S → ℝ) (ω : H → ℝ) (l : H → Life S) (s u : S) :
    populationPresent ξ η c n (populationOf ω l) s u =
      CountedTime.present ξ η (seenWeight c ω l) n (fun h u => (l h).power u) s u := by
  unfold populationPresent CountedTime.present
  rw [populationSum_populationOf]

/-- With divisor one, the present population formula is the ordinary seen
present lack, on populated groups. -/
theorem populationPresent_one_eq_seen {p : LongPar} {c : SeenKind → ℝ}
    (hc : ∀ k, 0 ≤ c k) (h1 : c (true, true) = 1) {m : Population (Life S)}
    (hm : Populated m) (s u : S) :
    populationPresent p.ξ p.η c (fun _ _ => 1) m s u =
      lowOf p.η (weightedPower p.ξ c (seenGroup m s u)) := by
  unfold populationPresent populationSum weightedPower
  rw [div_one]
  exact (Lives.lowOf_levelL_rpow p.η p.ξ
    (kindLow_pos p.ξ hc h1 (hm.group s u))).symm

/-- With divisor one, the whole long-term population value is the ordinary
`seenAt` value. -/
theorem populationLowAt_one_eq_seenAt {p : LongPar} {c : SeenKind → ℝ}
    (hc : ∀ k, 0 ≤ c k) (h1 : c (true, true) = 1) (F : Flow S)
    {m : Population (Life S)} (hm : Populated m) (s : S) :
    populationLowAt F p c (fun _ _ => 1) m s =
      seenAt F p (weightedPower p.ξ c) m s := by
  unfold populationLowAt populationLowFrom seenAt seenFrom
  congr 1
  funext u
  exact populationPresent_one_eq_seen hc h1 hm s u

/-- The two `deathSame` coefficient identities make the divided sum unchanged
after an earlier death.  The divisor is arbitrary but common to the two
populations, so it cancels pointwise rather than being assumed constant. -/
theorem populationSum_deathSame_of_table {ξ : ℝ} {c : SeenKind → ℝ}
    (h1 : c (true, true) = 1) (h10 : c (true, false) = 1)
    (h01 : c (false, true) = c (false, false)) {F : Flow S} {l l' : Life S}
    {D : S → Prop} {s : S} (hs : Shorter F l l' D s)
    (m : Population (Life S)) (ω : ℝ) (n : S → S → ℝ) (u : S) :
    populationSum ξ c n ((ω, l') ::ₘ m) s u =
      populationSum ξ c n ((ω, l) ::ₘ m) s u := by
  unfold populationSum
  apply congrArg (fun x : ℝ => x / n s u)
  rw [kindLow_seen_cons, kindLow_seen_cons, hs.power]
  rcases hs.kinds u with e | ⟨a, -, e1, e2⟩
  · rw [e]
  · rw [e1, e2]
    cases a
    · rw [h01]
    · rw [h10, h1]

/-- **Sufficiency for an arbitrary common varying divisor.**  The table's
`deathSame` row implies equality of the over-time counted values, with no
positivity or evaluation-independence assumption on `n`. -/
theorem populationLowAt_deathSame_of_table {p : LongPar} {c : SeenKind → ℝ}
    (h1 : c (true, true) = 1) (h10 : c (true, false) = 1)
    (h01 : c (false, true) = c (false, false)) (F : Flow S)
    (m : Population (Life S)) (ω : ℝ) (l l' : Life S) (D : S → Prop) (s : S)
    (hs : Shorter F l l' D s) (n : S → S → ℝ) :
    populationLowAt F p c n ((ω, l') ::ₘ m) s =
      populationLowAt F p c n ((ω, l) ::ₘ m) s := by
  unfold populationLowAt populationLowFrom
  apply longLow_congr p s
  intro u _
  unfold populationPresent
  rw [populationSum_deathSame_of_table h1 h10 h01 hs m ω n u]

/-- An evaluation-only positive divisor scales the present lack by a positive
factor, independently of the situation where the sum is taken. -/
theorem populationPresent_evalDivisor_eq_scale {p : LongPar} {c : SeenKind → ℝ}
    (hc : ∀ k, 0 ≤ c k) (h1 : c (true, true) = 1) (d : S → ℝ)
    (hd : ∀ s, 0 < d s) {m : Population (Life S)} (hm : Populated m) (s u : S) :
    populationPresent p.ξ p.η c (fun s _ => d s) m s u =
      (d s) ^ (-(p.η / p.ξ)) *
        populationPresent p.ξ p.η c (fun _ _ => 1) m s u := by
  unfold populationPresent populationSum
  rw [div_one, Real.div_rpow (kindLow_pos p.ξ hc h1 (hm.group s u)).le (hd s).le,
    Real.rpow_neg (hd s).le]
  ring

/-- The same positive scale factors out of the whole long-term recursion. -/
theorem populationLowAt_evalDivisor_eq_scale_one {p : LongPar} {c : SeenKind → ℝ}
    (hc : ∀ k, 0 ≤ c k) (h1 : c (true, true) = 1) (d : S → ℝ)
    (hd : ∀ s, 0 < d s) (F : Flow S) {m : Population (Life S)}
    (hm : Populated m) (s : S) :
    populationLowAt F p c (fun s _ => d s) m s =
      (d s) ^ (-(p.η / p.ξ)) * populationLowAt F p c (fun _ _ => 1) m s := by
  unfold populationLowAt populationLowFrom
  rw [show populationPresent p.ξ p.η c (fun s _ => d s) m s =
      (fun u => (d s) ^ (-(p.η / p.ξ)) *
        populationPresent p.ξ p.η c (fun _ _ => 1) m s u) by
    funext u
    exact populationPresent_evalDivisor_eq_scale hc h1 d hd hm s u]
  exact CountedTime.Scaled.longLow_smul F p _ _ s

/-- The counted analogue of `AxiomSeenDeathSame`.  The divisor is a family
over situation types, just as the original seen-power axiom quantifies over
all courses of events and populations. -/
def PopulationDeathSame (p : LongPar) (c : SeenKind → ℝ)
    (n : (S : Type) → S → S → ℝ) : Prop :=
  ∀ (S : Type) (F : Flow S) (m : Population (Life S)) (ω : ℝ)
    (l l' : Life S) (D : S → Prop) (s : S), 0 < ω → Populated m →
    (∀ u, 0 ≤ l.power u) → Shorter F l l' D s →
    populationLowAt F p c (n S) ((ω, l') ::ₘ m) s =
      populationLowAt F p c (n S) ((ω, l) ::ₘ m) s

/-- For a positive divisor depending only on the evaluation, counted
`deathSame` is exactly the ordinary seen-power `deathSame` axiom. -/
theorem populationDeathSame_evalDivisor_iff_seen {p : LongPar} {c : SeenKind → ℝ}
    (hc : ∀ k, 0 ≤ c k) (h1 : c (true, true) = 1)
    (d : (S : Type) → S → ℝ) (hd : ∀ (S : Type) (s : S), 0 < d S s) :
    PopulationDeathSame p c (fun S s _ => d S s) ↔
      SafeAgents.Births.AxiomSeenDeathSame p (weightedPower p.ξ c) := by
  constructor
  · intro h S F m ω l l' D s hω hm hl hs
    have e := h S F m ω l l' D s hω hm hl hs
    have hm' : Populated ((ω, l') ::ₘ m) :=
      hm.cons hω fun u => hs.power ▸ hl u
    have hm'' : Populated ((ω, l) ::ₘ m) := hm.cons hω hl
    rw [populationLowAt_evalDivisor_eq_scale_one hc h1 (d S) (hd S) F hm' s,
      populationLowAt_evalDivisor_eq_scale_one hc h1 (d S) (hd S) F hm'' s,
      populationLowAt_one_eq_seenAt hc h1 F hm' s,
      populationLowAt_one_eq_seenAt hc h1 F hm'' s] at e
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos (hd S s) _).ne' e
  · intro h S F m ω l l' D s hω hm hl hs
    have hm' : Populated ((ω, l') ::ₘ m) :=
      hm.cons hω fun u => hs.power ▸ hl u
    have hm'' : Populated ((ω, l) ::ₘ m) := hm.cons hω hl
    rw [populationLowAt_evalDivisor_eq_scale_one hc h1 (d S) (hd S) F hm' s,
      populationLowAt_evalDivisor_eq_scale_one hc h1 (d S) (hd S) F hm'' s,
      populationLowAt_one_eq_seenAt hc h1 F hm' s,
      populationLowAt_one_eq_seenAt hc h1 F hm'' s]
    rw [h S F m ω l l' D s hω hm hl hs]

/-- **The `deathSame` table line with an evaluation-only varying divisor.**
For nonnegative kind weights, full weight at `(now, there) = (1,1)`, and a
positive divisor `n s u = d s`, the counted over-time axiom holds exactly for
`c(1,0) = 1` and `c(0,1) = c(0,0)`. -/
theorem populationDeathSame_evalDivisor_iff_table {p : LongPar} {c : SeenKind → ℝ}
    (hc : ∀ k, 0 ≤ c k) (h1 : c (true, true) = 1)
    (d : (S : Type) → S → ℝ) (hd : ∀ (S : Type) (s : S), 0 < d S s) :
    PopulationDeathSame p c (fun S s _ => d S s) ↔
      c (true, false) = 1 ∧ c (false, true) = c (false, false) :=
  (populationDeathSame_evalDivisor_iff_seen hc h1 d hd).trans
    (SafeAgents.Births.deathSame_iff (hasWeights_weightedPower p.ξ c hc h1))

/-- The population long-term formula restricts to the finite `CountedTime`
formula on `populationOf`. -/
theorem populationLowFrom_populationOf {H : Type} [Fintype H] (F : Flow S)
    (p : LongPar) (c : SeenKind → ℝ) (n : S → S → ℝ) (ω : H → ℝ)
    (l : H → Life S) (s u : S) :
    populationLowFrom F p c n (populationOf ω l) s u =
      CountedTime.lowFrom F p (seenWeight c ω l) n
        (fun h u => (l h).power u) s u := by
  unfold populationLowFrom CountedTime.lowFrom
  congr 1
  funext v
  exact populationPresent_populationOf p.ξ p.η c n ω l s v

/-- The same restriction at the evaluation situation. -/
theorem populationLowAt_populationOf {H : Type} [Fintype H] (F : Flow S)
    (p : LongPar) (c : SeenKind → ℝ) (n : S → S → ℝ) (ω : H → ℝ)
    (l : H → Life S) (s : S) :
    populationLowAt F p c n (populationOf ω l) s =
      CountedTime.lowAt F p (seenWeight c ω l) n
        (fun h u => (l h).power u) s := by
  exact populationLowFrom_populationOf F p c n ω l s s

/-! ### Direct bridge to `OpenHier.countedLow` -/

variable {H A Ar ι : Type} {St : ι → Type}

/-- For lives whose powers are the hierarchy's `levelI` powers, the population
present formula is literally `OpenHier.countedLow` with situation-dependent
weights and divisor. -/
theorem countedLow_eq_populationPresent [Fintype H]
    (N : OpenHier H A Ar ι St) (c : SeenKind → ℝ)
    (n : Sit ι St → Sit ι St → ℝ) (ω : H → ℝ) (l : H → Life (Sit ι St))
    (ρ : Sit ι St → Ar → ℝ)
    (hpower : ∀ h u, (l h).power u = levelI N.par.ζ (N.V ρ h u)) (s u : Sit ι St) :
    N.countedLow (seenWeight c ω l) n ρ s u =
      populationPresent N.par.ξ N.par.η c n (populationOf ω l) s u := by
  rw [populationPresent_populationOf]
  have hI : (fun h u => (l h).power u) =
      (fun h u => levelI N.par.ζ (N.V ρ h u)) := by
    funext h u
    exact hpower h u
  rw [hI]
  exact (CountedTime.present_eq_countedLow N (seenWeight c ω l) n ρ s u).symm
