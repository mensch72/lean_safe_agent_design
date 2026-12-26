import Trial.AxiomPool.RecursionLemmas

/-!
# The pool of axioms: courses of events with chance (trial, for review)

Axioms on metrics that give a value to every situation of a course of events with chance (`Flow`),
with numbers of humans. A metric on prospects is such a metric through the prospect of the
situation (`onFlow`). No axiom is required. `p` are the numbers of a metric: `ξ` over the humans,
`η` over time, `θ` over chance; the metric of the published note has `θ = η`.

| Axiom | note's metric | `humansTimeChance` | `timeChanceHumans` | `timeHumansChance` |
|---|---|---|---|---|
| `AxiomTiming`: when chance is resolved | holds | holds | holds | holds |
| `AxiomPast`: only what can still come counts | holds | holds | holds | holds |
| `AxiomSameLater`: same ranking | holds | iff `θ = η` | iff `ξ = η = θ` | iff `ξ = η = θ` |
| `AxiomRecursion` | holds | iff `θ = η` | iff `ξ = η = θ` | iff `ξ = η = θ` |
| `AxiomCutHumans`: a cut | iff `ξ = η` | iff `ξ = η = θ` | iff `θ = η` | iff `ξ = η = θ` |

`AxiomRecursion` implies `AxiomSameLater` for every metric that meets `AxiomPast`
(`AxiomRecursion.sameLater`). The proofs that need examples are in `RecursionVerdicts.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. For review:
`FlowMetric`, `onFlow`, `IsMean` and the axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births Relation

namespace Pool

variable {S T H : Type} {L : LongMetric} {K : FlowMetric}

/-! ### The axioms -/

/-- the model in which every situation lasts for ever.

* `S`: the situations (implicit)

The result is a course of events in which nothing moves. -/
def stays : Flow S where
  next _ := 0
  edge _ := True
  rank _ := 0
  prob _ h := absurd trivial h
  wait_nonneg _ h := absurd trivial h
  lower _ h := absurd trivial h

/-- **It does not matter when chance is resolved**: if two situations give the same chances to the
same courses of everybody's powers, they have the same value.

* `K`: the metric

In the statement `x` and `y` are the lives of the same players in the two models. The result is a
proposition; it excludes recursions that sum up the next values with another exponent than the one
over time, which are known as recursive utility (this is not proved here). -/
def AxiomTiming (K : FlowMetric) : Prop := ∀ (S T H : Type) [Fintype H] (F : Flow S) (G : Flow T)
  (ω : H → ℝ) (x : H → S → ℝ) (y : H → T → ℝ) (s : S) (t : T),
  relabel (fun u h => x h u) (F.courses s) = relabel (fun u h => y h u) (G.courses t) →
  K S F (players ω x) s = K T G (players ω y) t

/-- **The past does not count**: two models that agree in everything that `s` can still lead to have
the same value at `s`.

* `K`: the metric

The result is a proposition; it excludes metrics that count what a human had before. -/
def AxiomPast (K : FlowMetric) : Prop := ∀ (S H : Type) [Fintype H] (F F' : Flow S) (ω : H → ℝ)
  (x x' : H → S → ℝ) (s : S), (∀ u, F.Reach s u → (F.edge u ↔ F'.edge u) ∧ F.next u = F'.next u ∧
    ∀ h, x h u = x' h u) → K S F (players ω x) s = K S F' (players ω x') s

/-- **The ranking stays the same over time**: if the world surely moves from `s` to `u`, two futures
after `u` rank from `s` as they rank from `u`. Reading: the same wait and the same powers of every
player at `s` in both models.

* `K`: the metric

The result is a proposition; it excludes `timeChanceHumans` and `timeHumansChance` unless all three
exponents agree. -/
def AxiomSameLater (K : FlowMetric) : Prop := ∀ (S H : Type) [Fintype H] [Nonempty H]
  (F F' : Flow S) (ω : H → ℝ) (x x' : H → S → ℝ) (d : ℝ) (s u : S), (∀ h, 0 < ω h) →
  ¬ F.edge s → ¬ F'.edge s → F.next s = Meas.pure (d, u) → F'.next s = Meas.pure (d, u) →
  (∀ h, x h s = x' h s) → (K S F (players ω x) s ≤ K S F' (players ω x') s ↔
    K S F (players ω x) u ≤ K S F' (players ω x') u)

/-- **What lies beyond a cut matters only through one value per human**: two models agree in a set
`A` of situations; wherever `A` is left, every human alone has the same value in both; then all
humans together have the same value in both, everywhere in `A`. Reading: a human's own value is the
metric for this human alone.

* `K`: the metric

The result is a proposition; it excludes `timeChanceHumans` with `θ ≠ η`. -/
def AxiomCutHumans (K : FlowMetric) : Prop := ∀ (S H : Type) [Fintype H] [Nonempty H]
  (F F' : Flow S) (ω : H → ℝ) (x x' : H → S → ℝ) (A : S → Prop), (∀ h, 0 < ω h) →
  (∀ s, A s → (F.edge s ↔ F'.edge s) ∧ F.next s = F'.next s ∧ ∀ h, x h s = x' h s) →
  (∀ s, A s → ¬ F.edge s → ∀ a ∈ (F.next s).support, ¬ A a.2 →
    ∀ h, K S F {(1, x h)} a.2 = K S F' {(1, x' h)} a.2) →
  ∀ s, A s → K S F (players ω x) s = K S F' (players ω x') s

/-- **A certainty equivalent**: a number that sums up a law of numbers.

* `M`: the summary

The result is a proposition. -/
structure IsMean (M : Meas ℝ ℝ → ℝ) : Prop where
  /-- a sure number is its own summary -/
  sure : ∀ a, M (Meas.pure a) = a
  /-- larger numbers in every outcome have no smaller summary -/
  mono : ∀ (Ω : Type) (ν : Meas ℝ Ω) (f g : Ω → ℝ), ν.IsProb → (∀ a ∈ ν.support, f a ≤ g a) →
    M (Meas.map f ν) ≤ M (Meas.map g ν)

/-- **A recursion with a certainty equivalent**: the value of a situation is a function of the power
there and of one number that sums up the values of the next situations. Reading: the wait `d` until
the next situation is sure, and the function may depend on it; "the power there" is the value if the
situation lasted for ever.

* `K`: the metric

The result is a proposition; it excludes `timeChanceHumans` and `timeHumansChance` unless all three
exponents agree. -/
def AxiomRecursion (K : FlowMetric) : Prop := ∃ (W : ℝ → ℝ → ℝ → ℝ) (M : Meas ℝ ℝ → ℝ), IsMean M ∧
  (∀ d a, 0 ≤ d → StrictMono (W d a)) ∧ ∀ (S : Type) (F : Flow S) (m : Population (S → ℝ)) (s : S)
    (d : ℝ) (ν : Meas ℝ S), Peopled m → ν.IsProb → ¬ F.edge s → 0 ≤ d →
    F.next s = Meas.map (Prod.mk d) ν →
    K S F m s = W d (K S stays m s) (M (Meas.map (K S F m) ν))

/-! ### Chance and the past -/

/-- **A metric that reads the situations only through the lives does not care when chance is
resolved.**

* `L`: a long-term power metric (implicit)
* `hL`: `ReadsStreams L`

The result is the axiom. -/
theorem timing_of (hL : ReadsStreams L) : AxiomTiming (onFlow L) :=
  fun S T H _ F G ω x y s t h => by
  have e : ∀ {S : Type} (μ : Prospect S) (x : H → S → ℝ), L S μ (players ω x) =
      L (H → ℝ) (relabel (fun u h => x h u) μ) (players ω fun h v => v h) := fun μ x => by
    rw [hL, pull, players, players, Multiset.map_map]
    rfl
  rw [onFlow, onFlow, e, h, ← e]

/-- **Who does not care when chance is resolved does not count the past.**

* `K`: the metric (implicit)
* `hK`: `AxiomTiming K`

The result is `AxiomPast K`. -/
theorem AxiomTiming.past (hK : AxiomTiming K) : AxiomPast K := by
  intro S H _ F F' ω x x' s h
  refine hK S S H F F' ω x x' s s ?_
  rw [← courses_congr s fun u hu => ⟨(h u hu).1, (h u hu).2.1⟩]
  refine Finsupp.mapDomain_congr fun c hc => ?_
  have k := fun u hu => (h u (sits_reach F s hc hu)).2.2
  clear hc
  induction c with
  | stay u => exact congrArg Course.stay (funext (k u (List.mem_singleton_self u)))
  | move d u c ih =>
    exact congrArg₂ (Course.move d) (funext (k u List.mem_cons_self))
      (ih fun v hv => k v (List.mem_cons_of_mem _ hv))

/-- **The metric of the published note, and all three orders, do not care when chance is resolved
and do not count the past**, for all numbers.

* `p`: the numbers

The result is both axioms for the three orders. -/
theorem timing_past (p : Exps) :
    (AxiomTiming (onFlow (humansTimeChance p)) ∧ AxiomPast (onFlow (humansTimeChance p))) ∧
    (AxiomTiming (onFlow (timeChanceHumans p)) ∧ AxiomPast (onFlow (timeChanceHumans p))) ∧
    (AxiomTiming (onFlow (timeHumansChance p)) ∧ AxiomPast (onFlow (timeHumansChance p))) :=
  ⟨⟨timing_of (htc_streams p), (timing_of (htc_streams p)).past⟩,
    ⟨timing_of (tch_streams p), (timing_of (tch_streams p)).past⟩,
    ⟨timing_of (thc_streams p), (timing_of (thc_streams p)).past⟩⟩

/-! ### The ranking stays, and recursions -/

/-- **A recursion with a certainty equivalent keeps the ranking over time**, whatever the metric is.

* `K`: the metric (implicit)
* `hP`: `Pool.AxiomPast K`
* `hK`: `AxiomRecursion K`; `hP`: `AxiomPast K`

The result is `AxiomSameLater K`. -/
theorem AxiomRecursion.sameLater (hK : AxiomRecursion K) (hP : AxiomPast K) :
    AxiomSameLater K := by
  obtain ⟨W, M, hM, hW, h⟩ := hK
  intro S H _ _ F F' ω x x' d s u hω he he' hn hn' hx
  have hd : 0 ≤ d := F.wait_nonneg s he (d, u) (by
    rw [hn, Finsupp.mem_support_iff, Meas.pure, Finsupp.single_eq_same]; exact one_ne_zero)
  have k : ∀ (F : Flow S) (x : H → S → ℝ), ¬ F.edge s → F.next s = Meas.pure (d, u) →
      K S F (players ω x) s = W d (K S stays (players ω x) s) (K S F (players ω x) u) :=
    fun F x he hn => by
      rw [h S F _ s d (Meas.pure u) (players_peopled hω x) (Meas.isProb_pure (K := ℝ) _) he hd
        (by rw [hn, map_sure]), map_sure, hM.sure]
  have e : K S stays (players ω x) s = K S stays (players ω x') s := hP S H _ _ ω x x' s
    fun v hv => ⟨Iff.rfl, rfl, by
      rcases ReflTransGen.cases_head hv with rfl | ⟨_, h', _⟩
      · exact hx
      · exact absurd trivial h'.1⟩
  rw [k F x he hn, k F' x' he' hn', e]
  exact (hW d _ hd).le_iff_le

/-- the metric of the published note at a situation with a sure wait.

* `S`: the situations (implicit)
* `F`: the flow of births and deaths
* `hm`, `hν`: `Pool.Peopled m`; `ν.IsProb`
* `p`: the numbers; `F`: the model
* `m`: the population (implicit), `hm`: somebody is there, with positive numbers
* `s`, `d`, `ν`: the situation, the wait and the law of the next one (implicit)
* `he`, `hn`: `s` is not at the edge, and `ν` is that law

The result is one step of the recursion. -/
theorem note_step (p : LongPar) (F : Flow S) {m : Population (S → ℝ)} (hm : Peopled m) {s : S}
    {d : ℝ} {ν : Meas ℝ S} (hν : ν.IsProb) (he : ¬ F.edge s)
    (hn : F.next s = Meas.map (Prod.mk d) ν) :
    lowOf p.η (onFlow (noteLong p) S F m s) = (1 - discExp p.r d) *
      lowOf p.η (onFlow (noteLong p) S stays m s) +
      discExp p.r d * Meas.expect ν fun u => lowOf p.η (onFlow (noteLong p) S F m u) := by
  simp only [onFlow, noteLong_eq_recursion _ p hm]
  rw [longLow_step he, hn, Meas.expect_map, longLow_edge (F := stays) trivial]
  dsimp only
  rw [Meas.expect_add_fun, expect_const, hν.2, ← smul_eq_mul (discExp p.r d),
    ← Meas.expect_smul_fun]
  simp only [smul_eq_mul]
  ring

/-- **The metric of the published note is a recursion with a certainty equivalent**, for all its
numbers.

* `p`: the numbers

The result is the axiom: the summary of the next values is the step over chance with the exponent
`η`. -/
theorem note_recursion (p : LongPar) : AxiomRecursion (onFlow (noteLong p)) := by
  refine ⟨fun d a b => levelL p.η ((1 - discExp p.r d) * lowOf p.η a + discExp p.r d * lowOf p.η b),
    fun ν => overChance p.η ν fun y => y, ⟨fun a => overChance_sure p.η_pos.ne' a _,
      fun Ω ν f g hν h => ?_⟩, fun d a hd b c hbc => ?_, fun S F m s d ν hm hν he hd hn => ?_⟩
  · rw [overChance_map, overChance_map]
    exact overChance_mono p.η_pos hν h
  · have h0 : ∀ b, 0 < (1 - discExp p.r d) * lowOf p.η a + discExp p.r d * lowOf p.η b := fun b =>
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (disc_le_one p.r_pos.le hd))
        (lowOf_pos _ _).le) (mul_pos (Real.exp_pos _) (lowOf_pos _ _))
    refine lt_of_not_ge fun h => ?_
    have h1 := (levelL_le_iff p.η_pos (h0 c) (h0 b)).1 h
    have h2 := mul_lt_mul_of_pos_left ((lowOf_lt_iff p.η_pos).2 hbc) (Real.exp_pos (-(p.r * d)))
    rw [discExp] at h1
    linarith
  · refine lowOf_inj p.η_pos.ne' ?_
    beta_reduce
    rw [note_step p F hm hν he hn, overChance_map, lowOf_levelL p.η_pos.ne',
      lowOf_overChance p.η_pos.ne' hν]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (disc_le_one p.r_pos.le hd))
      (lowOf_pos _ _).le) (mul_pos (Real.exp_pos _) (lowOf_pos _ _))

/-- **The metric of the published note keeps the ranking over time**, for all its numbers.

* `p`: the numbers

The result is the axiom. -/
theorem note_sameLater (p : LongPar) : AxiomSameLater (onFlow (noteLong p)) :=
  (note_recursion p).sameLater (timing_past (noteExps p)).1.2

/-- if all three exponents agree, both orders over the time of lives give the metric of the
published note.

* `S`: the situations (implicit)
* `h`, `h'`: `p.ξ = p.η`; `p.θ = p.η`
* `p`: the numbers (implicit), `h`, `h'`: `ξ = η` and `θ = η`
* `μ`, `m`, `hμ`, `hm`: a prospect and a population with somebody in it (implicit)

The result is the two equalities. -/
theorem linear_agree {p : Exps} (h : p.ξ = p.η) (h' : p.θ = p.η) {μ : Prospect S}
    {m : Population (S → ℝ)} (hμ : μ.Ok) (hm : Peopled m) :
    timeChanceHumans p S μ m = noteLong p.long S μ m ∧
      timeHumansChance p S μ m = noteLong p.long S μ m := by
  rw [← htc_eq_note h', htc_eq_thc h hμ hm, tch_eq_thc (h.trans h'.symm) hμ hm]
  exact ⟨rfl, rfl⟩

/-- a metric that agrees with the metric of the published note is a recursion, too.

* `L`: a long-term power metric (implicit)
* `p`: the numbers
* `h`: the two agree on prospects and on populations with somebody in them

The result is the axiom. -/
theorem recursion_congr (p : LongPar) (h : ∀ (S : Type) (μ : Prospect S) (m : Population (S → ℝ)),
    μ.Ok → Peopled m → L S μ m = noteLong p S μ m) : AxiomRecursion (onFlow L) := by
  obtain ⟨W, M, hM, hW, hr⟩ := note_recursion p
  refine ⟨W, M, hM, hW, fun S F m s d ν hm hν he hd hn => ?_⟩
  have e : ∀ F : Flow S, onFlow L S F m = onFlow (noteLong p) S F m := fun F =>
    funext fun s => h S _ m (courses_ok F s) hm
  rw [e, e]
  exact hr S F m s d ν hm hν he hd hn

end Pool

end SafeAgents
