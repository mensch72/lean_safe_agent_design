import Trial.AxiomPool.OwnTrade

/-!
# Own long-term power, humans who are not concerned, and numbers (trial, for review)

Three axioms on the step over the humans.

* `AxiomPareto`: the metric reads the lives only through each human's own long-term power, and rises
  with it. If nobody has less own long-term power, the value is not smaller; if in addition some
  human has more, it is larger. The two sides may be different worlds. A human's own long-term power
  is read as the metric itself sees it: its value for the world with one such human (`alone`).
* `AxiomUnconcerned`: which of two versions of the lives of some humans has the larger value does
  not depend on the lives of the other humans, as long as these are the same in both versions.
* `AxiomReplication`: with `k` times as many humans of every kind, the value changes by `−c log₂ k`
  with one constant `c`. So such a multiplication changes no comparison
  (`AxiomReplication.le_iff`).

**Verdicts** (`note`: the metric of the published note, which is `humansTimeChance` with `θ = η`):

| | `note` | `humansTimeChance` | `timeHumansChance` | `timeChanceHumans` |
|---|---|---|---|---|
| `AxiomPareto` | iff `ξ = η` | iff `ξ = η = θ` | iff `ξ = θ` | holds |
| `AxiomUnconcerned` | iff `ξ = η` | iff `ξ = η = θ` | iff `ξ = θ` | holds |
| `AxiomReplication` | holds, `c = 1/ξ` | holds, `c = 1/ξ` | holds, `c = 1/ξ` | holds, `c = 1/ξ` |

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `lives`, `scale` and the three axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type}

/-! ### Each human's own long-term power decides -/

/-- **The population with given lives.**

* `X`: the kinds of humans (implicit)
* `S`: the situations (implicit)
* `n`: how many humans there are of each kind
* `f`: the life of each kind

The result: the same numbers of humans, now with their lives. -/
def lives {X S : Type} (n : Population X) (f : X → S → ℝ) : Population (S → ℝ) :=
  n.map fun q => (q.1, f q.2)

/-- positive numbers of humans stay positive if only the kinds change.

* `hn`: `Lives.PosNumbers n`
* `X`, `Y`: the kinds (implicit)
* `n`: the population (implicit), `hn`: positive numbers
* `f`: the change of the kinds

The result: the numbers are positive afterwards. -/
theorem posNumbers_map {X Y : Type} {n : Population X} (hn : PosNumbers n) (f : X → Y) :
    PosNumbers (n.map fun q => (q.1, f q.2)) := fun q hq => by
  obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.1 hq
  exact hn q' hq'

/-- **Each human's own long-term power decides, and more is better for the metric.**

* `L`: the metric; it also says what a human's own long-term power is (`alone`)

The result is a proposition: for all prospects `μ` and `μ'`, which may be of different worlds, and
the same humans `n` in both, with the lives `f` and `f'`: if nobody's own long-term power is
smaller in the second, the value is not smaller; if also some human's own long-term power is
larger, the value is larger. -/
def AxiomPareto (L : LongMetric) : Prop :=
  ∀ (X S S' : Type) (μ : Prospect S) (μ' : Prospect S') (n : Population X) (f : X → S → ℝ)
    (f' : X → S' → ℝ), μ.Ok → μ'.Ok → Peopled n →
    (∀ q ∈ n, alone L μ (f q.2) ≤ alone L μ' (f' q.2)) →
      L S μ (lives n f) ≤ L S' μ' (lives n f') ∧
        ((∃ q ∈ n, alone L μ (f q.2) < alone L μ' (f' q.2)) →
          L S μ (lives n f) < L S' μ' (lives n f'))

/-- a metric that agrees with one that has `AxiomPareto` has it.

* `L`, `L'`: the metrics (implicit)
* `h`: the axiom for `L`
* `hs`: `L'` agrees with `L`

The result is the axiom for `L'`. -/
theorem AxiomPareto.same {L L' : LongMetric} (h : AxiomPareto L) (hs : Same L' L) :
    AxiomPareto L' := fun X S S' μ μ' n f f' hμ hμ' hn h1 => by
  have e : L' S μ (lives n f) = L S μ (lives n f) := hs S μ _ hμ (hn.map f)
  have e' : L' S' μ' (lives n f') = L S' μ' (lives n f') := hs S' μ' _ hμ' (hn.map f')
  rw [e, e']
  simp only [hs.alone hμ, hs.alone hμ'] at h1 ⊢
  exact h X S S' μ μ' n f f' hμ hμ' hn h1

/-- `AxiomPareto` implies `AxiomOwnTrade`: a change of a life that keeps the own long-term power
changes nothing.

* `L`: the metric (implicit)
* `h`: the axiom

The result is `AxiomOwnTrade`. -/
theorem AxiomPareto.ownTrade {L : LongMetric} (h : AxiomPareto L) : AxiomOwnTrade L :=
  fun S μ ω x x' m hμ hω hm e => by
    -- the group is `none`, everybody else is `some` of the own life
    let n : Population (Option (S → ℝ)) := (ω, none) ::ₘ m.map fun q => (q.1, some q.2)
    have hn : Peopled n := peopled_cons hω none (posNumbers_map hm some)
    have hf : ∀ z : S → ℝ, lives n (fun o => o.getD z) = (ω, z) ::ₘ m := fun z => by
      simp only [lives, n, Multiset.map_cons, Multiset.map_map, Function.comp_def,
        Option.getD_none, Option.getD_some, Prod.mk.eta, Multiset.map_id']
    have hle : ∀ z z' : S → ℝ, alone L μ z = alone L μ z' →
        L S μ ((ω, z) ::ₘ m) ≤ L S μ ((ω, z') ::ₘ m) := fun z z' e => by
      have := (h _ S S μ μ n (fun o => o.getD z) (fun o => o.getD z') hμ hμ hn fun q _ => by
        obtain ⟨_, _ | w⟩ := q
        exacts [e.le, le_rfl]).1
      rwa [hf, hf] at this
    exact le_antisymm (hle x x' e) (hle x' x e.symm)

/-- **First over time, then over chance, then over the humans: `AxiomPareto` holds**, for all
numbers of the family.

* `p`: the numbers

The result is the axiom. -/
theorem tch_pareto (p : Exps) : AxiomPareto (timeChanceHumans p) :=
  fun X S S' μ μ' n f f' _ _ hn h => by
    simp only [alone, single_tch] at h ⊢
    have e : ∀ {T : Type} (ν : Prospect T) (g : X → T → ℝ),
        timeChanceHumans p T ν (lives n g) =
          overHumans p.ξ (n.map fun q => (q.1, ownPower p ν (g q.2))) := fun ν g => by
      rw [lives, timeChanceHumans, Multiset.map_map]
      rfl
    have hP := hn.map fun x => ownPower p μ (f x)
    have hP' := hn.map fun x => ownPower p μ' (f' x)
    have hle : ∀ q ∈ n, q.1 * lowOf p.ξ (ownPower p μ' (f' q.2)) ≤
        q.1 * lowOf p.ξ (ownPower p μ (f q.2)) := fun q hq =>
      mul_le_mul_of_nonneg_left ((lowOf_le p.ξ_pos).2 (h q hq)) (hn.pos q hq).le
    rw [e, e, overHumans_le p.ξ_pos hP hP', overHumans_lt p.ξ_pos hP hP', aggLow, aggLow,
      Multiset.map_map, Multiset.map_map]
    refine ⟨Multiset.sum_map_le_sum_map _ _ hle, fun ⟨q, hq, hlt⟩ => ?_⟩
    exact Multiset.sum_lt_sum hle
      ⟨q, hq, mul_lt_mul_of_pos_left ((lowOf_lt_iff p.ξ_pos).2 hlt) (hn.pos q hq)⟩

/-- **First over the humans: `AxiomPareto` holds exactly for `ξ = η = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem htc_pareto_iff (p : Exps) : AxiomPareto (humansTimeChance p) ↔ p.ξ = p.η ∧ p.ξ = p.θ :=
  ⟨fun h => (htc_ownTrade_iff p).1 h.ownTrade,
    fun h => (tch_pareto p).same (tch_same_htc h.1 h.2).symm⟩

/-- **First over time, then over the humans: `AxiomPareto` holds exactly for `ξ = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem thc_pareto_iff (p : Exps) : AxiomPareto (timeHumansChance p) ↔ p.ξ = p.θ :=
  ⟨fun h => (thc_ownTrade_iff p).1 h.ownTrade, fun h => (tch_pareto p).same (thc_same_tch h)⟩

/-! ### Humans who are not concerned -/

/-- **Humans whose lives are the same in both versions do not matter for the comparison.**

* `L`: the metric

The result is a proposition: for every prospect, two versions `m` and `m'` of the humans who are
concerned, others `n` who are not, and two possibilities `f` and `f'` for the lives of the others:
beside `f`, the value with `m` is at most that with `m'` exactly if this is so beside `f'`. -/
def AxiomUnconcerned (L : LongMetric) : Prop :=
  ∀ (X S : Type) (μ : Prospect S) (m m' : Population (S → ℝ)) (n : Population X)
    (f f' : X → S → ℝ), μ.Ok → Peopled m → Peopled m' → PosNumbers n →
    (L S μ (m + lives n f) ≤ L S μ (m' + lives n f) ↔
      L S μ (m + lives n f') ≤ L S μ (m' + lives n f'))

/-- a metric that agrees with one that has `AxiomUnconcerned` has it.

* `L`, `L'`: the metrics (implicit)
* `h`: the axiom for `L`
* `hs`: `L'` agrees with `L`

The result is the axiom for `L'`. -/
theorem AxiomUnconcerned.same {L L' : LongMetric} (h : AxiomUnconcerned L) (hs : Same L' L) :
    AxiomUnconcerned L' := fun X S μ m m' n f f' hμ hm hm' hn => by
  have e : ∀ {k : Population (S → ℝ)} (g : X → S → ℝ), Peopled k →
      L' S μ (k + lives n g) = L S μ (k + lives n g) := fun g hk =>
    hs S μ _ hμ (hk.add (posNumbers_map hn g))
  rw [e f hm, e f hm', e f' hm, e f' hm']
  exact h X S μ m m' n f f' hμ hm hm' hn

/-- **First over time, then over chance, then over the humans: `AxiomUnconcerned` holds**, for all
numbers of the family.

* `p`: the numbers

The result is the axiom. -/
theorem tch_unconcerned (p : Exps) : AxiomUnconcerned (timeChanceHumans p) :=
  fun X S μ m m' n f f' _ hm hm' hn => by
    have e : ∀ {k k' : Population (S → ℝ)} (g : X → S → ℝ), Peopled k → Peopled k' →
        (timeChanceHumans p S μ (k + lives n g) ≤ timeChanceHumans p S μ (k' + lives n g) ↔
          aggLow p.ξ (k'.map fun q => (q.1, ownPower p μ q.2)) ≤
            aggLow p.ξ (k.map fun q => (q.1, ownPower p μ q.2))) := fun g hk hk' => by
      have hP := fun {k : Population (S → ℝ)} (hk : Peopled k) =>
        (hk.add (posNumbers_map hn g)).map fun z : S → ℝ => ownPower p μ z
      refine (overHumans_le p.ξ_pos (hP hk) (hP hk')).trans ?_
      rw [Multiset.map_add, Multiset.map_add, aggLow_add, aggLow_add, add_le_add_iff_right]
    rw [e f hm hm', e f' hm hm']

/-- by moments, `AxiomUnconcerned` needs that the two exponents agree. The two versions are a life
and its mirror image; beside a human with a steady life they are equally good, beside a human with
the first life only for `ξ = ζ`.

* `L`, `ξ`, `ζ`, `μ`: the metric, the exponents and the world (implicit)
* `h`: the axiom
* `hL`: the metric is by moments in this world
* `hμ`: the world is a probability law without negative times
* `hξ`, `hζ`: the exponents are positive

The result is `ξ = ζ`. -/
theorem AxiomUnconcerned.eq_of_byMoments {L : LongMetric} {ξ ζ : ℝ} {μ : Prospect Bool}
    (h : AxiomUnconcerned L) (hL : ByMoments L ξ ζ μ) (hμ : μ.Ok) (hξ : 0 < ξ) (hζ : 0 < ζ) :
    ξ = ζ := by
  have h1 := fun x : Bool → ℝ => peopled_cons (one_pos : (0 : ℝ) < 1) x posNumbers_zero
  have e : ∀ x y : Bool → ℝ, ((1, x) ::ₘ 0 : Population (Bool → ℝ)) +
      lives ((1, ()) ::ₘ 0) (fun _ => y) = (1, x) ::ₘ (1, y) ::ₘ 0 := fun x y => by
    rw [lives, Multiset.map_cons, Multiset.map_zero, Multiset.cons_add, zero_add]
  -- beside the steady life `two 0 0`, the two versions have the same value
  have h2 : L Bool μ ((1, two 0 1) ::ₘ (1, two 0 0) ::ₘ 0) =
      L Bool μ ((1, two 1 0) ::ₘ (1, two 0 0) ::ₘ 0) := by
    obtain ⟨k, -, hk⟩ := hL
    refine lowOf_inj hζ.ne' ?_
    rw [hk _ (peopled_cons one_pos _ (h1 _).pos), hk _ (peopled_cons one_pos _ (h1 _).pos)]
    simp only [aggLow_two, two_false, two_true]
    rw [add_comm ((lowOf ξ 0 + lowOf ξ 0) ^ (ζ / ξ))]
  have h3 := fun x x' : Bool → ℝ => h Unit Bool μ ((1, x) ::ₘ 0) ((1, x') ::ₘ 0) ((1, ()) ::ₘ 0)
    (fun _ => two 0 0) (fun _ => two 0 1) hμ (h1 x) (h1 x')
    (peopled_cons one_pos () posNumbers_zero).pos
  simp only [e] at h3
  exact eq_of_mirror hL hξ hζ zero_ne_one
    (le_antisymm ((h3 _ _).1 h2.le) ((h3 _ _).1 h2.ge))

/-- **First over the humans: `AxiomUnconcerned` holds exactly for `ξ = η = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem htc_unconcerned_iff (p : Exps) :
    AxiomUnconcerned (humansTimeChance p) ↔ p.ξ = p.η ∧ p.ξ = p.θ :=
  ⟨fun h => ⟨h.eq_of_byMoments (htc_clock p) (pure_ok (clock_ok p.r_pos)) p.ξ_pos p.η_pos,
    h.eq_of_byMoments (htc_coin p) coin_ok p.ξ_pos p.θ_pos⟩,
    fun h => (tch_unconcerned p).same (tch_same_htc h.1 h.2).symm⟩

/-- **First over time, then over the humans: `AxiomUnconcerned` holds exactly for `ξ = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem thc_unconcerned_iff (p : Exps) : AxiomUnconcerned (timeHumansChance p) ↔ p.ξ = p.θ :=
  ⟨fun h => h.eq_of_byMoments (thc_coin p) coin_ok p.ξ_pos p.θ_pos,
    fun h => (tch_unconcerned p).same (thc_same_tch h)⟩

/-! ### Numbers of humans -/

/-- **`k` times as many humans of every kind.**

* `X`: the lives or powers (implicit)
* `k`: the factor
* `m`: the population

The result: the same population with every number of humans multiplied by `k`. -/
noncomputable def scale {X : Type} (k : ℝ) (m : Population X) : Population X :=
  m.map fun q => (k * q.1, q.2)

/-- **With `k` times as many humans of every kind the value changes by `−c log₂ k`**, with one
constant `c` for all worlds and populations.

* `L`: the metric

The result is a proposition: there is such a constant `c`. -/
def AxiomReplication (L : LongMetric) : Prop :=
  ∃ c : ℝ, ∀ (S : Type) (μ : Prospect S) (m : Population (S → ℝ)) (k : ℝ), μ.Ok → Peopled m →
    0 < k → L S μ (scale k m) = L S μ m - c * Real.logb 2 k

/-- with `AxiomReplication`, `k` times as many humans on both sides change no comparison.

* `hμ`: the world is a probability law without negative times
* `hμ'`, `hm`, `hm'`, `hk`: `μ'.Ok`; `Pool.Peopled m`; `Pool.Peopled m'`; `0 < k`
* `L`: the metric (implicit)
* `h`: the axiom
* `S`, `S'`, `μ`, `μ'`: two worlds and prospects (implicit), `hμ`, `hμ'`: probability laws without
  negative times
* `m`, `m'`: two populations (implicit), `hm`, `hm'`: somebody is there
* `k`: the factor (implicit), `hk`: positive

The result is the equivalence of the two comparisons. -/
theorem AxiomReplication.le_iff {L : LongMetric} (h : AxiomReplication L) {S S' : Type}
    {μ : Prospect S} {μ' : Prospect S'} (hμ : μ.Ok) (hμ' : μ'.Ok) {m : Population (S → ℝ)}
    {m' : Population (S' → ℝ)} (hm : Peopled m) (hm' : Peopled m') {k : ℝ} (hk : 0 < k) :
    L S μ (scale k m) ≤ L S' μ' (scale k m') ↔ L S μ m ≤ L S' μ' m' := by
  obtain ⟨c, h⟩ := h
  rw [h S μ m k hμ hm hk, h S' μ' m' k hμ' hm' hk, sub_le_sub_iff_right]

/-- the step over the humans with `k` times as many humans.

* `hk`, `hn`: `0 < k`; `Pool.Peopled n`
* `X`: the kinds (implicit)
* `ξ`: the exponent (implicit)
* `k`: the factor (implicit), `hk`: positive
* `n`: the population (implicit), `hn`: somebody is there
* `f`: the powers

The result: the value changes by `−(1/ξ) log₂ k`. -/
theorem overHumans_scale {X : Type} {ξ : ℝ} {k : ℝ} (hk : 0 < k) {n : Population X}
    (hn : Peopled n) (f : X → ℝ) : overHumans ξ ((scale k n).map fun q => (q.1, f q.2)) =
      overHumans ξ (n.map fun q => (q.1, f q.2)) + -(1 / ξ * Real.logb 2 k) := by
  have h1 := aggLow_pos ξ (hn.map f).ne (hn.map f).pos
  have e : aggLow ξ ((scale k n).map fun q => (q.1, f q.2)) =
      k * aggLow ξ (n.map fun q => (q.1, f q.2)) := by
    simp only [aggLow, scale, Multiset.map_map, Function.comp_def, mul_assoc]
    exact Multiset.sum_map_mul_left
  show levelL ξ (aggLow ξ _) = levelL ξ (aggLow ξ _) + _
  rw [e, levelL_mul ξ hk h1, levelL]
  ring

/-- **With `k` times as many humans of every kind each of the three orders changes by
`−(1/ξ) log₂ k`**, for all numbers.

* `hμ`: the world is a probability law without negative times
* `hm`, `hk`: `Pool.Peopled m`; `0 < k`
* `p`: the numbers
* `S`: the situations (implicit)
* `μ`: the prospect (implicit), with `hμ`: proper
* `m`: the population (implicit), with `hm`: somebody is there, and the numbers are positive
* `k`: the factor (implicit), with `hk`: positive

The result is the equation for each order. -/
theorem orders_replication_by (p : Exps) {S : Type} {μ : Prospect S} {m : Population (S → ℝ)}
    {k : ℝ} (hμ : μ.Ok) (hm : Peopled m) (hk : 0 < k) :
    humansTimeChance p S μ (scale k m) = humansTimeChance p S μ m - 1 / p.ξ * Real.logb 2 k ∧
      timeHumansChance p S μ (scale k m) = timeHumansChance p S μ m - 1 / p.ξ * Real.logb 2 k ∧
      timeChanceHumans p S μ (scale k m) =
        timeChanceHumans p S μ m - 1 / p.ξ * Real.logb 2 k := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := fun s => overHumans_scale (ξ := p.ξ) hk hm fun x : S → ℝ => x s
    refine Eq.trans ?_ (overChance_shift p.θ_pos.ne' hμ.prob _ _)
    refine overChance_congr fun c hc => ?_
    rw [← overTime_shift p _ _ (hμ.timed c hc)]
    exact congrArg (overTime p.η p.r p.κ · c) (funext h1)
  · refine Eq.trans ?_ (overChance_shift p.θ_pos.ne' hμ.prob _ _)
    exact overChance_congr fun c _ =>
      overHumans_scale (ξ := p.ξ) hk hm fun x : S → ℝ => overTime p.η p.r p.κ x c
  · exact overHumans_scale (ξ := p.ξ) hk hm fun x : S → ℝ => ownPower p μ x

/-- **All three orders have `AxiomReplication`**, with the constant `1/ξ` (`orders_replication_by`),
for all numbers.

* `p`: the numbers

The result is the axiom for the three orders. -/
theorem orders_replication (p : Exps) : AxiomReplication (humansTimeChance p) ∧
    AxiomReplication (timeHumansChance p) ∧ AxiomReplication (timeChanceHumans p) :=
  ⟨⟨1 / p.ξ, fun _ _ _ _ hμ hm hk => (orders_replication_by p hμ hm hk).1⟩,
    ⟨1 / p.ξ, fun _ _ _ _ hμ hm hk => (orders_replication_by p hμ hm hk).2.1⟩,
    ⟨1 / p.ξ, fun _ _ _ _ hμ hm hk => (orders_replication_by p hμ hm hk).2.2⟩⟩

/-- **The metric of the published note**: `AxiomPareto` and `AxiomUnconcerned` hold exactly for
`ξ = η`, and `AxiomReplication` holds for all its numbers.

* `p`: the numbers `ξ`, `η`, `κ`, `r`

The result is the three verdicts. -/
theorem noteLong_acrossHumans (p : LongPar) : (AxiomPareto (noteLong p) ↔ p.ξ = p.η) ∧
    (AxiomUnconcerned (noteLong p) ↔ p.ξ = p.η) ∧ AxiomReplication (noteLong p) :=
  ⟨(htc_pareto_iff (noteExps p)).trans ⟨And.left, fun h => ⟨h, h⟩⟩,
    (htc_unconcerned_iff (noteExps p)).trans ⟨And.left, fun h => ⟨h, h⟩⟩,
    (orders_replication (noteExps p)).1⟩

end Pool

end SafeAgents
