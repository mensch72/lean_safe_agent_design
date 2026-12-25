import Trial.Steer.StrategicSupp

/-!
# Trial: independent behaviours on the strategic setting (plan task 4.5, part (A))

**Independence on the record** (`CellsIndep`).  The steerability note asks in Propositions 8(b) and
9(c) that the behaviours `(b_r)_r` are independent under every pure strategy.  A `StratSetting`
records a behaviour only through the robot's cells, so the hypothesis reads: under every listed
strategy the probability of a conjunction of one cell of each robot is the product of the
probabilities of the cells.  It follows from the independence of the behaviours themselves
(`cellsIndep_of_behavioursIndep`), and every product fleet has it (`cellsIndep_prod`).
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Independence of the behaviours -/

/-- **The behaviours are independent under every pure strategy** (the hypothesis of Prop. 8(b)),
as far as the record of the setting shows them: for every listed strategy `σ` and every choice of
one cell `c_r` of each robot, `P_σ(⋂_r c_r) = ∏_r P_σ(c_r)`.  For cells that partition the outcomes
this says that the cells which the robots show are independent random variables.  It follows from
the independence of the behaviours themselves (`cellsIndep_of_behavioursIndep`).

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`: the arithmetic of the scalars
* `s`: the setting

The result is that proposition. -/
def CellsIndep {K : Type} [Field K] (s : StratSetting K Str Ω) : Prop :=
  ∀ σ ∈ s.strats, ∀ cs ∈ s.robots.sections,
    s.prob σ (fun ω => cs.all fun c => c ω) = (cs.map (s.prob σ)).prod

/-- **behaviours `β_1(ω), …, β_n(ω)` are independent under a law**: for every choice of one event
`e_r` on the behaviours for each robot, the probability that all `β_r(ω)` lie in their `e_r` is the
product of the probabilities.

* `K`: the scalars
* `Ω`: the outcomes
* `Bh`: the behaviours
* `[Field K]`: the arithmetic of the scalars
* `d`: the law of the outcome
* `βs`: the behaviour maps of the robots

The result is that proposition.  The choice of the events is a list `ps` of pairs of a behaviour
map and an event; the first components are `βs`. -/
def BehavioursIndep {K Bh : Type} [Field K] (d : FinDist K Ω) (βs : List (Ω → Bh)) : Prop :=
  ∀ ps : List ((Ω → Bh) × (Bh → Bool)), ps.map Prod.fst = βs →
    (d.filter fun ω => ps.all fun p => p.2 (p.1 ω)).mass
      = (ps.map fun p => (d.filter fun ω => p.2 (p.1 ω)).mass).prod

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **independent behaviours give independent cells.**  If the robots' cells are partitions of the
behaviours read through behaviour maps (`cellsOf`, as in `StratSetting.ofForm`), and the behaviours
are independent under every listed strategy, then `CellsIndep` holds.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `Bh`: the behaviours
* `[Field K]`: the arithmetic of the scalars
* `s`: the setting
* `rs`: the robots, each a behaviour map and a list of cells of behaviours
* `hr`: the hypothesis that these are the robots of `s`
* `h`: the hypothesis that the behaviours are independent under every listed strategy

The result is `CellsIndep s`. -/
theorem cellsIndep_of_behavioursIndep {Bh : Type} (s : StratSetting K Str Ω)
    (rs : List ((Ω → Bh) × List (Bh → Bool)))
    (hr : s.robots = rs.map fun r => cellsOf r.1 r.2)
    (h : ∀ σ ∈ s.strats, BehavioursIndep (s.law σ) (rs.map Prod.fst)) : CellsIndep s := by
  have key : ∀ (rs : List ((Ω → Bh) × List (Bh → Bool))),
      ∀ cs ∈ (rs.map fun r => cellsOf r.1 r.2).sections,
        ∃ ps : List ((Ω → Bh) × (Bh → Bool)), ps.map Prod.fst = rs.map Prod.fst ∧
          cs = ps.map fun p => p.2 ∘ p.1 := by
    intro rs
    induction rs with
    | nil =>
      intro cs hcs
      exact ⟨[], rfl, by simpa using hcs⟩
    | cons r rs ih =>
      intro cs hcs
      rw [List.map_cons, List.sections] at hcs
      obtain ⟨cs', hcs', h1⟩ := List.mem_flatMap.1 hcs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h1
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc
      obtain ⟨ps, hps, rfl⟩ := ih cs' hcs'
      exact ⟨(r.1, e) :: ps, by simp [hps], rfl⟩
  intro σ hσ cs hcs
  rw [hr] at hcs
  obtain ⟨ps, hps, rfl⟩ := key rs cs hcs
  have h1 := h σ hσ ps hps
  simp only [List.all_map, List.map_map]
  exact h1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **every product fleet has independent cells**, if the laws of its components have mass 1.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`: the arithmetic of the scalars
* `ss`: the component settings, each read through its first robot
* `hm`: the hypothesis that the laws of the listed strategies have mass 1

The result is `CellsIndep (prod ss)`. -/
theorem cellsIndep_prod (ss : List (StratSetting K Str Ω))
    (hm : ∀ s ∈ ss, ∀ σ ∈ s.strats, (s.law σ).mass = 1) :
    CellsIndep (StratSetting.prod ss) := by
  intro σs hσs cs hcs
  have h : (StratSetting.prod ss).robots
      = (ss.map fun s => s.robots.headD []).mapIdx fun i l => l.map (coordCell i) := by
    rw [List.mapIdx_eq_zipIdx_map, List.zipIdx_map, List.map_map]
    show (ss.mapIdx fun i s => (s.robots.headD []).map (coordCell i)) = _
    rw [List.mapIdx_eq_zipIdx_map]
    rfl
  rw [h, sections_mapIdx_map] at hcs
  obtain ⟨cs₀, hcs₀, rfl⟩ := List.mem_map.1 hcs
  have hlen : cs₀.length = ss.length := by simpa using List.mem_sections_length hcs₀
  have hσl : σs.length = ss.length := by simpa using List.mem_sections_length hσs
  have h1 : (StratSetting.prod ss).prob σs (prodEvent cs₀)
      = (List.zipWith (fun d c => (d.filter c).mass)
          (List.zipWith (fun s σ => s.law σ) ss σs) cs₀).prod :=
    mass_seqLaw_prodEvent _ _ (by rw [List.length_zipWith, hσl, min_self, hlen])
  refine h1.trans (congrArg List.prod (List.ext_getElem? fun i => ?_))
  rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_zipWith, List.getElem?_zipWith]
  cases hs : ss[i]? with
  | none =>
    have : cs₀[i]? = none := by
      rw [List.getElem?_eq_none_iff] at hs ⊢
      omega
    simp [this]
  | some s =>
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hs
    have hσi : σs[i]? = some σs[i] := List.getElem?_eq_getElem (by omega)
    have hci : cs₀[i]? = some cs₀[i] := List.getElem?_eq_getElem (by omega)
    rw [hσi, hci]
    exact congrArg some (prob_coordCell ss hm i s hs _ σs hσs _ hσi).symm

end Field

end Steerability

end SafeAgents
