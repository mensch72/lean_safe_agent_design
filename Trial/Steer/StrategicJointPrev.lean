import Trial.Steer.StrategicJoint
import Trial.Steer.StrategicProps

/-!
# Trial: Proposition 9(b), (c) of the steerability note, general settings (plan task 4.5, part (A))

Prevention goals of a fleet, on any setting that satisfies its laws at the outcomes that occur
(`StratSetting.WFSupp`).  Product fleets and independent behaviours are in
`Trial/Steer/StrategicJointPrevProd.lean`, the examples in `Trial/Steer/StrategicJointPrevEx.lean`,
part (a) of the proposition (the union goal set) in `Trial/Steer/StrategicProps.lean`.

* **The two goal sets.**  The *joint-cell* goals keep the joint behaviour out of a joint cell
  `c = ∏_r c_r`; their capability is `s.prevCap` of the cells `jointCells s`, and `S_R` is
  `jointSteer`.  The *simultaneous* goals `simGoals s` keep every robot out of its cell at once;
  their capability is `q^∧(c) = s.cap` of these events, and `S^∧_R` is `simSteer`.
* **Part (b)**: `q(c) ≥ q(c_r)` for every robot `r` (`prop9b_cap`), and
  `S_R ≥ −ζ′ log₂(1 + D_r ∏_{r' ≠ r} k_{r'})` (`prop9b`; `prop9b_count` without logarithms).
* **Part (c)**: `q^∧(c) ≤ q(c_r)` for every robot `r` (`prop9c_cap`), and `S^∧_R ≤ S_r`, hence
  `S^∧_R ≤ min_r S_r` (`prop9c`; `prop9c_count` without logarithms).
* **The limit `ζ′ → 0`.**  `steer ζ′ caps` tends to `steerMin caps`, the logarithm of the least
  capability (`steer_tendsto_steerMin`, Prop. 1(c)), so the note's claims for `ζ′ → 0` are claims on
  `steerMin`.  That of (b) is `S_R ≥ max_r S_r` (`prop9b_min`, and as a statement on the limits
  `prop9b_limit`).
* **Positivity.**  The note sets `S = −∞` where a capability is 0.  Here the capabilities on the
  smaller side of an inequality are assumed positive; in (b) those of robot `r`, in (c) those of
  the simultaneous goals.
-/

namespace SafeAgents

namespace Steerability

open StratSetting Filter Topology

variable {K : Type}

variable {Str Ω : Type}

/-! ### The goal sets and their steerabilities -/

/-- **the simultaneous prevention goals** (§7, before Prop. 9): for every choice of one cell `c_r`
of each robot, the event that every robot is out of its cell, `b_r ∉ c_r` for all `r`.

* `K`, `Str`, `Ω`: the scalars, the strategies and the outcomes of `s`
* `s`: the setting

The result is the list of these events; the capability `q^∧(c)` of the note is `s.cap` of them. -/
def simGoals (s : StratSetting K Str Ω) : List (Ω → Bool) :=
  s.robots.sections.map fun cs ω => cs.all fun c => !c ω

noncomputable section Real

/-- **Candidate (decision 16).**  `S_R` (§7, before Prop. 9): the steerability functional on the
joint-cell prevention goals.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ'`: the parameter of the functional
* `s`: the setting over ℝ

The result is the real number `steer ζ′ [q(c) | c ∈ jointCells s]`. -/
def jointSteer (ζ' : ℝ) (s : StratSetting ℝ Str Ω) : ℝ := steer ζ' ((jointCells s).map s.prevCap)

/-- **Candidate (decision 16).**  `S^∧_R` (§7, before Prop. 9): the steerability functional on the
simultaneous prevention goals.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ'`: the parameter of the functional
* `s`: the setting over ℝ

The result is the real number `steer ζ′ [q^∧(c) | c]`, with `c` over the choices of one cell of each
robot. -/
def simSteer (ζ' : ℝ) (s : StratSetting ℝ Str Ω) : ℝ := steer ζ' ((simGoals s).map s.cap)

end Real

/-! ### Conjunctions of cells, seen from one robot -/

/-- the sections of a list of lists whose members are mapped by one function.

* `A`, `B`: the members before and after
* `f`: the function
* `L`: the list of lists

The result is that these sections are the mapped sections of `L`. -/
theorem sections_map_map {A B : Type} (f : A → B) (L : List (List A)) :
    (L.map (List.map f)).sections = L.sections.map (List.map f) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    simp only [List.map_cons, List.sections, ih, List.flatMap_map, List.map_flatMap, List.map_map,
      Function.comp_def]

/-- the simultaneous prevention goals are the conjunctions of the complements of the cells.

* `K`, `Str`, `Ω`: the scalars, the strategies and the outcomes of `s`
* `s`: the setting

The result is `simGoals s = conjCells s'`, where `s'` lists the complements of the cells of each
robot. -/
theorem simGoals_eq_conjCells (s : StratSetting K Str Ω) :
    simGoals s = conjCells (s.robots.map (List.map fun c ω => !c ω)) := by
  rw [conjCells, sections_map_map, List.map_map]
  simp only [simGoals, Function.comp_def, List.all_map]

/-- the order of the robots does not change which conjunctions of cells there are.

* `Ω`: the outcomes
* `L`, `L'`: the robots in two orders
* `h`: the hypothesis that `L'` is a permutation of `L`
* `g`: the event

The result is `g ∈ conjCells L ↔ g ∈ conjCells L'`. -/
theorem mem_conjCells_perm {L L' : List (List (Ω → Bool))} (h : L.Perm L') (g : Ω → Bool) :
    g ∈ conjCells L ↔ g ∈ conjCells L' := by
  classical
  have key : ∀ l : List (Ω → Bool), g ∈ l ↔ (l.map fun x => if x = g then 1 else 0).sum ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.mem_cons, ih, List.map_cons, List.sum_cons]
      by_cases hx : x = g
      · simp [hx]
      · rw [ite_eq_right hx, zero_add]
        exact or_iff_right fun h => hx h.symm
  rw [key, key, sum_conjCells_perm h]

/-- the sum over the conjunctions with the cell of robot `i` in front.

* `Ω`: the outcomes
* `V`: the values
* `[AddCommMonoid V]`: the sums of the values
* `L`: the robots
* `i`: the index of a robot
* `hi`: the hypothesis that there is a robot `i`
* `g`: the function on events

The result is `∑_{d ∈ conjCells L} g d = ∑_e ∑_c g (c ∧ e)`, with `e` over the conjunctions of the
other robots' cells and `c` over the cells of robot `i`. -/
theorem sum_conjCells_robot {V : Type} [AddCommMonoid V] (L : List (List (Ω → Bool))) (i : ℕ)
    (hi : i < L.length) (g : (Ω → Bool) → V) :
    ((conjCells L).map g).sum = ((conjCells (L.eraseIdx i)).map fun e =>
      ((L.getD i []).map fun c => g fun ω => c ω && e ω).sum).sum := by
  rw [← sum_conjCells_perm (List.getElem_cons_eraseIdx_perm hi), sum_conjCells_cons,
    List.getD_eq_getElem L [] hi]

/-- the number of conjunctions of one cell of each robot is the product of the numbers of cells.

* `Ω`: the outcomes
* `L`: the robots

The result is `(conjCells L).length = ∏_l l.length`. -/
theorem length_conjCells (L : List (List (Ω → Bool))) :
    (conjCells L).length = (L.map List.length).prod := by
  have h := sum_sections_map_prod (fun _ : Ω → Bool => 1) L
  simpa [conjCells] using h

/-- a choice of one member of each list has a member of the list at position `i`.

* `A`: the members
* `L`: the lists
* `cs`: the choice
* `hcs`: the hypothesis that it is a section of `L`
* `i`: the position
* `hi`: the hypothesis that `L` has a list there

The result is a member of `cs` that lies in `L.getD i []`. -/
theorem exists_mem_of_mem_sections {A : Type} (L : List (List A)) (cs : List A)
    (hcs : cs ∈ L.sections) (i : ℕ) (hi : i < L.length) : ∃ c ∈ cs, c ∈ L.getD i [] := by
  have hl : i < cs.length := by rw [List.mem_sections_length hcs]; exact hi
  have h := (List.mem_sections.1 hcs).get hl hi
  rw [List.getD_eq_getElem L [] hi]
  exact ⟨cs[i], List.getElem_mem hl, by simpa using h⟩

/-! ### Capabilities of nested events -/

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- under a non-negative law a larger event has a larger probability.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `σ`: the strategy
* `hn`: the hypothesis that the weights of its law are `≥ 0`
* `g`, `g'`: the events
* `h`: the hypothesis that `g` implies `g'`

The result is `P_σ(g) ≤ P_σ(g')`. -/
theorem prob_le_prob_of_imp (s : StratSetting K Str Ω) (σ : Str) (hn : (s.law σ).NonNeg)
    (g g' : Ω → Bool) (h : ∀ ω, g ω = true → g' ω = true) : s.prob σ g ≤ s.prob σ g' := by
  have key : ∀ l : List (Ω × K), (∀ p ∈ l, 0 ≤ p.2) →
      ((l.filter fun p => g p.1).map Prod.snd).sum
        ≤ ((l.filter fun p => g' p.1).map Prod.snd).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons p l ih =>
      have h1 := ih fun q hq => hl q (by simp [hq])
      have h2 := hl p (by simp)
      by_cases hp : g p.1 = true
      · simpa [hp, h _ hp] using h1
      · by_cases hp' : g' p.1 = true
        · simp only [List.filter_cons, hp, hp', Bool.false_eq_true, ite_false, ite_true,
            List.map_cons, List.sum_cons]
          linarith
        · simpa [hp, hp'] using h1
  exact key _ hn

/-- a larger event has a larger capability.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `g`, `g'`: the events
* `h`: the hypothesis that `g` implies `g'`

The result is `p(g) ≤ p(g')`. -/
theorem cap_le_cap_of_imp (s : StratSetting K Str Ω) (hs : s.WFSupp) (g g' : Ω → Bool)
    (h : ∀ ω, g ω = true → g' ω = true) : s.cap g ≤ s.cap g' := by
  obtain ⟨σ, hσ, h1⟩ := exists_cap_eq_prob s hs.strats_ne g
  rw [h1]
  exact (prob_le_prob_of_imp s σ (hs.law_prob σ hσ).1 g g' h).trans (prob_le_cap s g' σ hσ)

/-- capabilities lie between 0 and 1.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `g`: the event

The result is `0 ≤ p(g) ≤ 1`. -/
theorem cap_mem_unit (s : StratSetting K Str Ω) (hs : s.WFSupp) (g : Ω → Bool) :
    0 ≤ s.cap g ∧ s.cap g ≤ 1 := by
  refine ⟨cap_nonneg_of_prob s g fun σ hσ => prob_nonneg_of_nonNeg s σ (hs.law_prob σ hσ).1 g, ?_⟩
  obtain ⟨σ, hσ, h1⟩ := exists_cap_eq_prob s hs.strats_ne g
  rw [h1, ← (hs.law_prob σ hσ).2]
  refine (prob_le_prob_of_imp s σ (hs.law_prob σ hσ).1 g (fun _ => true) fun _ _ => rfl).trans
    (le_of_eq ?_)
  simp [prob, FinDist.filter]

/-- **Prop. 9(b), the capabilities**: keeping one robot out of its cell keeps the joint behaviour
out of the joint cell, so `q(c) ≥ q(c_r)` for every robot `r`, hence `q(c) ≥ max_r q(c_r)`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `cs`: the cells `c_r`, one of each robot
* `c`: one of them
* `hc`: the hypothesis `c ∈ cs`

The result is `s.prevCap c ≤ s.prevCap (⋂_r c_r)`. -/
theorem prop9b_cap (s : StratSetting K Str Ω) (hs : s.WFSupp) (cs : List (Ω → Bool))
    (c : Ω → Bool) (hc : c ∈ cs) : s.prevCap c ≤ s.prevCap fun ω => cs.all fun c => c ω := by
  refine cap_le_cap_of_imp s hs _ _ fun ω h => ?_
  simp only [Bool.not_eq_true', List.all_eq_false] at h ⊢
  exact ⟨c, hc, by simp [h]⟩

/-- **Prop. 9(c), the capabilities**: keeping every robot out of its cell at once keeps each of them
out, so `q^∧(c) ≤ q(c_r)` for every robot `r`, hence `q^∧(c) ≤ min_r q(c_r)`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `cs`: the cells `c_r`, one of each robot
* `c`: one of them
* `hc`: the hypothesis `c ∈ cs`

The result is `s.cap (⋂_r ¬c_r) ≤ s.prevCap c`. -/
theorem prop9c_cap (s : StratSetting K Str Ω) (hs : s.WFSupp) (cs : List (Ω → Bool))
    (c : Ω → Bool) (hc : c ∈ cs) : s.cap (fun ω => cs.all fun c => !c ω) ≤ s.prevCap c :=
  cap_le_cap_of_imp s hs _ _ fun _ h => List.all_eq_true.1 h c hc

/-! ### The deficits -/

/-- **the deficit of the joint-cell goals** is at most that of robot `i` times the number of cells
of the other robots, for any function of the capabilities that falls on the positive scalars.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `d`: the function; the note has `d(x) = x^(−1/ζ′) − 1`
* `hd`: the hypothesis `d y ≤ d x` for `0 < x ≤ y`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`
* `hq`: the hypothesis that the prevention capabilities of robot `i` are positive

The result is `∑_{c ∈ jointCells s} d(q(c)) ≤ (∑_{c cell of i} d(q(c))) · ∏_{j ≠ i} k_j`. -/
theorem sum_joint_deficit_le (d : K → K) (hd : ∀ x y, 0 < x → x ≤ y → d y ≤ d x)
    (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ) (hi : i < s.robots.length)
    (hq : ∀ c ∈ s.robots.getD i [], 0 < s.prevCap c) :
    ((jointCells s).map fun g => d (s.prevCap g)).sum
      ≤ ((s.robots.getD i []).map fun c => d (s.prevCap c)).sum
        * (((s.robots.eraseIdx i).map List.length).prod : ℕ) := by
  rw [jointCells, sum_conjCells_robot _ i hi, ← length_conjCells, mul_comm, ← nsmul_eq_mul,
    ← List.sum_replicate, ← List.map_const']
  refine List.sum_le_sum fun e _ => List.sum_le_sum fun c hc => hd _ _ (hq c hc) ?_
  refine cap_le_cap_of_imp s hs _ _ fun ω h => ?_
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h ⊢
  exact Or.inl h

/-- **the deficit of robot `i` is at most that of the simultaneous goals**, for any function of the
capabilities that falls on the positive scalars and is non-negative on `(0, 1]`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `d`: the function; the note has `d(x) = x^(−1/ζ′) − 1`
* `hd`: the hypothesis `d y ≤ d x` for `0 < x ≤ y`
* `h0`: the hypothesis `0 ≤ d x` for `0 < x ≤ 1`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`
* `hq`: the hypothesis that the capabilities of the simultaneous goals are positive

The result is `∑_{c cell of i} d(q(c)) ≤ ∑_{g ∈ simGoals s} d(q^∧(g))`. -/
theorem sum_deficit_le_sim (d : K → K) (hd : ∀ x y, 0 < x → x ≤ y → d y ≤ d x)
    (h0 : ∀ x, 0 < x → x ≤ 1 → 0 ≤ d x) (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) (hq : ∀ g ∈ simGoals s, 0 < s.cap g) :
    ((s.robots.getD i []).map fun c => d (s.prevCap c)).sum
      ≤ ((simGoals s).map fun g => d (s.cap g)).sum := by
  rw [simGoals_eq_conjCells] at hq ⊢
  set L := s.robots.map (List.map fun (c : Ω → Bool) ω => !c ω) with hL
  have hiL : i < L.length := by simpa [hL] using hi
  have hLi : L.getD i [] = (s.robots.getD i []).map fun c ω => !c ω := by
    rw [List.getD_eq_getElem L [] hiL, List.getD_eq_getElem s.robots [] hi]
    simp [hL]
  have hpos : ∀ e ∈ conjCells (L.eraseIdx i), ∀ c ∈ L.getD i [],
      0 < s.cap fun ω => c ω && e ω := by
    intro e he c hc
    refine hq _ ((mem_conjCells_perm (List.getElem_cons_eraseIdx_perm hiL) _).1 ?_)
    obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 he
    rw [List.getD_eq_getElem L [] hiL] at hc
    exact List.mem_map.2 ⟨c :: cs, List.mem_flatMap.2 ⟨cs, hcs, List.mem_map.2 ⟨c, hc, rfl⟩⟩, rfl⟩
  have hne : ∀ l ∈ L.eraseIdx i, l ≠ [] := by
    intro l hl
    obtain ⟨cells, hc, rfl⟩ := List.mem_map.1 (List.mem_of_mem_eraseIdx hl)
    obtain ⟨c, hcc, -⟩ := exists_prob_pos_of_wfSupp s hs cells hc
    simpa using List.ne_nil_of_mem hcc
  obtain ⟨cs, hcs⟩ := exists_mem_sections _ hne
  have he : (fun ω => cs.all fun c => c ω) ∈ conjCells (L.eraseIdx i) :=
    List.mem_map.2 ⟨cs, hcs, rfl⟩
  rw [sum_conjCells_robot L i hiL]
  refine le_trans ?_ (List.single_le_sum (fun x hx => ?_) _ (List.mem_map.2 ⟨_, he, rfl⟩))
  · rw [hLi, List.map_map]
    refine List.sum_le_sum fun c hc => hd _ _ (hpos _ he _ ?_) ?_
    · rw [hLi]
      exact List.mem_map.2 ⟨c, hc, rfl⟩
    · refine cap_le_cap_of_imp s hs _ _ fun ω h => ?_
      simp only [Bool.and_eq_true] at h
      exact h.1
  · obtain ⟨e, he', rfl⟩ := List.mem_map.1 hx
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    exact h0 _ (hpos e he' c hc) (cap_mem_unit s hs _).2

/-- **Prop. 9(b) without logarithms**, for `ζ′ = 1/κ`: the deficit of the joint-cell goals is at
most `D_r ∏_{r' ≠ r} k_{r'}`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `κ`: the natural exponent `1/ζ′`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`
* `hq`: the hypothesis that the prevention capabilities of robot `i` are positive

The result is that inequality on `deficit κ`. -/
theorem prop9b_count (κ : ℕ) (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) (hq : ∀ c ∈ s.robots.getD i [], 0 < s.prevCap c) :
    deficit κ ((jointCells s).map s.prevCap)
      ≤ deficit κ ((s.robots.getD i []).map s.prevCap)
        * (((s.robots.eraseIdx i).map List.length).prod : ℕ) := by
  have h := sum_joint_deficit_le (fun x : K => x⁻¹ ^ κ - 1) (fun x y hx hxy =>
    sub_le_sub_right (pow_le_pow_left₀ (inv_nonneg.2 (hx.le.trans hxy))
      (inv_anti₀ hx hxy) κ) 1) s hs i hi hq
  simpa only [deficit, List.map_map, Function.comp_def] using h

/-- **Prop. 9(c) without logarithms**, for `ζ′ = 1/κ`: the deficit of every robot is at most that of
the simultaneous goals.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `κ`: the natural exponent `1/ζ′`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`
* `hq`: the hypothesis that the capabilities of the simultaneous goals are positive

The result is that inequality on `deficit κ`. -/
theorem prop9c_count (κ : ℕ) (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) (hq : ∀ g ∈ simGoals s, 0 < s.cap g) :
    deficit κ ((s.robots.getD i []).map s.prevCap) ≤ deficit κ ((simGoals s).map s.cap) := by
  have h := sum_deficit_le_sim (fun x : K => x⁻¹ ^ κ - 1) (fun x y hx hxy =>
    sub_le_sub_right (pow_le_pow_left₀ (inv_nonneg.2 (hx.le.trans hxy))
      (inv_anti₀ hx hxy) κ) 1)
    (fun x hx hx1 => sub_nonneg.2 (one_le_pow₀ ((one_le_inv₀ hx).2 hx1))) s hs i hi hq
  simpa only [deficit, List.map_map, Function.comp_def] using h

end Field

/-! ### Proposition 9(b), (c) with logarithms -/

/-- the summand `x ↦ x^(−1/ζ′) − 1` of the deficit falls on the positive reals and is non-negative
on `(0, 1]`.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`

The result is these two properties. -/
theorem deficit_summand (ζ' : ℝ) (hζ : 0 < ζ') :
    (∀ x y : ℝ, 0 < x → x ≤ y → y ^ (-1 / ζ') - 1 ≤ x ^ (-1 / ζ') - 1) ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 → 0 ≤ x ^ (-1 / ζ') - 1 := by
  have h : -1 / ζ' ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hζ.le
  exact ⟨fun x y hx hxy => sub_le_sub_right (Real.rpow_le_rpow_of_nonpos hx hxy h) 1,
    fun x hx hx1 => sub_nonneg.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 h)⟩

/-- **Proposition 9(b)**: `S_R ≥ −ζ′ log₂(1 + D_r ∏_{r' ≠ r} k_{r'})` for every robot `r`, where
`D_r` is the deficit of the robot and `k_{r'}` the number of cells of robot `r'`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot `r`
* `hi`: the hypothesis that `s` has a robot `i`
* `hq`: the hypothesis that the prevention capabilities of robot `i` are positive (otherwise the
  bound is −∞ in the note)

The result is that bound on `jointSteer ζ′ s`. -/
theorem prop9b (ζ' : ℝ) (hζ : 0 < ζ') (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) (hq : ∀ c ∈ s.robots.getD i [], 0 < s.prevCap c) :
    -ζ' * Real.logb 2 (1 + ((s.robots.getD i []).map fun c => s.prevCap c ^ (-1 / ζ') - 1).sum
        * (((s.robots.eraseIdx i).map List.length).prod : ℕ)) ≤ jointSteer ζ' s := by
  obtain ⟨h1, h2⟩ := deficit_summand ζ' hζ
  have h := sum_joint_deficit_le (fun x : ℝ => x ^ (-1 / ζ') - 1) h1 s hs i hi hq
  have hpos : ∀ g ∈ jointCells s, 0 < s.prevCap g := by
    intro g hg
    obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hg
    obtain ⟨c, hc, hci⟩ := exists_mem_of_mem_sections _ cs hcs i hi
    exact (hq c hci).trans_le (prop9b_cap s hs cs c hc)
  have h3 : 0 ≤ ((jointCells s).map fun g => s.prevCap g ^ (-1 / ζ') - 1).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact h2 _ (hpos g hg) (cap_mem_unit s hs _).2
  have h4 := mul_le_mul_of_nonpos_left
    (Real.logb_le_logb_of_le one_lt_two (by linarith) (add_le_add_right h 1)) (neg_nonpos.2 hζ.le)
  simpa only [jointSteer, steer, List.map_map, Function.comp_def] using h4

/-- **Proposition 9(c)**: `S^∧_R ≤ S_r` for every robot `r`, hence `S^∧_R ≤ min_r S_r`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot `r`
* `hi`: the hypothesis that `s` has a robot `i`
* `hq`: the hypothesis that the capabilities of the simultaneous goals are positive (otherwise
  `S^∧_R = −∞` in the note)

The result is `simSteer ζ′ s ≤ steerR ζ′ s i`. -/
theorem prop9c (ζ' : ℝ) (hζ : 0 < ζ') (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) (hq : ∀ g ∈ simGoals s, 0 < s.cap g) :
    simSteer ζ' s ≤ steerR ζ' s i := by
  obtain ⟨h1, h2⟩ := deficit_summand ζ' hζ
  have h := sum_deficit_le_sim (fun x : ℝ => x ^ (-1 / ζ') - 1) h1 h2 s hs i hi hq
  have hpos : ∀ c ∈ s.robots.getD i [], 0 ≤ s.prevCap c ^ (-1 / ζ') - 1 := by
    intro c hc
    have h3 : ∃ cs ∈ s.robots.sections, c ∈ cs := by
      obtain ⟨cs, hcs, h4⟩ := exists_section s.robots (fun l hl => by
        obtain ⟨c', hc', -⟩ := exists_prob_pos_of_wfSupp s hs l hl
        exact List.ne_nil_of_mem hc') i (s.robots.getD i []) c (by
          rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]) hc
      exact ⟨cs, hcs, List.mem_of_getElem? h4⟩
    obtain ⟨cs, hcs, hcc⟩ := h3
    exact h2 _ ((hq _ (List.mem_map.2 ⟨cs, hcs, rfl⟩)).trans_le (prop9c_cap s hs cs c hcc))
      (cap_mem_unit s hs _).2
  have h3 : 0 ≤ ((s.robots.getD i []).map fun c => s.prevCap c ^ (-1 / ζ') - 1).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact hpos c hc
  have h4 := mul_le_mul_of_nonpos_left
    (Real.logb_le_logb_of_le one_lt_two (by linarith) (add_le_add_right h 1)) (neg_nonpos.2 hζ.le)
  simpa only [simSteer, steerR, steer, List.map_map, Function.comp_def] using h4

/-! ### The limit `ζ′ → 0` -/

/-- **Prop. 1(c), the limit of (6) for `ζ′ → 0`** is the logarithm of the least capability.

* `caps`: the capabilities
* `hne`: the hypothesis that there is one
* `hc`: the hypothesis that they lie in `(0, 1]`

The result is `steer ζ′ caps → steerMin caps` for `ζ′ ↓ 0`. -/
theorem steer_tendsto_steerMin (caps : List ℝ) (hne : caps ≠ [])
    (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    Tendsto (fun ζ' => steer ζ' caps) (𝓝[>] 0) (𝓝 (steerMin caps)) := by
  have h1 : Tendsto (fun ζ' : ℝ => steerMin caps - ζ' * Real.logb 2 caps.length) (𝓝[>] 0)
      (𝓝 (steerMin caps)) := by
    have h2 : Continuous fun ζ' : ℝ => steerMin caps - ζ' * Real.logb 2 caps.length := by fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · exact eventually_mem_nhdsWithin.mono fun ζ' h => (prop2b_bounds_real ζ' h caps hne hc).2.2
  · exact eventually_mem_nhdsWithin.mono fun ζ' h => (prop2b_bounds_real ζ' h caps hne hc).2.1

/-- **Prop. 9(b) for `ζ′ → 0`**: `S_R ≥ S_r` for every robot `r`, hence `S_R ≥ max_r S_r`, for the
limit form `steerMin` of the functional.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot `r`
* `hi`: the hypothesis that `s` has a robot `i`
* `hq`: the hypothesis that the prevention capabilities of robot `i` are positive (otherwise
  `S_r = −∞` in the note)

The result is `steerMin [q(c) | c cell of i] ≤ steerMin [q(c) | c ∈ jointCells s]`. -/
theorem prop9b_min (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ) (hi : i < s.robots.length)
    (hq : ∀ c ∈ s.robots.getD i [], 0 < s.prevCap c) :
    steerMin ((s.robots.getD i []).map s.prevCap) ≤ steerMin ((jointCells s).map s.prevCap) := by
  have hne : ∀ l ∈ s.robots, l ≠ [] := fun l hl => by
    obtain ⟨c, hc, -⟩ := exists_prob_pos_of_wfSupp s hs l hl
    exact List.ne_nil_of_mem hc
  obtain ⟨cs₀, hcs₀⟩ := exists_mem_sections _ hne
  have h1 : (jointCells s).map s.prevCap ≠ [] := by
    simpa [jointCells, conjCells] using List.ne_nil_of_mem hcs₀
  obtain ⟨g, hg, h2⟩ := List.mem_map.1 (minD_attained 1 _ h1)
  obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hg
  obtain ⟨c, hc, hci⟩ := exists_mem_of_mem_sections _ cs hcs i hi
  have h3 := minD_attained 1 ((s.robots.getD i []).map s.prevCap)
    (by simpa using hne _ (getD_mem_of_lt_length s.robots [] i hi))
  obtain ⟨c', hc', h4⟩ := List.mem_map.1 h3
  refine Real.logb_le_logb_of_le one_lt_two ?_ ?_
  · rw [steerMinCount, ← h4]
    exact hq c' hc'
  · rw [steerMinCount, steerMinCount, ← h2]
    exact (minD_le_member 1 _ _ (List.mem_map.2 ⟨c, hci, rfl⟩)).trans (prop9b_cap s hs cs c hc)

/-- **Prop. 9(b) for `ζ′ → 0`, as a statement on the limits**: `S_R` and `S_r` converge, and the
limits satisfy `lim S_R ≥ lim S_r`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot `r`
* `hi`: the hypothesis that `s` has a robot `i`
* `hq`: the hypothesis that the prevention capabilities of robot `i` are positive

The result is a limit `a` of `steerR ζ′ s i` and a limit `b` of `jointSteer ζ′ s`, both for
`ζ′ ↓ 0`, with `a ≤ b`. -/
theorem prop9b_limit (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) (hq : ∀ c ∈ s.robots.getD i [], 0 < s.prevCap c) :
    ∃ a b, Tendsto (fun ζ' => steerR ζ' s i) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun ζ' => jointSteer ζ' s) (𝓝[>] 0) (𝓝 b) ∧ a ≤ b := by
  have hne : ∀ l ∈ s.robots, l ≠ [] := fun l hl => by
    obtain ⟨c, hc, -⟩ := exists_prob_pos_of_wfSupp s hs l hl
    exact List.ne_nil_of_mem hc
  obtain ⟨cs₀, hcs₀⟩ := exists_mem_sections _ hne
  refine ⟨_, _, steer_tendsto_steerMin _ ?_ ?_, steer_tendsto_steerMin _ ?_ ?_,
    prop9b_min s hs i hi hq⟩
  · simpa using hne _ (getD_mem_of_lt_length s.robots [] i hi)
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact ⟨hq c hc, (cap_mem_unit s hs _).2⟩
  · simpa [jointCells, conjCells] using List.ne_nil_of_mem hcs₀
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hg
    obtain ⟨c, hc, hci⟩ := exists_mem_of_mem_sections _ cs hcs i hi
    exact ⟨(hq c hci).trans_le (prop9b_cap s hs cs c hc), (cap_mem_unit s hs _).2⟩

end Steerability

end SafeAgents
