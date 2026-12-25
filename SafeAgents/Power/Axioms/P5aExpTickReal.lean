import SafeAgents.Power.Axioms.P5aExpTickGadget

/-!
# The gadget with several counted humans on the Tick domain realises every two families of profiles

The gadget of `SafeAgents/Power/Axioms/P5aExpTickGadget.lean` over independent coins, one per human
and goal (`TickMulti.spec`): a goal marked positive below the root `l` (`pos l (i, j)`) contains the
end `node l b 0` of every chain, and the whole chain where its coin shows `b (i, j)`
(`TickMulti.tgt`).  So from `root l` it is hit at the time 0 where the coin shows, and at the time
`s.k l` otherwise.

* `TickMulti.sit_adm`: the situation is admissible where every human has below each root a goal
  marked positive.
* `TickMulti.expect_hitTimeLaw_root`: the law of the hitting time at the roots.
* `TickMulti.realise_sit`: for a capability object with the form `TickGACForm` whose values on the
  Tick domain lie in `[0, 1]`, every two families of profiles `p l i` in `[0, 1]ⁿ`, each with a
  positive entry, are the capabilities of the humans at the two roots: the analogue of
  `SMMulti.realise_sit`, with the integer length `s.k l` of the chains in place of a duration.

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace TickMulti

open Finset
open SMMulti (Mv sig coins)

/-! ### The targets and weak coverage -/

/-- **the targets of the realisation**: for the goal `j` of the human `i` marked positive below
the root `l` (`pos l (i, j)`), the state `node l b 0` for every `b`, and the states `node l b m`
with `b (i, j)`; otherwise no state below `l`.

* `N`: the number of humans (implicit)
* `n`: the number of goals of each human (implicit)
* `pos`: the marks
* `i`: the human
* `j`: the goal
* `x`: the state

The result is whether `x` lies in the target. -/
def tgt {N n : ℕ} (pos : Bool → Fin N × Fin n → Bool) (i : Fin N) (j : Fin n) :
    St (Fin N × Fin n → Bool) → Bool
  | .root _ => false
  | .node l _ 0 => pos l (i, j)
  | .node l b (_ + 1) => pos l (i, j) && b (i, j)

/-- The capability of the record is the goal-attainment capability under `pol`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `N`: the number of humans
* `s`: the specification
* `n`: the number of goals of each human
* `T`: the targets
* `w`: the weights of the moves
* `i`: the human
* `cont`: the continuation values
* `j`: the goal
* `x`: the state

The result is the equality of `(sit N s n T).H.cap` with `gac` of `T i j` under `pol`. -/
theorem cap_eq {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (s : Spec ι) (n : ℕ)
    (T : Fin N → Fin n → St ι → Bool) (w : Move (sig N) (St ι) → ℝ) (i : Fin N)
    (cont : St ι → ℕ → ℝ) (j : Fin n) (x : St ι) :
    (sit N s n T).H.cap (sit N s n T).W.toEventGameForm w (sit N s n T).π (Mv.human i) cont j x
      = (world N s).gac w pol (T i j) (fun y => cont y 0) x := rfl

/-- A move hits a target where it lands in it: every move ends an event.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification
* `T`: the target
* `m`: the move

The result is `(world N s).hit T m = T m.dst`. -/
theorem hit_eq {ι : Type} [Fintype ι] (N : ℕ) (s : Spec ι) (T : St ι → Bool)
    (m : Move (sig N) (St ι)) : (world N s).hit T m = T m.dst := by
  simp [EventGameForm.hit, world]

/-- The goal-attainment capability with the weight 1 of a goal that contains `node l b 0`, below
the target, is 1 at every `node l b (m + 1)`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification
* `T`: the target
* `l`: the root
* `b`: the branch
* `h0`: `T` contains `node l b 0`
* `m`: the number of events left after the next one

The result is `(world N s).gacBelow (fun _ => 1) pol T (fun _ => 0) (node l b (m + 1)) = 1`. -/
theorem gacBelow_node {ι : Type} [Fintype ι] (N : ℕ) (s : Spec ι) (T : St ι → Bool) (l : Bool)
    (b : ι) (h0 : T (St.node l b 0) = true) (m : ℕ) :
    (world N s).gacBelow (fun _ => 1) pol T (fun _ => 0) (St.node l b (m + 1)) = 1 := by
  induction m with
  | zero =>
    rw [EventGameForm.gacBelow_eq _ (rankLaw N s) _ pol (pol_onMenu N s), EventGameForm.moveLawAt,
      FinDist.expect_reweight, expect_moveLaw_node]
    have hT : (world N s).isTerminal (St.node l b 1) = false := rfl
    have h1 : (world N s).hit T (mStep l b 0) = true := by
      rw [hit_eq]
      exact h0
    simp only [hT, h1, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, zero_add]
  | succ m ih =>
    rw [EventGameForm.gacBelow_eq _ (rankLaw N s) _ pol (pol_onMenu N s), EventGameForm.moveLawAt,
      FinDist.expect_reweight, expect_moveLaw_node]
    have hT : (world N s).isTerminal (St.node l b (m + 1 + 1)) = false := rfl
    have h1 : (mStep (N := N) l b (m + 1)).dst = St.node l b (m + 1) := rfl
    simp only [hT, h1, ih, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, zero_add]
    split_ifs <;> exact one_mul 1

/-- **The capability with the weight 1 of a goal that contains every `node l b 0` is positive**, at
the root `l` and at the states below it.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `T`: the target
* `l`: the root
* `h0`: `T` contains `node l b 0` for every `b`
* `x`: the state
* `hx`: `x` is `root l` or some `node l b m`

The result is `0 < (world N s).gac (fun _ => 1) pol T (fun _ => 0) x`. -/
theorem gac_pos {ι : Type} [Fintype ι] (N : ℕ) {s : Spec ι} (hs : s.WF) (T : St ι → Bool)
    (l : Bool) (h0 : ∀ b, T (St.node l b 0) = true) (x : St ι)
    (hx : x = St.root l ∨ ∃ b m, x = St.node l b m) :
    0 < (world N s).gac (fun _ => 1) pol T (fun _ => 0) x := by
  have hnode : ∀ b m, (if T (St.node l b m) = true then (1 : ℝ) else
      (world N s).gacBelow (fun _ => 1) pol T (fun _ => 0) (St.node l b m)) = 1 := by
    intro b m
    cases m with
    | zero => rw [ite_eq_left (h0 b)]
    | succ m =>
      rw [gacBelow_node N s T l b (h0 b) m]
      split_ifs <;> rfl
  rw [EventGameForm.gac]
  rcases hx with rfl | ⟨b, m, rfl⟩
  · by_cases hr : T (St.root l) = true
    · rw [ite_eq_left hr]
      exact one_pos
    · rw [ite_eq_right hr]
      rw [EventGameForm.gacBelow_eq _ (rankLaw N s) _ pol (pol_onMenu N s),
        EventGameForm.moveLawAt, FinDist.expect_reweight, expect_moveLaw_root]
      have hT : (world N s).isTerminal (St.root l) = false := rfl
      have hv : ∀ b, (if (world N s).hit T (mRoot l b (s.k l)) = true then (1 : ℝ) else
          (world N s).gacBelow (fun _ => 1) pol T (fun _ => 0)
            (mRoot (N := N) l b (s.k l)).dst) = 1 := by
        intro b
        rw [hit_eq]
        exact hnode b (s.k l)
      simp only [hT, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, hv, hs.p_sum l]
      norm_num
  · rw [hnode b m]
    exact one_pos

/-- **The situation is admissible on the Tick domain**, for a specification that meets its laws and
marks that give every human below each root a positive goal.

* `N`: the number of humans (implicit)
* `n`: the number of goals of each human (implicit)
* `s`: the specification (implicit)
* `hs`: `s` meets its laws
* `pos`: the marks (implicit)
* `hcov`: every human has below each root a goal marked positive

The result is `(sit N s n (tgt pos)).Adm`. -/
theorem sit_adm {N n : ℕ} {s : Spec (Fin N × Fin n → Bool)} (hs : s.WF)
    {pos : Bool → Fin N × Fin n → Bool} (hcov : ∀ i l, ∃ j, pos l (i, j) = true) :
    (sit N s n (tgt pos)).Adm := by
  refine ⟨isTick hs, isPolicy N s n (tgt pos), ?_⟩
  intro h hh x _
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hh
  obtain ⟨l, hl⟩ : ∃ l, x = St.root l ∨ ∃ b m, x = St.node l b m := by
    rcases x with l | ⟨l, b, m⟩
    · exact ⟨l, Or.inl rfl⟩
    · exact ⟨l, Or.inr ⟨b, m, rfl⟩⟩
  obtain ⟨j, hj⟩ := hcov i l
  refine ⟨j, List.mem_finRange j, ?_⟩
  rw [cap_eq]
  exact gac_pos N hs (tgt pos i j) l (fun _ => hj) x hl

/-! ### The hitting times -/

/-- The start states along a history: every move ends an event.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `N`: the number of humans
* `s`: the specification
* `x`: the state the history starts from
* `hist`: the history

The result is `(world N s).startSeq x hist = x :: hist.map Move.dst`. -/
theorem startSeq_eq {ι : Type} [Fintype ι] (N : ℕ) (s : Spec ι) (x : St ι)
    (hist : List (Move (sig N) (St ι))) :
    (world N s).startSeq x hist = x :: hist.map Move.dst := by
  simp [EventGameForm.startSeq, world]

/-- Along a chain whose end is in the target and whose other states are not, the first state of the
target is the end.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans
* `T`: the target
* `l`: the root
* `b`: the branch
* `h0`: `T` contains `node l b 0`
* `h`: `T` contains no `node l b (m + 1)`
* `n`: the number of events left at the first state

The result is that the first state of `T` among `node l b n` and the landing states of its chain
is `node l b 0`. -/
theorem find_run {ι : Type} (N : ℕ) (T : St ι → Bool) (l : Bool) (b : ι)
    (h0 : T (St.node l b 0) = true) (h : ∀ m, T (St.node l b (m + 1)) = false) (n : ℕ) :
    (St.node l b n :: (chain (N := N) l b n).map Move.dst).find? T = some (St.node l b 0) := by
  induction n with
  | zero => rw [List.find?_cons_of_pos h0]
  | succ n ih =>
    rw [List.find?_cons_of_neg (by simp [h n])]
    exact ih

/-- Along a chain without a state in the target there is no first state of the target.

* `ι`: the type of the branches (implicit)
* `N`: the number of humans
* `T`: the target
* `l`: the root
* `b`: the branch
* `h`: `T` contains no `node l b m`
* `n`: the number of events left at the first state

The result is that no state of `T` is found among `node l b n` and the landing states of its
chain. -/
theorem find_none {ι : Type} (N : ℕ) (T : St ι → Bool) (l : Bool) (b : ι)
    (h : ∀ m, T (St.node l b m) = false) (n : ℕ) :
    (St.node l b n :: (chain (N := N) l b n).map Move.dst).find? T = none := by
  induction n with
  | zero => simp [chain, h 0]
  | succ n ih =>
    rw [List.find?_cons_of_neg (by simp [h (n + 1)])]
    exact ih

/-- **The expectation over the hitting time of a goal at `root l`**: with the probability `s.p l b`
the goal `j` of the human `i` is hit at the time 0 if it is marked positive and `b (i, j)` holds,
at the time `s.k l` if it is marked positive only, and never otherwise.

* `N`: the number of humans
* `n`: the number of goals of each human
* `s`: the specification
* `pos`: the marks
* `i`: the human
* `j`: the goal
* `l`: the root
* `F`: the function of the hitting times

The result is the expectation of `F` under the law of the hitting time, as a sum over the
branches. -/
theorem expect_hitTimeLaw_root (N n : ℕ) (s : Spec (Fin N × Fin n → Bool))
    (pos : Bool → Fin N × Fin n → Bool) (i : Fin N) (j : Fin n) (l : Bool)
    (F : Option ℤ → ℝ) :
    ((sit N s n (tgt pos)).hitTimeLaw (Mv.human i) j (St.root l)).expect F =
      ∑ b, s.p l b * F (if pos l (i, j) = true then
        (if b (i, j) = true then some 0 else some (s.k l : ℤ)) else none) := by
  rw [TickSit.hitTimeLaw, FinDist.expect_map]
  show ((world N s).pathLawFrom pol (St.root l)).expect _ = _
  rw [expect_pathLaw_root]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_eq_mul]
  refine congrArg (fun z => s.p l b * F z) ?_
  have htg : (sit N s n (tgt pos)).target (Mv.human i) j = tgt pos i j := rfl
  show (((world N s).startSeq (St.root l) (mRoot l b (s.k l) :: chain l b (s.k l))).find?
    ((sit N s n (tgt pos)).target (Mv.human i) j)).map _ = _
  rw [htg, startSeq_eq, List.find?_cons_of_neg (by simp [tgt])]
  show ((St.node l b (s.k l) :: (chain (N := N) l b (s.k l)).map Move.dst).find?
    (tgt pos i j)).map _ = _
  by_cases hp : pos l (i, j) = true
  · by_cases hb : b (i, j) = true
    · have h1 : tgt pos i j (St.node l b (s.k l)) = true := by
        cases s.k l <;> simp [tgt, hp, hb]
      rw [List.find?_cons_of_pos h1]
      simp [hp, hb, Spec.time]
    · rw [find_run N (tgt pos i j) l b hp (fun m => by simp [tgt, hb]) (s.k l)]
      simp [hp, hb, Spec.time]
  · rw [find_none N (tgt pos i j) l b (fun m => by cases m <;> simp [tgt, hp]) (s.k l)]
    simp [hp]

/-! ### The realisation -/

/-- **the specification of the realisation**: below the root `l`, the coins of the biases `q l`
and chains of the length `K l`.

* `κ`: the type of the coins (implicit)
* `[Fintype κ]`, `[DecidableEq κ]`: finitely many coins, with decidable equality
* `q`: the biases at each root
* `K`: the lengths at each root

The result is the specification over the branches `κ → Bool`. -/
noncomputable def spec {κ : Type} [Fintype κ] [DecidableEq κ] (q : Bool → κ → ℝ)
    (K : Bool → ℕ) : Spec (κ → Bool) :=
  ⟨fun l => coins (q l), K⟩

/-- The specification meets its laws, for biases in `[0, 1]`.

* `κ`: the type of the coins (implicit)
* `[Fintype κ]`, `[DecidableEq κ]`: finitely many coins, with decidable equality
* `q`: the biases (implicit)
* `K`: the lengths (implicit)
* `hq`: the biases lie in `[0, 1]`

The result is `(spec q K).WF`. -/
theorem spec_wf {κ : Type} [Fintype κ] [DecidableEq κ] {q : Bool → κ → ℝ} {K : Bool → ℕ}
    (hq : ∀ l k, q l k ∈ Set.Icc (0 : ℝ) 1) : (spec q K).WF where
  p_nonneg := fun l => SMMulti.coins_nonneg (hq l)
  p_sum := fun l => SMMulti.sum_coins (q l)

/-- **The gadget realises two families of profiles on the Tick domain**, for a capability object
with the form `TickGACForm` whose values lie in `[0, 1]`: for `p l (i, j) ∈ [0, 1]`, with a
positive entry for each root `l` and human `i`, at `root l` the goal `j` of the human `i` has the
capability `p l (i, j)` (with `c l = a^(K l)` below every positive `f (p l k)` and
`q l k = (f (p l k) − c l)/(1 − c l)`, as in `SMMulti.realise_sit`).

* `C`: the capability object (implicit)
* `hF`: `C` has the form `TickGACForm`
* `hmem`: the capabilities of the Tick domain lie in `[0, 1]`
* `N`: the number of humans (implicit)
* `n`: the number of goals of each human (implicit)
* `p`: the capabilities to realise
* `hp`: they lie in `[0, 1]`
* `hpos`: for each root and human some entry is positive

The result is the existence of biases `q`, lengths `K` and marks `pos` such that `spec q K` meets
its laws, every human has below each root a goal marked positive, and the capabilities at the
roots are `p`. -/
theorem realise_sit {C : GACObject ℝ} (hF : TickGACForm C)
    (hmem : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {N n : ℕ} (p : Bool → Fin N × Fin n → ℝ) (hp : ∀ l k, p l k ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ l i, ∃ j, 0 < p l (i, j)) :
    ∃ (q : Bool → Fin N × Fin n → ℝ) (K : Bool → ℕ) (pos : Bool → Fin N × Fin n → Bool),
      (spec q K).WF ∧ (∀ i l, ∃ j, pos l (i, j) = true) ∧
      ∀ l i j, (sit N (spec q K) n (tgt pos)).capv C (Mv.human i) j (St.root l) = p l (i, j) := by
  classical
  obtain ⟨f, a, -, hfm, hf0, hf1, ha0, ha1, hform⟩ := hF
  have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hy : ∀ l k, f (p l k) ∈ Set.Icc (0 : ℝ) 1 := fun l k =>
    ⟨hf0 ▸ hfm.monotoneOn h0m (hp l k) (hp l k).1, hf1 ▸ hfm.monotoneOn (hp l k) h1m (hp l k).2⟩
  have hypos : ∀ l k, 0 < p l k → 0 < f (p l k) := by
    intro l k h
    rw [← hf0]
    exact hfm h0m (hp l k) h
  have hK : ∀ l, ∃ K : ℕ, a ^ K < 1 ∧ ∀ k, 0 < p l k → a ^ K < f (p l k) := by
    intro l
    obtain ⟨c, hc0, hc1, hcy⟩ := SMMulti.exists_lower (fun k => f (p l k)) (hy l)
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hc0 ha1
    exact ⟨K, hK.trans hc1, fun k hk => hK.trans (hcy k (hypos l k hk))⟩
  choose K hK1 hKy using hK
  obtain ⟨pos, hpos_def⟩ : ∃ pos : Bool → Fin N × Fin n → Bool,
      ∀ l k, pos l k = decide (0 < p l k) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : Bool → Fin N × Fin n → ℝ, ∀ l k,
      q l k = if 0 < p l k then (f (p l k) - a ^ K l) / (1 - a ^ K l) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hq : ∀ l k, q l k ∈ Set.Icc (0 : ℝ) 1 := by
    intro l k
    rw [hq_def]
    split_ifs with hk
    · have h1 := hKy l k hk
      have h2 := (hy l k).2
      have h3 := hK1 l
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    · exact h0m
  have hcov : ∀ i l, ∃ j, pos l (i, j) = true := by
    intro i l
    obtain ⟨j, hj⟩ := hpos l i
    exact ⟨j, by rw [hpos_def]; exact decide_eq_true hj⟩
  have hA : (sit N (spec q K) n (tgt pos)).Adm := sit_adm (spec_wf hq) hcov
  refine ⟨q, K, pos, spec_wf hq, hcov, fun l i j => ?_⟩
  have hg : (sit N (spec q K) n (tgt pos)).IsGoal (Mv.human i) j :=
    ⟨List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, (List.mem_finRange j : j ∈ List.finRange n)⟩
  have he := hform _ (Mv.human i) j (St.root l) hA hg rfl
  rw [expect_hitTimeLaw_root N n (spec q K) pos i j l] at he
  have hcm := hmem _ (Mv.human i) j (St.root l) hA hg rfl
  by_cases hk : 0 < p l (i, j)
  · have hpj : pos l (i, j) = true := by rw [hpos_def]; exact decide_eq_true hk
    have h1c : 1 - a ^ K l ≠ 0 := ne_of_gt (by linarith [hK1 l])
    have hsum : ∑ b, coins (q l) b * (if b (i, j) = true then (1 : ℝ) else a ^ K l) =
        f (p l (i, j)) := by
      have e : ∀ b : Fin N × Fin n → Bool,
          coins (q l) b * (if b (i, j) = true then (1 : ℝ) else a ^ K l) =
            a ^ K l * coins (q l) b +
              (1 - a ^ K l) * (coins (q l) b * (if b (i, j) = true then 1 else 0)) := by
        intro b
        split_ifs <;> ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, SMMulti.sum_coins,
        SMMulti.sum_coins_ind]
      rw [hq_def, ite_eq_left hk]
      field_simp
      ring
    refine hfm.injOn hcm (hp l (i, j)) (he.trans (Eq.trans ?_ hsum))
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b (i, j) = true
    · simp [spec, hpj, hb]
    · simp [spec, hpj, hb]
  · have hpj : pos l (i, j) = false := by rw [hpos_def]; exact decide_eq_false hk
    have hp0 : p l (i, j) = 0 := le_antisymm (not_lt.1 hk) (hp l (i, j)).1
    have hz : f ((sit N (spec q K) n (tgt pos)).capv C (Mv.human i) j (St.root l)) = f 0 := by
      rw [he, hf0]
      exact Finset.sum_eq_zero fun b _ => by simp [hpj]
    rw [hp0]
    exact hfm.injOn hcm h0m hz

end TickMulti

end SafeAgents
