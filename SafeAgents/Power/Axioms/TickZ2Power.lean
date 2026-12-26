import SafeAgents.Power.Axioms.TickZ2Pair
import SafeAgents.Power.Axioms.TickZ2Algebra

/-!
# (I7-Z) at the gadgets gives formula (2)

The positive half of the repair of (I7-Z) (wave 12, task S3TC).  The individual power is
`F (∑ f(C))` with a capability `C = G (E a^τ)`.  If the powers add at the products of the gadgets
of `TickZ2Gadget.lean` whose events both end by a waypoint move (`AddsAtPairs`), where the mean
discounts multiply (`tickDisc_par`), and if (I5a) holds and `f ≥ 0` on `[0, 1]`, then
`f (G E) = f (G 1) E ^ η` and `F S = λ ld (S / f (G 1))` with `λ, η > 0`
(`power_of_addsAtPairs`).

* `famT`, `famP`: a component with `k` goals of the mean discount 1 (or 0) and `n` goals of the
  mean discount `a^d u`;
* `ipv_sit`, `ipv_par`: the power of a gadget and of a product of gadgets, from the sum form;
* `super_of_axiomI5aTick`: (I5a) makes `f` strictly superadditive, if `f ≥ 0`.
-/

namespace SafeAgents

namespace Z2Gadget

open Set

variable {n m : ℕ}

/-! ### The mean discount of the hitting time lies in `[0, 1]` -/

/-- **The mean discount of the hitting time lies in `[0, 1]`** in an admissible situation of the
Tick domain, for the goals of the counted humans.

* `a`: the discount per unit of time (implicit)
* `ha`: it is positive
* `ha1`: it is at most 1
* `σ`: the situation (implicit)
* `hA`: it is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state

The result is the membership. -/
theorem tickDisc_mem {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {σ : TickSit ℝ} (hA : σ.Adm) {h : σ.S.M}
    {g : σ.Γ} (hg : σ.IsGoal h g) (x : σ.X) :
    LevelCEndPow.tickDisc a σ h g x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨-, -, hσ⟩ := TickSit.levelCEnd_goal hA hg x
  have hPF : (σ.hitTimeLaw h g x).IsProb :=
    (EventGameForm.pathLaw_isProb _ hA.1.gameWF _ hσ _ x).map _
  refine ⟨levelCEnd_expect_nonneg hPF.1 fun o _ => ?_,
    (levelCEnd_expect_le_one hPF fun o _ => ?_).1⟩
  · rcases o with _ | k
    · exact le_rfl
    · exact pow_nonneg ha.le _
  · rcases o with _ | k
    · exact zero_le_one
    · exact pow_le_one₀ ha.le ha1

/-- **The mean discount of the hitting time is positive for a goal that can be reached**, as weak
coverage gives one.

* `a`: the discount per unit of time (implicit)
* `ha`: it is positive
* `ha1`: it is at most 1
* `σ`: the situation (implicit)
* `hA`: it is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: it is a start state
* `hc`: the probability of reaching `g` from `x` is positive

The result is the strict inequality. -/
theorem tickDisc_pos {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {σ : TickSit ℝ} (hA : σ.Adm) {h : σ.S.M}
    {g : σ.Γ} (hg : σ.IsGoal h g) {x : σ.X} (hx : σ.start x = true)
    (hc : 0 < σ.H.cap σ.W.toEventGameForm (fun _ => 1) σ.π h (fun _ _ => 0) g x) :
    0 < LevelCEndPow.tickDisc a σ h g x := by
  refine (tickDisc_mem ha ha1 hA hg x).1.lt_of_ne fun h0 => ?_
  rw [tickDisc_eq_capv ha hA hg hx, σ.selCPaper_capv _ hA hg hx,
    ← σ.levelCEnd_capv_hitTime _ hA hg hx] at h0
  exact (levelCEndGAC_axiomC2aTick (neg_nonneg.2 (Real.log_nonpos ha.le ha1)) σ h g x hA hg
    hx).1 h0.symm hc

/-! ### The individual power of the gadgets -/

/-- **A sum over the pairs of goals** is a double sum.

* `n`: the number of humans (implicit)
* `m`: a natural number (implicit)
* `u`: the summand

The result is the equation between the sum over the list of the pairs and the double sum. -/
theorem sum_product (u : Fin n × Fin m → ℝ) :
    (((List.finRange n).product (List.finRange m)).map u).sum = ∑ i, ∑ j, u (i, j) := by
  simp only [Fin.sum_univ_def]
  generalize List.finRange n = L
  induction L with
  | nil => rfl
  | cons a L ih =>
    show ((List.map (fun b => (a, b)) (List.finRange m) ++ L.product (List.finRange m)).map
      u).sum = _
    rw [List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map]
    rfl

/-- **The sum of the values over the list of the capabilities** as a sum over the goals.

* `α`: the type of the goals (implicit)
* `L`: the list of the goals
* `f`: the function applied to each capability
* `u`: the capability of each goal (implicit)
* `w`: the value of each goal (implicit)
* `h`: `f` of the capability is the value

The result is the equation of the two sums. -/
theorem sum_map_coe {α : Type} (L : List α) (f : ℝ → ℝ) {u w : α → ℝ} (h : ∀ g, f (u g) = w g) :
    (((L.map u : List ℝ) : Multiset ℝ).map f).sum = (L.map w).sum := by
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun g _ => h g)

section Values

variable {C : GACObject ℝ} {I : IPObject ℝ} {f F G : ℝ → ℝ} {a : ℝ}

/-- **The individual power of a gadget** from the sum form: `F` of the sum of `f (G E)` over the
goals, `E` the mean discount of the hitting time.

* `n`: the number of humans (implicit)
* `C`, `I`: the capability and the individual power (implicit)
* `f`, `F`: the inner and the outer function of the sum form (implicit)
* `G`, `a`: the capability is `G` of the mean of `a^τ` (implicit)
* `hform`: that form of the capability
* `hI`: the sum form of the individual power
* `d`: the duration of the event
* `T`, `p`: the targets and the probabilities (implicit)
* `hA`: the gadget is admissible

The result is the equation at `start`. -/
theorem ipv_sit (hform : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
      σ.IsGoal h g → σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x))
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v → v = F (m.map f).sum) (d : ℤ)
    {T : Fin n → St → Bool} {p : Fin n → ℝ} (hA : (sit d true T p).Adm) :
    (sit d true T p).ipv I Mv.human St.start =
      F (∑ g, f (G (LevelCEndPow.tickDisc a (sit d true T p) Mv.human g St.start))) := by
  refine (hI _ _ ⟨sit d true T p, Mv.human, St.start, List.finRange n, T, _, hA,
    List.mem_singleton.2 rfl, rfl, List.nodup_finRange n, rfl, rfl, rfl⟩).trans (congrArg F ?_)
  rw [Fin.sum_univ_def]
  exact sum_map_coe (List.finRange n) f fun g => congrArg f (hform (sit d true T p)
    Mv.human g St.start hA ⟨List.mem_singleton.2 rfl, List.mem_finRange _⟩ rfl)

/-- **The individual power of a product of two gadgets** from the sum form: `F` of the double sum
of `f (G (E E'))`, since the mean discounts multiply (`tickDisc_par`).

* `n`: the number of humans (implicit)
* `m`: a natural number (implicit)
* `C`, `I`: the capability and the individual power (implicit)
* `f`, `F`: the inner and the outer function of the sum form (implicit)
* `G`, `a`: the capability is `G` of the mean of `a^τ` (implicit)
* `ha`: `0 < a`
* `hform`: that form of the capability
* `hI`: the sum form of the individual power
* `T₁`, `p₁`: the targets and the probabilities of the first component (implicit)
* `T₂`, `p₂`: those of the second (implicit)
* `hA₁`, `hA₂`: the two gadgets are admissible
* `hA`: their product is admissible at every start state
* `hk`: a goal of the second that holds at `start` holds at every state

The result is the equation at the pair of the start states. -/
theorem ipv_par (ha : 0 < a) (hform : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
      σ.IsGoal h g → σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x))
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v → v = F (m.map f).sum)
    {T₁ : Fin n → St → Bool} {p₁ : Fin n → ℝ} {T₂ : Fin m → St → Bool} {p₂ : Fin m → ℝ}
    (hA₁ : (sit 1 true T₁ p₁).Adm) (hA₂ : (sit 0 true T₂ p₂).Adm)
    (hA : (par true T₁ p₁ T₂ p₂).Adm)
    (hk : ∀ g, T₂ g St.start = true → ∀ x, T₂ g x = true) :
    (par true T₁ p₁ T₂ p₂).ipv I Mv.human (St.start, St.start, .fresh) =
      F (∑ i, ∑ j, f (G (LevelCEndPow.tickDisc a (sit 1 true T₁ p₁) Mv.human i St.start *
        LevelCEndPow.tickDisc a (sit 0 true T₂ p₂) Mv.human j St.start))) := by
  refine (hI _ _ ⟨par true T₁ p₁ T₂ p₂, Mv.human, (St.start, St.start, .fresh), _, _, _, hA,
    List.mem_singleton.2 rfl, par_goals _ _ _ _ _ _,
    (List.nodup_finRange n).product (List.nodup_finRange m), rfl, rfl, rfl⟩).trans (congrArg F ?_)
  rw [← sum_product fun g => f (G
    (LevelCEndPow.tickDisc a (sit 1 true T₁ p₁) Mv.human g.1 St.start *
      LevelCEndPow.tickDisc a (sit 0 true T₂ p₂) Mv.human g.2 St.start))]
  exact sum_map_coe ((List.finRange n).product (List.finRange m)) f fun g => congrArg f ((hform
    (par true T₁ p₁ T₂ p₂) Mv.human g (St.start, St.start, .fresh) hA (par_isGoal _ _ _ _ _ g)
    rfl).trans (congrArg G (tickDisc_par ha hA₁ hA₂ hA (hk g.2))))

end Values

/-! ### The components with goals of three kinds -/

/-- **The targets of a component of the family**: `k` goals that contain every state (`β = true`)
or only `miss` (`β = false`), and `n` goals `{hit}`.

* `β`: the flag of the first `k` goals
* `k`, `n`: the numbers of the goals

The result maps a goal to its target. -/
def famT (β : Bool) (k n : ℕ) : Fin (k + n) → St → Bool :=
  Fin.append (fun _ x => β || decide (x = St.miss)) (fun _ x => decide (x = St.hit))

/-- **The probabilities of a success in a component of the family**: 1 for the first `k` goals and
`u` for the others.

* `k`, `n`: the numbers of the goals
* `u`: the probability of `hit` when a goal `{hit}` is pursued

The result maps a goal to the probability of `hit`. -/
noncomputable def famP (k n : ℕ) (u : ℝ) : Fin (k + n) → ℝ :=
  Fin.append (fun _ => 1) (fun _ => u)

/-- The probabilities of the family lie in `[0, 1]`.

* `g`: the goal
* `k`, `n`: the numbers of the goals
* `u`: the probability for the goals `{hit}` (implicit)
* `hu`: it lies in `[0, 1]`

The result is the bound for every goal. -/
theorem famP_mem (k n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (g : Fin (k + n)) :
    famP k n u g ∈ Icc (0 : ℝ) 1 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) g
  · rw [famP, Fin.append_left]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [famP, Fin.append_right]
    exact hu

/-- A goal of the family that holds at `start` contains every state.

* `β`: the flag of the first `k` goals
* `k`, `n`: the numbers of the goals
* `g`: the goal
* `h`: it holds at `start`
* `x`: the state

The result is that `g` holds at `x`. -/
theorem famT_kept (β : Bool) (k n : ℕ) (g : Fin (k + n)) (h : famT β k n g St.start = true)
    (x : St) : famT β k n g x = true := by
  revert h
  refine Fin.addCases (fun i => ?_) (fun i => ?_) g
  · simp only [famT, Fin.append_left]
    cases β <;> simp
  · simp only [famT, Fin.append_right]
    simp

/-- **The components of the family are admissible**: with `k ≥ 1`, if the first `k` goals contain
every state, or if there is a goal `{hit}` that is reached with positive probability.

* `d`: the duration of the event (implicit)
* `hd`: it is 0 or 1
* `β`: the flag of the first `k` goals (implicit)
* `k`, `n`: the numbers of the goals (implicit)
* `hk`: `1 ≤ k`
* `u`: the probability of `hit` when a goal `{hit}` is pursued (implicit)
* `hu`: it lies in `[0, 1]`
* `h`: the condition of weak coverage

The result is that the gadget is admissible. -/
theorem fam_adm {d : ℤ} (hd : d = 0 ∨ d = 1) {β : Bool} {k n : ℕ} (hk : 1 ≤ k) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (h : β = true ∨ (1 ≤ n ∧ 0 < u)) :
    (sit d true (famT β k n) (famP k n u)).Adm := by
  rcases h with rfl | ⟨hn, hu0⟩
  · refine sit_adm (w := true) (T := famT true k n) hd nofun (famP_mem k n hu)
      (g := Fin.castAdd n ⟨0, hk⟩) fun x => ?_
    rw [famT, Fin.append_left]
    rfl
  · refine ⟨isTick (w := true) hd nofun _ (famP_mem k n hu), isPolicy _ _ _ _,
      fun h _ x _ => ?_⟩
    have hT : ∀ y, famT β k n (Fin.natAdd k ⟨0, hn⟩) y = decide (y = St.hit) := fun y => by
      rw [famT, Fin.append_right]
    have hP : famP k n u (Fin.natAdd k ⟨0, hn⟩) = u := by rw [famP, Fin.append_right]
    cases x
    · refine ⟨Fin.natAdd k ⟨0, hn⟩, List.mem_finRange _, ?_⟩
      show 0 < (world d true).toEventGameForm.gac (fun _ => 1)
        (fun _ _ => bern (famP k n u (Fin.natAdd k ⟨0, hn⟩))) (famT β k n (Fin.natAdd k ⟨0, hn⟩))
        (fun _ => 0) St.start
      rw [gac_start d (fun _ => rfl) (fun _ _ => rfl), hT, hT, hT, hP]
      simpa using hu0
    · refine ⟨Fin.natAdd k ⟨0, hn⟩, List.mem_finRange _, ?_⟩
      show 0 < (if famT β k n (Fin.natAdd k ⟨0, hn⟩) St.hit = true then (1 : ℝ) else _)
      rw [ite_eq_left (by rw [hT]; rfl)]
      exact one_pos
    · refine ⟨Fin.castAdd n ⟨0, hk⟩, List.mem_finRange _, ?_⟩
      show 0 < (if famT β k n (Fin.castAdd n ⟨0, hk⟩) St.miss = true then (1 : ℝ) else _)
      rw [ite_eq_left (by rw [famT, Fin.append_left]; simp)]
      exact one_pos

/-- **The mean discounts of the family**: 1 or 0 for the first `k` goals, by the flag, and `a^d u`
for the others.

* `a`: the discount per unit of time (implicit)
* `ha`: it is positive
* `d`: the duration of the event
* `β`: the flag of the first `k` goals (implicit)
* `k`, `n`: the numbers of the goals (implicit)
* `u`: the probability of `hit` when a goal `{hit}` is pursued (implicit)
* `hA`: the gadget is admissible
* `w`: a function of the mean discount

The result is the sum of `w` over the goals. -/
theorem fam_sum {a : ℝ} (ha : 0 < a) (d : ℕ) {β : Bool} {k n : ℕ} {u : ℝ}
    (hA : (sit d true (famT β k n) (famP k n u)).Adm) (w : ℝ → ℝ) :
    ∑ g, w (LevelCEndPow.tickDisc a (sit d true (famT β k n) (famP k n u)) Mv.human g St.start) =
      k * w (if β then 1 else 0) + n * w (a ^ d * u) := by
  have h1 : ∀ i : Fin k, LevelCEndPow.tickDisc a (sit d true (famT β k n) (famP k n u)) Mv.human
      (Fin.castAdd n i) St.start = if β then 1 else 0 := fun i => by
    rw [tickDisc_sit ha d hA]
    simp only [famT, famP, Fin.append_left]
    cases β <;> simp
  have h2 : ∀ i : Fin n, LevelCEndPow.tickDisc a (sit d true (famT β k n) (famP k n u)) Mv.human
      (Fin.natAdd k i) St.start = a ^ d * u := fun i => by
    rw [tickDisc_sit ha d hA]
    simp [famT, famP, Fin.append_right]
  rw [Fin.sum_univ_add]
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Z2Gadget

end SafeAgents
