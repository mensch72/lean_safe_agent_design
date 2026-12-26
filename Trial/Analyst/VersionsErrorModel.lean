import Trial.Analyst.VersionsErrorGac

/-!
# How far off a capability is, with the mean over the plays of the model

`InterpMap.Comparable.gac_error_le_met` bounds the error of a capability by the mean sum of the
numbers met on the real play.  The analyst does not know the real play.  If the numbers belong to
the states of the model, the mean may as well be taken over the plays of the model
(`InterpMap.Comparable.gac_error_le_met_model`), and then the bound can be computed from the model
and the numbers alone.

The two bounds need not be equal, since the real play and the model's play may meet the states with
large numbers with different chances (`expected_danger` in `VersionsErrorEx.lean`).
-/

namespace SafeAgents

variable {S S' : GameSig} {X X' K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D]

namespace InterpMap.Comparable

variable {φ : InterpMap S S' X X'} {G : EventGameForm S X K D}
  {σ : StatePolicy S X K} {w : Move S X → K} {G' : EventGameForm S' X' K D}
  {σ' : StatePolicy S' X' K} {w' : Move S' X' → K} {q : K}

/-- **The same bound along the plays of the model**: if the numbers belong to the states of the
model, the mean may be taken over what the model expects.  To compute it one need not know what
happens in reality.

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures and the states of reality and of the model, the
  scalars and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `φ`: the interpretation map
* `G`, `σ`, `w`: reality, what everybody does there, and the weights of its moves
* `G'`, `σ'`, `w'`: the model, what it expects everybody to do, and the weights of its moves
* `q`: the bound of the weights
* `h`: the hypothesis that reality and the model can be compared
* `ε`: the number of each state of the model
* `hε`: the hypothesis that no number is negative
* `hnear`: the hypothesis that at each real state that is no end the law of the next move, read in
  the model, is `ε (φ.st x)`-near the law in the model
* `g`: the goal, a set of states of the model
* `cont`: what the ends of the model are worth
* `hcont`: the hypothesis that this lies between 0 and 1
* `x`: the state of reality

The result is a bound for the absolute value of the difference: `q` times the mean, over the plays
of the model from `φ.st x`, of the sum of the numbers met until the goal is reached. -/
theorem gac_error_le_met_model (h : φ.Comparable G σ w G' σ' w' q) {ε : X' → K}
    (hε : ∀ x, 0 ≤ ε x) (hnear : ∀ x, G.isTerminal x = false →
      FinDist.Near (ε (φ.st x)) ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x)))
    (g : X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (x : X) :
    |G'.gac w' σ' g cont (φ.st x) - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x|
      ≤ q * (G'.pathLawFrom σ' (φ.st x)).expect
        (metSum (fun m => w' m * if G'.hit g m then 0 else 1) ε) := by
  have hhit : ∀ m, G'.hit g (φ.move m) = G.hit (g ∘ φ.st) m :=
    G.hit_map G' φ.E φ.A φ.st h.wp fun _ => rfl
  have hu : G.UnitWeight w := fun m hm => ⟨(h.range m hm).1, (h.range m hm).2.trans h.q_le_one⟩
  have hu' : G'.UnitWeight w' :=
    fun m hm => ⟨(h.range' m hm).1, (h.range' m hm).2.trans h.q_le_one⟩
  set κ : Move S' X' → K := fun m => w' m * if G'.hit g m then 0 else 1 with hκ
  have hκ0 : ∀ m, G'.IsMove m → 0 ≤ κ m ∧ κ m ≤ 1 := by
    intro m hm
    have h1 := hu' m hm
    simp only [hκ]
    split_ifs <;> simp [h1.1, h1.2]
  have hv' : ∀ y, 0 ≤ G'.gacBelow w' σ' g cont y ∧ G'.gacBelow w' σ' g cont y ≤ 1 := fun y =>
    G'.gacBelow_mem_unit h.wf' h.pol' hu' g hcont _ y (Nat.lt_succ_self _)
  have hv : ∀ y, 0 ≤ G.gacBelow w σ (g ∘ φ.st) (cont ∘ φ.st) y ∧
      G.gacBelow w σ (g ∘ φ.st) (cont ∘ φ.st) y ≤ 1 := fun y =>
    G.gacBelow_mem_unit h.wf h.pol hu _ (fun _ => hcont _) _ y (Nat.lt_succ_self _)
  rw [expect_metSum_eq_linValue h.wf' h.pol']
  set U := G'.linValue (fun _ => 1) σ' (fun m => ε m.src) κ (fun _ => 0) with hU
  have hU0 : ∀ y, 0 ≤ U y := by
    intro y
    have h0 : (G'.pathLawFrom σ' y).expect (fun _ => (0 : K)) = 0 := by simp [FinDist.expect]
    rw [hU, ← expect_metSum_eq_linValue h.wf' h.pol']
    exact h0.symm.le.trans (FinDist.expect_mono_charges (G'.pathLaw_isProb h.wf' σ' h.pol' _ y).1
      fun l hl => (metSum_le_sum hε l fun m hm => hκ0 m (isMove_of_mem_history
        (G'.pathLaw_sound h.pol'.onMenu _ y l hl).1 hm)).1)
  have hq := h.q_nonneg
  have key : ∀ x, |G'.gacBelow w' σ' g cont (φ.st x)
      - G.gacBelow w σ (g ∘ φ.st) (cont ∘ φ.st) x| ≤ q * U (φ.st x) := by
    clear x
    intro x
    induction hn : G.rank x using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases Bool.eq_false_or_eq_true (G.isTerminal x) with ht | ht
      · rw [G.gacBelow_of_terminal h.wf.rank_lt h.pol.onMenu _ _ _ ht,
          G'.gacBelow_of_terminal h.wf'.rank_lt h.pol'.onMenu _ _ _ ((h.term x).trans ht)]
        simpa using mul_nonneg hq (hU0 (φ.st x))
      have ht' : G'.isTerminal (φ.st x) = false := (h.term x).trans ht
      have hμ := G.moveLaw_isProb h.wf h.pol ht
      have hμ' := G'.moveLaw_isProb h.wf' h.pol' ht'
      have eU : U (φ.st x) = ((G'.moveLaw σ' (φ.st x)).expect fun m => κ m * U m.dst)
          + ε (φ.st x) := by
        rw [hU, G'.linValue_of_not_terminal h.wf'.rank_lt _ h.pol'.onMenu _ _ _ ht', ← hU,
          ← FinDist.expect_add_const hμ'.2]
        refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
        obtain ⟨hsrc, -, -⟩ := G'.moveLaw_charges h.pol'.onMenu ⟨p.2, hp, hp0⟩
        rw [hsrc, one_mul, add_comm]
      rw [G.gacBelow_of_not_terminal h.wf.rank_lt h.pol.onMenu _ _ _ ht,
        G'.gacBelow_of_not_terminal h.wf'.rank_lt h.pol'.onMenu _ _ _ ht']
      -- one step from numbers `a` in `[0, 1]`, in reality and in the model
      have hnear' : ∀ a : X' → K, (∀ y, 0 ≤ a y ∧ a y ≤ 1) →
          |((G.moveLaw σ x).expect fun m =>
              w' (φ.move m) * if G'.hit g (φ.move m) then 1 else a (φ.move m).dst)
            - (G'.moveLaw σ' (φ.st x)).expect fun m => w' m * if G'.hit g m then 1 else a m.dst|
            ≤ ε (φ.st x) * q := by
        intro a ha
        have h1 := FinDist.Near.abs_sub_le_range (f := fun m => w' m * if G'.hit g m then 1
          else a m.dst) (lo := 0) (hnear x ht) (hμ.map _) hμ' hq (fun m hm => by
            have hwm : 0 ≤ w' m ∧ w' m ≤ q := by
              rcases hm with hm | hm
              · obtain ⟨m₀, hm₀, rfl⟩ := FinDist.charges_map_iff.1 hm
                rw [h.weight]
                exact h.range _ (G.moveLaw_charges h.pol.onMenu hm₀).2.1
              · exact h.range' _ (G'.moveLaw_charges h.pol'.onMenu hm).2.1
            have h2 : 0 ≤ (if G'.hit g m then 1 else a m.dst) ∧
                (if G'.hit g m then 1 else a m.dst) ≤ 1 := by
              split_ifs
              · simp
              · exact ha _
            rw [zero_add]
            exact ⟨mul_nonneg hwm.1 h2.1, (mul_le_of_le_one_right hwm.1 h2.2).trans hwm.2⟩)
        rwa [FinDist.expect_map] at h1
      have hstep : ∀ m, (G.moveLaw σ x).Charges m → w' (φ.move m) = w m ∧ 0 ≤ w m ∧
          |G'.gacBelow w' σ' g cont (φ.st m.dst) - G.gacBelow w σ (g ∘ φ.st) (cont ∘ φ.st) m.dst|
            ≤ q * U (φ.st m.dst) := by
        intro m hm
        obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges h.pol.onMenu hm
        have hlt := h.wf.rank_lt m hmv
        rw [hsrc, hn] at hlt
        exact ⟨h.weight m, (h.range m hmv).1, ih _ hlt m.dst rfl⟩
      have hκU : ((G'.moveLaw σ' (φ.st x)).expect fun m => q * (κ m * U m.dst))
          = q * (U (φ.st x) - ε (φ.st x)) := by
        rw [FinDist.expect_const_mul, eU, add_sub_cancel_right]
      have hup := hnear' (fun y => min 1 (G'.gacBelow w' σ' g cont y + q * U y)) fun y =>
        ⟨le_min zero_le_one (add_nonneg (hv' y).1 (mul_nonneg hq (hU0 y))), min_le_left _ _⟩
      have hdn := hnear' (fun y => max 0 (G'.gacBelow w' σ' g cont y - q * U y)) fun y =>
        ⟨le_max_left _ _, max_le zero_le_one
          (by linarith [(hv' y).2, mul_nonneg hq (hU0 y)])⟩
      have a1 : ((G.moveLaw σ x).expect fun m => w m * if G.hit (g ∘ φ.st) m then 1
            else G.gacBelow w σ (g ∘ φ.st) (cont ∘ φ.st) m.dst)
          ≤ (G.moveLaw σ x).expect fun m => w' (φ.move m) * if G'.hit g (φ.move m) then 1
            else min 1 (G'.gacBelow w' σ' g cont (φ.move m).dst + q * U (φ.move m).dst) := by
        refine FinDist.expect_mono_charges hμ.1 fun m hm => ?_
        obtain ⟨b1, b2, b3⟩ := hstep m hm
        rw [b1, hhit]
        refine mul_le_mul_of_nonneg_left ?_ b2
        split_ifs
        · exact le_rfl
        · refine le_min (hv _).2 ?_
          change _ ≤ G'.gacBelow w' σ' g cont (φ.st m.dst) + q * U (φ.st m.dst)
          linarith [(abs_le.1 b3).1]
      have a2 : ((G.moveLaw σ x).expect fun m => w' (φ.move m) * if G'.hit g (φ.move m) then 1
            else max 0 (G'.gacBelow w' σ' g cont (φ.move m).dst - q * U (φ.move m).dst))
          ≤ (G.moveLaw σ x).expect fun m => w m * if G.hit (g ∘ φ.st) m then 1
            else G.gacBelow w σ (g ∘ φ.st) (cont ∘ φ.st) m.dst := by
        refine FinDist.expect_mono_charges hμ.1 fun m hm => ?_
        obtain ⟨b1, b2, b3⟩ := hstep m hm
        rw [b1, hhit]
        refine mul_le_mul_of_nonneg_left ?_ b2
        split_ifs
        · exact le_rfl
        · refine max_le (hv _).1 ?_
          change G'.gacBelow w' σ' g cont (φ.st m.dst) - q * U (φ.st m.dst) ≤ _
          linarith [(abs_le.1 b3).2]
      have a3 : ((G'.moveLaw σ' (φ.st x)).expect fun m => w' m * if G'.hit g m then 1
            else min 1 (G'.gacBelow w' σ' g cont m.dst + q * U m.dst))
          ≤ ((G'.moveLaw σ' (φ.st x)).expect fun m => w' m * if G'.hit g m then 1
            else G'.gacBelow w' σ' g cont m.dst)
            + (G'.moveLaw σ' (φ.st x)).expect fun m => q * (κ m * U m.dst) := by
        rw [← FinDist.expect_add_fun]
        refine FinDist.expect_mono_charges hμ'.1 fun m hm => ?_
        have b1 := (h.range' m (G'.moveLaw_charges h.pol'.onMenu hm).2.1).1
        simp only [hκ]
        split_ifs
        · simp
        · have := mul_le_mul_of_nonneg_left (min_le_right 1
            (G'.gacBelow w' σ' g cont m.dst + q * U m.dst)) b1
          linarith
      have a4 : ((G'.moveLaw σ' (φ.st x)).expect fun m => w' m * if G'.hit g m then 1
            else G'.gacBelow w' σ' g cont m.dst)
          ≤ ((G'.moveLaw σ' (φ.st x)).expect fun m => w' m * if G'.hit g m then 1
            else max 0 (G'.gacBelow w' σ' g cont m.dst - q * U m.dst))
            + (G'.moveLaw σ' (φ.st x)).expect fun m => q * (κ m * U m.dst) := by
        rw [← FinDist.expect_add_fun]
        refine FinDist.expect_mono_charges hμ'.1 fun m hm => ?_
        have b1 := (h.range' m (G'.moveLaw_charges h.pol'.onMenu hm).2.1).1
        simp only [hκ]
        split_ifs
        · simp
        · have := mul_le_mul_of_nonneg_left (le_max_right 0
            (G'.gacBelow w' σ' g cont m.dst - q * U m.dst)) b1
          linarith
      rw [hκU] at a3 a4
      have c1 := (abs_le.1 hup).2
      have c2 := (abs_le.1 hdn).1
      refine abs_le.2 ⟨?_, ?_⟩ <;> linarith
  unfold EventGameForm.gac
  rw [Function.comp_apply]
  split_ifs with hx
  · simpa using mul_nonneg hq (hU0 (φ.st x))
  · exact key x

end InterpMap.Comparable

end SafeAgents
