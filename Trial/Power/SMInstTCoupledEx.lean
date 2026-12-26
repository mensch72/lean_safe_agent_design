import SafeAgents.Power.Axioms.SMInstTZero
import SafeAgents.Power.Axioms.SMEvChainPlay
import Trial.Power.SMSplitGoalVerdict
import Trial.Power.SMInstTCoupled

/-!
# Trial: Splitting a wait: one coupling of the goals leaves no path of power, another gives one

`notes/phase-a-g-semimarkov.md`, Section 3.6 (ruling 112). The variants of the coupling are
defined and compared in `Trial/Power/SMInstTCoupled.lean`. Here, for the situations with one
counted human and two goals (`TimedSit.reSit`):

* `TimedSit.not_instPathBy_goalUnit`: with `goalUnit`, which leaves the goals at the new states
  free, no play of a positive duration has a path of P, if one goal always holds and the other
  never holds.
* `TimedSit.instPathBy_heldUnit`: with `heldUnit`, which holds the goals during the waits, every
  play has a path of P, if both goals always hold; the path is constant before the end.
* `TimedSit.exists_instPathBy_heldUnit`: such a play of the duration 1 exists.

The example of the path is a simple one: P is the same at all start states. For goals that do not
hold yet the path is open (`Trial/Power/SMInstTCoupled.lean`).
-/

namespace SafeAgents

open Set

namespace TimedSit

/-! ### Situations with one human and two goals -/

/-- **A goal that holds at a state is attained there now**: the first start state of every
history is in the goal.

* `σ`: the timed situation
* `h`, `g`: the human and the goal (implicit)
* `w`: the state (implicit)
* `ht`: `g` holds at `w`

The result is `σ.AttainedNow h g w`. -/
theorem attainedNow_of_target_true (σ : TimedSit ℝ) {h : σ.S.M} {g : σ.Γ} {w : σ.X}
    (ht : σ.target h g w = true) : σ.AttainedNow h g w := by
  intro o ho
  obtain ⟨hist, -, rfl⟩ := FinDist.charges_map_iff.1 ho
  have hl : σ.W.startSeq w hist = w :: (hist.filter fun m => σ.W.wp m.e m.y).map Move.dst := rfl
  show ((σ.W.startSeq w hist).find? (σ.target h g)).map (fun y => σ.t y - σ.t w) = some 0
  rw [hl, List.find?_cons_of_pos ht]
  simp

/-- **A split with another record is goal-coupled** to the situation with another record, if the
sets of states of the two goals agree at the old states.

* `σ`, `σ'`: the timed situation and its split (implicit)
* `ι`, `new`: the embedding and the new states (implicit)
* `hS`: `σ'` splits waits of `σ`
* `μ`: the map of the movers
* `h₀`: the counted human
* `tg`, `tg'`: the sets of states of the two goals in `σ` and in `σ'` (implicit)
* `ht`: they agree at the old states

The result is `GoalSplitOf` for the two situations with these records. -/
theorem reSit_goalSplitOf {σ σ' : TimedSit ℝ} {ι : σ.X → σ'.X} {new : σ'.X → Bool}
    (hS : σ.SplitOf σ' ι new) (μ : σ.S.M → σ'.S.M) (h₀ : σ.S.M) {tg : Bool → σ.X → Bool}
    {tg' : Bool → σ'.X → Bool} (ht : ∀ g x, tg' g (ι x) = tg g x) :
    (σ.reSit h₀ tg).GoalSplitOf (σ'.reSit (μ h₀) tg') ι new μ id :=
  ⟨hS, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun _ g _ => ⟨g, rfl⟩,
    fun _ _ => rfl, fun _ g x => ht g x⟩

/-- **The aggregate at a state where both goals of the one counted human hold** is that of the
profile `{1, 1}` of capabilities, under (C3-t).

* `C`, `I`, `P`: the objects of the levels C, I and P (`I` and `P` explicit)
* `hC3`: (C3-t)
* `σ`: the timed situation (implicit)
* `hA`: `σ` is admissible
* `hU`: `σ` has unit weights
* `h`: the human (implicit)
* `hh`: `h` is the one counted human
* `g₁`, `g₂`: the two goals (implicit)
* `hne`: they are different
* `hc`: they are the goals of `h`
* `y`: the state (implicit)
* `hy`: `y` is a start state
* `h₁`, `h₂`: both goals hold at `y`

The result is a power `i` with `SMIPAt C I {1, 1} i` and `SMPPAt I P {i} (P(y))`. -/
theorem ppv_of_two_goals {C : GACObject ℝ} (I : IPObject ℝ) (P : PPObject ℝ)
    (hC3 : AxiomC3tSM C) {σ : TimedSit ℝ} (hA : σ.Adm) (hU : σ.Unit) {h : σ.S.M}
    (hh : σ.humans = [h]) {g₁ g₂ : σ.Γ} (hne : g₁ ≠ g₂)
    (hc : ∀ g, (σ.H.goals h).carrier g ↔ g = g₁ ∨ g = g₂) {y : σ.X} (hy : σ.start y = true)
    (h₁ : σ.target h g₁ y = true) (h₂ : σ.target h g₂ y = true) :
    ∃ i, SMIPAt C I (1 ::ₘ {1}) i ∧ SMPPAt I P (i ::ₘ 0) (σ.ppv P y) := by
  have hh' : h ∈ σ.humans := by rw [hh]; exact List.mem_singleton_self _
  obtain ⟨goals, tg, vol, hL⟩ := hA.1.1.listed h hh'
  have hL' : σ.H.goals h = GoalSet.listed [g₁, g₂] tg vol := by
    have e : (fun g => g ∈ goals) = fun g => g ∈ [g₁, g₂] := by
      funext g
      have := hc g
      rw [hL] at this
      exact propext (this.trans (by simp))
    rw [hL]
    unfold GoalSet.listed
    rw [e]
  have e₁ : σ.capv C h g₁ y = 1 := (hC3 σ h g₁ y hA ⟨hh', (hc g₁).2 (Or.inl rfl)⟩ hy).1
    (σ.attainedNow_of_target_true h₁)
  have e₂ : σ.capv C h g₂ y = 1 := (hC3 σ h g₂ y hA ⟨hh', (hc g₂).2 (Or.inr rfl)⟩ hy).1
    (σ.attainedNow_of_target_true h₂)
  refine ⟨σ.ipv I h y, ⟨σ.toSemiMarkovSit, h, y, [g₁, g₂], tg, vol, hA.1, hh', hL', by simp [hne],
    hy, ?_, rfl⟩, ⟨σ.toSemiMarkovSit, y, hA.1, hU, by rw [hh]; exact List.cons_ne_nil _ _, hy, ?_,
    rfl⟩⟩
  · show (([σ.capv C h g₁ y, σ.capv C h g₂ y] : List ℝ) : Multiset ℝ) = _
    rw [e₁, e₂]
    rfl
  · rw [hh]
    rfl

/-! ### Free goals at the new states are not enough -/

/-- **With `goalUnit` a play of a positive duration has no path of P** in a situation with one
counted human who has a goal that always holds (`true`) and a goal that never holds (`false`),
under (C2a), (C3-t) and the monotony of (I2a) and (P2a): one goal-coupled split lets the goal
`false` hold at the new states, another does not.

* `C`, `I`, `P`: the objects of the levels C, I and P (implicit)
* `hC2`, `hC3`, `hI2`, `hP2`: (C2a), (C3-t), (I2a) and (P2a)
* `σ`: the timed situation (implicit)
* `hA`, `hU`: `σ` is admissible and has unit weights
* `h₀`: the counted human (implicit)
* `hh`: `h₀` is a counted human of `σ`
* `x`, `hist`: the start state and the moves of the play (implicit)
* `hp`: `hist` is a play from `x`
* `hD`: the play has a positive duration
* `p`: a function of the age

The result is `¬ InstPathBy goalUnit P (σ.reSit h₀ fun g _ => g) x hist p`. -/
theorem not_instPathBy_goalUnit {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hC2 : AxiomC2aSM C) (hC3 : AxiomC3tSM C) (hI2 : AxiomI2aSM C I) (hP2 : AxiomP2aSM I P)
    {σ : TimedSit ℝ} (hA : σ.Adm) (hU : σ.Unit) {h₀ : σ.S.M} (hh : h₀ ∈ σ.humans) {x : σ.X}
    {hist : List (Move σ.S σ.X)} (hp : σ.IsPlay x hist)
    (hD : 0 < σ.t (EventGameForm.endState x hist) - σ.t x) (p : ℝ → ℝ) :
    ¬ InstPathBy goalUnit P (σ.reSit h₀ fun g _ => g) x hist p := by
  intro hI
  -- an age that is not the age of a start state of the play
  obtain ⟨u, ⟨hu0, huD⟩, hun⟩ := (Set.Ioo_infinite hD).exists_notMem_finset
    ((σ.W.startSeq x hist).map fun y => σ.t y - σ.t x).toFinset
  obtain ⟨σ', ι, new, μ, γ, hist', a, b, y, hA', -, hG, hp', hf, hd, hw, hb⟩ :=
    smGoalSplitExposureUnit σ x hist hA hU hp u hu0.le huD
  have hS := hG.splitOf
  have hh' : μ h₀ ∈ σ'.humans := by rw [hG.2.1]; exact List.mem_map_of_mem hh
  have hym : y ∈ σ'.W.startSeq (ι x) hist' := by rw [hd]; simp
  have hy : σ'.start y = true :=
    SMEvChain.start_of_mem_startSeq hA'.1.1.starts hp'.2.1 hp'.1 hym
  have hnew : new y = true := by
    by_contra hn
    have hm : y ∈ (σ'.W.startSeq (ι x) hist').filter fun z => !new z :=
      List.mem_filter.2 ⟨hym, by simpa using hn⟩
    rw [hf] at hm
    obtain ⟨w, hwm, rfl⟩ := List.mem_map.1 hm
    rw [hS.1 w] at hw
    exact hun (List.mem_toFinset.2 (List.mem_map.2 ⟨w, hwm, hw⟩))
  -- the two splits
  have htA : ∀ z, (fun g z => g || new z : Bool → σ'.X → Bool) true z = true := fun _ => rfl
  have key : ∀ tg' : Bool → σ'.X → Bool, (∀ z, tg' true z = true) → (∀ g v, tg' g (ι v) = g) →
      p u = (σ'.reSit (μ h₀) tg').ppv P y := fun tg' h1 h2 =>
    (hI.2.1 u hu0.le huD).2 _ ⟨σ'.reSit (μ h₀) tg', ι, new, hist', a, b, y,
      σ'.reSit_adm hA' hh' y tg' h1, ⟨σ'.reSit_unit (μ h₀) tg', μ, id,
        reSit_goalSplitOf hS μ h₀ h2⟩, hp', hf, hd, hw, hb, rfl⟩
  have eA := key (fun g z => g || new z) htA fun g v => by rw [hS.2.1 v, Bool.or_false]
  have eB := key (fun g _ => g) (fun _ => rfl) fun _ _ => rfl
  have hA0 : (σ'.reSit (μ h₀) fun g z => g || new z).capv C (μ h₀) false y = 1 :=
    (hC3 (σ'.reSit (μ h₀) fun g z => g || new z) (μ h₀) false y
      (σ'.reSit_adm hA' hh' y _ htA) (σ'.reSit_isGoal (μ h₀) _ false) hy).1
      (attainedNow_of_target_true (σ'.reSit (μ h₀) fun g z => g || new z)
        (show (false || new y) = true by rw [hnew]; rfl))
  have hA1 := reSit_capv_one hC3 σ' hA' hh' (fun g z => g || new z) htA true (fun _ => rfl) hy
  have hB0 := reSit_capv_zero hC2 σ' hA' hh' (fun g _ => g) (fun _ => rfl) rfl hy
  have hB1 := reSit_capv_one hC3 σ' hA' hh' (fun g _ => g) (fun _ => rfl) true (fun _ => rfl) hy
  have hlt := hI2.1 {1} 0 1 _ _ (σ'.reSit_smIPAt C I hA' hh' _ (fun _ => rfl) hy hB0 hB1)
    (σ'.reSit_smIPAt C I hA' hh' _ htA hy hA0 hA1) zero_lt_one
  have hPlt := hP2.1 0 _ _ _ _ (σ'.reSit_smPPAt I P hA' hh' _ (fun _ => rfl) hy)
    (σ'.reSit_smPPAt I P hA' hh' _ htA hy) hlt
  exact absurd (eB.symm.trans eA) hPlt.ne

/-! ### With the goals held during the waits a play of a positive duration has a path -/

/-- **With `heldUnit` every play has a path of P** in a situation with one counted human whose two
goals always hold, under (C3-t), (I1a) and (P1a): both goals hold at every start state of every
held split, so P is one constant up to the end of the play.

* `C`, `I`, `P`: the objects of the levels C, I and P (implicit)
* `hC3`, `hI1`, `hP1`: (C3-t), (I1a) and (P1a)
* `σ`: the timed situation (implicit)
* `hA`, `hU`: `σ` is admissible and has unit weights
* `h₀`: the counted human (implicit)
* `hh`: `h₀` is a counted human of `σ`
* `x`, `hist`: the start state and the moves of the play (implicit)
* `hp`: `hist` is a play from `x`

The result is the path that is P at `x` before the end of the play and P at the end state from
the end on. -/
theorem instPathBy_heldUnit {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hC3 : AxiomC3tSM C) (hI1 : AxiomI1aSM C I) (hP1 : AxiomP1aSM I P) {σ : TimedSit ℝ}
    (hA : σ.Adm) (hU : σ.Unit) {h₀ : σ.S.M} (hh : h₀ ∈ σ.humans) {x : σ.X}
    {hist : List (Move σ.S σ.X)} (hp : σ.IsPlay x hist) :
    InstPathBy heldUnit P (σ.reSit h₀ fun _ _ => true) x hist fun u =>
      if u < 0 then 0 else if u < σ.t (EventGameForm.endState x hist) - σ.t x then
        (σ.reSit h₀ fun _ _ => true).ppv P x
      else (σ.reSit h₀ fun _ _ => true).ppv P (EventGameForm.endState x hist) := by
  have hx : σ.start x = true := hp.1
  have hcar : ∀ (ρ : TimedSit ℝ) (h : ρ.S.M) (g : Bool),
      ((ρ.reSit h fun _ _ => true).H.goals h).carrier g ↔ g = false ∨ g = true := fun ρ h g => by
    show g ∈ [false, true] ↔ _
    simp
  obtain ⟨i, hi, hiP⟩ := ppv_of_two_goals (C := C) I P hC3 (σ := σ.reSit h₀ fun _ _ => true)
    (σ.reSit_adm hA hh x _ fun _ => rfl) (σ.reSit_unit h₀ _) (h := h₀) rfl (g₁ := false)
    (g₂ := true) Bool.false_ne_true (hcar σ h₀) (y := x) hx rfl rfl
  refine ⟨fun u hu => ite_eq_left hu, fun u hu huD => ⟨?_, ?_⟩, fun u huD => ?_⟩
  · -- some held split exposes the age
    obtain ⟨σ', ι, new, μ, γ, hist', a, b, y, hA', -, hG, hp', hf, hd, hw, hb⟩ :=
      smGoalSplitExposureUnit σ x hist hA hU hp u hu huD
    have hh' : μ h₀ ∈ σ'.humans := by rw [hG.2.1]; exact List.mem_map_of_mem hh
    exact ⟨_, σ'.reSit (μ h₀) fun _ _ => true, ι, new, hist', a, b, y,
      σ'.reSit_adm hA' hh' y _ fun _ => rfl, ⟨σ'.reSit_unit (μ h₀) _, μ, id,
        reSit_goalSplitOf hG.splitOf μ h₀ fun _ _ => rfl, fun _ _ _ _ _ e => e,
        fun _ _ _ _ _ => rfl⟩, hp', hf, hd, hw, hb, rfl⟩
  · -- all held splits agree
    rintro p₀ ⟨σ', ι, new, hist', a, b, y, hA', ⟨hU', μ, γ, hG, hinj, hheld⟩, hp', hf, hd, hw, hb,
      rfl⟩
    have hym : y ∈ σ'.W.startSeq (ι x) hist' := by rw [hd]; simp
    have hy : σ'.start y = true :=
      SMEvChain.start_of_mem_startSeq hA'.1.1.starts hp'.2.1 hp'.1 hym
    have hold : ∀ z ∈ σ'.W.startSeq (ι x) hist', new z = false →
        ∃ w, w ∈ σ.W.startSeq x hist ∧ ι w = z := fun z hz hn => by
      have hm : z ∈ (σ'.W.startSeq (ι x) hist').filter fun z => !new z :=
        List.mem_filter.2 ⟨hz, by simp [hn]⟩
      rw [hf] at hm
      exact List.mem_map.1 hm
    have ht : ∀ g, σ'.target (μ h₀) (γ g) y = true := by
      intro g
      cases hn : new y
      · obtain ⟨w, -, rfl⟩ := hold y hym hn
        exact hG.2.2.2.2.2.2.2 h₀ g w
      · -- the last old state before `y`
        have hl : σ'.W.startSeq (ι x) hist'
            = ι x :: (hist'.filter fun m => σ'.W.wp m.e m.y).map Move.dst := rfl
        have hxa : ι x ∈ a.filter fun y => !new y := by
          rcases a with _ | ⟨a₀, a⟩
          · rw [hl, List.nil_append] at hd
            rw [← (List.cons.inj hd).1, hG.1.2.1 x] at hn
            exact absurd hn Bool.false_ne_true
          · rw [hl, List.cons_append] at hd
            rw [← (List.cons.inj hd).1]
            exact List.mem_filter.2 ⟨List.mem_cons_self, by rw [hG.1.2.1 x]; rfl⟩
        have hne : (a.filter fun y => !new y) ≠ [] := List.ne_nil_of_mem hxa
        have hlast := List.mem_filter.1 (List.getLast_mem hne)
        obtain ⟨w, -, hwl⟩ := hold _ (by rw [hd]; exact List.mem_append_left _ hlast.1)
          (by simpa using hlast.2)
        have hin : (σ.reSit h₀ fun _ _ => true).InWaitOf σ' ι new w y :=
          ⟨hn, x, hist', a, (a.filter fun y => !new y).dropLast, b, hx, hp'.2.1, hd, by
            rw [hwl]
            exact (List.dropLast_append_getLast hne).symm⟩
        exact hheld w y hin h₀ g
    have hgoal : ∀ g, (σ.reSit h₀ fun _ _ => true).IsGoal h₀ g := σ.reSit_isGoal h₀ _
    obtain ⟨j, hj, hjP⟩ := ppv_of_two_goals (C := C) I P hC3 hA' hU' (h := μ h₀) hG.2.1
      (g₁ := γ false) (g₂ := γ true)
      (fun e => Bool.false_ne_true (hinj h₀ false true (hgoal false) (hgoal true) e))
      (fun g' => ⟨fun hg' => by
          obtain ⟨g, rfl⟩ := hG.2.2.2.2.2.1 h₀ g' hg'
          cases g
          · exact Or.inl rfl
          · exact Or.inr rfl,
        fun hg' => by
          rcases hg' with rfl | rfl
          · exact (hG.2.2.2.2.1 h₀ false).2 (hgoal false).2
          · exact (hG.2.2.2.2.1 h₀ true).2 (hgoal true).2⟩)
      hy (ht false) (ht true)
    have hij : i = j := hI1 _ _ _ hi hj
    subst hij
    show (if u < 0 then (0 : ℝ) else if u < _ then _ else _) = _
    have huD' : u < σ.t (EventGameForm.endState x hist) - σ.t x := huD
    rw [ite_eq_right (not_lt.2 hu), ite_eq_left huD']
    exact hP1 _ _ _ hiP hjP
  · have huD' : σ.t (EventGameForm.endState x hist) - σ.t x ≤ u := huD
    have hu : ¬ u < 0 := by
      have h0 : σ.t x ≤ σ.t (EventGameForm.endState x hist) := by
        obtain ⟨a, w, ha, hw⟩ := σ.time_endState hA.2 x hist hp.2.1
        have hm := startSeq_timeMono hA.2 x hist hp.2.1
        have hl : σ.W.startSeq x hist
            = x :: (hist.filter fun m => σ.W.wp m.e m.y).map Move.dst := rfl
        rw [hw]
        have hwm : w ∈ σ.W.startSeq x hist := by rw [ha]; simp
        rw [hl] at hm hwm
        exact evTimeMono_head_le x _ hm w hwm
      exact not_lt.2 (by linarith)
    show (if u < 0 then (0 : ℝ) else if u < _ then _ else _) = _
    rw [ite_eq_right hu, ite_eq_right (not_lt.2 huD')]
    rfl

/-- **The held reading is not empty on waits**: under (C3-t), (I1a) and (P1a) some play of the
duration 1, of an admissible situation with unit weights and a counted human, has a path of P read
with held splits. The play is that of the chain of one link of the duration 1
(`SMEvChain.chainHist`), the human has two goals that always hold.

* `C`, `I`: the objects of the levels C and I (implicit)
* `P`: the aggregate object (implicit)
* `hC3`, `hI1`, `hP1`: (C3-t), (I1a) and (P1a)

The result is that existence. -/
theorem exists_instPathBy_heldUnit {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hC3 : AxiomC3tSM C) (hI1 : AxiomI1aSM C I) (hP1 : AxiomP1aSM I P) :
    ∃ (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)) (p : ℝ → ℝ), σ.Adm ∧ σ.Unit ∧
      σ.humans ≠ [] ∧ σ.IsPlay x hist ∧
      σ.t (EventGameForm.endState x hist) - σ.t x = 1 ∧ InstPathBy heldUnit P σ x hist p := by
  have hA : (SMEvChain.sit SMSplitGoal.spec 1).Adm :=
    SMEvChain.sit_adm ⟨fun _ => zero_le_one, fun _ => le_rfl⟩ one_pos
  have hh : SMGadget.Mv.human ∈ (SMEvChain.sit SMSplitGoal.spec 1).humans :=
    List.mem_singleton_self _
  have hp := SMEvChain.isPlay_chainHist SMSplitGoal.spec 1
  refine ⟨(SMEvChain.sit SMSplitGoal.spec 1).reSit SMGadget.Mv.human fun _ _ => true,
    SMEvChain.St.x 0, SMEvChain.chainHist 0 SMSplitGoal.spec.n, _,
    reSit_adm _ hA hh (SMEvChain.St.x 0) _ fun _ => rfl, reSit_unit _ _ _, List.cons_ne_nil _ _,
    hp, ?_, instPathBy_heldUnit hC3 hI1 hP1 hA (fun _ _ _ => rfl) hh hp⟩
  show SMSplitGoal.spec.time (EventGameForm.endState (SMEvChain.St.x 0)
    (SMEvChain.chainHist 0 SMSplitGoal.spec.n)) - SMSplitGoal.spec.time (SMEvChain.St.x 0) = 1
  rw [SMEvChain.endState_chainHist]
  simp [SMEvChain.Spec.time, SMEvChain.Spec.T, SMSplitGoal.spec]

end TimedSit

end SafeAgents
