import Responsibility.Results.Mar_odrsuw_ck

/-!
# (OPR) and (MAR) for odrsuw.xky (7zq)

odrsuw.xky is `odrsuw.z.supB (evPos.gate odrsuw.zW)`, `odrsuw.z` the atom maximum of
`odrsuw.gate odrsuw`, `odrsuw.zW = odrsuw.z.supB evInd`.

* Fig. 1(c) (`MinProb`, (OPR)): the group owns one label and nothing is unavoidable for
  odrsuw, so `odrsuw.z` is odrsuw there; every strategy has a harmful possible outcome, so the
  unavoidable responsibility of `odrsuw.zW` is at least `1` and the gate cuts the augmentation:
  odrsuw.xky is odrsuw on Fig. 1(c) (`odrsuw_xky_MinProb`), and (OPR) passes from odrsuw.
* Fig. 1(d) (`Multiple`, (MAR)): the labels form one atom and rescuing is a clean safe
  strategy, so `odrsuw.z` is odrsuw and the augmentation is active: the harmful outcomes
  reached with positive probability get `1`.  The values are `max (1 − p) [p < 1]` at `v6`
  and `max (2 − p) 1 = 2 − p` at `v5`: `1 < 2 − p` for `p < 1`, `0 < 1` at `p = 1`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open Examples

/-! ### Fig. 1(c) -/

section minprob
open MinProb

theorem odrsuw_xk_MinProb (a b : ℚ) (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : b ≤ 1) (x : Path (T a b)) :
    (odrsuw_xk ℚ).Rb Sg ag (T a b) ε G x = (odrsuw (ownerInfos ℚ)).Rb Sg ag (T a b) ε G x := by
  have hc1 : (labelsOf ag G).card ≤ 1 := by decide
  show (odrsuw_x ℚ).atomMax.Rb _ _ _ _ _ _ = _
  rw [RF.atomMax_Rb_card _ odrsuw_x_ownOnly odrsuw_x_tame _ _ _ hc1, odrsuw_x_Rb,
    if_pos (MinProb.unavoidable_odrsuw a b h1 h2 h3)]

theorem odrsuw_xk_Rf_MinProb (a b : ℚ) (x : Path (T a b)) :
    (odrsuw_xk ℚ).Rf Sg ag (T a b) ε G x = (odrsuw (ownerInfos ℚ)).Rf Sg ag (T a b) ε G x := by
  have hc1 : (labelsOf ag G).card ≤ 1 := by decide
  show (odrsuw_x ℚ).atomMax.Rf _ _ _ _ _ _ = _
  rw [RF.atomMax_Rf_card _ odrsuw_x_ownOnly odrsuw_x_tame _ _ _ hc1]
  rfl

/-- every strategy has a harmful possible outcome, so `odrsuw.zW` has unavoidable
responsibility -/
theorem unavoidable_zW_ne (a b : ℚ) : (odrsuw_xkw ℚ).unavoidable ag (T a b) ε G ≠ 0 := by
  intro h0
  obtain ⟨σ, hσ⟩ := ((odrsuw_xkw ℚ).unavoidable_eq_zero_iff ag (T a b) ε G
    fun x => odrsuw_xkw_Rb_nonneg Sg ag (T a b) ε G x).1 h0
  have hev : ∀ x : Path (T a b), x.inEvent ε → 1 ≤ (odrsuw_xkw ℚ).Rb Sg ag (T a b) ε G x := fun x hx => by
    rw [RF.supB_Rb, RF.evInd_Rb, if_pos hx]
    exact le_max_right _ _
  rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) (σ 0) with hs | hs
  · let x : Path (T a b) := .cons (.dec 0) (.cons (.chn 1) .here)
    have hx := hσ x rfl (by simp [x, T, TK, Path.follows, hs]; rfl)
    have := hev x (by
      show ∃ o, _ = some o ∧ ε o
      exact ⟨3, rfl, Or.inl rfl⟩)
    rw [hx] at this; norm_num at this
  · let x : Path (T a b) := .cons (.dec 1) (.cons (.chn 1) .here)
    have hx := hσ x rfl (by simp [x, T, TK, Path.follows, hs]; rfl)
    have := hev x (by
      show ∃ o, _ = some o ∧ ε o
      exact ⟨5, rfl, Or.inr rfl⟩)
    rw [hx] at this; norm_num at this

theorem odrsuw_xky_MinProb (a b : ℚ) (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : b ≤ 1) (x : Path (T a b)) :
    (odrsuw_xky ℚ).Rb Sg ag (T a b) ε G x = (odrsuw (ownerInfos ℚ)).Rb Sg ag (T a b) ε G x := by
  rw [odrsuw_xky_Rb, if_neg (unavoidable_zW_ne a b), odrsuw_xk_MinProb a b h1 h2 h3,
    max_eq_left ((odrsuw_tame _).Rb_nonneg _ _ _ _ _ _)]

end minprob

/-- **odrsuw.xky has (OPR)** -/
theorem odrsuw_xky_OPR : (odrsuw_xky ℚ).OPR := by
  intro p q p' q' hp hpq hq hc
  have hb' : 0 ≤ p' ∧ p' < q' ∧ q' ≤ 1 := by
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
    · exact ⟨hp, by linarith, h2⟩
    · exact ⟨h1, by linarith, hq⟩
  rw [odrsuw_xky_MinProb p q hp hpq.le hq, odrsuw_xky_MinProb p' q' hb'.1 hb'.2.1.le hb'.2.2, odrsuw_xky_Rf,
    odrsuw_xky_Rf, odrsuw_xk_Rf_MinProb, odrsuw_xk_Rf_MinProb]
  exact odrsuw_OPR p q p' q' hp hpq hq hc

/-! ### Fig. 1(d) -/

section multiple
open Multiple

theorem odrsuw_xk_Multiple (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : Path (T p)) :
    (odrsuw_xk ℚ).Rb Sg ag (T p) ε G x = (odrsuw (ownerInfos ℚ)).Rb Sg ag (T p) ε G x := by
  show (odrsuw_x ℚ).atomMax.Rb _ _ _ _ _ _ = _
  rw [RF.atomMax_Rb_oneAtom _ odrsuw_x_ownOnly odrsuw_x_tame _ _ _ (Multiple.atom p), odrsuw_x_Rb,
    if_pos (Multiple.unavoidable_odrsuw p hp hp1)]

/-- rescuing is clean: its only outcome is harmless and charged `0` -/
theorem unavoidable_zW (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (odrsuw_xkw ℚ).unavoidable ag (T p) ε G = 0 := by
  refine ((odrsuw_xkw ℚ).unavoidable_eq_zero_iff ag (T p) ε G
    fun x => odrsuw_xkw_Rb_nonneg Sg ag (T p) ε G x).2 ⟨fun _ => 0, fun x hx hf => ?_⟩
  have hsafe : ∀ q : Path (T p), q.subtree.isOutcome = true → q.follows ag G (fun _ => 0) = true →
      ¬ q.inEvent ε := by
    intro q hq hfq
    cases q with
    | here => simp [T, TK, GTree.isOutcome] at hq
    | cons s q' =>
      cases s with
      | dec a =>
        have hf' : ((!decide (ag 0 ∈ G) || decide (a = 0)) &&
            q'.follows ag G (fun _ => 0)) = true := hfq
        have ha : a = 0 := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq] at hf'
          rcases hf'.1 with h | h
          · exact absurd (Finset.mem_singleton_self _) h
          · exact h
        subst ha
        cases q' with
        | here =>
          simp only [Path.inEvent, Path.outcome?, ε]
          rintro ⟨o, ho, h5⟩
          change some (3 : Fin 7) = some o at ho
          cases ho
          revert h5; decide
        | cons s _ => cases s
  have h6 := odrsuw_NSR Sg ag (T p) (wf_of p hp hp1) ε G (ci p) (fun _ => 0) hsafe x hx hf
  rw [RF.supB_Rb, odrsuw_xk_Multiple p hp hp1, h6, RF.evInd_Rb, if_neg (hsafe x hx hf)]
  simp

theorem odrsuw_xky_Multiple (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : Path (T p)) :
    (odrsuw_xky ℚ).Rb Sg ag (T p) ε G x = max ((odrsuw (ownerInfos ℚ)).Rb Sg ag (T p) ε G x)
      (if x.inEvent ε ∧ x.posProb = true then 1 else 0) := by
  rw [odrsuw_xky_Rb, if_pos (unavoidable_zW p hp hp1), odrsuw_xk_Multiple p hp hp1]

theorem ev5 (p : ℚ) : (v5 p).inEvent ε := ⟨5, rfl, Or.inl rfl⟩
theorem ev6 (p : ℚ) : (v6 p).inEvent ε := ⟨6, rfl, Or.inr rfl⟩
theorem pos5 (p : ℚ) : (v5 p).posProb = decide (0 < p) := by
  show (decide (0 < (![p, 1 - p] : Fin 2 → ℚ) 0) && true) = decide (0 < p)
  rw [Bool.and_true]
  exact decide_eq_decide.2 (by simp)
theorem pos6 (p : ℚ) : (v6 p).posProb = decide (0 < 1 - p) := by
  show (decide (0 < (![p, 1 - p] : Fin 2 → ℚ) 1) && true) = decide (0 < 1 - p)
  simp

end multiple

open Multiple in
/-- **odrsuw.xky has (MAR)** -/
theorem odrsuw_xky_MAR : (odrsuw_xky ℚ).MAR := by
  intro p hp0 hp1
  obtain ⟨h6, h5⟩ := RF.CALb0_SEQ_multiple _ (RF.CALb_CALb0 _ odrsuw_CALb) odrsuw_SEQ p hp0 hp1
  rw [odrsuw_xky_Multiple p hp0.le hp1, odrsuw_xky_Multiple p hp0.le hp1, h6, h5]
  have e5 : (if (v5 p).inEvent ε ∧ (v5 p).posProb = true then (1 : ℚ) else 0) = 1 :=
    if_pos ⟨ev5 p, by rw [pos5]; simpa using hp0⟩
  rw [e5]
  rcases lt_or_eq_of_le hp1 with hlt | heq
  · have e6 : (if (v6 p).inEvent ε ∧ (v6 p).posProb = true then (1 : ℚ) else 0) = 1 :=
      if_pos ⟨ev6 p, by rw [pos6]; simpa using hlt⟩
    rw [e6, max_eq_right (by linarith), max_eq_left (by linarith)]
    linarith
  · subst heq
    have e6 : (if (v6 1).inEvent ε ∧ (v6 1).posProb = true then (1 : ℚ) else 0) = 0 :=
      if_neg (by rw [pos6]; norm_num)
    rw [e6]
    norm_num

end Responsibility
