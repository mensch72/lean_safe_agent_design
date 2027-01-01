import Trial.Rules.RoughMenuCoeff
import Trial.Rules.RoughTripleMenu

/-!
# Reindexing and canonical finite menus

A menu bound depends only on the finite menu and its counts, not on the names of
actions.  This file makes that independence explicit and reduces bounds for all
action types to bounds for the canonical type `Fin K`.  It also transports the
existing three-action counterexample to every larger action budget.
-/

namespace SafeAgents.Rough.MenuNormalize

open SafeAgents.Rough SafeAgents.Rough.TripleMenu SafeAgents.Rough.ExactSupremum
open scoped Real
open Finset

variable {A B : Type} [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
/-- Reindexing a finite menu by an embedding does not change its tilted mean. -/
lemma normalize_tiltedMean_map (t : Finset A) (e : A ↪ B) (s : ℝ) (q : B → ℝ) :
    tiltedMean (t.map e) s q = tiltedMean t s (fun a => q (e a)) := by
  simp only [tiltedMean, Finset.sum_map]

omit [DecidableEq A] [DecidableEq B] in
/-- The denominator softmax weight is natural under reindexing. -/
lemma normalize_menuDenWeight_map (t : Finset A) (e : A ↪ B) (s : ℝ)
    (q : B → ℝ) (a : A) :
    menuDenWeight (t.map e) s q (e a) =
      menuDenWeight t s (fun b => q (e b)) a := by
  simp only [menuDenWeight, Finset.sum_map]

omit [DecidableEq A] [DecidableEq B] in
/-- The numerator softmax weight is natural under reindexing. -/
lemma normalize_menuNumWeight_map (t : Finset A) (e : A ↪ B) (s : ℝ)
    (q : B → ℝ) (a : A) :
    menuNumWeight (t.map e) s q (e a) =
      menuNumWeight t s (fun b => q (e b)) a := by
  simp only [menuNumWeight, Finset.sum_map]

omit [DecidableEq A] [DecidableEq B] in
/-- Log-path coefficients are natural under reindexing. -/
lemma normalize_menuCoeff_map (t : Finset A) (e : A ↪ B) (s : ℝ)
    (q : B → ℝ) (a : A) :
    menuCoeff (t.map e) s q (e a) =
      menuCoeff t s (fun b => q (e b)) a := by
  simp only [menuCoeff, normalize_menuDenWeight_map, normalize_menuNumWeight_map]

/-- The absolute log-path coefficient sum is invariant under reindexing. -/
lemma normalize_sum_abs_menuCoeff_map (t : Finset A) (e : A ↪ B) (s : ℝ) (q : B → ℝ) :
    (∑ a ∈ t.map e, |menuCoeff (t.map e) s q a|) =
      ∑ a ∈ t, |menuCoeff t s (fun b => q (e b)) a| := by
  simp only [Finset.sum_map, normalize_menuCoeff_map]

omit [DecidableEq A] in
/-- Attached and original presentations of a menu have the same tilted mean. -/
lemma normalize_tiltedMean_attach (t : Finset A) (s : ℝ) (q : A → ℝ) :
    tiltedMean t.attach s (fun a => q a.1) = tiltedMean t s q := by
  unfold tiltedMean
  rw [Finset.sum_attach t (fun a => q a ^ (1 - s)),
    Finset.sum_attach t (fun a => q a ^ (-s))]

omit [DecidableEq A] in
/-- A nonempty positive menu has positive tilted mean, for every real exponent. -/
lemma normalize_tiltedMean_pos {t : Finset A} (ht : t.Nonempty) {s : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) : 0 < tiltedMean t s q := by
  unfold tiltedMean
  exact div_pos
    (sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht)
    (sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht)

/-- Increasing the action budget weakens a menu bound. -/
lemma menuMeanBound_mono_budget {Ar : Type} {K L : ℕ} {s c : ℝ}
    (hKL : K ≤ L) (h : MenuMeanBound Ar L s c) : MenuMeanBound Ar K s c := by
  intro t ht hcard b q q' hq hq' hup
  exact h ht (hcard.trans hKL) hq hq' hup

/-- Increasing the certified error factor weakens a menu bound. -/
lemma menuMeanBound_mono_factor {Ar : Type} {K : ℕ} {s c d : ℝ}
    (hcd : c ≤ d) (h : MenuMeanBound Ar K s c) : MenuMeanBound Ar K s d := by
  classical
  intro t ht hcard b q q' hq hq' hup
  have hb : 0 ≤ b := by
    obtain ⟨a, ha⟩ := ht
    exact (abs_nonneg _).trans ((upto_iff (hq a ha) (hq' a ha)).1 (hup a ha))
  exact (h ht hcard hq hq' hup).mono
    (normalize_tiltedMean_pos ht hq).le (normalize_tiltedMean_pos ht hq').le
    (mul_le_mul_of_nonneg_right hcd hb)

omit [DecidableEq A] [DecidableEq B] in
/-- Pull a menu bound back along an embedding of action types.  Values outside
the image are extended by one and never occur in the pulled-back menu. -/
lemma menuMeanBound_of_embedding {K : ℕ} {s c : ℝ} (e : A ↪ B)
    (h : MenuMeanBound B K s c) : MenuMeanBound A K s c := by
  classical
  intro t ht hcard b q q' hq hq' hup
  let Q : B → ℝ := Function.extend e q (fun _ => 1)
  let Q' : B → ℝ := Function.extend e q' (fun _ => 1)
  have hQ (a : A) : Q (e a) = q a := by
    simpa only [Q] using e.injective.extend_apply q (fun _ => 1) a
  have hQ' (a : A) : Q' (e a) = q' a := by
    simpa only [Q'] using e.injective.extend_apply q' (fun _ => 1) a
  have hpos : ∀ a ∈ t.map e, 0 < Q a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
    rw [hQ]
    exact hq x hx
  have hpos' : ∀ a ∈ t.map e, 0 < Q' a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
    rw [hQ']
    exact hq' x hx
  have hup' : ∀ a ∈ t.map e, Upto b (Q a) (Q' a) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
    rw [hQ, hQ']
    exact hup x hx
  have hout := h ht.map (by simpa using hcard) hpos hpos' hup'
  simpa only [normalize_tiltedMean_map, hQ, hQ'] using hout

/-- Every menu bound on all action types is equivalent to its canonical `Fin K`
formulation.  The reverse direction reindexes each menu through its attached
subtype and `Finset.equivFin`. -/
lemma menuMeanBound_forall_iff_fin {K : ℕ} {s c : ℝ} :
    (∀ Ar : Type, MenuMeanBound Ar K s c) ↔ MenuMeanBound (Fin K) K s c := by
  constructor
  · intro h
    exact h (Fin K)
  · intro h Ar
    classical
    intro t ht hcard b q q' hq hq' hup
    let e : {a // a ∈ t} ↪ Fin K :=
      t.equivFin.toEmbedding.trans (Fin.castLEEmb hcard)
    have hsub : MenuMeanBound {a // a ∈ t} K s c := menuMeanBound_of_embedding e h
    have hout := hsub ht.attach (by simpa using hcard)
      (q := fun a => q a.1) (q' := fun a => q' a.1)
      (fun a _ => hq a a.2) (fun a _ => hq' a a.2) (fun a _ => hup a a.2)
    simpa only [normalize_tiltedMean_attach] using hout

/-- The canonical formulation is sufficient uniformly for every action type. -/
lemma menuMeanBound_of_fin {K : ℕ} {s c : ℝ}
    (h : MenuMeanBound (Fin K) K s c) (Ar : Type) : MenuMeanBound Ar K s c :=
  menuMeanBound_forall_iff_fin.2 h Ar

/-- The exact two-action cap fails on any action type containing three
distinguishable actions, at every budget `K ≥ 3`. -/
theorem not_menuMeanBound_of_fin_three_embedding {Ar : Type} [DecidableEq Ar]
    {K : ℕ} (hK : 3 ≤ K) (e : Fin 3 ↪ Ar) :
    ¬ MenuMeanBound Ar K 2 (yStar / 2) := by
  intro h
  apply not_menuMeanBound_three_exactCap
  exact menuMeanBound_of_embedding e (menuMeanBound_mono_budget hK h)

/-- In particular, the exact two-action cap fails for every finite action type
with at least three elements and every budget `K ≥ 3`. -/
theorem not_menuMeanBound_of_three_le_card {Ar : Type} [Fintype Ar]
    {K : ℕ} (hK : 3 ≤ K) (hcard : 3 ≤ Fintype.card Ar) :
    ¬ MenuMeanBound Ar K 2 (yStar / 2) := by
  classical
  let e : Fin 3 ↪ Ar :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin Ar).symm.toEmbedding
  exact not_menuMeanBound_of_fin_three_embedding hK e

/-- The exact two-action cap fails at every canonical action budget `K ≥ 3`.
This is the existing explicit three-action witness, reindexed into `Fin K`. -/
theorem not_menuMeanBound_fin_exactCap {K : ℕ} (hK : 3 ≤ K) :
    ¬ MenuMeanBound (Fin K) K 2 (yStar / 2) :=
  not_menuMeanBound_of_fin_three_embedding hK (Fin.castLEEmb hK)

/-- No bound at the exact two-action cap is uniform over all action types when
`K ≥ 3`. -/
theorem not_forall_menuMeanBound_exactCap {K : ℕ} (hK : 3 ≤ K) :
    ¬ (∀ Ar : Type, MenuMeanBound Ar K 2 (yStar / 2)) := by
  intro h
  exact not_menuMeanBound_fin_exactCap hK (h (Fin K))

end SafeAgents.Rough.MenuNormalize
