import SafeAgents.Models.RoundImage

/-!
# The embedding theorem, point (b): independent humans are uncorrelated at the draws

Plan task 3.1 (Phase B), point (b), the first half of `PaperSetting` on the embedded model.  In the
paper the believed behaviour of the humans at a state is a product of individual policies
(`prodJoint`).  In the image the humans' sub-moves are drawn one after the other, each from the
conditional law given the recorded ones (`FinDist.condNext`).  For a product the conditional law is
the individual policy's own law, whatever has been recorded.

* `FinDist.embPS_condNext_sequence`: the conditional law of the next entry under a product of
  probabilities is the law of that entry, also where the recorded entries have the mass 0.
* `RoundForm.embPS_uncorrelatedAtDraws`: a joint law that is a product at every state that is not
  terminal is interpreted by a policy that is uncorrelated at the draws
  (`InfoPolicy.UncorrelatedAtDraws`).

The second half, and `PaperSetting` itself, are in `SafeAgents/Power/EmbeddingPaperSetting.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace FinDist

variable {α K : Type}

/-- The mass of the points that pass a test is the expectation of the indicator of the test.

* `α`, `K`: the points and the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `d`: the finite measure
* `p`: the test

The result is `d({p}) = E_d 1[p]`. -/
theorem embPS_mass_filter [Semiring K] (d : FinDist K α) (p : α → Bool) :
    (d.filter p).mass = d.expect fun a => if p a = true then (1 : K) else 0 := by
  obtain ⟨L⟩ := d
  induction L with
  | nil => simp [FinDist.filter, FinDist.mass, FinDist.expect]
  | cons e L ih =>
    by_cases h : p e.1 = true
    · simp only [FinDist.filter, FinDist.mass, FinDist.expect, List.filter_cons, h, ↓reduceIte,
        List.map_cons, List.sum_cons, smul_eq_mul, mul_one] at ih ⊢
      rw [ih]
    · simp only [FinDist.filter, FinDist.mass, FinDist.expect, List.filter_cons, h,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, smul_eq_mul, mul_zero,
        zero_add] at ih ⊢
      rw [ih]

/-- The mass of a point is the expectation of its indicator.

* `α`, `K`: the points and the scalars (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `[DecidableEq α]`: equality of points is decidable
* `d`: the finite measure
* `b`: the point

The result is `d({b}) = E_d 1[· = b]`. -/
theorem embPS_toFinsupp_apply [Semiring K] [DecidableEq α] (d : FinDist K α) (b : α) :
    d.toFinsupp b = d.expect fun x => if x = b then (1 : K) else 0 := by
  rw [← FinDist.expect_toFinsupp d, Meas.expect]
  simp [Finsupp.sum_ite_eq']

section Product

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The mass that a product of laws gives to the lists that begin with a given list.

* `α`, `K`: the entries and the scalars (implicit)
* `[Field K]`: the scalars
* `[DecidableEq α]`: equality of entries is decidable
* `d`: the law of the first entry
* `ds`: the laws of the later entries
* `b`: the first entry of the given list
* `as`: its later entries

The result is `(d ⊗ ds)(b :: as, …) = d({b}) · ds(as, …)`. -/
theorem embPS_prefixMass_cons (d : FinDist K α) (ds : List (FinDist K α)) (b : α)
    (as : List α) :
    prefixMass (sequence (d :: ds)) (b :: as)
      = d.toFinsupp b * prefixMass (sequence ds) as := by
  rw [embPS_toFinsupp_apply, ← FinDist.expect_mul_const]
  simp only [prefixMass, embPS_mass_filter, sequence, FinDist.expect_bind, FinDist.expect_map,
    decide_eq_true_eq, List.cons_prefix_cons]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  by_cases h : p.1 = b
  · simp [h]
  · simp [h, Ne.symm h, FinDist.expect]

/-- The mass that a product of probabilities gives to the lists that begin with the empty list
is 1.

* `α`, `K`: the entries and the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `[DecidableEq α]`: equality of entries is decidable
* `ds`: the laws of the entries (implicit)
* `hds`: each is a probability

The result is that equation. -/
theorem embPS_prefixMass_nil {ds : List (FinDist K α)} (hds : ∀ d ∈ ds, d.IsProb) :
    prefixMass (sequence ds) [] = 1 := by
  have h := (sequence_isProb ds hds).2
  rw [prefixMass, embPS_mass_filter]
  simpa [FinDist.mass_eq_expect] using h

/-- **The chain rule for a product of probabilities**: the lists that begin with `as ++ [a]` have
the mass of those that begin with `as` times the mass of `a` under the law of that entry.

* `α`, `K`: the entries and the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `[DecidableEq α]`: equality of entries is decidable
* `a`: the entry
* `as`: the earlier entries
* `ds`: the laws of the entries
* `hds`: each is a probability
* `hl`: there are fewer earlier entries than laws

The result is that equation. -/
theorem embPS_prefixMass_append (a : α) : ∀ (as : List α) (ds : List (FinDist K α)),
    (∀ d ∈ ds, d.IsProb) → ∀ hl : as.length < ds.length,
    prefixMass (sequence ds) (as ++ [a])
      = prefixMass (sequence ds) as * (ds[as.length]).toFinsupp a
  | [], d :: ds, hds, _ => by
    rw [List.nil_append, embPS_prefixMass_cons, embPS_prefixMass_nil hds,
      embPS_prefixMass_nil fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')]
    simp
  | b :: as, d :: ds, hds, hl => by
    have h := embPS_prefixMass_append a as ds
      (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) (by simpa using hl)
    rw [List.cons_append, embPS_prefixMass_cons, embPS_prefixMass_cons, h]
    simp [mul_assoc]

/-- The law of one entry of a product of probabilities is that entry's law.

* `α`, `K`: the entries and the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `[DecidableEq α]`: equality of entries is decidable
* `a`: the value of the entry
* `k`: the number of the entry
* `ds`: the laws of the entries
* `hds`: each is a probability
* `hl`: `k` is the number of an entry

The result is `coordMass (⊗ ds) k a = ds_k({a})`. -/
theorem embPS_coordMass (a : α) : ∀ (k : ℕ) (ds : List (FinDist K α)),
    (∀ d ∈ ds, d.IsProb) → ∀ hl : k < ds.length,
    coordMass (sequence ds) k a = (ds[k]).toFinsupp a
  | 0, d :: ds, hds, _ => by
    have h1 := (sequence_isProb ds fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')).2
    rw [FinDist.mass_eq_expect] at h1
    simp only [coordMass, embPS_mass_filter, sequence, FinDist.expect_bind, FinDist.expect_map,
      decide_eq_true_eq, List.getElem?_cons_zero, Option.some.injEq, List.getElem_cons_zero,
      embPS_toFinsupp_apply]
    refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
    by_cases h : p.1 = a
    · simpa [h] using h1
    · simp [h, FinDist.expect]
  | k + 1, d :: ds, hds, hl => by
    have h := embPS_coordMass a k ds (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))
      (by simpa using hl)
    have h1 := (hds d List.mem_cons_self).2
    rw [FinDist.mass_eq_expect] at h1
    have h2 : coordMass (sequence (d :: ds)) (k + 1) a
        = d.expect fun _ => (1 : K) * coordMass (sequence ds) k a := by
      simp only [coordMass, embPS_mass_filter, sequence, FinDist.expect_bind,
        FinDist.expect_map, List.getElem?_cons_succ, one_mul]
    rw [h2, FinDist.expect_mul_const, h1, one_mul, h]
    rfl

/-- **The conditional law of the next entry under a product of probabilities is that entry's own
law**, whatever the earlier entries, also where they have the mass 0; up to denotation, on a menu
without repetitions that has every charged value of the entry.

* `α`, `K`: the entries and the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `[DecidableEq α]`: equality of entries is decidable
* `[DecidableEq K]`: the test of the mass 0
* `ds`: the laws of the entries (implicit)
* `hds`: each is a probability
* `as`: the earlier entries (implicit)
* `hl`: there are fewer earlier entries than laws
* `menu`: the menu of the next entry (implicit)
* `hn`: it has no repetitions
* `hm`: it has every charged value of the next entry

The result is that equation of finite measures. -/
theorem embPS_condNext_sequence [DecidableEq K] {ds : List (FinDist K α)}
    (hds : ∀ d ∈ ds, d.IsProb) {as : List α} (hl : as.length < ds.length) {menu : List α}
    (hn : menu.Nodup) (hm : ∀ a, (ds[as.length]).Charges a → a ∈ menu) :
    (condNext (sequence ds) as menu).toFinsupp = (ds[as.length]).toFinsupp := by
  have e : condNext (sequence ds) as menu
      = ⟨menu.map fun a => (a, (ds[as.length]).toFinsupp a)⟩ := by
    unfold condNext
    split_ifs with h0
    · simp only [embPS_coordMass _ _ ds hds hl]
    · simp only [embPS_prefixMass_append _ as ds hds hl, mul_div_cancel_left₀ _ h0]
  rw [e]
  ext b
  rw [embPS_toFinsupp_apply]
  simp only [FinDist.expect, List.map_map, Function.comp_def, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [List.sum_map_ite_eq]
  by_cases hb : b ∈ menu
  · rw [List.count_eq_one_of_mem hn hb, one_smul]
    simp
  · rw [List.count_eq_zero_of_not_mem hb, zero_smul, embPS_toFinsupp_apply]
    refine Eq.symm ((FinDist.expect_congr _ _ (fun _ => (0 : K)) fun p hp hp0 => ?_).trans
      (by simp [FinDist.expect]))
    have h : p.1 ≠ b := fun h => hb (h ▸ hm p.1 ⟨p.2, hp, hp0⟩)
    simp [h]

end Product

end FinDist

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]

/-- **A product joint law is interpreted by a behaviour that is uncorrelated at the draws.**  If at
every state that is not terminal the joint law `ν` is the product of individual policies `πh`, up to
denotation, then in the image the law of every sub-move, given the sub-moves recorded before it, is
the individual policy's own law, whatever has been recorded.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: the scalars, an
  ordered field
* `F`: the form
* `hF`: the laws of the Round domain
* `πh`: the individual policies (implicit)
* `hh`: each is a policy on that human's menus
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hν`: it is the product of the `πh` at every state that is not terminal, up to denotation

The result is `UncorrelatedAtDraws` of the interpreted joint law, for the group of the humans. -/
theorem embPS_uncorrelatedAtDraws (F : RoundForm n St Ar Ah K) (hF : F.WF)
    {πh : Fin n → St → FinDist K Ah} (hh : ∀ h, IsPolicy (F.humanMenu h) (πh h))
    {ν : St → FinDist K (List Ah)}
    (hν : ∀ s, F.terminal s = false → (ν s).toFinsupp = (prodJoint πh s).toFinsupp) :
    (F.toInfoPolicy ν).UncorrelatedAtDraws F.toGame (roundBelieved F) := by
  refine ⟨F.toProfile (fun _ => FinDist.zero) πh, fun x p hp hgrp => ?_⟩
  rcases domQB_pre_charges F hp with ⟨s, rfl, -, rfl⟩ | ⟨s, ar, as, rfl, hv, hc⟩
  · simp [believed] at hgrp
  · rcases hc with ⟨hl, rfl⟩ | ⟨-, rfl⟩
    · have hs := ((F.domQB_validMid_iff s ar as).1 hv).1
      have hbel : roundBelieved F (RoundMover.human ⟨as.length, hl⟩) = true := by
        simp [believed]
      have hrec := F.recorded_infoTuple s ar as hl.le
      have h1 : F.toGame.liftInfo (roundBelieved F) (F.toInfoPolicy ν)
          (RoundMover.human ⟨as.length, hl⟩) (RoundState.mid s ar as)
          = (FinDist.condNext (ν s) as (F.humanMenu ⟨as.length, hl⟩ s)).map RoundAct.h := by
        unfold EventGameForm.liftInfo
        generalize ht : F.toGame.infoTuple (roundBelieved F) (RoundState.mid s ar as) = t at hrec
        have ht' : t (RoundMover.human ⟨as.length, hl⟩) = some (s, as[as.length]?) := by
          rw [← ht]
          simp [EventGameForm.infoTuple, hbel, toGame, RoundState.info, RoundState.base,
            RoundState.subs]
        simp only [toInfoPolicy, ht', hrec]
      have h2 : F.toProfile (fun _ => FinDist.zero) πh (RoundMover.human ⟨as.length, hl⟩)
          (F.toGame.infoAt (RoundMover.human ⟨as.length, hl⟩) (RoundState.mid s ar as))
          = (πh ⟨as.length, hl⟩ s).map RoundAct.h := rfl
      have h3 : (FinDist.condNext (ν s) as (F.humanMenu ⟨as.length, hl⟩ s))
          = FinDist.condNext (prodJoint πh s) as (F.humanMenu ⟨as.length, hl⟩ s) := by
        have hp : ∀ l, FinDist.prefixMass (ν s) l = FinDist.prefixMass (prodJoint πh s) l :=
          fun l => by
            rw [FinDist.prefixMass, FinDist.prefixMass, FinDist.embPS_mass_filter,
              FinDist.embPS_mass_filter, ← FinDist.expect_toFinsupp, hν s hs,
              FinDist.expect_toFinsupp]
        have hc : ∀ k a, FinDist.coordMass (ν s) k a = FinDist.coordMass (prodJoint πh s) k a :=
          fun k a => by
            rw [FinDist.coordMass, FinDist.coordMass, FinDist.embPS_mass_filter,
              FinDist.embPS_mass_filter, ← FinDist.expect_toFinsupp, hν s hs,
              FinDist.expect_toFinsupp]
        simp only [FinDist.condNext, hp, hc]
      have hlen : as.length < ((List.finRange n).map fun h => πh h s).length := by simpa using hl
      have hget : ((List.finRange n).map fun h => πh h s)[as.length] = πh ⟨as.length, hl⟩ s := by
        simp
      have h4 : (FinDist.condNext (prodJoint πh s) as
          (F.humanMenu ⟨as.length, hl⟩ s)).toFinsupp = (πh ⟨as.length, hl⟩ s).toFinsupp := by
        rw [← hget]
        refine FinDist.embPS_condNext_sequence (fun d hd => ?_) hlen
          (hF.humanMenu_ok s hs ⟨as.length, hl⟩).2 fun a ha => ?_
        · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hd
          exact (hh h s).2 (hF.humanMenu_ok s hs h).1
        · rw [hget] at ha
          exact (hh _ s).1 a ha
      show (F.toGame.liftInfo (roundBelieved F) (F.toInfoPolicy ν)
          (RoundMover.human ⟨as.length, hl⟩) (RoundState.mid s ar as)).toFinsupp
        = (F.toProfile (fun _ => FinDist.zero) πh (RoundMover.human ⟨as.length, hl⟩)
          (F.toGame.infoAt (RoundMover.human ⟨as.length, hl⟩) (RoundState.mid s ar as))).toFinsupp
      rw [h1, h2, h3, FinDist.toFinsupp_map, FinDist.toFinsupp_map, h4]
    · simp [believed] at hgrp

end RoundForm

end SafeAgents
