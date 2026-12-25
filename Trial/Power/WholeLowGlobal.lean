import Trial.Power.WholeLowMetric

/-!
# Trial: axioms on long-term power, read on whole hierarchies

The axioms (L1) to (L6) of `WholeLowRule.lean` speak about the rule for one move. All data of one
move occur in hierarchies, so they are statements about the long-term power itself
(`longAxioms_iff_all`). Two of them have a reading on whole hierarchies, as an invariance of the
value:

* **(L3), common shift** (`HasRule.axiomShift_iff`): if the present power at every situation and all
  continuation values rise by `c`, then the long-term power rises by `c`.
* **(L5), steady state** (`HasRule.axiomSteady_iff`): if the present power is `p` at every situation
  before the edge and all continuation values are `p`, then the long-term power is `p`. The reading
  on rules has sure moves only; it is equivalent to this one when chance may be resolved before a
  wait (part of (L2)).

A consequence of all axioms together is that long-term power increases with the present powers and
with the continuation values on every hierarchy (`LongAxioms.mono`).

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

variable {D H A Ar : Type}

/-! ### (L3), common shift -/

/-- **(L3) on whole hierarchies**: the rule of a long-term power has the common shift exactly if, on
every timed hierarchy, raising the present power at every situation and all continuation values by
one number raises the long-term power by this number.

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `[Nonempty Ar]`: the robot has an action
* `h0`: the wait 0 is not negative
* `L`: the long-term power (implicit)
* `R`: its rule (implicit)
* `hL`: `L` has the rule `R`

The result is that equivalence. -/
theorem HasRule.axiomShift_iff [Zero D] [LE D] [Nonempty Ar] (h0 : (0 : D) ≤ 0)
    {L : HierLong D H A Ar} {R : MoveRule D} (hL : HasRule L R) :
    AxiomShift R ↔ ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ D H A Ar ι St), Hy.Timed →
      ∀ (pow Lbar : Sit ι St → ℝ) (c : ℝ) (s : Sit ι St),
        L ι St Hy (fun s => pow s + c) (fun s => Lbar s + c) s = L ι St Hy pow Lbar s + c := by
  constructor
  · intro h ι St Hy hT pow Lbar c s
    refine congrFun (eq_of_rule h0 R hT (fun s => pow s + c) (fun s => Lbar s + c)
      (v := L ι St Hy (fun s => pow s + c) fun s => Lbar s + c)
      (w := fun s => L ι St Hy pow Lbar s + c)
      (fun s hs => hL.edge ι St Hy hT _ _ s hs) (fun s hs => hL.step ι St Hy hT _ _ s hs)
      (fun s hs => by rw [hL.edge ι St Hy hT pow Lbar s hs]) fun s hs => ?_) s
    show L ι St Hy pow Lbar s + c = _
    rw [hL.step ι St Hy hT pow Lbar s hs, ← h (pow s) c _ (hT.isMoveLaw_nextData h0 _ hs),
      Hierarchy.nextData, Hierarchy.nextData, Meas.map_map]
    rfl
  · intro h p c lam hlam
    obtain ⟨St, _, Hy, s, Lbar, hT, _, hs, hv⟩ :=
      exists_oneMove D H A Ar (fun _ => 1) (fun _ => one_pos) lam hlam
    have e := h Unit St Hy hT (fun _ => p) Lbar c s
    obtain ⟨v, hvdef⟩ : ∃ v, v = L Unit St Hy (fun _ => p + c) fun s => Lbar s + c := ⟨_, rfl⟩
    -- the raised values, lowered again, have the data `lam`
    have e1 : Hy.nextData (fun s' => v s' - c) s = lam := hv _ fun s' hs' => by
      rw [hvdef, hL.edge Unit St Hy hT _ _ s' hs', add_sub_cancel_right]
    have e2 : Hy.nextData v s = Meas.map (fun m : D × ℝ => (m.1, m.2 + c)) lam := by
      rw [← e1, Hierarchy.nextData, Hierarchy.nextData, Meas.map_map]
      refine map_congr fun m _ => ?_
      show (m.1, v m.2) = (m.1, v m.2 - c + c)
      rw [sub_add_cancel]
    rw [hL.step Unit St Hy hT _ _ s hs, hL.step Unit St Hy hT _ _ s hs, ← hvdef, e2,
      hv _ fun s' hs' => hL.edge Unit St Hy hT _ Lbar s' hs'] at e
    exact e

/-! ### (L5), steady state -/

/-- a law whose values are all `p` is worth `p` at the present power `p`.

* `D`, `[Zero D]`, `[LE D]`: the durations (implicit)
* `h0`: the wait 0 is not negative
* `R`: the rule (implicit)
* `hc`: chance may be resolved before the wait
* `hs`: steady state for sure moves
* `p`: the present power
* `lam`: the law (implicit)
* `hlam`: it is the law of a move
* `hp`: its values are all `p`

The result is `R p lam = p`. -/
theorem eq_of_const_values [Zero D] [LE D] (h0 : (0 : D) ≤ 0) {R : MoveRule D}
    (hc : AxiomChanceBefore R) (hs : AxiomSteady R) (p : ℝ) {lam : Meas ℝ (D × ℝ)}
    (hlam : IsMoveLaw lam) (hp : ∀ m ∈ lam.support, m.2 = p) : R p lam = p := by
  have e : Meas.map (fun m : D × ℝ => valueSure R p m.1 m.2) lam = Meas.pure p := by
    rw [map_congr (g := fun _ => p) fun m hm => by
      rw [hp m hm, hs p m.1 (hlam.wait_nonneg m hm)]]
    ext x
    rw [Meas.map, Finsupp.mapDomain, Finsupp.sum, ← Finsupp.single_finsetSum]
    have h1 := hlam.prob.2
    rw [Meas.mass, Finsupp.sum] at h1
    rw [h1, Meas.pure]
  rw [hc p lam hlam, e, valueChance, afterWait, map_pure]
  exact hs p 0 h0

/-- **(L5) on whole hierarchies**: for a rule under which chance may be resolved before a wait,
steady state for sure moves holds exactly if, on every timed hierarchy, the long-term power is `p`
whenever the present power is `p` at every situation before the edge and all continuation values at
the edge are `p`.

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `[Nonempty Ar]`: the robot has an action
* `h0`: the wait 0 is not negative
* `L`: the long-term power (implicit)
* `R`: its rule (implicit)
* `hL`: `L` has the rule `R`
* `hc`: chance may be resolved before the wait

The result is that equivalence. -/
theorem HasRule.axiomSteady_iff [Zero D] [LE D] [Nonempty Ar] (h0 : (0 : D) ≤ 0)
    {L : HierLong D H A Ar} {R : MoveRule D} (hL : HasRule L R) (hc : AxiomChanceBefore R) :
    AxiomSteady R ↔ ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ D H A Ar ι St), Hy.Timed →
      ∀ (pow Lbar : Sit ι St → ℝ) (p : ℝ), (∀ s, ¬ Hy.IsEdge s → pow s = p) →
        (∀ s, Hy.IsEdge s → Lbar s = p) → ∀ s, L ι St Hy pow Lbar s = p := by
  constructor
  · intro h ι St Hy hT pow Lbar p hp hl s
    refine congrFun (eq_of_rule h0 R hT pow Lbar (v := L ι St Hy pow Lbar) (w := fun _ => p)
      (fun s hs => hL.edge ι St Hy hT _ _ s hs) (fun s hs => hL.step ι St Hy hT _ _ s hs)
      (fun s hs => (hl s hs).symm) fun s hs => ?_) s
    rw [hp s hs]
    refine (eq_of_const_values h0 hc h p (hT.isMoveLaw_nextData h0 _ hs) fun m hm => ?_).symm
    obtain ⟨n, -, rfl⟩ := exists_of_mem_support_map hm
    rfl
  · intro h p d hd
    obtain ⟨St, _, Hy, s, Lbar, hT, _, hs, hv⟩ :=
      exists_oneMove D H A Ar (fun _ => 1) (fun _ => one_pos) _ (isMoveLaw_pure hd p)
    have hp := h Unit St Hy hT (fun _ => p) (fun _ => p) p (fun _ _ => rfl) fun _ _ => rfl
    have e := hp s
    have e1 : L Unit St Hy (fun _ => p) (fun _ => p) = fun _ => p := funext hp
    have e2 : Hy.nextData (fun _ => p) s = Meas.pure (d, p) := by
      have e3 := congrArg (Meas.map fun m : D × ℝ => (m.1, p)) (hv Lbar fun _ _ => rfl)
      rw [Hierarchy.nextData, Meas.map_map, map_pure] at e3
      exact e3
    rw [hL.step Unit St Hy hT _ _ s hs, e1, e2] at e
    exact e

/-! ### What the axioms give on every hierarchy -/

section General

variable [AddCommMonoid D] [PartialOrder D] [IsOrderedAddMonoid D] {L : HierLong D H A Ar}

/-- **Long-term power increases with the present powers and with the continuation values**, on every
timed hierarchy.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `hD`: some duration is positive
* `L`: the long-term power (implicit)
* `h`: `L` meets the axioms
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `pow`, `pow'`: two assignments of present power (implicit)
* `hp`: the first is nowhere above the second
* `Lbar`, `Lbar'`: two assignments of continuation values (implicit)
* `hl`: the first is nowhere above the second
* `s`: the situation

The result is that the first long-term power is at most the second. -/
theorem LongAxioms.mono (hD : ∃ d : D, 0 < d) (h : LongAxioms L) {ι : Type} {St : ι → Type}
    {Hy : Hierarchy ℝ D H A Ar ι St} (hT : Hy.Timed) {pow pow' Lbar Lbar' : Sit ι St → ℝ}
    (hp : ∀ s, pow s ≤ pow' s) (hl : ∀ s, Lbar s ≤ Lbar' s) (s : Sit ι St) :
    L ι St Hy pow Lbar s ≤ L ι St Hy pow' Lbar' s := by
  obtain ⟨R, hR, hax⟩ := h
  obtain ⟨η, a, hη, ha, e⟩ := (lowAxioms_iff hD R).1 hax
  have low : ∀ {x y : ℝ}, x ≤ y → lowOf η y ≤ lowOf η x := fun {x y} hxy =>
    hxy.lt_or_eq.elim (fun h => ((lowOf_lt_iff hη).2 h).le) fun h => h ▸ le_rfl
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : Hy.IsEdge s
    · rw [hR.edge ι St Hy hT _ _ s hs, hR.edge ι St Hy hT _ _ s hs]
      exact hl s
    · have h1 := hT.isMoveLaw_nextData le_rfl (L ι St Hy pow Lbar) hs
      have h2 := hT.isMoveLaw_nextData le_rfl (L ι St Hy pow' Lbar') hs
      rw [hR.step ι St Hy hT _ _ s hs, hR.step ι St Hy hT _ _ s hs, e _ _ h1, e _ _ h2]
      refine not_lt.1 fun hlt => ?_
      have k := (lowOf_lt_iff hη).2 hlt
      rw [lowRule, lowRule, lowOf_levelL hη.ne' (lowMean_pos ha η _ h1),
        lowOf_levelL hη.ne' (lowMean_pos ha η _ h2)] at k
      refine absurd k (not_lt.2 ?_)
      rw [lowMean, lowMean, Hierarchy.nextData, Hierarchy.nextData, Meas.expect_map,
        Meas.expect_map]
      obtain ⟨hprob, hstep⟩ := hT.nextLaw_spec le_rfl hs
      refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (hprob.1 m)
      obtain ⟨hd, hr⟩ := hstep m hm
      exact add_le_add (mul_le_mul_of_nonneg_left (low (hp s)) (sub_nonneg.2 (ha.le_one hd)))
        (mul_le_mul_of_nonneg_left (low (ih _ (hn ▸ hr) m.2 rfl)) (ha.pos' hd).le)

end General

end WholeLow

end SafeAgents
