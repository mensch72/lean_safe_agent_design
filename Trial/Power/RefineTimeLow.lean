import SafeAgents.Power.CompoundMetric
import Trial.Power.RefineTime

/-!
# Long-term power when events are recorded during the stays

The candidate metric for a hierarchy takes the power at the beginning of a stay for the whole stay.
If a finer model records events during the stay (`Hierarchy.ticks`), power can change at each of
them, and long-term power adds it up part by part.

* `Hierarchy.stayLow`: the count of powerlessness with any given value for each stay, in place of
  the present lack of power times the length of the stay (`lowCount_eq_stayLow`).
* **What the count of a person does during a stay** (`count_ticks_label`): after the `k`-th event it
  is `e^(ζ ω_H tₖ) (V − ∑_{j<k} e^(−ζ ω_H tⱼ))`, for the count `V` at the beginning (`leftAfter`).
  So at each event one goal less lies ahead, and what lies ahead has come nearer (`leftAfter_succ`).
* **The count of powerlessness** (`lowCount_ticks_eq`): the refined hierarchy gives the count of the
  coarse one in which a stay has the value
  `∑_{k<n} gₖ (T(tₖ₊₁) − T(tₖ)) + gₙ (E T(D) − T(tₙ))`, for the lack of power `gₖ` after the `k`-th
  event, `T(d) = ∫₀^d e^(−ω_r s) ds`, and the length `D` of the stay. So the lack of power is
  followed through the stay.
-/

namespace SafeAgents

variable {H A Ar ι : Type} {St : ι → Type}

namespace Hierarchy

/-- **The count of powerlessness with a given value for each stay**: 0 at a hand-over, the given
value at the edge, and `w s` at every other situation, plus the discounted value after the move.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `w`: the value of the stay in each situation
* `discR`: the discount function of the robot
* `VLbar`: the values at the edge

The result is a function on the situations. -/
noncomputable def stayLow {D : Type} (Hy : Hierarchy ℝ D H A Ar ι St) (w : Sit ι St → ℝ)
    (discR : D → ℝ) (VLbar : Sit ι St → ℝ) : Sit ι St → ℝ :=
  linSolve Hy.rank
    (fun s => if (Hy.hand s).isSome then 0 else if Hy.atEdge s then VLbar s else w s)
    (Hy.lowKern discR)

/-- The library's count of powerlessness gives a stay the lack of power times its length.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `low`, `tw`, `discR`, `VLbar`: as in `Hierarchy.lowCount`

The result is an equality of functions. -/
theorem lowCount_eq_stayLow {D : Type} (Hy : Hierarchy ℝ D H A Ar ι St) (low : Sit ι St → ℝ)
    (tw discR : D → ℝ) (VLbar : Sit ι St → ℝ) :
    Hy.lowCount low tw discR VLbar = Hy.stayLow (fun s => low s * Hy.stayOf tw s) discR VLbar :=
  rfl

section Equation

variable {D : Type} {Hy : Hierarchy ℝ D H A Ar ι St}

/-- The equation of `stayLow`.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hf`: it is lawful, and its moves lower the rank
* `w`, `discR`, `VLbar`: as in `stayLow`
* `s`: the situation

The result is an equality. -/
theorem stayLow_eq (hl : Hy.Lawful) (hf : Hy.FlowLaw) (w : Sit ι St → ℝ) (discR : D → ℝ)
    (VLbar : Sit ι St → ℝ) (s : Sit ι St) :
    Hy.stayLow w discR VLbar s =
      (if (Hy.hand s).isSome then 0 else if Hy.atEdge s then VLbar s else w s) +
        Meas.expect (Hy.lowKern discR s) (Hy.stayLow w discR VLbar) :=
  linSolve_eq (Hy.lowKern_rankDecreasing hl.hand hf discR) _ s

/-- It is the only solution.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hf`: it is lawful, and its moves lower the rank
* `w`, `discR`, `VLbar`: as in `stayLow`
* `v`, `hv`: a function that satisfies the equation (the first one implicit)

The result is an equality of functions. -/
theorem stayLow_unique (hl : Hy.Lawful) (hf : Hy.FlowLaw) (w : Sit ι St → ℝ) (discR : D → ℝ)
    (VLbar : Sit ι St → ℝ) {v : Sit ι St → ℝ}
    (hv : ∀ s, v s = (if (Hy.hand s).isSome then 0 else if Hy.atEdge s then VLbar s else w s) +
      Meas.expect (Hy.lowKern discR s) v) : v = Hy.stayLow w discR VLbar :=
  linSolve_unique (Hy.lowKern_rankDecreasing hl.hand hf discR) _ v hv

/-- At a hand-over it is the mean.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hf`: it is lawful, and its moves lower the rank
* `w`, `discR`, `VLbar`: as in `stayLow`
* `s`, `μ`, `hμ`: the situation and the law of the hand-over (the first two implicit)

The result is an equality. -/
theorem stayLow_hand (hl : Hy.Lawful) (hf : Hy.FlowLaw) (w : Sit ι St → ℝ) (discR : D → ℝ)
    (VLbar : Sit ι St → ℝ) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)} (hμ : Hy.hand s = some μ) :
    Hy.stayLow w discR VLbar s = Meas.expect μ (Hy.stayLow w discR VLbar) := by
  rw [stayLow_eq hl hf, hμ, Option.isSome_some, ite_eq_left rfl, zero_add, lowKern, hμ,
    Option.getD_some]

/-- At the edge it is the given value.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `w`, `discR`, `VLbar`: as in `stayLow`
* `s`: the situation (implicit)
* `hs`, `he`: it is settled, and at the edge
* `hl`, `hf`: the hierarchy is lawful, and its moves lower the rank

The result is an equality. -/
theorem stayLow_edge (hl : Hy.Lawful) (hf : Hy.FlowLaw) (w : Sit ι St → ℝ) (discR : D → ℝ)
    (VLbar : Sit ι St → ℝ) {s : Sit ι St} (hs : Hy.hand s = none) (he : Hy.atEdge s = true) :
    Hy.stayLow w discR VLbar s = VLbar s := by
  have hk : Hy.lowKern discR s = 0 := by
    cases s with
    | nil => simp [lowKern, hs, flowKern]
    | cons ix up => simp [lowKern, hs, flowKern, show (Hy.model ix.1).terminal ix.2 = true from he]
  rw [stayLow_eq hl hf, hk, hs, Option.isSome_none, ite_eq_right Bool.false_ne_true,
    ite_eq_left he, Meas.expect_zero, add_zero]

/-- At a stay it is the value of the stay plus the discounted value after the move.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hf`: it is lawful, and its moves lower the rank
* `w`, `discR`, `VLbar`: as in `stayLow`
* `ix`, `up`: the situation (implicit)
* `hs`, `ht`: it is settled, and its state is not terminal

The result is an equality. -/
theorem stayLow_move (hl : Hy.Lawful) (hf : Hy.FlowLaw) (w : Sit ι St → ℝ) (discR : D → ℝ)
    (VLbar : Sit ι St → ℝ) {ix : Σ i, St i} {up : Sit ι St} (hs : Hy.hand (ix :: up) = none)
    (ht : (Hy.model ix.1).terminal ix.2 = false) :
    Hy.stayLow w discR VLbar (ix :: up) = w (ix :: up) +
      Meas.expect ((Hy.model ix.1).moveLaw ix.2) fun m =>
        discR m.1 * Hy.stayLow w discR VLbar ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
  rw [stayLow_eq hl hf, hs, Option.isSome_none, ite_eq_right Bool.false_ne_true,
    ite_eq_right (show ¬Hy.atEdge (ix :: up) = true by
      show ¬(Hy.model ix.1).terminal ix.2 = true
      simp [ht]), lowKern, hs, Option.getD_none, flowKern_cons, ite_eq_right (by simp [ht]),
    Meas.expect_bind]
  congr 1
  refine Meas.expect_congr fun m _ => ?_
  rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

end Equation

section Ticks

variable {Hy : Hierarchy ℝ ℝ H A Ar ι St} {N : ℕ} {p₀ : ℝ} {n : (i : ι) → St i → ℕ}
  {t : (i : ι) → St i → ℕ → ℝ}

/-- The moves of the refined hierarchy under the behaviour that aims at nothing lower the rank if
those of the coarse one do.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `n`: the hierarchy, the bound and the numbers (implicit)
* `hf`: the law for the coarse hierarchy
* `hn`: `N` is a bound on the numbers of events
* `p₀`, `t`: the yardstick and the times

The result is `(Hy.ticks N p₀ n t).FlowLaw`. -/
theorem ticks_flowLaw (hf : Hy.FlowLaw) (hn : ∀ i x, n i x ≤ N) (p₀ : ℝ)
    (t : (i : ι) → St i → ℕ → ℝ) : (Hy.ticks N p₀ n t).FlowLaw := by
  classical
  intro i z up hh hterm m hm
  have h1 := hand_micro (Hy := Hy) (P := fun _ _ _ (_ : Fin (N + 1)) => 0) (⟨i, z⟩ :: up)
  rw [← hand_ticks (p₀ := p₀) (n := n) (t := t), hh] at h1
  show Hy.rank (⟨i, m.2.1⟩ :: forget up) * (N + 1) + (N - m.2.2.1) <
    Hy.rank (⟨i, z.1⟩ :: forget up) * (N + 1) + (N - z.2.1)
  change m ∈ (if z.2.1 < n i z.1 then _ else _ : Meas ℝ _).support at hm
  split_ifs at hm with hk
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hm)]
    show Hy.rank (⟨i, z.1⟩ :: forget up) * (N + 1) + (N - (Fin.ofNat (N + 1) (z.2.1 + 1)).1) < _
    have := hn i z.1
    rw [tick_next_val (by omega)]
    omega
  · obtain ⟨dx, hdx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
    have hr := hf i z.1 (forget up) h1.symm hterm dx hdx
    show Hy.rank (⟨i, dx.2⟩ :: forget up) * (N + 1) + (N - 0) < _
    have h2 : (Hy.rank (⟨i, dx.2⟩ :: forget up) + 1) * (N + 1) ≤
        Hy.rank (⟨i, z.1⟩ :: forget up) * (N + 1) := Nat.mul_le_mul_right _ hr
    have h3 : (Hy.rank (⟨i, dx.2⟩ :: forget up) + 1) * (N + 1) =
        Hy.rank (⟨i, dx.2⟩ :: forget up) * (N + 1) + (N + 1) := by ring
    omega

/-- The weight of two waits in a row.

* `ω`: the rate
* `a`, `b`: the two waits

The result is an equality. -/
theorem stayExp_add (ω a b : ℝ) :
    stayExp ω (a + b) = stayExp ω a + expFactor ω a * stayExp ω b := by
  unfold stayExp
  rw [expFactor_add]
  ring

/-- **What a stay adds to the count of powerlessness if events are recorded**: for each part of the
stay the lack of power at its beginning times its weight.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the coarse hierarchy
* `n`, `t`: the numbers and the times of the events
* `ω`: the discount rate of the robot
* `g`: the lack of power in each situation after each number of events
* the last argument: the situation

The result is a real number. -/
noncomputable def tickStay (Hy : Hierarchy ℝ ℝ H A Ar ι St) (n : (i : ι) → St i → ℕ)
    (t : (i : ι) → St i → ℕ → ℝ) (ω : ℝ) (g : Sit ι St → ℕ → ℝ) : Sit ι St → ℝ
  | [] => 0
  | ix :: up =>
    (∑ k ∈ Finset.range (n ix.1 ix.2), g (ix :: up) k *
      (stayExp ω (t ix.1 ix.2 (k + 1)) - stayExp ω (t ix.1 ix.2 k))) +
    g (ix :: up) (n ix.1 ix.2) * (Meas.expect ((Hy.model ix.1).moveLaw ix.2)
      (fun m => stayExp ω m.1) - stayExp ω (t ix.1 ix.2 (n ix.1 ix.2)))

/-- What the part of a stay after the `k`-th event adds, counted from this event.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `n`, `t`, `ω`, `g`: as in `tickStay`
* the last two arguments: the situation and the number of events

The result is a real number. -/
noncomputable def tickPart (Hy : Hierarchy ℝ ℝ H A Ar ι St) (n : (i : ι) → St i → ℕ)
    (t : (i : ι) → St i → ℕ → ℝ) (ω : ℝ) (g : Sit ι St → ℕ → ℝ) : Sit ι St → ℕ → ℝ
  | [], _ => 0
  | ix :: up, k => g (ix :: up) k * if k < n ix.1 ix.2 then
      stayExp ω (t ix.1 ix.2 (k + 1) - t ix.1 ix.2 k)
    else Meas.expect ((Hy.model ix.1).moveLaw ix.2)
      fun m => stayExp ω (m.1 - t ix.1 ix.2 (n ix.1 ix.2))

/-- The parts of a stay, discounted to its beginning, add up to what the stay adds.

* `H`, `A`, `Ar`, `ι`, `St`, `n`, `t`: as in `tickStay` (implicit)
* `Hy`, `ω`, `g`: as in `tickStay`
* `ix`, `up`: the situation
* `hm`: the law of the move has the mass 1

The result is an equality. -/
theorem sum_tickPart (Hy : Hierarchy ℝ ℝ H A Ar ι St) (ω : ℝ) (g : Sit ι St → ℕ → ℝ)
    (ix : Σ i, St i) (up : Sit ι St) (hm : Meas.mass ((Hy.model ix.1).moveLaw ix.2) = 1) :
    ∑ k ∈ Finset.range (n ix.1 ix.2 + 1),
        expFactor ω (t ix.1 ix.2 k) * Hy.tickPart n t ω g (ix :: up) k =
      Hy.tickStay n t ω g (ix :: up) := by
  have e : ∀ a b : ℝ, expFactor ω a * stayExp ω (b - a) = stayExp ω b - stayExp ω a :=
    fun a b => by
      have := stayExp_add ω a (b - a)
      rw [add_sub_cancel] at this
      linarith
  rw [Finset.sum_range_succ, tickStay]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [tickPart, ite_eq_left (Finset.mem_range.1 hk), ← e]
    ring
  · rw [tickPart, ite_eq_right (lt_irrefl _), mul_left_comm]
    congr 1
    rw [← smul_eq_mul, ← Meas.expect_smul_fun]
    simp only [smul_eq_mul, e]
    have h2 := Meas.expect_add_fun ((Hy.model ix.1).moveLaw ix.2) (fun m => stayExp ω m.1)
      fun _ => -stayExp ω (t ix.1 ix.2 (n ix.1 ix.2))
    rw [expect_const, hm, one_mul] at h2
    simpa only [← sub_eq_add_neg] using h2

/-- **The count of powerlessness of a hierarchy that records events on the way, at every event**: it
is the count of the coarse hierarchy with `tickStay` for each stay; at a later event of a stay, what
has been passed is taken away, and the rest is counted from the present moment.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `p₀`, `n`, `t`: the refined hierarchy (implicit)
* `hl`, `hs`, `hf`: the coarse hierarchy is lawful and sound, and its moves lower the rank
* `hn`: `N` is a bound on the numbers of events
* `ht`: the times begin at 0
* `ω`: the discount rate of the robot
* `low'`, `g`, `hlow`: the lack of power in the refined situations, given by the coarse situation
  and the number of the event where one can stay (the first two implicit)
* `VLbar`: the values at the edge, which do not read the labels

The result is an equality of functions. -/
theorem lowCount_ticks_eq (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hn : ∀ i x, n i x ≤ N) (ht : ∀ i x, t i x 0 = 0) (ω : ℝ)
    {low' : (Sit ι fun i => St i × Fin (N + 1)) → ℝ} {g : Sit ι St → ℕ → ℝ}
    (hlow : ∀ i x (k : Fin (N + 1)) up, Hy.hand (⟨i, x⟩ :: forget up) = none →
      (Hy.model i).terminal x = false →
        low' (⟨i, (x, k)⟩ :: up) = g (⟨i, x⟩ :: forget up) k.1) (VLbar : Sit ι St → ℝ) :
    (Hy.ticks N p₀ n t).lowCount low' (stayExp ω) (expFactor ω) (fun s => VLbar (forget s)) =
      Hy.tickValue n t ω (Hy.tickPart n t ω g)
        (Hy.stayLow (Hy.tickStay n t ω g) (expFactor ω) VLbar) := by
  have hc : ∀ s : Sit ι fun i => St i × Fin (N + 1), (Hy.ticks N p₀ n t).hand s = none →
      Hy.hand (forget s) = none := fun s hh => by
    have h0 := hand_micro (Hy := Hy) (P := fun _ _ _ (_ : Fin (N + 1)) => 0) s
    rw [← hand_ticks (p₀ := p₀) (n := n) (t := t), hh] at h0
    exact h0.symm
  have hconst : ∀ (i : ι) (x : St i) (k : Fin (N + 1)) up,
      (Hy.ticks N p₀ n t).hand (⟨i, (x, k)⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ f, (Hy.ticks N p₀ n t).lowConst low' (stayExp ω) (fun s => VLbar (forget s))
        (⟨i, (x, k)⟩ :: up) + Meas.expect ((Hy.ticks N p₀ n t).lowKern (expFactor ω)
          (⟨i, (x, k)⟩ :: up)) f =
        low' (⟨i, (x, k)⟩ :: up) * Meas.expect (((Hy.ticks N p₀ n t).model i).moveLaw (x, k))
          (fun m => stayExp ω m.1) + Meas.expect (((Hy.ticks N p₀ n t).model i).moveLaw (x, k))
            fun m => expFactor ω m.1 * f (⟨i, m.2⟩ :: up) := fun i x k up hh hx f => by
    have he : ¬(Hy.ticks N p₀ n t).atEdge (⟨i, (x, k)⟩ :: up) = true := by
      show ¬(Hy.model i).terminal x = true
      simp [hx]
    rw [lowConst, lowKern, hh, Option.isSome_none, ite_eq_right Bool.false_ne_true,
      ite_eq_right he, Option.getD_none, flowKern_cons,
      ite_eq_right (show ¬((Hy.ticks N p₀ n t).model i).terminal (x, k) = true from he),
      Meas.expect_bind]
    congr 1
    refine Meas.expect_congr fun m _ => ?_
    rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
  refine (lowCount_unique _ (ticks_lawful hl hn p₀ t).hand (ticks_flowLaw hf hn p₀ t) low' _ _ _
    _ ?_).symm
  refine tickValue_solves (p₀ := p₀) hn ht ω _ _ (fun s f =>
    (Hy.ticks N p₀ n t).lowConst low' (stayExp ω) (fun s => VLbar (forget s)) s +
      Meas.expect ((Hy.ticks N p₀ n t).lowKern (expFactor ω) s) f)
    (fun s μ hμ f => ?_) (fun s μ hμ => stayLow_hand hl hf _ _ _ hμ) (fun s hh he f => ?_)
    (fun i x k up hh hx hk f => ?_) fun i x k up hh hc' hx hk f hf' => ?_
  · rw [lowConst, lowKern, hμ, Option.isSome_some, ite_eq_left rfl, zero_add, Option.getD_some]
  · have hz : (Hy.ticks N p₀ n t).lowKern (expFactor ω) s = 0 := by
      cases s with
      | nil => simp [lowKern, hh, flowKern]
      | cons iz up =>
        simp [lowKern, hh, flowKern,
          show ((Hy.ticks N p₀ n t).model iz.1).terminal iz.2 = true from he]
    rw [hz, lowConst, hh, Option.isSome_none, ite_eq_right Bool.false_ne_true, ite_eq_left he,
      Meas.expect_zero, add_zero]
    exact (stayLow_edge hl hf _ _ _ (hc s hh) (by cases s <;> exact he)).symm
  · refine (hconst i x k up hh hx f).trans ?_
    have hm : ((Hy.ticks N p₀ n t).model i).moveLaw (x, k) =
        Meas.pure (t i x (k.1 + 1) - t i x k.1, (x, Fin.ofNat (N + 1) (k.1 + 1))) :=
      ite_eq_left hk
    rw [hm, Meas.expect_pure, Meas.expect_pure, hlow i x k up (hc _ hh) hx, tickPart,
      ite_eq_left hk]
  · refine (hconst i x k up hh hx f).trans ?_
    have hm : ((Hy.ticks N p₀ n t).model i).moveLaw (x, k) =
        Meas.map (fun dx => (dx.1 - t i x (n i x), (dx.2, 0))) ((Hy.model i).moveLaw x) :=
      ite_eq_right hk
    rw [hm, Meas.expect_map, Meas.expect_map, hlow i x k up hc' hx, tickPart, ite_eq_right hk]
    congr 1
    have hmass := ((hs.model i).move_prob x hx).2
    rw [stayLow_move hl hf _ _ _ hc' hx, sum_tickPart Hy ω g ⟨i, x⟩ (forget up) hmass,
      add_sub_cancel_left, ← smul_eq_mul, ← Meas.expect_smul_fun]
    refine Meas.expect_congr fun m _ => ?_
    show expFactor ω (m.1 - t i x (n i x)) * f (⟨i, (m.2, 0)⟩ :: up) = _
    rw [hf' m.2, smul_eq_mul, ← mul_assoc, ← expFactor_add]
    congr 2
    ring

/-- What is left of a count after the `k`-th event of a stay: what has been passed is taken away,
and the rest is counted from the present moment.

* `ρ`: the rate at which later things count less
* `t`: the times of the events
* `V`: the count at the beginning of the stay
* `k`: the number of the event

The result is a real number. -/
noncomputable def leftAfter (ρ : ℝ) (t : ℕ → ℝ) (V : ℝ) (k : ℕ) : ℝ :=
  expFactor ρ (-t k) * (V - ∑ j ∈ Finset.range k, expFactor ρ (t j))

/-- From one event to the next: one goal is taken away, and the rest comes nearer.

* `ρ`, `t`, `V`, `k`: as in `leftAfter`

The result is an equality. -/
theorem leftAfter_succ (ρ : ℝ) (t : ℕ → ℝ) (V : ℝ) (k : ℕ) :
    leftAfter ρ t V (k + 1) = expFactor ρ (-(t (k + 1) - t k)) * (leftAfter ρ t V k - 1) := by
  have h1 : expFactor ρ (-t (k + 1)) = expFactor ρ (-(t (k + 1) - t k)) * expFactor ρ (-t k) := by
    rw [← expFactor_add]
    congr 1
    ring
  have h2 : expFactor ρ (-t k) * expFactor ρ (t k) = 1 := by
    rw [← expFactor_add, neg_add_cancel, expFactor_zero]
  unfold leftAfter
  rw [Finset.sum_range_succ, h1]
  linear_combination -(expFactor ρ (-(t (k + 1) - t k))) * h2

/-- **What the count of a person does during a stay with recorded events**: after the `k`-th event
it is what is left of the count at the beginning. So each event takes one goal away that has lain
ahead, and brings nearer what still lies ahead.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `p₀`, `n`, `t`: the refined hierarchy (implicit)
* `hl`, `hs`: the coarse hierarchy is lawful and sound
* `hn`: `N` is a bound on the numbers of events
* `hp`: the yardstick is positive
* `ht`: the times begin at 0
* `ζ`, `ω`: the exponent and the rate of the persons
* `Vbar`, `h`: the values at the edge, which do not read the labels, and the human
* `i`, `x`, `k`, `up`: the situation (implicit)
* `hh`, `hx`: it is settled, and its state is not terminal

The result is an equality; a label after the last event counts as the last event. -/
theorem count_ticks_label (hl : Hy.Lawful) (hs : Hy.Sound) (hn : ∀ i x, n i x ≤ N) (hp : 0 < p₀)
    (ht : ∀ i x, t i x 0 = 0) (ζ ω : ℝ) (Vbar : H → Sit ι St → ℝ) (h : H) {i : ι} {x : St i}
    {k : Fin (N + 1)} {up : Sit ι fun i => St i × Fin (N + 1)}
    (hh : Hy.hand (⟨i, x⟩ :: forget up) = none) (hx : (Hy.model i).terminal x = false) :
    (Hy.ticks N p₀ n t).count (termReal ζ) p₀ (expFactor ω) (fun h s => Vbar h (forget s)) h
        (⟨i, (x, k)⟩ :: up) =
      leftAfter (ζ * ω) (t i x) (Hy.stayCount (termReal ζ) p₀ (expFactor ω)
        (fun i x => 1 + ∑ k ∈ Finset.range (n i x), expFactor (ζ * ω) (t i x (k + 1))) Vbar h
          (⟨i, x⟩ :: forget up)) (min k.1 (n i x)) := by
  have e : (fun i x => ∑ k ∈ Finset.range (n i x + 1), expFactor (ζ * ω) (t i x k) * (1 : ℝ)) =
      fun i x => 1 + ∑ k ∈ Finset.range (n i x), expFactor (ζ * ω) (t i x (k + 1)) := by
    funext i x
    simp only [mul_one]
    rw [Finset.sum_range_succ', ht, expFactor_zero, add_comm]
  rw [← stayCount_one, stayCount_ticks_eq hl hs hn hp ht ζ ω (fun _ _ _ => 1), e]
  refine (ite_eq_right (by rw [hh, hx]; simp)).trans ?_
  simp only [mul_one, sub_self, add_zero]
  rfl

end Ticks

end Hierarchy

end SafeAgents
