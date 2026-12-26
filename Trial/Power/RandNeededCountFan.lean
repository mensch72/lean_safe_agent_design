import Trial.Power.RandMetricSure

/-!
# Trial: data with any laws occur on hierarchies with random durations

The axioms on the count for durations with any law speak of data `TimeDatum`, whose times of arrival
have any law. This file shows that every finite list of such data occurs at a situation of a
hierarchy, and that every function of the data gives a count on hierarchies.

* `Hierarchy.timeData_mapDur`: if the sure durations of a hierarchy are replaced by random ones, the
  laws of the data become the mixtures of the random durations (`WayDatum.withTimes`).
* `exists_ways`: each list of good data comes in this way from a list of data with sure durations:
  the `j`-th waypoint gets the duration `j`, and `j` is replaced by the `j`-th law.
* **`exists_timeData`**: so the fan of `WholeCountFan.lean` shows every list of good data whose
  actions have given weights, or the weight 1.
* `exists_timeProfile`: every profile of numbers of humans and powers occurs too.
* `timeSolve`, `countFollows_timeSolve`: the count that is a given function `Φ` of the data, by
  recursion on the rank.

**Status**: every theorem is proved in Lean, with the standard axioms only. Definitions for the
proofs: `WayDatum.withTimes`, `timeStep`, `timeSolve`.
-/

namespace SafeAgents

open MeasureTheory Set WholeCount WholeLow WholeAgg WholeMetric
open scoped ENNReal

variable {H A Ar ι : Type} {St : ι → Type}

/-! ### Laws of any kind from sure durations -/

/-- a chance as a factor of a mixture of random durations.

* `hc`: `0 ≤ c`
* `c`: the chance (implicit), with `hc`: it is not negative
* `μ`: the mixture

The result is `mixLaw (c μ) = c · mixLaw μ`. -/
theorem mixLaw_smul {c : ℝ} (hc : 0 ≤ c) (μ : Meas ℝ RandTime) :
    mixLaw (c • μ) = ENNReal.ofReal c • mixLaw μ := by
  rw [mixLaw, mixLaw, Finsupp.sum_smul_index' (fun d => by rw [ENNReal.ofReal_zero, zero_smul]),
    Finsupp.smul_sum]
  refine Finsupp.sum_congr fun d _ => ?_
  rw [smul_eq_mul, ENNReal.ofReal_mul hc, mul_smul]

/-- the mixture of one random duration.

* `c`: its weight
* `d`: the duration

The result is `mixLaw (c δ_d) = c · law of d`. -/
theorem mixLaw_single (c : ℝ) (d : RandTime) :
    mixLaw (c • Meas.pure d) = ENNReal.ofReal c • d.law := by
  rw [mixLaw, Meas.pure, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.sum_single_index (by rw [ENNReal.ofReal_zero, zero_smul])]

/-- **Every law of a wait is a chance of a random duration.**

* `h`: `IsTimeLaw μ`
* `μ`: the law (implicit), with `h`: it is one

The result is a chance `p` and a random duration `d` with `μ = p · law of d`. -/
theorem IsTimeLaw.exists_randTime {μ : Measure ℝ} (h : IsTimeLaw μ) :
    ∃ (p : ℝ) (d : RandTime), 0 ≤ p ∧ p ≤ 1 ∧ ENNReal.ofReal p • d.law = μ := by
  have hf := h.finite
  have hne : μ univ ≠ ∞ := measure_ne_top μ _
  refine ⟨(μ univ).toReal, ?_⟩
  have h1 : (μ univ).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h.le_one
    rwa [ENNReal.toReal_one] at this
  rw [ENNReal.ofReal_toReal hne]
  by_cases h0 : μ univ = 0
  · exact ⟨0, ENNReal.toReal_nonneg, h1, by rw [Measure.measure_univ_eq_zero.1 h0]; simp⟩
  · refine ⟨⟨(μ univ)⁻¹ • μ, ?_, ?_⟩, ENNReal.toReal_nonneg, h1, ?_⟩
    · rw [_root_.smul_apply, h.nonneg, smul_zero]
    · rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 hne]
    · rw [smul_smul, ENNReal.mul_inv_cancel h0 hne, one_smul]

/-- **A waypoint with random durations in place of the sure ones.**

* `g`: the random duration for each sure one
* `e`: the waypoint

The result is the waypoint whose law is the mixture of the random durations. -/
noncomputable def WayDatum.withTimes (g : ℝ → RandTime) (e : WayDatum) : TimeDatum :=
  ⟨e.act, e.vol, mixLaw (e.law.map g), e.later⟩

/-- **Every list of good data comes from a list with sure durations.**

* `hm`: `∀ e ∈ m, e.Good ∧ (e.act = 1 ∨ ∃ a, ψ a = e.act)`
* `A`: the actions of the players (implicit)
* `ψ`: their weights (implicit)
* `m`: the data, with `hm`: they are good, and each action has the weight 1 or one given by `ψ`

The result is a random duration for each sure one and a list of data with sure durations that fits
the weights and becomes `m`. -/
theorem exists_ways {ψ : A → ℝ} (m : Multiset TimeDatum)
    (hm : ∀ e ∈ m, e.Good ∧ (e.act = 1 ∨ ∃ a, ψ a = e.act)) :
    ∃ (g : ℝ → RandTime) (l : Multiset WayDatum), (∀ e ∈ l, e.Fits ψ) ∧
      l.map (WayDatum.withTimes g) = m := by
  obtain ⟨L, rfl⟩ := Quot.exists_rep m
  have hL : ∀ j : Fin L.length, (L.get j).Good ∧ ((L.get j).act = 1 ∨ ∃ a, ψ a = (L.get j).act) :=
    fun j => hm _ (Multiset.mem_coe.2 (L.get_mem j))
  choose p d hp hp1 hd using fun j => (hL j).1.wait.exists_randTime
  have inj : Function.Injective fun j : Fin L.length => ((j : ℕ) : ℝ) :=
    Nat.cast_injective.comp Fin.val_injective
  refine ⟨Function.extend (fun j : Fin L.length => ((j : ℕ) : ℝ)) d fun _ => 0,
    Finset.univ.val.map fun j : Fin L.length =>
      ⟨(L.get j).act, (L.get j).vol, p j • Meas.pure ((j : ℕ) : ℝ), (L.get j).later⟩,
    fun e he => ?_, ?_⟩
  · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 he
    exact ⟨(hL j).2, (hL j).1.vol_pos, isWaitLaw_sure (Nat.cast_nonneg _) (hp j) (hp1 j),
      (hL j).1.one_le⟩
  · rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun j _ => ?_).trans
      ((Fin.univ_val_map fun j : Fin L.length => L.get j).trans (congrArg _ (List.ofFn_get L)))
    refine TimeDatum.ext rfl rfl ?_ rfl
    show mixLaw (Meas.map _ (p j • Meas.pure ((j : ℕ) : ℝ))) = (L.get j).law
    rw [Meas.map, Meas.pure, Finsupp.mapDomain_smul, Finsupp.mapDomain_single,
      inj.extend_apply d _ j]
    exact (mixLaw_single (p j) (d j)).trans (hd j)

/-! ### Data on hierarchies -/

/-- the hand-overs lead to the same situations when the durations are replaced.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the actions, the models and their states (implicit)
* `D`, `D'`: the old and the new durations (implicit)
* `Hy`: the hierarchy
* `g`: the new duration for each old one

The result is that both hierarchies have the same `settle`. -/
theorem Hierarchy.settle_mapDur {D D' : Type} (Hy : Hierarchy ℝ D H A Ar ι St) (g : D → D') :
    (Hy.mapDur g).settle = Hy.settle := by
  have h : (Hy.mapDur g).settleStep = Hy.settleStep := by
    funext s v
    rw [settleStep, settleStep, hand_mapDur]
  show rankFix Hy.rank (Hy.mapDur g).settleStep Meas.pure = _
  rw [h]
  rfl

/-- **The data of a hierarchy with random durations in place of the sure ones.**

* `hC`: `CountClass ι St Hy Vbar`
* `H`, `A`, `Ar`, `ι`, `St`: the players, the actions, the models and their states (implicit)
* `Hy`: the hierarchy with sure durations (implicit), with `hC`: it is in the class
* `Vbar`: the counts at the edge (implicit)
* `g`: the random duration for each sure one
* `p₀`, `V`, `h`: as in `timeData`
* `s`: the situation

The result is that each waypoint is replaced by `WayDatum.withTimes g` of it. -/
theorem Hierarchy.timeData_mapDur {Hy : Hierarchy ℝ ℝ H A Ar ι St} {Vbar : H → Sit ι St → ℝ}
    (hC : CountClass ι St Hy Vbar) (g : ℝ → RandTime) (p₀ : ℝ) (V : Sit ι St → ℝ) (h : H)
    (s : Sit ι St) :
    (Hy.mapDur g).timeData p₀ V h s = (Hy.wayData p₀ V h s).map (WayDatum.withTimes g) := by
  cases s with
  | nil => rfl
  | cons ix up =>
    rw [timeData, wayData, Multiset.map_bind, settle_mapDur]
    refine Multiset.bind_congr fun y _ => ?_
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun s' _ => TimeDatum.ext rfl rfl ?_ rfl
    have hn := (Meas.nonNeg_iff _).1
      (settle_isProb hC.lawful.hand hC.sound ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).1 s'
    show _ • mixLaw (((Hy.model ix.1).aimLaw h ix.2 y).map g) =
      mixLaw (Meas.map g (_ • (Hy.model ix.1).aimLaw h ix.2 y))
    rw [Meas.map, Meas.map, Finsupp.mapDomain_smul, mixLaw_smul hn]

/-- **Every finite list of good data occurs** at a situation of a hierarchy with random durations.

* `[Nonempty Ar]`, `[Nonempty H]`: `Ar` is not empty; `H` is not empty
* `hp`, `hψ`, `hm`: `0 < p₀`; `∀ (a : A), 0 < ψ a`; `∀ e ∈ m, e.Good ∧ (e.act = 1 ∨ ∃ a, ψ a =
  e.act)`
* `H`: the players; `[Nonempty H]`: there is one
* `A`, `Ar`: the actions (implicit); `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `ψ`: the weights of the actions (implicit), with `hψ`: they are positive
* `m`: the data, with `hm`: they are good, and each action has the weight 1 or one given by `ψ`

The result is a hierarchy of one model in the class, with counts at its edge, and a situation at
which no hand-over is due, away from the edge, with the data `m`, for every player and every count
with the given values at the edge. -/
theorem exists_timeData [Nonempty Ar] (H : Type) [Nonempty H] {p₀ : ℝ} (hp : 0 < p₀)
    {ψ : A → ℝ} (hψ : ∀ a, 0 < ψ a) (m : Multiset TimeDatum)
    (hm : ∀ e ∈ m, e.Good ∧ (e.act = 1 ∨ ∃ a, ψ a = e.act)) :
    ∃ (X : Type) (Hy : Hierarchy ℝ RandTime H A Ar Unit fun _ => X)
      (Vbar : H → Sit Unit (fun _ => X) → ℝ) (s : Sit Unit fun _ => X),
      TimeClass Unit (fun _ => X) Hy Vbar ∧ Hy.hand s = none ∧ Hy.atEdge s = false ∧
        ∀ h (V : Sit Unit (fun _ => X) → ℝ),
          (∀ s, Hy.hand s = none → Hy.atEdge s = true → V s = Vbar h s) →
            Hy.timeData p₀ V h s = m := by
  obtain ⟨r⟩ := ‹Nonempty Ar›
  obtain ⟨g, l, hl, rfl⟩ := exists_ways m hm
  obtain ⟨X, Hy, Vbar, s, hC, _, hs⟩ := exists_fan (H := H) metricClass_rich hp r hψ
    (fun _ : Unit => l) (fun _ => hl) one_pos
  obtain ⟨h₀⟩ := ‹Nonempty H›
  have h1 := hs h₀ (Vbar h₀) (fun _ _ _ => rfl) ()
  refine ⟨X, Hy.mapDur g, Vbar, s (), ⟨hC.timed.lawful.mapDur g, hC.timed.sound.mapDur g,
    hC.timed.flow.mapDur g, hC.one_le⟩, by rw [Hierarchy.hand_mapDur, h1.settled],
    by rw [Hierarchy.atEdge_mapDur, h1.inside], fun h V e => ?_⟩
  rw [Hierarchy.timeData_mapDur hC.countClass, (hs h V (fun s h1 h2 => e s
    (by rwa [Hierarchy.hand_mapDur]) (by rwa [Hierarchy.atEdge_mapDur])) ()).data]

/-- the hierarchy of one move is in the class.

* `hw`, `h`: `∀ (h : H), 0 < w h`; `WholeLow.IsMoveLaw lam`
* `hV`: `∀ (h : H) (s : Sit Unit fun x ↦ Option ↥lam.support), 1 ≤ Vbar h s`
* `H`, `A`, `Ar`: the players and the actions (implicit)
* `w`: the numbers of humans (implicit), with `hw`: they are positive
* `ar`: the action of the robot
* `lam`: the law of the move (implicit), with `h`: it is one
* `Vbar`: the counts at the edge (implicit), with `hV`: they are at least 1

The result is `TimeClass`. -/
theorem oneMove_timeClass {w : H → ℝ} (hw : ∀ h, 0 < w h) (ar : Ar)
    {lam : Meas ℝ (RandTime × ℝ)} (h : IsMoveLaw lam)
    {Vbar : H → Sit Unit (fun _ => Option lam.support) → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) :
    TimeClass Unit _ (oneMoveHier w ar lam : Hierarchy ℝ RandTime H A Ar Unit _) Vbar :=
  have hT := oneMove_timed (H := H) (A := A) hw ar h
  ⟨hT.lawful, hT.sound, hT.flow, hV⟩

/-- **Every profile occurs** at the edge of a hierarchy with random durations, if the power of one
player is `(1/ζ) log₂` of the count.

* `hζ`, `hm`: `0 < ζ`; `WholeAgg.IsProfile m`
* `A`, `Ar`: the actions of the players and of the robot (the second implicit)
* `ar`: an action of the robot
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `m`: the profile (implicit), with `hm`: it is not empty, the numbers of humans are positive, and
  no power is negative

The result is a hierarchy of the class with counts at the edge and a situation at the edge with this
profile, for all counts with the given values at the edge. -/
theorem exists_timeProfile (A : Type) (ar : Ar) {ζ : ℝ} (hζ : 0 < ζ) {m : Multiset (ℝ × ℝ)}
    (hm : IsProfile m) :
    ∃ (k : ℕ) (_ : Nonempty (Fin k)) (St : Unit → Type)
      (Hy : Hierarchy ℝ RandTime (Fin k) A Ar Unit St) (Vbar : Fin k → Sit Unit St → ℝ)
      (s : Sit Unit St), TimeClass Unit St Hy Vbar ∧ ∀ V : Fin k → Sit Unit St → ℝ,
        (∀ h s, Hy.hand s = none → Hy.atEdge s = true → V h s = Vbar h s) →
          Hy.profileAt (fun h s => levelI ζ (V h s)) s = m := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have hne : l ≠ [] := fun e => hm.ne_zero (congrArg _ e)
  have hmem : ∀ i : Fin l.length, l.get i ∈ (l : Multiset (ℝ × ℝ)) := fun i =>
    Multiset.mem_coe.2 (l.get_mem i)
  have hs0 : ((0 : RandTime), (0 : ℝ)) ∈
      (Meas.pure ((0 : RandTime), (0 : ℝ)) : Meas ℝ (RandTime × ℝ)).support := by
    rw [Finsupp.mem_support_iff, Meas.pure, Finsupp.single_eq_same]
    exact one_ne_zero
  refine ⟨l.length, ⟨⟨0, List.length_pos_iff.2 hne⟩⟩, _, _, _, [⟨(), some ⟨_, hs0⟩⟩],
    oneMove_timeClass (w := fun i : Fin l.length => (l.get i).1)
      (fun i => hm.weight_pos _ (hmem i)) ar (isMoveLaw_pure le_rfl 0)
      (Vbar := fun i _ => (2 : ℝ) ^ (ζ * (l.get i).2)) fun i _ =>
        Real.one_le_rpow one_le_two (mul_nonneg hζ.le (hm.power_nonneg _ (hmem i))),
    fun V hV => ?_⟩
  refine (Multiset.map_congr rfl fun i _ => ?_).trans
    ((Fin.univ_val_map fun i : Fin l.length => l.get i).trans (congrArg _ (List.ofFn_get l)))
  refine Prod.ext rfl ?_
  show levelI ζ (V i [⟨(), some ⟨_, hs0⟩⟩]) = (l.get i).2
  rw [hV i _ rfl rfl, levelI, Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-! ### Every function of the data gives a count -/

/-- one step of the count that is `Φ` of the data: the mean at a hand-over, the given value at the
edge, `Φ` of the waypoints elsewhere.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the actions, the models and their states (implicit)
* `Hy`: the hierarchy
* `p₀`: the yardstick
* `Φ`: the function of the data
* `Vbar`: the count at the edge
* `h`: the player
* `s`: the situation
* `V`: the count at the situations of lower rank

The result is a real. -/
noncomputable def timeStep (Hy : Hierarchy ℝ RandTime H A Ar ι St) (p₀ : ℝ)
    (Φ : Multiset TimeDatum → ℝ) (Vbar : Sit ι St → ℝ) (h : H) (s : Sit ι St)
    (V : Sit ι St → ℝ) : ℝ :=
  match Hy.hand s with
  | some μ => Meas.expect μ V
  | none => if Hy.atEdge s then Vbar s else Φ (Hy.timeData p₀ V h s)

/-- **The count that is `Φ` of the data**, by recursion on the rank.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the actions, the models and their states (implicit)
* `Hy`: the hierarchy
* `p₀`: the yardstick
* `Φ`: the function of the data
* `Vbar`: the counts at the edge
* `h`: the player

The result is the count of the player at each situation. -/
noncomputable def timeSolve (Hy : Hierarchy ℝ RandTime H A Ar ι St) (p₀ : ℝ)
    (Φ : Multiset TimeDatum → ℝ) (Vbar : H → Sit ι St → ℝ) (h : H) : Sit ι St → ℝ :=
  rankFix Hy.rank (timeStep Hy p₀ Φ (Vbar h) h) fun _ => 1

/-- **Every function of the data gives a count** on hierarchies with lawful ranks.

* `hl`: `Hy.Lawful`
* `H`, `A`, `Ar`, `ι`, `St`: the players, the actions, the models and their states (implicit)
* `Hy`: the hierarchy (implicit), with `hl`: its ranks are lawful
* `p₀`: the yardstick
* `Φ`: the function of the data
* `Vbar`: the counts at the edge

The result is that `timeSolve` follows `Φ`. -/
theorem countFollows_timeSolve {Hy : Hierarchy ℝ RandTime H A Ar ι St} (hl : Hy.Lawful) (p₀ : ℝ)
    (Φ : Multiset TimeDatum → ℝ) (Vbar : H → Sit ι St → ℝ) :
    Hy.CountFollows p₀ Φ Vbar (timeSolve Hy p₀ Φ Vbar) := by
  have key : ∀ h s, timeSolve Hy p₀ Φ Vbar h s =
      timeStep Hy p₀ Φ (Vbar h) h s (timeSolve Hy p₀ Φ Vbar h) := fun h s => by
    refine rankFix_eq (fun s v v' hv => ?_) _ s
    unfold timeStep
    cases hμ : Hy.hand s with
    | some μ => exact Meas.expect_congr fun s' hs' => hv s' (hl.hand s μ hμ s' hs')
    | none =>
      cases hi : Hy.atEdge s with
      | true => rfl
      | false => simp [Hierarchy.timeData_congr hl p₀ h hμ hi fun s' _ hr => hv s' hr]
  constructor
  · intro h s hs hi
    rw [key]
    simp [timeStep, hs, hi]
  · intro h s μ hμ
    rw [key]
    simp [timeStep, hμ]
  · intro h s hs hi
    rw [key]
    simp [timeStep, hs, hi]

end SafeAgents
