import Trial.Power.RefineTimeDense

/-!
# The robot's rule for ever denser records

The model that records events during a stay lets the robot act after every event, but only its
action after the last event of a stay has an effect: it decides the law of the move. So the rule for
the coarse model has to be compared with the rule of the refined model at the last event.

* After an action at the last event the count of powerlessness is that of the coarse model with the
  recorded values of the stays (`afterLow_ticks`).
* **The value of an action**, less `(1/ζ) log₂` of the rate of the records, tends to its value in
  continuous time (`tendsto_metricQ_dense`).
* **The probabilities of the soft rule** tend to those of the rule in continuous time
  (`tendsto_metricPi_dense`). Nothing has to be taken off here, as a common shift of all values does
  not change the rule.

So for a robot that reads a model with many recorded events, the rule in continuous time is an
approximation that needs neither the records nor their rate.
-/

open MeasureTheory Filter Topology

namespace SafeAgents

variable {H A Ar ι : Type} {St : ι → Type}

namespace Hierarchy

section Finite

variable {Hy : Hierarchy ℝ ℝ H A Ar ι St} {N : ℕ} {p₀ : ℝ} {n : (i : ι) → St i → ℕ}
  {t : (i : ι) → St i → ℕ → ℝ}

/-- Hand-overs in the refined hierarchy lead to beginnings of stays, and there a value that does not
read the other labels has the mean of the coarse hierarchy.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `p₀`, `n`, `t`: the refined hierarchy (implicit)
* `hl`: the coarse hierarchy is lawful
* `hn`: `N` is a bound on the numbers of events
* `v'`, `v`, `hv`: a value of the situations with labels, which at the beginning of a stay is `v` of
  the coarse situation (the first two implicit)
* `i`, `x`, `up`: the state where the stay begins, and the situations above it, with labels

The result is an equality of means. -/
theorem settle_ticks (hl : Hy.Lawful) (hn : ∀ i x, n i x ≤ N)
    {v' : (Sit ι fun i => St i × Fin (N + 1)) → ℝ} {v : Sit ι St → ℝ}
    (hv : ∀ i x up, v' (⟨i, (x, 0)⟩ :: up) = v (⟨i, x⟩ :: forget up)) (i : ι) (x : St i)
    (up : Sit ι fun i => St i × Fin (N + 1)) :
    Meas.expect ((Hy.ticks N p₀ n t).settle (⟨i, (x, 0)⟩ :: up)) v' =
      Meas.expect (Hy.settle (⟨i, x⟩ :: forget up)) v := by
  have hl' := ticks_lawful hl hn p₀ t
  have key : ∀ r s, (Hy.ticks N p₀ n t).rank s = r →
      (∃ (i : ι) (x : St i) (up : Sit ι fun i => St i × Fin (N + 1)), s = ⟨i, (x, 0)⟩ :: up) →
      Meas.expect ((Hy.ticks N p₀ n t).settle s) v' = Meas.expect (Hy.settle (forget s)) v := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro s hr hs
      have hhand := hand_micro (Hy := Hy) (P := fun _ _ _ (_ : Fin (N + 1)) => (0 : ℝ)) s
      rw [← hand_ticks (p₀ := p₀) (n := n) (t := t)] at hhand
      cases hμ : (Hy.ticks N p₀ n t).hand s with
      | some μ =>
        rw [hμ] at hhand
        rw [settle_some _ hl'.hand hμ, settle_some _ hl.hand hhand.symm, Meas.expect_bind,
          Meas.expect_bind, Meas.expect_map]
        exact Meas.expect_congr fun s' hs' =>
          ih _ (hr ▸ hl'.hand s μ hμ s' hs') s' rfl (ticks_hand_label hμ hs')
      | none =>
        rw [hμ] at hhand
        rw [settle_none _ hμ, settle_none _ hhand.symm, Meas.expect_pure, Meas.expect_pure]
        obtain ⟨i, x, up, rfl⟩ := hs
        exact hv i x up
  exact key _ _ rfl ⟨i, x, up, rfl⟩

/-- **After an action at the last event of a stay** the mean of a value is that of the coarse
hierarchy.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `N`, `p₀`, `n`, `t`: the refined hierarchy (implicit)
* `hl`: the coarse hierarchy is lawful
* `hn`: `N` is a bound on the numbers of events
* `v'`, `v`, `hv`: a value as in `settle_ticks`
* `a`: the action
* `i`, `x`, `k`, `up`: the situation (implicit)
* `hk`: no event of the stay is left

The result is an equality. -/
theorem afterLow_ticks (hl : Hy.Lawful) (hn : ∀ i x, n i x ≤ N)
    {v' : (Sit ι fun i => St i × Fin (N + 1)) → ℝ} {v : Sit ι St → ℝ}
    (hv : ∀ i x up, v' (⟨i, (x, 0)⟩ :: up) = v (⟨i, x⟩ :: forget up)) (a : Ar) {i : ι} {x : St i}
    {k : Fin (N + 1)} {up : Sit ι fun i => St i × Fin (N + 1)} (hk : ¬ k.1 < n i x) :
    (Hy.ticks N p₀ n t).afterLow v' a (⟨i, (x, k)⟩ :: up) =
      Hy.afterLow v a (⟨i, x⟩ :: forget up) := by
  have hm : ((Hy.ticks N p₀ n t).model i).moveLawOf (x, k) a =
      Meas.map (fun dx => (dx.1 - t i x (n i x), (dx.2, 0))) ((Hy.model i).moveLawOf x a) :=
    ite_eq_right hk
  unfold afterLow
  dsimp only
  rw [hm, Meas.expect_map]
  exact Meas.expect_congr fun y _ => settle_ticks hl hn hv i y.2 up

end Finite

section Dense

variable {Hy : Hierarchy ℝ ℝ H A Ar ι St} [Fintype H] [Nonempty H] {m : MetricPar} {I : Type*}
  {l : Filter I} [l.IsCountablyGenerated] {lam : I → ℝ} {N : I → ℕ}
  {n : I → (i : ι) → St i → ℕ} {t : I → (i : ι) → St i → ℕ → ℝ} {ℓ : (i : ι) → St i → ℝ}

/-- **The value of an action for ever denser records**, less `(1/ζ) log₂` of their rate, tends to
its value in continuous time.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `I`, `l`,
  `[l.IsCountablyGenerated]`, `lam`, `N`, `n`, `t`, `ℓ`, `hl`, `hs`, `hf`, `hu`, `hd`, `hm`, `V`,
  `W`, `hV1`, `hV`, `hrest`, `VL`, `VL'`, `hVL`: as in `tendsto_metricVL_dense`
* `hb`: the limits at the edge are positive
* `ix`, `up`, `ht`: the situation, whose state is not terminal (the first two implicit)
* `k`, `hk`: the label of the last event of the stay in every record (the first one implicit)
* `a`, `ha`: the action, on the menu (the first one implicit)

The result is a limit. -/
theorem tendsto_metricQ_dense (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hu : m.Usual) (hd : DenseRecords l lam N n t ℓ)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x)
    {V : I → H → Sit ι St → ℝ} {W : H → Sit ι St → ℝ} (hV1 : ∀ j h s, 1 ≤ V j h s)
    (hV : ∀ h s, Tendsto (fun j => (lam j)⁻¹ * V j h s) l (𝓝 (W h s)))
    (hrest : ∀ h i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      stayLen (m.ζ * m.ωH) (ℓ i x) < Hy.timeCount m ℓ W h (⟨i, x⟩ :: up))
    {VL : I → Sit ι St → ℝ} {VL' : Sit ι St → ℝ}
    (hVL : ∀ s, Tendsto (fun j => lam j ^ (m.η / m.ζ) * VL j s) l (𝓝 (VL' s)))
    (hb : ∀ s, 0 < VL' s) {ix : Σ i, St i} {up : Sit ι St}
    (ht : (Hy.model ix.1).terminal ix.2 = false) {k : (j : I) → Fin (N j + 1)}
    (hk : ∀ j, (k j).1 = n j ix.1 ix.2) {a : Ar} (ha : a ∈ (Hy.model ix.1).robotMenu ix.2) :
    Tendsto (fun j => (Hy.ticks (N j) m.p₀ (n j) (t j)).metricQ m (fun h s => V j h (forget s))
      (fun s => VL j (forget s)) (⟨ix.1, (ix.2, k j)⟩ :: label (N j + 1) up) a -
        1 / m.ζ * Real.logb 2 (lam j)) l (𝓝 (Hy.timeQ m ℓ W VL' (ix :: up) a)) := by
  refine tendsto_levelL hu.hη.ne' m.ζ (hd.grow.eventually_gt_atTop 0)
    (afterLow_pos hl hs (timeVL_pos hl hs hf hd.length hrest hb) ht ha) ?_
  have hlim : Tendsto (fun j => Hy.afterLow (fun s => lam j ^ (m.η / m.ζ) *
      Hy.stayLow (Hy.tickStay (n j) (t j) m.ωr (Hy.leftLow m (n j) (t j) (V j))) (expFactor m.ωr)
        (VL j) s) a (ix :: up)) l (𝓝 (Hy.afterLow (Hy.timeVL m ℓ W VL') a (ix :: up))) :=
    tendsto_finsetSum _ fun y _ => (tendsto_finsetSum _ fun s _ => Tendsto.const_smul
      ((tendsto_metricVL_dense hl hs hf hu hd hm hV1 hV hrest hVL s).congr fun j => by
        rw [metricVL_ticks hl hs hf hu.hp (hd.bound j) (fun i x => (hd.spread i x).zero j) (hV1 j)])
          _).const_smul _
  refine hlim.congr fun j => ?_
  rw [metricVL_ticks_eq hl hs hf hu.hp (hd.bound j) (fun i x => (hd.spread i x).zero j) (hV1 j),
    afterLow_ticks hl (hd.bound j) (fun i x up => tickValue_zero Hy
      (fun i x => (hd.spread i x).zero j) _ _ _ i x up) a (by rw [hk j]; exact lt_irrefl _),
    forget_label]
  unfold afterLow
  simp only [← smul_eq_mul (lam j ^ (m.η / m.ζ)), Meas.expect_smul_fun]

/-- **The robot's soft rule for ever denser records** tends to the soft rule in continuous time.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`, `I`, `l`,
  `[l.IsCountablyGenerated]`, `lam`, `N`, `n`, `t`, `ℓ`, `hl`, `hs`, `hf`, `hu`, `hd`, `hm`, `V`,
  `W`, `hV1`, `hV`, `hrest`, `VL`, `VL'`, `hVL`: as in `tendsto_metricVL_dense`
* `hb`: the limits at the edge are positive
* `ix`, `up`, `ht`: the situation, whose state is not terminal (the first two implicit)
* `k`, `hk`: the label of the last event of the stay in every record (the first one implicit)
* `a`: the action

The result is a limit of probabilities. -/
theorem tendsto_metricPi_dense (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hu : m.Usual) (hd : DenseRecords l lam N n t ℓ)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x)
    {V : I → H → Sit ι St → ℝ} {W : H → Sit ι St → ℝ} (hV1 : ∀ j h s, 1 ≤ V j h s)
    (hV : ∀ h s, Tendsto (fun j => (lam j)⁻¹ * V j h s) l (𝓝 (W h s)))
    (hrest : ∀ h i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      stayLen (m.ζ * m.ωH) (ℓ i x) < Hy.timeCount m ℓ W h (⟨i, x⟩ :: up))
    {VL : I → Sit ι St → ℝ} {VL' : Sit ι St → ℝ}
    (hVL : ∀ s, Tendsto (fun j => lam j ^ (m.η / m.ζ) * VL j s) l (𝓝 (VL' s)))
    (hb : ∀ s, 0 < VL' s) {ix : Σ i, St i} {up : Sit ι St}
    (ht : (Hy.model ix.1).terminal ix.2 = false) {k : (j : I) → Fin (N j + 1)}
    (hk : ∀ j, (k j).1 = n j ix.1 ix.2) (a : Ar) :
    Tendsto (fun j => (Hy.ticks (N j) m.p₀ (n j) (t j)).metricPi m (fun h s => V j h (forget s))
      (fun s => VL j (forget s)) (⟨ix.1, (ix.2, k j)⟩ :: label (N j + 1) up) a) l
        (𝓝 (Hy.timePi m ℓ W VL' (ix :: up) a)) :=
  tendsto_softRule ((Hy.model ix.1).robotMenu ix.2) m.β (fun _ hb' =>
    tendsto_metricQ_dense hl hs hf hu hd hm hV1 hV hrest hVL hb ht hk hb') a

end Dense

end Hierarchy

end SafeAgents
