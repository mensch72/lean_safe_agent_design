import SafeAgents.Levels.Hierarchy

/-!
# The discounted steps of a coarse model are mixtures of those of the fine one

`macroForm_weight` with its proof: the weighted closed kernel of the macro form is the mixture
of the lumped exit kernels of the weighted fine kernel.  The statement stood in
`SafeAgents/Levels/Hierarchy.lean` without a proof; it is here unchanged (large-file rule).

* `Meas.landWeight`: the weighted landing law of a joint law of landing and waits.
* `elimDur_landWeight`, `exitDurL_landWeight`: the weighted landing law of the joint
  first-arrival law is the first-arrival kernel of the weighted one-step kernel (relational
  induction; the weight is multiplicative under concatenation).
* `condHold_weight`: the weight of the conditional law of the waits (the weight is linear under
  mixtures; no weight is negative).
* `macroForm_weight_option`, `macroForm_weight`.
-/

namespace SafeAgents

section LandWeight

variable {X Y K D : Type}

/-- **the weighted landing law** of a joint law of landing and waits: every pair (landing state,
law of the wait) gives its landing state the weight `δ` of the law.  With `δ = 1` it is the
landing marginal (`Meas.landWeight_one`); with the discount of a metric it is the discounted
landing law.  This form because both the closed weighted kernel `stepAt` and the test of
`macroForm_weight` are of it.

* `X`: the landing states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`: the arithmetic of the weights
* `δ`: the weight of a law of waiting time
* `m`: the joint law of landing and waits

The result is a measure on the landing states. -/
noncomputable def Meas.landWeight [Semiring K] (δ : D → K) (m : Meas K (X × D)) : Meas K X :=
  Meas.bind m fun q => Finsupp.single q.1 (δ q.2)

/-- the composition from a weighted point is the weighted law of the point.

* `K`: the scalars
* `[Semiring K]`: the arithmetic of the weights
* `α`, `β`: the points and the outcomes
* `a`: the point
* `c`: its weight
* `k`: the kernel

The result is `bind (single a c) k = c • k a`. -/
theorem Meas.bind_single [Semiring K] {α β : Type} (a : α) (c : K) (k : α → Meas K β) :
    Meas.bind (Finsupp.single a c) k = c • k a := by
  simp [Meas.bind, Finsupp.sum_single_index]

/-- the weight of a point after a reweighting is the product of its weight and the factor.

* `K`: the scalars
* `[Semiring K]`: the arithmetic of the weights
* `α`: the points
* `m`: the measure
* `g`: the factor of each point
* `b`: the point

The result is `(m >>= fun a => single a (g a)) b = m b * g b`. -/
theorem Meas.bind_single_apply [Semiring K] {α : Type} (m : Meas K α) (g : α → K) (b : α) :
    Meas.bind m (fun a => Finsupp.single a (g a)) b = m b * g b := by
  classical
  rw [Meas.bind_apply, Meas.expect, Finsupp.sum]
  simp only [Finsupp.single_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' m.support b fun a => m a * g a]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_mul]

/-- the weighted landing law commutes with a composition.

* `X`: the landing states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`: the arithmetic of the weights
* `α`: the points of the mixing measure
* `δ`: the weight of a law of waiting time
* `d`: the mixing measure
* `k`: the joint law from each point

The result is `landWeight δ (bind d k) = bind d fun a => landWeight δ (k a)`. -/
theorem Meas.landWeight_bind [Semiring K] {α : Type} (δ : D → K) (d : Meas K α)
    (k : α → Meas K (X × D)) :
    Meas.landWeight δ (Meas.bind d k) = Meas.bind d fun a => Meas.landWeight δ (k a) :=
  Meas.bind_assoc _ _ _

/-- the weighted landing law of one pair is its landing state with the weight of its law.

* `X`: the landing states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`: the arithmetic of the weights
* `δ`: the weight of a law of waiting time
* `q`: the pair (landing state, law)

The result is `landWeight δ (pure q) = single q.1 (δ q.2)`. -/
theorem Meas.landWeight_pure [Semiring K] (δ : D → K) (q : X × D) :
    Meas.landWeight δ (Meas.pure q) = Finsupp.single q.1 (δ q.2) :=
  Meas.pure_bind _ _

/-- the weighted landing law commutes with a map of the landing states.

* `X`, `Y`: the landing states before and after the map
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`: the arithmetic of the weights
* `δ`: the weight of a law of waiting time
* `p`: the map of the landing states
* `m`: the joint law of landing and waits

The result is `landWeight δ (map (p × id) m) = map p (landWeight δ m)`. -/
theorem Meas.landWeight_map [Semiring K] (δ : D → K) (p : X → Y) (m : Meas K (X × D)) :
    Meas.landWeight δ (Meas.map (fun q => (p q.1, q.2)) m) = Meas.map p (Meas.landWeight δ m) := by
  rw [Meas.landWeight, Meas.bind_map, Meas.landWeight, Meas.map_bind]
  congr 1
  funext q
  simp [Meas.map]

/-- with the weight one the weighted landing law is the landing marginal.

* `X`: the landing states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`: the arithmetic of the weights
* `m`: the joint law of landing and waits

The result is `landWeight (fun _ => 1) m = map Prod.fst m`. -/
theorem Meas.landWeight_one [Semiring K] (m : Meas K (X × D)) :
    Meas.landWeight (fun _ => (1 : K)) m = Meas.map Prod.fst m := by
  rw [Meas.map_eq_bind]
  rfl

/-- a wait put in front of every listed wait multiplies the weighted landing law by its weight,
for a weight that is multiplicative under concatenation.

* `X`: the landing states
* `K`: the scalars
* `D`: the laws of waiting times
* `[CommSemiring K]`, `[WaitSummary K D]`: the arithmetic, and the concatenation of laws
* `δ`: the weight of a law of waiting time
* `hcat`: `δ` is multiplicative under concatenation
* `a`: the law put in front
* `m`: the joint law of landing and waits

The result is `landWeight δ (map (fun r => (r.1, cat a r.2)) m) = δ a • landWeight δ m`. -/
theorem Meas.landWeight_map_cat [CommSemiring K] [WaitSummary K D] (δ : D → K)
    (hcat : ∀ a b, δ (WaitSummary.cat (K := K) a b) = δ a * δ b) (a : D) (m : Meas K (X × D)) :
    Meas.landWeight δ (Meas.map (fun r => (r.1, WaitSummary.cat (K := K) a r.2)) m)
      = δ a • Meas.landWeight δ m := by
  rw [Meas.landWeight, Meas.bind_map, Meas.landWeight, Meas.bind_eq_expect, Meas.bind_eq_expect,
    ← Meas.expect_smul_fun]
  congr 1
  funext r
  simp [hcat]

/-- **the weighted landing law of the joint first-arrival law is the first-arrival kernel of the
weighted one-step kernel**, for a weight that is multiplicative under concatenation (relational
induction; no rank law).  With `δ = 1`: the landing marginal of `elimDur` is `elimKernel`.

* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `[CommSemiring K]`, `[WaitSummary K D]`: the arithmetic, and the concatenation of laws
* `δ`: the weight of a law of waiting time
* `hcat`: `δ` is multiplicative under concatenation
* `rank`: the rank
* `k1`: the one-step law of the landing state and the law of the move
* `Z`: the eliminated states
* `[DecidablePred (· ∈ Z)]`: membership is decidable
* `x`: the state

The result is
`landWeight δ (elimDur rank k1 Z x) = elimKernel rank (fun x => landWeight δ (k1 x)) Z x`. -/
theorem elimDur_landWeight [CommSemiring K] [WaitSummary K D] (δ : D → K)
    (hcat : ∀ a b, δ (WaitSummary.cat (K := K) a b) = δ a * δ b) (rank : X → ℕ)
    (k1 : X → Meas K (X × D)) (Z : Set X) [DecidablePred (· ∈ Z)] (x : X) :
    Meas.landWeight δ (elimDur rank k1 Z x)
      = elimKernel rank (fun x => Meas.landWeight δ (k1 x)) Z x :=
  rankFix_rel (fun (m : Meas K (X × D)) (n : Meas K X) => Meas.landWeight δ m = n) rank
    (fun _ => by simp [Meas.landWeight, Meas.bind]) (fun x v v' hv => by
      rw [elimDurStep, elimStep, Meas.landWeight_bind]
      conv_rhs => rw [Meas.landWeight, Meas.bind_assoc]
      congr 1
      funext q
      rw [Meas.bind_single]
      by_cases hq : q.1 ∈ Z
      · simp only [hq, ite_true]
        rw [Meas.landWeight_map_cat δ hcat, hv]
      · simp only [hq, ite_false]
        rw [Meas.landWeight_pure, Meas.pure, Finsupp.smul_single, smul_eq_mul, mul_one]) x

/-- the same for the exit of an option, on the list copy: the weighted landing law of `exitDurL`
is the exit kernel of the weighted one-step kernel.

* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `[CommSemiring K]`, `[WaitSummary K D]`: the arithmetic, and the concatenation of laws
* `C`: the cells
* `[DecidableEq C]`: equality of cells
* `δ`: the weight of a law of waiting time
* `hcat`: `δ` is multiplicative under concatenation
* `rank`: the rank
* `k1`: the one-step law given by data
* `cellOf`: the cell of each state
* `term`: the terminal states
* `x`: the state

The result is the equation of `landWeight δ (exitDurL rank k1 cellOf term x).toFinsupp` and the
exit kernel of `fun x => landWeight δ (k1 x).toFinsupp` at `x`. -/
theorem exitDurL_landWeight [CommSemiring K] [WaitSummary K D] {C : Type} [DecidableEq C]
    (δ : D → K) (hcat : ∀ a b, δ (WaitSummary.cat (K := K) a b) = δ a * δ b) (rank : X → ℕ)
    (k1 : FinKernel K X (X × D)) (cellOf : X → C) (term : X → Bool) (x : X) :
    Meas.landWeight δ (exitDurL rank k1 cellOf term x).toFinsupp
      = exitKernel rank (fun x => Meas.landWeight δ (k1 x).toFinsupp) cellOf term x := by
  rw [exitDurL, elimDurL_toFinsupp, elimDur_landWeight δ hcat, exitKernel]
  exact congrFun (elimKernel_congr _ _ fun y => by simp [exitKeep, exitSet]) x

/-- the expectation of `δ` under the listed laws that land at `y` is the weighted landing law
at `y`.

* `Y`: the landing states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`: the arithmetic of the weights
* `[DecidableEq Y]`: the filter of the entries at `y`
* `δ`: the weight of a law of waiting time
* `j`: the joint law of landing and waits, given by data
* `y`: the landing state

The result is
`((j.filter (·.1 = y)).map Prod.snd).expect δ = landWeight δ j.toFinsupp y`. -/
theorem FinDist.expect_filter_fst [Semiring K] [DecidableEq Y] (δ : D → K)
    (j : FinDist K (Y × D)) (y : Y) :
    ((j.filter fun q => decide (q.1 = y)).map Prod.snd).expect δ
      = Meas.landWeight δ j.toFinsupp y := by
  rw [Meas.landWeight, Meas.bind_apply, FinDist.expect_toFinsupp]
  obtain ⟨l⟩ := j
  induction l with
  | nil => simp [FinDist.expect, FinDist.filter, FinDist.map]
  | cons a l ih =>
    simp only [FinDist.expect, FinDist.filter, FinDist.map, List.filter_cons] at ih ⊢
    by_cases h : a.1.1 = y
    · simp [h] at ih ⊢
      rw [ih]
    · simpa [h] using ih

/-- the mass of the listed laws that land at `y` is the landing marginal at `y`.

* `Y`: the landing states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`: the arithmetic of the weights
* `[DecidableEq Y]`: the filter of the entries at `y`
* `j`: the joint law of landing and waits, given by data
* `y`: the landing state

The result is `((j.filter (·.1 = y)).map Prod.snd).mass = map Prod.fst j.toFinsupp y`. -/
theorem FinDist.mass_filter_fst [Semiring K] [DecidableEq Y] (j : FinDist K (Y × D)) (y : Y) :
    ((j.filter fun q => decide (q.1 = y)).map Prod.snd).mass
      = Meas.map Prod.fst j.toFinsupp y := by
  rw [FinDist.mass_eq_expect, FinDist.expect_filter_fst, Meas.landWeight_one]

/-- a composition of lists without negative weights has no negative weight.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `α`, `β`: the points and the outcomes
* `d`: the mixing list
* `k`: the list from each point
* `hd`: `d` has no negative weight
* `hk`: no `k a` has a negative weight

The result is `(d.bind k).NonNeg`. -/
theorem FinDist.NonNeg.bind' [Semiring K] [PartialOrder K] [IsOrderedRing K] {α β : Type}
    {d : FinDist K α} {k : α → FinDist K β} (hd : d.NonNeg) (hk : ∀ a, (k a).NonNeg) :
    (d.bind k).NonNeg := by
  intro q hq
  obtain ⟨p, hp, r, hr, rfl⟩ := FinDist.mem_entries_bind.1 hq
  exact mul_nonneg (hd p hp) (hk p.1 r hr)

/-- the image of a list without negative weights has no negative weight.

* `K`: the scalars
* `[Zero K]`, `[LE K]`: the comparison with 0
* `α`, `β`: the points and their images
* `d`: the list
* `hd`: `d` has no negative weight
* `g`: the map

The result is `(d.map g).NonNeg`. -/
theorem FinDist.NonNeg.map' [Zero K] [LE K] {α β : Type} {d : FinDist K α} (hd : d.NonNeg)
    (g : α → β) : (d.map g).NonNeg := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := FinDist.mem_entries_map.1 hq
  exact hd p hp

/-- a list whose image has no negative weight has none.

* `K`: the scalars
* `[Zero K]`, `[LE K]`: the comparison with 0
* `α`, `β`: the points and their images
* `d`: the list
* `g`: the map
* `hd`: `d.map g` has no negative weight

The result is `d.NonNeg`. -/
theorem FinDist.NonNeg.of_map [Zero K] [LE K] {α β : Type} {d : FinDist K α} {g : α → β}
    (hd : (d.map g).NonNeg) : d.NonNeg := fun p hp =>
  hd (g p.1, p.2) (FinDist.mem_entries_map.2 ⟨p, hp, rfl⟩)

/-- the joint law of the exit of an option and its waits has no negative weight when the
one-step law has none.

* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `[WaitSummary K D]`: the concatenation of laws
* `C`: the cells
* `[DecidableEq C]`: equality of cells
* `rank`: the rank
* `k1`: the one-step law given by data
* `hk`: no `k1 x` has a negative weight
* `cellOf`: the cell of each state
* `term`: the terminal states
* `x`: the state

The result is `(exitDurL rank k1 cellOf term x).NonNeg`. -/
theorem exitDurL_nonNeg [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitSummary K D]
    {C : Type} [DecidableEq C] (rank : X → ℕ) (k1 : FinKernel K X (X × D))
    (hk : ∀ x, (k1 x).NonNeg) (cellOf : X → C) (term : X → Bool) (x : X) :
    (exitDurL rank k1 cellOf term x).NonNeg :=
  rankFix_rel (fun (l : FinDist K (X × D)) (_ : Unit) => l.NonNeg) rank
    (F' := fun _ _ => ()) (bot' := fun _ => ()) (fun _ p hp => by simp [FinDist.zero] at hp)
    (fun y v _ hv => by
      refine FinDist.NonNeg.bind' (hk y) fun q => ?_
      split_ifs
      · intro p hp
        simp only [FinDist.pure, List.mem_singleton] at hp
        rw [hp]
        exact zero_le_one
      · exact (hv q.1).map' _) x

/-- **the weight of the conditional law of the waits**: for a weight that is linear under
mixtures and a joint law without negative weights, the mass that lands at `y` times the weight
of `condHold j y` is the expectation of the weight under the listed laws that land at `y`.
Where the mass is 0 both sides are 0, since no weight is negative.

* `Y`: the landing states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Field K]`, `[DecidableEq K]`: the division and the test of mass 0, as in `condHold`
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq Y]`: the filter of the entries at `y`
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait and the mixture
* `δ`: the weight of a law of waiting time
* `hmix`: `δ` is linear under mixtures
* `j`: the joint law of landing and waits
* `hj`: `j` has no negative weight
* `y`: the landing state

The result is `mass l * δ (condHold j y) = l.expect δ`, with `l` the listed laws that land at
`y`. -/
theorem condHold_weight [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq Y] [NoWait D] [WaitSummary K D] (δ : D → K)
    (hmix : ∀ d : FinDist K D, δ (WaitSummary.mix d) = d.expect δ)
    (j : FinDist K (Y × D)) (hj : j.NonNeg) (y : Y) :
    ((j.filter fun q => decide (q.1 = y)).map Prod.snd).mass * δ (condHold j y)
      = ((j.filter fun q => decide (q.1 = y)).map Prod.snd).expect δ := by
  have hl : ((j.filter fun q => decide (q.1 = y)).map Prod.snd).NonNeg :=
    FinDist.NonNeg.map' (fun q hq => hj q (List.mem_filter.1 hq).1) _
  unfold condHold
  generalize (j.filter fun q => decide (q.1 = y)).map Prod.snd = l at hl ⊢
  simp only
  split_ifs with h0
  · rw [h0, zero_mul]
    have hz : ∀ p ∈ l.entries, p.2 = 0 := by
      intro p hp
      exact List.all_zero_of_le_zero_le_of_sum_eq_zero (l := l.entries.map Prod.snd) (by
        intro w hw
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
        exact hl p hp) h0 (List.mem_map.2 ⟨p, hp, rfl⟩)
    symm
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    rw [hz p hp, zero_smul]
  · rw [hmix, FinDist.expect_reweight]
    simp only [smul_eq_mul]
    rw [FinDist.expect_const_mul, mul_inv_cancel_left₀ h0]

end LandWeight

section MacroWeight

variable {S : GameSig} {K D X Xc C Bc O : Type} [Field K] [DecidableEq K] [DecidableEq C]
  [DecidableEq Xc] [DecidableEq Bc] [DecidableEq O] [NoWait D] [WaitSummary K D]

omit [DecidableEq K] [NoWait D] [WaitSummary K D] in
/-- the weighted landing law of the one-step law of landing and waits is the weighted closed
kernel.

* `S`: the signature
* `K`: the scalars
* `D`: the laws of waiting times
* `X`: the states
* `[Field K]`: the scalars
* `G`: the form
* `δ`: the weight of a law of waiting time
* `σ`: the state policy
* `x`: the state

The result is
`landWeight δ (G.stepHold σ x).toFinsupp = (G.stepAt (G.weight δ) σ x).toFinsupp`. -/
theorem EventGameForm.stepHold_landWeight (G : EventGameForm S X K D) (δ : D → K)
    (σ : StatePolicy S X K) (x : X) :
    Meas.landWeight δ (G.stepHold σ x).toFinsupp = (G.stepAt (G.weight δ) σ x).toFinsupp := by
  simp only [EventGameForm.stepHold, EventGameForm.stepAt, EventGameForm.moveLawAt,
    FinDist.toFinsupp_map, FinDist.toFinsupp_reweight, Meas.landWeight,
    Meas.reweight, Meas.map_eq_bind, Meas.bind_assoc, Meas.bind_single, EventGameForm.weight,
    Meas.pure, Finsupp.smul_single, smul_eq_mul, mul_one, one_mul]

omit [DecidableEq K] [NoWait D] [WaitSummary K D] in
/-- the landing marginal of the one-step law of landing and waits is the closed kernel.

* `S`: the signature
* `K`: the scalars
* `D`: the laws of waiting times
* `X`: the states
* `[Field K]`: the scalars
* `G`: the form
* `σ`: the state policy
* `x`: the state

The result is `landWeight (fun _ => 1) (G.stepHold σ x).toFinsupp = (G.step σ x).toFinsupp`. -/
theorem EventGameForm.stepHold_fst (G : EventGameForm S X K D) (σ : StatePolicy S X K) (x : X) :
    Meas.landWeight (fun _ => (1 : K)) (G.stepHold σ x).toFinsupp = (G.step σ x).toFinsupp := by
  simp only [EventGameForm.stepHold, EventGameForm.step, FinDist.toFinsupp_map,
    Meas.landWeight_one, Meas.map_map]
  rfl

/-- the weighted macro form for one option: the landing law of the option, each coarse landing
state weighted by `δ` of the law of its coarse move, is the mixture of the lumped exit kernels
of the weighted fine kernel.

* `S`: the fine signature
* `K`: the scalars
* `D`: the laws of waiting times
* `X`, `Xc`: the fine and the coarse states
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`: the division of the conditional laws, and the comparisons of the list copies
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait, and the concatenation and mixture of laws
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G`: the fine form
* `M`: the data of the elimination
* `δ`: the weight of a law of waiting time
* `hcat`: `δ` is multiplicative under concatenation
* `hmix`: `δ` is linear under mixtures
* `hnn`: the fine closed kernels of the options have no negative weight
* `hμ`: the cell weights have no negative weight
* `xc`: the coarse state
* `o`: the option

The result is the equation of the two measures on the coarse states. -/
theorem macroForm_weight_option [LinearOrder K] [IsStrictOrderedRing K]
    (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O) (δ : D → K)
    (hcat : ∀ a b, δ (WaitSummary.cat (K := K) a b) = δ a * δ b)
    (hmix : ∀ d : FinDist K D, δ (WaitSummary.mix d) = d.expect δ)
    (hnn : ∀ o x, (G.step (M.refine o) x).NonNeg) (hμ : ∀ xc, (M.μ xc).NonNeg)
    (xc : Xc) (o : O) :
    (Meas.bind ((G.macroForm M).land () xc o).toFinsupp fun d =>
        Finsupp.single d (δ ((G.macroForm M).hold ⟨xc, (), xc, o, d⟩)))
      = Meas.bind (M.μ xc).toFinsupp fun y =>
          Meas.map M.p (exitKernel G.rank (G.stepAt (G.weight δ) (M.refine o)).toKern
            M.cellOf M.term y) := by
  let J : FinDist K (Xc × D) := (M.μ xc).bind fun y =>
    (exitDurL G.rank (G.stepHold (M.refine o)) M.cellOf M.term y).map fun q => (M.p q.1, q.2)
  have hJ : J.NonNeg := FinDist.NonNeg.bind' (hμ xc) fun y =>
    (exitDurL_nonNeg _ _ (fun x => (FinDist.NonNeg.of_map (hnn o x)).map' _) _ _ y).map' _
  have hk : (fun x => Meas.landWeight δ (G.stepHold (M.refine o) x).toFinsupp)
      = (G.stepAt (G.weight δ) (M.refine o)).toKern :=
    funext fun x => G.stepHold_landWeight δ (M.refine o) x
  have hk1 : (fun x => Meas.landWeight (fun _ => (1 : K)) (G.stepHold (M.refine o) x).toFinsupp)
      = (G.step (M.refine o)).toKern :=
    funext fun x => G.stepHold_fst (M.refine o) x
  have hδ : Meas.landWeight δ J.toFinsupp = Meas.bind (M.μ xc).toFinsupp fun y =>
      Meas.map M.p (exitKernel G.rank (G.stepAt (G.weight δ) (M.refine o)).toKern
        M.cellOf M.term y) := by
    simp only [J, FinDist.toFinsupp_bind, FinDist.toFinsupp_map]
    rw [Meas.landWeight_bind]
    congr 1
    funext y
    rw [Meas.landWeight_map, exitDurL_landWeight δ hcat, hk]
  have h1 : ((G.macroForm M).land () xc o).toFinsupp = Meas.map Prod.fst J.toFinsupp := by
    show ((M.μ xc).bind fun y =>
      (exitKernelL G.rank (G.step (M.refine o)) M.cellOf M.term y).map M.p).toFinsupp = _
    rw [← Meas.landWeight_one]
    simp only [J, FinDist.toFinsupp_bind, FinDist.toFinsupp_map, exitKernelL_toFinsupp]
    rw [Meas.landWeight_bind]
    congr 1
    funext y
    rw [Meas.landWeight_map, exitDurL_landWeight _ (fun _ _ => (mul_one 1).symm), hk1]
  ext d
  rw [Meas.bind_single_apply, h1, ← FinDist.mass_filter_fst, ← hδ, ← FinDist.expect_filter_fst]
  exact condHold_weight δ hmix J hJ d

/-- **the weighted macro form** (the statement stood in `SafeAgents/Levels/Hierarchy.lean` without a
proof and is unchanged): for a weight of laws that is multiplicative under concatenation and
linear under mixtures, and non-negative fine weights, the weighted closed kernel of the macro
form is the mixture of the lumped exit kernels of the weighted fine kernel.  The hypothesis
`hnone` is not used.

* `S`: the fine signature
* `K`: the scalars
* `D`: the laws of waiting times
* `X`, `Xc`: the fine and the coarse states
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`: the division of the conditional laws, and the comparisons of the list copies
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait, and the concatenation and mixture of laws
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G`: the fine form
* `M`: the data of the elimination
* `δ`: the weight of a law of waiting time (the metric's discount)
* `hcat`: `δ` is multiplicative under concatenation
* `hmix`: `δ` is linear under mixtures
* `hnone`: `δ noWait = 1` (not used)
* `hnn`: the fine closed kernels of the options have no negative weight
* `hμ`: the cell weights have no negative weight
* `σc`: the coarse state policy
* `xc`: the coarse state

The result is the equation of the weighted closed kernel of the macro form at `xc` and the
mixture of the lumped exit kernels of the weighted fine kernels. -/
theorem macroForm_weight [LinearOrder K] [IsStrictOrderedRing K] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (δ : D → K)
    (hcat : ∀ a b, δ (WaitSummary.cat (K := K) a b) = δ a * δ b)
    (hmix : ∀ d : FinDist K D, δ (WaitSummary.mix d) = d.expect δ)
    (hnone : δ NoWait.noWait = 1)
    (hnn : ∀ o x, (G.step (M.refine o) x).NonNeg) (hμ : ∀ xc, (M.μ xc).NonNeg)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K) (xc : Xc) :
    ((G.macroForm M).stepAt ((G.macroForm M).weight δ) σc xc).toFinsupp
      = if M.termC xc then 0 else
          Meas.bind (σc () xc).toFinsupp fun o => Meas.bind (M.μ xc).toFinsupp fun y =>
            Meas.map M.p (exitKernel G.rank (G.stepAt (G.weight δ) (M.refine o)).toKern
              M.cellOf M.term y) := by
  have _ := hnone
  simp only [EventGameForm.stepAt, EventGameForm.moveLawAt, EventGameForm.moveLaw,
    FinDist.toFinsupp_map, FinDist.toFinsupp_reweight, FinDist.toFinsupp_bind]
  by_cases ht : M.termC xc = true
  · simp [EventGameForm.macroForm, ht, Meas.bind, Meas.map, Meas.reweight]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    have hpre : (G.macroForm M).pre xc = FinDist.pure ((), xc) := by
      simp only [EventGameForm.macroForm, ht]
      rfl
    rw [hpre]
    erw [FinDist.toFinsupp_pure, Meas.pure_bind]
    conv_lhs => simp only [Meas.reweight, Meas.map_eq_bind, Meas.bind_assoc, Meas.bind_single,
      Meas.pure, Finsupp.smul_single, smul_eq_mul, mul_one, one_mul, EventGameForm.weight]
    congr 1
    funext o
    exact macroForm_weight_option G M δ hcat hmix hnn hμ xc o

end MacroWeight

end SafeAgents
