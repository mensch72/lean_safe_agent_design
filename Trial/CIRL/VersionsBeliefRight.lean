import Trial.CIRL.VersionsBeliefStep

/-!
# When values that are read from the plain belief are right: alike weights suffice

The right value of a rule is the mean, over the belief, of the values of the labels
(`CIRL.labelMean`).  This file asks when the value that is read from the *plain* belief is the right
one, for one rule of the AI player and a set `P` of situations (a state and a memory) that is closed
under the moves that can come next (`Closed`, `Predicted`).

* `right_of_alike`: **it is right if at each move discount times factor is alike for all labels
  that are possible after the move** (`Alike`).  The number may depend on the move, and it may be 0.
* `expect_predicted_congr`, `expect_predicted_single`: means over the moves that can come next.

The converse is in `VersionsBeliefOnly.lean`; it needs that the state after a move tells which move
it was (`LandingTells`).
-/

namespace SafeAgents.CIRL

open EventGameForm

variable {S : GameSig} {X K D Γ Mem : Type} [Field K]

/-! ### Situations and moves that can come next -/

/-- **The move can come next, as the AI player sees it**: the event, the action under the rule or
under the prediction, and the landing have chances other than 0.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `μ`: the memory before the move
* `m`: the move

The result is a proposition. -/
def Predicted (G : EventGameForm S X K D) (own : S.M → Bool) (F : Mind.Filter (Move S X) Mem K Γ)
    (σ : Γ → StatePolicy S X K) (rule : Mem → S.E → S.B → FinDist K S.A) (μ : Mem)
    (m : Move S X) : Prop :=
  (G.pre m.src).toFinsupp (m.e, m.y) ≠ 0 ∧
    (beliefPolicy G own F σ rule m.e (m.y, (μ, m.src))).toFinsupp m.a ≠ 0 ∧
    (G.land m.e m.y m.a).toFinsupp m.dst ≠ 0

/-- **A set of situations is closed**: the belief of each memory in it is a measure without negative
weights, and a move that can come next leads to a situation in the set.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `G`: the event game form
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `P`: the set of situations

The result is a proposition. -/
def Closed [LinearOrder K] (G : EventGameForm S X K D) (own : S.M → Bool)
    (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K)
    (rule : Mem → S.E → S.B → FinDist K S.A) (P : X → Mem → Prop) : Prop :=
  (∀ x μ, P x μ → Meas.NonNeg (F.bel μ).toFinsupp) ∧
    ∀ μ m, P m.src μ → Predicted G own F σ rule μ m → P m.dst (F.upd μ m)

/-- **The value that is read from the belief is right** at a state with a memory.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `𝒰`: the utilities of the labels
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `z`: the state, with the memory

The result is the proposition that it is the mean over the labels of their values. -/
def Right (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
    (F : Mind.Filter (Move S X) Mem K Γ) (σ : Γ → StatePolicy S X K)
    (rule : Mem → S.E → S.B → FinDist K S.A) (z : X × (Mem × X)) : Prop :=
  beliefValue G 𝒰 own F σ rule z = labelMean G 𝒰 own F σ rule z

/-- **What a move leaves for later is alike for the labels that are possible after it.**

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `𝒰`: the utilities of the labels
* `F`: the filter
* `μ`: the memory before the move
* `m`: the move

The result is the proposition that any two labels with a belief other than 0 after the move have the
same product of discount and factor at the move. -/
def Alike (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ)
    (F : Mind.Filter (Move S X) Mem K Γ) (μ : Mem) (m : Move S X) : Prop :=
  ∀ θ θ', (F.bel (F.upd μ m)).toFinsupp θ ≠ 0 → (F.bel (F.upd μ m)).toFinsupp θ' ≠ 0 →
    onWeight G 𝒰 m θ = onWeight G 𝒰 m θ'

/-- **The state after a move tells which move it was**, given the state before.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form

The result is a proposition; it holds for example if the state contains the record of the play. -/
def LandingTells (G : EventGameForm S X K D) : Prop :=
  ∀ m m', G.IsMove m → G.IsMove m' → m.src = m'.src → m.dst = m'.dst → m = m'

variable {G : EventGameForm S X K D} {𝒰 : UtilFamily S X K D Γ} {own : S.M → Bool}
  {F : Mind.Filter (Move S X) Mem K Γ} {σ : Γ → StatePolicy S X K}
  {rule : Mem → S.E → S.B → FinDist K S.A}

/-- A point with a chance other than 0 is listed with a weight other than 0.

* `K`: the scalars
* `[Field K]`: their arithmetic
* `α`: the points
* `d`: the weighted list
* `a`: the point
* `h`: the hypothesis that its chance is not 0

The result is `d.Charges a`. -/
theorem charges_of_ne_zero {α : Type} {d : FinDist K α} {a : α} (h : d.toFinsupp a ≠ 0) :
    d.Charges a := FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 h)

/-- A move that can come next is a move of the event game form.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `hσ`: the hypothesis that each behaviour chooses from the menus
* `hr`: the hypothesis that the rule chooses from the menus
* `μ`: the memory
* `m`: the move
* `h`: the hypothesis that it can come next

The result is `G.IsMove m`. -/
theorem Predicted.isMove (hσ : ∀ θ, (σ θ).OnMenu G) (hr : RuleOnMenu rule) {μ : Mem}
    {m : Move S X} (h : Predicted G own F σ rule μ m) : G.IsMove m :=
  ⟨charges_of_ne_zero h.1, beliefPolicy_onMenu G own F hσ hr _ _ _ (charges_of_ne_zero h.2.1),
    charges_of_ne_zero h.2.2⟩

/-- Two functions of the next move that agree at each move that can come next have the same mean.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `x`: the state
* `μ`: the memory
* `Φ`, `Ψ`: the functions
* `h`: the hypothesis that they agree at each move from `x` that can come next

The result is an equation of scalars. -/
theorem expect_predicted_congr {x : X} {μ : Mem} {Φ Ψ : Move S X → K}
    (h : ∀ m, m.src = x → Predicted G own F σ rule μ m → Φ m = Ψ m) :
    ((G.pre x).expect fun p => (beliefPolicy G own F σ rule p.1 (p.2, (μ, x))).expect fun a =>
        (G.land p.1 p.2 a).expect fun x' => Φ ⟨x, p.1, p.2, a, x'⟩)
      = (G.pre x).expect fun p => (beliefPolicy G own F σ rule p.1 (p.2, (μ, x))).expect fun a =>
        (G.land p.1 p.2 a).expect fun x' => Ψ ⟨x, p.1, p.2, a, x'⟩ := by
  classical
  refine FinDist.expect_congr_weight _ fun p hp => FinDist.expect_congr_weight _ fun a ha =>
    FinDist.expect_congr_weight _ fun x' hx' => h ⟨x, p.1, p.2, a, x'⟩ rfl ⟨?_, ?_, ?_⟩
  · rwa [FinDist.toFinsupp_apply]
  · rwa [FinDist.toFinsupp_apply]
  · rwa [FinDist.toFinsupp_apply]

/-- The mean of a function of the next move that is 0 but for one move.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `μ`: the memory
* `m₀`: the move
* `Φ`: the function
* `h`: the hypothesis that it is 0 at each other move from the same state that can come next

The result is the product of the three chances of the move times the function there. -/
theorem expect_predicted_single {μ : Mem} (m₀ : Move S X) {Φ : Move S X → K}
    (h : ∀ m, m.src = m₀.src → Predicted G own F σ rule μ m → m ≠ m₀ → Φ m = 0) :
    ((G.pre m₀.src).expect fun p =>
        (beliefPolicy G own F σ rule p.1 (p.2, (μ, m₀.src))).expect fun a =>
          (G.land p.1 p.2 a).expect fun x' => Φ ⟨m₀.src, p.1, p.2, a, x'⟩)
      = (G.pre m₀.src).toFinsupp (m₀.e, m₀.y)
          * ((beliefPolicy G own F σ rule m₀.e (m₀.y, (μ, m₀.src))).toFinsupp m₀.a
            * ((G.land m₀.e m₀.y m₀.a).toFinsupp m₀.dst * Φ m₀)) := by
  classical
  have h1 := expect_predicted_congr (G := G) (own := own) (F := F) (σ := σ) (rule := rule)
    (x := m₀.src) (μ := μ) (Φ := Φ) (Ψ := fun m => if m = m₀ then Φ m₀ else 0) fun m hm hP => by
      split_ifs with h2
      · rw [h2]
      · exact h m hm hP h2
  rw [h1]
  simp only [FinDist.toFinsupp_apply]
  rw [FinDist.expect_single _ (m₀.e, m₀.y) fun p hp _ => ?_]
  · congr 1
    rw [FinDist.expect_single _ m₀.a fun a ha _ => ?_]
    · congr 1
      rw [FinDist.expect_single _ m₀.dst fun x' hx _ => ite_eq_right fun he => hx (by rw [← he])]
      simp
    · refine (FinDist.expect_congr _ _ _ fun q _ _ => ite_eq_right fun he => ha ?_).trans
        (expect_zero_fun _)
      rw [← he]
  · refine (FinDist.expect_congr _ _ _ fun r _ _ => ?_).trans (expect_zero_fun _)
    refine (FinDist.expect_congr _ _ _ fun q _ _ => ite_eq_right fun he => hp ?_).trans
      (expect_zero_fun _)
    rw [← he]

/-! ### Alike weights suffice -/

/-- The mean of a product of two functions of the label is the product of the means, if the first
one is alike for all labels with a belief other than 0.

* `K`: the scalars
* `[Field K]`: their arithmetic
* `Γ`: the labels
* `b`: the belief
* `u`, `f`: the functions
* `h`: the hypothesis that `u` is alike for all labels with a belief other than 0

The result is the equation for the means under the normalised belief. -/
theorem expect_mul_of_alike (b : FinDist K Γ) {u : Γ → K} (f : Γ → K)
    (h : ∀ θ θ', b.toFinsupp θ ≠ 0 → b.toFinsupp θ' ≠ 0 → u θ = u θ') :
    ((Mind.normalise b).expect fun θ => u θ * f θ)
      = (Mind.normalise b).expect u * (Mind.normalise b).expect f := by
  classical
  by_cases hM : b.mass = 0
  · simp [expect_normalise, hM]
  · obtain ⟨θ₀, h0⟩ : ∃ θ, b.toFinsupp θ ≠ 0 := by
      by_contra hne
      push Not at hne
      have h1 : b.toFinsupp = 0 := Finsupp.ext hne
      exact hM (by rw [← FinDist.mass_toFinsupp, h1]; simp [Meas.mass])
    have h1 : ∀ g : Γ → K, (b.expect fun θ => u θ * g θ) = u θ₀ * b.expect g := fun g => by
      rw [← FinDist.expect_const_mul]
      refine FinDist.expect_congr_weight b fun θ hθ => ?_
      rw [h θ θ₀ (by rwa [FinDist.toFinsupp_apply]) h0]
    have h2 := h1 fun _ => 1
    simp only [mul_one, ← FinDist.mass_eq_expect] at h2
    rw [expect_normalise, expect_normalise, expect_normalise, h1, h2]
    field_simp

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **The value that is read from the plain belief is right if at each move that can come next
discount times factor is alike for all labels that are possible after it.**  The number may depend
on the move, and it may be 0.

* `S`, `X`, `K`, `D`, `Γ`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `G`: the event game form
* `𝒰`: the utilities of the labels
* `own`: the AI player's own movers
* `F`: the filter
* `σ`: the behaviour given each label
* `rule`: the AI player's rule
* `hG`: the hypothesis that every move lowers the rank
* `hσ`: the hypothesis that each behaviour chooses from the menus
* `hσn`: the hypothesis that no behaviour has a negative weight
* `hr`: the hypothesis that the rule chooses from the menus
* `hF`: the hypothesis that the filter follows the plain rule
* `P`: the set of situations
* `hP`: the hypothesis that it is closed
* `ha`: the hypothesis on discount times factor, at each move that can come next in a situation of
  the set
* `x`: the state
* `μ`: the memory
* `s`: the source of the last move, which is not read
* `h`: the hypothesis that the situation is in the set

The result is that the value read from the belief is the mean of the values of the labels. -/
theorem right_of_alike (hG : G.RankLaw) (hσ : ∀ θ, (σ θ).OnMenu G)
    (hσn : ∀ θ e y, (σ θ e y).NonNeg) (hr : RuleOnMenu rule) (hF : IsPlain own F σ)
    {P : X → Mem → Prop} (hP : Closed G own F σ rule P)
    (ha : ∀ μ m, P m.src μ → Predicted G own F σ rule μ m → Alike G 𝒰 F μ m) (x : X) (μ : Mem)
    (s : X) (h : P x μ) : Right G 𝒰 own F σ rule (x, (μ, s)) := by
  induction hn : G.rank x using Nat.strong_induction_on generalizing x μ s with
  | _ n ih =>
    have hμ := hP.1 x μ h
    rw [Right, beliefValue_step_plain G 𝒰 hG hσ hr hF x s hμ,
      labelMean_step G 𝒰 hG hσ hσn hr hF x s hμ]
    congr 1
    refine expect_predicted_congr (Φ := fun m =>
        ((Mind.normalise (F.bel (F.upd μ m))).expect fun θ =>
            (𝒰.meaning θ).disc (G.hold m) * (𝒰.meaning θ).reward m)
          + (Mind.normalise (F.bel (F.upd μ m))).expect (onWeight G 𝒰 m)
            * beliefValue G 𝒰 own F σ rule (m.dst, (F.upd μ m, x)))
      (Ψ := fun m => (Mind.normalise (F.bel (F.upd μ m))).expect fun θ =>
        (𝒰.meaning θ).disc (G.hold m) * (𝒰.meaning θ).reward m
          + onWeight G 𝒰 m θ * memValue G 𝒰 own F σ rule θ (m.dst, (F.upd μ m, x))) ?_
    intro m hm hp
    have hlt := hG m (hp.isMove hσ hr)
    rw [hm, hn] at hlt
    have h1 : beliefValue G 𝒰 own F σ rule (m.dst, (F.upd μ m, x))
        = labelMean G 𝒰 own F σ rule (m.dst, (F.upd μ m, x)) :=
      ih _ hlt m.dst _ x (hP.2 μ m (hm ▸ h) hp) rfl
    rw [h1, FinDist.expect_add_fun, expect_mul_of_alike _ _ (ha μ m (hm ▸ h) hp)]
    rfl

end SafeAgents.CIRL
