import SafeAgents.CIRL.BeliefMean

/-!
# The corrected belief and the plain one, with one discount and one factor for all labels

In an assistance game values are read from a belief that is corrected by the discounts and the
factors of the labels (`CIRL.tiltStep`), while the plain belief follows Bayes' rule alone
(`CIRL.cirlStep`).

* `tiltStep_eq_cirlStep`: **if at a move discount times factor is one number for all labels, and
  not 0, the two beliefs after the move are the same.**  `foldl_tiltStep_eq` has this for a whole
  record, and `tiltFilter_eq_postFilter` for the two memories.
* `SameWeightSameBelief`, `not_sameWeightSameBelief`: with the number 0 this fails.  When the
  utility stops counting, the corrected belief has no weight left, and the plain one is as before.
  For the values this makes no difference (`right_of_alike` in `VersionsBeliefRight.lean`).
-/

namespace SafeAgents.CIRL

variable {S : GameSig} {X K D Γ : Type}

/-- **What a move leaves for later, for a label**: the discount of its wait times the factor of the
label for going on.

* `S`, `X`, `K`, `D`, `Γ`: the signature, the states, the scalars, the laws of waiting times and the
  labels
* `[Semiring K]`: the product
* `G`: the event game form, read for the law of the wait
* `𝒰`: the utilities of the labels
* `m`: the move
* `θ`: the label

The result is a scalar. -/
def onWeight [Semiring K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (m : Move S X)
    (θ : Γ) : K :=
  (𝒰.meaning θ).disc (G.hold m) * (𝒰.meaning θ).factor m

variable [Field K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (own : S.M → Bool)
  (σ : Γ → StatePolicy S X K)

/-- The correction of a belief at a move is the likelihood times what the move leaves for later.

* `S`, `X`, `K`, `D`, `Γ`: the signature, the states, the scalars, the laws of waiting times and the
  labels
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `𝒰`: the utilities of the labels
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `m`: the move
* `θ`: the label

The result is an equation of scalars. -/
theorem tilt_eq (m : Move S X) (θ : Γ) :
    tilt G 𝒰 own σ m θ = lik own σ m θ * onWeight G 𝒰 m θ := mul_assoc _ _ _

/-- **With one discount and one factor for all labels the corrected belief is the plain one**, after
one move, if their product is not 0.

* `S`, `X`, `K`, `D`, `Γ`: the signature, the states, the scalars, the laws of waiting times and the
  labels
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `𝒰`: the utilities of the labels
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `b`: the belief before the move
* `m`: the move
* `g`: the number
* `hg`: the hypothesis that discount times factor is `g` at this move for all labels
* `h0`: the hypothesis that `g` is not 0

The result is that the two updates give the same weighted list. -/
theorem tiltStep_eq_cirlStep (b : FinDist K Γ) (m : Move S X) {g : K}
    (hg : ∀ θ, onWeight G 𝒰 m θ = g) (h0 : g ≠ 0) :
    tiltStep G 𝒰 own σ b m = cirlStep own σ b m := by
  have h1 : b.reweight (tilt G 𝒰 own σ m)
      = (b.reweight (lik own σ m)).reweight fun _ => g := by
    simp only [FinDist.reweight, List.map_map, Function.comp_def, tilt_eq, hg, FinDist.mk.injEq]
    exact List.map_congr_left fun p _ => by rw [mul_assoc]
  rw [tiltStep, cirlStep, h1, Mind.normalise_reweight_const _ h0]

/-- **The same for a whole record.**

* `S`, `X`, `K`, `D`, `Γ`: the signature, the states, the scalars, the laws of waiting times and the
  labels
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `𝒰`: the utilities of the labels
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `h`: the record, a list of moves
* `b`: the first belief
* `hg`: the hypothesis that at each move of the record discount times factor is one number for all
  labels, which may depend on the move, and not 0

The result is that the two beliefs after the record are the same. -/
theorem foldl_tiltStep_eq : ∀ (h : List (Move S X)) (b : FinDist K Γ),
    (hg : ∀ m ∈ h, ∃ g, g ≠ 0 ∧ ∀ θ, onWeight G 𝒰 m θ = g) →
      h.foldl (tiltStep G 𝒰 own σ) b = h.foldl (cirlStep own σ) b
  | [], _, _ => rfl
  | m :: h, b, hg => by
    obtain ⟨g, h0, h1⟩ := hg m List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons, tiltStep_eq_cirlStep G 𝒰 own σ b m h1 h0]
    exact foldl_tiltStep_eq h _ fun m' hm' => hg m' (List.mem_cons_of_mem _ hm')

/-- **The same for the two memories**: the memory that is the corrected belief and the one that is
the plain belief are the same.

* `S`, `X`, `K`, `D`, `Γ`: the signature, the states, the scalars, the laws of waiting times and the
  labels
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `𝒰`: the utilities of the labels
* `own`: the AI player's own movers
* `σ`: the behaviour given each label
* `hg`: the hypothesis that at each move discount times factor is one number for all labels, which
  may depend on the move, and not 0

The result is an equation of filters. -/
theorem tiltFilter_eq_postFilter (hg : ∀ m, ∃ g, g ≠ 0 ∧ ∀ θ, onWeight G 𝒰 m θ = g) :
    tiltFilter G 𝒰 own σ = postFilter own σ := by
  have h1 : tiltStep G 𝒰 own σ = cirlStep own σ := funext fun b => funext fun m => by
    obtain ⟨g, h0, h1⟩ := hg m
    exact tiltStep_eq_cirlStep G 𝒰 own σ b m h1 h0
  rw [tiltFilter, postFilter, h1]

/-! ### The number 0 -/

/-- **A claim that is false as it stands**: if discount times factor is one number for all labels at
a move, the corrected belief after the move is the plain one.  Here the number may be 0.

The result is a closed proposition; it is false (`not_sameWeightSameBelief`). -/
def SameWeightSameBelief : Prop :=
  ∀ (S : GameSig) (X Γ : Type) (G : EventGameForm S X ℚ ℚ) (𝒰 : UtilFamily S X ℚ ℚ Γ)
    (own : S.M → Bool) (σ : Γ → StatePolicy S X ℚ) (b : FinDist ℚ Γ) (m : Move S X) (g : ℚ),
    b.IsProb → (∀ θ, onWeight G 𝒰 m θ = g) → tiltStep G 𝒰 own σ b m = cirlStep own σ b m

/-- the signature of the example: one person with one action -/
private def sig₀ : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- the event game form of the example: one move, from `true` to `false` -/
private def G₀ : EventGameForm sig₀ Bool ℚ ℚ where
  info := fun _ _ => ()
  pre := fun x => if x then ⟨[(((), true), 1)]⟩ else ⟨[]⟩
  land := fun _ _ _ => FinDist.pure false
  hold := fun _ => 0
  wp := fun _ _ => true
  rank := fun x => if x then 1 else 0

/-- **The claim fails with the number 0**: there is one label, and its utility stops counting at the
move.  The corrected belief after the move has no weight, the plain one is sure of the label.

The result is `¬ SameWeightSameBelief`. -/
theorem not_sameWeightSameBelief : ¬ SameWeightSameBelief := by
  intro h
  have h1 := h sig₀ Bool Unit G₀ (UtilFamily.ofMeanings (fun _ => True) fun _ =>
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1⟩) (fun _ => true)
    (fun _ _ _ => FinDist.pure ()) (FinDist.pure ()) ⟨true, (), true, (), false⟩ 0
    (FinDist.isProb_pure _) fun _ => by simp [onWeight, UtilFamily.ofMeanings]
  have h2 := congrArg FinDist.mass h1
  rw [tiltStep, cirlStep, Mind.normalise_mass, Mind.normalise_mass] at h2
  norm_num [FinDist.mass, FinDist.reweight, FinDist.pure, tilt, lik, UtilFamily.ofMeanings] at h2

end SafeAgents.CIRL
