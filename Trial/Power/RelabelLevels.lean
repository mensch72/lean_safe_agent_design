import Trial.Power.RelabelPath
import SafeAgents.Power.Axioms.SMSuffPMean
import SafeAgents.Power.Axioms.SMExistsLEv

/-!
# Trial: invariance under relabelling on the general layer, levels I, P, T, L (plan task 3.3)

The candidate axioms of invariance above GAC on the abstract objects of the general layer
(`IPObject` to `LPObject`, `CountObject`), and the proof that the forms of the library satisfy
them.  A relabelling renames the movers, event types, information states and actions of the
signature, the states, the goal labels and the aims (`Trial/Power/RelabelModels.lean`), so this
file covers "states, events and goal labels" of the plan's sentence for all five levels at once.

* Candidate axioms (definitions, not axioms of Lean): `AxiomRelabelI`, `AxiomRelabelP`,
  `AxiomRelabelT`, `AxiomRelabelL`, `AxiomRelabelCount`; `AxiomRelabelC` is in
  `Trial/Power/RelabelModels.lean`.
* Each form carries invariance from the level below:
  `smLdSumIP_axiomRelabelI` (I: `λ ld Σ_g C`), `smWLogSumPP_axiomRelabelP` and
  `smLogMeanPP_axiomRelabelP` (P: weighted log-sum and log-mean), `smEvTP_axiomRelabelT` (T: the
  third form per event), `smEvLP_axiomRelabelL` (L: the third form of the law of T).
* The five levels at once: `paperForms_axiomRelabel`, for every rule family invariant under
  relabelling, in particular the paper's (`RuleFamily.paper_relabelInvariant`).

## Choices to revisit (for review)

* The lists of the humans whose power counts are carried in order (`who' (f x) = (who x).map ρ.M`),
  as the menus are.
* Level L has two profiles, one for the capabilities and one that generates the paths (plan
  decision 13); each is carried along the same relabelling.
* No law of the models is asked (no well-formedness, no domain): the statements are stronger
  than those on a domain.
-/

namespace SafeAgents

variable {K : Type}

/-! ### The candidate axioms -/

/-- **candidate axiom: individual power is invariant under relabelling** (level I, general
layer): for relabelled models and profiles, the value of the object at the images of a human and
a state is its value at them.  The form is that of `AxiomRelabelC` without the goal label, which
individual power does not take; that the labels of the goals of the record are renamed too is
part of the relation of the records.

* `K`: the scalars
* `I`: the individual power object

The result is a proposition. -/
def AxiomRelabelI (I : IPObject K) : Prop :=
  ∀ {S S' : GameSig} {Γ Γ' A A' X X' : Type} (ρ : S.Relabelling S') (γ : Γ ≃ Γ') (α : A ≃ A')
    (f : X ≃ X') (W : WorldModel S X K) (W' : WorldModel S' X' K)
    (H : HumanModel S (GoalSet Γ A X K) A X K) (H' : HumanModel S' (GoalSet Γ' A' X' K) A' X' K)
    (π : Profile S K) (π' : Profile S' K), W.RelabelledAlong ρ f W' →
    H.RelabelledAlong ρ γ α f H' → π.RelabelledAlong ρ π' →
    ∀ h x, I.val W' H' π' (ρ.M h) (f x) = I.val W H π h x

/-- **candidate axiom: the trajectory count is invariant under relabelling** (general layer),
the same proposition for a count object as `AxiomRelabelI` for individual power, since the two
have the same arguments.

* `K`: the scalars
* `V`: the count object

The result is a proposition. -/
def AxiomRelabelCount (V : CountObject K) : Prop :=
  AxiomRelabelI (K := K) ⟨V.rule, V.val⟩

/-- **candidate axiom: present aggregate power is invariant under relabelling** (level P,
general layer): for relabelled models and profiles and lists of the counted humans that
correspond, the value at the image of a state is the value at the state.

* `K`: the scalars
* `P`: the present aggregate power object

The result is a proposition. -/
def AxiomRelabelP (P : PPObject K) : Prop :=
  ∀ {S S' : GameSig} {Γ Γ' A A' X X' : Type} (ρ : S.Relabelling S') (γ : Γ ≃ Γ') (α : A ≃ A')
    (f : X ≃ X') (W : WorldModel S X K) (W' : WorldModel S' X' K)
    (H : HumanModel S (GoalSet Γ A X K) A X K) (H' : HumanModel S' (GoalSet Γ' A' X' K) A' X' K)
    (π : Profile S K) (π' : Profile S' K) (who : X → List S.M) (who' : X' → List S'.M),
    W.RelabelledAlong ρ f W' → H.RelabelledAlong ρ γ α f H' → π.RelabelledAlong ρ π' →
    (∀ x, who' (f x) = (who x).map ρ.M) →
    ∀ x, P.val W' H' π' who' (f x) = P.val W H π who x

/-- **candidate axiom: trajectory-specific power is invariant under relabelling** (level T,
general layer): the value along the image of a list of moves (each move renamed,
`Move.map ρ.E ρ.A f`) from the image of a state is the value along the list from the state.

* `K`: the scalars
* `T`: the trajectory-specific power object

The result is a proposition. -/
def AxiomRelabelT (T : TPObject K) : Prop :=
  ∀ {S S' : GameSig} {Γ Γ' A A' X X' : Type} (ρ : S.Relabelling S') (γ : Γ ≃ Γ') (α : A ≃ A')
    (f : X ≃ X') (W : WorldModel S X K) (W' : WorldModel S' X' K)
    (H : HumanModel S (GoalSet Γ A X K) A X K) (H' : HumanModel S' (GoalSet Γ' A' X' K) A' X' K)
    (π : Profile S K) (π' : Profile S' K) (who : X → List S.M) (who' : X' → List S'.M),
    W.RelabelledAlong ρ f W' → H.RelabelledAlong ρ γ α f H' → π.RelabelledAlong ρ π' →
    (∀ x, who' (f x) = (who x).map ρ.M) → ∀ (x : X) (hist : List (Move S X)),
    T.val W' H' π' who' (f x) (hist.map (Move.map ρ.E ρ.A f)) = T.val W H π who x hist

/-- **candidate axiom: long-term power is invariant under relabelling** (level L, general
layer): for relabelled models, relabelled profiles of the capabilities and of the paths, and
corresponding lists of the counted humans, the value at the image of a state is the value at
the state.

* `K`: the scalars
* `L`: the long-term power object

The result is a proposition. -/
def AxiomRelabelL (L : LPObject K) : Prop :=
  ∀ {S S' : GameSig} {Γ Γ' A A' X X' : Type} (ρ : S.Relabelling S') (γ : Γ ≃ Γ') (α : A ≃ A')
    (f : X ≃ X') (W : WorldModel S X K) (W' : WorldModel S' X' K)
    (H : HumanModel S (GoalSet Γ A X K) A X K) (H' : HumanModel S' (GoalSet Γ' A' X' K) A' X' K)
    (π π₁ : Profile S K) (π' π₁' : Profile S' K) (who : X → List S.M) (who' : X' → List S'.M),
    W.RelabelledAlong ρ f W' → H.RelabelledAlong ρ γ α f H' → π.RelabelledAlong ρ π' →
    π₁.RelabelledAlong ρ π₁' → (∀ x, who' (f x) = (who x).map ρ.M) →
    ∀ x, L.val W' H' π' π₁' who' (f x) = L.val W H π π₁ who x

/-! ### The forms of the library satisfy them -/

/-- **the logarithm of the summed capabilities is invariant under relabelling** if the
capability is: the goals of the two records correspond, so the two sums have equal terms.

* `C`: the capability object over ℝ
* `lam`: the factor `λ`
* `hC`: `C` is invariant under relabelling

The result is `AxiomRelabelI (smLdSumIP C lam)`. -/
theorem smLdSumIP_axiomRelabelI {C : GACObject ℝ} (lam : ℝ) (hC : AxiomRelabelC C) :
    AxiomRelabelI (smLdSumIP C lam) := by
  intro S S' Γ Γ' A A' X X' ρ γ α f W W' H H' π π' hW hH hπ h x
  show lam * Real.logb 2 (∑ᶠ g' ∈ {g' | (H'.goals (ρ.M h)).carrier g'},
      C.val W' H' π' (ρ.M h) g' (f x))
    = lam * Real.logb 2 (∑ᶠ g ∈ {g | (H.goals h).carrier g}, C.val W H π h g x)
  congr 2
  refine (finsum_mem_eq_of_bijOn γ ⟨?_, γ.injective.injOn, ?_⟩ fun g _ => ?_).symm
  · exact fun g hg => ((hH.goals h).carrier g).2 hg
  · intro g' hg'
    refine ⟨γ.symm g', ((hH.goals h).carrier (γ.symm g')).1 ?_, γ.apply_symm_apply g'⟩
    rw [γ.apply_symm_apply]
    exact hg'
  · exact (hC ρ γ α f W W' H H' π π' hW hH hπ h g x).symm

/-- **the weighted log-sum aggregate is invariant under relabelling** if individual power is:
the weights of the record and the powers agree at a human and its image.

* `I`: the individual power object over ℝ
* `κ`, `ξ`: the factors of the form
* `hI`: `I` is invariant under relabelling

The result is `AxiomRelabelP (smWLogSumPP I κ ξ)`. -/
theorem smWLogSumPP_axiomRelabelP {I : IPObject ℝ} (κ ξ : ℝ) (hI : AxiomRelabelI I) :
    AxiomRelabelP (smWLogSumPP I κ ξ) := by
  intro S S' Γ Γ' A A' X X' ρ γ α f W W' H H' π π' who who' hW hH hπ hwho x
  show -κ * Real.logb 2 (((who' (f x)).map fun h' =>
      H'.weight h' * (2 : ℝ) ^ (-(ξ * I.val W' H' π' h' (f x)))).sum)
    = -κ * Real.logb 2 (((who x).map fun h =>
      H.weight h * (2 : ℝ) ^ (-(ξ * I.val W H π h x))).sum)
  rw [hwho, List.map_map]
  refine congrArg (fun l : List ℝ => -κ * Real.logb 2 l.sum) (List.map_congr_left fun h _ => ?_)
  show H'.weight (ρ.M h) * (2 : ℝ) ^ (-(ξ * I.val W' H' π' (ρ.M h) (f x))) = _
  rw [hH.weight, hI ρ γ α f W W' H H' π π' hW hH hπ h x]

/-- **the log-mean aggregate is invariant under relabelling** if individual power is: it is the
log-sum aggregate plus a term of the number of the counted humans.

* `I`: the individual power object over ℝ
* `κ`, `ξ`: the factors of the form
* `hI`: `I` is invariant under relabelling

The result is `AxiomRelabelP (smLogMeanPP I κ ξ)`. -/
theorem smLogMeanPP_axiomRelabelP {I : IPObject ℝ} (κ ξ : ℝ) (hI : AxiomRelabelI I) :
    AxiomRelabelP (smLogMeanPP I κ ξ) := by
  intro S S' Γ Γ' A A' X X' ρ γ α f W W' H H' π π' who who' hW hH hπ hwho x
  show (smWLogSumPP I κ ξ).val W' H' π' who' (f x) + κ * Real.logb 2 (who' (f x)).length
    = (smWLogSumPP I κ ξ).val W H π who x + κ * Real.logb 2 (who x).length
  rw [smWLogSumPP_axiomRelabelP κ ξ hI ρ γ α f W W' H H' π π' who who' hW hH hπ hwho x, hwho,
    List.length_map]

/-- **the event pairs read from the world model are carried**: values that agree at a state and
its image give equal pairs (value, duration) along a list of moves and its image.

* `hist`: an element of `List (Move S X)`
* `s`: a state
* `hW`, `hv`: `WorldModel.RelabelledAlong ρ f W W'`; `∀ (x : X), v' (f x) = v x`
* `S`, `S'`, `X`, `X'`: the signatures and the states
* `ρ`, `f`: the relabelling of the signatures and the bijection of the states
* `W`, `W'`: the two world models over ℝ, with `hW`: `W'` is `W` relabelled
* `v`, `v'`: the values at the states, with `hv`: `v' (f x) = v x`
* the unnamed arguments: the list `hist` of moves and the start `s` of the current event

The result is
`smEvPairsW W' v' (f s) (hist.map (Move.map ρ.E ρ.A f)) = smEvPairsW W v s hist`. -/
theorem WorldModel.RelabelledAlong.smEvPairsW_map {S S' : GameSig} {X X' : Type}
    {ρ : S.Relabelling S'} {f : X ≃ X'} {W : WorldModel S X ℝ} {W' : WorldModel S' X' ℝ}
    (hW : W.RelabelledAlong ρ f W') {v : X → ℝ} {v' : X' → ℝ} (hv : ∀ x, v' (f x) = v x) :
    ∀ (hist : List (Move S X)) (s : X),
      smEvPairsW W' v' (f s) (hist.map (Move.map ρ.E ρ.A f)) = smEvPairsW W v s hist
  | [], s => by simp [smEvPairsW, hv]
  | m :: l, s => by
    have hwp : W'.wp (Move.map ρ.E ρ.A f m).e (Move.map ρ.E ρ.A f m).y = W.wp m.e m.y :=
      hW.form.wp m.e m.y
    have hhold : W'.hold (Move.map ρ.E ρ.A f m) = W.hold m := hW.form.hold m
    simp only [List.map_cons, smEvPairsW]
    rw [hwp, hhold, hv]
    split
    · exact congrArg _ (hW.smEvPairsW_map hv l m.dst)
    · exact hW.smEvPairsW_map hv l s

/-- **trajectory-specific power of the third form per event is invariant under relabelling** if
the aggregate is: the pairs (value, duration) along a list of moves and its image are equal.

* `P`: the aggregate object over ℝ
* `lam`, `γr`, `η`: the factor `λ`, the discount factor and the rate of the form
* `hP`: `P` is invariant under relabelling

The result is `AxiomRelabelT (smEvTP P lam γr η)`. -/
theorem smEvTP_axiomRelabelT {P : PPObject ℝ} (lam γr η : ℝ) (hP : AxiomRelabelP P) :
    AxiomRelabelT (smEvTP P lam γr η) := by
  intro S S' Γ Γ' A A' X X' ρ γ α f W W' H H' π π' who who' hW hH hπ hwho x hist
  exact congrArg (smThirdΦ lam γr η) (hW.smEvPairsW_map
    (fun x => hP ρ γ α f W W' H H' π π' who who' hW hH hπ hwho x) hist x)

/-- **long-term power of the third form is invariant under relabelling** if trajectory-specific
power is: the law of the histories is carried entry by entry, so the law of T is the same.

* `T`: the trajectory-specific object over ℝ
* `lam`, `ρr`: the factor `λ` and the rate of the form
* `hT`: `T` is invariant under relabelling

The result is `AxiomRelabelL (smEvLP T lam ρr)`. -/
theorem smEvLP_axiomRelabelL {T : TPObject ℝ} (lam ρr : ℝ) (hT : AxiomRelabelT T) :
    AxiomRelabelL (smEvLP T lam ρr) := by
  intro S S' Γ Γ' A A' X X' ρ γ α f W W' H H' π π₁ π' π₁' who who' hW hH hπ hπ₁ hwho x
  refine congrArg (smThirdΨ lam ρr) ?_
  show valueLaw (W'.pathLawFrom (H'.plain W'.toEventGameForm π₁') (f x))
      (T.val W' H' π' who' (f x))
    = valueLaw (W.pathLawFrom (H.plain W.toEventGameForm π₁) x) (T.val W H π who x)
  unfold valueLaw
  rw [hW.form.pathLawFrom_map (hH.plain_relabelled hW.form hπ₁) x, FinDist.map_map']
  exact congrArg (fun v => (FinDist.map v _).toFinsupp)
    (funext fun hist => hT ρ γ α f W W' H H' π π' who who' hW hH hπ hwho x hist)

/-- **the five levels of the paper's forms on the general layer are invariant under
relabelling** of the movers, event types, information states, actions, states, goal labels and
aims, for every rule family that is invariant under relabelling: the paper's capability, the
logarithm of the summed capabilities, the weighted log-sum aggregate, and the third forms at
the levels T and L.

* `hr`: `r.RelabelInvariant`
* `r`: the rule family over ℝ, with `hr`: it is invariant under relabelling
* `lam`, `κ`, `ξ`: the factors of the levels I and P
* `lamT`, `γr`, `η`: the factor, the discount factor and the rate of the level T
* `lamL`, `ρr`: the factor and the rate of the level L

The result is the conjunction of the five candidate axioms for the five objects, each built on
the one before. -/
theorem paperForms_axiomRelabel {r : RuleFamily ℝ} (hr : r.RelabelInvariant)
    (lam κ ξ lamT γr η lamL ρr : ℝ) :
    AxiomRelabelC (paperGAC r) ∧ AxiomRelabelI (smLdSumIP (paperGAC r) lam) ∧
      AxiomRelabelP (smWLogSumPP (smLdSumIP (paperGAC r) lam) κ ξ) ∧
      AxiomRelabelT (smEvTP (smWLogSumPP (smLdSumIP (paperGAC r) lam) κ ξ) lamT γr η) ∧
      AxiomRelabelL
        (smEvLP (smEvTP (smWLogSumPP (smLdSumIP (paperGAC r) lam) κ ξ) lamT γr η) lamL ρr) := by
  have hC : AxiomRelabelC (paperGAC r) := paperGAC_axiomRelabelC r hr
  have hI : AxiomRelabelI (smLdSumIP (paperGAC r) lam) := smLdSumIP_axiomRelabelI lam hC
  have hP : AxiomRelabelP (smWLogSumPP (smLdSumIP (paperGAC r) lam) κ ξ) :=
    smWLogSumPP_axiomRelabelP κ ξ hI
  have hT : AxiomRelabelT (smEvTP (smWLogSumPP (smLdSumIP (paperGAC r) lam) κ ξ) lamT γr η) :=
    smEvTP_axiomRelabelT lamT γr η hP
  exact ⟨hC, hI, hP, hT, smEvLP_axiomRelabelL lamL ρr hT⟩

end SafeAgents
