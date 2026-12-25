import SafeAgents.Power.Axioms.ParPairRace
import SafeAgents.Power.Axioms.ParDecidedCap

/-!
# The race product of two members: the capability of a pair goal

The division-free value `parSGPrV` is a sub-solution on every phase, hence lies below the
capability of the pair goal. At a fresh state whose component times agree it is exactly the
product of the component capabilities. The assembled inequality is stated here with the
waypoint-entry hypothesis for component 2's goal used by the joint-second draw lemma;
`ParPrimeCap.lean` proves it without that hypothesis.
-/

namespace SafeAgents

section Cap

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (w₁ : Move S₁ X₁ → K) (w₂ : Move S₂ X₂ → K)
  (σ₁ : StatePolicy S₁ X₁ K) (σ₂ : StatePolicy S₂ X₂ K) (g₁ : X₁ → Bool) (g₂ : X₂ → Bool)
  (χ : K → K) {timeDom : K → Prop}

local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
/-- **The duration weight of a product move**: `χ` of the elapsed product time at a waypoint,
and 1 at a sub-move.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `χ`: the duration factor
* `m`: the product move

The result is a scalar. -/
noncomputable def parSGPrWeight (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) : K :=
  if (𝒫).wp m.e m.y then χ (parTime t₁ t₂ m.dst - parTime t₁ t₂ m.src) else 1

local notation "𝒯" => parSGPrT G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ
local notation "𝒱" => parSGPrV G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ
local notation "ℐ" => parSGPrInv G₁ G₂ t₁ τ₁ t₂ τ₂ g₁ g₂
local notation "𝒲" => parSGPrWeight G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ χ

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] in
/-- **The fresh-state invariant** holds when the component times agree and the pair goal has not
already been attained.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `t₁`, `τ₁`, `t₂`, `τ₂`, `g₁`, `g₂`: the component times, event times and goals
* `w₁`, `w₂`, `σ₁`, `σ₂`, `χ`: the component weights, policies and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses, of which only the event-time lower bounds are used
* `a`, `b`: the component states
* `hx`: the states have the same time
* `hg`: the pair goal is not already attained

The result is `parSGPrInv (a, b, fresh)`. -/
theorem parSG_prInv_fresh (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (a : X₁) (b : X₂) (hx : t₁ a = t₂ b) (hg : ¬(g₁ a = true ∧ g₂ b = true)) :
    ℐ (a, b, .fresh) := by
  have hm : max (t₁ a) (t₂ b) = t₂ b := by rw [hx, max_self]
  refine ⟨hg, ?_, ?_⟩
  · intro p hp
    change (G₁.pre a).Charges p at hp
    refine ⟨hp, ?_⟩
    rw [hm, ← hx]
    exact H.ev₁.not_past a p hp
  · intro q hq
    change (G₂.pre b).Charges q at hq
    exact ⟨hq, by rw [hm]; exact H.ev₂.not_past b q hq⟩

omit [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D] in
/-- **At a fresh state with equal component times, the division-free value is the product of the
component capabilities.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `t₁`, `τ₁`, `t₂`, `τ₂`: the component forms and times
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component weights, policies, goals and factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses
* `a`, `b`: the component states
* `hx`: the states have the same time

The result is `parSGPrV (a, b, fresh) = G₁.gac … a * G₂.gac … b`. -/
theorem parSG_prV_fresh (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (a : X₁) (b : X₂) (hx : t₁ a = t₂ b) :
    𝒱 (a, b, .fresh) = G₁.gac w₁ σ₁ g₁ (fun _ => 0) a * G₂.gac w₂ σ₂ g₂ (fun _ => 0) b := by
  rw [parSG_gac_eq_rel G₁ H.wf₁.rank_lt H.pol₁.onMenu H.ev₁ H.ts₁ H.wfix₁ H.wsub₁ a,
    parSG_gac_eq_rel G₂ H.wf₂.rank_lt H.pol₂.onMenu H.ev₂ H.ts₂ H.wfix₂ H.wsub₂ b]
  simp only [parSGPrV, parSGPrSt₁, parSGPrSt₂, parSG_optVal_none]
  rw [hx, max_self]

/-- **The product duration weight is a unit weight.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses, including nonnegativity of time and the bounds on `χ`
* `hm`: every owner of a draw of component 2 is matched back to itself

The result is that the weight `χ (parTime dst - parTime src)` at a waypoint and 1 elsewhere is
in `[0, 1]` at every product move. -/
theorem parSG_pr_unitWeight (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (hm : EventGameForm.ParMatched G₂ μ κ) : (𝒫).UnitWeight 𝒲 := by
  intro m hmv
  have hev := EventGameForm.parA_eventTimes (fixed := fixed) hm H.ev₁ H.ev₂
  unfold parSGPrWeight
  split_ifs with hwp
  · apply H.χmem
    have hle := hev.not_past m.src (m.e, m.y) hmv.1
    rw [hev.land_time m hmv hwp]
    exact sub_nonneg.2 hle
  · exact ⟨zero_le_one, le_rfl⟩

/-- **The division-free value is a sub-solution at every phase.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses
* `henter`: component 2's goal is entered from outside only at a waypoint
* `hm`: every owner of a draw of component 2 is matched back to itself
* `σP`: the product state policy
* `hpol₁`, `hpol₂`: the component policies carried into the product
* `x`: the product state
* `hI`: the phase invariant at `x`

The result is the one-step inequality for `parSGPrV` and `parSGPrT`. -/
theorem parSG_pr_step (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (henter : parSGGoalAtWaypoint G₂ g₂) (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (x : ParState S₁ S₂ X₁ X₂) (hI : ℐ x) : 𝒱 x ≤ ((𝒫).moveLaw σP x).expect 𝒯 := by
  rcases x with ⟨a, b, φ⟩
  cases φ with
  | fresh =>
    exact parSG_pr_step_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm σP
      hpol₁ hpol₂ a b .fresh (Or.inl rfl) hI
  | pend₁ p =>
    exact parSG_pr_step_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm σP
      hpol₁ hpol₂ a b (.pend₁ p) (Or.inr (Or.inl ⟨p, rfl⟩)) hI
  | pend₂ q =>
    exact parSG_pr_step_race G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm σP
      hpol₁ hpol₂ a b (.pend₂ q) (Or.inr (Or.inr ⟨q, rfl⟩)) hI
  | in₁ q => exact parSG_pr_step_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H σP hpol₁ a b q hI
  | in₂ q =>
    exact parSG_pr_step_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm σP hpol₂ a b q hI
  | joint₁ old q =>
    exact parSG_pr_step_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H σP hpol₁ a old b q hI
  | jointMid new q =>
    exact parSG_pr_step_jointMid G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H henter hm σP
      hpol₂ a new b q hI
  | joint₂ new =>
    exact parSG_pr_step_joint₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H henter hm σP
      hpol₂ a new b hI

/-- **The product of component capabilities is below the pair capability** at a fresh state with
equal component times, for any product policy at the draws that carries the two component
policies.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses
* `henter`: component 2's goal is entered from outside only at a waypoint
* `hm`: every owner of a draw of component 2 is matched back to itself
* `hP`: the product is well formed
* `σP`: the product state policy
* `hσP`: it is a policy at the product draws
* `hpol₁`, `hpol₂`: the component policies carried into the product
* `a`, `b`: the component states
* `hx`: the states have the same time

The result compares the product of component capabilities with the pair capability under the
product duration weight. -/
theorem parSG_gac_ge (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (henter : parSGGoalAtWaypoint G₂ g₂) (hm : EventGameForm.ParMatched G₂ μ κ) (hP : (𝒫).WF)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hσP : σP.IsPolicyAtDraws 𝒫)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (a : X₁) (b : X₂) (hx : t₁ a = t₂ b) :
    G₁.gac w₁ σ₁ g₁ (fun _ => 0) a * G₂.gac w₂ σ₂ g₂ (fun _ => 0) b ≤
      (𝒫).gac 𝒲 σP (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (a, b, .fresh) := by
  by_cases hg : g₁ a = true ∧ g₂ b = true
  · simp [EventGameForm.gac, hg.1, hg.2]
  · have hI := parSG_prInv_fresh G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H a b hx hg
    have hbelow := parSG_le_gacBelow 𝒫 hP hσP (parSG_pr_unitWeight G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
      w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm) (fun x => g₁ x.1 && g₂ x.2.1) ℐ 𝒱 (fun x hIx =>
        parSG_pr_step G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H henter hm σP
          hpol₁ hpol₂ x hIx) (a, b, .fresh) hI
    rw [parSG_prV_fresh G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H a b hx] at hbelow
    have hp : (g₁ a && g₂ b) = false := by
      cases h₁ : g₁ a <;> cases h₂ : g₂ b <;> simp_all
    simpa only [EventGameForm.gac, hp, Bool.false_eq_true, ↓reduceIte] using hbelow

end Cap

section Closed

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (w₁ : Move S₁ X₁ → K) (w₂ : Move S₂ X₂ → K)
  (own₁ : S₁.M → Bool) (own₂ : S₂.M → Bool) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K)
  (ρ₁ : InfoPolicy S₁ K) (ρ₂ : InfoPolicy S₂ K) (g₁ : X₁ → Bool) (g₂ : X₂ → Bool) (χ : K → K) {timeDom : K → Prop}

local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
local notation "𝒲" => parSGPrWeight G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ χ

/-- **The product of the capabilities of two closed component policies is below the closed pair
capability**, at a fresh state with equal component times.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `w₁`, `w₂`: the component move weights
* `own₁`, `own₂`: the own movers of the components
* `π₁`, `π₂`: the profiles of the movers that are not believed
* `ρ₁`, `ρ₂`: the joint policies of the believed players
* `g₁`, `g₂`, `χ`: the component reach goals and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses for the two closed policies
* `henter`: component 2's goal is entered from outside only at a waypoint
* `hμ`: `μ` and `κ` match the movers of the two signatures
* `hm`: every owner of a draw of component 2 is matched back to itself
* `hP`: the product is well formed
* `hown`: an own mover of component 1 is matched with an own mover of component 2
* `hown₂`: an own mover of component 2 is matched back to an own mover of component 1
* `a`, `b`: the component states
* `hx`: the states have the same time

The result compares the component capabilities with the capability of the product's closed
policy, with off-menu behavior replaced by the policy's part on the menu. -/
theorem parSG_gac_ge_closeWith_menu
    (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ (G₁.closeWith own₁ π₁ ρ₁)
      (G₂.closeWith own₂ π₂ ρ₂) g₁ g₂ χ)
    (henter : parSGGoalAtWaypoint G₂ g₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hP : (𝒫).WF)
    (hown : ∀ i, (own₁ i && own₂ (μ i)) = own₁ i)
    (hown₂ : ∀ j, own₂ j = true → own₁ (κ j) = true) (a : X₁) (b : X₂) (hx : t₁ a = t₂ b) :
    G₁.gac w₁ (G₁.closeWith own₁ π₁ ρ₁) g₁ (fun _ => 0) a *
        G₂.gac w₂ (G₂.closeWith own₂ π₂ ρ₂) g₂ (fun _ => 0) b ≤
      (𝒫).gac 𝒲
        (parSGMenuPart (𝒫) ((𝒫).closeWith (fun i => own₁ i && own₂ (μ i))
          (Profile.par S₁ S₂ κ π₁ π₂) (InfoPolicy.par κ own₁ own₂ ρ₁ ρ₂)))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0)
        (a, b, .fresh) := by
  set σ' := (𝒫).closeWith (fun i => own₁ i && own₂ (μ i)) (Profile.par S₁ S₂ κ π₁ π₂)
    (InfoPolicy.par κ own₁ own₂ ρ₁ ρ₂) with hσ'
  have hinl : ∀ e y, σ' (Sum.inl e) y = (G₁.closeWith own₁ π₁ ρ₁ e y.1).map Sum.inl :=
    fun e y => parSG_closeWith_inl G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ own₁ own₂ hown π₁ π₂ ρ₁ ρ₂ e y
  have hinr : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σ' (Sum.inr e) y = (G₂.closeWith own₂ π₂ ρ₂ e y.2.1).map Sum.inr := fun e y he =>
    parSG_closeWith_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hμ own₁ own₂ hown₂ π₁ π₂ ρ₁ ρ₂ e y he
  have honl : ∀ e y a, (σ' (Sum.inl e) y).Charges a → a ∈ (𝒫).menuAt (Sum.inl e) y := by
    intro e y
    rw [hinl]
    exact parSG_menu_inl G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ e y _ (H.pol₁.onMenu e y.1)
  have honr : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      ∀ a, (σ' (Sum.inr e) y).Charges a → a ∈ (𝒫).menuAt (Sum.inr e) y := by
    intro e y he
    rw [hinr e y he]
    exact parSG_menu_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ e y he _ (H.pol₂.onMenu e y.2.1)
  have hon : ∀ x p, ((𝒫).pre x).Charges p → σ' p.1 p.2 = parSGMenuPart (𝒫) σ' p.1 p.2 := by
    rintro x ⟨e | e, y⟩ hp
    · exact (parSG_menuPart_eq _ _ (honl e y)).symm
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hp
      exact (parSG_menuPart_eq _ _ (honr e y (hm z (e, y.2.1) hz))).symm
  have hpol₁ : ∀ e y, parSGMenuPart (𝒫) σ' (Sum.inl e) y
      = (G₁.closeWith own₁ π₁ ρ₁ e y.1).map Sum.inl := fun e y => by
    rw [parSG_menuPart_eq _ _ (honl e y), hinl]
  have hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → parSGMenuPart (𝒫) σ' (Sum.inr e) y
      = (G₂.closeWith own₂ π₂ ρ₂ e y.2.1).map Sum.inr := fun e y he => by
    rw [parSG_menuPart_eq _ _ (honr e y he), hinr e y he]
  have hσP : (parSGMenuPart (𝒫) σ').IsPolicyAtDraws (𝒫) := by
    refine ⟨parSG_menuPart_onMenu _ _, ?_⟩
    rintro x ⟨e | e, y⟩ hp -
    · obtain ⟨z, hz⟩ : ∃ z, (G₁.pre z).Charges (e, y.1) := by
        rcases parSG_pre_charges G₁ G₂ t₁ τ₁ τ₂ hp with ⟨e₁, z₁, he, hz⟩ | ⟨e₂, z₂, he, -⟩
        · cases he
          exact ⟨z₁, hz⟩
        · cases he
      show (parSGMenuPart (𝒫) σ' (Sum.inl e) y).IsProb
      rw [hpol₁]
      exact (H.pol₁.prob z (e, y.1) hz (H.wf₁.menu_ok z _ hz).1).map _
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hp
      show (parSGMenuPart (𝒫) σ' (Sum.inr e) y).IsProb
      rw [hpol₂ e y (hm z (e, y.2.1) hz)]
      exact (H.pol₂.prob z (e, y.2.1) hz (H.wf₂.menu_ok z _ hz).1).map _
  exact parSG_gac_ge G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ (G₁.closeWith own₁ π₁ ρ₁)
    (G₂.closeWith own₂ π₂ ρ₂) g₁ g₂ χ H henter hm hP (parSGMenuPart (𝒫) σ') hσP hpol₁ hpol₂ a b hx


/-- **The product of two closed component capabilities is below the raw closed pair capability.**
This is `parSG_gac_ge_closeWith_menu` rewritten by `parSG_gac_congr`, so the policy's behavior
off the menu does not matter.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `w₁`, `w₂`, `own₁`, `own₂`, `π₁`, `π₂`, `ρ₁`, `ρ₂`: the component weights and policy data
* `g₁`, `g₂`, `χ`: the component goals and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses for the two closed policies
* `henter`: component 2's goal is entered from outside only at a waypoint
* `hμ`, `hm`: the mover matching and matched owners of component 2's draws
* `hP`: the product is well formed
* `hown`, `hown₂`: own movers are matched both ways
* `a`, `b`: the component states
* `hx`: the states have the same time

The result is the product inequality for the raw product closed policy. -/
theorem parSG_gac_ge_closeWith
    (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ (G₁.closeWith own₁ π₁ ρ₁)
      (G₂.closeWith own₂ π₂ ρ₂) g₁ g₂ χ)
    (henter : parSGGoalAtWaypoint G₂ g₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hP : (𝒫).WF)
    (hown : ∀ i, (own₁ i && own₂ (μ i)) = own₁ i)
    (hown₂ : ∀ j, own₂ j = true → own₁ (κ j) = true) (a : X₁) (b : X₂) (hx : t₁ a = t₂ b) :
    G₁.gac w₁ (G₁.closeWith own₁ π₁ ρ₁) g₁ (fun _ => 0) a *
        G₂.gac w₂ (G₂.closeWith own₂ π₂ ρ₂) g₂ (fun _ => 0) b ≤
      (𝒫).gac 𝒲
        ((𝒫).closeWith (fun i => own₁ i && own₂ (μ i)) (Profile.par S₁ S₂ κ π₁ π₂)
          (InfoPolicy.par κ own₁ own₂ ρ₁ ρ₂)) (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0)
        (a, b, .fresh) := by
  set σ' := (𝒫).closeWith (fun i => own₁ i && own₂ (μ i)) (Profile.par S₁ S₂ κ π₁ π₂)
    (InfoPolicy.par κ own₁ own₂ ρ₁ ρ₂) with hσ'
  have hinl : ∀ e y, σ' (Sum.inl e) y = (G₁.closeWith own₁ π₁ ρ₁ e y.1).map Sum.inl :=
    fun e y => parSG_closeWith_inl G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ own₁ own₂ hown π₁ π₂ ρ₁ ρ₂ e y
  have hinr : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σ' (Sum.inr e) y = (G₂.closeWith own₂ π₂ ρ₂ e y.2.1).map Sum.inr := fun e y he =>
    parSG_closeWith_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hμ own₁ own₂ hown₂ π₁ π₂ ρ₁ ρ₂ e y he
  have honl : ∀ e y a, (σ' (Sum.inl e) y).Charges a → a ∈ (𝒫).menuAt (Sum.inl e) y := by
    intro e y
    rw [hinl]
    exact parSG_menu_inl G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ e y _ (H.pol₁.onMenu e y.1)
  have honr : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      ∀ a, (σ' (Sum.inr e) y).Charges a → a ∈ (𝒫).menuAt (Sum.inr e) y := by
    intro e y he
    rw [hinr e y he]
    exact parSG_menu_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ e y he _ (H.pol₂.onMenu e y.2.1)
  have hon : ∀ x p, ((𝒫).pre x).Charges p → σ' p.1 p.2 = parSGMenuPart (𝒫) σ' p.1 p.2 := by
    rintro x ⟨e | e, y⟩ hp
    · exact (parSG_menuPart_eq _ _ (honl e y)).symm
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hp
      exact (parSG_menuPart_eq _ _ (honr e y (hm z (e, y.2.1) hz))).symm
  rw [parSG_gac_congr (𝒫) _ σ' (parSGMenuPart (𝒫) σ') hon]
  exact parSG_gac_ge_closeWith_menu G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ own₁ own₂ π₁ π₂ ρ₁ ρ₂ g₁
    g₂ χ H henter hμ hm hP hown hown₂ a b hx

end Closed

section Histories

variable {S : GameSig} {X K D : Type} [Zero K] (G : EventGameForm S X K D)

/-- **Histories concatenate** at their end state.

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Zero K]`: the zero weight
* `G`: the form
* `l₁`, `l₂`: two lists of moves
* `x`: the start state
The two premises are that `l₁` is a history from `x` and `l₂` is a history from its end state.
The result is that `l₁ ++ l₂` is a history from `x`. -/
theorem parSG_isHistory_append : ∀ (l₁ l₂ : List (Move S X)) (x : X),
    G.IsHistory x l₁ → G.IsHistory (EventGameForm.endState x l₁) l₂ → G.IsHistory x (l₁ ++ l₂) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ x _ h₂; simpa [EventGameForm.endState] using h₂
  | cons m l ih =>
    intro l₂ x h₁ h₂
    obtain ⟨hsrc, hmv, hh⟩ := h₁
    refine ⟨hsrc, hmv, ?_⟩
    apply ih l₂ m.dst hh
    rwa [EventGameForm.endState_cons] at h₂

/-- **The end state of a history extended by one move** is that move's landing.

* `S`, `X`: the signature and states
* `x`: the start state
* `l`: the earlier moves
* `m`: the last move

The result is `EventGameForm.endState x (l ++ [m]) = m.dst`. -/
theorem parSG_endState_snoc (x : X) (l : List (Move S X)) (m : Move S X) :
    EventGameForm.endState x (l ++ [m]) = m.dst := by
  simp [EventGameForm.endState]

/-- **Every state reachable by moves is the end state of a history.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Zero K]`: the zero weight
* `G`: the form
* `x₀`, `x`: the start and reachable states
* `hx`: `x` is reachable from `x₀` by `G.Succ`

The result is a history from `x₀` whose end state is `x`. -/
theorem parSG_history_of_reachable {x₀ x : X} (hx : Relation.ReflTransGen G.Succ x₀ x) :
    ∃ l, G.IsHistory x₀ l ∧ EventGameForm.endState x₀ l = x := by
  induction hx with
  | refl => exact ⟨[], trivial, by simp [EventGameForm.endState]⟩
  | tail hxy hyz ih =>
    obtain ⟨l, hl, hend⟩ := ih
    obtain ⟨m, hmv, hsrc, hdst⟩ := hyz
    refine ⟨l ++ [m], parSG_isHistory_append G l [m] x₀ hl ?_, ?_⟩
    · rw [hend]
      exact ⟨hsrc, hmv, trivial⟩
    · rw [parSG_endState_snoc]
      exact hdst

end Histories

section WeightCongruence

variable {S : GameSig} {X K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D] (G : EventGameForm S X K D)

omit [IsStrictOrderedRing K] in
/-- **Capabilities below a state agree for weights equal along reachable moves.**

* `S`: the signature
* `X`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `w₁`, `w₂`: the two move weights
* `g`, `cont`: the reach goal and continuation value
* `x₀`: the start state
* `hw`: the weights agree at moves whose source is reachable from `x₀`
* `x`: a state, bound in the result

The result is equality of the two capabilities below `x`. -/
theorem parSG_gacBelow_congr_reachable (hG : G.WF) (σ : StatePolicy S X K)
    (hσ : σ.IsPolicyAtDraws G) (w₁ w₂ : Move S X → K) (g : X → Bool) (cont : X → K) (x₀ : X)
    (hw : ∀ m, G.IsMove m → Relation.ReflTransGen G.Succ x₀ m.src → w₁ m = w₂ m) :
    ∀ x, Relation.ReflTransGen G.Succ x₀ x →
      G.gacBelow w₁ σ g cont x = G.gacBelow w₂ σ g cont x := by
  intro x
  induction hxrank : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx
    rw [G.gacBelow_eq hG.rank_lt w₁ σ hσ.onMenu g cont x,
      G.gacBelow_eq hG.rank_lt w₂ σ hσ.onMenu g cont x]
    simp only [EventGameForm.moveLawAt, FinDist.expect_reweight, smul_eq_mul]
    congr 1
    apply FinDist.expect_congr
    intro m hm h0
    obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ.onMenu ⟨m.2, hm, h0⟩
    have hr : Relation.ReflTransGen G.Succ x₀ m.1.src := hsrc.symm ▸ hx
    rw [hw m.1 hmv hr]
    split_ifs
    · rfl
    · exact congrArg (fun r => w₂ m.1 * r) (ih _ (hxrank ▸ hsrc ▸ hG.rank_lt m.1 hmv) _ rfl
        (hr.tail ⟨m.1, hmv, rfl, rfl⟩))

omit [IsStrictOrderedRing K] in
/-- **Capabilities agree for weights equal along reachable moves.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the scalars, a linearly ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`, `hG`, `σ`, `hσ`, `w₁`, `w₂`, `g`, `cont`, `x₀`, `hw`: as in
  `parSG_gacBelow_congr_reachable`
* `x`: a state, bound in the result

The result is equality of the two capabilities at `x`. -/
theorem parSG_gac_congr_reachable (hG : G.WF) (σ : StatePolicy S X K)
    (hσ : σ.IsPolicyAtDraws G) (w₁ w₂ : Move S X → K) (g : X → Bool) (cont : X → K) (x₀ : X)
    (hw : ∀ m, G.IsMove m → Relation.ReflTransGen G.Succ x₀ m.src → w₁ m = w₂ m) :
    ∀ x, Relation.ReflTransGen G.Succ x₀ x → G.gac w₁ σ g cont x = G.gac w₂ σ g cont x := by
  intro x hx
  unfold EventGameForm.gac
  rw [parSG_gacBelow_congr_reachable G hG σ hσ w₁ w₂ g cont x₀ hw x hx]

end WeightCongruence

open Classical in
/-- **The Tick duration factor**: `γ^n` at a natural-number cast, and 0 elsewhere.

* `K`: the scalars, a field
* `[Field K]`: the field operations
* `γ`: the factor of one Tick unit
* `d`: the duration

The result is a scalar in the field. -/
noncomputable def parSGTickFactor {K : Type} [Field K] (γ : K) (d : K) : K :=
  if h : ∃ n : ℕ, (n : K) = d then γ ^ Classical.choose h else 0

/-- **The Tick factor at a natural-number cast is the corresponding power.**

* `K`: the scalars, a linearly ordered field
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered-field operations
* `γ`: the one-unit factor
* `n`: the natural exponent

The result is `parSGTickFactor γ (n : K) = γ^n`. -/
theorem parSGTickFactor_natCast {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (γ : K) (n : ℕ) : parSGTickFactor γ (n : K) = γ ^ n := by
  classical
  unfold parSGTickFactor
  have h : ∃ m : ℕ, (m : K) = (n : K) := ⟨n, rfl⟩
  rw [dite_eq_left h]
  congr 1
  apply Nat.cast_injective (R := K)
  exact Classical.choose_spec h

/-- **The Tick factor is in `[0, 1]` when the one-unit factor is.**

* `K`: the scalars, a linearly ordered field
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered-field operations
* `γ`: the one-unit factor
* `hγ0`, `hγ1`: it is in `[0, 1]`
* `d`: any duration

The result is `0 ≤ parSGTickFactor γ d ≤ 1`. -/
theorem parSGTickFactor_mem {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {γ : K} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (d : K) :
    0 ≤ parSGTickFactor γ d ∧ parSGTickFactor γ d ≤ 1 := by
  classical
  unfold parSGTickFactor
  split_ifs with h
  · obtain ⟨n, rfl⟩ := h
    exact ⟨pow_nonneg hγ0 _, pow_le_one₀ hγ0 hγ1⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- **The Tick factor is multiplicative on nonnegative integer-cast durations.**

* `K`: the scalars, a linearly ordered field
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered-field operations
* `γ`: the one-unit factor
* `a`, `b`: the durations
* `ha0`, `hb0`: they are nonnegative
* `ha`, `hb`: they are casts of integers

The result is `parSGTickFactor γ (a + b) = parSGTickFactor γ a * parSGTickFactor γ b`. -/
theorem parSGTickFactor_mul_of_int {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (γ : K) {a b : K} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : ∃ z : ℤ, (z : K) = a) (hb : ∃ z : ℤ, (z : K) = b) :
    parSGTickFactor γ (a + b) = parSGTickFactor γ a * parSGTickFactor γ b := by
  obtain ⟨za, rfl⟩ := ha
  obtain ⟨zb, rfl⟩ := hb
  have hza : 0 ≤ za := by exact_mod_cast ha0
  have hzb : 0 ≤ zb := by exact_mod_cast hb0
  obtain ⟨na, hna⟩ : ∃ n : ℕ, za = n := ⟨za.toNat, (Int.toNat_of_nonneg hza).symm⟩
  obtain ⟨nb, hnb⟩ : ∃ n : ℕ, zb = n := ⟨zb.toNat, (Int.toNat_of_nonneg hzb).symm⟩
  subst za
  subst zb
  simp only [Int.cast_natCast]
  rw [← Nat.cast_add, parSGTickFactor_natCast, parSGTickFactor_natCast, parSGTickFactor_natCast,
    pow_add]

section CapSemiMarkov

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **(PE1) on the SemiMarkov domain, with waypoint goal entry**: the capability of a pair of
persistent goals is at least the product of the component capabilities at equal times. This is
`parA_pair_ge_of_carrier'`, proved in `ParPrimeSemiMarkov.lean`, with the additional hypothesis
that component 2's goal is entered from outside only by a waypoint move.

* `S₁`, `S₂`: the signatures of the components
* `Γ₁`, `Γ₂`: their goal labels
* `X₁`, `X₂`: their states
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states have decidable equality
* `W₁`, `W₂`, `H₁`, `H₂`: the world models and records of the components
* `r₁`, `r₂`, `humans₁`, `humans₂`, `start₁`, `start₂`: their robots, counted humans and starts
* `t₁`, `τ₁`, `t₂`, `τ₂`: the component times and event times
* `μ`, `κ`: the matching of movers
* `h₁`, `h₂`: the components belong to the SemiMarkov domain
* `ht₁`, `ht₂`: the components are timed by the displayed times
* `hμ`: `μ` and `κ` are a matching
* `hm`: every owner of a draw of component 2 is matched back to itself
* `hr`, `hh`: the robot and counted humans are matched
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
* `π₁`, `π₂`: the own profiles of the components
* `hπ₁`, `hπ₂`: the profiles are policies
* `ω`, `χ`: the rate and fixed-duration factor of the standard discount
* `hχ0`: the factor at duration 0 is 1
* `hχmul`: the factor is multiplicative on nonnegative durations
* `hχ`: the factor of a nonnegative duration is in `[0, 1]`
* `h`, `hmem`: the counted human
* `g₁`, `g₂`: the human's goal labels in the components
* `tg₁`, `tg₂`: their target state sets
* `htg₁`, `htg₂`: the goal labels mean reaching those sets
* `hp₁`, `hp₂`: the target goals are persistent
* `henter`: component 2's goal is entered from outside only at a waypoint
* `x₁`, `x₂`: the component states
* `hx`: the states have the same time
* `hg₁`, `hg₂`: the goal labels are in the human's goal sets

The result is the product inequality for the standard discounted capabilities. -/
theorem parA_pair_ge_of_carrier_of_goalAtWaypoint' (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (ω : K) (χ : K → K) (hχ0 : χ 0 = 1) (hχmul : ∀ a b, 0 ≤ a → 0 ≤ b → χ (a + b) = χ a * χ b)
    (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d ∧ χ d ≤ 1) {h : S₁.M}
    (hmem : h ∈ humans₁) (g₁ : Γ₁) (g₂ : Γ₂) {tg₁ : X₁ → Bool} {tg₂ : X₂ → Bool}
    (htg₁ : (H₁.goals h).meaning g₁ = Meaning.reach tg₁)
    (htg₂ : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂)
    (hp₁ : W₁.toEventGameForm.Persistent tg₁) (hp₂ : W₂.toEventGameForm.Persistent tg₂)
    (henter : parSGGoalAtWaypoint W₂.toEventGameForm tg₂)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂)
    (hg₁ : (H₁.goals h).carrier g₁) (hg₂ : (H₂.goals (μ h)).carrier g₂) :
    H₁.cap W₁.toEventGameForm (W₁.weight (WaitLaw.discount ω χ)) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight (WaitLaw.discount ω χ)) π₂ (μ h) (fun _ _ => 0) g₂
          x₂
      ≤ (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω χ)) (Profile.par S₁ S₂ κ π₁ π₂) h
        (fun _ _ => 0) (g₁, g₂) (x₁, x₂, .fresh) := by
  have _hδ0 : WaitLaw.discount ω χ (WaitLaw.fixed 0) = 1 := by
    rw [WaitLaw.discount_fixed, hχ0]
  obtain ⟨goals₁, target₁, vol₁, hl₁⟩ := h₁.listed h hmem
  have hmem₂ : μ h ∈ humans₂ := hh ▸ List.mem_map_of_mem hmem
  obtain ⟨goals₂, target₂, vol₂, hl₂⟩ := h₂.listed (μ h) hmem₂
  have htg₁' : target₁ g₁ = tg₁ := by
    rw [hl₁] at htg₁
    exact Meaning.reach.inj htg₁
  have htg₂' : target₂ g₂ = tg₂ := by
    rw [hl₂] at htg₂
    exact Meaning.reach.inj htg₂
  have hentry' : parSGGoalAtWaypoint W₂.toEventGameForm (target₂ g₂) := htg₂'.symm ▸ henter
  have hp₁' : W₁.toEventGameForm.Persistent (target₁ g₁) := htg₁'.symm ▸ hp₁
  have hp₂' : W₂.toEventGameForm.Persistent (target₂ g₂) := htg₂'.symm ▸ hp₂
  have hown : ∀ i, (H₁.own i && H₂.own (μ i)) = H₁.own i := by
    intro i
    cases h1 : H₁.own i
    · rfl
    · have hi : i = r₁ := (h₁.robot i).1 h1
      have h2 : H₂.own (μ i) = true := (h₂.robot (μ i)).2 (by rw [hi, hr])
      rw [h2]
      rfl
  have hown₂ : ∀ j, H₂.own j = true → H₁.own (κ j) = true := by
    intro j hj
    rw [(h₂.robot j).1 hj, ← hr, hμ.back_to]
    exact (h₁.robot r₁).2 rfl
  have hσ₁ : (H₁.aimed W₁.toEventGameForm π₁ h g₁).IsPolicyAtDraws W₁.toEventGameForm :=
    HumanModel.aimed_isPolicy h₁.dataWF.1 hπ₁ (x := x₁) (by rw [h₁.relevant_eq]; exact hmem) hg₁
      (by rw [hl₁]; exact List.mem_singleton.2 rfl)
  have hσ₂ : (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂).IsPolicyAtDraws W₂.toEventGameForm :=
    HumanModel.aimed_isPolicy h₂.dataWF.1 hπ₂ (x := x₂) (by rw [h₂.relevant_eq]; exact hmem₂) hg₂
      (by rw [hl₂]; exact List.mem_singleton.2 rfl)
  have hunit₁ : W₁.toEventGameForm.UnitWeight (W₁.weight (WaitLaw.discount ω χ)) := by
    intro m hmv
    show 0 ≤ WaitLaw.discount ω χ (W₁.hold m) ∧ WaitLaw.discount ω χ (W₁.hold m) ≤ 1
    cases hwp : W₁.wp m.e m.y
    · rw [h₁.sub m hmv hwp]
      change 0 ≤ WaitLaw.discount ω χ WaitLaw.none ∧ WaitLaw.discount ω χ WaitLaw.none ≤ 1
      rw [WaitLaw.discount_none]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [(ht₁.time m hmv).1 hwp, WaitLaw.discount_fixed]
      exact hχ _ (sub_nonneg.2 (ht₁.time_le hmv hwp))
  have hunit₂ : W₂.toEventGameForm.UnitWeight (W₂.weight (WaitLaw.discount ω χ)) := by
    intro m hmv
    show 0 ≤ WaitLaw.discount ω χ (W₂.hold m) ∧ WaitLaw.discount ω χ (W₂.hold m) ≤ 1
    cases hwp : W₂.wp m.e m.y
    · rw [h₂.sub m hmv hwp]
      change 0 ≤ WaitLaw.discount ω χ WaitLaw.none ∧ WaitLaw.discount ω χ WaitLaw.none ≤ 1
      rw [WaitLaw.discount_none]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [(ht₂.time m hmv).1 hwp, WaitLaw.discount_fixed]
      exact hχ _ (sub_nonneg.2 (ht₂.time_le hmv hwp))
  have hwfix₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = true →
      W₁.weight (WaitLaw.discount ω χ) m = χ (t₁ m.dst - t₁ m.src) := by
    intro m hmv hwp
    show WaitLaw.discount ω χ (W₁.hold m) = _
    rw [(ht₁.time m hmv).1 hwp, WaitLaw.discount_fixed]
  have hwfix₂ : ∀ m, W₂.toEventGameForm.IsMove m → W₂.wp m.e m.y = true →
      W₂.weight (WaitLaw.discount ω χ) m = χ (t₂ m.dst - t₂ m.src) := by
    intro m hmv hwp
    show WaitLaw.discount ω χ (W₂.hold m) = _
    rw [(ht₂.time m hmv).1 hwp, WaitLaw.discount_fixed]
  have hwsub₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = false →
      W₁.weight (WaitLaw.discount ω χ) m = 1 := by
    intro m hmv hwp
    show WaitLaw.discount ω χ (W₁.hold m) = 1
    rw [h₁.sub m hmv hwp]
    change WaitLaw.discount ω χ WaitLaw.none = 1
    exact WaitLaw.discount_none _ _
  have hwsub₂ : ∀ m, W₂.toEventGameForm.IsMove m → W₂.wp m.e m.y = false →
      W₂.weight (WaitLaw.discount ω χ) m = 1 := by
    intro m hmv hwp
    show WaitLaw.discount ω χ (W₂.hold m) = 1
    rw [h₂.sub m hmv hwp]
    change WaitLaw.discount ω χ WaitLaw.none = 1
    exact WaitLaw.discount_none _ _
  have H : parSGPrHyps (timeDom := fun _ => True) W₁.toEventGameForm W₂.toEventGameForm t₁ τ₁ t₂ τ₂
      (W₁.weight (WaitLaw.discount ω χ)) (W₂.weight (WaitLaw.discount ω χ))
      (H₁.aimed W₁.toEventGameForm π₁ h g₁) (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂)
      (target₁ g₁) (target₂ g₂) χ := {
    wf₁ := h₁.gameWF
    wf₂ := h₂.gameWF
    pol₁ := hσ₁
    pol₂ := hσ₂
    unit₁ := hunit₁
    unit₂ := hunit₂
    ev₁ := ht₁.events
    ev₂ := ht₂.events
    ts₁ := fun m hmv hwp => (ht₁.time m hmv).2 hwp
    ts₂ := fun m hmv hwp => (ht₂.time m hmv).2 hwp
    wfix₁ := hwfix₁
    wfix₂ := hwfix₂
    wsub₁ := hwsub₁
    wsub₂ := hwsub₂
    end₁ := hwe₁
    end₂ := hwe₂
    pers₁ := hp₁'
    pers₂ := hp₂'
    χmem := hχ
    dom_zero := trivial
    dom_add := fun _ _ => trivial
    dom_sub := fun _ _ => trivial
    tmem₁ := fun _ => trivial
    tmem₂ := fun _ => trivial
    τmem₁ := fun _ => trivial
    τmem₂ := fun _ => trivial
    χmul := fun a b ha hb _ _ => hχmul a b ha hb }
  have hP := EventGameForm.parA_wf (hμ := hμ) (hm := hm)
    (hfix := fun _ hd => WaitLaw.fixed_wf hd) (hnone := WaitLaw.none_wf) (hG₁ := h₁.gameWF)
    (hG₂ := h₂.gameWF) (he₁ := ht₁.events) (he₂ := ht₂.events)
  have hc := parSG_gac_ge_closeWith W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed t₁ τ₁
    t₂ τ₂ (W₁.weight (WaitLaw.discount ω χ)) (W₂.weight (WaitLaw.discount ω χ)) H₁.own H₂.own π₁
    π₂ (H₁.cond h g₁) (H₂.cond (μ h) g₂) (target₁ g₁) (target₂ g₂) χ H hentry' hμ hm hP hown
    hown₂ x₁ x₂ hx
  have hweight : parSGPrWeight W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂
      χ = (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω χ) := by
    funext m
    show (if (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).wp m.e m.y then
        χ (parTime t₁ t₂ m.dst - parTime t₁ t₂ m.src) else 1) = _
    change _ = WaitLaw.discount ω χ (if (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).wp m.e m.y then
      WaitLaw.fixed (parTime t₁ t₂ m.dst - parTime t₁ t₂ m.src) else WaitLaw.none)
    split_ifs <;> simp [WaitLaw.discount_fixed, WaitLaw.discount_none]
  rw [hweight] at hc
  have hL : (HumanModel.par μ κ H₁ H₂).cap (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
      ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω χ)) (Profile.par S₁ S₂ κ π₁ π₂) h
      (fun _ _ => 0) (g₁, g₂) = (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).gac
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω χ))
        ((HumanModel.par μ κ H₁ H₂).aimed (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
          (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂))
        (fun x => target₁ g₁ x.1 && target₂ g₂ x.2.1) (fun _ => 0) := by
    funext x
    simp only [HumanModel.cap, HumanModel.par, GoalSet.par, hl₁, hl₂, GoalSet.listed,
      Meaning.par, List.zip_cons_cons, List.zip_nil_left, HumanModel.capability]
  rw [hL, HumanModel.cap_listed hl₁ g₁, HumanModel.cap_listed hl₂ g₂]
  exact hc

end CapSemiMarkov

section CapTick

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **(PE1) on the Tick domain, with waypoint goal entry**: the capability of a pair of persistent
goals is at least the product of the component capabilities at equal integer times. This is
`parA_pair_ge_of_carrier`, proved in `ParPrimeTick.lean`, with the additional waypoint-entry
hypothesis on component 2's goal.

* `S₁`, `S₂`: the signatures of the components
* `Γ₁`, `Γ₂`: their goal labels
* `X₁`, `X₂`: their states
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states have decidable equality
* `W₁`, `W₂`, `H₁`, `H₂`: the world models and records of the components
* `r₁`, `r₂`, `humans₁`, `humans₂`, `start₁`, `start₂`: their robots, counted humans and starts
* `t₁`, `τ₁`, `t₂`, `τ₂`: the integer component times and event times, cast to the scalars
* `μ`, `κ`: the matching of movers
* `h₁`, `h₂`: the components belong to the Tick domain
* `hμ`: `μ` and `κ` are a matching
* `hm`: every owner of a draw of component 2 is matched back to itself
* `hr`, `hh`: the robot and counted humans are matched
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
* `π₁`, `π₂`: the own profiles of the components
* `hπ₁`, `hπ₂`: the profiles are policies
* `δ`: the weight of each waiting law
* `hδn`: no wait has weight 1
* `hδ0`: the duration 0 has weight 1
* `hγ0`, `hγ1`: the duration 1 has weight in `[0, 1]`
* `h`, `hmem`: the counted human
* `g₁`, `g₂`: the human's goal labels in the components
* `tg₁`, `tg₂`: their target state sets
* `htg₁`, `htg₂`: the goal labels mean reaching those sets
* `hp₁`, `hp₂`: the target goals are persistent
* `henter`: component 2's goal is entered from outside only at a waypoint
* `x₁`, `x₂`: the component states
* `hx`: the states have the same integer time
* `hg₁`, `hg₂`: the goal labels are in the human's goal sets

The result is the product inequality for the capabilities weighted by `δ`. -/
theorem parA_pair_ge_of_carrier_of_goalAtWaypoint (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) (hδn : δ WaitLaw.none = 1) (hδ0 : δ (WaitLaw.fixed 0) = 1)
    (hγ0 : 0 ≤ δ (WaitLaw.fixed 1)) (hγ1 : δ (WaitLaw.fixed 1) ≤ 1) {h : S₁.M}
    (hmem : h ∈ humans₁) (g₁ : Γ₁) (g₂ : Γ₂) {tg₁ : X₁ → Bool} {tg₂ : X₂ → Bool}
    (htg₁ : (H₁.goals h).meaning g₁ = Meaning.reach tg₁)
    (htg₂ : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂)
    (hp₁ : W₁.toEventGameForm.Persistent tg₁) (hp₂ : W₂.toEventGameForm.Persistent tg₂)
    (henter : parSGGoalAtWaypoint W₂.toEventGameForm tg₂)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂)
    (hg₁ : (H₁.goals h).carrier g₁) (hg₂ : (H₂.goals (μ h)).carrier g₂) :
    H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ x₂
      ≤ (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, x₂, .fresh) := by
  obtain ⟨goals₁, target₁, vol₁, hl₁⟩ := h₁.listed h hmem
  have hmem₂ : μ h ∈ humans₂ := hh ▸ List.mem_map_of_mem hmem
  obtain ⟨goals₂, target₂, vol₂, hl₂⟩ := h₂.listed (μ h) hmem₂
  have htg₁' : target₁ g₁ = tg₁ := by
    rw [hl₁] at htg₁
    exact Meaning.reach.inj htg₁
  have htg₂' : target₂ g₂ = tg₂ := by
    rw [hl₂] at htg₂
    exact Meaning.reach.inj htg₂
  have hentry' : parSGGoalAtWaypoint W₂.toEventGameForm (target₂ g₂) := htg₂'.symm ▸ henter
  have hp₁' : W₁.toEventGameForm.Persistent (target₁ g₁) := htg₁'.symm ▸ hp₁
  have hp₂' : W₂.toEventGameForm.Persistent (target₂ g₂) := htg₂'.symm ▸ hp₂
  have hown : ∀ i, (H₁.own i && H₂.own (μ i)) = H₁.own i := by
    intro i
    cases h1 : H₁.own i
    · rfl
    · have hi : i = r₁ := (h₁.robot i).1 h1
      have h2 : H₂.own (μ i) = true := (h₂.robot (μ i)).2 (by rw [hi, hr])
      rw [h2]
      rfl
  have hown₂ : ∀ j, H₂.own j = true → H₁.own (κ j) = true := by
    intro j hj
    rw [(h₂.robot j).1 hj, ← hr, hμ.back_to]
    exact (h₁.robot r₁).2 rfl
  have hσ₁ : (H₁.aimed W₁.toEventGameForm π₁ h g₁).IsPolicyAtDraws W₁.toEventGameForm :=
    HumanModel.aimed_isPolicy h₁.dataWF.1 hπ₁ (x := x₁) (by rw [h₁.relevant_eq]; exact hmem) hg₁
      (by rw [hl₁]; exact List.mem_singleton.2 rfl)
  have hσ₂ : (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂).IsPolicyAtDraws W₂.toEventGameForm :=
    HumanModel.aimed_isPolicy h₂.dataWF.1 hπ₂ (x := x₂) (by rw [h₂.relevant_eq]; exact hmem₂) hg₂
      (by rw [hl₂]; exact List.mem_singleton.2 rfl)
  have hunit₁ : W₁.toEventGameForm.UnitWeight (W₁.weight δ) := by
    intro m hmv
    show 0 ≤ δ (W₁.hold m) ∧ δ (W₁.hold m) ≤ 1
    cases hwp : W₁.wp m.e m.y
    · rw [h₁.sub m hmv hwp, hδn]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [(h₁.time m hmv).1 hwp]
      change 0 ≤ δ (WaitLaw.fixed ((t₁ m.dst : K) - (t₁ m.src : K))) ∧
        δ (WaitLaw.fixed ((t₁ m.dst : K) - (t₁ m.src : K))) ≤ 1
      rcases h₁.unit m hmv hwp with hu | hu
      · have huK := congrArg (fun z : ℤ => (z : K)) hu
        have hd : (t₁ m.dst : K) - (t₁ m.src : K) = 0 := sub_eq_zero.2 huK
        rw [hd, hδ0]
        exact ⟨zero_le_one, le_rfl⟩
      · have huK := congrArg (fun z : ℤ => (z : K)) hu
        simp only [Int.cast_add, Int.cast_one] at huK
        have hd : (t₁ m.dst : K) - (t₁ m.src : K) = 1 := by linarith
        rw [hd]
        exact ⟨hγ0, hγ1⟩
  have hunit₂ : W₂.toEventGameForm.UnitWeight (W₂.weight δ) := by
    intro m hmv
    show 0 ≤ δ (W₂.hold m) ∧ δ (W₂.hold m) ≤ 1
    cases hwp : W₂.wp m.e m.y
    · rw [h₂.sub m hmv hwp, hδn]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [(h₂.time m hmv).1 hwp]
      change 0 ≤ δ (WaitLaw.fixed ((t₂ m.dst : K) - (t₂ m.src : K))) ∧
        δ (WaitLaw.fixed ((t₂ m.dst : K) - (t₂ m.src : K))) ≤ 1
      rcases h₂.unit m hmv hwp with hu | hu
      · have huK := congrArg (fun z : ℤ => (z : K)) hu
        have hd : (t₂ m.dst : K) - (t₂ m.src : K) = 0 := sub_eq_zero.2 huK
        rw [hd, hδ0]
        exact ⟨zero_le_one, le_rfl⟩
      · have huK := congrArg (fun z : ℤ => (z : K)) hu
        simp only [Int.cast_add, Int.cast_one] at huK
        have hd : (t₂ m.dst : K) - (t₂ m.src : K) = 1 := by linarith
        rw [hd]
        exact ⟨hγ0, hγ1⟩
  have hwfix₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = true →
      W₁.weight δ m = parSGTickFactor (δ (WaitLaw.fixed 1)) ((t₁ m.dst : K) - (t₁ m.src : K)) := by
    intro m hmv hwp
    show δ (W₁.hold m) = _
    rw [(h₁.time m hmv).1 hwp]
    change δ (WaitLaw.fixed ((t₁ m.dst : K) - (t₁ m.src : K))) =
      parSGTickFactor (δ (WaitLaw.fixed 1)) ((t₁ m.dst : K) - (t₁ m.src : K))
    rcases h₁.unit m hmv hwp with hu | hu
    · have huK := congrArg (fun z : ℤ => (z : K)) hu
      have hd : (t₁ m.dst : K) - (t₁ m.src : K) = 0 := sub_eq_zero.2 huK
      rw [hd, hδ0]
      simpa using (parSGTickFactor_natCast (δ (WaitLaw.fixed 1)) 0).symm
    · have huK := congrArg (fun z : ℤ => (z : K)) hu
      simp only [Int.cast_add, Int.cast_one] at huK
      have hd : (t₁ m.dst : K) - (t₁ m.src : K) = 1 := by linarith
      rw [hd]
      simpa using (parSGTickFactor_natCast (δ (WaitLaw.fixed 1)) 1).symm
  have hwfix₂ : ∀ m, W₂.toEventGameForm.IsMove m → W₂.wp m.e m.y = true →
      W₂.weight δ m = parSGTickFactor (δ (WaitLaw.fixed 1)) ((t₂ m.dst : K) - (t₂ m.src : K)) := by
    intro m hmv hwp
    show δ (W₂.hold m) = _
    rw [(h₂.time m hmv).1 hwp]
    change δ (WaitLaw.fixed ((t₂ m.dst : K) - (t₂ m.src : K))) =
      parSGTickFactor (δ (WaitLaw.fixed 1)) ((t₂ m.dst : K) - (t₂ m.src : K))
    rcases h₂.unit m hmv hwp with hu | hu
    · have huK := congrArg (fun z : ℤ => (z : K)) hu
      have hd : (t₂ m.dst : K) - (t₂ m.src : K) = 0 := sub_eq_zero.2 huK
      rw [hd, hδ0]
      simpa using (parSGTickFactor_natCast (δ (WaitLaw.fixed 1)) 0).symm
    · have huK := congrArg (fun z : ℤ => (z : K)) hu
      simp only [Int.cast_add, Int.cast_one] at huK
      have hd : (t₂ m.dst : K) - (t₂ m.src : K) = 1 := by linarith
      rw [hd]
      simpa using (parSGTickFactor_natCast (δ (WaitLaw.fixed 1)) 1).symm
  have hwsub₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = false → W₁.weight δ m = 1 := by
    intro m hmv hwp
    show δ (W₁.hold m) = 1
    rw [h₁.sub m hmv hwp, hδn]
  have hwsub₂ : ∀ m, W₂.toEventGameForm.IsMove m → W₂.wp m.e m.y = false → W₂.weight δ m = 1 := by
    intro m hmv hwp
    show δ (W₂.hold m) = 1
    rw [h₂.sub m hmv hwp, hδn]
  have H : parSGPrHyps (timeDom := fun d => ∃ z : ℤ, (z : K) = d)
      W₁.toEventGameForm W₂.toEventGameForm (fun x => (t₁ x : K)) (fun y => (τ₁ y : K))
      (fun x => (t₂ x : K)) (fun y => (τ₂ y : K)) (W₁.weight δ) (W₂.weight δ)
      (H₁.aimed W₁.toEventGameForm π₁ h g₁) (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂)
      (target₁ g₁) (target₂ g₂) (parSGTickFactor (δ (WaitLaw.fixed 1))) := {
    wf₁ := h₁.gameWF
    wf₂ := h₂.gameWF
    pol₁ := hσ₁
    pol₂ := hσ₂
    unit₁ := hunit₁
    unit₂ := hunit₂
    ev₁ := h₁.events
    ev₂ := h₂.events
    ts₁ := fun m hmv hwp => (h₁.time m hmv).2 hwp
    ts₂ := fun m hmv hwp => (h₂.time m hmv).2 hwp
    wfix₁ := hwfix₁
    wfix₂ := hwfix₂
    wsub₁ := hwsub₁
    wsub₂ := hwsub₂
    end₁ := hwe₁
    end₂ := hwe₂
    pers₁ := hp₁'
    pers₂ := hp₂'
    χmem := fun d _ => parSGTickFactor_mem hγ0 hγ1 d
    dom_zero := ⟨0, by simp⟩
    dom_add := by
      rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩
      exact ⟨za + zb, by simp⟩
    dom_sub := by
      rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩
      exact ⟨za - zb, by simp⟩
    tmem₁ := fun x => ⟨t₁ x, rfl⟩
    tmem₂ := fun x => ⟨t₂ x, rfl⟩
    τmem₁ := fun y => ⟨τ₁ y, rfl⟩
    τmem₂ := fun y => ⟨τ₂ y, rfl⟩
    χmul := fun _ _ ha hb hia hib => parSGTickFactor_mul_of_int _ ha hb hia hib }
  have hP := EventGameForm.parA_wf (hμ := hμ) (hm := hm)
    (hfix := fun _ hd => WaitLaw.fixed_wf hd) (hnone := WaitLaw.none_wf) (hG₁ := h₁.gameWF)
    (hG₂ := h₂.gameWF) (he₁ := h₁.events) (he₂ := h₂.events)
  have hc := parSG_gac_ge_closeWith_menu W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
    (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K))
    (W₁.weight δ) (W₂.weight δ) H₁.own H₂.own π₁ π₂ (H₁.cond h g₁) (H₂.cond (μ h) g₂)
    (target₁ g₁) (target₂ g₂) (parSGTickFactor (δ (WaitLaw.fixed 1))) H hentry' hμ hm hP hown
    hown₂ x₁ x₂ (congrArg (Int.cast : ℤ → K) hx)
  set P := (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
  set σ' := P.closeWith (fun i => H₁.own i && H₂.own (μ i)) (Profile.par S₁ S₂ κ π₁ π₂)
    (InfoPolicy.par κ H₁.own H₂.own (H₁.cond h g₁) (H₂.cond (μ h) g₂)) with hσ'
  have hinl : ∀ e y, σ' (Sum.inl e) y = (H₁.aimed W₁.toEventGameForm π₁ h g₁ e y.1).map Sum.inl :=
    fun e y => parSG_closeWith_inl W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K))
      H₁.own H₂.own hown π₁ π₂ (H₁.cond h g₁) (H₂.cond (μ h) g₂) e y
  have hinr : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σ' (Sum.inr e) y = (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂ e y.2.1).map Sum.inr :=
    fun e y he => parSG_closeWith_inr W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K)) hμ
      H₁.own H₂.own hown₂ π₁ π₂ (H₁.cond h g₁) (H₂.cond (μ h) g₂) e y he
  have honl : ∀ e y a, (σ' (Sum.inl e) y).Charges a → a ∈ P.menuAt (Sum.inl e) y := by
    intro e y
    rw [hinl]
    exact parSG_menu_inl W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K)) e y
      _ (hσ₁.onMenu e y.1)
  have honr : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      ∀ a, (σ' (Sum.inr e) y).Charges a → a ∈ P.menuAt (Sum.inr e) y := by
    intro e y he
    rw [hinr e y he]
    exact parSG_menu_inr W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K)) e y
      he _ (hσ₂.onMenu e y.2.1)
  have hon : ∀ x p, (P.pre x).Charges p → σ' p.1 p.2 = parSGMenuPart P σ' p.1 p.2 := by
    rintro x ⟨e | e, y⟩ hp
    · exact (parSG_menuPart_eq _ _ (honl e y)).symm
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr W₁.toEventGameForm W₂.toEventGameForm μ κ
        WaitLaw.fixed (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K))
        (fun y => (τ₂ y : K)) hp
      exact (parSG_menuPart_eq _ _ (honr e y (hm z (e, y.2.1) hz))).symm
  have hpol₁ : ∀ e y, parSGMenuPart P σ' (Sum.inl e) y
      = (H₁.aimed W₁.toEventGameForm π₁ h g₁ e y.1).map Sum.inl := fun e y => by
    rw [parSG_menuPart_eq _ _ (honl e y), hinl]
  have hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e → parSGMenuPart P σ' (Sum.inr e) y
      = (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂ e y.2.1).map Sum.inr := fun e y he => by
    rw [parSG_menuPart_eq _ _ (honr e y he), hinr e y he]
  have hσP : (parSGMenuPart P σ').IsPolicyAtDraws P := by
    refine ⟨parSG_menuPart_onMenu _ _, ?_⟩
    rintro x ⟨e | e, y⟩ hp -
    · obtain ⟨z, hz⟩ : ∃ z, (W₁.pre z).Charges (e, y.1) := by
        rcases parSG_pre_charges W₁.toEventGameForm W₂.toEventGameForm (fun x => (t₁ x : K))
          (fun y => (τ₁ y : K)) (fun y => (τ₂ y : K)) hp with
          ⟨e₁, z₁, he, hz⟩ | ⟨e₂, z₂, he, -⟩
        · cases he
          exact ⟨z₁, hz⟩
        · cases he
      show (parSGMenuPart P σ' (Sum.inl e) y).IsProb
      rw [hpol₁]
      exact (hσ₁.prob z (e, y.1) hz (h₁.gameWF.menu_ok z _ hz).1).map _
    · obtain ⟨z, hz⟩ := parSG_pre_charges_inr W₁.toEventGameForm W₂.toEventGameForm μ κ
        WaitLaw.fixed (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K))
        (fun y => (τ₂ y : K)) hp
      show (parSGMenuPart P σ' (Sum.inr e) y).IsProb
      rw [hpol₂ e y (hm z (e, y.2.1) hz)]
      exact (hσ₂.prob z (e, y.2.1) hz (h₂.gameWF.menu_ok z _ hz).1).map _
  have hs₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = false → t₁ m.dst = t₁ m.src := by
    intro m hmv hwp
    exact Int.cast_injective ((h₁.time m hmv).2 hwp)
  have hweight : ∀ m, P.IsMove m → Relation.ReflTransGen P.Succ (x₁, x₂, .fresh) m.src →
      parSGPrWeight W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
        (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K))
        (parSGTickFactor (δ (WaitLaw.fixed 1))) m = P.weight δ m := by
    intro m hmv hr
    obtain ⟨l, hl, hend⟩ := parSG_history_of_reachable P hr
    have hhist : P.IsHistory (x₁, x₂, .fresh) (l ++ [m]) := by
      apply parSG_isHistory_append P l [m] (x₁, x₂, .fresh) hl
      rw [hend]
      exact ⟨rfl, hmv, trivial⟩
    have hu := EventGameForm.parA_unit_of_history (G₁ := W₁.toEventGameForm)
      (G₂ := W₂.toEventGameForm) (fixed := WaitLaw.fixed) hm hs₁ h₁.unit h₂.unit (x₁, x₂, .fresh)
      (by rfl) l m hhist
    change (if P.wp m.e m.y then parSGTickFactor (δ (WaitLaw.fixed 1))
      (parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) m.dst -
        parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) m.src) else 1) =
      δ (if P.wp m.e m.y then WaitLaw.fixed
        (parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) m.dst -
          parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) m.src) else WaitLaw.none)
    split_ifs with hwp
    · rcases hu hwp with hu | hu
      · have huK := congrArg (fun z : ℤ => (z : K)) hu
        simp only [← parTime_cast] at huK
        rw [sub_eq_zero.2 huK, hδ0]
        simpa using parSGTickFactor_natCast (δ (WaitLaw.fixed 1)) 0
      · have huK := congrArg (fun z : ℤ => (z : K)) hu
        simp only [← parTime_cast, Int.cast_add, Int.cast_one] at huK
        have hd : parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) m.dst -
            parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) m.src = 1 := by linarith
        rw [hd]
        simpa using parSGTickFactor_natCast (δ (WaitLaw.fixed 1)) 1
    · exact hδn.symm
  have hcongr := parSG_gac_congr_reachable P hP (parSGMenuPart P σ') hσP
    (parSGPrWeight W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      (fun x => (t₁ x : K)) (fun y => (τ₁ y : K)) (fun x => (t₂ x : K)) (fun y => (τ₂ y : K))
      (parSGTickFactor (δ (WaitLaw.fixed 1)))) (P.weight δ)
    (fun x => target₁ g₁ x.1 && target₂ g₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh) hweight
    (x₁, x₂, .fresh) Relation.ReflTransGen.refl
  change _ ≤ P.gac _ (parSGMenuPart P σ') _ _ _ at hc
  rw [hcongr, ← parSG_gac_congr P (P.weight δ) σ' (parSGMenuPart P σ') hon] at hc
  have hL : (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
      ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
      (g₁, g₂) = (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).gac ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ)
        ((HumanModel.par μ κ H₁ H₂).aimed (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
          (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂))
        (fun x => target₁ g₁ x.1 && target₂ g₂ x.2.1) (fun _ => 0) := by
    funext x
    simp only [HumanModel.cap, HumanModel.par, GoalSet.par, hl₁, hl₂, GoalSet.listed,
      Meaning.par, List.zip_cons_cons, List.zip_nil_left, HumanModel.capability]
  rw [hL, HumanModel.cap_listed hl₁ g₁, HumanModel.cap_listed hl₂ g₂]
  exact hc

end CapTick

end SafeAgents
