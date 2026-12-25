import SafeAgents.Power.Axioms.ParPrimeDraws
import SafeAgents.Power.Axioms.ParPairCap

/-!
# The race product: the pair capability when component 2's goal is entered by any move

The assembly of `ParPairCap` without the hypothesis `parSGGoalAtWaypoint`: the division-free value
`parSGPrV` is a sub-solution at every phase, hence the product of the component capabilities is
below the capability of the pair goal at a fresh state with equal component times, for a product
policy at the draws and for the closed policies of the components.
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
local notation "𝒯" => parSGPrT G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ
local notation "𝒱" => parSGPrV G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ
local notation "ℐ" => parSGPrInv G₁ G₂ t₁ τ₁ t₂ τ₂ g₁ g₂
local notation "𝒲" => parSGPrWeight G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ χ

/-- **The division-free value is a sub-solution at every phase**, with component 2's goal entered
by any move.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses
* `hm`: every owner of a draw of component 2 is matched back to itself
* `σP`: the product state policy
* `hpol₁`, `hpol₂`: the component policies carried into the product
* `x`: the product state
* `hI`: the phase invariant at `x`

The result is the one-step inequality for `parSGPrV` and `parSGPrT`. -/
theorem parSG_pr_step_anyEntry
    (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (hm : EventGameForm.ParMatched G₂ μ κ)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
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
  | in₁ q =>
    exact parSG_pr_step_in₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H σP hpol₁ a b q hI
  | in₂ q =>
    exact parSG_pr_step_in₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm σP hpol₂ a b q hI
  | joint₁ old q =>
    exact parSG_pr_step_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H σP hpol₁ a old b q
      hI
  | jointMid new q =>
    exact parSG_pr_step_jointMid_anyEntry G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm σP
      hpol₂ a new b q hI
  | joint₂ new =>
    exact parSG_pr_step_joint₂_anyEntry G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm σP
      hpol₂ a new b hI

/-- **The product of component capabilities is below the pair capability** at a fresh state with
equal component times, for any product policy at the draws that carries the two component
policies. Component 2's goal may be entered by any move.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `[WaitWF D]`: the well-formed laws of waiting times
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `w₁`, `w₂`, `σ₁`, `σ₂`, `g₁`, `g₂`, `χ`: the component data and duration factor
* `timeDom`: the additive domain of component times on which `χ` is multiplicative
* `H`: the component hypotheses
* `hm`: every owner of a draw of component 2 is matched back to itself
* `hP`: the product is well formed
* `σP`: the product state policy
* `hσP`: it is a policy at the product draws
* `hpol₁`, `hpol₂`: the component policies carried into the product
* `a`, `b`: the component states
* `hx`: the states have the same time

The result compares the product of component capabilities with the pair capability under the
product duration weight. -/
theorem parSG_gac_ge_anyEntry
    (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hP : (𝒫).WF)
    (σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K)
    (hσP : σP.IsPolicyAtDraws 𝒫)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    (a : X₁) (b : X₂) (hx : t₁ a = t₂ b) :
    G₁.gac w₁ σ₁ g₁ (fun _ => 0) a * G₂.gac w₂ σ₂ g₂ (fun _ => 0) b ≤
      (𝒫).gac 𝒲 σP (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (a, b, .fresh) := by
  by_cases hg : g₁ a = true ∧ g₂ b = true
  · simp [EventGameForm.gac, hg.1, hg.2]
  · have hI := parSG_prInv_fresh G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H a b hx hg
    have hbelow := parSG_le_gacBelow 𝒫 hP hσP (parSG_pr_unitWeight G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
      w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm) (fun x => g₁ x.1 && g₂ x.2.1) ℐ 𝒱 (fun x hIx =>
        parSG_pr_step_anyEntry G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ σ₁ σ₂ g₁ g₂ χ H hm σP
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
  (ρ₁ : InfoPolicy S₁ K) (ρ₂ : InfoPolicy S₂ K) (g₁ : X₁ → Bool) (g₂ : X₂ → Bool) (χ : K → K)
  {timeDom : K → Prop}

local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
local notation "𝒲" => parSGPrWeight G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ χ

/-- **The product of the capabilities of two closed component policies is below the closed pair
capability**, at a fresh state with equal component times, with component 2's goal entered by any
move.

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
* `hμ`: `μ` and `κ` match the movers of the two signatures
* `hm`: every owner of a draw of component 2 is matched back to itself
* `hP`: the product is well formed
* `hown`: an own mover of component 1 is matched with an own mover of component 2
* `hown₂`: an own mover of component 2 is matched back to an own mover of component 1
* `a`, `b`: the component states
* `hx`: the states have the same time

The result compares the component capabilities with the capability of the product's closed
policy, with off-menu behaviour replaced by the policy's part on the menu. -/
theorem parSG_gac_ge_closeWith_menu_anyEntry
    (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ (G₁.closeWith own₁ π₁ ρ₁)
      (G₂.closeWith own₂ π₂ ρ₂) g₁ g₂ χ)
    (hμ : GameSig.IsMatching S₁ S₂ μ κ)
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
  exact parSG_gac_ge_anyEntry G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ (G₁.closeWith own₁ π₁ ρ₁)
    (G₂.closeWith own₂ π₂ ρ₂) g₁ g₂ χ H hm hP (parSGMenuPart (𝒫) σ') hσP hpol₁ hpol₂ a b hx

/-- **The product of two closed component capabilities is below the raw closed pair capability.**
This is `parSG_gac_ge_closeWith_menu_anyEntry` rewritten by `parSG_gac_congr`, so the policy's
behaviour off the menu does not matter.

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
* `hμ`, `hm`: the mover matching and matched owners of component 2's draws
* `hP`: the product is well formed
* `hown`, `hown₂`: own movers are matched both ways
* `a`, `b`: the component states
* `hx`: the states have the same time

The result is the product inequality for the raw product closed policy. -/
theorem parSG_gac_ge_closeWith_anyEntry
    (H : parSGPrHyps (timeDom := timeDom) G₁ G₂ t₁ τ₁ t₂ τ₂ w₁ w₂ (G₁.closeWith own₁ π₁ ρ₁)
      (G₂.closeWith own₂ π₂ ρ₂) g₁ g₂ χ)
    (hμ : GameSig.IsMatching S₁ S₂ μ κ)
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
  exact parSG_gac_ge_closeWith_menu_anyEntry G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ w₁ w₂ own₁ own₂ π₁ π₂ ρ₁
    ρ₂ g₁
    g₂ χ H hμ hm hP hown hown₂ a b hx

end Closed

end SafeAgents
