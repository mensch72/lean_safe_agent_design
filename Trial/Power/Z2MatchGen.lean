import Trial.Power.Axioms.FirstIPVerdictZProof
import Trial.Power.Z2MatchProof

/-!
# Trial: On general models, formula (2) fails the composition axioms asked for all pairs

`AxiomI7ZGen` and `AxiomP8ZGen` (`SafeAgents/Power/Axioms/Parallel.lean`) do not ask for a waypoint
move at the end of every play.  So they have the gap of the Tick domain (wave 12, task S3TI):
formula (2) does not meet (I7-Z), and its sum does not meet (P8-Z) (`not_axiomZGen_powIP`).  The
variant of (I7-Z) is `AxiomI7ZGenFaithful`, which formula (2) meets
(`firstTheoremIPZFaithful_nonempty`, `Trial/Power/Axioms/FirstIPVerdictZSat.lean`); that of (P8-Z)
is `AxiomP8ZGenFaithful`, stated here for review (rule 37).
-/

namespace SafeAgents

open Set Z2Gadget

/-- **(P8-Zf), (P8-Z) for relevant humans and faithful pairs**: `AxiomP8ZGen` asked only of two
components that the parallel evolution represents faithfully (`ParFaithful`), with `h` relevant at
`x₁` and `μ h` at `r`, as `AxiomI7ZGenFaithful` for (I7-Z).
In a formula: under these hypotheses, with one counted human,
`P(x₁, r, fresh) = P(x₁) + P(r)`, with the second component decided at once at `r`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: present aggregate power on the general layer (level P), the object the axiom constrains
* `𝒟`: the domain on the general layer on which the axiom is asked

The result is the proposition that `P` meets (P8-Zf) on `𝒟`. -/
def AxiomP8ZGenFaithful {K : Type} [Field K] [LinearOrder K] (P : PPObject K) (𝒟 : GenDomain K) :
    Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
    (W₁ : WorldModel S₁ X₁ K) (H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K)
    (π₁ : Profile S₁ K)
    (W₂ : WorldModel S₂ X₂ K) (H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K)
    (π₂ : Profile S₂ K)
    (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (h : S₁.M)
    (x₁ : X₁) (r : X₂),
    𝒟 W₁ H₁ π₁ → 𝒟 W₂ H₂ π₂ → H₁.UnitWeights → H₂.UnitWeights →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → ParFaithful W₁ H₁ W₂ H₂ μ →
    W₁.toEventGameForm.TimeInState WaitLaw.fixed t₁ →
    W₂.toEventGameForm.TimeInState WaitLaw.fixed t₂ →
    W₁.toEventGameForm.EventTimes t₁ τ₁ → W₂.toEventGameForm.EventTimes t₂ τ₂ →
    DecidedAtOnceFor W₂ H₂ (μ h) t₂ τ₂ r → t₁ x₁ = t₂ r →
    (∀ p, (W₁.pre x₁).Charges p → t₁ x₁ < τ₁ p.2) →
    h ∈ H₁.relevant x₁ → μ h ∈ H₂.relevant r →
    𝒟 (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) →
    P.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂)
        (fun _ => [h]) (x₁, r, .fresh)
      = P.val W₁ H₁ π₁ (fun _ => [h]) x₁ + P.val W₂ H₂ π₂ (fun _ => [μ h]) r

/-- **(I7-Z) and (P8-Z) on the general layer fail for formula (2)** [proved], with the paper's
capability, on the coverage domain with the laws of the record and exact waits.  In the pair of the
proof the first component has the goals `{hit}`, reached surely after one unit of time, and "every
state"; the second has the goal "every state" and stops inside its event of duration 0, the one
condition of `ParFaithful` that fails (`cutPair_parFaithful_except_ends₂`,
`Trial/Power/Z2MatchGenMore.lean`).  The product stops there too, so its power is 0, as that of the
second component, while that of the first is `λ ld (e^(−ω ζ) + 1) > 0`.

* `ω`: the rate of discount
* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`, `hζ`: they are positive

The result is that the power does not meet (I7-Z) and its sum does not meet (P8-Z). -/
theorem not_axiomZGen_powIP (ω : ℝ) {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ) :
    ¬ AxiomI7ZGen (powIP (selCPaper ω) lam ζ) coverageExactDomain ∧
      ¬ AxiomP8ZGen (sumOfIP (powIP (selCPaper ω) lam ζ)) coverageExactDomain := by
  -- the two components
  let T : Fin 2 → St → Bool := ![fun x => decide (x = St.hit), fun _ => true]
  let σ₁ := sit 1 true T ![1, 0]
  let σ₂ := sit 0 false allT fun _ => 0
  have hp₁ : ∀ g, (![1, 0] : Fin 2 → ℝ) g ∈ Icc (0 : ℝ) 1 := fun g => by fin_cases g <;> simp
  have hp₂ : ∀ _ : Fin 1, (0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  have hA₁ : σ₁.Adm := sit_adm (w := true) (Or.inr rfl) nofun hp₁ (g := 1) fun _ => rfl
  have hA₂ : σ₂.Adm := sit_adm (T := allT) (Or.inl rfl) (fun _ => rfl) hp₂ (g := 0) fun _ => rfl
  have hA : (σ₁.par σ₂ id id).Adm := par_adm false hp₁ hp₂ (g₁ := 1) (fun _ => rfl) (g₂ := 0)
    fun _ => rfl
  -- a component with a goal that contains every state lies in the domain
  have hm : ∀ {n : ℕ} {d : ℤ} (w : Bool) {T : Fin n → St → Bool} {p : Fin n → ℝ}, 0 ≤ d →
      (∀ g, p g ∈ Icc (0 : ℝ) 1) → ∀ g : Fin n, (∀ x, T g x = true) →
      coverageExactDomain (sit d w T p).W (sit d w T p).H (sit d w T p).π := by
    intro n d w T p hd hp g hg
    refine ⟨⟨⟨⟨gameWF hd w, fun _ hq => absurd hq List.not_mem_nil⟩, isPolicy d w T p,
      fun _ => ⟨List.finRange n, List.nodup_finRange n, fun _ => Iff.rfl⟩,
      fun _ g _ => ⟨⟨T g, rfl⟩, rfl⟩, fun x _ _ => ⟨g, T g, List.mem_finRange g, rfl, hg x⟩⟩,
      recordWF d w T hp⟩, fun m _ ps hps q hq => ?_⟩
    change (if w then WaitLaw.fixed (d : ℝ) else WaitLaw.none : WaitLaw ℝ).Charges ps at hps
    cases w
    · simp [show ps = [] from FinDist.Charges.of_pure hps] at hq
    · rw [show ps = [WaitPiece.fixed _] from FinDist.Charges.of_pure hps, List.mem_singleton] at hq
      exact hq ▸ trivial
  have m₁ : coverageExactDomain σ₁.W σ₁.H σ₁.π := hm true (T := T) zero_le_one hp₁ 1 fun _ => rfl
  have m₂ : coverageExactDomain σ₂.W σ₂.H σ₂.π := hm false (T := allT) le_rfl hp₂ 0 fun _ => rfl
  have hμ : GameSig.IsMatching sig sig id id := GameSig.IsMatching.id _
  have m := coverageExactDomain_par (H₁ := σ₁.H) (H₂ := σ₂.H) hμ (fun _ => rfl) (fun _ => rfl)
    hA₁.1.events hA₂.1.events m₁ m₂
  have hr : DecidedAtOnceFor σ₂.W σ₂.H Mv.human (fun x => ((σ₂.t x : ℤ) : ℝ))
      (fun x => ((σ₂.τ x : ℤ) : ℝ)) St.start :=
    ⟨fun g _ => ⟨allT g, rfl, rfl, rfl, fun μ hμ _ => by
      rw [((isMove_iff 0 false μ).1 hμ).2]; cases μ.a <;> rfl, fun _ _ _ _ => rfl⟩, fun _ _ => rfl⟩
  have hpos : ∀ p, (σ₁.W.pre St.start).Charges p →
      ((σ₁.t St.start : ℤ) : ℝ) < ((σ₁.τ p.2 : ℤ) : ℝ) := fun _ _ => Int.cast_lt.2 one_pos
  -- the powers
  set I := powIP (selCPaper ω) lam ζ
  have ha : 0 < Real.exp (-ω) := Real.exp_pos _
  have hv : ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X) (gl : List σ.Γ), σ.Adm → h ∈ σ.humans →
      gl.Nodup → (∀ g, (σ.H.goals h).carrier g ↔ g ∈ gl) → σ.start x = true →
      σ.ipv I h x = lam * Real.logb 2
        (gl.map fun g => (LevelCEndPow.tickDisc (Real.exp (-ω)) σ h g x) ^ ζ).sum := by
    intro σ h x gl hA hh hnd hgl hx
    refine (ipv_powIP_of_list (levelCTimedOf σ).toSemiMarkovSit _ lam ζ hnd hgl x).trans ?_
    refine congrArg (fun l : List ℝ => lam * Real.logb 2 l.sum) (List.map_congr_left fun g hg => ?_)
    rw [tickDisc_eq_capv ha hA ⟨hh, (hgl g).2 hg⟩ hx, Real.log_exp, neg_neg]
    rfl
  have e₁ : σ₁.ipv I Mv.human St.start = lam * Real.logb 2 (Real.exp (-ω) ^ ζ + 1) := by
    have h1 : ∀ g, LevelCEndPow.tickDisc (Real.exp (-ω)) σ₁ Mv.human g St.start =
        (![Real.exp (-ω), 1] : Fin 2 → ℝ) g := fun g =>
      (tickDisc_sit ha 1 hA₁ g).trans (by fin_cases g <;> simp [T])
    rw [hv σ₁ Mv.human St.start _ hA₁ (List.mem_singleton.2 rfl) (List.nodup_finRange 2)
      (fun _ => Iff.rfl) rfl, List.map_congr_left fun g _ => congrArg (· ^ ζ) (h1 g)]
    simp [List.finRange_succ]
  have e₂ : σ₂.ipv I Mv.human St.start = 0 := by
    have h1 : ∀ g, LevelCEndPow.tickDisc (Real.exp (-ω)) σ₂ Mv.human g St.start = 1 := fun g =>
      tickDisc_eq_gac ha hA₂ ⟨List.mem_singleton.2 rfl, List.mem_finRange _⟩ rfl
    rw [hv σ₂ Mv.human St.start _ hA₂ (List.mem_singleton.2 rfl) (List.nodup_finRange 1)
      (fun _ => Iff.rfl) rfl, List.map_congr_left fun g _ => congrArg (· ^ ζ) (h1 g)]
    simp [List.finRange_succ]
  have e : (σ₁.par σ₂ id id).ipv I Mv.human (St.start, St.start, .fresh) = 0 := by
    have h1 : ∀ g, LevelCEndPow.tickDisc (Real.exp (-ω)) (σ₁.par σ₂ id id) Mv.human g
        (St.start, St.start, .fresh) = (![0, 1] : Fin 2 → ℝ) g.1 := fun g =>
      (tickDisc_cut ha hp₁ hp₂ hA g).trans
        (by obtain ⟨g, g'⟩ := g; fin_cases g <;> simp [T, allT])
    refine (hv (σ₁.par σ₂ id id) Mv.human (St.start, St.start, .fresh)
      ((List.finRange 2).product (List.finRange 1)) hA (List.mem_singleton.2 rfl)
      ((List.nodup_finRange 2).product (List.nodup_finRange 1))
      (fun g => ⟨fun _ => List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩,
        fun _ => ⟨List.mem_finRange _, List.mem_finRange _⟩⟩) rfl).trans ?_
    refine (congrArg (fun l : List ℝ => lam * Real.logb 2 l.sum)
      (List.map_congr_left fun g _ => congrArg (· ^ ζ) (h1 g))).trans ?_
    show lam * Real.logb 2 ([(0 : ℝ) ^ ζ, (1 : ℝ) ^ ζ] : List ℝ).sum = 0
    simp [Real.zero_rpow hζ.ne']
  have key : (σ₁.par σ₂ id id).ipv I Mv.human (St.start, St.start, .fresh) ≠
      σ₁.ipv I Mv.human St.start + σ₂.ipv I Mv.human St.start := by
    rw [e, e₁, e₂, add_zero]
    have := Real.rpow_pos_of_pos ha ζ
    exact (mul_pos hlam (Real.logb_pos one_lt_two (by linarith))).ne
  -- the two axioms at the pair
  have s : ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ)
      Γ X ℝ) (π : Profile S ℝ) (h : S.M) (x : X), (sumOfIP I).val W H π (fun _ => [h]) x =
      I.val W H π h x := fun _ _ _ _ _ => List.sum_singleton
  refine ⟨fun h7 => key ?_, fun h8 => key ?_⟩
  · exact h7 σ₁.W σ₁.H σ₁.π σ₂.W σ₂.H σ₂.π id id _ _ _ _ Mv.human St.start St.start m₁ m₂ hμ
      (fun _ _ _ => rfl) hA₁.1.time hA₂.1.time hA₁.1.events hA₂.1.events hr rfl hpos m
  · exact (s _ _ _ _ _).symm.trans ((h8 σ₁.W σ₁.H σ₁.π σ₂.W σ₂.H σ₂.π id id _ _ _ _ Mv.human
      St.start St.start m₁ m₂ hA₁.1.unitWeights hA₂.1.unitWeights hμ (fun _ _ _ => rfl) hA₁.1.time
      hA₂.1.time hA₁.1.events hA₂.1.events hr rfl hpos m).trans
      (congrArg₂ (· + ·) (s _ _ _ _ _) (s _ _ _ _ _)))

end SafeAgents
