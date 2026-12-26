import Trial.Power.PolicyModelRoundSwitchValues

/-!
# The change to an adversary on the Round domain (trial; plan task 3.6, ruling 74 (c), "evil")

The switching basis whose alternative is the adversary of the aim (`PolicyModel.adversary`, ruling
69 (b)): after the change the robot takes an action with the least capability of this human for
this goal.  For a model `M` of the Round domain the component of an aim is then the **least** of
the values that the Round domain computes on `RoundModel.withSwitch M p` under
`RoundModel.switchPolicy πr σ`, over the policies `σ` of the states; the least value is attained.

* `RoundModel.switchingValue_adversary_step`: one round of the comparison with a policy `σ`.
* `RoundModel.switchingValue_adversary_isLeast`: the statement for every family of values that
  obeys equation (1) of the paper, over every ordered field.
* `RoundModel.switchingValue_adversary_isLeast_cap`: for the library's capability.
* `RoundModel.switchingValue_adversary_isLeast_paperC`: for the paper's formula, over ℝ.
* `RoundModel.switchingValue_eq_switchEvil`: so the component before the change is the value of
  every object `B` with `RoundGACObject.IsSwitchEvilOf (paperC γh) B p`; there is such an object
  (`RoundGACObject.exists_isSwitchEvilOf`).

The least value is over the policies of the states, as in `RoundGACObject.IsSwitchEvilOf`.  The
humans' discount factor and the two probabilities have to be non-negative.
-/

namespace SafeAgents

open EventGameForm

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

section Exact

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : RoundModel n St Ar Ah Γ K}
  {p γh γr : K} {F : St → (Fin n × Γ → K) → K}
  {path : PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K)}
  {V : RoundState St Ar Ah → (Bool × (Fin n × Γ) → K) × K} {πr σ : St → FinDist K Ar}
  {t : TieRule K (RoundAct Ar Ah)}

/-- **One round of the comparison**: at a state that is not terminal, the component of the switching
basis with the adversary is at most the value of the round under the switching behaviour with any
other alternative `σ`, with the same components after the round; it is equal if `σ` takes only
actions with the least value.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`: equality in `St` can be decided; equality in `Ar` can be decided;
  equality in `Ah` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `hM`: the laws of the model
* `πr`, `hr`: the planned policy, a policy on the robot's menu
* `t`, `ht`: the tie rule of the adversary, with its laws
* `path`, `hp`: the policy model for the path law, with its laws
* `V`, `hV`: the value of the switching basis
* `h`, `g`, `hg`: the human and a listed goal of it
* `σ`, `hσ`: the other alternative, a policy on the robot's menu
* `s`, `hs`, `b`: the state, which is not terminal, and its flag

The result is the pair of the inequality and the equation. -/
theorem RoundModel.switchingValue_adversary_step (hM : M.WF) (hr : IsPolicy M.robotMenu πr)
    (ht : t.IsTie) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F (fun _ => M.robotPlays πr)
      (fun i => PolicyModel.adversary M.toGame t i) path) {h : Fin n} {g : Γ}
    (hg : g ∈ M.goals h) (hσ : IsPolicy M.robotMenu σ) {s : St} (hs : M.terminal s = false)
    (b : Bool) :
    (V (.round s)).1 (b, (h, g)) ≤ (if M.target g s then 1 else
        γh * ((M.withSwitch p).stepLaw (RoundModel.switchPolicy πr σ)
          ((M.withSwitch p).cond h g) (s, b)).expect fun z => (V (.round z.1)).1 (z.2, (h, g))) ∧
      ((∀ ar, (σ s).Charges ar → ∀ ar' ∈ M.robotMenu s,
          (V (.mid s ar [])).1 (true, (h, g)) ≤ (V (.mid s ar' [])).1 (true, (h, g))) →
        (V (.round s)).1 (b, (h, g)) = if M.target g s then 1 else
          γh * ((M.withSwitch p).stepLaw (RoundModel.switchPolicy πr σ)
            ((M.withSwitch p).cond h g) (s, b)).expect fun z => (V (.round z.1)).1 (z.2, (h, g)))
    := by
  have hpl := fun _ : Fin n × Γ => M.robotPlays_isModel hr (V := (Fin n × Γ → K) × K)
  have ha := fun i : Fin n × Γ => PolicyModel.adversary_isModel M.toGame ht i
  have hπ := RoundModel.switchPolicy_isPolicy hr hσ p
  have hne : M.robotMenu s ≠ [] := (hM.form.robotMenu_ok s hs).1
  obtain ⟨q, hq, -, hcap, -⟩ := RoundModel.switchingValue_start hM hpl ha hp hV hs
  -- the value of the round as a mean of the values of the robot's actions
  have hR : (if M.target g s then 1 else
      γh * ((M.withSwitch p).stepLaw (RoundModel.switchPolicy πr σ)
        ((M.withSwitch p).cond h g) (s, b)).expect fun z => (V (.round z.1)).1 (z.2, (h, g)))
      = ((RoundModel.switchPolicy πr σ (s, b)).map RoundAct.r).expect
        fun a => (q a).1 (b, (h, g)) := by
    rw [FinDist.expect_map]
    simp only [hq]
    by_cases hgs : M.target g s = true
    · simp only [hgs, ↓reduceIte]
      rw [FinDist.domQB_expect_const, ((hπ (s, b)).2 hne).2, one_smul]
    · simp only [hgs, ↓reduceIte, Bool.false_eq_true]
      exact RoundModel.switchingValue_stepLaw hM hpl ha hp hV hπ hg hs b
  rw [hR, hcap]
  cases b with
  | false => exact ⟨le_rfl, fun _ => rfl⟩
  | true =>
    have hne' : M.toGame.menuAt .robot (.round s) ≠ [] := fun h =>
      hne (List.map_eq_nil_iff.1 (h : (M.robotMenu s).map RoundAct.r = []))
    have h0 : (switchEval (fun _ : Fin n × Γ => M.robotPlays πr)
        (fun i => PolicyModel.adversary M.toGame t i) (true, (h, g)) .robot (.round s) q)
          = leastRule t ((M.robotMenu s).map RoundAct.r) fun a => (q a).1 (true, (h, g)) := rfl
    have hP : (leastRule t ((M.robotMenu s).map RoundAct.r)
        fun a => (q a).1 (true, (h, g))).IsProb := (leastRule_isRule ht).prob _ _ hne'
    have hS : ((σ s).map (RoundAct.r : Ar → RoundAct Ar Ah)).IsProb := ((hσ s).2 hne).map _
    rw [h0]
    refine ⟨FinDist.expect_le_of_least hP hS (fun a hac c hc => ?_) fun _ _ => le_rfl,
      fun hleast => le_antisymm (FinDist.expect_le_of_least hP hS (fun a hac c hc => ?_)
        fun _ _ => le_rfl) (FinDist.expect_le_of_least hS hP (fun a hac c hc => ?_)
        fun _ _ => le_rfl)⟩
    · obtain ⟨ar, har, rfl⟩ := FinDist.charges_map_iff.1 hc
      exact (leastRule_charges ht hac).2 _ (List.mem_map_of_mem ((hσ s).1 ar har))
    · obtain ⟨ar, har, rfl⟩ := FinDist.charges_map_iff.1 hc
      exact (leastRule_charges ht hac).2 _ (List.mem_map_of_mem ((hσ s).1 ar har))
    · obtain ⟨ar, har, rfl⟩ := FinDist.charges_map_iff.1 hac
      obtain ⟨ar', har', rfl⟩ := List.mem_map.1 (leastRule_charges ht hc).1
      rw [hq, hq]
      split
      · exact le_rfl
      · exact hleast ar har ar' har'

/-- **The change to the adversary of the aim gives the least value over all alternatives**, from
both flags, for every family of values that obeys equation (1) of the paper on the model with the
flag; some policy of the states attains it.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`: equality in `St` can be decided; equality in `Ar` can be decided;
  equality in `Ah` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `hM`, `πr`, `hr`, `t`, `ht`, `path`, `hp`, `V`, `hV`, `h`, `g`, `hg`: as in
  `RoundModel.switchingValue_adversary_step`
* `hp0`, `hp1`, `hγ`: the probability of the change is between 0 and 1, the humans' discount factor
  is not negative
* `val`, `hval`: for each alternative, the values on the model with the flag, with their equation
* `z`: the state and whether the change has happened

The result is that the component at `z` is the least element of the set of the values at `z`. -/
theorem RoundModel.switchingValue_adversary_isLeast (hM : M.WF) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ : 0 ≤ γh) (hr : IsPolicy M.robotMenu πr) (ht : t.IsTie) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F (fun _ => M.robotPlays πr)
      (fun i => PolicyModel.adversary M.toGame t i) path) {h : Fin n} {g : Γ}
    (hg : g ∈ M.goals h) {val : (St → FinDist K Ar) → St × Bool → K}
    (hval : ∀ σ, IsPolicy M.robotMenu σ → ∀ z : St × Bool, val σ z = if M.target g z.1 then 1 else
      if M.terminal z.1 then 0 else γh * ((M.withSwitch p).stepLaw (RoundModel.switchPolicy πr σ)
        ((M.withSwitch p).cond h g) z).expect (val σ)) (z : St × Bool) :
    IsLeast ((fun σ => val σ z) '' {σ | IsPolicy M.robotMenu σ})
      ((V (.round z.1)).1 (z.2, (h, g))) := by
  have hwf := RoundModel.withSwitch_wf hM hp0 hp1
  have hpl := fun _ : Fin n × Γ => M.robotPlays_isModel hr (V := (Fin n × Γ → K) × K)
  have ha := fun i : Fin n × Γ => PolicyModel.adversary_isModel M.toGame ht i
  -- the values at a terminal state
  have hterm : ∀ s, M.terminal s = true → ∀ b, (V (.round s)).1 (b, (h, g))
      = if M.target g s then 1 else 0 := fun s hs b =>
    (RoundModel.switchingValue_terminal hM hpl ha hp hV hs).1 b (h, g)
  constructor
  · -- a policy of the states with the least values attains it
    have hrule := leastRule_isRule (uniformTie_isTie (K := K) (A := Ar))
    let σ : St → FinDist K Ar := fun s =>
      leastRule uniformTie (M.robotMenu s) fun ar => (V (.mid s ar [])).1 (true, (h, g))
    have hσ : IsPolicy M.robotMenu σ := fun s =>
      ⟨fun ar har => hrule.onList _ _ ar har, fun hne => hrule.prob _ _ hne⟩
    refine ⟨σ, hσ, (RoundModel.eq_of_gacStep hwf (RoundModel.switchPolicy_isPolicy hr hσ p)
      (hwf.cond_joint h g hg) ((M.withSwitch p).target g) γh
      (c := fun z => (V (.round z.1)).1 (z.2, (h, g))) (c' := val σ) (fun z => ?_)
      (hval σ hσ) z).symm⟩
    obtain ⟨s, b⟩ := z
    show (V (.round s)).1 (b, (h, g)) = if M.target g s then 1 else if M.terminal s then 0 else _
    cases hs : M.terminal s with
    | true => simpa using hterm s hs b
    | false =>
      exact (RoundModel.switchingValue_adversary_step hM hr ht hp hV hg hσ hs b).2
        fun ar har => (leastRule_charges uniformTie_isTie har).2
  · -- and it is a lower bound, by induction on the rank
    rintro _ ⟨σ, hσ, rfl⟩
    have hπ := RoundModel.switchPolicy_isPolicy hr hσ p
    have key : ∀ k s b, M.rank s < k → (V (.round s)).1 (b, (h, g)) ≤ val σ (s, b) := by
      intro k
      induction k with
      | zero => exact fun s b hs => absurd hs (Nat.not_lt_zero _)
      | succ k ih =>
        intro s b hsk
        rw [hval σ hσ (s, b)]
        show _ ≤ if M.target g s then (1 : K) else if M.terminal s then 0 else _
        cases hs : M.terminal s with
        | true => exact le_of_eq (by simpa using hterm s hs b)
        | false =>
          refine (RoundModel.switchingValue_adversary_step hM hr ht hp hV hg hσ hs b).1.trans ?_
          by_cases hgs : M.target g s = true
          · simp only [hgs, ↓reduceIte, le_refl]
          · simp only [hgs, ↓reduceIte, Bool.false_eq_true]
            have hs' : (M.withSwitch p).terminal (s, b) = false := hs
            refine mul_le_mul_of_nonneg_left (FinDist.domQB_expect_mono _
              (RoundModel.stepLaw_isProb hwf hπ (hwf.cond_joint h g hg) hs').1 _ _
              fun z' hz' => ih z'.1 z'.2 ?_) hγ
            have hlt : M.rank z'.1 < M.rank s :=
              RoundModel.stepLaw_rank_lt hwf hπ (hwf.cond_joint h g hg) hs' hz'
            omega
    exact key _ z.1 z.2 (Nat.lt_succ_self _)

/-- **Level C with the adversary, over every ordered field**: the component of the switching basis
is the least capability in the model with the flag, over the alternatives that are policies of the
states.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`: equality in `St` can be decided; equality in `Ar` can be decided;
  equality in `Ah` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `hM`, `hp0`, `hp1`, `hγ`, `πr`, `hr`, `t`, `ht`, `path`, `hp`, `V`, `hV`, `h`, `g`, `hg`, `z`:
  as in `RoundModel.switchingValue_adversary_isLeast`
* `δ`, `hδ`, `hδ1`: the weight of a law of waiting time: 1 for no wait, `γh` for a round
* `πh`: the humans' part of the profile, which is not read

The result is that statement, with `HumanModel.cap` of the model `M.withSwitch p`. -/
theorem RoundModel.switchingValue_adversary_isLeast_cap (hM : M.WF) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ : 0 ≤ γh) (hr : IsPolicy M.robotMenu πr) (ht : t.IsTie) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F (fun _ => M.robotPlays πr)
      (fun i => PolicyModel.adversary M.toGame t i) path) (δ : WaitLaw K → K)
    (hδ : δ WaitLaw.none = 1) (hδ1 : δ (WaitLaw.fixed 1) = γh)
    (πh : Fin n → St × Bool → FinDist K Ah) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h)
    (z : St × Bool) :
    IsLeast ((fun σ => (M.withSwitch p).toHumanModel.cap (M.withSwitch p).toWorld.toEventGameForm
        ((M.withSwitch p).toWorld.weight δ)
        ((M.withSwitch p).toRoundForm.toProfile (RoundModel.switchPolicy πr σ) πh)
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round z))
          '' {σ | IsPolicy M.robotMenu σ})
      ((V (.round z.1)).1 (z.2, (h, g))) := by
  subst hδ1
  exact RoundModel.switchingValue_adversary_isLeast hM hp0 hp1 hγ hr ht hp hV hg
    (val := fun σ z => (M.withSwitch p).toHumanModel.cap (M.withSwitch p).toWorld.toEventGameForm
      ((M.withSwitch p).toWorld.weight δ)
      ((M.withSwitch p).toRoundForm.toProfile (RoundModel.switchPolicy πr σ) πh)
      (RoundMover.human h) (fun _ _ => 0) g (RoundState.round z))
    (fun σ hσ => RoundModel.embedded_cap_step _ (RoundModel.withSwitch_wf hM hp0 hp1) δ hδ
      (RoundModel.switchPolicy_isPolicy hr hσ p) πh hg) z

end Exact

/-! ### The paper's capability -/

variable {M : RoundModel n St Ar Ah Γ ℝ} {p γh γr : ℝ} {F : St → (Fin n × Γ → ℝ) → ℝ}
  {path : PolicyModel M.sig (RoundState St Ar Ah) ℝ ((Fin n × Γ → ℝ) × ℝ)}
  {V : RoundState St Ar Ah → (Bool × (Fin n × Γ) → ℝ) × ℝ} {πr : St → FinDist ℝ Ar}
  {t : TieRule ℝ (RoundAct Ar Ah)}

/-- **Level C with the adversary, for the paper's formula**: the component of the switching basis is
the least of the paper's capabilities on the model with the flag, over the alternatives that are
policies of the states.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`, over ℝ
* `hM`, `hp0`, `hp1`, `hγ`, `πr`, `hr`, `t`, `ht`, `path`, `hp`, `V`, `hV`, `h`, `g`, `hg`, `z`:
  as in `RoundModel.switchingValue_adversary_isLeast`

The result is that statement, with `paperC γh` on `M.withSwitch p`. -/
theorem RoundModel.switchingValue_adversary_isLeast_paperC (hM : M.WF) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ : 0 ≤ γh) (hr : IsPolicy M.robotMenu πr) (ht : t.IsTie) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F (fun _ => M.robotPlays πr)
      (fun i => PolicyModel.adversary M.toGame t i) path) {h : Fin n} {g : Γ}
    (hg : g ∈ M.goals h) (z : St × Bool) :
    IsLeast ((fun σ => (paperC γh).val (M.withSwitch p) (RoundModel.switchPolicy πr σ) h g z)
      '' {σ | IsPolicy M.robotMenu σ}) ((V (.round z.1)).1 (z.2, (h, g))) :=
  RoundModel.switchingValue_adversary_isLeast hM hp0 hp1 hγ hr ht hp hV hg
    (val := fun σ => (paperC γh).val (M.withSwitch p) (RoundModel.switchPolicy πr σ) h g)
    (fun _ hσ => RoundModel.paperC_eq (RoundModel.withSwitch_wf hM hp0 hp1)
      (RoundModel.switchPolicy_isPolicy hr hσ p) γh hg) z

/-- Every object of capability has a switching form to an adversary.

* `C`: the object of capability, over the real numbers
* `p`: the probability of the change per round

The result: some object `B` has `C.IsSwitchEvilOf B p`; the infimum over the alternatives is one. -/
theorem RoundGACObject.exists_isSwitchEvilOf (C : RoundGACObject ℝ) (p : ℝ) :
    ∃ B, C.IsSwitchEvilOf B p :=
  ⟨⟨fun {_ _ _ _ _} M πr h g s => sInf ((fun σ => C.val (M.withSwitch p)
    (RoundModel.switchPolicy πr σ) h g (s, false)) '' {σ | IsPolicy M.robotMenu σ})⟩,
    fun _ _ _ _ _ _ hv => hv.csInf_eq⟩

/-- **The component before the change is the library's switching form to an adversary**: it is the
value of every object `B` that is the switching form "evil" of the paper's capability.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`, over ℝ
* `hM`, `hp0`, `hp1`, `hγ`, `πr`, `hr`, `t`, `ht`, `path`, `hp`, `V`, `hV`, `h`, `g`, `hg`: as in
  `RoundModel.switchingValue_adversary_isLeast`
* `B`, `hB`: the object, with `RoundGACObject.IsSwitchEvilOf (paperC γh) B p`
* `s`: the state

The result is the equation of the two values. -/
theorem RoundModel.switchingValue_eq_switchEvil (hM : M.WF) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ : 0 ≤ γh) (hr : IsPolicy M.robotMenu πr) (ht : t.IsTie) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F (fun _ => M.robotPlays πr)
      (fun i => PolicyModel.adversary M.toGame t i) path) {B : RoundGACObject ℝ}
    (hB : (paperC γh).IsSwitchEvilOf B p) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (s : St) :
    B.val M πr h g s = (V (.round s)).1 (false, (h, g)) :=
  hB M πr h g s _ (RoundModel.switchingValue_adversary_isLeast_paperC hM hp0 hp1 hγ hr ht hp hV hg
    (s, false))

end SafeAgents
