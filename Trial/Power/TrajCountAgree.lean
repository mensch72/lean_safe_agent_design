import Trial.Power.TrajCount

/-!
# Trial: The weighted count of trajectories is the sum over the goals, for a natural exponent

The weighted trajectory count `HumanModel.trajCount` (`Trial/Power/TrajCount.lean`) at a state
`x` is the integral, over the trajectory goal set at the finest resolution
(`GoalSet.trajectory W (fun s y => decide (y = s)) p₀`: the goals are the lists of states of
positive importance), of the contributions of the goals, with the boundary values 0.

* `HumanModel.cap_trajectory`: the capability of a trajectory goal, read from the record, is
  the sequence capability of its legs (Assumption T: leg by leg).
* `HumanModel.trajContribution_eq_pathWeight`: the contribution of a trajectory goal is the
  product of the step weights of the count kernel along it.
* `HumanModel.trajCount_hasIntegral_of`: the agreement theorem for a contribution function `κ`
  that is 1 at `(1, 1)`, 0 at the capability 0, and multiplicative on the volumes and
  capabilities that occur (the predicates `P` and `Q`).
* `HumanModel.trajCount_hasIntegral`: the agreement theorem for `μ · (C/μ)^ζ` with a natural
  exponent `ζ ≥ 1`, over every field with a linear order (no law of the model beyond the rank
  law and policies on the menus is used).
* `HumanModel.trajCount_hasIntegral_unweighted`: with volume 1 the count is `∑_g C(g)^ζ`.

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definitions they name are for review.

The trial imports `Trial.Power.TrajCount`.
-/

namespace SafeAgents

variable {S : GameSig} {X K : Type}

/-- **The capability of a trajectory goal at the finest resolution**, read from the record, is
the sequence capability of its legs: leg `j` under the closed policy in which `h` aims at the
`j`-th state, with the cell of that one state (Assumption T).

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, with the order of the trajectory goal set
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose goal labels are lists of states and whose aims are states
* `W`: the world model
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `p₀`: the reference mass
* `hH`: the goal set of `h` is the trajectory goal set at the finest resolution
* `cont`: the boundary values
* `l`: the goal
* `x`: the state

The result is
`H.cap W.toEventGameForm w π h cont l x = seqCap w (H.trajLegs W.toEventGameForm π h l) cont x`
for the event game form of `W`. -/
theorem HumanModel.cap_trajectory [Field K] [LinearOrder K] [DecidableEq X]
    (H : HumanModel S (GoalSet (List X) X X K) X X K) (W : WorldModel S X K)
    (w : Move S X → K) (π : Profile S K) (h : S.M) (p₀ : K)
    (hH : H.goals h = GoalSet.trajectory W (fun s y => decide (y = s)) p₀)
    (cont : X → ℕ → K) (l : List X) (x : X) :
    H.cap W.toEventGameForm w π h cont l x
      = W.toEventGameForm.seqCap w (H.trajLegs W.toEventGameForm π h l) cont x := by
  unfold HumanModel.cap
  rw [hH]
  rfl

/-- **The contribution of a trajectory goal is the product of the step weights**: for a goal
`l = [x₁, …, xₙ]` of states of positive importance and a start `x`,
`κ(vol(l), C(l)(x)) = K_h(x, x₁) · K_h(x₁, x₂) ⋯ K_h(xₙ₋₁, xₙ)`, with the boundary values 0;
moreover the volume satisfies `P` and the capability satisfies `Q`.

* `l`: the goal
* `S`, `F`, `X`, `K`: the signature, the goal families of the record, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, with the order in which positivity is stated
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose aims are the states
* `W`: the world model
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `κ`: the contribution function
* `p₀`: the reference mass
* `hG`: the rank law of `W`
* `hσ`: every aimed policy charges menu actions only
* `P`, `Q`: the predicates on the volumes and on the capabilities (implicit)
* `hP1`, `hPm`, `hPΨ`: `P` holds at 1, at products, and at the volume of every one-state cell
  of positive importance
* `hQ1`, `hQm`, `hQq`: `Q` holds at 1, at products, and at every step capability
* `hκ1`: `κ 1 1 = 1`
* `hκm`: `κ` is multiplicative on the volumes with `P` and the capabilities with `Q`
* the list: the goal `l`
* the hypothesis on the list: every state of `l` has positive importance
* the state: the start `x`

The result is the conjunction of `P (vol l)`, `Q (C(l)(x))` and that equation. -/
theorem HumanModel.trajContribution_eq_pathWeight {F : Type} [Field K] [LinearOrder K]
    [DecidableEq X] (H : HumanModel S F X X K) (W : WorldModel S X K) (w : Move S X → K)
    (π : Profile S K) (h : S.M) (κ : K → K → K) (p₀ : K) (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm)
    {P Q : K → Prop} (hP1 : P 1) (hPm : ∀ a b, P a → P b → P (a * b))
    (hPΨ : ∀ a, 0 < W.importance.weight a → P (W.importance.weight a / p₀))
    (hQ1 : Q 1) (hQm : ∀ a b, Q a → Q b → Q (a * b))
    (hQq : ∀ x a, Q (H.aimStep W.toEventGameForm w π h x a)) (hκ1 : κ 1 1 = 1)
    (hκm : ∀ μ₁ μ₂ c₁ c₂, P μ₁ → P μ₂ → Q c₁ → Q c₂ →
      κ (μ₁ * μ₂) (c₁ * c₂) = κ μ₁ c₁ * κ μ₂ c₂) :
    ∀ l : List X, (∀ a ∈ l, 0 < W.importance.weight a) → ∀ x : X,
      P (l.map fun c => W.importance.weight c / p₀).prod ∧
      Q (W.toEventGameForm.seqCap w (H.trajLegs W.toEventGameForm π h l) (fun _ _ => 0) x) ∧
      κ (l.map fun c => W.importance.weight c / p₀).prod
          (W.toEventGameForm.seqCap w (H.trajLegs W.toEventGameForm π h l) (fun _ _ => 0) x)
        = pathWeight (H.trajStep W w π h κ p₀) x l
  | [], _, x => by
    have h1 : W.toEventGameForm.seqCap w (H.trajLegs W.toEventGameForm π h [])
        (fun _ _ => 0) x = 1 := W.toEventGameForm.seqCap_nil w _ x
    rw [h1]
    exact ⟨hP1, hQ1, hκ1⟩
  | a :: l, hl, x => by
    have ha : 0 < W.importance.weight a := hl a (List.mem_cons.2 (Or.inl rfl))
    have ih := HumanModel.trajContribution_eq_pathWeight H W w π h κ p₀ hG hσ hP1 hPm hPΨ
      hQ1 hQm hQq hκ1 hκm l (fun b hb => hl b (List.mem_cons_of_mem _ hb)) a
    have hrest : ∀ l' ∈ H.trajLegs W.toEventGameForm π h l,
        l'.1.OnMenu W.toEventGameForm := by
      rintro ⟨σ', c'⟩ hp
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.of_mem_zip hp).1
      exact hσ b
    have hcap : W.toEventGameForm.seqCap w (H.trajLegs W.toEventGameForm π h (a :: l))
        (fun _ _ => 0) x
        = H.aimStep W.toEventGameForm w π h x a
          * W.toEventGameForm.seqCap w (H.trajLegs W.toEventGameForm π h l)
            (fun _ _ => 0) a :=
      W.toEventGameForm.seqCap_cons_point hG w (H.aimed W.toEventGameForm π h a) a _ (hσ a)
        hrest x
    have hvol : ((a :: l).map fun c => W.importance.weight c / p₀).prod
        = W.importance.weight a / p₀ * (l.map fun c => W.importance.weight c / p₀).prod := by
      rw [List.map_cons, List.prod_cons]
    rw [hcap, hvol]
    refine ⟨hPm _ _ (hPΨ a ha) ih.1, hQm _ _ (hQq x a) ih.2.1, ?_⟩
    rw [hκm _ _ _ _ (hPΨ a ha) ih.1 (hQq x a) ih.2.1, ih.2.2]
    rfl

/-- **The agreement theorem, for a contribution function `κ`**: the weighted trajectory count
at `x` is the integral over the trajectory goal set at the finest resolution of the
contributions `κ(vol(g), C(g)(x))`, where `C(g)` is the capability of the goal `g` read from
the record with the boundary values 0 (Assumption T: leg by leg).  The count kernel is 0 at the
states of importance 0 by its definition.  `κ` must be 1 at `(1, 1)`, 0 at the capability 0,
and multiplicative on the volumes with `P` and the capabilities with `Q`.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, with the order of the trajectory goal set
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose goal labels are lists of states and whose aims are states
* `W`: the world model
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `κ`: the contribution function
* `p₀`: the reference mass
* `hG`: the rank law of `W`
* `hσ`: every aimed policy charges menu actions only
* `hH`: the goal set of `h` is the trajectory goal set at the finest resolution
* `P`, `Q`: the predicates on the volumes and on the capabilities (implicit)
* `hP1`, `hPm`, `hPΨ`: `P` holds at 1, at products, and at the volume of every one-state cell
  of positive importance
* `hQ1`, `hQm`, `hQq`: `Q` holds at 1, at products, and at every step capability
* `hκ1`: `κ 1 1 = 1`
* `hκ0`: `κ μ 0 = 0` for every `μ`
* `hκm`: `κ` is multiplicative on the volumes with `P` and the capabilities with `Q`
* `x`: the state

The result is `GoalFamily.HasIntegral` of the contributions with the value
`H.trajCount W w π h κ p₀ x`. -/
theorem HumanModel.trajCount_hasIntegral_of [Field K] [LinearOrder K] [DecidableEq X]
    (H : HumanModel S (GoalSet (List X) X X K) X X K) (W : WorldModel S X K)
    (w : Move S X → K) (π : Profile S K) (h : S.M) (κ : K → K → K) (p₀ : K)
    (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm)
    (hH : H.goals h = GoalSet.trajectory W (fun s y => decide (y = s)) p₀)
    {P Q : K → Prop} (hP1 : P 1) (hPm : ∀ a b, P a → P b → P (a * b))
    (hPΨ : ∀ a, 0 < W.importance.weight a → P (W.importance.weight a / p₀))
    (hQ1 : Q 1) (hQm : ∀ a b, Q a → Q b → Q (a * b))
    (hQq : ∀ x a, Q (H.aimStep W.toEventGameForm w π h x a)) (hκ1 : κ 1 1 = 1)
    (hκ0 : ∀ μ, κ μ 0 = 0)
    (hκm : ∀ μ₁ μ₂ c₁ c₂, P μ₁ → P μ₂ → Q c₁ → Q c₂ →
      κ (μ₁ * μ₂) (c₁ * c₂) = κ μ₁ c₁ * κ μ₂ c₂) (x : X) :
    (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).HasIntegral
      (fun l => κ ((GoalSet.trajectory W (fun s y => decide (y = s)) p₀).volume l)
        (H.cap W.toEventGameForm w π h (fun _ _ => 0) l x))
      (H.trajCount W w π h κ p₀ x) := by
  have hstep : ∀ x a, H.trajStep W w π h κ p₀ x a ≠ 0 → W.rank a < W.rank x :=
    H.trajStep_rank_lt W w π h κ p₀ hG hσ hκ0
  have hf : ∀ l : List X, (∀ a ∈ l, 0 < W.importance.weight a) →
      κ ((GoalSet.trajectory W (fun s y => decide (y = s)) p₀).volume l)
          (H.cap W.toEventGameForm w π h (fun _ _ => 0) l x)
        = pathWeight (H.trajStep W w π h κ p₀) x l := by
    intro l hl
    rw [H.cap_trajectory W w π h p₀ hH]
    exact (H.trajContribution_eq_pathWeight W w π h κ p₀ hG hσ hP1 hPm hPΨ hQ1 hQm hQq hκ1
      hκm l hl x).2.2
  refine ⟨listsUpTo W.posStates (W.rank x), listsUpTo_nodup W.posStates_nodup _, ?_, ?_, ?_⟩
  · intro g hg c hc
    exact W.mem_posStates.1 ((mem_listsUpTo.1 hg).2 c hc)
  · intro g hg hne
    have hg' : ∀ a ∈ g, 0 < W.importance.weight a := hg
    have hne' : pathWeight (H.trajStep W w π h κ p₀) x g ≠ 0 := by
      rw [← hf g hg']
      exact hne
    exact mem_listsUpTo.2 ⟨length_le_of_pathWeight_ne_zero hstep g x hne',
      fun a ha => W.mem_posStates.2 (hg' a ha)⟩
  · refine (congrArg List.sum (List.map_congr_left fun g hg => hf g fun a ha =>
      W.mem_posStates.1 ((mem_listsUpTo.1 hg).2 a ha))).trans ?_
    exact (linSolve_one_eq_sum_pathWeight W.rank (H.trajStep W w π h κ p₀) W.posStates
      (fun x a _ => hstep x a) (W.rank x) x le_rfl).symm

/-- **The agreement theorem of the weighted trajectory count** (natural exponent `ζ ≥ 1`): the
count at `x` is the integral, over the trajectory goal set at the finest resolution, of
`μ(g) · (C(g)(x)/μ(g))^ζ = μ(g)^(1−ζ) · C(g)(x)^ζ`, with `μ(g)` the volume of the goal `g` and
`C(g)` its capability read from the record with the boundary values 0 (Assumption T).  The equality
of the two forms needs `μ(g) ≠ 0`; a goal of volume 0 contributes 0 (`goalContribution`).  In a
formula: `V_h(x) = ∑_g μ(g)^(1−ζ) · C_h(g)(x)^ζ`.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, with the order of the trajectory goal set
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose goal labels are lists of states and whose aims are states
* `W`: the world model
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `p₀`: the reference mass
* `ζ`: the exponent
* `hζ`: `1 ≤ ζ`
* `hG`: the rank law of `W`
* `hσ`: every aimed policy charges menu actions only
* `hH`: the goal set of `h` is the trajectory goal set at the finest resolution
* `x`: the state

The result is `GoalFamily.HasIntegral` of the contributions with the value
`H.trajCount W w π h (goalContribution ζ) p₀ x`. -/
theorem HumanModel.trajCount_hasIntegral [Field K] [LinearOrder K] [DecidableEq X]
    (H : HumanModel S (GoalSet (List X) X X K) X X K) (W : WorldModel S X K)
    (w : Move S X → K) (π : Profile S K) (h : S.M) (p₀ : K) (ζ : ℕ) (hζ : 1 ≤ ζ)
    (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm)
    (hH : H.goals h = GoalSet.trajectory W (fun s y => decide (y = s)) p₀) (x : X) :
    (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).HasIntegral
      (fun l => goalContribution ζ
        ((GoalSet.trajectory W (fun s y => decide (y = s)) p₀).volume l)
        (H.cap W.toEventGameForm w π h (fun _ _ => 0) l x))
      (H.trajCount W w π h (goalContribution ζ) p₀ x) :=
  H.trajCount_hasIntegral_of W w π h (goalContribution ζ) p₀ hG hσ hH
    (P := fun _ => True) (Q := fun _ => True) trivial (fun _ _ _ _ => trivial)
    (fun _ _ => trivial) trivial (fun _ _ _ _ => trivial) (fun _ _ => trivial)
    (goalContribution_one_one ζ) (goalContribution_zero hζ)
    (fun μ₁ μ₂ c₁ c₂ _ _ _ _ => goalContribution_mul ζ μ₁ μ₂ c₁ c₂) x

/-- **The special case of volume 1**: if every trajectory goal at the finest resolution has
volume 1 (the goal set is unweighted), the weighted trajectory count at `x` is the integral of
`C(g)(x)^ζ` over the trajectory goals: `V_h(x) = ∑_g C_h(g)(x)^ζ`.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, with the order of the trajectory goal set
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose goal labels are lists of states and whose aims are states
* `W`: the world model
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `p₀`: the reference mass
* `ζ`: the exponent
* `hζ`: `1 ≤ ζ`
* `hG`: the rank law of `W`
* `hσ`: every aimed policy charges menu actions only
* `hH`: the goal set of `h` is the trajectory goal set at the finest resolution
* `hU`: that goal set is unweighted (every goal has volume 1)
* `x`: the state

The result is `GoalFamily.HasIntegral` of `fun l => C(l)(x) ^ ζ` with the value
`H.trajCount W w π h (goalContribution ζ) p₀ x`. -/
theorem HumanModel.trajCount_hasIntegral_unweighted [Field K] [LinearOrder K] [DecidableEq X]
    (H : HumanModel S (GoalSet (List X) X X K) X X K) (W : WorldModel S X K)
    (w : Move S X → K) (π : Profile S K) (h : S.M) (p₀ : K) (ζ : ℕ) (hζ : 1 ≤ ζ)
    (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm)
    (hH : H.goals h = GoalSet.trajectory W (fun s y => decide (y = s)) p₀)
    (hU : (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).Unweighted) (x : X) :
    (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).HasIntegral
      (fun l => H.cap W.toEventGameForm w π h (fun _ _ => 0) l x ^ ζ)
      (H.trajCount W w π h (goalContribution ζ) p₀ x) :=
  (H.trajCount_hasIntegral W w π h p₀ ζ hζ hG hσ hH x).congr fun g hg => by
    show goalContribution ζ _ _ = _
    rw [hU g hg]
    simp [goalContribution]

end SafeAgents
