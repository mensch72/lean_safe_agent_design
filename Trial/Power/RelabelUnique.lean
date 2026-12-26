import Trial.Power.RelabelModels

/-!
# Trial: a model has exactly one relabelled model along given bijections (plan task 3.3)

Relabelling is stated as a relation, not as an operation (`Trial/Power/RelabelModels.lean`).
Nothing is lost by this: along given bijections every world model, every record of the humans
and every profile is related to exactly one other
(`WorldModel.existsUnique_relabelled`, `HumanModel.existsUnique_relabelled`,
`Profile.existsUnique_relabelled`).  So a candidate axiom of relabelling
(`AxiomRelabelC` and those above it) speaks about every model and every renaming of it.
Nothing here is a new definition.
-/

namespace SafeAgents

variable {S S' : GameSig} {Γ Γ' A A' X X' K D : Type}

/-- **a profile has exactly one relabelled profile** along a relabelling of the signature.

* `S`, `S'`, `K`: the two signatures and the scalars
* `ρ`: the relabelling
* `π`: the profile

The result is the unique existence of a profile that is `π` relabelled. -/
theorem Profile.existsUnique_relabelled (ρ : S.Relabelling S') (π : Profile S K) :
    ∃! π' : Profile S' K, π.RelabelledAlong ρ π' := by
  refine ⟨fun e b => (π (ρ.E.symm e) (ρ.B.symm b)).map ρ.A, fun e b => ?_, fun π' h => ?_⟩
  · show (π (ρ.E.symm (ρ.E e)) (ρ.B.symm (ρ.B b))).map ρ.A = _
    rw [ρ.E.symm_apply_apply, ρ.B.symm_apply_apply]
  · funext e b
    have h1 := h (ρ.E.symm e) (ρ.B.symm b)
    rwa [ρ.E.apply_symm_apply, ρ.B.apply_symm_apply] at h1

/-- a joint policy has exactly one relabelled joint policy

* `S`, `S'`, `K`: the two signatures and the scalars
* `ρ`: the relabelling
* `τ`: the joint policy

The result is the unique existence of a joint policy that is `τ` relabelled. -/
theorem InfoPolicy.existsUnique_relabelled (ρ : S.Relabelling S') (τ : InfoPolicy S K) :
    ∃! τ' : InfoPolicy S' K, InfoPolicy.RelabelledAlong ρ τ τ' := by
  refine ⟨fun e t' => (τ (ρ.E.symm e) fun i => (t' (ρ.M i)).map ρ.B.symm).map ρ.A,
    fun e t t' ht => ?_, fun τ' h => ?_⟩
  · show (τ (ρ.E.symm (ρ.E e)) fun i => (t' (ρ.M i)).map ρ.B.symm).map ρ.A = _
    have h1 : (fun i => (t' (ρ.M i)).map ρ.B.symm) = t := funext fun i => by
      rw [ht i, Option.map_map]
      cases t i <;> simp
    rw [h1, ρ.E.symm_apply_apply]
  · funext e t'
    have h1 := h (ρ.E.symm e) (fun i => (t' (ρ.M i)).map ρ.B.symm) t' fun i => by
      rw [Option.map_map]
      cases t' (ρ.M i) <;> simp
    rwa [ρ.E.apply_symm_apply] at h1

/-- reading a meaning through a bijection and back

* `X`, `X'`: the states, the states of the second model (implicit)
* `f`: the bijection of the states
* `m`: a meaning of the goals -/
private theorem comap_symm_comap (f : X ≃ X') (m : Meaning X) : (m.comap f.symm).comap f = m := by
  cases m with
  | reach t => simp [Meaning.comap]
  | waypoints cells => simp [Meaning.comap, Function.comp_def]

/-- reading a meaning through a bijection and back, the other way

* `X`, `X'`: the states, the states of the second model (implicit)
* `f`: the bijection of the states
* `m`: a meaning of the goals -/
private theorem comap_comap_symm (f : X ≃ X') (m : Meaning X') :
    (m.comap f).comap f.symm = m := by
  cases m with
  | reach t => simp [Meaning.comap]
  | waypoints cells => simp [Meaning.comap, Function.comp_def]

/-- a goal set has exactly one relabelled goal set

* `Γ`, `Γ'`, `A`, `A'`, `X`, `X'`, `K`: the goal labels, the aims, the states and the scalars
* `γ`, `α`, `f`: the bijections of the goal labels, the aims and the states
* `𝒢`: the goal set

The result is the unique existence of a goal set that is `𝒢` relabelled. -/
theorem GoalSet.existsUnique_relabelled (γ : Γ ≃ Γ') (α : A ≃ A') (f : X ≃ X')
    (𝒢 : GoalSet Γ A X K) : ∃! 𝒢' : GoalSet Γ' A' X' K, 𝒢.RelabelledAlong γ α f 𝒢' := by
  refine ⟨{ carrier := fun g => 𝒢.carrier (γ.symm g)
            meaning := fun g => (𝒢.meaning (γ.symm g)).comap f.symm
            aims := fun g => (𝒢.aims (γ.symm g)).map α
            volume := fun g => 𝒢.volume (γ.symm g) }, ⟨fun g => ?_, fun g => ?_, fun g => ?_,
              fun g => ?_⟩, fun 𝒢' h => ?_⟩
  · show 𝒢.carrier (γ.symm (γ g)) ↔ _
    rw [γ.symm_apply_apply]
  · show _ = ((𝒢.meaning (γ.symm (γ g))).comap f.symm).comap f
    rw [γ.symm_apply_apply, comap_symm_comap]
  · show (𝒢.aims (γ.symm (γ g))).map α = _
    rw [γ.symm_apply_apply]
  · show 𝒢.volume (γ.symm (γ g)) = _
    rw [γ.symm_apply_apply]
  · obtain ⟨⟨c, m, a⟩, v⟩ := 𝒢'
    have e1 : c = fun g => 𝒢.carrier (γ.symm g) := funext fun g => propext (by
      have h1 := h.carrier (γ.symm g)
      rwa [γ.apply_symm_apply] at h1)
    have e2 : m = fun g => (𝒢.meaning (γ.symm g)).comap f.symm := funext fun g => by
      have h1 := h.meaning (γ.symm g)
      rw [γ.apply_symm_apply] at h1
      rw [h1, comap_comap_symm]
    have e3 : a = fun g => (𝒢.aims (γ.symm g)).map α := funext fun g => by
      have h1 := h.aims (γ.symm g)
      rwa [γ.apply_symm_apply] at h1
    have e4 : v = fun g => 𝒢.volume (γ.symm g) := funext fun g => by
      have h1 := h.volume (γ.symm g)
      rwa [γ.apply_symm_apply] at h1
    subst e1 e2 e3 e4
    rfl

/-- **a record of the humans has exactly one relabelled record** along given bijections.

* `S`, `S'`, `Γ`, `Γ'`, `A`, `A'`, `X`, `X'`, `K`: the signatures, the goal labels, the aims, the
  states and the scalars
* `ρ`, `γ`, `α`, `f`: the relabelling of the signatures and the bijections of the goal labels,
  the aims and the states
* `H`: the record

The result is the unique existence of a record that is `H` relabelled. -/
theorem HumanModel.existsUnique_relabelled (ρ : S.Relabelling S') (γ : Γ ≃ Γ') (α : A ≃ A')
    (f : X ≃ X') (H : HumanModel S (GoalSet Γ A X K) A X K) :
    ∃! H' : HumanModel S' (GoalSet Γ' A' X' K) A' X' K, H.RelabelledAlong ρ γ α f H' := by
  choose 𝒢 h𝒢 u𝒢 using fun i => GoalSet.existsUnique_relabelled γ α f (H.goals i)
  choose τ hτ uτ using fun i a => InfoPolicy.existsUnique_relabelled ρ (H.cond i a)
  obtain ⟨τ₀, hτ₀, uτ₀⟩ := InfoPolicy.existsUnique_relabelled ρ H.joint
  refine ⟨{ own := fun i => H.own (ρ.M.symm i)
            relevant := fun x => (H.relevant (f.symm x)).map ρ.M
            goals := fun i => 𝒢 (ρ.M.symm i)
            cond := fun i a => τ (ρ.M.symm i) (α.symm a)
            joint := τ₀
            weight := fun i => H.weight (ρ.M.symm i) }, ⟨fun i => ?_, fun x => ?_, fun i => ?_,
              fun i a => ?_, hτ₀, fun i => ?_⟩, fun H' h => ?_⟩
  · show H.own (ρ.M.symm (ρ.M i)) = _
    rw [ρ.M.symm_apply_apply]
  · show (H.relevant (f.symm (f x))).map ρ.M = _
    rw [f.symm_apply_apply]
  · show (H.goals i).RelabelledAlong γ α f (𝒢 (ρ.M.symm (ρ.M i)))
    rw [ρ.M.symm_apply_apply]
    exact h𝒢 i
  · show InfoPolicy.RelabelledAlong ρ (H.cond i a) (τ (ρ.M.symm (ρ.M i)) (α.symm (α a)))
    rw [ρ.M.symm_apply_apply, α.symm_apply_apply]
    exact hτ i a
  · show H.weight (ρ.M.symm (ρ.M i)) = _
    rw [ρ.M.symm_apply_apply]
  · obtain ⟨own, rel, goals, cond, joint, wt⟩ := H'
    have e1 : own = fun i => H.own (ρ.M.symm i) := funext fun i => by
      have h1 := h.own (ρ.M.symm i)
      rwa [ρ.M.apply_symm_apply] at h1
    have e2 : rel = fun x => (H.relevant (f.symm x)).map ρ.M := funext fun x => by
      have h1 := h.relevant (f.symm x)
      rwa [f.apply_symm_apply] at h1
    have e3 : goals = fun i => 𝒢 (ρ.M.symm i) := funext fun i => u𝒢 _ _ (by
      have h1 := h.goals (ρ.M.symm i)
      rwa [ρ.M.apply_symm_apply] at h1)
    have e4 : cond = fun i a => τ (ρ.M.symm i) (α.symm a) :=
      funext fun i => funext fun a => uτ _ _ _ (by
        have h1 := h.cond (ρ.M.symm i) (α.symm a)
        rwa [ρ.M.apply_symm_apply, α.apply_symm_apply] at h1)
    have e5 : joint = τ₀ := uτ₀ _ h.joint
    have e6 : wt = fun i => H.weight (ρ.M.symm i) := funext fun i => by
      have h1 := h.weight (ρ.M.symm i)
      rwa [ρ.M.apply_symm_apply] at h1
    subst e1 e2 e3 e4 e5 e6
    rfl

/-- **a world model has exactly one relabelled world model** along given bijections.

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `ρ`, `f`: the relabelling of the signatures and the bijection of the states
* `W`: the world model

The result is the unique existence of a world model that is `W` relabelled. -/
theorem WorldModel.existsUnique_relabelled (ρ : S.Relabelling S') (f : X ≃ X')
    (W : WorldModel S X K D) : ∃! W' : WorldModel S' X' K D, W.RelabelledAlong ρ f W' := by
  have hm : ∀ m : Move S X, (m.map ρ.E ρ.A f).map ρ.E.symm ρ.A.symm f.symm = m := fun m => by
    cases m
    simp [Move.map]
  have hm' : ∀ m : Move S' X', (m.map ρ.E.symm ρ.A.symm f.symm).map ρ.E ρ.A f = m := fun m => by
    cases m
    simp [Move.map]
  refine ⟨{ info := fun i x => ρ.B (W.info (ρ.M.symm i) (f.symm x))
            pre := fun x => (W.pre (f.symm x)).map (Prod.map ρ.E f)
            land := fun e y a => (W.land (ρ.E.symm e) (f.symm y) (ρ.A.symm a)).map f
            hold := fun m => W.hold (m.map ρ.E.symm ρ.A.symm f.symm)
            wp := fun e y => W.wp (ρ.E.symm e) (f.symm y)
            rank := fun x => W.rank (f.symm x)
            importance := W.importance.map f },
    ⟨⟨fun i x => ?_, fun x => ?_, fun e y a => ?_, fun m => ?_, fun e y => ?_, fun x => ?_⟩, rfl⟩,
    fun W' h => ?_⟩
  · show ρ.B (W.info (ρ.M.symm (ρ.M i)) (f.symm (f x))) = _
    rw [ρ.M.symm_apply_apply, f.symm_apply_apply]
  · show (W.pre (f.symm (f x))).map (Prod.map ρ.E f) = _
    rw [f.symm_apply_apply]
  · show (W.land (ρ.E.symm (ρ.E e)) (f.symm (f y)) (ρ.A.symm (ρ.A a))).map f = _
    rw [ρ.E.symm_apply_apply, f.symm_apply_apply, ρ.A.symm_apply_apply]
  · exact congrArg W.hold (hm m)
  · show W.wp (ρ.E.symm (ρ.E e)) (f.symm (f y)) = _
    rw [ρ.E.symm_apply_apply, f.symm_apply_apply]
  · show W.rank (f.symm (f x)) = _
    rw [f.symm_apply_apply]
  · obtain ⟨⟨info, pre, land, hold, wp, rank⟩, imp⟩ := W'
    have e1 : info = fun i x => ρ.B (W.info (ρ.M.symm i) (f.symm x)) :=
      funext fun i => funext fun x => by
        have h1 := h.form.info (ρ.M.symm i) (f.symm x)
        rwa [ρ.M.apply_symm_apply, f.apply_symm_apply] at h1
    have e2 : pre = fun x => (W.pre (f.symm x)).map (Prod.map ρ.E f) := funext fun x => by
      have h1 := h.form.pre (f.symm x)
      rwa [f.apply_symm_apply] at h1
    have e3 : land = fun e y a => (W.land (ρ.E.symm e) (f.symm y) (ρ.A.symm a)).map f :=
      funext fun e => funext fun y => funext fun a => by
        have h1 := h.form.land (ρ.E.symm e) (f.symm y) (ρ.A.symm a)
        rwa [ρ.E.apply_symm_apply, f.apply_symm_apply, ρ.A.apply_symm_apply] at h1
    have e4 : hold = fun m => W.hold (m.map ρ.E.symm ρ.A.symm f.symm) := funext fun m => by
      have h1 := h.form.hold (m.map ρ.E.symm ρ.A.symm f.symm)
      rwa [hm' m] at h1
    have e5 : wp = fun e y => W.wp (ρ.E.symm e) (f.symm y) :=
      funext fun e => funext fun y => by
        have h1 := h.form.wp (ρ.E.symm e) (f.symm y)
        rwa [ρ.E.apply_symm_apply, f.apply_symm_apply] at h1
    have e6 : rank = fun x => W.rank (f.symm x) := funext fun x => by
      have h1 := h.form.rank (f.symm x)
      rwa [f.apply_symm_apply] at h1
    have e7 : imp = W.importance.map f := h.importance
    subst e1 e2 e3 e4 e5 e6 e7
    rfl

end SafeAgents
