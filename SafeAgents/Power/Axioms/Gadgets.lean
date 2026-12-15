import SafeAgents.Models.Domains.Operations

/-!
# Two operations of the corrected forms of the axioms

The corrected forms of the composition and delay axioms (the user's review of 13 December 2026) need
two operations on `RoundModel` that `SafeAgents/Models/Domains/Operations.lean` does not have. They
are defined here, beside the axioms that use them, with their closure lemmas `prodStatic_wf` and
`gadget_wf` (Phase A, step R0 of `notes/phase-a-gac-ip.md`, Section 9).

Moved from `Trial/Power/Axioms/Gadgets.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with
names, statements, proofs and documentation comments unchanged. Specification: plan task 2.1 (e).
-/

namespace SafeAgents

namespace RoundModel

variable {K : Type} {n : ℕ}

/-! ### A static component -/

section Static

variable {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- **a static model**: every state is terminal, so no event ever happens.

* `K`, `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit): the scalars, the number
  of humans, the states, the robot's actions, the humans' actions, the goal labels
* `M`: the model of the Round domain

The result is the proposition that every state of `M` is terminal. -/
def IsStatic {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) : Prop :=
  ∀ s, M.terminal s = true

/-- the number of goals of the human `h` that contain the state `s`: `|{g ∈ 𝒢_h : s ∈ g}|`,
counted in the list `M.goals h` (with repetitions, if any).

* `K`, `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit), as in `IsStatic`
* `M`: the model of the Round domain
* `h`: the human whose goals are counted
* `s`: the state

The result is a natural number. -/
def goalCount {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (h : Fin n) (s : St) : ℕ :=
  ((M.goals h).filter fun g => M.target g s).length

/-- **the product of a model with a static model** (meant for `M₂.IsStatic`): the first
component moves, the second stays at its state; a goal is a pair of goals, attained where the
first part holds at the first state and the second part at the second; the believed behaviour
of the humans and the robot's menus are those of the first component; the weight on the states
is the product of the weights.  Mathematically the product model `M₁ × M₂` on the states
`St₁ × St₂` with the goal labels `Γ₁ × Γ₂`, `(g₁, g₂)` attained at `(s₁, s₂)` when `g₁` is at `s₁`
and `g₂` at `s₂`.

* `K`, `n`: the scalars and the number of humans, common to both models (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: the states, actions of the robot and of the humans, and goal labels
  of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the same of the second model (implicit); only `St₂` and `Γ₂` are read
* `[Mul K]`: the product of weights, for the weight on the pairs of states
* `M₁`: the first component, which moves
* `M₂`: the second component, which stays at its state (meant to be static)

The result is a model of the Round domain on the pairs of states. -/
def prodStatic [Mul K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) :
    RoundModel n (St₁ × St₂) Ar₁ Ah₁ (Γ₁ × Γ₂) K where
  terminal := fun s => M₁.terminal s.1
  robotMenu := fun s => M₁.robotMenu s.1
  humanMenu := fun h s => M₁.humanMenu h s.1
  trans := fun s a as => (M₁.trans s.1 a as).map fun s' => (s', s.2)
  rank := fun s => M₁.rank s.1
  goals := fun h => (M₁.goals h).product (M₂.goals h)
  target := fun g s => M₁.target g.1 s.1 && M₂.target g.2 s.2
  cond := fun h g s => M₁.cond h g.1 s.1
  joint := fun s => M₁.joint s.1
  weight := M₁.weight.prod M₂.weight

/-- the robot's policy on the product with a static model: that of the first component, read at
the first state of the pair.

* `K`: the scalars (implicit)
* `St₁`, `Ar₁`: the states and the robot's actions of the first component (implicit)
* `St₂`: the states of the second component (implicit)
* `π₁`: the robot's policy on the first component

The result is a policy on the pairs of states, `(s₁, s₂) ↦ π₁ s₁`. -/
def staticPolicy {St₂ : Type} (π₁ : St₁ → FinDist K Ar₁) : St₁ × St₂ → FinDist K Ar₁ :=
  fun s => π₁ s.1

/-- **the product with a static model does not lead out of the Round domain**: the laws of the
form and the believed behaviours are those of the first component, the goal lists are products of
lists without repetitions, and a pair of goals that contain the two states covers the pair.  The
second component need not be static.

* `K`, `n`: the scalars and the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the parameters of the two models
  (implicit), as in `prodStatic`
* `[Semiring K]`, `[PartialOrder K]`: the operations and order of the weights that `WF` reads
* `M₁`, `M₂`: the two components
* `h₁`, `h₂`: `M₁` and `M₂` satisfy the laws of the Round domain (`WF`)

The result is that `M₁.prodStatic M₂` satisfies the laws of the Round domain. -/
theorem prodStatic_wf [Semiring K] [PartialOrder K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (h₁ : M₁.WF) (h₂ : M₂.WF) : (M₁.prodStatic M₂).WF := by
  refine ⟨⟨fun s hs => h₁.form.robotMenu_ok s.1 hs, fun s hs => h₁.form.humanMenu_ok s.1 hs,
    fun s hs ar har as has => (h₁.form.trans_prob s.1 hs ar har as has).map _,
    fun s hs ar har as has s' hs' => ?_⟩, fun h => (h₁.goals_nodup h).product (h₂.goals_nodup h),
    fun h g hg => ?_, fun s hs => h₁.joint_joint s.1 hs, fun h s => ?_⟩
  · obtain ⟨s'', hs'', rfl⟩ := FinDist.charges_map_iff.1 hs'
    exact h₁.form.rank_lt s.1 hs ar har as has s'' hs''
  · exact fun s hs => h₁.cond_joint h g.1 (List.mem_product.1 hg).1 s.1 hs
  · obtain ⟨g₁, hg₁, ht₁⟩ := h₁.coverage h s.1
    obtain ⟨g₂, hg₂, ht₂⟩ := h₂.coverage h s.2
    exact ⟨(g₁, g₂), List.pair_mem_product.2 ⟨hg₁, hg₂⟩, by simp [prodStatic, ht₁, ht₂]⟩

end Static

/-! ### A delay gadget -/

section Gadget

variable {St Ar Ah Γ : Type}

/-- **a delay gadget before the state `s₀`**, with placement E: the new state `inr 0` moves to
`s₀` with probability `p`, to the new state `inr 1` with probability `q` and to the new terminal
state `inr 2` with probability `1 − p − q`; from `inr 1` it moves to `s₀` for sure.  `ar` and
`ah` are the single actions at the new states, and every joint law there is the point mass on
the joint action in which each human plays `ah`.  Every human has three new goals `inr i`, each
attained at the new state `inr i` only; the believed behaviour under a new goal at an old state
is that under no goal.  The new states get the weight 1, as in `RoundModel.delay`.

* `K`, `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit), as in `IsStatic`
* `[Ring K]`: the operations of the weights; `1 − p − q` needs a subtraction
* `M`: the model to which the gadget is added
* `s₀`: the old state before which the gadget delays
* `p`: the probability of moving from `inr 0` to `s₀` at once
* `q`: the probability of moving from `inr 0` to `inr 1`, which moves to `s₀` one step later
* `ar`: the robot's single action at the new states
* `ah`: each human's single action at the new states

The result is a model on the states `St ⊕ Fin 3` with the goal labels `Γ ⊕ Fin 3`. -/
def gadget [Ring K] (M : RoundModel n St Ar Ah Γ K) (s₀ : St) (p q : K) (ar : Ar) (ah : Ah) :
    RoundModel n (St ⊕ Fin 3) Ar Ah (Γ ⊕ Fin 3) K where
  terminal := fun
    | .inl s => M.terminal s
    | .inr i => decide (i = 2)
  robotMenu := fun
    | .inl s => M.robotMenu s
    | .inr _ => [ar]
  humanMenu := fun h => fun
    | .inl s => M.humanMenu h s
    | .inr _ => [ah]
  trans := fun x a as =>
    match x with
    | .inl s => (M.trans s a as).map .inl
    | .inr i =>
      if i = 0 then ⟨[(.inl s₀, p), (.inr 1, q), (.inr 2, 1 - p - q)]⟩
      else if i = 1 then FinDist.pure (.inl s₀)
      else FinDist.pure (.inr 2)
  rank := fun
    | .inl s => M.rank s
    | .inr i => if i = 0 then M.rank s₀ + 2 else if i = 1 then M.rank s₀ + 1 else 0
  goals := fun h => (M.goals h).map .inl ++ [.inr 0, .inr 1, .inr 2]
  target := fun g x =>
    match g, x with
    | .inl g, .inl s => M.target g s
    | .inr i, .inr j => decide (i = j)
    | _, _ => false
  cond := fun h g x =>
    match g, x with
    | .inl g, .inl s => M.cond h g s
    | .inr _, .inl s => M.joint s
    | _, .inr _ => FinDist.pure (List.replicate n ah)
  joint := fun
    | .inl s => M.joint s
    | .inr _ => FinDist.pure (List.replicate n ah)
  weight := ⟨[(.inr 0, 1), (.inr 1, 1), (.inr 2, 1)] ++ (M.weight.map Sum.inl).entries⟩

/-- the robot's policy on the model with a gadget: `πr` at the old states, the point mass on
`ar` at the new ones.

* `K`: the scalars (implicit)
* `St`, `Ar`: the states and the robot's actions of the old model (implicit)
* `[One K]`: the weight 1 of the point mass
* `πr`: the robot's policy on the old model
* `ar`: the robot's single action at the new states

The result is a policy on the states `St ⊕ Fin 3`. -/
def gadgetPolicy [One K] (πr : St → FinDist K Ar) (ar : Ar) : St ⊕ Fin 3 → FinDist K Ar
  | .inl s => πr s
  | .inr _ => FinDist.pure ar

/-- the joint action in which every human plays `ah` is a joint action at a state whose human
menus are `[ah]`.

* `K`, `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit), as in `IsStatic`
* `M`: the model
* `s`: the state
* `ah`: the action
* `hm`: every human's menu at `s` is `[ah]`

The result is that `List.replicate n ah` is a joint action at `s` (`JointAction`). -/
theorem jointAction_replicate (M : RoundModel n St Ar Ah Γ K) (s : St) (ah : Ah)
    (hm : ∀ h, M.humanMenu h s = [ah]) : M.toRoundForm.JointAction s (List.replicate n ah) := by
  refine ⟨List.length_replicate, by simp, fun h a ha => ?_⟩
  rw [hm h]
  rw [List.getElem?_replicate] at ha
  split_ifs at ha
  · cases ha; exact List.mem_singleton.2 rfl

/-- **the delay gadget does not lead out of the Round domain** if its probabilities are those of
a law: `0 ≤ p`, `0 ≤ q`, `p + q ≤ 1`.  The new states are covered by the new goals.

* `K`, `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit), as in `IsStatic`
* `[Ring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered ring
* `M`: the model
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `s₀`: the state before which the gadget delays
* `p`, `q`: the two probabilities of the gadget
* `hp`, `hq`: `0 ≤ p` and `0 ≤ q`
* `hpq`: `p + q ≤ 1`
* `ar`, `ah`: the single actions of the robot and of each human at the new states

The result is that `M.gadget s₀ p q ar ah` satisfies the laws of the Round domain. -/
theorem gadget_wf [Ring K] [PartialOrder K] [IsOrderedRing K] (M : RoundModel n St Ar Ah Γ K)
    (hM : M.WF) (s₀ : St) {p q : K} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (ar : Ar)
    (ah : Ah) : (M.gadget s₀ p q ar ah).WF := by
  have hj : ∀ (i : Fin 3), (M.gadget s₀ p q ar ah).toRoundForm.JointAction (.inr i)
      (List.replicate n ah) := fun i =>
    (M.gadget s₀ p q ar ah).jointAction_replicate _ ah fun _ => rfl
  have hpure : ∀ (i : Fin 3) (x : St ⊕ Fin 3), x = .inr i →
      (M.gadget s₀ p q ar ah).terminal x = false →
      (FinDist.pure (List.replicate n ah) : FinDist K (List Ah)).IsProb ∧
        ∀ as, (FinDist.pure (List.replicate n ah) : FinDist K (List Ah)).Charges as →
          (M.gadget s₀ p q ar ah).toRoundForm.JointAction x as := by
    rintro i x rfl -
    exact ⟨FinDist.isProb_pure _, fun as has => (FinDist.Charges.of_pure has) ▸ hj i⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro (s | i) hs
    · exact hM.form.robotMenu_ok s hs
    · exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩
  · rintro (s | i) hs h
    · exact hM.form.humanMenu_ok s hs h
    · exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩
  · rintro (s | i) hs a ha as has
    · exact (hM.form.trans_prob s hs a ha as has).map _
    · fin_cases i
      · refine ⟨fun e he => ?_, ?_⟩
        · simp only [gadget, Fin.zero_eta, Fin.isValue, ↓reduceIte, List.mem_cons,
            List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact hp
          · exact hq
          · show (0 : K) ≤ 1 - p - q
            rw [sub_sub]; exact sub_nonneg.2 hpq
        · simp [gadget, FinDist.mass]
      · exact FinDist.isProb_pure _
      · simp [gadget] at hs
  · rintro (s | i) hs a ha as has x hx
    · obtain ⟨s', hs', rfl⟩ := FinDist.charges_map_iff.1 hx
      exact hM.form.rank_lt s hs a ha as has s' hs'
    · fin_cases i
      · obtain ⟨w, hw, -⟩ := hx
        simp only [gadget, Fin.zero_eta, Fin.isValue, ↓reduceIte, List.mem_cons,
          Prod.mk.injEq, List.not_mem_nil, or_false] at hw
        rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [gadget]
      · have := FinDist.Charges.of_pure hx
        subst this
        simp [gadget]
      · simp [gadget] at hs
  · intro h
    simp only [gadget]
    refine List.nodup_append.2 ⟨(hM.goals_nodup h).map Sum.inl_injective, by simp, ?_⟩
    intro a ha b hb
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> simp
  · intro h g hg
    simp only [gadget, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rintro (s | i) hs
    · rcases hg with ⟨g', hg', rfl⟩ | rfl | rfl | rfl
      · exact hM.cond_joint h g' hg' s hs
      all_goals exact hM.joint_joint s hs
    · rcases hg with ⟨g', -, rfl⟩ | rfl | rfl | rfl <;> exact hpure i _ rfl hs
  · rintro (s | i) hs
    · exact hM.joint_joint s hs
    · exact hpure i _ rfl hs
  · rintro h (s | i)
    · obtain ⟨g, hg, hgs⟩ := hM.coverage h s
      exact ⟨.inl g, by simp [gadget, hg], hgs⟩
    · exact ⟨.inr i, by fin_cases i <;> simp [gadget], by simp [gadget]⟩

end Gadget

end RoundModel

end SafeAgents
