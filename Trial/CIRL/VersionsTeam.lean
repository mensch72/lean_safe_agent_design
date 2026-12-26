import SafeAgents.CIRL.Utility
import SafeAgents.Mind.InferenceOcc
import SafeAgents.Mind.BeliefFactor

/-!
# A best pair of rules, if both read the same reward

In an assistance game the principal's behaviour is given.  Another version lets both choose: a team
(for example the principal and the robot) picks one rule for each member, all other players follow
given rules, and the value is any linear one, as a mean over the starts (so over the hidden label).

* If no member of the team ever meets the same information twice, a best choice of rules exists, it
  needs no lots, and no other choice, with or without lots, is better (`exists_best_rules`).
* Each member's rule is then a best answer to the rules of the others (`best_answers`).

`Trial/CIRL/VersionsTeamEx.lean` shows that the assumption is needed, and that the principal of a
best pair acts otherwise than for a fixed rule of the robot.
-/

namespace SafeAgents.CIRL

open EventGameForm Mind

variable {S : GameSig} {X K D : Type}

/-- The profile with the law at one piece of information replaced.

* `S`, `K`: the signature and the scalars
* `π`: the profile
* `l`: the kind of event and what its owner is shown
* `d`: the new law there

The result is the new profile. -/
def setAt (π : Profile S K) (l : S.Label) (d : FinDist K S.A) : Profile S K :=
  fun e i => if (e, i) = l then d else π e i

/-- To put the law that is there already changes nothing.

* `S`, `K`: the signature and the scalars
* `π`: the profile
* `l`: the kind of event and what its owner is shown

The result is the profile itself. -/
theorem setAt_self (π : Profile S K) (l : S.Label) : setAt π l (π l.1 l.2) = π := by
  funext e i
  by_cases h : (e, i) = l
  · subst h; simp [setAt]
  · simp [setAt, h]

/-- The information `l` is never met from `x` on: no move that may be pending then carries it.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`: the zero of the scalars
* `G`: the model
* `l`: the kind of event and what its owner is shown
* `x`: the state

The result is a statement. -/
def Avoids [Zero K] (G : EventGameForm S X K D) (l : S.Label) (x : X) : Prop :=
  ∀ y, Relation.ReflTransGen G.Succ x y → ∀ p, (G.pre y).Charges p → G.label p.1 p.2 ≠ l

/-- **No member of the team meets the same information twice** in a play from `x` on.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`: the zero of the scalars
* `G`: the model
* `team`: who belongs to the team
* `x`: the state

The result is a statement. -/
def NoLabelTwice [Zero K] (G : EventGameForm S X K D) (team : S.M → Bool) (x : X) : Prop :=
  ∀ m, G.IsMove m → Relation.ReflTransGen G.Succ x m.src → team (S.owner m.e) = true →
    Avoids G (G.labelOf m) m.dst

section Affine

variable [Field K] (G : EventGameForm S X K D) (w : Move S X → K) (cm κ : Move S X → K)
  (cont : X → K)

/-- The value for one profile, one move ahead.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`: the arithmetic of the scalars
* `G`: the model
* `w`, `cm`, `κ`, `cont`: the weight, reward and factor of each move and the value of the ends
* `hG`: the hypothesis that the rank falls
* `π`: the profile
* `hπ`: the hypothesis that it stays on the menus
* `x`: the state

The result is the value of the end plus the mean over the pending moves and the actions. -/
theorem value_step (hG : G.RankLaw) {π : Profile S K} (hπ : π.OnMenu) (x : X) :
    G.linValue w (G.lift π) cm κ cont x = (if G.isTerminal x then cont x else 0)
      + (G.pre x).expect fun p => (π p.1 (G.infoAt p.1 p.2)).expect fun a =>
          (G.land p.1 p.2 a).expect fun x' => w ⟨x, p.1, p.2, a, x'⟩ * (cm ⟨x, p.1, p.2, a, x'⟩
            + κ ⟨x, p.1, p.2, a, x'⟩ * G.linValue w (G.lift π) cm κ cont x') := by
  rw [linValue_eq G hG w (G.lift π) (fun e _ a h => hπ e _ a h), moveLawAt, FinDist.expect_reweight,
    expect_moveLaw_eq]
  rfl

/-- Means agree if the functions agree at every charged point.

* `K`: the scalars
* `[Field K]`: the arithmetic of the scalars
* `α`: the points
* `d`: the law
* `f`, `g`: the functions
* `h`: the hypothesis that they agree there

The result is the equality of the means. -/
theorem expect_congr' {α : Type} (d : FinDist K α) {f g : α → K}
    (h : ∀ a, d.Charges a → f a = g a) : d.expect f = d.expect g :=
  FinDist.expect_congr _ _ _ fun p hp h0 => h p.1 ⟨p.2, hp, h0⟩

/-- **A law at information that is never met does not count.**

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`: the arithmetic of the scalars
* `G`: the model
* `w`, `cm`, `κ`, `cont`: the weight, reward and factor of each move and the value of the ends
* `hG`: the hypothesis that the rank falls
* `π`: the profile
* `hπ`: the hypothesis that it stays on the menus
* `l`: the information
* `d`: another law there
* `hd`: the hypothesis that it stays on the menu
* `x`: the state
* `hx`: the hypothesis that the information is never met from there on

The result is that the value stays the same. -/
theorem value_setAt_avoids (hG : G.RankLaw) {π : Profile S K} (hπ : π.OnMenu) {l : S.Label}
    {d : FinDist K S.A} (hd : (setAt π l d).OnMenu) : ∀ x, Avoids G l x →
    G.linValue w (G.lift (setAt π l d)) cm κ cont x = G.linValue w (G.lift π) cm κ cont x := by
  refine rank_induction G hG _ fun x ih hx => ?_
  rw [value_step G w cm κ cont hG hd, value_step G w cm κ cont hG hπ]
  congr 1
  refine expect_congr' _ fun p hp => ?_
  have hl : ((p.1, G.infoAt p.1 p.2) : S.Label) ≠ l := hx x .refl p hp
  rw [show setAt π l d p.1 (G.infoAt p.1 p.2) = π p.1 (G.infoAt p.1 p.2) by simp [setAt, hl]]
  refine expect_congr' _ fun a ha => expect_congr' _ fun x' hx' => ?_
  have hm : G.IsMove ⟨x, p.1, p.2, a, x'⟩ := ⟨hp, hπ _ _ _ ha, hx'⟩
  rw [ih _ hm rfl fun y hy => hx y (.head ⟨_, hm, rfl, rfl⟩ hy)]

/-- **The value is the mean of the values for each action**, if the information does not come twice.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`: the arithmetic of the scalars
* `G`: the model
* `w`, `cm`, `κ`, `cont`: the weight, reward and factor of each move and the value of the ends
* `hG`: the hypothesis that the rank falls
* `π`: the profile
* `hπ`: the hypothesis that it stays on the menus
* `l`: the information
* `d`: a law there
* `hd`, `hd1`: the hypotheses that it stays on the menu and has mass 1
* `x`: the state
* `hx`: the hypothesis that after a move with this information it never comes again

The result is that the value for the law `d` is the `d`-mean of the values for each action. -/
theorem value_setAt_mean (hG : G.RankLaw) {π : Profile S K} (hπ : π.OnMenu) {l : S.Label}
    {d : FinDist K S.A} (hd : ∀ a, d.Charges a → a ∈ S.menu l.1 l.2) (hd1 : d.mass = 1) :
    ∀ x, (∀ m, G.IsMove m → Relation.ReflTransGen G.Succ x m.src → G.labelOf m = l →
      Avoids G l m.dst) →
    G.linValue w (G.lift (setAt π l d)) cm κ cont x
      = d.expect fun a => G.linValue w (G.lift (setAt π l (FinDist.pure a))) cm κ cont x := by
  have hon : ∀ d' : FinDist K S.A, (∀ a, d'.Charges a → a ∈ S.menu l.1 l.2) →
      (setAt π l d').OnMenu := fun d' h e i a ha => by
    by_cases he : (e, i) = l
    · subst he; exact h a (by simpa [setAt] using ha)
    · exact hπ e i a (by simpa [setAt, he] using ha)
  have hpure : ∀ a, d.Charges a → (setAt π l (FinDist.pure a)).OnMenu := fun a ha =>
    hon _ fun b hb => by rw [FinDist.Charges.of_pure hb]; exact hd a ha
  have hc : ∀ c : K, (d.expect fun _ => c) = c := fun c => by
    have := FD.expect_smul_fun d c fun _ => (1 : K)
    simpa [← FinDist.mass_eq_expect, hd1] using this
  refine rank_induction G hG _ fun x ih hx => ?_
  rw [value_step G w cm κ cont hG (hon d hd), expect_congr' d fun a ha =>
    value_step G w cm κ cont hG (hpure a ha) x, FinDist.expect_add_fun, hc,
    FD.expect_comm d (G.pre x)]
  congr 1
  refine expect_congr' _ fun p hp => ?_
  by_cases hl : ((p.1, G.infoAt p.1 p.2) : S.Label) = l
  · have h1 : ∀ d' : FinDist K S.A, setAt π l d' p.1 (G.infoAt p.1 p.2) = d' := fun d' => by
      simp [setAt, hl]
    simp only [h1, FinDist.expect_pure]
    refine expect_congr' _ fun a ha => expect_congr' _ fun x' hx' => ?_
    have hmem : a ∈ G.menuAt p.1 p.2 := by
      have := hd a ha; rw [← hl] at this; exact this
    have hm : G.IsMove ⟨x, p.1, p.2, a, x'⟩ := ⟨hp, hmem, hx'⟩
    have hav := hx _ hm .refl hl
    rw [value_setAt_avoids G w cm κ cont hG hπ (hon d hd) _ hav,
      value_setAt_avoids G w cm κ cont hG hπ (hpure a ha) _ hav]
  · have h1 : ∀ d' : FinDist K S.A,
        setAt π l d' p.1 (G.infoAt p.1 p.2) = π p.1 (G.infoAt p.1 p.2) := fun d' => by
      simp [setAt, hl]
    simp only [h1]
    rw [FD.expect_comm d]
    refine expect_congr' _ fun a ha => ?_
    rw [FD.expect_comm d]
    refine expect_congr' _ fun x' hx' => ?_
    have hm : G.IsMove ⟨x, p.1, p.2, a, x'⟩ := ⟨hp, hπ _ _ _ ha, hx'⟩
    have := FD.expect_smul_fun d (w ⟨x, p.1, p.2, a, x'⟩)
      fun b => cm ⟨x, p.1, p.2, a, x'⟩ + κ ⟨x, p.1, p.2, a, x'⟩
        * G.linValue w (G.lift (setAt π l (FinDist.pure b))) cm κ cont x'
    simp only [smul_eq_mul] at this
    rw [this, FinDist.expect_add_fun, hc]
    have h2 := FD.expect_smul_fun d (κ ⟨x, p.1, p.2, a, x'⟩)
      fun b => G.linValue w (G.lift (setAt π l (FinDist.pure b))) cm κ cont x'
    simp only [smul_eq_mul] at h2
    rw [h2, ih _ hm rfl fun m' hm' hr => hx m' hm' (.head ⟨_, hm, rfl, rfl⟩ hr)]

end Affine

section Best

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : EventGameForm S X K D)
  (team : S.M → Bool) (w : Move S X → K) (cm κ : Move S X → K) (cont : X → K)

/-- A mean is at most the value at some charged point.

* `K`: the scalars
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `α`: the points
* `d`: the law
* `hd`: the hypothesis that it is a probability
* `f`: the function

The result is such a point. -/
theorem exists_expect_le {α : Type} {d : FinDist K α} (hd : d.IsProb) (f : α → K) :
    ∃ a, d.Charges a ∧ d.expect f ≤ f a := by
  by_contra hcon
  push Not at hcon
  have h0 : ∃ a, d.Charges a := by
    by_contra h
    push Not at h
    have : d.mass = 0 := by
      rw [FinDist.mass_eq_expect, expect_congr' d (g := fun _ => 0) fun a ha => (h a ha).elim]
      simp [FinDist.expect]
    rw [hd.2] at this; exact one_ne_zero this
  obtain ⟨a, q, hq, hq0⟩ := h0
  have h1 : 0 < (d.expect fun a => d.expect f - f a) := by
    rw [FinDist.expect]
    refine lt_of_lt_of_le (b := q * (d.expect f - f a)) ?_ ?_
    · exact mul_pos (lt_of_le_of_ne (hd.1 _ hq) (Ne.symm hq0)) (sub_pos.2 (hcon a ⟨q, hq, hq0⟩))
    · refine List.single_le_sum (l := d.entries.map fun p => p.2 • (d.expect f - f p.1)) ?_ _
        (List.mem_map.2 ⟨(a, q), hq, rfl⟩)
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      by_cases h : p.2 = 0
      · simp [h]
      · exact mul_nonneg (hd.1 _ hp) (sub_pos.2 (hcon p.1 ⟨p.2, hp, h⟩)).le
  have h2 : (d.expect fun a => d.expect f - f a) = 0 := by
    have h3 := FD.expect_smul_fun d (d.expect f) fun _ => (1 : K)
    have h4 := FinDist.expect_add_fun d (fun a => d.expect f - f a) f
    simp only [sub_add_cancel, smul_eq_mul, mul_one, ← FinDist.mass_eq_expect, hd.2] at h3 h4
    linarith
  rw [h2] at h1; exact lt_irrefl _ h1

/-- The value of a profile for the whole team: the mean over the starts, for example over what the
principal wants.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`: the arithmetic of the scalars
* `G`: the model
* `w`, `cm`, `κ`, `cont`: the weight, reward and factor of each move and the value of the ends
* `b`: the law of the start
* `π`: the profile

The result is a number. -/
noncomputable def teamValue (b : FinDist K X) (π : Profile S K) : K :=
  b.expect (G.linValue w (G.lift π) cm κ cont)

/-- All who are not in the team follow the given profile.

* `S`, `K`: the signature and the scalars
* `team`: who belongs to the team
* `π₀`, `π`: the given profile and another one

The result is a statement. -/
def SameOutside (π₀ π : Profile S K) : Prop := ∀ e, team (S.owner e) = false → π e = π₀ e

/-- The team uses no lots at the information in the list.

* `S`, `K`: the signature and the scalars
* `[Field K]`: the arithmetic of the scalars
* `team`: who belongs to the team
* `π`: the profile
* `ls`: the list

The result is a statement. -/
def NoLots (π : Profile S K) (ls : List S.Label) : Prop :=
  ∀ l ∈ ls, team (S.owner l.1) = true → ∃ a ∈ S.menu l.1 l.2, π l.1 l.2 = FinDist.pure a

variable {G team}

/-- **Lots can be dropped**: some choice without lots, at finitely many pieces of information, is at
least as good, if nobody in the team meets the same information twice.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `G`, `team`: the model and who belongs to the team
* `hG`: the hypothesis that the rank falls
* `w`, `cm`, `κ`, `cont`: the weight, reward and factor of each move and the value of the ends
* `b`: the law of the start
* `hno`: the hypothesis that no information comes twice, from each start
* `hmenu`: the hypothesis that the members of the team always have an action
* `ls`: the list of the pieces of information
* `π`: the profile
* `hπ`: the hypothesis that it is a policy

The result is such a profile; only laws of the team are changed. -/
theorem exists_noLots (hG : G.RankLaw) {b : FinDist K X}
    (hno : ∀ x, b.Charges x → NoLabelTwice G team x)
    (hmenu : ∀ e i, team (S.owner e) = true → S.menu e i ≠ []) (ls : List S.Label)
    (π : Profile S K) (hπ : π.IsPolicy) :
    ∃ π', π'.IsPolicy ∧ SameOutside team π π' ∧ NoLots team π' ls ∧
      teamValue G w cm κ cont b π ≤ teamValue G w cm κ cont b π' := by
  induction ls with
  | nil => exact ⟨π, hπ, fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil, le_rfl⟩
  | cons l ls ih =>
    obtain ⟨π', h1, h2, h3, h4⟩ := ih
    by_cases ht : team (S.owner l.1) = true
    · have hp := h1.prob l.1 l.2 (hmenu _ _ ht)
      have hmean : teamValue G w cm κ cont b π' = (π' l.1 l.2).expect fun a =>
          teamValue G w cm κ cont b (setAt π' l (FinDist.pure a)) := by
        unfold teamValue
        rw [FD.expect_comm]
        refine expect_congr' _ fun x hx => ?_
        rw [← value_setAt_mean G w cm κ cont hG h1.onMenu (fun a ha => h1.onMenu _ _ _ ha) hp.2 x
          fun m hm hr hl => hl ▸ hno x hx m hm hr (by rw [← hl] at ht; exact ht), setAt_self]
      obtain ⟨a, ha, hle⟩ := exists_expect_le hp fun a =>
        teamValue G w cm κ cont b (setAt π' l (FinDist.pure a))
      refine ⟨setAt π' l (FinDist.pure a), ⟨fun e i a' ha' => ?_, fun e i he => ?_⟩,
        fun e he => ?_, fun l' hl' ht' => ?_, h4.trans (hmean.trans_le hle)⟩
      · by_cases h : (e, i) = l
        · subst h
          have hq : (FinDist.pure a : FinDist K S.A).Charges a' := by simpa [setAt] using ha'
          rw [FinDist.Charges.of_pure hq]
          exact h1.onMenu _ _ _ ha
        · exact h1.onMenu e i a' (by simpa [setAt, h] using ha')
      · by_cases h : (e, i) = l
        · simp only [setAt, h, ite_true]; exact FinDist.isProb_pure a
        · simp only [setAt, h, ite_false]; exact h1.prob e i he
      · funext i
        have h : (e, i) ≠ l := by rintro rfl; rw [he] at ht; exact Bool.noConfusion ht
        simp only [setAt, h, ite_false, h2 e he]
      · by_cases h : l' = l
        · subst h; exact ⟨a, h1.onMenu _ _ _ ha, by simp [setAt]⟩
        · have h' : (l'.1, l'.2) ≠ l := h
          obtain ⟨c, hc, hc'⟩ := h3 l' ((List.mem_cons.1 hl').resolve_left h) ht'
          exact ⟨c, hc, by simp only [setAt, h', ite_false, hc']⟩
    · exact ⟨π', h1, h2, fun l' hl' ht' => by
        rcases List.mem_cons.1 hl' with rfl | h
        · exact absurd ht' ht
        · exact h3 l' h ht', h4⟩

/-- **A best choice of rules exists**, it needs no lots, and no choice with lots is better, if
nobody in the team ever meets the same information twice.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `G`, `team`: the model and who belongs to the team
* `[Fintype (E S)]`: (E S) are finitely many
* `[Fintype (B S)]`: (B S) are finitely many
* `hG`: the hypothesis that the rank falls
* `w`, `cm`, `κ`, `cont`: the weight, reward and factor of each move and the value of the ends
* `b`: the law of the start, for example with the hidden label in the state
* `hno`: the hypothesis that no information comes twice, from each start
* `hmenu`: the hypothesis that the members of the team always have an action
* `π₀`: the given profile of all others
* `hπ₀`: the hypothesis that it is a policy

The result is a profile without lots in the team whose value is the greatest. -/
theorem exists_best_rules [Fintype S.E] [Fintype S.B] (hG : G.RankLaw) {b : FinDist K X}
    (hno : ∀ x, b.Charges x → NoLabelTwice G team x)
    (hmenu : ∀ e i, team (S.owner e) = true → S.menu e i ≠ []) (π₀ : Profile S K)
    (hπ₀ : π₀.IsPolicy) :
    ∃ π, π.IsPolicy ∧ SameOutside team π₀ π ∧
      (∀ e i, team (S.owner e) = true → ∃ a ∈ S.menu e i, π e i = FinDist.pure a) ∧
      ∀ π', π'.IsPolicy → SameOutside team π₀ π' →
        teamValue G w cm κ cont b π' ≤ teamValue G w cm κ cont b π := by
  let P : Set (Profile S K) := {π | ∀ e i, π e i ∈
    if team (S.owner e) = true then FinDist.pure '' {a | a ∈ S.menu e i} else {π₀ e i}}
  have hfin : P.Finite := by
    have h1 : P = Set.pi Set.univ fun e => Set.pi Set.univ fun i =>
        if team (S.owner e) = true then FinDist.pure '' {a | a ∈ S.menu e i} else {π₀ e i} := by
      ext π; simp [P, Set.mem_pi]
    rw [h1]
    refine Set.Finite.pi fun e => Set.Finite.pi fun i => ?_
    split_ifs
    · exact (List.finite_toSet _).image _
    · exact Set.finite_singleton _
  have hall : ∀ π', π'.IsPolicy → SameOutside team π₀ π' → ∃ π ∈ P, π.IsPolicy ∧
      teamValue G w cm κ cont b π' ≤ teamValue G w cm κ cont b π := fun π' h h' => by
    obtain ⟨π, h1, h2, h3, h4⟩ := exists_noLots w cm κ cont hG hno hmenu
      (Finset.univ : Finset S.Label).toList π' h
    refine ⟨π, fun e i => ?_, h1, h4⟩
    by_cases ht : team (S.owner e) = true
    · obtain ⟨a, ha, he⟩ := h3 (e, i) (by simp) ht
      simp only [ht, ite_true]; exact ⟨a, ha, he.symm⟩
    · simp only [ht]
      have ht' : team (S.owner e) = false := by simpa using ht
      simp [h2 e ht', h' e ht']
  obtain ⟨π₁, hπ₁, h₁, -⟩ := hall π₀ hπ₀ fun _ _ => rfl
  obtain ⟨π, ⟨hπP, hπ⟩, hmax⟩ := Set.exists_max_image (P ∩ {π | π.IsPolicy})
    (teamValue G w cm κ cont b) (hfin.inter_of_left _) ⟨π₁, hπ₁, h₁⟩
  refine ⟨π, hπ, fun e he => funext fun i => ?_, fun e i he => ?_, fun π' h h' => ?_⟩
  · have := hπP e i; simpa [he] using this
  · have := hπP e i
    simp only [he, ite_true] at this
    obtain ⟨a, ha, h⟩ := this
    exact ⟨a, ha, h.symm⟩
  · obtain ⟨π'', h1, h2, h3⟩ := hall π' h h'
    exact h3.trans (hmax π'' ⟨h1, h2⟩)

omit [IsStrictOrderedRing K] in
/-- **Each rule of a best choice is a best answer to the others.**

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `G`, `team`: the model and who belongs to the team
* `w`, `cm`, `κ`, `cont`: the weight, reward and factor of each move and the value of the ends
* `b`: the law of the start
* `π₀`: the given profile of all others
* `π`: a best choice
* `hπ`, `hout`, `hbest`: the hypotheses that it is a policy, agrees with the given profile outside
  the team, and that no other such choice is better
* `i`: a member of the team
* `hi`: the hypothesis that it is one
* `τ`: another policy
* `hτ`: the hypothesis that it is one

The result is that `i` gains nothing by following `τ` alone. -/
theorem best_answers {b : FinDist K X} {π₀ π : Profile S K} (hπ : π.IsPolicy)
    (hout : SameOutside team π₀ π) (hbest : ∀ π', π'.IsPolicy → SameOutside team π₀ π' →
      teamValue G w cm κ cont b π' ≤ teamValue G w cm κ cont b π)
    {i : S.M} (hi : team i = true) {τ : Profile S K} (hτ : τ.IsPolicy) :
    teamValue G w cm κ cont b (π.update i τ) ≤ teamValue G w cm κ cont b π := by
  refine hbest _ ⟨fun e j a ha => ?_, fun e j he => ?_⟩ fun e he => ?_
  · by_cases h : S.owner e = i
    · exact hτ.onMenu e j a (by simpa [Profile.update, h] using ha)
    · exact hπ.onMenu e j a (by simpa [Profile.update, h] using ha)
  · by_cases h : S.owner e = i
    · simpa [Profile.update, h] using hτ.prob e j he
    · simpa [Profile.update, h] using hπ.prob e j he
  · rw [Profile.update_other _ _ _ _ fun h => by rw [h, hi] at he; exact Bool.noConfusion he]
    exact hout e he

end Best

end SafeAgents.CIRL
