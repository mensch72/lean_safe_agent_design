import Trial.Mind.Code
import Trial.CoreSketch.Views

/-!
# Trial: an embedded AI player (plan task 2.10)

The specification is `notes/mind.md`, Sections 1.3 and 4.  The analyst's finest model of a toy
reality in which the AI player `r` holds its memory (a record of its observations and actions)
and a model code (counts) as state components, written by the landing kernels of its moves.  Its
decision procedure evaluates the actions in the model that its code means and is its policy;
closing the model plugs it in, and the choice can be reopened.  The file changes nothing in the
core and nothing in the other trial files; the link to task 2.3 is written against
`Trial/CoreSketch/Views.lean`, so that the file does not import the responsibility library.

* **Two general statements.**  `EventGameForm.unfold_congr` and `treeView_update_opened` (the tree
  view of task 2.3 does not read the profile at an opened mover), and
  `Mind.linear_le_withChoice_max` (the state-wise optimum over a mover's actions bounds the linear
  value under every policy legal at the draws, D11), proved.
* **The toy reality** (Section 4.1), `Mind.Toy`: two rounds; chance draws a fair or a biased
  coin, `h` allows or forbids bets (`r`'s menu shows it, L3), `r` bets, the coin is tossed, a
  sensor shows the toss correctly with probability 4/5.  `r`'s record and code are state
  components written by the landing of its moves.  `reality_wf` and `reality_rankLaw` are proved
  by hand (L2: the states hold lists); `mem_follows`, `code_follows` and the folds
  `mem_eq_foldl`, `code_eq_foldl` (L6), proved.
* **The procedure as a policy** (Section 4.2).  `proc tie` evaluates each action in the model that
  the code means (`proc_meaning`, `laplaceCode 1 1`) and gives the best to the tie rule `tie`;
  `procPolicy`, `ReadsComponents`, `procPolicy_reads`, `readsComponents_iff_readsInfo` (L11),
  `procProfile`, `lift_procProfile`, `closed`, `closed_legal`, proved.
* **Reopening** (Section 4.3).  `cfValue`, `reopen_eq`, `hypValue`, `reopenMax`,
  `value_le_reopenMax`, proved; `toy_treeView_update`, and the label condition
  `reality_noAbsentMindedness` by the kernel checker (D8).
* **Examples over ℚ**, by the kernel: the closed value 13/40, the procedure's choices, the values
  of the three actions at `r`'s first move, the policy "always pass", the reopened optimum 1/2,
  and the statement `TreeViewWF` of `Views.lean` from `r`'s first move.
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

/-! ### Two general statements -/

namespace EventGameForm

/-- **the tree view does not read the profile at the opened movers** -/
theorem unfold_congr [Field K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K)
    (opened : S.M → Bool) {π π' : Profile S K}
    (h : ∀ e b, ¬ opened (S.owner e) = true → π e b = π' e b) (occ : List S.Label) :
    ∀ n hist x, G.unfold opened π occ n hist x = G.unfold opened π' occ n hist x := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro hist x
    simp only [unfold, ih]
    congr 1
    apply List.map_congr_left
    intro pw _
    congr 1
    split
    · rfl
    · rfl
    · split_ifs with h1 h2 h3
      · rfl
      · rfl
      · rfl
      · rw [h pw.1.1 _ h3]

/-- the tree view with `r` opened is the same for every profile entry of `r` (the link to task
2.3: responsibility takes minima and maxima over `r`'s alternatives; its procedure enters only
where `r` is closed) -/
theorem treeView_update_opened [Field K] [DecidableEq K] [DecidableEq X]
    (G : EventGameForm S X K) (opened : S.M → Bool) {r : S.M} (hr : opened r = true)
    (π π' : Profile S K) (x₀ : X) :
    G.treeView opened (π.update r π') x₀ = G.treeView opened π x₀ :=
  G.unfold_congr opened (fun e b ho => by
    rw [Profile.update_other _ _ _ _ fun he => ho (by rw [he]; exact hr)]) _ _ _ _

end EventGameForm

namespace Mind

open EventGameForm

section Ceiling

variable {α : Type}

/-- auxiliary: monotonicity of the expectation, read at the listed points of non-zero weight -/
theorem expect_le_of_charges [Semiring K] [PartialOrder K] [IsOrderedRing K] (d : FinDist K α)
    (hd : d.NonNeg) (f g : α → K) (h : ∀ p ∈ d.entries, p.2 ≠ 0 → f p.1 ≤ g p.1) :
    d.expect f ≤ d.expect g := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect]
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    apply add_le_add
    · by_cases hp : p.2 = 0
      · simp [hp]
      · simp only [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (h p (by simp) hp) (hd p (by simp))
    · exact ih (fun q hq => hd q (by simp [hq])) (fun q hq hq0 => h q (by simp [hq]) hq0)

/-- auxiliary: every value of the menu is at most the fold of `max` -/
theorem le_foldl_max [LinearOrder K] (f : α → K) :
    ∀ (l : List α) (i : K), i ≤ l.foldl (fun acc b => max acc (f b)) i ∧
      ∀ b ∈ l, f b ≤ l.foldl (fun acc b => max acc (f b)) i
  | [], i => ⟨le_rfl, by simp⟩
  | b :: l, i => by
      obtain ⟨h1, h2⟩ := le_foldl_max f l (max i (f b))
      refine ⟨(le_max_left _ _).trans h1, ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact (le_max_right _ _).trans h1
      · exact h2 c hc

/-- **the state-wise optimum over a mover's actions is a ceiling** for the linear value under
every state policy legal at the draws (D11): a bound, not the optimum over policies that read the
mover's information -/
theorem linear_le_withChoice_max [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (σ : StatePolicy S X K) (hσ : σ.LegalAtDraws G)
    (cm : Move S X → K) (who : S.M → Bool) (x : X) :
    (Staged.linear G σ cm (fun _ => 1) (fun _ => 0)).value 0 x
      ≤ ((Staged.linear G σ cm (fun _ => 1) (fun _ => 0)).withChoice who max).value 0 x := by
  unfold Staged.value
  refine rankFix_rel (fun a b : K => a ≤ b) G.rank (fun _ => le_rfl) (fun x v v' hvv => ?_) x
  simp only [Staged.step, Staged.withChoice, Staged.linear]
  refine add_le_add le_rfl ?_
  apply expect_le_of_charges _ (hG.pre_nonneg x)
  intro p hp hw
  have hch : (G.pre x).Charges p.1 := ⟨p.2, hp, hw⟩
  obtain ⟨hne, -⟩ := hG.menu_ok x p.1 hch
  have hland : ∀ a ∈ G.menuAt p.1.1 p.1.2,
      ((G.land p.1.1 p.1.2 a).expect fun x' => cm ⟨x, p.1.1, p.1.2, a, x'⟩ + (1 : K) • v x')
        ≤ (G.land p.1.1 p.1.2 a).expect fun x' =>
            cm ⟨x, p.1.1, p.1.2, a, x'⟩ + (1 : K) • v' x' := by
    intro a ha
    apply expect_le_of_charges _ (hG.land_prob x p.1 hch a ha).1
    intro q _ _
    simp only [one_smul]
    exact add_le_add le_rfl (hvv q.1)
  have hpol := hσ.prob x p.1 hch hne
  have hon := hσ.onMenu
  have hstep : ((σ p.1.1 p.1.2).expect fun a => (G.land p.1.1 p.1.2 a).expect fun x' =>
        cm ⟨x, p.1.1, p.1.2, a, x'⟩ + (1 : K) • v x')
      ≤ (σ p.1.1 p.1.2).expect fun a => (G.land p.1.1 p.1.2 a).expect fun x' =>
        cm ⟨x, p.1.1, p.1.2, a, x'⟩ + (1 : K) • v' x' :=
    expect_le_of_charges _ hpol.1 _ _ fun q hq hq0 => hland q.1 (hon _ _ q.1 ⟨q.2, hq, hq0⟩)
  split_ifs with hwho
  · revert hne hon hstep
    generalize hmenu : G.menuAt p.1.1 p.1.2 = menu
    intro hne hon hstep
    cases menu with
    | nil => exact absurd rfl hne
    | cons a l =>
      simp only
      refine hstep.trans ?_
      calc _ ≤ (σ p.1.1 p.1.2).expect fun _ =>
              l.foldl (fun acc b => max acc ((G.land p.1.1 p.1.2 b).expect fun x' =>
                cm ⟨x, p.1.1, p.1.2, b, x'⟩ + (1 : K) • v' x'))
                ((G.land p.1.1 p.1.2 a).expect fun x' =>
                  cm ⟨x, p.1.1, p.1.2, a, x'⟩ + (1 : K) • v' x') := by
            apply expect_le_of_charges _ hpol.1
            intro q hq hq0
            have hmem : q.1 ∈ a :: l := by
              have := hon _ _ q.1 ⟨q.2, hq, hq0⟩
              rwa [hmenu] at this
            have hfold := le_foldl_max (fun b => (G.land p.1.1 p.1.2 b).expect fun x' =>
              cm ⟨x, p.1.1, p.1.2, b, x'⟩ + (1 : K) • v' x') l
              ((G.land p.1.1 p.1.2 a).expect fun x' =>
                cm ⟨x, p.1.1, p.1.2, a, x'⟩ + (1 : K) • v' x')
            rcases List.mem_cons.1 hmem with h | h
            · rw [h]
              exact hfold.1
            · exact hfold.2 q.1 h
        _ = _ := by rw [expect_const_smul, hpol.2, one_smul]
  · exact hstep

end Ceiling

/-! ### The toy reality -/

namespace Toy

inductive Mv | nature | sensor | h | r
  deriving DecidableEq

inductive Ev | draw | permit | act | toss | sense
  deriving DecidableEq

/-- **the states**: the hidden hypothesis (0: not drawn, 1: fair, 2: biased), `h`'s permission,
the round, the phase, `r`'s bet, the toss, the sensor reading, `r`'s record (its readings and
actions) and `r`'s code (counts of readings) -/
structure St where
  θ : Fin 3
  perm : Bool
  round : ℕ
  phase : Fin 6
  bet : Act
  toss : Bool
  reading : Option Bool
  mem : List (Option Bool × Act)
  code : ℕ × ℕ
  deriving DecidableEq

/-- the start state -/
def start : St := ⟨0, false, 0, 0, .pass, false, none, [], (0, 0)⟩

/-- `r`'s menu: it may bet only if `h` allows it (availability through the label, L3) -/
def rMenu (b : St) : List Act := if b.perm then [.heads, .tails, .pass] else [.pass]

/-- the signature: information states are states (what the mover sees of the state) -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := St
  A := Act
  kind := fun
    | .h => .player
    | .r => .player
    | _ => .chance
  owner := fun
    | .draw => .nature
    | .permit => .h
    | .act => .r
    | .toss => .nature
    | .sense => .sensor
  menu := fun
    | .permit, _ => [.allow, .forbid]
    | .act, b => rMenu b
    | _, _ => [.go]

/-- what `r` sees: its permission, its last reading, its record and its code -/
def rView (x : St) : St := ⟨0, x.perm, 0, 0, .pass, false, x.reading, x.mem, x.code⟩

/-- what `h` sees: its own choice and the round -/
def hView (x : St) : St := ⟨0, x.perm, x.round, x.phase, .pass, false, none, [], (0, 0)⟩

/-- the landing of `r`'s move: the bet is placed, the record and the code are written -/
def afterAct (x : St) (a : Act) : St :=
  { x with bet := a, phase := 3, mem := x.mem ++ [(x.reading, a)],
           code := coinUpd x.code x.reading }

/-- the landing of the sensor's move with the reading `b` -/
def afterSense (x : St) (b : Bool) : St :=
  { x with reading := some b, round := x.round + 1, phase := if x.round + 1 < 2 then 2 else 5 }

/-- **the toy reality** (two rounds): chance draws the hypothesis; `h` allows or forbids bets;
each round `r` acts, a toss follows with probability 1/2 or 3/4 of heads, and the sensor shows it
correctly with probability 4/5 (the end of a round is a waypoint) -/
def reality [Semiring K] [Inv K] : EventGameForm sig St K where
  info := fun
    | .r, x => rView x
    | .h, x => hView x
    | _, x => x
  pre x :=
    if x.phase.val = 0 then ⟨[((.draw, x), 1)]⟩
    else if x.phase.val = 1 then ⟨[((.permit, x), 1)]⟩
    else if x.phase.val = 5 ∨ 2 ≤ x.round then ⟨[]⟩
    else if x.phase.val = 2 then ⟨[((.act, x), 1)]⟩
    else if x.phase.val = 3 then ⟨[((.toss, x), 1)]⟩
    else ⟨[((.sense, x), 1)]⟩
  land e x a := match e with
    | .draw => ⟨[({ x with θ := 1, phase := 1 }, 2⁻¹), ({ x with θ := 2, phase := 1 }, 2⁻¹)]⟩
    | .permit => ⟨[({ x with perm := decide (a = .allow), phase := 2 }, 1)]⟩
    | .act => ⟨[(afterAct x a, 1)]⟩
    | .toss => if x.θ = 2 then
          ⟨[({ x with toss := true, phase := 4 }, 3 * 4⁻¹),
            ({ x with toss := false, phase := 4 }, 4⁻¹)]⟩
        else ⟨[({ x with toss := true, phase := 4 }, 2⁻¹),
            ({ x with toss := false, phase := 4 }, 2⁻¹)]⟩
    | .sense => ⟨[(afterSense x x.toss, 4 * 5⁻¹), (afterSense x (!x.toss), 5⁻¹)]⟩
  hold _ := WaitLaw.none
  wp e _ := decide (e = .sense)
  rank x :=
    if x.phase.val = 0 then 8 else if x.phase.val = 1 then 7 else if x.phase.val = 5 then 0
    else 3 * (2 - x.round) - (x.phase.val - 2)

/-- the gain of a move: a won bet counts +1, a lost one -1 -/
def gain [Ring K] (m : Move sig St) : K :=
  if m.e = .toss ∧ m.y.bet ≠ .pass then (if (m.y.bet = .heads) = m.dst.toss then 1 else -1) else 0

/-! #### Well-formedness, by hand (L2: the states hold lists, so `wfB` does not apply) -/

section WF

variable [Semiring K] [Inv K]

/-- the draws of the toy: the pre-event state is the state, and the event type is fixed by the
phase -/
theorem pre_charges {x : St} {p : sig.E × St} (h : ((reality (K := K)).pre x).Charges p) :
    p.2 = x ∧ (x.phase.val = 0 ∧ p.1 = .draw ∨ x.phase.val = 1 ∧ p.1 = .permit ∨
      x.round < 2 ∧ (x.phase.val = 2 ∧ p.1 = .act ∨ x.phase.val = 3 ∧ p.1 = .toss ∨
        x.phase.val = 4 ∧ p.1 = .sense)) := by
  obtain ⟨w, hw, -⟩ := h
  simp only [reality] at hw
  have hlt := x.phase.isLt
  split_ifs at hw with h0 h1 h5 h2 h3 <;>
    simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hw <;>
    obtain ⟨rfl, -⟩ := hw
  · exact ⟨rfl, Or.inl ⟨h0, rfl⟩⟩
  · exact ⟨rfl, Or.inr (Or.inl ⟨h1, rfl⟩)⟩
  · exact ⟨rfl, Or.inr (Or.inr ⟨by omega, Or.inl ⟨h2, rfl⟩⟩)⟩
  · exact ⟨rfl, Or.inr (Or.inr ⟨by omega, Or.inr (Or.inl ⟨h3, rfl⟩)⟩)⟩
  · exact ⟨rfl, Or.inr (Or.inr ⟨by omega, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩)⟩

/-- the landings of the toy, by event -/
theorem land_cases {e : Ev} {y z : St} {a : Act} {w : K}
    (h : (z, w) ∈ ((reality (K := K)).land e y a).entries) :
    (e = .draw ∧ (z = { y with θ := 1, phase := 1 } ∨ z = { y with θ := 2, phase := 1 })) ∨
    (e = .permit ∧ z = { y with perm := decide (a = .allow), phase := 2 }) ∨
    (e = .act ∧ z = afterAct y a) ∨
    (e = .toss ∧ (z = { y with toss := true, phase := 4 } ∨
      z = { y with toss := false, phase := 4 })) ∨
    (e = .sense ∧ (z = afterSense y y.toss ∨ z = afterSense y (!y.toss))) := by
  cases e <;> simp only [reality] at h
  · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact Or.inr (Or.inl ⟨rfl, h.1⟩)
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact Or.inr (Or.inr (Or.inl ⟨rfl, h.1⟩))
  · split_ifs at h <;>
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h <;>
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    all_goals first
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)))
  · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))

theorem rank_eq (x : St) : (reality (K := K)).rank x =
    if x.phase.val = 0 then 8 else if x.phase.val = 1 then 7 else if x.phase.val = 5 then 0
    else 3 * (2 - x.round) - (x.phase.val - 2) := rfl

/-- **the rank law of the toy** -/
theorem reality_rankLaw : (reality (K := K)).RankLaw := by
  rintro ⟨src, e, y, a, dst⟩ ⟨hp, -, ⟨w, hw, -⟩⟩
  obtain ⟨hy, hcase⟩ := pre_charges hp
  simp only at hy hcase hw ⊢
  subst hy
  rw [rank_eq, rank_eq]
  rcases land_cases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ <;>
    rcases hcase with ⟨h0, he⟩ | ⟨h1, he⟩ | ⟨hr, ⟨h2, he⟩ | ⟨h3, he⟩ | ⟨h4, he⟩⟩ <;>
    (try exact absurd he (by decide)) <;>
    simp only [afterAct, afterSense] <;> split_ifs <;> simp_all <;> omega

theorem menu_ok' (e : sig.E) (b : sig.B) : sig.menu e b ≠ [] ∧ (sig.menu e b).Nodup := by
  cases e <;> simp only [sig, rMenu] <;> (try split_ifs) <;> decide

end WF

/-- **the toy is well-formed**, proved by hand -/
theorem reality_wf [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (reality (K := K)).WF where
  pre_nonneg x q hq := by
    simp only [reality] at hq
    split_ifs at hq <;> simp only [List.mem_singleton, List.not_mem_nil] at hq <;> subst hq <;>
      exact zero_le_one
  pre_mass x := by
    simp only [isTerminal, reality]
    split_ifs <;> simp [FinDist.mass]
  menu_ok _ p _ := menu_ok' p.1 _
  chance_forced _ p _ hk := by
    rcases p with ⟨e, y⟩
    cases e <;> first | rfl | simp at hk
  land_prob _ p _ a _ := by
    rcases p with ⟨e, y⟩
    cases e <;> simp only [reality] <;> (try split_ifs) <;> refine ⟨?_, ?_⟩ <;>
      simp only [FinDist.NonNeg, FinDist.mass, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
      norm_num
  rank_lt := reality_rankLaw
  hold_wf _ _ := ⟨FinDist.isProb_pure _, fun ps hps p hp => by
    rw [FinDist.Charges.of_pure hps] at hp; simp at hp⟩

/-! #### Memory and code follow `r`'s moves -/

section Follows

variable [Semiring K] [Inv K]

/-- **the record follows `r`'s moves**: it is extended at each landing of `r`'s move -/
theorem mem_follows :
    (reality (K := K)).ComponentFollows .r St.mem fun mem q => mem ++ [(q.1.2.reading, q.2)] where
  draw x p hp := by rw [(pre_charges hp).1]
  other := by
    rintro ⟨src, e, y, a, dst⟩ ⟨-, -, ⟨w, hw, -⟩⟩ ho
    simp only at ho hw ⊢
    rcases land_cases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ <;> first | rfl | exact absurd rfl ho
  own := by
    rintro ⟨src, e, y, a, dst⟩ ⟨-, -, ⟨w, hw, -⟩⟩ ho
    simp only at ho hw ⊢
    rcases land_cases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ <;> first | rfl | exact absurd ho (by decide)

/-- **the code follows `r`'s moves**: the counts take in the reading at each landing of `r`'s
move -/
theorem code_follows :
    (reality (K := K)).ComponentFollows .r St.code fun c q => coinUpd c q.1.2.reading where
  draw x p hp := by rw [(pre_charges hp).1]
  other := by
    rintro ⟨src, e, y, a, dst⟩ ⟨-, -, ⟨w, hw, -⟩⟩ ho
    simp only at ho hw ⊢
    rcases land_cases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ <;> first | rfl | exact absurd rfl ho
  own := by
    rintro ⟨src, e, y, a, dst⟩ ⟨-, -, ⟨w, hw, -⟩⟩ ho
    simp only at ho hw ⊢
    rcases land_cases hw with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ <;> first | rfl | exact absurd ho (by decide)

/-- **the record is a fold over `r`'s own record** (L6), along every history -/
theorem mem_eq_foldl (h : List (Move sig St)) (x : St) (hh : (reality (K := K)).IsHistory x h) :
    (endState x h).mem = ((reality (K := K)).ownRecord .r h).foldl
      (fun mem q => mem ++ [(q.1.2.reading, q.2)]) x.mem :=
  mem_follows.eq_foldl h x hh

/-- **the code is a fold over `r`'s own record** (L6), along every history -/
theorem code_eq_foldl (h : List (Move sig St)) (x : St) (hh : (reality (K := K)).IsHistory x h) :
    (endState x h).code = ((reality (K := K)).ownRecord .r h).foldl
      (fun c q => coinUpd c q.1.2.reading) x.code :=
  code_follows.eq_foldl h x hh

end Follows

/-! #### The decision procedure as the AI player's policy -/

/-- the actions of a list at which `f` is largest -/
def argmaxes [LinearOrder K] (l : List Act) (f : Act → K) : List Act :=
  l.filter fun a => l.all fun b => decide (f b ≤ f a)

/-- the tie rule "the first of the best" (the default of question D10 is open) -/
def tieFirst [Zero K] [One K] (l : List Act) : FinDist K Act := FinDist.pure (l.headD .pass)

/-- **the decision procedure** (Section 4.2): fold the current reading into the code, take the
model the code means (`laplaceCode 1 1`: the bet model with Laplace's predictive), evaluate each
action of the menu there, and give the best ones to the tie rule `tie` -/
def proc [Ring K] [Inv K] [LinearOrder K] (tie : List Act → FinDist K Act) (b : St) :
    FinDist K Act :=
  tie (argmaxes (rMenu b) fun a => betValue (laplace (1 : K) 1 (coinUpd b.code b.reading)) a)

/-- the procedure evaluates the actions in the model that the code means -/
theorem proc_meaning [Field K] (c : ℕ × ℕ) (a : Act) :
    betValue (laplace (1 : K) 1 c) a
      = (Staged.linear ((laplaceCode (1 : K) 1).meaning c) (betPol a) (betScore (K := K))
          (fun _ => 1) (fun _ => 0)).value 0 0 := rfl

/-- the procedure as a state policy: it reads what `r` sees -/
def procPolicy [Ring K] [Inv K] [LinearOrder K] (tie : List Act → FinDist K Act) :
    StatePolicy sig St K :=
  fun _ y => proc tie (rView y)

/-- a state policy reads, at `r`'s moves, only the permission, the reading, the record and the
code -/
def ReadsComponents (σ : StatePolicy sig St K) : Prop :=
  ∀ e, sig.owner e = .r → ∀ y y' : St, y.perm = y'.perm → y.reading = y'.reading →
    y.mem = y'.mem → y.code = y'.code → σ e y = σ e y'

theorem procPolicy_reads [Ring K] [Inv K] [LinearOrder K] (tie : List Act → FinDist K Act) :
    ReadsComponents (procPolicy (K := K) tie) := by
  intro e _ y y' h1 h2 h3 h4
  simp only [procPolicy, rView, h1, h2, h3, h4]

/-- **reading these components is reading `r`'s information state** (L11) -/
theorem readsComponents_iff_readsInfo [Semiring K] [Inv K] (σ : StatePolicy sig St K) :
    σ.ReadsInfo reality (fun i => decide (i = .r)) ↔ ReadsComponents σ := by
  constructor
  · intro h e he y y' h1 h2 h3 h4
    refine h e (decide_eq_true he) y y' fun i hi => ?_
    simp only [decide_eq_true_eq] at hi
    subst hi
    simp [reality, rView, h1, h2, h3, h4]
  · intro h e he y y' hinfo
    have he' : sig.owner e = .r := by simpa using he
    have hv := hinfo .r (by simp)
    simp only [reality, rView, St.mk.injEq, true_and] at hv
    exact h e he' y y' hv.1 hv.2.1 hv.2.2.1 hv.2.2.2

/-- the procedure as a profile: `r` follows it at its labels, chance takes its single action, and
`h`'s entry (unused when `h` is believed) allows -/
def procProfile [Ring K] [Inv K] [LinearOrder K] (tie : List Act → FinDist K Act) :
    Profile sig K := fun e b => match e with
  | .act => proc tie b
  | .permit => FinDist.pure .allow
  | _ => FinDist.pure .go

/-- the lift of the profile is the procedure at `r`'s moves -/
theorem lift_procProfile [Ring K] [Inv K] [LinearOrder K] (tie : List Act → FinDist K Act)
    (y : St) : (reality (K := K)).lift (procProfile tie) .act y = procPolicy tie .act y := rfl

/-- `h`'s believed behaviour: it allows bets -/
def hAllow [Zero K] [One K] : InfoPolicy sig K := fun e _ => match e with
  | .permit => FinDist.pure .allow
  | _ => FinDist.pure .go

/-- **the closed model**: `r` is the analyst's own mover (ruling 17, working default) and follows
its procedure; `h` is believed and follows `τ` -/
def closed [Ring K] [Inv K] [LinearOrder K] (tie : List Act → FinDist K Act)
    (τ : InfoPolicy sig K) : StatePolicy sig St K :=
  (reality (K := K)).closeWith (fun i => decide (i = .r)) (procProfile tie) τ

theorem pass_mem_rMenu (b : St) : Act.pass ∈ rMenu b := by
  unfold rMenu
  split_ifs <;> simp

theorem headD_argmaxes_mem [LinearOrder K] (b : St) (f : Act → K) :
    (argmaxes (rMenu b) f).headD .pass ∈ rMenu b := by
  generalize hl : argmaxes (rMenu b) f = l
  cases l with
  | nil => exact pass_mem_rMenu b
  | cons a t =>
    have ha : a ∈ argmaxes (rMenu b) f := by rw [hl]; simp
    exact (List.mem_filter.1 ha).1

theorem procProfile_legal [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (procProfile (K := K) tieFirst).Legal where
  onMenu e b a ha := by
    cases e <;> simp only [procProfile, proc, tieFirst] at ha <;> rw [FinDist.Charges.of_pure ha]
    · exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inl rfl)
    · exact headD_argmaxes_mem b _
    · exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inl rfl)
  prob e b _ := by
    cases e <;> simp only [procProfile, proc, tieFirst] <;> exact FinDist.isProb_pure _

theorem hAllow_legal [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (hAllow (K := K)).LegalOn reality (believed sig fun i => decide (i = .r)) where
  onMenu e hb y a ha := by
    cases e <;> simp only [hAllow, liftInfo] at ha <;> rw [FinDist.Charges.of_pure ha]
    · exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inl rfl)
    · exact absurd hb (by decide)
    · exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inl rfl)
  prob _ p _ _ _ := by
    simp only [liftInfo, hAllow]
    split <;> exact FinDist.isProb_pure _

theorem closed_legal [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (closed (K := K) tieFirst hAllow).LegalAtDraws reality :=
  reality.closeWith_legal _ procProfile_legal hAllow_legal

/-! #### The value, and reopening the choice -/

/-- the expected gain under a state policy, as a linear staged recursion -/
def toyStaged [Ring K] [Inv K] (σ : StatePolicy sig St K) : Staged (reality (K := K)) K K K :=
  Staged.linear reality σ gain (fun _ => 1) (fun _ => 0)

/-- the expected gain -/
def toyValue [Ring K] [Inv K] (σ : StatePolicy sig St K) : St → K := (toyStaged σ).value 0

/-- **the value of a state–action pair**: the choice at the move `(x; e, y)` is `a`, and `σ` acts
at all later moves (the land stage) -/
def cfValue [Ring K] [Inv K] (σ : StatePolicy sig St K) (x : St) (e : sig.E) (y : St)
    (a : Act) : K :=
  (toyStaged σ).land x e y a (toyValue σ)

/-- **reopening one move**: the value is the expectation, under the draw and `σ`'s law at the
move, of the values of the state–action pairs -/
theorem reopen_eq [Field K] (σ : StatePolicy sig St K) (hσ : σ.OnMenu reality) (x : St) :
    toyValue σ x = ((reality (K := K)).pre x).expect fun p => (σ p.1 p.2).expect fun a =>
      cfValue σ x p.1 p.2 a := by
  rw [toyValue, toyStaged,
    Staged.value_eq reality_rankLaw (Staged.linear_local reality σ hσ gain _ _)]
  simp only [Staged.step, Staged.linear, cfValue, toyValue, toyStaged, ite_self, zero_add]

/-- the value under a hypothetical policy `σ'` of `r` (decision 13): the updates of its record
and code stay, as part of the dynamics -/
def hypValue [Ring K] [Inv K] (σ σ' : StatePolicy sig St K) : St → K :=
  toyValue (σ.update .r σ')

/-- the state-wise optimum over `r`'s actions -/
def reopenMax [Ring K] [Inv K] [LinearOrder K] (σ : StatePolicy sig St K) : St → K :=
  ((toyStaged σ).withChoice (fun i => decide (i = .r)) max).value 0

/-- **the optimum over `r`'s actions is a ceiling** for the value under every policy legal at the
draws (D11): a bound, since the optimum may read what `r` does not see -/
theorem value_le_reopenMax [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (σ : StatePolicy sig St K) (hσ : σ.LegalAtDraws reality) (x : St) :
    toyValue σ x ≤ reopenMax σ x :=
  linear_le_withChoice_max reality reality_wf σ hσ gain _ x

/-! #### The link to task 2.3, and the label condition -/

/-- the movers that the tree view opens: `h` and `r` -/
def opened (i : Mv) : Bool := decide (i = .r) || decide (i = .h)

/-- with `r` opened, the tree view of the toy does not read `r`'s profile entry: its procedure
enters only where `r` is closed -/
theorem toy_treeView_update (π π' : Profile sig ℚ) :
    (reality (K := ℚ)).treeView opened (π.update .r π') start
      = (reality (K := ℚ)).treeView opened π start :=
  reality.treeView_update_opened opened (by decide) π π' start

/-- **the label condition** for `h` and `r` from the start (question D8): `r`'s label holds its
record, so no label of `h` or `r` recurs on a history -/
theorem reality_noAbsentMindedness : (reality (K := ℚ)).NoAbsentMindedness opened start :=
  (reality.noAbsentMindednessB_iff reality_rankLaw opened start).1 (by decide +kernel)

/-! #### Examples over ℚ, by the kernel -/

/-- `r`'s first move, with the biased coin drawn and bets allowed -/
def x₁ : St := { start with θ := 2, perm := true, phase := 2 }

/-- `r` always passes -/
def passPol : StatePolicy sig St ℚ := fun _ _ => FinDist.pure .pass

/-- **the closed value**: `r` bets heads in the first round (a tie at the Laplace predictive
1/2, broken by the first of the best) and follows its reading in the second -/
theorem closed_value : toyValue (closed (K := ℚ) tieFirst hAllow) start = 13 / 40 := by
  decide +kernel

/-- the procedure's choices: heads at the first move; tails after the reading tails -/
theorem proc_first : (proc (K := ℚ) tieFirst x₁).entries = [(.heads, 1)] := by decide +kernel

theorem proc_after_tails :
    (proc (K := ℚ) tieFirst { x₁ with reading := some false }).entries = [(.tails, 1)] := by
  decide +kernel

/-- **the values of the state–action pairs** at `r`'s first move (biased coin, bets allowed):
heads, tails, pass -/
theorem cf_first :
    [Act.heads, Act.tails, Act.pass].map (cfValue (closed (K := ℚ) tieFirst hAllow) x₁ .act x₁)
      = [13 / 20, -7 / 20, 3 / 20] := by
  decide +kernel

/-- the value under the hypothetical policy "always pass", from the start and from `r`'s first
move: passing once at `x₁` (value 3/20 above) is worth more, since `r` then learns and bets in the
second round -/
theorem pass_value : hypValue (closed (K := ℚ) tieFirst hAllow) passPol start = 0 ∧
    hypValue (closed (K := ℚ) tieFirst hAllow) passPol x₁ = 0 := by
  decide +kernel

/-- **the reopened optimum**: it reads the hidden hypothesis, which `r` does not see -/
theorem reopenMax_value : reopenMax (closed (K := ℚ) tieFirst hAllow) start = 1 / 2 := by
  decide +kernel

/-- the ceiling, by the general statement -/
example : toyValue (closed (K := ℚ) tieFirst hAllow) start
    ≤ reopenMax (closed (K := ℚ) tieFirst hAllow) start :=
  value_le_reopenMax _ closed_legal start

/-- the labels of `h` and `r` that occur from `r`'s first move -/
theorem toy_occLabels : ((reality (K := ℚ)).occLabels opened x₁).length = 7 := by decide +kernel

/-- **the tree view from `r`'s first move is well-formed**: the statement `TreeViewWF` of task
2.3 on this instance.  From the start state the kernel does not finish the check (finding in
`notes/mind.md`, Section 10). -/
theorem toy_treeView_wfB :
    ((reality (K := ℚ)).treeView opened (procProfile tieFirst) x₁).wfB = true := by
  decide +kernel

theorem toy_treeViewWF : (reality (K := ℚ)).TreeViewWF opened (procProfile tieFirst) x₁ :=
  fun _ _ _ => toy_treeView_wfB

/-- it has 144 leaves: the histories from `r`'s first move -/
theorem toy_treeView_leaves :
    ((reality (K := ℚ)).treeView opened (procProfile tieFirst) x₁).leaves.length = 144 := by
  decide +kernel

end Toy

end Mind

end SafeAgents
