import Trial.Mind.Belief

/-!
# Trial: perfect recall on route I with the view as the memory (plan task 5.2)

`perfectRecall_of_recordsView`: on the form of route I whose memory is the view, shown to the AI
player `r` alone, a sensor that shows `r` its own play gives `r` perfect recall and no
absent-mindedness from the start state with the empty memory.

The proof.  The memory at the end of a history is the view (`mem_endState_of_memoryOf`).  Equal
labels at two moves of `r` carry equal memories, hence equal views; equal views give equal own
records, because the sensor shows `r` its labels and actions (`recall_ownRecord_eq`).  The labels
at the moves of `r` along one history carry memories of different lengths
(`recall_decisionLabels`).  Neither the rank law nor well-formedness is used.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

/-- the own record of a history that starts with the move `m`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `G`: the form (its labels)
* `i`: the mover
* `m`: the first move
* `t`: the other moves

The result is: the record of `t`, with the label and the action of `m` in front if `i` owns `m`.
-/
theorem ownRecord_cons (G : EventGameForm S X K D) (i : S.M) (m : Move S X)
    (t : List (Move S X)) :
    G.ownRecord i (m :: t)
      = if S.owner m.e = i then (G.labelOf m, m.a) :: G.ownRecord i t else G.ownRecord i t := by
  by_cases h : S.owner m.e = i <;> simp [ownRecord, h]

/-- the decision labels of a history that starts with the move `m`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `G`: the form (its labels and menus)
* `who`: the movers considered
* `m`: the first move
* `t`: the other moves

The result is: the labels of `t`, with the label of `m` in front if `m` is a decision of `who`.
-/
theorem decisionLabels_cons (G : EventGameForm S X K D) (who : S.M → Bool) (m : Move S X)
    (t : List (Move S X)) :
    G.decisionLabels who (m :: t)
      = if G.isDecision who m.e m.y = true then G.labelOf m :: G.decisionLabels who t
        else G.decisionLabels who t := by
  cases h : G.isDecision who m.e m.y <;> simp [decisionLabels, h]

/-- a history with one more move at its end: the shorter list is a history, and the last move is
a move of the form from its end state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Zero K]`: the 0 of the weights
* `G`: the form
* `h`: the history without its last move
* `m`: the last move
* `x`: the start state

The result is: for all `h`, `m` and `x`, if `h ++ [m]` is a history from `x`, then `h` is one,
`m.src` is the end state of `h`, and `m` is a move of `G`. -/
theorem isHistory_snoc [Zero K] (G : EventGameForm S X K D) :
    ∀ (h : List (Move S X)) (m : Move S X) (x : X), G.IsHistory x (h ++ [m]) →
      G.IsHistory x h ∧ m.src = EventGameForm.endState x h ∧ G.IsMove m
  | [], _, _, ⟨hs, hm, _⟩ => ⟨trivial, by simpa [EventGameForm.endState] using hs, hm⟩
  | m₀ :: t, m, _, ⟨hs, hm₀, ht⟩ => by
    obtain ⟨h1, h2, h3⟩ := isHistory_snoc G t m m₀.dst ht
    exact ⟨⟨hs, hm₀, h1⟩, by rw [EventGameForm.endState_cons]; exact h2, h3⟩

/-- a name for the form in the statement of `perfectRecall_of_recordsView`: route I with the view
as the memory, shown to `r` alone (a device of the proof).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[DecidableEq Ω]`: the readings in the information states
* `G`: the form
* `r`: the AI player
* `see`: the sensor

The result is the form `augmentInfo G look updDraw updLand` on `X × List Ω`, where `look` shows the
memory to `r` alone, the draw keeps the memory and the landing appends the reading. -/
abbrev recallForm [DecidableEq Ω] (G : EventGameForm S X K D) (r : S.M) (see : Sensor S X Ω) :
    EventGameForm (S.withInfo (Option (List Ω))) (X × List Ω) K D :=
  augmentInfo G (fun i (μ : List Ω) => if i = r then some μ else none) (fun μ _ _ _ => μ)
    (fun μ e y a x' => μ ++ [see e y a x'])

/-- the sensor of `G` read on the states of route I (a device of the proof).

* `S`, `X`: the signature and the states of the underlying form
* `Ω`: the readings
* `[DecidableEq Ω]`: the readings in the information states
* `see`: the sensor on `X`

The result is the sensor `(e, y, a, x') ↦ see e y.1 a x'.1` over `S.withInfo (Option (List Ω))`. -/
def recallSensor [DecidableEq Ω] (see : Sensor S X Ω) :
    Sensor (S.withInfo (Option (List Ω))) (X × List Ω) Ω :=
  fun e y a x' => see e y.1 a x'.1

/-- on `recallForm` the second component is a memory that appends the reading.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights
* `[DecidableEq Ω]`: the readings in the information states
* `G`: the form
* `r`: the AI player
* `see`: the sensor

The result is `MemoryOf (recallForm G r see) (recallSensor see) Prod.snd (fun μ ω => μ ++ [ω])`. -/
theorem recall_memoryOf [Zero K] [DecidableEq Ω] (G : EventGameForm S X K D) (r : S.M)
    (see : Sensor S X Ω) :
    MemoryOf (recallForm G r see) (recallSensor see) Prod.snd (fun μ ω => μ ++ [ω]) := by
  intro m hm
  obtain ⟨-, h1, h2⟩ := (augmentInfo_isMove G _ _ _ m).1 hm
  exact ⟨h1, h2⟩

/-- `ownRecord_cons` on `recallForm`, with the owner read in `S`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[DecidableEq Ω]`: the readings in the information states
* `G`: the form
* `r`: the AI player
* `see`: the sensor
* `m`: the first move
* `t`: the other moves

The result is the equation of `ownRecord_cons` for the mover `r`. -/
theorem recall_ownRecord_cons [DecidableEq Ω] (G : EventGameForm S X K D) (r : S.M)
    (see : Sensor S X Ω) (m : Move (S.withInfo (Option (List Ω))) (X × List Ω))
    (t : List (Move (S.withInfo (Option (List Ω))) (X × List Ω))) :
    (recallForm G r see).ownRecord r (m :: t)
      = if S.owner m.e = r then
          ((recallForm G r see).labelOf m, m.a) :: (recallForm G r see).ownRecord r t
        else (recallForm G r see).ownRecord r t :=
  ownRecord_cons (recallForm G r see) r m t

/-- **equal views give equal own records**: two histories of `recallForm` from states with the
same memory and with the same view have the same own record of `r`, if the sensor shows `r` its
own play.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights
* `[DecidableEq Ω]`: the readings in the information states
* `G`: the form
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `hsee`: the sensor shows `r` its own play
* `h`, `h'`: the two histories
* `z`, `z'`: their start states

The result is: for all `h`, `h'`, `z`, `z'`, if `h` is a history from `z` and `h'` one from `z'`,
`z.2 = z'.2` and the views agree, then the own records of `r` agree. -/
theorem recall_ownRecord_eq [Zero K] [DecidableEq Ω] (G : EventGameForm S X K D) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (hsee : SeesOwnPlay G r see dec) :
    ∀ (h h' : List (Move (S.withInfo (Option (List Ω))) (X × List Ω))) (z z' : X × List Ω),
      (recallForm G r see).IsHistory z h → (recallForm G r see).IsHistory z' h' →
      z.2 = z'.2 → view (recallSensor see) h = view (recallSensor see) h' →
      (recallForm G r see).ownRecord r h = (recallForm G r see).ownRecord r h' := by
  intro h
  induction h with
  | nil =>
    intro h' z z' _ _ _ hv
    cases h' with
    | nil => rfl
    | cons m' t' => simp [view] at hv
  | cons m t ih =>
    intro h' z z' hh hh' hz hv
    cases h' with
    | nil => simp [view] at hv
    | cons m' t' =>
      obtain ⟨hs, hm, ht⟩ := hh
      obtain ⟨hs', hm', ht'⟩ := hh'
      obtain ⟨hy, hd⟩ := recall_memoryOf G r see m hm
      obtain ⟨hy', hd'⟩ := recall_memoryOf G r see m' hm'
      simp only [view, List.map_cons, List.cons.injEq] at hv
      obtain ⟨hρ, hv'⟩ := hv
      have hyy : m.y.2 = m'.y.2 := by rw [hy, hy', hs, hs', hz]
      have hdd : m.dst.2 = m'.dst.2 := by rw [hd, hd', hyy, hρ]
      have ih' := ih t' m.dst m'.dst ht ht' hdd hv'
      have k := hsee m.e m.y.1 m.a m.dst.1
      have hρ' : see m.e m.y.1 m.a m.dst.1 = see m'.e m'.y.1 m'.a m'.dst.1 := hρ
      rw [hρ', hsee m'.e m'.y.1 m'.a m'.dst.1] at k
      rw [recall_ownRecord_cons, recall_ownRecord_cons, ih']
      by_cases ho : S.owner m.e = r
      · by_cases ho' : S.owner m'.e = r
        · rw [ite_eq_left ho, ite_eq_left ho'] at k
          rw [ite_eq_left ho, ite_eq_left ho']
          simp only [Option.some.injEq, Prod.mk.injEq, EventGameForm.label,
            EventGameForm.infoAt] at k
          obtain ⟨⟨he, hi⟩, ha⟩ := k
          have hlab : (recallForm G r see).labelOf m = (recallForm G r see).labelOf m' := by
            show (m.e, (G.info (S.owner m.e) m.y.1, if S.owner m.e = r then some m.y.2 else none))
              = (m'.e, (G.info (S.owner m'.e) m'.y.1,
                  if S.owner m'.e = r then some m'.y.2 else none))
            rw [hi, he, hyy]
          rw [hlab, ha]
        · rw [ite_eq_left ho, ite_eq_right ho'] at k
          cases k
      · by_cases ho' : S.owner m'.e = r
        · rw [ite_eq_right ho, ite_eq_left ho'] at k
          cases k
        · rw [ite_eq_right ho, ite_eq_right ho']

/-- on `recallForm` mover `r` has perfect recall from the start state with the empty memory, if
the sensor shows `r` its own play.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights
* `[DecidableEq Ω]`: the readings in the information states
* `G`: the form
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `hsee`: the sensor shows `r` its own play
* `x₀`: the start state

The result is `(recallForm G r see).PerfectRecall (x₀, []) r`. -/
theorem recall_perfectRecall [Zero K] [DecidableEq Ω] (G : EventGameForm S X K D) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (hsee : SeesOwnPlay G r see dec)
    (x₀ : X) : (recallForm G r see).PerfectRecall (x₀, []) r := by
  intro h h' m m' hh hh' ho ho' hl
  obtain ⟨hH, hsrc, hm⟩ := isHistory_snoc _ h m _ hh
  obtain ⟨hH', hsrc', hm'⟩ := isHistory_snoc _ h' m' _ hh'
  have hM := recall_memoryOf G r see
  have e1 := mem_endState_of_memoryOf hM h _ hH
  have e2 := mem_endState_of_memoryOf hM h' _ hH'
  have a1 : m.y.2 = view (recallSensor see) h := by
    have := (hM m hm).1.trans ((congrArg Prod.snd hsrc).trans e1)
    simpa using this
  have a2 : m'.y.2 = view (recallSensor see) h' := by
    have := (hM m' hm').1.trans ((congrArg Prod.snd hsrc').trans e2)
    simpa using this
  have ho1 : S.owner m.e = r := ho
  have ho1' : S.owner m'.e = r := ho'
  have hl' : (m.e, (G.info (S.owner m.e) m.y.1, if S.owner m.e = r then some m.y.2 else none))
      = (m'.e, (G.info (S.owner m'.e) m'.y.1,
          if S.owner m'.e = r then some m'.y.2 else none)) := hl
  rw [ite_eq_left ho1, ite_eq_left ho1'] at hl'
  simp only [Prod.mk.injEq, Option.some.injEq] at hl'
  exact recall_ownRecord_eq G r see dec hsee h h' _ _ hH hH' rfl
    (by rw [← a1, ← a2]; exact hl'.2.2)

/-- along a history of `recallForm` the decision labels of `r` are distinct, and each carries a
memory at least as long as the memory at the start.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights
* `[DecidableEq Ω]`: the readings in the information states
* `G`: the form
* `r`: the AI player
* `see`: the sensor
* `h`: the history
* `z`: its start state

The result is: for every history `h` from `z`, the decision labels of `r` along `h` have no
repetition, and every one of them shows a memory `μ` with `z.2.length ≤ μ.length`. -/
theorem recall_decisionLabels [Zero K] [DecidableEq Ω] (G : EventGameForm S X K D) (r : S.M)
    (see : Sensor S X Ω) :
    ∀ (h : List (Move (S.withInfo (Option (List Ω))) (X × List Ω))) (z : X × List Ω),
      (recallForm G r see).IsHistory z h →
      ((recallForm G r see).decisionLabels (fun i => decide (i = r)) h).Nodup ∧
        ∀ l ∈ (recallForm G r see).decisionLabels (fun i => decide (i = r)) h,
          ∃ μ : List Ω, l.2.2 = some μ ∧ z.2.length ≤ μ.length := by
  intro h
  induction h with
  | nil =>
    intro z _
    simp [EventGameForm.decisionLabels]
  | cons m t ih =>
    intro z hh
    obtain ⟨hs, hm, ht⟩ := hh
    obtain ⟨hnd, hall⟩ := ih m.dst ht
    obtain ⟨hy, hd⟩ := recall_memoryOf G r see m hm
    have hyz : m.y.2 = z.2 := by rw [hy, hs]
    have hlen : m.dst.2.length = z.2.length + 1 := by rw [hd, hyz]; simp
    rw [decisionLabels_cons]
    split_ifs with hdc
    · have ho : S.owner m.e = r := by
        simp only [EventGameForm.isDecision, Bool.and_eq_true, decide_eq_true_eq] at hdc
        exact hdc.1.1
      have hlab : ((recallForm G r see).labelOf m).2.2 = some m.y.2 := by
        show (if S.owner m.e = r then some m.y.2 else none) = some m.y.2
        rw [ite_eq_left ho]
      refine ⟨List.nodup_cons.2 ⟨fun hin => ?_, hnd⟩, fun l hl => ?_⟩
      · obtain ⟨μ, hμ, hle⟩ := hall _ hin
        rw [hlab] at hμ
        have hμ' : m.y.2 = μ := Option.some.inj hμ
        rw [← hμ', hyz] at hle
        omega
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact ⟨m.y.2, hlab, le_of_eq (by rw [hyz])⟩
        · obtain ⟨μ, hμ, hle⟩ := hall l hl
          exact ⟨μ, hμ, by omega⟩
    · exact ⟨hnd, fun l hl => by
        obtain ⟨μ, hμ, hle⟩ := hall l hl
        exact ⟨μ, hμ, by omega⟩⟩

/-- proved (task 5.2): on route I, with the view as the memory, shown to `r` alone, and a
sensor that shows `r` its own play, `r` has perfect recall and is not absent-minded from the
start state with the empty memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights
* `[DecidableEq Ω]`: the readings in the memory
* `G`: the form
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `hsee`: the sensor shows `r` its own play
* `x₀`: the start state

The result is perfect recall of `r` and no absent-mindedness, both from
`(x₀, [])`. -/
theorem perfectRecall_of_recordsView [Zero K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (r : S.M) (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A))
    (hsee : SeesOwnPlay G r see dec) (x₀ : X) :
    (augmentInfo G (fun i (μ : List Ω) => if i = r then some μ else none) (fun μ _ _ _ => μ)
        (fun μ e y a x' => μ ++ [see e y a x'])).PerfectRecall (x₀, []) r ∧
      (augmentInfo G (fun i (μ : List Ω) => if i = r then some μ else none) (fun μ _ _ _ => μ)
        (fun μ e y a x' => μ ++ [see e y a x'])).NoAbsentMindedness (fun i => decide (i = r))
        (x₀, []) :=
  ⟨recall_perfectRecall G r see dec hsee x₀,
    fun h hh => (recall_decisionLabels G r see h _ hh).1⟩

end Mind
end SafeAgents
