import Trial.Rules.EndlessTargetReadingChain

/-!
# Arbitrary finite target-reading ladders: the scalar layer

A list of duration triples describes rooms from upstream to downstream.  The
last entry of a ladder is the edge value.  At a room, both the outside value
and the level read by the staying mixture are the value at its successor.
Consequently the room equations are explicit backward equations, not scalar
fixed-point equations.
-/

namespace SafeAgents.OpenHier.TargetReadingChainNLadder

open Set Function
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.TargetReadingChain

/-- The three durations at one room: leaving, and the two staying laws. -/
structure RoomDurations where
  d₀ : ℝ
  d₁ : ℝ
  d₂ : ℝ

/-- One explicit target-reading room equation.  The successor value `next` is
both the leaving value and the value whose level is read by the staying law. -/
noncomputable def targetStep (φ : ℝ → ℝ) (d : RoomDurations) (next : ℝ) : ℝ :=
  targetRoomMap φ (expFactor 1 d.d₀) (expFactor 1 d.d₁) (expFactor 1 d.d₂) next next

/-- The unique explicit value list, including the final edge value. -/
noncomputable def targetValues (φ : ℝ → ℝ) : List RoomDurations → ℝ → List ℝ
  | [], v => [v]
  | d :: ds, v =>
      let tail := targetValues φ ds v
      targetStep φ d (tail.headD v) :: tail

/-- The room-local recursion for a finite target-reading chain.  The edge
constructor fixes the last value to `v`; the room constructor reads the head of
the downstream ladder (or `v` when that downstream ladder is just the edge). -/
inductive TargetLadder (φ : ℝ → ℝ) (v : ℝ) : List RoomDurations → List ℝ → Prop where
  | edge : TargetLadder φ v [] [v]
  | room {d : RoomDurations} {ds : List RoomDurations} {w : ℝ} {ws : List ℝ} :
      TargetLadder φ v ds ws →
      w = targetStep φ d (ws.headD v) →
      TargetLadder φ v (d :: ds) (w :: ws)

/-- The cons case is precisely one target-reading room equation followed by the
downstream recursion. -/
theorem targetLadder_cons_iff {φ : ℝ → ℝ} {v w : ℝ} {d : RoomDurations}
    {ds : List RoomDurations} {ws : List ℝ} :
    TargetLadder φ v (d :: ds) (w :: ws) ↔
      w = targetStep φ d (ws.headD v) ∧ TargetLadder φ v ds ws := by
  constructor
  · intro h
    cases h with
    | room htail hw => exact ⟨hw, htail⟩
  · rintro ⟨hw, htail⟩
    exact .room htail hw

theorem targetLadder_edge_iff {φ : ℝ → ℝ} {v : ℝ} {ws : List ℝ} :
    TargetLadder φ v [] ws ↔ ws = [v] := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .edge

/-- The explicitly computed values solve every room equation. -/
theorem targetValues_ladder (φ : ℝ → ℝ) (ds : List RoomDurations) (v : ℝ) :
    TargetLadder φ v ds (targetValues φ ds v) := by
  induction ds with
  | nil => exact .edge
  | cons d ds ih =>
      exact .room ih rfl

/-- Existence for an arbitrary finite target-reading ladder.  No continuity or
contraction hypothesis is needed. -/
theorem targetLadder_exists (φ : ℝ → ℝ) (ds : List RoomDurations) (v : ℝ) :
    ∃ ws : List ℝ, TargetLadder φ v ds ws :=
  ⟨targetValues φ ds v, targetValues_ladder φ ds v⟩

/-- A ladder has one entry per room plus the edge. -/
theorem TargetLadder.length_eq {φ : ℝ → ℝ} {v : ℝ} {ds : List RoomDurations}
    {ws : List ℝ} (h : TargetLadder φ v ds ws) : ws.length = ds.length + 1 := by
  induction h with
  | edge => rfl
  | room _ _ ih => simp only [List.length_cons] at *; omega

/-- Every ladder includes its edge, hence is nonempty. -/
theorem TargetLadder.ne_nil {φ : ℝ → ℝ} {v : ℝ} {ds : List RoomDurations}
    {ws : List ℝ} (h : TargetLadder φ v ds ws) : ws ≠ [] := by
  intro hn
  have hl := h.length_eq
  rw [hn] at hl
  simp at hl

/-- The head of a nonempty positive list is positive, independently of the
fallback used by `List.headD`. -/
theorem headD_pos_of_ne_nil {ws : List ℝ} (hne : ws ≠ [])
    (hpos : ∀ w ∈ ws, 0 < w) (fallback : ℝ) : 0 < ws.headD fallback := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w ws => exact hpos w (by simp)

/-- One target-reading step preserves positivity. -/
theorem targetStep_pos {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {d : RoomDurations} (hd₀ : 0 ≤ d.d₀) (hd₁ : 0 ≤ d.d₁) (hd₂ : 0 ≤ d.d₂)
    {next : ℝ} (hnext : 0 < next) : 0 < targetStep φ d next :=
  targetRoomMap_pos hφ hd₀ hd₁ hd₂ hnext

/-- One target-reading step lies between `1` and its successor value. -/
theorem targetStep_mem_Icc {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {d : RoomDurations} (hd₀ : 0 ≤ d.d₀) (hd₁ : 0 ≤ d.d₁) (hd₂ : 0 ≤ d.d₂)
    {next : ℝ} (hnext : 0 < next) :
    targetStep φ d next ∈ Icc (min 1 next) (max 1 next) :=
  targetRoomMap_mem_Icc hφ hd₀ hd₁ hd₂ hnext

/-- Positive durations and edge value make every entry of a ladder positive. -/
theorem TargetLadder.pos {φ : ℝ → ℝ} {v : ℝ} {ds : List RoomDurations}
    {ws : List ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd : ∀ d ∈ ds, 0 ≤ d.d₀ ∧ 0 ≤ d.d₁ ∧ 0 ≤ d.d₂) (hv : 0 < v)
    (h : TargetLadder φ v ds ws) : ∀ w ∈ ws, 0 < w := by
  induction h with
  | edge =>
      intro w hw
      simp only [List.mem_singleton] at hw
      subst w
      exact hv
  | @room d ds w ws htail hw ih =>
      have hdhead : 0 ≤ d.d₀ ∧ 0 ≤ d.d₁ ∧ 0 ≤ d.d₂ := hd d (by simp)
      have hdtail : ∀ x ∈ ds, 0 ≤ x.d₀ ∧ 0 ≤ x.d₁ ∧ 0 ≤ x.d₂ := by
        intro x hx
        exact hd x (by simp [hx])
      have htailpos : ∀ x ∈ ws, 0 < x := ih hdtail
      have hnext : 0 < ws.headD v :=
        headD_pos_of_ne_nil htail.ne_nil htailpos v
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hw]
        exact targetStep_pos hφ hdhead.1 hdhead.2.1 hdhead.2.2 hnext
      · exact htailpos x hx

/-- Positive explicit ladders exist for probability-valued level laws. -/
theorem targetLadder_exists_positive {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (ds : List RoomDurations)
    (hd : ∀ d ∈ ds, 0 ≤ d.d₀ ∧ 0 ≤ d.d₁ ∧ 0 ≤ d.d₂) {v : ℝ} (hv : 0 < v) :
    ∃ ws : List ℝ, TargetLadder φ v ds ws ∧ ∀ w ∈ ws, 0 < w := by
  refine ⟨targetValues φ ds v, targetValues_ladder φ ds v, ?_⟩
  exact (targetValues_ladder φ ds v).pos hφ hd hv

/-- The backward equations determine the whole value list, including all room
values and the edge. -/
theorem targetLadder_unique {φ : ℝ → ℝ} {v : ℝ} {ds : List RoomDurations}
    {ws ws' : List ℝ} (h : TargetLadder φ v ds ws)
    (h' : TargetLadder φ v ds ws') : ws = ws' := by
  induction h generalizing ws' with
  | edge =>
      cases h'
      rfl
  | @room d ds w ws htail hw ih =>
      cases h' with
      | @room _ _ w' ws'' htail' hw' =>
          have ht : ws = ws'' := ih htail'
          subst ws''
          rw [hw, hw']

/-- Restrict a ladder to a downstream suffix.  The index may equal the number
of rooms, in which case this is just the edge ladder. -/
theorem TargetLadder.drop {φ : ℝ → ℝ} {v : ℝ} {ds : List RoomDurations}
    {ws : List ℝ} (h : TargetLadder φ v ds ws) :
    ∀ {i : ℕ}, i ≤ ds.length → TargetLadder φ v (ds.drop i) (ws.drop i) := by
  induction h with
  | edge =>
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst i
      exact .edge
  | @room d ds w ws htail hw ih =>
      intro i hi
      cases i with
      | zero => simpa using (TargetLadder.room htail hw)
      | succ i =>
          simp only [List.length_cons] at hi
          simpa using ih (i := i) (by omega)

/-- All three duration discounts at every room equal `δ`. -/
def HasConstantDiscounts (δ : ℝ) (ds : List RoomDurations) : Prop :=
  ∀ d ∈ ds, expFactor 1 d.d₀ = δ ∧ expFactor 1 d.d₁ = δ ∧ expFactor 1 d.d₂ = δ

/-- With constant level law and three equal discounts, a target-reading room is
the affine map with coefficient `δ / (2 - δ)`. -/
theorem targetStep_constant {φ : ℝ → ℝ} {q δ next : ℝ} (hφ : ∀ x, φ x = q)
    {d : RoomDurations}
    (hd : expFactor 1 d.d₀ = δ ∧ expFactor 1 d.d₁ = δ ∧ expFactor 1 d.d₂ = δ) :
    targetStep φ d next = 1 + (δ / (2 - δ)) * (next - 1) := by
  unfold targetStep targetRoomMap roomValueMap levelDiscount mixedDiscount
  simp only [hφ, hd.1, hd.2.1, hd.2.2]
  ring

/-- The head of a constant-discount ladder has the closed form
`1 + (δ / (2 - δ)) ^ n * (v - 1)`, where `n` is the number of rooms. -/
theorem TargetLadder.constant_head {φ : ℝ → ℝ} {q δ v : ℝ}
    (hφ : ∀ x, φ x = q) {ds : List RoomDurations} {ws : List ℝ}
    (h : TargetLadder φ v ds ws) :
    HasConstantDiscounts δ ds →
      ws.headD v = 1 + (δ / (2 - δ)) ^ ds.length * (v - 1) := by
  induction h with
  | edge => intro _; simp
  | @room d ds w ws htail hw ih =>
      intro hd
      have hdhead : expFactor 1 d.d₀ = δ ∧ expFactor 1 d.d₁ = δ ∧
          expFactor 1 d.d₂ = δ := hd d (by simp)
      have hdtail : HasConstantDiscounts δ ds := by
        intro x hx
        exact hd x (by simp [hx])
      change w = 1 + (δ / (2 - δ)) ^ (ds.length + 1) * (v - 1)
      rw [hw, targetStep_constant hφ hdhead, ih hdtail, pow_succ]
      ring

/-- Closed form at every room index `i ≤ n`, and also at the edge `i = n`.
The value is the head of the `i`-step downstream suffix. -/
theorem TargetLadder.constant_drop {φ : ℝ → ℝ} {q δ v : ℝ}
    (hφ : ∀ x, φ x = q) {ds : List RoomDurations} {ws : List ℝ}
    (h : TargetLadder φ v ds ws) (hd : HasConstantDiscounts δ ds)
    {i : ℕ} (hi : i ≤ ds.length) :
    (ws.drop i).headD v = 1 + (δ / (2 - δ)) ^ (ds.length - i) * (v - 1) := by
  have hdrop := h.drop hi
  have hdropδ : HasConstantDiscounts δ (ds.drop i) := by
    intro d hdmem
    exact hd d (List.mem_of_mem_drop hdmem)
  simpa only [List.length_drop] using hdrop.constant_head hφ hdropδ

/-- The explicit value list satisfies the same closed form at every suffix. -/
theorem targetValues_constant_drop {φ : ℝ → ℝ} {q δ v : ℝ}
    (hφ : ∀ x, φ x = q) (ds : List RoomDurations)
    (hd : HasConstantDiscounts δ ds) {i : ℕ} (hi : i ≤ ds.length) :
    ((targetValues φ ds v).drop i).headD v =
      1 + (δ / (2 - δ)) ^ (ds.length - i) * (v - 1) :=
  (targetValues_ladder φ ds v).constant_drop hφ hd hi

/-- The list computation specializes to the existing two-room target values,
ordered as upper room, lower room, edge. -/
theorem targetValues_two (φ : ℝ → ℝ) (dU₀ dU₁ dU₂ dL₀ dL₁ dL₂ v : ℝ) :
    targetValues φ [⟨dU₀, dU₁, dU₂⟩, ⟨dL₀, dL₁, dL₂⟩] v =
      [targetUpperValue φ dU₀ dU₁ dU₂ (targetLowerValue φ dL₀ dL₁ dL₂ v),
        targetLowerValue φ dL₀ dL₁ dL₂ v, v] := by
  rfl

end SafeAgents.OpenHier.TargetReadingChainNLadder
