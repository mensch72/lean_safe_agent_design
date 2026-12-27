import Trial.GoalFree.LowPowerTilt

/-!
# A mean of negative order after a seen lot: a bound of the loss from below, up to factors

`SureForm.core_loss`: let `R` be a positive function on the outcomes of a situation with
`∑_y ω_y R(y) = 1`, where `ω_y` is the number of options of `y` as a sure outcome. If the sum
`∑_y W_i(y)^α R(y)^(ρ/(1 + ρ))` is at least `z` for each plan `i`, `α = (1 − b ρ)/(1 + ρ)`, then the
loss `2^(−ρ X)` is at least `z^(1 + ρ)`, up to factors that grow with the number `E` of doublings
within which `R` and the chances lie, and up to a term for draws that fail. `LowPowerAbove.lean`
removes both.

**The proof.** After the situation a seen lot decides that the human can say one of `2^j` things,
more often so for larger `j`. In one part of what then happens the outcome `y` comes together with
the number `j` that makes up for the power of 2 of `exists_levels`: `j + k(y)` is constant
(`partAt`). In such a part all chances are bounded, so `SureForm.drawn_loss` applies to it, and
`sum_loss_parts` puts the parts together.

Definition: `partAt`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {b s ρ : ℝ}

/-- in the part `m` the outcome `y` with the ratio `2^(e(y))` comes together with a free choice
among `2^(E + m − e(y))` things, and there the plan says what it wants to say.

* `Ω`: the outcomes (implicit)
* `E`: a bound of the numbers `e(y)`
* `e`: the number of doublings of the ratio for each outcome
* `g`: what the plan says for each outcome and each size of the free choice
* `m`: the part
* `y`: the outcome

The result is the size of the free choice, as a power of 2, with what is said. -/
def partAt {Ω : Type} (E : ℕ) (e : Ω → ℕ) (g : Ω → ∀ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ)))
    (m : Fin (E + 1)) (y : Ω) : Σ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ)) :=
  ⟨⟨E + m - e y, by omega⟩, g y ⟨E + m - e y, by omega⟩⟩

/-- the parts are different.

* `hy`: `e y ≤ E`
* `h`: `GoalFree.partAt E e g m y = GoalFree.partAt E e g m' y`
* `Ω`: the outcomes (implicit)
* `E`: the bound (implicit)
* `e`: the number of doublings for each outcome (implicit)
* `g`: what the plan says (implicit)
* `y`: the outcome (implicit), with `hy`: its number of doublings is within the bound
* `m`, `m'`: two parts (implicit), with `h`: they agree at `y`

The result is the equation. -/
theorem partAt_inj {Ω : Type} {E : ℕ} {e : Ω → ℕ}
    {g : Ω → ∀ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ))} {y : Ω} (hy : e y ≤ E) {m m' : Fin (E + 1)}
    (h : partAt E e g m y = partAt E e g m' y) : m = m' := by
  have h1 := congrArg (fun w : Σ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ)) => (w.1 : ℕ)) h
  have h2 : E + m - e y = E + m' - e y := h1
  exact Fin.ext (by omega)

open Classical in
/-- **the parts together are a part of the law** of the outcome and what follows it.

* `hy`, `hW`, `hΓ`: `e y ≤ E`; `0 ≤ W y`; `0 < Γ`
* `h`: `c * V y * (2 ^ e y) ^ ρ ≤ W y`
* `ρ`: the number that fixes the order (implicit)
* `Ω`: the outcomes (implicit)
* `W`, `V`: the law and its part (implicit), with `hW`: not negative
* `E`: the bound (implicit)
* `e`: the number of doublings for each outcome (implicit)
* `c`: the constant (implicit)
* `Γ`: the sum of the weights of the sizes (implicit), with `hΓ`: positive
* `g`: what the plan says
* `y`: the outcome (implicit), with `hy`: `e y` is in the bound, `h`: the part of the law
* `w`: the size of the free choice, with what is said

The result is the inequality. -/
theorem sum_parts_le {Ω : Type} {W V : Ω → ℝ} {E : ℕ} {e : Ω → ℕ} {c Γ : ℝ}
    (hΓ : 0 < Γ) (g : Ω → ∀ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ))) {y : Ω}
    (hy : e y ≤ E) (hW : 0 ≤ W y) (h : c * V y * ((2 : ℝ) ^ e y) ^ ρ ≤ W y)
    (w : Σ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ))) :
    ∑ m : Fin (E + 1), c * ((2 : ℝ) ^ (E + m : ℕ)) ^ ρ / Γ
        * (V y * if w = partAt E e g m y then 1 else 0)
      ≤ W y * (((2 : ℝ) ^ (w.1 : ℕ)) ^ ρ / Γ * if w.2 = g y w.1 then 1 else 0) := by
  have r0 : 0 ≤ W y * (((2 : ℝ) ^ (w.1 : ℕ)) ^ ρ / Γ * if w.2 = g y w.1 then 1 else 0) := by
    refine mul_nonneg hW (mul_nonneg (by positivity) ?_)
    split_ifs <;> norm_num
  by_cases hm : ∃ m, w = partAt E e g m y
  · obtain ⟨m, rfl⟩ := hm
    rw [Finset.sum_eq_single m (fun m' _ hn => by
      rw [ite_eq_right fun hc => hn (partAt_inj hy hc).symm, mul_zero, mul_zero]) (by simp),
      ite_eq_left rfl]
    have e1 : (partAt E e g m y).2 = g y (partAt E e g m y).1 := rfl
    rw [ite_eq_left e1, mul_one, mul_one]
    have e2 : ((partAt E e g m y).1 : ℕ) + e y = E + m := by
      show E + m - e y + e y = E + m
      omega
    rw [← e2, pow_add, Real.mul_rpow (by positivity) (by positivity)]
    have p0 : 0 ≤ ((2 : ℝ) ^ ((partAt E e g m y).1 : ℕ)) ^ ρ / Γ := by positivity
    calc _ = c * V y * ((2 : ℝ) ^ e y) ^ ρ
          * (((2 : ℝ) ^ ((partAt E e g m y).1 : ℕ)) ^ ρ / Γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h p0
  · push Not at hm
    simp only [hm, ite_false, mul_zero, Finset.sum_const_zero]
    exact r0

/-- the calculation for one outcome in one part: with the bound of its chance and with its volume
the outcome contributes `ω R` times the ratio of the sizes.

* `hb`, `a0`, `B0`, `L0`, `Γ0`, `c0`, `n0`, `R0`: `0 ≤ b`; `0 < a`; `0 < B`; `0 < L`; `0 < Γ`; `0 <
  c`; `0 < n`; `0 < R`
* `b`, `ρ`: the exponent of the volumes and the number that fixes the order (implicit), with `hb`:
  the first is not negative
* `a`, `B`, `L`: the size of the free choice, the constant product of the sizes in the part, and
  `2^E` (implicit), with `a0`, `B0`, `L0`: positive
* `Γ`: the sum of the weights of the sizes (implicit), with `Γ0`: positive
* `c`: the constant `z^(1 + ρ)` (implicit), with `c0`: positive
* `n`: half the number of shares of the volume (implicit), with `n0`: positive
* `R`: the value of the function at the outcome (implicit), with `R0`: positive
* `ω`: the number of options of the outcome (implicit)

The result is the equation. -/
theorem part_term (hb : 0 ≤ b) {a B L Γ c n R ω : ℝ} (a0 : 0 < a) (B0 : 0 < B) (L0 : 0 < L)
    (Γ0 : 0 < Γ) (c0 : 0 < c) (n0 : 0 < n) (R0 : 0 < R) :
    ((2 * R * (B / (a * L)) ^ (1 - b * ρ) / c ^ b) ^ (1 / (1 + b))) ^ (1 + b)
      * ((a ^ ρ / Γ / (2 * n * (c / L ^ ρ * B ^ ρ / Γ / 2))) ^ (-b) * ω)
        = 2 * n ^ b * (ω * R) * (B / (a * L)) := by
  have t0 : 1 + b ≠ 0 := by positivity
  obtain ⟨l, hl⟩ : ∃ l, l = B / (a * L) := ⟨_, rfl⟩
  have l0 : 0 < l := hl ▸ div_pos B0 (mul_pos a0 L0)
  have cb : 0 < c ^ b := Real.rpow_pos_of_pos c0 _
  rw [← hl]
  have e1 : a ^ ρ / Γ / (2 * n * (c / L ^ ρ * B ^ ρ / Γ / 2)) = (n * c * l ^ ρ)⁻¹ := by
    have aρ : 0 < a ^ ρ := Real.rpow_pos_of_pos a0 _
    have Bρ : 0 < B ^ ρ := Real.rpow_pos_of_pos B0 _
    have Lρ : 0 < L ^ ρ := Real.rpow_pos_of_pos L0 _
    rw [hl, Real.div_rpow B0.le (mul_pos a0 L0).le, Real.mul_rpow a0.le L0.le]
    field_simp
  have p0 : 0 < 2 * R * l ^ (1 - b * ρ) / c ^ b := by positivity
  have k0 : 0 < n * c * l ^ ρ := by positivity
  rw [e1, ← Real.rpow_mul p0.le, one_div_mul_cancel t0, Real.rpow_one, Real.inv_rpow k0.le,
    Real.rpow_neg k0.le, inv_inv, Real.mul_rpow (mul_pos n0 c0).le (Real.rpow_nonneg l0.le _),
    Real.mul_rpow n0.le c0.le, ← Real.rpow_mul l0.le, mul_comm ρ b, Real.rpow_sub l0,
    Real.rpow_one]
  have lb : 0 < l ^ (b * ρ) := Real.rpow_pos_of_pos l0 _
  field_simp

/-- **if every plan has a sum of at least `z` with `R`, the loss is at least `z^(1 + ρ)`, up to
factors.**

* `h`, `h0`, `hr`, `hq`, `hS`, `hR`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean
  (-ρ) X`; `b * ρ < 1`; `S.Ok`; `∀ (y : S.Out), 0 < R y`
* `R1`: `∑ y, GoalFree.sureCount b s (S.vol y) (S.delay y) * R y = 1`
* `hE`, `z0`, `hF`: `∀ (y : S.Out), 1 ≤ 2 ^ E * R y`; `0 < z`; `0 < F`
* `hz`: `∀ i, z ≤ ∑ y, S.menu.law i y ^ ((1 - b * ρ) / (1 + ρ)) * R y ^ (ρ / (1 + ρ))`
* `hc`: `∀ i y, S.menu.law i y ≠ 0 → z ^ (1 + ρ) ≤ (2 ^ E) ^ ρ * S.menu.law i y`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hq`: `b ρ < 1`
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `R`: the function on the outcomes (implicit), with `hR`: positive, `R1`: its sum with the numbers
  of options is 1
* `E`: the number of doublings (implicit), with `hE`: a bound for `R` from below, `hc`: one for the
  chances that are not 0
* `z`: the bound of the sums (implicit), with `z0`: positive, `hz`: the bound for each plan
* `F`: the number that fixes how many draws there are (implicit), with `hF`: positive

The result is the inequality. The factor is a power of a number that is polynomial in `E` and `F`;
the last term is the one for draws that fail. -/
theorem SureForm.core_loss (h : SureForm X b s) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    (hq : b * ρ < 1) {S : Situation} (hS : S.Ok) {R : S.Out → ℝ} (hR : ∀ y, 0 < R y)
    (R1 : ∑ y, sureCount b s (S.vol y) (S.delay y) * R y = 1) {E : ℕ}
    (hE : ∀ y, 1 ≤ 2 ^ E * R y) {z : ℝ} (z0 : 0 < z)
    (hz : ∀ i, z ≤ ∑ y, S.menu.law i y ^ ((1 - b * ρ) / (1 + ρ)) * R y ^ (ρ / (1 + ρ)))
    (hc : ∀ i y, S.menu.law i y ≠ 0 → z ^ (1 + ρ) ≤ (2 ^ E) ^ ρ * S.menu.law i y) {F : ℕ}
    (hF : 0 < F) :
    z ^ (1 + ρ) * (1 + 2 ^ b * ((3 * F) ^ (1 + b) * (2 * (E + 1 : ℝ) ^ b * (4 * E + 1)))) ^ (-ρ) / 4
      ≤ 2 ^ (-ρ * X S) + (1 / 2 : ℝ) ^ (F * (1 - b * ρ))
        * ∑ j : Fin (2 * (2 * E) + 1), ((2 : ℝ) ^ (j : ℕ)) ^ ρ := by
  classical
  choose V k hV hk hle hcl using fun i => exists_levels h0 h.vol hq (hS.menu i) hR hE z0 (hz i)
    (hc i)
  obtain ⟨c, hc'⟩ : ∃ c, c = z ^ (1 + ρ) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc']; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 ^ E := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have Lρ : 0 < L ^ ρ := Real.rpow_pos_of_pos L0 _
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = ∑ j : Fin (2 * (2 * E) + 1), ((2 : ℝ) ^ (j : ℕ)) ^ ρ := ⟨_, rfl⟩
  have Γ0 : 0 < Γ := by
    rw [hΓ]
    exact Finset.sum_pos (fun j _ => by positivity) Finset.univ_nonempty
  simp only [← hc', ← hL] at hle hcl
  rw [← hc', ← hΓ]
  -- the lot of free choices that is added
  have ne : ∀ j : Fin (2 * (2 * E) + 1), Nonempty (Fin (2 ^ (j : ℕ))) := fun j =>
    ⟨⟨0, by positivity⟩⟩
  have t0 : ∀ j : Fin (2 * (2 * E) + 1), 0 < ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ := fun j => by positivity
  have t1 : ∑ j : Fin (2 * (2 * E) + 1), ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ = 1 := by
    rw [← Finset.sum_div, ← hΓ, div_self Γ0.ne']
  obtain ⟨T, hT⟩ : ∃ T : Situation, T = lot (fun j : Fin (2 * (2 * E) + 1) =>
    ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ) fun j => freeChoice (Fin (2 ^ (j : ℕ))) := ⟨_, rfl⟩
  have okT : T.Ok := hT ▸ ok_lot t0 t1 fun j => ok_freeChoice (Fin (2 ^ (j : ℕ)))
  have pT : (2 : ℝ) ^ (-ρ * X T) = (4 * E + 1) / Γ := by
    rw [hT, hr _ _ _ t0 t1 fun j => ok_freeChoice (Fin (2 ^ (j : ℕ)))]
    have e1 : ∀ j : Fin (2 * (2 * E) + 1), ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ
        * 2 ^ (-ρ * X (freeChoice (Fin (2 ^ (j : ℕ))))) = 1 / Γ := fun j => by
      have p0 : (0 : ℝ) < 2 ^ (j : ℕ) := by positivity
      rw [h.freeChoice_eq, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, two_rpow_mul_logb p0,
        Real.rpow_neg p0.le, div_mul_eq_mul_div, mul_inv_cancel₀ (Real.rpow_pos_of_pos p0 _).ne']
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  subst hT
  -- the parts
  obtain ⟨P, hP⟩ : ∃ P : S.menu.Opt × (S.Out → ∀ j : Fin (2 * (2 * E) + 1), Fin (2 ^ (j : ℕ))) →
      Fin (2 * E + 1) → S.Out × (Σ j : Fin (2 * (2 * E) + 1), Fin (2 ^ (j : ℕ))) → ℝ,
      P = fun i m ω => V i.1 ω.1 * if ω.2 = partAt (2 * E) (k i.1) i.2 m ω.1 then 1 else 0 :=
    ⟨_, rfl⟩
  have lawP : ∀ i m, IsLaw (P i m) := fun i m => by
    rw [hP]
    refine ⟨fun ω => mul_nonneg ((hV i.1).1 _) (ite_nonneg zero_le_one le_rfl), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (hV i.1).2
  have le2 : ∀ (i : S.menu.Opt × (S.Out → ∀ j : Fin (2 * (2 * E) + 1), Fin (2 ^ (j : ℕ))))
      (ω : S.Out × (Σ j : Fin (2 * (2 * E) + 1), Fin (2 ^ (j : ℕ)))),
      ∑ m : Fin (2 * E + 1), c / L ^ ρ * ((2 : ℝ) ^ (2 * E + m : ℕ)) ^ ρ / Γ * P i m ω
        ≤ (S.andThen (lot (fun j : Fin (2 * (2 * E) + 1) => ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ)
          fun j => freeChoice (Fin (2 ^ (j : ℕ))))).menu.law i ω := fun i ω => by
    rw [hP]
    refine (sum_parts_le Γ0 i.2 (hk i.1 ω.1) ((hS.menu i.1).1 _) (c := c / L ^ ρ) ?_ ω.2).trans
      (le_of_eq ?_)
    · have e := hle i.1 ω.1
      rw [Real.div_rpow (by positivity) L0.le] at e
      refine (le_of_eq ?_).trans e
      ring
    · show _ = S.menu.law i.1 ω.1 * (((2 : ℝ) ^ (ω.2.1 : ℕ)) ^ ρ / Γ
        * (pickOne (Fin (2 ^ (ω.2.1 : ℕ)))).law (i.2 ω.1 ω.2.1) ω.2.2)
      by_cases h : ω.2.2 = i.2 ω.1 ω.2.1
      · rw [ite_eq_left h, h, pickOne_law_self]
      · rw [ite_eq_right h, pickOne_law_ne h]
  have okA := hS.andThen okT
  obtain ⟨q, hq'⟩ : ∃ q : Fin (2 * E + 1) → ℝ, q = fun m : Fin (2 * E + 1) =>
    c / L ^ ρ * ((2 : ℝ) ^ (2 * E + (m : ℕ))) ^ ρ / Γ / 2 := ⟨_, rfl⟩
  have q0 : ∀ m, 0 < q m := fun m => by
    rw [hq']
    show 0 < c / L ^ ρ * ((2 : ℝ) ^ (2 * E + m : ℕ)) ^ ρ / Γ / 2
    positivity
  have q2 : ∑ m, 2 * q m ≤ 1 := by
    obtain ⟨i⟩ := (S.andThen (lot (fun j : Fin (2 * (2 * E) + 1) => ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ)
      fun j => freeChoice (Fin (2 ^ (j : ℕ))))).menu.ne
    have h : ∑ ω, ∑ m : Fin (2 * E + 1), c / L ^ ρ * ((2 : ℝ) ^ (2 * E + m : ℕ)) ^ ρ / Γ
        * P i m ω ≤ 1 :=
      (Finset.sum_le_sum fun ω _ => le2 i ω).trans (le_of_eq (okA.menu i).2)
    rw [Finset.sum_comm] at h
    simp only [← Finset.mul_sum, (lawP i _).2, mul_one] at h
    rw [hq']
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) h
    ring
  have q1 : ∑ m, q m ≤ 1 / 2 := by
    rw [← Finset.mul_sum] at q2
    linarith
  have leP : ∀ i ω, ∑ m, q m * P i m ω ≤ (S.andThen (lot (fun j : Fin (2 * (2 * E) + 1) =>
      ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ) fun j => freeChoice (Fin (2 ^ (j : ℕ))))).menu.law i ω :=
    fun i ω => by
      refine (Finset.sum_le_sum fun m _ => ?_).trans (le2 i ω)
      refine mul_le_mul_of_nonneg_right ?_ ((lawP i m).1 ω)
      rw [hq']
      exact half_le_self (by positivity)
  have parts := sum_loss_parts h.shared h0 hr okA q0 (by linarith) lawP leP
  rw [h.shared.oneAfterOther _ _ hS okT, mul_add, Real.rpow_add two_pos, pT] at parts
  -- the number of options in each part
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 1 + 2 ^ b * ((3 * F) ^ (1 + b) * (2 * (E + 1 : ℝ) ^ b
    * (4 * E + 1))) := ⟨_, rfl⟩
  have bn := h.vol
  have H1 : 1 ≤ H := by
    rw [hH]
    exact le_add_of_nonneg_right (by positivity)
  have H0 : 0 < H := one_pos.trans_le H1
  rw [← hH]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = (1 / 2 : ℝ) ^ (F * (1 - b * ρ)) := ⟨_, rfl⟩
  have φ0 : 0 < φ := hφ ▸ Real.rpow_pos_of_pos (by norm_num) _
  rw [← hφ]
  have each : ∀ m : Fin (2 * E + 1), (H * 2 ^ (E + (m : ℕ))) ^ (-ρ) - φ
      ≤ 2 ^ (-ρ * X (partOf (S.andThen (lot (fun j : Fin (2 * (2 * E) + 1) =>
        ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ) fun j => freeChoice (Fin (2 ^ (j : ℕ))))) q P m)) :=
    fun m => by
      obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 ^ (2 * E + (m : ℕ)) := ⟨_, rfl⟩
      have B0 : 0 < B := by rw [hB]; positivity
      have cb : 0 < c ^ b := Real.rpow_pos_of_pos c0 _
      have G0 : ∀ ω : S.Out × (Σ j : Fin (2 * (2 * E) + 1), Fin (2 ^ (j : ℕ))),
          0 < 2 * R ω.1 * (B / (2 ^ (ω.2.1 : ℕ) * L)) ^ (1 - b * ρ) / c ^ b := fun ω => by
        have := hR ω.1
        positivity
      have t : 0 < 1 + b := by linarith
      have d := h.drawn_loss h0 hr hq (ok_partOf okA q0 lawP m)
        (g := fun ω : S.Out × (Σ j : Fin (2 * (2 * E) + 1), Fin (2 ^ (j : ℕ))) =>
          (2 * R ω.1 * (B / (2 ^ (ω.2.1 : ℕ) * L)) ^ (1 - b * ρ) / c ^ b) ^ (1 / (1 + b)))
        (fun ω => Real.rpow_pos_of_pos (G0 ω) _) (fun i ω => ?_) hF
      · rw [← hφ] at d
        refine sub_le_iff_le_add.2 (le_trans ?_ d)
        have F0 : (0 : ℝ) ≤ 3 * F := by positivity
        have n0 : (0 : ℝ) < E + 1 := by positivity
        have term : ∀ ω : S.Out × (Σ j : Fin (2 * (2 * E) + 1), Fin (2 ^ (j : ℕ))),
            (3 * F * (2 * R ω.1 * (B / (2 ^ (ω.2.1 : ℕ) * L)) ^ (1 - b * ρ) / c ^ b)
              ^ (1 / (1 + b))) ^ (1 + b)
              * sureCount b s (S.vol ω.1 * (((2 : ℝ) ^ (ω.2.1 : ℕ)) ^ ρ / Γ * 1)
                / ((Fintype.card (Fin (2 * E + 1)) + 1) * q m)) (S.delay ω.1 + 0)
            = (3 * F) ^ (1 + b) * (2 * (E + 1 : ℝ) ^ b * (sureCount b s (S.vol ω.1) (S.delay ω.1)
              * R ω.1) * (B / (2 ^ (ω.2.1 : ℕ) * L))) := fun ω => by
          have a0 : (0 : ℝ) < 2 ^ (ω.2.1 : ℕ) := by positivity
          have C0 : 0 < ((2 : ℝ) ^ (ω.2.1 : ℕ)) ^ ρ / Γ
              / (2 * (E + 1 : ℝ) * (c / L ^ ρ * B ^ ρ / Γ / 2)) := by positivity
          have e1 : S.vol ω.1 * (((2 : ℝ) ^ (ω.2.1 : ℕ)) ^ ρ / Γ * 1)
              / ((Fintype.card (Fin (2 * E + 1)) + 1) * q m)
              = ((2 : ℝ) ^ (ω.2.1 : ℕ)) ^ ρ / Γ / (2 * (E + 1 : ℝ) * (c / L ^ ρ * B ^ ρ / Γ / 2))
                * S.vol ω.1 := by
            rw [hq', hB, Fintype.card_fin]
            push_cast
            rw [show (2 * (E : ℝ) + 1 + 1) = 2 * (E + 1) by ring]
            ring
          rw [e1, add_zero, sureCount_smul (hS.vol ω.1) C0,
            Real.mul_rpow F0 (Real.rpow_nonneg (G0 ω).le _), mul_assoc,
            part_term bn a0 B0 L0 Γ0 c0 n0 (hR ω.1)]
        have total : ∑ ω : S.Out × (Σ j : Fin (2 * (2 * E) + 1), Fin (2 ^ (j : ℕ))),
            (3 * F * (2 * R ω.1 * (B / (2 ^ (ω.2.1 : ℕ) * L)) ^ (1 - b * ρ) / c ^ b)
              ^ (1 / (1 + b))) ^ (1 + b)
              * sureCount b s (S.vol ω.1 * (((2 : ℝ) ^ (ω.2.1 : ℕ)) ^ ρ / Γ * 1)
                / ((Fintype.card (Fin (2 * E + 1)) + 1) * q m)) (S.delay ω.1 + 0)
            = (3 * F) ^ (1 + b) * (2 * (E + 1 : ℝ) ^ b * (4 * E + 1)) * 2 ^ (E + (m : ℕ)) := by
          rw [Finset.sum_congr rfl fun ω _ => term ω, ← Finset.mul_sum, Fintype.sum_prod_type]
          have inner : ∀ y : S.Out, ∑ w : (Σ j : Fin (2 * (2 * E) + 1), Fin (2 ^ (j : ℕ))),
              2 * (E + 1 : ℝ) ^ b * (sureCount b s (S.vol y) (S.delay y) * R y)
                * (B / (2 ^ (w.1 : ℕ) * L))
              = 2 * (E + 1 : ℝ) ^ b * ((4 * E + 1) * 2 ^ (E + (m : ℕ)))
                * (sureCount b s (S.vol y) (S.delay y) * R y) := fun y => by
            rw [Fintype.sum_sigma]
            have e : ∀ j : Fin (2 * (2 * E) + 1), ∑ _ : Fin (2 ^ (j : ℕ)), 2 * (E + 1 : ℝ) ^ b
                * (sureCount b s (S.vol y) (S.delay y) * R y) * (B / (2 ^ (j : ℕ) * L))
                = 2 * (E + 1 : ℝ) ^ b * (sureCount b s (S.vol y) (S.delay y) * R y)
                  * 2 ^ (E + (m : ℕ)) := fun j => by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB, hL]
              push_cast
              have : (2 : ℝ) ^ (2 * E + (m : ℕ)) = 2 ^ E * 2 ^ (E + (m : ℕ)) := by
                rw [← pow_add]
                congr 1
                omega
              rw [this]
              field_simp
            rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
          rw [Finset.sum_congr rfl fun y _ => inner y, ← Finset.mul_sum, R1]
          ring
        have two1 : (1 : ℝ) ≤ 2 ^ (E + (m : ℕ)) := one_le_pow₀ one_le_two
        refine Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith)
        · refine add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun ω _ => mul_nonneg (Real.rpow_nonneg (mul_nonneg F0
              (Real.rpow_nonneg (G0 ω).le _)) _) (sureCount_pos ((ok_partOf okA q0 lawP m).vol ω)
                _).le))
        · refine le_trans (le_of_eq (congrArg (fun x => 1 + 2 ^ b * x) total)) ?_
          rw [hH, add_mul, one_mul]
          exact add_le_add two1 (le_of_eq (by ring))
      · show P i m ω ≤ _
        simp only [hP]
        split_ifs with hω
        · rw [mul_one]
          have e2 : (ω.2.1 : ℕ) + k i.1 ω.1 = 2 * E + m := by
            have := hk i.1 ω.1
            rw [hω]
            show 2 * E + m - k i.1 ω.1 + k i.1 ω.1 = 2 * E + m
            omega
          have e3 : B / (2 ^ (ω.2.1 : ℕ) * L) = 2 ^ k i.1 ω.1 / L := by
            rw [hB, ← e2, pow_add]
            field_simp
          have v0 := (hV i.1).1 ω.1
          have e4 : V i.1 ω.1 = (V i.1 ω.1 ^ (1 + b)) ^ (1 / (1 + b)) := by
            rw [← Real.rpow_mul v0, mul_one_div_cancel t.ne', Real.rpow_one]
          rw [e3, e4]
          refine Real.rpow_le_rpow (Real.rpow_nonneg v0 _) ?_ (one_div_pos.2 t).le
          rw [le_div_iff₀ cb]
          exact hcl i.1 ω.1
        · rw [mul_zero]
          exact (Real.rpow_pos_of_pos (G0 ω) _).le
  -- the sum over the parts
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 ^ (-ρ * X S) := ⟨_, rfl⟩
  have x0 : 0 < x := hx ▸ Real.rpow_pos_of_pos two_pos _
  rw [← hx] at parts ⊢
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = c * H ^ (-ρ) := ⟨_, rfl⟩
  have u0 : 0 < u := hu ▸ mul_pos c0 (Real.rpow_pos_of_pos H0 _)
  have one : ∀ m, u / Γ / 2 - q m * φ ≤ q m * ((H * 2 ^ (E + (m : ℕ))) ^ (-ρ) - φ) := fun m => by
    rw [mul_sub]
    refine sub_le_sub_right (le_of_eq ?_) _
    have p0 : (0 : ℝ) < 2 ^ (E + (m : ℕ)) := by positivity
    have e : (2 : ℝ) ^ (2 * E + (m : ℕ)) = L * 2 ^ (E + (m : ℕ)) := by
      rw [hL, ← pow_add]
      congr 1
      omega
    have pρ : 0 < ((2 : ℝ) ^ (E + (m : ℕ))) ^ ρ := Real.rpow_pos_of_pos p0 _
    rw [hq']
    show u / Γ / 2 = c / L ^ ρ * ((2 : ℝ) ^ (2 * E + (m : ℕ))) ^ ρ / Γ / 2
      * (H * 2 ^ (E + (m : ℕ))) ^ (-ρ)
    rw [e, Real.mul_rpow L0.le p0.le, Real.mul_rpow H0.le p0.le, Real.rpow_neg p0.le, hu]
    field_simp
  have total := ((Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => (one m).trans
    (mul_le_mul_of_nonneg_left (each m) (q0 m).le))).trans parts
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul] at total
  push_cast at total
  have q3 : (∑ m, q m) * φ ≤ 1 / 2 * φ := mul_le_mul_of_nonneg_right q1 φ0.le
  have m1 : (2 * (E : ℝ) + 1) * u / 2 ≤ x * (4 * E + 1) + φ * Γ / 2 := by
    have h1 : (2 * (E : ℝ) + 1) * (u / Γ / 2) ≤ x * ((4 * E + 1) / Γ) + 1 / 2 * φ := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 Γ0.le
    have e1 : (2 * (E : ℝ) + 1) * (u / Γ / 2) * Γ = (2 * E + 1) * u / 2 := by field_simp
    have e2 : (x * ((4 * (E : ℝ) + 1) / Γ) + 1 / 2 * φ) * Γ = x * (4 * E + 1) + φ * Γ / 2 := by
      field_simp
    rwa [e1, e2] at h2
  have E0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have E1 : (0 : ℝ) < 4 * E + 1 := by positivity
  have f0 : 0 < φ * Γ := mul_pos φ0 Γ0
  refine le_of_mul_le_mul_left ?_ E1
  have g1 : 0 ≤ (E : ℝ) * (φ * Γ) := mul_nonneg E0 f0.le
  nlinarith

end GoalFree

end SafeAgents
