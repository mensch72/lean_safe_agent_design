# S3TH, round 2: step G6 (weights on actions) and the variant of (Cap) of G5

Branch `wave12-a`. New files (0 `sorry`): `SafeAgents/Power/Axioms/CountAct.lean` (library),
`Trial/Power/CountAct.lean`, `Trial/Power/CountRandCap.lean`. No existing Lean file edited.
Round 1's report corrected (its point 2 now names `AxiomG5CapZ`).

## Reading of G6
On the kernel of one contribution: a goal "the action of volume `v`, then the state of mass
`p`", aimed at with the discounted probability `q`, contributes `W v p · q^ζ`; volumes and
masses in `(0, 1]`, as in `AxiomW2`.

## Meanings for review (`Trial/Power/CountAct.lean`, `Trial/Power/CountRandCap.lean`)
    def AxiomG6ActSplit (θ ζ : ℝ) (W : ℝ → ℝ) : Prop :=
      ∀ v₁ v₂ q : ℝ, 0 < v₁ → 0 < v₂ → v₁ + v₂ ≤ 1 → 0 < q → q ≤ 1 →
        W (v₁ + v₂) * q ^ ζ =
          W v₁ * (q * (v₁ / (v₁ + v₂)) ^ θ) ^ ζ + W v₂ * (q * (v₂ / (v₁ + v₂)) ^ θ) ^ ζ
    noncomputable def actKernel (ζ p₀ v p q : ℝ) : ℝ := (v * p / p₀) ^ (1 - ζ) * q ^ ζ
    def AxiomG5CapZ R a ζ : as `AxiomG5Cap`, with `waitMean (fun d => a ^ (ζ * d))`
`θ` is the share exponent: the copy `i` of a split action is reached with `q (vᵢ/v)^θ`. At
`θ = 1` the human does not tell the copies apart and the tie rule of ruling 64 chooses by
volume; at `θ = 0` the human can aim at a copy. The readings stand side by side (ruling 109).

## Items
- proved `weightTheorem_two` (`SafeAgents/Power/Axioms/CountAct.lean`, library names only):
  `W ≥ 0` on `(0,1]²`, `W 1 p₀ = 1`, `AxiomW2 ζ` in the volume at every mass and in the mass
  at the unit volume ⇒ `W v p = (v p / p₀)^(1 − ζ)`.
- proved `actSplit_one_iff`: `AxiomG6ActSplit 1 ζ W ↔ AxiomW2Binary ζ W` (Trial/…/CountAct).
- proved `copy_rpow` (helper) and `actSplit_iff`: `W ≥ 0` on `(0,1]` ∧ `AxiomG6ActSplit θ ζ W`
  ⇔ `∃ c ≥ 0, W v = c v^(1 − θζ)` on `(0,1]`. This is the family the splitting axioms allow:
  the exponent of the weight is `1 − θζ`.
- proved `actSplit_form`: with `W 1 = 1`, `W v = v^(1 − θζ)`; exponent `1 − ζ` at `θ = 1`
  (volumes of ruling 64), exponent 1 at `θ = 0`.
- proved `actKernel_forced`: the split at `θ = 1` at every mass, (W2) in the mass at the unit
  volume, `W ≥ 0`, `W 1 p₀ = 1` ⇒ `W v p · q^ζ = actKernel ζ p₀ v p q`: the kernel
  `(Ψ_h(a) Ψ(x′)/p₀)^(1−ζ) q^ζ` of the note is the one these axioms force.
- proved `actKernel_unit`: at the unit volume the kernel is that of G2 (compatibility).
- proved `eventRule_capZ`, `eventRule_of_capZ` (`0 < a < 1`, `ζ > 0`): Sure ∧ `AxiomG5CapZ`
  characterise the event rule (`Trial/Power/CountRandCap.lean`); given Sure, (Chance) and this
  variant say the same.
- open: G6 on models (actions with volumes are not in any model type; the count rule with
  goals "action, then state" is not built); "unit weights give G5" is proved only on the
  kernel (`actKernel_unit`), not for random waits; whether goals are pairs (action, state) or
  states only (by hand: with states only and the tie rule of ruling 64, `q` is unchanged by a
  split, so the split puts no condition on a weight); weights on humans at level P (Split):
  not touched; several robots on models: not touched.

## Checks
    leancheck SafeAgents/Power/Axioms/CountAct.lean: rc=0 errors=0 warnings=0
    leancheck Trial/Power/CountAct.lean: rc=0 errors=0 warnings=0
    leancheck Trial/Power/CountRandCap.lean: rc=0 errors=0 warnings=0
    lake build of the three modules: completed successfully
    weightTheorem_two, actSplit_iff, actKernel_forced, eventRule_of_capZ:
      [propext, Classical.choice, Quot.sound]

## To merge
`SafeAgents/Power.lean`: `import SafeAgents.Power.Axioms.CountAct`. `Trial.lean`:
`import Trial.Power.CountAct`, `import Trial.Power.CountRandCap`. `NAMES.md`:
`weightTheorem_two`; after review `AxiomG6ActSplit`, `actKernel`, `AxiomG5CapZ`.
Note, Section 5.6, proposed status (not edited by me): "Proved on the kernel (wave 12,
`CountAct.lean`): the split of an action with share exponent `θ` gives the weight
`c v^(1 − θζ)` (`actSplit_iff`); with the volumes of ruling 64 (`θ = 1`) and (W2) in the mass
the kernel is `(v p/p₀)^(1 − ζ) q^ζ` (`actKernel_forced`). Models with weighted actions are
not built."

## Points for the user's review
1. Which `θ` reads the split of an action: 1 (ruling 64, copies chosen by volume) gives
   `1 − ζ`; 0 (copies can be aimed at) gives a weight linear in the volume.
2. Volumes are taken in `(0, 1]` like masses; the normalisation is at the unit volume.
