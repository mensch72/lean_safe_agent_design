import Responsibility.Results.Cumulation
import Responsibility.Results.WeightedAgree

/-!
# Additivity forces diffusion (the sequential two-key case of F43)

`paper_v2/snippets/sec2_desiderata.md` (Groups): additivity across disjoint groups (GA)
"forces diffusion of responsibility".  The formal core is the sequential two-key situation,
which is the hand-over tree `GSMlimit.V`: the first agent (`false`) stops (safe) or goes on;
then the second agent (`true`) chooses safely or badly.  Harm needs both keys: going on and
the bad choice.  At the harmful outcome `o2`:

* the first agent is charged `1` by the load-and-shoot chain with (UFR) (`shooter_bad`);
* the pair is charged at most `1`: (IGC) makes it one agent, (Relabel) and (IND) merge the two
  nested decisions into one decision with deterministic outcomes, and (DetBound) bounds that
  by `1`;
* (GA) splits the pair's value between the two: so the second agent, whose deterministic
  choice decided the harm, is charged at most `0` (`GA_diffusion`), and exactly `0` for a
  nonnegative function.

So an additive function with these axioms gives the whole unit to one key holder and nothing
to the other; with a positive value for the second key holder they are inconsistent
(`no_GA_twoKeys`).  The argument needs only the superadditive half of (GA) for the two
singletons (`GPAdisj_diffusion`), so (GSA) is not involved.

odrsuw.t and eodpsuw.t avoid the dilemma by giving up (GA): both key holders and the pair get
`1` (`odrsuw_t_twoKeys`, `eodpsuw_t_twoKeys`); they also give up full (IGC).  What is *not* proved here:
F43's simultaneous two-key version (no (IND) merger applies there) and a version without
(DetBound).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Examples RF.ShootIAT GSMlimit Cumulation

namespace Diffusion

theorem union_univ : ({false} ∪ {true} : Finset Bool) = Finset.univ := by decide
theorem disj : Disjoint ({false} : Finset Bool) {true} := by decide

/-- the pair's value at the harmful outcome is at most `1`: (IGC), (Relabel), (IND) turn it
into the bad action of a single decision with deterministic outcomes -/
theorem pair_le_one (R : RF K) (hRel : R.Relabel) (hIGC : R.IGC) (hIND : R.IND) (hB : R.DetBound) :
    R.Rb S'' ag'' V ε' Finset.univ o2 ≤ 1 := by
  have h8 : R.Rb SgH' agH' TH' ε' Finset.univ vbad ≤ 1 :=
    hB SgH' agH' none childH' childH'_outcome ε' Finset.univ (Sum.inl 1)
  have e6 := (hIGC S'' ag'' V wfV ε' Finset.univ false true (Finset.mem_univ _)
    (Finset.mem_univ _) o2).1
  have e7 := (hRel S'' SgH φH φH_bij _ agH hagφ V wfV ε' Finset.univ qφ2).1
  rw [qφ2_back, R.Rb_cast agH ε' Finset.univ hVφ qφ2, qφ2_cast] at e7
  have e8 := (hIND INDfail.Sg 0 (.fin 0) agH wfTH wfTH' hH ε' Finset.univ rfl cH1 cH2 cH3 cH4 cH5
    vbad).1 rfl
  rw [vH2_back] at e8
  have e8' : R.Rb SgH' agH' TH' ε' Finset.univ vbad = R.Rb SgH agH TH ε' Finset.univ vH2 := e8
  rw [← e6, ← e7, ← e8']
  exact h8

end Diffusion

open Diffusion in
/-- **Additivity forces diffusion.**  With the load-and-shoot chain and (UFR), (IGC), (IND)
and (DetBound), the superadditive half of (GA) for the two key holders of the sequential
two-key situation charges the second key holder, whose deterministic choice decided the harm,
at most `0` at the harmful outcome -/
theorem GPAdisj_diffusion (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hU : R.UFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hIGC : R.IGC) (hIND : R.IND) (hB : R.DetBound)
    (hsup : R.Rb S'' ag'' V ε' {false} o2 + R.Rb S'' ag'' V ε' {true} o2 ≤
      R.Rb S'' ag'' V ε' ({false} ∪ {true}) o2) :
    R.Rb S'' ag'' V ε' {true} o2 ≤ 0 := by
  have h1 := shooter_bad R hO hRel hI hU hA hL hIOAci
  have h2 := pair_le_one R hRel hIGC hIND hB
  rw [union_univ] at hsup
  linarith

open Diffusion in
/-- the same with (GA) -/
theorem GA_diffusion (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hU : R.UFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hIGC : R.IGC) (hIND : R.IND) (hB : R.DetBound)
    (hGA : R.GA) : R.Rb S'' ag'' V ε' {true} o2 ≤ 0 :=
  GPAdisj_diffusion R hO hRel hI hU hA hL hIOAci hIGC hIND hB
    (hGA S'' ag'' V wfV ε' {false} {true} disj o2).1.ge

/-- the impossibility form: (GA) with the chain, (UFR), (IGC), (IND), (DetBound) and any
positive value of the decisive second key holder -/
theorem no_GA_twoKeys (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hU : R.UFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hIGC : R.IGC) (hIND : R.IND) (hB : R.DetBound)
    (hGA : R.GA) (hpos : 0 < R.Rb S'' ag'' V ε' {true} o2) : False :=
  absurd (GA_diffusion R hO hRel hI hU hA hL hIOAci hIGC hIND hB hGA) (not_le.2 hpos)

/-! ### odrsuw.t and eodpsuw.t give up (GA) here: `1, 1, 1` -/

theorem odrsuw_t_twoKeys : (odrsuw_t ℚ).Rb S'' ag'' V ε' {false} o2 = 1 ∧ (odrsuw_t ℚ).Rb S'' ag'' V ε' {true} o2 = 1 ∧
    (odrsuw_t ℚ).Rb S'' ag'' V ε' Finset.univ o2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem eodpsuw_t_twoKeys : (eodpsuw_t ℚ).Rb S'' ag'' V ε' {false} o2 = 1 ∧ (eodpsuw_t ℚ).Rb S'' ag'' V ε' {true} o2 = 1 ∧
    (eodpsuw_t ℚ).Rb S'' ag'' V ε' Finset.univ o2 = 1 := by
  have hc : (V (K := ℚ)).hasChance = false := by decide
  simp only [(eodpsuw_t_eq_odrsuw_t_of_noChance S'' ag'' V wfV hc ε' _ o2).1]
  exact odrsuw_t_twoKeys

end Responsibility
