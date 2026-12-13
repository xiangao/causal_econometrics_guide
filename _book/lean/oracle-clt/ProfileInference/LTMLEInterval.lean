import ProfileInference.LTMLEFit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

open ATT Influence

/-- The two columns of the stacked fit are an intercept and a
treatment indicator. d₀ and d₁ are derivatives of the inverse logit.
u and v solve the two information equations for one observation. -/
theorem stacked {d₀ d₁ b q u v : ℝ}
    (intercept : (d₀+d₁)*u + d₁*v = b+q)
    (slope : d₁*u + d₁*v = q) (r : ℝ) :
    r*d₀*u = r*b ∧ r*d₁*(u+v) = r*q ∧
      r*((d₁-d₀)*u + d₁*v) = r*q - r*b := by
  have e : d₀*u = b := by linarith
  constructor
  · rw [mul_assoc,e]
  constructor
  · rw [mul_assoc,mul_add,slope]
  rw [sub_mul,sub_add_eq_add_sub,slope,e,mul_sub]

theorem centeredSE (n : ℕ) (T C : ℕ → ℝ) (t c : ℝ) :
    scoreSE n (fun i => (T i-t)-(C i-c)) = scoreSE n (fun i => T i-C i) := by
  simp_rw [show ∀ i, (T i-t)-(C i-c) = (T i-C i)-(t-c) by intro; ring]
  exact LMTP.shiftSE _ _ _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → Record} {f g : Predictions Ω}

/-- An interval from the paired influence rows, including a possible
numerical residual in each targeting equation. -/
theorem interval (data : Sample P population U)
    (a : Rates U P true f) (b : Rates U P false g) (q : ℝ) (hq : 0 ≤ q) :
    let T := arm U true f
    let C := arm U false g
    let D := fun n i ω =>
      (T.validation n i ω - avg T.prediction n ω) - (C.validation n i ω - avg C.prediction n ω)
    WaldLimits P (LMTP.contrast T C) (fun n ω => scoreSE n (fun i => D n i ω))
      (3/2) (Real.sqrt benchmark) q := by
  intro T C D
  have eq : LMTP.influence T C (3/2) = oracle := funext pairedRow
  have se : (fun n ω => scoreSE n (fun i => D n i ω)) =
      fun n ω => scoreSE n (fun i => LMTP.paired T C n i ω) := by
    funext n ω
    exact centeredSE n (fun i => T.validation n i ω) (fun i => C.validation n i ω) _ _
  rw [se]
  apply LMTP.pairedInterval data (accuracy a) (accuracy b) _ _ _ positive _ q hq
  all_goals rw [eq]
  all_goals first | exact oracleMeas | exact oracleLp | exact oracleMean | exact oracleVariance

end
end CausalEconometrics.LTMLE
