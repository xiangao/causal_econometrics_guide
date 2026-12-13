import ProfileInference.PanelDesign

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

/-- grf continuous-treatment score. d and y are the two demeaned
observations. q, m, a and h are the fixed working fits. -/
def continuousScore (d y q m a h : ℝ) := a + (d-q)/h*(y-m-a*(d-q))

def drift (r q m a h : ℝ) :=
  ((a-slope r)*(h-v) + q*(m-outcomeMean r) - a*q^2)/h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D R : Ω → ℝ} {r : ℝ}

/-- The conditional moments derived for a within-firm covariate r. -/
structure Moments (P : Measure Ω) (D R : Ω → ℝ) (r : ℝ) : Prop where
  di : Integrable D P
  ri : Integrable R P
  si : Integrable (fun t => (D t)^2) P
  ci : Integrable (fun t => D t*R t) P
  treatment : ∫ t, D t ∂P = 0
  outcome : ∫ t, R t ∂P = outcomeMean r
  variance : ∫ t, (D t)^2 ∂P = v
  cross : ∫ t, D t*R t ∂P = v*slope r

namespace Moments
variable (M : Moments P D R r)
include M

theorem scoreMeanAt (q m a h : ℝ) (pos : 0 < h) :
    (∫ t, continuousScore (D t) (R t) q m a h ∂P) = slope r + drift r q m a h := by
  have e (t) : continuousScore (D t) (R t) q m a h =
      (a+(q*m-a*q^2)/h) + ((2*a*q-m)*D t + (-q)*R t +
        (D t*R t + (-a)*(D t)^2))/h := by
    unfold continuousScore
    field_simp
    ring
  have l := M.di.const_mul (2*a*q-m)
  have k := M.ri.const_mul (-q)
  have j := M.si.const_mul (-a)
  have s := (l.add k).add (M.ci.add j)
  simp_rw [e]
  erw [integral_add (integrable_const _) (s.div_const _),integral_div,
    integral_add (l.add k) (M.ci.add j),integral_add l k,integral_add M.ci j,
    integral_const_mul,integral_const_mul,integral_const_mul,M.treatment,M.outcome,
    M.cross,M.variance,integral_const,probReal_univ,one_smul]
  unfold drift
  field_simp
  ring

theorem correctFirstStage (m a : ℝ) :
    (∫ t, continuousScore (D t) (R t) 0 m a v ∂P) = slope r := by
  rw [M.scoreMeanAt _ _ _ _ vPos]
  simp [drift]

theorem correctSlope (m h : ℝ) (pos : 0 < h) :
    (∫ t, continuousScore (D t) (R t) 0 m (slope r) h ∂P) = slope r := by
  rw [M.scoreMeanAt _ _ _ _ pos]
  simp [drift]

omit [IsProbabilityMeasure P] in
theorem normalEquation (a m : ℝ) :
    (∫ t, D t*(R t-m-a*D t) ∂P) = v*(slope r-a) := by
  have e (t) : D t*(R t-m-a*D t) = D t*R t - m*D t - a*(D t)^2 := by ring
  have j := M.di.const_mul m
  simp_rw [e]
  erw [integral_sub (M.ci.sub j) (M.si.const_mul a),integral_sub M.ci j,
    integral_const_mul,integral_const_mul,M.cross,M.treatment,M.variance]
  ring

omit [IsProbabilityMeasure P] in
theorem uniqueSlope (a m : ℝ) :
    (∫ t, D t*(R t-m-a*D t) ∂P) = 0 ↔ a = slope r := by
  rw [M.normalEquation,mul_eq_zero,or_iff_right vPos.ne',sub_eq_zero,eq_comm]

end Moments

end
end CausalEconometrics.Panel
