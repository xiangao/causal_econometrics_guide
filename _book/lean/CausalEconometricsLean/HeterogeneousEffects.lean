import Mathlib
import CausalEconometricsLean.SmokingCessation

namespace CausalEconometrics.HeterogeneousEffects

/-- Equation 3 gives exactly the residual least-squares loss at any
candidate effect, whenever the residualized treatment is nonzero. -/
theorem pseudoLoss (y d candidate : ℝ) (hd : d ≠ 0) :
    d^2 * (y/d-candidate)^2 = (y-d*candidate)^2 := by
  field_simp

/-- At fixed X with true nuisances, write the residualized outcome as
v*tau + u. Under score orthogonality the excess loss is the squared
effect error multiplied by conditional residual treatment variation. -/
theorem excessRisk {ι : Type*} [Fintype ι] (w u v : ι → ℝ) (tau candidate : ℝ)
    (orth : ∑ i, w i * (u i*v i) = 0) :
    (∑ i, w i * (u i + v i*tau - v i*candidate)^2) - (∑ i, w i * u i^2) =
      (tau-candidate)^2 * ∑ i, w i*v i^2 := by
  rw [← Finset.sum_sub_distrib]
  have expand (i : ι) :
      w i * (u i + v i*tau - v i*candidate)^2 - w i*u i^2 =
      (tau-candidate)^2 * (w i*v i^2) + (2*(tau-candidate))*(w i*(u i*v i)) := by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, orth, mul_zero, add_zero]

/-- At one binary-treatment profile, solve the R-learner population score
with fixed working nuisance predictions. -/
theorem fittedRTargetGap (p q m₁ m₀ fitted θ : ℝ) (lo : 0 < p) (hi : p < 1) :
    let m := p*m₁ + (1-p)*m₀
    let τ := m₁-m₀
    p*(1-q)*(m₁-fitted-(1-q)*θ) + (1-p)*(-q)*(m₀-fitted-(-q)*θ) = 0 ↔
      θ - τ = (q-p)*((fitted-m)-(q-p)*τ)/(p*(1-p)+(q-p)^2) := by
  intro m τ
  have pos : 0 < p*(1-p)+(q-p)^2 := add_pos_of_pos_of_nonneg
    (mul_pos lo (sub_pos.mpr hi)) (sq_nonneg _)
  rw [eq_div_iff pos.ne']
  dsimp [m,τ]
  constructor <;> intro h <;> linarith only [h]

/-- In the chapter's policy example the expected net gain is positive
precisely above one half; both actions tie at the boundary. -/
theorem policyThreshold (x : ℝ) : 0 < (1+2*x)-2 ↔ 1/2 < x := by constructor <;> intro h <;> linarith

/-- For uniform X₁ and a cutoff c in [0,1], withholding treatment
below c saves 1-2x relative to treating everyone. The resulting
shortfall from the best threshold is exactly its squared cutoff error. -/
theorem thresholdValue (c : ℝ) (_hc : c ∈ Set.Icc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..c, (1-2*x)) = 1/4 - (c-1/2)^2 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x : ℝ => 2*x) (continuous_const.intervalIntegrable ..) ((continuous_const.mul continuous_id).intervalIntegrable ..),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [sub_zero, smul_eq_mul, mul_one, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true]
  ring

/-- The optimal population improvement over treating everyone in the
chapter's simulation. -/
theorem oracleGain : (∫ x in (0:ℝ)..(1/2:ℝ), (1-2*x)) = 1/4 := by
  rw [thresholdValue _ (by constructor <;> norm_num)]
  norm_num

/-- Under the simulation's uniform effect modifier and increasing true
CATE, the population mean effect on a rank interval equals 1+a+b. -/
theorem oracleRankMean (a b : ℝ) (h : a < b) :
    (∫ x in a..b, (1+2*x))/(b-a) = 1+a+b := by
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => (1:ℝ))
    (g := fun x : ℝ => 2*x) (continuous_const.intervalIntegrable ..)
    ((continuous_const.mul continuous_id).intervalIntegrable ..),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul,mul_one]
  apply (div_eq_iff (sub_ne_zero.mpr h.ne')).mpr
  ring

theorem oracleQuintileMean (k : Fin 5) :
    (∫ x in ((k.val : ℝ)/5)..(((k.val : ℝ)+1)/5), (1+2*x))*5 =
      (6+2*(k.val : ℝ))/5 := by
  have mean := oracleRankMean ((k.val : ℝ)/5) (((k.val : ℝ)+1)/5) (by linarith)
  have width : ((k.val : ℝ)+1)/5-(k.val : ℝ)/5 = 1/5 := by ring
  rw [width] at mean
  linarith

/-- In a finite covariate stratum, the second-stage squared loss for
the DR pseudo-outcome targets the conditional effect plus product bias.
q is the probability actually used after clipping. -/
theorem drLearnerRisk {I : Type*} [Fintype I] (w a y : I → ℝ)
    (p q m₁ m₀ f₁ f₀ candidate : ℝ) (hq : 0 < q) (hu : q < 1)
    (mass : ∑ i, w i = 1)
    (treated : ∑ i, w i*(a i*(y i-f₁)) = p*(m₁-f₁))
    (control : ∑ i, w i*((1-a i)*(y i-f₀)) = (1-p)*(m₀-f₀)) :
    let score := fun i => f₁-f₀ + a i*(y i-f₁)/q - (1-a i)*(y i-f₀)/(1-q)
    let target := m₁-m₀ + (p-q)*((m₁-f₁)/q+(m₀-f₀)/(1-q))
    (∑ i, w i*(score i-candidate)^2) - (∑ i, w i*(score i-target)^2) =
      (candidate-target)^2 := by
  intro score target
  have mean : ∑ i, w i*score i = target := by
    simp only [score,mul_sub,mul_add,mul_div_assoc',Finset.sum_sub_distrib,
      Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,mass,one_mul,treated,control]
    simp only [mul_sub,Finset.sum_sub_distrib] at treated control
    rw [treated,control]
    dsimp [target]
    rw [← mul_sub, ← mul_sub]
    linarith [SmokingCessation.scoreBias p q m₁ m₀ f₁ f₀ hq hu]
  rw [← Finset.sum_sub_distrib]
  have ex i : w i*(score i-candidate)^2 - w i*(score i-target)^2 =
      w i*score i*(2*(target-candidate)) + w i*(candidate^2-target^2) := by ring
  simp_rw [ex]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,mean,mass]
  ring

/-- Chapter 9 crossed X-learner weights. The control-arm pseudo-effect
imputes the treated mean, and vice versa. s0 and s1 are the two
second-stage deviations from their respective pseudo-outcome means. -/
theorem xLearnerError (q m1 m0 f1 f0 s0 s1 : ℝ) :
    q*(f1-m0+s0) + (1-q)*(m1-f0+s1) - (m1-m0) =
      q*(f1-m1) - (1-q)*(f0-m0) + q*s0 + (1-q)*s1 := by ring

/-- For repeated fits at one profile, let v0,v1 be the arm estimators'
mean squared errors and c their uncentered cross moment. This identity
gives the loss from using a specified blend, including the propensity. -/
theorem xLearnerBlendRisk (v0 v1 c q : ℝ) (distinct : 0 < v0+v1-2*c) :
    let best := (v1-c)/(v0+v1-2*c)
    let risk := fun w : ℝ => w^2*v0 + (1-w)^2*v1 + 2*w*(1-w)*c
    risk q - risk best = (v0+v1-2*c)*(q-best)^2 := by
  dsimp only
  field_simp [distinct.ne']
  ring

/-- The chapter's Pearson comparison controls one component of squared
effect error. sd values use the same normalized masses as the means. -/
theorem effectPredictionMSE {I : Type*} [Fintype I] (w f t : I → ℝ)
    (mf mt sf st rho : ℝ) (mass : ∑ i, w i = 1)
    (cf : ∑ i, w i*(f i-mf) = 0) (ct : ∑ i, w i*(t i-mt) = 0)
    (vf : ∑ i, w i*(f i-mf)^2 = sf^2) (vt : ∑ i, w i*(t i-mt)^2 = st^2)
    (cov : ∑ i, w i*(f i-mf)*(t i-mt) = rho*sf*st) :
    (∑ i, w i*(f i-t i)^2) = (mf-mt)^2 + (sf-st)^2 + 2*sf*st*(1-rho) := by
  have expand i : w i*(f i-t i)^2 =
      w i*(f i-mf)^2 + w i*(t i-mt)^2 - (w i*(f i-mf)*(t i-mt))*2 +
      (w i*(f i-mf))*(2*(mf-mt)) - (w i*(t i-mt))*(2*(mf-mt)) + w i*(mf-mt)^2 := by ring
  simp_rw [expand]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    mass,cf,ct,vf,vt,cov]
  ring

open MeasureTheory

/-- A group selected by the true effect maximizes the group mean at fixed
positive mass. Fractional membership accommodates ties at the cutoff. -/
theorem oracleGroupUpper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (τ top group : Ω → ℝ) (cut mass : ℝ) (hm : 0 < mass)
    (it : Integrable top μ) (ig : Integrable group μ)
    (yt : Integrable (fun x => top x * τ x) μ)
    (yg : Integrable (fun x => group x * τ x) μ)
    (equal : (∫ x, top x ∂μ) = ∫ x, group x ∂μ)
    (ordered : ∀ᵐ x ∂μ, 0 ≤ (top x - group x)*(τ x - cut)) :
    (∫ x, group x * τ x ∂μ)/mass ≤ (∫ x, top x * τ x ∂μ)/mass := by
  apply div_le_div_of_nonneg_right _ hm.le
  have good := integral_nonneg_of_ae ordered
  simp_rw [show ∀ x, (top x-group x)*(τ x-cut) =
    (top x*τ x-group x*τ x) - (top x-group x)*cut from fun x => by ring] at good
  have left : Integrable (fun x => top x*τ x-group x*τ x) μ := yt.sub yg
  have right : Integrable (fun x => (top x-group x)*cut) μ := (it.sub ig).mul_const cut
  rw [integral_sub left right, integral_sub yt yg, integral_mul_const,
    integral_sub it ig, equal, sub_self, zero_mul, sub_zero] at good
  linarith

/-- With a per-unit treatment cost, thresholding a fitted effect loses
at most the weighted absolute error of the effect predictions. -/
theorem thresholdPolicyRegret {I : Type*} [Fintype I] (w effect fitted : I → ℝ)
    (cost : ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (max (effect i - cost) 0 -
      (if cost < fitted i then effect i - cost else 0))) ≤
    ∑ i, w i * |effect i - fitted i| := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  by_cases truth : cost ≤ effect i <;> by_cases pred : cost < fitted i
  · simp [pred, max_eq_left (sub_nonneg.mpr truth)]
  · rw [if_neg pred, max_eq_left (sub_nonneg.mpr truth),
        abs_of_nonneg (sub_nonneg.mpr ((le_of_not_gt pred).trans truth))]
    linarith
  · rw [if_pos pred, max_eq_right (by linarith),
        abs_of_nonpos (by linarith)]
    linarith
  · simp [pred, max_eq_right (show effect i - cost ≤ 0 by linarith)]

end CausalEconometrics.HeterogeneousEffects
namespace CausalEconometrics.HeterogeneousEffects
/-- A pseudo-outcome with zero error moments on the projection features
has exactly the same squared-loss comparisons as the true effects. -/
theorem effectProjectionLoss {I K : Type*} [Fintype I] [Fintype K]
    (w tau score : I → ℝ) (x : I → K → ℝ) (b c : K → ℝ)
    (center : ∀ k, ∑ i, w i*(score i-tau i)*x i k = 0) :
    let pred := fun (d : K → ℝ) i => ∑ k, x i k*d k
    ∑ i, w i*((score i-pred b i)^2-(score i-pred c i)^2) =
      ∑ i, w i*((tau i-pred b i)^2-(tau i-pred c i)^2) := by
  intro pred
  have orth (d : K → ℝ) : ∑ i, w i*(score i-tau i)*pred d i = 0 := by
    dsimp [pred]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, center, zero_mul, Finset.sum_const_zero]
  have each (i : I) : w i*((score i-pred b i)^2-(score i-pred c i)^2) =
      w i*((tau i-pred b i)^2-(tau i-pred c i)^2) +
      2*(w i*(score i-tau i)*pred c i-w i*(score i-tau i)*pred b i) := by ring
  simp_rw [each, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, orth]
  ring
end CausalEconometrics.HeterogeneousEffects
namespace CausalEconometrics.HeterogeneousEffects
/-- For a duplicated predictor, every transfer between its coefficients
preserves predictions and the entire weighted projection objective. -/
theorem duplicateProjectionFeature {I : Type*} [Fintype I]
    (w tau other x z : I → ℝ) (same : ∀ i, x i = z i) (b c shift : ℝ) :
    (∀ i, other i+(b+shift)*x i+(c-shift)*z i = other i+b*x i+c*z i) ∧
    ∑ i, w i*(tau i-(other i+(b+shift)*x i+(c-shift)*z i))^2 =
      ∑ i, w i*(tau i-(other i+b*x i+c*z i))^2 := by
  have pred (i : I) : other i+(b+shift)*x i+(c-shift)*z i = other i+b*x i+c*z i := by
    rw [same i]; ring
  exact ⟨pred, by simp_rw [pred]⟩
end CausalEconometrics.HeterogeneousEffects
namespace CausalEconometrics.HeterogeneousEffects
open MeasureTheory
/-- Expected gain over treating all from a rectangular control leaf:
width is its probability along the remaining independent uniform axes. -/
theorem uniformControlLeafGain (lo hi width : ℝ) :
    width * (∫ x in lo..hi, (1-2*x)) =
      width*(hi-lo)*(1-lo-hi) := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x : ℝ => 2*x)
    (continuous_const.intervalIntegrable ..) ((continuous_const.mul continuous_id).intervalIntegrable ..),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring
end CausalEconometrics.HeterogeneousEffects
namespace CausalEconometrics.HeterogeneousEffects
/-- Within a firm, centering the heterogeneous treatment contribution leaves
a slope numerator weighted by the untreated share on treated periods. -/
theorem withinFirmEffectNumerator {I : Type*} [Fintype I]
    (w effect : I → ℝ) (share meanSignal : ℝ)
    (binary : ∀ i, w i*w i = w i) (center : ∑ i, (w i-share) = 0) :
    (∑ i, (w i-share)*(w i*effect i-meanSignal)) =
      (1-share)*∑ i, w i*effect i := by
  have each (i : I) : (w i-share)*(w i*effect i-meanSignal) =
      (1-share)*(w i*effect i)-(w i-share)*meanSignal := by
    linear_combination effect i * binary i
  simp_rw [each, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, center]
  ring
/-- A leaf's available oracle gain integrates only positive savings.
This bounds either fitted action, even for leaves crossing the threshold. -/
theorem leafOracleGainBound (lo hi width : ℝ) (h : lo ≤ hi) (hw : 0 ≤ width)
    (control : Bool) :
    (if control then width*(hi-lo)*(1-lo-hi) else 0) ≤
      width * (∫ x in lo..hi, max (1-2*x) 0) := by
  have cont : Continuous (fun x : ℝ => 1-2*x) := by fun_prop
  have peak : Continuous (fun x : ℝ => max (1-2*x) 0) := cont.max continuous_const
  cases control
  · simp only [Bool.false_eq_true,if_false]
    exact mul_nonneg hw (intervalIntegral.integral_nonneg h (fun _ _ => le_max_right ..))
  · simp only [if_true, ← uniformControlLeafGain]
    apply mul_le_mul_of_nonneg_left _ hw
    exact intervalIntegral.integral_mono_on h (cont.intervalIntegrable ..)
      (peak.intervalIntegrable ..) (fun _ _ => le_max_left ..)

/-- Recursive population gain of an axis-aligned tree. The last width
is the product of the leaf's side lengths outside the effect coordinate. -/
inductive PolicyTreeGain : ℝ → ℝ → ℝ → ℝ → Prop where
  | leaf (lo hi width : ℝ) (control : Bool) :
      PolicyTreeGain lo hi width (if control then width*(hi-lo)*(1-lo-hi) else 0)
  | splitEffect {lo hi width cut a b} (left : lo ≤ cut) (right : cut ≤ hi)
      (l : PolicyTreeGain lo cut width a) (r : PolicyTreeGain cut hi width b) :
      PolicyTreeGain lo hi width (a+b)
  | splitOther {lo hi u v a b} (hu : 0 ≤ u) (hv : 0 ≤ v)
      (l : PolicyTreeGain lo hi u a) (r : PolicyTreeGain lo hi v b) :
      PolicyTreeGain lo hi (u+v) (a+b)

theorem treeOracleGainBound {lo hi width gain : ℝ}
    (tree : PolicyTreeGain lo hi width gain) (h : lo ≤ hi) (hw : 0 ≤ width) :
    gain ≤ width * (∫ x in lo..hi, max (1-2*x) 0) := by
  induction tree with
  | leaf lo hi width control => exact leafOracleGainBound lo hi width h hw control
  | splitEffect left right l r il ir =>
    have peak : Continuous (fun x : ℝ => max (1-2*x) 0) := by fun_prop
    have both := add_le_add (il left hw) (ir right hw)
    rwa [← mul_add, intervalIntegral.integral_add_adjacent_intervals
      (peak.intervalIntegrable ..) (peak.intervalIntegrable ..)] at both
  | splitOther hu hv l r il ir =>
    rw [add_mul]
    exact add_le_add (il h hu) (ir h hv)

/-- In a paired comparison of binary policies, the raw second moment uses
only the rows where their recommendations differ. Centering uses all rows. -/
theorem pairedPolicyDispersion {I : Type*} [Fintype I] (left right : I → Bool)
    (control treated : I → ℝ) :
    let diff := fun i => (if left i then treated i else control i) -
      (if right i then treated i else control i)
    let n : ℝ := Fintype.card I
    ∀ avg : ℝ, (∑ i, diff i) = n*avg →
      (∑ i, (diff i-avg)^2) =
        (∑ i ∈ Finset.univ.filter (fun i => left i ≠ right i), (treated i-control i)^2) -
        n*avg^2 := by
  intro diff n avg total
  have square (i) : diff i^2 = if left i ≠ right i then (treated i-control i)^2 else 0 := by
    cases hl : left i <;> cases hr : right i <;> simp [diff,hl,hr] <;> ring
  simp_rw [show ∀ i, (diff i-avg)^2 = diff i^2 - 2*diff i*avg + avg^2 by intro; ring]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,total]
  simp_rw [square]
  rw [Finset.sum_filter]
  simp [n]
  ring

end CausalEconometrics.HeterogeneousEffects
