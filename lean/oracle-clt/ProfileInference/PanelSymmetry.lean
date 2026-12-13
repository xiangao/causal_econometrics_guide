import ProfileInference.PanelGaussian

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

def propensity (f : Firm) := Real.sigmoid (3/10*f.1 + 3/4*f.2)
def k (f : Firm) := propensity f * (1-propensity f)
def averageK := ∫ f, k f ∂firms

def covariate (z : Profile) (j : Time) := z.1.1 + 3/10*z.2 j
def tau (z : Profile) (j : Time) := 1/2 + covariate z j
def dev (i : Time) (u : Shocks) := 3/10*(u i-bar u.ofLp)
def hidden (z : Profile) := z.1.1 + 3/10*bar z.2.ofLp
def slope (r : ℝ) := 1/2 + 3/4*r

theorem propFlip (f : Firm) : propensity (-f.1,-f.2) = 1 - propensity f := by
  unfold propensity
  dsimp only
  rw [show 3/10*(-f.1)+3/4*(-f.2) = -(3/10*f.1+3/4*f.2) by ring,Real.sigmoid_neg]

theorem kFlip (z : Profile) : k (flip z).1 = k z.1 := by
  change k (-z.1.1,-z.1.2) = _
  rw [k,propFlip,k]
  ring

theorem kPos (f : Firm) : 0 < k f :=
  mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))

theorem kUnit (f : Firm) : |k f| ≤ 1 := by
  rw [abs_of_pos (kPos f)]
  have h : 0 < propensity f := Real.sigmoid_pos _
  have l : propensity f < 1 := Real.sigmoid_lt_one _
  exact (mul_le_of_le_one_right h.le (by linarith : 1-propensity f ≤ 1)).trans l.le

theorem kMeas : Measurable k := by
  have h : Continuous propensity := by unfold propensity; fun_prop
  exact h.measurable.mul (measurable_const.sub h.measurable)

theorem kInt : Integrable k firms :=
  (integrable_const (1:ℝ)).mono' kMeas.aestronglyMeasurable
    (Eventually.of_forall fun f => by rw [Real.norm_eq_abs]; exact kUnit f)

theorem averageKPos : 0 < averageK := by
  apply (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun f => (kPos f).le) kInt).mpr
  rw [show Function.support k = Set.univ by ext f; simp [Function.mem_support,(kPos f).ne']]
  simp

theorem hiddenFlip (z : Profile) : hidden (flip z) = -hidden z := by
  change -z.1.1 + 3/10*bar (reflectMean z.2).ofLp = _
  rw [meanFlip,hidden]
  ring

theorem devFlip (i : Time) (z : Profile) : dev i (flip z).2 = dev i z.2 := by
  change dev i (reflectMean z.2) = _
  rw [dev,meanFlip,dev]
  change 3/10*(z.2 i - 2*bar z.2.ofLp - -bar z.2.ofLp) = _
  ring

theorem withinX (i : Time) (z : Profile) : within (covariate z) i = dev i z.2 := by
  simp [within,bar,covariate,dev,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem signalAt (i : Time) (z : Profile) :
    localSlope (tau z) i = slope (dev i z.2) + hidden z := by
  simp [localSlope,within,bar,tau,covariate,slope,dev,hidden,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem varAt (f : Firm) : varianceAt 5 (propensity f) = 4/5*k f := by
  norm_num [varianceAt,k]
  ring

theorem hiddenOrthogonal (b : ℝ → ℝ) (i : Time) :
    ∫ z, b (dev i z.2)*k z.1*hidden z ∂profiles = 0 := by
  apply oddZero
  intro z
  rw [devFlip,kFlip,hiddenFlip,mul_neg]

end
end CausalEconometrics.Panel
