import ProfileInference.PanelSymmetry

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

def v := 4/5*averageK

theorem vPos : 0 < v := mul_pos (by norm_num) averageKPos

theorem devMeas (i : Time) : Measurable (dev i) := by
  unfold dev bar
  fun_prop

theorem coordinate (i : Time) : Integrable (fun u : Shocks => u i) shocks :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp IsGaussian.integrable_id

theorem barInt : Integrable (fun u : Shocks => bar u.ofLp) shocks :=
  (integrable_finsetSum Finset.univ (fun i _ => coordinate i)).div_const _

theorem devInt (i : Time) : Integrable (dev i) shocks :=
  ((coordinate i).sub barInt).const_mul _

theorem devMean (i : Time) : ∫ u, dev i u ∂shocks = 0 := by
  have zero (j : Time) : (∫ u : Shocks, u j ∂shocks) = 0 := by
    change (∫ u, EuclideanSpace.proj (𝕜 := ℝ) j (id u) ∂shocks) = 0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (IsGaussian.integrable_id (μ := shocks))]
    simp [integral_id_stdGaussian,shocks]
  unfold dev
  rw [integral_const_mul,integral_sub (coordinate i) barInt,zero]
  simp only [bar,integral_div,integral_finsetSum _ (fun j _ => coordinate j)]
  simp [zero]

theorem slopeMean (i : Time) : ∫ u, slope (dev i u) ∂shocks = 1/2 := by
  unfold slope
  rw [integral_add (integrable_const _) ((devInt i).const_mul _),integral_const_mul,devMean]
  simp

theorem hiddenInt : Integrable hidden profiles :=
  ((IsGaussian.integrable_id (μ := normal)).comp_fst normal |>.comp_fst shocks).add
    ((barInt.comp_snd firms).const_mul _)

variable (b : BLP.OOB.Column ℝ) (i : Time)

theorem testInt {g : Profile → ℝ} (h : Integrable g profiles) :
    Integrable (fun z => b.x (dev i z.2)*g z) profiles :=
  h.bdd_mul (c := 1) ((b.mx.comp ((devMeas i).comp measurable_snd)).aestronglyMeasurable)
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact b.unit _)

theorem testK {g : Profile → ℝ} (h : Integrable g profiles) :
    Integrable (fun z => k z.1 * (b.x (dev i z.2)*g z)) profiles :=
  (testInt b i h).bdd_mul (c := 1) (kMeas.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact kUnit _)

/-- The profile-conditional assignment variance is random. After
conditioning only on the demeaned covariate the variance is constant. -/
theorem localVariance :
    (∫ z, b.x (dev i z.2)*varianceAt 5 (propensity z.1) ∂profiles) =
      v * ∫ u, b.x (dev i u) ∂shocks := by
  have e (z : Profile) : b.x (dev i z.2)*varianceAt 5 (propensity z.1) =
      4/5*(k z.1 * b.x (dev i z.2)) := by rw [varAt]; ring
  simp_rw [e,integral_const_mul]
  rw [integral_prod_mul k (fun u => b.x (dev i u)),v,averageK,mul_assoc]

/-- This is the conditional covariance identity tested against every
bounded measurable function of the observed within-firm covariate. -/
theorem localMoment :
    (∫ z, b.x (dev i z.2)*(varianceAt 5 (propensity z.1)*localSlope (tau z) i) ∂profiles) =
      v * ∫ u, b.x (dev i u)*slope (dev i u) ∂shocks := by
  have m : Integrable (fun u => slope (dev i u)) shocks :=
    (integrable_const _).add ((devInt i).const_mul _)
  have a := testK b i (m.comp_snd firms)
  have h := testK b i hiddenInt
  have zero : ∫ z, k z.1 * (b.x (dev i z.2)*hidden z) ∂profiles = 0 := by
    simp_rw [show ∀ x y z : ℝ, x*(y*z) = y*x*z by intros; ring]
    exact hiddenOrthogonal b.x i
  have e (z : Profile) :
      b.x (dev i z.2)*(varianceAt 5 (propensity z.1)*localSlope (tau z) i) =
      4/5*(k z.1*(b.x (dev i z.2)*slope (dev i z.2)) +
        k z.1*(b.x (dev i z.2)*hidden z)) := by
    rw [varAt,signalAt]
    ring
  simp_rw [e,integral_const_mul]
  erw [integral_add a h,zero,add_zero,integral_prod_mul k (fun u => b.x (dev i u)*slope (dev i u))]
  rw [v,averageK,mul_assoc]

end
end CausalEconometrics.Panel
