import ProfileInference.StaggeredMean

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

variable {I T J G Ω : Type} [Fintype I] [Fintype T]

def contribution (L : (I × T → ℝ) →ₗ[ℝ] ℝ) (u : I × T → ℝ) (i : I) :=
  ∑ t, loading L (i,t) * u (i,t)

theorem sumContribution (L : (I × T → ℝ) →ₗ[ℝ] ℝ) (u : I × T → ℝ) :
    ∑ i, contribution L u i = L u := by
  rw [expand L, Fintype.sum_prod_type]
  rfl

/-- A quadratic form in a Gram matrix is the sum of squared contrasts. -/
theorem gramContrast {K : Type} (S : Finset K) (w : K → ℝ) (v : K → I → ℝ) :
    (∑ k ∈ S, ∑ l ∈ S, w k * w l * (∑ i, v k i * v l i)) =
      ∑ i, (∑ k ∈ S, w k * v k i)^2 := by
  simp only [mul_sum, sq, sum_mul]
  rw [sum_comm (s := univ) (t := S)]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  ring

namespace Design
variable [Fintype J] (D : Design I T G J)

theorem aggregateContribution (tr : Bool) (S : Finset D.Cell) (j : J)
    (u : I × T → ℝ) (i : I) :
    contribution (D.contrast tr S j) u i =
      ∑ k ∈ S, D.weight S k * contribution (D.coefficient tr k j) u i := by
  simp only [contribution, D.contrastLoading, sum_mul, mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

/-- Insert fitted residuals for the uncorrected cluster variance estimate.
A common finite-sample multiplier can be applied on either side. -/
theorem clusterFormula (tr : Bool) (S : Finset D.Cell) (j : J) (u : I × T → ℝ) :
    (∑ k ∈ S, ∑ l ∈ S, D.weight S k * D.weight S l *
      (∑ i, contribution (D.coefficient tr k j) u i *
        contribution (D.coefficient tr l j) u i)) =
    ∑ i, (contribution (D.contrast tr S j) u i)^2 := by
  simp_rw [D.aggregateContribution]
  exact gramContrast S (D.weight S) (fun k => contribution (D.coefficient tr k j) u)

end Design

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- True disturbances, with cross-unit score products of mean zero.
Arbitrary dependence among the dates of a unit is allowed. -/
theorem samplingVariance (L : (I × T → ℝ) →ₗ[ℝ] ℝ) (Y : Ω → I × T → ℝ)
    (m : I × T → ℝ) (hy : ∀ it, Integrable (fun ω => Y ω it) P)
    (hm : ∀ it, (∫ ω, Y ω it ∂P) = m it)
    (h2 : ∀ i l, Integrable (fun ω =>
      contribution L (Y ω - m) i * contribution L (Y ω - m) l) P)
    (cross : ∀ i l, i ≠ l → (∫ ω, contribution L (Y ω - m) i *
      contribution L (Y ω - m) l ∂P) = 0) :
    Var[fun ω => L (Y ω); P] =
      ∑ i, ∫ ω, (contribution L (Y ω - m) i)^2 ∂P := by
  have hi : Integrable (fun ω => L (Y ω)) P := by
    simp_rw [expand L]
    exact integrable_finsetSum _ (fun it _ => (hy it).const_mul _)
  have mean : (∫ ω, L (Y ω) ∂P) = L m := by rw [meanLinear _ _ hy, funext hm]
  rw [variance_eq_integral hi.aemeasurable, mean]
  simp only [← map_sub L]
  simp only [← sumContribution L, sq, sum_mul, mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l _ => h2 l i))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun l _ => h2 l i), sum_eq_single i]
  · intro l _ ne
    exact cross l i ne
  · simp

end
end CausalEconometrics.Staggered
