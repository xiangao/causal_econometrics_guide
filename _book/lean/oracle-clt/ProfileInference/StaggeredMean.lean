import ProfileInference.StaggeredFit
import ProfileInference.StaggeredExposure

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

variable {N Ω : Type} [Fintype N] [MeasurableSpace Ω] {P : Measure Ω}

open Classical in
def loading (L : (N → ℝ) →ₗ[ℝ] ℝ) (i : N) := L (Pi.single i 1)

theorem expand (L : (N → ℝ) →ₗ[ℝ] ℝ) (y : N → ℝ) :
    L y = ∑ i, loading L i * y i := by
  classical
  have e : ∑ i, y i • (Pi.single i (1 : ℝ) : N → ℝ) = y := by
    funext b
    simp [Pi.single_apply]
  calc
    L y = L (∑ i, y i • (Pi.single i (1 : ℝ) : N → ℝ)) := congrArg L e.symm
    _ = _ := by simp [map_sum, loading, mul_comm]

theorem meanLinear (L : (N → ℝ) →ₗ[ℝ] ℝ) (Y : Ω → N → ℝ)
    (hy : ∀ i, Integrable (fun ω => Y ω i) P) :
    (∫ ω, L (Y ω) ∂P) = L (fun i => ∫ ω, Y ω i ∂P) := by
  simp_rw [expand L]
  rw [integral_finsetSum _ (fun i _ => (hy i).const_mul (loading L i))]
  simp only [integral_const_mul]

namespace Design
variable {I T G J : Type} [Fintype I] [Fintype T] [Fintype J]
  (D : Design I T G J) {trend : Bool}

def coefficient (tr : Bool) (k : D.Cell) (j : J) : (I × T → ℝ) →ₗ[ℝ] ℝ where
  toFun y := (ols (D.matrix tr) y).2.2.2 k j
  map_add' y z := by rw [map_add]; rfl
  map_smul' c y := by rw [map_smul]; rfl

def contrast (tr : Bool) (S : Finset D.Cell) (j : J) : (I × T → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k ∈ S, D.weight S k • D.coefficient tr k j

theorem contrastValue (tr : Bool) (S : Finset D.Cell) (j : J) (y : I × T → ℝ) :
    D.contrast tr S j y = D.aggregate S (ols (D.matrix tr) y).2.2.2 j := by
  simp [contrast, LinearMap.sum_apply, coefficient, aggregate]

theorem contrastLoading (tr : Bool) (S : Finset D.Cell) (j : J) (it : I × T) :
    loading (D.contrast tr S j) it =
      ∑ k ∈ S, D.weight S k * loading (D.coefficient tr k j) it := by
  simp [contrast, loading, LinearMap.sum_apply]

/-- The expectation is under a law of outcomes with the realized design fixed.
The joint panel mean is an explicit hypothesis. -/
theorem unbiased (a : D.Anchors trend) (r : D.CellRank) (p : D.Params)
    (Y : Ω → I × T → ℝ) (hy : ∀ it, Integrable (fun ω => Y ω it) P)
    (hm : ∀ it, (∫ ω, Y ω it ∂P) = D.matrix trend p it)
    (k : D.Cell) (j : J) :
    (∫ ω, D.coefficient trend k j (Y ω) ∂P) = p.2.2.2 k j := by
  rw [meanLinear _ _ hy, funext hm]
  exact congrFun (congrFun (D.recovers a r p) k) j

theorem aggregateUnbiased (a : D.Anchors trend) (r : D.CellRank) (p : D.Params)
    (Y : Ω → I × T → ℝ) (hy : ∀ it, Integrable (fun ω => Y ω it) P)
    (hm : ∀ it, (∫ ω, Y ω it ∂P) = D.matrix trend p it)
    (S : Finset D.Cell) (j : J) :
    (∫ ω, D.contrast trend S j (Y ω) ∂P) =
      (∑ u ∈ D.rows S, p.2.2.2 u.1 j) / (D.rows S).card := by
  rw [meanLinear _ _ hy, funext hm, D.contrastValue, D.recovers a r, D.unitPeriodMean]

end Design

end
end CausalEconometrics.Staggered
