import ProfileInference.CoxWald
import ProfileInference.CoxSecant
import ProfileInference.CoxCLT

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open scoped Matrix
open Influence
variable {J : Type} [Fintype J] [DecidableEq J]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def normalized (x : ℕ → Ω → J → ℝ) (n : ℕ) (ω : Ω) (j : J) :=
  Real.sqrt n * x n ω j

def statistic (T : ℕ → Ω → J → ℝ) (b : J → ℝ) (j : J) (n : ℕ) (ω : Ω) :=
  Real.sqrt n * (T n ω j - b j)

/-- A mean value point is chosen separately for each equation on each
sample path. Only the observable remainder needs to be measurable. -/
theorem inference {H : Matrix J J ℝ} (rank : H.det ≠ 0) (b : J → ℝ)
    (T x y : ℕ → Ω → J → ℝ) (A : ℕ → Ω → (J → ℝ) → Matrix J J ℝ)
    (mt : ∀ n j, Measurable (fun ω => T n ω j))
    (mx : ∀ n j, Measurable (fun ω => x n ω j))
    (fit : ∀ᵐ ω ∂P, Tendsto (fun n => T n ω) atTop (𝓝 b))
    (err : ∀ᵐ ω ∂P, Tendsto (fun n => normalized y n ω) atTop (𝓝 0))
    (step : ∀ᵐ ω ∂P, ∀ n j, ∃ t ∈ Set.Icc (0:ℝ) 1,
      lin (A n ω (b+t • (T n ω-b)) j) (T n ω-b) = x n ω j-y n ω j)
    (info : ∀ᵐ ω ∂P, ∀ u : ℕ → J → ℝ, Tendsto u atTop (𝓝 b) →
      Tendsto (fun n => A n ω (u n)) atTop (𝓝 H))
    (clt : ∀ k, ∃ v, TendstoInDistribution (fun n ω => normalized x n ω k)
      atTop id (fun _ => P) (gaussianReal 0 v))
    (j : J) (lead : TendstoInDistribution (fun n ω => (H⁻¹ *ᵥ normalized x n ω) j)
      atTop id (fun _ => P) (gaussianReal 0 (H⁻¹ j j).toNNReal)) :
    TendstoInDistribution (statistic T b j) atTop id (fun _ => P)
      (gaussianReal 0 (H⁻¹ j j).toNNReal) := by
  have m (n k) : Measurable (fun ω => normalized x n ω k) := (mx n k).const_mul _
  have s (n) : Measurable (statistic T b j n) := ((mt n j).sub_const _).const_mul _
  have d (n) : Measurable (fun ω => (H⁻¹ *ᵥ normalized x n ω) j) :=
    Finset.measurable_sum _ fun k _ => (m n k).const_mul _
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ lead _ (fun n => (s n).aemeasurable)
  apply restore (fun n => (s n).sub (d n)) m clt
  filter_upwards [fit,err,step,info] with ω a e f g
  obtain ⟨G,l,u⟩ := Design.matrixStep (fun n => A n ω) (fun n => x n ω)
    (fun n => y n ω) f a g
  exact relativeError rank l (fun (n : ℕ) => Real.sqrt n • (T n ω-b))
    (fun n => normalized x n ω) (fun n => normalized y n ω) e u j

end
end CausalEconometrics.Cox
