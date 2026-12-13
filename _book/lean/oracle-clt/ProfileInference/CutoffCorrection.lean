import ProfileInference.CutoffRank

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Cutoff
noncomputable section

open scoped RealInnerProductSpace Matrix
open CausalEconometrics.Dose
variable {ι : Type} [Fintype ι]

def ordinary (x k : ι → ℝ) := row (0 : Fin 2) x k
def pilot (x g : ι → ℝ) := row (2 : Fin 3) x g
def curvature (x k : ι → ℝ) := eval (ordinary x k) (fun i => x i ^ 2)
def corrected (x k g : ι → ℝ) (i : ι) :=
  ordinary x k i - curvature x k * pilot x g i

variable {x k g : ι → ℝ}

theorem correction (a : Rank 2 x k) (b : Rank 3 x g) (y : ι → ℝ) :
    eval (corrected x k g) y =
      fit 2 x k y 0 - curvature x k * fit 3 x g y 2 := by
  rw [← coefficient a,← coefficient b]
  simp only [eval,corrected,ordinary,pilot,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]

def poly (x : ι → ℝ) (u v w : ℝ) (i : ι) := u + v*x i + w*x i^2

theorem expandPoly (a : ι → ℝ) (u v w : ℝ) :
    eval a (poly x u v w) =
    u * eval a (fun _ => 1) + v * eval a x + w * eval a (fun i => x i^2) := by
  simp only [eval,poly,mul_add,sum_add_distrib,mul_sum,mul_one]
  simp only [mul_left_comm, mul_comm]

theorem localBias (a : Rank 2 x k) (u v w : ℝ) :
    eval (ordinary x k) (poly x u v w) = u + w * curvature x k := by
  have h₀ : eval (ordinary x k) (fun _ => 1) = 1 := by
    simpa [ordinary] using reproduce a 0 0
  have h₁ : eval (ordinary x k) x = 0 := by
    simpa [ordinary] using reproduce a 0 1
  rw [expandPoly,h₀,h₁,mul_one,mul_zero,add_zero]
  rfl

theorem pilotExact (b : Rank 3 x g) (u v w : ℝ) :
    eval (pilot x g) (poly x u v w) = w := by
  have h₀ : eval (pilot x g) (fun _ => 1) = 0 := by
    simpa [pilot] using reproduce b 2 0
  have h₁ : eval (pilot x g) x = 0 := by
    simpa [pilot] using reproduce b 2 1
  have h₂ : eval (pilot x g) (fun i => x i ^ 2) = 1 := by
    simpa [pilot] using reproduce b 2 2
  rw [expandPoly,h₀,h₁,h₂]; ring

theorem exactQuadratic (a : Rank 2 x k) (b : Rank 3 x g) (u v w : ℝ) :
    eval (corrected x k g) (poly x u v w) = u := by
  rw [correction a b,← coefficient a,← coefficient b]
  change eval (ordinary x k) _ - curvature x k * eval (pilot x g) _ = _
  rw [localBias a,pilotExact b]; ring

theorem remainder (a y f B : ι → ℝ) (bound : ∀ i, |y i - f i| ≤ B i) :
    |eval a y - eval a f| ≤ ∑ i, |a i| * B i := by
  rw [eval,eval,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)

theorem residualBias (a : Rank 2 x k) (b : Rank 3 x g) (u v w M : ℝ) (y : ι → ℝ)
    (rem : ∀ i, |y i - poly x u v w i| ≤ M * |x i|^3) :
    |eval (corrected x k g) y - u| ≤ ∑ i, |corrected x k g i| * (M * |x i|^3) := by
  simpa only [exactQuadratic a b] using remainder (corrected x k g) _ _ _ rem

end
end CausalEconometrics.Cutoff
