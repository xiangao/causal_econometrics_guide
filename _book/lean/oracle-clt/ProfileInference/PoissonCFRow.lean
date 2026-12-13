import ProfileInference.PoissonCFRisk

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open Real
variable {T : Type} [Fintype T]

def mass (x : T → ℝ) := ∑ t, exp (x t)
def total (y : T → ℝ) := ∑ t, y t
def offset (y x : T → ℝ) := log (total y / mass x)
def criterion (y x : T → ℝ) := total y * log (mass x) - ∑ t, y t * x t
def raw (y x : T → ℝ) (a : ℝ) := ∑ t, (exp (a + x t) - y t * (a + x t))

theorem expand (y x : T → ℝ) (a : ℝ) :
    raw y x a = exp a * mass x - total y*a - ∑ t, y t*x t := by
  simp only [raw,total,mass,mul_add,exp_add,sum_sub_distrib,sum_add_distrib,
    mul_sum,sum_mul]
  ring

theorem noCounts (x : T → ℝ) : criterion 0 x = 0 := by simp [criterion,total]

variable [Nonempty T]

theorem massPos (x : T → ℝ) : 0 < mass x :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem finite (y x : T → ℝ) (pos : 0 < total y) :
    exp (offset y x)*mass x = total y := by
  rw [offset,exp_log (div_pos pos (massPos x)),div_mul_cancel₀ _ (massPos x).ne']

theorem profile (y x : T → ℝ) (pos : 0 < total y) :
    raw y x (offset y x) = criterion y x + total y * (1-log (total y)) := by
  rw [expand,finite _ _ pos,offset,log_div pos.ne' (massPos x).ne',criterion]
  ring

theorem optimum (y x : T → ℝ) (pos : 0 < total y) (a : ℝ) :
    raw y x a ≤ raw y x (offset y x) ↔ a = offset y x := by
  have h : raw y x a - raw y x (offset y x) = mass x * gap (offset y x) a := by
    rw [expand,expand,gap]
    linear_combination (a-offset y x) * (finite y x pos)
  rw [← sub_nonpos,h,← mul_zero (mass x),mul_le_mul_iff_right₀ (massPos x)]
  exact ⟨fun t => (strict _ _).2.mp (le_antisymm t (strict _ _).1),
    fun e => ((strict _ _).2.mpr e).le⟩

theorem invariant (y x : T → ℝ) (c : ℝ) :
    criterion y (fun t => c+x t) = criterion y x := by
  have e : mass (fun t => c+x t) = exp c * mass x := by simp [mass,exp_add,mul_sum]
  rw [criterion,criterion,e,log_mul (exp_pos _).ne' (massPos _).ne',log_exp]
  simp only [mul_add,sum_add_distrib,total,sum_mul]
  ring

end
end CausalEconometrics.PoissonCF
