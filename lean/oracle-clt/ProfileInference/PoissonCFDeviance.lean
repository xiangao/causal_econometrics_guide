import OracleCLT
import ProfileInference.PoissonCFRow

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open Real
variable {T : Type} [Fintype T] [Nonempty T]

def fitted (y x : T → ℝ) (t : T) := exp (offset y x + x t)
def direction (y x v : T → ℝ) := ∑ t, (fitted y x t - y t)*v t

theorem adds (y x : T → ℝ) (h : 0 < total y) :
    ∑ t, fitted y x t = total y := by
  simp only [fitted,exp_add,← mul_sum]
  exact finite y x h

theorem derivative (y x v : T → ℝ) (h : 0 < total y) :
    HasDerivAt (fun c => criterion y (fun t => x t + c*v t)) (direction y x v) 0 := by
  have d (t : T) : HasDerivAt (fun c : ℝ => x t + c*v t) (v t) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v t)).const_add (x t)
  have a : HasDerivAt (fun c => mass (fun t => x t + c*v t))
      (∑ t, exp (x t)*v t) 0 := by
    apply HasDerivAt.fun_sum
    exact fun t _ => by simpa using (d t).exp
  have b : HasDerivAt (fun c => ∑ t, y t*(x t + c*v t)) (∑ t, y t*v t) 0 := by
    apply HasDerivAt.fun_sum
    exact fun t _ => (d t).const_mul _
  have g := ((a.log (massPos _).ne').const_mul (total y)).sub b
  have t : direction y x v =
      total y * ((∑ t, exp (x t)*v t) / mass x) - ∑ t, y t*v t := by
    simp only [direction,sub_mul,sum_sub_distrib,fitted,exp_add,mul_assoc,← mul_sum]
    rw [offset,exp_log (div_pos h (massPos _))]
    ring
  rw [t]
  simp only [zero_mul,add_zero] at g
  exact g

theorem divergence (y x z : T → ℝ) (h : 0 < total y) :
    criterion y z - criterion y x - direction y x (z-x) =
      ∑ t, gap (offset y x+x t) (offset y z+z t) := by
  have e : (∑ t, gap (offset y x+x t) (offset y z+z t)) =
      raw y z (offset y z) - raw y x (offset y x) - direction y x (z-x) -
        (offset y z - offset y x)*((∑ t, fitted y x t)-total y) := by
    unfold raw direction total
    simp only [mul_sub,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by rw [gap,fitted,Pi.sub_apply]; ring
  rw [e,adds _ _ h,profile _ _ h,profile _ _ h]
  ring

theorem equality (y x z : T → ℝ) (h : 0 < total y) :
    criterion y z - criterion y x = direction y x (z-x) ↔
      ∃ c, ∀ t, z t = c + x t := by
  rw [← sub_eq_zero,divergence _ _ _ h,sum_eq_zero_iff_of_nonneg
    (fun i _ => (strict _ _).1)]
  constructor
  · intro e
    exact ⟨offset y x - offset y z,fun t => by
      linarith [(strict _ _).2.mp (e t (mem_univ _))]⟩
  · rintro ⟨c,rfl'⟩
    have a : mass z = exp c * mass x := by simp [mass,rfl',exp_add,mul_sum]
    intro i _
    apply (strict _ _).2.mpr
    rw [offset,offset,a,log_div h.ne' (mul_pos (exp_pos _) (massPos _)).ne',
      log_div h.ne' (massPos _).ne',log_mul (exp_pos _).ne' (massPos _).ne',log_exp,rfl']
    ring

end
end CausalEconometrics.PoissonCF
