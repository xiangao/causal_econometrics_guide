import ProfileInference.CoxRisk

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

variable {n : ℕ} {w : ℕ → ℝ}

theorem momentDeriv (n : ℕ) (w v u : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => moment n (shift w v s) u)
      (moment n (shift w v t) (fun i => v i*u i)) t := by
  unfold moment total
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((((hasDerivAt_id' t).mul_const (v i)).exp).const_mul (w i)).mul_const (u i)
  simpa [shift,mul_assoc] using h

theorem totalDeriv (n : ℕ) (w v : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => total n (shift w v s)) (moment n (shift w v t) v) t := by
  simpa [moment] using momentDeriv n w v (fun _ => 1) t

theorem meanDeriv (v : ℕ → ℝ) (t : ℝ) (a : 0 < total n (shift w v t)) :
    HasDerivAt (fun s => center n (shift w v s) v) (scatter n (shift w v t) v) t := by
  have h := (momentDeriv n w v v t).div (totalDeriv n w v t) a.ne'
  rw [dispersion _ a]
  convert h using 1 <;> try rfl
  simp only [center,sq]
  field_simp

/-- One failure contributes its predictor minus the log risk sum.
For an Efron tie, w already includes the fractional adjustment. -/
def term (n : ℕ) (w v : ℕ → ℝ) (a b t : ℝ) :=
  a + t*b - log (total n (shift w v t))

theorem score (v : ℕ → ℝ) (a b t : ℝ) (h : 0 < total n (shift w v t)) :
    HasDerivAt (term n w v a b) (b - center n (shift w v t) v) t := by
  simpa [term,center] using! (((hasDerivAt_id' t).mul_const b).const_add a).sub
    ((totalDeriv n w v t).log h.ne')

theorem information (v : ℕ → ℝ) (b t : ℝ) (h : 0 < total n (shift w v t)) :
    HasDerivAt (fun s => b - center n (shift w v s) v)
      (-scatter n (shift w v t) v) t :=
  (meanDeriv v t h).const_sub _

end
end CausalEconometrics.Cox
