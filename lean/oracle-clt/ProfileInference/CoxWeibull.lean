import ProfileInference.CoxConsistency
import ProfileInference.KMWeibull

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

def baseline (l k t : ℝ) := k * (l*t)^(k-1) * l
def hazard (l k η t : ℝ) := baseline l k t * exp η

theorem survivalDeriv (l k η t : ℝ) (p : 1 ≤ k) :
    HasDerivAt (KM.surv l k η) (-(hazard l k η t) * KM.surv l k η t) t := by
  have h := (((((hasDerivAt_id' t).const_mul l).rpow_const
    (Or.inr p)).neg).mul_const (exp η)).exp
  convert h using 1 <;> try rfl
  unfold hazard baseline KM.surv
  simp only [Pi.neg_apply]
  ring

theorem relative {l k t : ℝ} (p : 0 < l) (q : 0 < k) (a : 0 < t) (η d : ℝ) :
    hazard l k (η+d) t / hazard l k η t = exp d := by
  have u : 0 < hazard l k η t := by unfold hazard baseline; positivity
  rw [div_eq_iff u.ne',hazard,hazard,exp_add];ring

theorem bookRatio {t : ℝ} (a : 0 < t) (age sex : ℝ) :
    hazard (11/100) (7/5) (-0.4+0.03*(age-60)+0.3*sex) t /
      hazard (11/100) (7/5) (0.03*(age-60)+0.3*sex) t = exp (-0.4) := by
  rw [show -0.4+0.03*(age-60)+0.3*sex = (0.03*(age-60)+0.3*sex)+(-0.4) by ring]
  exact relative (by norm_num) (by norm_num) a _ _

/-- Normalization within a common risk set cancels the baseline rate. -/
theorem conditional (n : ℕ) (v : ℕ → ℝ) (k : ℝ) (hk : 0 < k) (i : ℕ) :
    k * exp (v i) / (∑ j ∈ range n, k * exp (v j)) =
      exp (v i) / ∑ j ∈ range n, exp (v j) := by
  rw [← mul_sum,mul_div_mul_left _ _ hk.ne']

end
end CausalEconometrics.Cox
