import ProfileInference.CutoffGaussian

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Cutoff
noncomputable section

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
variable {U : ι → Ω → ℝ} {L : ℝ}

def total (a : ι → ℝ) (U : ι → Ω → ℝ) (ω : Ω) := ∑ i, a i ^ 2 * U i ω

/-- We allow overlapping neighbor sets. Control the absolute row sums
of the covariance matrix of the squared and rescaled residuals. -/
theorem dispersion (a : ι → ℝ) (moment : ∀ i, MemLp (U i) 2 P)
    (rows : ∀ i, ∑ j, |cov[U i, U j; P]| ≤ L) :
    Var[total a U; P] ≤ L * ∑ i, a i^4 := by
  let b (i j : ι) := a i ^ 4 * |cov[U i, U j; P]|
  let V := fun i ω => a i ^ 2 * U i ω
  have each (i j : ι) : cov[V i,V j; P] ≤ (b i j + b j i) / 2 := by
    unfold V b
    rw [covariance_const_mul_left,covariance_const_mul_right,covariance_comm (U j)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_abs_self _) (sq_nonneg (a j))) (sq_nonneg (a i))).trans ?_
    nlinarith only [mul_nonneg (sq_nonneg (a i^2 - a j^2)) (abs_nonneg cov[U i,U j; P])]
  have bound : ∑ i, ∑ j, b i j ≤ L * ∑ i, a i^4 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold b
    rw [← mul_sum,mul_comm L]
    exact mul_le_mul_of_nonneg_left (rows i) (by positivity)
  rw [show total a U = (fun ω => ∑ i, V i ω) from rfl,
    variance_fun_sum (X := V) (fun i => (moment i).const_mul _)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => each i j).trans ?_
  simp only [← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun i j => b j i)]
  linarith

theorem shortfall (a : ι → ℝ) (moment : ∀ i, MemLp (U i) 2 P)
    (rows : ∀ i, ∑ j, |cov[U i, U j; P]| ≤ L) {v t : ℝ}
    (mean : v ≤ ∫ ω, total a U ω ∂P) (gap : t < v) :
    P.real {ω | total a U ω < t} ≤ (L * ∑ i, a i^4) / (v-t)^2 := by
  have m : MemLp (total a U) 2 P :=
    memLp_finsetSum univ (fun i _ => (moment i).const_mul (a i ^ 2))
  have h := meas_ge_le_variance_div_sq m (sub_pos.mpr gap)
  have p : P {ω | total a U ω < t} ≤ ENNReal.ofReal (Var[total a U; P] / (v-t)^2) := by
    refine le_trans (measure_mono ?_) h
    intro ω (w : total a U ω < t)
    simp only [Set.mem_ofPred_eq]
    exact le_trans (by linarith) (neg_le_abs _)
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top p).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
  exact div_le_div_of_nonneg_right (dispersion a moment rows) (sq_nonneg _)

end
end CausalEconometrics.Cutoff
