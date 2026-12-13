import ProfileInference.PathScore

/-! Differentiability in quadratic mean for the paths used in the
information bound. The reference measure is the original law. -/
open MeasureTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
noncomputable section
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {s : Z → ℝ}

def DQM (μ : Measure Z) (s : Z → ℝ) :=
  (fun t => ∫ z, (Real.sqrt (tilt s t z) - 1 - t*s z/2)^2 ∂μ)
    =o[𝓝 (0:ℝ)] fun t => t^2

private theorem sqrtBound {u : ℝ} (p : 0 < 1+u) :
    (Real.sqrt (1+u)-1-u/2)^2 ≤ u^4/4 := by
  let r := Real.sqrt (1+u)
  have h : r^2 = 1+u := Real.sq_sqrt p.le
  have e : r-1-u/2 = -(r-1)^2/2 := by linarith
  have a : |r-1| ≤ |u| := by
    have eq : (r-1)*(r+1) = u := by linarith
    calc
      _ ≤ |r-1| * |r+1| := le_mul_of_one_le_right (abs_nonneg _)
        (le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (le_abs_self _))
      _ = _ := by rw [← abs_mul,eq]
  change (r-1-u/2)^2 ≤ _
  rw [e,div_pow,neg_sq,← pow_mul]
  norm_num
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [show 4 = (2:ℕ)*2 from rfl,pow_mul,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) a 4

theorem Score.dqm (h : Score μ s) : DQM μ s := by
  obtain ⟨M,p,b⟩ := h.bound
  rw [DQM,Asymptotics.isLittleO_iff]
  intro c hc
  have lim : Tendsto (fun t : ℝ => t^2*M^4/4) (𝓝 0) (𝓝 0) := by
    simpa using (((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from
      tendsto_id).pow 2).mul_const (M^4)).div_const 4
  filter_upwards [h.positive,lim.eventually_lt_const hc] with t ht lt
  refine (norm_integral_le_of_norm_le (integrable_const (t^2*M^4/4 * t^2)) ?_).trans ?_
  · filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply (sqrtBound (u := t*s z) (ht z)).trans
    have le : (s z)^4 ≤ M^4 := by simpa only [show 4 = (2:ℕ)*2 from rfl,pow_mul,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (b z) 4
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ t^4 by positivity)]
  · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
    simpa using mul_le_mul_of_nonneg_right lt.le (sq_nonneg t)

end
end CausalEconometrics.Efficiency
