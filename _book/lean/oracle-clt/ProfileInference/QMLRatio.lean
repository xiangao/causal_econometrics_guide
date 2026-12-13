import ProfileInference.QMLOracle

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

/-- For any sequence of experiments, an o(N) excess suffices if the
average oracle risk stays away from zero. The offset may be N^ε. -/
theorem ratio {risk oracle pad : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ pad n) (h : ∀ n, oracle n ≤ risk n)
    {c : ℝ} (hc : 0 < c) (ho : ∀ᶠ n in atTop, n*c ≤ oracle n)
    (hr : Tendsto (fun n => (risk n - oracle n) / n) atTop (𝓝 0)) :
    Tendsto (fun n => (risk n - oracle n) / (oracle n + pad n)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => (risk n - oracle n) / n / c) atTop (𝓝 0) := by
    simpa using hr.div_const c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [ho] with n hn
    exact div_nonneg (sub_nonneg.mpr (h n))
      (add_nonneg ((mul_nonneg (Nat.cast_nonneg n) hc.le).trans hn) (hp n))
  · filter_upwards [ho,eventually_gt_atTop 0] with n hn hn'
    rw [div_div]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (h n))
      (mul_pos (by exact_mod_cast hn') hc) (hn.trans (le_add_of_nonneg_right (hp n)))

namespace Binary

theorem affineFloor (a b : ℝ) : 1/2 ≤ risk (affine a b) := by
  rw [affineRisk]
  nlinarith [sq_nonneg (a-1/2),sq_nonneg b]

theorem fixedRatio : 1 < risk (affine (1/2) 0) / risk oracle := by
  rw [one_lt_div oracleRiskPos]
  exact strictRisk.trans_le (affineFloor _ _)

/-- Even allowing different fixed affine rules across individuals, the
normalized excess with ε = 1 stays above a positive constant. -/
theorem affineGap {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) :
    0 < (1/2 - risk oracle) / (risk oracle + 1) ∧
    (1/2 - risk oracle) / (risk oracle + 1) ≤
    ((∑ i, risk (affine (a i) (b i))) - n*risk oracle) / (n*risk oracle + n) := by
  have h₀ := oracleRiskPos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl : (n : ℝ)*(1/2) ≤ ∑ i, risk (affine (a i) (b i)) := by
    simpa using sum_le_sum (s := univ) fun i _ => affineFloor (a i) (b i)
  refine ⟨div_pos (sub_pos.mpr strictRisk) (by positivity),?_⟩
  rw [show (n : ℝ)*risk oracle + n = n*(risk oracle + 1) by ring,
      ← mul_div_mul_left (1/2 - risk oracle) (risk oracle + 1) hn'.ne']
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

end Binary

end
end CausalEconometrics.EventQML
