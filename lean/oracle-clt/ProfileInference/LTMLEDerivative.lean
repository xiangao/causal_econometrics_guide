import ProfileInference.LTMLERatio

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

open Efficiency

variable {Z W : Type} [MeasurableSpace Z] [MeasurableSpace W]
  {μ : Measure Z} {s g : Z → ℝ} {r : ℝ → W → ℝ} {u : Z → W}

theorem integrableProduct (h : Test s) (i : Integrable g μ) :
    Integrable (fun z => s z*g z) μ := by
  obtain ⟨M,_,b⟩ := h.bound
  exact i.bdd_mul (c := M) h.meas.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa using b z)

def term (μ : Measure Z) (s g : Z → ℝ) (u : Z → W) (r : ℝ → W → ℝ) (t : ℝ) :=
  ∫ z, tilt s t z * (r t (u z)*g z) ∂μ

/-- Changes in the propensity denominator multiply a residual
orthogonal to all bounded functions of the available history. -/
theorem derivative (h : Test s) (i : Integrable g μ) (m : Measurable u) (a : Stable r)
    (zero : ∀ f, Test f → ∫ z, f (u z)*g z ∂μ = 0) :
    HasDerivAt (term μ s g u r) (∫ z, s z*g z ∂μ) 0 := by
  obtain ⟨M,p,b⟩ := a.bound
  have l : Tendsto (fun t => ∫ z, r t (u z)*(s z*g z) ∂μ) (𝓝 (0:ℝ))
      (𝓝 (∫ z, s z*g z ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => M*‖s z*g z‖)
    · exact Eventually.of_forall fun t =>
        ((a.meas t).comp m).aestronglyMeasurable.mul (integrableProduct h i).aestronglyMeasurable
    · filter_upwards [b] with t bt
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (bt _) (norm_nonneg _)
    · exact (integrableProduct h i).norm.const_mul _
    filter_upwards with z
    simpa using (a.limit (u z)).mul_const (s z*g z)
  have e : ∀ᶠ t in 𝓝 (0:ℝ), term μ s g u r t = t * ∫ z, r t (u z)*(s z*g z) ∂μ := by
    filter_upwards [b] with t bt
    have tr : Test (r t) := ⟨a.meas t,M,p,bt⟩
    have f := tr.comp m
    unfold term
    simp_rw [show ∀ z, tilt s t z * (r t (u z)*g z) =
      r t (u z)*g z + t*(r t (u z)*(s z*g z)) by intro; unfold tilt; ring]
    rw [integral_add (integrableProduct f i)
      ((integrableProduct f (integrableProduct h i)).const_mul _),
      integral_const_mul,zero _ tr,zero_add]
  rw [hasDerivAt_iff_tendsto_slope]
  apply (l.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
  have ne : t ≠ 0 := hn
  rw [slope_def_field,ht,e.self_of_nhds,zero_mul,sub_zero,sub_zero,mul_div_cancel_left₀ _ ne]

end
end CausalEconometrics.LTMLE
