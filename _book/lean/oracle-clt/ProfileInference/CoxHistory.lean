import ProfileInference.CoxUntied

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Sequential
variable {Ω V : Type} [MeasurableSpace Ω] [v : MeasurableSpace V] {μ : Measure Ω}
  {X : Ω → ℝ} {T : Ω → V}

theorem realTest
    (zero : ∀ f : V → ℝ, ∀ M : ℝ, Measurable f → 0 ≤ M → (∀ u, |f u| ≤ M) →
      (∫ ω, f (T ω) * X ω ∂μ) = 0)
    (g : Ω → ℝ) (mg : Measurable[MeasurableSpace.comap T v] g)
    {M : ℝ} (m : 0 ≤ M) (l : ∀ᵐ ω ∂μ, |g ω| ≤ M) :
    (∫ ω, g ω * X ω ∂μ) = 0 := by
  obtain ⟨f,a,rfl⟩ := mg.exists_eq_measurable_comp
  let h (u) := if |f u| ≤ M then f u else 0
  have ma : Measurable (fun u => |f u|) := by simpa [Real.norm_eq_abs] using a.norm
  have mh : Measurable h := Measurable.ite (measurableSet_le ma measurable_const) a measurable_const
  have b (u) : |h u| ≤ M := by unfold h;split <;> simp_all only [abs_zero]
  refine Eq.trans (integral_congr_ae ?_) (zero h M mh m b)
  filter_upwards [l] with ω p
  exact congrArg (· * X ω) (ite_eq_left p).symm

theorem complexTest (mt : Measurable T) (u : Integrable X μ)
    (zero : ∀ f : V → ℝ, ∀ M : ℝ, Measurable f → 0 ≤ M → (∀ w, |f w| ≤ M) →
      (∫ ω, f (T ω) * X ω ∂μ) = 0)
    (g : Ω → ℂ) (mg : Measurable[MeasurableSpace.comap T v] g)
    (bound : ∃ M, ∀ᵐ ω ∂μ, ‖g ω‖ ≤ M) :
    (∫ ω, g ω * ↑(X ω) ∂μ) = 0 := by
  obtain ⟨M,l⟩ := bound
  have q : Measurable g := mg.mono mt.comap_le le_rfl
  have a : Integrable (fun ω => g ω * ↑(X ω)) μ := by
    apply (u.abs.const_mul M).mono' (q.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable u.aestronglyMeasurable))
    filter_upwards [l] with ω p
    simp only [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right p (abs_nonneg _)
  have r := realTest (μ := μ) zero _ (Complex.continuous_re.measurable.comp mg) (abs_nonneg M)
    (l.mono fun ω p => (Complex.abs_re_le_norm _).trans (p.trans (le_abs_self _)))
  have s := realTest (μ := μ) zero _ (Complex.continuous_im.measurable.comp mg) (abs_nonneg M)
    (l.mono fun ω p => (Complex.abs_im_le_norm _).trans (p.trans (le_abs_self _)))
  apply Complex.ext
  · exact (integral_re a).symm.trans (by simpa [Complex.mul_re] using r)
  exact (integral_im a).symm.trans (by simpa [Complex.mul_im] using s)

end Sequential

end
end CausalEconometrics.Cox
