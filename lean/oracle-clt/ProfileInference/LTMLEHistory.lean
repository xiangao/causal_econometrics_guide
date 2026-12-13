import ProfileInference.LTMLEGaussian

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

abbrev Path := Bool × Bool
abbrev History := Covariates × Path
abbrev reference := covariates.prod (Measure.count (α := Path))

/-- Counting measure over paths and the product normal law for (X,V).
The second decision uses the realized first treatment. -/
def mass (h : History) := action h.2.1 h.1.1 * action h.2.2 (L h.2.1 h.1)

theorem massPos (h : History) : 0 < mass h := mul_pos (pos _ _) (pos _ _)

@[fun_prop]
theorem actionMeas {Ω : Type} [MeasurableSpace Ω] {a : Ω → Bool} {x : Ω → ℝ}
    (ha : Measurable a) (hx : Measurable x) : Measurable (fun i => action (a i) (x i)) := by
  unfold action odds sigmoid
  exact Measurable.ite (measurableSet_eq_fun ha measurable_const) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem massMeas : Measurable mass := by
  have m : Measurable value := measurable_of_finite _
  unfold mass L
  exact (actionMeas (by fun_prop) (by fun_prop)).mul
    (actionMeas (by fun_prop) (by fun_prop))

def chance (h : History) : NNReal := ⟨mass h,(massPos h).le⟩

theorem chanceMeas : Measurable chance :=
  massMeas.subtype_mk

def histories := reference.withDensity (fun h => (chance h : ENNReal))

def mix (f : History → ℝ) (x : Covariates) :=
  ∑ p : Path, mass (x,p) * f (x,p)

theorem normalized (x : Covariates) : mix (fun _ => 1) x = 1 := by
  simp [mix,Fintype.sum_prod_type,mass,action]
  ring

theorem integrableMass (f : History → ℝ) :
    Integrable f histories ↔ Integrable (fun h => mass h * f h) reference := by
  exact integrable_withDensity_iff_integrable_smul chanceMeas

theorem historyMean {f : History → ℝ} (hf : Integrable f histories) :
    ∫ h, f h ∂histories = ∫ x, mix f x ∂covariates := by
  have hm : Measurable (fun h => (chance h : ENNReal)) := by
    have := chanceMeas; fun_prop
  rw [histories,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.coe_lt_top) f]
  change (∫ h, ((chance h : ENNReal).toReal)*f h ∂reference) = _
  change (∫ h, mass h * f h ∂reference) = _
  rw [integral_prod _ ((integrableMass f).mp hf)]
  simp only [integral_count,mix]

theorem nonnegativeInt (f : History → ℝ) (mf : Measurable f) (hf : ∀ h, 0 ≤ f h)
    (hi : Integrable (mix f) covariates) : Integrable f histories := by
  rw [integrableMass,integrable_prod_iff (by fun_prop)]
  refine ⟨Eventually.of_forall (fun _ => Integrable.of_finite),?_⟩
  have eq (h : History) : ‖mass h * f h‖ = mass h * f h :=
    (Real.norm_of_nonneg (mul_nonneg (massPos h).le (hf h)))
  simp_rw [eq,integral_count]
  exact hi

instance historyProbability : IsProbabilityMeasure histories := by
  have h := nonnegativeInt (fun _ => 1) measurable_const (fun _ => zero_le_one)
    (by simp_rw [show mix (fun _ => 1) = fun _ => 1 from funext normalized]; exact integrable_const _)
  have x := historyMean h
  rw [isProbabilityMeasure_iff_real]
  simpa [normalized] using x

end
end CausalEconometrics.LTMLE
