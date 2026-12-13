import ProfileInference.LTMLEHistory

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

/-- Early residual on each path and multiplier of the final noise. -/
def early (h : History) :=
  if h.2.1 then (action true h.1.1)⁻¹ * h.1.2 else -(action false h.1.1)⁻¹ * h.1.2

def loading (h : History) :=
  (if h.2 = (true,true) then (joint true h.1)⁻¹ else 0) -
  (if h.2 = (false,false) then (joint false h.1)⁻¹ else 0)

@[fun_prop]
theorem earlyMeas : Measurable early := by
  unfold early
  simp_rw [inverse]
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem loadingMeas : Measurable loading := by
  unfold loading
  simp_rw [expand]
  unfold wave
  exact (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (by fun_prop) measurable_const).sub
    (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (by fun_prop) measurable_const)

theorem group (f : History → ℝ) (x : Covariates)
    (flat : ∀ a, f (x,a,false) = f (x,a,true)) :
    mix f x = action true x.1 * f (x,true,true) + action false x.1 * f (x,false,true) := by
  simp only [mix,Fintype.sum_prod_type,Fintype.sum_bool,mass,flat]
  unfold action
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

theorem earlyZero (x : Covariates) : mix early x = 0 := by
  have t := pos true x.1
  have f := pos false x.1
  rw [group _ _ (by intro; rfl)]
  simp only [early,Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

theorem loadMoment (x : Covariates) :
    mix (fun h => loading h ^ 2) x = (joint true x)⁻¹ + (joint false x)⁻¹ := by
  have e (a : Bool) : mass (x,a,a) * ((joint a x)⁻¹)^2 = (joint a x)⁻¹ := by
    change joint a x * _ = _
    have h := jointPos a x
    field_simp
  simp [mix,Fintype.sum_prod_type,loading,e,-inv_pow]

end
end CausalEconometrics.LTMLE
