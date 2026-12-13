import ProfileInference.CountIVMean

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.CountIV
noncomputable section

variable {Ω : Type} {G H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y I C Z U V A : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- The ratio has conditional mean equal to the unit effect. -/
theorem period (ha : Measurable[G] A) (hu : Integrable U P)
    (hr : Integrable (ratio Y I) P) (eq : ∀ᵐ ω ∂P, Y ω = A ω * exp (I ω) * U ω)
    (exog : P[U | G] =ᵐ[P] fun _ => 1) :
    P[ratio Y I | G] =ᵐ[P] A := by
  have e : ratio Y I =ᵐ[P] A * U := by
    filter_upwards [eq] with ω h
    simp only [ratio,h,Pi.mul_apply]
    field_simp
  refine (condExp_congr_ae e).trans
    ((condExp_mul_of_stronglyMeasurable_left ha.stronglyMeasurable (hr.congr e) hu).trans ?_)
  filter_upwards [exog] with ω h
  rw [Pi.mul_apply,h,mul_one]

/-- G can be the full instrument history and effect, or the smaller
information available at the earlier date. -/
theorem difference (sub : G ≤ H) (full : H ≤ m)
    (early : P[U | G] =ᵐ[P] A) (late : P[V | H] =ᵐ[P] A)
    (ha : Measurable[G] A) (hu : Integrable U P) (hv : Integrable V P) :
    P[V-U | G] =ᵐ[P] fun _ => 0 := by
  have t := (condExp_condExp_of_le (μ := P) (f := V) sub full).symm.trans
    (condExp_congr_ae late)
  rw [condExp_of_stronglyMeasurable (sub.trans full) ha.stronglyMeasurable
    (integrable_condExp.congr late)] at t
  filter_upwards [condExp_sub hv hu (m := G),early,t] with ω h s a
  rw [h,Pi.sub_apply,s,a,sub_self]

theorem panel (sub : G ≤ H) (full : H ≤ m)
    (early : P[U | G] =ᵐ[P] A) (late : P[V | H] =ᵐ[P] A)
    (ha : Measurable[G] A) (hu : Integrable U P) (hv : Integrable V P)
    (hz : Measurable[G] Z) (prod : Integrable (Z*(V-U)) P) :
    (∫ ω, Z ω * (V ω - U ω) ∂P) = 0 := by
  simpa using weighted (sub.trans full) (hv.sub hu) hz prod
    (difference sub full early late ha hu hv)

/-- Variation across dates identifies only slopes. -/
theorem shift (ys yt a s t : ℝ) :
    yt / exp (a+t) - ys / exp (a+s) = exp (-a) * (yt / exp t - ys / exp s) := by
  rw [exp_add,exp_add,exp_neg]
  field_simp

theorem quasi (ys yt s t : ℝ) :
    yt * exp s / exp t - ys = exp s * (yt / exp t - ys / exp s) := by
  field_simp

omit [IsProbabilityMeasure P] in
/-- The weighted difference is valid precisely when the extra centered
product vanishes. The centering multiplier may depend on the history. -/
theorem diagnostic (base : (∫ ω, Z ω * (V ω - U ω) ∂P) = 0)
    (int : Integrable (fun ω => Z ω * (V ω - U ω)) P)
    (extra : Integrable (fun ω => (exp (I ω)-Z ω) * (V ω - U ω)) P) :
    (∫ ω, exp (I ω) * (V ω - U ω) ∂P) =
      ∫ ω, (exp (I ω)-Z ω) * (V ω - U ω) ∂P := by
  conv_rhs => rw [← zero_add (∫ _, _ ∂P),← base,← integral_add int extra]
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

end
end CausalEconometrics.CountIV
