import ProfileInference.LTMLETruncate
import ProfileInference.LTMLEIntervention

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

open Efficiency

/-- Information ratios for the contrast along bounded score paths. -/
theorem upper : benchmark ∈ upperBounds (ratios population intervention) := by
  rintro r ⟨s,h,_,_,p,d,der,rfl⟩
  have e := der.unique (represents s h)
  have v := oracleVariance
  rw [variance_eq_integral oracleMeas.aemeasurable,oracleMean] at v
  simp only [sub_zero] at v
  let I := ∫ z, s z^2 ∂population
  let a := d / I
  have j := integrableProduct h.toTest (oracleLp.integrable (by norm_num))
  have nn : 0 ≤ ∫ z, (oracle z^2-2*a*(s z*oracle z)) + a^2*s z^2 ∂population := by
    apply integral_nonneg
    intro z
    change 0 ≤ (oracle z^2-2*a*(s z*oracle z)) + a^2*s z^2
    nlinarith [sq_nonneg (oracle z-a*s z)]
  erw [integral_add (oracleLp.integrable_sq.sub (j.const_mul (2*a))) (h.square.const_mul _),
    integral_sub oracleLp.integrable_sq (j.const_mul _),integral_const_mul,integral_const_mul,
    v,← e] at nn
  change 0 ≤ benchmark - 2*a*d + a^2*I at nn
  change d^2/I ≤ benchmark
  have hi : 0 < I := p
  have eq : 2*a*d-a^2*I = d^2/I := by unfold a; field_simp; ring
  linarith only [nn,eq]

/-- The unbounded oracle need not itself generate a positive linear
density path. Centering truncated scores approaches its variance. -/
theorem sharp : IsLUB (ratios population intervention) benchmark := by
  refine ⟨upper,?_⟩
  intro b hb
  have i := limits.2.sub (limits.1.pow 2)
  norm_num at i
  have l := (limits.2.pow 2).div i positive.ne'
  rw [sq, mul_div_cancel_right₀ _ positive.ne'] at l
  apply le_of_tendsto l
  filter_upwards [i.eventually_const_lt positive] with n p
  apply hb
  have h := regular n
  refine ⟨direction n,h,h.dqm,h.law,?_,_,represents _ h,?_⟩
  · rw [fisher]; exact p
  rw [slope,fisher]
  rfl

end
end CausalEconometrics.LTMLE
