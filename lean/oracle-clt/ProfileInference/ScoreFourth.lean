import ProfileInference.ScoreSample

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {k : ℝ}

/-- Standardized innovation with vanishing third moment. k is the raw fourth moment. -/
structure Fourth (ν : Measure ℝ) (k : ℝ) : Prop where
  one : Integrable (fun z => z) ν
  two : Integrable (fun z => z^2) ν
  three : Integrable (fun z => z^3) ν
  four : Integrable (fun z => z^4) ν
  mean : (∫ z, z ∂ν) = 0
  second : (∫ z, z^2 ∂ν) = 1
  third : (∫ z, z^3 ∂ν) = 0
  fourth : (∫ z, z^4 ∂ν) = k

theorem Fourth.square (h : Fourth ν k) (a b q : ℝ) :
    (∫ z, (a+b*z+q*z^2)^2 ∂ν) = a^2 + (b^2+2*a*q) + q^2*k := by
  have e (z : ℝ) : (a+b*z+q*z^2)^2 =
      a^2 + ((2*a*b)*z + ((b^2+2*a*q)*z^2 + ((2*b*q)*z^3 + q^2*z^4))) := by ring
  simp_rw [e]
  have m := (h.three.const_mul (2*b*q)).add (h.four.const_mul (q^2))
  have n := (h.two.const_mul (b^2+2*a*q)).add m
  erw [integral_add (integrable_const _) ((h.one.const_mul _).add n),
    integral_add (h.one.const_mul _) n,integral_add (h.two.const_mul _) m,
    integral_add (h.three.const_mul _) (h.four.const_mul _)]
  simp [integral_const_mul,h.second,h.third,h.fourth,add_assoc]
  rw [integral_const_mul _ (fun z : ℝ => z),h.mean,mul_zero]

end
end CausalEconometrics.QMLInference
