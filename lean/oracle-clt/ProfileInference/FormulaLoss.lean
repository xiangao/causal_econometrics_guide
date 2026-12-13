import ProfileInference.FormulaCells

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Formula
noncomputable section

variable {I G : Type} [Fintype I] [Fintype G]

theorem switch (x : I → G → ℝ) :
    avg (fun i => avg (x i)) = avg (national x) := by
  simp only [avg,national,← sum_div]
  rw [sum_comm]
  ring

theorem centerReference (x : I → G → ℝ) (g : G) :
    avg (fun i => x i g - avg (x i)) = national x g - avg (national x) := by
  rw [← switch x]
  unfold national avg
  rw [sum_sub_distrib,sub_div]

variable [Nonempty I] [Nonempty G]

omit [Nonempty G] in
theorem loss (a : I → ℝ) :
    avg (fun i => a i ^ 2) - (avg a)^2 = avg (fun i => (a i - avg a)^2) := by
  rw [← variance,weight]
  simp only [sub_mul,← sq,avg,sum_sub_distrib,← mul_sum]
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  field_simp

/-- Loss in the first-stage signal when every person receives
the national share at their state's threshold. -/
theorem nationalLoss (x : I → G → ℝ) :
    avg (fun i => weight (x i) (x i)) - weight (national x) (national x) =
      avg (fun g => avg (fun i =>
        ((x i g - avg (x i)) - (national x g - avg (national x)))^2)) := by
  simp_rw [variance]
  rw [switch (fun i g => (x i g - avg (x i))^2)]
  have e (g : G) := loss (fun i => x i g - avg (x i))
  simp only [centerReference] at e
  simp_rw [← e]
  unfold national avg
  rw [sum_sub_distrib,sub_div]

theorem weaker (x : I → G → ℝ) :
    weight (national x) (national x) ≤ avg (fun i => weight (x i) (x i)) := by
  rw [← sub_nonneg,nationalLoss]
  unfold avg
  positivity

end
end CausalEconometrics.Formula
