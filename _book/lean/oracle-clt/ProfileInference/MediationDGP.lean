import ProfileInference.MediationAverage

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open scoped NNReal
namespace Binary
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W₁ W₂ : Ω → ℝ}

def base (W₁ W₂ : Ω → ℝ) (x : Ω) := W₁ x/3 + W₂ x/3

theorem baseline (a : HasLaw W₁ (gaussianReal 0 1) P)
    (c : HasLaw W₂ (gaussianReal 0 1) P) (h : IndepFun W₁ W₂ P) :
    HasLaw (base W₁ W₂) (gaussianReal 0 (2/9)) P := by
  have e : HasLaw (W₁ + W₂) (gaussianReal 0 (1+1)) P :=
    ⟨a.aemeasurable.add c.aemeasurable,by
      simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun h a c⟩
  have k : base W₁ W₂ = fun x => (W₁+W₂) x / 3 := by
    funext x;rw [base,Pi.add_apply,add_div]
  rw [k]
  have v : (1+1 : ℝ≥0) / NNReal.mk ((3:ℝ)^2) (sq_nonneg _) = 2/9 := by
    apply NNReal.eq
    rw [NNReal.coe_div,NNReal.coe_div]
    norm_num
  simpa only [v,zero_div] using gaussianReal_div_const e 3

theorem controlledOrder (a : HasLaw W₁ (gaussianReal 0 1) P)
    (c : HasLaw W₂ (gaussianReal 0 1) P) (h : IndepFun W₁ W₂ P) :
    (∫ x, rd (base W₁ W₂ x - 1/2) ∂P) < ∫ x, rd (base W₁ W₂ x) ∂P := by
  have e := baseline a c h
  have t := population (v := 2/9) (by norm_num)
  rw [← e.map_eq,integral_map e.aemeasurable
    (show Continuous (fun x => rd (x-1/2)) by unfold rd;fun_prop).aestronglyMeasurable,
    integral_map e.aemeasurable (show Continuous rd by unfold rd;fun_prop).aestronglyMeasurable] at t
  exact t

theorem indirectNegative [IsProbabilityMeasure P] (u : Measurable W₁) (v : Measurable W₂) :
    (∫ x, (sigmoid (-2+1/2+W₂ x/3)-sigmoid (-2+W₂ x/3)) *
      (sigmoid (-1/2+W₁ x/3+W₂ x/3)-sigmoid (W₁ x/3+W₂ x/3)) ∂P) < 0 := by
  let f (x : Ω) := (sigmoid (-2+1/2+W₂ x/3)-sigmoid (-2+W₂ x/3)) *
      (sigmoid (-1/2+W₁ x/3+W₂ x/3)-sigmoid (W₁ x/3+W₂ x/3))
  have d (a b : ℝ) : |sigmoid a - sigmoid b| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith [sigmoid_le_one a,sigmoid_le_one b,sigmoid_nonneg a,sigmoid_nonneg b])
  have i : Integrable f P := by
    have m : Measurable f := by unfold f;fun_prop
    apply Integrable.of_bound m.aestronglyMeasurable 1
    filter_upwards with x
    unfold f;rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (d _ _)).trans (d _ _)
  have l (x : Ω) : 0 < - f x := neg_pos.mpr (mediated _ _)
  have k : 0 < ∫ x, -f x ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (l x).le) i.neg]
    simp [Function.support,(l _).ne']
  rw [integral_neg,neg_pos] at k
  exact k

end Binary

end
end CausalEconometrics.Mediation
