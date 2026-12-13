import ProfileInference.BackdoorInformation

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap CausalEconometrics.FrontDoor
open scoped Topology
namespace CausalEconometrics.Backdoor
noncomputable section

open Real CausalEconometrics.ProfileInference

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Obs} {U : ℕ → Ω → Obs} {R : ℕ → ℕ → Ω → ℕ} {B : ℕ}

theorem equationMeas (j : Fin 5) : Measurable (equations 0 j) := by
  have ma := armMeas
  unfold equations
  fin_cases j <;> simp [shift,meanShift,err] <;> fun_prop

theorem Model.eqThird (h : Model P Z) (j : Fin 5) :
    MemLp (fun w => equations 0 j (Z w)) 3 P := by
  have m : AllMom P (fun w => arm (Z w)) := by
    intro n _
    apply MemLp.of_bound (armMeas.comp h.meas).aestronglyMeasurable 1
    filter_upwards with w
    simp only [Function.comp_apply,arm]; split <;> simp
  have p : AllMom P (fun w => sigmoid (Z w).2.1) := by
    intro n _
    have mz := h.meas
    apply MemLp.of_bound (by fun_prop) 1
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_of_nonneg (sigmoid_nonneg _)]
    exact sigmoid_le_one _
  have a := p.add m.neg
  have x := normalMom h.covariate
  have b := (normalMom h.residual).neg
  fin_cases j <;> simp [equations,shift,meanShift,sub_eq_add_neg]
  · exact a.third
  · exact (a.mul x).third
  · exact b.third
  · simpa using (b.mul m).third
  · simpa using (b.mul x).third

def ea (j : Fin 5) (a : Bool) (x : ℝ) :=
  let u := sigmoid x - arm (a,x,0)
  ![u,u*x,0,0,0] j

def eb (j : Fin 5) (a : Bool) (x : ℝ) := ![0,0,-1,-arm (a,x,0),-x] j

theorem Model.eqCenter (h : Model P Z) (j : Fin 5) :
    (∫ w, equations 0 j (Z w) ∂P) = 0 := by
  rw [h.quadratic (equations 0 j) (ea j) (eb j) (fun _ _ => 0)
    ((h.eqThird j).integrable (by norm_num))]
  · have eq (x : ℝ) : probability x * ea j true x + (1 - probability x) * ea j false x = 0 := by
      fin_cases j <;> simp [ea,arm,probability,sigmoid_def] <;> ring
    simp only [zero_div,add_zero,eq,integral_zero]
  · rintro ⟨a,x,y⟩
    cases a <;> fin_cases j <;> simp [equations,ea,eb,shift,meanShift,arm] <;> ring

theorem trueRate (h : Seeds P U) (r : Indices P R) (m : Model P (U 0)) (i : Fin B)
    (j : Fin 5) : TendstoInMeasure (repeated P B) (fun n z =>
      scale n * eqMean (rows R U n z i) n 0 j) atTop 0 := by
  have small : TendstoInMeasure (repeated P B) (fun n _ => (scale n)⁻¹) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_inv_atTop_zero.comp scaleTop)
  have l := negligibleProduct h r (equationMeas j) (m.eqThird j) i
    (fun _ => measurable_const) small
  simp only [m.eqCenter,sub_zero] at l
  have eq (n : ℕ) (x : ℝ) : (scale n)⁻¹ * (root n * x) = scale n * x := by
    have v : root n = scale n ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
    rw [v]
    by_cases z : scale n = 0
    · simp [z]
    field_simp
  simp only [eq] at l
  exact l

end
end CausalEconometrics.Backdoor
