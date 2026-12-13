import ProfileInference.KMCapped

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open ATT Influence IPTW

theorem rescale (x : Rows) (n : ℕ) (t k : ℝ) (hk : k ≠ 0) :
    ({x with w := fun i => k*x.w i} : Rows).km n t = x.km n t := by
  unfold Rows.km survival
  apply prod_congr rfl
  intro u _
  have d : ({x with w := fun i => k*x.w i} : Rows).d n u = k*x.d n u := by
    simp only [Rows.d,Rows.loss,← mul_div_assoc,mul_sum,mul_ite,mul_zero]
  have r : ({x with w := fun i => k*x.w i} : Rows).r n u = k*x.r n u := by
    simp only [Rows.r,scoreMean,← mul_div_assoc,mul_sum,mul_ite,mul_zero]
  rw [d,r,mul_div_mul_left _ _ hk]

variable {Z Ω J : Type} [MeasurableSpace Z] [MeasurableSpace Ω] [Fintype J]
  {P : Measure Z} {μ : Measure Ω} {U : ℕ → Ω → Z}

def logWeight (v β : J → ℝ) := -log (sigmoid (∑ j, v j * β j))

/-- Sign the feature vector by +1 for a treated row and −1 for a
control. Then this is log of the inverse probability of the arm taken. -/
theorem logit (data : Sample μ P U) (X : Z → J → ℝ) (β : J → ℝ)
    (γ : ℕ → Ω → J → ℝ) (d : ℕ → Ω → ℝ)
    (m : Measurable (fun z => ∑ j, |X z j|)) (i : Integrable (fun z => ∑ j, |X z j|) P)
    (est : ∀ᵐ ω ∂μ, ∀ n j, |β j - γ n ω j| ≤ d n ω)
    (lim : ∀ᵐ ω ∂μ, Tendsto (fun n => d n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => error n (fun i => logWeight (X (U i ω)) β)
      (fun i => logWeight (X (U i ω)) (γ n ω))) atTop (𝓝 0) := by
  filter_upwards [BLP.Model.strong data m i,est,lim] with ω h l e
  have b := fitLoss (I := Unit) (s := fun _ => -1) (by simp) (fun i _ => X (U i ω))
    (fun _ => β) (fun n _ => γ n ω) (fun _ => 1) (fun n _ j => l n j) e
    (a := ∫ z, ∑ j, |X z j| ∂P) (by simpa using h)
  simpa [IPTW.loss,logSW,error,logWeight] using b

end
end CausalEconometrics.KM
