import ProfileInference.MediationPredict

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open GFormula
variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {Y V : Ω → ℝ}
  {Ξ I J K : Type} [MeasurableSpace Ξ] [Fintype I] [Fintype J] [Fintype K]
  {μ : Measure Ξ} {U : ℕ → Ξ → Ω}
open Cox Metric ATT
namespace Logistic
variable (data : Sample μ P U) (h : Cell P G A B Y V)
  (q : Fit P μ U G I) (r : Fit P μ U G J) (s : Fit P μ U G K)

def estimate (A B : Set Ω) (Y : Ω → ℝ)
    (q : Fit P μ U G I) (r : Fit P μ U G J) (s : Fit P μ U G K) (n : ℕ) (ω : Ξ) :=
  empirical (corrected A B Y (predict q.eval) (ipw r.eval s.eval)) U n ω
    (q.estimate n ω,r.estimate n ω,s.estimate n ω)

include data h

theorem gcomp (valid : ∀ᵐ x ∂P, predict q.eval q.limit x = outcome P G A B Y x) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empirical (predict q.eval) U n ω (q.estimate n ω))
      atTop (𝓝 (∫ x, V x ∂P)) := by
  rw [← h.standardize,← integral_congr_ae valid]
  filter_upwards [((prediction q.base).regular (P := P) h.sub q.limit).moving data,
    q.target.consistent data q.accurate] with ω l v
  exact l _ v

variable (my : Measurable Y) (y : ∀ x, Y x ∈ Set.Icc 0 1)
  (fin : Integrable (envelope r.eval r.limit * envelope s.eval s.limit) P)
include my y fin

theorem aipw (correct : ∀ᵐ x ∂P, predict q.eval q.limit x = outcome P G A B Y x ∨
    predict r.eval r.limit x * predict s.eval s.limit x = joint P G A B x) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => estimate A B Y q r s n ω) atTop (𝓝 (∫ x, V x ∂P)) := by
  have l := q.target.consistent data q.accurate
  have g := r.target.consistent data r.accurate
  have j := s.target.consistent data s.accurate
  apply h.convergence (prediction q.base) (weights r.base s.base r.limit s.limit)
    my y fin data (c := q.estimate) (r := fun n ω => (r.estimate n ω,s.estimate n ω)) l
  · filter_upwards [g,j] with ω a b using a.prodMk_nhds b
  filter_upwards [correct,h.positive] with x e p
  exact e.imp_right fun u => by rw [factor,u,inv_mul_cancel₀ p.ne']

theorem inverseWeighted
    (valid : ∀ᵐ x ∂P, predict r.eval r.limit x * predict s.eval s.limit x = joint P G A B x) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => Influence.scoreMean n (fun j =>
      ipw r.eval s.eval (r.estimate n ω,s.estimate n ω) (U j ω) *
        (A ∩ B).indicator Y (U j ω))) atTop (𝓝 (∫ x, V x ∂P)) := by
  have a : Predict G (fun _ : ℝ => (0 : Ω → ℝ)) :=
    ⟨fun _ => measurable_const,fun _ => continuous_const,fun _ _ => le_rfl,fun _ _ => zero_le_one⟩
  have v := h.convergence a (weights r.base s.base r.limit s.limit) my y fin data
    (c := fun _ _ => 0) (a := 0) (r := fun n ω => (r.estimate n ω,s.estimate n ω))
    (Eventually.of_forall fun _ => tendsto_const_nhds)
    (by filter_upwards [r.target.consistent data r.accurate,s.target.consistent data s.accurate]
          with ω p l using p.prodMk_nhds l)
    (by filter_upwards [valid,h.positive] with x e p
        exact Or.inr (by rw [factor,e,inv_mul_cancel₀ p.ne']))
  simpa only [empirical,corrected,augment,sub_zero,zero_add,Pi.mul_apply] using v

end Logistic

end
end CausalEconometrics.Mediation
