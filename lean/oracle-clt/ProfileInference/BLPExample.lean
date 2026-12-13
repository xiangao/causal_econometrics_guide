import ProfileInference.BLPForest

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  [Fintype I] [DecidableEq I] {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

namespace Example

/-- Moment assumptions for the simulation. The noise u in the oracle
score is the weighted shock in trueScore. -/
structure Design (μ : Measure Z) where
  x : Fin 6 → Z → ℝ
  u : Z → ℝ
  one : ∀ z, x 0 z = 1
  mx : ∀ k, Measurable (x k)
  unit : ∀ k z, |x k z| ≤ 1
  second : gram μ x = G
  mu : Measurable u
  lp : MemLp u 2 μ
  orth : ∀ j, ∫ z, x j z * u z ∂μ = 0

namespace Design
variable (D : Design μ)

def tau (z : Z) := 1+2*D.x 1 z

def model : Model μ (Fin 6) where
  x := D.x
  score := fun z => D.tau z + D.u z
  b := beta
  mx := D.mx
  unit := D.unit
  ms := (measurable_const.add ((D.mx 1).const_mul _)).add D.mu
  moment := by simpa only [effect D.x D.one,tau,add_sub_cancel_left] using D.lp
  normal j := by simpa only [effect D.x D.one,tau,add_sub_cancel_left] using D.orth j
  rank := by rw [D.second]; exact fullRank

omit [IsProbabilityMeasure μ] in
theorem x1Row (z : Z) : D.model.influence 1 z = (12*D.x 1 z - 6)*D.u z := by
  simp only [Model.influence,Model.weight,Model.residual,model,D.second,inverse,
    effect D.x D.one,tau,add_sub_cancel_left]
  norm_num [B,Fin.sum_univ_succ,D.one]
  ring_nf; simp

theorem projection (s : Sample P μ U) (a : D.model.Approx P U F) :
    (∀ b, b ≠ beta → D.model.loss D.tau beta < D.model.loss D.tau b) ∧
    ∀ j, let v := Var[D.model.influence j; μ]
         TendstoInDistribution (fun (n : ℕ) t =>
           Real.sqrt n * (D.model.coef U F j n t - beta j))
           atTop id (fun _ => P) (gaussianReal 0 v.toNNReal) ∧
         TendstoInMeasure P (D.model.variance U F j) atTop (fun _ => v) ∧
         (0 < v → ∀ z : ℝ, 0 ≤ z →
           WaldLimits P (D.model.coef U F j) (D.model.se U F j) (beta j) (Real.sqrt v) z) := by
  have e : D.tau = predict D.model.x beta := (funext (effect D.x D.one)).symm
  apply D.model.bestLinearProjection s a
  · rw [e]; exact D.model.predLp _
  intro j
  simp only [model,sub_add_cancel_left,mul_neg,integral_neg,D.orth,neg_zero]

omit [IsProbabilityMeasure μ] in
theorem oracleApprox (s : Sample P μ U) :
    D.model.Approx P U (fun _ i => D.model.score ∘ U i) := by
  have zero : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0:ℝ)) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  refine ⟨fun _ i => D.model.ms.comp (s.meas i),?_,?_⟩
  · intro k
    unfold Model.shift
    simpa [Model.delta,scoreMean] using zero
  simpa [smallSquare,scoreMean] using zero

end Design
end Example

end
end CausalEconometrics.BLP
