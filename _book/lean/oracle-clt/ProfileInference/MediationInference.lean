import ProfileInference.MediationProducts

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

namespace Intervention

variable {Z M : Type} [Fintype Z] [Fintype M]

open ATT Gates Influence
open LMTP (Rows MSE)

variable {Ω O : Type} [MeasurableSpace Ω] [MeasurableSpace O]
  {P : Measure Ω} {μ : Measure O} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → O} {X : O → ℝ} {θ : ℝ} {F I : Rows Ω} {T : ℕ → Ω → ℝ}
  {l r : ℕ → ℕ → Ω → Inputs Z M}

theorem subtractRows {A B : Rows Ω} (a : Small P A) (b : Small P B) :
    Small P (fun n i t => A n i t - B n i t) := by
  have h : Small P (fun n i t => -(B n i t)) := by
    refine ⟨fun n i => (b.meas n i).neg,?_,?_⟩
    · have z := b.first
      rw [tendstoInMeasure_iff_dist] at z ⊢
      simp only [scale,avg,Influence.scoreMean,sum_neg_distrib,neg_div,mul_neg,
        Pi.zero_apply,Real.dist_eq,sub_zero,abs_neg] at z ⊢
      exact z
    · unfold square; simp only [neg_sq]; exact b.second
  simp only [sub_eq_add_neg]
  exact a.add h

omit [MeasurableSpace O] in
/-- Separate stochastic fluctuations from the conditional bias products.
For a normalized fold the fluctuation condition also includes changes
from dividing each correction by its fold weight average. -/
theorem fittedError (a : Inputs.Rates l P) (b : Inputs.Rates r P)
    (noise : Small P (fun n i t => F n i t - X (U i t) -
      ((l n i t).drift - (r n i t).drift))) :
    Small P (fun n i t => F n i t - X (U i t)) := by
  have e := noise.add (subtractRows (Inputs.negligible l a) (Inputs.negligible r b))
  simpa only [sub_add_cancel] using e

theorem oneStep (s : Sample P μ U) (mx : Measurable X)
    (lp : MemLp X 2 μ) (mean : ∫ z, X z ∂μ = θ)
    (a : Inputs.Rates l P) (b : Inputs.Rates r P)
    (mf : ∀ n i, Measurable (F n i))
    (noise : Small P (fun n i t => F n i t - X (U i t) -
      ((l n i t).drift - (r n i t).drift)))
    {v : ℝ} (hv : 0 < v) (var : Var[fun z => X z - θ; μ] = v) (crit : ℝ) (hc : 0 ≤ crit) :
    WaldLimits P (avg F) (fun n t => Influence.scoreSE n (fun i => F n i t-avg F n t))
      θ (Real.sqrt v) crit := by
  have zero : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0:ℝ)) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  apply interval (F := F) s mx lp mean _ hv var crit hc
  refine ⟨fun n => by unfold avg Influence.scoreMean; fun_prop,mf,fittedError a b noise,?_,?_⟩
  · unfold MSE square
    simpa [Influence.scoreMean] using zero
  · simpa using zero

end Intervention

end
end CausalEconometrics.Mediation
