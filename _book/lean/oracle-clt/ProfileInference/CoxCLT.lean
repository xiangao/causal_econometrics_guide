import ProfileInference.CoxSequential

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Sequential
open Complex

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {X : ℕ → Ω → ℝ} {B : Ω → ℝ}

/-- Martingale difference CLT with a predictable bound tending to zero
and almost sure convergence of the sum of realized squared increments. -/
theorem normal (S : ℕ → Ω → ℝ) (ms : ∀ n, Measurable (S n))
    (Y : ℕ → ℕ → Ω → ℝ) (C : ℕ → Ω → ℝ) (v : ℝ) (p : 0 ≤ v)
    (c : ∀ n, Centered P n (Y n) (C n))
    (s : ∀ᵐ ω ∂P, ∀ n, ∑ i ∈ range n, Y n i ω = S n ω)
    (small : ∀ᵐ ω ∂P, Tendsto (fun n => C n ω) atTop (𝓝 0))
    (var : ∀ᵐ ω ∂P, Tendsto (fun n => energy (fun i => Y n i ω) n) atTop (𝓝 v)) :
    TendstoInDistribution S atTop id (fun _ => P) (gaussianReal 0 v.toNNReal) := by
  refine ⟨fun n => (ms n).aemeasurable, aemeasurable_id, ?_⟩
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro u
  change Tendsto (fun n => charFun (P.map (S n)) u) atTop
    (𝓝 (charFun ((gaussianReal 0 v.toNNReal).map id) u))
  rw [Measure.map_id,charFun_gaussianReal,show Complex.exp
      ((u:ℂ)*↑(0:ℝ)*I - ↑(v.toNNReal:ℝ)*(u:ℂ)^2/2) = scale (u^2*v) by
    rw [Real.coe_toNNReal _ p,scale,Complex.ofReal_exp];push_cast;ring_nf]
  refine characteristic S u _ (by positivity) ms (fun n i ω => u*Y n i ω)
    (fun n ω => |u| * C n ω) (fun n => (c n).mul u) ?_ ?_ ?_
  · filter_upwards [s] with ω e
    intro n
    rw [← mul_sum,e n]
  · filter_upwards [small] with ω l
    simpa using l.const_mul |u|
  filter_upwards [var] with ω l
  simpa only [energy,mul_pow,← mul_sum] using l.const_mul (u^2)

end Sequential

end
end CausalEconometrics.Cox
