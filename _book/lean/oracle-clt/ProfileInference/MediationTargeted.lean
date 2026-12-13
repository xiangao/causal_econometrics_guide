import ProfileInference.MediationInference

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
  {U : ℕ → Ω → O} {X : O → ℝ} {θ : ℝ} {I V Y H D : Rows Ω}
  {l r : ℕ → ℕ → Ω → Inputs Z M}

def augmented (V Y H D : Rows Ω) : Rows Ω :=
  fun n i t => V n i t + Y n i t + H n i t + D n i t

/-- Tolerances concern the three residuals evaluated jointly at the
final fits. The variance estimate may retain the initial rows I. -/
theorem targeted (s : Sample P μ U) (mx : Measurable X)
    (lp : MemLp X 2 μ) (mean : ∫ z, X z ∂μ = θ)
    (a : Inputs.Rates l P) (b : Inputs.Rates r P)
    (mv : ∀ n i, Measurable (V n i)) (mi : ∀ n i, Measurable (I n i))
    (my : ∀ n i, Measurable (Y n i)) (mh : ∀ n i, Measurable (H n i))
    (md : ∀ n i, Measurable (D n i))
    (noise : Small P (fun n i t => augmented V Y H D n i t - X (U i t) -
      ((l n i t).drift - (r n i t).drift)))
    (gap : MSE P (fun n i t => I n i t - augmented V Y H D n i t))
    (out : TendstoInMeasure P (scale Y) atTop 0)
    (hist : TendstoInMeasure P (scale H) atTop 0)
    (med : TendstoInMeasure P (scale D) atTop 0)
    {v : ℝ} (hv : 0 < v) (var : Var[fun z => X z - θ; μ] = v) (crit : ℝ) (hc : 0 ≤ crit) :
    WaldLimits P (avg V) (fun n t => scoreSE n (fun i => I n i t-avg V n t))
      θ (Real.sqrt v) crit := by
  apply interval (F := augmented V Y H D) s mx lp mean _ hv var crit hc
  refine ⟨fun n => by unfold avg scoreMean; fun_prop,mi,fittedError a b noise,gap,?_⟩
  have e : (fun (n : ℕ) t => Real.sqrt n * (avg (augmented V Y H D) n t - avg V n t)) =
      fun n t => scale Y n t + scale H n t + scale D n t := by
    funext n t
    unfold scale avg augmented
    rw [finalScore,mul_add,mul_add]
  rw [e]
  have add {f g : ℕ → Ω → ℝ} (mf : ∀ n, Measurable (f n)) (mg : ∀ n, Measurable (g n))
      (x : TendstoInMeasure P f atTop 0) (y : TendstoInMeasure P g atTop 0) :
      TendstoInMeasure P (fun n t => f n t + g n t) atTop 0 := by
    apply pairLimit x y (fun n => (mf n).add (mg n))
    filter_upwards with t
    intro k _ a b
    simpa using a.add b
  exact add (fun n => by unfold scale avg scoreMean; fun_prop)
    (fun n => by unfold scale avg scoreMean; fun_prop)
    (add (fun n => by unfold scale avg scoreMean; fun_prop)
      (fun n => by unfold scale avg scoreMean; fun_prop) out hist) med

end Intervention

end
end CausalEconometrics.Mediation
