import ProfileInference.EntropyWeightIt
import ProfileInference.RefitRule

open Filter MeasureTheory
open scoped Topology
namespace CausalEconometrics.Entropy.Joint
open Bootstrap Regression
noncomputable section

variable {I J Ω : Type*} [Fintype I] [Fintype J] {x : I → J → ℝ} {a p y : I → ℝ}

theorem exactEquations (h : Model x a p) (y : I → ℝ) :
    errors x a y p (rootFit x a y p) = 0 := by
  have fit := h.localFit.2.self_of_nhds
  refine Prod.ext fit.1 (Prod.ext ?_ ?_)
  · simp only [errors,rootFit,normal,IPWRA.fit,treatedWeight,Prod.snd_zero,Prod.fst_zero,
      h.first.self_apply_inverse,sub_self]
  · simp only [errors,rootFit,normal,IPWRA.fit,controlWeight,Prod.snd_zero,fit.2.self_apply_inverse,
      sub_self]

variable [MeasurableSpace Ω] [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {r : Rule I J}

theorem precisionFromScores (sample : UniformSeeds P U) (hp : Weights p)
    (check : ∀ q : ℕ → I → ℝ, Tendsto q atTop (𝓝 p) → ∀ᶠ n in atTop,
      size (errors x a y (q n) (r n (q n))) ≤ tolerance n) :
    Precision P U x a y p r := by
  apply tendstoInMeasure_of_tendsto_ae (fun n => (tableStatistic (sample.tableMeas p n)
    (tableRational U p n) (fun q => root n * size (errors x a y q (r n q)))).aestronglyMeasurable)
  filter_upwards [sample.law hp] with ω law
  apply squeeze_zero_norm' _ toleranceRate
  filter_upwards [check _ law] with n hn
  have nn : 0 ≤ root n := Real.sqrt_nonneg _
  change ‖root n * size (errors x a y (table U p n ω) (r n (table U p n ω)))‖ ≤ _
  have sn (e : Fit J) : 0 ≤ size e := add_nonneg (sq_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg nn (sn _))]
  exact mul_le_mul_of_nonneg_left hn nn

theorem exactPrecision (sample : UniformSeeds P U) (hp : Weights p)
    (h : Model x a p) (y : I → ℝ) :
    Precision P U x a y p (fun _ => rootFit x a y) := by
  apply precisionFromScores sample hp
  intro q lim
  filter_upwards [lim.eventually h.near] with n hn
  simp only [exactEquations hn,size,Prod.fst_zero,Prod.snd_zero,norm_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add]
  exact (tolerancePos n).le

end
end CausalEconometrics.Entropy.Joint
