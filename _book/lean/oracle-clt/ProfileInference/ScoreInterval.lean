import ProfileInference.ScoreRemainder
import ProfileInference.ScoreMeasure
import ProfileInference.TableVariance

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {F : Score I J} {c : Vec J → ℝ} {θ : Vec J} {μ : Vec I}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Vec I} {b : ℕ → Ω → Vec J}

theorem Regular.normal (h : Regular F c θ μ) (s : Sample P X μ) (f : Fit P X F θ b) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (c (b n ω) - c θ))
      atTop id (fun _ => P) (gaussianReal 0 (variance P X F c θ μ).toNNReal) := by
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ (s.normal h.centerIF)
    (h.remainder s f)
  exact fun n => (measurable_const.mul
    ((h.target.continuous.measurable.comp (f.meas n)).sub measurable_const)).aemeasurable

def se (X : ℕ → Ω → Vec I) (F : Score I J) (c : Vec J → ℝ)
    (b : ℕ → Ω → Vec J) (n : ℕ) (ω : Ω) :=
  Real.sqrt (estimate X F c b n ω / n)

theorem Regular.interval (h : Regular F c θ μ) (s : Sample P X μ) (f : Fit P X F θ b)
    (pos : 0 < variance P X F c θ μ) (z : ℝ) (hz : 0 ≤ z) :
    Influence.WaldLimits P (fun n ω => c (b n ω)) (se X F c b) (c θ)
      (Real.sqrt (variance P X F c θ μ)) z := by
  let σ : NNReal := ⟨Real.sqrt (variance P X F c θ μ),Real.sqrt_nonneg _⟩
  have sp : 0 < (σ:ℝ) := Real.sqrt_pos.mpr pos
  have eq : (variance P X F c θ μ).toNNReal = σ^2 := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ pos.le,NNReal.coe_pow]
    exact (Real.sq_sqrt pos.le).symm
  have clt := h.normal s f
  rw [eq] at clt
  have ms (n) : Measurable (se X F c b n) := ((h.measEstimate s f n).div_const _).sqrt
  apply Bootstrap.waldFromScale σ sp ms (by simp [se]) _ clt z hz
  apply tendstoInMeasure_of_tendsto_ae (fun n =>
    (measurable_const.mul (ms n)).aestronglyMeasurable)
  filter_upwards [h.varianceLimit s f] with ω hw
  apply hw.sqrt.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Pi.mul_apply,se,Real.sqrt_div' _ (Nat.cast_nonneg _)]
  rw [mul_div_cancel₀ _ (by positivity : Real.sqrt n ≠ 0)]

end
end CausalEconometrics.QMLInference
