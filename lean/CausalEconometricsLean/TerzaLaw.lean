import CausalEconometricsLean.PoissonIV

open MeasureTheory ProbabilityTheory Filter Set Real
namespace CausalEconometrics.Terza
noncomputable section

open PoissonIV

def Φ (x : ℝ) := ∫ v in Iic x, gaussianPDFReal 0 1 v
def side (d : Bool) (x : ℝ) := if d then x else -x
def arm (d : Bool) (x : ℝ) := if d then Ici (-x) else Iio (-x)
def prob (d : Bool) (x : ℝ) := Φ (side d x)
def h (d : Bool) (x r : ℝ) := exp (r^2/2) * (prob d (x+r) / prob d x)

theorem positive (d : Bool) (x : ℝ) : 0 < prob d x := (standardNormalScore _).2.2

theorem shifted (d : Bool) (x r : ℝ) :
    (∫ v in arm d x, gaussianPDFReal r 1 v) = prob d (x+r) := by
  have e (v : ℝ) : gaussianPDFReal 0 1 (v-r) = gaussianPDFReal r 1 v := by
    rw [gaussianPDFReal_sub,zero_add]
  cases d
  · change (∫ v in Iio (-x), gaussianPDFReal r 1 v) =
      ∫ v in Iic (-(x+r)), gaussianPDFReal 0 1 v
    rw [integral_Iic_eq_integral_Iio,← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Iio,← integral_sub_right_eq_self
        ((Iio (-(x+r))).indicator (gaussianPDFReal 0 1)) r]
    apply integral_congr_ae
    filter_upwards with v
    simp only [indicator,mem_Iio,e,show v-r < -(x+r) ↔ v < -x by constructor <;> intro <;> linarith]
  · change (∫ v in Ici (-x), gaussianPDFReal r 1 v) =
      ∫ v in Iic (x+r), gaussianPDFReal 0 1 v
    rw [← integral_indicator measurableSet_Ici,← integral_indicator measurableSet_Iic,
      ← integral_sub_left_eq_self ((Iic (x+r)).indicator (gaussianPDFReal 0 1)) volume r]
    apply integral_congr_ae
    filter_upwards with v
    have t : gaussianPDFReal 0 1 (r-v) = gaussianPDFReal r 1 v := by
      rw [← e v,← neg_sub v r]
      simp [gaussianPDFReal_def]
      left; ring
    simp only [indicator,mem_Ici,mem_Iic,t,
      show r-v ≤ x+r ↔ -x ≤ v by constructor <;> intro <;> linarith]

theorem probability (d : Bool) (x : ℝ) :
    (∫ v in arm d x, gaussianPDFReal 0 1 v) = prob d x := by simpa using shifted d x 0

theorem partition (x : ℝ) : prob true x + prob false x = 1 := by
  rw [← probability,← probability]
  have a : arm false x = (arm true x)ᶜ := by simp [arm]
  rw [a,integral_add_compl (by simp [arm]) (integrable_gaussianPDFReal 0 1),
    integral_gaussianPDFReal_eq_one 0 one_ne_zero]

theorem lower (x : ℝ) : prob false x = 1-Φ x := by
  exact eq_sub_of_add_eq' (partition x)

theorem exactArm (d : Bool) (x r : ℝ) :
    (∫ v in arm d x, exp (r*v) * gaussianPDFReal 0 1 v) / prob d x = h d x r := by
  have e := terzaArmIntegral (arm d x) r (by rw [probability]; exact positive _ _)
  rw [probability,shifted d x r] at e
  exact e

/-- Conditional on the covariates, m is the latent-error conditional
mean of the count. Only its values on the observed arm matter. -/
theorem conditional (d : Bool) (x r a : ℝ) (m : ℝ → ℝ)
    (model : ∀ᵐ v ∂volume.restrict (arm d x), m v = exp (a+r*v)) :
    (∫ v in arm d x, m v * gaussianPDFReal 0 1 v) / prob d x = exp a * h d x r := by
  have eq : (∫ v in arm d x, m v * gaussianPDFReal 0 1 v) =
      ∫ v in arm d x, exp a * (exp (r*v) * gaussianPDFReal 0 1 v) := by
    apply integral_congr_ae
    filter_upwards [model] with v hv
    rw [hv,exp_add,mul_assoc]
  rw [eq,integral_const_mul,mul_div_assoc,exactArm]

theorem mixture (x r : ℝ) :
    prob true x * h true x r + prob false x * h false x r = exp (r^2/2) := by
  have t (d : Bool) : prob d x * h d x r = exp (r^2/2)*prob d (x+r) := by
    rw [h,mul_left_comm,mul_div_cancel₀ _ (positive d x).ne']
  rw [t,t,← mul_add,partition,mul_one]

end
end CausalEconometrics.Terza
