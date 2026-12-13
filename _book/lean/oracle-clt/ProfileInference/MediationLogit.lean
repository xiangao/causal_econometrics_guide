import ProfileInference.MediationMoving
import ProfileInference.GFormulaLogit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open Influence ATT Metric Cox
namespace Logistic
variable {Ω Z J : Type} [MeasurableSpace Z] [MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} {P : Measure Z} {U : ℕ → Ω → Z} {X : Z → J → ℝ}
  {b c : J → ℝ} {Y : Z → ℝ}

def change (X : Z → J → ℝ) (b c : J → ℝ) (z : Z) :=
  (sigmoid (lin (X z) c) - sigmoid (lin (X z) b)) * (lin (X z) c - lin (X z) b)

def row (X : Z → J → ℝ) (Y : Z → ℝ) (c : J → ℝ) (j : J) (z : Z) :=
  (sigmoid (lin (X z) c) - Y z)*X z j

def gradient (X : Z → J → ℝ) (Y : Z → ℝ) (U : ℕ → Ω → Z) (n : ℕ) (ω : Ω) (c : J → ℝ) (j : J) :=
  scoreMean n (fun i => row X Y c j (U i ω))

/-- The population score can vanish at a working model's pseudo-true parameter. -/
structure Target (P : Measure Z) (X : Z → J → ℝ) (Y : Z → ℝ) (b : J → ℝ) : Prop where
  meas : ∀ j, Measurable (fun z => X z j)
  first : Integrable (fun z => size (X z)) P
  rank : ∀ c, c ≠ b → 0 < P {z | lin (X z) c ≠ lin (X z) b}
  mr : ∀ j, Measurable (row X Y b j)
  ir : ∀ j, Integrable (row X Y b j) P
  equation : ∀ j, (∫ z, row X Y b j z ∂P) = 0

omit [MeasurableSpace Z] in
theorem nonnegative (X : Z → J → ℝ) (b c : J → ℝ) (z : Z) : 0 ≤ change X b c z := by
  rcases le_total (lin (X z) b) (lin (X z) c) with h|h
  · exact mul_nonneg (sub_nonneg.mpr (sigmoid_le h)) (sub_nonneg.mpr h)
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (sigmoid_le h)) (sub_nonpos.mpr h)

namespace Target
variable (h : Target P X Y b)
include h

theorem regular (c : J → ℝ) : Local P (change X b) c (fun z => size (X z)*(1+dist c b)) := by
  have m (u : J → ℝ) : Measurable (fun z => lin (X z) u) :=
    Finset.measurable_sum _ fun j _ => (h.meas j).mul_const _
  have l (z : Z) : Continuous (lin (X z)) := by unfold lin;fun_prop
  refine ⟨fun u => (((continuous_sigmoid.measurable.comp (m u)).sub
    (continuous_sigmoid.measurable.comp (m b)))).mul ((m u).sub (m b)),
    fun z => ((continuous_sigmoid.comp (l z)).sub continuous_const).mul
      ((l z).sub continuous_const),?_,h.first.mul_const _⟩
  intro u hu z
  rw [change,abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (show |sigmoid (lin (X z) u) -
    sigmoid (lin (X z) b)| ≤ 1 from abs_le.mpr (by
      constructor <;> linarith [sigmoid_nonneg (lin (X z) u),sigmoid_le_one (lin (X z) u),
        sigmoid_nonneg (lin (X z) b),sigmoid_le_one (lin (X z) b)])))
  exact (lip _ _ _).trans (mul_le_mul_of_nonneg_left ((dist_triangle u c b).trans
    (add_le_add_left (mem_closedBall.mp hu) _)) (by unfold size;positivity))

theorem positive (ne : c ≠ b) : 0 < ∫ z, change X b c z ∂P := by
  rw [integral_pos_iff_support_of_nonneg (nonnegative X b c) (h.regular c).integrable]
  apply (h.rank c ne).trans_le
  apply measure_mono
  intro z p
  exact mul_ne_zero (sub_ne_zero.mpr (sigmoid_injective.ne p)) (sub_ne_zero.mpr p)

theorem atTruth (data : Sample μ P U) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => size (gradient X Y U n ω b)) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr (fun j => BLP.Model.strong data (h.mr j) (h.ir j))] with ω l
  simpa only [h.equation,size,gradient,abs_zero,sum_const_zero] using
    tendsto_finsetSum univ (fun j _ => (l j).abs)

end Target
end Logistic

end
end CausalEconometrics.Mediation
