import ProfileInference.KernelStudent

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Dose
noncomputable section
open scoped RealInnerProductSpace
open Module
variable {ι : Type} [Fintype ι]

def se (W : Space ι) (a k y : Vec ι) :=
  ‖weight W a k‖ * scale (augment W k) y

variable (W : Space ι) (a k m : Vec ι) (σ : ℝ)

theorem nonzeroWeight (hk : k ∉ W) (ha : a ∈ W) : weight W a k ≠ 0 := by
  have h := norm_pos_iff.mpr (mt (residualZero W k).mp hk)
  have q := kernelNorm W a k ha
  intro he
  rw [he,norm_zero] at q
  nlinarith [sq_nonneg ‖a‖]

theorem kernelStudent (ha : a ∈ W) (hm : m ∈ W) (hn : weight W a k ≠ 0)
    (hs : 0 < σ) :
    MeasurePreserving (fun z =>
      (estimate W a k (m + σ • z) - ⟪a,m⟫) / se W a k (m + σ • z))
      (stdGaussian (Vec ι)) (student (df (augment W k))) := by
  have h : (fun z => (estimate W a k (m + σ • z) - ⟪a,m⟫) / se W a k (m + σ • z)) =
      fun z => ⟪weight W a k,z⟫ / (‖weight W a k‖ * scale (augment W k) z) := by
    funext z
    rw [kernelError W a k ha m hm,se,scaleSignal _ (within W k hm) hs,
      mul_left_comm _ σ,mul_div_mul_left _ _ hs.ne']
  rw [h]
  exact studentLaw _ _ (weightInside W k ha) hn

def central (q : ℝ) := {t : ℝ | |t| ≤ q}

/-- The event uses an observable standard error. The reference probability
is defined by one normal divided by the RMS of r independent normals. -/
theorem kernelCoverage (ha : a ∈ W) (hm : m ∈ W) (hn : weight W a k ≠ 0)
    (hs : 0 < σ) (hr : 0 < df (augment W k)) (q : ℝ) :
    stdGaussian (Vec ι) {z | |estimate W a k (m + σ • z) - ⟪a,m⟫| ≤
      q * se W a k (m + σ • z)} = student (df (augment W k)) (central q) := by
  have hc : MeasurableSet (central q) := measurableSet_le (by fun_prop) measurable_const
  rw [← (kernelStudent W a k m σ ha hm hn hs).measure_preimage hc.nullMeasurableSet]
  apply measure_congr
  filter_upwards [scalePositive _ _ (weightInside W k ha) hn hr] with z hz
  have h : 0 < se W a k (m + σ • z) := by
    rw [se,scaleSignal _ (within W k hm) hs]
    exact mul_pos (norm_pos_iff.mpr hn) (mul_pos hs hz)
  simp only [Set.mem_ofPred_eq,Set.mem_preimage,central,abs_div,abs_of_pos h,div_le_iff₀ h]

end
end CausalEconometrics.Dose
