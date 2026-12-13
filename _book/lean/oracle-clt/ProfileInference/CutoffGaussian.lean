import OracleCLT
import ProfileInference.CutoffNeighbors

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Cutoff
noncomputable section

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
variable {Z : ι → Ω → ℝ} {a m σ : ι → ℝ} {s : ℝ}

def draw (m σ : ι → ℝ) (Z : ι → Ω → ℝ) (ω : Ω) (i : ι) := m i + σ i * Z i ω

theorem pivot (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (ind : iIndepFun Z P)
    (ps : 0 < s) (sq : s^2 = spread a (fun i => σ i ^ 2)) (m : ι → ℝ) :
    HasLaw (fun ω => (eval a (draw m σ Z ω) - eval a m) / s) (gaussianReal 0 1) P := by
  let b := fun i => a i * σ i / s
  have h : ∑ i, b i ^ 2 = 1 := by
    simp only [b,div_pow,mul_pow,← sum_div]
    exact (div_eq_iff (pow_ne_zero 2 ps.ne')).mpr (by rw [one_mul,sq]; rfl)
  have f : (fun ω => (eval a (draw m σ Z ω) - eval a m) / s) =
      fun ω => ∑ i, b i * Z i ω := by
    funext ω
    rw [eval,eval,← sum_sub_distrib,sum_div]
    exact sum_congr rfl (fun i _ => by unfold b draw; ring)
  rw [f]
  refine ⟨Finset.aemeasurable_fun_sum _ (fun i _ => (law i).aemeasurable.const_mul _),?_⟩
  have eq := ContinuousTreatment.doseContrastGaussian P Z b (fun i => (law i).hasGaussianLaw)
    ind (fun i => ((law i).identDistrib HasLaw.id).integral_eq.trans integral_id_gaussianReal)
    (fun i => ((law i).identDistrib HasLaw.id).variance_eq.trans
      (variance_id_gaussianReal.trans NNReal.coe_one))
  simpa [h] using eq

variable {T : Ω → ℝ} {μ θ z B : ℝ}

omit [IsProbabilityMeasure P] in
theorem central (law : HasLaw (fun ω => (T ω - μ) / s) (gaussianReal 0 1) P)
    (ps : 0 < s) (z : ℝ) :
    P.real {ω | |T ω - μ| ≤ z*s} = (gaussianReal 0 1).real (Set.Icc (-z) z) := by
  have eq : {ω | |T ω - μ| ≤ z*s} = {ω | (T ω - μ)/s ∈ Set.Icc (-z) z} := by
    ext ω
    rw [Set.mem_ofPred,Set.mem_ofPred,Set.mem_Icc,← abs_le,abs_div,abs_of_pos ps,div_le_iff₀ ps]
  rw [eq,measureReal_def,law.measure_eq (p := fun x => x ∈ Set.Icc (-z) z) measurableSet_Icc]
  rfl

theorem coverage (law : HasLaw (fun ω => (T ω - μ) / s) (gaussianReal 0 1) P)
    (ps : 0 < s) (bias : |μ - θ| ≤ B) (z : ℝ) (radius : Ω → ℝ) :
    (gaussianReal 0 1).real (Set.Icc (-z) z) - P.real {ω | radius ω < z*s+B} ≤
    P.real {ω | |T ω - θ| ≤ radius ω} := by
  rw [← central law ps,sub_le_iff_le_add]
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω (h : |T ω - μ| ≤ z*s)
  by_cases e : radius ω < z*s+B
  · exact Or.inr e
  exact Or.inl ((abs_sub_le _ μ _).trans ((add_le_add h bias).trans (le_of_not_gt e)))

end
end CausalEconometrics.Cutoff
