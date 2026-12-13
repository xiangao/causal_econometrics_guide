import ProfileInference.KernelResidual

open MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace CausalEconometrics.Dose
noncomputable section
open scoped RealInnerProductSpace
open Module
variable {ι : Type} [Fintype ι]

variable {J : Type} [Fintype J]

def coordinates (v : J → Vec ι) (z : Vec ι) : J → ℝ := fun i => ⟪v i,z⟫
abbrev iid (I : Type) [Fintype I] :=
  Measure.pi fun _ : I => gaussianReal 0 1

theorem iidErrors : MeasurePreserving (WithLp.toLp 2) (iid ι) (stdGaussian (Vec ι)) :=
  ⟨by fun_prop,map_pi_eq_stdGaussian⟩

omit [Fintype J] in
theorem coordinatesMeasurable (v : J → Vec ι) :
    Measurable (coordinates v) := by unfold coordinates; fun_prop

theorem synthesisNorm (v : J → Vec ι) (hv : Orthonormal ℝ v) (t : Vec J) :
    ‖∑ i, t i • v i‖ = ‖t‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,hv.inner_sum,EuclideanSpace.real_norm_sq_eq]
  simp [sq]

theorem coordinateDot (v : J → Vec ι) (z : Vec ι) (t : Vec J) :
    ⟪WithLp.toLp 2 (coordinates v z),t⟫ = ⟪z,∑ i, t i • v i⟫ := by
  rw [PiLp.inner_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [coordinates,real_inner_smul_right,real_inner_comm (v i) z]

/-- No completion of the frame is required. Its joint characteristic
function is the standard Gaussian one in the smaller dimension. -/
theorem coordinateGaussian (v : J → Vec ι) (hv : Orthonormal ℝ v) :
    (stdGaussian (Vec ι)).map (fun z => WithLp.toLp 2 (coordinates v z)) =
      stdGaussian (Vec J) := by
  have hm := coordinatesMeasurable v
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [coordinateDot]
  rw [← charFun_apply,charFun_stdGaussian,charFun_stdGaussian,synthesisNorm v hv]

theorem independentCoordinates (v : J → Vec ι) (hv : Orthonormal ℝ v) :
    MeasurePreserving (coordinates v) (stdGaussian (Vec ι)) (iid J) := by
  refine ⟨coordinatesMeasurable v,?_⟩
  have h := congrArg (Measure.map (WithLp.ofLp (p := 2))) (coordinateGaussian v hv)
  have hm := coordinatesMeasurable v
  rw [← map_pi_eq_stdGaussian (ι := J),Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  simpa [Function.comp_def,iid] using h

variable (A : Space ι) (w : Vec ι)

abbrev residualBasis := stdOrthonormalBasis ℝ Aᗮ

def frame : Option (Fin (df A)) → Vec ι
  | none => ‖w‖⁻¹ • w
  | some j => (residualBasis A j : Vec ι)

theorem frameOrthonormal (hw : w ∈ A) (hn : w ≠ 0) :
    Orthonormal ℝ (frame A w) := by
  have h (j : Fin (df A)) : ⟪w,(residualBasis A j : Vec ι)⟫ = 0 :=
    (A.mem_orthogonal _).mp (residualBasis A j).property w hw
  rw [orthonormal_iff_ite]
  rintro (_|i) (_|j)
  · simp [frame,norm_smul,hn]
  · simp [frame,real_inner_smul_left,h]
  · rw [real_inner_comm]; simp [frame,real_inner_smul_left,h]
  · simp only [frame,Option.some.injEq]
    exact orthonormal_iff_ite.mp (residualBasis A).orthonormal i j

theorem coordinateSquares (z : Vec ι) :
    ∑ j, coordinates (frame A w) z (some j) ^ 2 = ‖Aᗮ.starProjection z‖^2 := by
  let x := Aᗮ.orthogonalProjectionOnto z
  change _ = ‖x‖^2
  rw [← (residualBasis A).sum_sq_inner_right x]
  apply Finset.sum_congr rfl
  intro j _
  have h : ⟪(residualBasis A j : Vec ι),z⟫ =
      ⟪(residualBasis A j : Vec ι),Aᗮ.starProjection z⟫ := by
    rw [← Aᗮ.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (residualBasis A j).property]
  exact congrArg (fun t : ℝ => t^2) h

end
end CausalEconometrics.Dose
