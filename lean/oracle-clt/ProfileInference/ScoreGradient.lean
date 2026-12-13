import ProfileInference.ScoreLoss

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

open EventQML
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → Vec I} {D : Design (Vec J) I T}
variable [DecidableEq J] {θ : Vec J} {G : Gram I} {c : Vec J → ℝ}

def collect : (Vec J →L[ℝ] Vec I →L[ℝ] ℝ) →L[ℝ] Vec I →L[ℝ] Vec J := by
  let A : (Vec J →L[ℝ] Vec I →L[ℝ] ℝ) →ₗ[ℝ] Vec I →L[ℝ] Vec J := {
    toFun := fun A => ContinuousLinearMap.pi fun j => A (Pi.single j 1)
    map_add' := by intros; ext; rfl
    map_smul' := by intros; ext; rfl }
  exact ⟨A, LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ)
    (E := Vec J →L[ℝ] Vec I →L[ℝ] ℝ) (F' := Vec I →L[ℝ] Vec J) A⟩

def gradient (D : Design (Vec J) I T) : Score (I × I) J :=
  fun b => collect (fderiv ℝ (cost D) b)

omit [DecidableEq J] in
theorem Smooth.differentiable (h : Smooth D) : Differentiable ℝ (QMLInference.cost D) :=
  h.cost.differentiable (by norm_num)

theorem Smooth.smoothGradient (h : Smooth D) : ContDiff ℝ 1 (gradient D) :=
  collect.contDiff.comp (h.cost.fderiv_right (by norm_num))

theorem Smooth.derivative (h : Smooth D) (b : Vec J) (m : Vec (I × I)) (j : J) :
    gradient D b m j = fderiv ℝ (fun x => QMLInference.cost D x m) b (Pi.single j 1) := by
  have f := (h.differentiable b).hasFDerivAt.clm_apply (hasFDerivAt_const m b)
  rw [f.fderiv]
  simp [gradient,collect]

theorem Smooth.center (h : Smooth D) (v : D.Valid G θ) :
    gradient D θ (Function.uncurry G) = 0 := by
  have q : IsLocalMin (fun x => QMLInference.cost D x (Function.uncurry G)) θ := by
    filter_upwards with b
    simpa only [costLoss,Function.curry_uncurry] using Design.optimal v b
  ext j
  rw [h.derivative,q.fderiv_eq_zero]
  rfl

theorem Smooth.regular (h : Smooth D) (v : D.Valid G θ) (hc : ContDiff ℝ 1 c)
    (rank : (bread (gradient D) θ (Function.uncurry G)).IsInvertible) :
    Regular (gradient D) c θ (Function.uncurry G) :=
  ⟨h.smoothGradient,hc,h.center v,rank⟩

end
end CausalEconometrics.QMLInference
