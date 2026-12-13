import ProfileInference.KernelGaussian

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Dose
noncomputable section
open scoped RealInnerProductSpace
open Module
variable {ι : Type} [Fintype ι]

abbrev Draw (r : ℕ) := Option (Fin r) → ℝ

def rms {r : ℕ} (x : Draw r) :=
  Real.sqrt (∑ j, x (some j)^2) / Real.sqrt r

/-- Student law defined by independent Gaussian draws. -/
def student (r : ℕ) :=
  (iid (Option (Fin r))).map (fun x => x none / rms x)

theorem rmsPositive {r : ℕ} (hr : 0 < r) :
    ∀ᵐ x ∂iid (Option (Fin r)), 0 < rms x := by
  let j : Fin r := ⟨0,hr⟩
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h : ∀ᵐ t ∂gaussianReal 0 1, t ≠ 0 := by simp [ae_iff]
  have m := measurePreserving_eval (fun _ : Option (Fin r) => gaussianReal 0 1) (some j)
  filter_upwards [m.quasiMeasurePreserving.ae h] with x hx
  have s : 0 < ∑ i, x (some i)^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hx⟩
  unfold rms
  positivity

def scale (A : Space ι) (y : Vec ι) := ‖Aᗮ.starProjection y‖ / Real.sqrt (df A)

variable (A : Space ι) (w : Vec ι)

theorem scaleCoordinates (z : Vec ι) :
    scale A z = rms (coordinates (frame A w) z) := by
  rw [rms,coordinateSquares,Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem scalePositive (hw : w ∈ A) (hn : w ≠ 0) (hr : 0 < df A) :
    ∀ᵐ z ∂stdGaussian (Vec ι), 0 < scale A z := by
  simp_rw [scaleCoordinates A w]
  exact (independentCoordinates _ (frameOrthonormal A w hw hn)).quasiMeasurePreserving.ae
    (rmsPositive hr)

theorem scaleSignal {m : Vec ι} (hm : m ∈ A) {σ : ℝ} (hs : 0 < σ) (z : Vec ι) :
    scale A (m + σ • z) = σ * scale A z := by
  rw [scale,noiseOnly A hm,norm_smul,Real.norm_eq_abs,abs_of_pos hs,scale,mul_div_assoc]

theorem studentLaw (hw : w ∈ A) (hn : w ≠ 0) :
    MeasurePreserving (fun z => ⟪w,z⟫ / (‖w‖ * scale A z))
      (stdGaussian (Vec ι)) (student (df A)) := by
  let T : Draw (df A) → ℝ := fun x => x none / rms x
  have hm : Measurable T := by unfold T rms; fun_prop
  have mp := independentCoordinates _ (frameOrthonormal A w hw hn)
  have h : (fun z => ⟪w,z⟫ / (‖w‖ * scale A z)) = T ∘ coordinates (frame A w) := by
    funext z
    rw [Function.comp_apply,scaleCoordinates A w]
    change _ = ⟪‖w‖⁻¹ • w,z⟫ / _
    rw [real_inner_smul_left,div_mul_eq_div_div,div_eq_inv_mul ⟪w,z⟫ ‖w‖]
  rw [h]
  exact ⟨hm.comp mp.measurable,by rw [← Measure.map_map hm mp.measurable,mp.map_eq]; rfl⟩

end
end CausalEconometrics.Dose
