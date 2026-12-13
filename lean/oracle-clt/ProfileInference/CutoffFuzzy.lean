import ProfileInference.CutoffGaussian

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Cutoff
noncomputable section

def linearized (y w dy dw : ℝ) := y / w + (dy - (y / w) * dw) / w

theorem ratioGap (y w dy dw : ℝ) (h : w ≠ 0) (g : w + dw ≠ 0) :
    linearized y w dy dw - (y+dy)/(w+dw) =
      dw*(dy - (y/w)*dw)/(w*(w+dw)) := by
  unfold linearized
  field_simp
  ring

def residualVar (vy c vw t : ℝ) := vy - 2*t*c + t^2*vw

def accept (y w vy c vw z t : ℝ) :=
  (y - t*w)^2 ≤ z^2 * residualVar vy c vw t

theorem expansion (y w vy c vw z t : ℝ) :
    accept y w vy c vw z t ↔
    (w^2 - z^2*vw)*t^2 - 2*(y*w - z^2*c)*t + (y^2 - z^2*vy) ≤ 0 := by
  unfold accept residualVar
  rw [← sub_nonpos]
  ring_nf

theorem allEffects (y w vy c vw z : ℝ) (weak : w^2 - z^2*vw < 0)
    (det : (y*w-z^2*c)^2 ≤ (w^2-z^2*vw)*(y^2-z^2*vy)) (t : ℝ) :
    accept y w vy c vw z t := by
  rw [expansion]
  apply le_of_mul_le_mul_left _ (neg_pos.mpr weak)
  rw [mul_zero]
  nlinarith only [det,sq_nonneg ((w^2 - z^2*vw)*t - (y*w - z^2*c))]

/-- Exact acceptance at the true effect under a Gaussian null contrast.
The treatment jump can be arbitrarily small. -/
theorem nullCoverage {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (Y W : Ω → ℝ) (vy c vw t z s : ℝ) (hz : 0 ≤ z) (hs : 0 < s)
    (hv : s^2 = residualVar vy c vw t)
    (law : HasLaw (fun ω => (Y ω - t*W ω)/s) (gaussianReal 0 1) P) :
    P.real {ω | accept (Y ω) (W ω) vy c vw z t} =
      (gaussianReal 0 1).real (Set.Icc (-z) z) := by
  have h := central (T := fun ω => Y ω - t*W ω) (μ := 0) (P := P) (s := s)
    (by simpa only [sub_zero] using law) hs z
  simp only [sub_zero] at h
  rw [← h]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq,accept,← hv,← mul_pow]
  rw [← sq_abs, sq_le_sq₀ (abs_nonneg _) (mul_nonneg hz hs.le)]

end
end CausalEconometrics.Cutoff
