import ProfileInference.RichIVScore

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

open CausalEconometrics.BinaryIV
variable {Ω : Type} {x m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Bool} {p : Ω → ℝ} [IsProbabilityMeasure P]

/-- A fixed propensity error multiplies a conditional-mean error in the
partialling-out score. The comparison also applies to a held-out fold. -/
theorem partialling (a : Assignment P m Z p) {q Y l : Ω → ℝ}
    (sub : x ≤ m) (px : Measurable[x] p) (qx : Measurable[x] q)
    (lx : Measurable[x] l) (iq : MemLp q 2 P) (iy : MemLp Y 2 P) (il : MemLp l 2 P) :
    moment P (residual Z q) (Y-l) = moment P (residual Z p) Y +
      moment P (p-q) (P[Y | x] - l) := by
  have base : moment P (residual Z p) l = 0 := by
    simpa [moment,residual] using a.baseline a.mp (lx.mono sub le_rfl) a.pL2 il
  have r : MemLp (residual Z p) 2 P := (bitL2 a.mz).sub a.pL2
  have j := a.pL2.sub iq
  have k := iy.sub il
  have drop : moment P (residual Z p) (Y-l) = moment P (residual Z p) Y := by
    unfold moment at *
    simp only [Pi.sub_apply,mul_sub]
    exact (integral_sub (f := fun ω => residual Z p ω * Y ω)
      (g := fun ω => residual Z p ω * l ω) (r.integrable_mul iy)
      (r.integrable_mul il)).trans (by rw [base,sub_zero])
  have h := sub.trans a.sub
  have pull := condExp_mul_of_stronglyMeasurable_left (px.sub qx).stronglyMeasurable
    (j.integrable_mul k) (k.integrable (by norm_num))
  have y := condExp_sub (iy.integrable (by norm_num)) (il.integrable (by norm_num)) x
  rw [condExp_of_stronglyMeasurable h lx.stronglyMeasurable (il.integrable (by norm_num))] at y
  have err : moment P (p-q) (Y-l) = moment P (p-q) (P[Y | x] - l) := by
    change (∫ ω, ((p-q)*(Y-l)) ω ∂P) = _
    rw [← integral_condExp h]
    apply integral_congr_ae
    filter_upwards [pull,y] with ω e t
    rw [e,Pi.mul_apply,t]
  rw [← drop,← err]
  unfold moment
  rw [← integral_add (f := fun ω => residual Z p ω * (Y-l) ω)
    (g := fun ω => (p-q) ω * (Y-l) ω) (r.integrable_mul k) (j.integrable_mul k)]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [residual,Pi.sub_apply]
  ring

/-- Inverse weighting has a first-order propensity term. This is the
actual conditional contribution at a latent state. -/
theorem inverseShift (t q y₁ y₀ : ℝ) (lo : 0 < q) (hi : q < 1) :
    t * (1/q*y₁) + (1-t)*(-(1/(1-q))*y₀) =
      y₁ - y₀ + (t-q)*(y₁/q + y₀/(1-q)) := by
  have h := (sub_pos.mpr hi).ne'
  field_simp
  ring

theorem ratioDrift {num den a b : ℝ} (nz : den ≠ 0) (fit : den+b ≠ 0) :
    (num+a)/(den+b) - num/den = (a - (num/den)*b)/(den+b) := by
  field_simp
  ring

end
end CausalEconometrics.RichIV
