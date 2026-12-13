import ProfileInference.IPTWPath

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- e is the conditional probability of a treatment path given the
variables used to generate its potential outcomes. q is its numerator. -/
def keep (q c e : ℝ) := min 1 (c*e/q)

theorem density {q c e : ℝ} (hq : 0 < q) (he : 0 < e) :
    e * min (q/e) c = q * keep q c e := by
  rw [keep,mul_min_of_nonneg _ _ he.le,mul_min_of_nonneg _ _ hq.le,
    mul_div_cancel₀ _ he.ne',mul_div_cancel₀ _ hq.ne',mul_one,mul_comm e c]

theorem bounds {q c e : ℝ} (hq : 0 < q) (he : 0 < e) (hc : 0 < c) :
    0 < keep q c e ∧ keep q c e ≤ 1 :=
  ⟨lt_min one_pos (by positivity),min_le_left _ _⟩

theorem monotone {q c : ℝ} (hq : 0 < q) (hc : 0 < c) : Monotone (keep q c) :=
  fun _ _ le => min_le_min le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le hc.le) hq.le)

theorem strict {q c u v : ℝ} (hq : 0 < q) (hc : 0 < c) (lt : u < v)
    (active : c*u < q) : keep q c u < keep q c v := by
  have h : c*u/q < 1 := (div_lt_one hq).mpr active
  rw [keep,keep,min_eq_right h.le]
  exact lt_min h (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left lt hc) hq)

/-- Integrate out assignment at the true probabilities. -/
theorem capped {q c : ℝ} (hq : 0 < q) (e y : Ω → ℝ) (he : ∀ᵐ ω ∂P, 0 < e ω) :
    (∫ ω, e ω * (min (q/e ω) c * y ω) ∂P) =
      q * ∫ ω, keep q c (e ω) * y ω ∂P := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he] with ω h
  rw [← mul_assoc,density hq h,mul_assoc]

theorem shift (r y : Ω → ℝ) (m : ℝ) (ir : Integrable r P)
    (iy : Integrable (fun ω => r ω * y ω) P) (p : 0 < ∫ ω, r ω ∂P) :
    (∫ ω, r ω * y ω ∂P)/(∫ ω, r ω ∂P)-m =
      (∫ ω, r ω * (y ω-m) ∂P)/(∫ ω, r ω ∂P) := by
  simp_rw [mul_sub]
  rw [integral_sub iy (ir.mul_const m),integral_mul_const]
  field_simp

theorem normalize {q c : ℝ} (hq : 0 < q) (e y : Ω → ℝ) (he : ∀ᵐ ω ∂P, 0 < e ω) :
    (∫ ω, e ω * (min (q/e ω) c * y ω) ∂P) /
    (∫ ω, e ω * min (q/e ω) c ∂P) =
    (∫ ω, keep q c (e ω) * y ω ∂P) / (∫ ω, keep q c (e ω) ∂P) := by
  have h := capped (c := c) hq e (fun _ => 1) he
  simp only [mul_one] at h
  rw [capped hq e y he,h,mul_div_mul_left _ _ hq.ne']

end
end CausalEconometrics.IPTW
