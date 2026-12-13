import ProfileInference.FormulaSpace

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Formula
noncomputable section

open RichIV
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

def value (z x : E) := ⟪z,x⟫^2 / ‖z‖^2
def coefficient (z x : E) := ⟪z,x⟫ / ‖z‖^2

variable {z x : E}

theorem gap (hz : admissible U V z) (ne : z ≠ 0) (x : E) :
    ‖gain U V x‖^2 - value z x = ‖gain U V x - coefficient z x • z‖^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm z, moment hz,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,value,coefficient]
  have pos := norm_ne_zero_iff.mpr ne
  field_simp
  ring

theorem optimal (hz : admissible U V z) (x : E) :
    value z x ≤ ‖gain U V x‖^2 := by
  by_cases ne : z = 0
  · simp [ne,value]
  exact sub_nonneg.mp ((gap hz ne x).symm ▸ sq_nonneg _)

theorem tie (hz : admissible U V z) (ne : z ≠ 0) (x : E) :
    value z x = ‖gain U V x‖^2 ↔ gain U V x = coefficient z x • z := by
  rw [eq_comm,← sub_eq_zero,gap hz ne,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero]

variable (sub : U ≤ V)
include sub

theorem attains (x : E) : value (gain U V x) x = ‖gain U V x‖^2 := by
  rw [value,relevant sub,sq (‖gain U V x‖^2),mul_self_div_self]

theorem possible (x : E) :
    (∃ z, admissible U V z ∧ ⟪z,x⟫ ≠ 0) ↔ gain U V x ≠ 0 := by
  constructor
  · rintro ⟨z,h,e⟩ h0
    apply e
    rw [← moment h x,h0,inner_zero_right]
  · intro h
    exact ⟨_,available sub x,by rw [relevant sub]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h)⟩

/-- If treatment is a known formula, the optimum is treatment net
of its exposure-specific design expectation. -/
theorem known (hx : x ∈ V) : gain U V x = orth U x := by
  rw [← formula sub,Submodule.starProjection_eq_self_iff.mpr hx]

/-- How much of a misspecified forecast remains after recentering? -/
theorem forecast (x f : E) :
    ‖gain U V x - orth U f‖^2 + ‖U.starProjection (V.starProjection x - f)‖^2 =
    ‖V.starProjection x - f‖^2 := by
  have eq : gain U V x - orth U f = orth U (V.starProjection x - f) := by
    rw [← formula sub,orth,orth,orth,map_sub]; abel
  rw [eq]
  let a := V.starProjection x - f
  have h := (U.mem_orthogonal' _).mp (orthMem U a) _ (U.starProjection_apply_mem a)
  have e := norm_add_sq_real (orth U a) (U.starProjection a)
  rw [h,mul_zero,add_zero,show orth U a + U.starProjection a = a by rw [orth,sub_add_cancel]] at e
  exact e.symm

end
end CausalEconometrics.Formula
