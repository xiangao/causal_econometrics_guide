import ProfileInference.PoissonCFLinear

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open Dose RichIV Formula

variable {I : Type} [Fintype I] {U V : Space I} {x z v w : Vec I} {p q : ℝ}

/-- With one excluded regressor, changing its estimated first-stage
slope merely changes coordinates if all other fitted components are
absorbed. The fitted coefficients themselves need not agree. -/
theorem rescale (hv : x - p • z - v ∈ U) (hw : x - q • z - w ∈ U)
    {b r a s : ℝ} (sum : b + r = a + s) (inst : r*p = s*q) :
    (b • x + r • v) - (a • x + s • w) ∈ U := by
  have eq : (b • x + r • v) - (a • x + s • w) =
      s • (x - q • z - w) - r • (x - p • z - v) := by
    rw [show b = a + s - r by linarith,smul_sub,smul_sub,smul_sub,smul_sub,
      smul_smul,smul_smul,inst,sub_smul,add_smul]
    abel
  rw [eq]
  exact U.sub_mem (U.smul_mem _ hw) (U.smul_mem _ hv)

theorem coefficients (hv : x - p • z - v ∈ U) (hw : x - q • z - w ∈ U)
    (rankXZ : ∀ c d : ℝ, c • x + d • z ∈ U → c = 0 ∧ d = 0)
    (b r a s : ℝ) :
    (b • x + r • v) - (a • x + s • w) ∈ U ↔ b + r = a + s ∧ r*p = s*q := by
  constructor
  · intro h
    have c : ((b+r)-(a+s)) • x + (s*q-r*p) • z ∈ U := by
      have t := U.add_mem h (U.sub_mem (U.smul_mem r hv) (U.smul_mem s hw))
      convert t using 1
      module
    obtain ⟨g,f⟩ := rankXZ _ _ c
    exact ⟨sub_eq_zero.mp g,(sub_eq_zero.mp f).symm⟩
  · exact fun h => rescale hv hw h.1 h.2

theorem indexRank (sub : U ≤ V) (h : gain U V x ≠ 0) (n : orth V x ≠ 0)
    (b r a s : ℝ) :
    (b • x + r • orth V x) - (a • x + s • orth V x) ∈ U ↔ b = a ∧ r = s := by
  constructor
  · intro e
    have t : (b-a) • x + (r-s) • orth V x ∈ U := by
      rw [sub_smul,sub_smul,show b • x - a • x + (r • orth V x - s • orth V x) =
        (b • x + r • orth V x) - (a • x + s • orth V x) by abel]
      exact e
    obtain ⟨k,l⟩ := rank sub x h n t
    exact ⟨sub_eq_zero.mp k,sub_eq_zero.mp l⟩
  · rintro ⟨rfl,rfl⟩
    simp

end
end CausalEconometrics.PoissonCF
