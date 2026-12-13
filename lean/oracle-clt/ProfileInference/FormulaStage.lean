import ProfileInference.FormulaCluster
import ProfileInference.FormulaControl

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Formula
noncomputable section

variable {G S : Type} [Fintype G] [Nonempty G] [Fintype S] [DecidableEq S]

/-- q, z and x are state sums of instrument times treatment, instrument
and treatment. Subtracting the empirical mean of the instrument costs
a within-state cross moment divided by the number of people. -/
theorem intercept (q z x : S → G → ℝ) (n : ℝ) (h : ∀ s, ∑ g, z s g = 0) :
    avg (fun ω => aggregate q ω - aggregate z ω * aggregate x ω / n) =
      (∑ s, avg (q s)) - (∑ s, avg (fun g => z s g*x s g)) / n := by
  rw [← expected,← cross z x h]
  unfold avg
  rw [sum_sub_distrib,← sum_div]
  ring

theorem cost (den : (S → G) → ℝ) (a : S → G → ℝ) (mm : ℝ)
    (h : ∀ s, ∑ g, a s g = 0) :
    avg (fun ω => den ω - (aggregate a ω)^2 / mm) =
      avg den - (∑ s, avg (fun g => (a s g)^2)) / mm := by
  simp only [sq]
  rw [← cross a a h]
  unfold avg
  rw [sum_sub_distrib,← sum_div]
  ring

theorem controlCost (den : (S → G) → ℝ) (a : S → G → ℝ) (mm : ℝ)
    (h : ∀ s, ∑ g, a s g = 0) :
    avg (fun ω => den ω - aggregate a ω - (aggregate a ω)^2 / mm) =
      avg den - (∑ s, avg (fun g => (a s g)^2)) / mm := by
  have e : avg (aggregate a) = 0 := by simp [expected,show ∀ s, avg (a s) = 0 by simp [avg,h]]
  rw [cost (fun ω => den ω - aggregate a ω) a mm h]
  have m : avg (fun ω => den ω - aggregate a ω) = avg den - avg (aggregate a) := by
    unfold avg
    rw [sum_sub_distrib,sub_div]
  rw [m,e,sub_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open RichIV

theorem splitControl (x m : E) :
    x-m = orth (ℝ ∙ m) x + (⟪m,x⟫ / ‖m‖^2 - 1) • m := by
  rw [orth,Submodule.starProjection_singleton,sub_smul,one_smul]
  simp

theorem partialScore (x u m : E) :
    ⟪orth (ℝ ∙ m) x,u⟫ = ⟪x-m,orth (ℝ ∙ m) u⟫ := by
  rw [← adjusted (Submodule.mem_span_singleton_self m) x,orth,orth,inner_sub_left,
    inner_sub_right,Submodule.inner_starProjection_left_eq_right]

theorem partialStage (x m : E) :
    ⟪orth (ℝ ∙ m) x,x⟫ = ⟪x-m,x⟫ - ⟪m,x-m⟫ -
      ⟪m,x-m⟫^2 / ‖m‖^2 := by
  by_cases h : m = 0
  · simp [orth,h]
  rw [orth,Submodule.starProjection_singleton,inner_sub_left,inner_sub_left,
    inner_sub_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_smul_left]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  have hn := norm_ne_zero_iff.mpr h
  field_simp
  ring

end
end CausalEconometrics.Formula
