import ProfileInference.CoxInverse
import ProfileInference.BLPInterval

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open scoped Matrix
open Influence
variable {J : Type} [Fintype J] [DecidableEq J]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [DecidableEq J] in
theorem restore {x : ℕ → Ω → ℝ} {y : ℕ → Ω → J → ℝ}
    (mx : ∀ n, Measurable (x n)) (my : ∀ n j, Measurable (fun ω => y n ω j))
    (law : ∀ j, ∃ v, TendstoInDistribution (fun n ω => y n ω j)
      atTop id (fun _ => P) (gaussianReal 0 v))
    (small : ∀ᵐ ω ∂P, Tendsto (fun n => x n ω/(1+size (y n ω))) atTop (𝓝 0)) :
    TendstoInMeasure P x atTop 0 := by
  let r n ω := x n ω/(1+size (y n ω))
  have m (n) : Measurable (r n) := by
    unfold r size
    fun_prop
  have e := tendstoInMeasure_of_tendsto_ae (fun n => (m n).aestronglyMeasurable) small
  have tiny (j) := Bootstrap.smallProduct (law j).choose_spec m e
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mx n).aestronglyMeasurable)).mpr
  intro ns inc
  obtain ⟨k,hk,a⟩ := ProfileInference.simultaneous P _ tiny ns inc
  refine ⟨k,hk,?_⟩
  filter_upwards [a,small] with ω l u
  have c := (u.comp (inc.comp hk).tendsto_atTop).abs
  have b := tendsto_finsetSum univ (fun j _ => (l j).abs)
  simp only [abs_zero,sum_const_zero] at c b
  rw [Pi.zero_apply,tendsto_zero_iff_norm_tendsto_zero]
  have q := c.add b
  rw [add_zero] at q
  apply q.congr
  intro i
  simp only [Function.comp_apply,r,abs_mul,← mul_sum,Real.norm_eq_abs]
  let t := ns (k i)
  change |x t ω/(1+size (y t ω))| + |x t ω/(1+size (y t ω))| * size (y t ω) = |x t ω|
  rw [abs_div,abs_of_pos (denominator _)]
  field_simp [(denominator (y t ω)).ne']

end
end CausalEconometrics.Cox
