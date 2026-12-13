import ProfileInference.LTMLEResidual

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

open Efficiency

def cut (n : ℕ) (z : Record) : ℝ := if |oracle z| ≤ n then oracle z else 0

theorem cutTest (n : ℕ) : Test (cut n) := by
  refine ⟨Measurable.ite (measurableSet_le (show Measurable (fun z => |oracle z|) by fun_prop) measurable_const)
    oracleMeas measurable_const,n+1,by positivity,?_⟩
  intro z
  unfold cut
  split
  · linarith
  simp; positivity

def center (n : ℕ) := ∫ z, cut n z ∂population
def sectionVar (n : ℕ) := ∫ z, cut n z ^ 2 ∂population
def direction (n : ℕ) (z : Record) := cut n z - center n

theorem regular (n : ℕ) : Score population (direction n) := (cutTest n).centered

theorem limits :
    Tendsto center atTop (𝓝 0) ∧ Tendsto sectionVar atTop (𝓝 benchmark) := by
  have lim (z) : (fun n => cut n z) =ᶠ[atTop] fun _ => oracle z := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |oracle z|)]
      with n hn
    exact ite_eq_left hn
  constructor
  · rw [← oracleMean]
    unfold center
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖oracle z‖)
      (Eventually.of_forall fun n => (cutTest n).meas.aestronglyMeasurable)
      _ (oracleLp.integrable (by norm_num)).norm
    · exact Eventually.of_forall fun z => tendsto_const_nhds.congr' (lim z).symm
    exact Eventually.of_forall fun n => Eventually.of_forall fun z => by unfold cut; split <;> simp
  have v := oracleVariance
  rw [variance_eq_integral oracleMeas.aemeasurable,oracleMean] at v
  simp only [sub_zero] at v
  rw [← v]
  unfold sectionVar
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖oracle z^2‖)
    (Eventually.of_forall fun n => ((cutTest n).meas.pow_const 2).aestronglyMeasurable)
    _ oracleLp.integrable_sq.norm
  · exact Eventually.of_forall fun z => (tendsto_const_nhds.congr' (lim z).symm).pow 2
  exact Eventually.of_forall fun n => Eventually.of_forall fun z => by unfold cut; split <;> simp [sq_nonneg]

theorem fisher (n : ℕ) :
    (∫ z, direction n z ^ 2 ∂population) = sectionVar n - center n ^ 2 := by
  have i := (cutTest n).int (ν := population)
  have e (z) : direction n z ^ 2 = (cut n z ^ 2 - 2*center n*cut n z) + center n ^ 2 := by
    unfold direction; ring
  simp_rw [e]
  erw [integral_add ((cutTest n).square.sub (i.const_mul _)) (integrable_const _),
    integral_sub (cutTest n).square (i.const_mul _),integral_const_mul,integral_const]
  simp [sectionVar,center]
  ring

theorem slope (n : ℕ) :
    (∫ z, direction n z*oracle z ∂population) = sectionVar n := by
  have e (z) : direction n z*oracle z = cut n z ^ 2 - center n*oracle z := by
    unfold direction cut
    split <;> ring
  simp_rw [e]
  rw [integral_sub (cutTest n).square ((oracleLp.integrable (by norm_num)).const_mul _),
    integral_const_mul,oracleMean,mul_zero,sub_zero]
  rfl

end
end CausalEconometrics.LTMLE
