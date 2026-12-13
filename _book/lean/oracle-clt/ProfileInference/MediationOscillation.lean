import ProfileInference.CoxRows
import ProfileInference.MediationWitness

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open Influence ATT Metric TopologicalSpace
variable {Z Ω T : Type} [MeasurableSpace Z] [MeasurableSpace Ω] [MetricSpace T]
  [SecondCountableTopology T] {P : Measure Z} {μ : Measure Ω} {U : ℕ → Ω → Z}
  {F : T → Z → ℝ} {b : T} {L : Z → ℝ}

structure Local (P : Measure Z) (F : T → Z → ℝ) (b : T) (L : Z → ℝ) : Prop where
  meas : ∀ c, Measurable (F c)
  cont : ∀ z, Continuous (fun c => F c z)
  bound : ∀ c ∈ closedBall b 1, ∀ z, |F c z| ≤ L z
  finite : Integrable L P

def step (k : ℕ) := 1/((k:ℝ)+1)
theorem stepPos (k : ℕ) : 0 < step k := by unfold step;positivity

def probes (b : T) (k : ℕ) : ℕ → closedBall b (step k) :=
  have : Nonempty (closedBall b (step k)) := ⟨⟨b,mem_closedBall_self (stepPos k).le⟩⟩
  denseSeq _

def osc (F : T → Z → ℝ) (b : T) (k : ℕ) (z : Z) :=
  ⨆ i : ℕ, |F (probes b k i) z - F b z|

namespace Local
variable (h : Local P F b L)
include h

theorem measurable (k : ℕ) : Measurable (osc F b k) := by
  apply Measurable.iSup
  intro i
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using
    ((h.meas (probes b k i)).sub (h.meas b)).norm

omit [SecondCountableTopology T] in
theorem upper (k : ℕ) (z : Z) (c : closedBall b (step k)) :
    |F c z - F b z| ≤ 2 * L z := by
  have a : step k ≤ 1 := by rw [step,div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)];simp
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (h.bound c (closedBall_subset_closedBall a c.property) z)
    (h.bound b (mem_closedBall_self zero_le_one) z))

theorem dominates (k : ℕ) (z : Z) {c : T} (p : c ∈ closedBall b (step k)) :
    |F c z - F b z| ≤ osc F b k z := by
  have : Nonempty (closedBall b (step k)) := ⟨⟨c,p⟩⟩
  have d : DenseRange (probes b k) := denseRange_denseSeq _
  refine d.induction_on (p := fun a => |F a z - F b z| ≤ osc F b k z) ⟨c,p⟩
    (isClosed_le (((h.cont z).comp continuous_subtype_val).sub continuous_const).abs
      continuous_const) ?_
  intro j
  exact le_ciSup (f := fun i => |F (probes b k i) z - F b z|)
    ⟨2*L z,by rintro _ ⟨i,rfl⟩;exact h.upper k z _⟩ j

theorem dom (k : ℕ) (z : Z) : ‖osc F b k z‖ ≤ 2 * L z := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ osc F b k z from
    Real.iSup_nonneg fun _ => abs_nonneg _)]
  exact ciSup_le fun _ => h.upper _ _ _

theorem shrink (z : Z) : Tendsto (fun k => osc F b k z) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨δ,p,q⟩ := Metric.continuousAt_iff.mp (h.cont z).continuousAt (ε/2) (half_pos e)
  have l : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [l.eventually_lt_const p] with k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ osc F b k z from
    Real.iSup_nonneg fun _ => abs_nonneg _)]
  apply lt_of_le_of_lt _ (half_lt_self e)
  apply ciSup_le
  intro i
  exact (Real.dist_eq _ _ ▸ (q ((mem_closedBall.mp (probes b k i).property).trans_lt hk))).le

theorem mean : Tendsto (fun k => ∫ z, osc F b k z ∂P) atTop (𝓝 0) := by
  rw [← integral_zero Z ℝ (μ := P)]
  exact tendsto_integral_of_dominated_convergence (fun z => 2 * L z)
    (fun k => (h.measurable k).aestronglyMeasurable) (h.finite.const_mul 2)
    (fun k => Eventually.of_forall (h.dom k)) (Eventually.of_forall h.shrink)

end Local

end
end CausalEconometrics.Mediation
