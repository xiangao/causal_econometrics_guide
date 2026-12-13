import ProfileInference.CoxLimit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}

namespace Regular
variable (h : D.Regular P τ)
include h

theorem pointwise (data : Sample μ P U) (b : J → ℝ) {ε : ℝ} (e : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ r, Valid r n →
      |D.objective (fun i => U i ω) r n b - D.value P b| ≤ ε := by
  let k := D.risk P b τ/2
  have p : 0 < k := half_pos (h.lastPos b)
  filter_upwards [h.uniform data b,h.safe data b,BLP.Model.strong data (h.obsMeas b)
    (h.obsInt b)] with ω u v l
  filter_upwards [u _ (mul_pos (half_pos e) p),v,Metric.tendsto_nhds.mp l _ (half_pos e),
    eventually_gt_atTop (0:ℕ)] with n a q g hn
  intro r hr
  rw [Real.dist_eq] at g
  apply (abs_sub_le _ (scoreMean n fun i => D.observed (D.oracle P b) (U i ω)) _).trans
  apply le_trans (b := ε/2+ε/2) _ (by linarith)
  refine add_le_add ?_ g.le
  have row (i) (hi : i ∈ range n) :
      |D.contribution (fun j => U j ω) r n i b - D.observed (D.oracle P b) (U i ω)| ≤ ε/2 := by
    simp only [contribution,observed,oracle]
    split
    · rw [sub_sub_sub_cancel_left,abs_sub_comm]
      have low : k ≤ D.risk P b (D.y (U i ω)) :=
        (half_le_self (h.lastPos b).le).trans (h.anti b (h.time _).2)
      exact (logBound p (q r hr i (mem_range.mp hi)) low).trans
        ((div_le_iff₀ p).mpr (a r hr i (mem_range.mp hi)))
    simpa using (half_pos e).le
  unfold objective scoreMean
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)),
    div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum row).trans
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

omit [IsProbabilityMeasure P] in
theorem neighborhood (data : Sample μ P U) (b : J → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ r, Valid r n → ∀ c,
      D.objective (fun i => U i ω) r n c - D.objective (fun i => U i ω) r n b ≤ L*dist c b := by
  let M := (∫ a, D.burden b a ∂P)+1
  let A := (∫ a, size (D.x a) ∂P)+1
  let B := A + M/(D.risk P b τ/2)
  refine ⟨|B|+1,by positivity,?_⟩
  have bm : Measurable (D.burden b) := (h.massMeas b).mul h.sizeMeas
  filter_upwards [h.safe data b,BLP.Model.strong data h.sizeMeas h.first,
    BLP.Model.strong data bm (h.tilted b)] with ω s l j
  filter_upwards [s,l.eventually_le_const (show _ < A by unfold A; linarith),
    j.eventually_le_const (show _ < M by unfold M; linarith),
    eventually_gt_atTop (0:ℕ)] with n sn a m hn
  intro r hr c
  exact (D.localBound _ hr hn b c (half_pos (h.lastPos b)) (sn r hr) m a).trans
    (mul_le_mul_of_nonneg_right (show B ≤ |B|+1 by linarith [le_abs_self B]) dist_nonneg)

end Regular
end Design

end
end CausalEconometrics.Cox
