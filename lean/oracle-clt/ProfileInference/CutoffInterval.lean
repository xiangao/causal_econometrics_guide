import ProfileInference.CutoffPrecision

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Cutoff
noncomputable section

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : Ω → ι → ℝ} {m v : ι → ℝ}
variable [DecidableEq ι]

def localSquare (S : ι → Finset ι) (Y : Ω → ι → ℝ) (i : ι) (ω : Ω) :=
  factor (S i) * (eval (delta i (S i)) (Y ω))^2

omit [MeasurableSpace Ω] in
theorem assembled (a : ι → ℝ) (S : ι → Finset ι) (Y : Ω → ι → ℝ) :
    total a (localSquare S Y) = (fun ω => nn a S (Y ω)) := by
  funext ω
  simp only [total,localSquare,nn,mul_assoc]

/-- A finite-sample lower bound for coverage with estimated variance.
No independence between the fitted jump and its standard error is used. -/
theorem nnCoverage {σ2 s z r L B θ : ℝ} (a : ι → ℝ) (S : ι → Finset ι)
    (e : Experiment P Y m (fun _ => σ2)) (out : ∀ i, i ∉ S i) (pos : ∀ i, (S i).Nonempty)
    (moment : ∀ i, MemLp (localSquare S Y i) 2 P)
    (rows : ∀ i, ∑ j, |cov[localSquare S Y i, localSquare S Y j; P]| ≤ L)
    (ps : 0 < s) (sq : s^2 = spread a (fun _ => σ2))
    (law : HasLaw (fun ω => (eval a (Y ω) - eval a m)/s) (gaussianReal 0 1) P)
    (bias : |eval a m - θ| ≤ B) (hz : 0 ≤ z) (gap : r^2 < s^2) :
    (gaussianReal 0 1).real (Set.Icc (-(z*r/s)) (z*r/s)) -
        (L * ∑ i, a i^4) / (s^2-r^2)^2 ≤
    P.real {ω | |eval a (Y ω) - θ| ≤ z*Real.sqrt (nn a S (Y ω)) + B} := by
  have mean : s^2 ≤ ∫ ω, total a (localSquare S Y) ω ∂P := by
    rw [assembled,nnBias e a S out pos,sq]
    apply le_add_of_nonneg_right
    unfold nn factor
    exact sum_nonneg (fun i _ => by positivity)
  refine le_trans (sub_le_sub_left ?_ _) (coverage law ps bias (z*r/s)
    (fun ω => z*Real.sqrt (nn a S (Y ω)) + B))
  refine le_trans (measureReal_mono ?_) (shortfall a moment rows mean gap)
  rw [assembled]
  intro ω
  simp only [Set.mem_ofPred_eq,div_mul_cancel₀ _ ps.ne',add_lt_add_iff_right]
  intro h
  by_contra! bad
  have le : r ≤ Real.sqrt (nn a S (Y ω)) :=
    (le_abs_self r).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt bad)
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left le hz)) h

end
end CausalEconometrics.Cutoff
