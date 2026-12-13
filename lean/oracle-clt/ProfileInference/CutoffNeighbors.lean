import ProfileInference.CutoffSampling

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Cutoff
noncomputable section

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : Ω → ι → ℝ} {m v : ι → ℝ}
variable [DecidableEq ι]

def delta (i : ι) (S : Finset ι) (j : ι) : ℝ :=
  (if j = i then 1 else 0) - (if j ∈ S then (S.card : ℝ)⁻¹ else 0)

theorem difference (i : ι) (S : Finset ι) (y : ι → ℝ) :
    eval (delta i S) y = y i - (∑ j ∈ S, y j) / S.card := by
  simp [eval,delta,sub_mul,sum_sub_distrib,ite_mul,div_eq_inv_mul,mul_sum]

theorem localSpread (i : ι) (S : Finset ι) (h : i ∉ S) (w : ι → ℝ) :
    spread (delta i S) w = w i + (∑ j ∈ S, w j) / (S.card : ℝ)^2 := by
  have t (j : ι) : delta i S j ^ 2 * w j =
      (if j = i then w j else 0) + (if j ∈ S then w j / (S.card : ℝ)^2 else 0) := by
    by_cases ji : j = i
    · simp [ji,delta,h]
    by_cases js : j ∈ S <;> simp [ji,js,delta,div_eq_mul_inv,mul_comm]
  simp only [spread,t,sum_add_distrib]
  simp [sum_div]

def factor (S : Finset ι) : ℝ := S.card / ((S.card : ℝ) + 1)

def nn (a : ι → ℝ) (S : ι → Finset ι) (y : ι → ℝ) : ℝ :=
  ∑ i, a i^2 * factor (S i) * (eval (delta i (S i)) y)^2

theorem nnExpectation (e : Experiment P Y m v) (a : ι → ℝ) (S : ι → Finset ι) :
    (∫ ω, nn a S (Y ω) ∂P) =
    ∑ i, a i^2 * factor (S i) *
      (spread (delta i (S i)) v + (eval (delta i (S i)) m)^2) := by
  unfold nn
  rw [integral_finsetSum _ (fun i _ => ((e.l2 (delta i (S i))).integrable_sq).const_mul _)]
  simp_rw [integral_const_mul,e.secondMoment]

theorem nnBias {σ2 : ℝ} (e : Experiment P Y m (fun _ => σ2)) (a : ι → ℝ)
    (S : ι → Finset ι) (out : ∀ i, i ∉ S i) (pos : ∀ i, (S i).Nonempty) :
    (∫ ω, nn a S (Y ω) ∂P) = spread a (fun _ => σ2) + nn a S m := by
  rw [nnExpectation e,spread,nn,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [localSpread _ _ (out i),sum_const,nsmul_eq_mul,factor]
  have p : 0 < ((S i).card : ℝ) := by exact_mod_cast card_pos.mpr (pos i)
  field_simp

omit [DecidableEq ι] in
theorem varianceCorrection (x k g v : ι → ℝ) :
    spread (corrected x k g) v =
    spread (ordinary x k) v + curvature x k ^ 2 * spread (pilot x g) v -
    2 * curvature x k * (∑ i, ordinary x k i * pilot x g i * v i) := by
  simp only [spread,corrected,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

end
end CausalEconometrics.Cutoff
