import ProfileInference.PanelScore

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

def pooled (n : ℕ) (F : ℕ → Time → ℝ) :=
  (∑ i ∈ Finset.range n, ∑ j, F i j)/(n*5:ℝ)

def correction (n : ℕ) (F : ℕ → Time → ℝ) (i : ℕ) :=
  ∑ j, (F i j - pooled n F)

/-- Equal observation weights and five records per firm. -/
def clustered (n : ℕ) (F : ℕ → Time → ℝ) :=
  Real.sqrt (((∑ i ∈ Finset.range n, correction n F i ^ 2)/(n*5:ℝ)^2) * (n/(n-1:ℝ)))

theorem pooledMean (n : ℕ) (F : ℕ → Time → ℝ) :
    pooled n F = scoreMean n (fun i => bar (F i)) := by
  simp only [pooled,scoreMean,bar,← Finset.sum_div]
  push_cast
  ring

theorem firmCorrection (n : ℕ) (F : ℕ → Time → ℝ) (i : ℕ) :
    correction n F i = 5*(bar (F i)-scoreMean n (fun k => bar (F k))) := by
  rw [correction,pooledMean,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold bar
  push_cast
  ring

theorem clusterSE (n : ℕ) (F : ℕ → Time → ℝ) :
    clustered n F = scoreSE n (fun i => bar (F i)) := by
  rw [clustered,scoreSEFormula,← Real.sqrt_div' _ (Nat.cast_nonneg n)]
  congr 1
  simp only [firmCorrection,mul_pow,← Finset.mul_sum]
  by_cases hn : n = 0
  · simp [hn]
  by_cases h : (n:ℝ) - 1 = 0
  · simp [h]
  field_simp

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z}

def firmRows (F : ℕ → ℕ → Time → Ω → ℝ) (n i : ℕ) (t : Ω) :=
  bar (fun j => F n i j t)

omit [IsProbabilityMeasure μ] in
/-- The independent sampling units are firms. The fitted scores may
use other firms if the two empirical approximation conditions hold. -/
theorem clusterInterval (s : Sample P μ U) (g : Z → ℝ)
    (mg : Measurable g) (lp : MemLp g 2 μ)
    (F : ℕ → ℕ → Time → Ω → ℝ) (mf : ∀ n i j, Measurable (F n i j))
    (first : smallMean P (fun i => g ∘ U i) (firmRows F))
    (second : smallSquare P (fun i => g ∘ U i) (firmRows F))
    (pos : 0 < Var[g; μ]) (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P (fun n t => pooled n (fun i j => F n i j t))
      (fun n t => clustered n (fun i j => F n i j t)) (∫ v, g v ∂μ)
      (Real.sqrt (Var[g; μ])) z := by
  have law := ((s.law 0).identDistrib HasLaw.id).comp mg
  have m (n i) : Measurable (firmRows F n i) := by unfold firmRows bar; fun_prop
  simp_rw [pooledMean,clusterSE]
  exact fittedRowInference P (fun i => g ∘ U i) (law.memLp_iff.mpr lp)
    (s.ind.comp (fun _ => g) (fun _ => mg))
    (fun i => ((s.law i).identDistrib (s.law 0)).comp mg) _ z hz law.integral_eq
    ⟨_,Real.sqrt_nonneg _⟩ (Real.sqrt_pos.mpr pos)
    (law.variance_eq.trans (Real.sq_sqrt pos.le).symm) (firmRows F)
    (fun n i => (m n i).aemeasurable) second first

end
end CausalEconometrics.Panel
