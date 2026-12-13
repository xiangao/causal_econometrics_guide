import ProfileInference.OOBMoment

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP.OOB
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

theorem tail {X L : ℕ → Ω → ℝ} {v : ℕ → ℝ}
    (nn : ∀ n t, 0 ≤ L n t) (int : ∀ n, Integrable (L n) P)
    (bound : ∀ n, ∫ t, L n t ∂P ≤ v n) (small : Tendsto v atTop (𝓝 0))
    (cmp : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n t, ε ≤ |X n t| → δ ≤ L n t) :
    TendstoInMeasure P X atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε p
  obtain ⟨δ,pos,le⟩ := cmp ε p
  have top := ENNReal.tendsto_ofReal (small.div_const δ)
  rw [zero_div,ENNReal.ofReal_zero] at top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
    (fun _ => bot_le) (fun n => ?_)
  have mark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (nn n)) (int n) δ
  have h := ENNReal.ofReal_le_ofReal ((le_div_iff₀' pos).mpr (mark.trans (bound n)))
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  apply le_trans _ h
  exact measure_mono fun t ht => le n t (by simpa [Real.dist_eq] using ht)

namespace Series
variable {A : Series μ}

def scaled (A : Series μ) (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) :=
  Real.sqrt n * scoreMean n (fun i => (A.one n i).eval U t)

def absolute (A : Series μ) (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) :=
  Real.sqrt n * scoreMean n (fun i => |(A.one n i).drift U t|)

def square (A : Series μ) (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) :=
  scoreMean n (fun i => ((A.one n i).eval U t)^2)

theorem centeredLimit (s : Sample P μ U) (m : A.Moments P U)
    (v : Tendsto (A.budget P U) atTop (𝓝 0)) : TendstoInMeasure P (A.fluct U) atTop 0 := by
  apply tail (L := fun n t => (A.fluct U n t)^2) (fun _ _ => sq_nonneg _)
    (fun n => (momentBound s m n).1) (fun n => (momentBound s m n).2) v
  intro ε p
  exact ⟨ε^2,by positivity,fun n t h => by
    simpa only [sq_abs] using pow_le_pow_left₀ p.le h 2⟩

theorem absoluteLimit (s : Sample P μ U) (m : A.Moments P U)
    (v : Tendsto (A.bias P U) atTop (𝓝 0)) : TendstoInMeasure P (A.absolute U) atTop 0 := by
  have nn (n t) : 0 ≤ A.absolute U n t := by unfold absolute scoreMean; positivity
  have int (n i) := (((A.one n i).driftLp s (m.single n i)).integrable (by norm_num)).abs
  apply tail nn _ _ v
  · intro ε p
    exact ⟨ε,p,fun n t h => by rwa [abs_of_nonneg (nn n t)] at h⟩
  · exact fun n => ((integrable_finsetSum (Finset.range n)
      (fun i _ => int n i)).div_const (n:ℝ)).const_mul _
  intro n
  unfold absolute scoreMean bias
  rw [integral_const_mul,integral_div,integral_finsetSum _ (fun i _ => int n i)]
  exact le_rfl

omit [IsProbabilityMeasure μ] in
theorem squareLimit (m : A.Moments P U)
    (v : Tendsto (A.budget P U) atTop (𝓝 0)) : TendstoInMeasure P (A.square U) atTop 0 := by
  have nn (n t) : 0 ≤ A.square U n t := by unfold square scoreMean; positivity
  have int (n i) := (m.single n i).integrable_sq
  apply tail nn _ _ v
  · intro ε p
    exact ⟨ε,p,fun n t h => by rwa [abs_of_nonneg (nn n t)] at h⟩
  · exact fun n => (integrable_finsetSum (Finset.range n) (fun i _ => int n i)).div_const _
  intro n
  unfold square scoreMean budget
  rw [integral_div,integral_finsetSum _ (fun i _ => int n i)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i hi
  have nn' (j) (_ : j ∈ Finset.range n) : 0 ≤ A.cost P U n i j := by
    unfold cost risk
    split <;> exact integral_nonneg fun _ => sq_nonneg _
  simpa only [cost,ite_true,risk] using Finset.single_le_sum nn' hi

end Series

end
end CausalEconometrics.BLP.OOB
