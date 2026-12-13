import ProfileInference.BLPGram

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  [Fintype I] [DecidableEq I] {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}
namespace Model
variable (M : Model μ I)

def rhs (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) (k : I) :=
  scoreMean n (fun i => M.x k (U i t) * F n i t)

def coef (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (j : I) (n : ℕ) (t : Ω) :=
  (M.bread U n t *ᵥ M.rhs U F n t) j

def fluct (U : ℕ → Ω → Z) (k : I) (n : ℕ) (t : Ω) :=
  Real.sqrt n * scoreMean n (fun i => M.component k (U i t))

def lead (U : ℕ → Ω → Z) (j : I) (n : ℕ) (t : Ω) :=
  Real.sqrt n * scoreMean n (fun i => M.influence j (U i t))

def remainder (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (j k : I) (n : ℕ) (t : Ω) :=
  (M.bread U n t j k - (gram μ M.x)⁻¹ j k) * M.fluct U k n t +
    M.bread U n t j k * M.shift U F k n t

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem coefMeas (s : Sample P μ U) (a : M.Approx P U F) (j : I) (n : ℕ) :
    Measurable (M.coef U F j n) := by
  have mb := M.breadMeas s n
  have mx := M.mx
  have mu := s.meas
  have mf := a.meas
  unfold coef
  simp only [Matrix.mulVec,dotProduct,rhs,scoreMean]
  fun_prop

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem scoreEq (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) (k : I) :
    Real.sqrt n * (M.rhs U F n t - M.empirical U n t *ᵥ M.b) k =
      M.fluct U k n t + M.shift U F k n t := by
  have eq : (M.empirical U n t *ᵥ M.b) k =
      scoreMean n (fun i => M.x k (U i t) * predict M.x M.b (U i t)) := by
    simp only [Matrix.mulVec,dotProduct,empirical,Matrix.of_apply,scoreMean,predict,
      div_mul_eq_mul_div,Finset.sum_mul,Finset.mul_sum,← Finset.sum_div,mul_assoc]
    rw [Finset.sum_comm]
  rw [Pi.sub_apply,eq,fluct,shift,← mul_add]
  simp only [rhs,scoreMean,← sub_div,← add_div,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  unfold component residual delta
  ring

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem leadSum (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) (j : I) :
    M.lead U j n t = ∑ k, (gram μ M.x)⁻¹ j k * M.fluct U k n t := by
  simp only [lead,fluct,scoreMean,influenceSum,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem decomposition (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) (j : I)
    (rank : (M.empirical U n t).det ≠ 0) :
    Real.sqrt n * (M.coef U F j n t - M.b j) - M.lead U j n t =
      ∑ k, M.remainder U F j k n t := by
  have eq : M.coef U F j n t - M.b j =
      (M.bread U n t *ᵥ (M.rhs U F n t - M.empirical U n t *ᵥ M.b)) j := by
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,bread,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr rank),Matrix.one_mulVec]
    rfl
  rw [eq,M.leadSum]
  change Real.sqrt n * (∑ k, M.bread U n t j k *
    (M.rhs U F n t - M.empirical U n t *ᵥ M.b) k) - _ = _
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm,scoreEq]
  unfold remainder
  ring

end Model

end
end CausalEconometrics.BLP
