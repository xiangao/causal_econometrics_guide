import ProfileInference.BLPLeverage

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

def fitted (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) :=
  fun j => M.coef U F j n t

def hc3 (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (j : I) (n i : ℕ) (t : Ω) :=
  let B := M.bread U n t
  let z := U i t
  M.weight B j z * (F n i t - predict M.x (M.fitted U F n t) z) / (1-M.hat B n z)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem hcMeas (s : Sample P μ U) (a : M.Approx P U F) (j : I) (n i : ℕ) :
    Measurable (M.hc3 U F j n i) := by
  have mb := M.breadMeas s n
  have mc := M.coefMeas s a
  have mx := M.mx
  have mu := s.meas
  have mf := a.meas
  unfold hc3 hat weight predict fitted
  fun_prop

def err (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (j : I) (n : ℕ) (t : Ω) :=
  scoreMean n (fun i => (M.hc3 U F j n i t - M.influence j (U i t))^2)

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem errorBound (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (j : I) (n : ℕ) (t : Ω)
    (hn : 0 < n) (small : size (M.bread U n t) / n ≤ 1/2) :
    let B := M.bread U n t
    let A := (gram μ M.x)⁻¹
    let T := total (M.fitted U F n t - M.b)
    M.err U F j n t ≤
      8*(size (B-A)+size B/n*size A)^2 * scoreMean n (fun i => M.residual (U i t)^2) +
      16*size B^2 * (scoreMean n (fun i => (M.delta U F n i t)^2) + T^2) := by
  intro B A T
  have p : (0:ℝ) < n := by positivity
  unfold err scoreMean
  rw [div_le_iff₀ p,add_mul,mul_assoc,div_mul_cancel₀ _ p.ne',
    mul_assoc (16*_),add_mul,div_mul_cancel₀ _ p.ne']
  have c : T^2*n = ∑ _i ∈ Finset.range n, T^2 := by simp [mul_comm]
  rw [c,← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let z := U i t
  have eq : M.weight B j z - M.weight A j z = M.weight (B-A) j z := by
    simp only [weight,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have b := hcBound _ _ _ (M.residual z) (M.delta U F n i t) _ _ _ _ _ _
    (M.weightBound B j z) (M.weightBound A j z)
    (eq.symm ▸ M.weightBound (B-A) j z : |M.weight B j z - M.weight A j z| ≤ size (B-A))
    (M.hatBound B n z) (M.predBound (M.fitted U F n t) z) small
  have e : M.residual z + M.delta U F n i t -
      (predict M.x (M.fitted U F n t) z - predict M.x M.b z) =
      F n i t - predict M.x (M.fitted U F n t) z := by
    unfold residual delta
    dsimp [z]
    ring
  rw [e] at b
  exact b

end Model

end
end CausalEconometrics.BLP
