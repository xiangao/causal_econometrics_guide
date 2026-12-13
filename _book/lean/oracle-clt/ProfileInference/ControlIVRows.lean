import ProfileInference.ControlIVMoments

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.ControlIV
noncomputable section
open scoped RealInnerProductSpace
open CausalEconometrics.Dose Module
variable {ι : Type} [Fintype ι]

variable {S Ω : Type} (X : ℕ → Ω → S) (n : ℕ) (ω : Ω)
def ones (n : ℕ) : Vec (Fin n) := WithLp.toLp 2 (fun _ => 1)
def col (g : S → ℝ) : Vec (Fin n) := WithLp.toLp 2 (fun i => g (X i.val ω))

theorem onesNorm : ‖ones n‖^2 = (n:ℝ) := by
  rw [← real_inner_self_eq_norm_sq]
  rw [PiLp.inner_apply]
  simp [ones]

theorem colMean (g : S → ℝ) : slope (ones n) (col X n ω g) = avg X g n ω := by
  rw [slope,onesNorm,avg,← Fin.sum_univ_eq_sum_range (fun i => g (X i ω)),
    div_eq_inv_mul]
  simp [PiLp.inner_apply,ones,col]

theorem rows (g f : S → ℝ) :
    cross (ones n) (col X n ω g) (col X n ω f) n = sample X g f n ω := by
  have a : ⟪col X n ω g,col X n ω f⟫ / (n:ℝ) = avg X (g*f) n ω := by
    rw [avg,← Fin.sum_univ_eq_sum_range (fun i => (g*f) (X i ω)),div_eq_inv_mul]
    simp [PiLp.inner_apply,col,mul_comm]
  rw [cross,center,inner_sub_left,real_inner_smul_left,colMean,sub_div,a,
    mul_div_assoc,sample,← colMean X n ω f,slope,onesNorm]

theorem sampleFit (z w y : S → ℝ) (hn : 0 < n)
    (hz : 0 < sample X z z n ω) (hp : sample X z w n ω ≠ 0)
    (hr : 0 < sample X w w n ω - sample X z w n ω ^ 2 / sample X z z n ω) :
    ∃ D : Design (Fin n), D.i = ones n ∧ D.h = fittedW (ones n) (col X n ω z) (col X n ω w) ∧
      D.v = residual (ones n) (col X n ω z) (col X n ω w) ∧
      D.beta (col X n ω y) = iv X z w y n ω ∧ D.rho (col X n ω y) = control X z w y n ω := by
  let i := ones n
  let Z := col X n ω z
  let W := col X n ω w
  have h : (n:ℝ) ≠ 0 := by positivity
  have a : i ≠ 0 := by
    intro he
    have hh := onesNorm n
    rw [show ones n = 0 from he,norm_zero,zero_pow (by decide)] at hh
    exact h hh.symm
  have b : center i Z ≠ 0 := by
    rw [← rows,crossSelf _ _ _ a] at hz
    intro he
    change 0 < ‖center i Z‖^2 / (n:ℝ) at hz
    simp [he] at hz
  have c : first i Z W ≠ 0 := by
    intro he
    have e := crossStage i Z W n a b
    rw [he,zero_mul] at e
    exact hp ((rows X n ω z w).symm.trans e.symm)
  have d : residual i Z W ≠ 0 := by
    intro he
    rw [← rows,← rows,← rows,← residualSize _ _ _ _ a b h] at hr
    change 0 < ‖residual i Z W‖^2 / (n:ℝ) at hr
    simp [he] at hr
  refine ⟨build i Z W a b c d,rfl,rfl,rfl,?_⟩
  have e := fittedRatios i Z W (col X n ω y) n a b c d h
  simp only [i,Z,W,rows] at e
  exact ⟨e.1,by rw [e.2,e.1]; rfl⟩

end
end CausalEconometrics.ControlIV
