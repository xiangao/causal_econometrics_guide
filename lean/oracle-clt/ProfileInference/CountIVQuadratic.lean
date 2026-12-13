import ProfileInference.CountIVCoverage

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.CountIV
noncomputable section

open Influence

theorem varianceFormula {n : ℕ} (hn : 1 < n) (s : ℕ → ℝ) :
    scoreSE n s ^ 2 = scoreSpread n s / ((n:ℝ)-1) := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  have h : (0:ℝ) < n := by linarith
  have eq : (∑ i ∈ range n, (s i - scoreMean n s)^2) =
      (n : ℝ) * scoreSpread n s := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,
      ← mul_sum,sum_const,card_range,nsmul_eq_mul,scoreSpread,scoreMean]
    field_simp
    ring
  rw [scoreSEFormula,div_pow,Real.sq_sqrt (by
    exact div_nonneg (sum_nonneg (fun i _ => sq_nonneg _)) (sub_nonneg.mpr hp.le)),
    Real.sq_sqrt h.le,eq]
  field_simp

theorem test {n : ℕ} (hn : 1 < n) (s : ℕ → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    0 ∈ Set.Icc (scoreMean n s - z*scoreSE n s) (scoreMean n s + z*scoreSE n s) ↔
    ((n:ℝ)-1)*(scoreMean n s)^2 ≤ z^2 * scoreSpread n s := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  have pos : 0 ≤ z*scoreSE n s := by unfold scoreSE; positivity
  rw [show (0 ∈ Set.Icc (scoreMean n s - z*scoreSE n s) (scoreMean n s + z*scoreSE n s)) ↔
    |scoreMean n s| ≤ z*scoreSE n s by rw [Set.mem_Icc,abs_le]; constructor <;> intro h <;>
      constructor <;> linarith [h.1,h.2]]
  rw [← sq_le_sq₀ (abs_nonneg _) pos,sq_abs,mul_pow,varianceFormula hn,
    ← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hp),mul_comm]

def poly (n : ℕ) (z : ℝ) (A B : ℕ → ℝ) (q : ℝ) :=
  (((n:ℝ)-1)*(scoreMean n B)^2 - z^2*scoreSpread n B)*q^2 +
  2*(((n:ℝ)-1)*scoreMean n A*scoreMean n B - z^2*product A B n)*q +
  (((n:ℝ)-1)*(scoreMean n A)^2 - z^2*scoreSpread n A)

theorem invert {Ω : Type} (X : ℝ → ℕ → Ω → ℝ) {n : ℕ} (hn : 1 < n)
    {z : ℝ} (hz : 0 ≤ z) (a : ℝ) (ω : Ω) (A B : ℕ → ℝ)
    (row : ∀ i, X a i ω = A i + exp (-a)*B i) :
    a ∈ accepted X z n ω ↔ poly n z A B (exp (-a)) ≤ 0 := by
  have h : (fun i => X a i ω) = affine A B (exp (-a)) := funext row
  unfold accepted
  rw [Set.mem_ofPred_eq,h,test hn _ hz,affineMean,affineSpread,← sub_nonpos]
  unfold poly
  ring_nf

end
end CausalEconometrics.CountIV
