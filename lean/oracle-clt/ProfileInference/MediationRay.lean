import ProfileInference.MediationLogit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open Influence ATT Metric Cox
namespace Logistic
variable {Ω Z J : Type} [MeasurableSpace Z] [MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} {P : Measure Z} {U : ℕ → Ω → Z} {X : Z → J → ℝ}
  {b c : J → ℝ} {Y : Z → ℝ}

omit [MeasurableSpace Z] [MeasurableSpace Ω]

theorem ray (X : Z → J → ℝ) (b c : J → ℝ) (z : Z) {t : ℝ}
    (a : 0 ≤ t) (l : t ≤ 1) :
    change X b (b+t • (c-b)) z ≤ t * change X b c z := by
  rw [change,change,linear,delta,add_sub_cancel_left,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ a
  rcases le_total (lin (X z) b) (lin (X z) c) with h|h
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h)
    exact sub_le_sub (sigmoid_le (by nlinarith)) le_rfl
  apply mul_le_mul_of_nonpos_right _ (sub_nonpos.mpr h)
  exact sub_le_sub (sigmoid_le (by nlinarith)) le_rfl

theorem applyGradient (X : Z → J → ℝ) (Y : Z → ℝ) (U : ℕ → Ω → Z)
    (n : ℕ) (ω : Ω) (c d : J → ℝ) :
    lin (gradient X Y U n ω c) d =
    scoreMean n (fun i => (sigmoid (lin (X (U i ω)) c)-Y (U i ω))*lin (X (U i ω)) d) := by
  simp only [gradient,scoreMean,row,lin,div_mul_eq_mul_div,sum_mul,← sum_div,mul_sum,mul_assoc]
  rw [sum_comm]

theorem sampleGap (X : Z → J → ℝ) (Y : Z → ℝ) (U : ℕ → Ω → Z)
    (n : ℕ) (ω : Ω) (b c : J → ℝ) :
    empirical (change X b) U n ω c ≤
      (size (gradient X Y U n ω c) + size (gradient X Y U n ω b)) * dist c b := by
  have e : empirical (change X b) U n ω c =
      lin (gradient X Y U n ω c) (c-b) - lin (gradient X Y U n ω b) (c-b) := by
    rw [applyGradient,applyGradient]
    unfold empirical scoreMean
    rw [← sub_div,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [delta,change]
    ring
  rw [e,delta,delta,add_mul,sub_eq_add_neg]
  exact add_le_add ((le_abs_self _).trans (lip _ _ _)) ((neg_le_abs _).trans (lip _ _ _))

theorem inside (X : Z → J → ℝ) (Y : Z → ℝ) (U : ℕ → Ω → Z)
    (n : ℕ) (ω : Ω) (b c : J → ℝ) {ε : ℝ} (p : 0 < ε)
    (away : ∀ u ∈ sphere b ε, (size (gradient X Y U n ω c) +
      size (gradient X Y U n ω b)) * ε < empirical (change X b) U n ω u) :
    dist c b < ε := by
  by_contra! h
  have v := p.trans_le h
  let t := ε / dist c b
  have a := (div_pos p v).le
  have e : t*dist c b = ε := div_mul_cancel₀ _ v.ne'
  have l : b + t • (c-b) ∈ sphere b ε := by
    rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg a,
      ← dist_eq_norm,e]
  apply (away _ l).not_ge
  have i : empirical (change X b) U n ω (b+t • (c-b)) ≤ t*empirical (change X b) U n ω c := by
    unfold empirical scoreMean
    rw [← mul_div_assoc,mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun j _ =>
      ray X b c (U j ω) a ((div_le_one v).mpr h)) (Nat.cast_nonneg _)
  apply i.trans
  apply (mul_le_mul_of_nonneg_left (sampleGap X Y U n ω b c) a).trans
  rw [mul_left_comm,e]

end Logistic

end
end CausalEconometrics.Mediation
