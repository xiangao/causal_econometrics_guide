import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

variable {I : Type} [Fintype I]

/-- For one treatment history, the raw contribution X vanishes outside
the cell. Its first moment is one. The cell probability is p. -/
theorem lower {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {C : Set Ω}
    {X : Ω → ℝ} [IsProbabilityMeasure P] (p : 0 < P.real C)
    (m : MemLp X 2 P) (unit : (∫ ω in C, X ω ∂P) = 1) :
    1/P.real C ≤ ∫ ω in C, X ω^2 ∂P := by
  let k := 1/P.real C
  have i := (m.integrable (by norm_num)).restrict (s := C)
  have h : 0 ≤ ∫ ω in C, (X ω^2-2*k*X ω)+k^2 ∂P :=
    integral_nonneg fun ω => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (X ω-k)]
  have j : Integrable (fun ω => X ω^2) (P.restrict C) := m.integrable_sq.restrict
  erw [integral_add (j.sub (i.const_mul _)) (integrable_const _),
    integral_sub j (i.const_mul _),integral_const_mul,unit,setIntegral_const,smul_eq_mul] at h
  have eq : P.real C * k^2 = k := by unfold k; field_simp
  rw [eq] at h
  change k ≤ _
  linarith

/-- With true history probabilities p, raw weights have mean |I| and
stabilized weights have mean one. Compare their unscaled variances. -/
theorem smaller (p v : I → ℝ) (pos : ∀ i, 0 < p i) (total : ∑ i, p i = 1)
    (bound : ∀ i, 1/p i ≤ v i) :
    (∑ i, p i^2*v i) - 1 ≤ (∑ i, v i) - (Fintype.card I : ℝ)^2 := by
  let n := (Fintype.card I : ℝ)
  have each (i : I) : 0 ≤ v i - p i^2*v i - 2*n + (n^2+1)*p i := by
    have hp := pos i
    have le : p i ≤ 1 := (single_le_sum (f := p) (fun j _ => (pos j).le)
      (mem_univ i)).trans total.le
    have k := mul_nonneg (by nlinarith : 0 ≤ 1 - p i^2) (sub_nonneg.mpr (bound i))
    have e : v i - p i^2*v i - 2*n + (n^2+1)*p i =
        (1-p i^2)*(v i-1/p i)+(1-n*p i)^2/p i := by field_simp; ring
    rw [e]
    exact add_nonneg k (by positivity)
  have z := sum_nonneg (s := univ) (fun i _ => each i)
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum _ _ (n^2+1),total,sum_const,card_univ,
      nsmul_eq_mul] at z
  unfold n at z
  linarith

/-- For propensity p at a covariate value, the conditional second
moment of the weights with treatment numerator q. -/
def second (p q : ℝ) := q^2/p + (1-q)^2/(1-p)

theorem meanOneExample :
    let f := fun q => second (1/100) q / 10 + 9 * second (9/10) q / 10
    let q := (1/100 + 9*(9/10))/10
    f (1/2) - 1 < f q - 1 ∧ f q - 1 < 4*(f (1/2) - 1) := by
  norm_num [second]

end
end CausalEconometrics.IPTW
