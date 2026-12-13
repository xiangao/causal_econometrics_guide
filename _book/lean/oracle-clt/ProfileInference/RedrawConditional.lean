import ProfileInference.RedrawCovariance

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

open Formula
variable {K : Type} [Fintype K] [DecidableEq K]

/-- A fixed number treated determines both conditional means. -/
theorem conditional (w d : K → ℝ) (hd : ∀ k, d k = 0 ∨ d k = 1)
    (i : K) (exclude : w i = 0) (n : Fintype.card K = 75) (k : ∑ j, d j = 25) :
    avg (fun π : Equiv.Perm K => d (π i) * score w d π) / avg d =
      24/74 * (∑ j, w j) ∧
    avg (fun π : Equiv.Perm K => (1-d (π i)) * score w d π) / (1-avg d) =
      25/74 * (∑ j, w j) := by
  have p : avg d = 1/3 := by norm_num [avg,k,n]
  have h := own w d hd i exclude
  let X := score w d
  let D := fun π : Equiv.Perm K => d (π i)
  let N := ∑ j, w j
  have ex : avg X = N/3 := by rw [scoreMean,p]; ring
  have ed : avg D = 1/3 := (position d i).trans p
  have ident :
      avg (fun π => net d (π i) * score w (net d) π) =
      avg (fun π => D π * X π) - N/3*avg D - (avg X - N/3)/3 := by
    have r (π : Equiv.Perm K) :
        net d (π i)*score w (net d) π =
          D π * X π - N/3*D π - (X π - N/3)/3 := by
      rw [exposure,net,p]
      unfold D X N
      ring
    simp_rw [r]
    unfold avg
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← sum_div,sum_sub_distrib,
      sum_const,nsmul_eq_mul,card_univ]
    have hn : (Fintype.card (Equiv.Perm K) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [ident,ex,ed,n,p] at h
  have second : avg (fun π => (1-D π)*X π) = avg X - avg (fun π => D π*X π) := by
    simp only [avg,sub_mul,one_mul,sum_sub_distrib,sub_div]
  change avg (fun π => D π * X π) / avg d = 24/74*N ∧
    avg (fun π => (1-D π)*X π) / (1-avg d) = 25/74*N
  rw [second,ex,p]
  change _ = N * _ at h
  norm_num at h
  constructor <;> field_simp <;> linarith

end
end CausalEconometrics.Redraw
