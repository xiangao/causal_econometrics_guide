import ProfileInference.RedrawInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

/-- Invert all 1,999 comparisons simultaneously on the real line. -/
theorem invert (a c : ℝ) (f h : Fin 1999 → ℝ) (L R : ℝ)
    (dom : ∀ i, |h i| < c)
    (lo : 100 ≤ (univ.filter fun i => left a c (f i) (h i) ≤ L).card)
    (hi : 100 ≤ (univ.filter fun i => R ≤ right a c (f i) (h i)).card)
    (low : (univ.filter fun i => left a c (f i) (h i) < L).card < 100)
    (high : (univ.filter fun i => R < right a c (f i) (h i)).card < 100) (b : ℝ) :
    (0.05 : ℝ) < (1 + ((univ.filter fun i => |a-b*c| ≤ |f i-b*h i|).card : ℝ))/2000 ↔
      L ≤ b ∧ b ≤ R := by
  rw [cutoff]
  let l i := left a c (f i) (h i)
  let r i := right a c (f i) (h i)
  rw [show (univ.filter fun i => |a-b*c| ≤ |f i-b*h i|) = hits l r b from
    filter_congr fun i _ => comparison (dom i) b]
  exact endpoints l r (fun i => center (dom i)) lo hi low high b

end
end CausalEconometrics.Redraw
