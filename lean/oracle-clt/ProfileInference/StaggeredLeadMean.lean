import ProfileInference.StaggeredLeadCluster
import ProfileInference.StaggeredLeadLeakage

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace Schedule
variable {I T G J Ω : Type} [Fintype I] [Fintype T] [Fintype J]
  [MeasurableSpace Ω] {P : Measure Ω} (D : Schedule I T G J)
  {g : G} {s : T}

/-- The untreated fit needs a mean restriction only at the two
pre-adoption dates, for this cohort and the never treated. -/
theorem meanUntreated (h : D.Covered) (hs : D.Lead g s)
    (Y : Ω → I × T → ℝ) (hy : ∀ it, Integrable (fun ω => Y ω it) P)
    (m : I × T → ℝ) (hm : ∀ it, (∫ ω, Y ω it ∂P) = m it) :
    (∫ ω, D.estimate false g s (Y ω) ∂P) = 0 ↔
      D.change (some g) s (D.base g) m = D.change none s (D.base g) m := by
  rw [meanLinear _ _ hy, funext hm, D.untreated h hs, did, sub_eq_zero]

/-- If the full conditional mean lies in the proposed design, both
estimators recover its lead in expectation, even with varying doses. -/
theorem meanBoth (h : D.Covered) (hs : D.Lead g s)
    (Y : Ω → I × T → ℝ) (hy : ∀ it, Integrable (fun ω => Y ω it) P)
    (p : Coeff I T G J) (hm : ∀ it, (∫ ω, Y ω it ∂P) = D.reg true p it)
    (all : Bool) : (∫ ω, D.estimate all g s (Y ω) ∂P) = p.2.2.1 g s := by
  rw [meanLinear _ _ hy, funext hm]
  cases all with
  | true => exact D.represented h hs p
  | false => rw [D.untreated h hs, D.readLead h hs]

/-- The entire discrepancy in expectations is the loading on the
post-adoption misspecification when pre-period means fit. -/
theorem meanGap (h : D.Covered) (hs : D.Lead g s)
    (Y : Ω → I × T → ℝ) (hy : ∀ it, Integrable (fun ω => Y ω it) P)
    (p : Coeff I T G J) (u : I × T → ℝ) (off : ∀ it, ¬ D.post it → u it = 0)
    (hm : ∀ it, (∫ ω, Y ω it ∂P) = (D.reg true p + u) it) :
    (∫ ω, D.estimate true g s (Y ω) ∂P) - (∫ ω, D.estimate false g s (Y ω) ∂P) =
      D.estimate true g s u := by
  rw [meanLinear _ _ hy, meanLinear _ _ hy, funext hm, map_add, map_add, D.represented h hs,
    D.preIgnoresPost h hs u off, D.untreated h hs, D.readLead h hs]
  ring

end Schedule

end
end CausalEconometrics.Staggered
