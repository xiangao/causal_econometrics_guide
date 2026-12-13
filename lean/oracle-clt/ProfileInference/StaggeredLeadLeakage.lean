import ProfileInference.StaggeredLeadCriterion

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace Schedule
open Classical Projection
variable {I T G J : Type} [Fintype I] [Fintype T] [Fintype J]
  (D : Schedule I T G J) {g : G} {s t : T}

theorem represented (h : D.Covered) (hs : D.Lead g s) (p : Coeff I T G J) :
    D.estimate true g s (D.reg true p) = p.2.2.1 g s := by
  rw [D.fittedLead h hs, proj, reproduce, D.weighted, D.readLead h hs]

/-- Complete the contrast by extrapolating just its unit and time
effects on post-entry rows. Subtract the original contrast. -/
def leak (g : G) (s : T) :=
  D.reg true (D.fill (D.weightAt g s) 0) - D.weights g s

omit [Fintype T] in
theorem zeroBefore (g : G) (s : T) (it : I × T) (h : ¬ D.post it) :
    D.leak g s it = 0 := by
  rcases it with ⟨i,t⟩
  rw [leak, Pi.sub_apply, D.fillBefore _ _ _ i t h]
  exact sub_self _

theorem preIgnoresPost (h : D.Covered) (hs : D.Lead g s)
    (y : I × T → ℝ) (hy : ∀ it, ¬ D.post it → y it = 0) :
    D.estimate false g s y = 0 := by
  rw [D.untreated h hs, ← D.weighted]
  apply sum_eq_zero
  rintro ⟨i,u⟩ _
  by_cases a : D.post (i,u)
  · obtain ⟨k,hi,hk⟩ := a
    change D.weightAt g s (D.group i) u * _ = 0
    rw [show D.group i = some k from hi, D.weightOff hs hk, zero_mul]
  rw [hy _ a, mul_zero]

theorem contamination (h : D.Covered) (hs : D.Lead g s) (a : D.active g t)
    (bad : ¬ ∃ v : J → ℝ, ∀ i, D.group i = some g → ∑ j, D.x i t j * v j = 1) :
    (∀ k r, D.Lead k r → D.estimate false k r (D.leak g s) = 0) ∧
    0 < D.estimate true g s (D.leak g s) := by
  refine ⟨fun _ _ hr => D.preIgnoresPost h hr _ (D.zeroBefore g s), ?_⟩
  have mask : D.reg false (D.fill (D.weightAt g s) 0) = D.weights g s := by
    funext it
    rw [D.masked]
    by_cases e : D.post it
    · obtain ⟨k,hi,hk⟩ := e
      rw [ite_eq_left (show D.post it from ⟨k,hi,hk⟩), weights, hi, D.weightOff hs hk]
    rw [ite_eq_right e]
    exact sub_eq_zero.mp (D.zeroBefore g s it e)
  have eh := D.readLead h hs false (D.fill (D.weightAt g s) 0)
  rw [mask, ← D.untreated h hs] at eh
  rw [leak, map_sub, D.represented h hs, ← eh]
  exact sub_pos.mpr (D.strictGap h hs a bad)

end Schedule

end
end CausalEconometrics.Staggered
