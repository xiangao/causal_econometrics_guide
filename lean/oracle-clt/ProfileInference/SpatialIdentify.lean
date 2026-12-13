import ProfileInference.SpatialCohort

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

/-- Potential pre-period outcome in the absence of direct treatment
and spillovers, then post outcomes at the chosen exposure. -/
structure Potential (I : Type) where
  base : I → ℝ
  treated : I → ℝ
  untreated : I → ℝ

namespace Cell
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    {D : Cell I} {p : I → ℝ} {U : Potential I} {later : I → K}

def effect (D : Cell I) (p : I → ℝ) (U : Potential I) :=
  avg (D.joint p true) (U.treated - U.untreated)

/-- No anticipation at the common baseline. At the post date, later
adopters can already be exposed but have not adopted themselves. -/
structure Consistent (D : Cell I) (U : Potential I) : Prop where
  baseline : ∀ i, D.pre i = U.base i
  treated : ∀ i, D.W i = true → D.atG i = true → D.post i = U.treated i
  control : ∀ i, D.W i = false → D.atG i = true → D.post i = U.untreated i

def Parallel (D : Cell I) (p : I → ℝ) (U : Potential I) (later : I → K) :=
  ∀ k, total (part (D.joint p false) later k) ≠ 0 →
    avg (part (D.joint p false) later k) (U.untreated - U.base) =
      avg (D.joint p true) (U.untreated - U.base)

omit [Fintype K] [DecidableEq K] in
theorem directGap (h : D.Consistent U) (p : I → ℝ) :
    D.regression p true - D.regression p false - D.effect p U =
      avg (D.joint p true) (U.untreated - U.base) -
      avg (D.joint p false) (U.untreated - U.base) := by
  have a : D.regression p true = avg (D.joint p true) (U.treated - U.base) := by
    apply agree
    intro i hi
    rw [change,Pi.sub_apply,Pi.sub_apply,h.baseline,h.treated i (D.hit hi).1 (D.hit hi).2.1]
  have b : D.regression p false = avg (D.joint p false) (U.untreated - U.base) := by
    apply agree
    intro i hi
    rw [change,Pi.sub_apply,Pi.sub_apply,h.baseline,h.control i (D.hit hi).1 (D.hit hi).2.1]
  rw [a,b,effect]
  simp only [avgDifference]
  ring

theorem notYetIdentifies (h : D.Consistent U) (o : D.Overlap p)
    (pt : D.Parallel p U later) :
    D.regression p true - D.regression p false = D.effect p U := by
  apply sub_eq_zero.mp
  rw [directGap h,pooledMean _ _ later _ (D.jointNonneg o.nonneg false)
    (o.positive false).ne' pt,sub_self]

end Cell

end
end CausalEconometrics.Spatial
