import ProfileInference.GatesVariance

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Gates
open ATT Influence
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F J : ℕ → ℕ → Ω → ℝ}

open Selection
variable {S τ : Z → ℝ} (A B C D : Tail μ S τ)

/-- For the extreme quintiles the change in the boundary term is
minus the centered indicator of belonging to the middle three bins. -/
theorem extremeGap (bottom : ∀ z, A.mark z = 0) (top : ∀ z, D.mark z = 1)
    (nested : ∀ z, B.mark z ≤ C.mark z)
    (pb : B.p = 1/5) (pc : C.p = 4/5)
    (cb : B.c = 7/5) (cc : C.c = 13/5)
    (eb : effect A B = 6/5) (ec : effect C D = 14/5) :
    Var[fun z => score C D z - score A B z; μ] =
      Var[fixed C D; μ] + Var[fixed A B; μ] + 6/25 := by
  have pa : A.p = 0 := by rw [← A.mass]; simp [bottom]
  have pd : D.p = 1 := by rw [← D.mass]; simp [top]
  have ub : upper A B = -1 := by norm_num [upper,eb,cb,pb,pa]
  have lc : lower C D = -1 := by norm_num [lower,ec,cc,pc,pd]
  have mb := fixedMean A B (by rw [pa,pb]; norm_num)
  have mt := fixedMean C D (by rw [pc,pd]; norm_num)
  let f := fixed C D - fixed A B
  let g := B.mark - C.mark
  have lp : MemLp f 2 μ := (fixedLp C D).sub (fixedLp A B)
  have lg : MemLp g 2 μ := B.markLp.sub C.markLp
  have disjoint (z) : (fixed C D * fixed A B) z = 0 ∧
      (f * g) z = 0 ∧ (g ^ 2) z = C.mark z - B.mark z := by
    have h := nested z
    rcases B.binary z with b|b <;> rcases C.binary z with c|c <;>
      simp [f,g,fixed,b,c,top,bottom] at h ⊢
    linarith only [h]
  have vf : Var[f; μ] = Var[fixed C D; μ] + Var[fixed A B; μ] := by
    rw [variance_sub (fixedLp C D) (fixedLp A B),
      covariance_eq_sub (fixedLp C D) (fixedLp A B),mt,mb]
    simp [fun z => (disjoint z).1]
  have vg : Var[g; μ] = 6/25 := by
    have b := B.markLp.integrable (by norm_num)
    have c := C.markLp.integrable (by norm_num)
    rw [variance_eq_sub lg]
    simp only [fun z => (disjoint z).2.2,g,Pi.sub_apply,integral_sub c b,integral_sub b c,
      B.mass,C.mass,pb,pc]
    norm_num
  have cov0 : cov[f,g; μ] = 0 := by
    have i := (fixedLp C D).integrable (by norm_num)
    have j := (fixedLp A B).integrable (by norm_num)
    rw [covariance_eq_sub lp lg]
    simp only [fun z => (disjoint z).2.1,integral_zero]
    simp [f,integral_sub i j,mt,mb]
  have eq (z) : score C D z - score A B z = (f+g) z - (B.p-C.p) := by
    rw [scoreSplit,scoreSplit]
    simp only [f,g,Pi.add_apply,Pi.sub_apply,boundary,ub,lc,bottom,top,pa,pd]
    ring
  simp_rw [eq]
  rw [variance_sub_const (lp.add lg).aestronglyMeasurable,variance_add lp lg,
    vf,vg,cov0,mul_zero,add_zero]

end
end CausalEconometrics.Gates
