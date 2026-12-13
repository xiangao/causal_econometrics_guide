import ProfileInference.DIDCluster

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

namespace Design
variable {I : Type} [Fintype I] {D : Design I} {F : D.Fit} {y : Panel I}

/-- Once every cohort has adopted, any shift in the common
date effect can be offset by shifting all cells back. -/
theorem lastAdoption (h : F.Optimal y) (m : D.Prefix) {t : ℕ}
    (all : ∀ i, D.g i ≤ t) (a : ℝ) :
    ∃ L : D.Fit, L.Optimal y ∧ L.pred = F.pred ∧
      ∀ c, (∃ i, D.g i = c) →
        applyRow (share D.g c) L.d t = applyRow (share D.g c) F.d t + a := by
  let Z := D.timeDirection t (fun _ => -1) ⟨-1,0,by simp⟩
  have e : (F.along Z a).pred = F.pred := by
    rw [Fit.predAlong]
    ext r i
    by_cases k : r = t
    · subst r
      simp [Z,Fit.pred,timeDirection,free,only,m (D.g i),not_lt.mpr (all i)]
    simp [Z,Fit.pred,timeDirection,k]
  refine ⟨F.along Z a,?_,e,?_⟩
  · intro L
    rw [e]
    exact h L
  intro c mem
  have u (i : I) : (F.along Z a).d t i = F.d t i + a := by
    simp [Fit.along,Z,timeDirection,free,only,m (D.g i),not_lt.mpr (all i)]
  simp only [applyRow,u,mul_add,sum_add_distrib,← sum_mul,shareMass mem,one_mul]

/-- A conditional mean model on the finite panel. The untreated
change is affine in the fixed covariate. Effects after adoption
need not have any parametric form. -/
structure Trends (D : Design I) (μ τ : Panel I) where
  a : I → ℝ
  b : Panel I
  time : ∀ t, Affine D.x (b t)
  mean : ∀ t i, t < D.N → μ t i = a i + b t i + τ t i
  pre : ∀ t i, t < D.g i → τ t i = 0

variable {μ τ : Panel I}

theorem modelRow (M : D.Trends μ τ) (p : I → ℝ) {t : ℕ} (ht : t < D.N) :
    applyRow p μ t = (∑ i, p i*M.a i) + applyRow p M.b t + applyRow p τ t := by
  simp only [applyRow,fun i => M.mean t i ht,mul_add,sum_add_distrib]

theorem untreatedRow (M : D.Trends μ τ) {p q : I → ℝ} (bal : matchesX D.x p q)
    {t : ℕ} (ht : t < D.N) (pre : ∀ i, q i ≠ 0 → t < D.g i) :
    applyRow q μ t = applyRow p M.b t - (-(∑ i, q i * M.a i)) := by
  have z : applyRow q τ t = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases e : q i = 0
    · rw [e,zero_mul]
    rw [M.pre t i (pre i e),mul_zero]
  rw [modelRow M q ht,z,add_zero,sub_neg_eq_add,add_comm]
  exact congrArg (· + _) (bal _ (M.time t))

theorem untreatedIncrement (M : D.Trends μ τ) {p : I → ℝ} (hp : ∑ i, p i = 1)
    {t : ℕ} (ht : 0 < t) (hn : t < D.N) (ok : D.overlap p (eligible t)) :
    D.increments p μ t = changeFrom (applyRow p M.b) t := by
  let q := D.survivors t (D.slopes p (eligible t))
  have b : matchesX D.x p q := leverMatches hp ok.1 ok.2
  have e (j : ℕ) (hj : j ≤ t) : applyRow q μ j =
      applyRow p M.b j - (-(∑ i, q i * M.a i)) := by
    apply untreatedRow M b (hj.trans_lt hn)
    intro i hi
    by_contra k
    exact hi (by simp [q,survivors,only,eligible,not_lt.mpr ((not_lt.mp k).trans hj)])
  change applyRow q μ t - before (applyRow q μ) t = _
  rw [subtractConst ht (fun j hj => e j hj.le),e t le_rfl,sub_sub_sub_cancel_right]
  rfl

end Design

end
end CausalEconometrics.ETWFE
