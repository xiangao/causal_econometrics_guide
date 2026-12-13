import CausalEconometricsLean.GESPair

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open scoped Classical

variable {x y : V} {P : Finset V} {S : Matrix V V ℝ}

def Regular (S : Matrix V V ℝ) := S.IsSymm ∧ ∀ P, 0 < covarianceMinor S P

noncomputable def partialCorr (S : Matrix V V ℝ) (q : Query V) :=
  condCov S q.2.2 q.1 q.2.1 /
    Real.sqrt (regressionVariance S q.2.2 q.1 * regressionVariance S q.2.2 q.2.1)

theorem Regular.residual (s : Regular S) (hx : x ∉ P) :
    0 < regressionVariance S P x := by
  have m := s.2 (insert x P)
  rw [singleFactor (s.2 P) hx] at m
  exact pos_of_mul_pos_right m (s.2 P).le

theorem Regular.ratio (s : Regular S) (h : Legal (x,y,P)) :
    regressionVariance S (insert x P) y =
      regressionVariance S P y * (1-(partialCorr S (x,y,P))^2) := by
  have hx : x ∉ P := h.2.1
  have hy : y ∉ P := h.2.2
  have away : y ∉ insert x P := fun m => (Finset.mem_insert.mp m).elim
    (Ne.symm h.1) hy
  have eq := pairFactor (s.2 P) s.1 h
  rw [singleFactor (s.2 _) away,singleFactor (s.2 _) hx,mul_assoc] at eq
  have red := mul_left_cancel₀ (s.2 P).ne' eq
  have px := s.residual hx
  have py := s.residual hy
  change _ = _ * (1-(condCov S P x y /
    Real.sqrt (regressionVariance S P x * regressionVariance S P y))^2)
  rw [div_pow,Real.sq_sqrt (mul_pos px py).le]
  field_simp
  nlinarith

theorem Regular.ratios (s : Regular S) : Ratios S (partialCorr S) := by
  refine ⟨s.2,fun _ _ _ h => s.residual h.2.2,?_,fun _ _ _ h => s.ratio h⟩
  rintro ⟨i,j,Q⟩ h
  have away : j ∉ insert i Q := fun m => (Finset.mem_insert.mp m).elim
    (Ne.symm h.1) h.2.2
  have pos := s.residual away
  rw [s.ratio h] at pos
  exact pos_of_mul_pos_right pos (s.residual (show j ∉ Q from h.2.2)).le

end CausalEconometrics.Discovery.GES
