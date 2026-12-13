import CausalEconometricsLean.GESGain

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open scoped Classical
variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable [Fintype V] {S : Matrix V V ℝ} {p rhat : Query V → ℝ}

theorem gaussianPopulation (s : Ratios S p) (f : Faithful g p) :
    Population g (score S 2 0) := by
  refine ⟨equivalentScore _ s.pos _ _,?_,?_⟩
  · intro a b i j e
    have m := Real.log_nonpos (s.interior _ e.legal).le
      (sub_le_self _ (sq_nonneg _))
    linarith [scoreGain s 2 0 e]
  intro a b i j e
  have faith := f _ _ _ e.legal
  rw [coeParents] at faith
  rw [← faith]
  have gain := scoreGain s 2 0 e
  constructor
  · intro eq
    by_contra ne
    have z := Real.log_neg (s.interior _ e.legal) (sub_lt_self _ (sq_pos_of_ne_zero ne))
    linarith
  intro z
  rw [z] at gain
  norm_num at gain
  linarith

noncomputable def cutoff (n : ℝ) := 1-Real.exp (-(Real.log n/n))

def Correct (n : ℝ) (p r : Query V → ℝ) :=
  ∀ q, Legal q → (p q = 0 → (r q)^2 < cutoff n) ∧ (p q ≠ 0 → cutoff n < (r q)^2)

noncomputable def bic (S : Matrix V V ℝ) (n : ℝ) := score S n (Real.log n / 2)

theorem gaussianSigns {n : ℝ} (hn : 0 < n) (s : Ratios S rhat) (f : Faithful g p)
    (ok : Correct n p rhat) : Signs g (bic S n) := by
  unfold bic
  refine ⟨equivalentScore _ s.pos _ _,?_,?_⟩
  · intro a b i j e sep
    have faith := f _ _ _ e.legal
    rw [coeParents] at faith
    have small := (ok _ e.legal).1 (faith.mpr sep)
    unfold cutoff at small
    have order := Real.exp_lt_exp (x := -Real.log n / n)
      (y := Real.log (1-(rhat (i,j,parents a j))^2))
    rw [Real.exp_log (s.interior _ e.legal)] at order
    rw [← neg_div] at small
    have lt := (div_lt_iff₀ hn).mp (order.mp (by linarith))
    linarith [scoreGain s n (Real.log n/2) e]
  intro a b i j e sep
  have faith := f _ _ _ e.legal
  rw [coeParents] at faith
  have big := (ok _ e.legal).2 (mt faith.mp sep)
  unfold cutoff at big
  rw [← neg_div] at big
  have lt := (bicParentThreshold n 1 _ hn one_pos (s.interior _ e.legal)).mpr big
  rw [one_mul,Real.log_one] at lt
  linarith [scoreGain s n (Real.log n/2) e]

end CausalEconometrics.Discovery.GES
