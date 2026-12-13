import ProfileInference.Descent
import ProfileInference.Existence

namespace CausalEconometrics.Regression.LogisticSteps
open ProfileInference Descent
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def cost (z : I → J → ℝ) (a q : I → ℝ) (b : J → ℝ) :=
  ∑ i, q i * logLoss (a i) (predictor z b i)

def curvature (z : I → J → ℝ) (q : I → ℝ) :=
  ∑ j, ∑ i, q i * (z i j)^2

variable {a q : I → ℝ} {ε : ℝ} (z : I → J → ℝ)

theorem curvatureNN (nn : ∀ i, 0 ≤ q i) : 0 ≤ curvature z q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (nn i) (sq_nonneg _)

variable [LinearOrder J]

def update (b : J → ℝ) (j : J) (h : ℝ) (k : J) :=
  b k + if k = j then h else 0

theorem upper (a : I → ℝ) (nn : ∀ i, 0 ≤ q i) (b : J → ℝ) (j : J) (h : ℝ) :
    cost z a q (update b j h) ≤
      cost z a q b + h * score z a (q,b) j + h^2 * curvature z q := by
  have le : ∑ i, q i * (z i j)^2 ≤ curvature z q :=
    Finset.single_le_sum (f := fun k => ∑ i, q i * (z i k)^2)
      (fun _ _ => Finset.sum_nonneg fun i _ => mul_nonneg (nn i) (sq_nonneg _))
      (Finset.mem_univ j)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left le (sq_nonneg h)))
  simp only [cost,score,columns,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have eq : predictor z (update b j h) i = predictor z b i + h * z i j := by
    simp [predictor,update,add_mul,Finset.sum_add_distrib,ite_mul]
  rw [eq,prob]
  apply (mul_le_mul_of_nonneg_left (logLossStep (a i) (predictor z b i) (h*z i j))
    (nn i)).trans_eq
  ring

def violations (z : I → J → ℝ) (a q : I → ℝ) (ε : ℝ) (b : J → ℝ) :=
  Finset.univ.filter fun j => ε < |score z a (q,b) j|

/-- Move against the first score outside the permitted interval. -/
def next (z : I → J → ℝ) (a q : I → ℝ) (ε : ℝ) (b : J → ℝ) :=
  let s := violations z a q ε b
  let t := step ε (curvature z q)
  if h : s.Nonempty then
    let j := s.min' h
    update b j (if 0 < score z a (q,b) j then -t else t)
  else b

theorem improve (a : I → ℝ) (nn : ∀ i, 0 ≤ q i) (pos : 0 < ε) (b : J → ℝ)
    (bad : (violations z a q ε b).Nonempty) :
    cost z a q (next z a q ε b) ≤ cost z a q b - dropSize ε (curvature z q) := by
  let s := violations z a q ε b
  let j := s.min' bad
  have large : ε < |score z a (q,b) j| := (Finset.mem_filter.mp (s.min'_mem bad)).2
  have tp := stepPos pos (curvatureNN z nn)
  apply decrease pos (curvatureNN z nn)
  simp only [next,dite_eq_left bad]
  by_cases gt : 0 < score z a (q,b) j
  · rw [abs_of_pos gt] at large
    rw [ite_eq_left gt]
    apply (upper z a nn b j _).trans
    rw [neg_sq,neg_mul]
    linarith [mul_lt_mul_of_pos_left large tp]
  · rw [abs_of_nonpos (le_of_not_gt gt)] at large
    rw [ite_eq_right gt]
    apply (upper z a nn b j _).trans
    linarith [mul_lt_mul_of_pos_left large tp]

def fit (z : I → J → ℝ) (a q : I → ℝ) (ε : ℝ) :=
  run (fun b => ¬(violations z a q ε b).Nonempty) (next z a q ε)
    (budget (cost z a q 0) (dropSize ε (curvature z q))) 0

/-- Arbitrary nonnegative frequencies, including empty arms, rank
deficiency and completely separated data. -/
theorem accurate (binary : ∀ i, a i = 0 ∨ a i = 1)
    (nn : ∀ i, 0 ≤ q i) (pos : 0 < ε) :
    ‖score z a (q,fit z a q ε)‖ ≤ ε := by
  have done : ¬(violations z a q ε (fit z a q ε)).Nonempty := by
    apply (finite (inv := fun _ => True) (pass := fun b => ¬(violations z a q ε b).Nonempty)
      (next := next z a q ε) (dropPos pos (curvatureNN z nn)) (cost z a q)
      (fun b _ => Finset.sum_nonneg fun i _ =>
        mul_nonneg (nn i) (logLossNonneg (binary i) _))
      (fun b _ bad => ⟨trivial,improve z a nn pos b (not_not.mp bad)⟩)
      (x := 0) trivial).2
  apply (pi_norm_le_iff_of_nonneg pos.le).mpr
  intro j
  rw [Real.norm_eq_abs]
  exact le_of_not_gt fun hj => done ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩

end
end CausalEconometrics.Regression.LogisticSteps
