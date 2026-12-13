import ProfileInference.QMLBaseline

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

namespace Four

/-- At a trial slope r+h the lag-adjusted residual changes from e to
e−hYlag. B is the raw second moment matrix of Ylag. The calendar
transformation has unit diagonal, so the log determinant is constant. -/
def criterion (K A B : Gram (Fin 4)) (h : ℝ) :=
  ∑ i, ∑ j, K i j * (pooled i j - h*(lagMoment A i j + lagMoment A j i) + h^2*B i j)

theorem quadratic (K A B : Gram (Fin 4)) (sym : ∀ i j, K i j = K j i) (h : ℝ) :
    criterion K A B h = criterion K A B 0 +
      h * (-2 * ∑ i, ∑ j, K i j * lagMoment A i j) +
      h^2 * ∑ i, ∑ j, K i j * B i j := by
  have eq : ∑ i, ∑ j, K i j * lagMoment A i j = ∑ i, ∑ j, K i j * lagMoment A j i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym j i]
  rw [show -2 * (∑ i, ∑ j, K i j * lagMoment A i j) =
    -(∑ i, ∑ j, K i j * lagMoment A i j) - (∑ i, ∑ j, K i j * lagMoment A j i)
    by rw [eq]; ring]
  simp only [criterion,← sum_neg_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem slope (K A B : Gram (Fin 4)) (sym : ∀ i j, K i j = K j i)
    (hk : ∀ i j, ∑ k, K i k * pooled k j = if i = j then 1 else 0)
    (ha : ∀ t, A t t = 0) :
    HasDerivAt (criterion K A B) (-22737/50525) 0 := by
  have e := fun h => (quadratic K A B sym h).trans (by rw [negativeSlope K A hk ha] :
    _ = criterion K A B 0 + h * (-22737/50525) + h^2 * ∑ i, ∑ j, K i j * B i j)
  rw [funext e]
  simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (-22737/50525)).const_add
    (criterion K A B 0)).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const
    (∑ i, ∑ j, K i j * B i j))

theorem improved (K A B : Gram (Fin 4)) (sym : ∀ i j, K i j = K j i)
    (hk : ∀ i j, ∑ k, K i k * pooled k j = if i = j then 1 else 0)
    (ha : ∀ t, A t t = 0) :
    ∃ h : ℝ, 0 < h ∧ 2/5 + h < 1 ∧ criterion K A B h < criterion K A B 0 := by
  let q := ∑ i, ∑ j, K i j * B i j
  let h := (22737/50525) / (|q|+1)
  have hp : 0 < h := by unfold h; positivity
  have e : h*(|q|+1) = 22737/50525 := div_mul_cancel₀ _ (by positivity)
  refine ⟨h,hp,by nlinarith [abs_nonneg q],?_⟩
  rw [quadratic K A B sym h,negativeSlope K A hk ha]
  have hs : h*q < 22737/50525 := by nlinarith [le_abs_self q]
  change _ + _ + h^2*q < _
  nlinarith [mul_lt_mul_of_pos_left hs hp]

end Four

end
end CausalEconometrics.EventQML
