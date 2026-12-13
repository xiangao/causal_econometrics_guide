import ProfileInference.LotterySharp

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def centered (A : Finset ι) (i : ι) :=
  binary A i - (A.card : ℝ)/Fintype.card ι

def scale (A : Finset ι) := (A.card : ℝ) * Aᶜ.card / Fintype.card ι

theorem centerInside (A : Finset ι) (h : 0 < A.card) (i : ι) (hi : i ∈ A) :
    centered A i = scale A / A.card := by
  have n : 0 < Fintype.card ι := lt_of_lt_of_le h (card_le_univ A)
  rw [centered,binary,ite_eq_left hi,scale,card_compl,Nat.cast_sub (card_le_univ A)]
  field_simp

theorem centerOutside (A : Finset ι) (h : 0 < Aᶜ.card) (i : ι) (hi : i ∈ Aᶜ) :
    centered A i = -(scale A / Aᶜ.card) := by
  have n : 0 < Fintype.card ι := lt_of_lt_of_le h (card_le_univ Aᶜ)
  rw [centered,binary,ite_eq_right (mem_compl.mp hi),scale]
  field_simp
  ring

variable {A : Finset ι} (hr : 0 < A.card) (hl : 0 < Aᶜ.card)
include hr hl

theorem moment (w : ι → ℝ) :
    ∑ i, centered A i * w i = scale A * diff w A := by
  rw [← sum_add_sum_compl A,diff,mul_sub,show scale A * ((∑ i ∈ A, w i) / A.card) = (scale A / A.card) * ∑ i ∈ A, w i by ring,
    show scale A * ((∑ i ∈ Aᶜ, w i) / Aᶜ.card) = (scale A / Aᶜ.card) * ∑ i ∈ Aᶜ, w i by ring,
    sub_eq_add_neg,← neg_mul, mul_sum, mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i h => by rw [centerInside A hr i h])
    (sum_congr rfl fun i h => by rw [centerOutside A hl i h])

/-- The common HC1 multiplier N/(N-2) can be applied to either expression.
At the IV solution, u is the outcome less the fitted intercept and slope. -/
theorem sandwich (w u : ι → ℝ) :
    (∑ i, (centered A i * u i)^2) / (∑ i, centered A i * w i)^2 =
    ((∑ i ∈ A, u i^2) / (A.card : ℝ)^2 +
      (∑ i ∈ Aᶜ, u i^2) / (Aᶜ.card : ℝ)^2) / (diff w A)^2 := by
  have n : 0 < Fintype.card ι := lt_of_lt_of_le hr (card_le_univ A)
  have g : 0 < scale A := by unfold scale; positivity
  rw [moment hr hl,mul_pow,← mul_div_mul_left _ ((diff w A)^2) (pow_ne_zero 2 g.ne')]
  congr 1
  rw [← sum_add_sum_compl A,mul_add,sum_div,sum_div,mul_sum,mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i h => ?_) (sum_congr rfl fun i h => ?_)
  · rw [centerInside A hr i h,mul_pow,div_pow]; ring
  · rw [centerOutside A hl i h,mul_pow,neg_sq,div_pow]; ring

end
end CausalEconometrics.Lottery
