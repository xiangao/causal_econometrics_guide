import ProfileInference.LotteryShuffle
import ProfileInference.LotteryMonteCarlo

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Synthetic.Assignment
variable {n : ℕ}

def residual (y w : ι → ℝ) (t : ℝ) := fun i => y i - t*w i

theorem difference (y w : ι → ℝ) (t : ℝ) (A : Finset ι) :
    diff (residual y w t) A = diff y A - t * diff w A := by
  simp only [diff,residual,sum_sub_distrib,← mul_sum,sub_div]
  ring

theorem ratio (y w : ι → ℝ) (t : ℝ) (A : Finset ι) (ne : diff w A ≠ 0) :
    diff (residual y w t) A = 0 ↔ t = diff y A / diff w A := by
  rw [difference,sub_eq_zero,eq_div_iff ne,eq_comm]

variable {Y W : draws ι n → ι → ℝ} {u : ι → ℝ} {t : ℝ}

/-- Hold the observed adjusted responses fixed when permuting labels. -/
def test (Y W : draws ι n → ι → ℝ) (t : ℝ) (a : draws ι n) :=
  p (fun b : draws ι n => diff (residual (Y a) (W a) t) b) a

def Sharp (Y W : draws ι n → ι → ℝ) (t : ℝ) (u : ι → ℝ) :=
  ∀ a i, Y a i = u i + t*W a i

theorem fixed (h : Sharp Y W t u) (a : draws ι n) :
    test Y W t a = p (fun b : draws ι n => diff u b) a := by
  have e : residual (Y a) (W a) t = u := by
    ext i
    rw [residual,h,add_sub_cancel_right]
  rw [test,e]

/-- Inversion covers the sharp effect under complete random assignment.
There is no lower bound on the first stage. -/
theorem sharpSize (h : Sharp Y W t u) {α : ℝ} (ha : 0 ≤ α) :
    ((univ.filter fun a => test Y W t a ≤ α).card : ℝ) /
      (Fintype.card ι).choose n ≤ α := by
  have v := size (fun b : draws ι n => diff u b) α ha
  simp only [reject,Fintype.card_coe,total] at v
  simp only [fixed h]
  exact v

theorem sharpMC {B : ℕ} (h : Sharp Y W t u)
    (q : (Option (Fin B) → draws ι n) → ℝ)
    (nonneg : ∀ x, 0 ≤ q x) (mass : ∑ x, q x = 1)
    (exchange : ∀ i j x, q (x ∘ Equiv.swap i j) = q x)
    {α : ℝ} (ha : 0 ≤ α) :
    ∑ x, q x * mark (fun a : draws ι n =>
        diff (residual (Y (x none)) (W (x none)) t) a) α x none ≤ α := by
  have e (a : draws ι n) : residual (Y a) (W a) t = u := by
    ext i
    rw [residual,h,add_sub_cancel_right]
  simp_rw [e]
  exact valid _ _ nonneg mass exchange _ ha

end
end CausalEconometrics.Lottery
