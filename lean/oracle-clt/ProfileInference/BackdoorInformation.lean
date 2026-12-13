import ProfileInference.BackdoorCoverage

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap CausalEconometrics.FrontDoor
open scoped Topology
namespace CausalEconometrics.Backdoor
noncomputable section

open Real CausalEconometrics.ProfileInference

def margin (x : ℝ) := sigmoid (-(1+2*|x|))

theorem interior {x y : ℝ} (h : |y| ≤ 1+2*|x|) :
    sigmoid y ∈ Set.Icc (margin x) (1-margin x) := by
  unfold margin
  constructor
  · exact sigmoid_strictMono.monotone (abs_le.mp h).1
  · rw [← sigmoid_neg,neg_neg]
    exact sigmoid_strictMono.monotone (abs_le.mp h).2

/-- Control a large logit displacement by the part of its path inside
the unit coefficient ball. No bound on the fitted index is needed. -/
theorem logitLower {D x w : ℝ} (nn : 0 ≤ D) (b : |w| ≤ D * (1+|x|)) :
    margin x ^ 2 * w ^ 2 ≤ (1+D) * (w * (sigmoid (x+w) - sigmoid x)) := by
  let t := w/(1+D)
  have p : 0 < 1+D := by linarith
  have a : |t| ≤ 1+|x| := by
    rw [show t = w/(1+D) from rfl,abs_div,abs_of_pos p]
    exact (div_le_iff₀ p).mpr (by nlinarith [abs_nonneg x])
  have u : |x| ≤ 1+2*|x| := by linarith [abs_nonneg x]
  have v : |x+t| ≤ 1+2*|x| := by linarith [abs_add_le x t]
  have z := (logisticSlope (sigmoid_pos _) (interior u) (interior v)).1
  rw [add_sub_cancel_left] at z
  have step : w * (sigmoid (x+t) - sigmoid x) ≤ w * (sigmoid (x+w) - sigmoid x) := by
    rcases le_total 0 w with hi | lo
    · have e : t ≤ w := (div_le_iff₀ p).mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_left (sub_le_sub
        (sigmoid_strictMono.monotone (add_le_add_right e x)) le_rfl) hi
    · have e : w ≤ t := (le_div_iff₀ p).mpr (by nlinarith)
      exact mul_le_mul_of_nonpos_left (sub_le_sub
        (sigmoid_strictMono.monotone (add_le_add_right e x)) le_rfl) lo
  apply le_trans _ (mul_le_mul_of_nonneg_left step p.le)
  have eq : w = t * (1+D) := (div_mul_cancel₀ w p.ne').symm
  rw [eq,margin]
  convert mul_le_mul_of_nonneg_right z (sq_nonneg (1+D)) using 1 <;> ring

def shift (d : Coef) (s : Obs) := d 0 + d 1 * s.2.1
def information (d : Coef) (s : Obs) :=
  margin s.2.1 ^ 2 * shift d s ^ 2 + meanShift d s ^ 2

def equations (d : Coef) (j : Fin 5) (s : Obs) :=
  let a := sigmoid (s.2.1 + shift d s) - arm s
  let b := meanShift d s - err s
  ![a,a*s.2.1,b,b*arm s,b*s.2.1] j

theorem rowLower (d : Coef) (s : Obs) :
    information d s ≤ (1+‖d‖) * ∑ j, d j * (equations d j s - equations 0 j s) := by
  have b : |shift d s| ≤ ‖d‖ * (1+|s.2.1|) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,mul_add,mul_one]
    exact add_le_add (norm_le_pi_norm d 0)
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm d 1) (abs_nonneg _))
  have eq : ∑ j, d j * (equations d j s - equations 0 j s) =
      shift d s * (sigmoid (s.2.1 + shift d s) - sigmoid s.2.1) + meanShift d s^2 := by
    norm_num [equations,Fin.sum_univ_succ,shift,meanShift]
    ring
  rw [eq,mul_add,information]
  exact add_le_add (logitLower (norm_nonneg d) b)
    (le_mul_of_one_le_left (sq_nonneg _) (by simp))

def eqMean (x : ℕ → Obs) (n : ℕ) (d : Coef) (j : Fin 5) :=
  avg (fun k => equations d j (x k)) n

def loss (x : ℕ → Obs) (n : ℕ) (d : Coef) :=
  ∑ j, |eqMean x n d j|

def Design (x : ℕ → Obs) (n : ℕ) (κ : ℝ) :=
  ∀ d, κ * ‖d‖^2 ≤ avg (fun k => information d (x k)) n

theorem scoreBound {x : ℕ → Obs} {n : ℕ} {κ : ℝ} (g : Design x n κ) (d : Coef) :
    κ * ‖d‖ ≤ (1+‖d‖) * (loss x n d + loss x n 0) := by
  have b := Finset.sum_le_sum (s := Finset.range n) (fun k _ => rowLower d (x k))
  rw [← Finset.mul_sum,Finset.sum_comm] at b
  have t : κ * ‖d‖^2 ≤ (1+‖d‖) * ∑ j, d j * (eqMean x n d j - eqMean x n 0 j) := by
    apply (g d).trans
    simp only [eqMean,avg,← sub_div,← Finset.sum_sub_distrib,← mul_div_assoc,
      ← Finset.sum_div,← Finset.mul_sum] at b ⊢
    exact div_le_div_of_nonneg_right b (by positivity)
  have q : ∑ j, d j * (eqMean x n d j - eqMean x n 0 j) ≤
      ‖d‖ * (loss x n d + loss x n 0) := by
    rw [loss,loss,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm d j) (abs_sub _ _) (abs_nonneg _) (norm_nonneg _)
  rcases eq_or_ne d 0 with e | ne
  · simp [e,loss,Finset.sum_nonneg]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ne)
  convert t.trans (mul_le_mul_of_nonneg_left q (by positivity)) using 1 <;> ring

end
end CausalEconometrics.Backdoor
