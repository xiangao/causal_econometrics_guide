import ProfileInference.CountFamily

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Probability.Distributions.Poisson.Basic

namespace CausalEconometrics.NonlinearDID
noncomputable section
open Finset Real

namespace Shift
open MeasureTheory ProbabilityTheory

def term (x : ℝ) (n : ℕ) := x^n / n.factorial

def weighted (s : ℕ) (x : ℝ) (n : ℕ) :=
  log ((n : ℝ) + 1 + s) * term x n

def series (s : ℕ) (x : ℝ) := ∑' n, weighted s x n

def expected (x : ℝ) := exp (-x) * series 0 x

theorem total (x : ℝ) : HasSum (term x) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem coeff (n : ℕ) {s : ℕ} (hs : s ≤ 1) :
    0 ≤ log ((n : ℝ)+1+s) ∧ log ((n : ℝ)+1+s) ≤ 2^n := by
  have h : (n : ℝ)+1 ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self
  have k : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  exact ⟨log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) s]),
    by linarith [log_le_sub_one_of_pos (x := (n : ℝ)+1+s) (by positivity)]⟩

theorem bounds {x : ℝ} (hx : 0 ≤ x) {s : ℕ} (hs : s ≤ 1) (n : ℕ) :
    0 ≤ weighted s x n ∧ weighted s x n ≤ term (2*x) n := by
  have h := coeff n hs
  unfold weighted term
  rw [mul_pow,← mul_div_assoc]
  exact ⟨by have := h.1; positivity,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.2 (by positivity)) (by positivity)⟩

theorem summable {x : ℝ} (hx : 0 ≤ x) {s : ℕ} (hs : s ≤ 1) :
    Summable (weighted s x) :=
  Summable.of_nonneg_of_le (fun n => (bounds hx hs n).1) (fun n => (bounds hx hs n).2)
    (total _).summable

theorem expectation (r : NNReal) :
    (∫ n : ℕ, log ((n : ℝ)+1) ∂poissonMeasure r) = expected r := by
  have h : Integrable (fun n : ℕ => log ((n : ℝ)+1)) (poissonMeasure r) := by
    apply integrable_poissonMeasure_iff.mpr
    apply ((summable r.coe_nonneg (Nat.zero_le 1)).mul_left (exp (-(r : ℝ)))).congr
    intro n
    have l : 0 ≤ log ((n : ℝ)+1) := log_nonneg (by simp)
    simp only [weighted,term,Nat.cast_zero,add_zero,Real.norm_eq_abs,abs_of_nonneg l]
    ring
  rw [integral_poissonMeasure' h,expected,series,← tsum_mul_left]
  exact tsum_congr fun n => by simp only [weighted,term,smul_eq_mul,Nat.cast_zero,add_zero]; ring

def derivativeTerm : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => weighted 1 x n

theorem differentiates (n : ℕ) (x : ℝ) :
    HasDerivAt (fun z => weighted 0 z n) (derivativeTerm n x) x := by
  cases n with
  | zero => simpa [weighted,term,derivativeTerm] using (hasDerivAt_const x (0 : ℝ))
  | succ n =>
    have h := ((hasDerivAt_pow (n+1) x).div_const ((n+1).factorial : ℝ)).const_mul
      (log (((n+1 : ℕ) : ℝ)+1+ (0 : ℕ)))
    have e : (((n+1 : ℕ) : ℝ) * x^(n+1-1))/((n+1).factorial : ℝ) = term x n := by
      simp only [term,Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
      field_simp
    rw [e] at h
    simpa only [derivativeTerm,weighted,Nat.cast_zero,Nat.cast_one,Nat.cast_add,add_zero,
      Nat.succ_eq_add_one,term] using h

theorem seriesDerivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt (series 0) (series 1 x) x := by
  have u {b : ℝ} (hb : 0 ≤ b) : Summable (fun n => derivativeTerm n b) :=
    (summable_nat_add_iff 1).mp (summable hb (le_refl 1))
  have e (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo 0 (x+1)) :
      ‖derivativeTerm n y‖ ≤ derivativeTerm n (x+1) := by
    cases n with
    | zero => simp [derivativeTerm]
    | succ n =>
      rw [Real.norm_eq_abs,derivativeTerm,derivativeTerm,
        abs_of_nonneg (bounds hy.1.le (le_refl 1) n).1]
      apply mul_le_mul_of_nonneg_left _ (coeff n (le_refl 1)).1
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hy.1.le hy.2.le n) (by positivity)
  have mem : x ∈ Set.Ioo 0 (x+1) := ⟨hx,by linarith⟩
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun n z => weighted 0 z n)
    (g' := derivativeTerm) (u (b := x+1) (by positivity)) isOpen_Ioo isPreconnected_Ioo
    (fun n z _ => differentiates n z) e mem (summable hx.le (Nat.zero_le 1)) mem
  rw [(u hx.le).tsum_eq_zero_add,derivativeTerm,zero_add] at h
  exact h

end Shift

end
end CausalEconometrics.NonlinearDID
