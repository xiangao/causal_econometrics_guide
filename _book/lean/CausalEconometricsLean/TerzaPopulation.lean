import CausalEconometricsLean.TerzaBound

open MeasureTheory ProbabilityTheory Filter Set Real
namespace CausalEconometrics.Terza
noncomputable section

theorem regret (y z : ℝ) (hy : 0 < y) :
    0 ≤ exp z - y*z - y*(1-log y) ∧
    (exp z - y*z - y*(1-log y) = 0 ↔ z = log y) := by
  by_cases h : z = log y
  · subst z
    rw [exp_log hy]
    exact ⟨by linarith,iff_of_true (by ring) rfl⟩
  have p := mul_lt_mul_of_pos_left (add_one_lt_exp (sub_ne_zero.mpr h)) hy
  rw [exp_sub,exp_log hy,mul_div_cancel₀ _ hy.ne'] at p
  exact ⟨by linarith,iff_of_false (by linarith) h⟩

variable {I : Type} [Fintype I] (d : I → Bool) (x y : I → ℝ)

/-- Evaluate the expected count loss at fixed design by substituting
the conditional means for y. Equality requires each log mean to match. -/
theorem optimum {a : I → ℝ} {r : ℝ}
    (fit : ∀ i, y i = exp (a i + offset (d i) (x i) r)) (b : I → ℝ) (s : ℝ) :
    loss d x y a r ≤ loss d x y b s ∧
    (loss d x y a r = loss d x y b s ↔ a + adjust d x r = b + adjust d x s) := by
  have e (i : I) : exp (a i + offset (d i) (x i) r) - y i*(a i + offset (d i) (x i) r) =
      y i*(1-log (y i)) := by rw [fit,log_exp]; ring
  have p (i : I) := regret (y i) (b i + offset (d i) (x i) s) (by rw [fit]; positivity)
  unfold loss
  simp_rw [e]
  rw [← sub_nonneg,eq_comm,← sub_eq_zero,← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_nonneg (fun i _ => (p i).1),by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (p i).1),funext_iff]
    apply forall_congr'
    intro i
    simp only [Finset.mem_univ,true_implies]
    rw [(p i).2,fit,log_exp,eq_comm]
    rfl⟩

theorem unique {a b w : I → ℝ} {r s l u : ℝ} (U : Submodule ℝ (I → ℝ))
    (ha : a ∈ U) (hb : b ∈ U) (ann : ∀ z ∈ U, ∑ i, w i * z i = 0)
    (pos : ∀ t ∈ Icc l u, 0 < rate d x w t)
    (hr : r ∈ Icc l u) (hs : s ∈ Icc l u)
    (fit : ∀ i, y i = exp (a i + offset (d i) (x i) r))
    (eq : loss d x y a r = loss d x y b s) : r = s ∧ a = b := by
  have same := (optimum d x y fit b s).2.mp eq
  have rs := separates d x w U ann pos hr hs
    ((distinguish d x U r s).mp ⟨a,ha,b,hb,same⟩)
  rw [rs] at same
  exact ⟨rs,add_right_cancel same⟩

end
end CausalEconometrics.Terza
