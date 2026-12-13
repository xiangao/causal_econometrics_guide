import ProfileInference.CoxPredictable

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Sequential
open Complex

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {X : ℕ → Ω → ℝ} {B : Ω → ℝ}

theorem Centered.mean (h : Centered P n X B) {K : ℝ} (p : 0 ≤ K) :
    ∫ ω, account X B K n ω ∂P = 1 := by
  suffices ∀ k ≤ n, (∫ ω, account X B K k ω ∂P) = 1 from this n le_rfl
  intro k
  induction k with
  | zero => simp [account,capital]
  | succ k ih =>
    intro l
    have a := (Nat.le_succ k).trans l
    obtain ⟨H,s,v,z⟩ := h.history k l
    let f (ω) := if B ω ≤ 1 ∧ energy (fun j => X j ω) k ≤ K then
      account X B K k ω * I else 0
    have mf : Measurable[H] f := Measurable.ite (testMeas s v K)
      ((accountMeas s v K).mul_const _) measurable_const
    let original : MeasurableSpace Ω := m
    have m : ∀ᵐ ω ∂P, ‖f ω‖ ≤ Real.exp ((K+1)/2) := by
      filter_upwards [h.accountBound a p] with ω g
      unfold f
      split
      · simpa using g
      rw [norm_zero]; exact (Real.exp_pos _).le
    have e (ω) : f ω * ↑(X k ω) = account X B K (k+1) ω - account X B K k ω := by
      simp only [f,account,capital,prod_range_succ,jump]
      rw [stopped]
      split <;> push_cast <;> ring
    have j := z f mf ⟨_,m⟩
    simp_rw [e] at j
    rw [integral_sub (h.accountInt l p) (h.accountInt a p),ih a] at j
    exact sub_eq_zero.mp j

open Efficiency

theorem balance {x : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {v K : ℝ}
    (h : ∀ n i, i < n → |x n i| ≤ b n)
    (s : Tendsto b atTop (𝓝 0))
    (a : Tendsto (fun n => energy (x n) n) atTop (𝓝 v)) (l : v < K) :
    Tendsto (fun n => wave 1 (∑ i ∈ range n, x n i) -
      capital (stopped (x n) (b n) K) n * scale v) atTop (𝓝 0) := by
  have t := (s.const_mul 4).mul a
  simp only [mul_zero,zero_mul] at t
  have g : Tendsto (fun n => scale (energy (x n) n)) atTop (𝓝 (scale v)) :=
    (show Continuous scale by unfold scale; fun_prop).continuousAt.tendsto.comp a
  have d := ((g.sub_const (scale v)).norm).const_mul (Real.exp (K/2))
  simp only [sub_self,norm_zero,mul_zero] at d
  apply squeeze_zero_norm' _ (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa only [add_zero] using t.add d)
  filter_upwards [s.eventually_le_const zero_lt_one,a.eventually_le_const l] with n u w
  have eq : capital (stopped (x n) (b n) K) n = capital (x n) n :=
    prod_congr rfl fun i hi => congrArg jump (noStop u w i (mem_range.mp hi))
  rw [eq]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (capital (x n) n * scale (energy (x n) n)) _).trans
  apply add_le_add (approx (h n) u)
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right ((bound _ _).trans (Real.exp_le_exp.mpr (by linarith)))
    (norm_nonneg _)

end Sequential

end
end CausalEconometrics.Cox
