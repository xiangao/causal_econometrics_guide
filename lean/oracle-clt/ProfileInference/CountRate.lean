import ProfileInference.CountLogShift

namespace CausalEconometrics.NonlinearDID
noncomputable section
open Finset Real

namespace Shift

def rate (x : ℝ) := exp (-x) * (series 1 x - series 0 x)

theorem expectedDerivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt expected (rate x) x := by
  have h := (hasDerivAt_id' x).neg.exp.fun_mul (seriesDerivative hx)
  convert h using 1
  · rfl
  simp only [rate,Pi.neg_apply]
  ring

theorem addCount {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < weighted 1 x n - weighted 0 x n ∧
    x * (weighted 1 x n - weighted 0 x n) ≤ term x (n+1) := by
  let m := (n : ℝ)+1
  have hp : 0 < m := by unfold m; positivity
  have pos : 0 < term x n := by unfold term; positivity
  have e : weighted 1 x n - weighted 0 x n =
      log ((m+1)/m) * term x n := by
    rw [log_div (by positivity) hp.ne',sub_mul]
    simp [m,weighted]
  rw [e]
  refine ⟨mul_pos (log_pos ((one_lt_div hp).mpr (by linarith))) pos,?_⟩
  have k : log ((m+1)/m) ≤ 1/m := by
    apply (log_le_sub_one_of_pos (by positivity)).trans
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k pos.le) hx.le).trans
  apply le_of_eq
  simp only [m,term,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

theorem rateBounds {x : ℝ} (hx : 0 < x) :
    0 < rate x ∧ x * rate x ≤ 1 - exp (-x) := by
  have h := (summable hx.le (le_refl 1)).sub (summable hx.le (Nat.zero_le 1))
  let f := fun n => weighted 1 x n - weighted 0 x n
  have e : rate x = exp (-x) * ∑' n, f n := by
    rw [rate,series,series,← (summable hx.le (le_refl 1)).tsum_sub
      (summable hx.le (Nat.zero_le 1))]
  have k : 0 < ∑' n, f n :=
    h.tsum_pos (fun n => (addCount hx n).1.le) 0 (addCount hx 0).1
  rw [e]
  refine ⟨mul_pos (exp_pos _) k,?_⟩
  have up := (h.mul_left x).tsum_le_tsum (fun n => (addCount hx n).2)
    ((summable_nat_add_iff 1).mpr (total x).summable)
  have s := (total x).summable.tsum_eq_zero_add
  rw [(total x).tsum_eq,show term x 0 = 1 by simp [term]] at s
  rw [tsum_mul_left] at up
  rw [mul_left_comm]
  calc
    _ ≤ exp (-x) * (exp x - 1) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact up.trans (by linarith)
    _ = _ := by rw [mul_sub,← exp_add,neg_add_cancel,exp_zero,mul_one]

theorem attenuation {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < expected b - expected a ∧ expected b - expected a < log b - log a := by
  have pos (x : ℝ) (h : x ∈ Set.Icc a b) := ha.trans_le h.1
  have e (x : ℝ) (h : x ∈ Set.Icc a b) := expectedDerivative (pos x h)
  have c : ContinuousOn expected (Set.Icc a b) :=
    fun x h => (e x h).continuousAt.continuousWithinAt
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope expected rate hab c
    (fun x h => e x (Set.Ioo_subset_Icc_self h))
  have diff (x : ℝ) (h : x ∈ Set.Icc a b) :
      HasDerivAt (fun z => log z - expected z) (x⁻¹ - rate x) x :=
    (Real.hasDerivAt_log (pos x h).ne').fun_sub (e x h)
  obtain ⟨v,hv,ev⟩ := exists_hasDerivAt_eq_slope (fun z => log z - expected z)
    (fun z => z⁻¹ - rate z) hab
    (fun x h => (diff x h).continuousAt.continuousWithinAt)
    (fun x h => diff x (Set.Ioo_subset_Icc_self h))
  have vp := ha.trans hv.1
  have l : 0 < v⁻¹ - rate v := by
    rw [sub_pos,← one_div,lt_div_iff₀ vp,mul_comm]
    linarith [(rateBounds vp).2,exp_pos (-v)]
  rw [ev] at l
  have k := (rateBounds (ha.trans hu.1)).1
  rw [eq] at k
  rw [lt_div_iff₀ (sub_pos.mpr hab),zero_mul] at l k
  exact ⟨k,by linarith⟩

/-- A positive Poisson log-rate change strictly exceeds the
change in the expectation of log(1 + count). -/
theorem positiveShift {x δ : ℝ} (hx : 0 < x) (hd : 0 < δ) :
    0 < expected (x*exp δ) - expected x ∧ expected (x*exp δ) - expected x < δ := by
  have h := attenuation hx (lt_mul_of_one_lt_right hx (one_lt_exp_iff.mpr hd))
  rwa [log_mul hx.ne' (exp_pos _).ne',log_exp,add_sub_cancel_left] at h

end Shift

end
end CausalEconometrics.NonlinearDID
