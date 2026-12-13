import ProfileInference.CoxCross

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open scoped Matrix
open Influence
variable {J : Type} [Fintype J] [DecidableEq J]

theorem invert {H : Matrix J J ℝ} (rank : H.det ≠ 0) {A : ℕ → Matrix J J ℝ}
    (h : Tendsto A atTop (𝓝 H)) :
    (∀ᶠ n in atTop, (A n).det ≠ 0) ∧ Tendsto (fun n => (A n)⁻¹) atTop (𝓝 H⁻¹) := by
  have c : ContinuousAt (Inv.inv : Matrix J J ℝ → Matrix J J ℝ) H := by
    apply continuousAt_matrix_inv
    simp only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ rank
  exact ⟨(continuous_id.matrix_det.continuousAt.tendsto.comp h).eventually_ne rank,
    c.tendsto.comp h⟩

omit [DecidableEq J] in
theorem sizeBound (x : J → ℝ) (j : J) : |x j| ≤ size x :=
  single_le_sum (f := fun k => |x k|) (fun _ _ => abs_nonneg _) (mem_univ j)

omit [DecidableEq J] in
theorem denominator (x : J → ℝ) : 0 < 1+size x := by unfold size;positivity

theorem relativeError {H : Matrix J J ℝ} (rank : H.det ≠ 0)
    {A : ℕ → Matrix J J ℝ} (h : Tendsto A atTop (𝓝 H))
    (x y e : ℕ → J → ℝ) (l : Tendsto e atTop (𝓝 0))
    (eq : ∀ n, A n *ᵥ x n = y n - e n) (j : J) :
    Tendsto (fun n => (x n j - (H⁻¹ *ᵥ y n) j)/(1+size (y n))) atTop (𝓝 0) := by
  obtain ⟨a,b⟩ := invert rank h
  let f n k := ((A n)⁻¹ j k - H⁻¹ j k)*y n k - (A n)⁻¹ j k * e n k
  have term (k) : Tendsto (fun n => f n k/(1+size (y n))) atTop (𝓝 0) := by
    have u := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp b j) k
    have v := (u.sub_const (H⁻¹ j k)).abs.add (u.mul (tendsto_pi_nhds.mp l k)).abs
    simp only [Pi.zero_apply,sub_self,mul_zero,abs_zero,add_zero] at v
    apply squeeze_zero_norm' _ v
    filter_upwards with n
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (denominator _),div_le_iff₀ (denominator _)]
    apply (abs_sub _ _).trans
    rw [abs_mul ( _ - _),add_mul]
    have one : 1 ≤ 1+size (y n) := by unfold size; simp [sum_nonneg (s := univ) (fun i _ => abs_nonneg (y n i))]
    exact add_le_add (mul_le_mul_of_nonneg_left ((sizeBound _ k).trans (by linarith)) (abs_nonneg _))
      (le_mul_of_one_le_right (abs_nonneg _) one)
  have t := tendsto_finsetSum univ (fun k _ => term k)
  simp only [sum_const_zero] at t
  apply t.congr'
  filter_upwards [a] with n hn
  have g : x n = (A n)⁻¹ *ᵥ (y n-e n) := by
    rw [← eq,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
      Matrix.one_mulVec]
  rw [g]
  simp only [← sum_div,Matrix.mulVec,dotProduct,Pi.sub_apply,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  unfold f
  ring

end
end CausalEconometrics.Cox
