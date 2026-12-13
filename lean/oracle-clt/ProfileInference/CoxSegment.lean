import ProfileInference.CoxScore

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence
namespace Design
variable {J Z : Type} [Fintype J] (D : Design Z J) (z : ℕ → Z)
  {r : ℕ → ℝ} {n i : ℕ}

theorem homogeneous (r : ℕ → ℝ) (n : ℕ) (b d : J → ℝ) (t : ℝ) :
    D.gradient z r n b (t • d) = t*D.gradient z r n b d := by
  have e (x : J → ℝ) : lin x (t • d) = t*lin x d := by
    simpa [lin] using linear x 0 d t
  have g (i : ℕ) : D.slope z r n i b (t • d) = t*D.slope z r n i b d := by
    unfold slope
    split
    · simp_rw [e]
      rw [mul_sub,center,center,← mul_div_assoc]
      unfold moment total
      rw [mul_sum]
      congr 2
      exact sum_congr rfl (fun _ _ => by ring)
    simp
  simp only [gradient,scoreMean,g,← mul_sum,mul_div_assoc]

theorem interpolate (h : Valid r n) (b c : J → ℝ) {s : ℝ} (p : 0 ≤ s) (q : s ≤ 1) :
    (1-s)*D.objective z r n b + s*D.objective z r n c ≤
      D.objective z r n (b+s • (c-b)) := by
  let u := b+s • (c-b)
  have a := D.upper z h u b
  have k := D.upper z h u c
  have x : b-u = (-s) • (c-b) := by simp [u]
  have y : c-u = (1-s) • (c-b) := by rw [sub_smul,one_smul]; unfold u; abel
  rw [x,homogeneous] at a
  rw [y,homogeneous] at k
  change _ ≤ D.objective z r n u
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr q),mul_le_mul_of_nonneg_left k p]

/-- An approximate score root cannot be outside a sphere on which
the objective has dropped by more than the score tolerance times radius. -/
theorem exclude (h : Valid r n) (b c : J → ℝ) {ε η : ℝ} (p : 0 < ε)
    (drop : ∀ u ∈ Metric.sphere b ε, D.objective z r n u < D.objective z r n b - η*ε)
    (fit : D.gradient z r n c (b-c) ≤ η*dist c b) : dist c b < ε := by
  by_contra! l
  have a := p.trans_le l
  let s := ε / dist c b
  have q : 0 ≤ s := (div_pos p a).le
  have eq : s * dist c b = ε := div_mul_cancel₀ _ a.ne'
  have m : b+s • (c-b) ∈ Metric.sphere b ε := by
    rw [Metric.mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg q,
      ← dist_eq_norm,eq]
  have f := mul_le_mul_of_nonneg_left ((D.upper z h c b).trans fit) q
  linarith [D.interpolate z h b c q ((div_le_one a).mpr l),drop _ m,congrArg (η * ·) eq]

end Design

end
end CausalEconometrics.Cox
