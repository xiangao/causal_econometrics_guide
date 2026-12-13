import CausalEconometricsLean.TerzaWeights

open MeasureTheory ProbabilityTheory Filter Set Real
namespace CausalEconometrics.Terza
noncomputable section

open PoissonIV

theorem residualBound (d : Bool) (x y : ℝ) :
    |residual d x - residual d y| ≤ |x-y| := by
  have e (a b : ℝ) (h : b < a) : residual d b - residual d a ≤ a-b := by
    have t := (envelope d 0 a b).1
    have q := (envelope d 0 b a).1
    have p : 0 ≤ slope d 0 a - slope d 0 b := by
      apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
      nlinarith
    simp only [slope,zero_add] at p
    linarith
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_of_pos (sub_pos.mpr (ordered d h)),abs_sub_comm x,abs_of_pos (sub_pos.mpr h)]
    exact e _ _ h
  · simp [h]
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (ordered d h)),abs_of_pos (sub_pos.mpr h)]
    exact e _ _ h

theorem indexDerivative (d : Bool) (r x : ℝ) :
    HasDerivAt (fun t => offset d t r) (residual d (x+r)-residual d x) x := by
  have k := (logProb d (x+r)).comp x ((hasDerivAt_id x).add_const r)
  have z := (k.const_add (r^2/2)).sub (logProb d x)
  rw [show (fun t => offset d t r) = (fun t => r^2/2+log (prob d (t+r))-log (prob d t))
    from funext (fun t => index d t r)]
  simpa [Function.comp_def] using z

/-- This bound compares exact offsets evaluated at two first-stage indices. -/
theorem sensitivity (d : Bool) (r x y : ℝ) :
    |offset d x r - offset d y r| ≤ |r| * |x-y| := by
  have f (a b : ℝ) (h : a < b) : |offset d b r - offset d a r| ≤ |r| * |b-a| := by
    have c := continuous_iff_continuousAt.mpr fun t => (indexDerivative d r t).continuousAt
    obtain ⟨t,_,e⟩ := exists_hasDerivAt_eq_slope _ _ h c.continuousOn
      (fun t _ => indexDerivative d r t)
    have m := residualBound d (t+r) t
    rw [e,abs_div,add_sub_cancel_left] at m
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h.ne'))).mp m
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_sub_comm x]
    exact f _ _ h
  · simp [h]
  · exact f _ _ h

theorem combined (d : Bool) (r x y : ℝ) :
    |offset d x r - r*residual d y| ≤ r^2/2 + |r| * |x-y| := by
  have e := envelope d y r 0
  simp only [normalize,sub_zero,slope,add_zero,zero_add] at e
  rw [mul_comm r (residual d y)]
  exact (abs_sub_le _ (offset d y r) _).trans (by
    rw [abs_of_nonneg e.1,add_comm (r^2/2)]
    exact add_le_add (sensitivity d r x y) e.2)

end
end CausalEconometrics.Terza
