import ProfileInference.MediationDGP

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open Cox
namespace Logistic
variable {Ω J K : Type} [MeasurableSpace Ω] [Fintype J] [Fintype K] {P : Measure Ω}
  {W W₁ W₂ : Ω → ℝ} {X : Ω → J → ℝ} {Z : Ω → K → ℝ}

theorem normalAbs (u : HasLaw W (gaussianReal 0 1) P) (t : ℝ) :
    Integrable (fun x => exp (t*|W x|)) P := by
  have e (r : ℝ) : Integrable (fun x => exp (r*W x)) P := by
    have i := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) r
    rw [← u.map_eq] at i
    exact (integrable_map_measure (by fun_prop) u.aemeasurable).mp i
  apply ((e t).add (e (-t))).mono'
    ((u.aemeasurable.norm.const_mul t).exp.aestronglyMeasurable.congr
      (Eventually.of_forall (fun _ => by simp)))
  filter_upwards with x
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  rcases le_total 0 (W x) with p|p
  · rw [abs_of_nonneg p];exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos p,mul_neg,neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem growth (u : HasLaw W₁ (gaussianReal 0 1) P)
    (v : HasLaw W₂ (gaussianReal 0 1) P) (t : ℝ) :
    Integrable (fun x => exp (t*(2+|W₁ x|+|W₂ x|))) P := by
  have a : AEMeasurable W₁ P := u.aemeasurable
  have b : AEMeasurable W₂ P := v.aemeasurable
  apply (((normalAbs u (2*t)).add (normalAbs v (2*t))).const_mul (exp (2*t))).mono'
    (show AEMeasurable (fun x => exp (t*(2+|W₁ x|+|W₂ x|))) P by
      simpa only [Pi.add_apply,Real.norm_eq_abs] using
        (((a.norm.const_add 2).add b.norm).const_mul t).exp).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),
    show t*(2+|W₁ x|+|W₂ x|) = 2*t + (t*|W₁ x|+t*|W₂ x|) by ring,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rcases le_total (t*|W₁ x|) (t*|W₂ x|) with l|l
  · exact (exp_le_exp.mpr (show _ ≤ 2*t*|W₂ x| by linarith)).trans
      (le_add_of_nonneg_left (exp_pos _).le)
  exact (exp_le_exp.mpr (show _ ≤ 2*t*|W₁ x| by linarith)).trans
    (le_add_of_nonneg_right (exp_pos _).le)

omit [MeasurableSpace Ω] in
theorem major (X : Ω → J → ℝ) (b : J → ℝ) (x : Ω)
    {t L : ℝ} (p : 1+dist b 0 ≤ t) (h : size (X x) ≤ L) :
    envelope X b x ≤ 2*exp (t*L) := by
  have a : 0 ≤ size (X x) := by unfold size;positivity
  have v := (neg_le_abs _).trans (lip (X x) 0 b)
  rw [show lin (X x) 0 = 0 by simp [lin],sub_zero] at v
  have k : -lin (X x) b + size (X x) ≤ t*L := by
    have c := mul_le_mul p h a (by linarith [dist_nonneg (x := b) (y := 0)])
    linarith
  rw [envelope,two_mul]
  exact add_le_add (one_le_exp_iff.mpr (mul_nonneg (by linarith [dist_nonneg (x := b) (y := 0)])
    (a.trans h))) (exp_le_exp.mpr k)

end Logistic

end
end CausalEconometrics.Mediation
