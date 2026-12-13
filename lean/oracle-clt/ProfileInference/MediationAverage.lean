import ProfileInference.MediationLink

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open scoped NNReal
namespace Binary

variable {v : ℝ≥0}

theorem closer (p : v ≠ 0) {x : ℝ} (a : x < 3/4) :
    gaussianPDFReal 0 v (3/2-x) < gaussianPDFReal 0 v x := by
  have h : 0 < (v:ℝ) := by positivity
  simp only [gaussianPDFReal,sub_zero]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [exp_lt_exp]
  exact div_lt_div_of_pos_right (by nlinarith) (by positivity)

theorem contrastInt (v : ℝ≥0) (a : ℝ) :
    Integrable (fun x => gaussianPDFReal 0 v x * rd (x-a)) := by
  have c : Continuous (fun x => rd (x-a)) := by unfold rd;fun_prop
  apply (integrable_gaussianPDFReal 0 v).mono'
    ((stronglyMeasurable_gaussianPDFReal _ _).mul c.stronglyMeasurable).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  apply mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _)
  rw [rd,abs_le]
  constructor <;> linarith [sigmoid_nonneg (x-a),sigmoid_le_one (x-a),
    sigmoid_nonneg (x-a-1),sigmoid_le_one (x-a-1)]

theorem population (p : v ≠ 0) :
    (∫ x, rd (x-1/2) ∂gaussianReal 0 v) < ∫ x, rd x ∂gaussianReal 0 v := by
  let r := gaussianPDFReal 0 v
  let f (x : ℝ) := r x * gap x
  let g (x : ℝ) := f x + f (3/2-x)
  have a : Integrable (fun x => r x * rd x) := by simpa [r] using contrastInt v 0
  have c := contrastInt v (1/2)
  have i : Integrable f := by
    convert a.sub c using 1;funext x;simp [f,r,gap,mul_sub]
  have e (x) : g x = (r x-r (3/2-x))*gap x := by
    unfold g f
    rw [reflected]
    ring
  have h (x : ℝ) (hx : x < 3/4) : 0 < g x := by
    rw [e]
    exact mul_pos (sub_pos.mpr (closer p hx)) (below hx)
  have w : 0 ≤ g := by
    intro x
    rcases lt_trichotomy x (3/4) with l|l|l
    · exact (h x l).le
    · rw [Pi.zero_apply,e,l,show (3:ℝ)/2-3/4=3/4 by norm_num,sub_self,zero_mul]
    have t : g x = g (3/2-x) := by
      unfold g;rw [show 3/2-(3/2-x)=x by ring,add_comm]
    rw [t];exact (h _ (by linarith)).le
  have ct : Continuous g := by
    unfold g f r gap rd gaussianPDFReal
    fun_prop
  have u := integral_pos_of_integrable_nonneg_ne_zero ct (i.add (i.comp_sub_left (3/2))) w
    (h 0 (by norm_num)).ne'
  unfold g at u
  rw [integral_add i (i.comp_sub_left (3/2)),integral_sub_left_eq_self] at u
  have s : 0 < ∫ x, f x := by linarith
  unfold f gap at s
  simp only [mul_sub] at s
  rw [integral_sub a c] at s
  rw [integral_gaussianReal_eq_integral_smul p,integral_gaussianReal_eq_integral_smul p]
  exact sub_pos.mp s

end Binary

end
end CausalEconometrics.Mediation
