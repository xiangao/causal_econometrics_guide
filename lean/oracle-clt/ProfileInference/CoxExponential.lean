import ProfileInference.CoxAgreement

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {f g : (J → ℝ) → ℝ}

namespace Regular
variable (h : D.Regular P τ)
include h

theorem exponential (b : J → ℝ) (k : ℝ) :
    Integrable (fun a => exp (lin (D.x a) b + k*size (D.x a))) P := by
  classical
  let t (s : J → Bool) (j : J) := b j + if s j then k else -k
  have q := integrable_finsetSum univ fun s _ => h.mgf (t s)
  apply q.mono' (((h.linMeas b).add (h.sizeMeas.const_mul k)).exp.aestronglyMeasurable)
  filter_upwards with a
  let s (j : J) := decide (0 ≤ D.x a j)
  have e : lin (D.x a) b + k*size (D.x a) = lin (D.x a) (t s) := by
    unfold lin size
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases p : 0 ≤ D.x a j
    · simp [s,t,p,abs_of_nonneg p];ring
    simp [s,t,p,abs_of_neg (lt_of_not_ge p)];ring
  change ‖exp (lin (D.x a) b + k * size (D.x a))‖ ≤ ∑ i, D.mass (t i) a
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),e]
  exact single_le_sum (f := fun i => D.mass (t i) a) (fun _ _ => (exp_pos _).le) (mem_univ s)

theorem mark (b : J → ℝ) (m : Measurable f) (q : ∀ x, |f x| ≤ exp (2*size x)) :
    D.Mark P b f := by
  have mf : Measurable (f ∘ D.x) := m.comp (Measurable.of_eval h.mx)
  have ma : Measurable (fun a => |f (D.x a)|) := by simpa [Function.comp] using mf.norm
  refine ⟨m,(h.exponential 0 2).mono' mf.aestronglyMeasurable ?_,
    (h.exponential b 2).mono' ((h.massMeas b).mul mf).aestronglyMeasurable ?_,
    (h.exponential b 4).mono'
      ((((h.linMeas b).add h.sizeMeas).exp.mul h.sizeMeas).mul ma).aestronglyMeasurable ?_⟩
  · filter_upwards with a
    simpa [lin,Function.comp] using q (D.x a)
  · filter_upwards with a
    simp only [tiltMark,Real.norm_eq_abs,abs_mul,mass,
      abs_of_pos (exp_pos _),exp_add]
    exact mul_le_mul_of_nonneg_left (q _) (exp_pos _).le
  filter_upwards with a
  have p : 0 ≤ size (D.x a) := by unfold size; positivity
  simp only [envelope,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg p,abs_abs]
  have l : size (D.x a) ≤ exp (size (D.x a)) := by linarith [add_one_le_exp (size (D.x a))]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left l
    (exp_pos (lin (D.x a) b+size (D.x a))).le) (q (D.x a)) (abs_nonneg _) (by positivity))
  rw [← exp_add,← exp_add]
  exact le_of_eq (by congr 1;ring)

theorem moments (b : J → ℝ) : D.Moments P b := by
  have bound (x : J → ℝ) (j : J) : |x j| ≤ exp (size x) :=
    (sizeBound x j).trans (by linarith [add_one_le_exp (size x)])
  constructor
  · apply h.mark _ measurable_const
    intro x
    simp [size,one_le_exp_iff]
    positivity
  · intro j
    apply h.mark _ (measurable_pi_apply j)
    intro x
    exact (bound x j).trans (exp_le_exp.mpr (by linarith [sizeBound x j,abs_nonneg (x j)]))
  intro j k
  apply h.mark _ ((measurable_pi_apply j).mul (measurable_pi_apply k))
  intro x
  rw [Pi.mul_apply,abs_mul,two_mul,exp_add]
  exact mul_le_mul (bound x j) (bound x k) (abs_nonneg _) (exp_pos _).le

end Regular
end Design

end
end CausalEconometrics.Cox
