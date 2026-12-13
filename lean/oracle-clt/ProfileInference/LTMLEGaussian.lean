import ProfileInference.LMTPMoment

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

abbrev normal := gaussianReal 0 1
abbrev Covariates := ℝ × ℝ
abbrev covariates := normal.prod normal

def value (a : Bool) : ℝ := if a then 1 else 0
def L (a : Bool) (x : Covariates) := x.1/2 + value a + x.2
def odds (x : ℝ) := -1/2 + 4*x/5
def action (a : Bool) (x : ℝ) := if a then sigmoid (odds x) else 1-sigmoid (odds x)
def joint (a : Bool) (x : Covariates) := action a x.1 * action a (L a x)

theorem pos (a : Bool) (x : ℝ) : 0 < action a x := by
  cases a
  · exact sub_pos.mpr (sigmoid_lt_one _)
  exact sigmoid_pos _

theorem jointPos (a : Bool) (x : Covariates) : 0 < joint a x :=
  mul_pos (pos _ _) (pos _ _)

def c (a : Bool) : ℝ := if a then 1/2 else -1/2
def s (a : Bool) : ℝ := if a then -4/5 else 4/5
def k (a : Bool) := c a + s a * value a

theorem inverse (a : Bool) (x : ℝ) :
    (action a x)⁻¹ = 1+exp (c a + s a*x) := by
  cases a
  · change (1-sigmoid (odds x))⁻¹ = _
    rw [← sigmoid_neg,sigmoid_def,inv_inv,neg_neg]
    simp [odds,c,s]; ring_nf
  simp [action,odds,sigmoid_def,c,s]; ring_nf

def wave (b t u : ℝ) (x : Covariates) := exp (b+t*x.1+u*x.2)
def moment (b t u : ℝ) := exp (b+(t^2+u^2)/2)

theorem waveInt (b t u : ℝ) : Integrable (wave b t u) covariates := by
  unfold wave
  simp_rw [exp_add]
  exact ((integrable_exp_mul_gaussianReal t).const_mul _).mul_prod
    (integrable_exp_mul_gaussianReal u)

theorem waveMean (b t u : ℝ) : ∫ x, wave b t u x ∂covariates = moment b t u := by
  have g (v : ℝ) : (∫ z, exp (v*z) ∂normal) = exp (v^2/2) := by
    simpa [mgf,normal] using mgf_gaussianReal (HasLaw.id (μ := normal)) v
  unfold wave moment
  simp_rw [exp_add]
  rw [integral_prod_mul (fun z => exp b * exp (t*z)) (fun z => exp (u*z)),
    integral_const_mul,g,g,← exp_add,← exp_add,← exp_add]
  congr 1
  ring

theorem expand (a : Bool) (x : Covariates) :
    (joint a x)⁻¹ = 1 + wave (c a) (s a) 0 x + wave (k a) (s a/2) (s a) x +
      wave (c a+k a) (3*s a/2) (s a) x := by
  rw [joint,mul_inv,inverse,inverse,add_mul,one_mul,mul_add,mul_one,← exp_add]
  unfold wave k L
  ring_nf

end
end CausalEconometrics.LTMLE
