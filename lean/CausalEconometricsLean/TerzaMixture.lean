import CausalEconometricsLean.TerzaLaw

open MeasureTheory ProbabilityTheory Filter Set Real
namespace CausalEconometrics.Terza
noncomputable section

/-- An independent two-point omitted error has a unit exponential
moment although it is neither constant nor normal. -/
def extra (b : Bool) := if b then log (3/2) else log (1/2)

theorem atoms : extra false ≠ extra true ∧
    (exp (extra false)+exp (extra true))/2 = 1 ∧
    (exp (2*extra false)+exp (2*extra true))/2 = 5/4 := by
  have a : exp (extra false) = 1/2 := exp_log (by norm_num)
  have b : exp (extra true) = 3/2 := exp_log (by norm_num)
  rw [two_mul,two_mul,exp_add,exp_add,a,b]
  refine ⟨fun e => ?_,by norm_num,by norm_num⟩
  rw [e,b] at a
  norm_num at a

def intensity (a r v : ℝ) (b : Bool) := exp (a + r*v + extra b)

theorem average (a r v : ℝ) :
    (intensity a r v false + intensity a r v true)/2 = exp (a+r*v) := by
  rw [intensity,intensity,exp_add (a+r*v),exp_add (a+r*v),← mul_add,mul_div_assoc,
    atoms.2.1,mul_one]

theorem nonGaussian (d : Bool) (x r a : ℝ) :
    (∫ v in arm d x, ((intensity a r v false + intensity a r v true)/2) *
      gaussianPDFReal 0 1 v) / prob d x = exp a * h d x r := by
  exact conditional d x r a _ (Eventually.of_forall (average a r))

/-- For Poisson conditional counts the second factorial moment is the
squared intensity. Averaging the latent variables affects it differently. -/
theorem second (d : Bool) (x r a : ℝ) :
    (∫ v in arm d x, ((intensity a r v false ^ 2 + intensity a r v true ^ 2)/2) *
      gaussianPDFReal 0 1 v) / prob d x = 5/4 * (exp (2*a) * h d x (2*r)) := by
  have sq (v : ℝ) : (intensity a r v false ^ 2 + intensity a r v true ^ 2)/2 =
      5/4 * exp (2*a + 2*r*v) := by
    have e (b : Bool) : intensity a r v b ^ 2 = exp (2*a + 2*r*v)*exp (2*extra b) := by
      rw [intensity,pow_two,← exp_add,← exp_add]
      congr 1
      ring
    rw [e,e,← mul_add,mul_div_assoc,atoms.2.2,mul_comm]
  simp_rw [sq,mul_assoc (5/4:ℝ)]
  rw [integral_const_mul,mul_div_assoc,conditional d x (2*r) (2*a) _ (EventuallyEq.rfl)]

theorem zero (d : Bool) (x : ℝ) : h d x 0 = 1 := by
  simp [h,div_self (positive d x).ne']

theorem overdispersed (a : ℝ) :
    exp a < exp a + 5/4 * exp (2*a) - (exp a)^2 := by
  rw [two_mul,exp_add]
  nlinarith [exp_pos a]

end
end CausalEconometrics.Terza
