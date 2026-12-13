import ProfileInference.BackdoorOdds

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap CausalEconometrics.FrontDoor
open scoped Topology
namespace CausalEconometrics.Backdoor
noncomputable section

open Real

/-- Treatment, covariate and observed outcome. Coefficient errors are
ordered as logit intercept and slope, then OLS intercept, A and X. -/
abbrev Obs := Bool × ℝ × ℝ
abbrev Coef := Fin 5 → ℝ

def arm (s : Obs) : ℝ := if s.1 then 1 else 0
def signA (s : Obs) : ℝ := if s.1 then 1 else -1
def q (s : Obs) := -signA s * s.2.1
def err (s : Obs) := s.2.2 - 2 * arm s - s.2.1
def weight (s : Obs) := signA s * (1 + exp (q s))
def oracle (s : Obs) := 2 + weight s * err s

def logShift (d : Coef) (s : Obs) := -signA s * (d 0 + d 1 * s.2.1)
def meanShift (d : Coef) (s : Obs) := d 2 + d 3 * arm s + d 4 * s.2.1

def aipw (d : Coef) (s : Obs) :=
  2 + d 3 + signA s * (1 + exp (q s + logShift d s)) * (err s - meanShift d s)

def grad (j : Fin 5) (s : Obs) :=
  ![-exp (q s) * err s, -exp (q s) * err s * s.2.1, -weight s,
    1 - weight s * arm s, -weight s * s.2.1] j

def radius (s : Obs) := 2 + |s.2.1|
def envelope (s : Obs) := exp (q s) * exp (radius s) * radius s ^ 2 * (|err s|+1)

theorem linearization (d : Coef) (s : Obs) :
    aipw d s - oracle s - ∑ j, d j * grad j s =
      signA s * (exp (q s) * ((exp (logShift d s) - 1 - logShift d s) * err s -
        (exp (logShift d s) - 1) * meanShift d s)) := by
  rw [aipw,exp_add]
  norm_num [oracle,Fin.sum_univ_succ,grad,weight,meanShift]
  unfold logShift signA
  split <;> ring

theorem quadratic (d : Coef) (hd : ‖d‖ ≤ 1) (s : Obs) :
    |aipw d s - oracle s - ∑ j, d j * grad j s| ≤ ‖d‖^2 * envelope s := by
  have sig : |signA s| = 1 := by unfold signA; split <;> simp
  have ha : |arm s| ≤ 1 := by unfold arm; split <;> simp
  have b (i) : |d i| ≤ ‖d‖ := norm_le_pi_norm d i
  have g (i) : |d i * s.2.1| ≤ ‖d‖ * |s.2.1| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (b i) (abs_nonneg _)
  rw [linearization,abs_mul,sig,one_mul]
  apply oddsBound _ _ (by unfold radius; positivity) hd
  · rw [logShift,abs_mul,abs_neg,sig,one_mul]
    apply (abs_add_le _ _).trans
    unfold radius
    linarith [b 0,g 1,norm_nonneg d]
  · unfold meanShift radius
    apply (abs_add_le _ _).trans
    have m : |d 3 * arm s| ≤ ‖d‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans (b 3)
    linarith [abs_add_le (d 2) (d 3 * arm s),b 2,g 4]

def probability (x : ℝ) := 1 / (1 + exp (-x))
def prediction (d : Coef) (x a : ℝ) := d 2 + (2+d 3)*a + (1+d 4)*x

theorem controlOdds (x : ℝ) : 1 - probability x = 1 / (1 + exp x) := by
  unfold probability
  rw [exp_neg]
  field_simp
  ring

theorem chapterScore (d : Coef) (s : Obs) :
    let x := s.2.1
    let y := s.2.2
    let p := probability (d 0 + (1+d 1)*x)
    let m := prediction d x
    aipw d s = arm s / p * (y - m 1) - (1-arm s) / (1-p) * (y - m 0) + m 1 - m 0 := by
  dsimp only
  rw [controlOdds]
  unfold aipw q logShift prediction err meanShift arm signA probability
  split
  · rw [show - (1:ℝ)*s.2.1 + -1*(d 0 + d 1*s.2.1) =
        -(d 0 + (1+d 1)*s.2.1) by ring]
    simp only [div_one,div_div_eq_mul_div,sub_self,zero_mul]
    ring
  · rw [show - (-1:ℝ)*s.2.1 + -(-1)*(d 0 + d 1*s.2.1) =
        d 0 + (1+d 1)*s.2.1 by ring]
    simp only [div_one,div_div_eq_mul_div,zero_mul]
    ring

theorem armMeas : Measurable arm :=
  Measurable.ite ((measurableSet_singleton true).preimage measurable_fst)
    measurable_const measurable_const

theorem signMeas : Measurable signA :=
  Measurable.ite ((measurableSet_singleton true).preimage measurable_fst)
    measurable_const measurable_const

theorem oracleMeas : Measurable oracle := by
  have ma := armMeas
  have ms := signMeas
  unfold oracle weight q err
  fun_prop

theorem scoreMeas : Measurable (Function.uncurry aipw) := by
  have ma := armMeas
  have ms := signMeas
  unfold Function.uncurry aipw q logShift err meanShift
  fun_prop

theorem gradMeas (j : Fin 5) : Measurable (grad j) := by
  have ma := armMeas
  have ms := signMeas
  unfold grad
  fin_cases j <;> simp [q,err,weight] <;> fun_prop

theorem envMeas : Measurable envelope := by
  have ma := armMeas
  have ms := signMeas
  unfold envelope q radius err
  fun_prop

end
end CausalEconometrics.Backdoor
