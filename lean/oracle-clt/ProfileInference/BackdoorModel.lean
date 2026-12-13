import ProfileInference.BackdoorMoments

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap CausalEconometrics.FrontDoor
open scoped Topology
namespace CausalEconometrics.Backdoor
noncomputable section

open Real
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Obs}

def wgt (a : Bool) (x : ℝ) := weight (a,x,0)
def offset (j : Fin 5) (a : Bool) (x : ℝ) :=
  ![0,0,-wgt a x,1-wgt a x * arm (a,x,0),-wgt a x * x] j
def slope (j : Fin 5) (a : Bool) (x : ℝ) :=
  ![-exp (q (a,x,0)),-exp (q (a,x,0))*x,0,0,0] j

theorem balance (x : ℝ) :
    probability x * wgt true x = 1 ∧ (1-probability x) * wgt false x = -1 := by
  rw [controlOdds]
  simp [probability,wgt,weight,q,signA]
  constructor <;> field_simp
  ring

theorem meanZero (j : Fin 5) (x : ℝ) :
    probability x * offset j true x + (1 - probability x) * offset j false x = 0 := by
  obtain ⟨a,b⟩ := balance x
  fin_cases j <;> simp [offset,arm]
  · linear_combination -a - b
  · linear_combination -a
  · linear_combination -x*a - x*b

theorem Model.orthogonal (h : Model P Z) (j : Fin 5) :
    (∫ w, grad j (Z w) ∂P) = 0 := by
  rw [h.quadratic (grad j) (offset j) (slope j) (fun _ _ => 0)
    ((h.moments.2.1 j).integrable (by norm_num))]
  · simp only [zero_div,add_zero,meanZero,integral_zero]
  · rintro ⟨a,x,y⟩
    fin_cases j <;> simp [grad,offset,slope,wgt,weight,arm,signA,q]
    ring

theorem Model.center (h : Model P Z) : (∫ w, oracle (Z w) ∂P) = 2 := by
  rw [h.quadratic oracle (fun _ _ => 2) wgt (fun _ _ => 0)
    (h.moments.1.integrable (by norm_num))]
  · simp only [zero_div,add_zero,show ∀ p : ℝ, p*2+(1-p)*2 = 2 by intro;ring]
    simp
  · rintro ⟨a,x,y⟩
    simp [oracle,wgt,weight,q,signA]

theorem spreadIdentity (x : ℝ) :
    probability x * (wgt true x ^ 2 / 4) + (1-probability x) * (wgt false x ^ 2 / 4) =
    (2 + exp x + exp (-x))/4 := by
  obtain ⟨a,b⟩ := balance x
  rw [sq,sq,← mul_div_assoc,← mul_div_assoc,← mul_assoc,← mul_assoc,a,b]
  simp [wgt,weight,q,signA]
  ring

theorem Model.var (h : Model P Z) : Var[fun w => oracle (Z w); P] = (1 + exp (1/2))/2 := by
  have l2 : MemLp (fun w => oracle (Z w)) 2 P :=
    h.moments.1.mono_exponent (by norm_num)
  rw [variance_eq_integral l2.aemeasurable,h.center]
  have int := (l2.sub (memLp_const (2:ℝ))).integrable_sq
  rw [h.quadratic (fun s => (oracle s - 2)^2) (fun _ _ => 0) (fun _ _ => 0)
    (fun a x => wgt a x ^ 2) int]
  · simp only [zero_add,spreadIdentity]
    have m (t : ℝ) : (∫ x, exp (t*x) ∂gaussianReal 0 1) = exp (t^2/2) := by
      simpa [mgf] using mgf_gaussianReal (HasLaw.id (μ := gaussianReal 0 1)) t
    have i (t : ℝ) := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
    have ip : Integrable exp (gaussianReal 0 1) := by simpa using i 1
    have im : Integrable (fun x => exp (-x)) (gaussianReal 0 1) := by simpa using i (-1)
    rw [integral_div,integral_add (show Integrable (fun a => 2 + exp a) (gaussianReal 0 1) from
      (integrable_const _).add ip) im,
      integral_add (integrable_const _) ip]
    have up := m 1
    have lo := m (-1)
    simp at up lo
    simp [up,lo]
    ring
  · rintro ⟨a,x,y⟩
    simp [oracle,wgt,weight,q,signA,mul_pow]

end
end CausalEconometrics.Backdoor
