import ProfileInference.EntropyWeightIt
import ProfileInference.EntropyExistence

namespace CausalEconometrics.Entropy.Joint.Six
open Bootstrap Regression
open ProfileInference (predictor)
noncomputable section

/-- Three control records followed by the three treated records. -/
def f : Fin 6 → Fin 3 := ![0,1,2,0,1,2]
def z (u : Fin 3) : Fin 2 → ℝ := ![1,(u.val : ℝ)]
def x := z ∘ f
def a : Fin 6 → ℝ := ![0,0,0,1,1,1]
def p (_ : Fin 6) : ℝ := 1/6
def m₀ : Fin 3 → ℝ := ![1,-2,1]
def y : Fin 6 → ℝ := ![1,-2,1,0,0,0]

theorem weights : Weights p := by
  constructor
  · intro i; norm_num [p]
  · norm_num [p]

theorem controlMeans : IPWRA.CellMeans f (1-a) y p m₀ := by
  intro i
  fin_cases i <;> norm_num [selected,group,f,a,y,p,m₀,Fin.sum_univ_succ]

theorem correctOdds : LogOdds f z a p := by
  refine ⟨0,?_⟩
  intro i
  fin_cases i <;> norm_num [total,selected,group,f,a,p,odds,predictor,Fin.sum_univ_succ]

theorem nonlinear : ¬IPWRA.Includes z m₀ := by
  rintro ⟨b,h⟩
  have u := congrFun h 0
  have v := congrFun h 1
  have w := congrFun h 2
  norm_num [predictor,z,m₀,Fin.sum_univ_succ] at u v w
  linarith

theorem model : Model x a p := by
  have pos : ∀ i, 0 < p i := by intro i; norm_num [p]
  have binary : ∀ i, a i = 0 ∨ a i = 1 := by intro i; fin_cases i <;> simp [a]
  have one : IPWRA.Includes x 1 := by
    refine ⟨![1,0],?_⟩
    funext i
    simp [predictor,x,z,Fin.sum_univ_succ]
  have ker (d : Fin 2 → ℝ) (u : predictor z d 0 = 0) (v : predictor z d 1 = 0) : d = 0 := by
    norm_num [predictor,z,Fin.sum_univ_succ] at u v
    funext k
    fin_cases k <;> simp <;> linarith
  have tr : Spans x a := fun d hd => ker d (hd 3 (by simp [a])) (hd 4 (by simp [a]))
  have co : Spans x (1-a) := fun d hd => ker d (hd 0 (by simp [a])) (hd 1 (by simp [a]))
  apply Model.ofBalance pos binary one _ tr co
  · apply (finiteBalanceIff x pos binary).mp
    refine ⟨0,?_⟩
    funext k
    fin_cases k <;> norm_num [moments,columns,odds,predictor,x,z,f,a,p,Fin.sum_univ_succ]
  · norm_num [share,treatedMass,p,a,Fin.sum_univ_succ]

theorem tiltEqZero : tilt x a p = 0 := by
  have zero : moments x a (p,0) = 0 := by
    funext k
    fin_cases k <;> norm_num [moments,columns,odds,predictor,x,z,f,a,p,Fin.sum_univ_succ]
  have fit := model.localFit.2.self_of_nhds
  exact (uniqueTilt model.positive model.binary fit.1 fit.2 zero).symm

theorem fittedZero : rootFit x a y p = 0 := by
  refine Prod.ext tiltEqZero (Prod.ext ?_ ?_)
  · apply (IPWRA.normalIff model.treated.full 0).mpr
    rw [treatedWeight]
    funext k
    fin_cases k <;> norm_num [columns,predictor,treatedMass,x,z,f,a,p,y,Fin.sum_univ_succ]
  · apply (IPWRA.normalIff (model.controls model.localFit.1 rfl).full 0).mpr
    rw [controlWeight,tiltEqZero]
    funext k
    fin_cases k <;> norm_num [columns,predictor,controlMass,odds,x,z,f,a,p,y,Fin.sum_univ_succ]

def sec (ε r : ℝ) := Real.sinh (width ε 0 * r) / width ε 0

theorem secShape {ε : ℝ} (pos : 0 < ε) : 0 < sec ε 1 ∧ 2 * sec ε 1 < sec ε 2 := by
  let t := width ε 0
  have ht : 0 < t := widthPos pos _
  have sh : 0 < Real.sinh t := by
    rw [Real.sinh_eq]
    exact half_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  have ch : 1 < Real.cosh t := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_lt_exp ht.ne',Real.add_one_le_exp (-t)]
  simp only [sec,mul_one,← mul_div_assoc]
  refine ⟨div_pos sh ht,(div_lt_div_iff_of_pos_right ht).mpr ?_⟩
  rw [mul_comm (width ε 0) 2,Real.sinh_two_mul]
  exact lt_mul_of_one_lt_right (mul_pos two_pos sh) ch

theorem secEq (ε : ℝ) (i : Fin 6) (j : Fin 2) :
    difference x ε 0 i j = sec ε (x i j) := by
  simp only [difference,Pi.zero_apply,sec,Real.sinh_eq]
  ring

end
end CausalEconometrics.Entropy.Joint.Six
