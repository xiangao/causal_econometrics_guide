import ProfileInference.LMTPScore

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.LMTP
open ATT Influence
noncomputable section

abbrev Covariates := ℝ × ℝ
abbrev normal := gaussianReal 0 1
def baseline : Measure ℝ := volume.restrict (Set.Ioc 0 1)
abbrev covariates := baseline.prod normal

instance baselineProb : IsProbabilityMeasure baseline := by
  constructor
  simp [baseline,Real.volume_Ioc]

def second (x : Covariates) := (1/4)*x.1 + (1/2)*x.2

def mg (t : ℝ) := Real.exp ((t/2)^2/2) * ((Real.exp (t/4)-1)/(t/4))

theorem normalSquare : ∫ x, x^2 ∂normal = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (X := fun x : ℝ => x) aemeasurable_id,integral_id_gaussianReal] at h
  simpa using h

theorem shockSquare : ∫ x, x.2^2 ∂covariates = 1 := by
  rw [integral_fun_snd (fun z : ℝ => z^2),normalSquare]
  simp

theorem baselineExp (s : ℝ) (hs : s ≠ 0) :
    ∫ x, Real.exp (s*x) ∂baseline = (Real.exp s-1)/s := by
  unfold baseline
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left Real.exp hs,integral_exp]
  simp [div_eq_inv_mul]

theorem secondMGF (t : ℝ) (ht : t ≠ 0) :
    ∫ x, Real.exp (t*second x) ∂covariates = mg t := by
  have h (x : Covariates) : Real.exp (t*second x) =
      Real.exp ((t/4)*x.1) * Real.exp ((t/2)*x.2) := by
    rw [← Real.exp_add,second]
    congr 1
    ring
  simp_rw [h]
  have g : (∫ z, Real.exp ((t/2)*z) ∂normal) = Real.exp ((t/2)^2/2) := by
    simpa [mgf,normal] using mgf_gaussianReal
      (HasLaw.id (μ := gaussianReal 0 1)) (t/2)
  rw [integral_prod_mul (fun z => Real.exp ((t/4)*z)) (fun z => Real.exp ((t/2)*z)),
    baselineExp _ (by positivity),g,mul_comm,mg]

theorem secondExpInt (t : ℝ) : Integrable (fun x => Real.exp (t*second x)) covariates := by
  have h (x : Covariates) : Real.exp (t*second x) =
      Real.exp ((t/4)*x.1) * Real.exp ((t/2)*x.2) := by
    rw [← Real.exp_add,second]; congr 1; ring
  simp_rw [h]
  have a : Integrable (fun z => Real.exp ((t/4)*z)) baseline :=
    (show Continuous (fun z => Real.exp ((t/4)*z)) by fun_prop).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  exact a.mul_prod (integrable_exp_mul_gaussianReal _)

def logOdds (a : Bool) (x : Covariates) :=
  (1/2:ℝ) - (1/5)*(if a then 1 else 0) + (1/10)*second x

def follow (a : Bool) (x : Covariates) :=
  if a then Real.sigmoid (logOdds a x) else 1-Real.sigmoid (logOdds a x)

theorem followPos (a : Bool) (x : Covariates) : 0 < follow a x := by
  cases a
  · exact sub_pos.mpr (Real.sigmoid_lt_one _)
  exact Real.sigmoid_pos _

def slope (a : Bool) : ℝ := if a then -(1/10) else 1/10
def intercept (a : Bool) : ℝ := if a then -(3/10) else 1/2

theorem inverse (a : Bool) (x : Covariates) :
    (follow a x)⁻¹ = 1+Real.exp (intercept a)*Real.exp (slope a*second x) := by
  rw [← Real.exp_add]
  cases a
  · change (1-Real.sigmoid (logOdds false x))⁻¹ = _
    rw [← Real.sigmoid_neg,Real.sigmoid_def,inv_inv,neg_neg]
    simp [logOdds,intercept,slope]
  simp only [follow,ite_true,Real.sigmoid_def,inv_inv,logOdds,intercept,slope]
  ring_nf

theorem inverseInt (a : Bool) :
    Integrable (fun x => (follow a x)⁻¹) covariates := by
  simp_rw [inverse]
  exact (integrable_const _).add ((secondExpInt _).const_mul _)

def invMean (a : Bool) := 1 + Real.exp (intercept a)*mg (slope a)

theorem meanInverse (a : Bool) :
    ∫ x, (follow a x)⁻¹ ∂covariates = invMean a := by
  simp_rw [inverse]
  rw [integral_add (integrable_const _) ((secondExpInt _).const_mul _),integral_const_mul,
    secondMGF _ (by cases a <;> norm_num [slope])]
  simp [invMean]

end
end CausalEconometrics.LMTP
