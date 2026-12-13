import ProfileInference.EntropySix
import ProfileInference.EntropyChecks

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace CausalEconometrics.Entropy.Joint.Six
open Bootstrap Regression
open ProfileInference (predictor)
noncomputable section

def u := controlMass x a p 0
def B (ε : ℝ) := cross (difference x ε 0) x u

theorem secZero (ε : ℝ) : sec ε 0 = 0 := by simp [sec]

theorem matrix (ε : ℝ) (d : Fin 2 → ℝ) :
    B ε d 0 = (3*sec ε 1*d 0 + (sec ε 1 + sec ε 2)*d 1)/6 ∧
    B ε d 1 = (3*sec ε 1*d 0 + (sec ε 1 + 2*sec ε 2)*d 1)/6 := by
  simp only [B,crossApply,columns,predictor,secEq]
  norm_num [u,controlMass,odds,predictor,x,z,f,p,a,Fin.sum_univ_succ,secZero]
  constructor <;> ring

theorem invertible {ε : ℝ} (pos : 0 < ε) : (B ε).IsInvertible := by
  obtain ⟨s,h⟩ := secShape pos
  have t : 0 < sec ε 2 := by linarith
  have ker (d) (zero : B ε d = 0) : d = 0 := by
    obtain ⟨v,w⟩ := matrix ε d
    rw [zero,Pi.zero_apply] at v w
    have h1 : d 1 = 0 := (mul_eq_zero.mp (by linarith : sec ε 2 * d 1 = 0)).resolve_left t.ne'
    rw [h1] at v
    have h0 : d 0 = 0 := (mul_eq_zero.mp (by linarith : sec ε 1 * d 0 = 0)).resolve_left s.ne'
    funext j
    fin_cases j <;> simp [h0,h1]
  have inj : Function.Injective (B ε).toLinearMap := by
    intro b c eq
    exact sub_eq_zero.mp (ker (b-c) (by rw [map_sub,sub_eq_zero]; exact eq))
  have sur := (LinearMap.injective_iff_surjective (f := (B ε).toLinearMap)).mp inj
  exact ⟨(LinearEquiv.ofBijective _ ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩

theorem regular {ε : ℝ} (pos : 0 < ε) : Regular x a p (difference x ε) := by
  apply finiteDifference pos
  rw [tiltEqZero]
  exact invertible pos

def adjust (D : Fin 6 → Fin 2 → ℝ) := correction x D (treatedMass a p) u y 0

theorem lever : predictor x (Joint.lever x (treatedMass a p) u) = 1 := by
  have h := (rootLevers model).2
  rw [tiltEqZero] at h
  exact h

theorem nonzero {ε : ℝ} (pos : 0 < ε) : adjust (difference x ε 0) ≠ 0 := by
  have eq : B ε (adjust (difference x ε 0)) =
      columns (difference x ε 0) (fun i => u i * y i) := by
    unfold adjust correction
    simp only [lever,Pi.one_apply,mul_one]
    have zero : ∀ i, predictor x 0 i = 0 := by intro i; simp [predictor]
    simp only [zero,sub_zero]
    exact (invertible pos).self_apply_inverse _
  intro hz
  rw [hz,map_zero] at eq
  have bad := congrFun eq 1
  simp only [Pi.zero_apply,columns,secEq] at bad
  norm_num [u,controlMass,odds,predictor,x,z,f,p,a,y,Fin.sum_univ_succ,secZero] at bad
  linarith [(secShape pos).2]

def extra (d : Fin 2 → ℝ) :=
  4/3 * ((d 0)^2 + (d 0+d 1)^2 + (d 0+2*d 1)^2)

theorem extraPos {d : Fin 2 → ℝ} (nz : d ≠ 0) : 0 < extra d := by
  have h : 0 < (d 0)^2 + (d 0+d 1)^2 := by
    by_cases zero : d 0 = 0
    · have ne : d 1 ≠ 0 := fun h => nz (by funext j; fin_cases j <;> simp [h,zero])
      simpa [zero] using sq_pos_of_ne_zero ne
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero zero) (sq_nonneg _)
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg h (sq_nonneg _))

theorem varianceFormula (D : (Fin 2 → ℝ) → Fin 6 → Fin 2 → ℝ) :
    working false x a y p D = 4 + extra (adjust (D 0)) := by
  have left := (rootLevers model).1
  have right := lever
  unfold u at right
  simp only [working,statistic,fittedZero,sandwich,influence,Prod.fst_zero,Prod.snd_zero,
    left,right,Pi.one_apply,Bool.false_eq_true,ite_false,mul_one,add_zero]
  let d := adjust (D 0)
  have same : correction x (D 0) (treatedMass a p) (controlMass x a p 0) y 0 = d := rfl
  rw [same]
  change _ = 4 + extra d
  norm_num [share,treatedMass,p,a,y,x,z,f,predictor,odds,Fin.sum_univ_succ,extra]
  ring

theorem exactVariance : fixedVariance x a y p = 4 := by
  have zero := zeroCorrection model y
  rw [fittedZero,tiltEqZero] at zero
  have none : adjust x = 0 := zero
  have eq := varianceFormula (fun _ => x)
  rw [none,analyticLimit model] at eq
  simpa [limitVariance,extra] using eq

theorem larger {ε : ℝ} (pos : 0 < ε) :
    4 < working false x a y p (difference x ε) := by
  rw [varianceFormula]
  exact lt_add_of_pos_right _ (extraPos (nonzero pos))

theorem fullEq : fullVariance x a y p = 4 := by
  have zero : mixVariance x a y p = 0 := by
    apply (model.mixZero y).mpr
    have fit : ∀ i, gap x a y (tilt x a) p i = 0 := by
      intro i
      have ht : IPWRA.fit (divisor x 0) x a y p = 0 := congrArg (fun c : Fit (Fin 2) => c.2.1) fittedZero
      have hc : IPWRA.fit (divisor x (tilt x a)) x (1-a) y p = 0 :=
        congrArg (fun c : Fit (Fin 2) => c.2.2) fittedZero
      simp [gap,m,IPWRA.prediction,ht,hc]
    intro i _
    simp [effect,average,fit]
  rw [fullVariance,exactVariance,zero,add_zero]

/-- A fixed positive step changes limiting coverage even with exact
fits and correct log odds. There is no composition variance here. -/
theorem overcoverage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} (sample : UniformSeeds P U)
    {ε c : ℝ} (pos : 0 < ε) (hc : 0 < c) :
    let r := fun _ : ℕ => rootFit x a y
    ∃ d, Covers P U p (result x a r) (varianceAt false x a y r (difference x ε))
      (fun _ _ => target f a y m₀ p) c d ∧
      gaussianReal 0 1 (Set.Icc (-c) c) < gaussianReal 0 1 (Set.Icc (-d) d) := by
  have gp : 0 < fullVariance x a y p := by rw [fullEq]; norm_num
  have gt : fullVariance x a y p < working false x a y p (difference x ε) := by
    rw [fullEq]
    exact larger pos
  have cov := population sample weights z model controlMeans (Or.inr correctOdds)
    (exactPrecision sample weights model y) (regular pos) false gp (gp.trans gt) hc.le
  intro r
  refine ⟨_,cov,gaussianBand hc.le ?_⟩
  exact lt_mul_of_one_lt_right hc ((one_lt_div (Real.sqrt_pos.mpr gp)).mpr
    (Real.sqrt_lt_sqrt gp.le gt))

end
end CausalEconometrics.Entropy.Joint.Six
