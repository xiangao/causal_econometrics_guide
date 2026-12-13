import ProfileInference.CountIVPanel
import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.CountIV
noncomputable section

variable {T : Type} [Fintype T]

def center (z : T → ℝ) (t : T) :=
  z t - (∑ s, z s) / (Fintype.card T : ℝ)

theorem balance (z : T → ℝ) : ∑ t, center z t = 0 := by
  by_cases f : IsEmpty T
  · simp
  have p : (Fintype.card T : ℝ) ≠ 0 := by
    have : Nonempty T := not_isEmpty_iff.mp f
    positivity
  simp [center,sum_sub_distrib,mul_div_cancel₀ _ p]

theorem paired (z r : T → ℝ) :
    (∑ t, ∑ s, z t * (r t-r s)) =
      (Fintype.card T : ℝ) * ∑ t, center z t * r t := by
  by_cases f : IsEmpty T
  · simp
  have p : (Fintype.card T : ℝ) ≠ 0 := by
    have : Nonempty T := not_isEmpty_iff.mp f
    positivity
  simp only [center,mul_sub,sub_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← sum_mul]
  field_simp

variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- With strictly exogenous instruments every centered weight may
use the full history. No date independence is imposed. -/
theorem cluster (sub : G ≤ m) (r w : T → Ω → ℝ) (a : Ω → ℝ)
    (equal : ∀ t, P[r t | G] =ᵐ[P] a) (hr : ∀ t, Integrable (r t) P)
    (hw : ∀ t, Measurable[G] (w t)) (prod : ∀ t, Integrable (w t * r t) P)
    (bal : ∀ ω, (∑ t, w t ω) = 0) :
    (∫ ω, ∑ t, w t ω * r t ω ∂P) = 0 := by
  have int (t : T) : Integrable (fun ω => w t ω*a ω) P :=
    integrable_condExp.congr
      ((condExp_mul_of_stronglyMeasurable_left (hw t).stronglyMeasurable (prod t) (hr t)).trans
        (EventuallyEq.rfl.mul (equal t)))
  rw [integral_finsetSum _ (fun t _ => show Integrable (fun ω => w t ω*r t ω) P from prod t)]
  simp_rw [fun t => weighted sub (hr t) (hw t) (prod t) (equal t)]
  rw [← integral_finsetSum _ (fun t _ => int t)]
  simp_rw [← sum_mul,bal,zero_mul,integral_zero]

def term (d : Bool) (y x a : ℝ) := y / exp (x + if d then a else 0)

def score (w : T → ℝ) (d : T → Bool) (y x : T → ℝ) (a : ℝ) :=
  ∑ t, w t * term (d t) (y t) (x t) a

def part (w : T → ℝ) (d : T → Bool) (y x : T → ℝ) (b : Bool) :=
  ∑ t, if d t = b then w t * (y t / exp (x t)) else 0

theorem split (w : T → ℝ) (d : T → Bool) (y x : T → ℝ) (a : ℝ) :
    score w d y x a = part w d y x false + exp (-a) * part w d y x true := by
  rw [score,part,part,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  cases d t <;> simp [term,exp_add,exp_neg]; ring

end
end CausalEconometrics.CountIV
