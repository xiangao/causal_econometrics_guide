import ProfileInference.MediationNested

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

namespace Binary

/-- The risk difference at mediator zero, as a function of W₁/3 + W₂/3. -/
def rd (x : ℝ) := sigmoid x - sigmoid (x-1)
def denom (x : ℝ) := 1 + exp 1 + exp x + exp (1-x)
def gap (x : ℝ) := rd x - rd (x-1/2)

theorem ratio (x : ℝ) : rd x = (exp 1-1)/denom x := by
  unfold rd denom
  rw [sigmoid_def,sigmoid_def,neg_sub,exp_neg,exp_sub]
  have h := exp_pos x
  have k := exp_pos 1
  field_simp
  ring

theorem difference (x : ℝ) :
    denom (x-1/2) - denom x =
    (exp (1/2)-1)*(exp (1-x)-exp (x-1/2)) := by
  have h := exp_add (1/2) (x-1/2)
  rw [show 1/2+(x-1/2) = x by ring] at h
  have k := exp_add (1/2) (1-x)
  rw [show 1/2+(1-x) = 1-(x-1/2) by ring] at k
  unfold denom
  linarith

theorem below {x : ℝ} (p : x < 3/4) : 0 < gap x := by
  rw [gap,ratio,ratio,sub_pos]
  apply div_lt_div_of_pos_left (sub_pos.mpr (one_lt_exp_iff.mpr one_pos))
    (by unfold denom;positivity)
  rw [← sub_pos,difference]
  exact mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num)))
    (sub_pos.mpr (exp_lt_exp.mpr (by linarith)))

theorem reflected (x : ℝ) : gap (3/2-x) = -gap x := by
  have e (a : ℝ) : rd (1-a) = rd a := by
    rw [rd,rd,show 1-a-1 = -a by ring,show 1-a = -(a-1) by ring,sigmoid_neg,sigmoid_neg]
    ring
  rw [gap,gap,show 3/2-x-1/2=1-x by ring,show 3/2-x=1-(x-1/2) by ring,e,e]
  ring

theorem above {x : ℝ} (p : 3/4 < x) : gap x < 0 := by
  have e := below (x := 3/2-x) (by linarith)
  rw [reflected] at e
  exact neg_pos.mp e

theorem mediated (w v : ℝ) :
    (sigmoid (-2+1/2+v/3)-sigmoid (-2+v/3)) *
      (sigmoid (-1/2+w/3+v/3)-sigmoid (w/3+v/3)) < 0 :=
  mul_neg_of_pos_of_neg (sub_pos.mpr (sigmoid_lt (by linarith)))
    (sub_neg.mpr (sigmoid_lt (by linarith)))

end Binary

end
end CausalEconometrics.Mediation
