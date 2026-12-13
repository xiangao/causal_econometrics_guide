import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.CountIV
noncomputable section

/-- Each row has probability 1/2. Conditional on a row, the four
entries are equiprobable. Treatment rates are 1/4 and 3/4. -/
def arm (z : Bool) : Fin 4 → ℝ :=
  if z then ![0,1,1,1] else ![0,0,0,1]

def bad (z : Bool) : Fin 4 → ℝ :=
  if z then ![4,1,1,1] else ![0,0,0,1]

theorem firstStage :
    (∑ j, arm false j)/4 = 1/4 ∧ (∑ j, arm true j)/4 = 3/4 := by
  norm_num [arm,Fin.sum_univ_succ]

/-- Equation 1 holds against every test function of D at zero index
and C=0. The instrument moment in Equation 13 fails. -/
theorem excluded (f : ℝ → ℝ) :
    (∑ z, ∑ j, (bad z j - exp 0)*f (arm z j)) = 0 ∧
    (∑ j, (bad true j - 1))/8 = 3/8 := by
  norm_num [Fintype.sum_bool,Fin.sum_univ_succ,bad,arm]
  ring

/-- Now the normalized means are equal across instrument values.
Both treatment arms contribute three counts in each row. -/
def weak (z : Bool) : Fin 4 → ℝ :=
  if z then ![3,1,1,1] else ![1,1,1,3]

theorem positiveCount (z : Bool) (j : Fin 4) : 0 < weak z j := by
  cases z <;> fin_cases j <;> norm_num [weak]

theorem blind (z : Bool) (a : ℝ) :
    (∑ j, weak z j * exp (-a * arm z j))/4 = 3*(1 + exp (-a))/4 := by
  cases z <;> norm_num [arm,weak,Fin.sum_univ_succ] <;> ring

theorem anySlope (z : Bool) (a : ℝ) :
    ∃ b : ℝ, (∑ j, (weak z j * exp (-(b+a*arm z j)) - 1))/4 = 0 ∧
      b = log (3*(1 + exp (-a))/4) := by
  let d := 3*(1+exp (-a))/4
  have hd : 0 < d := by unfold d; positivity
  refine ⟨log d,?_,rfl⟩
  simp_rw [neg_add,exp_add,exp_neg (log d),exp_log hd,← neg_mul,
    mul_left_comm (weak z _),sum_sub_distrib,← mul_sum]
  have e : (∑ j, weak z j * exp (-a * arm z j)) = d * 4 :=
    (div_eq_iff (by norm_num : (4:ℝ) ≠ 0)).mp (blind z a)
  rw [e,← mul_assoc,inv_mul_cancel₀ hd.ne']
  norm_num

/-- Every candidate slope admits a common intercept and an omitted
variable with unit conditional exponential moment and exact counts. -/
theorem rationalize (a : ℝ) :
    ∃ (b : ℝ) (c : Bool → Fin 4 → ℝ), ∀ z,
      (∀ j, exp (b + a*arm z j + c z j) = weak z j) ∧
      (∑ j, exp (c z j))/4 = 1 := by
  let b := log (3*(1+exp (-a))/4)
  refine ⟨b,fun z j => log (weak z j) - (b+a*arm z j),fun z => ⟨?_,?_⟩⟩
  · intro j
    rw [add_sub_cancel,exp_log (positiveCount z j)]
  · obtain ⟨d,h,rfl'⟩ := anySlope z a
    rw [show d = b from rfl',sum_sub_distrib] at h
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
    simp_rw [sub_eq_add_neg,exp_add,exp_log (positiveCount _ _)]
    linarith

/-- The later instrument reveals the earlier shock. The later error
is constant. The earlier instrument is one in both states. -/
theorem feedback :
    let early : Fin 2 → ℝ := ![0,2]
    let laterZ : Fin 2 → ℝ := ![0,1]
    (∑ j, (1-early j))/2 = 0 ∧
    (∑ j, laterZ j * (1-early j))/2 = -1/2 ∧
    (∀ f : ℝ → ℝ, ∑ j, f (laterZ j) * ((1:ℝ)-1) = 0) := by
  norm_num [Fin.sum_univ_two]

theorem earlierIndex :
    let early : Fin 2 → ℝ := ![0,2]
    let index : Fin 2 → ℝ := ![1,2]
    (∑ j, (1-early j))/2 = 0 ∧ (∑ j, index j * (1-early j))/2 = -1/2 := by
  norm_num [Fin.sum_univ_two]

end
end CausalEconometrics.CountIV
