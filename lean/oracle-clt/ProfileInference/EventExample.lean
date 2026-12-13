import ProfileInference.EventWeights

namespace CausalEconometrics.DynamicDID
noncomputable section
open Finset Filter
open scoped Topology

/-- Cohorts 2, 3, never, each observed in periods 1–3. The omitted event is −1.
Columns are intercept, cohort effects, dates, lead −2, impact and lag 1. -/
def three (b : Fin 8 → ℝ) : Fin 9 → ℝ :=
  ![b 0, b 0 + b 3 + b 6, b 0 + b 4 + b 7,
    b 0 + b 1 + b 5, b 0 + b 1 + b 3, b 0 + b 1 + b 4 + b 6,
    b 0 + b 2, b 0 + b 2 + b 3, b 0 + b 2 + b 4]

def lead : Fin 9 → ℝ := ![-2/5,2/5,0,1,-3/5,-2/5,-3/5,1/5,2/5]

theorem leadContrast : Contrast three (fun b => b 5) lead := by
  constructor
  · intro b a
    refine ⟨fun j => b j + a * (![-2/5,-1,-1/5,4/5,1,12/5,0,-3/5] : Fin 8 → ℝ) j,?_⟩
    intro i
    fin_cases i <;> norm_num [three,lead] <;> ring
  · intro b
    norm_num [innerRow,Fin.sum_univ_succ,three,lead]
    ring

def noAnticipation (A B L : ℝ) : Fin 9 → ℝ := ![0,A,L,0,0,B,0,0,0]

def solution (A B L : ℝ) : Fin 8 → ℝ :=
  ![(A-B)/10,-(A-B)/2,-(A-B)/5,3*(A-B)/10,0,2*(A-B)/5,(A+B)/2,L-(A-B)/10]

set_option maxHeartbeats 900000 in
theorem solutionFits (A B L : ℝ) :
    minimizes three (noAnticipation A B L) (solution A B L) := by
  apply normalSuffices
  intro c
  norm_num [innerRow,Fin.sum_univ_succ,three,solution,noAnticipation]
  ring

theorem spuriousLead {A B L : ℝ} {b : Fin 8 → ℝ}
    (hb : minimizes three (noAnticipation A B L) b) :
    b 5 = 2*(A-B)/5 := by
  rw [show b 5 = innerRow lead (noAnticipation A B L) from leadContrast.coefficient hb]
  norm_num [innerRow,Fin.sum_univ_succ,noAnticipation,lead]
  ring

end
end CausalEconometrics.DynamicDID
