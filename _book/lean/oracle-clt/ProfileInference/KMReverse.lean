import ProfileInference.KMProduct

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

/-- Simultaneous event and censoring product limits, including ties.
The censoring curve uses the risk set remaining after events at t. -/
structure State where
  risk : ℝ
  surv : ℝ
  censor : ℝ
  failures : ℝ

def start (n : ℝ) : State := ⟨n,1,1,0⟩
def step (x : State) (dc : ℝ × ℝ) : State :=
  ⟨x.risk-dc.1-dc.2,x.surv*(1-dc.1/x.risk),x.censor*(1-dc.2/(x.risk-dc.1)),
    x.failures + dc.1/x.censor⟩

def invariant (n : ℝ) (x : State) :=
  x.risk = n*x.surv*x.censor ∧ x.surv = 1-x.failures/n

theorem next {x : State} {n : ℝ} (i : invariant n x) (d c : ℝ)
    (a : 0 < x.risk) (b : d+c ≤ x.risk) (p : 0 ≤ c) :
    invariant n (step x (d,c)) := by
  have e := i.1
  have k : n*x.surv*(1-d/x.risk)*x.censor = x.risk-d := by
    rw [mul_right_comm _ (1-_),← e,mul_sub,mul_one,mul_div_cancel₀ _ a.ne']
  constructor
  · change x.risk-d-c = n*(x.surv*(1-d/x.risk))*(x.censor*(1-c/(x.risk-d)))
    rw [← mul_assoc,← mul_assoc,k]
    by_cases h : x.risk-d = 0
    · have : c = 0 := by linarith
      simp [this,h]
    rw [mul_sub,mul_one,mul_div_cancel₀ _ h]
  have ne : n*x.surv*x.censor ≠ 0 := e ▸ a.ne'
  have hn := left_ne_zero_of_mul (left_ne_zero_of_mul ne)
  have hg := right_ne_zero_of_mul ne
  have eq : x.surv * (d/x.risk) = d/x.censor/n := by
    field_simp
    nlinarith [congrArg (· * d) e]
  change x.surv*(1-d/x.risk) = 1-(x.failures+d/x.censor)/n
  rw [mul_sub,mul_one,eq,add_div,i.2]
  ring

def admissible : ℝ → List (ℝ × ℝ) → Prop
  | _, [] => True
  | r, (d,c)::xs => 0 < r ∧ 0 ≤ d ∧ 0 ≤ c ∧ d+c ≤ r ∧ admissible (r-d-c) xs

theorem simultaneous (n : ℝ) (xs : List (ℝ × ℝ)) (ok : admissible n xs) :
    invariant n (xs.foldl step (start n)) := by
  suffices gen : ∀ x : State, admissible x.risk xs → invariant n x →
      invariant n (xs.foldl step x) from gen _ ok (by simp [invariant,start])
  clear ok
  induction xs with
  | nil => exact fun _ _ h => h
  | cons dc xs ih =>
    obtain ⟨d,c⟩ := dc
    intro x h i
    rw [admissible] at h
    exact ih (step x (d,c)) h.2.2.2.2 (next i d c h.1 h.2.2.2.1 h.2.2.1)

theorem swappedTie {r d c : ℝ} (hd : 0 < d) (hc : 0 < c) (hr : d+c < r) :
    (1-d/r)*(1-c/r) - (r-d-c)/r = d*c/r^2 ∧ 0 < d*c/r^2 := by
  have : 0 < r := by linarith
  exact ⟨by field_simp; ring,by positivity⟩

end
end CausalEconometrics.KM
