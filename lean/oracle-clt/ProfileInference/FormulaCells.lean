import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Formula
noncomputable section

variable {G I : Type} [Fintype G] [Fintype I]

def avg (f : G → ℝ) := (∑ g, f g) / Fintype.card G

def weight (z x : G → ℝ) := avg fun g => (z g - avg z) * x g

theorem total (f : I → G → ℝ) :
    avg (fun g => ∑ i, f i g) = ∑ i, avg (f i) := by
  unfold avg
  rw [sum_comm,sum_div]

variable [Nonempty G]

theorem zeroMean (f : G → ℝ) : ∑ g, (f g - avg f) = 0 := by
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,avg]
  rw [mul_div_cancel₀ _ (by positivity),sub_self]

theorem fixed (z : G → ℝ) (a : ℝ) : avg (fun g => (z g - avg z)*a) = 0 := by
  unfold avg at *
  rw [← sum_mul,show (∑ g, (z g - (∑ k, z k)/Fintype.card G)) = 0 from zeroMean z]
  simp

theorem separate (z x : G → ℝ) (a b : ℝ) :
    weight z (fun g => a + b*x g) = b * weight z x := by
  unfold weight
  simp only [mul_add,show ∀ g, (z g - avg z)*(b*x g) = b*((z g - avg z)*x g) from
    fun _ => by ring]
  unfold avg
  rw [sum_add_distrib,← sum_mul,← mul_sum,add_div,← mul_div_assoc]
  have h := fixed z a
  simp only [avg,← sum_mul] at h
  rw [h,zero_add]

theorem heterogeneous (z x : I → G → ℝ) (a τ : I → ℝ) :
    (∑ i, weight (z i) (fun g => a i + τ i*x i g)) / (∑ i, weight (z i) (x i)) =
    (∑ i, weight (z i) (x i) * τ i) / (∑ i, weight (z i) (x i)) := by
  simp_rw [separate]
  exact congrArg (· / (∑ i, weight (z i) (x i))) (sum_congr rfl fun i _ => mul_comm _ _)

theorem variance (x : G → ℝ) :
    weight x x = avg (fun g => (x g - avg x)^2) := by
  have h : weight x x = weight x (fun g => -avg x + 1*x g) := by rw [separate,one_mul]
  rw [h,weight]
  exact congrArg avg (funext fun g => by ring)

theorem positiveWeight (x : G → ℝ) : 0 ≤ weight x x := by
  rw [variance,avg]
  positivity

omit [Nonempty G] in
theorem binary {x : G → ℝ} (hx : ∀ g, x g = 0 ∨ x g = 1) :
    weight x x = avg x * (1 - avg x) := by
  have h : ∀ g, (x g - avg x)*x g = x g * (1-avg x) := by
    intro g
    rcases hx g with h|h <;> rw [h] <;> ring
  unfold weight
  simp_rw [h]
  unfold avg
  rw [← sum_mul]
  ring

/-- National generosity uses a fixed reference population. -/
def national (x : I → G → ℝ) (g : G) := avg fun i => x i g

omit [Nonempty G] in
theorem reference (x : I → G → ℝ) :
    avg (fun i => weight (national x) (x i)) = weight (national x) (national x) := by
  simp only [weight,avg,national,← sum_div]
  rw [sum_comm (s := (univ : Finset I))]
  simp_rw [← mul_sum,← mul_div_assoc,← sum_div]
  ring

end
end CausalEconometrics.Formula
