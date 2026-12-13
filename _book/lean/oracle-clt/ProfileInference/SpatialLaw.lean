import OracleCLT

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

/- A finite weighted law, with normalization deferred. The weights
may also be counts in the observed comparison sample. -/
variable {I Z : Type} [Fintype I]

def total (p : I → ℝ) := ∑ i, p i
def moment (p x : I → ℝ) := ∑ i, p i * x i
def avg (p x : I → ℝ) := moment p x / total p

theorem momentDifference (p x y : I → ℝ) :
    moment p (x-y) = moment p x - moment p y := by
  simp [moment,mul_sub,sum_sub_distrib]

theorem avgDifference (p x y : I → ℝ) :
    avg p (x-y) = avg p x - avg p y := by
  rw [avg,avg,avg,momentDifference,sub_div]

theorem recover {p : I → ℝ} (h : total p ≠ 0) (x : I → ℝ) :
    total p * avg p x = moment p x := mul_div_cancel₀ _ h

theorem agree {p x y : I → ℝ} (h : ∀ i, p i ≠ 0 → x i = y i) :
    avg p x = avg p y := by
  have e : moment p x = moment p y := by
    apply sum_congr rfl
    intro i _
    by_cases a : p i = 0
    · simp [a]
    rw [h i a]
  rw [avg,avg,e]

variable [DecidableEq Z]

def part (p : I → ℝ) (z : I → Z) (k : Z) (i : I) :=
  if z i = k then p i else 0

omit [Fintype I] in
theorem support {p : I → ℝ} {z : I → Z} {k : Z} {i : I}
    (h : part p z k i ≠ 0) : z i = k ∧ p i ≠ 0 := by
  by_cases e : z i = k <;> simp [part,e] at h ⊢
  exact h

variable [Fintype Z]

theorem splitMoment (p x : I → ℝ) (z : I → Z) :
    ∑ k, moment (part p z k) x = moment p x := by
  unfold moment
  rw [sum_comm]
  simp [part,ite_mul]

theorem splitTotal (p : I → ℝ) (z : I → Z) :
    ∑ k, total (part p z k) = total p := by
  unfold total
  rw [sum_comm]
  simp [part]

theorem pooledMean (p x : I → ℝ) (z : I → Z) (v : ℝ)
    (pos : ∀ i, 0 ≤ p i) (hn : total p ≠ 0)
    (h : ∀ k, total (part p z k) ≠ 0 → avg (part p z k) x = v) :
    avg p x = v := by
  have e (k : Z) : moment (part p z k) x = total (part p z k)*v := by
    by_cases a : total (part p z k) = 0
    · have hz : ∀ i ∈ univ, part p z k i = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun i _ => by unfold part; split; exact pos i; exact le_rfl)).mp a
      simp [moment,a,fun i => hz i (mem_univ i)]
    rw [← recover a,h k a]
  rw [avg,← splitMoment p x z]
  simp_rw [e,← sum_mul,splitTotal,mul_div_cancel_left₀ _ hn]

end
end CausalEconometrics.Spatial
