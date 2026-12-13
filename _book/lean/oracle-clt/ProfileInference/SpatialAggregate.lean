import ProfileInference.SpatialSampling

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

namespace Stack
variable {I K : Type} [Fintype I] [Fintype K]

/-- Each column has its own risk set and trimming rule. -/
def size (m : K → I → ℝ) (k : K) := total (m k)

def value (m s : K → I → ℝ) (k : K) := avg (m k) (s k)

def combined (m s : K → I → ℝ) := avg (size m) (value m s)

def held (m s : K → I → ℝ) (i : I) :=
  (∑ k, m k i * (s k i - value m s k)) / total (size m)

def updated (m s : K → I → ℝ) (i : I) :=
  (∑ k, m k i * (s k i - combined m s)) / total (size m)

theorem pooled (m s : K → I → ℝ) (pos : ∀ k, size m k ≠ 0) :
    combined m s = (∑ k, moment (m k) (s k)) / total (size m) := by
  rw [combined,avg]
  congr 1
  exact sum_congr rfl fun k _ => recover (pos k) (s k)

theorem centered (m s : K → I → ℝ) (pos : ∀ k, size m k ≠ 0) :
    ∑ i, held m s i = 0 := by
  unfold held
  rw [← sum_div,sum_comm]
  suffices (∑ k, ∑ i, m k i * (s k i - value m s k)) = 0 by rw [this,zero_div]
  apply sum_eq_zero
  intro k _
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  exact sub_eq_zero.mpr (recover (pos k) (s k)).symm

theorem changeWeights (m s : K → I → ℝ) (i : I) :
    updated m s i - held m s i =
      (∑ k, m k i * (value m s k - combined m s)) / total (size m) := by
  rw [updated,held,← sub_div,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun k _ => by ring

/-- All scores and inclusion decisions are held fixed. The two
derivatives differ only in whether the weights are recomputed. -/
def path (a b u v r : ℝ) := (a+r*u)/(b+r*v)

theorem derivative {a b u v : ℝ} (hb : b ≠ 0) :
    HasDerivAt (path a b u v) ((u-v*(a/b))/b) 0 := by
  have num := ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add a
  have den := ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add b
  have e := num.div den (by simpa using hb)
  simp only [one_mul,zero_mul,add_zero] at e
  convert e using 1
  · rfl
  field_simp

theorem fixedDerivative (m s : K → I → ℝ) (pos : ∀ k, size m k ≠ 0)
    (i : I) :
    HasDerivAt (fun r => (∑ k, size m k * path (moment (m k) (s k)) (size m k)
      (m k i * s k i) (m k i) r) / total (size m)) (held m s i) 0 := by
  unfold held
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro k _
  have e := (derivative (a := moment (m k) (s k)) (u := m k i * s k i)
    (v := m k i) (pos k)).const_mul (size m k)
  rw [mul_div_cancel₀ _ (pos k),← mul_sub] at e
  exact e

theorem movingDerivative (m s : K → I → ℝ) (pos : ∀ k, size m k ≠ 0)
    (h : total (size m) ≠ 0) (i : I) :
    HasDerivAt (path (∑ k, moment (m k) (s k)) (total (size m))
      (∑ k, m k i * s k i) (∑ k, m k i)) (updated m s i) 0 := by
  simp only [updated,mul_sub,sum_sub_distrib,← sum_mul,pooled m s pos]
  exact derivative h

theorem arbitraryCombined [DecidableEq K] (n a : K → ℝ) (k : K)
    (h : total n ≠ 0) (hn : n k ≠ 0) (target : ℝ) :
    ∃ b : K → ℝ, (∀ j, j ≠ k → b j = a j) ∧ avg n b = target := by
  let d := (target * total n - moment n a) / n k
  let b := fun j => a j + if j = k then d else 0
  refine ⟨b,fun j hj => by simp [b,hj],?_⟩
  have e : moment n b = moment n a + n k*d := by
    simp [moment,b,mul_add,mul_ite,sum_add_distrib]
  rw [avg,e,mul_div_cancel₀ _ hn,add_sub_cancel, mul_div_cancel_right₀ _ h]

end Stack

end
end CausalEconometrics.Spatial
