import ProfileInference.HoldoutCoverage

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {p : ℝ} {W : Fin n → Ω → ℝ}

def bar (a : Fin n → ℝ) := (∑ j, a j) / n

def within (a : Fin n → ℝ) (i : Fin n) := a i - bar a

/-- Treatment draws at a fixed firm profile. Pairwise independence
suffices for these moments. -/
structure Assignment (P : Measure Ω) (W : Fin n → Ω → ℝ) (p : ℝ) : Prop where
  meas : ∀ j, Measurable (W j)
  binary : ∀ j t, W j t = 0 ∨ W j t = 1
  mean : ∀ j, ∫ t, W j t ∂P = p
  ind : Pairwise fun i j => IndepFun (W i) (W j) P

def dm (W : Fin n → Ω → ℝ) (i : Fin n) (t : Ω) := within (fun j => W j t) i

namespace Assignment
variable (H : Assignment P W p)
include H

theorem lp (i : Fin n) : MemLp (W i) 2 P := by
  apply MemLp.of_bound (H.meas i).aestronglyMeasurable 1
  filter_upwards with t
  rcases H.binary i t with h|h <;> simp [h]

theorem int (i : Fin n) : Integrable (W i) P := (H.lp i).integrable (by norm_num)

theorem cross (i j : Fin n) :
    ∫ t, W i t*W j t ∂P = p^2 + (if i = j then p*(1-p) else 0) := by
  split
  · rename_i eq
    subst j
    have e (t) : W i t*W i t = W i t := by rcases H.binary i t with h|h <;> simp [h]
    simp only [e,H.mean]
    ring
  rename_i ne
  change (∫ t, (W i * W j) t ∂P) = _
  rw [(H.ind ne).integral_mul_eq_mul_integral (H.lp i).aestronglyMeasurable
    (H.lp j).aestronglyMeasurable,H.mean,H.mean,sq,add_zero]

theorem dmInt (i : Fin n) : Integrable (dm W i) P :=
  (H.int i).sub ((integrable_finsetSum Finset.univ (fun j _ => H.int j)).div_const _)

theorem zero (i : Fin n) : ∫ t, dm W i t ∂P = 0 := by
  have hn := Nat.zero_lt_of_lt i.isLt
  unfold dm within bar
  erw [integral_sub (H.int i) ((integrable_finsetSum Finset.univ
      (fun j _ => H.int j)).div_const (n:ℝ)),integral_div,
    integral_finsetSum _ (fun j _ => H.int j)]
  simp [H.mean,ne_of_gt hn]

theorem mixedInt (i j : Fin n) : Integrable (fun t => dm W i t*W j t) P := by
  have e (t) : dm W i t * W j t =
      W i t*W j t - (∑ k, W k t*W j t)/n := by
    rw [dm,within,bar,sub_mul,div_mul_eq_mul_div,Finset.sum_mul]
  simp_rw [e]
  exact ((H.lp i).integrable_mul (H.lp j)).sub ((integrable_finsetSum Finset.univ
    (fun k _ => (H.lp k).integrable_mul (H.lp j))).div_const _)

theorem mixed (i j : Fin n) :
    ∫ t, dm W i t * W j t ∂P = (if i = j then p*(1-p) else 0) - p*(1-p)/n := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have e (t) : dm W i t * W j t =
      W i t*W j t - (∑ k, W k t*W j t)/n := by
    rw [dm,within,bar,sub_mul,div_mul_eq_mul_div,Finset.sum_mul]
  have f (k) : Integrable (fun t => W k t * W j t) P := (H.lp k).integrable_mul (H.lp j)
  simp_rw [e]
  erw [integral_sub (f i) ((integrable_finsetSum Finset.univ
    (fun k _ => f k)).div_const (n:ℝ)),integral_div,integral_finsetSum _ (fun k _ => f k)]
  simp [H.cross,Finset.sum_add_distrib]
  field_simp
  ring

end Assignment

end
end CausalEconometrics.Panel
