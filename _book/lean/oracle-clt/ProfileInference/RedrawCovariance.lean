import ProfileInference.RedrawPair

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

open Formula
variable {K : Type} [Fintype K] [DecidableEq K]

def score (w v : K → ℝ) (π : Equiv.Perm K) := ∑ i, w i * v (π i)

theorem scoreMean (w v : K → ℝ) :
    avg (score w v) = (∑ i, w i) * avg v := by
  unfold score
  rw [total (fun i (π : Equiv.Perm K) => w i*v (π i)),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← position v i,avg,avg,← mul_sum,mul_div_assoc]

theorem covariance (w z v : K → ℝ) :
    avg (fun π => score w v π * score z v π) =
      ∑ i, ∑ j, w i*z j * product v i j := by
  unfold score
  simp_rw [sum_mul,mul_sum]
  rw [total (fun i (π : Equiv.Perm K) => ∑ j, w i*v (π i)*(z j*v (π j)))]
  refine sum_congr rfl fun i _ => ?_
  rw [total (fun j (π : Equiv.Perm K) => w i*v (π i)*(z j*v (π j)))]
  refine sum_congr rfl fun j _ => ?_
  unfold product avg
  rw [← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun π _ => by ring

def net (v : K → ℝ) (i : K) := v i - avg v

omit [DecidableEq K] in
theorem centered [Nonempty K] (d : K → ℝ) : ∑ i, net d i = 0 := zeroMean d

theorem design (d : K → ℝ) (hd : ∀ k, d k = 0 ∨ d k = 1) (i j : K) :
    product (net d) i j =
      if j = i then avg d * (1-avg d)
      else -(avg d * (1-avg d)) / (Fintype.card K - 1 : ℝ) := by
  have : Nonempty K := ⟨i⟩
  have e : avg (fun k => net d k ^ 2) = avg d * (1-avg d) :=
    (Formula.variance d).symm.trans (binary hd)
  split
  · subst j
    rw [diagonal,e]
  · rename_i ne
    rw [offDiagonal _ (centered d) ne,e]

omit [DecidableEq K] in
theorem exposure (w d : K → ℝ) (π : Equiv.Perm K) :
    score w (net d) π = score w d π - (∑ i, w i)*avg d := by
  simp only [score,net,mul_sub,sum_sub_distrib,sum_mul]

theorem own (w d : K → ℝ) (hd : ∀ k, d k = 0 ∨ d k = 1) (i : K) (exclude : w i = 0) :
    avg (fun π : Equiv.Perm K => net d (π i) * score w (net d) π) =
      (∑ j, w j) * (-(avg d * (1-avg d)) / (Fintype.card K - 1 : ℝ)) := by
  simp only [score,mul_sum,sum_mul]
  rw [total (fun j (π : Equiv.Perm K) => net d (π i) * (w j * net d (π j)))]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · simp [h,exclude,avg]
  · have e := design d hd i j
    simp only [h,ite_false] at e
    rw [← e]
    unfold product avg
    rw [← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun π _ => by ring

end
end CausalEconometrics.Redraw
