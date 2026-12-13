import ProfileInference.CoxConsistency
import ProfileInference.CoxInformation

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence
variable {J Z : Type} [Fintype J] {w : ℕ → ℝ} {n : ℕ}

def cross (n : ℕ) (w u v : ℕ → ℝ) :=
  center n w (fun i => u i * v i) - center n w u * center n w v

theorem crossDeriv (u v : ℕ → ℝ) (t : ℝ) (a : 0 < total n (shift w v t)) :
    HasDerivAt (fun s => center n (shift w v s) u)
      (cross n (shift w v t) u v) t := by
  have h := (momentDeriv n w v u t).div (totalDeriv n w v t) a.ne'
  convert h using 1 <;> try rfl
  simp only [cross,center,mul_comm (u _) (v _)]
  field_simp

theorem crossApply (x : ℕ → J → ℝ) (u : ℕ → ℝ) (d : J → ℝ) :
    cross n w u (fun i => lin (x i) d) =
      lin (fun j => cross n w u (fun i => x i j)) d := by
  simp only [cross,center,moment,total,lin,sub_mul,sum_sub_distrib]
  congr 1
  · simp only [mul_sum,div_mul_eq_mul_div,sum_mul,← sum_div,mul_assoc]
    rw [sum_comm]
  rw [show ∀ (a : ℝ) (g : J → ℝ), (∑ j, a * g j * d j) = a * ∑ j, g j*d j
        from fun a g => by simp [mul_assoc,mul_sum]]
  congr 1
  simp only [mul_sum,div_mul_eq_mul_div,sum_mul,← sum_div,mul_assoc]
  rw [sum_comm]

namespace Design
variable (D : Design Z J) (z : ℕ → Z) {r : ℕ → ℝ}

def rowInfo (r : ℕ → ℝ) (n i : ℕ) (b : J → ℝ) (j k : J) :=
  if D.event (z i) then cross n (D.weight z r i b) (fun l => D.x (z l) j)
    (fun l => D.x (z l) k) else 0

def hessian (r : ℕ → ℝ) (n : ℕ) (b : J → ℝ) : Matrix J J ℝ :=
  Matrix.of fun j k => scoreMean n (fun i => D.rowInfo z r n i b j k)

theorem coordinateDeriv (a : Valid r n) {i : ℕ} (hi : i < n) (b d : J → ℝ) (t : ℝ) (j : J) :
    HasDerivAt (fun s => D.component z r n i (b+s • d) j)
      (-lin (D.rowInfo z r n i (b+t • d) j) d) t := by
  by_cases l : D.event (z i) = true
  · have p := D.pos z (b+t • d) a hi
    rw [tilt] at p
    unfold rowInfo
    simp only [component,l,↓reduceIte,tilt]
    have g := (crossDeriv (fun i => D.x (z i) j) _ t p).const_sub (D.x (z i) j)
    rw [crossApply (fun i => D.x (z i))] at g
    exact g
  simpa [component,rowInfo,l,lin] using hasDerivAt_const t (0:ℝ)

theorem matrixDeriv (a : Valid r n) (b d : J → ℝ) (t : ℝ) (j : J) :
    HasDerivAt (fun s => D.scores z r n (b+s • d) j)
      (-lin (D.hessian z r n (b+t • d) j) d) t := by
  have h := (HasDerivAt.fun_sum (u := range n) (fun i hi =>
    D.coordinateDeriv z a (mem_range.mp hi) b d t j)).div_const (n:ℝ)
  convert h using 1 <;> try rfl
  simp only [hessian,Matrix.of_apply,lin,scoreMean,div_mul_eq_mul_div,sum_mul,← sum_div,
    sum_neg_distrib,neg_div]
  rw [sum_comm]

end Design

end
end CausalEconometrics.Cox
