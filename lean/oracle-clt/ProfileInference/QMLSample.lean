import ProfileInference.QMLMoments

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

variable {I T Θ Ω : Type} [Fintype I] [Fintype T]

theorem sampleCross (X : ℕ → Ω → I → ℝ) (ω : Ω) (n : ℕ) (a : I → ℝ) :
    cross (empirical X ω n) a a = (∑ k ∈ range n, (linear a (X k ω))^2) / n := by
  simp only [sq,← rankOne,cross,product,empirical,← mul_div_assoc,mul_sum,← sum_div]
  congr 1
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_comm]

namespace Design

def unitLoss (D : Design Θ I T) (b : Θ) (x : I → ℝ) :=
  ∑ t, score (x (D.flag t) ^ 2) (D.variance b t) ((linear (D.row b t) x)^2)

def average (D : Design Θ I T) (X : ℕ → Ω → I → ℝ) (ω : Ω) (n : ℕ) (b : Θ) :=
  (∑ k ∈ range n, D.unitLoss b (X k ω)) / n

theorem objective (D : Design Θ I T) (X : ℕ → Ω → I → ℝ) (ω : Ω) (n : ℕ)
    (b : Θ) : D.average X ω n b = D.loss b (empirical X ω n) := by
  unfold average unitLoss loss
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [sampleCross]
  simp only [score,empirical,sum_div,sum_mul,← sum_add_distrib,sq]
  exact sum_congr rfl fun k _ => by ring

theorem smooth [TopologicalSpace Θ] (D : Design Θ I T)
    (ha : ∀ t i, Continuous (fun b => D.row b t i))
    (hv : ∀ t, Continuous (fun b => D.variance b t)) :
    Continuous (Function.uncurry D.loss) := by
  have h : ∀ t (z : Θ × Gram I), D.variance z.1 t ≠ 0 := fun t z => (D.pos _ _).ne'
  unfold Function.uncurry loss score cross
  fun_prop (disch := first | exact h _ | exact h _ _)

end Design

end
end CausalEconometrics.EventQML
