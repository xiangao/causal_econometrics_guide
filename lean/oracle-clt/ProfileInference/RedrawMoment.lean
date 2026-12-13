import ProfileInference.RedrawBlocks
import ProfileInference.BartikControls

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

open Dose Formula RichIV
variable {K B L : Type} [Fintype K] [DecidableEq K] [DecidableEq B] [Fintype L]
  (b : K → B) [Fintype (blocks b)] (g : K → ℝ)

omit [DecidableEq K] in
theorem split (s : K → ℝ) (e : Equiv.Perm K) (m : ℝ) :
    (∑ k, s k * g (e k)) = (∑ k, s k)*m + ∑ k, s k * (g (e k) - m) := by
  simp only [mul_sub,sum_sub_distrib,sum_mul]
  ring

theorem period (s : K → ℝ) (m : ℝ) (support : ∀ k, s k ≠ 0 → meanAt b g k = m) :
    avg (fun e : blocks b => ∑ k, s k*g (e.val k)) = (∑ k, s k)*m := by
  rw [expected,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : s k = 0
  · simp [h]
  · rw [support k h]

def draw (e : blocks b) : Vec K := WithLp.toLp 2 (fun k => g (e.val k))
def predict : Vec K := WithLp.toLp 2 (meanAt b g)

variable (U : Space L) (s : K → Vec L)

theorem expectedScore (u : Vec L) :
    avg (fun e : blocks b => Bartik.score U s (draw b g e) u) =
      Bartik.score U s (predict b g) u := by
  simp_rw [Bartik.asSum,mul_comm _ (inner ℝ _ _)]
  exact expected b g (fun k => ⟪orth U (s k),u⟫)

theorem allErrors :
    (∀ u : Vec L, avg (fun e : blocks b => Bartik.score U s (draw b g e) u) = 0) ↔
    Bartik.instrument s (predict b g) ∈ U := by
  simp_rw [expectedScore]
  constructor
  · intro h
    have e := inner_self_eq_zero.mp (h (orth U (Bartik.instrument s (predict b g))))
    rw [orth,sub_eq_zero] at e
    exact e.symm ▸ U.starProjection_apply_mem _
  · intro h u
    exact Bartik.scoreZero U s h u

end
end CausalEconometrics.Redraw
