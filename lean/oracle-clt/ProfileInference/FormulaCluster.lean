import ProfileInference.FormulaCells

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Formula
noncomputable section

variable {G S : Type} [Fintype G] [Nonempty G] [Fintype S] [DecidableEq S]

theorem coordinate (s : S) (a : G → ℝ) :
    avg (fun ω : S → G => a (ω s)) = avg a := by
  let e := Equiv.piSplitAt s (fun _ => G)
  unfold avg
  rw [Fintype.sum_equiv e (fun ω => a (ω s)) (fun v => a v.1) (fun _ => rfl),
    Fintype.sum_prod_type,Fintype.card_congr e,Fintype.card_prod]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  field_simp

omit [Nonempty G] in
theorem distinct {s t : S} (ne : t ≠ s) (a b : G → ℝ) (h : ∑ g, a g = 0) :
    avg (fun ω : S → G => a (ω s) * b (ω t)) = 0 := by
  let e := Equiv.piSplitAt s (fun _ => G)
  unfold avg
  rw [Fintype.sum_equiv e (fun ω => a (ω s) * b (ω t)) (fun v => a v.1 * b (v.2 ⟨t,ne⟩)) (fun _ => rfl),
    Fintype.sum_prod_type,sum_comm]
  simp_rw [← sum_mul,h,zero_mul,sum_const_zero,zero_div]

def aggregate (a : S → G → ℝ) (ω : S → G) := ∑ s, a s (ω s)

theorem expected (a : S → G → ℝ) :
    avg (aggregate a) = ∑ s, avg (a s) := by
  unfold aggregate
  rw [total (fun s (ω : S → G) => a s (ω s))]
  exact sum_congr rfl fun s _ => coordinate s _

theorem cross (a b : S → G → ℝ) (h : ∀ s, ∑ g, a s g = 0) :
    avg (fun ω => aggregate a ω * aggregate b ω) =
      ∑ s, avg (fun g => a s g * b s g) := by
  unfold aggregate
  simp_rw [sum_mul,mul_sum]
  rw [total (fun s (ω : S → G) => ∑ t, a s (ω s)*b t (ω t))]
  refine sum_congr rfl fun s _ => ?_
  rw [total (fun t (ω : S → G) => a s (ω s)*b t (ω t)),sum_eq_single s]
  · exact coordinate s (fun g => a s g*b s g)
  · exact fun t _ ne => distinct ne _ _ (h s)
  · simp

theorem scoreVariance (a : S → G → ℝ) (h : ∀ s, ∑ g, a s g = 0) :
    avg (fun ω => (aggregate a ω - avg (aggregate a))^2) =
      ∑ s, avg (fun g => (a s g)^2) := by
  have e : avg (aggregate a) = 0 := by simp [expected,show ∀ s, avg (a s) = 0 by simp [avg,h]]
  simp only [e,sub_zero,sq]
  exact cross a a h

end
end CausalEconometrics.Formula
