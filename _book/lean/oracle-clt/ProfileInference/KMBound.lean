import ProfileInference.KMUniform
import ProfileInference.KMRows

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open Influence
namespace Rows

theorem rFormula (x : Rows) (n : ℕ) (t : ℝ) :
    x.r n t = scoreMean n x.w - empirical n x.y x.w t false := by
  unfold r empirical scoreMean
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [count,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> linarith

theorem bound (x : Rows) (n : ℕ) (G : ℝ → ℝ) (F : Curve) {γ ε τ : ℝ} (p : 0 < γ)
    (e : 0 < ε) (hw : ∀ i < n, 0 ≤ x.w i) (hy : ∀ i < n, 0 ≤ x.y i)
    (support : ∀ t ∈ Set.Icc 0 τ, γ ≤ G t)
    (risk : ∀ t ∈ Set.Icc 0 τ, |x.r n t - (1-F t false)*G t| ≤ ε*γ)
    (obs : ∀ t ∈ Set.Icc 0 τ, CloseAt F (empirical n x.y (x.mark G)) ε t)
    (t : ℝ) (ht : t ∈ Set.Icc 0 τ) :
    |x.km n t - (1-F t true)| ≤ 3*ε := by
  have gap (u) (h : u ∈ x.grid n t) :
      |x.r n u/G u - remaining ((x.grid n t).filter (· < u)) (x.d n) G| ≤ 2*ε := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
    have hu : x.y i ∈ Set.Icc 0 τ := ⟨hy i (mem_range.mp hi),h₂.trans ht.2⟩
    have g := support _ hu
    have gp := p.trans_le g
    have a : |x.r n (x.y i)/G (x.y i) - (1-F (x.y i) false)| ≤ ε := by
      rw [div_sub' gp.ne',mul_comm (G (x.y i)) (1-_),abs_div,abs_of_pos gp,div_le_iff₀ gp]
      exact (risk _ hu).trans (mul_le_mul_of_nonneg_left g e.le)
    have b := obs _ hu false
    rw [earlier x n h₂,group]
    change |x.r n (x.y i)/G (x.y i) -
      (1-empirical n x.y (x.mark G) (x.y i) false)| ≤ 2*ε
    rw [abs_le] at a b ⊢
    constructor <;> linarith
  have a := stability _ _ _ _ (by positivity) (fun u _ => x.valid n hw u) gap
  unfold grid at a
  rw [group] at a
  change |x.km n t - (1-empirical n x.y (x.mark G) t true)| ≤ 2*ε at a
  have b := obs t ht true
  rw [abs_le] at a b ⊢
  constructor <;> linarith

end Rows

end
end CausalEconometrics.KM
