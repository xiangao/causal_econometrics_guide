import ProfileInference.OOBTransfer

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP.OOB
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

/-- Sensitivity to the effect fit in the binary branch of grf. -/
def slope (d q : ℝ) := (2*q-1)*(d-q)/(q*(1-q))

theorem scoreChange (d y r q m a b : ℝ) (binary : d = 0 ∨ d = 1)
    (lo : 0 < q) (hi : q < 1) :
    forestScore d (y+r) q m b - forestScore d y q m a =
      (d-q)/(q*(1-q))*r + slope d q*(b-a) := by
  have p := sub_pos.mpr hi
  unfold forestScore slope
  rcases binary with rfl|rfl <;> field_simp <;> ring

theorem half (d : ℝ) : slope d (1/2) = 0 := by norm_num [slope]

/-- Average the two arms at a fixed covariate value and fixed training
data. The score is affine in the outcome within each arm. -/
theorem armDrift (p q y₀ τ m a : ℝ) (lo : 0 < q) (hi : q < 1) :
    p*forestScore 1 (y₀+τ) q m a + (1-p)*forestScore 0 y₀ q m a - τ =
      (p-q)/(q*(1-q)) * ((y₀+p*τ-m)+(q-p)*τ+(2*q-1)*(a-τ)) := by
  have pos := sub_pos.mpr hi
  unfold forestScore
  field_simp
  ring

variable [Fintype I] [DecidableEq I] {M : Model μ I} {A : Series μ}

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem referenceGap {q m d y a b : ℕ → ℕ → Ω → ℝ}
    (binary : ∀ n i t, d n i t = 0 ∨ d n i t = 1)
    (lo : ∀ n i t, 0 < q n i t) (hi : ∀ n i t, q n i t < 1)
    (actual : ∀ n i t, F n i t =
      forestScore (d n i t) (y n i t) (q n i t) (m n i t) (a n i t))
    (ref : ∀ n i t, (A.one n i).eval U t =
      forestScore (d n i t) (y n i t) (q n i t) (m n i t) (b n i t) - M.score (U i t)) :
    gap M A U F = fun (n : ℕ) t => Real.sqrt n * scoreMean n (fun i =>
      |slope (d n i t) (q n i t) * (a n i t-b n i t)|) := by
  funext n t
  have e (i) : M.delta U F n i t - (A.one n i).eval U t =
      slope (d n i t) (q n i t) * (a n i t-b n i t) := by
    rw [Model.delta,actual,ref,sub_sub_sub_cancel_right]
    simpa only [add_zero,mul_zero,zero_add] using
      scoreChange _ (y n i t) 0 _ (m n i t) (b n i t) (a n i t)
        (binary n i t) (lo n i t) (hi n i t)
  simp only [gap,e]

end
end CausalEconometrics.BLP.OOB
